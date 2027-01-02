/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.HochschildHomology.Bar.Koszul

/-!
# Checks for the comparison of the Koszul and the bar resolution

Let `x` and `y` be elements of a commutative `k`-algebra `R`, for instance variables of a polynomial
algebra, and write `tₓ = x ⊗ 1 - 1 ⊗ op x`.

* In degree one, `b'(1 ⊗ x ⊗ 1) = x ⊗ 1 - 1 ⊗ x`, which is `tₓ · (1 ⊗ 1)`.
* In degree two, `b'(1 ⊗ x ⊗ y ⊗ 1 - 1 ⊗ y ⊗ x ⊗ 1) = tₓ · (1 ⊗ y ⊗ 1) - t_y · (1 ⊗ x ⊗ 1)`.
* The signs are needed in general: `b'(1 ⊗ x ⊗ y ⊗ 1 + 1 ⊗ y ⊗ x ⊗ 1)` differs from the right-hand
  side above by `2 (y ⊗ x ⊗ 1 + 1 ⊗ y ⊗ x - 1 ⊗ x y ⊗ 1)`. For the variables of `k[X₀, X₁]` this is
  not zero when `2 ≠ 0` in `k`.
* In no variables the comparison map is a homotopy equivalence although it vanishes in positive
  degrees, where the terms of the bar complex are not zero if `k` is not the zero ring.
* Every chain map `B•(P) → K(P)` over the identity of `P` is homotopic to the inverse of the
  comparison map.
-/

public section

open CategoryTheory MulOpposite MvPolynomial PiTensorProduct
open scoped TensorProduct

universe u

namespace TauCeti.Examples.KoszulBar

section Commutative

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]

variable (k) in
/-- The bar chain `1 ⊗ x ⊗ 1` of degree one. -/
noncomputable abbrev degreeOneChain (x : R) : hochschildBarChains k R 1 :=
  (.of (1 ⊗ₜ op 1) : InnerBimodule k R) ⊗ₜ[k] tprod k ![x]

/-- An element `e` of the enveloping algebra acts on the bar chain `1 ⊗ v ⊗ 1` by placing the
factors of `e` outside `v`. -/
theorem smul_of_one_tmul {n : ℕ} (e : R ⊗[k] Rᵐᵒᵖ) (v : ⨂[k]^n R) :
    e • ((.of (1 ⊗ₜ op 1) : InnerBimodule k R) ⊗ₜ[k] v) = .of e ⊗ₜ[k] v := by
  rw [TensorProduct.smul_tmul', ← InnerBimodule.of_mul, op_one, ← Algebra.TensorProduct.one_def,
    mul_one]

example (x : R) : hochschildBarBoundary k R 0 (degreeOneChain k x) =
    (x ⊗ₜ[k] 1 - 1 ⊗ₜ[k] op x : R ⊗[k] Rᵐᵒᵖ) •
      ((.of (1 ⊗ₜ op 1) : InnerBimodule k R) ⊗ₜ[k] tprod k ![]) := by
  rw [degreeOneChain, hochschildBarBoundary_tmul_tprod,
    sub_smul _ _ ((.of (1 ⊗ₜ op 1) : InnerBimodule k R) ⊗ₜ[k] tprod k ![]), smul_of_one_tmul,
    smul_of_one_tmul, Subsingleton.elim (Fin.tail ![x]) ![], Subsingleton.elim (Fin.init ![x]) ![]]
  simp [sub_eq_add_neg]

/-- The differential of `1 ⊗ x ⊗ y ⊗ 1`. -/
theorem hochschildBarBoundary_one_tmul (x y : R) :
    hochschildBarBoundary k R 1 ((.of (1 ⊗ₜ op 1) : InnerBimodule k R) ⊗ₜ[k] tprod k ![x, y]) =
      (x ⊗ₜ[k] 1 : R ⊗[k] Rᵐᵒᵖ) • degreeOneChain k y - degreeOneChain k (x * y) +
        (1 ⊗ₜ[k] op y : R ⊗[k] Rᵐᵒᵖ) • degreeOneChain k x := by
  rw [hochschildBarBoundary_apply, hochschildBoundary_one_tmul_tprod, smul_of_one_tmul,
    smul_of_one_tmul, InnerBimodule.op_smul_of_tmul, InnerBimodule.smul_of_tmul]
  simp [degreeOneChain]

example (x y : R) : hochschildBarBoundary k R 1
      ((.of (1 ⊗ₜ op 1) : InnerBimodule k R) ⊗ₜ[k] tprod k ![x, y] -
        (.of (1 ⊗ₜ op 1) : InnerBimodule k R) ⊗ₜ[k] tprod k ![y, x]) =
    (x ⊗ₜ[k] 1 - 1 ⊗ₜ[k] op x : R ⊗[k] Rᵐᵒᵖ) • degreeOneChain k y -
      (y ⊗ₜ[k] 1 - 1 ⊗ₜ[k] op y : R ⊗[k] Rᵐᵒᵖ) • degreeOneChain k x := by
  rw [map_sub, hochschildBarBoundary_one_tmul, hochschildBarBoundary_one_tmul, mul_comm y x,
    sub_smul _ _ (degreeOneChain k y), sub_smul _ _ (degreeOneChain k x)]
  abel

/-- **The effect of leaving out the signs.** Without them, the two sides of the compatibility of the
comparison with the differentials in degree two differ by twice a chain. This is zero if `2 = 0` in
`k`. It is not zero for the two variables of a polynomial algebra over a ring in which `2 ≠ 0`, as
the example below shows, so the signs are needed there. -/
theorem hochschildBarBoundary_unsigned (x y : R) :
    hochschildBarBoundary k R 1 ((.of (1 ⊗ₜ op 1) : InnerBimodule k R) ⊗ₜ[k] tprod k ![x, y] +
        (.of (1 ⊗ₜ op 1) : InnerBimodule k R) ⊗ₜ[k] tprod k ![y, x]) -
      ((x ⊗ₜ[k] 1 - 1 ⊗ₜ[k] op x : R ⊗[k] Rᵐᵒᵖ) • degreeOneChain k y -
        (y ⊗ₜ[k] 1 - 1 ⊗ₜ[k] op y : R ⊗[k] Rᵐᵒᵖ) • degreeOneChain k x) =
    (2 : ℤ) • ((y ⊗ₜ[k] 1 : R ⊗[k] Rᵐᵒᵖ) • degreeOneChain k x +
      (1 ⊗ₜ[k] op x : R ⊗[k] Rᵐᵒᵖ) • degreeOneChain k y - degreeOneChain k (x * y)) := by
  rw [map_add, hochschildBarBoundary_one_tmul, hochschildBarBoundary_one_tmul, mul_comm y x,
    sub_smul _ _ (degreeOneChain k y), sub_smul _ _ (degreeOneChain k x)]
  abel

end Commutative

section Polynomial

variable (k : Type u) [CommRing k]

local notation "P₂" => MvPolynomial (Fin 2) k

/-- The error in `hochschildBarBoundary_unsigned` is not zero for the two variables of a polynomial
algebra over a ring in which `2 ≠ 0`. -/
example (h₂ : (2 : k) ≠ 0) :
    (2 : ℤ) • (((X 1 : P₂) ⊗ₜ[k] 1 : P₂ ⊗[k] P₂ᵐᵒᵖ) •
        ((.of (1 ⊗ₜ op 1) : InnerBimodule k P₂) ⊗ₜ[k] tprod k ![(X 0 : P₂)]) +
      (1 ⊗ₜ[k] op (X 0 : P₂) : P₂ ⊗[k] P₂ᵐᵒᵖ) •
        ((.of (1 ⊗ₜ op 1) : InnerBimodule k P₂) ⊗ₜ[k] tprod k ![(X 1 : P₂)]) -
      (.of (1 ⊗ₜ op 1) : InnerBimodule k P₂) ⊗ₜ[k] tprod k ![(X 0 * X 1 : P₂)]) ≠ 0 := by
  intro h
  -- The functional `a ⊗ p ⊗ b ↦ (a b)(0, 0) · p(1, 1)` is `1` on `1 ⊗ X₀ X₁ ⊗ 1` and `0` on the two
  -- other tensors.
  let ev (v : Fin 2 → k) : P₂ →ₗ[k] k := (aeval v).toLinearMap
  let F : hochschildBarChains k P₂ 1 →ₗ[k] k := LinearMap.mul' k k ∘ₗ TensorProduct.map
    (ev 0 ∘ₗ (Algebra.TensorProduct.lmulOp k P₂).toLinearMap ∘ₗ
      ((InnerBimodule.linearEquiv k P₂).restrictScalars k).toLinearMap)
    (ev 1 ∘ₗ (PiTensorProduct.subsingletonEquiv (0 : Fin 1)).toLinearMap)
  have hF := congrArg F h
  rw [smul_of_one_tmul, smul_of_one_tmul] at hF
  simp only [F, ev, map_zsmul, map_sub, map_add, LinearMap.comp_apply, TensorProduct.map_tmul,
    LinearMap.mul'_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.restrictScalars_apply,
    InnerBimodule.linearEquiv_apply, AlgHom.toLinearMap_apply,
    Algebra.TensorProduct.lmulOp_apply_tmul, PiTensorProduct.subsingletonEquiv_apply_tprod,
    map_zero] at hF
  exact h₂ (by simpa using hF)

/-- The homotopy inverse of the comparison map is unique up to homotopy. -/
example (m : ℕ) (ρ : hochschildBarComplex k (MvPolynomial (Fin m) k) ⟶ diagonalKoszulComplex k m)
    (hρ : ρ ≫ (diagonalKoszulResolution k m).π = hochschildBarπ k _) :
    Nonempty (Homotopy ρ (diagonalKoszulBarHomotopyEquiv k m).inv) :=
  ⟨ProjectiveResolution.liftHomotopy (P := hochschildBarResolution k (MvPolynomial (Fin m) k))
    (Q := diagonalKoszulResolution k m) (𝟙 _) _ _
    (by rw [CategoryTheory.Functor.map_id, Category.comp_id]; exact hρ)
    (by rw [CategoryTheory.Functor.map_id, Category.comp_id]
        exact diagonalKoszulBarHomotopyEquiv_inv_comp_π k m)⟩

/-- In no variables, the comparison map vanishes in positive degrees. -/
example (j : ℕ) : (diagonalKoszulBarMap k 0).f (j + 1) = 0 :=
  (isZero_diagonalKoszulComplex_X k 0 j.succ_pos).eq_of_src _ _

/-- In no variables, over a nonzero ring, the terms of the bar complex are not zero. -/
example [Nontrivial k] (j : ℕ) :
    ¬ Limits.IsZero ((hochschildBarComplex k (MvPolynomial (Fin 0) k)).X j) := by
  intro h
  have : Subsingleton (hochschildBarChains k (MvPolynomial (Fin 0) k) j) :=
    ModuleCat.subsingleton_of_isZero h
  let F : hochschildBarChains k (MvPolynomial (Fin 0) k) j →ₗ[k] k :=
    LinearMap.mul' k k ∘ₗ TensorProduct.map
      ((aeval 0).toLinearMap ∘ₗ (Algebra.TensorProduct.lmulOp k _).toLinearMap ∘ₗ
        ((InnerBimodule.linearEquiv k (MvPolynomial (Fin 0) k)).restrictScalars k).toLinearMap)
      (PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra k (Fin j) k).compLinearMap
        fun _ ↦ (aeval 0).toLinearMap))
  have hF := congrArg F (Subsingleton.elim ((.of (1 ⊗ₜ op 1) : InnerBimodule k _) ⊗ₜ[k]
    tprod k fun _ ↦ 1) 0)
  simp [F] at hF

end Polynomial

end TauCeti.Examples.KoszulBar
