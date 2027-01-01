/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.Base
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.Staircase
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Vector.BaseChange
public import TauCeti.LinearAlgebra.RootSystem.LongestElement
public import TauCeti.LinearAlgebra.RootSystem.Weyl.TypeA.Presentation
public import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.GroupTheory.Perm.Sign
import TauCeti.GroupTheory.Perm.LongestElement
import TauCeti.LinearAlgebra.RootSystem.Coxeter.Combinatorics

/-!
# The Weyl group of `GL_(n+1)` on rational weights

The diagonal root datum of `GL_(n+1)` (`TauCeti.GeneralLinear.diagonalRootDatum`) lives on the
character lattice `X = ℤ^(n+1)`, and its Weyl vector `ρ = (n/2, n/2 - 1, …, -n/2)` is not a
character when `n` is odd. Extending the scalars to `ℚ` (`RootPairing.baseChange`) keeps the whole
lattice, central direction included, and gives the root pairing
`TauCeti.GeneralLinear.rationalRootPairing n` on `ℚ ⊗ X`, with the base
`TauCeti.GeneralLinear.rationalRootBase n` of the simple roots `e_k - e_(k+1)`, in which `ρ` is
`½ (n, n - 2, …, -n)`. This file identifies its Weyl group with the symmetric group on the
coordinates, acting by `(w x)_a = x_(w⁻¹ a)`.

## Main definitions

* `TauCeti.GeneralLinear.rationalRootPairing`, `TauCeti.GeneralLinear.rationalRootBase`: the
  diagonal root datum of `GL_(n+1)` and its diagonal base, with scalars extended to `ℚ`.
* `TauCeti.GeneralLinear.rationalSupportEquiv`: the labelling of the simple roots `e_k - e_(k+1)`
  by the nodes `k` of the Dynkin diagram `A_n`.
* `TauCeti.GeneralLinear.integralWeight`: an integral weight `x ∈ ℤ^(n+1)`, as the rational weight
  `1 ⊗ x`.
* `TauCeti.GeneralLinear.rationalWeylGroupEquiv`: the isomorphism of the Weyl group with
  `Equiv.Perm (Fin (n + 1))` sending the reflection in `e_k - e_(k+1)` to the transposition of `k`
  and `k + 1`.

## Main results

* `TauCeti.GeneralLinear.smul_integralWeight`: a Weyl group element `w` permutes the coordinates,
  `(w x)_a = x_(w⁻¹ a)`.
* `TauCeti.GeneralLinear.integralWeight_mem_dominantChamber_iff`: the dominant integral weights are
  the decreasing ones.
* `TauCeti.GeneralLinear.integralWeight_fin_two_mem_dominantChamber_iff`: for `GL₂`, `(a, b)` is
  dominant exactly when `b ≤ a`.
* `TauCeti.GeneralLinear.toLinearMap_integralWeight_tmul`: the pairing of an integral weight `x`
  with a rational coweight `q ⊗ y` is `q ∑ₐ xₐ yₐ`, and
  `TauCeti.GeneralLinear.exists_eq_sum_smul_integralWeight_single`: every rational weight is a
  rational combination of the coordinate characters.
* `TauCeti.GeneralLinear.weylVector_rationalRootBase`: `ρ = ½ (n, n - 2, …, -n)`, and
  `TauCeti.GeneralLinear.coroot'_integralWeight_add_weylVector`: the coroot of `e_a - e_b` takes
  `x + ρ` to `x_a - x_b + (b - a)`.
* `TauCeti.GeneralLinear.smul_weylVector_add_weylVector`: `w ρ + ρ` is integral, with
  coordinates `n - w⁻¹ a - a`.
* `TauCeti.GeneralLinear.length_rationalWeylGroup`: the length of `w` is the number of inversions
  of its permutation.
* `TauCeti.GeneralLinear.rationalWeylGroupEquiv_longestElement`,
  `TauCeti.GeneralLinear.longestElement_smul_integralWeight`: the longest element reverses the
  coordinates.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4–6*, Plate I.
* J. E. Humphreys, *Reflection Groups and Coxeter Groups*, Section 1.7 and Section 2.10.
-/

public section

open RootPairing TensorProduct Finset

namespace TauCeti.GeneralLinear

universe u

variable (n : ℕ)

/-! ### The rational root pairing -/

/-- The root pairing of `GL_(n+1)` on rational weights: the diagonal root datum, with its scalars
extended from `ℤ` to `ℚ`. -/
noncomputable abbrev rationalRootPairing : RootPairing (DiagonalRootIndex.{u} (n + 1)) ℚ
    (ℚ ⊗[ℤ] (ULift.{u} (Fin (n + 1)) →₀ ℤ)) (ℚ ⊗[ℤ] (ULift.{u} (Fin (n + 1)) → ℤ)) :=
  (diagonalRootDatum.{u} (n + 1)).baseChange ℚ

/-- The diagonal base of the simple roots `e_k - e_(k+1)` of `GL_(n+1)`, as a base of the rational
root pairing. -/
noncomputable abbrev rationalRootBase : (rationalRootPairing.{u} n).Base :=
  (diagonalRootBase.{u} n).baseChange ℚ

/-- The positive roots of `GL_(n+1)` for the rational base are the `e_a - e_b` with `a < b`. -/
theorem isPos_rationalRootBase_iff (p : DiagonalRootIndex.{u} (n + 1)) :
    (rationalRootBase.{u} n).IsPos p ↔ p.val.1.down < p.val.2.down :=
  ((diagonalRootBase.{u} n).isPos_baseChange_iff ℚ p).trans (diagonalRootBase_isPos_iff n p)

/-- The labelling of the simple roots `e_k - e_(k+1)` of the rational base by the nodes `k` of the
Dynkin diagram `A_n`. -/
noncomputable def rationalSupportEquiv : (rationalRootBase.{u} n).support ≃ Fin n :=
  ((diagonalRootBase.{u} n).supportBaseChangeEquiv ℚ).trans (diagonalSupportEquiv n)

/-- The simple root of the rational base labelled `k` is `e_k - e_(k+1)`. -/
@[simp]
theorem coe_rationalSupportEquiv_symm (k : Fin n) :
    ((rationalSupportEquiv.{u} n).symm k : DiagonalRootIndex.{u} (n + 1)) =
      diagonalSimpleRootIndex n k := by
  rw [rationalSupportEquiv, Equiv.symm_trans_apply, Base.coe_supportBaseChangeEquiv_symm,
    coe_diagonalSupportEquiv_symm]

/-- The Cartan matrix of the rational base is that of `A_n`. -/
theorem cartanMatrix_rationalRootBase (i j : (rationalRootBase.{u} n).support) :
    (rationalRootBase.{u} n).cartanMatrix i j =
      CartanMatrix.A n (rationalSupportEquiv n i) (rationalSupportEquiv n j) :=
  ((diagonalRootBase.{u} n).cartanMatrixIn_baseChange ℚ ℤ i j).trans
    (cartanMatrix_diagonalRootBase n _ _)

variable {n}

/-- The integral weight `x ∈ ℤ^(n+1)` of the diagonal torus of `GL_(n+1)`, as the rational weight
`1 ⊗ x`. -/
noncomputable def integralWeight :
    (Fin (n + 1) → ℤ) →ₗ[ℤ] ℚ ⊗[ℤ] (ULift.{u} (Fin (n + 1)) →₀ ℤ) :=
  -- Composed as additive maps: `TensorProduct.mk ℤ ℚ _ 1` lands in `TensorProduct.instModule`,
  -- while this type carries `AddCommGroup.toIntModule`, so `LinearMap.comp_apply` cannot fire.
  ((TensorProduct.mk ℤ ℚ _ 1).toAddMonoidHom.comp
    ((LinearEquiv.funCongrLeft ℤ ℤ Equiv.ulift).trans
      (Finsupp.linearEquivFunOnFinite ℤ ℤ _).symm).toLinearMap.toAddMonoidHom).toIntLinearMap

/-- The integral weight `x` is `1 ⊗ x`. -/
theorem integralWeight_apply (x : Fin (n + 1) → ℤ) :
    integralWeight.{u} x = 1 ⊗ₜ Finsupp.equivFunOnFinite.symm fun a ↦ x a.down := by
  simp only [integralWeight, AddMonoidHom.coe_toIntLinearMap, AddMonoidHom.coe_comp,
    LinearMap.toAddMonoidHom_coe, LinearEquiv.coe_toLinearMap, Function.comp_apply,
    LinearEquiv.trans_apply, LinearEquiv.funCongrLeft_apply, TensorProduct.mk_apply]
  refine congrArg (1 ⊗ₜ[ℤ] ·) (Finsupp.ext fun a ↦ ?_)
  simp

/-- Distinct integral weights are distinct rational weights. -/
theorem integralWeight_injective : Function.Injective (integralWeight.{u} (n := n)) :=
  (tensorProduct_mk_injective (diagonalRootDatum.{u} (n + 1)) ℚ).comp
    ((LinearEquiv.funCongrLeft ℤ ℤ Equiv.ulift).trans
      (Finsupp.linearEquivFunOnFinite ℤ ℤ _).symm).injective

/-- The coroot of `e_a - e_b` takes the integral weight `x` to `x_a - x_b`. -/
theorem coroot'_integralWeight (p : DiagonalRootIndex.{u} (n + 1)) (x : Fin (n + 1) → ℤ) :
    (rationalRootPairing.{u} n).coroot' p (integralWeight x) =
      (x p.val.1.down : ℚ) - x p.val.2.down := by
  rw [integralWeight_apply, baseChange_coroot'_tmul, diagonalRootDatum_coroot'_apply]
  simp

/-- The coroot of the simple root `e_k - e_(k+1)` takes the integral weight `x` to
`x_k - x_(k+1)`. -/
theorem coroot'_rationalSupportEquiv_symm_integralWeight (k : Fin n) (x : Fin (n + 1) → ℤ) :
    (rationalRootPairing.{u} n).coroot' ((rationalSupportEquiv.{u} n).symm k : _)
      (integralWeight x) = (x k.castSucc : ℚ) - x k.succ := by
  rw [coe_rationalSupportEquiv_symm, coroot'_integralWeight, diagonalSimpleRootIndex_fst,
    diagonalSimpleRootIndex_snd]

/-- The root `e_a - e_b` takes the rational coweight `q ⊗ y` to `q (y_a - y_b)`. -/
theorem root'_tmul (p : DiagonalRootIndex.{u} (n + 1)) (q : ℚ) (y : ULift.{u} (Fin (n + 1)) → ℤ) :
    (rationalRootPairing.{u} n).root' p (q ⊗ₜ y) = q * (y p.val.1 - y p.val.2) := by
  rw [baseChange_root'_tmul, diagonalRootDatum_root'_apply]
  simp

/-- **The pairing of an integral weight with a rational coweight**: the pairing of `x` with
`q ⊗ y` is `q ∑ₐ xₐ yₐ`. -/
theorem toLinearMap_integralWeight_tmul (x : Fin (n + 1) → ℤ) (q : ℚ)
    (y : ULift.{u} (Fin (n + 1)) → ℤ) :
    (rationalRootPairing.{u} n).toLinearMap (integralWeight x) (q ⊗ₜ y) =
      q * ∑ a, (x a : ℚ) * y (ULift.up a) := by
  -- The pairing of the datum is the dot product, a sum over the coordinates `ULift.up a`.
  rw [integralWeight_apply, baseChange_toLinearMap, LinearMap.baseChangePairing_tmul_tmul,
    diagonalRootDatum_toLinearMap, SplitTorus.dotPairing_apply,
    Finsupp.sum_fintype _ _ fun _ ↦ zero_mul _, ← Equiv.ulift.symm.sum_comp]
  simp

/-- **The rational weights are spanned by the coordinate characters**: every rational weight is
`∑ₐ cₐ eₐ` for rational coefficients `cₐ`, where `eₐ` is the integral weight `Pi.single a 1`. -/
theorem exists_eq_sum_smul_integralWeight_single (s : ℚ ⊗[ℤ] (ULift.{u} (Fin (n + 1)) →₀ ℤ)) :
    ∃ c : Fin (n + 1) → ℚ, s = ∑ a, c a • integralWeight (Pi.single a 1) := by
  -- Expand `s` in the basis `1 ⊗ eₐ`, the base change of the standard basis of the characters.
  let B := Algebra.TensorProduct.basis ℚ
    (Finsupp.basisSingleOne (R := ℤ) (ι := ULift.{u} (Fin (n + 1))))
  refine ⟨fun a ↦ B.repr s (ULift.up a), ?_⟩
  conv_lhs => rw [← B.sum_repr s, ← Equiv.ulift.symm.sum_comp]
  refine Finset.sum_congr rfl fun a _ ↦ congrArg _ ?_
  rw [Algebra.TensorProduct.basis_apply, Finsupp.coe_basisSingleOne, integralWeight_apply]
  congr 1
  ext ⟨b⟩
  simp [Pi.single_apply, Finsupp.single_apply, eq_comm]

/-- **The dominant integral weights of `GL_(n+1)` are the decreasing ones.** -/
theorem integralWeight_mem_dominantChamber_iff (x : Fin (n + 1) → ℤ) :
    integralWeight.{u} x ∈ dominantChamber (rationalRootPairing.{u} n) (rationalRootBase n) ↔
      Antitone x := by
  rw [mem_dominantChamber_iff_forall_equiv _ _ (rationalSupportEquiv.{u} n).symm,
    Fin.antitone_iff_succ_le]
  refine forall_congr' fun k ↦ ?_
  rw [coroot'_rationalSupportEquiv_symm_integralWeight, sub_nonneg, Int.cast_le]

/-- An integral weight of `GL_(n+1)` takes natural number values on the simple coroots exactly when
it is decreasing. -/
theorem forall_exists_coroot'_integralWeight_eq_natCast_iff (x : Fin (n + 1) → ℤ) :
    (∀ i ∈ (rationalRootBase.{u} n).support, ∃ m : ℕ,
      (rationalRootPairing.{u} n).coroot' i (integralWeight x) = m) ↔ Antitone x := by
  rw [← integralWeight_mem_dominantChamber_iff.{u}]
  refine ⟨mem_dominantChamber_of_forall_exists_natCast, fun hx p hp ↦ ?_⟩
  have h := (mem_dominantChamber _ _ _).mp hx p hp
  rw [coroot'_integralWeight, ← Int.cast_sub] at h ⊢
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (Int.cast_nonneg_iff.mp h)
  exact ⟨m, by exact_mod_cast hm⟩

/-- **The dominant integral weights of `GL₂`** are the `(a, b)` with `b ≤ a`. -/
theorem integralWeight_fin_two_mem_dominantChamber_iff {a b : ℤ} :
    integralWeight.{u} ![a, b] ∈
        dominantChamber (rationalRootPairing.{u} 1) (rationalRootBase 1) ↔ b ≤ a := by
  rw [integralWeight_mem_dominantChamber_iff, Fin.antitone_iff_succ_le, Fin.forall_fin_one]
  simp only [Fin.succ_zero_eq_one, Fin.castSucc_zero, Matrix.cons_val_one, Matrix.cons_val_zero]

/-- The rational base of `GL₂` has the single simple root `e₀ - e₁`. -/
theorem support_rationalRootBase_one :
    (rationalRootBase.{u} 1).support = {diagonalSimpleRootIndex 1 0} := by
  ext i
  simp [eq_comm]

/-- The simple root of `GL₂` is the integral weight `(1, -1)`. -/
theorem root_diagonalSimpleRootIndex_one :
    (rationalRootPairing.{u} 1).root (diagonalSimpleRootIndex 1 0) = integralWeight ![1, -1] := by
  rw [baseChange_root, diagonalRootDatum_root_diagonalSimpleRootIndex, integralWeight_apply,
    Fin.castSucc_zero, Fin.succ_zero_eq_one]
  congr 1
  ext ⟨a⟩
  fin_cases a <;> simp

variable (n) in
/-- The sum `2ρ` of the positive roots of `GL_(n+1)` is `(n, n - 2, …, -n)`. -/
theorem twoWeylVector_rationalRootBase :
    twoWeylVector (rationalRootPairing.{u} n) (rationalRootBase n) =
      integralWeight fun a ↦ (n : ℤ) - 2 * (a : ℕ) := by
  rw [twoWeylVector_baseChange, integralWeight_apply]
  congr 1
  ext a
  rw [twoWeylVector_diagonalRootBase_apply, Finsupp.coe_equivFunOnFinite_symm]

variable (n) in
/-- **The Weyl vector of `GL_(n+1)`** is `ρ = ½ (n, n - 2, …, -n)`. -/
theorem weylVector_rationalRootBase :
    weylVector (rationalRootPairing.{u} n) (rationalRootBase n) =
      (2⁻¹ : ℚ) • integralWeight fun a ↦ (n : ℤ) - 2 * (a : ℕ) := by
  rw [weylVector_def, twoWeylVector_rationalRootBase, invOf_eq_inv]

/-- The coroot of `e_a - e_b` takes `x + ρ` to `x_a - x_b + (b - a)`. -/
theorem coroot'_integralWeight_add_weylVector (p : DiagonalRootIndex.{u} (n + 1))
    (x : Fin (n + 1) → ℤ) :
    (rationalRootPairing.{u} n).coroot' p
        (integralWeight x + weylVector (rationalRootPairing n) (rationalRootBase n)) =
      ((x p.val.1.down - x p.val.2.down +
        (((p.val.2.down : ℕ) : ℤ) - ((p.val.1.down : ℕ) : ℤ)) : ℤ) : ℚ) := by
  rw [weylVector_rationalRootBase, map_add, map_smul, coroot'_integralWeight,
    coroot'_integralWeight, smul_eq_mul]
  push_cast
  ring

/-! ### The Weyl group as the symmetric group -/

variable (n) in
/-- **The Weyl group of `GL_(n+1)`, acting on rational weights, is the symmetric group**: the
marked isomorphism `RootPairing.typeAWeylGroupEquiv` for the labelling `rationalSupportEquiv`. It
sends the reflection in `e_k - e_(k+1)` to the transposition of `k` and `k + 1`
(`TauCeti.GeneralLinear.rationalWeylGroupEquiv_symm_swap`), and an element `w` acts on coordinates
by `(w x)_a = x_(w⁻¹ a)` (`TauCeti.GeneralLinear.smul_integralWeight`). -/
noncomputable def rationalWeylGroupEquiv :
    (rationalRootPairing.{u} n).weylGroup ≃* Equiv.Perm (Fin (n + 1)) :=
  (rationalRootPairing.{u} n).typeAWeylGroupEquiv (rationalRootBase n) (rationalSupportEquiv n)
    (cartanMatrix_rationalRootBase n)

variable (n) in
/-- `rationalWeylGroupEquiv` is the marked isomorphism `RootPairing.typeAWeylGroupEquiv` for the
labelling `rationalSupportEquiv`. -/
theorem rationalWeylGroupEquiv_def :
    rationalWeylGroupEquiv.{u} n = (rationalRootPairing.{u} n).typeAWeylGroupEquiv
      (rationalRootBase n) (rationalSupportEquiv n) (cartanMatrix_rationalRootBase n) :=
  (rfl)

/-- The reflection in the simple root `e_k - e_(k+1)` is the transposition of `k` and `k + 1`. -/
@[simp]
theorem rationalWeylGroupEquiv_symm_swap (k : Fin n) :
    (rationalWeylGroupEquiv.{u} n).symm (Equiv.swap k.castSucc k.succ) =
      weylGroup.ofIdx (rationalRootPairing.{u} n) (diagonalSimpleRootIndex n k) := by
  rw [rationalWeylGroupEquiv, typeAWeylGroupEquiv_symm_swap, coe_rationalSupportEquiv_symm]

/-- The permutation of the reflection in the simple root `e_k - e_(k+1)` is the transposition of
`k` and `k + 1`. -/
@[simp]
theorem rationalWeylGroupEquiv_ofIdx (k : Fin n) :
    rationalWeylGroupEquiv.{u} n
        (weylGroup.ofIdx (rationalRootPairing.{u} n) (diagonalSimpleRootIndex n k)) =
      Equiv.swap k.castSucc k.succ := by
  rw [← rationalWeylGroupEquiv_symm_swap, MulEquiv.apply_symm_apply]

/-- **The Weyl group of `GL_(n+1)` permutes the coordinates**: the element of a permutation `σ`
sends `q ⊗ x` to `q ⊗ y` with `y_a = x_(σ⁻¹ a)`. -/
theorem rationalWeylGroupEquiv_symm_smul_tmul (σ : Equiv.Perm (Fin (n + 1))) (q : ℚ)
    (x : ULift.{u} (Fin (n + 1)) →₀ ℤ) :
    (rationalWeylGroupEquiv n).symm σ • (q ⊗ₜ[ℤ] x) =
      q ⊗ₜ Finsupp.equivFunOnFinite.symm fun a ↦ x ⟨σ.symm a.down⟩ := by
  have hσ : σ ∈ Submonoid.closure (Set.range fun k : Fin n ↦ Equiv.swap k.castSucc k.succ) := by
    rw [Equiv.Perm.mclosure_swap_castSucc_succ]
    exact Submonoid.mem_top σ
  induction hσ using Submonoid.closure_induction generalizing x with
  | mem τ hτ =>
    obtain ⟨k, rfl⟩ := hτ
    rw [rationalWeylGroupEquiv_symm_swap, weylGroup.ofIdx_smul, Equiv.reflection_smul,
      baseChange_reflection_tmul]
    congr 1
    ext ⟨a⟩
    simp only [diagonalRootDatum_reflection_apply, diagonalSimpleRootIndex_fst,
      diagonalSimpleRootIndex_snd, Finsupp.coe_equivFunOnFinite_symm, Equiv.symm_swap,
      ULift.up_injective.swap_apply]
  | one =>
    rw [map_one, one_smul]
    congr 1
    ext ⟨a⟩
    simp [← Equiv.Perm.inv_def]
  | mul τ ρ _ _ hτ hρ =>
    rw [map_mul, mul_smul, hρ, hτ]
    simp only [Finsupp.coe_equivFunOnFinite_symm, Equiv.Perm.mul_def, Equiv.symm_trans_apply]

/-- **A Weyl group element of `GL_(n+1)` permutes the coordinates**: `w` sends `q ⊗ x` to `q ⊗ y`
with `y_a = x_(σ⁻¹ a)`, for `σ` the permutation of `w`. -/
theorem rationalWeylGroup_smul_tmul (w : (rationalRootPairing.{u} n).weylGroup) (q : ℚ)
    (x : ULift.{u} (Fin (n + 1)) →₀ ℤ) :
    w • (q ⊗ₜ[ℤ] x) = q ⊗ₜ Finsupp.equivFunOnFinite.symm fun a ↦
      x ⟨(rationalWeylGroupEquiv n w).symm a.down⟩ := by
  rw [← rationalWeylGroupEquiv_symm_smul_tmul, MulEquiv.symm_apply_apply]

/-- **A Weyl group element of `GL_(n+1)` permutes the coordinates of an integral weight**:
`(w x)_a = x_(σ⁻¹ a)`, for `σ` the permutation of `w`. -/
theorem smul_integralWeight (w : (rationalRootPairing.{u} n).weylGroup) (x : Fin (n + 1) → ℤ) :
    w • integralWeight x = integralWeight fun a ↦ x ((rationalWeylGroupEquiv n w).symm a) := by
  rw [integralWeight_apply, integralWeight_apply, rationalWeylGroup_smul_tmul]
  simp only [Finsupp.coe_equivFunOnFinite_symm]

/-- A Weyl group element keeps the simple root `e_k - e_(k+1)` positive exactly when its
permutation keeps `k` and `k + 1` in order. -/
theorem isPos_weylGroupToPerm_diagonalSimpleRootIndex_iff
    (w : (rationalRootPairing.{u} n).weylGroup) (k : Fin n) :
    (rationalRootBase.{u} n).IsPos
        ((rationalRootPairing.{u} n).weylGroupToPerm w (diagonalSimpleRootIndex n k)) ↔
      rationalWeylGroupEquiv n w k.castSucc < rationalWeylGroupEquiv n w k.succ := by
  have h := isPos_weylGroupToPerm_iff_typeAWeylGroupEquiv _ _ (rationalSupportEquiv n)
    (cartanMatrix_rationalRootBase n) w ((rationalSupportEquiv n).symm k)
  rwa [Equiv.apply_symm_apply, coe_rationalSupportEquiv_symm] at h

/-- **The length of a Weyl group element of `GL_(n+1)`** is the number of inversions of its
permutation. -/
theorem length_rationalWeylGroup (w : (rationalRootPairing.{u} n).weylGroup) :
    (weylCoxeterSystem _ (rationalRootBase.{u} n)).length w =
      #{p : Fin (n + 1) × Fin (n + 1) |
        p.1 < p.2 ∧ rationalWeylGroupEquiv n w p.2 < rationalWeylGroupEquiv n w p.1} := by
  rw [length_weylCoxeterSystem_eq]
  exact ncard_inversions_eq_card_typeAWeylGroupEquiv _ _ _ (cartanMatrix_rationalRootBase n) w

/-- **The longest element of the Weyl group of `GL_(n+1)` reverses the coordinates.** -/
@[simp]
theorem rationalWeylGroupEquiv_longestElement :
    rationalWeylGroupEquiv n
      (longestElement (rationalRootPairing.{u} n) (rationalRootBase n)) = Fin.revPerm := by
  refine CoxeterSystem.BruhatLE.antisymm (permCoxeterSystem_bruhatLE_revPerm _) ?_
  rw [← MulEquiv.apply_symm_apply (rationalWeylGroupEquiv n) Fin.revPerm,
    rationalWeylGroupEquiv_def, bruhatLE_typeAWeylGroupEquiv_iff]
  exact (isLongest_longestElement _ _).bruhatLE _

/-- **The longest element reverses the coordinates of an integral weight**: `(w₀ x)_a = x_(n-a)`.
-/
theorem longestElement_smul_integralWeight (x : Fin (n + 1) → ℤ) :
    longestElement (rationalRootPairing.{u} n) (rationalRootBase n) • integralWeight x =
      integralWeight fun a ↦ x a.rev := by
  rw [smul_integralWeight, rationalWeylGroupEquiv_longestElement, Fin.revPerm_symm]
  simp only [Fin.revPerm_apply]

/-- **`w ρ + ρ` is integral** for a Weyl group element `w` of `GL_(n+1)`, although `ρ` need not
be: its coordinate at `a` is `n - σ⁻¹ a - a`, for `σ` the permutation of `w`. -/
theorem smul_weylVector_add_weylVector (w : (rationalRootPairing.{u} n).weylGroup) :
    w • weylVector (rationalRootPairing.{u} n) (rationalRootBase n) +
        weylVector (rationalRootPairing.{u} n) (rationalRootBase n) =
      integralWeight fun a ↦
        (n : ℤ) - ((rationalWeylGroupEquiv n w).symm a : ℕ) - (a : ℕ) := by
  rw [weylVector_rationalRootBase, smul_comm, smul_integralWeight, ← smul_add, ← map_add]
  have h : ((fun a ↦ (n : ℤ) - 2 * ((rationalWeylGroupEquiv n w).symm a : ℕ)) +
      fun a : Fin (n + 1) ↦ (n : ℤ) - 2 * (a : ℕ)) =
      (2 : ℕ) • fun a ↦ (n : ℤ) - ((rationalWeylGroupEquiv n w).symm a : ℕ) - (a : ℕ) := by
    funext a
    simp only [Pi.add_apply, Pi.smul_apply, nsmul_eq_mul, Nat.cast_ofNat]
    ring
  rw [h, map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, Nat.cast_ofNat,
    inv_mul_cancel₀ two_ne_zero, one_smul]

end TauCeti.GeneralLinear
