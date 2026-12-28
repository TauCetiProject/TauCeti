/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.KoszulComplex.Diagonal
import TauCeti.Examples.RingTheory.MvPolynomial.Diagonal
import TauCeti.Order.Hom.PowersetCard

/-!
# The Koszul bimodule resolution: small cases

* In no variables the resolution is `k` in degree zero.
* In one variable it is `0 → Pᵉ → Pᵉ → P → 0`, a short exact sequence.
* In two variables the term of degree one has basis `e₁, e₂` and the term of degree two has the
  single basis vector `e₁ ∧ e₂`, over every ground ring, zero included.
* Smoothness matters: for the dual numbers `k[ε]` over a nonzero ring, the Koszul complex of
  `ε ⊗ 1 - 1 ⊗ op ε` is not exact in degree one.
-/

public section

open CategoryTheory MulOpposite MvPolynomial TauCeti TensorProduct

universe u

namespace TauCeti.Examples.PolynomialDiagonal

attribute [local instance] Algebra.TensorProduct.algebraEnveloping

variable (k : Type u) [CommRing k]

/-- In no variables, the terms of positive degree vanish. -/
example (j : ℕ) : Limits.IsZero ((diagonalKoszulComplex k 0).X (j + 1)) :=
  isZero_diagonalKoszulComplex_X k 0 j.succ_pos

/-- In no variables, the augmentation is an isomorphism from the term of degree zero. -/
example : IsIso ((diagonalKoszulResolution k 0).π.f 0) := by
  have : Mono ((diagonalKoszulResolution k 0).π.f 0) :=
    (diagonalKoszulResolution k 0).exact₀.mono_g
      ((isZero_diagonalKoszulComplex_X k 0 Nat.one_pos).eq_of_src _ _)
  exact isIso_of_mono_of_epi _

/-- In one variable, the differential `Pᵉ → Pᵉ` of the Koszul complex is injective. -/
example : Mono ((diagonalKoszulComplex k 1).d 1 0) :=
  (((diagonalKoszulComplex k 1).exactAt_iff' 2 1 0 (by simp) (by simp)).1
    (exactAt_diagonalKoszulComplex k 1 0)).mono_g
      ((isZero_diagonalKoszulComplex_X k 1 Nat.one_lt_two).eq_of_src _ _)

/-- In one variable, the differential is exact at the augmentation, which is surjective. -/
example : (ShortComplex.mk _ _ (diagonalKoszulResolution k 1).complex_d_comp_π_f_zero).Exact ∧
    Epi ((diagonalKoszulResolution k 1).π.f 0) :=
  ⟨(diagonalKoszulResolution k 1).exact₀, inferInstance⟩

/-- In two variables, the basis vectors of degree one are `e₁` and `e₂`. -/
example (i : Fin 2) :
    diagonalKoszulBasis k 2 1 (Set.powersetCard.ofSingleton i) =
      exteriorPower.ιMulti _ 1 ![Pi.single i 1] := by
  rw [diagonalKoszulBasis_apply]
  refine congrArg (exteriorPower.ιMulti _ 1) (funext fun j ↦ ?_)
  simp [Set.powersetCard.ofFinEmbEquiv_symm_ofSingleton]

/-- In two variables, `e₁ ∧ e₂` is the only basis vector of degree two. -/
example (s : Set.powersetCard (Fin 2) 2) :
    diagonalKoszulBasis k 2 2 s =
      exteriorPower.ιMulti _ 2 ![Pi.single 0 1, Pi.single 1 1] := by
  rw [diagonalKoszulBasis_apply, exteriorPower.ιMulti_family_eq_ιMulti]
  refine congrArg (exteriorPower.ιMulti _ 2) (funext fun j ↦ ?_)
  fin_cases j <;> rfl

/-- There are two basis vectors of degree one and one of degree two. -/
example : Nat.card (Set.powersetCard (Fin 2) 1) = 2 ∧
    Nat.card (Set.powersetCard (Fin 2) 2) = 1 := by
  rw [Set.powersetCard.card, Set.powersetCard.card]
  simp

/-- If `x` has square zero in a commutative algebra `S` and `x ⊗ 1 + 1 ⊗ op x` is not zero, the
Koszul complex of `x ⊗ 1 - 1 ⊗ op x` over the enveloping algebra is not exact in degree one:
`x ⊗ 1 + 1 ⊗ op x` is a cycle, and there are no terms of degree two. -/
theorem not_exactAt_one_of_mul_self_eq_zero {S : Type u} [CommRing S] [Algebra k S] {x : S}
    (hx : x * x = 0) (hy : (x ⊗ₜ[k] 1 + 1 ⊗ₜ[k] op x : S ⊗[k] Sᵐᵒᵖ) ≠ 0) :
    ¬ (koszulComplex (Fintype.linearCombination (S ⊗[k] Sᵐᵒᵖ)
      (fun _ : Fin 1 ↦ (x ⊗ₜ[k] 1 - 1 ⊗ₜ[k] op x : S ⊗[k] Sᵐᵒᵖ)))).ExactAt 1 := by
  intro h
  have hsub : Subsingleton (⋀[S ⊗[k] Sᵐᵒᵖ]^2 (Fin 1 → S ⊗[k] Sᵐᵒᵖ)) :=
    -- The terms of the Koszul complex do not depend on the functional.
    ModuleCat.subsingleton_of_isZero (koszulComplex.isZero_X_of_lt (m := 1) 0 Nat.one_lt_two)
  obtain ⟨z, hz⟩ := ((koszulComplex.exactAt_succ_iff _ 0).1 h
    ((exteriorPower.oneEquiv _ _).symm fun _ ↦ x ⊗ₜ[k] 1 + 1 ⊗ₜ[k] op x)).1 (by
      apply (exteriorPower.zeroEquiv _ _).injective
      rw [zeroEquiv_koszulDifferential_zero, LinearEquiv.apply_symm_apply, map_zero,
        Fintype.linearCombination_apply, Fin.sum_univ_one, smul_eq_mul, mul_comm,
        sub_mul_add_eq_zero k hx])
  rw [Subsingleton.elim z 0, map_zero, eq_comm, LinearEquiv.map_eq_zero_iff] at hz
  exact hy (congrFun hz 0)

/-- For the dual numbers over a nonzero ring, the Koszul complex of `ε ⊗ 1 - 1 ⊗ op ε` is not exact
in degree one. -/
example [Nontrivial k] :
    ¬ (koszulComplex (R := DualNumber k ⊗[k] (DualNumber k)ᵐᵒᵖ)
      (Fintype.linearCombination (DualNumber k ⊗[k] (DualNumber k)ᵐᵒᵖ)
        (fun _ : Fin 1 ↦ (DualNumber.eps ⊗ₜ[k] 1 - 1 ⊗ₜ[k] op DualNumber.eps :
          DualNumber k ⊗[k] (DualNumber k)ᵐᵒᵖ)))).ExactAt 1 :=
  not_exactAt_one_of_mul_self_eq_zero k DualNumber.eps_mul_eps (eps_add_ne_zero k)

end TauCeti.Examples.PolynomialDiagonal
