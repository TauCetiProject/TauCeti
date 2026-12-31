/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DeligneTorus.FiltrationParabolic
public import TauCeti.Algebra.AlgebraicGroup.DeligneTorus.Hodge.Adjoint
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Tangent.Weights
public import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace.BaseChange

/-!
# The Lie algebra of the parabolic of a Hodge filtration

Let `h : S → G` be a homomorphism from the Deligne torus to a real affine group `G` with Lie
algebra `𝔤`, and let `μ_h(z) = h_ℂ(z, 1)` be its cocharacter of `G_ℂ`. Through the adjoint
representation, `h` puts a Hodge decomposition `𝔤_ℂ = ⨁ 𝔤^{p,q}` on the complexified Lie algebra
(`TauCeti.DeligneTorus.adjointHodgeComponent`), with Hodge filtration
`Fᵃ 𝔤_ℂ = ⨁_{p ≥ a} 𝔤^{p,q}`.

This file computes the Lie algebras of the parabolic `P_h = P(μ_h⁻¹)` of the Hodge filtration
(`TauCeti.DeligneTorus.filtrationParabolic`), of the dynamic unipotent subgroup `U(μ_h⁻¹)` (the
unipotent radical of `P_h` when `G` is reductive) and of the Levi subgroup, the centralizer `Z(μ_h)`
of `μ_h`:

* `Lie P_h = F⁰ 𝔤_ℂ`;
* `Lie U(μ_h⁻¹) = F¹ 𝔤_ℂ`;
* `Lie Z(μ_h) = ⨁_q 𝔤^{0,q}`.

Here the Lie algebra of `G_ℂ` is identified with `ℂ ⊗[ℝ] 𝔤` by
`Derivation.cotangentDualBaseChangeEquiv`. The Lie algebra of a dynamic subgroup is a sum of adjoint
weight spaces (`BialgHom.lieSubalgebra_parabolicDefiningHopfIdeal_toSubmodule`). Adjoint weight
spaces commute with base change (`Derivation.adjointWeightSpace_eq_map_weightSpace`), and the weight
space of weight `p` of `μ_h⁻¹` on a complexified representation is `⨁_q V^{p,q}`
(`TauCeti.DeligneTorus.cocharacterWeightSpace_oppositeCocharacter_cocharacter`).

## Main declarations

All in the namespace `TauCeti.DeligneTorus`:

* `lieSubalgebra_filtrationParabolic_toSubmodule`: `Lie P_h = F⁰ 𝔤_ℂ`.
* `lieSubalgebra_unipotentDefiningHopfIdeal_oppositeCocharacter_toSubmodule`:
  `Lie U(μ_h⁻¹) = F¹ 𝔤_ℂ`.
* `lieSubalgebra_leviDefiningHopfIdeal_cocharacter_toSubmodule`: `Lie Z(μ_h) = ⨁_q 𝔤^{0,q}`.
* `adjointWeightSpace_oppositeCocharacter_cocharacter`: the adjoint weight space of weight `p` of
  `μ_h⁻¹` is `⨁_q 𝔤^{p,q}`.

## References

* J. S. Milne, *Introduction to Shimura varieties*, §2, *Flag varieties*, pp. 23–24, and the proof
  of Theorem 2.14, p. 30.
* B. Conrad, O. Gabber, G. Prasad, *Pseudo-reductive Groups*, §2.1.
-/

public section

open CategoryTheory TauCeti.Cocharacter
open scoped TensorProduct

namespace TauCeti.DeligneTorus

variable {H : CommHopfAlgCat.{0} ℝ} [Module.Finite ℝ (Bialgebra.CotangentSpace ℝ H)]
  (h : H ⟶ CommHopfAlgCat.of ℝ S)

/-- **The adjoint weights of `μ_h⁻¹` are the first Hodge indices.** Under the identification of the
Lie algebra of `G_ℂ` with `ℂ ⊗[ℝ] 𝔤`, the adjoint weight space of weight `p` of `μ_h⁻¹` is the sum
`⨁_q 𝔤^{p,q}` of the adjoint Hodge components with first index `p`. -/
theorem adjointWeightSpace_oppositeCocharacter_cocharacter (p : ℤ) :
    Derivation.adjointWeightSpace
        ((AddMonoidAlgebra.toMultiplicativeBialgEquiv ℂ ℂ ℤ).toBialgHom.comp
          (cocharacter h).hom.oppositeCocharacter) (Multiplicative.ofAdd p) =
      (⨆ q, adjointHodgeComponent h p q).map
        (Derivation.cotangentDualBaseChangeEquiv ℝ ℂ H).toLinearMap := by
  rw [Derivation.adjointWeightSpace_eq_map_weightSpace, ← BialgHom.cocharacterWeightSpace_def,
    cocharacterWeightSpace_oppositeCocharacter_cocharacter]
  simp only [adjointHodgeComponent_def]

/-- **The Lie algebra of the parabolic of the Hodge filtration is `F⁰ 𝔤_ℂ`.** Under the
identification of the Lie algebra of `G_ℂ` with `ℂ ⊗[ℝ] 𝔤`, the Lie algebra of `P_h = P(μ_h⁻¹)` is
the step `F⁰ 𝔤_ℂ = ⨁_{p ≥ 0} 𝔤^{p,q}` of the Hodge filtration of the adjoint representation. -/
theorem lieSubalgebra_filtrationParabolic_toSubmodule :
    ((filtrationParabolic h).lieSubalgebra (B := ℂ)).toSubmodule =
      ((⨆ p ≥ (0 : ℤ), ⨆ q, adjointHodgeComponent h p q).map
        (Derivation.cotangentDualBaseChangeEquiv ℝ ℂ H).toLinearMap).map
          (Derivation.cotangentLinearEquiv (R := ℂ) (A := ℂ ⊗[ℝ] H) (B := ℂ)).toLinearMap := by
  rw [filtrationParabolic_def, BialgHom.lieSubalgebra_parabolicDefiningHopfIdeal_toSubmodule]
  simp only [Submodule.map_iSup, ge_iff_le]
  exact biSup_congr fun p _ ↦ by
    rw [adjointWeightSpace_oppositeCocharacter_cocharacter]
    simp only [Submodule.map_iSup]

/-- **The Lie algebra of the dynamic unipotent subgroup `U(μ_h⁻¹)` is `F¹ 𝔤_ℂ`.** Under the
identification of the Lie algebra of `G_ℂ` with `ℂ ⊗[ℝ] 𝔤`, the Lie algebra of `U(μ_h⁻¹)`, the
unipotent radical of the filtration parabolic when `G` is reductive, is the step
`F¹ 𝔤_ℂ = ⨁_{p ≥ 1} 𝔤^{p,q}` of the Hodge filtration of the adjoint representation. -/
theorem lieSubalgebra_unipotentDefiningHopfIdeal_oppositeCocharacter_toSubmodule :
    ((cocharacter h).hom.oppositeCocharacter.unipotentDefiningHopfIdeal.lieSubalgebra
        (B := ℂ)).toSubmodule =
      ((⨆ p ≥ (1 : ℤ), ⨆ q, adjointHodgeComponent h p q).map
        (Derivation.cotangentDualBaseChangeEquiv ℝ ℂ H).toLinearMap).map
          (Derivation.cotangentLinearEquiv (R := ℂ) (A := ℂ ⊗[ℝ] H) (B := ℂ)).toLinearMap := by
  rw [BialgHom.lieSubalgebra_unipotentDefiningHopfIdeal_toSubmodule]
  simp only [Submodule.map_iSup, ge_iff_le, ← Order.one_le_iff_pos]
  exact biSup_congr fun p _ ↦ by
    rw [adjointWeightSpace_oppositeCocharacter_cocharacter]
    simp only [Submodule.map_iSup]

/-- **The Lie algebra of the Levi subgroup of the filtration parabolic is `⨁_q 𝔤^{0,q}`.** Under the
identification of the Lie algebra of `G_ℂ` with `ℂ ⊗[ℝ] 𝔤`, the Lie algebra of the centralizer
`Z(μ_h)` of `μ_h` is the sum of the adjoint Hodge components of types `(0, q)`. -/
theorem lieSubalgebra_leviDefiningHopfIdeal_cocharacter_toSubmodule :
    ((leviDefiningHopfIdeal (cocharacter h).hom).lieSubalgebra (B := ℂ)).toSubmodule =
      ((⨆ q, adjointHodgeComponent h 0 q).map
        (Derivation.cotangentDualBaseChangeEquiv ℝ ℂ H).toLinearMap).map
          (Derivation.cotangentLinearEquiv (R := ℂ) (A := ℂ ⊗[ℝ] H) (B := ℂ)).toLinearMap := by
  rw [← leviDefiningHopfIdeal_oppositeCocharacter,
    BialgHom.lieSubalgebra_leviDefiningHopfIdeal_toSubmodule,
    adjointWeightSpace_oppositeCocharacter_cocharacter]

end TauCeti.DeligneTorus
