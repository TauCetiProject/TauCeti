/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Algebra.Category
public import TauCeti.Algebra.Homology.DG.Algebra.Hom.Cohomology

/-!
# Strict commutative DG span formality

A DG algebra is formal in the strict commutative span sense when a graded-commutative DG
algebra maps by quasi-isomorphisms to it and to its cohomology with zero differential.
This is distinct from the native A∞ formality interface. The definition and forward transport
use commutative coefficient rings.

## References

* P. Deligne, P. Griffiths, J. Morgan and D. Sullivan, *Real homotopy theory of Kähler manifolds*,
  Section4, Definition.
* K. Hess, *Rational homotopy theory: a brief introduction*, Definition2.1.
-/

public section

namespace TauCeti.IsDGAlgebra

universe u r
variable {R : Type r} [CommRing R] {A B : Type u} [Ring A] [Algebra R A]
  [Ring B] [Algebra R B] {𝒜 : ℤ → Submodule R A} {ℬ : ℤ → Submodule R B}
  [GradedAlgebra 𝒜] [GradedAlgebra ℬ] {dA : A →ₗ[R] A} {dB : B →ₗ[R] B}

/-- Formality by a span of strict quasi-isomorphisms from a graded-commutative DG algebra,
following Deligne–Griffiths–Morgan–Sullivan, Section4, and Hess, Definition2.1. -/
def IsStrictCommFormal (hA : IsDGAlgebra 𝒜 dA) : Prop :=
  ∃ M : DGAlgCat.{u} R,
    (∀ {p q : ℤ} {a b : M}, a ∈ M.grading p → b ∈ M.grading q →
      a * b = (p * q).negOnePow • (b * a)) ∧
    ∃ f : DGAlgHom M.isDGAlgebra hA,
    ∃ g : DGAlgHom M.isDGAlgebra (isDGAlgebra_zero hA.cohomologyGrading),
      Function.Bijective f.cohomologyMap ∧ Function.Bijective g.cohomologyMap

/-- The strict graded-commutative span characterization of formality. -/
theorem isStrictCommFormal_def (hA : IsDGAlgebra 𝒜 dA) :
    hA.IsStrictCommFormal ↔ ∃ M : DGAlgCat.{u} R,
      (∀ {p q : ℤ} {a b : M}, a ∈ M.grading p → b ∈ M.grading q →
        a * b = (p * q).negOnePow • (b * a)) ∧
      ∃ f : DGAlgHom M.isDGAlgebra hA,
      ∃ g : DGAlgHom M.isDGAlgebra (isDGAlgebra_zero hA.cohomologyGrading),
        Function.Bijective f.cohomologyMap ∧ Function.Bijective g.cohomologyMap := by
  simp only [IsStrictCommFormal]

/-- A quasi-isomorphism preserves strict commutative span formality. -/
theorem IsStrictCommFormal.map {hA : IsDGAlgebra 𝒜 dA} {hB : IsDGAlgebra ℬ dB}
    (h : hA.IsStrictCommFormal) (f : DGAlgHom hA hB) (hf : Function.Bijective f.cohomologyMap) :
    hB.IsStrictCommFormal := by
  rw [isStrictCommFormal_def] at h ⊢
  obtain ⟨M, hM, a, b, ha, hb⟩ := h
  let fH := f.cohomologyDGAlgHom
  have hfH : Function.Bijective fH := by
    simpa only [fH, DGAlgHom.coe_cohomologyDGAlgHom] using hf
  refine ⟨M, hM, f.comp a, fH.comp b, ?_, ?_⟩
  · rw [DGAlgHom.cohomologyMap_comp]
    exact hf.comp ha
  · rw [DGAlgHom.cohomologyMap_comp]
    exact (fH.bijective_cohomologyMap_of_bijective hfH).comp hb

/-- A graded-commutative algebra with zero differential is strict commutative span formal. -/
theorem isStrictCommFormal_zero (hcomm : ∀ {p q : ℤ} {a b : A}, a ∈ 𝒜 p → b ∈ 𝒜 q →
    a * b = (p * q).negOnePow • (b * a)) : (isDGAlgebra_zero 𝒜).IsStrictCommFormal := by
  let g := dgAlgHomCohomologyOfZero 𝒜
  rw [isStrictCommFormal_def]
  refine ⟨DGAlgCat.of R (isDGAlgebra_zero 𝒜), hcomm, DGAlgHom.id _, g, ?_, ?_⟩
  · rw [DGAlgHom.cohomologyMap_id]
    exact Function.bijective_id
  · exact bijective_cohomologyMap_dgAlgHomCohomologyOfZero

/-- A graded-commutative DG algebra is strict commutative span formal as soon as it admits a DG
morphism to its cohomology with zero differential sending each cycle to its own class: the span
is formed by the identity of `A` and this morphism. -/
theorem isStrictCommFormal_of_apply_eq_mk {hA : IsDGAlgebra 𝒜 dA}
    (hcomm : ∀ {p q : ℤ} {a b : A}, a ∈ 𝒜 p → b ∈ 𝒜 q → a * b = (p * q).negOnePow • (b * a))
    (ψ : DGAlgHom hA (isDGAlgebra_zero hA.cohomologyGrading))
    (hψ : ∀ z (hz : z ∈ hA.cycles), ψ z = Ideal.Quotient.mk hA.boundaries.asIdeal ⟨z, hz⟩) :
    hA.IsStrictCommFormal := by
  rw [isStrictCommFormal_def]
  refine ⟨DGAlgCat.of R hA, hcomm, DGAlgHom.id hA, ψ, ?_,
    ψ.bijective_cohomologyMap_of_apply_eq_mk hψ⟩
  rw [DGAlgHom.cohomologyMap_id]
  exact Function.bijective_id

end TauCeti.IsDGAlgebra
