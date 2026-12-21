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
use commutative coefficient rings. The second quasi-isomorphism may land in any graded algebra
with zero differential: through `H(M)`, such an algebra is isomorphic to the cohomology algebra.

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

/-- A DG algebra is strict commutative span formal as soon as some graded-commutative DG algebra
`M` maps by quasi-isomorphisms to it and to some graded algebra `C` with zero differential, not
necessarily its cohomology algebra `H(A)`. -/
theorem isStrictCommFormal_of_bijective_cohomologyMap {hA : IsDGAlgebra 𝒜 dA}
    {M : Type u} [Ring M] [Algebra R M] {ℳ : ℤ → Submodule R M} [GradedAlgebra ℳ]
    {dM : M →ₗ[R] M} {hM : IsDGAlgebra ℳ dM}
    (hcomm : ∀ {p q : ℤ} {a b : M}, a ∈ ℳ p → b ∈ ℳ q → a * b = (p * q).negOnePow • (b * a))
    {C : Type*} [Ring C] [Algebra R C] {𝒞 : ℤ → Submodule R C} [GradedAlgebra 𝒞]
    (f : DGAlgHom hM hA) (hf : Function.Bijective f.cohomologyMap)
    (g : DGAlgHom hM (isDGAlgebra_zero 𝒞)) (hg : Function.Bijective g.cohomologyMap) :
    hA.IsStrictCommFormal := by
  have hgH : Function.Bijective g.cohomologyDGAlgHom := by
    rwa [DGAlgHom.coe_cohomologyDGAlgHom]
  have hfH : Function.Bijective f.cohomologyDGAlgHom := by
    rwa [DGAlgHom.coe_cohomologyDGAlgHom]
  -- The graded isomorphism `C ≅ H(C, 0) ≅ H(M) ≅ H(A)`, as a DG morphism with zero differentials.
  let φ := f.cohomologyDGAlgHom.comp
    ((g.cohomologyDGAlgHom.invOfBijective hgH).comp (dgAlgHomCohomologyOfZero 𝒞))
  have hφ : Function.Bijective φ := by
    rw [DGAlgHom.coe_comp, DGAlgHom.coe_comp, coe_dgAlgHomCohomologyOfZero]
    exact hfH.comp ((g.cohomologyDGAlgHom.bijective_invOfBijective hgH).comp
      (algEquivCohomologyOfZero 𝒞).bijective)
  rw [isStrictCommFormal_def]
  refine ⟨DGAlgCat.of R hM, hcomm, f, φ.comp g, hf, ?_⟩
  rw [DGAlgHom.cohomologyMap_comp]
  exact (φ.bijective_cohomologyMap_of_bijective hφ).comp hg

end TauCeti.IsDGAlgebra
