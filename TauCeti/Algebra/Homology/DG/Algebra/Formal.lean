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
use commutative coefficient rings; equivalence with zigzags, reverse transport, tensor products
and minimal-model criteria are not included here.
-/

public section

namespace TauCeti.IsDGAlgebra

universe u r
variable {R : Type r} [CommRing R] {A B : Type u} [Ring A] [Algebra R A]
  [Ring B] [Algebra R B] {𝒜 : ℤ → Submodule R A} {ℬ : ℤ → Submodule R B}
  [GradedAlgebra 𝒜] [GradedAlgebra ℬ] {dA : A →ₗ[R] A} {dB : B →ₗ[R] B}

/-- Formality by a span of strict quasi-isomorphisms from a graded-commutative DG algebra. -/
def IsFormal (hA : IsDGAlgebra 𝒜 dA) : Prop :=
  ∃ M : DGAlgCat.{u} R,
    (∀ {p q : ℤ} {a b : M}, a ∈ M.grading p → b ∈ M.grading q →
      a * b = (p * q).negOnePow • (b * a)) ∧
    ∃ f : DGAlgHom M.isDGAlgebra hA,
    ∃ g : DGAlgHom M.isDGAlgebra (isDGAlgebra_zero hA.cohomologyGrading),
      Function.Bijective f.cohomologyMap ∧ Function.Bijective g.cohomologyMap

/-- The strict graded-commutative span characterization of formality. -/
theorem isFormal_def (hA : IsDGAlgebra 𝒜 dA) :
    hA.IsFormal ↔ ∃ M : DGAlgCat.{u} R,
      (∀ {p q : ℤ} {a b : M}, a ∈ M.grading p → b ∈ M.grading q →
        a * b = (p * q).negOnePow • (b * a)) ∧
      ∃ f : DGAlgHom M.isDGAlgebra hA,
      ∃ g : DGAlgHom M.isDGAlgebra (isDGAlgebra_zero hA.cohomologyGrading),
        Function.Bijective f.cohomologyMap ∧ Function.Bijective g.cohomologyMap := by
  simp only [IsFormal]

/-- A quasi-isomorphism carries a formal DG algebra to a formal DG algebra. -/
theorem IsFormal.map {hA : IsDGAlgebra 𝒜 dA} {hB : IsDGAlgebra ℬ dB}
    (h : hA.IsFormal) (f : DGAlgHom hA hB) (hf : Function.Bijective f.cohomologyMap) :
    hB.IsFormal := by
  rw [isFormal_def] at h ⊢
  obtain ⟨M, hM, a, b, ha, hb⟩ := h
  let fH : DGAlgHom (isDGAlgebra_zero hA.cohomologyGrading)
      (isDGAlgebra_zero hB.cohomologyGrading) :=
    { toGradedAlgHom := f.cohomologyMap
      map_d' _ := (map_zero f.cohomologyMap).symm }
  refine ⟨M, hM, f.comp a, fH.comp b, ?_, ?_⟩
  · rw [DGAlgHom.cohomologyMap_comp]
    exact hf.comp ha
  · rw [DGAlgHom.cohomologyMap_comp]
    exact (fH.bijective_cohomologyMap_of_bijective hf).comp hb

/-- A graded-commutative algebra with zero differential is formal. -/
theorem isFormal_zero (hcomm : ∀ {p q : ℤ} {a b : A}, a ∈ 𝒜 p → b ∈ 𝒜 q →
    a * b = (p * q).negOnePow • (b * a)) : (isDGAlgebra_zero 𝒜).IsFormal := by
  let e := algEquivCohomologyOfZero 𝒜
  let g : DGAlgHom (isDGAlgebra_zero 𝒜)
      (isDGAlgebra_zero (isDGAlgebra_zero 𝒜).cohomologyGrading) :=
    { toAlgHom := e.toAlgHom
      map_mem := by
        intro p a ha
        rw [← map_algEquivCohomologyOfZero_eq_cohomologyGrading 𝒜 p]
        exact Submodule.mem_map.2 ⟨a, ha, rfl⟩
      map_d' _ := (map_zero e.toAlgHom).symm }
  rw [isFormal_def]
  refine ⟨DGAlgCat.of R (isDGAlgebra_zero 𝒜), hcomm, DGAlgHom.id _, g, ?_, ?_⟩
  · apply (DGAlgHom.id _).bijective_cohomologyMap_of_bijective
    constructor
    · intro a b h
      simpa only [DGAlgHom.id_apply] using h
    · intro a
      exact ⟨a, DGAlgHom.id_apply _ a⟩
  · exact g.bijective_cohomologyMap_of_bijective e.bijective

end TauCeti.IsDGAlgebra
