/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.GradedModuleCat.Resolution
public import TauCeti.Algebra.Category.GradedModuleCat.RestrictScalars

/-!
# Transport of linear resolutions along graded algebra isomorphisms

Restriction along a surjection preserves generation in a prescribed degree. Along a
graded algebra isomorphism it also preserves projectivity. This gives invariance of
the existence of a linear resolution without any assumption on degree zero.
-/

public section

namespace TauCeti.GradedModuleCat

open CategoryTheory

universe uk uA uB v
variable {k : Type uk} {A : Type uA} {B : Type uB}
    [CommRing k] [Ring A] [Ring B] [Algebra k A] [Algebra k B]
    {𝒜 : ℤ → Submodule k A} {ℬ : ℤ → Submodule k B}

/-- Restriction along a surjection preserves generation in a specified degree. -/
theorem isGeneratedInDegree_restrictScalarsObj (f : A →ₐ[k] B)
    (hf : ∀ ⦃i : ℤ⦄ ⦃a : A⦄, a ∈ 𝒜 i → f a ∈ ℬ i) (hs : Function.Surjective f)
    (M : GradedModuleCat.{v} ℬ) {p : ℤ} (h : M.grading.IsGeneratedInDegree B p) :
    (restrictScalarsObj f hf M).grading.IsGeneratedInDegree A p := by
  rw [InternalGrading.isGeneratedInDegree_iff] at h ⊢
  intro x
  induction h x using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span hy
  | zero => exact Submodule.zero_mem _
  | add y z _ _ hy hz => exact Submodule.add_mem _ hy hz
  | smul b y _ hy =>
    obtain ⟨a, rfl⟩ := hs b
    rw [← restrictScalarsObj_smul_def f hf M]
    exact Submodule.smul_mem _ a hy

variable (e : A ≃ₐ[k] B) (he : ∀ ⦃i : ℤ⦄ ⦃a : A⦄, e a ∈ ℬ i ↔ a ∈ 𝒜 i)
    {M : GradedModuleCat.{v} ℬ} {N : GradedModuleCat.{v} 𝒜}

/-- A linear projective resolution yields one of any module isomorphic to the
restriction of its target along a graded algebra isomorphism. -/
theorem exists_isLinear_of_restrictScalars
    (i : restrictScalarsObj e.toAlgHom (map_mem_of_algEquiv he) M ≅ N)
    {r : GradedProjectiveResolution.{uk, uB, v, v} ℬ M.grading} (h : r.IsLinear) :
    ∃ s : GradedProjectiveResolution.{uk, uA, v, v} 𝒜 N.grading, s.IsLinear := by
  let F := restrictScalars e.toAlgHom (map_mem_of_algEquiv he)
  let t (n : ℕ) := F.obj (r.termObj n)
  let d (n : ℕ) : t (n + 1) ⟶ t n := F.map (r.differential n)
  let ε : t 0 ⟶ N := F.map r.augmentation ≫ i.hom
  have hi := (mono_iff_injective i.hom).mp inferInstance
  have hε : Function.Exact (d 0).hom ε.hom :=
    r.exact_d_π.comp_injective _ hi (map_zero i.hom.hom)
  let s : GradedProjectiveResolution.{uk, uA, v, v} 𝒜 N.grading := {
    X n := t n
    grading n := (t n).grading
    projective n := (projective_restrictScalarsObj_iff e he (r.termObj n)).mpr (r.projective n)
    d n := (d n).hom
    «π» := ε.hom
    isHomogeneous_d n := (d n).isHomogeneous
    isHomogeneous_π := ε.isHomogeneous
    surjective_π := ((epi_iff_surjective i.hom).mp inferInstance).comp r.surjective_π
    exact_d_π := hε
    exact_d_d := r.exact_d_d }
  refine ⟨s, GradedProjectiveResolution.isLinear_iff.mpr fun n ↦ ?_⟩
  exact isGeneratedInDegree_restrictScalarsObj e.toAlgHom (map_mem_of_algEquiv he)
    e.surjective (r.termObj n) (GradedProjectiveResolution.isLinear_iff.mp h n)

/-- Linear resolvability is invariant under a graded algebra isomorphism. -/
theorem exists_isLinear_restrictScalars_iff
    (i : restrictScalarsObj e.toAlgHom (map_mem_of_algEquiv he) M ≅ N) :
    (∃ r : GradedProjectiveResolution.{uk, uB, v, v} ℬ M.grading, r.IsLinear) ↔
      ∃ s : GradedProjectiveResolution.{uk, uA, v, v} 𝒜 N.grading, s.IsLinear := by
  constructor
  · rintro ⟨r, hr⟩
    exact exists_isLinear_of_restrictScalars e he i hr
  · rintro ⟨s, hs⟩
    have h' : ∀ ⦃j : ℤ⦄ ⦃b : B⦄, e.symm b ∈ 𝒜 j ↔ b ∈ ℬ j := by
      intro j b
      rw [← he, e.apply_symm_apply]
    have j : restrictScalarsObj e.symm.toAlgHom (map_mem_of_algEquiv h') N ≅ M := by
      let E := restrictScalarsEquivalenceOfAlgEquiv e he
      have i' : E.functor.obj M ≅ N := by
        simp only [E, restrictScalarsEquivalenceOfAlgEquiv_functor]
        exact i
      have j' := E.inverse.mapIso i'.symm ≪≫ E.unitIso.symm.app M
      simp only [E, restrictScalarsEquivalenceOfAlgEquiv_inverse] at j'
      exact j'
    exact exists_isLinear_of_restrictScalars e.symm h' j hs

end TauCeti.GradedModuleCat
