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

Restriction along a graded algebra isomorphism preserves generation in a prescribed
degree and projectivity. Hence the existence of a linear resolution is invariant
without any assumption on degree zero.
-/

public section

namespace AlgEquiv

open CategoryTheory TauCeti TauCeti.GradedModuleCat

universe uk uA uB v
variable {k : Type uk} {A : Type uA} {B : Type uB}
    [CommRing k] [Ring A] [Ring B] [Algebra k A] [Algebra k B]
    {𝒜 : ℤ → Submodule k A} {ℬ : ℤ → Submodule k B}

variable (e : A ≃ₐ[k] B) (he : ∀ ⦃i : ℤ⦄ ⦃a : A⦄, e a ∈ ℬ i ↔ a ∈ 𝒜 i)
    {M : GradedModuleCat.{v} ℬ} {N : GradedModuleCat.{v} 𝒜}

/-- A linear projective resolution yields one of any module isomorphic to the
restriction of its target along a graded algebra isomorphism. -/
theorem exists_isLinear_of_restrictScalars
    (i : restrictScalarsObj e.toAlgHom (map_mem_of_algEquiv he) M ≅ N)
    {r : GradedProjectiveResolution.{uk, uB, v, v} ℬ M.grading} (h : r.IsLinear) :
    ∃ s : GradedProjectiveResolution.{uk, uA, v, v} 𝒜 N.grading, s.IsLinear := by
  let F := GradedModuleCat.restrictScalars e.toAlgHom (map_mem_of_algEquiv he)
  let t (n : ℕ) := F.obj (r.termObj n)
  let d (n : ℕ) : t (n + 1) ⟶ t n := F.map (r.differential n)
  let ε : t 0 ⟶ N := F.map r.augmentation ≫ i.hom
  have hd (n : ℕ) : ⇑(d n).hom = ⇑(r.d n) := by
    funext x
    refine (restrictScalars_map_hom_apply e.toAlgHom (map_mem_of_algEquiv he)
      (r.differential n) x).trans ?_
    rw [GradedProjectiveResolution.differential, hom_ofHom]
  have hε : ⇑ε.hom = i.hom.hom ∘ r.π := by
    funext x
    refine (LinearMap.congr_fun (GradedModuleCat.hom_comp (F.map r.augmentation) i.hom) x).trans ?_
    refine congrArg i.hom.hom ((restrictScalars_map_hom_apply e.toAlgHom
      (map_mem_of_algEquiv he) r.augmentation x).trans ?_)
    rw [GradedProjectiveResolution.augmentation, hom_ofHom]
  let s : GradedProjectiveResolution.{uk, uA, v, v} 𝒜 N.grading := {
    X n := t n
    grading n := (t n).grading
    projective n := (projective_restrictScalarsObj_iff e he (r.termObj n)).mpr (r.projective n)
    d n := (d n).hom
    «π» := ε.hom
    isHomogeneous_d n := (d n).isHomogeneous
    isHomogeneous_π := ε.isHomogeneous
    surjective_π := by
      rw [hε]
      exact ((epi_iff_surjective i.hom).mp inferInstance).comp r.surjective_π
    exact_d_π := by
      rw [hd, hε]
      exact r.exact_d_π.comp_injective _ ((mono_iff_injective i.hom).mp inferInstance)
        (map_zero i.hom.hom)
    exact_d_d n := by
      rw [hd, hd]
      exact r.exact_d_d n }
  refine ⟨s, GradedProjectiveResolution.isLinear_iff.mpr fun n ↦ ?_⟩
  exact e.toAlgHom.isGeneratedInDegree_restrictScalarsObj (map_mem_of_algEquiv he)
    e.surjective (r.termObj n) (GradedProjectiveResolution.isLinear_iff.mp h n)

/-- Linear resolvability is invariant under a graded algebra isomorphism. -/
theorem exists_isLinear_restrictScalars_iff
    (i : restrictScalarsObj e.toAlgHom (map_mem_of_algEquiv he) M ≅ N) :
    (∃ r : GradedProjectiveResolution.{uk, uB, v, v} ℬ M.grading, r.IsLinear) ↔
      ∃ s : GradedProjectiveResolution.{uk, uA, v, v} 𝒜 N.grading, s.IsLinear := by
  constructor
  · rintro ⟨r, hr⟩
    exact e.exists_isLinear_of_restrictScalars he i hr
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
    exact e.symm.exists_isLinear_of_restrictScalars h' j hs

end AlgEquiv
