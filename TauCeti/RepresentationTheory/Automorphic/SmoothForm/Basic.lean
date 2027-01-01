/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Automorphic.UniformGrowth.Basic
public import TauCeti.RepresentationTheory.Smooth.Basic

/-!
# Smooth automorphic forms

Let `G` be the archimedean group, `D` the group of finite adelic points, `Γ` a subgroup of `G × D`,
for instance the rational points of a reductive group, and `H` a height on `G × D`. A *smooth
automorphic form* is a smooth function of finite level on `Γ \ (G × D)` which has uniform moderate
growth and is finite under the centre of the enveloping algebra of the complexified Lie algebra.

In contrast to an automorphic form (`TauCeti.adelicSmoothFunctions.IsAutomorphicForm`), it need not
be finite under a maximal compact subgroup of `G`. This is what makes the space
`smoothAutomorphicForms I H Γ` stable under right translation by the whole group `G × D`. Here the
growth condition is imposed on all derivatives with a common exponent, since for functions that are
not `K`-finite it does not follow from moderate growth of the function itself.

## Main definitions

* `TauCeti.adelicSmoothFunctions.smoothAutomorphicForms I H Γ`: the space of smooth automorphic
  forms.
* `TauCeti.adelicSmoothFunctions.smoothAutomorphicFormsLieSubmodule I H Γ`: the same space as a
  module over the complexified Lie algebra.
* `TauCeti.adelicSmoothFunctions.smoothAutomorphicFormsSubrepresentation I H Γ`: the same space as
  a representation of `G × D` by right translation. Its restriction to `D` is a smooth
  representation, so that the Hecke algebra of `D` acts on it.

## Main results

* `TauCeti.adelicSmoothFunctions.smoothAutomorphicForms_congr`: polynomially equivalent heights
  define the same smooth automorphic forms.
* `TauCeti.adelicSmoothFunctions.algebraMap_mem_smoothAutomorphicForms`: constants are smooth
  automorphic forms.

## References

* R. Beuzart-Plessis, P.-H. Chaudouard and M. Zydor, arXiv:2007.05601, §2.7.1, p. 23.
* J. Bernstein, B. Krötz, *Smooth Fréchet globalizations of Harish-Chandra modules*,
  arXiv:0812.1684v3, Theorem 10.6, p. 45.
-/

public section

noncomputable section

open scoped ContDiff Manifold TensorProduct

namespace TauCeti.adelicSmoothFunctions

open TauCeti.UniversalEnvelopingAlgebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ E M}
  {G : Type*} [TopologicalSpace G] [ChartedSpace M G] [Group G] [LieGroup I ∞ G]
  {D : Type*} [Group D] [TopologicalSpace D]
  {H H' : G × D → ℝ} {Γ Γ' : Subgroup (G × D)} {f : adelicSmoothFunctions I G D}

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance 100] LieRing.ofAssociativeRing

variable (I H Γ) in
/-- The space of **smooth automorphic forms**: the left `Γ`-invariant functions on `G × D` of
uniform moderate growth which are finite under the centre of the enveloping algebra. Finiteness
under a compact subgroup of `G` is not required. -/
def smoothAutomorphicForms : Submodule ℂ (adelicSmoothFunctions I G D) :=
  uniformModerateGrowth I H Γ ⊓
    (centerFiniteSubmodule ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G) (adelicSmoothFunctions I G D)).toSubmodule

@[simp]
theorem mem_smoothAutomorphicForms :
    f ∈ smoothAutomorphicForms I H Γ ↔
      f ∈ uniformModerateGrowth I H Γ ∧ IsCenterFinite ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G) f := by
  rw [smoothAutomorphicForms, Submodule.mem_inf, LieSubmodule.mem_toSubmodule,
    mem_centerFiniteSubmodule]

theorem smoothAutomorphicForms_le_uniformModerateGrowth :
    smoothAutomorphicForms I H Γ ≤ uniformModerateGrowth I H Γ :=
  inf_le_left

theorem smoothAutomorphicForms_le_leftInvariant :
    smoothAutomorphicForms I H Γ ≤ leftInvariant I Γ :=
  fun _ hf ↦ (mem_uniformModerateGrowth_iff_mem_iSup.1 (mem_smoothAutomorphicForms.1 hf).1).1

/-- Constants are smooth automorphic forms. -/
theorem algebraMap_mem_smoothAutomorphicForms (c : ℂ) :
    algebraMap ℂ (adelicSmoothFunctions I G D) c ∈ smoothAutomorphicForms I H Γ :=
  mem_smoothAutomorphicForms.2 ⟨algebraMap_mem_uniformModerateGrowth c, isCenterFinite_algebraMap c⟩

/-- A smooth automorphic form for `Γ` is one for every subgroup of `Γ`. -/
theorem smoothAutomorphicForms_anti (hΓ : Γ' ≤ Γ) :
    smoothAutomorphicForms I H Γ ≤ smoothAutomorphicForms I H Γ' := fun _ hf ↦ by
  rw [mem_smoothAutomorphicForms, mem_uniformModerateGrowth_iff_mem_iSup] at hf ⊢
  exact ⟨⟨leftInvariant_antitone hΓ hf.1.1, hf.1.2⟩, hf.2⟩

/-- If `H` is polynomially bounded by `H'`, a smooth automorphic form with respect to `H` is one
with respect to `H'`. -/
theorem smoothAutomorphicForms_le_of_hasModerateGrowth (hH : ∀ x, 1 ≤ H x)
    (h : HasModerateGrowth H' H) : smoothAutomorphicForms I H Γ ≤ smoothAutomorphicForms I H' Γ :=
  inf_le_inf_right _ (uniformModerateGrowth_le_of_hasModerateGrowth hH h)

/-- **Polynomially equivalent heights define the same smooth automorphic forms.** -/
theorem smoothAutomorphicForms_congr (hH : ∀ x, 1 ≤ H x) (hH' : ∀ x, 1 ≤ H' x)
    (h : HasModerateGrowth H' H) (h' : HasModerateGrowth H H') :
    smoothAutomorphicForms I H Γ = smoothAutomorphicForms I H' Γ :=
  le_antisymm (smoothAutomorphicForms_le_of_hasModerateGrowth hH h)
    (smoothAutomorphicForms_le_of_hasModerateGrowth hH' h')

/-- A smooth automorphic form has moderate growth. -/
theorem hasModerateGrowth_of_mem_smoothAutomorphicForms (hH : ∀ x, 1 ≤ H x)
    (hf : f ∈ smoothAutomorphicForms I H Γ) : HasModerateGrowth H f.val := by
  simpa using hasModerateGrowth_representation_of_mem_uniformModerateGrowth hH
    (mem_smoothAutomorphicForms.1 hf).1 1

/-! ### The derived action -/

/-- The enveloping algebra preserves smooth automorphic forms. -/
theorem representation_mem_smoothAutomorphicForms (hf : f ∈ smoothAutomorphicForms I H Γ)
    (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G)) :
    representation ℂ _ (adelicSmoothFunctions I G D) u f ∈ smoothAutomorphicForms I H Γ :=
  have ⟨hN, hZ⟩ := mem_smoothAutomorphicForms.1 hf
  mem_smoothAutomorphicForms.2 ⟨representation_mem_uniformModerateGrowth hN u, hZ.representation u⟩

variable (I H Γ) in
/-- The smooth automorphic forms as a module over the complexified Lie algebra. -/
def smoothAutomorphicFormsLieSubmodule :
    LieSubmodule ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G) (adelicSmoothFunctions I G D) where
  toSubmodule := smoothAutomorphicForms I H Γ
  lie_mem {X _} hf := by
    rw [← representation_ι_apply ℂ]
    exact representation_mem_smoothAutomorphicForms hf _

@[simp]
theorem mem_smoothAutomorphicFormsLieSubmodule :
    f ∈ smoothAutomorphicFormsLieSubmodule I H Γ ↔ f ∈ smoothAutomorphicForms I H Γ :=
  Iff.rfl

@[simp]
theorem smoothAutomorphicFormsLieSubmodule_toSubmodule :
    (smoothAutomorphicFormsLieSubmodule I H Γ).toSubmodule = smoothAutomorphicForms I H Γ :=
  (rfl)

/-! ### Right translation -/

section Translation

variable [ContinuousConstSMul (ConjAct D) D]

/-- **Right translation by `y` preserves smooth automorphic forms** if `1 ≤ H` and the translate of
`H` by `y` is polynomially bounded by `H`, for instance if `H` is a height. -/
theorem rightTranslate_mem_smoothAutomorphicForms (hH : ∀ x, 1 ≤ H x) (y : G × D)
    (hy : HasModerateGrowth H fun x ↦ H (x * y)) (hf : f ∈ smoothAutomorphicForms I H Γ) :
    rightTranslate I G D y f ∈ smoothAutomorphicForms I H Γ :=
  have ⟨hN, hZ⟩ := mem_smoothAutomorphicForms.1 hf
  mem_smoothAutomorphicForms.2
    ⟨rightTranslate_mem_uniformModerateGrowth hH y hy hN, isCenterFinite_rightTranslate hZ y⟩

/-- Right translation by an element `t` of `D` preserves smooth automorphic forms, under the
conditions of `rightTranslate_mem_smoothAutomorphicForms`. -/
theorem finiteRightTranslate_mem_smoothAutomorphicForms (hH : ∀ x, 1 ≤ H x) {t : D}
    (ht : HasModerateGrowth H fun x ↦ H (x * (1, t))) (hf : f ∈ smoothAutomorphicForms I H Γ) :
    finiteRightTranslate I G D t f ∈ smoothAutomorphicForms I H Γ := by
  simpa using rightTranslate_mem_smoothAutomorphicForms hH (1, t) ht hf

variable (I) in
/-- **The representation of `G × D` on the smooth automorphic forms by right translation.** -/
def smoothAutomorphicFormsSubrepresentation (H : GroupHeight (G × D)) (Γ : Subgroup (G × D)) :
    Subrepresentation (rightTranslate I G D) where
  toSubmodule := smoothAutomorphicForms I H Γ
  apply_mem_toSubmodule y _ hf := rightTranslate_mem_smoothAutomorphicForms H.one_le y
    ((HasModerateGrowth.iff_isBigO H.nonneg).2
      ⟨1, zero_le_one, by simpa using H.isBigO_rpow_comp_mul_right 1 y⟩) hf

@[simp]
theorem mem_smoothAutomorphicFormsSubrepresentation {H : GroupHeight (G × D)} :
    f ∈ smoothAutomorphicFormsSubrepresentation I H Γ ↔ f ∈ smoothAutomorphicForms I H Γ :=
  Iff.rfl

@[simp]
theorem smoothAutomorphicFormsSubrepresentation_toSubmodule (H : GroupHeight (G × D)) :
    (smoothAutomorphicFormsSubrepresentation I H Γ).toSubmodule = smoothAutomorphicForms I H Γ :=
  (rfl)

/-- The additive group of smooth automorphic forms, as the carrier of the representation. It is
declared because the search for it otherwise times out in statements about this representation. -/
instance instAddCommGroupSmoothAutomorphicFormsSubrepresentation (H : GroupHeight (G × D)) :
    AddCommGroup (smoothAutomorphicFormsSubrepresentation I H Γ).toSubmodule :=
  Submodule.addCommGroup _

/-- **The finite adelic group acts smoothly on the smooth automorphic forms**: every vector has an
open stabilizer. -/
instance isSmooth_smoothAutomorphicFormsSubrepresentation_comp_inr [SeparatelyContinuousMul D]
    (H : GroupHeight (G × D)) : Representation.IsSmooth
      ((smoothAutomorphicFormsSubrepresentation I H Γ).toRepresentation.comp
        (MonoidHom.inr G D)) :=
  have h : (rightTranslate I G D).comp (MonoidHom.inr G D) = finiteRightTranslate I G D :=
    MonoidHom.ext rightTranslate_one_mk
  have : Representation.IsSmooth ((rightTranslate I G D).comp (MonoidHom.inr G D)) :=
    h ▸ inferInstance
  -- the representation on the restricted subrepresentation is the restricted representation, by
  -- `Subrepresentation.toRepresentation_res`
  inferInstanceAs (Representation.IsSmooth
    ((smoothAutomorphicFormsSubrepresentation I H Γ).res (MonoidHom.inr G D)).toRepresentation)

end Translation

end TauCeti.adelicSmoothFunctions
