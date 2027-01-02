/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Automorphic.ClassicalComponents.Basic
public import TauCeti.RepresentationTheory.Automorphic.ClassicalComponents.Growth
public import TauCeti.RepresentationTheory.Automorphic.SmoothForm.Basic
public import TauCeti.RepresentationTheory.Automorphic.SmoothForm.Classical
import TauCeti.RepresentationTheory.Automorphic.ClassicalComponents.Action

/-!
# Classical and adelic smooth automorphic forms

Let `G` be a real Lie group, `D` a topological group, `Γ` a subgroup of `G × D`, `H` a height on
`G × D` and `J` an open subgroup of `D`. Let the finite family `t` represent the double cosets of
`D` by the projection of `Γ` and by `J`. This file compares the smooth automorphic forms of level
`J` for `Γ` with families of classical smooth automorphic forms on `G`, in the same way as
`TauCeti.adelicSmoothFunctions.classicalAutomorphicEquiv` does for automorphic forms.

The component `x ↦ f (x, t i)` of a smooth automorphic form is always a classical smooth automorphic
form for the arithmetic group of `t i`. The converse needs polynomial reduction
(`TauCeti.HasPolynomialReduction`) and a constant `C` with `H (x, 1) ≤ C * H (x, u)` for all `x` and
all `u ∈ J`. The second condition holds if `J` is compact, by
`TauCeti.GroupHeight.exists_forall_mem_mk_one_le`.

Passing to the components commutes with right translation by `G` and with the enveloping algebra, by
`TauCeti.adelicSmoothFunctions.slice_rightTranslate` and
`TauCeti.adelicSmoothFunctions.slice_representation`. An ideal of the centre of the enveloping
algebra annihilates a form exactly when it annihilates all components, by
`TauCeti.adelicSmoothFunctions.representation_eq_zero_iff_forall_slice`.

## Main definitions

* `TauCeti.adelicSmoothFunctions.classicalSmoothAutomorphicEquiv`: smooth automorphic forms of level
  `J` are families of classical smooth automorphic forms, under these two conditions on `J`.

## Main results

* `TauCeti.adelicSmoothFunctions.slice_mem_classicalSmoothAutomorphicForms`: the components of a
  smooth automorphic form.
* `TauCeti.adelicSmoothFunctions.mem_smoothAutomorphicForms_iff_forall_slice`: under the
  same two conditions, a left invariant function of level `J` is a smooth automorphic form exactly
  when its components at the `t i` are classical smooth automorphic forms.
* `TauCeti.adelicSmoothFunctions.mem_smoothAutomorphicForms_iff_forall_slice_of_isCompact`: the same
  for a function of any level, if polynomial reduction holds for one compact level and finitely many
  representatives.
* `TauCeti.adelicSmoothFunctions.classicalSmoothAutomorphicEquiv_mul_mul`: a change of
  representatives acts on the components by left translation.

## References

* A. Borel and H. Jacquet, *Automorphic forms and automorphic representations*,
  Proc. Sympos. Pure Math. 33, Part 1 (1979), §4.3, p. 195.
-/

public section

noncomputable section

open scoped ContDiff Manifold

namespace TauCeti.adelicSmoothFunctions

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ E M}
  {G : Type*} [TopologicalSpace G] [ChartedSpace M G] [Group G] [LieGroup I ∞ G]
  {D : Type*} [Group D] [TopologicalSpace D] {ι : Type*} {Γ : Subgroup (G × D)}
  {H : GroupHeight (G × D)} {J : Subgroup D} {t : ι → D} {f : adelicSmoothFunctions I G D}

/-- **The components of a smooth automorphic form are classical smooth automorphic forms** for the
arithmetic groups of the representatives. -/
theorem slice_mem_classicalSmoothAutomorphicForms (hf : f ∈ smoothAutomorphicForms I H Γ)
    (hJ : f.val ∈ level I G J) (d : D) :
    slice I G d f ∈
      classicalSmoothAutomorphicForms I (componentSubgroup Γ J d) H.restrictFst := by
  obtain ⟨hg, hZ⟩ := mem_smoothAutomorphicForms.1 hf
  obtain ⟨hΓ, N, hN⟩ := (mem_uniformModerateGrowth H.one_le).1 hg
  refine mem_classicalSmoothAutomorphicForms.2
    ⟨slice_mem_smoothLeftInvariant (mem_leftInvariantLevel_iff.2 ⟨hΓ, hJ⟩) d,
      isCenterFinite_slice hZ d, N, fun u ↦ ?_⟩
  rw [← slice_representation]
  exact isBigO_slice (mem_uniformGrowth.1 hN u) d

/-- **Smooth automorphic forms are the functions with classical smooth automorphic components.**
Assume polynomial reduction with a finite family `t`, which then meets every double coset, and that
the height of `(x, u)` bounds that of `(x, 1)` for `u ∈ J`, as it does for a compact level. A left
invariant function of level `J` is a smooth automorphic form exactly when each component
`x ↦ f (x, t i)` is a classical smooth automorphic form. -/
theorem mem_smoothAutomorphicForms_iff_forall_slice [Finite ι] (hΓ : HasPolynomialReduction H Γ J t)
    (hJ : ∃ C, ∀ x, ∀ u ∈ J, H (x, 1) ≤ C * H (x, u)) (hf : f ∈ leftInvariantLevel I Γ J) :
    f ∈ smoothAutomorphicForms I H Γ ↔ ∀ i, slice I G (t i) f ∈
      classicalSmoothAutomorphicForms I (componentSubgroup Γ J (t i)) H.restrictFst := by
  refine ⟨fun h i ↦ slice_mem_classicalSmoothAutomorphicForms h
    (mem_leftInvariantLevel_iff.1 hf).2 (t i), fun h ↦ mem_smoothAutomorphicForms.2 ⟨?_, ?_⟩⟩
  · exact (mem_uniformModerateGrowth_iff_forall_slice hΓ hJ hf).2 fun i ↦
      (mem_classicalSmoothAutomorphicForms.1 (h i)).growth
  · exact (isCenterFinite_iff_forall_slice hΓ.exists_mul_mul_eq hf).2 fun i ↦
      (mem_classicalSmoothAutomorphicForms.1 (h i)).centerFinite

/-- **Smooth automorphic forms of any level are the functions with classical smooth automorphic
components.** Assume polynomial reduction for one compact level `J` with a finite family `t`. Let
`U` be any subgroup of `D`, not necessarily open or compact, and let the family `s`, finite or not,
meet every double coset of `U`. A left invariant function of level `U` is a smooth automorphic form
exactly when each component `x ↦ f (x, s k)` is a classical smooth automorphic form. -/
theorem mem_smoothAutomorphicForms_iff_forall_slice_of_isCompact [ContinuousConstSMul D D]
    [Finite ι] (hΓ : HasPolynomialReduction H Γ J t) (hJ : IsCompact (J : Set D)) {κ : Type*}
    {U : Subgroup D} {s : κ → D} (hs : ∀ d, ∃ k, ∃ γ ∈ Γ, ∃ u ∈ U, γ.2 * s k * u = d)
    (hf : f ∈ leftInvariantLevel I Γ U) :
    f ∈ smoothAutomorphicForms I H Γ ↔ ∀ k, slice I G (s k) f ∈
      classicalSmoothAutomorphicForms I (componentSubgroup Γ U (s k)) H.restrictFst := by
  obtain ⟨hf₁, hf₂⟩ := mem_leftInvariantLevel_iff.1 hf
  refine ⟨fun h k ↦ slice_mem_classicalSmoothAutomorphicForms h hf₂ (s k), fun h ↦ ?_⟩
  obtain ⟨V, F, hF, hV, hfV⟩ := hΓ.exists_mem_leftInvariantLevel hJ hf₁
  refine (mem_smoothAutomorphicForms_iff_forall_slice hF hV hfV).2 fun q ↦ ?_
  obtain ⟨k, γ, -, hq⟩ := exists_slice_eq_smoothLeftTranslate hs hf (t q.1 * q.2)
  rw [hq, mem_classicalSmoothAutomorphicForms]
  refine { (mem_classicalSmoothAutomorphicForms.1 (h k)).smoothLeftTranslate γ.1 with left := ?_ }
  rw [← hq]
  exact slice_mem_smoothLeftInvariant hfV _

variable [Finite ι] (hJ : IsOpen (J : Set D))
  (hJ' : ∃ C, ∀ x, ∀ u ∈ J, H (x, 1) ≤ C * H (x, u)) (ht : IsComponentSystem Γ J t)
  (hΓ : HasPolynomialReduction H Γ J t)

/-- **Classical and adelic smooth automorphic forms.** Let the open level `J` have finitely many
double cosets and polynomial reduction, and let the height of `(x, u)` bound that of `(x, 1)` for
`u ∈ J`, as it does for a compact level. Then `f ↦ (x ↦ f (x, t i))_i` identifies the smooth
automorphic forms of level `J` with the families of classical smooth automorphic forms for the
arithmetic groups of the representatives `t i`. It is the restriction of
`TauCeti.adelicSmoothFunctions.classicalEquiv`. -/
def classicalSmoothAutomorphicEquiv :
    ↥(smoothAutomorphicForms I H Γ ⊓ leftInvariantLevel I Γ J) ≃ₗ[ℂ]
      ((i : ι) →
        classicalSmoothAutomorphicForms I (componentSubgroup Γ J (t i)) H.restrictFst) :=
  classicalEquivRestrict hJ ht
    (fun _ _ hm ↦ (mem_classicalSmoothAutomorphicForms.1 hm).left) fun _ hf ↦
      mem_smoothAutomorphicForms_iff_forall_slice hΓ hJ' hf

@[simp]
theorem coe_classicalSmoothAutomorphicEquiv_apply
    (f : ↥(smoothAutomorphicForms I H Γ ⊓ leftInvariantLevel I Γ J)) (i : ι) :
    (classicalSmoothAutomorphicEquiv hJ hJ' ht hΓ f i : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯) =
      slice I G (t i) f :=
  coe_classicalEquivRestrict_apply ..

/-- The form with components `m` is the function that `TauCeti.adelicSmoothFunctions.classicalEquiv`
glues from `m`. Its values are given by
`TauCeti.adelicSmoothFunctions.classicalEquiv_symm_apply`. -/
theorem coe_classicalSmoothAutomorphicEquiv_symm_apply
    (m : (i : ι) →
      classicalSmoothAutomorphicForms I (componentSubgroup Γ J (t i)) H.restrictFst) :
    ((classicalSmoothAutomorphicEquiv hJ hJ' ht hΓ).symm m : adelicSmoothFunctions I G D) =
      (classicalEquiv I Γ J t hJ ht).symm fun i ↦
        ⟨m i, (mem_classicalSmoothAutomorphicForms.1 (m i).property).left⟩ :=
  coe_classicalEquivRestrict_symm_apply ..

/-- The components of the form glued from `m` are the `m i`. -/
@[simp]
theorem slice_classicalSmoothAutomorphicEquiv_symm
    (m : (i : ι) →
      classicalSmoothAutomorphicForms I (componentSubgroup Γ J (t i)) H.restrictFst) (i : ι) :
    slice I G (t i) ((classicalSmoothAutomorphicEquiv hJ hJ' ht hΓ).symm m) = m i :=
  slice_classicalEquivRestrict_symm ..

/-- **Change of representatives.** Replacing each `t i` by `(γ i).2 * t i * u i` translates the
`i`-th component by `(γ i).1` on the left. -/
theorem classicalSmoothAutomorphicEquiv_mul_mul
    (f : ↥(smoothAutomorphicForms I H Γ ⊓ leftInvariantLevel I Γ J)) {γ : ι → G × D}
    (hγ : ∀ i, γ i ∈ Γ) {u : ι → D} (hu : ∀ i, u i ∈ J) (i : ι) :
    (classicalSmoothAutomorphicEquiv hJ hJ' (ht.mul_mul hγ hu) (hΓ.mul_mul hγ hu) f i :
        C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯) =
      smoothLeftTranslate I G (γ i).1 (classicalSmoothAutomorphicEquiv hJ hJ' ht hΓ f i) := by
  simp only [coe_classicalSmoothAutomorphicEquiv_apply,
    slice_mul_mul f.property.2 (hγ i) (t i) (hu i)]

end TauCeti.adelicSmoothFunctions
