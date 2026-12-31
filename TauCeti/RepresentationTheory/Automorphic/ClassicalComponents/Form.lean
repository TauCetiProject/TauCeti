/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Automorphic.ClassicalComponents.Action
public import TauCeti.RepresentationTheory.Automorphic.ClassicalComponents.Growth
public import TauCeti.RepresentationTheory.Automorphic.ClassicalForm
public import TauCeti.RepresentationTheory.Automorphic.Form

/-!
# Classical and adelic automorphic forms

Let `G` be a Lie group and `D` a topological group. This file compares automorphic forms on
`G × D` with classical automorphic forms on `G` (`TauCeti.IsClassicalAutomorphicForm`).

Let `Γ` be a subgroup of `G × D`, for instance the rational points on the diagonal of the adelic
points, let `J` be an open subgroup of `D`, and let the finite family `t` represent the double
cosets of `D` by the projection of `Γ` and by `J`. Assume that `Γ` has polynomial reduction
(`TauCeti.HasPolynomialReduction`) and that the height satisfies `h (x, 1) ≤ C * h (x, u)` for
`u ∈ J`. The last condition holds if `J` is compact, by
`TauCeti.GroupHeight.exists_forall_mem_mk_one_le`. Then `f ↦ (x ↦ f (x, t i))_i` identifies
the automorphic forms of level `J` for `Γ` with the families of classical automorphic forms for the
arithmetic groups of the representatives. The height on `G` is the restriction of the height on
`G × D`.

A classical component of an automorphic form is always a classical automorphic form. Finiteness of
the number of double cosets, polynomial reduction and the condition on the level are needed for the
converse.

## Main definitions

* `TauCeti.adelicSmoothFunctions.classicalAutomorphicEquiv`: the equivalence.

## Main results

* `TauCeti.adelicSmoothFunctions.IsAutomorphicForm.slice`: the components of an automorphic form
  are classical automorphic forms.
* `TauCeti.adelicSmoothFunctions.isAutomorphicForm_iff_forall_slice`: a function is an automorphic
  form exactly when all its components are classical automorphic forms.
* `TauCeti.adelicSmoothFunctions.isAutomorphicForm_iff_forall_slice_of_isCompact`: the same for a
  function of any level, if polynomial reduction holds for one compact level.
* `TauCeti.adelicSmoothFunctions.classicalAutomorphicEquiv_mul_mul`: a change of representatives
  acts on the components by left translation. By
  `TauCeti.map_smoothLeftTranslate_classicalAutomorphicForms` this carries the forms for `Δ` onto
  those for `g Δ g⁻¹`.

## References

* A. Borel and H. Jacquet, *Automorphic forms and automorphic representations*,
  Proc. Sympos. Pure Math. 33, Part 1 (1979), §4.3, p. 195.
-/

public section

noncomputable section

open scoped ContDiff Manifold

namespace TauCeti

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

namespace adelicSmoothFunctions

variable {D : Type*} [Group D] [TopologicalSpace D] [ContinuousConstSMul (ConjAct D) D]
  {ι : Type*} {Γ : Subgroup (G × D)} {K : Subgroup G} {h : GroupHeight (G × D)} {J : Subgroup D}
  {t : ι → D} {f : adelicSmoothFunctions I G D}

/-- **The components of an automorphic form are classical automorphic forms** for the arithmetic
groups of the representatives. -/
theorem IsAutomorphicForm.slice (hf : IsAutomorphicForm Γ K h f) (hJ : f.val ∈ level I G J)
    (d : D) : IsClassicalAutomorphicForm (componentSubgroup Γ J d) K h.restrictFst
      (slice I G d f) :=
  ⟨slice_mem_smoothLeftInvariant (mem_leftInvariantLevel_iff.mpr ⟨hf.left, hJ⟩) d,
    isGFinite_slice K.subtype hf.compactFinite d, isCenterFinite_slice hf.centerFinite d,
    hasModerateGrowth_slice hf.growth d⟩

/-- **Automorphic forms are the functions with classical automorphic components.** Assume
polynomial reduction with a finite family `t`, which then meets every double coset, and that the
height of `(x, u)` bounds that of `(x, 1)` for `u ∈ J`, as it does for a compact level. A left
invariant function of level `J` is an automorphic form exactly when each component
`x ↦ f (x, t i)` is a classical automorphic form. -/
theorem isAutomorphicForm_iff_forall_slice [Finite ι] (hΓ : HasPolynomialReduction h Γ J t)
    (hJ : ∃ C, ∀ x, ∀ u ∈ J, h (x, 1) ≤ C * h (x, u))
    (hf : f ∈ leftInvariantLevel I Γ J) :
    IsAutomorphicForm Γ K h f ↔ ∀ i,
      IsClassicalAutomorphicForm (componentSubgroup Γ J (t i)) K h.restrictFst
        (adelicSmoothFunctions.slice I G (t i) f) :=
  have hf' := mem_leftInvariantLevel_iff.mp hf
  ⟨fun H i ↦ H.slice hf'.2 (t i), fun H ↦ ⟨hf'.1,
    (isGFinite_iff_forall_slice K.subtype hΓ.exists_mul_mul_eq hf).mpr fun i ↦ (H i).compactFinite,
    (isCenterFinite_iff_forall_slice hΓ.exists_mul_mul_eq hf).mpr fun i ↦ (H i).centerFinite,
    (hasModerateGrowth_iff_forall_slice hΓ hJ hf).mpr fun i ↦ (H i).growth⟩⟩

/-- **Automorphic forms of any level are the functions with classical automorphic components.**
Assume polynomial reduction for one compact level `J` with a finite family `t`. Let `U` be any
subgroup of `D`, not necessarily open or compact, and let the family `s`, finite or not, meet every
double coset of `U`. A left invariant function of level `U` is an automorphic form exactly when each
component `x ↦ f (x, s k)` is a classical automorphic form. -/
theorem isAutomorphicForm_iff_forall_slice_of_isCompact [ContinuousConstSMul D D] [Finite ι]
    (hΓ : HasPolynomialReduction h Γ J t) (hJ : IsCompact (J : Set D)) {κ : Type*}
    {U : Subgroup D} {s : κ → D} (hs : ∀ d, ∃ k, ∃ γ ∈ Γ, ∃ u ∈ U, γ.2 * s k * u = d)
    (hf : f ∈ leftInvariantLevel I Γ U) :
    IsAutomorphicForm Γ K h f ↔ ∀ k,
      IsClassicalAutomorphicForm (componentSubgroup Γ U (s k)) K h.restrictFst
        (adelicSmoothFunctions.slice I G (s k) f) := by
  obtain ⟨hf₁, hf₂⟩ := mem_leftInvariantLevel_iff.mp hf
  refine ⟨fun H k ↦ H.slice hf₂ (s k), fun H ↦ ?_⟩
  -- The function has some open level `V`, so it also has the level `J ⊓ V`.
  obtain ⟨V, hV⟩ := mem_iff.mp f.property
  have hfV : f ∈ leftInvariantLevel I Γ (J ⊓ V.toSubgroup) :=
    mem_leftInvariantLevel_iff.mpr ⟨hf₁, level_antitone inf_le_right hV⟩
  obtain ⟨F, -, hF⟩ := hΓ.exists_finset_inf hJ V.isOpen
  obtain ⟨C, hC⟩ := h.exists_forall_mem_mk_one_le hJ
  refine (isAutomorphicForm_iff_forall_slice hF ⟨C, fun x u hu ↦ hC x u hu.1⟩ hfV).mpr fun q ↦ ?_
  -- The component at `t i * s'` is a left translate of the component at some `s k`.
  obtain ⟨k, γ, hγ, u, hu, hd⟩ := hs (t q.1 * q.2)
  have hq := (H k).smoothLeftTranslate h.restrictFst.nonneg γ.1
    (h.restrictFst.hasModerateGrowth_self_comp_mul_left γ.1⁻¹)
  rw [← slice_mul_mul hf hγ (s k) hu, hd] at hq
  exact { hq with left := slice_mem_smoothLeftInvariant hfV _ }

variable [Finite ι] (hJ : IsOpen (J : Set D))
  (hJ' : ∃ C, ∀ x, ∀ u ∈ J, h (x, 1) ≤ C * h (x, u)) (ht : IsComponentSystem Γ J t)
  (hΓ : HasPolynomialReduction h Γ J t)

variable (K) in
/-- **Classical and adelic automorphic forms.** Let the open level `J` have finitely many double
cosets and polynomial reduction, and let the height of `(x, u)` bound that of `(x, 1)` for `u ∈ J`,
as it does for a compact level. Then `f ↦ (x ↦ f (x, t i))_i` identifies the automorphic forms of
level `J` with the families of classical automorphic forms for the arithmetic groups of the
representatives `t i`. It is the restriction of `TauCeti.adelicSmoothFunctions.classicalEquiv`. -/
def classicalAutomorphicEquiv :
    ↥(automorphicForms I Γ K h.one_le ⊓ leftInvariantLevel I Γ J) ≃ₗ[ℂ]
      ((i : ι) → classicalAutomorphicForms I (componentSubgroup Γ J (t i)) K
        h.restrictFst.one_le) where
  toFun f i := ⟨slice I G (t i) f, mem_classicalAutomorphicForms.mpr <|
    (mem_automorphicForms.mp f.property.1).slice (mem_leftInvariantLevel_iff.mp f.property.2).2
      (t i)⟩
  map_add' f g := funext fun i ↦ Subtype.ext (map_add (slice I G (t i)) f.val g.val)
  map_smul' c f := funext fun i ↦ Subtype.ext (map_smul (slice I G (t i)) c f.val)
  invFun m :=
    let F := (classicalEquiv I Γ J t hJ ht).symm fun i ↦
      ⟨m i, (mem_classicalAutomorphicForms.mp (m i).property).left⟩
    ⟨F, mem_automorphicForms.mpr <|
      (isAutomorphicForm_iff_forall_slice hΓ hJ' F.property).mpr fun i ↦ by
        rw [slice_classicalEquiv_symm]; exact mem_classicalAutomorphicForms.mp (m i).property,
      F.property⟩
  left_inv f := Subtype.ext <| eq_of_forall_slice_eq ht.exists_mul_mul_eq
    ((classicalEquiv I Γ J t hJ ht).symm _).property f.property.2
      fun i ↦ slice_classicalEquiv_symm hJ ht _ i
  right_inv m := funext fun i ↦ Subtype.ext (slice_classicalEquiv_symm hJ ht _ i)

@[simp]
theorem coe_classicalAutomorphicEquiv_apply
    (f : ↥(automorphicForms I Γ K h.one_le ⊓ leftInvariantLevel I Γ J)) (i : ι) :
    (classicalAutomorphicEquiv K hJ hJ' ht hΓ f i : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯) =
      slice I G (t i) f :=
  (rfl)

/-- The form with components `m` is the function that `TauCeti.adelicSmoothFunctions.classicalEquiv`
glues from `m`. Its values are given by
`TauCeti.adelicSmoothFunctions.classicalEquiv_symm_apply`. -/
theorem coe_classicalAutomorphicEquiv_symm_apply
    (m : (i : ι) → classicalAutomorphicForms I (componentSubgroup Γ J (t i)) K
      h.restrictFst.one_le) :
    ((classicalAutomorphicEquiv K hJ hJ' ht hΓ).symm m : adelicSmoothFunctions I G D) =
      (classicalEquiv I Γ J t hJ ht).symm fun i ↦
        ⟨m i, (mem_classicalAutomorphicForms.mp (m i).property).left⟩ :=
  (rfl)

/-- The components of the form glued from `m` are the `m i`. -/
@[simp]
theorem slice_classicalAutomorphicEquiv_symm
    (m : (i : ι) → classicalAutomorphicForms I (componentSubgroup Γ J (t i)) K
      h.restrictFst.one_le) (i : ι) :
    slice I G (t i) ((classicalAutomorphicEquiv K hJ hJ' ht hΓ).symm m) = m i := by
  rw [← coe_classicalAutomorphicEquiv_apply hJ hJ' ht hΓ, LinearEquiv.apply_symm_apply]

/-- **Change of representatives.** Replacing each `t i` by `(γ i).2 * t i * u i` translates the
`i`-th component by `(γ i).1` on the left. -/
theorem classicalAutomorphicEquiv_mul_mul
    (f : ↥(automorphicForms I Γ K h.one_le ⊓ leftInvariantLevel I Γ J)) {γ : ι → G × D}
    (hγ : ∀ i, γ i ∈ Γ) {u : ι → D} (hu : ∀ i, u i ∈ J) (i : ι) :
    (classicalAutomorphicEquiv K hJ hJ' (ht.mul_mul hγ hu) (hΓ.mul_mul hγ hu) f i :
        C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯) =
      smoothLeftTranslate I G (γ i).1 (classicalAutomorphicEquiv K hJ hJ' ht hΓ f i) := by
  simp only [coe_classicalAutomorphicEquiv_apply, slice_mul_mul f.property.2 (hγ i) (t i) (hu i)]

end adelicSmoothFunctions

end TauCeti
