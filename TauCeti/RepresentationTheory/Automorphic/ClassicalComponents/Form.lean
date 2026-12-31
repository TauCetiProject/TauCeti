/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Automorphic.ClassicalComponents.Action
public import TauCeti.RepresentationTheory.Automorphic.ClassicalComponents.Growth
public import TauCeti.RepresentationTheory.Automorphic.Form
import TauCeti.Algebra.Group.Subgroup.Pointwise

/-!
# Classical and adelic automorphic forms

Let `Δ` and `K` be subgroups of a Lie group `G`. A classical automorphic form for `Δ` is a smooth
function on `Δ \ G` that is finite under right translation by `K` and under the centre of the
enveloping algebra, and has moderate growth.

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

* `TauCeti.IsClassicalAutomorphicForm Δ K height f`: the conditions on a smooth function on `G`.
* `TauCeti.classicalAutomorphicForms I Δ K h`: the space of classical automorphic forms.
* `TauCeti.adelicSmoothFunctions.classicalAutomorphicEquiv`: the equivalence.

## Main results

* `TauCeti.adelicSmoothFunctions.IsAutomorphicForm.slice`: the components of an automorphic form
  are classical automorphic forms.
* `TauCeti.adelicSmoothFunctions.isAutomorphicForm_iff_forall_slice`: a function is an automorphic
  form exactly when all its components are classical automorphic forms.
* `TauCeti.adelicSmoothFunctions.isAutomorphicForm_iff_forall_slice_of_isCompact`: the same for a
  function of any level, if polynomial reduction holds for one compact level.
* `TauCeti.map_smoothLeftTranslate_classicalAutomorphicForms`: left translation by `g` carries the
  forms for `Δ` onto those for `g Δ g⁻¹`. By
  `TauCeti.adelicSmoothFunctions.classicalAutomorphicEquiv_mul_mul` this is the effect of a change
  of representatives.
* `TauCeti.map_smoothRightTranslate_classicalAutomorphicForms`: right translation by `a` carries the
  forms for `K` onto those for `a K a⁻¹`. In particular the normalizer of `K` acts on the space of
  forms, see `TauCeti.classicalAutomorphicFormsSubrepresentation`.

## References

* A. Borel and H. Jacquet, *Automorphic forms and automorphic representations*,
  Proc. Sympos. Pure Math. 33, Part 1 (1979), §§1.3 and 4.3, pp. 191 and 195.
-/

public section

noncomputable section

open scoped ContDiff Manifold TensorProduct Pointwise

namespace TauCeti

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

/-! ### Classical automorphic forms -/

section Classical

variable {Δ K : Subgroup G} {height H' : G → ℝ} {f g : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯}

variable (Δ K height) in
/-- The conditions for a smooth function on `G` to be a classical automorphic form for `Δ`. -/
structure IsClassicalAutomorphicForm (f : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯) : Prop where
  /-- Invariance under left multiplication by elements of `Δ`. -/
  left : f ∈ smoothLeftInvariant I Δ
  /-- The right translates by `K` span a finite-dimensional complex vector space. -/
  compactFinite : Representation.IsGFinite ((smoothRightTranslate I G).comp K.subtype) f
  /-- A cofinite ideal of the enveloping centre annihilates the function. -/
  centerFinite :
    UniversalEnvelopingAlgebra.IsCenterFinite ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G) f
  /-- For some real `C, r ≥ 0` and all `x`, we have `‖f x‖ ≤ C * height x ^ r`. -/
  growth : HasModerateGrowth height f

namespace IsClassicalAutomorphicForm

@[simp]
theorem zero : IsClassicalAutomorphicForm Δ K height (0 : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯) :=
  ⟨Submodule.zero_mem _, .zero, .zero, .zero⟩

/-- The constant one is a classical automorphic form for every `Δ`, `K` and height. -/
@[simp]
theorem one : IsClassicalAutomorphicForm Δ K height (1 : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯) where
  left := mem_smoothLeftInvariant_iff.mpr fun _ _ _ ↦ by simp
  compactFinite := .of_forall_apply_mem (W := ℂ ∙ 1) fun k ↦ by
    have h : ((smoothRightTranslate I G).comp K.subtype) k 1 = 1 := by ext; simp
    rw [h]
    exact Submodule.mem_span_singleton_self _
  centerFinite := by simpa using Lie.isCenterFinite_complexSmoothConstants (I := I) (G := G) 1
  growth := .const (1 : ℂ)

/-- Two forms for the same `Δ`, `K` and height can be added when the height is at least one. -/
theorem add (hf : IsClassicalAutomorphicForm Δ K height f)
    (hg : IsClassicalAutomorphicForm Δ K height g) (h : ∀ x, 1 ≤ height x) :
    IsClassicalAutomorphicForm Δ K height (f + g) :=
  ⟨Submodule.add_mem _ hf.left hg.left, hf.compactFinite.add hg.compactFinite,
    hf.centerFinite.add hg.centerFinite, hf.growth.add hg.growth h⟩

theorem smul (hf : IsClassicalAutomorphicForm Δ K height f) (c : ℂ) :
    IsClassicalAutomorphicForm Δ K height (c • f) :=
  ⟨Submodule.smul_mem _ c hf.left, hf.compactFinite.smul c, hf.centerFinite.smul c,
    (hf.growth.const_smul c).of_norm_le fun x ↦ by simp⟩

/-- Nonnegative heights that bound each other polynomially give the same classical automorphic
forms. -/
theorem height_change (h₀ : ∀ x, 0 ≤ height x) (h₀' : ∀ x, 0 ≤ H' x)
    (h₁ : HasModerateGrowth H' height) (h₂ : HasModerateGrowth height H') :
    IsClassicalAutomorphicForm Δ K height f ↔ IsClassicalAutomorphicForm Δ K H' f :=
  have e := HasModerateGrowth.height_change (f := f) h₀ h₀' h₁ h₂
  ⟨fun hf ↦ { hf with growth := e.mp hf.growth }, fun hf ↦ { hf with growth := e.mpr hf.growth }⟩

/-- A smaller group `Δ` has more classical automorphic forms. -/
theorem mono {Δ' : Subgroup G} (hf : IsClassicalAutomorphicForm Δ K height f) (h : Δ' ≤ Δ) :
    IsClassicalAutomorphicForm Δ' K height f :=
  { hf with left := smoothLeftInvariant_antitone h hf.left }

/-- Left translation by `a` takes the forms for `Δ` and `height` to forms for `a Δ a⁻¹` and any
nonnegative height that bounds `x ↦ height (a⁻¹ * x)` polynomially. -/
theorem smoothLeftTranslate (hf : IsClassicalAutomorphicForm Δ K height f) (h : ∀ x, 0 ≤ H' x)
    (a : G) (ha : HasModerateGrowth H' fun x ↦ height (a⁻¹ * x)) :
    IsClassicalAutomorphicForm (MulAut.conj a • Δ) K H' (smoothLeftTranslate I G a f) where
  left := smoothLeftTranslate_mem_smoothLeftInvariant hf.left a
  compactFinite := by
    have := (Representation.isGFinite_iff _ f).mp hf.compactFinite
    exact .of_apply_eq (TauCeti.smoothLeftTranslate I G a)
      (u := fun k ↦ (smoothRightTranslate I G).comp K.subtype k f)
      fun k ↦ ContMDiffMap.ext fun x ↦ by simp [mul_assoc]
  centerFinite := hf.centerFinite.map
    { toLinearMap := TauCeti.smoothLeftTranslate I G a
      map_lie' := Lie.smoothLeftTranslate_lie a _ _ }
  growth := (hf.growth.comp (φ := fun x ↦ a⁻¹ * x) ha h).of_norm_le fun x ↦ by simp

/-- Right translation by `a` takes the forms for `K` and `height` to forms for `a K a⁻¹` and any
nonnegative height that bounds `x ↦ height (x * a)` polynomially. -/
theorem smoothRightTranslate (hf : IsClassicalAutomorphicForm Δ K height f) (h : ∀ x, 0 ≤ H' x)
    (a : G) (ha : HasModerateGrowth H' fun x ↦ height (x * a)) :
    IsClassicalAutomorphicForm Δ (MulAut.conj a • K) H' (smoothRightTranslate I G a f) where
  left := smoothRightTranslate_mem_smoothLeftInvariant hf.left a
  compactFinite := by
    let e := (Subgroup.equivSMul (MulAut.conj a) K).symm
    have := (Representation.isGFinite_iff _ f).mp (hf.compactFinite.comp e.toMonoidHom)
    refine .of_apply_eq (TauCeti.smoothRightTranslate I G a)
      (u := fun k ↦ ((TauCeti.smoothRightTranslate I G).comp K.subtype).comp e.toMonoidHom k f)
      fun k ↦ ContMDiffMap.ext fun x ↦ ?_
    simp [e, Subgroup.equivSMul_conj_symm_apply_coe, mul_assoc]
  centerFinite := Lie.isCenterFinite_smoothRightTranslate hf.centerFinite a
  growth := (hf.growth.comp (φ := fun x ↦ x * a) ha h).of_norm_le fun x ↦ by simp

/-- When `a` normalizes `K`, for instance when `a ∈ K`, right translation by `a` keeps `K`. -/
theorem smoothRightTranslate_of_mem_normalizer (hf : IsClassicalAutomorphicForm Δ K height f)
    (h : ∀ x, 0 ≤ H' x) {a : G} (haK : a ∈ Subgroup.normalizer (K : Set G))
    (ha : HasModerateGrowth H' fun x ↦ height (x * a)) :
    IsClassicalAutomorphicForm Δ K H' (TauCeti.smoothRightTranslate I G a f) := by
  simpa only [show MulAut.conj a • K = K from Subgroup.mem_normalizer_iff_map_conj_eq.mp haK] using
    hf.smoothRightTranslate h a ha

end IsClassicalAutomorphicForm

variable (I Δ K) in
/-- The space of classical automorphic forms for `Δ`. The lower bound of one on the height permits
adding bounds with different exponents. -/
def classicalAutomorphicForms (h : ∀ x, 1 ≤ height x) :
    Submodule ℂ C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯ where
  carrier := {f | IsClassicalAutomorphicForm Δ K height f}
  zero_mem' := .zero
  add_mem' hf hg := hf.add hg h
  smul_mem' c _ hf := hf.smul c

@[simp]
theorem mem_classicalAutomorphicForms {h : ∀ x, 1 ≤ height x} :
    f ∈ classicalAutomorphicForms I Δ K h ↔ IsClassicalAutomorphicForm Δ K height f :=
  (Iff.rfl)

/-- **Left translation by `a` carries the classical automorphic forms for `Δ` onto those for
`a Δ a⁻¹`.** -/
theorem map_smoothLeftTranslate_classicalAutomorphicForms (h : GroupHeight G) (a : G) :
    (classicalAutomorphicForms I Δ K h.one_le).map (smoothLeftTranslate I G a) =
      classicalAutomorphicForms I (MulAut.conj a • Δ) K h.one_le := by
  apply le_antisymm
  · rintro _ ⟨f, hf, rfl⟩
    exact (mem_classicalAutomorphicForms.mp hf).smoothLeftTranslate h.nonneg a
      (h.hasModerateGrowth_self_comp_mul_left a⁻¹)
  · intro f hf
    refine ⟨smoothLeftTranslate I G a⁻¹ f, ?_, (smoothLeftTranslate I G).self_inv_apply a f⟩
    simpa only [map_inv, inv_smul_smul, SetLike.mem_coe, mem_classicalAutomorphicForms] using
      (mem_classicalAutomorphicForms.mp hf).smoothLeftTranslate h.nonneg a⁻¹
        (h.hasModerateGrowth_self_comp_mul_left a⁻¹⁻¹)

/-- **Right translation by `a` carries the classical automorphic forms for `K` onto those for
`a K a⁻¹`.** -/
theorem map_smoothRightTranslate_classicalAutomorphicForms (h : GroupHeight G) (a : G) :
    (classicalAutomorphicForms I Δ K h.one_le).map (smoothRightTranslate I G a) =
      classicalAutomorphicForms I Δ (MulAut.conj a • K) h.one_le := by
  apply le_antisymm
  · rintro _ ⟨f, hf, rfl⟩
    exact (mem_classicalAutomorphicForms.mp hf).smoothRightTranslate h.nonneg a
      (h.hasModerateGrowth_self_comp_mul_right a)
  · intro f hf
    refine ⟨smoothRightTranslate I G a⁻¹ f, ?_, (smoothRightTranslate I G).self_inv_apply a f⟩
    simpa only [map_inv, inv_smul_smul, SetLike.mem_coe, mem_classicalAutomorphicForms] using
      (mem_classicalAutomorphicForms.mp hf).smoothRightTranslate h.nonneg a⁻¹
        (h.hasModerateGrowth_self_comp_mul_right a⁻¹)

variable (I Δ K) in
/-- **Right translation on the space of classical automorphic forms.** The space is stable under the
normalizer of `K` in `G`, in particular under `K` and the centre of `G`. -/
def classicalAutomorphicFormsSubrepresentation (h : GroupHeight G) :
    Subrepresentation
      ((smoothRightTranslate I G).comp (Subgroup.normalizer (K : Set G)).subtype) where
  toSubmodule := classicalAutomorphicForms I Δ K h.one_le
  apply_mem_toSubmodule a _ hf := mem_classicalAutomorphicForms.mpr <|
    (mem_classicalAutomorphicForms.mp hf).smoothRightTranslate_of_mem_normalizer h.nonneg a.property
      (h.hasModerateGrowth_self_comp_mul_right a)

@[simp]
theorem classicalAutomorphicFormsSubrepresentation_toSubmodule (h : GroupHeight G) :
    (classicalAutomorphicFormsSubrepresentation I Δ K h).toSubmodule =
      classicalAutomorphicForms I Δ K h.one_le :=
  (rfl)

@[simp]
theorem mem_classicalAutomorphicFormsSubrepresentation {h : GroupHeight G} :
    f ∈ classicalAutomorphicFormsSubrepresentation I Δ K h ↔
      IsClassicalAutomorphicForm Δ K h f := by
  rw [← Subrepresentation.mem_toSubmodule, classicalAutomorphicFormsSubrepresentation_toSubmodule,
    mem_classicalAutomorphicForms]

end Classical

/-! ### Comparison with adelic automorphic forms -/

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
  obtain ⟨F, hF⟩ := hΓ.exists_finset_inf hJ V.isOpen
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
  toFun f i := ⟨slice I G (t i) f, (mem_automorphicForms.mp f.property.1).slice
    (mem_leftInvariantLevel_iff.mp f.property.2).2 (t i)⟩
  map_add' f g := funext fun i ↦ Subtype.ext (map_add (slice I G (t i)) f.val g.val)
  map_smul' c f := funext fun i ↦ Subtype.ext (map_smul (slice I G (t i)) c f.val)
  invFun m :=
    let F := (classicalEquiv I Γ J t hJ ht).symm fun i ↦ ⟨m i, (m i).property.left⟩
    ⟨F, mem_automorphicForms.mpr <|
      (isAutomorphicForm_iff_forall_slice hΓ hJ' F.property).mpr fun i ↦ by
        rw [slice_classicalEquiv_symm]; exact (m i).property, F.property⟩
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
