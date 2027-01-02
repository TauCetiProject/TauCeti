/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.UniversalEnveloping.InfinitesimalCharacter.CenterFinite
public import TauCeti.Analysis.Asymptotics.ModerateGrowth
public import TauCeti.Geometry.Lie.EnvelopingAlgebra.ComplexSmoothFunctions
public import TauCeti.Geometry.Manifold.GroupAction.SmoothFunctions
public import TauCeti.RepresentationTheory.GFinite.Uniform
public import TauCeti.Topology.Algebra.Group.Height
import TauCeti.Algebra.Group.Subgroup.Pointwise
import TauCeti.RepresentationTheory.GFinite.Conjugate

/-!
# Classical automorphic forms on a Lie group

Let `Δ` and `K` be subgroups of a Lie group `G`. A classical automorphic form for `Δ` is a smooth
function on `Δ \ G` that is finite under right translation by `K` and under the centre of the
enveloping algebra, and has moderate growth. In the applications `Δ` is an arithmetic group and `K`
is a maximal compact subgroup.

## Main definitions

* `TauCeti.IsClassicalAutomorphicForm Δ K height f`: the conditions on a smooth function on `G`.
* `TauCeti.classicalAutomorphicForms I Δ K h`: the space of classical automorphic forms.
* `TauCeti.classicalAutomorphicFormsSubrepresentation I Δ K h`: right translation by the normalizer
  of `K` on this space.
* `TauCeti.classicalAutomorphicFormsOfType I Δ K h 𝔞 σ`: the subspace of the forms killed by the
  ideal `𝔞` of the centre of the enveloping algebra and of type `σ` under `K`.

## Main results

* `TauCeti.map_smoothLeftTranslate_classicalAutomorphicForms`: left translation by `g` carries the
  forms for `Δ` onto those for `g Δ g⁻¹`.
* `TauCeti.map_smoothRightTranslate_classicalAutomorphicForms`: right translation by `a` carries the
  forms for `K` onto those for `a K a⁻¹`.
* `TauCeti.IsClassicalAutomorphicForm.exists_mem_classicalAutomorphicFormsOfType`: every form has a
  type.

## References

* A. Borel and H. Jacquet, *Automorphic forms and automorphic representations*,
  Proc. Sympos. Pure Math. 33, Part 1 (1979), §1.3, p. 191.
-/

public section

noncomputable section

open scoped ContDiff Manifold TensorProduct Pointwise

namespace TauCeti

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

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
  compactFinite := hf.compactFinite.apply_conj_smul a
  centerFinite := Lie.isCenterFinite_smoothRightTranslate hf.centerFinite a
  growth := (hf.growth.comp (φ := fun x ↦ x * a) ha h).of_norm_le fun x ↦ by simp

/-- When `a` normalizes `K`, for instance when `a ∈ K`, right translation by `a` keeps `K`. -/
theorem smoothRightTranslate_of_mem_normalizer (hf : IsClassicalAutomorphicForm Δ K height f)
    (h : ∀ x, 0 ≤ H' x) {a : G} (haK : a ∈ Subgroup.normalizer (K : Set G))
    (ha : HasModerateGrowth H' fun x ↦ height (x * a)) :
    IsClassicalAutomorphicForm Δ K H' (TauCeti.smoothRightTranslate I G a f) := by
  have hK : MulAut.conj a • K = K := by
    rw [← map_conj_eq_conj_smul, Subgroup.mem_normalizer_iff_map_conj_eq.mp haK]
  simpa only [hK] using hf.smoothRightTranslate h a ha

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

/-! ### Forms of a fixed type -/

section FixedType

open _root_.TauCeti.UniversalEnvelopingAlgebra

local notation "Z" => Subalgebra.center ℂ
  (_root_.UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G))

variable {W : Type*} [AddCommGroup W] [Module ℂ W] {σ : Representation ℂ K W}

variable (I Δ K) in
/-- **The classical automorphic forms of a fixed type**: those killed by the ideal `𝔞` of the centre
of the enveloping algebra and of type `σ` under `K`, that is, in the `σ`-isotypic component for
right translation by `K`. The representation `σ` need not be irreducible. -/
def classicalAutomorphicFormsOfType (h : ∀ x, 1 ≤ height x) (𝔞 : Ideal Z)
    (σ : Representation ℂ K W) : Submodule ℂ C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯ :=
  classicalAutomorphicForms I Δ K h ⊓
    (⨅ z ∈ 𝔞, LinearMap.ker (centralAction ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G) _ z)) ⊓
      Representation.isotypicComponent ((smoothRightTranslate I G).comp K.subtype) σ

theorem mem_classicalAutomorphicFormsOfType {h : ∀ x, 1 ≤ height x} {𝔞 : Ideal Z} :
    f ∈ classicalAutomorphicFormsOfType I Δ K h 𝔞 σ ↔
      IsClassicalAutomorphicForm Δ K height f ∧
        (∀ z ∈ 𝔞, centralAction ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G) _ z f = 0) ∧
          f ∈ Representation.isotypicComponent ((smoothRightTranslate I G).comp K.subtype) σ := by
  simp only [classicalAutomorphicFormsOfType, Submodule.mem_inf, mem_classicalAutomorphicForms,
    Submodule.mem_iInf, LinearMap.mem_ker, and_assoc]

theorem classicalAutomorphicFormsOfType_le_classicalAutomorphicForms {h : ∀ x, 1 ≤ height x}
    {𝔞 : Ideal Z} :
    classicalAutomorphicFormsOfType I Δ K h 𝔞 σ ≤ classicalAutomorphicForms I Δ K h :=
  inf_le_left.trans inf_le_left

/-- Shrinking the group `Δ` or the ideal, or replacing the type by one of which it is a quotient,
enlarges the space of forms. -/
theorem classicalAutomorphicFormsOfType_anti {h : ∀ x, 1 ≤ height x} {Δ' : Subgroup G}
    {𝔞 𝔞' : Ideal Z} {W' : Type*} [AddCommGroup W'] [Module ℂ W'] {σ' : Representation ℂ K W'}
    (hΔ : Δ' ≤ Δ) (h𝔞 : 𝔞' ≤ 𝔞) (π : Representation.IntertwiningMap σ' σ)
    (hπ : Function.Surjective π) :
    classicalAutomorphicFormsOfType I Δ K h 𝔞 σ ≤
      classicalAutomorphicFormsOfType I Δ' K h 𝔞' σ' := by
  intro f hf
  rw [mem_classicalAutomorphicFormsOfType] at hf ⊢
  exact ⟨hf.1.mono hΔ, fun z hz ↦ hf.2.1 z (h𝔞 hz),
    Representation.isotypicComponent_le_of_surjective π hπ hf.2.2⟩

/-- **Every classical automorphic form has a type**: it is killed by some ideal of finite
codimension, and it has the type of some finite-dimensional representation of `K`. -/
theorem IsClassicalAutomorphicForm.exists_mem_classicalAutomorphicFormsOfType
    (hf : IsClassicalAutomorphicForm Δ K height f) (h : ∀ x, 1 ≤ height x) :
    ∃ (𝔞 : Ideal Z) (n : ℕ) (σ : Representation ℂ K (Fin n → ℂ)),
      Module.Finite ℂ (Z ⧸ 𝔞) ∧ f ∈ classicalAutomorphicFormsOfType I Δ K h 𝔞 σ := by
  obtain ⟨𝔞, h𝔞, hf𝔞⟩ := isCenterFinite_iff.mp hf.centerFinite
  obtain ⟨n, σ, hσ⟩ := Representation.isGFinite_iff_exists_mem_isotypicComponent.mp hf.compactFinite
  exact ⟨𝔞, n, σ, h𝔞, mem_classicalAutomorphicFormsOfType.mpr ⟨hf, hf𝔞, hσ⟩⟩

omit [CompleteSpace E] in
/-- Left translation preserves the type under right translation by `K`. -/
theorem smoothLeftTranslate_mem_isotypicComponent (a : G)
    (hf : f ∈ Representation.isotypicComponent ((smoothRightTranslate I G).comp K.subtype) σ) :
    smoothLeftTranslate I G a f ∈
      Representation.isotypicComponent ((smoothRightTranslate I G).comp K.subtype) σ :=
  let τ : Representation.IntertwiningMap ((smoothRightTranslate I G).comp K.subtype)
      ((smoothRightTranslate I G).comp K.subtype) :=
    ⟨smoothLeftTranslate I G a, fun k ↦ LinearMap.ext fun f ↦ by ext x; simp [mul_assoc]⟩
  τ.map_mem_isotypicComponent σ hf

/-- Left translation by `a` takes forms for `Δ` to forms for `a Δ a⁻¹`, with the same ideal and the
same type. -/
theorem smoothLeftTranslate_mem_classicalAutomorphicFormsOfType (h : GroupHeight G) (a : G)
    {𝔞 : Ideal Z} (hf : f ∈ classicalAutomorphicFormsOfType I Δ K h.one_le 𝔞 σ) :
    smoothLeftTranslate I G a f ∈
      classicalAutomorphicFormsOfType I (MulAut.conj a • Δ) K h.one_le 𝔞 σ := by
  rw [mem_classicalAutomorphicFormsOfType] at hf ⊢
  refine ⟨hf.1.smoothLeftTranslate h.nonneg a (h.hasModerateGrowth_self_comp_mul_left a⁻¹),
    fun z hz ↦ ?_, smoothLeftTranslate_mem_isotypicComponent a hf.2.2⟩
  rw [centralAction_apply, ← Lie.smoothLeftTranslate_representation, ← centralAction_apply,
    hf.2.1 z hz, map_zero]

/-- **Left translation by `a` carries the classical automorphic forms of a fixed type for `Δ` onto
those for `a Δ a⁻¹`**, with the same ideal and the same type. -/
theorem map_smoothLeftTranslate_classicalAutomorphicFormsOfType (h : GroupHeight G) (a : G)
    {𝔞 : Ideal Z} :
    (classicalAutomorphicFormsOfType I Δ K h.one_le 𝔞 σ).map (smoothLeftTranslate I G a) =
      classicalAutomorphicFormsOfType I (MulAut.conj a • Δ) K h.one_le 𝔞 σ := by
  refine le_antisymm (Submodule.map_le_iff_le_comap.mpr fun f hf ↦
    smoothLeftTranslate_mem_classicalAutomorphicFormsOfType h a hf) fun f hf ↦
      ⟨smoothLeftTranslate I G a⁻¹ f, ?_, (smoothLeftTranslate I G).self_inv_apply a f⟩
  simpa only [map_inv, inv_smul_smul, SetLike.mem_coe] using
    smoothLeftTranslate_mem_classicalAutomorphicFormsOfType h a⁻¹ hf

end FixedType

end TauCeti
