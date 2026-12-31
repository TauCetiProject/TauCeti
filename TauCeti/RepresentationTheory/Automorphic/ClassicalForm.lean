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
public import TauCeti.RepresentationTheory.GFinite
public import TauCeti.Topology.Algebra.Group.Height
import TauCeti.Algebra.Group.Subgroup.Pointwise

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

## Main results

* `TauCeti.map_smoothLeftTranslate_classicalAutomorphicForms`: left translation by `g` carries the
  forms for `Δ` onto those for `g Δ g⁻¹`.
* `TauCeti.map_smoothRightTranslate_classicalAutomorphicForms`: right translation by `a` carries the
  forms for `K` onto those for `a K a⁻¹`.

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

end TauCeti
