/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne
public import TauCeti.Topology.Sheaves.Cech.Cocycle.Basic
import Mathlib.Topology.Sheaves.LocalPredicate

/-!
# Local one-forms of a prescribed kind modulo a family of covector subgroups

Let `B` be a manifold modelled on `F`, let `Λ b ≤ T*_b B` be a family of additive subgroups of
its cotangent spaces, for instance the period lattices of a regular Lagrangian torus fibration
over `B`, and let `P b` be a family of additive subgroups of the smooth one-forms on `B`, a
condition on one-forms at each point. This file builds the presheaf `P/Λ` of local one-forms
satisfying `P` modulo `Λ` (`TauCeti.formModPresheaf J P Λ`), with values in abelian groups
(`ℤ`-modules). Over an open set `V`, its sections are the families `τ b ∈ T*_b B ⧸ Λ b`, `b ∈ V`,
which near every point of `V` are the classes of a smooth one-form satisfying `P` near that point
(`TauCeti.formModSections`). Since being, near every point, the class of such a one-form is a
local condition, `P/Λ` is a sheaf (`TauCeti.formModPresheaf.isSheaf`, bundled as
`TauCeti.formModSheaf`), with no sheafification needed.

The two instances in view are:

* `P b` the one-forms closed at `b` (`TauCeti.closedAtForms`), for which `P/Λ` is the sheaf `Z¹/Λ`
  of closed one-forms modulo `Λ` (`TauCeti.closedFormModPresheaf`), the coefficients of
  Duistermaat's Lagrangian class of a regular Lagrangian torus fibration;
* `P b = ⊤`, for which `P/Λ` is the sheaf `Ω¹/Λ` of all smooth one-forms modulo `Λ`. When `Λ` is
  a smooth lattice subbundle of `T*B`, such as the period lattice of a regular Lagrangian torus
  fibration, this is the sheaf of smooth sections of the torus bundle `T*B/Λ`.

For `Λ ≤ Λ'` pointwise, reduction of classes is a morphism of presheaves `P/Λ → P/Λ'`
(`TauCeti.formModPresheafMap`), and for `P ≤ P'` pointwise, inclusion is a morphism of presheaves
`P/Λ → P'/Λ` (`TauCeti.formModPresheafInclusion`) commuting with the reductions. With `Λ = 0`,
the presheaf `P/0` is the sheaf of local one-forms satisfying `P`, and the covectors of its
sections are recorded by `TauCeti.formModPresheaf.sectionRep`.

## Main definitions

* `TauCeti.formModSections J P Λ V`: the classes modulo `Λ` of local one-forms satisfying `P`
  over `V`.
* `TauCeti.formModPresheaf J P Λ`: the presheaf `P/Λ` of these classes.
* `TauCeti.formModSheaf J P Λ`: the same presheaf, bundled as a sheaf.
* `TauCeti.formModPresheaf.val`, `TauCeti.formModPresheaf.mk`: the class of a section of `P/Λ` at
  a point, and the section given by a family of classes.
* `TauCeti.formModPresheaf.sectionRep`: the covector field of a section of `P/0`.
* `TauCeti.formModPresheafMap`: the morphism `P/Λ → P/Λ'` for `Λ ≤ Λ'`.
* `TauCeti.formModPresheafInclusion`: the inclusion `P/Λ → P'/Λ` for `P ≤ P'`, such as
  `Z¹/Λ → Ω¹/Λ`.

## Main results

* `TauCeti.formModPresheaf.isSheaf`: `P/Λ` is a sheaf.
* `TauCeti.formModPresheaf_d₀₁_apply`: the Čech coboundary of a zero-cochain of `P/Λ` is the
  family of differences of classes.

## References

* J. J. Duistermaat, *On global action-angle coordinates*, Comm. Pure Appl. Math. 33 (1980),
  687–706, Section 2 (the sheaves of closed and of all one-forms modulo the period lattice).
-/

public section

noncomputable section

open CategoryTheory Opposite TopologicalSpace Filter Set
open scoped ContDiff Manifold Topology

universe u v w

namespace TauCeti

variable {F : Type v} {H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  (J : ModelWithCorners ℝ F H) {B : Type u} [TopologicalSpace B] [ChartedSpace H B]
  [IsManifold J 1 B] (P : (b : B) → AddSubgroup (SmoothForm J B ℝ 1))
  (Λ : (b : B) → AddSubgroup (TangentSpace J b →L[ℝ] ℝ))

/-! ### The presheaf of local one-forms satisfying `P` modulo `Λ` -/

/-- **Local one-forms satisfying `P` modulo `Λ` over `V`.** The families `τ b ∈ T*_b B ⧸ Λ b`,
`b ∈ V`, which near every point `b` of `V` are the classes of a smooth one-form `α` on `B` with
`α ∈ P y` for every `y` near `b`. -/
def formModSections (V : Set B) :
    AddSubgroup ((b : V) → (TangentSpace J (b : B) →L[ℝ] ℝ) ⧸ Λ b) where
  carrier := {τ | ∀ b : V, ∃ α : SmoothForm J B ℝ 1, (∀ᶠ y in 𝓝 (b : B), α ∈ P y) ∧
      ∀ᶠ y in 𝓝 b, τ y = QuotientAddGroup.mk (s := Λ y) (SmoothForm.degreeOneEquiv α y)}
  zero_mem' b := ⟨0, Eventually.of_forall fun y ↦ (P y).zero_mem,
    Eventually.of_forall fun _ ↦ by simp⟩
  add_mem' {τ τ'} hτ hτ' b := by
    obtain ⟨α, hα, hτα⟩ := hτ b
    obtain ⟨α', hα', hτα'⟩ := hτ' b
    refine ⟨α + α', (hα.and hα').mono fun y hy ↦ (P y).add_mem hy.1 hy.2,
      (hτα.and hτα').mono fun y hy ↦ ?_⟩
    simp [hy.1, hy.2]
  neg_mem' {τ} hτ b := by
    obtain ⟨α, hα, hτα⟩ := hτ b
    refine ⟨-α, hα.mono fun y hy ↦ (P y).neg_mem hy, hτα.mono fun y hy ↦ ?_⟩
    simp [hy]

variable {J P Λ} in
theorem mem_formModSections_iff {V : Set B}
    {τ : (b : V) → (TangentSpace J (b : B) →L[ℝ] ℝ) ⧸ Λ b} :
    τ ∈ formModSections J P Λ V ↔ ∀ b : V, ∃ α : SmoothForm J B ℝ 1,
      (∀ᶠ y in 𝓝 (b : B), α ∈ P y) ∧
        ∀ᶠ y in 𝓝 b, τ y = QuotientAddGroup.mk (s := Λ y) (SmoothForm.degreeOneEquiv α y) :=
  Iff.rfl

/-- The class of a smooth one-form satisfying `P` at every point of an open set `V` is a section
of `P/Λ` over `V`. -/
theorem mk_mem_formModSections {V : Set B} (hV : IsOpen V) (α : SmoothForm J B ℝ 1)
    (hα : ∀ y ∈ V, α ∈ P y) :
    (fun y : V ↦ QuotientAddGroup.mk (s := Λ y) (SmoothForm.degreeOneEquiv α y)) ∈
      formModSections J P Λ V :=
  fun b ↦ ⟨α, Filter.mem_of_superset (hV.mem_nhds b.property) hα, Eventually.of_forall fun _ ↦ rfl⟩

variable {J P Λ} in
/-- The restriction to a smaller set `W` of a local one-form satisfying `P` modulo `Λ` over `V` is
a local one-form satisfying `P` modulo `Λ` over `W`. -/
theorem restrict_mem_formModSections {V W : Set B} (hWV : W ⊆ V)
    {τ : (b : V) → (TangentSpace J (b : B) →L[ℝ] ℝ) ⧸ Λ b} (hτ : τ ∈ formModSections J P Λ V) :
    (fun y : W ↦ τ ⟨y, hWV y.property⟩) ∈ formModSections J P Λ W :=
  mem_formModSections_iff.2 fun b ↦ by
    obtain ⟨α, hα, hτα⟩ := mem_formModSections_iff.1 hτ ⟨b, hWV b.property⟩
    exact ⟨α, hα, ((continuous_subtypeVal.subtype_mk fun y : W ↦ hWV y.property).continuousAt
      (x := b)).eventually hτα⟩

/-- Restriction of local one-forms satisfying `P` modulo `Λ` from `V` to a smaller set `W`. -/
def formModSectionsRestrict {V W : Set B} (hWV : W ⊆ V) :
    formModSections J P Λ V →+ formModSections J P Λ W where
  toFun τ := ⟨fun y ↦ τ.val (Set.inclusion hWV y), restrict_mem_formModSections hWV τ.property⟩
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Restriction keeps the classes at the points of the smaller set. -/
@[simp]
theorem coe_formModSectionsRestrict_apply {V W : Set B} (hWV : W ⊆ V)
    (τ : formModSections J P Λ V) (y : W) :
    (formModSectionsRestrict J P Λ hWV τ).val y = τ.val (Set.inclusion hWV y) :=
  (rfl)

/-- **The presheaf `P/Λ` of local one-forms satisfying `P` modulo `Λ`**, with values in
`ℤ`-modules: over an open set `V`, the classes modulo `Λ` of local one-forms satisfying `P`
(`TauCeti.formModSections`), with restriction of families. -/
def formModPresheaf : (Opens (TopCat.of B))ᵒᵖ ⥤ ModuleCat.{max u v} ℤ where
  obj V := ModuleCat.of ℤ (formModSections J P Λ (V.unop : Set B))
  map f := ModuleCat.ofHom (formModSectionsRestrict J P Λ f.unop.le).toIntLinearMap
  map_id _ := ModuleCat.hom_ext (LinearMap.ext fun τ ↦ Subtype.ext (funext fun y ↦
    coe_formModSectionsRestrict_apply J P Λ _ τ y))
  map_comp f g := ModuleCat.hom_ext (LinearMap.ext fun τ ↦ Subtype.ext (funext fun y ↦
    (coe_formModSectionsRestrict_apply J P Λ _ τ y).trans
      ((coe_formModSectionsRestrict_apply J P Λ f.unop.le τ _).symm.trans
        (coe_formModSectionsRestrict_apply J P Λ g.unop.le _ y).symm)))

/-- A section of `P/Λ` over `V` is a family of classes over the points of `V`. -/
theorem formModPresheaf_obj (V : (Opens (TopCat.of B))ᵒᵖ) :
    (formModPresheaf J P Λ).obj V = ModuleCat.of ℤ (formModSections J P Λ (V.unop : Set B)) :=
  (rfl)

namespace formModPresheaf

variable {J P Λ}

/-- The class at a point `y` of `V` of a section `τ` of `P/Λ` over `V`. -/
def val {V : (Opens (TopCat.of B))ᵒᵖ} (τ : (formModPresheaf J P Λ).obj V)
    (y : (V.unop : Set B)) : (TangentSpace J (y : B) →L[ℝ] ℝ) ⧸ Λ y :=
  (τ : formModSections J P Λ (V.unop : Set B)).val y

/-- The section of `P/Λ` over an open set `V` given by a family of local one-forms satisfying `P`
modulo `Λ` over `V`. -/
def mk {V : Opens (TopCat.of B)} (τ : (y : (V : Set B)) → (TangentSpace J (y : B) →L[ℝ] ℝ) ⧸ Λ y)
    (hτ : τ ∈ formModSections J P Λ (V : Set B)) : (formModPresheaf J P Λ).obj (op V) :=
  (⟨τ, hτ⟩ : formModSections J P Λ (V : Set B))

/-- The section built from a family of classes takes these classes at the points. -/
@[simp]
theorem val_mk {V : Opens (TopCat.of B)}
    (τ : (y : (V : Set B)) → (TangentSpace J (y : B) →L[ℝ] ℝ) ⧸ Λ y)
    (hτ : τ ∈ formModSections J P Λ (V : Set B)) (y : (V : Set B)) :
    val (mk τ hτ) y = τ y :=
  (rfl)

/-- Two sections of `P/Λ` with the same classes at every point are equal. -/
theorem ext {V : (Opens (TopCat.of B))ᵒᵖ} {τ τ' : (formModPresheaf J P Λ).obj V}
    (h : ∀ y, val τ y = val τ' y) : τ = τ' :=
  Subtype.ext (funext h)

/-- A section of `P/Λ` is near every point the class of a one-form satisfying `P` near that
point. -/
theorem exists_eventually_val_eq {V : (Opens (TopCat.of B))ᵒᵖ}
    (τ : (formModPresheaf J P Λ).obj V) (b : (V.unop : Set B)) :
    ∃ α : SmoothForm J B ℝ 1, (∀ᶠ y in 𝓝 (b : B), α ∈ P y) ∧
      ∀ᶠ y in 𝓝 b, val τ y = QuotientAddGroup.mk (s := Λ y) (SmoothForm.degreeOneEquiv α y) :=
  mem_formModSections_iff.1 (τ : formModSections J P Λ (V.unop : Set B)).property b

open Classical in
/-- The covector field of a section `τ` of the sheaf `P/0` of local one-forms satisfying `P` over
`W`: at the points of `W` the covector whose class modulo `0` is the value of `τ`, and zero
elsewhere. -/
def sectionRep {W : Opens (TopCat.of B)}
    (τ : (formModPresheaf J P fun b ↦ (⊥ : AddSubgroup (TangentSpace J b →L[ℝ] ℝ))).obj
      (op W)) (y : B) : TangentSpace J y →L[ℝ] ℝ :=
  if hy : y ∈ W then QuotientAddGroup.quotientBot (val τ ⟨y, hy⟩) else 0

/-- At a point of `W`, the covector field of a section of `P/0` over `W` is the covector whose
class modulo `0` is the value of the section. -/
theorem sectionRep_eq_iff {W : Opens (TopCat.of B)}
    {τ : (formModPresheaf J P fun b ↦ (⊥ : AddSubgroup (TangentSpace J b →L[ℝ] ℝ))).obj
      (op W)} {y : B} (hy : y ∈ W) {v : TangentSpace J y →L[ℝ] ℝ} :
    sectionRep τ y = v ↔ val τ ⟨y, hy⟩ = QuotientAddGroup.mk v := by
  rw [sectionRep, dite_eq_left hy, ← AddEquiv.eq_symm_apply,
    QuotientAddGroup.quotientBot_symm_apply]

/-- Near each point of `W`, the covector field of a section of `P/0` over `W` is the section of a
smooth one-form satisfying `P` near that point. -/
theorem exists_eventually_sectionRep_eq {W : Opens (TopCat.of B)}
    (τ : (formModPresheaf J P fun b ↦ (⊥ : AddSubgroup (TangentSpace J b →L[ℝ] ℝ))).obj
      (op W)) {y : B} (hy : y ∈ W) :
    ∃ γ : SmoothForm J B ℝ 1, (∀ᶠ z in 𝓝 y, γ ∈ P z) ∧
      ∀ᶠ z in 𝓝 y, sectionRep τ z = SmoothForm.degreeOneEquiv γ z := by
  obtain ⟨γ, hγ, hτγ⟩ := exists_eventually_val_eq τ ⟨y, hy⟩
  rw [nhds_subtype, eventually_comap] at hτγ
  exact ⟨γ, hγ, (hτγ.and (W.isOpen.mem_nhds hy)).mono fun z hz ↦
    (sectionRep_eq_iff hz.2).2 (hz.1 ⟨z, hz.2⟩ rfl)⟩

/-- The covector field of a section of `P/0` over `W` is smooth at every point of `W`. -/
theorem contMDiffAt_sectionRep {W : Opens (TopCat.of B)}
    (τ : (formModPresheaf J P fun b ↦ (⊥ : AddSubgroup (TangentSpace J b →L[ℝ] ℝ))).obj
      (op W)) {y : B} (hy : y ∈ W) :
    ContMDiffAt J (J.prod 𝓘(ℝ, F →L[ℝ] ℝ)) ∞
      (fun z ↦ Bundle.TotalSpace.mk' (F →L[ℝ] ℝ) z (sectionRep τ z)) y := by
  obtain ⟨γ, -, hγ⟩ := exists_eventually_sectionRep_eq τ hy
  exact ((SmoothForm.degreeOneEquiv γ).contMDiff y).congr_of_eventuallyEq
    (hγ.mono fun z hz ↦ congrArg (Bundle.TotalSpace.mk' (F →L[ℝ] ℝ) z) hz)

end formModPresheaf

/-- Restriction in `P/Λ` restricts the family of classes. -/
@[simp]
theorem formModPresheaf_map_apply {V W : (Opens (TopCat.of B))ᵒᵖ} (f : V ⟶ W)
    (τ : (formModPresheaf J P Λ).obj V) (y : (W.unop : Set B)) :
    formModPresheaf.val ((formModPresheaf J P Λ).map f τ) y =
      formModPresheaf.val τ ⟨y, f.unop.le y.property⟩ :=
  (rfl)

/-- The zero section of `P/Λ` is the family of zero classes. -/
@[simp]
theorem formModPresheaf_zero_apply {V : (Opens (TopCat.of B))ᵒᵖ} (y : (V.unop : Set B)) :
    formModPresheaf.val (0 : (formModPresheaf J P Λ).obj V) y = 0 :=
  (rfl)

/-- Sums in `P/Λ` are pointwise sums of classes. -/
@[simp]
theorem formModPresheaf_add_apply {V : (Opens (TopCat.of B))ᵒᵖ}
    (τ τ' : (formModPresheaf J P Λ).obj V) (y : (V.unop : Set B)) :
    formModPresheaf.val (τ + τ') y = formModPresheaf.val τ y + formModPresheaf.val τ' y :=
  (rfl)

/-- Negatives in `P/Λ` are pointwise negatives of classes. -/
@[simp]
theorem formModPresheaf_neg_apply {V : (Opens (TopCat.of B))ᵒᵖ}
    (τ : (formModPresheaf J P Λ).obj V) (y : (V.unop : Set B)) :
    formModPresheaf.val (-τ) y = -formModPresheaf.val τ y :=
  (rfl)

/-- Differences in `P/Λ` are pointwise differences of classes. -/
@[simp]
theorem formModPresheaf_sub_apply {V : (Opens (TopCat.of B))ᵒᵖ}
    (τ τ' : (formModPresheaf J P Λ).obj V) (y : (V.unop : Set B)) :
    formModPresheaf.val (τ - τ') y = formModPresheaf.val τ y - formModPresheaf.val τ' y :=
  (rfl)

namespace formModPresheaf

variable {J P}

/-- At a point of `W`, the class modulo `0` of the covector field of a section of `P/0` over `W`
is the value of the section. -/
@[simp]
theorem mk_sectionRep {W : Opens (TopCat.of B)}
    (τ : (formModPresheaf J P fun b ↦ (⊥ : AddSubgroup (TangentSpace J b →L[ℝ] ℝ))).obj
      (op W)) {y : B} (hy : y ∈ W) :
    (QuotientAddGroup.mk (sectionRep τ y) : (TangentSpace J y →L[ℝ] ℝ) ⧸ (⊥ : AddSubgroup _)) =
      val τ ⟨y, hy⟩ :=
  ((sectionRep_eq_iff hy).1 rfl).symm

/-- The covector field of the zero section of `P/0` vanishes. -/
@[simp]
theorem sectionRep_zero {W : Opens (TopCat.of B)} (y : B) :
    sectionRep (0 : (formModPresheaf J P fun b ↦
      (⊥ : AddSubgroup (TangentSpace J b →L[ℝ] ℝ))).obj (op W)) y = 0 := by
  by_cases hy : y ∈ W
  · rw [sectionRep_eq_iff hy, formModPresheaf_zero_apply, QuotientAddGroup.mk_zero]
  · simp [sectionRep, hy]

/-- The covector field of a sum of sections of `P/0` is the sum of their covector fields. -/
@[simp]
theorem sectionRep_add {W : Opens (TopCat.of B)}
    (τ τ' : (formModPresheaf J P fun b ↦ (⊥ : AddSubgroup (TangentSpace J b →L[ℝ] ℝ))).obj
      (op W)) (y : B) :
    sectionRep (τ + τ') y = sectionRep τ y + sectionRep τ' y := by
  by_cases hy : y ∈ W
  · rw [sectionRep_eq_iff hy, formModPresheaf_add_apply, QuotientAddGroup.mk_add,
      mk_sectionRep, mk_sectionRep]
  · simp [sectionRep, hy]

/-- The covector field of a difference of sections of `P/0` is the difference of their covector
fields. -/
@[simp]
theorem sectionRep_sub {W : Opens (TopCat.of B)}
    (τ τ' : (formModPresheaf J P fun b ↦ (⊥ : AddSubgroup (TangentSpace J b →L[ℝ] ℝ))).obj
      (op W)) (y : B) :
    sectionRep (τ - τ') y = sectionRep τ y - sectionRep τ' y := by
  by_cases hy : y ∈ W
  · rw [sectionRep_eq_iff hy, formModPresheaf_sub_apply, QuotientAddGroup.mk_sub,
      mk_sectionRep, mk_sectionRep]
  · simp [sectionRep, hy]

/-- At a point of the smaller open set, the covector field of the restriction of a section of
`P/0` is the covector field of the section. -/
@[simp]
theorem sectionRep_map {V W : Opens (TopCat.of B)} (f : op V ⟶ op W)
    (τ : (formModPresheaf J P fun b ↦ (⊥ : AddSubgroup (TangentSpace J b →L[ℝ] ℝ))).obj
      (op V)) {y : B} (hy : y ∈ W) :
    sectionRep ((formModPresheaf J P _).map f τ) y = sectionRep τ y := by
  rw [sectionRep_eq_iff hy, formModPresheaf_map_apply, mk_sectionRep]

end formModPresheaf

/-- **The Čech coboundary in `P/Λ`**: on `U i ∩ U j`, the coboundary of a zero-cochain `b` is
the family of differences `b j - b i` of classes. -/
theorem formModPresheaf_d₀₁_apply {ι : Type w} (U : ι → Opens (TopCat.of B))
    (b : ∀ i, (formModPresheaf J P Λ).obj (op (U i))) (i j : ι)
    (y : ((U i ⊓ U j : Opens (TopCat.of B)) : Set B)) :
    formModPresheaf.val (Topology.CechOne.d₀₁ (formModPresheaf J P Λ) U b i j) y =
      formModPresheaf.val (b j) ⟨y, y.property.2⟩ -
        formModPresheaf.val (b i) ⟨y, y.property.1⟩ := by
  rw [Topology.CechOne.d₀₁_apply, formModPresheaf_sub_apply, formModPresheaf_map_apply,
    formModPresheaf_map_apply]

/-! ### The sheaf property -/

namespace formModPresheaf

variable {J P}

/-- Lying in `TauCeti.formModSections`, as a local predicate on families of classes. -/
private def localPredicate :
    TopCat.LocalPredicate fun b : TopCat.of B ↦ (TangentSpace J (b : B) →L[ℝ] ℝ) ⧸ Λ b where
  pred {V} τ := τ ∈ formModSections J P Λ (V : Set B)
  res {W V} i τ hτ := mem_formModSections_iff.2 fun b ↦ by
    obtain ⟨α, hα, hτα⟩ := mem_formModSections_iff.1 hτ ⟨b, i.le b.property⟩
    exact ⟨α, hα, (continuous_inclusion i.le).continuousAt.eventually hτα⟩
  locality {V} τ hτ := mem_formModSections_iff.2 fun b ↦ by
    -- near `b`, the family is the restriction of a section over a smaller open `W`
    obtain ⟨W, hbW, i, hW⟩ := hτ b
    obtain ⟨α, hα, hτα⟩ := mem_formModSections_iff.1 hW ⟨b, hbW⟩
    refine ⟨α, hα, ?_⟩
    rw [← (Opens.isOpenEmbedding_of_le i.le).map_nhds_eq ⟨b, hbW⟩, eventually_map]
    exact hτα

/-- The sections of `P/Λ` over `V` are the families of classes satisfying the local
predicate. -/
private def sectionsEquiv (V : (Opens (TopCat.of B))ᵒᵖ) :
    (TopCat.subpresheafToTypes (localPredicate (J := J) (P := P) Λ).toPrelocalPredicate).obj V ≃
      (formModPresheaf J P Λ ⋙ forget (ModuleCat.{max u v} ℤ)).obj V where
  toFun τ := mk τ.val τ.property
  invFun τ := ⟨val τ, mem_formModSections_iff.2 (exists_eventually_val_eq τ)⟩
  left_inv _ := Subtype.ext (funext fun y ↦ val_mk _ _ y)
  right_inv _ := ext fun y ↦ val_mk _ _ y

private theorem val_sectionsEquiv {V : (Opens (TopCat.of B))ᵒᵖ}
    (τ : (TopCat.subpresheafToTypes (localPredicate (J := J) (P := P) Λ).toPrelocalPredicate).obj
      V) (y : (V.unop : Set B)) : val (sectionsEquiv Λ V τ) y = τ.val y :=
  val_mk _ _ y

variable (J P) in
/-- **`P/Λ` is a sheaf**: its sections are the families of classes which near every point are
classes of a one-form satisfying `P` near that point, a local condition. -/
theorem isSheaf : TopCat.Presheaf.IsSheaf (formModPresheaf J P Λ) := by
  have : Limits.HasLimitsOfSize.{u, u} (ModuleCat.{max u v} ℤ) :=
    ModuleCat.hasLimitsOfSize.{u, u, max u v}
  have : Limits.ReflectsLimitsOfSize.{u, u} (forget (ModuleCat.{max u v} ℤ)) :=
    Limits.reflectsLimits_of_reflectsIsomorphisms
  refine Presheaf.isSheaf_of_isSheaf_comp _ _ (forget (ModuleCat.{max u v} ℤ)) ?_
  -- the underlying presheaf of sets is the subsheaf cut out by the local predicate
  refine TopCat.Presheaf.isSheaf_of_iso (NatIso.ofComponents (fun V ↦ (sectionsEquiv Λ V).toIso)
    fun f ↦ ?_) (TopCat.subsheafToTypes (localPredicate Λ)).property
  refine ConcreteCategory.hom_ext _ _ fun τ ↦ ?_
  rw [types_comp_apply, types_comp_apply]
  -- both sides are the class of `τ` at the point `y` of the smaller open
  exact ext fun y ↦ (val_sectionsEquiv Λ _ y).trans ((val_sectionsEquiv Λ τ _).symm.trans
    (formModPresheaf_map_apply J P Λ f _ y).symm)

end formModPresheaf

/-- **The sheaf `P/Λ` of local one-forms satisfying `P` modulo `Λ`**: the presheaf
`TauCeti.formModPresheaf J P Λ`, which is a sheaf (`TauCeti.formModPresheaf.isSheaf`). -/
@[expose] def formModSheaf : TopCat.Sheaf (ModuleCat.{max u v} ℤ) (TopCat.of B) where
  obj := formModPresheaf J P Λ
  property := formModPresheaf.isSheaf J P Λ

/-- The underlying presheaf of `P/Λ` is `TauCeti.formModPresheaf J P Λ`. -/
@[simp]
theorem formModSheaf_obj : (formModSheaf J P Λ).obj = formModPresheaf J P Λ :=
  (rfl)

/-! ### Changing the subgroups -/

section Map

variable {J P Λ} {Λ' : (b : B) → AddSubgroup (TangentSpace J b →L[ℝ] ℝ)}

/-- **Reduction modulo a larger family of subgroups.** If `Λ b ≤ Λ' b` at every point, reducing the
classes modulo `Λ'` sends local one-forms satisfying `P` modulo `Λ` to local one-forms satisfying
`P` modulo `Λ'`. For `Λ = 0` this is the projection `P/0 → P/Λ'`. -/
def formModSectionsMap (hΛ : ∀ b, Λ b ≤ Λ' b) (V : Set B) :
    formModSections J P Λ V →+ formModSections J P Λ' V where
  toFun τ := ⟨fun y ↦ QuotientAddGroup.map (Λ y) (Λ' y) (AddMonoidHom.id _)
      ((hΛ y).trans (AddSubgroup.comap_id (Λ' y)).ge) (τ.val y),
    mem_formModSections_iff.2 fun b ↦ by
    obtain ⟨α, hα, hτα⟩ := mem_formModSections_iff.1 τ.property b
    exact ⟨α, hα, hτα.mono fun y hy ↦ by rw [hy, QuotientAddGroup.map_mk, AddMonoidHom.id_apply]⟩⟩
  map_zero' := Subtype.ext (funext fun _ ↦ map_zero _)
  map_add' _ _ := Subtype.ext (funext fun _ ↦ map_add _ _ _)

/-- Reduction modulo a larger family of subgroups reduces the class at every point. -/
@[simp]
theorem coe_formModSectionsMap_apply (hΛ : ∀ b, Λ b ≤ Λ' b) {V : Set B}
    (τ : formModSections J P Λ V) (y : V) :
    (formModSectionsMap hΛ V τ).val y = QuotientAddGroup.map (Λ y) (Λ' y)
      (AddMonoidHom.id _) ((hΛ y).trans (AddSubgroup.comap_id (Λ' y)).ge) (τ.val y) :=
  (rfl)

/-- Reduction modulo the same subgroups is the identity. -/
@[simp]
theorem formModSectionsMap_id (V : Set B) :
    formModSectionsMap (P := P) (fun b ↦ le_refl (Λ b)) V = AddMonoidHom.id _ :=
  AddMonoidHom.ext fun _ ↦ Subtype.ext (funext fun _ ↦ QuotientAddGroup.map_id_apply _ _ _)

/-- Reducing modulo `Λ'` and then modulo `Λ'' ≥ Λ'` is reducing modulo `Λ''`. -/
@[simp]
theorem formModSectionsMap_comp {Λ'' : (b : B) → AddSubgroup (TangentSpace J b →L[ℝ] ℝ)}
    (hΛ : ∀ b, Λ b ≤ Λ' b) (hΛ' : ∀ b, Λ' b ≤ Λ'' b) (V : Set B) :
    (formModSectionsMap (P := P) hΛ' V).comp (formModSectionsMap hΛ V) =
      formModSectionsMap (fun b ↦ (hΛ b).trans (hΛ' b)) V :=
  AddMonoidHom.ext fun τ ↦ Subtype.ext (funext fun y ↦
    QuotientAddGroup.map_map _ _ _ _ _ _ _ _ (τ.val y))

variable (J P) in
/-- **The morphism of presheaves `P/Λ → P/Λ'`** reducing classes modulo the larger subgroups
`Λ' b ≥ Λ b`. For `Λ = 0` it is the projection `P/0 → P/Λ'` from the sheaf of local one-forms
satisfying `P`. -/
def formModPresheafMap (hΛ : ∀ b, Λ b ≤ Λ' b) :
    formModPresheaf J P Λ ⟶ formModPresheaf J P Λ' where
  app V := ModuleCat.ofHom (formModSectionsMap hΛ (V.unop : Set B)).toIntLinearMap
  naturality _ _ _ := ModuleCat.hom_ext (LinearMap.ext fun _ ↦ Subtype.ext (funext fun _ ↦ rfl))

/-- The morphism `P/Λ → P/Λ'` reduces the class at every point modulo `Λ'`. -/
@[simp]
theorem formModPresheafMap_app_apply (hΛ : ∀ b, Λ b ≤ Λ' b)
    {V : (Opens (TopCat.of B))ᵒᵖ} (τ : (formModPresheaf J P Λ).obj V) (y : (V.unop : Set B)) :
    formModPresheaf.val ((formModPresheafMap J P hΛ).app V τ) y =
      QuotientAddGroup.map (Λ y) (Λ' y) (AddMonoidHom.id _)
        ((hΛ y).trans (AddSubgroup.comap_id (Λ' y)).ge) (formModPresheaf.val τ y) :=
  (rfl)

variable (J P Λ) in
/-- The morphism `P/Λ → P/Λ` reducing modulo the same subgroups is the identity. -/
@[simp]
theorem formModPresheafMap_id :
    formModPresheafMap J P (fun b ↦ le_refl (Λ b)) = 𝟙 (formModPresheaf J P Λ) :=
  NatTrans.ext (funext fun V ↦ ModuleCat.hom_ext (LinearMap.ext fun τ ↦
    DFunLike.congr_fun (formModSectionsMap_id (J := J) (P := P) (Λ := Λ) (V.unop : Set B)) τ))

variable (J P) in
/-- Composing the reductions `P/Λ → P/Λ'` and `P/Λ' → P/Λ''` gives the reduction
`P/Λ → P/Λ''`. -/
@[reassoc (attr := simp)]
theorem formModPresheafMap_comp
    {Λ'' : (b : B) → AddSubgroup (TangentSpace J b →L[ℝ] ℝ)} (hΛ : ∀ b, Λ b ≤ Λ' b)
    (hΛ' : ∀ b, Λ' b ≤ Λ'' b) :
    formModPresheafMap J P hΛ ≫ formModPresheafMap J P hΛ' =
      formModPresheafMap J P fun b ↦ (hΛ b).trans (hΛ' b) :=
  NatTrans.ext (funext fun V ↦ ModuleCat.hom_ext (LinearMap.ext fun τ ↦
    DFunLike.congr_fun (formModSectionsMap_comp hΛ hΛ' (V.unop : Set B)) τ))

end Map

section Inclusion

variable {J P Λ} {P' : (b : B) → AddSubgroup (SmoothForm J B ℝ 1)}

/-- Local one-forms satisfying `P` modulo `Λ` also satisfy any weaker condition `P' ≥ P`. -/
theorem formModSections_mono (hP : ∀ b, P b ≤ P' b) (V : Set B) :
    formModSections J P Λ V ≤ formModSections J P' Λ V := fun τ hτ b ↦ by
  obtain ⟨α, hα, hτα⟩ := mem_formModSections_iff.1 hτ b
  exact ⟨α, hα.mono fun y hy ↦ hP y hy, hτα⟩

variable (J Λ) in
/-- **The inclusion `P/Λ → P'/Λ`** of local one-forms satisfying `P` modulo `Λ` into local
one-forms satisfying a weaker condition `P' ≥ P` modulo `Λ`, as a morphism of presheaves. For the
one-forms closed at each point and `P' = ⊤`, it is the inclusion `Z¹/Λ → Ω¹/Λ`. -/
def formModPresheafInclusion (hP : ∀ b, P b ≤ P' b) :
    formModPresheaf J P Λ ⟶ formModPresheaf J P' Λ where
  app V := ModuleCat.ofHom
    (AddSubgroup.inclusion (formModSections_mono hP (V.unop : Set B))).toIntLinearMap
  naturality _ _ _ := ModuleCat.hom_ext (LinearMap.ext fun _ ↦ Subtype.ext (funext fun _ ↦ rfl))

/-- The inclusion `P/Λ → P'/Λ` keeps the class at every point. -/
@[simp]
theorem formModPresheafInclusion_app_apply (hP : ∀ b, P b ≤ P' b)
    {V : (Opens (TopCat.of B))ᵒᵖ} (τ : (formModPresheaf J P Λ).obj V) (y : (V.unop : Set B)) :
    formModPresheaf.val ((formModPresheafInclusion J Λ hP).app V τ) y =
      formModPresheaf.val τ y :=
  (rfl)

variable (J P Λ) in
/-- The inclusion `P/Λ → P/Λ` for the same condition is the identity. -/
@[simp]
theorem formModPresheafInclusion_id :
    formModPresheafInclusion J Λ (fun b ↦ le_refl (P b)) = 𝟙 (formModPresheaf J P Λ) :=
  NatTrans.ext (funext fun _ ↦ ModuleCat.hom_ext (LinearMap.ext fun _ ↦
    Subtype.ext (funext fun _ ↦ rfl)))

variable (J Λ) in
/-- Composing the inclusions `P/Λ → P'/Λ` and `P'/Λ → P''/Λ` gives the inclusion
`P/Λ → P''/Λ`. -/
@[reassoc (attr := simp)]
theorem formModPresheafInclusion_comp {P'' : (b : B) → AddSubgroup (SmoothForm J B ℝ 1)}
    (hP : ∀ b, P b ≤ P' b) (hP' : ∀ b, P' b ≤ P'' b) :
    formModPresheafInclusion J Λ hP ≫ formModPresheafInclusion J Λ hP' =
      formModPresheafInclusion J Λ fun b ↦ (hP b).trans (hP' b) :=
  NatTrans.ext (funext fun _ ↦ ModuleCat.hom_ext (LinearMap.ext fun _ ↦
    Subtype.ext (funext fun _ ↦ rfl)))

/-- The inclusion `P/Λ → P'/Λ` commutes with the reductions modulo larger subgroups `Λ' ≥ Λ`. -/
@[reassoc]
theorem formModPresheafInclusion_comp_formModPresheafMap
    {Λ' : (b : B) → AddSubgroup (TangentSpace J b →L[ℝ] ℝ)} (hP : ∀ b, P b ≤ P' b)
    (hΛ : ∀ b, Λ b ≤ Λ' b) :
    formModPresheafInclusion J Λ hP ≫ formModPresheafMap J P' hΛ =
      formModPresheafMap J P hΛ ≫ formModPresheafInclusion J Λ' hP :=
  NatTrans.ext (funext fun _ ↦ ModuleCat.hom_ext (LinearMap.ext fun _ ↦
    Subtype.ext (funext fun _ ↦ rfl)))

end Inclusion

end TauCeti
