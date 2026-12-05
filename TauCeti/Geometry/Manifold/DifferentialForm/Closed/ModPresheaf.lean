/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne
public import TauCeti.Geometry.Manifold.DifferentialForm.Poincare
public import TauCeti.Topology.Sheaves.Cech.Cocycle.Basic
import Mathlib.Topology.Sheaves.LocalPredicate
import TauCeti.Topology.Sets.OpenCover

/-!
# Closed one-forms modulo a family of covector subgroups

Let `B` be a manifold modelled on `F` and let `Λ b ≤ T*_b B` be a family of additive subgroups of
its cotangent spaces, for instance the period lattices of a regular Lagrangian torus fibration
over `B`. This file builds the presheaf `Z¹/Λ` of closed one-forms modulo `Λ`
(`TauCeti.closedFormModPresheaf J Λ`), with values in abelian groups (`ℤ`-modules). Over an open
set `V`, its sections are the families `τ b ∈ T*_b B ⧸ Λ b`, `b ∈ V`, which near every point of `V`
are the classes of a smooth one-form closed near that point (`TauCeti.closedFormModSections`).
This concrete description of the quotient of the sheaf of closed one-forms by its subsheaf of
`Λ`-valued ones needs no sheafification, and `Z¹/Λ` is a sheaf
(`TauCeti.closedFormModPresheaf.isSheaf`, bundled as `TauCeti.closedFormModSheaf`): being near
every point the class of a closed one-form is a local condition.

A closed two-form `η` on `B` determines a Čech one-cocycle with values in `Z¹/Λ`. Choose an open
cover `(U i)` of `B` and smooth one-forms `α i` with `dα i = η` on `U i` (such a cover exists
near every point by the Poincaré lemma, `TauCeti.exists_primitiveCover`). On `U i ∩ U j` the
difference `α j - α i` is closed, and its class modulo `Λ` is the **primitive cochain**
(`TauCeti.primitiveCochain`)

`t i j = [α j - α i]`.

It is a one-cocycle (`TauCeti.primitiveCochain_mem_cocycles₁`), and the primitive cocycles of two
families of primitives of `η` on the same cover differ by a coboundary
(`TauCeti.exists_d₀₁_eq_primitiveCochain_sub`), so they have the same class in the degree one Čech
cohomology of the cover (`TauCeti.toHomology_primitiveCocycle_eq`). Informally, this class is the
image of the de Rham class of `η` under the Čech–de Rham isomorphism `H²_dR(B) ≅ H¹(B; Z¹)`
followed by the projection `Z¹ → Z¹/Λ`. For the pullback of the symplectic form along a section of
a regular Lagrangian torus fibration, with its period lattice, the primitive cocycle represents
Duistermaat's Lagrangian class of the fibration, and its class vanishes exactly when the fibration
has a Lagrangian section.

This file proves the parts of that comparison which take place on one cover.

* **Naturality in `Λ`.** For `Λ ≤ Λ'` pointwise, reduction of classes is a morphism of presheaves
  `Z¹/Λ → Z¹/Λ'` (`TauCeti.closedFormModPresheafMap`), and the induced map on degree one Čech
  cohomology sends the class of the primitive cocycle modulo `Λ` to its class modulo `Λ'`
  (`TauCeti.homologyMap_toHomology_primitiveCocycle`). With `Λ = 0`, the presheaf `Z¹/0` is the
  sheaf `Z¹` of closed one-forms, and the class modulo `Λ'` is the image of the class of `η` in
  `H¹(U; Z¹)` under the projection `Z¹ → Z¹/Λ'`.
* **Dependence on the de Rham class.** The class is additive in `η`
  (`TauCeti.toHomology_primitiveCocycle_add`) and only depends on the de Rham class of `η`
  (`TauCeti.toHomology_primitiveCocycle_eq_of_sub_mem_exactForms`); in particular it vanishes for
  exact `η` (`TauCeti.toHomology_primitiveCocycle_eq_zero_of_mem_exactForms`).
* **Injectivity of the Čech–de Rham map.** On a cover of `B`, the class of `η` in `H¹(U; Z¹)`
  vanishes only for exact `η` (`TauCeti.toHomology_primitiveCocycle_bot_eq_zero_iff`): if
  `[α j - α i] = c j - c i` for closed one-forms `c i` on the `U i`, the one-forms `α i - c i` glue
  to a global primitive of `η`.

Every class in `H¹(U; Z¹)` becomes, after restriction to a shrinking `V i ⊆ U i` of the cover,
the class of a closed two-form; this needs partitions of unity and is proved in
`TauCeti.Geometry.Manifold.DifferentialForm.Closed.CechDeRham`. The comparison of classes across
refinements and the independence of the cover are not treated here.

## Main definitions

* `TauCeti.closedFormModSections J Λ V`: the classes modulo `Λ` of local closed one-forms over `V`.
* `TauCeti.closedFormModPresheaf J Λ`: the presheaf `Z¹/Λ` of these classes.
* `TauCeti.closedFormModPresheaf.val`, `TauCeti.closedFormModPresheaf.mk`: the class of a section
  of `Z¹/Λ` at a point, and the section given by a family of classes.
* `TauCeti.closedFormModPresheaf.sectionRep`: the covector field of a section of `Z¹`.
* `TauCeti.primitiveCochain`, `TauCeti.primitiveCocycle`: the Čech one-cocycle `[α j - α i]` of
  local primitives `α i` of a two-form.
* `TauCeti.closedFormModPresheafMap`: the morphism `Z¹/Λ → Z¹/Λ'` for `Λ ≤ Λ'`.

## Main results

* `TauCeti.closedFormModPresheaf.isSheaf`: `Z¹/Λ` is a sheaf.
* `TauCeti.primitiveCochain_mem_cocycles₁`: the primitive cochain is a cocycle.
* `TauCeti.exists_d₀₁_eq_primitiveCochain_sub`, `TauCeti.toHomology_primitiveCocycle_eq`: it does
  not depend on the choice of primitives up to coboundaries.
* `TauCeti.exists_primitiveCover`, `TauCeti.exists_isOpenCover_primitive`: a closed two-form has
  local primitives near every point, so on an open cover of `B`.
* `TauCeti.homologyMap_toHomology_primitiveCocycle`: the class is natural in `Λ`.
* `TauCeti.toHomology_primitiveCocycle_add`,
  `TauCeti.toHomology_primitiveCocycle_eq_of_sub_mem_exactForms`: the class is additive and only
  depends on the de Rham class of the two-form.
* `TauCeti.toHomology_primitiveCocycle_bot_eq_zero_iff`: with values in `Z¹`, the class of a
  two-form on a cover vanishes exactly when the form is exact.

## References

* J. J. Duistermaat, *On global action-angle coordinates*, Comm. Pure Appl. Math. 33 (1980),
  687–706, Section 2 (the sheaf of closed one-forms modulo the period lattice).
* R. Bott and L. W. Tu, *Differential Forms in Algebraic Topology*, Graduate Texts in Mathematics
  82, Springer, 1982, Section 8 (the Čech–de Rham isomorphism).
-/

public section

noncomputable section

open CategoryTheory Opposite TopologicalSpace Filter Set
open scoped ContDiff Manifold Topology

universe u v w

namespace TauCeti

variable {F : Type v} {H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  (J : ModelWithCorners ℝ F H) {B : Type u} [TopologicalSpace B] [ChartedSpace H B]
  [IsManifold J ∞ B] (Λ : (b : B) → AddSubgroup (TangentSpace J b →L[ℝ] ℝ))

/-! ### The presheaf of closed one-forms modulo `Λ` -/

/-- **Local closed one-forms modulo `Λ` over `V`.** The families `τ b ∈ T*_b B ⧸ Λ b`, `b ∈ V`,
which near every point `b` of `V` are the classes of a smooth one-form `α` on `B` with `dα = 0`
near `b`. -/
def closedFormModSections (V : Set B) :
    AddSubgroup ((b : V) → (TangentSpace J (b : B) →L[ℝ] ℝ) ⧸ Λ b) where
  carrier := {τ | ∀ b : V, ∃ α : SmoothForm J B ℝ 1,
    (∀ᶠ y in 𝓝 (b : B), (mextDerivₗ J 1 α).val y = 0) ∧
      ∀ᶠ y in 𝓝 b, τ y = QuotientAddGroup.mk (s := Λ y) (SmoothForm.degreeOneEquiv α y)}
  zero_mem' b := ⟨0, Eventually.of_forall fun _ ↦ by simp, Eventually.of_forall fun _ ↦ by simp⟩
  add_mem' {τ τ'} hτ hτ' b := by
    obtain ⟨α, hα, hτα⟩ := hτ b
    obtain ⟨α', hα', hτα'⟩ := hτ' b
    refine ⟨α + α', (hα.and hα').mono fun y hy ↦ ?_, (hτα.and hτα').mono fun y hy ↦ ?_⟩
    · simp [-mextDerivₗ_apply, hy.1, hy.2]
    · simp [hy.1, hy.2]
  neg_mem' {τ} hτ b := by
    obtain ⟨α, hα, hτα⟩ := hτ b
    refine ⟨-α, hα.mono fun y hy ↦ ?_, hτα.mono fun y hy ↦ ?_⟩
    · simp [-mextDerivₗ_apply, hy]
    · simp [hy]

variable {J Λ} in
theorem mem_closedFormModSections_iff {V : Set B}
    {τ : (b : V) → (TangentSpace J (b : B) →L[ℝ] ℝ) ⧸ Λ b} :
    τ ∈ closedFormModSections J Λ V ↔ ∀ b : V, ∃ α : SmoothForm J B ℝ 1,
      (∀ᶠ y in 𝓝 (b : B), (mextDerivₗ J 1 α).val y = 0) ∧
        ∀ᶠ y in 𝓝 b, τ y = QuotientAddGroup.mk (s := Λ y) (SmoothForm.degreeOneEquiv α y) :=
  Iff.rfl

/-- The class of a smooth one-form which is closed on an open set `V` is a section of `Z¹/Λ` over
`V`. -/
theorem mk_mem_closedFormModSections {V : Set B} (hV : IsOpen V) (α : SmoothForm J B ℝ 1)
    (hα : ∀ y ∈ V, (mextDerivₗ J 1 α).val y = 0) :
    (fun y : V ↦ QuotientAddGroup.mk (s := Λ y) (SmoothForm.degreeOneEquiv α y)) ∈
      closedFormModSections J Λ V :=
  fun b ↦ ⟨α, Filter.mem_of_superset (hV.mem_nhds b.property) hα, Eventually.of_forall fun _ ↦ rfl⟩

/-- Restriction of local closed one-forms modulo `Λ` from `V` to a smaller set `W`. -/
def closedFormModSectionsRestrict {V W : Set B} (hWV : W ⊆ V) :
    closedFormModSections J Λ V →+ closedFormModSections J Λ W where
  toFun τ := ⟨fun y ↦ τ.val (Set.inclusion hWV y), mem_closedFormModSections_iff.2 fun b ↦ by
    obtain ⟨α, hα, hτα⟩ := mem_closedFormModSections_iff.1 τ.property (Set.inclusion hWV b)
    exact ⟨α, hα, (continuous_inclusion hWV).continuousAt.eventually hτα⟩⟩
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Restriction keeps the classes at the points of the smaller set. -/
@[simp]
theorem coe_closedFormModSectionsRestrict_apply {V W : Set B} (hWV : W ⊆ V)
    (τ : closedFormModSections J Λ V) (y : W) :
    (closedFormModSectionsRestrict J Λ hWV τ).val y = τ.val (Set.inclusion hWV y) :=
  (rfl)

/-- **The presheaf `Z¹/Λ` of closed one-forms modulo `Λ`**, with values in `ℤ`-modules: over an
open set `V`, the classes modulo `Λ` of local closed one-forms
(`TauCeti.closedFormModSections`), with
restriction of families. -/
def closedFormModPresheaf : (Opens (TopCat.of B))ᵒᵖ ⥤ ModuleCat.{max u v} ℤ where
  obj V := ModuleCat.of ℤ (closedFormModSections J Λ (V.unop : Set B))
  map f := ModuleCat.ofHom (closedFormModSectionsRestrict J Λ f.unop.le).toIntLinearMap
  map_id _ := ModuleCat.hom_ext (LinearMap.ext fun τ ↦ Subtype.ext (funext fun y ↦
    coe_closedFormModSectionsRestrict_apply J Λ _ τ y))
  map_comp f g := ModuleCat.hom_ext (LinearMap.ext fun τ ↦ Subtype.ext (funext fun y ↦
    (coe_closedFormModSectionsRestrict_apply J Λ _ τ y).trans
      ((coe_closedFormModSectionsRestrict_apply J Λ f.unop.le τ _).symm.trans
        (coe_closedFormModSectionsRestrict_apply J Λ g.unop.le _ y).symm)))

/-- A section of `Z¹/Λ` over `V` is a family of classes over the points of `V`. -/
theorem closedFormModPresheaf_obj (V : (Opens (TopCat.of B))ᵒᵖ) :
    (closedFormModPresheaf J Λ).obj V =
      ModuleCat.of ℤ (closedFormModSections J Λ (V.unop : Set B)) :=
  (rfl)

namespace closedFormModPresheaf

variable {J Λ}

/-- The class at a point `y` of `V` of a section `τ` of `Z¹/Λ` over `V`. -/
def val {V : (Opens (TopCat.of B))ᵒᵖ} (τ : (closedFormModPresheaf J Λ).obj V)
    (y : (V.unop : Set B)) : (TangentSpace J (y : B) →L[ℝ] ℝ) ⧸ Λ y :=
  (τ : closedFormModSections J Λ (V.unop : Set B)).val y

/-- The section of `Z¹/Λ` over an open set `V` given by a family of local closed one-forms modulo
`Λ` over `V`. -/
def mk {V : Opens (TopCat.of B)} (τ : (y : (V : Set B)) → (TangentSpace J (y : B) →L[ℝ] ℝ) ⧸ Λ y)
    (hτ : τ ∈ closedFormModSections J Λ (V : Set B)) : (closedFormModPresheaf J Λ).obj (op V) :=
  (⟨τ, hτ⟩ : closedFormModSections J Λ (V : Set B))

/-- The section built from a family of classes takes these classes at the points. -/
@[simp]
theorem val_mk {V : Opens (TopCat.of B)}
    (τ : (y : (V : Set B)) → (TangentSpace J (y : B) →L[ℝ] ℝ) ⧸ Λ y)
    (hτ : τ ∈ closedFormModSections J Λ (V : Set B)) (y : (V : Set B)) :
    val (mk τ hτ) y = τ y :=
  (rfl)

/-- Two sections of `Z¹/Λ` with the same classes at every point are equal. -/
theorem ext {V : (Opens (TopCat.of B))ᵒᵖ} {τ τ' : (closedFormModPresheaf J Λ).obj V}
    (h : ∀ y, val τ y = val τ' y) : τ = τ' :=
  Subtype.ext (funext h)

/-- A section of `Z¹/Λ` is near every point the class of a one-form closed near that point. -/
theorem exists_eventually_val_eq {V : (Opens (TopCat.of B))ᵒᵖ}
    (τ : (closedFormModPresheaf J Λ).obj V) (b : (V.unop : Set B)) :
    ∃ α : SmoothForm J B ℝ 1, (∀ᶠ y in 𝓝 (b : B), (mextDerivₗ J 1 α).val y = 0) ∧
      ∀ᶠ y in 𝓝 b, val τ y = QuotientAddGroup.mk (s := Λ y) (SmoothForm.degreeOneEquiv α y) :=
  mem_closedFormModSections_iff.1
    (τ : closedFormModSections J Λ (V.unop : Set B)).property b

open Classical in
/-- The covector field of a section `τ` of the sheaf `Z¹` of closed one-forms over `W`: at the
points of `W` the covector whose class modulo `0` is the value of `τ`, and zero elsewhere. -/
def sectionRep {W : Opens (TopCat.of B)}
    (τ : (closedFormModPresheaf J fun b ↦ (⊥ : AddSubgroup (TangentSpace J b →L[ℝ] ℝ))).obj
      (op W)) (y : B) : TangentSpace J y →L[ℝ] ℝ :=
  if hy : y ∈ W then QuotientAddGroup.quotientBot (val τ ⟨y, hy⟩) else 0

/-- At a point of `W`, the covector field of a section of `Z¹` over `W` is the covector whose
class modulo `0` is the value of the section. -/
theorem sectionRep_eq_iff {W : Opens (TopCat.of B)}
    {τ : (closedFormModPresheaf J fun b ↦ (⊥ : AddSubgroup (TangentSpace J b →L[ℝ] ℝ))).obj
      (op W)} {y : B} (hy : y ∈ W) {v : TangentSpace J y →L[ℝ] ℝ} :
    sectionRep τ y = v ↔ val τ ⟨y, hy⟩ = QuotientAddGroup.mk v := by
  rw [sectionRep, dite_eq_left hy, ← AddEquiv.eq_symm_apply,
    QuotientAddGroup.quotientBot_symm_apply]

/-- Near each point of `W`, the covector field of a section of `Z¹` over `W` is the section of a
smooth one-form closed near that point. -/
theorem exists_eventually_sectionRep_eq {W : Opens (TopCat.of B)}
    (τ : (closedFormModPresheaf J fun b ↦ (⊥ : AddSubgroup (TangentSpace J b →L[ℝ] ℝ))).obj
      (op W)) {y : B} (hy : y ∈ W) :
    ∃ γ : SmoothForm J B ℝ 1, (∀ᶠ z in 𝓝 y, (mextDerivₗ J 1 γ).val z = 0) ∧
      ∀ᶠ z in 𝓝 y, sectionRep τ z = SmoothForm.degreeOneEquiv γ z := by
  obtain ⟨γ, hγ, hτγ⟩ := exists_eventually_val_eq τ ⟨y, hy⟩
  rw [nhds_subtype, eventually_comap] at hτγ
  exact ⟨γ, hγ, (hτγ.and (W.isOpen.mem_nhds hy)).mono fun z hz ↦
    (sectionRep_eq_iff hz.2).2 (hz.1 ⟨z, hz.2⟩ rfl)⟩

/-- The covector field of a section of `Z¹` over `W` is smooth at every point of `W`. -/
theorem contMDiffAt_sectionRep {W : Opens (TopCat.of B)}
    (τ : (closedFormModPresheaf J fun b ↦ (⊥ : AddSubgroup (TangentSpace J b →L[ℝ] ℝ))).obj
      (op W)) {y : B} (hy : y ∈ W) :
    ContMDiffAt J (J.prod 𝓘(ℝ, F →L[ℝ] ℝ)) ∞
      (fun z ↦ Bundle.TotalSpace.mk' (F →L[ℝ] ℝ) z (sectionRep τ z)) y := by
  obtain ⟨γ, -, hγ⟩ := exists_eventually_sectionRep_eq τ hy
  exact ((SmoothForm.degreeOneEquiv γ).contMDiff y).congr_of_eventuallyEq
    (hγ.mono fun z hz ↦ congrArg (Bundle.TotalSpace.mk' (F →L[ℝ] ℝ) z) hz)

end closedFormModPresheaf

/-- Restriction in `Z¹/Λ` restricts the family of classes. -/
@[simp]
theorem closedFormModPresheaf_map_apply {V W : (Opens (TopCat.of B))ᵒᵖ} (f : V ⟶ W)
    (τ : (closedFormModPresheaf J Λ).obj V) (y : (W.unop : Set B)) :
    closedFormModPresheaf.val ((closedFormModPresheaf J Λ).map f τ) y =
      closedFormModPresheaf.val τ ⟨y, f.unop.le y.property⟩ :=
  (rfl)

/-- The zero section of `Z¹/Λ` is the family of zero classes. -/
@[simp]
theorem closedFormModPresheaf_zero_apply {V : (Opens (TopCat.of B))ᵒᵖ} (y : (V.unop : Set B)) :
    closedFormModPresheaf.val (0 : (closedFormModPresheaf J Λ).obj V) y = 0 :=
  (rfl)

/-- Sums in `Z¹/Λ` are pointwise sums of classes. -/
@[simp]
theorem closedFormModPresheaf_add_apply {V : (Opens (TopCat.of B))ᵒᵖ}
    (τ τ' : (closedFormModPresheaf J Λ).obj V) (y : (V.unop : Set B)) :
    closedFormModPresheaf.val (τ + τ') y =
      closedFormModPresheaf.val τ y + closedFormModPresheaf.val τ' y :=
  (rfl)

/-- Negatives in `Z¹/Λ` are pointwise negatives of classes. -/
@[simp]
theorem closedFormModPresheaf_neg_apply {V : (Opens (TopCat.of B))ᵒᵖ}
    (τ : (closedFormModPresheaf J Λ).obj V) (y : (V.unop : Set B)) :
    closedFormModPresheaf.val (-τ) y = -closedFormModPresheaf.val τ y :=
  (rfl)

/-- Differences in `Z¹/Λ` are pointwise differences of classes. -/
@[simp]
theorem closedFormModPresheaf_sub_apply {V : (Opens (TopCat.of B))ᵒᵖ}
    (τ τ' : (closedFormModPresheaf J Λ).obj V) (y : (V.unop : Set B)) :
    closedFormModPresheaf.val (τ - τ') y =
      closedFormModPresheaf.val τ y - closedFormModPresheaf.val τ' y :=
  (rfl)

namespace closedFormModPresheaf

variable {J}

/-- At a point of `W`, the class modulo `0` of the covector field of a section of `Z¹` over `W`
is the value of the section. -/
@[simp]
theorem mk_sectionRep {W : Opens (TopCat.of B)}
    (τ : (closedFormModPresheaf J fun b ↦ (⊥ : AddSubgroup (TangentSpace J b →L[ℝ] ℝ))).obj
      (op W)) {y : B} (hy : y ∈ W) :
    (QuotientAddGroup.mk (sectionRep τ y) : (TangentSpace J y →L[ℝ] ℝ) ⧸ (⊥ : AddSubgroup _)) =
      val τ ⟨y, hy⟩ :=
  ((sectionRep_eq_iff hy).1 rfl).symm

/-- The covector field of the zero section of `Z¹` vanishes. -/
@[simp]
theorem sectionRep_zero {W : Opens (TopCat.of B)} (y : B) :
    sectionRep (0 : (closedFormModPresheaf J fun b ↦
      (⊥ : AddSubgroup (TangentSpace J b →L[ℝ] ℝ))).obj (op W)) y = 0 := by
  by_cases hy : y ∈ W
  · rw [sectionRep_eq_iff hy, closedFormModPresheaf_zero_apply, QuotientAddGroup.mk_zero]
  · simp [sectionRep, hy]

/-- The covector field of a sum of sections of `Z¹` is the sum of their covector fields. -/
@[simp]
theorem sectionRep_add {W : Opens (TopCat.of B)}
    (τ τ' : (closedFormModPresheaf J fun b ↦ (⊥ : AddSubgroup (TangentSpace J b →L[ℝ] ℝ))).obj
      (op W)) (y : B) :
    sectionRep (τ + τ') y = sectionRep τ y + sectionRep τ' y := by
  by_cases hy : y ∈ W
  · rw [sectionRep_eq_iff hy, closedFormModPresheaf_add_apply, QuotientAddGroup.mk_add,
      mk_sectionRep, mk_sectionRep]
  · simp [sectionRep, hy]

/-- The covector field of a difference of sections of `Z¹` is the difference of their covector
fields. -/
@[simp]
theorem sectionRep_sub {W : Opens (TopCat.of B)}
    (τ τ' : (closedFormModPresheaf J fun b ↦ (⊥ : AddSubgroup (TangentSpace J b →L[ℝ] ℝ))).obj
      (op W)) (y : B) :
    sectionRep (τ - τ') y = sectionRep τ y - sectionRep τ' y := by
  by_cases hy : y ∈ W
  · rw [sectionRep_eq_iff hy, closedFormModPresheaf_sub_apply, QuotientAddGroup.mk_sub,
      mk_sectionRep, mk_sectionRep]
  · simp [sectionRep, hy]

/-- At a point of the smaller open set, the covector field of the restriction of a section of
`Z¹` is the covector field of the section. -/
@[simp]
theorem sectionRep_map {V W : Opens (TopCat.of B)} (f : op V ⟶ op W)
    (τ : (closedFormModPresheaf J fun b ↦ (⊥ : AddSubgroup (TangentSpace J b →L[ℝ] ℝ))).obj
      (op V)) {y : B} (hy : y ∈ W) :
    sectionRep ((closedFormModPresheaf J _).map f τ) y = sectionRep τ y := by
  rw [sectionRep_eq_iff hy, closedFormModPresheaf_map_apply, mk_sectionRep]

end closedFormModPresheaf

/-- **The Čech coboundary in `Z¹/Λ`**: on `U i ∩ U j`, the coboundary of a zero-cochain `b` is
the family of differences `b j - b i` of classes. -/
theorem closedFormModPresheaf_d₀₁_apply {ι : Type w} (U : ι → Opens (TopCat.of B))
    (b : ∀ i, (closedFormModPresheaf J Λ).obj (op (U i))) (i j : ι)
    (y : ((U i ⊓ U j : Opens (TopCat.of B)) : Set B)) :
    closedFormModPresheaf.val (Topology.CechOne.d₀₁ (closedFormModPresheaf J Λ) U b i j) y =
      closedFormModPresheaf.val (b j) ⟨y, y.property.2⟩ -
        closedFormModPresheaf.val (b i) ⟨y, y.property.1⟩ := by
  rw [Topology.CechOne.d₀₁_apply, closedFormModPresheaf_sub_apply, closedFormModPresheaf_map_apply,
    closedFormModPresheaf_map_apply]

/-! ### The sheaf property -/

namespace closedFormModPresheaf

variable {J}

/-- Lying in `TauCeti.closedFormModSections`, as a local predicate on families of classes. -/
private def localPredicate :
    TopCat.LocalPredicate fun b : TopCat.of B ↦ (TangentSpace J (b : B) →L[ℝ] ℝ) ⧸ Λ b where
  pred {V} τ := τ ∈ closedFormModSections J Λ (V : Set B)
  res {W V} i τ hτ := mem_closedFormModSections_iff.2 fun b ↦ by
    obtain ⟨α, hα, hτα⟩ := mem_closedFormModSections_iff.1 hτ ⟨b, i.le b.property⟩
    exact ⟨α, hα, (continuous_inclusion i.le).continuousAt.eventually hτα⟩
  locality {V} τ hτ := mem_closedFormModSections_iff.2 fun b ↦ by
    -- near `b`, the family is the restriction of a section over a smaller open `W`
    obtain ⟨W, hbW, i, hW⟩ := hτ b
    obtain ⟨α, hα, hτα⟩ := mem_closedFormModSections_iff.1 hW ⟨b, hbW⟩
    refine ⟨α, hα, ?_⟩
    rw [← (Opens.isOpenEmbedding_of_le i.le).map_nhds_eq ⟨b, hbW⟩, eventually_map]
    exact hτα

/-- The sections of `Z¹/Λ` over `V` are the families of classes satisfying the local
predicate. -/
private def sectionsEquiv (V : (Opens (TopCat.of B))ᵒᵖ) :
    (TopCat.subpresheafToTypes (localPredicate (J := J) Λ).toPrelocalPredicate).obj V ≃
      (closedFormModPresheaf J Λ ⋙ forget (ModuleCat.{max u v} ℤ)).obj V where
  toFun τ := mk τ.val τ.property
  invFun τ := ⟨val τ, mem_closedFormModSections_iff.2 (exists_eventually_val_eq τ)⟩
  left_inv _ := Subtype.ext (funext fun y ↦ val_mk _ _ y)
  right_inv _ := ext fun y ↦ val_mk _ _ y

private theorem val_sectionsEquiv {V : (Opens (TopCat.of B))ᵒᵖ}
    (τ : (TopCat.subpresheafToTypes (localPredicate (J := J) Λ).toPrelocalPredicate).obj V)
    (y : (V.unop : Set B)) : val (sectionsEquiv Λ V τ) y = τ.val y :=
  val_mk _ _ y

variable (J) in
/-- **`Z¹/Λ` is a sheaf**: its sections are the families of classes which near every point are
classes of a closed one-form, a local condition. -/
theorem isSheaf : TopCat.Presheaf.IsSheaf (closedFormModPresheaf J Λ) := by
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
    (closedFormModPresheaf_map_apply J Λ f _ y).symm)

end closedFormModPresheaf

/-- **The sheaf `Z¹/Λ` of closed one-forms modulo `Λ`**: the presheaf
`TauCeti.closedFormModPresheaf J Λ`, which is a sheaf (`TauCeti.closedFormModPresheaf.isSheaf`). -/
@[expose] def closedFormModSheaf : TopCat.Sheaf (ModuleCat.{max u v} ℤ) (TopCat.of B) where
  obj := closedFormModPresheaf J Λ
  property := closedFormModPresheaf.isSheaf J Λ

/-- The underlying presheaf of `Z¹/Λ` is `TauCeti.closedFormModPresheaf J Λ`. -/
@[simp]
theorem closedFormModSheaf_obj : (closedFormModSheaf J Λ).obj = closedFormModPresheaf J Λ :=
  (rfl)

/-! ### The primitive cocycle of a closed two-form -/

section Primitive

variable {J} {ι : Type w} (U : ι → Opens (TopCat.of B)) (α : ι → SmoothForm J B ℝ 1)
  (η : SmoothForm J B ℝ 2)

/-- **The primitive cochain** of local primitives `α i` of a two-form `η` on the members `U i` of a
family of opens: on `U i ∩ U j` the class modulo `Λ` of the closed one-form `α j - α i`. -/
def primitiveCochain (hα : ∀ i, ∀ y ∈ U i, (mextDerivₗ J 1 (α i)).val y = η.val y) (i j : ι) :
    (closedFormModPresheaf J Λ).obj (op (U i ⊓ U j)) :=
  closedFormModPresheaf.mk _ <| mk_mem_closedFormModSections J Λ (U i ⊓ U j).isOpen (α j - α i)
    fun y hy ↦ SmoothForm.mextDerivₗ_sub_apply_eq_zero ((hα j y hy.2).trans (hα i y hy.1).symm)

variable {U α η} (hα : ∀ i, ∀ y ∈ U i, (mextDerivₗ J 1 (α i)).val y = η.val y)

/-- The primitive cochain at a point of `U i ∩ U j` is the class of `α j - α i` there. -/
@[simp]
theorem primitiveCochain_apply (i j : ι) (y : ((U i ⊓ U j : Opens (TopCat.of B)) : Set B)) :
    closedFormModPresheaf.val (primitiveCochain Λ U α η hα i j) y =
      QuotientAddGroup.mk (s := Λ y) (SmoothForm.degreeOneEquiv (α j - α i) y) :=
  (rfl)

/-- The primitive cochain of a constant family of primitives `a` is zero, since `a - a = 0`. -/
@[simp]
theorem primitiveCochain_const (a : SmoothForm J B ℝ 1)
    (ha : ∀ i, ∀ y ∈ U i, (mextDerivₗ J 1 a).val y = η.val y) :
    primitiveCochain Λ U (fun _ ↦ a) η ha = 0 := by
  funext i j
  refine closedFormModPresheaf.ext fun y ↦ ?_
  simp

/-- **The primitive cochain is a Čech one-cocycle**: on `U i ∩ U j ∩ U k`,
`[α k - α j] - [α k - α i] + [α j - α i] = 0`. -/
theorem primitiveCochain_mem_cocycles₁ :
    primitiveCochain Λ U α η hα ∈ Topology.CechOne.cocycles₁ (closedFormModPresheaf J Λ) U := by
  rw [Topology.CechOne.mem_cocycles₁_iff]
  intro i j k
  refine closedFormModPresheaf.ext fun y ↦ ?_
  have h0 : SmoothForm.degreeOneEquiv (α k - α j) y - SmoothForm.degreeOneEquiv (α k - α i) y +
      SmoothForm.degreeOneEquiv (α j - α i) y = 0 := by
    simp only [SmoothForm.degreeOneEquiv_sub_apply]
    abel
  -- Pointwise, the alternating sum of the classes is the class of the alternating sum `h0`.
  simp only [closedFormModPresheaf_add_apply, closedFormModPresheaf_sub_apply,
    closedFormModPresheaf_map_apply, primitiveCochain_apply,
    closedFormModPresheaf_zero_apply, ← QuotientAddGroup.mk_sub, ← QuotientAddGroup.mk_add, h0,
    QuotientAddGroup.mk_zero]

/-- **The primitive cocycle** of local primitives `α i` of a two-form on the members `U i`. -/
def primitiveCocycle : Topology.CechOne.cocycles₁ (closedFormModPresheaf J Λ) U :=
  ⟨primitiveCochain Λ U α η hα, primitiveCochain_mem_cocycles₁ Λ hα⟩

@[simp]
theorem coe_primitiveCocycle :
    (primitiveCocycle Λ hα : ∀ i j, (closedFormModPresheaf J Λ).obj (op (U i ⊓ U j))) =
      primitiveCochain Λ U α η hα :=
  (rfl)

/-- **The primitive cocycle does not depend on the primitives, up to coboundaries.** If `α i` and
`α' i` are both primitives of `η` on `U i`, the classes of the closed one-forms `α' i - α i` on the
`U i` form a zero-cochain whose coboundary is the difference of the two primitive cochains. -/
theorem exists_d₀₁_eq_primitiveCochain_sub {α' : ι → SmoothForm J B ℝ 1}
    (hα' : ∀ i, ∀ y ∈ U i, (mextDerivₗ J 1 (α' i)).val y = η.val y) :
    ∃ b : ∀ i, (closedFormModPresheaf J Λ).obj (op (U i)),
      Topology.CechOne.d₀₁ (closedFormModPresheaf J Λ) U b =
        primitiveCochain Λ U α' η hα' - primitiveCochain Λ U α η hα := by
  -- The classes of the closed one-forms `α' i - α i` on the `U i`.
  let b : ∀ i, (closedFormModPresheaf J Λ).obj (op (U i)) := fun i ↦
    closedFormModPresheaf.mk _ <| mk_mem_closedFormModSections J Λ (U i).isOpen (α' i - α i)
      fun y hy ↦ SmoothForm.mextDerivₗ_sub_apply_eq_zero ((hα' i y hy).trans (hα i y hy).symm)
  refine ⟨b, ?_⟩
  funext i j
  refine closedFormModPresheaf.ext fun y ↦ ?_
  have h0 : SmoothForm.degreeOneEquiv (α' j - α j) y - SmoothForm.degreeOneEquiv (α' i - α i) y =
      SmoothForm.degreeOneEquiv (α' j - α' i) y - SmoothForm.degreeOneEquiv (α j - α i) y := by
    simp only [SmoothForm.degreeOneEquiv_sub_apply]
    abel
  rw [closedFormModPresheaf_d₀₁_apply]
  simp only [Pi.sub_apply, closedFormModPresheaf_sub_apply, primitiveCochain_apply, b,
    closedFormModPresheaf.val_mk, ← QuotientAddGroup.mk_sub, h0]

variable {Λ hα} in
/-- **The coboundary equation at a point.** If the primitive cochain `[α j - α i]` is the coboundary
of classes `c i` on the `U i`, then at a point `y` of `U i ∩ U k` the covectors `α i - r i` and
`α k - r k` differ by an element of `Λ y`, for the representatives `r` of the classes `c` at `y`. -/
theorem sub_mem_of_d₀₁_eq_primitiveCochain {c : ∀ i, (closedFormModPresheaf J Λ).obj (op (U i))}
    (hc : Topology.CechOne.d₀₁ (closedFormModPresheaf J Λ) U c = primitiveCochain Λ U α η hα)
    {i k : ι} {y : B} (hi : y ∈ U i) (hk : y ∈ U k) :
    (SmoothForm.degreeOneEquiv (α i) y - (closedFormModPresheaf.val (c i) ⟨y, hi⟩).out) -
      (SmoothForm.degreeOneEquiv (α k) y - (closedFormModPresheaf.val (c k) ⟨y, hk⟩).out) ∈
        Λ y := by
  -- The coboundary equation on `U k ∩ U i`, at `y`.
  have hcy := (closedFormModPresheaf_d₀₁_apply J Λ U c k i ⟨y, hk, hi⟩).symm.trans
    (congrArg (closedFormModPresheaf.val (V := op (U k ⊓ U i)) · ⟨y, hk, hi⟩)
      (congrFun (congrFun hc k) i))
  rw [primitiveCochain_apply, ← QuotientAddGroup.out_eq' (closedFormModPresheaf.val (c i) _),
    ← QuotientAddGroup.out_eq' (closedFormModPresheaf.val (c k) _), ← QuotientAddGroup.mk_sub,
    eq_comm, QuotientAddGroup.eq_iff_sub_mem, SmoothForm.degreeOneEquiv_sub_apply] at hcy
  rwa [sub_sub_sub_comm]

end Primitive

section Cohomology

variable {J} {ι : Type u} {U : ι → Opens (TopCat.of B)} {η : SmoothForm J B ℝ 2}
  {α α' : ι → SmoothForm J B ℝ 1}

/-- **The class of the primitive cocycle** in the degree one Čech cohomology of the cover does not
depend on the choice of the local primitives of `η`. -/
theorem toHomology_primitiveCocycle_eq
    (hα : ∀ i, ∀ y ∈ U i, (mextDerivₗ J 1 (α i)).val y = η.val y)
    (hα' : ∀ i, ∀ y ∈ U i, (mextDerivₗ J 1 (α' i)).val y = η.val y) :
    Topology.CechOne.toHomology (closedFormModPresheaf J Λ) U (primitiveCocycle Λ hα') =
      Topology.CechOne.toHomology (closedFormModPresheaf J Λ) U (primitiveCocycle Λ hα) := by
  rw [Topology.CechOne.toHomology_eq_iff, coe_primitiveCocycle, coe_primitiveCocycle]
  exact exists_d₀₁_eq_primitiveCochain_sub Λ hα hα'

end Cohomology

/-! ### Local primitives of a closed two-form -/

variable {J} in
/-- **A closed two-form has local primitives**: every point `b` has an open neighbourhood `U b`
carrying a smooth one-form `α b` on `B` with `dα b = η` on `U b`, by the Poincaré lemma. -/
theorem exists_primitiveCover [FiniteDimensional ℝ F] [T2Space B] {η : SmoothForm J B ℝ 2}
    (hη : η.IsClosed) :
    ∃ (U : B → Opens (TopCat.of B)) (α : B → SmoothForm J B ℝ 1), (∀ b, b ∈ U b) ∧
      ∀ b, ∀ y ∈ U b, (mextDerivₗ J 1 (α b)).val y = η.val y := by
  choose V hV ψ hψ hdψ using fun b : B ↦ exists_mextDeriv_eq_nhds (r := ⊤) le_top η.isSmoothForm
    (Eventually.of_forall fun y ↦ congrFun ((SmoothForm.isClosed_def η).1 hη) y)
  refine ⟨fun b ↦ ⟨interior (V b), isOpen_interior⟩, fun b ↦ ⟨ψ b, (hψ b).mem_smoothBundleForms⟩,
    fun b ↦ mem_interior_iff_mem_nhds.2 (hV b), fun b y hy ↦ ?_⟩
  rw [mextDerivₗ_apply]
  exact hdψ b y (interior_subset hy)

variable {J} in
/-- A closed two-form has local primitives on an open cover of `B` indexed by its points. -/
theorem exists_isOpenCover_primitive [FiniteDimensional ℝ F] [T2Space B]
    {η : SmoothForm J B ℝ 2} (hη : η.IsClosed) :
    ∃ (U : B → Opens (TopCat.of B)) (α : B → SmoothForm J B ℝ 1), IsOpenCover U ∧
      ∀ b, ∀ y ∈ U b, (mextDerivₗ J 1 (α b)).val y = η.val y := by
  obtain ⟨U, α, hU, hα⟩ := exists_primitiveCover hη
  exact ⟨U, α, IsOpenCover.of_forall_exists_mem fun b ↦ ⟨b, hU b⟩, hα⟩

/-! ### Changing the subgroups -/

section Map

variable {J Λ} {Λ' : (b : B) → AddSubgroup (TangentSpace J b →L[ℝ] ℝ)}

/-- **Reduction modulo a larger family of subgroups.** If `Λ b ≤ Λ' b` at every point, reducing the
classes modulo `Λ'` sends local closed one-forms modulo `Λ` to local closed one-forms modulo `Λ'`.
For `Λ = 0` this is the projection `Z¹ → Z¹/Λ'`. -/
def closedFormModSectionsMap (hΛ : ∀ b, Λ b ≤ Λ' b) (V : Set B) :
    closedFormModSections J Λ V →+ closedFormModSections J Λ' V where
  toFun τ := ⟨fun y ↦ QuotientAddGroup.map (Λ y) (Λ' y) (AddMonoidHom.id _)
      ((hΛ y).trans (AddSubgroup.comap_id (Λ' y)).ge) (τ.val y),
    mem_closedFormModSections_iff.2 fun b ↦ by
    obtain ⟨α, hα, hτα⟩ := mem_closedFormModSections_iff.1 τ.property b
    exact ⟨α, hα, hτα.mono fun y hy ↦ by rw [hy, QuotientAddGroup.map_mk, AddMonoidHom.id_apply]⟩⟩
  map_zero' := Subtype.ext (funext fun _ ↦ map_zero _)
  map_add' _ _ := Subtype.ext (funext fun _ ↦ map_add _ _ _)

/-- Reduction modulo a larger family of subgroups reduces the class at every point. -/
@[simp]
theorem coe_closedFormModSectionsMap_apply (hΛ : ∀ b, Λ b ≤ Λ' b) {V : Set B}
    (τ : closedFormModSections J Λ V) (y : V) :
    (closedFormModSectionsMap hΛ V τ).val y = QuotientAddGroup.map (Λ y) (Λ' y)
      (AddMonoidHom.id _) ((hΛ y).trans (AddSubgroup.comap_id (Λ' y)).ge) (τ.val y) :=
  (rfl)

/-- Reduction modulo the same subgroups is the identity. -/
@[simp]
theorem closedFormModSectionsMap_id (V : Set B) :
    closedFormModSectionsMap (fun b ↦ le_refl (Λ b)) V = AddMonoidHom.id _ :=
  AddMonoidHom.ext fun _ ↦ Subtype.ext (funext fun _ ↦ QuotientAddGroup.map_id_apply _ _ _)

/-- Reducing modulo `Λ'` and then modulo `Λ'' ≥ Λ'` is reducing modulo `Λ''`. -/
@[simp]
theorem closedFormModSectionsMap_comp {Λ'' : (b : B) → AddSubgroup (TangentSpace J b →L[ℝ] ℝ)}
    (hΛ : ∀ b, Λ b ≤ Λ' b) (hΛ' : ∀ b, Λ' b ≤ Λ'' b) (V : Set B) :
    (closedFormModSectionsMap hΛ' V).comp (closedFormModSectionsMap hΛ V) =
      closedFormModSectionsMap (fun b ↦ (hΛ b).trans (hΛ' b)) V :=
  AddMonoidHom.ext fun τ ↦ Subtype.ext (funext fun y ↦
    QuotientAddGroup.map_map _ _ _ _ _ _ _ _ (τ.val y))

variable (J) in
/-- **The morphism of presheaves `Z¹/Λ → Z¹/Λ'`** reducing classes modulo the larger subgroups
`Λ' b ≥ Λ b`. For `Λ = 0` it is the projection `Z¹ → Z¹/Λ'` from the sheaf of closed one-forms. -/
def closedFormModPresheafMap (hΛ : ∀ b, Λ b ≤ Λ' b) :
    closedFormModPresheaf J Λ ⟶ closedFormModPresheaf J Λ' where
  app V := ModuleCat.ofHom (closedFormModSectionsMap hΛ (V.unop : Set B)).toIntLinearMap
  naturality _ _ _ := ModuleCat.hom_ext (LinearMap.ext fun _ ↦ Subtype.ext (funext fun _ ↦ rfl))

/-- The morphism `Z¹/Λ → Z¹/Λ'` reduces the class at every point modulo `Λ'`. -/
@[simp]
theorem closedFormModPresheafMap_app_apply (hΛ : ∀ b, Λ b ≤ Λ' b)
    {V : (Opens (TopCat.of B))ᵒᵖ} (τ : (closedFormModPresheaf J Λ).obj V) (y : (V.unop : Set B)) :
    closedFormModPresheaf.val ((closedFormModPresheafMap J hΛ).app V τ) y =
      QuotientAddGroup.map (Λ y) (Λ' y) (AddMonoidHom.id _)
        ((hΛ y).trans (AddSubgroup.comap_id (Λ' y)).ge) (closedFormModPresheaf.val τ y) :=
  (rfl)

variable (J Λ) in
/-- The morphism `Z¹/Λ → Z¹/Λ` reducing modulo the same subgroups is the identity. -/
@[simp]
theorem closedFormModPresheafMap_id :
    closedFormModPresheafMap J (fun b ↦ le_refl (Λ b)) = 𝟙 (closedFormModPresheaf J Λ) :=
  NatTrans.ext (funext fun V ↦ ModuleCat.hom_ext (LinearMap.ext fun τ ↦
    DFunLike.congr_fun (closedFormModSectionsMap_id (J := J) (Λ := Λ) (V.unop : Set B)) τ))

variable (J) in
/-- Composing the reductions `Z¹/Λ → Z¹/Λ'` and `Z¹/Λ' → Z¹/Λ''` gives the reduction
`Z¹/Λ → Z¹/Λ''`. -/
@[reassoc (attr := simp)]
theorem closedFormModPresheafMap_comp
    {Λ'' : (b : B) → AddSubgroup (TangentSpace J b →L[ℝ] ℝ)} (hΛ : ∀ b, Λ b ≤ Λ' b)
    (hΛ' : ∀ b, Λ' b ≤ Λ'' b) :
    closedFormModPresheafMap J hΛ ≫ closedFormModPresheafMap J hΛ' =
      closedFormModPresheafMap J fun b ↦ (hΛ b).trans (hΛ' b) :=
  NatTrans.ext (funext fun V ↦ ModuleCat.hom_ext (LinearMap.ext fun τ ↦
    DFunLike.congr_fun (closedFormModSectionsMap_comp hΛ hΛ' (V.unop : Set B)) τ))

section Primitive

variable {ι : Type w} {U : ι → Opens (TopCat.of B)} {α : ι → SmoothForm J B ℝ 1}
  {η : SmoothForm J B ℝ 2} (hα : ∀ i, ∀ y ∈ U i, (mextDerivₗ J 1 (α i)).val y = η.val y)

/-- **The primitive cochain is natural in the subgroups**: reducing the primitive cochain of `η`
modulo `Λ` further modulo `Λ' ≥ Λ` gives its primitive cochain modulo `Λ'`. -/
@[simp]
theorem cochainsMap₁OfHom_primitiveCochain (hΛ : ∀ b, Λ b ≤ Λ' b) :
    Topology.CechOne.cochainsMap₁OfHom U (closedFormModPresheafMap J hΛ)
        (primitiveCochain Λ U α η hα) = primitiveCochain Λ' U α η hα := by
  funext i j
  exact closedFormModPresheaf.ext fun y ↦ by
    simp

/-- The primitive cocycle is natural in the subgroups. -/
@[simp]
theorem cocyclesMap₁OfHom_primitiveCocycle (hΛ : ∀ b, Λ b ≤ Λ' b) :
    Topology.CechOne.cocyclesMap₁OfHom U (closedFormModPresheafMap J hΛ)
        (primitiveCocycle Λ hα) = primitiveCocycle Λ' hα :=
  Subtype.ext <| by
    rw [Topology.CechOne.cocyclesMap₁OfHom_apply_coe, coe_primitiveCocycle, coe_primitiveCocycle,
      cochainsMap₁OfHom_primitiveCochain]

end Primitive

section Cohomology

variable {ι : Type u} {U : ι → Opens (TopCat.of B)} {α : ι → SmoothForm J B ℝ 1}
  {η : SmoothForm J B ℝ 2}

/-- **The class of the primitive cocycle is natural in the subgroups.** For `Λ ≤ Λ'`, the map
`H¹(U; Z¹/Λ) → H¹(U; Z¹/Λ')` on degree one Čech cohomology induced by `Z¹/Λ → Z¹/Λ'` sends the
class of the primitive cocycle of `η` modulo `Λ` to its class modulo `Λ'`. For `Λ = 0`: the class
modulo `Λ'` is the image of the class of `η` in `H¹(U; Z¹)` under the projection `Z¹ → Z¹/Λ'`. -/
theorem homologyMap_toHomology_primitiveCocycle (hΛ : ∀ b, Λ b ≤ Λ' b)
    (hα : ∀ i, ∀ y ∈ U i, (mextDerivₗ J 1 (α i)).val y = η.val y) :
    HomologicalComplex.homologyMap ((cechComplexFunctor U).map (closedFormModPresheafMap J hΛ)) 1
        (Topology.CechOne.toHomology (closedFormModPresheaf J Λ) U (primitiveCocycle Λ hα)) =
      Topology.CechOne.toHomology (closedFormModPresheaf J Λ') U (primitiveCocycle Λ' hα) := by
  rw [← Topology.CechOne.toHomology_cocyclesMap₁OfHom, cocyclesMap₁OfHom_primitiveCocycle]

end Cohomology

end Map

/-! ### Dependence on the de Rham class -/

section DeRham

variable {J} {ι : Type w} {U : ι → Opens (TopCat.of B)} {α α' : ι → SmoothForm J B ℝ 1}
  {η η' : SmoothForm J B ℝ 2}

/-- Local primitives `α i` of `η` and `α' i` of `η'` on the `U i` add up to local primitives of
`η + η'`. -/
theorem mextDerivₗ_add_eq_on_cover (hα : ∀ i, ∀ y ∈ U i, (mextDerivₗ J 1 (α i)).val y = η.val y)
    (hα' : ∀ i, ∀ y ∈ U i, (mextDerivₗ J 1 (α' i)).val y = η'.val y) :
    ∀ i, ∀ y ∈ U i, (mextDerivₗ J 1 ((α + α') i)).val y = (η + η').val y := fun i y hy ↦ by
  rw [Pi.add_apply, map_add, AddMemClass.coe_add, Pi.add_apply, hα i y hy, hα' i y hy,
    AddMemClass.coe_add, Pi.add_apply]

/-- **The primitive cochain is additive**: the primitives `α i + α' i` of `η + η'` have as
primitive cochain the sum of the primitive cochains of `η` and `η'`. -/
theorem primitiveCochain_add
    (hα : ∀ i, ∀ y ∈ U i, (mextDerivₗ J 1 (α i)).val y = η.val y)
    (hα' : ∀ i, ∀ y ∈ U i, (mextDerivₗ J 1 (α' i)).val y = η'.val y) :
    primitiveCochain Λ U (α + α') (η + η') (mextDerivₗ_add_eq_on_cover hα hα') =
      primitiveCochain Λ U α η hα + primitiveCochain Λ U α' η' hα' := by
  funext i j
  refine closedFormModPresheaf.ext fun y ↦ ?_
  have h0 : SmoothForm.degreeOneEquiv (α j + α' j - (α i + α' i)) y =
      SmoothForm.degreeOneEquiv (α j - α i) y + SmoothForm.degreeOneEquiv (α' j - α' i) y := by
    simp only [SmoothForm.degreeOneEquiv_sub_apply, map_add, ContMDiffSection.coe_add,
      Pi.add_apply]
    abel
  simp only [Pi.add_apply, closedFormModPresheaf_add_apply, primitiveCochain_apply, h0,
    QuotientAddGroup.mk_add]

/-- **A global shift of the primitives does not change the primitive cochain**: if `α' i = α i + β`
for one smooth one-form `β` on `B`, the closed forms `α' j - α' i` and `α j - α i` agree. -/
theorem primitiveCochain_eq_of_eq_add
    (hα : ∀ i, ∀ y ∈ U i, (mextDerivₗ J 1 (α i)).val y = η.val y)
    (hα' : ∀ i, ∀ y ∈ U i, (mextDerivₗ J 1 (α' i)).val y = η'.val y) {β : SmoothForm J B ℝ 1}
    (hβ : ∀ i, α' i = α i + β) :
    primitiveCochain Λ U α' η' hα' = primitiveCochain Λ U α η hα := by
  funext i j
  refine closedFormModPresheaf.ext fun y ↦ ?_
  rw [primitiveCochain_apply, primitiveCochain_apply, hβ i, hβ j, add_sub_add_right_eq_sub]

/-- **The primitive cochain of an exact form is a coboundary.** If `η = dβ`, the classes of the
closed one-forms `α i - β` on the `U i` have the primitive cochain `[α j - α i]` as coboundary. -/
theorem exists_d₀₁_eq_primitiveCochain_of_mextDerivₗ_eq {β : SmoothForm J B ℝ 1}
    (hβ : mextDerivₗ J 1 β = η) (hα : ∀ i, ∀ y ∈ U i, (mextDerivₗ J 1 (α i)).val y = η.val y) :
    ∃ b : ∀ i, (closedFormModPresheaf J Λ).obj (op (U i)),
      Topology.CechOne.d₀₁ (closedFormModPresheaf J Λ) U b = primitiveCochain Λ U α η hα := by
  -- Compare with the constant primitives `β`, whose primitive cochain vanishes.
  have hβU : ∀ i, ∀ y ∈ U i, (mextDerivₗ J 1 ((fun _ ↦ β) i)).val y = η.val y :=
    fun _ _ _ ↦ by rw [hβ]
  obtain ⟨b, hb⟩ := exists_d₀₁_eq_primitiveCochain_sub Λ hβU hα
  refine ⟨b, hb.trans (sub_eq_self.2 ?_)⟩
  funext i j
  exact closedFormModPresheaf.ext fun y ↦ by simp

/-- **The primitive cochain modulo `0` is a coboundary only for exact forms.** Let `(U i)` cover `B`
and let `α i` be primitives of `η` on `U i`. If the primitive cochain `[α j - α i]` with values in
the sheaf `Z¹` of closed one-forms (the subgroups `Λ b = 0`) is the coboundary of closed one-forms
`c i` on the `U i`, the one-forms `α i - c i` agree on the overlaps and glue to a global primitive
of `η`. -/
theorem exists_mextDerivₗ_eq_of_d₀₁_eq_primitiveCochain (hU : ∀ b, ∃ i, b ∈ U i)
    {hα : ∀ i, ∀ y ∈ U i, (mextDerivₗ J 1 (α i)).val y = η.val y}
    {c : ∀ i, (closedFormModPresheaf J fun b ↦
      (⊥ : AddSubgroup (TangentSpace J b →L[ℝ] ℝ))).obj (op (U i))}
    (hc : Topology.CechOne.d₀₁ (closedFormModPresheaf J fun _ ↦ ⊥) U c =
      primitiveCochain (fun _ ↦ ⊥) U α η hα) :
    ∃ β : SmoothForm J B ℝ 1, mextDerivₗ J 1 β = η := by
  choose idx hidx using hU
  -- Modulo `0`, a class is the class of the covector field of the section.
  have hrep {i : ι} {y : B} (hy : y ∈ U i) :
      (closedFormModPresheaf.val (c i) ⟨y, hy⟩).out = closedFormModPresheaf.sectionRep (c i) y :=
    ((closedFormModPresheaf.sectionRep_eq_iff hy).2 (QuotientAddGroup.out_eq' _).symm).symm
  -- The glued covector field: `α i - c i` for a chosen index `i` of each point.
  set g : (y : B) → TangentSpace J y →L[ℝ] ℝ := fun y ↦
    SmoothForm.degreeOneEquiv (α (idx y)) y - closedFormModPresheaf.sectionRep (c (idx y)) y
  -- On `U i`, it is `α i - c i`, by the coboundary equation on `U i ∩ U (idx y)`.
  have hgi {i : ι} {y : B} (hy : y ∈ U i) :
      g y = SmoothForm.degreeOneEquiv (α i) y - closedFormModPresheaf.sectionRep (c i) y := by
    have h := sub_eq_zero.1 (AddSubgroup.mem_bot.1
      (sub_mem_of_d₀₁_eq_primitiveCochain hc hy (hidx y)))
    rw [hrep, hrep] at h
    exact h.symm
  -- Near each point `b`, it is the section of the smooth one-form `α i - γ` with `dγ = 0` at `b`.
  have hloc (b : B) : ∃ φ : SmoothForm J B ℝ 1,
      (∀ᶠ y in 𝓝 b, g y = SmoothForm.degreeOneEquiv φ y) ∧
        (mextDerivₗ J 1 φ).val b = η.val b := by
    obtain ⟨γ, hγ, hcγ⟩ :=
      closedFormModPresheaf.exists_eventually_sectionRep_eq (c (idx b)) (hidx b)
    refine ⟨α (idx b) - γ, (hcγ.and ((U (idx b)).isOpen.mem_nhds (hidx b))).mono
      fun y hy ↦ ?_, ?_⟩
    · rw [hgi hy.2, hy.1, SmoothForm.degreeOneEquiv_sub_apply]
    · rw [SmoothForm.mextDerivₗ_sub_apply, hα _ b (hidx b), hγ.self_of_nhds, sub_zero]
  choose φ hgφ hdφ using hloc
  -- `g` is smooth, being near every point the section of a smooth one-form.
  let s : ContMDiffSection J (F →L[ℝ] ℝ) ∞ (fun y : B ↦ TangentSpace J y →L[ℝ] ℝ) :=
    ⟨g, fun b ↦ ((SmoothForm.degreeOneEquiv (φ b)).contMDiff b).congr_of_eventuallyEq
      ((hgφ b).mono fun y hy ↦ congrArg (Bundle.TotalSpace.mk' (F →L[ℝ] ℝ) y) hy)⟩
  refine ⟨SmoothForm.degreeOneEquiv.symm s, Subtype.ext (funext fun b ↦ ?_)⟩
  -- Near `b` the glued form is `φ b`, so its exterior derivative at `b` is that of `φ b`.
  have hb : ∀ᶠ y in 𝓝 b, (SmoothForm.degreeOneEquiv.symm s).val y = (φ b).val y :=
    (hgφ b).mono fun y hy ↦ SmoothForm.degreeOneEquiv_apply_inj.1 (by
      rw [LinearEquiv.apply_symm_apply]
      exact hy)
  rw [← hdφ b, mextDerivₗ_apply, mextDerivₗ_apply, mextDeriv_congr_of_eventuallyEq hb]

end DeRham

section DeRhamCohomology

variable {J} {ι : Type u} {U : ι → Opens (TopCat.of B)} {α α' : ι → SmoothForm J B ℝ 1}
  {η η' : SmoothForm J B ℝ 2}

/-- **The class of the primitive cocycle is additive** in the closed two-form. -/
theorem toHomology_primitiveCocycle_add
    (hα : ∀ i, ∀ y ∈ U i, (mextDerivₗ J 1 (α i)).val y = η.val y)
    (hα' : ∀ i, ∀ y ∈ U i, (mextDerivₗ J 1 (α' i)).val y = η'.val y) :
    Topology.CechOne.toHomology (closedFormModPresheaf J Λ) U
        (primitiveCocycle Λ (mextDerivₗ_add_eq_on_cover hα hα')) =
      Topology.CechOne.toHomology (closedFormModPresheaf J Λ) U (primitiveCocycle Λ hα) +
        Topology.CechOne.toHomology (closedFormModPresheaf J Λ) U (primitiveCocycle Λ hα') := by
  rw [← map_add]
  exact congrArg _ (Subtype.ext (primitiveCochain_add Λ hα hα'))

/-- **The class of the primitive cocycle only depends on the de Rham class** of the closed
two-form: if `η' - η` is exact, local primitives of `η` and of `η'` on the same opens give the same
class in degree one Čech cohomology with values in `Z¹/Λ`. -/
theorem toHomology_primitiveCocycle_eq_of_sub_mem_exactForms
    (hα : ∀ i, ∀ y ∈ U i, (mextDerivₗ J 1 (α i)).val y = η.val y)
    (hα' : ∀ i, ∀ y ∈ U i, (mextDerivₗ J 1 (α' i)).val y = η'.val y)
    (hη : η' - η ∈ exactForms J B 2) :
    Topology.CechOne.toHomology (closedFormModPresheaf J Λ) U (primitiveCocycle Λ hα') =
      Topology.CechOne.toHomology (closedFormModPresheaf J Λ) U (primitiveCocycle Λ hα) := by
  rw [exactForms_succ] at hη
  obtain ⟨β, hβ⟩ := LinearMap.mem_range.1 hη
  -- The primitives `α i + β` of `η'` give the primitive cochain of `α`.
  have hαβ : ∀ i, ∀ y ∈ U i, (mextDerivₗ J 1 ((fun i ↦ α i + β) i)).val y = η'.val y :=
    fun i y hy ↦ by
      rw [map_add, AddMemClass.coe_add, Pi.add_apply, hα i y hy, hβ,
        AddSubgroupClass.coe_sub, Pi.sub_apply, add_sub_cancel]
  rw [toHomology_primitiveCocycle_eq Λ hαβ hα']
  exact congrArg _ (Subtype.ext (primitiveCochain_eq_of_eq_add Λ hα hαβ fun _ ↦ rfl))

/-- **The class of an exact form vanishes**: for local primitives `α i` of an exact two-form `η`,
the class of the primitive cocycle with values in `Z¹/Λ` is zero. -/
theorem toHomology_primitiveCocycle_eq_zero_of_mem_exactForms
    (hα : ∀ i, ∀ y ∈ U i, (mextDerivₗ J 1 (α i)).val y = η.val y)
    (hη : η ∈ exactForms J B 2) :
    Topology.CechOne.toHomology (closedFormModPresheaf J Λ) U (primitiveCocycle Λ hα) = 0 := by
  rw [exactForms_succ] at hη
  obtain ⟨β, hβ⟩ := LinearMap.mem_range.1 hη
  rw [Topology.CechOne.toHomology_eq_zero_iff, coe_primitiveCocycle]
  exact exists_d₀₁_eq_primitiveCochain_of_mextDerivₗ_eq Λ hβ hα

variable (J) in
/-- **Injectivity of the Čech–de Rham map in degree two.** Let `(U i)` cover `B` and let `α i` be
local primitives of a two-form `η` on the `U i`. The class of the primitive cocycle of `η` in the
degree one Čech cohomology of the cover with values in the sheaf `Z¹` of closed one-forms vanishes
exactly when `η` is exact. -/
theorem toHomology_primitiveCocycle_bot_eq_zero_iff (hU : ∀ b, ∃ i, b ∈ U i)
    (hα : ∀ i, ∀ y ∈ U i, (mextDerivₗ J 1 (α i)).val y = η.val y) :
    Topology.CechOne.toHomology (closedFormModPresheaf J fun _ ↦ ⊥) U
        (primitiveCocycle (fun _ ↦ ⊥) hα) = 0 ↔ η ∈ exactForms J B 2 := by
  refine ⟨fun h ↦ ?_, toHomology_primitiveCocycle_eq_zero_of_mem_exactForms _ hα⟩
  rw [Topology.CechOne.toHomology_eq_zero_iff, coe_primitiveCocycle] at h
  obtain ⟨c, hc⟩ := h
  rw [exactForms_succ]
  exact LinearMap.mem_range.2 (exists_mextDerivₗ_eq_of_d₀₁_eq_primitiveCochain hU hc)

end DeRhamCohomology

end TauCeti
