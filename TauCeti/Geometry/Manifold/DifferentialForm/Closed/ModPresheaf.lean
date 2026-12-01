/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Closed.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne
public import TauCeti.Geometry.Manifold.DifferentialForm.Poincare
public import TauCeti.Topology.Sheaves.Cech.Cocycle

/-!
# Closed one-forms modulo a family of covector subgroups

Let `B` be a manifold modelled on `F` and let `Λ b ≤ T*_b B` be a family of additive subgroups of
its cotangent spaces, for instance the period lattices of a regular Lagrangian torus fibration
over `B`. This file builds the presheaf `Z¹/Λ` of closed one-forms modulo `Λ`
(`TauCeti.closedFormModPresheaf J Λ`), with values in abelian groups (`ℤ`-modules). Over an open
set `V`, its sections are the families `τ b ∈ T*_b B ⧸ Λ b`, `b ∈ V`, which near every point of `V`
are the classes of a smooth one-form closed near that point (`TauCeti.closedFormModSections`).
This concrete description of the quotient of the sheaf of closed one-forms by its subsheaf of
`Λ`-valued ones needs no sheafification; the sheaf property itself is not used here.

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
followed by the projection `Z¹ → Z¹/Λ`; that comparison is not formalized here. For the pullback
of the symplectic form along a section of a regular Lagrangian torus fibration, with its period
lattice, the primitive cocycle represents Duistermaat's Lagrangian class of the fibration, and its
class vanishes exactly when the fibration has a Lagrangian section.

## Main definitions

* `TauCeti.closedFormModSections J Λ V`: the classes modulo `Λ` of local closed one-forms over `V`.
* `TauCeti.closedFormModPresheaf J Λ`: the presheaf `Z¹/Λ` of these classes.
* `TauCeti.closedFormModPresheaf.val`, `TauCeti.closedFormModPresheaf.mk`: the class of a section
  of `Z¹/Λ` at a point, and the section given by a family of classes.
* `TauCeti.primitiveCochain`, `TauCeti.primitiveCocycle`: the Čech one-cocycle `[α j - α i]` of
  local primitives `α i` of a two-form.

## Main results

* `TauCeti.primitiveCochain_mem_cocycles₁`: the primitive cochain is a cocycle.
* `TauCeti.exists_d₀₁_eq_primitiveCochain_sub`, `TauCeti.toHomology_primitiveCocycle_eq`: it does
  not depend on the choice of primitives up to coboundaries.
* `TauCeti.exists_primitiveCover`: a closed two-form has local primitives near every point.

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

end TauCeti
