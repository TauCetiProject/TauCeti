/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne.ModPresheaf
public import TauCeti.Geometry.Manifold.DifferentialForm.Poincare
import TauCeti.Topology.Sets.OpenCover

/-!
# Closed one-forms modulo a family of covector subgroups

Let `B` be a manifold modelled on `F` and let `Λ b ≤ T*_b B` be a family of additive subgroups of
its cotangent spaces, for instance the period lattices of a regular Lagrangian torus fibration
over `B`. This file specializes the sheaf of local one-forms of a prescribed kind modulo `Λ`
(`TauCeti.formModPresheaf`) to closed one-forms. The one-forms closed at a point `b`, those whose
exterior derivative vanishes at `b`, form a subgroup (`TauCeti.closedAtForms J b`), and with this
condition the sheaf is the sheaf `Z¹/Λ` of closed one-forms modulo `Λ`
(`TauCeti.closedFormModPresheaf J Λ`, `TauCeti.closedFormModSheaf J Λ`). Over an open set `V`, its
sections are the families `τ b ∈ T*_b B ⧸ Λ b`, `b ∈ V`, which near every point of `V` are the
classes of a smooth one-form closed near that point.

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

* **Naturality in `Λ`.** For `Λ ≤ Λ'` pointwise, the map on degree one Čech cohomology induced by
  the reduction `Z¹/Λ → Z¹/Λ'` (`TauCeti.formModPresheafMap`) sends the class of the primitive
  cocycle modulo `Λ` to its class modulo `Λ'`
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

* `TauCeti.closedAtForms J b`: the one-forms closed at `b`.
* `TauCeti.closedFormModSections J Λ V`: the classes modulo `Λ` of local closed one-forms over
  `V`.
* `TauCeti.closedFormModPresheaf J Λ`, `TauCeti.closedFormModSheaf J Λ`: the sheaf `Z¹/Λ` of
  closed one-forms modulo `Λ`.
* `TauCeti.primitiveCochain`, `TauCeti.primitiveCocycle`: the Čech one-cocycle `[α j - α i]` of
  local primitives `α i` of a two-form.

## Main results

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
  [IsManifold J ∞ B]

/-! ### The sheaf of closed one-forms modulo `Λ` -/

/-- **The one-forms closed at `b`**: the smooth one-forms on `B` whose exterior derivative vanishes
at `b`. A one-form lies in `closedAtForms J y` for every `y` near `b` exactly when it is closed
near `b`. -/
def closedAtForms (b : B) : AddSubgroup (SmoothForm J B ℝ 1) where
  carrier := {α | (mextDerivₗ J 1 α).val b = 0}
  zero_mem' := by simp [-mextDerivₗ_apply]
  add_mem' {α α'} hα hα' := by simp_all [-mextDerivₗ_apply]
  neg_mem' {α} hα := by simp_all [-mextDerivₗ_apply]

variable {J} in
@[simp]
theorem mem_closedAtForms {b : B} {α : SmoothForm J B ℝ 1} :
    α ∈ closedAtForms J b ↔ (mextDerivₗ J 1 α).val b = 0 :=
  Iff.rfl

variable (Λ : (b : B) → AddSubgroup (TangentSpace J b →L[ℝ] ℝ))

/-- **Local closed one-forms modulo `Λ` over `V`**: the families of classes `τ b ∈ T*_b B ⧸ Λ b`,
`b ∈ V`, which near every point of `V` are the classes of a smooth one-form closed near that
point. -/
abbrev closedFormModSections (V : Set B) :
    AddSubgroup ((b : V) → (TangentSpace J (b : B) →L[ℝ] ℝ) ⧸ Λ b) :=
  formModSections J (closedAtForms J) Λ V

/-- **The presheaf `Z¹/Λ` of closed one-forms modulo `Λ`**: the presheaf
`TauCeti.formModPresheaf` of local one-forms closed near every point, modulo `Λ`. -/
abbrev closedFormModPresheaf : (Opens (TopCat.of B))ᵒᵖ ⥤ ModuleCat.{max u v} ℤ :=
  formModPresheaf J (closedAtForms J) Λ

/-- **The sheaf `Z¹/Λ` of closed one-forms modulo `Λ`**, the presheaf
`TauCeti.closedFormModPresheaf J Λ` bundled as a sheaf. -/
abbrev closedFormModSheaf : TopCat.Sheaf (ModuleCat.{max u v} ℤ) (TopCat.of B) :=
  formModSheaf J (closedAtForms J) Λ

/-! ### The primitive cocycle of a closed two-form -/

section Primitive

variable {J} {ι : Type w} (U : ι → Opens (TopCat.of B)) (α : ι → SmoothForm J B ℝ 1)
  (η : SmoothForm J B ℝ 2)

/-- **The primitive cochain** of local primitives `α i` of a two-form `η` on the members `U i` of a
family of opens: on `U i ∩ U j` the class modulo `Λ` of the closed one-form `α j - α i`. -/
def primitiveCochain (hα : ∀ i, ∀ y ∈ U i, (mextDerivₗ J 1 (α i)).val y = η.val y) (i j : ι) :
    (closedFormModPresheaf J Λ).obj (op (U i ⊓ U j)) :=
  formModPresheaf.mk _ <|
    mk_mem_formModSections J (closedAtForms J) Λ (U i ⊓ U j).isOpen (α j - α i)
      fun y hy ↦ SmoothForm.mextDerivₗ_sub_apply_eq_zero ((hα j y hy.2).trans (hα i y hy.1).symm)

variable {U α η} (hα : ∀ i, ∀ y ∈ U i, (mextDerivₗ J 1 (α i)).val y = η.val y)

/-- The primitive cochain at a point of `U i ∩ U j` is the class of `α j - α i` there. -/
@[simp]
theorem primitiveCochain_apply (i j : ι) (y : ((U i ⊓ U j : Opens (TopCat.of B)) : Set B)) :
    formModPresheaf.val (primitiveCochain Λ U α η hα i j) y =
      QuotientAddGroup.mk (s := Λ y) (SmoothForm.degreeOneEquiv (α j - α i) y) :=
  formModPresheaf.val_mk _ _ y

/-- The primitive cochain of a constant family of primitives `a` is zero, since `a - a = 0`. -/
@[simp]
theorem primitiveCochain_const (a : SmoothForm J B ℝ 1)
    (ha : ∀ i, ∀ y ∈ U i, (mextDerivₗ J 1 a).val y = η.val y) :
    primitiveCochain Λ U (fun _ ↦ a) η ha = 0 := by
  funext i j
  refine formModPresheaf.ext fun y ↦ ?_
  simp

/-- **The primitive cochain is a Čech one-cocycle**: on `U i ∩ U j ∩ U k`,
`[α k - α j] - [α k - α i] + [α j - α i] = 0`. -/
theorem primitiveCochain_mem_cocycles₁ :
    primitiveCochain Λ U α η hα ∈ Topology.CechOne.cocycles₁ (closedFormModPresheaf J Λ) U := by
  rw [Topology.CechOne.mem_cocycles₁_iff]
  intro i j k
  refine formModPresheaf.ext fun y ↦ ?_
  have h0 : SmoothForm.degreeOneEquiv (α k - α j) y - SmoothForm.degreeOneEquiv (α k - α i) y +
      SmoothForm.degreeOneEquiv (α j - α i) y = 0 := by
    simp only [SmoothForm.degreeOneEquiv_sub_apply]
    abel
  -- Pointwise, the alternating sum of the classes is the class of the alternating sum `h0`.
  simp only [formModPresheaf_add_apply, formModPresheaf_sub_apply,
    formModPresheaf_map_apply, primitiveCochain_apply,
    formModPresheaf_zero_apply, ← QuotientAddGroup.mk_sub, ← QuotientAddGroup.mk_add, h0,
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
    formModPresheaf.mk _ <| mk_mem_formModSections J (closedAtForms J) Λ (U i).isOpen (α' i - α i)
      fun y hy ↦ SmoothForm.mextDerivₗ_sub_apply_eq_zero ((hα' i y hy).trans (hα i y hy).symm)
  refine ⟨b, ?_⟩
  funext i j
  refine formModPresheaf.ext fun y ↦ ?_
  have h0 : SmoothForm.degreeOneEquiv (α' j - α j) y - SmoothForm.degreeOneEquiv (α' i - α i) y =
      SmoothForm.degreeOneEquiv (α' j - α' i) y - SmoothForm.degreeOneEquiv (α j - α i) y := by
    simp only [SmoothForm.degreeOneEquiv_sub_apply]
    abel
  rw [formModPresheaf_d₀₁_apply]
  simp only [Pi.sub_apply, formModPresheaf_sub_apply, primitiveCochain_apply, b,
    formModPresheaf.val_mk, ← QuotientAddGroup.mk_sub, h0]

variable {Λ hα} in
/-- **The coboundary equation at a point.** If the primitive cochain `[α j - α i]` is the coboundary
of classes `c i` on the `U i`, then at a point `y` of `U i ∩ U k` the covectors `α i - r i` and
`α k - r k` differ by an element of `Λ y`, for the representatives `r` of the classes `c` at `y`. -/
theorem sub_mem_of_d₀₁_eq_primitiveCochain {c : ∀ i, (closedFormModPresheaf J Λ).obj (op (U i))}
    (hc : Topology.CechOne.d₀₁ (closedFormModPresheaf J Λ) U c = primitiveCochain Λ U α η hα)
    {i k : ι} {y : B} (hi : y ∈ U i) (hk : y ∈ U k) :
    (SmoothForm.degreeOneEquiv (α i) y - (formModPresheaf.val (c i) ⟨y, hi⟩).out) -
      (SmoothForm.degreeOneEquiv (α k) y - (formModPresheaf.val (c k) ⟨y, hk⟩).out) ∈
        Λ y := by
  -- The coboundary equation on `U k ∩ U i`, at `y`.
  have hcy := (formModPresheaf_d₀₁_apply J (closedAtForms J) Λ U c k i ⟨y, hk, hi⟩).symm.trans
    (congrArg (formModPresheaf.val (V := op (U k ⊓ U i)) · ⟨y, hk, hi⟩)
      (congrFun (congrFun hc k) i))
  rw [primitiveCochain_apply, ← QuotientAddGroup.out_eq' (formModPresheaf.val (c i) _),
    ← QuotientAddGroup.out_eq' (formModPresheaf.val (c k) _), ← QuotientAddGroup.mk_sub,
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

section Primitive

variable {ι : Type w} {U : ι → Opens (TopCat.of B)} {α : ι → SmoothForm J B ℝ 1}
  {η : SmoothForm J B ℝ 2} (hα : ∀ i, ∀ y ∈ U i, (mextDerivₗ J 1 (α i)).val y = η.val y)

/-- **The primitive cochain is natural in the subgroups**: reducing the primitive cochain of `η`
modulo `Λ` further modulo `Λ' ≥ Λ` gives its primitive cochain modulo `Λ'`. -/
@[simp]
theorem cochainsMap₁OfHom_primitiveCochain (hΛ : ∀ b, Λ b ≤ Λ' b) :
    Topology.CechOne.cochainsMap₁OfHom U (formModPresheafMap J (closedAtForms J) hΛ)
        (primitiveCochain Λ U α η hα) = primitiveCochain Λ' U α η hα := by
  funext i j
  exact formModPresheaf.ext fun y ↦ by
    simp

/-- The primitive cocycle is natural in the subgroups. -/
@[simp]
theorem cocyclesMap₁OfHom_primitiveCocycle (hΛ : ∀ b, Λ b ≤ Λ' b) :
    Topology.CechOne.cocyclesMap₁OfHom U (formModPresheafMap J (closedAtForms J) hΛ)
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
    HomologicalComplex.homologyMap
        ((cechComplexFunctor U).map (formModPresheafMap J (closedAtForms J) hΛ)) 1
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
  refine formModPresheaf.ext fun y ↦ ?_
  have h0 : SmoothForm.degreeOneEquiv (α j + α' j - (α i + α' i)) y =
      SmoothForm.degreeOneEquiv (α j - α i) y + SmoothForm.degreeOneEquiv (α' j - α' i) y := by
    simp only [SmoothForm.degreeOneEquiv_sub_apply, map_add, ContMDiffSection.coe_add,
      Pi.add_apply]
    abel
  simp only [Pi.add_apply, formModPresheaf_add_apply, primitiveCochain_apply, h0,
    QuotientAddGroup.mk_add]

/-- **A global shift of the primitives does not change the primitive cochain**: if `α' i = α i + β`
for one smooth one-form `β` on `B`, the closed forms `α' j - α' i` and `α j - α i` agree. -/
theorem primitiveCochain_eq_of_eq_add
    (hα : ∀ i, ∀ y ∈ U i, (mextDerivₗ J 1 (α i)).val y = η.val y)
    (hα' : ∀ i, ∀ y ∈ U i, (mextDerivₗ J 1 (α' i)).val y = η'.val y) {β : SmoothForm J B ℝ 1}
    (hβ : ∀ i, α' i = α i + β) :
    primitiveCochain Λ U α' η' hα' = primitiveCochain Λ U α η hα := by
  funext i j
  refine formModPresheaf.ext fun y ↦ ?_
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
  exact formModPresheaf.ext fun y ↦ by simp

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
      (formModPresheaf.val (c i) ⟨y, hy⟩).out = formModPresheaf.sectionRep (c i) y :=
    ((formModPresheaf.sectionRep_eq_iff hy).2 (QuotientAddGroup.out_eq' _).symm).symm
  -- The glued covector field: `α i - c i` for a chosen index `i` of each point.
  set g : (y : B) → TangentSpace J y →L[ℝ] ℝ := fun y ↦
    SmoothForm.degreeOneEquiv (α (idx y)) y - formModPresheaf.sectionRep (c (idx y)) y
  -- On `U i`, it is `α i - c i`, by the coboundary equation on `U i ∩ U (idx y)`.
  have hgi {i : ι} {y : B} (hy : y ∈ U i) :
      g y = SmoothForm.degreeOneEquiv (α i) y - formModPresheaf.sectionRep (c i) y := by
    have h := sub_eq_zero.1 (AddSubgroup.mem_bot.1
      (sub_mem_of_d₀₁_eq_primitiveCochain hc hy (hidx y)))
    rw [hrep, hrep] at h
    exact h.symm
  -- Near each point `b`, it is the section of the smooth one-form `α i - γ` with `dγ = 0` at `b`.
  have hloc (b : B) : ∃ φ : SmoothForm J B ℝ 1,
      (∀ᶠ y in 𝓝 b, g y = SmoothForm.degreeOneEquiv φ y) ∧
        (mextDerivₗ J 1 φ).val b = η.val b := by
    obtain ⟨γ, hγ, hcγ⟩ :=
      formModPresheaf.exists_eventually_sectionRep_eq (c (idx b)) (hidx b)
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
