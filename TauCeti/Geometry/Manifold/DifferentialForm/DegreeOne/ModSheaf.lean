/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Closed.ShortExact
import Mathlib.Topology.Sheaves.LocalPredicate

/-!
# Smooth one-forms modulo a family of covector subgroups

Let `B` be a manifold modelled on `F` and let `Λ b ≤ T*_b B` be a family of additive subgroups of
its cotangent spaces, for instance the period lattices of a regular Lagrangian torus fibration
over `B`. This file builds the sheaf `Ω¹/Λ = C^∞(T*B)/Λ` of smooth one-forms modulo `Λ`
(`TauCeti.oneFormModSheaf J Λ`), the short exact sequence

`0 → Λ → Ω¹ → Ω¹/Λ → 0`

(`TauCeti.oneFormModSequence`, `TauCeti.oneFormModSequence_shortExact`), and compares it with the
sequence `0 → Λ → Z¹ → Z¹/Λ → 0` of closed one-forms (`TauCeti.closedFormModSequence`).

Over an open set `V`, the sections of `Ω¹/Λ` are the families `τ b ∈ T*_b B ⧸ Λ b`, `b ∈ V`, which
near every point of `V` are the classes of a smooth one-form (`TauCeti.oneFormModSections`). This
concrete description of the quotient of the sheaf of smooth one-forms by its subsheaf of
`Λ`-valued ones needs no sheafification, and `Ω¹/Λ` is a sheaf
(`TauCeti.oneFormModPresheaf.isSheaf`) because the condition is local. For a lattice family `Λ`,
informally, its sections are the smooth sections of the torus bundle `T*B/Λ`, and it is the
coefficient sheaf of the transition functions of all smooth local sections of a regular Lagrangian
torus fibration with period lattice `Λ`, whose fibres are torsors over `T*_b B ⧸ Λ_b`. The
connecting map `H¹(B; Ω¹/Λ) → H²(B; Λ)` of its short exact sequence is the map through which the
topological class of such a fibration is read off these transition functions (Duistermaat,
Section 2). Neither identification is used in this file.

* **The reduction maps.** For `Λ ≤ Λ'`, reducing classes modulo `Λ'` is a morphism
  `TauCeti.oneFormModSheafMap J hΛ : Ω¹/Λ ⟶ Ω¹/Λ'`. It is locally surjective, since near every
  point a section of `Ω¹/Λ'` is the class of a smooth one-form
  (`TauCeti.isLocallySurjective_oneFormModPresheafMap`), hence an epimorphism of sheaves
  (`TauCeti.epi_oneFormModSheafMap`).
* **The kernel.** The first sheaf of the sequence is the kernel `TauCeti.oneFormLatticeSheaf` of
  the projection `Ω¹ = Ω¹/0 ⟶ Ω¹/Λ`. A local smooth one-form is killed by the projection exactly
  when its values lie in `Λ` (`TauCeti.oneFormModPresheafMap_bot_app_eq_zero_iff`), so the
  sections of `TauCeti.oneFormLatticeSheaf` are the smooth one-forms with values in `Λ`
  (`TauCeti.mem_range_oneFormModSequence_f_app_iff`).
* **Closed forms.** The classes of local closed one-forms are classes of local smooth one-forms,
  so `Z¹/Λ` is a subsheaf of `Ω¹/Λ` (`TauCeti.oneFormModSheafOfClosed`), compatibly with the
  reductions (`TauCeti.closedFormModSheafMap_comp_oneFormModSheafOfClosed`). These inclusions form
  a morphism of short exact sequences
  `TauCeti.closedFormModSequenceMap J Λ : (0 → Λ → Z¹ → Z¹/Λ → 0) ⟶ (0 → Λ → Ω¹ → Ω¹/Λ → 0)`.

On a compact Hausdorff manifold modelled on a finite-dimensional space (both in `Type`, where Čech
cohomology of sheaves of `ℤ`-modules has its connecting maps), the connecting maps are natural
along this morphism (`TauCeti.cechCohomologyδ_comp_cechCohomology_map_closedFormModSequenceMap`):
for a class `[t] ∈ H¹(B; Z¹/Λ)`, the image of `δ_{Z¹}[t]` in the cohomology of the lattice sheaf of
`Ω¹` is the connecting class `δ_{Ω¹}[t]` of the image of `[t]` in `H¹(B; Ω¹/Λ)`. This is the
naturality along `Z¹ ⊆ C^∞(T*B)` through which the connecting class of the Lagrangian class of a
regular Lagrangian torus fibration, the obstruction to a smooth section, is compared with the
class of the torsor of all its smooth local sections.

## Main definitions

* `TauCeti.oneFormModSections J Λ V`: the classes modulo `Λ` of local smooth one-forms over `V`.
* `TauCeti.oneFormModPresheaf J Λ`, `TauCeti.oneFormModSheaf J Λ`: the sheaf `Ω¹/Λ`.
* `TauCeti.oneFormModSheafMap`: the reduction `Ω¹/Λ ⟶ Ω¹/Λ'` for `Λ ≤ Λ'`.
* `TauCeti.oneFormLatticeSheaf`: the sheaf of smooth one-forms with values in `Λ`.
* `TauCeti.oneFormModSequence`: the sequence `Λ ⟶ Ω¹ ⟶ Ω¹/Λ`.
* `TauCeti.oneFormModSheafOfClosed`: the inclusion `Z¹/Λ ⟶ Ω¹/Λ`.
* `TauCeti.closedFormModSequenceMap`: the morphism from `Λ ⟶ Z¹ ⟶ Z¹/Λ` to `Λ ⟶ Ω¹ ⟶ Ω¹/Λ`.

## Main results

* `TauCeti.oneFormModPresheaf.isSheaf`: `Ω¹/Λ` is a sheaf.
* `TauCeti.oneFormModSequence_shortExact`: the sequence `0 → Λ → Ω¹ → Ω¹/Λ → 0` is short exact.
* `TauCeti.mem_range_oneFormModSequence_f_app_iff`: the sections of its first sheaf are the
  smooth one-forms with values in `Λ`.
* `TauCeti.cechCohomologyδ_comp_cechCohomology_map_closedFormModSequenceMap`: the connecting maps
  of the two sequences are compatible with the inclusion of closed one-forms.

## References

* J. J. Duistermaat, *On global action-angle coordinates*, Comm. Pure Appl. Math. 33 (1980),
  687–706, Section 2.
* N. T. Zung, *Symplectic topology of integrable Hamiltonian systems, II: Topological
  classification*, Compositio Math. 138 (2003), 125–156, Section 2.3 (the sheaves of smooth and of
  closed one-forms modulo the period lattice, and their connecting maps).
-/

public section

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace Filter Set
open scoped ContDiff Manifold Topology

universe u v

namespace TauCeti

section General

variable {F : Type v} {H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  (J : ModelWithCorners ℝ F H) {B : Type u} [TopologicalSpace B] [ChartedSpace H B]
  [IsManifold J ∞ B] (Λ : (b : B) → AddSubgroup (TangentSpace J b →L[ℝ] ℝ))

/-! ### The presheaf of smooth one-forms modulo `Λ` -/

/-- **Local smooth one-forms modulo `Λ` over `V`.** The families `τ b ∈ T*_b B ⧸ Λ b`, `b ∈ V`,
which near every point `b` of `V` are the classes of a smooth one-form on `B`. -/
def oneFormModSections (V : Set B) :
    AddSubgroup ((b : V) → (TangentSpace J (b : B) →L[ℝ] ℝ) ⧸ Λ b) where
  carrier := {τ | ∀ b : V, ∃ α : SmoothForm J B ℝ 1,
    ∀ᶠ y in 𝓝 b, τ y = QuotientAddGroup.mk (s := Λ y) (SmoothForm.degreeOneEquiv α y)}
  zero_mem' _ := ⟨0, Eventually.of_forall fun _ ↦ by simp⟩
  add_mem' {τ τ'} hτ hτ' b := by
    obtain ⟨α, hτα⟩ := hτ b
    obtain ⟨α', hτα'⟩ := hτ' b
    exact ⟨α + α', (hτα.and hτα').mono fun y hy ↦ by simp [hy.1, hy.2]⟩
  neg_mem' {τ} hτ b := by
    obtain ⟨α, hτα⟩ := hτ b
    exact ⟨-α, hτα.mono fun y hy ↦ by simp [hy]⟩

variable {J Λ} in
theorem mem_oneFormModSections_iff {V : Set B}
    {τ : (b : V) → (TangentSpace J (b : B) →L[ℝ] ℝ) ⧸ Λ b} :
    τ ∈ oneFormModSections J Λ V ↔ ∀ b : V, ∃ α : SmoothForm J B ℝ 1,
      ∀ᶠ y in 𝓝 b, τ y = QuotientAddGroup.mk (s := Λ y) (SmoothForm.degreeOneEquiv α y) :=
  Iff.rfl

/-- The classes of a smooth one-form form a section of `Ω¹/Λ` over any set. -/
theorem mk_mem_oneFormModSections (V : Set B) (α : SmoothForm J B ℝ 1) :
    (fun y : V ↦ QuotientAddGroup.mk (s := Λ y) (SmoothForm.degreeOneEquiv α y)) ∈
      oneFormModSections J Λ V :=
  fun _ ↦ ⟨α, Eventually.of_forall fun _ ↦ rfl⟩

/-- **Closed one-forms modulo `Λ` are smooth one-forms modulo `Λ`.** -/
theorem closedFormModSections_le_oneFormModSections (V : Set B) :
    closedFormModSections J Λ V ≤ oneFormModSections J Λ V := fun τ hτ b ↦ by
  obtain ⟨α, -, hτα⟩ := mem_closedFormModSections_iff.1 hτ b
  exact ⟨α, hτα⟩

/-- Restriction of local smooth one-forms modulo `Λ` from `V` to a smaller set `W`. -/
def oneFormModSectionsRestrict {V W : Set B} (hWV : W ⊆ V) :
    oneFormModSections J Λ V →+ oneFormModSections J Λ W where
  toFun τ := ⟨fun y ↦ τ.val (Set.inclusion hWV y), mem_oneFormModSections_iff.2 fun b ↦ by
    obtain ⟨α, hτα⟩ := mem_oneFormModSections_iff.1 τ.property (Set.inclusion hWV b)
    exact ⟨α, (continuous_inclusion hWV).continuousAt.eventually hτα⟩⟩
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Restriction keeps the classes at the points of the smaller set. -/
@[simp]
theorem coe_oneFormModSectionsRestrict_apply {V W : Set B} (hWV : W ⊆ V)
    (τ : oneFormModSections J Λ V) (y : W) :
    (oneFormModSectionsRestrict J Λ hWV τ).val y = τ.val (Set.inclusion hWV y) :=
  (rfl)

/-- **The presheaf `Ω¹/Λ` of smooth one-forms modulo `Λ`**, with values in `ℤ`-modules: over an
open set `V`, the classes modulo `Λ` of local smooth one-forms (`TauCeti.oneFormModSections`),
with restriction of families. -/
def oneFormModPresheaf : (Opens (TopCat.of B))ᵒᵖ ⥤ ModuleCat.{max u v} ℤ where
  obj V := ModuleCat.of ℤ (oneFormModSections J Λ (V.unop : Set B))
  map f := ModuleCat.ofHom (oneFormModSectionsRestrict J Λ f.unop.le).toIntLinearMap
  map_id _ := ModuleCat.hom_ext (LinearMap.ext fun τ ↦ Subtype.ext (funext fun y ↦
    coe_oneFormModSectionsRestrict_apply J Λ _ τ y))
  map_comp f g := ModuleCat.hom_ext (LinearMap.ext fun τ ↦ Subtype.ext (funext fun y ↦
    (coe_oneFormModSectionsRestrict_apply J Λ _ τ y).trans
      ((coe_oneFormModSectionsRestrict_apply J Λ f.unop.le τ _).symm.trans
        (coe_oneFormModSectionsRestrict_apply J Λ g.unop.le _ y).symm)))

/-- A section of `Ω¹/Λ` over `V` is a family of classes over the points of `V`. -/
theorem oneFormModPresheaf_obj (V : (Opens (TopCat.of B))ᵒᵖ) :
    (oneFormModPresheaf J Λ).obj V = ModuleCat.of ℤ (oneFormModSections J Λ (V.unop : Set B)) :=
  (rfl)

namespace oneFormModPresheaf

variable {J Λ}

/-- The class at a point `y` of `V` of a section `τ` of `Ω¹/Λ` over `V`. -/
def val {V : (Opens (TopCat.of B))ᵒᵖ} (τ : (oneFormModPresheaf J Λ).obj V)
    (y : (V.unop : Set B)) : (TangentSpace J (y : B) →L[ℝ] ℝ) ⧸ Λ y :=
  (τ : oneFormModSections J Λ (V.unop : Set B)).val y

/-- The section of `Ω¹/Λ` over an open set `V` given by a family of local smooth one-forms modulo
`Λ` over `V`. -/
def mk {V : Opens (TopCat.of B)} (τ : (y : (V : Set B)) → (TangentSpace J (y : B) →L[ℝ] ℝ) ⧸ Λ y)
    (hτ : τ ∈ oneFormModSections J Λ (V : Set B)) : (oneFormModPresheaf J Λ).obj (op V) :=
  (⟨τ, hτ⟩ : oneFormModSections J Λ (V : Set B))

/-- The section built from a family of classes takes these classes at the points. -/
@[simp]
theorem val_mk {V : Opens (TopCat.of B)}
    (τ : (y : (V : Set B)) → (TangentSpace J (y : B) →L[ℝ] ℝ) ⧸ Λ y)
    (hτ : τ ∈ oneFormModSections J Λ (V : Set B)) (y : (V : Set B)) :
    val (mk τ hτ) y = τ y :=
  (rfl)

/-- Two sections of `Ω¹/Λ` with the same classes at every point are equal. -/
theorem ext {V : (Opens (TopCat.of B))ᵒᵖ} {τ τ' : (oneFormModPresheaf J Λ).obj V}
    (h : ∀ y, val τ y = val τ' y) : τ = τ' :=
  Subtype.ext (funext h)

/-- A section of `Ω¹/Λ` is near every point the class of a smooth one-form. -/
theorem exists_eventually_val_eq {V : (Opens (TopCat.of B))ᵒᵖ}
    (τ : (oneFormModPresheaf J Λ).obj V) (b : (V.unop : Set B)) :
    ∃ α : SmoothForm J B ℝ 1,
      ∀ᶠ y in 𝓝 b, val τ y = QuotientAddGroup.mk (s := Λ y) (SmoothForm.degreeOneEquiv α y) :=
  mem_oneFormModSections_iff.1 (τ : oneFormModSections J Λ (V.unop : Set B)).property b

end oneFormModPresheaf

/-- Restriction in `Ω¹/Λ` restricts the family of classes. -/
@[simp]
theorem oneFormModPresheaf_map_apply {V W : (Opens (TopCat.of B))ᵒᵖ} (f : V ⟶ W)
    (τ : (oneFormModPresheaf J Λ).obj V) (y : (W.unop : Set B)) :
    oneFormModPresheaf.val ((oneFormModPresheaf J Λ).map f τ) y =
      oneFormModPresheaf.val τ ⟨y, f.unop.le y.property⟩ :=
  (rfl)

/-- The zero section of `Ω¹/Λ` is the family of zero classes. -/
@[simp]
theorem oneFormModPresheaf_zero_apply {V : (Opens (TopCat.of B))ᵒᵖ} (y : (V.unop : Set B)) :
    oneFormModPresheaf.val (0 : (oneFormModPresheaf J Λ).obj V) y = 0 :=
  (rfl)

/-- Sums in `Ω¹/Λ` are pointwise sums of classes. -/
@[simp]
theorem oneFormModPresheaf_add_apply {V : (Opens (TopCat.of B))ᵒᵖ}
    (τ τ' : (oneFormModPresheaf J Λ).obj V) (y : (V.unop : Set B)) :
    oneFormModPresheaf.val (τ + τ') y =
      oneFormModPresheaf.val τ y + oneFormModPresheaf.val τ' y :=
  (rfl)

/-- Negatives in `Ω¹/Λ` are pointwise negatives of classes. -/
@[simp]
theorem oneFormModPresheaf_neg_apply {V : (Opens (TopCat.of B))ᵒᵖ}
    (τ : (oneFormModPresheaf J Λ).obj V) (y : (V.unop : Set B)) :
    oneFormModPresheaf.val (-τ) y = -oneFormModPresheaf.val τ y :=
  (rfl)

/-- Differences in `Ω¹/Λ` are pointwise differences of classes. -/
@[simp]
theorem oneFormModPresheaf_sub_apply {V : (Opens (TopCat.of B))ᵒᵖ}
    (τ τ' : (oneFormModPresheaf J Λ).obj V) (y : (V.unop : Set B)) :
    oneFormModPresheaf.val (τ - τ') y =
      oneFormModPresheaf.val τ y - oneFormModPresheaf.val τ' y :=
  (rfl)

/-! ### The sheaf property -/

namespace oneFormModPresheaf

variable {J}

/-- Lying in `TauCeti.oneFormModSections`, as a local predicate on families of classes. -/
private def localPredicate :
    TopCat.LocalPredicate fun b : TopCat.of B ↦ (TangentSpace J (b : B) →L[ℝ] ℝ) ⧸ Λ b where
  pred {V} τ := τ ∈ oneFormModSections J Λ (V : Set B)
  res {W V} i τ hτ := mem_oneFormModSections_iff.2 fun b ↦ by
    obtain ⟨α, hτα⟩ := mem_oneFormModSections_iff.1 hτ ⟨b, i.le b.property⟩
    exact ⟨α, (continuous_inclusion i.le).continuousAt.eventually hτα⟩
  locality {V} τ hτ := mem_oneFormModSections_iff.2 fun b ↦ by
    -- near `b`, the family is the restriction of a section over a smaller open `W`
    obtain ⟨W, hbW, i, hW⟩ := hτ b
    obtain ⟨α, hτα⟩ := mem_oneFormModSections_iff.1 hW ⟨b, hbW⟩
    refine ⟨α, ?_⟩
    rw [← (Opens.isOpenEmbedding_of_le i.le).map_nhds_eq ⟨b, hbW⟩, eventually_map]
    exact hτα

/-- The sections of `Ω¹/Λ` over `V` are the families of classes satisfying the local
predicate. -/
private def sectionsEquiv (V : (Opens (TopCat.of B))ᵒᵖ) :
    (TopCat.subpresheafToTypes (localPredicate (J := J) Λ).toPrelocalPredicate).obj V ≃
      (oneFormModPresheaf J Λ ⋙ forget (ModuleCat.{max u v} ℤ)).obj V where
  toFun τ := mk τ.val τ.property
  invFun τ := ⟨val τ, mem_oneFormModSections_iff.2 (exists_eventually_val_eq τ)⟩
  left_inv _ := Subtype.ext (funext fun y ↦ val_mk _ _ y)
  right_inv _ := ext fun y ↦ val_mk _ _ y

private theorem val_sectionsEquiv {V : (Opens (TopCat.of B))ᵒᵖ}
    (τ : (TopCat.subpresheafToTypes (localPredicate (J := J) Λ).toPrelocalPredicate).obj V)
    (y : (V.unop : Set B)) : val (sectionsEquiv Λ V τ) y = τ.val y :=
  val_mk _ _ y

variable (J) in
/-- **`Ω¹/Λ` is a sheaf**: its sections are the families of classes which near every point are
classes of a smooth one-form, a local condition. -/
theorem isSheaf : TopCat.Presheaf.IsSheaf (oneFormModPresheaf J Λ) := by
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
    (oneFormModPresheaf_map_apply J Λ f _ y).symm)

end oneFormModPresheaf

/-- **The sheaf `Ω¹/Λ` of smooth one-forms modulo `Λ`**: the presheaf
`TauCeti.oneFormModPresheaf J Λ`, which is a sheaf (`TauCeti.oneFormModPresheaf.isSheaf`). -/
@[expose] def oneFormModSheaf : TopCat.Sheaf (ModuleCat.{max u v} ℤ) (TopCat.of B) where
  obj := oneFormModPresheaf J Λ
  property := oneFormModPresheaf.isSheaf J Λ

/-- The underlying presheaf of `Ω¹/Λ` is `TauCeti.oneFormModPresheaf J Λ`. -/
@[simp]
theorem oneFormModSheaf_obj : (oneFormModSheaf J Λ).obj = oneFormModPresheaf J Λ :=
  (rfl)

/-! ### Changing the subgroups -/

section Map

variable {J Λ} {Λ' : (b : B) → AddSubgroup (TangentSpace J b →L[ℝ] ℝ)}

/-- **Reduction modulo a larger family of subgroups.** If `Λ b ≤ Λ' b` at every point, reducing the
classes modulo `Λ'` sends local smooth one-forms modulo `Λ` to local smooth one-forms modulo `Λ'`.
For `Λ = 0` this is the projection `Ω¹ → Ω¹/Λ'`. -/
def oneFormModSectionsMap (hΛ : ∀ b, Λ b ≤ Λ' b) (V : Set B) :
    oneFormModSections J Λ V →+ oneFormModSections J Λ' V where
  toFun τ := ⟨fun y ↦ QuotientAddGroup.map (Λ y) (Λ' y) (AddMonoidHom.id _)
      ((hΛ y).trans (AddSubgroup.comap_id (Λ' y)).ge) (τ.val y),
    mem_oneFormModSections_iff.2 fun b ↦ by
    obtain ⟨α, hτα⟩ := mem_oneFormModSections_iff.1 τ.property b
    exact ⟨α, hτα.mono fun y hy ↦ by rw [hy, QuotientAddGroup.map_mk, AddMonoidHom.id_apply]⟩⟩
  map_zero' := Subtype.ext (funext fun _ ↦ map_zero _)
  map_add' _ _ := Subtype.ext (funext fun _ ↦ map_add _ _ _)

/-- Reduction modulo a larger family of subgroups reduces the class at every point. -/
@[simp]
theorem coe_oneFormModSectionsMap_apply (hΛ : ∀ b, Λ b ≤ Λ' b) {V : Set B}
    (τ : oneFormModSections J Λ V) (y : V) :
    (oneFormModSectionsMap hΛ V τ).val y = QuotientAddGroup.map (Λ y) (Λ' y)
      (AddMonoidHom.id _) ((hΛ y).trans (AddSubgroup.comap_id (Λ' y)).ge) (τ.val y) :=
  (rfl)

/-- Reduction modulo the same subgroups is the identity. -/
@[simp]
theorem oneFormModSectionsMap_id (V : Set B) :
    oneFormModSectionsMap (fun b ↦ le_refl (Λ b)) V = AddMonoidHom.id _ :=
  AddMonoidHom.ext fun _ ↦ Subtype.ext (funext fun _ ↦ QuotientAddGroup.map_id_apply _ _ _)

/-- Reducing modulo `Λ'` and then modulo `Λ'' ≥ Λ'` is reducing modulo `Λ''`. -/
@[simp]
theorem oneFormModSectionsMap_comp {Λ'' : (b : B) → AddSubgroup (TangentSpace J b →L[ℝ] ℝ)}
    (hΛ : ∀ b, Λ b ≤ Λ' b) (hΛ' : ∀ b, Λ' b ≤ Λ'' b) (V : Set B) :
    (oneFormModSectionsMap hΛ' V).comp (oneFormModSectionsMap hΛ V) =
      oneFormModSectionsMap (fun b ↦ (hΛ b).trans (hΛ' b)) V :=
  AddMonoidHom.ext fun τ ↦ Subtype.ext (funext fun y ↦
    QuotientAddGroup.map_map _ _ _ _ _ _ _ _ (τ.val y))

variable (J) in
/-- **The morphism of presheaves `Ω¹/Λ → Ω¹/Λ'`** reducing classes modulo the larger subgroups
`Λ' b ≥ Λ b`. For `Λ = 0` it is the projection `Ω¹ → Ω¹/Λ'` from the sheaf of smooth
one-forms. -/
def oneFormModPresheafMap (hΛ : ∀ b, Λ b ≤ Λ' b) :
    oneFormModPresheaf J Λ ⟶ oneFormModPresheaf J Λ' where
  app V := ModuleCat.ofHom (oneFormModSectionsMap hΛ (V.unop : Set B)).toIntLinearMap
  naturality _ _ _ := ModuleCat.hom_ext (LinearMap.ext fun _ ↦ Subtype.ext (funext fun _ ↦ rfl))

/-- The morphism `Ω¹/Λ → Ω¹/Λ'` reduces the class at every point modulo `Λ'`. -/
@[simp]
theorem oneFormModPresheafMap_app_apply (hΛ : ∀ b, Λ b ≤ Λ' b)
    {V : (Opens (TopCat.of B))ᵒᵖ} (τ : (oneFormModPresheaf J Λ).obj V) (y : (V.unop : Set B)) :
    oneFormModPresheaf.val ((oneFormModPresheafMap J hΛ).app V τ) y =
      QuotientAddGroup.map (Λ y) (Λ' y) (AddMonoidHom.id _)
        ((hΛ y).trans (AddSubgroup.comap_id (Λ' y)).ge) (oneFormModPresheaf.val τ y) :=
  (rfl)

variable (J Λ) in
/-- The morphism `Ω¹/Λ → Ω¹/Λ` reducing modulo the same subgroups is the identity. -/
@[simp]
theorem oneFormModPresheafMap_id :
    oneFormModPresheafMap J (fun b ↦ le_refl (Λ b)) = 𝟙 (oneFormModPresheaf J Λ) :=
  NatTrans.ext (funext fun V ↦ ModuleCat.hom_ext (LinearMap.ext fun τ ↦
    DFunLike.congr_fun (oneFormModSectionsMap_id (J := J) (Λ := Λ) (V.unop : Set B)) τ))

variable (J) in
/-- Composing the reductions `Ω¹/Λ → Ω¹/Λ'` and `Ω¹/Λ' → Ω¹/Λ''` gives the reduction
`Ω¹/Λ → Ω¹/Λ''`. -/
@[reassoc (attr := simp)]
theorem oneFormModPresheafMap_comp
    {Λ'' : (b : B) → AddSubgroup (TangentSpace J b →L[ℝ] ℝ)} (hΛ : ∀ b, Λ b ≤ Λ' b)
    (hΛ' : ∀ b, Λ' b ≤ Λ'' b) :
    oneFormModPresheafMap J hΛ ≫ oneFormModPresheafMap J hΛ' =
      oneFormModPresheafMap J fun b ↦ (hΛ b).trans (hΛ' b) :=
  NatTrans.ext (funext fun V ↦ ModuleCat.hom_ext (LinearMap.ext fun τ ↦
    DFunLike.congr_fun (oneFormModSectionsMap_comp hΛ hΛ' (V.unop : Set B)) τ))

variable (J) in
/-- **The reduction `Ω¹/Λ ⟶ Ω¹/Λ'`** modulo larger subgroups `Λ' b ≥ Λ b`, as a morphism of
sheaves. For `Λ = 0` it is the projection `Ω¹ ⟶ Ω¹/Λ'`. -/
def oneFormModSheafMap (hΛ : ∀ b, Λ b ≤ Λ' b) :
    oneFormModSheaf J Λ ⟶ oneFormModSheaf J Λ' where
  hom := oneFormModPresheafMap J hΛ

/-- The underlying morphism of presheaves of the reduction is
`TauCeti.oneFormModPresheafMap J hΛ`. -/
@[simp]
theorem oneFormModSheafMap_hom (hΛ : ∀ b, Λ b ≤ Λ' b) :
    (oneFormModSheafMap J hΛ).hom = oneFormModPresheafMap J hΛ :=
  (rfl)

variable (J Λ) in
/-- The reduction `Ω¹/Λ ⟶ Ω¹/Λ` modulo the same subgroups is the identity. -/
@[simp]
theorem oneFormModSheafMap_id :
    oneFormModSheafMap J (fun b ↦ le_refl (Λ b)) = 𝟙 (oneFormModSheaf J Λ) :=
  Sheaf.hom_ext (oneFormModPresheafMap_id J Λ)

variable (J) in
/-- Composing the reductions `Ω¹/Λ ⟶ Ω¹/Λ'` and `Ω¹/Λ' ⟶ Ω¹/Λ''` gives the reduction
`Ω¹/Λ ⟶ Ω¹/Λ''`. -/
@[reassoc (attr := simp)]
theorem oneFormModSheafMap_comp
    {Λ'' : (b : B) → AddSubgroup (TangentSpace J b →L[ℝ] ℝ)} (hΛ : ∀ b, Λ b ≤ Λ' b)
    (hΛ' : ∀ b, Λ' b ≤ Λ'' b) :
    oneFormModSheafMap J hΛ ≫ oneFormModSheafMap J hΛ' =
      oneFormModSheafMap J fun b ↦ (hΛ b).trans (hΛ' b) :=
  Sheaf.hom_ext (oneFormModPresheafMap_comp J hΛ hΛ')

variable (J) in
/-- **The reduction `Ω¹/Λ ⟶ Ω¹/Λ'` is locally surjective.** Near every point, a section of
`Ω¹/Λ'` is the class of a smooth one-form `α`, and the class of `α` modulo `Λ` is a local
preimage. -/
theorem isLocallySurjective_oneFormModPresheafMap (hΛ : ∀ b, Λ b ≤ Λ' b) :
    Presheaf.IsLocallySurjective (Opens.grothendieckTopology (TopCat.of B))
      (oneFormModPresheafMap J hΛ) := by
  refine ⟨fun {U} τ y hyU ↦ ?_⟩
  obtain ⟨α, hτα⟩ := oneFormModPresheaf.exists_eventually_val_eq τ ⟨y, hyU⟩
  rw [nhds_subtype, eventually_comap] at hτα
  -- an open neighbourhood of `y` in `U` on which `α` represents `τ`
  obtain ⟨W, hW, hWo, hyW⟩ := eventually_nhds_iff.1 (hτα.and (U.isOpen.mem_nhds hyU))
  let V : Opens (TopCat.of B) := ⟨W, hWo⟩
  have hVU : V ≤ U := fun z hz ↦ (hW z hz).2
  refine ⟨V, homOfLE hVU, ⟨oneFormModPresheaf.mk (V := V)
    (fun z ↦ QuotientAddGroup.mk (s := Λ z) (SmoothForm.degreeOneEquiv α z))
    (mk_mem_oneFormModSections J Λ _ α), ?_⟩, hyW⟩
  exact oneFormModPresheaf.ext fun z ↦ by
    simpa using ((hW z z.property).1 ⟨z, hVU z.property⟩ rfl).symm

variable (J) in
/-- **The reduction `Ω¹/Λ ⟶ Ω¹/Λ'` is an epimorphism of sheaves**, being locally surjective. -/
theorem epi_oneFormModSheafMap (hΛ : ∀ b, Λ b ≤ Λ' b) : Epi (oneFormModSheafMap J hΛ) := by
  have : Sheaf.IsLocallySurjective (oneFormModSheafMap J hΛ) :=
    isLocallySurjective_oneFormModPresheafMap J hΛ
  infer_instance

variable (J) in
/-- **A local smooth one-form is killed by `Ω¹ ⟶ Ω¹/Λ` exactly when its values lie in `Λ`**: the
projection kills a section `τ` of `Ω¹ = Ω¹/0` over `V` exactly when at every point `y` of `V` the
covector `τ y`, read through `T*_y B ⧸ 0 ≃ T*_y B`, lies in `Λ y`. -/
theorem oneFormModPresheafMap_bot_app_eq_zero_iff {V : (Opens (TopCat.of B))ᵒᵖ}
    (τ : (oneFormModPresheaf J fun b ↦ (⊥ : AddSubgroup (TangentSpace J b →L[ℝ] ℝ))).obj V) :
    (oneFormModPresheafMap J fun b ↦ (bot_le : ⊥ ≤ Λ b)).app V τ = 0 ↔
      ∀ y : (V.unop : Set B), QuotientAddGroup.quotientBot (oneFormModPresheaf.val τ y) ∈ Λ y := by
  have key : ∀ y : (V.unop : Set B), oneFormModPresheaf.val ((oneFormModPresheafMap J fun b ↦
      (bot_le : ⊥ ≤ Λ b)).app V τ) y =
        QuotientAddGroup.mk (QuotientAddGroup.quotientBot (oneFormModPresheaf.val τ y)) := by
    intro y
    rw [oneFormModPresheafMap_app_apply]
    -- write the class modulo `0` as the class of its covector
    obtain ⟨v, hv⟩ := QuotientAddGroup.mk_surjective (oneFormModPresheaf.val τ y)
    rw [← hv, QuotientAddGroup.map_mk, AddMonoidHom.id_apply]
    exact congrArg _
      ((AddEquiv.eq_symm_apply _).1 (QuotientAddGroup.quotientBot_symm_apply v).symm).symm
  refine ⟨fun h y ↦ ?_, fun h ↦ oneFormModPresheaf.ext fun y ↦ ?_⟩
  · rw [← QuotientAddGroup.eq_zero_iff, ← key, h, oneFormModPresheaf_zero_apply]
  · rw [key, oneFormModPresheaf_zero_apply, QuotientAddGroup.eq_zero_iff]
    exact h y

end Map

/-! ### The inclusion of closed one-forms -/

section Closed

/-- The inclusion `Z¹/Λ → Ω¹/Λ` on sections over `V`: a section of the presheaf of closed one-forms
modulo `Λ`, a family of classes of local closed one-forms, is a family of classes of local smooth
one-forms. -/
private def oneFormModSectionsOfClosed (V : (Opens (TopCat.of B))ᵒᵖ) :
    (closedFormModPresheaf J Λ).obj V →ₗ[ℤ] (oneFormModPresheaf J Λ).obj V :=
  let f : (closedFormModPresheaf J Λ).obj V →+ (oneFormModPresheaf J Λ).obj V :=
    { toFun τ := oneFormModPresheaf.mk (V := V.unop) (closedFormModPresheaf.val τ)
        (mem_oneFormModSections_iff.2 fun b ↦ by
          obtain ⟨α, -, hτα⟩ := closedFormModPresheaf.exists_eventually_val_eq τ b
          exact ⟨α, hτα⟩)
      map_zero' := oneFormModPresheaf.ext fun y ↦ by simp
      map_add' _ _ := oneFormModPresheaf.ext fun y ↦ by simp }
  { f with map_smul' n τ := by simpa using map_intCast_smul f ℤ ℤ n τ }

/-- **The inclusion `Z¹/Λ ⟶ Ω¹/Λ`** of the presheaf of closed one-forms modulo `Λ` into the
presheaf of smooth one-forms modulo `Λ`. -/
def oneFormModPresheafOfClosed : closedFormModPresheaf J Λ ⟶ oneFormModPresheaf J Λ where
  app V := ModuleCat.ofHom (oneFormModSectionsOfClosed J Λ V)
  naturality _ _ f := ModuleCat.hom_ext (LinearMap.ext fun τ ↦ oneFormModPresheaf.ext fun y ↦
    -- both sides are the class of `τ` at `y`, by restriction in `Z¹/Λ`
    closedFormModPresheaf_map_apply J Λ f τ y)

/-- The inclusion `Z¹/Λ ⟶ Ω¹/Λ` keeps the class at every point. -/
@[simp]
theorem oneFormModPresheafOfClosed_app_apply {V : (Opens (TopCat.of B))ᵒᵖ}
    (τ : (closedFormModPresheaf J Λ).obj V) (y : (V.unop : Set B)) :
    oneFormModPresheaf.val ((oneFormModPresheafOfClosed J Λ).app V τ) y =
      closedFormModPresheaf.val τ y :=
  (rfl)

/-- The inclusion `Z¹/Λ ⟶ Ω¹/Λ` is injective on sections. -/
theorem oneFormModPresheafOfClosed_app_injective (V : (Opens (TopCat.of B))ᵒᵖ) :
    Function.Injective ((oneFormModPresheafOfClosed J Λ).app V) := fun τ τ' h ↦
  closedFormModPresheaf.ext fun y ↦ by
    simpa using congrArg (oneFormModPresheaf.val · y) h

/-- **The inclusion `Z¹/Λ ⟶ Ω¹/Λ`**, as a morphism of sheaves. -/
def oneFormModSheafOfClosed : closedFormModSheaf J Λ ⟶ oneFormModSheaf J Λ where
  hom := oneFormModPresheafOfClosed J Λ

/-- The underlying morphism of presheaves of the inclusion is
`TauCeti.oneFormModPresheafOfClosed J Λ`. -/
@[simp]
theorem oneFormModSheafOfClosed_hom :
    (oneFormModSheafOfClosed J Λ).hom = oneFormModPresheafOfClosed J Λ :=
  (rfl)

/-- **The inclusion `Z¹/Λ ⟶ Ω¹/Λ` is a monomorphism of sheaves.** -/
instance mono_oneFormModSheafOfClosed : Mono (oneFormModSheafOfClosed J Λ) := by
  have : ∀ V, Mono ((oneFormModPresheafOfClosed J Λ).app V) := fun V ↦
    (ModuleCat.mono_iff_injective _).2 (oneFormModPresheafOfClosed_app_injective J Λ V)
  have : Mono (oneFormModPresheafOfClosed J Λ) := NatTrans.mono_of_mono_app _
  exact (sheafToPresheaf _ _).mono_of_mono_map this

variable {J Λ} in
/-- **The inclusions commute with the reductions**: reducing a class of a local closed one-form
modulo `Λ' ≥ Λ` and then regarding it as a class of a smooth one-form is the same as regarding it
as a class of a smooth one-form and then reducing it. -/
@[reassoc (attr := simp)]
theorem closedFormModPresheafMap_comp_oneFormModPresheafOfClosed
    {Λ' : (b : B) → AddSubgroup (TangentSpace J b →L[ℝ] ℝ)} (hΛ : ∀ b, Λ b ≤ Λ' b) :
    closedFormModPresheafMap J hΛ ≫ oneFormModPresheafOfClosed J Λ' =
      oneFormModPresheafOfClosed J Λ ≫ oneFormModPresheafMap J hΛ :=
  NatTrans.ext (funext fun _ ↦ ModuleCat.hom_ext (LinearMap.ext fun _ ↦
    oneFormModPresheaf.ext fun _ ↦ by simp))

variable {J Λ} in
/-- The inclusions `Z¹/Λ ⟶ Ω¹/Λ` of sheaves commute with the reductions. -/
@[reassoc (attr := simp)]
theorem closedFormModSheafMap_comp_oneFormModSheafOfClosed
    {Λ' : (b : B) → AddSubgroup (TangentSpace J b →L[ℝ] ℝ)} (hΛ : ∀ b, Λ b ≤ Λ' b) :
    closedFormModSheafMap J hΛ ≫ oneFormModSheafOfClosed J Λ' =
      oneFormModSheafOfClosed J Λ ≫ oneFormModSheafMap J hΛ :=
  Sheaf.hom_ext <| by
    rw [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom,
      closedFormModSheafMap_hom, oneFormModSheafOfClosed_hom, oneFormModSheafOfClosed_hom,
      oneFormModSheafMap_hom]
    exact closedFormModPresheafMap_comp_oneFormModPresheafOfClosed hΛ

end Closed

end General

/-! ### The short exact sequence

The category of sheaves of `ℤ`-modules on `B` is abelian when the modules live in the universe of
`B`, so from here on the model space `F` of `B` lives in that universe too. -/

section Sequence

variable {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] {H : Type*} [TopologicalSpace H]
  (J : ModelWithCorners ℝ F H) {B : Type u} [TopologicalSpace B] [ChartedSpace H B]
  [IsManifold J ∞ B] (Λ : (b : B) → AddSubgroup (TangentSpace J b →L[ℝ] ℝ))

/-- **The sheaf of smooth one-forms with values in `Λ`**: the kernel of the projection
`Ω¹ ⟶ Ω¹/Λ`. By `TauCeti.mem_range_oneFormModSequence_f_app_iff`, its local sections are the local
smooth one-forms whose values lie in `Λ`. It is the first object of `TauCeti.oneFormModSequence`
(`TauCeti.oneFormModSequence_X₁`). -/
def oneFormLatticeSheaf : TopCat.Sheaf (ModuleCat.{u} ℤ) (TopCat.of B) :=
  kernel (oneFormModSheafMap J fun b ↦ (bot_le : ⊥ ≤ Λ b))

/-- **The sequence `Λ ⟶ Ω¹ ⟶ Ω¹/Λ`** of sheaves of abelian groups: the inclusion of the smooth
one-forms with values in `Λ` into the smooth one-forms, followed by the reduction modulo `Λ`. -/
abbrev oneFormModSequence : ShortComplex (TopCat.Sheaf (ModuleCat.{u} ℤ) (TopCat.of B)) :=
  ShortComplex.kernelSequence (oneFormModSheafMap J fun b ↦ (bot_le : ⊥ ≤ Λ b))

/-- The first object of the sequence `Λ ⟶ Ω¹ ⟶ Ω¹/Λ` is the sheaf of smooth one-forms with values
in `Λ`. -/
theorem oneFormModSequence_X₁ : (oneFormModSequence J Λ).X₁ = oneFormLatticeSheaf J Λ :=
  (rfl)

/-- **The sequence `0 → Λ → Ω¹ → Ω¹/Λ → 0` is short exact**: its first sheaf is the kernel of the
projection `Ω¹ ⟶ Ω¹/Λ`, which is an epimorphism of sheaves. -/
theorem oneFormModSequence_shortExact : (oneFormModSequence J Λ).ShortExact :=
  have : Epi (oneFormModSequence J Λ).g := epi_oneFormModSheafMap J fun _ ↦ bot_le
  { exact := ShortComplex.kernelSequence_exact _ }

/-- **The local sections of the lattice sheaf are the smooth one-forms with values in `Λ`**: a
section `τ` of `Ω¹ = Ω¹/0` over `V` comes from a section of `TauCeti.oneFormLatticeSheaf` exactly
when at every point `y` of `V` the covector `τ y` lies in `Λ y`. -/
theorem mem_range_oneFormModSequence_f_app_iff {V : Opens (TopCat.of B)}
    (τ : (oneFormModPresheaf J fun b ↦ (⊥ : AddSubgroup (TangentSpace J b →L[ℝ] ℝ))).obj
      (op V)) :
    (∃ σ, (oneFormModSequence J Λ).f.hom.app (op V) σ = τ) ↔
      ∀ y : (V : Set B), QuotientAddGroup.quotientBot (oneFormModPresheaf.val τ y) ∈ Λ y := by
  have hS := (oneFormModSequence_shortExact J Λ).exact.map_of_mono_of_preservesKernel
    (sheafToPresheaf _ _ ⋙ (evaluation _ _).obj (op V)) inferInstance inferInstance
  -- membership in the range and the kernel unfold to the two sides; the rewrites
  -- `LinearMap.mem_range`/`LinearMap.mem_ker` do not fire, since `τ` is typed by the presheaf
  -- `oneFormModPresheaf J ⊥` rather than by the bundled sheaf it underlies
  exact (SetLike.ext_iff.1 hS.moduleCat_range_eq_ker τ).trans
    (oneFormModPresheafMap_bot_app_eq_zero_iff J τ)

/-- **The morphism of short exact sequences from closed to smooth one-forms**: the inclusions
`Z¹ ⟶ Ω¹` and `Z¹/Λ ⟶ Ω¹/Λ` (`TauCeti.oneFormModSheafOfClosed`) commute with the projections, so
they induce a map of kernels, and form a morphism from `Λ ⟶ Z¹ ⟶ Z¹/Λ`
(`TauCeti.closedFormModSequence`) to `Λ ⟶ Ω¹ ⟶ Ω¹/Λ` (`TauCeti.oneFormModSequence`). -/
def closedFormModSequenceMap : closedFormModSequence J Λ ⟶ oneFormModSequence J Λ where
  τ₁ := kernel.map _ _ (oneFormModSheafOfClosed J fun _ ↦ ⊥) (oneFormModSheafOfClosed J Λ)
    (closedFormModSheafMap_comp_oneFormModSheafOfClosed _)
  τ₂ := oneFormModSheafOfClosed J fun _ ↦ ⊥
  τ₃ := oneFormModSheafOfClosed J Λ
  comm₁₂ := kernel.lift_ι _ _ _
  comm₂₃ := (closedFormModSheafMap_comp_oneFormModSheafOfClosed _).symm

/-- The middle component of `TauCeti.closedFormModSequenceMap` is the inclusion `Z¹ ⟶ Ω¹`. -/
@[simp]
theorem closedFormModSequenceMap_τ₂ :
    (closedFormModSequenceMap J Λ).τ₂ = oneFormModSheafOfClosed J fun _ ↦ ⊥ :=
  (rfl)

/-- The last component of `TauCeti.closedFormModSequenceMap` is the inclusion `Z¹/Λ ⟶ Ω¹/Λ`. -/
@[simp]
theorem closedFormModSequenceMap_τ₃ :
    (closedFormModSequenceMap J Λ).τ₃ = oneFormModSheafOfClosed J Λ :=
  (rfl)

/-- The first component of `TauCeti.closedFormModSequenceMap` is the map of kernels induced by the
inclusions `Z¹ ⟶ Ω¹` and `Z¹/Λ ⟶ Ω¹/Λ`. -/
@[simp]
theorem closedFormModSequenceMap_τ₁ :
    (closedFormModSequenceMap J Λ).τ₁ =
      kernel.map _ _ (oneFormModSheafOfClosed J fun _ ↦ ⊥) (oneFormModSheafOfClosed J Λ)
        (closedFormModSheafMap_comp_oneFormModSheafOfClosed _) :=
  (rfl)

end Sequence

/-! ### The connecting maps

The connecting map of Čech cohomology is available for sheaves of modules over a ring in the
universe of the space, so for `ℤ`-modules `B` and its model space live in `Type`. -/

section Connecting

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {H : Type*}
  [TopologicalSpace H] (J : ModelWithCorners ℝ F H) {B : Type} [TopologicalSpace B]
  [ChartedSpace H B] [IsManifold J ∞ B] [T2Space B] [CompactSpace B]
  (Λ : (b : B) → AddSubgroup (TangentSpace J b →L[ℝ] ℝ))

/-- **The connecting maps are natural along `Z¹ ⊆ Ω¹`.** On a compact Hausdorff manifold, the
connecting map `Hⁿ(B; Z¹/Λ) → Hⁿ⁺¹(B; Λ)` of `0 → Λ → Z¹ → Z¹/Λ → 0`, followed by the map to the
cohomology of the lattice sheaf of smooth one-forms, is the map induced by `Z¹/Λ ⊆ Ω¹/Λ` followed
by the connecting map of `0 → Λ → Ω¹ → Ω¹/Λ → 0`. -/
@[reassoc]
theorem cechCohomologyδ_comp_cechCohomology_map_closedFormModSequenceMap (n : ℕ) :
    (closedFormModSequence_shortExact J Λ).cechCohomologyδ n ≫
        (Topology.cechCohomology (TopCat.of B) (ModuleCat ℤ) (n + 1)).map
          (closedFormModSequenceMap J Λ).τ₁.hom =
      (Topology.cechCohomology (TopCat.of B) (ModuleCat ℤ) n).map
          (oneFormModPresheafOfClosed J Λ) ≫
        (oneFormModSequence_shortExact J Λ).cechCohomologyδ n :=
  (closedFormModSequence_shortExact J Λ).cechCohomologyδ_naturality
    (oneFormModSequence_shortExact J Λ) (closedFormModSequenceMap J Λ) n

/-- **The connecting classes agree along `Z¹/Λ ⊆ Ω¹/Λ`**, elementwise: for a class
`t ∈ Hⁿ(B; Z¹/Λ)`, the class `δ_{Z¹} t ∈ Hⁿ⁺¹(B; Λ)`, read in the lattice sheaf of smooth
one-forms, is the connecting class `δ_{Ω¹}` of the image of `t` in `Hⁿ(B; Ω¹/Λ)`. -/
theorem cechCohomology_map_closedFormModSequenceMap_cechCohomologyδ (n : ℕ)
    (t : (Topology.cechCohomology (TopCat.of B) (ModuleCat ℤ) n).obj
      (closedFormModSequence J Λ).X₃.obj) :
    (Topology.cechCohomology (TopCat.of B) (ModuleCat ℤ) (n + 1)).map
        (closedFormModSequenceMap J Λ).τ₁.hom
        ((closedFormModSequence_shortExact J Λ).cechCohomologyδ n t) =
      (oneFormModSequence_shortExact J Λ).cechCohomologyδ n
        ((Topology.cechCohomology (TopCat.of B) (ModuleCat ℤ) n).map
          (oneFormModPresheafOfClosed J Λ) t) :=
  ConcreteCategory.congr_hom
    (cechCohomologyδ_comp_cechCohomology_map_closedFormModSequenceMap J Λ n) t

end Connecting

end TauCeti
