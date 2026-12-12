/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wentao Li
-/
module

public import TauCeti.Logic.Modal.Filtration
public import Mathlib.Logic.Relation
public import Mathlib.Order.Antisymmetrization

/-!
# Filtrations preserving frame conditions

The finest filtration is `Relation.Map` along the quotient map. In particular it inherits
symmetry by `Std.Symm.map`. The coarsest filtration allows all arrows compatible with the
boxed formulas. A relation is a filtration precisely when it lies between these two.

On a symmetric frame, `AntisymmRel` applied to the coarsest filtration enforces the box
condition in both directions. For a transitive frame, Lemmon's construction requires boxes
to persist across each arrow, making the quotient relation transitive. Every filtration
preserves reflexivity and universality.

Only the box part of subformula closure is needed to construct the filtrations. For
`hΦ : IsSubformulaClosed Φ`, pass `hΦ.mem_of_box_mem` to the construction lemmas.

## References

* Richard Zach, *Boxes and Diamonds*, Fall 2025, Definition 5.7, Proposition 5.8,
  Proposition 5.15 and Theorem 5.18, pp. 82–88.
-/

public section

namespace TauCeti.Modal

open Formula

variable {α W : Type*} {R : W → W → Prop} {V : α → Set W} {Φ : Set (Formula α)}
  {S : Quotient (agreeSetoid R V Φ) → Quotient (agreeSetoid R V Φ) → Prop}

/-- Every filtration of a reflexive frame is reflexive. -/
theorem IsFiltration.refl (h : IsFiltration R V Φ S) (hr : ∀ x, R x x) :
    ∀ a, S a a :=
  Quotient.forall.mpr fun x => h.map_rel (hr x)

/-- Every filtration of a universal frame is universal. -/
theorem IsFiltration.universal (h : IsFiltration R V Φ S) (hr : ∀ x y, R x y) :
    ∀ a b, S a b :=
  Quotient.forall.mpr fun x => Quotient.forall.mpr fun y => h.map_rel (hr x y)

variable (R V Φ) in
/-- The coarsest filtration allows an arrow if every boxed formula in `Φ` true at the
source has its argument true at the target. We test all representatives. -/
def coarsestFiltration (a b : Quotient (agreeSetoid R V Φ)) : Prop :=
  ∀ ⦃x y φ⦄, Quotient.mk _ x = a → Quotient.mk _ y = b →
    box φ ∈ Φ → Sat R V x (box φ) → Sat R V y φ

/-- The coarsest condition on arbitrary classes, without any closure assumption on `Φ`. -/
theorem coarsestFiltration_iff {a b : Quotient (agreeSetoid R V Φ)} :
    coarsestFiltration R V Φ a b ↔
      ∀ ⦃x y φ⦄, Quotient.mk _ x = a → Quotient.mk _ y = b →
        box φ ∈ Φ → Sat R V x (box φ) → Sat R V y φ := (Iff.rfl)

/-- The two filtration conditions give lower and upper bounds on the quotient relation. -/
theorem isFiltration_iff :
    IsFiltration R V Φ S ↔
      Relation.Map R (Quotient.mk _) (Quotient.mk _) ≤ S ∧ S ≤ coarsestFiltration R V Φ := by
  rw [Relation.map_le_iff_le_onFun]
  constructor
  · intro h
    refine ⟨fun _ _ hxy => h.map_rel hxy, ?_⟩
    rintro _ _ hab x y φ rfl rfl
    exact h.sat_of_box hab
  · exact fun h => ⟨fun hxy => h.1 _ _ hxy, fun hxy => h.2 _ _ hxy rfl rfl⟩

/-- If each box in the set has its argument in the set, one pair of representatives
suffices to test an arrow. -/
@[simp] theorem coarsestFiltration_mk_iff (hΦ : ∀ {φ}, box φ ∈ Φ → φ ∈ Φ) {x y : W} :
    coarsestFiltration R V Φ (Quotient.mk _ x) (Quotient.mk _ y) ↔
      ∀ φ, box φ ∈ Φ → Sat R V x (box φ) → Sat R V y φ := by
  rw [coarsestFiltration_iff]
  refine ⟨fun h _ => h rfl rfl, ?_⟩
  intro h x' y' φ hx hy hφ hx'
  have hx₁ := (agreeSetoid_mk_eq_iff.mp hx _ hφ).mp hx'
  exact (agreeSetoid_mk_eq_iff.mp hy _ (hΦ hφ)).mpr (h _ hφ hx₁)

/-- The upper bound is a filtration when the set contains the argument of each box. -/
theorem isFiltration_coarsestFiltration (hΦ : ∀ {φ}, box φ ∈ Φ → φ ∈ Φ) :
    IsFiltration R V Φ (coarsestFiltration R V Φ) where
  map_rel hxy := (coarsestFiltration_mk_iff hΦ).mpr fun _ _ hx =>
    (sat_box _ _ _ _).mp hx _ hxy
  sat_of_box h := h rfl rfl

/-- The finest filtration relates exactly those classes joined by an original arrow.
Its symmetry on symmetric frames follows from `Std.Symm.map`. -/
theorem isFiltration_map (hΦ : ∀ {φ}, box φ ∈ Φ → φ ∈ Φ) :
    IsFiltration R V Φ (Relation.Map R (Quotient.mk _) (Quotient.mk _)) :=
  isFiltration_iff.mpr ⟨le_rfl, (isFiltration_iff.mp (isFiltration_coarsestFiltration hΦ)).1⟩

/-- On a symmetric frame, the symmetric part of the coarsest relation is a filtration
whenever `Φ` contains the argument of each of its boxes. -/
theorem isFiltration_antisymmRel (hΦ : ∀ {φ}, box φ ∈ Φ → φ ∈ Φ)
    (hr : ∀ x y, R x y → R y x) :
    IsFiltration R V Φ (AntisymmRel (coarsestFiltration R V Φ)) where
  map_rel hxy :=
    ⟨(isFiltration_coarsestFiltration hΦ).map_rel hxy,
      (isFiltration_coarsestFiltration hΦ).map_rel (hr _ _ hxy)⟩
  sat_of_box h := h.1 rfl rfl

variable (R V Φ) in
/-- Lemmon's filtration requires each boxed formula true at the source to remain true
at the target together with its argument. -/
def lemmonFiltration (a b : Quotient (agreeSetoid R V Φ)) : Prop :=
  ∀ ⦃x y φ⦄, Quotient.mk _ x = a → Quotient.mk _ y = b →
    box φ ∈ Φ → Sat R V x (box φ) → Sat R V y φ ∧ Sat R V y (box φ)

/-- Lemmon's condition on arbitrary classes, without any closure assumption on `Φ`. -/
theorem lemmonFiltration_iff {a b : Quotient (agreeSetoid R V Φ)} :
    lemmonFiltration R V Φ a b ↔
      ∀ ⦃x y φ⦄, Quotient.mk _ x = a → Quotient.mk _ y = b →
        box φ ∈ Φ → Sat R V x (box φ) → Sat R V y φ ∧ Sat R V y (box φ) := (Iff.rfl)

/-- One pair of representatives suffices for Lemmon's condition if the set contains
the argument of each box. -/
@[simp] theorem lemmonFiltration_mk_iff (hΦ : ∀ {φ}, box φ ∈ Φ → φ ∈ Φ) {x y : W} :
    lemmonFiltration R V Φ (Quotient.mk _ x) (Quotient.mk _ y) ↔
      ∀ φ, box φ ∈ Φ → Sat R V x (box φ) → Sat R V y φ ∧ Sat R V y (box φ) := by
  rw [lemmonFiltration_iff]
  refine ⟨fun h _ => h rfl rfl, ?_⟩
  intro h x' y' φ hx hy hφ hx'
  have hy₁ := h _ hφ ((agreeSetoid_mk_eq_iff.mp hx _ hφ).mp hx')
  exact ⟨(agreeSetoid_mk_eq_iff.mp hy _ (hΦ hφ)).mpr hy₁.1,
    (agreeSetoid_mk_eq_iff.mp hy _ hφ).mpr hy₁.2⟩

instance : IsTrans _ (lemmonFiltration R V Φ) where
  trans _ b _ hab hbc := by
    obtain ⟨y, rfl⟩ := Quotient.exists_rep b
    intro x z φ hx hz hφ h
    exact hbc rfl hz hφ (hab hx rfl hφ h).2

/-- On a transitive frame, Lemmon's relation is a filtration whenever `Φ` contains
the argument of each of its boxes. -/
theorem isFiltration_lemmonFiltration (hΦ : ∀ {φ}, box φ ∈ Φ → φ ∈ Φ)
    (hr : ∀ x y z, R x y → R y z → R x z) :
    IsFiltration R V Φ (lemmonFiltration R V Φ) where
  map_rel hxy := (lemmonFiltration_mk_iff hΦ).mpr fun _ _ hx =>
    ⟨(sat_box _ _ _ _).mp hx _ hxy, (sat_box _ _ _ _).mpr fun z hyz =>
      (sat_box _ _ _ _).mp hx z (hr _ _ _ hxy hyz)⟩
  sat_of_box h hφ hx := (h rfl rfl hφ hx).1

end TauCeti.Modal
