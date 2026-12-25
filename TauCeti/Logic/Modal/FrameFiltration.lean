/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wentao Li
-/
module

public import TauCeti.Logic.Modal.Filtration
public import TauCeti.Logic.Modal.System
public import Mathlib.Logic.Relation
public import Mathlib.Order.Antisymmetrization

/-!
# Filtrations preserving frame conditions

For any set of formulas `Φ`, the image of the original relation under the quotient map
is a lower bound on all filtrations. The requirement that every arrow respect the boxes
in `Φ` gives an upper bound. A relation is a filtration exactly when it lies between them.
Every filtration preserves reflexivity and universality.

If `Φ` contains the argument of each of its boxes, both bounds are themselves filtrations.
The lower bound is `Relation.Map`, which inherits symmetry by `Std.Symm.map`. On a symmetric
frame, `AntisymmRel` applied to the upper bound gives a second symmetric filtration.

Lemmon's relation requires each box in `Φ` true at the source to persist at the target.
This relation is always transitive. It is a filtration when the original frame is
transitive and `Φ` contains the argument of each of its boxes.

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
/-- The upper bound on all filtration relations tests the box condition on every pair
of representatives. It is a filtration when `Φ` contains the argument of each of its boxes. -/
def coarsestFiltration (a b : Quotient (agreeSetoid R V Φ)) : Prop :=
  (a, b) ∈ Set.kernImage (Prod.map (Quotient.mk _) (Quotient.mk _))
    {p : W × W | ∀ ⦃φ⦄, box φ ∈ Φ → Sat R V p.1 (box φ) → Sat R V p.2 φ}

/-- The coarsest condition on arbitrary classes, without any closure assumption on `Φ`. -/
theorem coarsestFiltration_iff {a b : Quotient (agreeSetoid R V Φ)} :
    coarsestFiltration R V Φ a b ↔
      ∀ ⦃x y⦄, Quotient.mk _ x = a → Quotient.mk _ y = b → ∀ {φ},
        box φ ∈ Φ → Sat R V x (box φ) → Sat R V y φ := by
  simp only [coarsestFiltration, Set.kernImage, Set.mem_ofPred_eq, Prod.forall,
    Prod.map_apply, Prod.mk.injEq, and_imp]

/-- The two filtration conditions give lower and upper bounds on the quotient relation. -/
theorem isFiltration_iff :
    IsFiltration R V Φ S ↔
      Relation.Map R (Quotient.mk _) (Quotient.mk _) ≤ S ∧ S ≤ coarsestFiltration R V Φ := by
  rw [Relation.map_le_iff_le_onFun]
  let A := Quotient (agreeSetoid R V Φ)
  let q := Quotient.mk (agreeSetoid R V Φ)
  have upper (t : Set (W × W)) :
      S ≤ (fun a b => (a, b) ∈ Set.kernImage (Prod.map q q) t) ↔
        ∀ x y, S (q x) (q y) → (x, y) ∈ t := by
    simpa only [Set.subset_def, Prod.forall, Set.mem_ofPred_eq, Set.mem_preimage,
      Prod.map_apply, Pi.le_def, le_Prop_eq] using
      Set.subset_kernImage_iff (s := {p : A × A | S p.1 p.2}) (f := Prod.map q q) (t := t)
  unfold coarsestFiltration
  rw [upper]
  exact ⟨fun h => ⟨fun _ _ hxy => h.map_rel hxy, fun _ _ hxy _ => h.sat_of_box hxy⟩,
    fun h => ⟨fun hxy => h.1 _ _ hxy, fun hxy hφ => h.2 _ _ hxy hφ⟩⟩

/-- If each box in the set has its argument in the set, one pair of representatives
suffices to test an arrow. -/
@[simp] theorem coarsestFiltration_mk_iff (hΦ : ∀ {φ}, box φ ∈ Φ → φ ∈ Φ) {x y : W} :
    coarsestFiltration R V Φ (Quotient.mk _ x) (Quotient.mk _ y) ↔
      ∀ φ, box φ ∈ Φ → Sat R V x (box φ) → Sat R V y φ := by
  rw [coarsestFiltration_iff]
  refine ⟨fun h _ => h rfl rfl, ?_⟩
  intro h x' y' hx hy φ hφ hx'
  have hx₁ := (agreeSetoid_mk_eq_iff.mp hx _ hφ).mp hx'
  exact (agreeSetoid_mk_eq_iff.mp hy _ (hΦ hφ)).mpr (h _ hφ hx₁)

/-- The upper bound is a filtration when the set contains the argument of each box. -/
theorem isFiltration_coarsestFiltration (hΦ : ∀ {φ}, box φ ∈ Φ → φ ∈ Φ) :
    IsFiltration R V Φ (coarsestFiltration R V Φ) where
  map_rel hxy := (coarsestFiltration_mk_iff hΦ).mpr fun _ _ hx =>
    (sat_box _ _ _ _).mp hx _ hxy
  sat_of_box h := coarsestFiltration_iff.mp h rfl rfl

/-- The image of `R` under the quotient map is the finest filtration whenever `Φ` contains
the argument of each of its boxes. It inherits symmetry by `Std.Symm.map`. -/
theorem isFiltration_map (hΦ : ∀ {φ}, box φ ∈ Φ → φ ∈ Φ) :
    IsFiltration R V Φ (Relation.Map R (Quotient.mk _) (Quotient.mk _)) :=
  isFiltration_iff.mpr ⟨le_rfl, (isFiltration_iff.mp (isFiltration_coarsestFiltration hΦ)).1⟩

/-- On representatives, the symmetric part of the upper bound checks the box condition
in both directions. -/
@[simp] theorem antisymmRel_coarsestFiltration_mk_iff (hΦ : ∀ {φ}, box φ ∈ Φ → φ ∈ Φ)
    {x y : W} :
    AntisymmRel (coarsestFiltration R V Φ) (Quotient.mk _ x) (Quotient.mk _ y) ↔
      (∀ φ, box φ ∈ Φ → Sat R V x (box φ) → Sat R V y φ) ∧
      (∀ φ, box φ ∈ Φ → Sat R V y (box φ) → Sat R V x φ) :=
  and_congr (coarsestFiltration_mk_iff hΦ) (coarsestFiltration_mk_iff hΦ)

/-- On a symmetric frame, the symmetric part of the coarsest relation is a filtration
whenever `Φ` contains the argument of each of its boxes. -/
theorem isFiltration_antisymmRel (hΦ : ∀ {φ}, box φ ∈ Φ → φ ∈ Φ)
    (hr : ∀ x y, R x y → R y x) :
    IsFiltration R V Φ (AntisymmRel (coarsestFiltration R V Φ)) where
  map_rel hxy :=
    ⟨(isFiltration_coarsestFiltration hΦ).map_rel hxy,
      (isFiltration_coarsestFiltration hΦ).map_rel (hr _ _ hxy)⟩
  sat_of_box h := coarsestFiltration_iff.mp h.1 rfl rfl

variable (R V Φ) in
/-- Lemmon's relation on classes tests every pair of representatives. Each boxed formula
in `Φ` true at the source must hold at the target together with its argument. -/
def lemmonFiltration (a b : Quotient (agreeSetoid R V Φ)) : Prop :=
  (a, b) ∈ Set.kernImage (Prod.map (Quotient.mk _) (Quotient.mk _))
    {p : W × W | ∀ ⦃φ⦄, box φ ∈ Φ → Sat R V p.1 (box φ) → Sat R V p.2 φ ∧ Sat R V p.2 (box φ)}

/-- Lemmon's condition on arbitrary classes, without any closure assumption on `Φ`. -/
theorem lemmonFiltration_iff {a b : Quotient (agreeSetoid R V Φ)} :
    lemmonFiltration R V Φ a b ↔
      ∀ ⦃x y⦄, Quotient.mk _ x = a → Quotient.mk _ y = b → ∀ {φ},
        box φ ∈ Φ → Sat R V x (box φ) → Sat R V y φ ∧ Sat R V y (box φ) := by
  simp only [lemmonFiltration, Set.kernImage, Set.mem_ofPred_eq, Prod.forall,
    Prod.map_apply, Prod.mk.injEq, and_imp]

/-- One pair of representatives suffices for Lemmon's condition if the set contains
the argument of each box. -/
@[simp] theorem lemmonFiltration_mk_iff (hΦ : ∀ {φ}, box φ ∈ Φ → φ ∈ Φ) {x y : W} :
    lemmonFiltration R V Φ (Quotient.mk _ x) (Quotient.mk _ y) ↔
      ∀ φ, box φ ∈ Φ → Sat R V x (box φ) → Sat R V y φ ∧ Sat R V y (box φ) := by
  rw [lemmonFiltration_iff]
  refine ⟨fun h _ => h rfl rfl, ?_⟩
  intro h x' y' hx hy φ hφ hx'
  have hy₁ := h _ hφ ((agreeSetoid_mk_eq_iff.mp hx _ hφ).mp hx')
  exact ⟨(agreeSetoid_mk_eq_iff.mp hy _ (hΦ hφ)).mpr hy₁.1,
    (agreeSetoid_mk_eq_iff.mp hy _ hφ).mpr hy₁.2⟩

instance : IsTrans _ (lemmonFiltration R V Φ) where
  trans _ b _ hab hbc := by
    obtain ⟨y, rfl⟩ := Quotient.exists_rep b
    rw [lemmonFiltration_iff] at hab hbc ⊢
    intro x z hx hz φ hφ h
    exact hbc rfl hz hφ (hab hx rfl hφ h).2

/-- On a transitive frame, Lemmon's relation is a filtration whenever `Φ` contains
the argument of each of its boxes. -/
theorem isFiltration_lemmonFiltration (hΦ : ∀ {φ}, box φ ∈ Φ → φ ∈ Φ)
    (hr : ∀ x y z, R x y → R y z → R x z) :
    IsFiltration R V Φ (lemmonFiltration R V Φ) where
  map_rel hxy := (lemmonFiltration_mk_iff hΦ).mpr fun _ _ hx =>
    ⟨(sat_box _ _ _ _).mp hx _ hxy, (sat_box _ _ _ _).mpr fun z hyz =>
      (sat_box _ _ _ _).mp hx z (hr _ _ _ hxy hyz)⟩
  sat_of_box h hφ hx := (lemmonFiltration_iff.mp h rfl rfl hφ hx).1

namespace ModalSystem

/-- A frame of K, T, K4, S4 or KTB admits a filtration in the same class through any set
containing the arguments of its boxed formulas. -/
theorem exists_isFiltration_frameClass (L : ModalSystem) (hL : L ≠ S5)
    (hR : L.frameClass W R) (hΦ : ∀ {ψ}, box ψ ∈ Φ → ψ ∈ Φ) :
    ∃ S : Quotient (agreeSetoid R V Φ) → Quotient (agreeSetoid R V Φ) → Prop,
      IsFiltration R V Φ S ∧ L.frameClass _ S := by
  cases L with
  | K => exact ⟨_, isFiltration_map hΦ, frameClass_K _ _⟩
  | T =>
    have hS := isFiltration_map (R := R) (V := V) hΦ
    exact ⟨_, hS, (frameClass_T _ _).mpr (hS.refl ((frameClass_T _ _).mp hR))⟩
  | K4 =>
    have hS := isFiltration_lemmonFiltration (V := V) hΦ ((frameClass_K4 _ _).mp hR)
    exact ⟨_, hS, (frameClass_K4 _ _).mpr IsTrans.trans⟩
  | S4 =>
    obtain ⟨hr, ht⟩ := (frameClass_S4 _ _).mp hR
    have hS := isFiltration_lemmonFiltration (V := V) hΦ ht
    exact ⟨_, hS, (frameClass_S4 _ _).mpr ⟨hS.refl hr, IsTrans.trans⟩⟩
  | KTB =>
    obtain ⟨hr, hs⟩ := (frameClass_KTB _ _).mp hR
    have hS := isFiltration_antisymmRel (V := V) hΦ hs
    exact ⟨_, hS, (frameClass_KTB _ _).mpr ⟨hS.refl hr, fun _ _ => AntisymmRel.symm⟩⟩
  | S5 => exact (hL rfl).elim

end ModalSystem

end TauCeti.Modal
