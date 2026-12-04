/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import TauCeti.Algebra.Homology.SpectralSequence.Tower
public import TauCeti.CategoryTheory.Functor.MittagLefflerTower
public import TauCeti.CategoryTheory.Preadditive.Tower.Lim

/-!
# The cycle tower of a spectral sequence at an Artinian position

For a spectral sequence `E` with first page `r₀` and a position `pq`, the cycle subobjects
`Z_r(pq)` (`CategoryTheory.SpectralSequence.cyclesSubobject`) decrease with `r`. We package them,
indexed by `n ↦ Z_{r₀ + n}(pq)` with the inclusions as transitions, as a tower
`CategoryTheory.SpectralSequence.cycleTower`. When `E` is regular at `pq`, in particular when the
first-page object `(E.page r₀).X pq` is Artinian, the tower is eventually constant, so its `lim¹`
vanishes and it is Mittag–Leffler, since its transitions are eventually isomorphisms.

## Main declarations

* `CategoryTheory.SpectralSequence.cycleTower`: the tower `n ↦ Z_{r₀ + n}(pq)`.
* `CategoryTheory.SpectralSequence.isRegularAt_of_isArtinianObject`: `E` is regular at a position
  whose first-page object is Artinian.
* `CategoryTheory.SpectralSequence.exists_isIso_cycleTower_map`: at a regular position the
  transitions of the cycle tower are isomorphisms from some index on.
* `CategoryTheory.SpectralSequence.isZero_towerLimOne_cycleTower`: at a regular position the
  cycle tower has `lim¹ = 0`.
* `CategoryTheory.SpectralSequence.isMittagLefflerTower_cycleTower`: at a regular position the
  cycle tower is Mittag–Leffler.
-/

@[expose] public section

noncomputable section

namespace CategoryTheory.SpectralSequence

open Limits Opposite

universe v u

variable {C : Type u} [Category.{v} C] [Abelian C] {κ : Type*} {c : ℤ → ComplexShape κ} {r₀ : ℤ}
  (E : SpectralSequence C c r₀) (pq : κ)

/-- The *cycle tower* `n ↦ Z_{r₀ + n}(pq)` of a spectral sequence at a position `pq`, with the
inclusions of subobjects of the first-page object as transitions. -/
def cycleTower : ℕᵒᵖ ⥤ C :=
  Functor.ofOpSequence (X := fun n : ℕ ↦ (E.cyclesSubobject pq (r₀ + n) : C))
    fun n ↦ Subobject.ofLE _ _ (E.cyclesSubobject_anti pq (by lia) (by lia))

@[simp]
lemma cycleTower_obj (n : ℕ) :
    (E.cycleTower pq).obj (op n) = (E.cyclesSubobject pq (r₀ + n) : C) :=
  rfl

@[simp]
lemma cycleTower_map_succ (n : ℕ) :
    (E.cycleTower pq).map (homOfLE (Nat.le_add_right n 1)).op =
      Subobject.ofLE _ _ (E.cyclesSubobject_anti pq (by lia) (by lia)) :=
  Functor.ofOpSequence_map_homOfLE_succ _ n

/-- The transition `Z_{r₀ + n}(pq) ⟶ Z_{r₀ + m}(pq)` of the cycle tower, for `m ≤ n`, is the
inclusion of subobjects. -/
@[simp]
lemma cycleTower_map {m n : ℕ} (h : m ≤ n) :
    (E.cycleTower pq).map (homOfLE h).op =
      Subobject.ofLE _ _ (E.cyclesSubobject_anti pq (by lia) (by lia)) := by
  induction n, h using Nat.le_induction with
  | base => exact ((E.cycleTower pq).map_id _).trans (Subobject.ofLE_refl _).symm
  | succ n hmn ih =>
    rw [show (homOfLE (hmn.trans (Nat.le_add_right n 1))).op =
        (homOfLE (Nat.le_add_right n 1)).op ≫ (homOfLE hmn).op from rfl,
      Functor.map_comp, cycleTower_map_succ, ih]
    exact Subobject.ofLE_comp_ofLE _ _ _ _ _

/-- At a regular position the transitions of the cycle tower are isomorphisms from some index on:
the decreasing chain `Z_r(pq)` is eventually constant. -/
theorem exists_isIso_cycleTower_map (h : E.IsRegularAt pq) :
    ∃ N, ∀ n, N ≤ n → IsIso ((E.cycleTower pq).map (homOfLE (Nat.le_add_right n 1)).op) := by
  obtain ⟨s, hs, hZ⟩ := (E.isRegularAt_iff_eventually_const_cyclesSubobject pq).1 h
  refine ⟨(s - r₀).toNat, fun n hn ↦ ?_⟩
  have h : E.cyclesSubobject pq (r₀ + (n + 1 : ℕ)) = E.cyclesSubobject pq (r₀ + n) :=
    (hZ _ (by lia)).trans (hZ _ (by lia)).symm
  rw [cycleTower_map_succ]
  exact (Subobject.isoOfEq _ _ h).isIso_hom

/-- At a regular position the cycle tower has `lim¹ = 0`: its transitions are eventually
isomorphisms. -/
theorem isZero_towerLimOne_cycleTower [HasCountableProducts C] (h : E.IsRegularAt pq) :
    IsZero (E.cycleTower pq).towerLimOne := by
  obtain ⟨N, hN⟩ := E.exists_isIso_cycleTower_map pq h
  exact Functor.isZero_towerLimOne_of_isIso_of_le N hN

/-- At a regular position the cycle tower is Mittag–Leffler: its transitions are eventually
isomorphisms. -/
theorem isMittagLefflerTower_cycleTower (h : E.IsRegularAt pq) :
    (E.cycleTower pq).IsMittagLefflerTower := by
  obtain ⟨N, hN⟩ := E.exists_isIso_cycleTower_map pq h
  exact Functor.isMittagLefflerTower_of_isIso_of_le N hN

/-- `E` is regular at a position whose first-page object is Artinian: the decreasing chain
`Z_r(pq)` of its subobjects stabilises. -/
theorem isRegularAt_of_isArtinianObject [IsArtinianObject ((E.page r₀).X pq)] :
    E.IsRegularAt pq := by
  let f : ℕ →o (Subobject ((E.page r₀).X pq))ᵒᵈ :=
    ⟨fun n ↦ OrderDual.toDual (E.cyclesSubobject pq (r₀ + n)),
      fun m n hmn ↦ E.cyclesSubobject_anti pq (by lia) (by lia)⟩
  obtain ⟨N, hN⟩ := antitone_chain_condition_of_isArtinianObject f
  refine (E.isRegularAt_iff_eventually_const_cyclesSubobject pq).2
    ⟨r₀ + N, by lia, fun r hr ↦ ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, r = r₀ + m := ⟨(r - r₀).toNat, by lia⟩
  -- `f k` is by definition `toDual (Z_{r₀ + k}(pq))`, so `toDual_inj` reads off the equality.
  have hm : E.cyclesSubobject pq (r₀ + m) = E.cyclesSubobject pq (r₀ + N) :=
    OrderDual.toDual_inj.1 ((hN m (by lia)).symm.trans (hN N le_rfl))
  exact hm

end CategoryTheory.SpectralSequence
