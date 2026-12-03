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
public import TauCeti.CategoryTheory.Preadditive.Tower.EventuallySplit

/-!
# The cycle tower of a spectral sequence at an Artinian position

For a spectral sequence `E` with first page `r₀` and a position `pq`, the cycle subobjects
`Z_r(pq)` (`CategoryTheory.SpectralSequence.cyclesSubobject`) decrease with `r`. We package them,
indexed by `n ↦ Z_{r₀ + n}(pq)` with the inclusions as transitions, as a tower
`CategoryTheory.SpectralSequence.cycleTower`. When the first-page object `(E.page r₀).X pq` is
Artinian, the tower is eventually constant: it is Mittag–Leffler, and its `lim¹` vanishes since its
transitions are eventually isomorphisms.

## Main declarations

* `CategoryTheory.SpectralSequence.cycleTower`: the tower `n ↦ Z_{r₀ + n}(pq)`.
* `CategoryTheory.SpectralSequence.exists_isIso_cycleTower_map`: at an Artinian position the
  transitions of the cycle tower are isomorphisms from some index on.
* `CategoryTheory.SpectralSequence.isMittagLefflerTower_cycleTower`,
  `CategoryTheory.SpectralSequence.isZero_towerLimOne_cycleTower`: at an Artinian position the
  cycle tower is Mittag–Leffler and has `lim¹ = 0`.
-/

@[expose] public section

noncomputable section

namespace CategoryTheory.SpectralSequence

open Limits Opposite

universe v u

variable {C : Type u} [Category.{v} C] [Abelian C] {κ : Type*} {c : ℤ → ComplexShape κ} {r₀ : ℤ}
  (E : SpectralSequence C c r₀) (pq : κ)

/-- The inclusion `Z_{r₀ + n + 1}(pq) ≤ Z_{r₀ + n}(pq)`. -/
lemma cyclesSubobject_succ_le (n : ℕ) :
    E.cyclesSubobject pq (r₀ + (n + 1 : ℕ)) ≤ E.cyclesSubobject pq (r₀ + n) :=
  E.cyclesSubobject_anti pq (by lia) (by lia)

/-- The *cycle tower* `n ↦ Z_{r₀ + n}(pq)` of a spectral sequence at a position `pq`, with the
inclusions of subobjects of the first-page object as transitions. -/
def cycleTower : ℕᵒᵖ ⥤ C :=
  Functor.ofOpSequence (X := fun n : ℕ ↦ (E.cyclesSubobject pq (r₀ + n) : C))
    fun n ↦ Subobject.ofLE _ _ (E.cyclesSubobject_succ_le pq n)

@[simp]
lemma cycleTower_map_succ (n : ℕ) :
    (E.cycleTower pq).map (homOfLE (Nat.le_add_right n 1)).op =
      Subobject.ofLE _ _ (E.cyclesSubobject_succ_le pq n) :=
  Functor.ofOpSequence_map_homOfLE_succ _ n

variable [IsArtinianObject ((E.page r₀).X pq)]

/-- At a position whose first-page object is Artinian, the transitions of the cycle tower are
isomorphisms from some index on: the decreasing chain `Z_r(pq)` stabilises. -/
theorem exists_isIso_cycleTower_map :
    ∃ N, ∀ n, N ≤ n → IsIso ((E.cycleTower pq).map (homOfLE (Nat.le_add_right n 1)).op) := by
  let f : ℕ →o (Subobject ((E.page r₀).X pq))ᵒᵈ :=
    ⟨fun n ↦ OrderDual.toDual (E.cyclesSubobject pq (r₀ + n)),
      fun m n hmn ↦ E.cyclesSubobject_anti pq (by lia) (by lia)⟩
  obtain ⟨N, hN⟩ := antitone_chain_condition_of_isArtinianObject f
  refine ⟨N, fun n hn ↦ ?_⟩
  have h : E.cyclesSubobject pq (r₀ + (n + 1 : ℕ)) = E.cyclesSubobject pq (r₀ + n) :=
    OrderDual.toDual_inj.1 ((hN (n + 1) (by lia)).symm.trans (hN n hn))
  rw [cycleTower_map_succ]
  exact (Subobject.isoOfEq _ _ h).isIso_hom

/-- At a position whose first-page object is Artinian, the cycle tower is Mittag–Leffler. -/
theorem isMittagLefflerTower_cycleTower : (E.cycleTower pq).IsMittagLefflerTower :=
  Functor.isMittagLefflerTower_of_isArtinianObject fun n ↦ by
    change IsArtinianObject (E.cyclesSubobject pq (r₀ + n) : C)
    exact isArtinianObject_of_mono (Subobject.arrow _)

/-- At a position whose first-page object is Artinian, the cycle tower has `lim¹ = 0`: its
transitions are eventually isomorphisms. -/
theorem isZero_towerLimOne_cycleTower [HasCountableProducts C] :
    IsZero (E.cycleTower pq).towerLimOne := by
  obtain ⟨N, hN⟩ := E.exists_isIso_cycleTower_map pq
  exact Functor.isZero_towerLimOne_of_isIso_of_le N hN

end CategoryTheory.SpectralSequence
