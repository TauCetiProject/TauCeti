/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicThickeningSystem.Basic

/-!
# Adic diagrams of thickenings

`TauCeti.FormalScheme.IsAdicThickeningSystem` specifies the input for reconstructing a formal
scheme from its infinitesimal levels. It requires thickenings, the power law on all affine opens
and finite generation of the first kernel. `TauCeti.FormalScheme.ThickeningSystem` is the full
subcategory of these diagrams.

For such a diagram, `IsAdicThickeningSystem.ker_map` gives the power law for ideal sheaves,
and `IsAdicThickeningSystem.ker_map_zero_pow_succ_eq_bot` gives nilpotence at each level.
`IsAdicThickeningSystem.toAdicThickeningSystem` retains the consecutive transitions as a tower.
`IsAdicThickeningSystem.toAdicThickeningSystem_transition` and
`IsAdicThickeningSystem.toAdicThickeningSystem_levelMap` identify its maps with the diagram maps.

## References

* Grothendieck and Dieudonné, Éléments de géométrie algébrique I, Chapter I,
  Proposition 10.6.3 and Corollary 10.6.4, pp. 189–191.
* `TauCeti.AlgebraicGeometry.AdicThickeningSystem` for the consecutive power law.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

namespace TauCeti.FormalScheme

/-- An adic diagram of thickenings. The power law includes the identity transitions.
Finite generation is required only for the first infinitesimal neighbourhood. -/
@[mk_iff]
structure IsAdicThickeningSystem (X : ℕ ⥤ Scheme.{u}) : Prop where
  /-- All transitions are surjective closed immersions, hence homeomorphisms on points. -/
  isThickening : ∀ {m n : ℕ} (h : m ≤ n), IsThickening (X.map (homOfLE h))
  /-- On an affine open of level `n`, level `m` is defined by the indicated ideal power. -/
  ker_app : ∀ {m n : ℕ} (h : m ≤ n) (U : (X.obj n).affineOpens),
    RingHom.ker ((X.map (homOfLE h)).app U).hom =
      RingHom.ker ((X.map (homOfLE (Nat.zero_le n))).app U).hom ^ (m + 1)
  /-- The ideal cutting out level zero in level one is of finite type. -/
  fg_ker_app : ∀ U : (X.obj 1).affineOpens,
    (RingHom.ker ((X.map (homOfLE (Nat.zero_le 1))).app U).hom).FG

/-- The full subcategory of adic diagrams, with natural transformations as morphisms. -/
-- Use an abbreviation to inherit the category and full subcategory projections.
abbrev ThickeningSystem :=
  ObjectProperty.FullSubcategory (IsAdicThickeningSystem.{u})

namespace IsAdicThickeningSystem

variable {X : ℕ ⥤ Scheme.{u}}

/-- For an adic diagram, the ideal sheaf of level `m` in level `n` is the
`(m + 1)`-st power of the ideal sheaf of level zero. -/
theorem ker_map (hX : IsAdicThickeningSystem X) {m n : ℕ} (h : m ≤ n) :
    (X.map (homOfLE h)).ker = (X.map (homOfLE (Nat.zero_le n))).ker ^ (m + 1) := by
  have := hX.isThickening h
  have := hX.isThickening (Nat.zero_le n)
  apply Scheme.IdealSheafData.ext
  funext U
  rw [Scheme.IdealSheafData.ideal_pow, Pi.pow_apply, Scheme.Hom.ker_apply, Scheme.Hom.ker_apply]
  exact hX.ker_app h U

/-- The ideal of level zero in level `n` of an adic diagram has vanishing `(n + 1)`-st power. -/
theorem ker_map_zero_pow_succ_eq_bot (hX : IsAdicThickeningSystem X) (n : ℕ) :
    (X.map (homOfLE (Nat.zero_le n))).ker ^ (n + 1) = ⊥ := by
  rw [← hX.ker_map (le_refl n), Subsingleton.elim (homOfLE (le_refl n)) (𝟙 n), X.map_id,
    Scheme.Hom.ker_eq_bot_of_isIso]

private theorem eq_map_of_step (D : ℕ ⥤ Scheme.{u}) {m : ℕ}
    (f : ∀ k, m ≤ k → (D.obj m ⟶ D.obj k)) (h₀ : f m le_rfl = 𝟙 (D.obj m))
    (hs : ∀ k (h : m ≤ k), f (k + 1) (Nat.le_succ_of_le h) =
      f k h ≫ D.map (homOfLE (Nat.le_succ k))) {n : ℕ} (h : m ≤ n) :
    f n h = D.map (homOfLE h) := by
  induction n, h using Nat.le_induction with
  | base => exact h₀.trans (D.map_id m).symm
  | succ k h ih => rw [hs k h, ih, ← D.map_comp, homOfLE_comp]

private theorem levelMap_eq_map (D : ℕ ⥤ Scheme.{u}) (k : ℕ) :
    levelMap D.obj (fun i => D.map (homOfLE (Nat.le_succ i))) k =
      D.map (homOfLE (Nat.zero_le k)) :=
  eq_map_of_step D (fun k _ => levelMap D.obj (fun i => D.map (homOfLE (Nat.le_succ i))) k)
    (levelMap_zero _ _) (fun k _ => levelMap_succ _ _ k) (Nat.zero_le k)

/-- Restrict an adic diagram to consecutive transitions, forgetting finite generation. -/
-- The dependent transition projection needs the levels to reduce to the diagram objects.
@[expose, simps X ι]
def toAdicThickeningSystem (hX : IsAdicThickeningSystem X) : AdicThickeningSystem.{u} where
  X := X.obj
  ι n := X.map (homOfLE (Nat.le_succ n))
  isThickening n := hX.isThickening (Nat.le_succ n)
  adic n := by
    rw [levelMap_eq_map]
    exact hX.ker_map (Nat.le_succ n)

/-- In the tower of an adic diagram, the level map is the diagram map from level zero. -/
@[simp]
theorem toAdicThickeningSystem_levelMap (hX : IsAdicThickeningSystem X) (n : ℕ) :
    hX.toAdicThickeningSystem.levelMap n = X.map (homOfLE (Nat.zero_le n)) :=
  eq_map_of_step X (fun k _ => hX.toAdicThickeningSystem.levelMap k)
    hX.toAdicThickeningSystem.levelMap_zero
    (fun k _ => hX.toAdicThickeningSystem.levelMap_succ k) (Nat.zero_le n)

/-- In the tower of an adic diagram, every composite transition is the diagram map. -/
@[simp]
theorem toAdicThickeningSystem_transition (hX : IsAdicThickeningSystem X)
    {m n : ℕ} (h : m ≤ n) :
    hX.toAdicThickeningSystem.transition h = X.map (homOfLE h) :=
  eq_map_of_step X (fun _ h => hX.toAdicThickeningSystem.transition h)
    (hX.toAdicThickeningSystem.transition_refl m)
    (fun _ h => hX.toAdicThickeningSystem.transition_succ_of_le h) h

end IsAdicThickeningSystem

end TauCeti.FormalScheme
