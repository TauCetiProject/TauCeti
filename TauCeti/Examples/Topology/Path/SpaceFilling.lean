/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Claude
-/
module

import Mathlib.Analysis.Complex.Tietze
import TauCeti.Topology.Arc.Interior
import TauCeti.Topology.Path.LoopCancellation
import TauCeti.Topology.Path.SpaceFilling

/-!
# Regression examples: space-filling paths and the arcs inside them

A path between distinct points of a Hausdorff space contains an arc between them
(`Path.exists_injective_path_range_subset`). These examples look at a path that fills a square:

* a path joins two opposite corners of the square and passes through every point of it. There is an
  arc between the same corners inside its range, and every such arc is a proper subset of it;
* the Hilbert cube and the closed balls of the plane are also filled by paths, including loops;
* in dimension one an injective path can fill the space, so the hypothesis on the dimension in
  `Path.not_surjective_of_injective` is needed.
-/

open Function Metric Set unitInterval

-- A path from corner to corner fills the square. It contains an arc between the same corners, and
-- every arc between them is a proper subset of the range of the path.
example : ∃ γ : Path ((0, 0) : I × I) (1, 1), range γ = univ ∧
    (∃ γ' : Path ((0, 0) : I × I) (1, 1), Injective γ' ∧ range γ' ⊆ range γ) ∧
    ∀ γ' : Path ((0, 0) : I × I) (1, 1), Injective γ' → range γ' ⊂ range γ := by
  obtain ⟨γ, hγ⟩ := TauCeti.exists_surjective_path ((0, 0) : I × I) (1, 1)
  refine ⟨γ, hγ.range_eq, γ.exists_injective_path_range_subset (by simp), fun γ' hγ' ↦ ?_⟩
  rw [hγ.range_eq, ssubset_univ_iff, Ne, range_eq_univ]
  refine Path.not_surjective_of_injective (E := ℝ × ℝ) (f := Prod.map (↑) (↑))
    (by simp [one_add_one_eq_two]) (by fun_prop)
    (Subtype.val_injective.prodMap Subtype.val_injective) ?_ hγ'
  rw [range_prodMap, Subtype.range_coe, interior_prod_eq, interior_Icc]
  exact (nonempty_Ioo.2 zero_lt_one).prod (nonempty_Ioo.2 zero_lt_one)

-- A loop fills the Hilbert cube.
example (x : ℕ → I) : ∃ γ : Path x x, Surjective γ := TauCeti.exists_surjective_path x x

-- A path between any two points of a closed disc fills the disc.
example (x y : closedBall (0 : ℂ) 1) : ∃ γ : Path x y, Surjective γ :=
  TauCeti.exists_surjective_path x y

-- In dimension one, the identity of the interval is an injective path that fills the space.
example : ∃ γ : Path (0 : I) 1, Injective γ ∧ Surjective γ :=
  ⟨⟨.id I, rfl, rfl⟩, injective_id, surjective_id⟩
