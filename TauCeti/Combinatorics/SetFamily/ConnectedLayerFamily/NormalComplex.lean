/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Diam
public import TauCeti.Combinatorics.SetFamily.ConnectedLayerFamily.KalaiKleitman
public import TauCeti.Combinatorics.SetFamily.ConnectedLayerFamily.Larman
public import TauCeti.Combinatorics.SimpleGraph.FacetGraph
import TauCeti.Combinatorics.SimpleGraph.Metric

/-!
# Diameters of normal complexes

Let `C` be a pure complex of rank `d` on `n` points: a family of `d`-element subsets of an
`n`-element set `V`. Layering the members of `C` by their distance in the facet graph from a fixed
member `X` gives the distance layers `C.facetDistLayer X i`. When `C` is normal, the layers at
distance at most `dist X Y`, for another member `Y`, form a connected layer family of rank `d` and
length `dist X Y` on `V`: the distance from `X` changes by at most one along an edge, so a walk
through the members containing a set `S`, which normality provides, meets every intermediate
layer. The Larman–Barnette and Kalai–Kleitman bounds for connected layer families therefore bound
the diameter of the facet graph.

## Main definitions

* `Finset.facetDistLayer C X i`: the members of `C` at distance `i` from `X` in the facet graph.

## Main statements

* `Finset.IsNormalComplex.isConnectedLayerFamily_facetDistLayer`: for a normal pure complex of
  rank `d` on `V`, the distance layers from `X` up to `dist X Y` form a connected layer family of
  rank `d` and length `dist X Y` on `V`.
* `Finset.IsNormalComplex.two_mul_facetGraph_ediam_le`: the facet graph of a normal pure complex
  of rank `d` on `n` points has `2 * ediam ≤ (n - 1) * 2 ^ d`; in particular it is connected or
  empty.
* `Finset.IsNormalComplex.facetGraph_diam_add_one_le_rpow`: if moreover `d ≥ 1` and the complex is
  nonempty, `diam + 1 ≤ n ^ (log₂ d + 1)`.

## References

* F. Santos, *Recent progress on the combinatorial diameter of polytopes and simplicial
  complexes*, TOP 21 (2013), 426-460; arXiv:1307.5900v1. Definition 3.1 for normal complexes,
  Proposition 3.7 for the layering by distance, and Theorems 3.12 and 3.14 for the bounds.
* F. Eisenbrand, N. Hähnle, A. Razborov and T. Rothvoß, *Diameter of polyhedra: limits of
  abstraction*, Math. Oper. Res. 35 (2010), 786-794 (doi:10.1287/moor.1100.0470).
-/

public section

namespace Finset

variable {α : Type*} [DecidableEq α]

/-- The members of `C` at distance `i` from the member `X` in the facet graph. -/
noncomputable def facetDistLayer (C : Finset (Finset α)) (X : C) (i : ℕ) : Finset (Finset α) :=
  ({Z : C | C.facetGraph.dist X Z = i} : Finset C).map (Function.Embedding.subtype _)

/-- A set lies in the `i`-th distance layer from `X` exactly when it is a member of `C` at
distance `i` from `X`. -/
@[simp]
theorem mem_facetDistLayer {C : Finset (Finset α)} {X : C} {i : ℕ} {A : Finset α} :
    A ∈ C.facetDistLayer X i ↔ ∃ h : A ∈ C, C.facetGraph.dist X ⟨A, h⟩ = i := by
  simp [facetDistLayer]

namespace IsNormalComplex

variable {C : Finset (Finset α)} {V : Finset α} {d : ℕ}

/-- **Layering a normal complex by distance.** If `C` is a normal complex whose members are
`d`-element subsets of `V`, then for any two members `X` and `Y`, the members of `C` at distance
`0, 1, …, dist X Y` from `X` form a connected layer family of rank `d` and length `dist X Y`
on `V`. -/
theorem isConnectedLayerFamily_facetDistLayer (hC : C.IsNormalComplex)
    (hcard : ∀ X ∈ C, #X = d) (hV : ∀ X ∈ C, X ⊆ V) (X Y : C) :
    V.IsConnectedLayerFamily d (C.facetGraph.dist X Y) (C.facetDistLayer X) := by
  refine ⟨fun i hi ↦ ?_, fun i _ A hA ↦ ?_, fun A i _ j _ hAi hAj ↦ ?_, ?_⟩
  · obtain ⟨p⟩ := hC.preconnected X Y
    obtain ⟨Z, -, hZ⟩ := p.exists_mem_support_dist_eq (x := X)
      (by rw [SimpleGraph.dist_self]; exact Nat.zero_le i) hi
    exact ⟨Z, mem_facetDistLayer.2 ⟨Z.property, hZ⟩⟩
  · obtain ⟨h, -⟩ := mem_facetDistLayer.1 hA
    exact mem_powersetCard.2 ⟨hV A h, hcard A h⟩
  · obtain ⟨_, rfl⟩ := mem_facetDistLayer.1 hAi
    obtain ⟨_, rfl⟩ := mem_facetDistLayer.1 hAj
    rfl
  · rintro S i j k hij hjk - ⟨A, hA, hSA⟩ ⟨B, hB, hSB⟩
    obtain ⟨hAC, rfl⟩ := mem_facetDistLayer.1 hA
    obtain ⟨hBC, rfl⟩ := mem_facetDistLayer.1 hB
    obtain ⟨p, hp⟩ := hC.exists_walk (X := ⟨A, hAC⟩) (Y := ⟨B, hBC⟩) hSA hSB
    obtain ⟨Z, hZ, hZj⟩ := p.exists_mem_support_dist_eq hij hjk
    exact ⟨Z, mem_facetDistLayer.2 ⟨Z.property, hZj⟩, hp Z hZ⟩

/-- **The Larman–Barnette bound for normal complexes.** If `C` is a normal complex whose members
are `d`-element subsets of `V`, any two members are at distance `δ` with
`2 * δ ≤ (|V| - 1) * 2 ^ d` in the facet graph. -/
theorem two_mul_facetGraph_dist_le (hC : C.IsNormalComplex) (hcard : ∀ X ∈ C, #X = d)
    (hV : ∀ X ∈ C, X ⊆ V) (X Y : C) :
    2 * C.facetGraph.dist X Y ≤ (#V - 1) * 2 ^ d :=
  (hC.isConnectedLayerFamily_facetDistLayer hcard hV X Y).two_mul_length_le

/-- **The Kalai–Kleitman bound for normal complexes.** If `C` is a normal complex whose members
are `d`-element subsets of `V` with `d ≥ 1`, any two members are at distance `δ` with
`δ + 1 ≤ |V| ^ (log₂ d + 1)` in the facet graph. -/
theorem facetGraph_dist_add_one_le_rpow (hC : C.IsNormalComplex) (hcard : ∀ X ∈ C, #X = d)
    (hV : ∀ X ∈ C, X ⊆ V) (hd : 1 ≤ d) (X Y : C) :
    (C.facetGraph.dist X Y : ℝ) + 1 ≤ (#V : ℝ) ^ (Real.logb 2 d + 1) :=
  (hC.isConnectedLayerFamily_facetDistLayer hcard hV X Y).length_add_one_le_rpow hd

/-- **The Larman–Barnette bound for the diameter of a normal complex.** If `C` is a normal complex
whose members are `d`-element subsets of `V`, the extended diameter of its facet graph satisfies
`2 * ediam ≤ (|V| - 1) * 2 ^ d`. In particular it is finite, so the facet graph is connected
or empty. -/
theorem two_mul_facetGraph_ediam_le (hC : C.IsNormalComplex) (hcard : ∀ X ∈ C, #X = d)
    (hV : ∀ X ∈ C, X ⊆ V) :
    2 * C.facetGraph.ediam ≤ ((#V - 1) * 2 ^ d : ℕ) := by
  rcases isEmpty_or_nonempty C with hC₀ | hC₀
  · simp [SimpleGraph.ediam_eq_zero_of_subsingleton]
  obtain ⟨X, Y, hXY⟩ := C.facetGraph.exists_edist_eq_ediam_of_finite
  rw [← hXY, ← (hC.preconnected X Y).coe_dist_eq_edist]
  exact_mod_cast hC.two_mul_facetGraph_dist_le hcard hV X Y

/-- **The Kalai–Kleitman bound for the diameter of a normal complex.** If `C` is a nonempty normal
complex whose members are `d`-element subsets of `V` with `d ≥ 1`, the diameter of its facet graph
satisfies `diam + 1 ≤ |V| ^ (log₂ d + 1)`. The facet graph is connected
(`Finset.IsNormalComplex.connected`), so `diam` is its extended diameter `ediam`. -/
theorem facetGraph_diam_add_one_le_rpow (hC : C.IsNormalComplex) (hcard : ∀ X ∈ C, #X = d)
    (hV : ∀ X ∈ C, X ⊆ V) (hd : 1 ≤ d) (hne : C.Nonempty) :
    (C.facetGraph.diam : ℝ) + 1 ≤ (#V : ℝ) ^ (Real.logb 2 d + 1) := by
  have : Nonempty C := hne.to_subtype
  obtain ⟨X, Y, hXY⟩ := C.facetGraph.exists_dist_eq_diam
  rw [← hXY]
  exact hC.facetGraph_dist_add_one_le_rpow hcard hV hd X Y

end IsNormalComplex

end Finset
