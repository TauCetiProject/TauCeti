/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.GaltonWatson.ClusterTree

/-!
# Examples: percolation clusters of Bienaymé–Galton–Watson trees

By `MeasureTheory.Measure.map_keptTree_prod_setBernoulli`, the open cluster of the root of a
Bienaymé–Galton–Watson (BGW) tree is a BGW tree with the thinned offspring law. We check this on two
degenerate cases, and the renumbering of the cluster on a small tree.

* On the `b`-ary tree, the cluster is a BGW tree with offspring law `Bin(b, p)`.
* For `p = 1` every edge is open, the cluster is the whole tree, and both sides of the theorem are
  the BGW law of `ν`.
* On a tree with nine vertices, an open vertex whose parent is not open does not belong to the
  cluster, and the remaining children are renumbered.
-/

public section

open MeasureTheory Measure ProbabilityTheory TauCeti TauCeti.LocallyFiniteTree unitInterval

namespace TauCeti.Examples.GaltonWatsonClusterTree

/-- The cluster of the root of the `b`-ary tree is a BGW tree with offspring law `Bin(b, p)`. -/
example (b : ℕ) (p : I) :
    setBer({x : List ℕ | x ≠ []}, p).map (prune fun _ ↦ b).keptTree = bgwLaw Bin(b, p) := by
  have h := map_keptTree_prod_setBernoulli (dirac b) p (u := {x | x ≠ []}) subset_rfl
  rwa [Probability.thinLaw_dirac, bgwLaw_dirac, dirac_prod,
    map_map measurable_keptTree measurable_prodMk_left] at h

/-- For `p = 1` the cluster is almost surely the whole tree. -/
example (ν : Measure ℕ) [IsProbabilityMeasure ν] :
    ∀ᵐ x ∂(bgwLaw ν).prod setBer({x : List ℕ | x ≠ []}, 1), x.1.keptTree x.2 = x.1 := by
  rw [setBernoulli_one, prod_dirac,
    ae_map_iff (by fun_prop) (measurableSet_eq_fun measurable_keptTree measurable_fst)]
  exact .of_forall fun T ↦ T.keptTree_eq_self _ fun x _ hx ↦ hx

/-- For `p = 1` the theorem gives back the BGW law of `ν`. -/
example (ν : Measure ℕ) [IsProbabilityMeasure ν] :
    ((bgwLaw ν).prod setBer({x : List ℕ | x ≠ []}, 1)).map (fun x ↦ x.1.keptTree x.2) =
      bgwLaw ν := by
  rw [map_keptTree_prod_setBernoulli ν 1 subset_rfl, Probability.thinLaw_one]

/-! ### Renumbering the cluster of a small tree -/

/-- The degrees of the tree whose root has the children `[1], [2], [3]`, where `[1]` and `[3]` have
two children each and `[3, 2]` has one. -/
def degree : List ℕ → ℕ
  | [] => 3
  | [1] => 2
  | [3] => 2
  | [3, 2] => 1
  | _ => 0

/-- The open words. The words `[1, 1]` and `[1, 2]` are open, but `[1]` is not. -/
def openWords : List (List ℕ) := [[2], [3], [3, 2], [3, 2, 1], [1, 1], [1, 2]]

/-- The cluster `[], [2], [3], [3, 2], [3, 2, 1]` has, after renumbering, the vertices
`[], [1], [2], [2, 1], [2, 1, 1]`, with the degrees `2, 0, 1, 1, 0`; the vertex `[2, 1]` stands for
`[3, 2]`. -/
example : (prune degree).keptTree {x | x ∈ openWords} = prune fun
    | [] => 2
    | [2] => 1
    | [2, 1] => 1
    | _ => 0 := by
  have h0 : (prune degree).keptChildren {x | x ∈ openWords} [] = [2, 3] := by
    simp [keptChildren_def, degree, openWords, List.range']
  have h2 : (prune degree).keptChildren {x | x ∈ openWords} [2] = [] := by
    simp [keptChildren_def, degree]
  have h3 : (prune degree).keptChildren {x | x ∈ openWords} [3] = [2] := by
    simp [keptChildren_def, degree, openWords, List.range']
  have h32 : (prune degree).keptChildren {x | x ∈ openWords} [3, 2] = [1] := by
    simp [keptChildren_def, degree, openWords]
  have h321 : (prune degree).keptChildren {x | x ∈ openWords} [3, 2, 1] = [] := by
    simp [keptChildren_def, degree]
  -- the original addresses of the renumbered vertices
  have a1 : (prune degree).keptAddress {x | x ∈ openWords} [1] = [2] := by
    simpa [h0] using (prune degree).keptAddress_append_singleton {x | x ∈ openWords} [] 1
  have a2 : (prune degree).keptAddress {x | x ∈ openWords} [2] = [3] := by
    simpa [h0] using (prune degree).keptAddress_append_singleton {x | x ∈ openWords} [] 2
  have a21 : (prune degree).keptAddress {x | x ∈ openWords} [2, 1] = [3, 2] := by
    simpa [a2, h3] using (prune degree).keptAddress_append_singleton {x | x ∈ openWords} [2] 1
  have a211 : (prune degree).keptAddress {x | x ∈ openWords} [2, 1, 1] = [3, 2, 1] := by
    simpa [a21, h32] using
      (prune degree).keptAddress_append_singleton {x | x ∈ openWords} [2, 1] 1
  rw [keptTree_def, eq_comm, prune_eq_prune_iff]
  intro u hu
  match u with
  | [] => simp [h0]
  | [j] =>
    obtain ⟨h, h', -⟩ := (isAddress_cons _ _ _).1 hu
    interval_cases j <;> simp [a1, a2, h2, h3]
  | j :: k :: u =>
    simp only [isAddress_cons] at hu
    obtain ⟨h, h', hk, hk', hu⟩ := hu
    interval_cases j
    · simp at hk'; omega
    · obtain rfl : k = 1 := by simp at hk'; omega
      match u with
      | [] => simp [a21, h32]
      | [l] =>
        obtain rfl : l = 1 := by simp at hu; omega
        simp [a211, h321]
      | l :: m :: u => simp at hu; omega

end TauCeti.Examples.GaltonWatsonClusterTree
