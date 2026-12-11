/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Ring.Lemmas
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.LinearAlgebra.Tensor.RankLE

/-!
# Stable limits of tensors of bounded rank

The tensors of rank at most `r ≥ 2` need not form a closed set: a limit of sums of `r` products
may need more terms, and then the factors of the approximating sums are unbounded. Conversely,
a limit of tensors with `r`-term representations whose factor entries stay in a fixed compact set
has rank at most `r`, since a cluster point of the factors represents the limit.

## Main results

* `TauCeti.isRankLE_of_tendsto_of_mem_isCompact`: along any nontrivial filter, over a Hausdorff
  topological commutative semiring, a limit of tensors with `r`-term representations whose
  factor entries lie in a fixed compact set has rank at most `r`.
* `TauCeti.isRankLE_of_tendsto_of_bounded`: for sequences over a proper normed commutative ring,
  such as `ℝ` or `ℂ`, it suffices that the factor entries are bounded uniformly.

## References

* W. Hackbusch, *Tensor Spaces and Numerical Tensor Calculus*, Springer Series in Computational
  Mathematics 42, Springer, 2012: Definition 9.15, p. 256, and Proposition 9.16, p. 257.
-/

public section

open Filter Finset
open scoped Topology

namespace TauCeti

variable {ι : Type*} [Fintype ι] {n : ι → ℕ}

/-- **Stable limits.** Over a Hausdorff topological commutative semiring, let `T` tend to `T₀`
along a nontrivial filter `l`, where each `T k` is the sum of the `r` products of the columns of
factor matrices `A k p` whose entries lie in a fixed compact set `K`. Then `T₀` has rank at most
`r`. -/
theorem isRankLE_of_tendsto_of_mem_isCompact {F : Type*} [CommSemiring F] [TopologicalSpace F]
    [IsTopologicalSemiring F] [T2Space F] {α : Type*} {l : Filter α} [l.NeBot] {r : ℕ}
    {K : Set F} (hK : IsCompact K) (T : α → (∀ p, Fin (n p)) → F)
    (A : α → ∀ p, Matrix (Fin (n p)) (Fin r) F)
    (hA : ∀ k, T k = fun x ↦ ∑ i, ∏ p, A k p (x p) i) (hAK : ∀ k p a i, A k p a i ∈ K)
    {T₀ : (∀ p, Fin (n p)) → F} (hT : Tendsto T l (𝓝 T₀)) :
    IsRankLE r T₀ := by
  -- The factor arrays lie in the compact product `Kⁿ`; take a cluster point `B` of them.
  have hc : IsCompact (Set.univ.pi fun p ↦ (Set.univ.pi fun _ ↦ Set.univ.pi fun _ ↦ K :
      Set (Matrix (Fin (n p)) (Fin r) F))) :=
    isCompact_univ_pi fun p ↦ isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ hK
  obtain ⟨B, -, hB⟩ := @hc (map A l) map_neBot (le_principal_iff.2 (eventually_map.2
    (Eventually.of_forall fun k p _ a _ i _ ↦ hAK k p a i)))
  -- The representation map is continuous, so it sends `B` to a cluster point of `T`, i.e. `T₀`.
  have hcont : Continuous fun B : ∀ p, Matrix (Fin (n p)) (Fin r) F ↦
      fun x : ∀ p, Fin (n p) ↦ ∑ i, ∏ p, B p (x p) i :=
    continuous_pi fun x ↦ continuous_finsetSum _ fun i _ ↦ continuous_finsetProd _
      fun p _ ↦ (continuous_apply p).matrix_elem (x p) i
  have hlim : Tendsto (fun B : ∀ p, Matrix (Fin (n p)) (Fin r) F ↦
      fun x : ∀ p, Fin (n p) ↦ ∑ i, ∏ p, B p (x p) i) (map A l) (𝓝 T₀) := by
    rw [tendsto_map'_iff]
    exact hT.congr fun k ↦ hA k
  have hB₀ := (hB.map hcont.continuousAt hlim).neBot
  exact isRankLE_iff.2 ⟨B, (eq_of_nhds_neBot hB₀).symm⟩

/-- **Stable limits of sequences** (Hackbusch, Proposition 9.16). Over a proper normed
commutative ring such as `ℝ` or `ℂ`, a limit of a sequence of tensors with `r`-term
representations whose factor entries are bounded by a common constant `C` has rank at most `r`. -/
theorem isRankLE_of_tendsto_of_bounded {𝕜 : Type*} [NormedCommRing 𝕜] [ProperSpace 𝕜] {r : ℕ}
    {C : ℝ} (T : ℕ → (∀ p, Fin (n p)) → 𝕜) (A : ℕ → ∀ p, Matrix (Fin (n p)) (Fin r) 𝕜)
    (hA : ∀ k, T k = fun x ↦ ∑ i, ∏ p, A k p (x p) i) (hC : ∀ k p a i, ‖A k p a i‖ ≤ C)
    {T₀ : (∀ p, Fin (n p)) → 𝕜} (hT : Tendsto T atTop (𝓝 T₀)) :
    IsRankLE r T₀ :=
  isRankLE_of_tendsto_of_mem_isCompact (isCompact_closedBall 0 C) T A hA
    (fun k p a i ↦ mem_closedBall_zero_iff.2 (hC k p a i)) hT

end TauCeti
