/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.PermutationOrbit
public import TauCeti.Analysis.InnerProductSpace.EigenvalueInequalities.Wielandt
public import TauCeti.Analysis.InnerProductSpace.KyFan

/-!
# Lidskii's theorem

Let `T` and `S` be symmetric operators on an inner product space of finite dimension `n`, with
eigenvalues listed in decreasing order. Lidskii's inequality states that for indices
`i₀ < ⋯ < i_{k-1}`,
`∑ⱼ λ_{iⱼ}(T + S) ≤ ∑ⱼ λ_{iⱼ}(T) + (λ₀(S) + ⋯ + λ_{k-1}(S))`.
For `iⱼ = j` it is the subadditivity of the Ky Fan sums of eigenvalues
(`LinearMap.IsSymmetric.prefixSum_eigenvalues_add_le`).

Together with the equality of traces, Lidskii's inequality says that the vector
`λ(T + S) - λ(T)` is majorized by `λ(S)`. By Rado's theorem
(`TauCeti.mem_convexHull_range_comp_perm_iff`), this is Lidskii's theorem: `λ(T + S) - λ(T)` lies
in the convex hull of the permutations of `λ(S)`.

The inequality follows from Wielandt's minimax principle
(`LinearMap.IsSymmetric.wielandt_minimax`). Take a flag at which Wielandt's principle for `T + S`
attains its value, and on it an orthonormal family at which `∑ⱼ re ⟪T xⱼ, xⱼ⟫` is at most
`∑ⱼ λ_{iⱼ}(T)`. The `S` part of `∑ⱼ re ⟪(T + S) xⱼ, xⱼ⟫` is then bounded by Ky Fan's trace
inequality (`LinearMap.IsSymmetric.sum_re_inner_apply_self_le_sum_eigenvalues`).

## Main statements

* `LinearMap.IsSymmetric.sum_eigenvalues_add_le`: Lidskii's inequality for strictly increasing
  indices.
* `LinearMap.IsSymmetric.sum_eigenvalues_add_sub_le_prefixSum`: the same for a set `J` of
  indices, `∑_{j ∈ J} (λⱼ(T + S) - λⱼ(T)) ≤ λ₀(S) + ⋯ + λ_{|J|-1}(S)`.
* `LinearMap.IsSymmetric.eigenvalues_add_sub_mem_convexHull`: Lidskii's theorem.
* `LinearMap.IsSymmetric.eigenvalues_sub_mem_convexHull`: Lidskii's theorem in the form
  `λ(T) - λ(S) ≺ λ(T - S)`, which compares the eigenvalues of two operators with those of their
  difference.

## References

* R. Bhatia, *Matrix Analysis*, Springer GTM 169 (1997), Thm III.4.1, p. 69, with the proof
  through Wielandt's minimax principle given there, Cor III.4.2 and Ex III.4.3, p. 69.
* A. W. Marshall, I. Olkin and B. C. Arnold, *Inequalities: Theory of Majorization and Its
  Applications*, 2nd ed., Springer (2011), 9.G.1.a, p. 329.
-/

public section

open Finset
open Module (finrank)
open scoped InnerProductSpace

namespace LinearMap.IsSymmetric

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] {T S : E →ₗ[𝕜] E} {n : ℕ}

/-- **Lidskii's inequality.** For symmetric `T`, `S` and indices `i 0 < ⋯ < i (k-1)`,
`∑ⱼ λ_{i j}(T + S) ≤ ∑ⱼ λ_{i j}(T) + (λ₀(S) + ⋯ + λ_{k-1}(S))`, eigenvalues in decreasing
order. -/
theorem sum_eigenvalues_add_le (hT : T.IsSymmetric) (hS : S.IsSymmetric) (hn : finrank 𝕜 E = n)
    {k : ℕ} {i : Fin k → Fin n} (hi : StrictMono i) :
    ∑ j, (hT.add hS).eigenvalues hn (i j) ≤
      ∑ j, hT.eigenvalues hn (i j) + TauCeti.prefixSum k (hS.eigenvalues hn) := by
  -- A flag on which every orthonormal family bounds the eigenvalue sum of `T + S` from below,
  -- and on it a family at which the diagonal sum of `T` is at most the eigenvalue sum of `T`.
  obtain ⟨⟨M, hM, hMd, hlow⟩, -⟩ := (hT.add hS).wielandt_minimax hn hi
  obtain ⟨x, hx, hxM, hxT⟩ := (hT.wielandt_minimax hn hi).2 M hM hMd
  have hxS := hS.sum_re_inner_apply_self_le_sum_eigenvalues hn hx
  rw [Fintype.card_fin, ← TauCeti.prefixSum_def] at hxS
  calc ∑ j, (hT.add hS).eigenvalues hn (i j)
      ≤ ∑ j, RCLike.re ⟪(T + S) (x j), x j⟫_𝕜 := hlow x hx hxM
    _ = ∑ j, RCLike.re ⟪T (x j), x j⟫_𝕜 + ∑ j, RCLike.re ⟪S (x j), x j⟫_𝕜 := by
      simp only [LinearMap.add_apply, inner_add_left, map_add, sum_add_distrib]
    _ ≤ _ := add_le_add hxT hxS

/-- **Lidskii's inequality** for a set of indices. For symmetric `T`, `S` and a set `J` of
indices, `∑_{j ∈ J} (λⱼ(T + S) - λⱼ(T))` is at most the sum `λ₀(S) + ⋯ + λ_{|J|-1}(S)` of the
`|J|` largest eigenvalues of `S`. -/
theorem sum_eigenvalues_add_sub_le_prefixSum (hT : T.IsSymmetric) (hS : S.IsSymmetric)
    (hn : finrank 𝕜 E = n) (J : Finset (Fin n)) :
    ∑ j ∈ J, ((hT.add hS).eigenvalues hn j - hT.eigenvalues hn j) ≤
      TauCeti.prefixSum #J (hS.eigenvalues hn) := by
  have h := hT.sum_eigenvalues_add_le hS hn (J.orderEmbOfFin rfl).strictMono
  rw [← sub_le_iff_le_add', ← sum_sub_distrib] at h
  rw [← J.map_orderEmbOfFin_univ rfl, sum_map, card_map, card_univ, Fintype.card_fin]
  simpa only [RelEmbedding.coe_toEmbedding] using h

/-- **Lidskii's theorem.** For symmetric `T` and `S`, the vector `λ(T + S) - λ(T)` of differences
of eigenvalues in decreasing order lies in the convex hull of the permutations of `λ(S)`, that
is, it is majorized by `λ(S)`. -/
theorem eigenvalues_add_sub_mem_convexHull (hT : T.IsSymmetric) (hS : S.IsSymmetric)
    (hn : finrank 𝕜 E = n) :
    (fun j ↦ (hT.add hS).eigenvalues hn j - hT.eigenvalues hn j) ∈
      convexHull ℝ (Set.range fun σ : Equiv.Perm (Fin n) ↦ hS.eigenvalues hn ∘ σ) := by
  set x := fun j ↦ (hT.add hS).eigenvalues hn j - hT.eigenvalues hn j
  refine (TauCeti.mem_convexHull_range_comp_perm_iff (hS.eigenvalues_antitone hn)).2
    ⟨fun k ↦ ?_, ?_⟩
  · -- A prefix sum of a rearrangement of `x` is a sum of `x` over a set of `min n k` indices.
    have h := hT.sum_eigenvalues_add_sub_le_prefixSum hS hn
      ((univ.filter fun i : Fin n ↦ (i : ℕ) < k).map (Tuple.sortDesc x).toEmbedding)
    rwa [sum_map, card_map, Fin.card_filter_val_lt, min_comm, TauCeti.prefixSum_min,
      ← TauCeti.prefixSum_def] at h
  · -- Both sides are the real part of the trace of `S`.
    simp only [x, sum_sub_distrib, ← re_trace_eq_sum_eigenvalues hn, map_add,
      add_sub_cancel_left]

/-- **Lidskii's theorem** for a difference. For symmetric `T` and `S`, the vector `λ(T) - λ(S)` of
differences of eigenvalues in decreasing order lies in the convex hull of the permutations of
`λ(T - S)`. -/
theorem eigenvalues_sub_mem_convexHull (hT : T.IsSymmetric) (hS : S.IsSymmetric)
    (hn : finrank 𝕜 E = n) :
    (fun j ↦ hT.eigenvalues hn j - hS.eigenvalues hn j) ∈
      convexHull ℝ (Set.range fun σ : Equiv.Perm (Fin n) ↦ (hT.sub hS).eigenvalues hn ∘ σ) := by
  have h := hS.eigenvalues_add_sub_mem_convexHull (hT.sub hS) hn
  rwa [eigenvalues_congr (add_sub_cancel S T) (hS.add (hT.sub hS)) hT hn] at h

/-- **Ky Fan's majorization in convex-hull form.** The decreasing eigenvalues of `T - S` lie in
the convex hull of the permutations of `λ↓(T) - λ↑(S)`, where `λ↑(S)ᵢ = λ↓(S)_{n-1-i}`. -/
theorem eigenvalues_sub_mem_convexHull_sub_rev (hT : T.IsSymmetric) (hS : S.IsSymmetric)
    (hn : finrank 𝕜 E = n) :
    (hT.sub hS).eigenvalues hn ∈ convexHull ℝ (Set.range fun σ : Equiv.Perm (Fin n) ↦
      (fun i ↦ hT.eigenvalues hn i - hS.eigenvalues hn i.rev) ∘ σ) := by
  -- Write `T - S = T + (-S)`; the decreasing eigenvalues of `-S` are `-λ↑(S)`.
  have hw : (fun i ↦ hT.eigenvalues hn i - hS.eigenvalues hn i.rev) =
      hT.eigenvalues hn + hS.neg.eigenvalues hn := by
    ext i
    rw [Pi.add_apply, hS.eigenvalues_neg hn, sub_eq_add_neg]
  have hx : (hT.sub hS).eigenvalues hn = (hT.add hS.neg).eigenvalues hn :=
    eigenvalues_congr (sub_eq_add_neg T S) _ _ hn
  rw [hw, hx, TauCeti.mem_convexHull_range_comp_perm_iff_of_antitone
    (w := hT.eigenvalues hn + hS.neg.eigenvalues hn)
    ((hT.eigenvalues_antitone hn).add (hS.neg.eigenvalues_antitone hn))
    ((hT.add hS.neg).eigenvalues_antitone hn)]
  refine ⟨fun k ↦ ?_, by rw [sum_eigenvalues_add hT hS.neg hn, ← sum_add_distrib]; rfl⟩
  simpa only [TauCeti.prefixSum_add] using hT.prefixSum_eigenvalues_add_le hS.neg hn k

end LinearMap.IsSymmetric
