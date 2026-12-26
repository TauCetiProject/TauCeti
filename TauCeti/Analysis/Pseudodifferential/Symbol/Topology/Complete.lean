/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.LocallyConvex.Barrelled
public import TauCeti.Analysis.Pseudodifferential.Symbol.Topology
import TauCeti.Analysis.Calculus.ContDiff.FTaylorSeries
import TauCeti.Analysis.LocallyConvex.WithSeminorms
import TauCeti.Topology.Algebra.Group.Baire

/-!
# The symbol classes are Fréchet spaces

The symbols of order `m` on `ℝⁿ × ℝⁿ` with values in `V →L[ℂ] W`, for `W` complete, form a complete
space for the seminorms `p_{K,α,β}` of `TauCeti.Symbol.seminorm`
(`TauCeti.Symbol.instCompleteSpace`). They are Hausdorff, locally convex and first countable
(`TauCeti.Symbol.instT1Space`, `TauCeti.Symbol.instLocallyConvexSpace`,
`TauCeti.Symbol.instFirstCountableTopology`), so they form a Fréchet space, to which the closed
graph theorem applies. In particular they are barrelled (`TauCeti.Symbol.instBarrelledSpace`), so
lower semicontinuous seminorms on them are continuous and the Banach–Steinhaus theorem applies.

The derivatives of every order of a Cauchy sequence of symbols are uniformly Cauchy on compact
subsets of `ℝⁿ × ℝⁿ`, because the weights `⟨ξ⟩^(m - |β|)` are bounded there. So the sequence has a
smooth limit, with convergence of all derivatives, and the symbol estimates of the differences pass
to the limit.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1: the symbol
  space `S^m` is a Fréchet space with the best constants of the symbol estimates as seminorms.
-/

public section

open Filter Topology
open scoped ContDiff
open TopologicalSpace (Compacts)

namespace TauCeti.Symbol

variable {n : ℕ} {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W]
  [NormedSpace ℂ W] {m : ℝ}

/-- The Fréchet derivatives of a Cauchy sequence of symbols are uniformly Cauchy on compact sets. -/
private theorem uniformCauchySeqOn_iteratedFDeriv {u : ℕ → Symbol n V W m} (hu : CauchySeq u)
    (k : ℕ) {K : Set (CoordinateSpace n × CoordinateSpace n)} (hK : IsCompact K) :
    UniformCauchySeqOn (fun j ↦ iteratedFDeriv ℝ k (u j).coefficient) atTop K := by
  classical
  let L : Compacts (CoordinateSpace n) := ⟨Prod.fst '' K, hK.image continuous_fst⟩
  let α (w : Fin k → Fin n ⊕ Fin n) := (List.ofFn w).filterMap Sum.getLeft?
  let β (w : Fin k → Fin n ⊕ Fin n) := (List.ofFn w).filterMap Sum.getRight?
  -- The weights of the finitely many mixed derivatives of order `k` have a common bound on `K`.
  have hcont : Continuous fun p : CoordinateSpace n × CoordinateSpace n ↦
      ∑ w, (1 + ‖p.2‖ ^ 2) ^ ((m - (β w).length) / 2) :=
    continuous_finsetSum _ fun w _ ↦ (continuous_const.add (continuous_snd.norm.pow 2)).rpow_const
      fun p ↦ Or.inl (add_pos_of_pos_of_nonneg one_pos (sq_nonneg ‖p.2‖)).ne'
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hcont.continuousOn
  have hC' (p) (hp : p ∈ K) (w) : (1 + ‖p.2‖ ^ 2) ^ ((m - (β w).length) / 2) ≤ |C| :=
    (Finset.single_le_sum (f := fun w ↦ (1 + ‖p.2‖ ^ 2) ^ ((m - (β w).length) / 2))
      (fun _ _ ↦ by positivity) (Finset.mem_univ w)).trans
      ((le_abs_self _).trans ((hC p hp).trans (le_abs_self C)))
  -- The seminorms of the differences of these mixed derivatives are eventually small.
  let q (a : Symbol n V W m) : ℝ := ∑ w, Symbol.seminorm L (α w) (β w) a * |C|
  have hq : Tendsto (fun i : ℕ × ℕ ↦ q (u i.1 - u i.2)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun i : ℕ × ℕ ↦ u i.1 - u i.2) atTop (𝓝 0) := by
      have h := cauchySeq_iff_tendsto.1 hu
      rw [uniformity_eq_comap_nhds_zero_swapped] at h
      exact tendsto_comap_iff.1 h
    have hqc : Continuous q := continuous_finsetSum _ fun w _ ↦ by
      simpa using (withSeminorms.continuous_seminorm (L, α w, β w)).mul_const |C|
    simpa [q, Function.comp_def] using (hqc.tendsto 0).comp h0
  refine Metric.uniformCauchySeqOn_iff.2 fun ε hε ↦ ?_
  obtain ⟨⟨N₁, N₂⟩, hN⟩ := eventually_atTop.1 (hq.eventually (gt_mem_nhds hε))
  refine ⟨max N₁ N₂, fun i hi j hj p hp ↦ lt_of_le_of_lt ?_
    (hN (i, j) ⟨le_of_max_le_left hi, le_of_max_le_right hj⟩)⟩
  have hsm (a : Symbol n V W m) (N : ℕ) : ContDiff ℝ N a.coefficient :=
    a.contDiff_coefficient.of_le (by exact_mod_cast le_top)
  rw [dist_eq_norm, ← iteratedFDeriv_sub_apply (hsm _ _).contDiffAt (hsm _ _).contDiffAt,
    ← coefficient_sub]
  refine (norm_iteratedFDeriv_le_sum_mixedDeriv (hsm _ _) p).trans
    (Finset.sum_le_sum fun w _ ↦ ?_)
  exact (le_seminorm L (α w) (β w) (u i - u j) ⟨p, hp, rfl⟩ p.2).trans
    (mul_le_mul_of_nonneg_left (hC' p hp w) (apply_nonneg _ _))

/-- The mixed derivatives of a Cauchy sequence of symbols converge pointwise to those of a smooth
map. -/
private theorem exists_contDiff_tendsto_mixedDeriv [CompleteSpace W] {u : ℕ → Symbol n V W m}
    (hu : CauchySeq u) :
    ∃ g : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W, ContDiff ℝ ∞ g ∧
      ∀ (α β : List (Fin n)) (x ξ : CoordinateSpace n),
        Tendsto (fun j ↦ mixedDeriv α β (u j).coefficient x ξ) atTop
          (𝓝 (mixedDeriv α β g x ξ)) := by
  have hsm (a : Symbol n V W m) (k : ℕ) : ContDiff ℝ k a.coefficient :=
    a.contDiff_coefficient.of_le (by exact_mod_cast le_top)
  -- For every finite `k` there is a `Cᵏ` limit; they all agree with the pointwise limit.
  choose g hg hlim using fun k : ℕ ↦
    isOpen_univ.exists_contDiffOn_tendstoLocallyUniformlyOn_iteratedFDeriv (k := k) (l := atTop)
      (fun j ↦ (hsm (u j) k).contDiffOn) fun i _ K hK _ ↦ uniformCauchySeqOn_iteratedFDeriv hu i hK
  have hpt (k i : ℕ) (hi : i ≤ k) (p) :
      Tendsto (fun j ↦ iteratedFDeriv ℝ i (u j).coefficient p) atTop
        (𝓝 (iteratedFDeriv ℝ i (g k) p)) := (hlim k i hi).tendsto_at (Set.mem_univ p)
  have heq (k : ℕ) : g k = g 0 := funext fun p ↦ by
    have h := tendsto_nhds_unique (hpt k 0 k.zero_le p) (hpt 0 0 le_rfl p)
    simpa using congr($h 0)
  have hg0 (k : ℕ) : ContDiff ℝ k (g 0) := heq k ▸ contDiffOn_univ.1 (hg k)
  refine ⟨g 0, contDiff_infty.2 hg0, fun α β x ξ ↦ ?_⟩
  rw [mixedDeriv_eq_iteratedFDeriv α β (by exact_mod_cast hg0 (α.length + β.length))]
  simp_rw [fun j ↦ mixedDeriv_eq_iteratedFDeriv α β
    (by exact_mod_cast hsm (u j) (α.length + β.length)) x ξ]
  have h := hpt (mixedDirections α β).length _ le_rfl (x, ξ)
  rw [heq] at h
  exact ((ContinuousMultilinearMap.apply ℝ _ _ _).continuous.tendsto _).comp h

/-- **The symbol classes are complete.** For a complete `W`, the symbols of order `m` with values
in `V →L[ℂ] W` form a complete space for the seminorms `p_{K,α,β}`, hence a Fréchet space. -/
instance instCompleteSpace [CompleteSpace W] : CompleteSpace (Symbol n V W m) := by
  refine withSeminorms_closedBall.completeSpace_iff.2 fun u hu ↦ ?_
  have hu' : CauchySeq u := withSeminorms_closedBall.cauchySeq_iff.2 hu
  obtain ⟨g, hg, hlim⟩ := exists_contDiff_tendsto_mixedDeriv hu'
  -- The estimates of the differences `u i - u j` pass to the limit `i → ∞`.
  have key (K : Compacts (CoordinateSpace n)) (α β : List (Fin n)) {ε : ℝ} (hε : 0 < ε) :
      ∃ N, ∀ j ≥ N, ∀ x ∈ K, ∀ ξ, ‖mixedDeriv α β (g - (u j).coefficient) x ξ‖ ≤
        ε * (1 + ‖ξ‖ ^ 2) ^ ((m - β.length) / 2) := by
    obtain ⟨N, hN⟩ := withSeminorms.cauchySeq_iff.1 hu' (K, α, β) ε hε
    refine ⟨N, fun j hj x hx ξ ↦ ?_⟩
    rw [mixedDeriv_sub hg (u j).contDiff_coefficient]
    refine le_of_tendsto ((hlim α β x ξ).sub_const _).norm (eventually_atTop.2 ⟨N, fun i hi ↦ ?_⟩)
    rw [← mixedDeriv_sub (u i).contDiff_coefficient (u j).contDiff_coefficient, ← coefficient_sub]
    exact (le_seminorm K α β (u i - u j) hx ξ).trans
      (mul_le_mul_of_nonneg_right (by simpa using (hN i hi j hj).le) (by positivity))
  let a : Symbol n V W m := ⟨g, hg, fun K hK α β ↦ by
    obtain ⟨N, hN⟩ := key ⟨K, hK⟩ α β one_pos
    refine ⟨1 + Symbol.seminorm ⟨K, hK⟩ α β (u N), by positivity, fun x hx ξ ↦ ?_⟩
    rw [add_mul, ← sub_add_cancel g (u N).coefficient,
      mixedDeriv_add (a := g - (u N).coefficient) (hg.sub (u N).contDiff_coefficient)
        (u N).contDiff_coefficient]
    exact (norm_add_le _ _).trans
      (add_le_add (hN N le_rfl x hx ξ) (le_seminorm ⟨K, hK⟩ α β (u N) hx ξ))⟩
  refine ⟨a, (withSeminorms.tendsto_nhds _ _).2 fun ⟨K, α, β⟩ ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := key K α β (half_pos hε)
  filter_upwards [eventually_ge_atTop N] with j hj
  rw [map_sub_rev, seminormFamily_apply]
  refine (seminorm_le_bound K α β (a - u j) (half_pos hε).le fun x hx ξ ↦ ?_).trans_lt
    (half_lt_self hε)
  rw [coefficient_sub]
  exact hN j hj x hx ξ

/-- For a complete `W`, the symbols of order `m` with values in `V →L[ℂ] W` form a barrelled space,
being a Fréchet space. -/
instance instBarrelledSpace [CompleteSpace W] : BarrelledSpace ℂ (Symbol n V W m) :=
  have : BaireSpace (Symbol n V W m) := baireSpace_of_complete_isUniformAddGroup
  BaireSpace.instBarrelledSpace

end TauCeti.Symbol
