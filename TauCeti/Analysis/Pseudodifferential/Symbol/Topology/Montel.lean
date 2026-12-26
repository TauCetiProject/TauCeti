/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Symbol.Topology
import TauCeti.Analysis.Calculus.ContDiff.Compactness
import TauCeti.Analysis.LocallyConvex.Bounded

/-!
# Bounded sets of symbols are relatively compact in larger orders

Let `V` and `W` be finite-dimensional. By the Arzelà–Ascoli theorem, a sequence of symbols of order
`m` on `ℝⁿ × ℝⁿ` that is bounded for the seminorms `p_{K,α,β}` of `TauCeti.Symbol.seminorm` has a
subsequence converging, with all derivatives, uniformly on compact sets. The limit satisfies the
same estimates, so it is a symbol of order `m`, and the subsequence converges to it in the topology
of the symbols of every order `m' > m`
(`TauCeti.Symbol.exists_strictMono_tendsto_inclusion`): at large frequencies the difference is small
because of the gap between the orders. Hence the inclusion `S^m → S^{m'}` maps bounded sets to
relatively compact sets (`TauCeti.Symbol.isCompact_closure_image_inclusion`).

For `m' = m` this fails, since the seminorms of order `m` do not decay at large frequencies. For
classical symbols there is no loss of order: see
`TauCeti.Analysis.Pseudodifferential.Symbol.Classical.Montel`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1 (the symbol
  spaces `S^m` and convergence in them).
-/

public section

open Bornology Filter Set Topology
open scoped ContDiff
open TopologicalSpace (Compacts)

namespace TauCeti.Symbol

variable {n : ℕ} {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] {m m' : ℝ}

/-- The derivatives of a family of symbols obeying common symbol estimates are bounded on compact
sets. -/
private theorem exists_norm_iteratedFDeriv_le {u : ℕ → Symbol n V W m}
    {C : Compacts (CoordinateSpace n) → List (Fin n) → List (Fin n) → ℝ}
    (hu : ∀ j K α β, Symbol.seminorm K α β (u j) ≤ C K α β)
    {K : Set (CoordinateSpace n × CoordinateSpace n)} (hK : IsCompact K) (k : ℕ) :
    ∃ B : ℝ, ∀ j, ∀ p ∈ K, ‖iteratedFDeriv ℝ k (u j).coefficient p‖ ≤ B := by
  let L : Compacts (CoordinateSpace n) := ⟨Prod.fst '' K, hK.image continuous_fst⟩
  let α (w : Fin k → Fin n ⊕ Fin n) := (List.ofFn w).filterMap Sum.getLeft?
  let β (w : Fin k → Fin n ⊕ Fin n) := (List.ofFn w).filterMap Sum.getRight?
  have hcont : Continuous fun p : CoordinateSpace n × CoordinateSpace n ↦
      ∑ w, C L (α w) (β w) * (1 + ‖p.2‖ ^ 2) ^ ((m - (β w).length) / 2) :=
    continuous_finsetSum _ fun w _ ↦ continuous_const.mul
      ((continuous_const.add (continuous_snd.norm.pow 2)).rpow_const
        fun p ↦ Or.inl (add_pos_of_pos_of_nonneg one_pos (sq_nonneg ‖p.2‖)).ne')
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨B, fun j p hp ↦ (norm_iteratedFDeriv_le_sum_mixedDeriv
    ((u j).contDiff_coefficient.of_le (by exact_mod_cast le_top)) p).trans
      ((Finset.sum_le_sum fun w _ ↦ ?_).trans ((le_abs_self _).trans (hB p hp)))⟩
  exact (le_seminorm L (α w) (β w) (u j) ⟨p, hp, rfl⟩ p.2).trans
    (mul_le_mul_of_nonneg_right (hu j _ _ _) (by positivity))

/-- The seminorms are bounded on a von Neumann bounded set of symbols. -/
private theorem exists_seminorm_le {s : Set (Symbol n V W m)} (hs : IsVonNBounded ℂ s) :
    ∃ C : Compacts (CoordinateSpace n) → List (Fin n) → List (Fin n) → ℝ,
      ∀ a ∈ s, ∀ K α β, Symbol.seminorm K α β a ≤ C K α β := by
  choose C hC using fun i : Compacts (CoordinateSpace n) × List (Fin n) × List (Fin n) ↦
    hs.bddAbove_image_seminorm (withSeminorms.continuous_seminorm i)
  exact ⟨fun K α β ↦ C (K, α, β), fun a ha K α β ↦ hC (K, α, β)
    ⟨a, ha, by rw [seminormFamily_apply]⟩⟩

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

/-- A sequence of symbols of order `m` obeying common symbol estimates has a subsequence converging
in every order `m' > m` to a symbol of order `m` with the same estimates. -/
private theorem exists_strictMono_tendsto_inclusion_of_seminorm_le {u : ℕ → Symbol n V W m}
    {C : Compacts (CoordinateSpace n) → List (Fin n) → List (Fin n) → ℝ}
    (hu : ∀ j K α β, Symbol.seminorm K α β (u j) ≤ C K α β) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ b : Symbol n V W m,
      (∀ K α β, Symbol.seminorm K α β b ≤ C K α β) ∧ ∀ (m' : ℝ) (h : m < m'),
        Tendsto (fun j ↦ inclusion h.le (u (σ j))) atTop (𝓝 (inclusion h.le b)) := by
  have : FiniteDimensional ℝ (V →L[ℂ] W) := .trans ℝ ℂ _
  obtain ⟨σ, hσ, g, hg, hlim⟩ := isOpen_univ.exists_strictMono_tendstoUniformlyOn_iteratedFDeriv
    (f := fun j ↦ (u j).coefficient) (fun j ↦ (u j).contDiff_coefficient.contDiffOn)
    fun K hK _ k ↦ (exists_norm_iteratedFDeriv_le hu hK k).imp fun B hB ↦ .of_forall hB
  rw [contDiffOn_univ] at hg
  -- The mixed derivatives converge uniformly on compact sets.
  have hmixed (α β : List (Fin n)) {K : Set (CoordinateSpace n × CoordinateSpace n)}
      (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ j in atTop, ∀ p ∈ K,
        ‖mixedDeriv α β (u (σ j)).coefficient p.1 p.2 - mixedDeriv α β g p.1 p.2‖ ≤ ε := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.1
      (hlim (α.length + β.length) K hK (subset_univ K)) ε hε] with j hj p hp
    have hs := (u (σ j)).contDiff_coefficient
    rw [← mixedDeriv_sub hs hg]
    refine (norm_mixedDeriv_le α β ((hs.sub hg).of_le (by exact_mod_cast le_top)) p.1 p.2).trans ?_
    have h := iteratedFDeriv_sub_apply (x := p)
      (hs.of_le (m := (α.length + β.length : ℕ)) (by exact_mod_cast le_top)).contDiffAt
      (hg.of_le (by exact_mod_cast le_top)).contDiffAt
    have hp' := (hj p hp).le
    rw [dist_comm, dist_eq_norm, ← h] at hp'
    exact hp'
  -- The symbol estimates pass to the limit.
  have hbound (K : Compacts (CoordinateSpace n)) (α β : List (Fin n)) (x) (hx : x ∈ K) (ξ) :
      ‖mixedDeriv α β g x ξ‖ ≤ C K α β * (1 + ‖ξ‖ ^ 2) ^ ((m - β.length) / 2) := by
    have ht : Tendsto (fun j ↦ mixedDeriv α β (u (σ j)).coefficient x ξ) atTop
        (𝓝 (mixedDeriv α β g x ξ)) := by
      refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
      filter_upwards [hmixed α β (isCompact_singleton (x := (x, ξ))) (half_pos hε)] with j hj
      rw [dist_eq_norm]
      exact (hj _ rfl).trans_lt (half_lt_self hε)
    exact le_of_tendsto ht.norm (.of_forall fun j ↦ (le_seminorm K α β _ hx ξ).trans
      (mul_le_mul_of_nonneg_right (hu _ _ _ _) (by positivity)))
  have hC (K α β) : 0 ≤ C K α β := (apply_nonneg _ _).trans (hu 0 K α β)
  let b : Symbol n V W m := ⟨g, hg, fun K hK α β ↦ ⟨C ⟨K, hK⟩ α β, hC _ _ _, hbound ⟨K, hK⟩ α β⟩⟩
  refine ⟨σ, hσ, b, fun K α β ↦ seminorm_le_bound K α β b (hC _ _ _) (hbound K α β),
    fun m' h ↦ tendsto_inclusion_of_eventually_bound h (fun K α β ↦ ⟨C K α β, .of_forall
      fun j x hx ξ ↦ (le_seminorm K α β _ hx ξ).trans
        (mul_le_mul_of_nonneg_right (hu _ _ _ _) (by positivity))⟩) fun K α β ρ ε hε ↦ ?_⟩
  -- On bounded frequencies the weight of order `m'` is bounded below.
  have hw : Continuous fun ξ : CoordinateSpace n ↦ (1 + ‖ξ‖ ^ 2) ^ ((m' - β.length) / 2) :=
    (continuous_const.add (continuous_norm.pow 2)).rpow_const
      fun ξ ↦ Or.inl (add_pos_of_pos_of_nonneg one_pos (sq_nonneg ‖ξ‖)).ne'
  obtain ⟨c, hc, hcw⟩ := (isCompact_closedBall (0 : CoordinateSpace n) ρ).exists_forall_le'
    hw.continuousOn (a := 0) fun ξ _ ↦ by positivity
  filter_upwards [hmixed α β (K.isCompact.prod (isCompact_closedBall 0 ρ)) (mul_pos hε hc)]
    with j hj x hx ξ hξ
  have hξ' : ξ ∈ Metric.closedBall (0 : CoordinateSpace n) ρ := mem_closedBall_zero_iff.2 hξ
  exact (hj (x, ξ) ⟨hx, hξ'⟩).trans (mul_le_mul_of_nonneg_left (hcw ξ hξ') hε.le)

/-- **Compactness of symbols in larger orders.** Every bounded sequence of symbols of order `m`,
with finite-dimensional coefficients, has a subsequence converging to a symbol `b` of order `m` in
the topology of the symbols of every order `m' > m`. -/
theorem exists_strictMono_tendsto_inclusion {u : ℕ → Symbol n V W m}
    (hu : IsVonNBounded ℂ (range u)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ b : Symbol n V W m, ∀ (m' : ℝ) (h : m < m'),
      Tendsto (fun j ↦ inclusion h.le (u (σ j))) atTop (𝓝 (inclusion h.le b)) := by
  obtain ⟨C, hC⟩ := exists_seminorm_le hu
  obtain ⟨σ, hσ, b, -, hb⟩ :=
    exists_strictMono_tendsto_inclusion_of_seminorm_le fun j ↦ hC _ (mem_range_self j)
  exact ⟨σ, hσ, b, hb⟩

/-- **Bounded sets of symbols are relatively compact in larger orders.** For `m < m'` and
finite-dimensional coefficients, the inclusion of the symbols of order `m` into those of order `m'`
maps von Neumann bounded sets to sets with compact closure. -/
theorem isCompact_closure_image_inclusion (h : m < m') {s : Set (Symbol n V W m)}
    (hs : IsVonNBounded ℂ s) : IsCompact (closure (inclusion h.le '' s)) := by
  obtain ⟨C, hC⟩ := exists_seminorm_le hs
  have : (uniformity (Symbol n V W m')).IsCountablyGenerated :=
    IsUniformAddGroup.uniformity_countably_generated
  -- The symbols with the same estimates as `s` have a sequentially compact image.
  refine IsCompact.closure_of_subset (K := inclusion h.le '' {a | ∀ K α β,
    Symbol.seminorm K α β a ≤ C K α β}) (IsSeqCompact.isCompact fun v hv ↦ ?_)
    (image_mono hC)
  choose u hu huv using hv
  obtain ⟨σ, hσ, b, hbC, hb⟩ := exists_strictMono_tendsto_inclusion_of_seminorm_le hu
  exact ⟨_, mem_image_of_mem _ hbC, σ, hσ, (hb m' h).congr fun j ↦ huv (σ j)⟩

end TauCeti.Symbol
