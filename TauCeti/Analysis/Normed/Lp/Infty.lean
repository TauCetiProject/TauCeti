/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.lpSpace

/-!
# Bounded real functions and Blackwell's sufficient conditions

The Banach space `TauCeti.BoundedFn ι` of bounded real functions on `ι` with the sup norm is
Mathlib's `lp (fun _ : ι ↦ ℝ) ∞`. Adding `c • 1` to such a function raises each of its values by
the constant `c` (`lp.infty_coeFn_add_smul_one`). The absolute value of each value is at most the
sup norm (`lp.infty_abs_apply_le_norm`), so the values are bounded above
(`lp.infty_bddAbove_range`). A separable subset of `TauCeti.BoundedFn T` is normed by countably
many coordinates (`TauCeti.BoundedFn.exists_countable_norm_sub_le_of_isSeparable`): on it the
supremum norm of a difference is the supremum of `|z t - w t|` over a fixed countable set of
coordinates.

This file proves Blackwell's sufficient conditions (`lp.lipschitzWith_of_mono_of_le_add_const`):
an operator on `lp (fun _ : ι ↦ ℝ) ∞` that is monotone and raises by at most `γ c` when its
argument is raised by a constant `c ≥ 0` is `γ`-Lipschitz. The Bellman operators of a discounted
Markov decision process are contractions for this reason. A function at most its image under
a monotone operator lies below every limit of the operator's iterates from it
(`lp.infty_le_of_le_map_of_tendsto_iterate`).

## References

* D. Blackwell, *Discounted dynamic programming*, Ann. Math. Statist. **36** (1965), 226–235,
  Theorem 5.
-/

public section

open scoped ENNReal NNReal

namespace TauCeti

/-- The Banach space of bounded real functions on `ι` with the sup norm: Mathlib's `lp` space of
real families with exponent `∞`. -/
abbrev BoundedFn (ι : Type*) : Type _ := lp (fun _ : ι ↦ ℝ) ∞

end TauCeti

namespace lp

variable {ι : Type*}

/-- Adding `c • 1` to a bounded real function raises each of its values by the constant `c`. -/
theorem infty_coeFn_add_smul_one (v : lp (fun _ : ι ↦ ℝ) ∞) (c : ℝ) :
    ⇑(v + c • 1) = fun i ↦ v i + c := by
  ext i
  simp only [lp.coeFn_add, lp.coeFn_smul, lp.infty_coeFn_one, Pi.add_apply, Pi.smul_apply,
    Pi.one_apply, smul_eq_mul, mul_one]

/-- The absolute value of each value of a bounded real function is at most its sup norm. -/
theorem infty_abs_apply_le_norm (v : lp (fun _ : ι ↦ ℝ) ∞) (i : ι) : |v i| ≤ ‖v‖ :=
  (Real.norm_eq_abs _).symm.trans_le (lp.norm_apply_le_norm ENNReal.top_ne_zero v i)

/-- The values of a bounded real function are bounded above. -/
theorem infty_bddAbove_range (v : lp (fun _ : ι ↦ ℝ) ∞) : BddAbove (Set.range (v : ι → ℝ)) :=
  ⟨‖v‖, by
    rintro _ ⟨i, rfl⟩
    exact (le_abs_self _).trans (infty_abs_apply_le_norm v i)⟩

/-- The distance between two values of bounded real functions at a common point is at most the
sup norm of their difference. -/
theorem infty_abs_apply_sub_le_norm (v w : lp (fun _ : ι ↦ ℝ) ∞) (i : ι) :
    |v i - w i| ≤ ‖v - w‖ := by
  simpa using infty_abs_apply_le_norm (v - w) i

/-- The values of a bounded real function along a map `f` are bounded above. -/
theorem infty_bddAbove_range_comp {κ : Type*} (v : lp (fun _ : ι ↦ ℝ) ∞) (f : κ → ι) :
    BddAbove (Set.range fun k ↦ v (f k)) :=
  (infty_bddAbove_range v).mono (Set.range_comp_subset_range f v)

/-- **Blackwell's sufficient conditions.** An operator on the bounded real functions that is
monotone and raises by at most `γ * c` when its argument is raised by the constant `c ≥ 0` is
`γ`-Lipschitz for the sup norm. -/
theorem lipschitzWith_of_mono_of_le_add_const {γ : ℝ≥0}
    {T : lp (fun _ : ι ↦ ℝ) ∞ → lp (fun _ : ι ↦ ℝ) ∞}
    (mono : ∀ ⦃v w : lp (fun _ : ι ↦ ℝ) ∞⦄, (∀ i, v i ≤ w i) → ∀ i, T v i ≤ T w i)
    (le_add_const :
      ∀ (v : lp (fun _ : ι ↦ ℝ) ∞) (c : ℝ), 0 ≤ c → ∀ i, T (v + c • 1) i ≤ T v i + γ * c) :
    LipschitzWith γ T := by
  have key (v w : lp (fun _ : ι ↦ ℝ) ∞) (i : ι) : T v i - T w i ≤ γ * ‖v - w‖ := by
    have hle (j : ι) : v j ≤ (w + ‖v - w‖ • 1 : lp (fun _ : ι ↦ ℝ) ∞) j := by
      have h := lp.norm_apply_le_norm ENNReal.top_ne_zero (v - w) j
      simp only [lp.coeFn_sub, Pi.sub_apply, Real.norm_eq_abs] at h
      rw [infty_coeFn_add_smul_one]
      linarith [le_abs_self (v j - w j)]
    linarith [mono hle i, le_add_const w ‖v - w‖ (norm_nonneg _) i]
  refine LipschitzWith.of_dist_le_mul fun v w ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  refine lp.norm_le_of_forall_le (by positivity) fun i ↦ ?_
  rw [lp.coeFn_sub, Pi.sub_apply, Real.norm_eq_abs, abs_sub_le_iff]
  exact ⟨key v w i, norm_sub_rev v w ▸ key w v i⟩

open Filter Topology in
/-- A bounded real function `v` that is at most its image `T v` under a monotone operator `T` on
the bounded real functions is at most every limit of the iterates of `T` from `v`. -/
theorem infty_le_of_le_map_of_tendsto_iterate
    {T : lp (fun _ : ι ↦ ℝ) ∞ → lp (fun _ : ι ↦ ℝ) ∞}
    (mono : ∀ ⦃v w : lp (fun _ : ι ↦ ℝ) ∞⦄, (∀ i, v i ≤ w i) → ∀ i, T v i ≤ T w i)
    {v w : lp (fun _ : ι ↦ ℝ) ∞} (hv : ∀ i, v i ≤ T v i)
    (hw : Tendsto (fun k ↦ T^[k] v) atTop (𝓝 w)) (i : ι) : v i ≤ w i := by
  -- By definition, `≤` of the lifted preorder is the pointwise `≤` of the coercions.
  let : Preorder (lp (fun _ : ι ↦ ℝ) ∞) := Preorder.lift fun u : lp (fun _ : ι ↦ ℝ) ∞ ↦ ⇑u
  have hm : Monotone T := fun _ _ h ↦ mono h
  exact ge_of_tendsto' (((lipschitzWith_one_eval ∞ i).continuous.tendsto _).comp hw)
    fun k ↦ hm.monotone_iterate_of_le_map hv (Nat.zero_le k) i

end lp

namespace TauCeti.BoundedFn

open Set TopologicalSpace

variable {T : Type*}

/-- **A separable subset of `ℓ^∞(T)` is normed by countably many coordinates.** For a separable
`S ⊆ ℓ^∞(T)` there is a countable `T₀ ⊆ T` such that, for `z, w ∈ S`, a bound on `|z t - w t|`
over `t ∈ T₀` bounds `‖z - w‖`. -/
theorem exists_countable_norm_sub_le_of_isSeparable {S : Set (BoundedFn T)} (hS : IsSeparable S) :
    ∃ T₀ : Set T, T₀.Countable ∧ ∀ z ∈ S, ∀ w ∈ S, ∀ c : ℝ, 0 ≤ c →
      (∀ t ∈ T₀, |z t - w t| ≤ c) → ‖z - w‖ ≤ c := by
  classical
  obtain ⟨D, -, hDc, hSD⟩ := hS.exists_countable_dense_subset
  -- For each pair `d, d'` of a countable set whose closure contains `S` and each `n`, a
  -- coordinate `t` at which `|d t - d' t|` is within `(n + 1)⁻¹` of `‖d - d'‖`, if one exists.
  let P : BoundedFn T × BoundedFn T → ℕ → T → Prop := fun p n t ↦
    ‖p.1 - p.2‖ - ((n : ℝ) + 1)⁻¹ < |p.1 t - p.2 t|
  let F : BoundedFn T × BoundedFn T → ℕ → Set T := fun p n ↦
    if h : ∃ t, P p n t then {h.choose} else ∅
  refine ⟨⋃ p ∈ D ×ˢ D, ⋃ n, F p n, (hDc.prod hDc).biUnion fun p _ ↦
    countable_iUnion fun n ↦ ?_, fun z hz w hw c hc hzw ↦ ?_⟩
  · simp only [F]
    split_ifs
    exacts [countable_singleton _, countable_empty]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hδ : 0 < ε / 5 := by positivity
  obtain ⟨d, hdD, hzd⟩ := Metric.mem_closure_iff.1 (hSD hz) _ hδ
  obtain ⟨d', hdD', hwd⟩ := Metric.mem_closure_iff.1 (hSD hw) _ hδ
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  rw [dist_eq_norm] at hzd hwd
  rw [one_div] at hn
  have hdd : ‖z - w‖ ≤ ‖d - d'‖ + ‖z - d‖ + ‖w - d'‖ := by
    calc ‖z - w‖ = ‖(d - d') + (z - d) - (w - d')‖ := by congr 1; abel
      _ ≤ _ := norm_sub_le_of_le (norm_add_le _ _) le_rfl
  by_cases hP : ∃ t, P (d, d') n t
  · -- The chosen coordinate `s ∈ T₀` nearly attains `‖d - d'‖`.
    set s := hP.choose
    have hs : s ∈ ⋃ p ∈ D ×ˢ D, ⋃ n, F p n :=
      mem_biUnion (x := (d, d')) ⟨hdD, hdD'⟩ <| mem_iUnion.2 ⟨n, by simp [F, hP, s]⟩
    have h₁ : ‖d - d'‖ - ((n : ℝ) + 1)⁻¹ < |d s - d' s| := hP.choose_spec
    have h₂ : |d s - d' s| ≤ |z s - w s| + |z s - d s| + |w s - d' s| :=
      calc |d s - d' s|
          = |(z s - w s) - (z s - d s) + (w s - d' s)| := by congr 1; ring
        _ ≤ _ := (abs_add_le _ _).trans (by gcongr; exact abs_sub _ _)
    linarith [hzw s hs, lp.infty_abs_apply_sub_le_norm z d s,
      lp.infty_abs_apply_sub_le_norm w d' s]
  · -- No coordinate nearly attains `‖d - d'‖`, so `‖d - d'‖ < (n + 1)⁻¹`.
    have hsmall : ‖d - d'‖ < ((n : ℝ) + 1)⁻¹ := by
      by_contra hge
      have hle := lp.norm_le_of_forall_le (sub_nonneg.2 (not_lt.1 hge))
        fun t ↦ (by simpa [P, lp.coeFn_sub, Real.norm_eq_abs] using fun h ↦ hP ⟨t, h⟩ :
          ‖(d - d') t‖ ≤ ‖d - d'‖ - ((n : ℝ) + 1)⁻¹)
      have : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
      linarith
    linarith

end TauCeti.BoundedFn
