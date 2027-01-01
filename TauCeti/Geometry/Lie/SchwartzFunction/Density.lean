/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.SchwartzFunction.TestFunction
import TauCeti.Geometry.Lie.TestFunction.Convolution.Cutoff

/-!
# Test functions are dense in the Schwartz functions

Let `G` be a finite-dimensional real Lie group with a height `H` that tends to infinity at infinity,
which means that the sets `{g | H g ≤ t}` are compact. Then every Schwartz function `f` relative to
`H` is the limit of a sequence of test functions
(`TauCeti.LieSchwartzFunction.exists_tendsto_ofTestFunction`), so the test functions are dense
(`TauCeti.LieSchwartzFunction.denseRange_ofTestFunction`).

The sequence is `f χₙ`, for cutoffs `χₙ` that are `1` where `H ≤ n + 1` and have bounds for their
invariant derivatives that do not depend on `n`
(`TauCeti.LieTestFunction.exists_forall_isCompact_eqOn_one`). By the product rule
`H ^ (r + 1) |L_w R_v (f χₙ - f)|` is then bounded independently of `n`
(`TauCeti.LieSchwartzFunction.exists_forall_pow_mul_invariantDeriv_mul_le`). Since `f χₙ - f`
vanishes where `H < n + 1`, the Schwartz seminorms of `f χₙ - f` are `O(1 / n)`.

The condition on the height is needed: for a bounded height on a noncompact group, nonzero constants
are Schwartz functions, and they are not limits of functions with compact support.

## Main results

* `TauCeti.LieSchwartzFunction.exists_tendsto_ofTestFunction`: a Schwartz function is the limit of a
  sequence of test functions.
* `TauCeti.LieSchwartzFunction.denseRange_ofTestFunction`: test functions are dense.

## References

* R. Beuzart-Plessis, P.-H. Chaudouard, M. Zydor, *The global Gan-Gross-Prasad conjecture for
  unitary groups: the endoscopic case*, §2.5.2, p. 17.
-/

public section

open Filter Function Set Topology
open scoped ContDiff Manifold

namespace TauCeti.LieSchwartzFunction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ E M}
  {G : Type*} [TopologicalSpace G] [ChartedSpace M G] [Group G] [LieGroup I ∞ G]
  {H : GroupHeight G}

/-- **A Schwartz function is the limit of a sequence of test functions**, if the height tends to
infinity at infinity. -/
theorem exists_tendsto_ofTestFunction (hH : Tendsto H (cocompact G) atTop)
    (f : LieSchwartzFunction I H) :
    ∃ a : ℕ → LieTestFunction I G, Tendsto (fun n ↦ ofTestFunction I H (a n)) atTop (𝓝 f) := by
  have := FiniteDimensional.completeSpace ℝ E
  obtain ⟨C, hC⟩ := LieTestFunction.exists_forall_isCompact_eqOn_one I G
  choose K hK hKH using fun n : ℕ ↦ mem_cocompact.1 (hH.eventually_gt_atTop (n + 1 : ℝ))
  choose χ hχ hχC using fun n ↦ hC (K n) (hK n)
  let a (n : ℕ) : LieTestFunction I G :=
    ⟨⇑f * χ n, f.contMDiff.mul (χ n).contMDiff, (χ n).hasCompactSupport.mul_left⟩
  have ha (n : ℕ) : ⇑(ofTestFunction I H (a n) - f) = ⇑f * χ n - ⇑f := by
    ext g
    simp [a]
  refine ⟨a, ((withSeminorms I H).tendsto_nhds _ f).2 fun ⟨r, w, v⟩ ε hε ↦ ?_⟩
  obtain ⟨B, hB⟩ := exists_forall_pow_mul_invariantDeriv_mul_le (r + 1) w v C f
  -- The seminorm of `f χₙ - f` is at most `(B + ‖f‖) / (n + 1)`.
  have hle (n : ℕ) : seminorm r w v (ofTestFunction I H (a n) - f) ≤
      (B + seminorm (r + 1) w v f) / (n + 1) := by
    have hB₀ : 0 ≤ B := (mul_nonneg (pow_nonneg (H.nonneg 1) _) (norm_nonneg _)).trans
      (hB (χ n) (χ n).contMDiff (hχC n) 1)
    refine (seminorm_le_iff _ _ _ _).2 fun g ↦ ?_
    rw [ha]
    obtain hg | hg := lt_or_ge (H g) (n + 1)
    · have h0 : (⇑f * χ n - ⇑f : G → ℂ) =ᶠ[𝓝 g] 0 := by
        filter_upwards [(isOpen_lt H.continuous continuous_const).mem_nhds hg] with x hx
        have hxK : x ∈ K n := by_contra fun h ↦ lt_asymm hx (hKH n h)
        simp [hχ n hxK]
      rw [image_eq_zero_of_notMem_tsupport fun h ↦ notMem_tsupport_iff_eventuallyEq.2 h0
        (tsupport_invariantDeriv_subset w v _ h), norm_zero, mul_zero]
      have := apply_nonneg (seminorm (r + 1) w v) f
      positivity
    · rw [invariantDeriv_sub (f.contMDiff.mul (χ n).contMDiff) w v f.contMDiff, Pi.sub_apply,
        le_div_iff₀ (by positivity)]
      calc
        _ ≤ H g ^ r * ‖invariantDeriv w v (⇑f * ⇑(χ n)) g - invariantDeriv w v f g‖ * H g := by
          have := H.nonneg g
          gcongr
        _ = H g ^ (r + 1) * ‖invariantDeriv w v (⇑f * ⇑(χ n)) g - invariantDeriv w v f g‖ := by ring
        _ ≤ H g ^ (r + 1) * (‖invariantDeriv w v (⇑f * ⇑(χ n)) g‖ + ‖invariantDeriv w v f g‖) := by
          have := H.nonneg g
          gcongr
          exact norm_sub_le _ _
        _ ≤ B + seminorm (r + 1) w v f := by
          rw [mul_add]
          exact add_le_add (hB _ (χ n).contMDiff (hχC n) g) (le_seminorm _ w v f g)
  have hlim : Tendsto (fun n : ℕ ↦ (B + seminorm (r + 1) w v f) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  filter_upwards [hlim.eventually_lt_const hε] with n hn
  rw [seminormFamily_apply]
  exact (hle n).trans_lt hn

/-- **Test functions are dense in the Schwartz functions**, if the height tends to infinity at
infinity. -/
theorem denseRange_ofTestFunction (hH : Tendsto H (cocompact G) atTop) :
    DenseRange (ofTestFunction I H) := fun f ↦
  let ⟨_, ha⟩ := exists_tendsto_ofTestFunction hH f
  mem_closure_of_tendsto ha (.of_forall fun _ ↦ mem_range_self _)

end TauCeti.LieSchwartzFunction
