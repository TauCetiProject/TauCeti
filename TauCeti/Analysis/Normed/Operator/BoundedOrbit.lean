/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.Data.Finset.DenselyOrdered
import Mathlib.LinearAlgebra.Projection
import TauCeti.Analysis.Normed.Operator.SpectralPower
import TauCeti.LinearAlgebra.Charpoly.SpectralSplit

/-!
# Bounded two-sided orbits of hyperbolic linear maps

Let `f` be an invertible endomorphism of a finite-dimensional real normed space, with inverse `g`,
none of whose complex characteristic roots has modulus `1`. If both the forward orbit `fᵏ v` and
the backward orbit `gᵏ v` of a vector `v` are bounded, then `v = 0`
(`LinearMap.eq_zero_of_forall_norm_pow_apply_le_of_hyperbolic`).

Split the space into the `f`-invariant subspaces `U` and `W` on which the characteristic roots have
modulus `≤ 1` (hence `< 1`) and `> 1` (`LinearMap.exists_isCompl_restrict_aroots_norm_le_one`).
The projections onto them commute with `f`, so the component of `v` in `W` has a bounded forward
orbit, while some power of `f` at least doubles every norm on `W`; that component vanishes. The
component of `v` in `U` is `fᵏ` of the `U`-component of `gᵏ v`, which is bounded, while the powers
of `f` decay geometrically on `U`; that component vanishes too.

## Main results

* `LinearMap.eq_zero_of_forall_norm_pow_apply_le_of_two_mul_le`: a map that at least doubles every
  norm has no nonzero bounded forward orbits.
* `LinearMap.eq_zero_of_forall_norm_pow_apply_le_of_one_lt_aroots`: an expanding map has no
  nonzero bounded forward orbits.
* `LinearMap.eq_zero_of_forall_exists_norm_le_pow_apply_eq_of_aroots_lt_one`: a contracting map
  has no nonzero bounded backward orbits.
* `LinearMap.eq_zero_of_forall_norm_pow_apply_le_of_hyperbolic`: a hyperbolic invertible map has
  no nonzero bounded two-sided orbits.
-/

public section

open Module Polynomial

namespace LinearMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- **Bounded orbits of a doubling linear map are trivial.** If `B` at least doubles every norm
and the orbit `Bᵏ v` stays bounded, then `v = 0`. -/
theorem eq_zero_of_forall_norm_pow_apply_le_of_two_mul_le (B : End ℝ E)
    (hB : ∀ x, 2 * ‖x‖ ≤ ‖B x‖) {v : E} {M : ℝ} (hv : ∀ k : ℕ, ‖(B ^ k) v‖ ≤ M) : v = 0 := by
  have hgrow (k : ℕ) : 2 ^ k * ‖v‖ ≤ ‖(B ^ k) v‖ := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ' B, mul_apply_eq_comp, pow_succ' (2 : ℝ), mul_assoc]
      exact (mul_le_mul_of_nonneg_left ih zero_le_two).trans (hB _)
  by_contra hne
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (M / ‖v‖) one_lt_two
  rw [div_lt_iff₀ (norm_pos_iff.2 hne)] at hk
  linarith [(hgrow k).trans (hv k)]

/-- **Bounded forward orbits of an expanding linear map are trivial.** If every complex
characteristic root of `f` has modulus `> 1` and the orbit `fᵏ v` stays bounded, then `v = 0`. -/
theorem eq_zero_of_forall_norm_pow_apply_le_of_one_lt_aroots (f : End ℝ E)
    (hf : ∀ z ∈ f.charpoly.aroots ℂ, 1 < ‖z‖) {v : E} {M : ℝ} (hv : ∀ k : ℕ, ‖(f ^ k) v‖ ≤ M) :
    v = 0 := by
  obtain ⟨N, -, hN⟩ := f.exists_mul_norm_le_norm_pow_apply_of_one_lt_aroots hf 2
  exact (f ^ N).eq_zero_of_forall_norm_pow_apply_le_of_two_mul_le hN fun k ↦ by
    rw [← pow_mul]
    exact hv _

/-- **A contracting linear map has no nonzero bounded backward orbits.** If every complex
characteristic root of `f` has modulus `< 1` and, for every `k`, `v = fᵏ aₖ` for some `aₖ` of norm
at most `M`, then `v = 0`. -/
theorem eq_zero_of_forall_exists_norm_le_pow_apply_eq_of_aroots_lt_one (f : End ℝ E)
    (hf : ∀ z ∈ f.charpoly.aroots ℂ, ‖z‖ < 1) {v : E} {M : ℝ}
    (hv : ∀ k : ℕ, ∃ a : E, ‖a‖ ≤ M ∧ (f ^ k) a = v) : v = 0 := by
  obtain ⟨r, hr, hr1⟩ := Finset.exists_between'
    (insert 0 ((f.charpoly.aroots ℂ).toFinset.image (‖·‖))) {1} <| by
      simpa only [Finset.forall_mem_insert, Finset.forall_mem_image, Multiset.mem_toFinset,
        Finset.mem_singleton, forall_eq] using ⟨one_pos, hf⟩
  simp only [Finset.forall_mem_insert, Finset.forall_mem_image, Multiset.mem_toFinset,
    Finset.mem_singleton, forall_eq] at hr hr1
  obtain ⟨hr0, hr⟩ := hr
  obtain ⟨C, hC, hdecay⟩ := f.exists_norm_pow_apply_le_of_aroots hr0 hr
  have hbound (k : ℕ) : ‖v‖ ≤ C * r ^ k * M := by
    obtain ⟨a, ha, rfl⟩ := hv k
    exact (hdecay k a).trans (mul_le_mul_of_nonneg_left ha (by positivity))
  have hM : 0 ≤ M := by
    obtain ⟨a, ha, -⟩ := hv 0
    exact (norm_nonneg a).trans ha
  by_contra hne
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one
    (div_pos (norm_pos_iff.2 hne) (by positivity : 0 < C * (M + 1))) hr1
  rw [lt_div_iff₀ (by positivity)] at hk
  nlinarith [hbound k, pow_pos hr0 k, mul_nonneg hC.le (pow_pos hr0 k).le]

/-- **Bounded two-sided orbits of a hyperbolic linear map are trivial.** If no complex
characteristic root of `f` has modulus `1`, `f * g = 1`, and both orbits `fᵏ v` and `gᵏ v` stay
bounded, then `v = 0`. -/
theorem eq_zero_of_forall_norm_pow_apply_le_of_hyperbolic {f g : End ℝ E} (hfg : f * g = 1)
    (hf : ∀ z ∈ f.charpoly.aroots ℂ, ‖z‖ ≠ 1) {v : E} {M : ℝ}
    (hfv : ∀ k : ℕ, ‖(f ^ k) v‖ ≤ M) (hgv : ∀ k : ℕ, ‖(g ^ k) v‖ ≤ M) : v = 0 := by
  obtain ⟨U, W, hUW, hU, hW, hstable, hexpanding⟩ := f.exists_isCompl_restrict_aroots_norm_le_one
  -- A projection onto an invariant subspace along an invariant complement commutes with `fᵏ`.
  have hcomm {U W : Submodule ℝ E} (hUW : IsCompl U W) (hU : ∀ x ∈ U, f x ∈ U)
      (hW : ∀ x ∈ W, f x ∈ W) (k : ℕ) (x : E) :
      U.projection W hUW ((f ^ k) x) = (f ^ k) (U.projection W hUW x) := by
    have h : Commute (U.projection W hUW) f :=
      (LinearMap.IsIdempotentElem.commute_iff (Submodule.isIdempotentElem_projection hUW)).2
        ⟨by rw [Submodule.range_projection]; exact (End.mem_invtSubmodule f).2 hU,
          by rw [Submodule.ker_projection]; exact (End.mem_invtSubmodule f).2 hW⟩
    rw [← mul_apply_eq_comp, (h.pow_right k).eq, mul_apply_eq_comp]
  have hP (x : E) := (LinearMap.toContinuousLinearMap (U.projection W hUW)).le_opNorm x
  have hQ (x : E) := (LinearMap.toContinuousLinearMap (W.projection U hUW.symm)).le_opNorm x
  -- The expanding component has a bounded forward orbit, so it vanishes.
  have hQv : W.projection U hUW.symm v = 0 := by
    have hw := (f.restrict hW).eq_zero_of_forall_norm_pow_apply_le_of_one_lt_aroots
      (fun z hz ↦ by rw [hexpanding, Multiset.mem_filter] at hz; exact hz.2)
      (v := ⟨W.projection U hUW.symm v, Submodule.projection_apply_mem _ _⟩) fun k ↦ by
        rw [← Submodule.norm_coe, End.pow_restrict, coe_restrict_apply, ← hcomm hUW.symm hW hU]
        exact (hQ _).trans (mul_le_mul_of_nonneg_left (hfv k) (norm_nonneg _))
    exact congrArg Subtype.val hw
  -- The stable component is a forward image of bounded vectors under a contraction.
  have hPv : U.projection W hUW v = 0 := by
    have hfg_pow (k : ℕ) : (f ^ k) ((g ^ k) v) = v := by
      have hc : Commute f g := hfg.trans (mul_eq_one_comm.1 hfg).symm
      rw [← mul_apply_eq_comp, ← hc.mul_pow, hfg, one_pow, one_apply_eq_self]
    have hu := (f.restrict hU).eq_zero_of_forall_exists_norm_le_pow_apply_eq_of_aroots_lt_one
      (fun z hz ↦ by
        have hz' := hz
        rw [hstable, Multiset.mem_filter] at hz'
        exact lt_of_le_of_ne hz'.2 (hf z (Multiset.mem_of_mem_filter (hstable ▸ hz))))
      (v := ⟨U.projection W hUW v, Submodule.projection_apply_mem _ _⟩) fun k ↦
        ⟨⟨U.projection W hUW ((g ^ k) v), Submodule.projection_apply_mem _ _⟩,
          (hP _).trans (mul_le_mul_of_nonneg_left (hgv k) (norm_nonneg _)),
          Subtype.ext (by rw [End.pow_restrict, coe_restrict_apply, ← hcomm hUW hU hW, hfg_pow])⟩
    exact congrArg Subtype.val hu
  rw [← Submodule.projection_add_projection_eq_self hUW v, hPv, hQv, add_zero]

end LinearMap
