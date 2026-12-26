/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.Projection
import TauCeti.Algebra.Group.Semiconj
import TauCeti.Analysis.Normed.Operator.Spectral.Power
import TauCeti.LinearAlgebra.Charpoly.Spectral.Split

/-!
# Bounded two-sided orbits of hyperbolic linear maps

Let `f` be an endomorphism of a finite-dimensional real normed space none of whose complex
characteristic roots has modulus `1`. If the forward orbit `fᵏ v` of a vector `v` is bounded and,
for every `k`, `v` is the image under `fᵏ` of a vector of norm at most a fixed bound, then `v = 0`
(`LinearMap.eq_zero_of_forall_norm_pow_apply_le_of_forall_exists_norm_le_pow_apply_eq`). For
invertible `f` with inverse `g`, the second condition holds when the backward orbit `gᵏ v` is
bounded (`LinearMap.eq_zero_of_forall_norm_pow_apply_le_of_hyperbolic`). Consequently a bounded map
`ψ` with `ψ (T x) = f (ψ x)` for a surjective self-map `T` of a type vanishes
(`LinearMap.eq_zero_of_semiconj_of_hyperbolic`); this is how bounded solutions of conjugacy
equations between toral endomorphisms are shown to vanish.

Split the space into the `f`-invariant subspaces `U` and `W` on which the characteristic roots have
modulus `≤ 1` (hence `< 1`) and `> 1` (`LinearMap.exists_isCompl_restrict_aroots_norm_le_one`).
The projections onto them commute with `f`, so the component of `v` in `W` has a bounded forward
orbit, while some power of `f` at least doubles every norm on `W`; that component vanishes. The
component of `v` in `U` is `fᵏ` of the `U`-component of a bounded preimage of `v` under `fᵏ`,
while the powers of `f` decay geometrically on `U`; that component vanishes too.

The same splitting identifies the stable and unstable subspaces of `f`: the vectors whose forward
orbits converge to `0` are those of `U`, the vectors whose backward orbits converge to `0` are those
of `W`, and the two subspaces are complementary
(`LinearMap.exists_isCompl_tendsto_pow_apply_iff_of_hyperbolic`).

## Main results

* `LinearMap.eq_zero_of_forall_norm_pow_apply_le_of_two_mul_le`: a map that at least doubles every
  norm has no nonzero bounded forward orbits.
* `LinearMap.eq_zero_of_forall_norm_pow_apply_le_of_one_lt_aroots`: an expanding map has no
  nonzero bounded forward orbits.
* `LinearMap.eq_zero_of_forall_exists_norm_le_pow_apply_eq_of_aroots_lt_one`: a contracting map
  has no nonzero bounded backward orbits.
* `LinearMap.eq_zero_of_forall_norm_pow_apply_le_of_forall_exists_norm_le_pow_apply_eq`: a
  hyperbolic map has no nonzero vector with bounded forward orbit that is, for every `k`, the image
  under `fᵏ` of a vector of bounded norm.
* `LinearMap.eq_zero_of_forall_norm_pow_apply_le_of_hyperbolic`: a hyperbolic invertible map has
  no nonzero bounded two-sided orbits.
* `LinearMap.eq_zero_of_semiconj_of_hyperbolic`: a bounded map intertwining a surjective self-map
  of a type with a hyperbolic linear map vanishes.
* `LinearMap.exists_isCompl_tendsto_pow_apply_iff_of_hyperbolic`: the stable and unstable
  subspaces of a hyperbolic invertible map are complementary.
-/

public section

open Filter Module Polynomial Topology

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
  obtain ⟨C, r, hC, hr0, hr1, hdecay⟩ := f.exists_norm_pow_apply_le_mul_pow_of_aroots_lt_one hf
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

/-- **A hyperbolic linear map has no nonzero vector with bounded forward orbit and bounded
`fᵏ`-preimages.** If no complex characteristic root of `f` has modulus `1`, the forward orbit
`fᵏ v` stays bounded, and for every `k` the vector `v` is the image under `fᵏ` of a vector of norm
at most `M`, then `v = 0`. The map `f` need not be invertible. -/
theorem eq_zero_of_forall_norm_pow_apply_le_of_forall_exists_norm_le_pow_apply_eq {f : End ℝ E}
    (hf : ∀ z ∈ f.charpoly.aroots ℂ, ‖z‖ ≠ 1) {v : E} {M : ℝ}
    (hfv : ∀ k : ℕ, ‖(f ^ k) v‖ ≤ M) (hbv : ∀ k : ℕ, ∃ a : E, ‖a‖ ≤ M ∧ (f ^ k) a = v) :
    v = 0 := by
  obtain ⟨U, W, hUW, hU, hW, hstable, hexpanding⟩ := f.exists_isCompl_restrict_aroots_norm_le_one
  -- A projection onto an invariant subspace along an invariant complement commutes with `fᵏ`.
  have hcomm {U W : Submodule ℝ E} (hUW : IsCompl U W) (hU : ∀ x ∈ U, f x ∈ U)
      (hW : ∀ x ∈ W, f x ∈ W) (k : ℕ) (x : E) :
      U.projection W hUW ((f ^ k) x) = (f ^ k) (U.projection W hUW x) := by
    have h : Commute (U.projection W hUW) f :=
      (LinearMap.IsIdempotentElem.commute_iff (Submodule.isIdempotentElem_projection hUW)).2
        ⟨by rw [Submodule.range_projection]; exact (End.mem_invtSubmodule f).2 hU,
          by rw [Submodule.ker_projection]; exact (End.mem_invtSubmodule f).2 hW⟩
    exact (h.pow_right k).apply_apply x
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
    choose a ha hav using hbv
    have hu := (f.restrict hU).eq_zero_of_forall_exists_norm_le_pow_apply_eq_of_aroots_lt_one
      (fun z hz ↦ by
        have hz' := hz
        rw [hstable, Multiset.mem_filter] at hz'
        exact lt_of_le_of_ne hz'.2 (hf z (Multiset.mem_of_mem_filter (hstable ▸ hz))))
      (v := ⟨U.projection W hUW v, Submodule.projection_apply_mem _ _⟩) fun k ↦
        ⟨⟨U.projection W hUW (a k), Submodule.projection_apply_mem _ _⟩,
          (hP _).trans (mul_le_mul_of_nonneg_left (ha k) (norm_nonneg _)),
          Subtype.ext (by rw [End.pow_restrict, coe_restrict_apply, ← hcomm hUW hU hW, hav])⟩
    exact congrArg Subtype.val hu
  rw [← Submodule.projection_add_projection_eq_self hUW v, hPv, hQv, add_zero]

/-- **Bounded two-sided orbits of a hyperbolic invertible linear map are trivial.** If no complex
characteristic root of `f` has modulus `1`, `f * g = 1`, and both orbits `fᵏ v` and `gᵏ v` stay
bounded, then `v = 0`. -/
theorem eq_zero_of_forall_norm_pow_apply_le_of_hyperbolic {f g : End ℝ E} (hfg : f * g = 1)
    (hf : ∀ z ∈ f.charpoly.aroots ℂ, ‖z‖ ≠ 1) {v : E} {M : ℝ}
    (hfv : ∀ k : ℕ, ‖(f ^ k) v‖ ≤ M) (hgv : ∀ k : ℕ, ‖(g ^ k) v‖ ≤ M) : v = 0 :=
  eq_zero_of_forall_norm_pow_apply_le_of_forall_exists_norm_le_pow_apply_eq hf hfv fun k ↦
    ⟨(g ^ k) v, hgv k, by rw [← mul_apply_eq_comp, pow_mul_pow_eq_one k hfg, one_apply_eq_self]⟩

/-- **Bounded maps intertwining a surjection with a hyperbolic linear map vanish.** Let `T` be a
surjective self-map of a type `X` and `ψ : X → E` a bounded map with `ψ (T x) = f (ψ x)` for every
`x`. If no complex characteristic root of `f` has modulus `1`, then `ψ = 0`. -/
theorem eq_zero_of_semiconj_of_hyperbolic {X : Type*} {T : X → X} (hT : Function.Surjective T)
    {f : End ℝ E} (hf : ∀ z ∈ f.charpoly.aroots ℂ, ‖z‖ ≠ 1) {ψ : X → E}
    (hψ : Function.Semiconj ψ T f) {M : ℝ} (hM : ∀ x, ‖ψ x‖ ≤ M) : ψ = 0 := by
  -- The forward orbit of `ψ x` under `f` is `ψ` of the orbit of `x` under `T`, and `ψ x` is the
  -- image under `fᵏ` of `ψ` of a preimage of `x` under the `k`-th iterate of `T`.
  funext x
  refine eq_zero_of_forall_norm_pow_apply_le_of_forall_exists_norm_le_pow_apply_eq hf (M := M)
    (fun k ↦ ?_) fun k ↦ ?_
  · rw [pow_apply_eq_iterate, ← hψ.iterate_right k x]
    exact hM _
  · obtain ⟨z, rfl⟩ := hT.iterate k x
    exact ⟨ψ z, hM z, by rw [pow_apply_eq_iterate, hψ.iterate_right k z]⟩

/-- **The stable and unstable subspaces of a hyperbolic linear map.** If no complex characteristic
root of `f` has modulus `1` and `f * g = 1`, the vectors whose forward orbits `fᵏ x` tend to `0`
and those whose backward orbits `gᵏ x` tend to `0` form complementary subspaces. -/
theorem exists_isCompl_tendsto_pow_apply_iff_of_hyperbolic {f g : End ℝ E} (hfg : f * g = 1)
    (hf : ∀ z ∈ f.charpoly.aroots ℂ, ‖z‖ ≠ 1) :
    ∃ U W : Submodule ℝ E, IsCompl U W ∧
      (∀ x, x ∈ U ↔ Tendsto (fun k ↦ (f ^ k) x) atTop (𝓝 0)) ∧
      (∀ x, x ∈ W ↔ Tendsto (fun k ↦ (g ^ k) x) atTop (𝓝 0)) := by
  obtain ⟨U, W, hUW, hU, hW, hstable, hexpanding⟩ := f.exists_isCompl_restrict_aroots_norm_le_one
  -- The orbits of `f` on `U`, and those of `g` on `W`, converge to `0`.
  have hdecayU (x : E) (hx : x ∈ U) : Tendsto (fun k ↦ (f ^ k) x) atTop (𝓝 0) := by
    have h := (f.restrict hU).tendsto_pow_apply_of_aroots_lt_one (fun z hz ↦ by
      have hz' := hz
      rw [hstable, Multiset.mem_filter] at hz'
      exact lt_of_le_of_ne hz'.2 (hf z (Multiset.mem_of_mem_filter (hstable ▸ hz)))) ⟨x, hx⟩
    refine (tendsto_subtype_rng.1 h).congr fun k ↦ ?_
    rw [End.pow_restrict, coe_restrict_apply]
  have hdecayW (x : E) (hx : x ∈ W) : Tendsto (fun k ↦ (g ^ k) x) atTop (𝓝 0) :=
    tendsto_pow_apply_of_one_lt_aroots_restrict hfg hW (fun z hz ↦ by
      rw [hexpanding, Multiset.mem_filter] at hz
      exact hz.2) hx
  -- A vector whose orbits tend to `0` in both directions has bounded two-sided orbit, so is `0`.
  have hzero (x : E) (hfx : Tendsto (fun k ↦ (f ^ k) x) atTop (𝓝 0))
      (hgx : Tendsto (fun k ↦ (g ^ k) x) atTop (𝓝 0)) : x = 0 := by
    obtain ⟨M₁, hM₁⟩ := hfx.norm.bddAbove_range
    obtain ⟨M₂, hM₂⟩ := hgx.norm.bddAbove_range
    exact eq_zero_of_forall_norm_pow_apply_le_of_hyperbolic hfg hf (M := max M₁ M₂)
      (fun k ↦ (hM₁ ⟨k, rfl⟩).trans (le_max_left _ _))
      (fun k ↦ (hM₂ ⟨k, rfl⟩).trans (le_max_right _ _))
  refine ⟨U, W, hUW, fun x ↦ ⟨hdecayU x, fun hx ↦ ?_⟩, fun x ↦ ⟨hdecayW x, fun hx ↦ ?_⟩⟩ <;>
  have hP := Submodule.projection_apply_mem hUW x <;>
  have hQ := Submodule.projection_apply_mem hUW.symm x <;>
  have hsum := Submodule.projection_add_projection_eq_self hUW x
  · -- The `W`-component of `x` tends to `0` under both `f` and `g`.
    have h0 := hzero _ (by
      simpa only [eq_sub_of_add_eq' hsum, map_sub, sub_self] using hx.sub (hdecayU _ hP))
      (hdecayW _ hQ)
    rw [← hsum, h0, add_zero]
    exact hP
  · -- The `U`-component of `x` tends to `0` under both `f` and `g`.
    have h0 := hzero _ (hdecayU _ hP) (by
      simpa only [eq_sub_of_add_eq hsum, map_sub, sub_self] using hx.sub (hdecayW _ hQ))
    rw [← hsum, h0, zero_add]
    exact hQ

end LinearMap
