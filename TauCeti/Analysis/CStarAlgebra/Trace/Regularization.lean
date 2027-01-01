/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Trace.ClosedDomain
public import TauCeti.Topology.Semicontinuity.Envelope
import TauCeti.Analysis.CStarAlgebra.Hereditary.Ideal

/-!
# The lower semicontinuous regularization of a trace

Let `τ` be a trace on a C⋆-algebra `B` (`TauCeti.IsTrace`). Its **regularization** `τ'` is its
lower semicontinuous envelope on the positive cone, `Set.lowerEnvelope {x | 0 ≤ x} τ`, that is
`τ'(x) = liminf τ(y)` for `y → x` in `B₊`. For every map `τ : B → [0,∞]`, with no trace property
and no density, the general theory of envelopes shows that on `B₊`

* `τ' ≤ τ` (`TauCeti.lowerEnvelope_le`);
* `τ'` is lower semicontinuous (`TauCeti.lowerSemicontinuousOn_lowerEnvelope`);
* `σ ≤ τ'` for every `σ` that is lower semicontinuous on `B₊` and lies below `τ` there
  (`LowerSemicontinuousOn.le_lowerEnvelope`);
* `τ' = τ` if and only if `τ` is lower semicontinuous (`TauCeti.eqOn_lowerEnvelope_iff`).

This file shows that `τ'` is a trace for every trace `τ`. For `e ∈ 𝔫_τ` with `‖e‖ ≤ 1`, the map
`x ↦ τ(e⋆xe)` is continuous on `B₊` (`TauCeti.IsTrace.continuousOn_map_star_mul_mul`) and lies
below `τ` there
(`TauCeti.IsTrace.map_star_mul_mul_le_of_norm_le_one`), so it lies below `τ'`
(`TauCeti.IsTrace.map_star_mul_mul_le_lowerEnvelope`). The ideal `𝔫_τ` contains contractions `e`
with `ez → z` for every `z` in its closure, the closed domain `I_τ` of `τ`
(`TauCeti.IsTrace.exists_tendsto_mul_of_mem_closedDomain`).

* For `z ∈ I_τ`, `τ((ez)⋆(ez)) = τ(ezz⋆e⋆) ≤ τ'(zz⋆)`, while `τ'(z⋆z) ≤ liminf τ((ez)⋆(ez))` because
  `(ez)⋆(ez) → z⋆z` in `B₊`. Hence `τ'(z⋆z) ≤ τ'(zz⋆)`, which is the trace identity by symmetry, and
  `τ(exe⋆) → τ'(x)` for `x ∈ I_τ ∩ B₊` (`TauCeti.IsTrace.tendsto_map_mul_mul_star`). So `τ'` is
  additive and homogeneous on `I_τ ∩ B₊`.
* On the positive elements of the open set `B ∖ I_τ`, `τ = ∞` and so `τ' = ∞`
  (`TauCeti.IsTrace.lowerEnvelope_eq_top`).

So `τ'` is the largest lower semicontinuous trace below `τ`, and it is densely defined if `τ` is.
Thomsen [WTK, Proposition 4.12] proves this for densely defined `τ`: first for separable `B`, with a
sequential approximate unit `dₙ` satisfying `dₙdₙ₊₁ = dₙ`, setting `τ'(a) = lim τ(dₙadₙ)`, and then
for general `B` through separable subalgebras. Starting from the envelope avoids both steps.

For example, the densely defined trace on `c₀` equal to `∑ f(n)` on finitely supported `f ≥ 0` and
to `∞` on the other positive `f` has regularization `τ'(f) = ∑ f(n)`. A Dixmier trace on the compact
operators, which vanishes on finite-rank operators, has regularization `0`.

## Main results

* `TauCeti.IsTrace.map_star_mul_mul_le_lowerEnvelope`: `τ(e⋆xe) ≤ τ'(x)` for a contraction
  `e ∈ 𝔫_τ`.
* `TauCeti.IsTrace.tendsto_lowerEnvelope`: `τ(f⋆xf) → τ'(x)` along an increasing approximate unit
  of `B` lying in `𝔫_τ`.
* `TauCeti.IsTrace.tendsto_map_mul_mul_star`: `τ(exe⋆) → τ'(x)` along contractions `e ∈ 𝔫_τ` with
  `ex → x`.
* `TauCeti.IsTrace.lowerEnvelope_eq_top`: `τ' = ∞` outside the closed domain.
* `TauCeti.IsTrace.lowerEnvelope`, `TauCeti.IsDenselyDefined.lowerEnvelope`: `τ'` is a trace, and it
  is densely defined if `τ` is.
* `TauCeti.IsTrace.exists_lowerSemicontinuous_regularization`: every trace has a largest lower
  semicontinuous trace below it, which is densely defined if the given one is.

## References

* [WTK] Klaus Thomsen, *On weights, traces and K-theory*, arXiv:2211.03172, version of 15 March
  2024: Proposition 4.12.
-/

public section

open scoped ENNReal
open Filter Topology

namespace TauCeti

variable {B : Type*} [NonUnitalCStarAlgebra B] [PartialOrder B] {τ : B → ℝ≥0∞}

/-- The lower semicontinuous envelope on `B₊` of a densely defined map is densely defined, since
it lies below that map on `B₊`. -/
protected theorem IsDenselyDefined.lowerEnvelope (hd : IsDenselyDefined τ) :
    IsDenselyDefined ({x : B | 0 ≤ x}.lowerEnvelope τ) :=
  hd.mono fun _ hx ↦ mem_finitePart.2 ⟨(mem_finitePart.1 hx).1,
    (lowerEnvelope_le (mem_finitePart.1 hx).1 (by isBoundedDefault)).trans_lt
      (mem_finitePart.1 hx).2⟩

variable [StarOrderedRing B]

/-- If `ez → z`, then `τ'(z⋆z)` is at most every frequent upper bound of `τ((ez)⋆(ez))`. This holds
for every map `τ : B → [0, ∞]`. -/
private theorem lowerEnvelope_le_of_frequently_le {l : Filter B} {z : B}
    (hz : Tendsto (· * z) l (𝓝 z)) {c : ℝ≥0∞} (hc : ∃ᶠ e in l, τ (star (e * z) * (e * z)) ≤ c) :
    {x : B | 0 ≤ x}.lowerEnvelope τ (star z * z) ≤ c := by
  have h : Tendsto (fun e ↦ star (e * z) * (e * z)) l (𝓝[{x : B | 0 ≤ x}] (star z * z)) :=
    tendsto_nhdsWithin_iff.2
      ⟨hz.star.mul hz, Eventually.of_forall fun _ ↦ star_mul_self_nonneg _⟩
  rw [Set.lowerEnvelope_def]
  exact liminf_le_of_frequently_le' (h.frequently hc)

namespace IsTrace

/-- Each compression `τ(e⋆xe)` by a contraction `e ∈ 𝔫_τ` lies below the lower semicontinuous
envelope of `τ` on `B₊`, because `x ↦ τ(e⋆xe)` is continuous on `B₊` and lies below `τ` there. -/
theorem map_star_mul_mul_le_lowerEnvelope (hτ : IsTrace τ) {e : B} (he : e ∈ sqIntegrable τ)
    (he₁ : ‖e‖ ≤ 1) (x : B) : τ (star e * x * e) ≤ {x : B | 0 ≤ x}.lowerEnvelope τ x := by
  by_cases hx : 0 ≤ x
  · exact (hτ.continuousOn_map_star_mul_mul he).lowerSemicontinuousOn.le_lowerEnvelope
      (fun _ hy ↦ hτ.map_star_mul_mul_le_of_norm_le_one hy he₁) x hx
  · -- Off the closed cone `B₊` the envelope is `∞`.
    have hbot : 𝓝[{x : B | 0 ≤ x}] x = ⊥ :=
      notMem_closure_iff_nhdsWithin_eq_bot.1 fun h ↦
        hx ((isClosed_Ici (a := (0 : B))).closure_subset h)
    simp [Set.lowerEnvelope_def, hbot]

/-- One has `τ((ez)⋆(ez)) ≤ τ'(zz⋆)` for contractions `e ∈ 𝔫_τ`. -/
private theorem map_star_mul_mul_mul_le (hτ : IsTrace τ) {e : B} (he : e ∈ sqIntegrable τ)
    (he₁ : ‖e‖ ≤ 1) (z : B) :
    τ (star (e * z) * (e * z)) ≤ {x : B | 0 ≤ x}.lowerEnvelope τ (z * star z) := by
  rw [hτ.map_star_mul_self]
  simpa [star_mul, mul_assoc] using hτ.map_star_mul_mul_le_lowerEnvelope
    (hτ.star_mem_sqIntegrable he) (by rwa [norm_star]) (z * star z)

/-- The envelope of `τ` is `∞` outside the closed domain. -/
theorem lowerEnvelope_eq_top (hτ : IsTrace τ) {x : B} (hxI : x ∉ hτ.closedDomain) :
    {x : B | 0 ≤ x}.lowerEnvelope τ x = ∞ := by
  have hev : ∀ᶠ y in 𝓝[{x : B | 0 ≤ x}] x, τ y = ∞ := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hτ.isClosed_closedDomain.isOpen_compl.mem_nhds hxI),
      eventually_mem_nhdsWithin] with y hyI hy using hτ.map_eq_top_of_notMem_closedDomain hy hyI
  rw [Set.lowerEnvelope_def, ← top_le_iff]
  exact le_liminf_of_le (by isBoundedDefault) (hev.mono fun _ h ↦ h.ge)

/-- The trace identity for the envelope of a trace. -/
private theorem lowerEnvelope_star_mul_self (hτ : IsTrace τ) (z : B) :
    {x : B | 0 ≤ x}.lowerEnvelope τ (star z * z) =
      {x : B | 0 ≤ x}.lowerEnvelope τ (z * star z) := by
  have h (z : B) : {x : B | 0 ≤ x}.lowerEnvelope τ (star z * z) ≤
      {x : B | 0 ≤ x}.lowerEnvelope τ (z * star z) := by
    by_cases hz : z ∈ hτ.closedDomain
    · obtain ⟨l, hl, hmem, hnorm, hleft⟩ := hτ.exists_tendsto_mul_of_mem_closedDomain
      refine lowerEnvelope_le_of_frequently_le (hleft z hz) (Eventually.frequently ?_)
      filter_upwards [hmem, hnorm] with e he he₁ using hτ.map_star_mul_mul_mul_le he he₁ z
    · rw [hτ.lowerEnvelope_eq_top
        (mt (TwoSidedIdeal.mul_star_self_mem_iff_of_isClosed _).1 hz)]
      exact le_top
  exact (h z).antisymm (by simpa using h (star z))

/-- **The envelope along an approximate identity.** If `e` runs through contractions in `𝔫_τ` such
that `ex → x`, for some `x ∈ B₊`, then `τ(exe⋆) → τ'(x)`. -/
theorem tendsto_map_mul_mul_star (hτ : IsTrace τ) {l : Filter B}
    (hmem : ∀ᶠ e in l, e ∈ sqIntegrable τ) (hnorm : ∀ᶠ e in l, ‖e‖ ≤ 1) {x : B} (hx : 0 ≤ x)
    (h : Tendsto (· * x) l (𝓝 x)) :
    Tendsto (fun e ↦ τ (e * x * star e)) l (𝓝 ({x : B | 0 ≤ x}.lowerEnvelope τ x)) := by
  set z := CFC.sqrt x
  have hz : star z = z := (CFC.sqrt_nonneg x).isSelfAdjoint.star_eq
  have hzz : z * z = x := CFC.sqrt_mul_sqrt_self x
  have hsq : Tendsto (· * z) l (𝓝 z) :=
    CStarAlgebra.tendsto_mul_of_tendsto_mul_mul_star ⟨1, hnorm⟩ (by rwa [hz, hzz])
  -- `τ(exe⋆) = τ((ez)(ez)⋆) = τ((ez)⋆(ez))`
  have he (e : B) : τ (e * x * star e) = τ (star (e * z) * (e * z)) := by
    rw [hτ.map_star_mul_self, star_mul, hz, ← hzz]
    simp only [mul_assoc]
  simp only [he]
  refine tendsto_order.2 ⟨fun c hc ↦ ?_, fun c hc ↦ ?_⟩
  · by_contra h
    refine hc.not_ge ?_
    have h' := lowerEnvelope_le_of_frequently_le hsq
      ((not_eventually.1 h).mono fun e he ↦ not_lt.1 he)
    rwa [hz, hzz] at h'
  · filter_upwards [hmem, hnorm] with e he he₁
    refine (hτ.map_star_mul_mul_mul_le he he₁ z).trans_lt ?_
    rwa [hz, hzz]

/-- **The regularization as a limit.** Along an increasing approximate unit of `B` lying in `𝔫_τ`,
`τ(f⋆xf)` tends to the lower semicontinuous envelope of `τ` on `B₊`, for every `x ∈ B₊`. -/
theorem tendsto_lowerEnvelope (hτ : IsTrace τ) {l : Filter B} (hl : l.IsIncreasingApproximateUnit)
    (hlτ : ∀ᶠ f in l, f ∈ sqIntegrable τ) {x : B} (hx : 0 ≤ x) :
    Tendsto (fun f ↦ τ (star f * x * f)) l (𝓝 ({x : B | 0 ≤ x}.lowerEnvelope τ x)) := by
  have h := hτ.tendsto_map_mul_mul_star (l := l.map star)
    (eventually_map.2 (hlτ.mono fun _ hf ↦ hτ.star_mem_sqIntegrable hf))
    (eventually_map.2 (hl.eventually_norm.mono fun _ hf ↦ by rwa [norm_star])) hx
    (tendsto_map'_iff.2 (hl.tendsto_star_mul x))
  simpa only [tendsto_map'_iff, Function.comp_def, star_star] using h

/-- **The regularization is a trace.** The lower semicontinuous envelope of a trace on `B₊` is a
trace. -/
protected theorem lowerEnvelope (hτ : IsTrace τ) : IsTrace ({x : B | 0 ≤ x}.lowerEnvelope τ) := by
  set I := hτ.closedDomain
  obtain ⟨l, hl, hmem, hnorm, hleft⟩ := hτ.exists_tendsto_mul_of_mem_closedDomain
  have h {x : B} (hx : 0 ≤ x) (hxI : x ∈ I) :=
    hτ.tendsto_map_mul_mul_star hmem hnorm hx (hleft x hxI)
  refine ⟨fun x y hx hy ↦ ?_, fun c x hx ↦ ?_, hτ.lowerEnvelope_star_mul_self⟩
  · by_cases hxI : x ∈ I
    · by_cases hyI : y ∈ I
      · refine tendsto_nhds_unique (h (add_nonneg hx hy) (I.add_mem hxI hyI))
          (((h hx hxI).add (h hy hyI)).congr fun e ↦ ?_)
        rw [mul_add, add_mul, hτ.map_add_of_nonneg (star_right_conjugate_nonneg hx e)
          (star_right_conjugate_nonneg hy e)]
      · rw [hτ.lowerEnvelope_eq_top hyI, add_top, hτ.lowerEnvelope_eq_top]
        exact fun hxy ↦ hyI (by simpa using I.sub_mem hxy hxI)
    · rw [hτ.lowerEnvelope_eq_top hxI, top_add, hτ.lowerEnvelope_eq_top]
      exact fun hxy ↦ hxI <|
        I.isHereditary_of_isClosed.mem_of_le hx (le_add_of_nonneg_right hy) hxy
  · rcases eq_or_ne c 0 with rfl | hc
    · simpa [hτ.map_zero] using lowerEnvelope_le (u := τ) (s := {x : B | 0 ≤ x}) (x := 0)
        (le_refl (0 : B)) (by isBoundedDefault)
    by_cases hxI : x ∈ I
    · refine tendsto_nhds_unique
        (h (smul_nonneg c.coe_nonneg hx)
          (by simpa only [Complex.coe_smul] using I.smul_mem_of_isClosed ((c : ℝ) : ℂ) hxI))
        ((ENNReal.Tendsto.const_mul (h hx hxI) (.inr ENNReal.coe_ne_top)).congr fun e ↦ ?_)
      rw [mul_smul_comm, smul_mul_assoc,
        hτ.map_nnreal_smul_of_nonneg c (star_right_conjugate_nonneg hx e)]
    · rw [hτ.lowerEnvelope_eq_top hxI, ENNReal.mul_top (by simpa using hc),
        hτ.lowerEnvelope_eq_top]
      refine fun hcx ↦ hxI ?_
      have h := I.smul_mem_of_isClosed (((c : ℝ)⁻¹ : ℝ) : ℂ) hcx
      rwa [Complex.coe_smul, inv_smul_smul₀ (NNReal.coe_ne_zero.2 hc)] at h

/-- **The lower semicontinuous regularization.** Every trace `τ` has a lower semicontinuous trace
`τ' ≤ τ` that dominates every map that is lower semicontinuous on `B₊` and lies below `τ` there; it
is densely defined if `τ` is, the case of Thomsen [WTK], Proposition 4.12. It is the envelope
`Set.lowerEnvelope {x | 0 ≤ x} τ`. By `TauCeti.eqOn_lowerEnvelope_iff`, `τ' = τ` on `B₊` if and
only if `τ` is lower semicontinuous. -/
theorem exists_lowerSemicontinuous_regularization (hτ : IsTrace τ) :
    ∃ τ' : B → ℝ≥0∞, IsTrace τ' ∧ LowerSemicontinuousOn τ' {x | 0 ≤ x} ∧
      (IsDenselyDefined τ → IsDenselyDefined τ') ∧ (∀ x : B, 0 ≤ x → τ' x ≤ τ x) ∧
      ∀ σ : B → ℝ≥0∞, LowerSemicontinuousOn σ {x | 0 ≤ x} → (∀ x : B, 0 ≤ x → σ x ≤ τ x) →
        ∀ x : B, 0 ≤ x → σ x ≤ τ' x :=
  ⟨{x : B | 0 ≤ x}.lowerEnvelope τ, hτ.lowerEnvelope,
    lowerSemicontinuousOn_lowerEnvelope fun _ _ ↦ by isBoundedDefault,
    IsDenselyDefined.lowerEnvelope, fun _ hx ↦ lowerEnvelope_le hx (by isBoundedDefault),
    fun _ hσ hστ ↦ hσ.le_lowerEnvelope hστ⟩

end IsTrace

end TauCeti
