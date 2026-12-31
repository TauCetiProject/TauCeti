/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Trace.Density
public import TauCeti.Topology.Semicontinuity.Envelope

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

This file shows that `τ'` is a trace when `τ` is a densely defined trace. For `e ∈ 𝔫_τ` with
`‖e‖ ≤ 1`, the map `x ↦ τ(e⋆xe)` is continuous on `B₊` (`TauCeti.IsTrace.tendsto_map_star_mul_mul`)
and lies below `τ` there (`TauCeti.IsTrace.map_star_mul_mul_le_of_norm_le_one`), so it lies below
`τ'` (`TauCeti.IsTrace.map_star_mul_mul_le_lowerEnvelope`). If `τ` is densely defined, the dense
left ideal `𝔫_τ` contains an increasing approximate unit `f` of `B`
(`TauCeti.IsTrace.exists_isIncreasingApproximateUnit`). Since `f⋆xf → x`, we have
`τ'(x) ≤ liminf τ(f⋆xf)`, and therefore `τ(f⋆xf) → τ'(x)` for `x ∈ B₊`
(`TauCeti.IsTrace.tendsto_lowerEnvelope`). Hence `τ'` is additive and homogeneous on `B₊`. Since
also `a⋆ff⋆a → a⋆a`, the trace identity gives
`τ'(a⋆a) ≤ liminf τ(a⋆ff⋆a) = lim τ(f⋆aa⋆f) = τ'(aa⋆)`, so `τ'` is a trace
(`TauCeti.IsTrace.lowerEnvelope`). It is the largest lower semicontinuous trace below `τ`
(Thomsen [WTK], Proposition 4.12).

Thomsen proves this for separable `B` with a sequential approximate unit `dₙ` satisfying
`dₙdₙ₊₁ = dₙ`, setting `τ'(a) = lim τ(dₙadₙ)`, and passes to general `B` through separable
subalgebras. Starting from the envelope avoids both steps. For example, the densely defined trace
on `c₀` equal to `∑ f(n)` on finitely supported `f ≥ 0` and to `∞` on the other positive `f` has
regularization `τ'(f) = ∑ f(n)`.

## Main results

* `TauCeti.IsTrace.map_star_mul_mul_le_lowerEnvelope`: `τ(e⋆xe) ≤ τ'(x)` for a contraction
  `e ∈ 𝔫_τ`.
* `TauCeti.IsTrace.tendsto_lowerEnvelope`: `τ(f⋆xf) → τ'(x)` along an increasing approximate unit
  of `B` lying in `𝔫_τ`.
* `TauCeti.IsTrace.lowerEnvelope`, `TauCeti.IsDenselyDefined.lowerEnvelope`: for a densely defined
  trace `τ`, `τ'` is a densely defined trace.
* `TauCeti.IsTrace.exists_lowerSemicontinuous_regularization`: a densely defined trace has a
  largest lower semicontinuous trace below it, which is densely defined.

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

namespace IsTrace

variable [StarOrderedRing B]

/-- Each compression `τ(e⋆xe)` by a contraction `e ∈ 𝔫_τ` lies below the lower semicontinuous
envelope of `τ` on `B₊`, because `x ↦ τ(e⋆xe)` is continuous on `B₊` and lies below `τ` there. -/
theorem map_star_mul_mul_le_lowerEnvelope (hτ : IsTrace τ) {e : B} (he : e ∈ sqIntegrable τ)
    (he₁ : ‖e‖ ≤ 1) (x : B) : τ (star e * x * e) ≤ {x : B | 0 ≤ x}.lowerEnvelope τ x := by
  by_cases hx : 0 ≤ x
  · have hc : ContinuousOn (fun y ↦ τ (star e * y * e)) {y | 0 ≤ y} := fun _ _ ↦
      hτ.tendsto_map_star_mul_mul he self_mem_nhdsWithin nhdsWithin_le_nhds
    exact hc.lowerSemicontinuousOn.le_lowerEnvelope
      (fun _ hy ↦ hτ.map_star_mul_mul_le_of_norm_le_one hy he₁) x hx
  · -- Off the closed cone `B₊` the envelope is `∞`.
    have hbot : 𝓝[{x : B | 0 ≤ x}] x = ⊥ :=
      notMem_closure_iff_nhdsWithin_eq_bot.1 fun h ↦
        hx ((isClosed_Ici (a := (0 : B))).closure_subset h)
    simp [Set.lowerEnvelope_def, hbot]

/-- **The regularization as a limit.** Along an increasing approximate unit of `B` lying in `𝔫_τ`,
`τ(f⋆xf)` tends to the lower semicontinuous envelope of `τ` on `B₊`, for every `x ∈ B₊`. -/
theorem tendsto_lowerEnvelope (hτ : IsTrace τ) {l : Filter B} (hl : l.IsIncreasingApproximateUnit)
    (hlτ : ∀ᶠ f in l, f ∈ sqIntegrable τ) {x : B} (hx : 0 ≤ x) :
    Tendsto (fun f ↦ τ (star f * x * f)) l (𝓝 ({x : B | 0 ≤ x}.lowerEnvelope τ x)) := by
  have hv : Tendsto (fun f ↦ star f * x * f) l (𝓝[{x | 0 ≤ x}] x) :=
    tendsto_nhdsWithin_iff.2 ⟨hl.tendsto_star_mul_mul x,
      Eventually.of_forall fun f ↦ star_left_conjugate_nonneg hx f⟩
  refine tendsto_order.2 ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · rw [Set.lowerEnvelope_def] at hb
    exact hv.eventually (eventually_lt_of_lt_liminf hb)
  · filter_upwards [hlτ, hl.eventually_norm] with f hf hf₁
    exact (hτ.map_star_mul_mul_le_lowerEnvelope hf hf₁ x).trans_lt hb

/-- **The regularization is a trace**: the lower semicontinuous envelope on `B₊` of a densely
defined trace is a trace (Thomsen [WTK], Proposition 4.12). -/
protected theorem lowerEnvelope (hτ : IsTrace τ) (hd : IsDenselyDefined τ) :
    IsTrace ({x : B | 0 ≤ x}.lowerEnvelope τ) := by
  obtain ⟨l, hl, hlτ⟩ :=
    hτ.exists_isIncreasingApproximateUnit (hτ.dense_sqIntegrable_of_isDenselyDefined hd)
  have := hl.neBot
  -- `τ'(a⋆a) ≤ liminf τ(a⋆ff⋆a) = lim τ(f⋆aa⋆f) = τ'(aa⋆)`, since `a⋆ff⋆a → a⋆a`.
  have key (a : B) : {x : B | 0 ≤ x}.lowerEnvelope τ (star a * a) ≤
      {x : B | 0 ≤ x}.lowerEnvelope τ (a * star a) := by
    have hv : Tendsto (fun f ↦ star (star f * a) * (star f * a)) l (𝓝[{x | 0 ≤ x}] (star a * a)) :=
      tendsto_nhdsWithin_iff.2 ⟨(hl.tendsto_star_mul a).star.mul (hl.tendsto_star_mul a),
        Eventually.of_forall fun f ↦ star_mul_self_nonneg (star f * a)⟩
    have hlim := (hτ.tendsto_lowerEnvelope hl hlτ (mul_star_self_nonneg a)).congr fun f ↦
      show _ = τ (star (star f * a) * (star f * a)) by
        rw [hτ.map_star_mul_self]
        simp only [star_mul, star_star, mul_assoc]
    rw [Set.lowerEnvelope_def _ _ (star a * a)]
    exact (liminf_le_liminf_of_le hv).trans_eq hlim.liminf_eq
  refine ⟨fun x y hx hy ↦ ?_, fun c x hx ↦ ?_, fun a ↦ ?_⟩
  · refine tendsto_nhds_unique (hτ.tendsto_lowerEnvelope hl hlτ (add_nonneg hx hy))
      (((hτ.tendsto_lowerEnvelope hl hlτ hx).add
        (hτ.tendsto_lowerEnvelope hl hlτ hy)).congr fun f ↦ ?_)
    rw [← hτ.map_add_of_nonneg (star_left_conjugate_nonneg hx f)
      (star_left_conjugate_nonneg hy f), mul_add, add_mul]
  · refine tendsto_nhds_unique
      (hτ.tendsto_lowerEnvelope hl hlτ (smul_nonneg (NNReal.coe_nonneg c) hx))
      ((ENNReal.Tendsto.const_mul (hτ.tendsto_lowerEnvelope hl hlτ hx)
        (Or.inr ENNReal.coe_ne_top)).congr fun f ↦ ?_)
    rw [← hτ.map_nnreal_smul_of_nonneg c (star_left_conjugate_nonneg hx f), mul_smul_comm,
      smul_mul_assoc]
  · refine le_antisymm (key a) ?_
    simpa using key (star a)

/-- **The lower semicontinuous regularization** (Thomsen [WTK], Proposition 4.12). A densely
defined trace `τ` has a densely defined lower semicontinuous trace `τ' ≤ τ` that dominates every
map that is lower semicontinuous on `B₊` and lies below `τ` there; it is the envelope
`Set.lowerEnvelope {x | 0 ≤ x} τ`. By `TauCeti.eqOn_lowerEnvelope_iff`, `τ' = τ` on `B₊` if and
only if `τ` is lower semicontinuous. -/
theorem exists_lowerSemicontinuous_regularization (hτ : IsTrace τ) (hd : IsDenselyDefined τ) :
    ∃ τ' : B → ℝ≥0∞, IsTrace τ' ∧ LowerSemicontinuousOn τ' {x | 0 ≤ x} ∧
      IsDenselyDefined τ' ∧ (∀ x : B, 0 ≤ x → τ' x ≤ τ x) ∧
      ∀ σ : B → ℝ≥0∞, LowerSemicontinuousOn σ {x | 0 ≤ x} → (∀ x : B, 0 ≤ x → σ x ≤ τ x) →
        ∀ x : B, 0 ≤ x → σ x ≤ τ' x :=
  ⟨{x : B | 0 ≤ x}.lowerEnvelope τ, hτ.lowerEnvelope hd,
    lowerSemicontinuousOn_lowerEnvelope fun _ _ ↦ by isBoundedDefault, hd.lowerEnvelope,
    fun _ hx ↦ lowerEnvelope_le hx (by isBoundedDefault),
    fun _ hσ hστ ↦ hσ.le_lowerEnvelope hστ⟩

end IsTrace

end TauCeti
