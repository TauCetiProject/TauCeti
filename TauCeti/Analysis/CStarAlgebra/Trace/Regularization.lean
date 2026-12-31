/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Trace.Density

/-!
# The lower semicontinuous regularization of a trace

Let `τ` be a trace on a C⋆-algebra `B` (`TauCeti.IsTrace`). Its **regularization**
(`TauCeti.traceRegularization`) is
`τ'(x) = sup {τ(e⋆xe) : e ∈ 𝔫_τ, ‖e‖ ≤ 1}`.
For `e ∈ 𝔫_τ` the map `x ↦ τ(e⋆xe)` is finite and Lipschitz on `B₊`, with constant `τ(e⋆e)`
(`TauCeti.IsTrace.map_star_mul_mul_le_add`), since `e⋆(x - y)e ≤ ‖x - y‖ e⋆e`; so `τ'` is lower
semicontinuous on `B₊` (`TauCeti.IsTrace.lowerSemicontinuousOn_traceRegularization`). It lies below
`τ` on `B₊` (`TauCeti.IsTrace.traceRegularization_le`), because the trace identity gives
`τ(e⋆xe) = τ(x^{1/2}ee⋆x^{1/2})` and `x^{1/2}ee⋆x^{1/2} ≤ x`.

Now let `τ` be densely defined. Then the dense left ideal `𝔫_τ` contains an increasing approximate
unit `f` of `B` (`TauCeti.IsTrace.exists_isIncreasingApproximateUnit`), and along any such
approximate unit `τ(f⋆xf) → τ'(x)` for `x ∈ B₊` (`TauCeti.IsTrace.tendsto_traceRegularization`):
for `e ∈ 𝔫_τ` with `‖e‖ ≤ 1`, continuity of `y ↦ τ(e⋆ye)` gives
`τ(e⋆xe) = lim τ(e⋆x^{1/2}ff⋆x^{1/2}e)`, and by the trace identity each term is
`τ(f⋆x^{1/2}ee⋆x^{1/2}f) ≤ τ(f⋆xf)`. Hence `τ'` is additive on `B₊`. The same exchange, with
`a⋆ff⋆a → a⋆a`, gives `τ'(a⋆a) ≤ τ'(aa⋆)`, so `τ'` is a trace
(`TauCeti.IsTrace.isTrace_traceRegularization`), densely defined since it lies below `τ`. If `σ`
is any map that is lower semicontinuous on `B₊` and lies below `τ` there, then
`σ(x) ≤ liminf σ(f⋆xf) ≤ liminf τ(f⋆xf) = τ'(x)`, since `f⋆xf → x`
(`TauCeti.IsTrace.le_traceRegularization`). So `τ'` is the largest lower semicontinuous trace
below `τ` (Thomsen [WTK], Proposition 4.12), and `τ' = τ` on `B₊` exactly when `τ` is lower
semicontinuous (`TauCeti.IsTrace.traceRegularization_eq_iff`).

Thomsen proves this for separable `B` with a sequential approximate unit `dₙ` satisfying
`dₙdₙ₊₁ = dₙ`, setting `τ'(a) = lim τ(dₙadₙ)`, and passes to general `B` through separable
subalgebras. Taking the supremum over all contractions of `𝔫_τ` avoids both steps. For example,
the densely defined trace on `c₀` equal to `∑ f(n)` on finitely supported `f ≥ 0` and to `∞` on
the other positive `f` has regularization `τ'(f) = ∑ f(n)`.

## Main definitions

* `TauCeti.traceRegularization`: the regularization `τ'` of a map `τ : B → [0,∞]`.

## Main results

* `TauCeti.IsTrace.traceRegularization_le`: `τ' ≤ τ` on `B₊`.
* `TauCeti.IsTrace.lowerSemicontinuousOn_traceRegularization`: `τ'` is lower semicontinuous on
  `B₊`.
* `TauCeti.IsTrace.tendsto_traceRegularization`: `τ(f⋆xf) → τ'(x)` along an increasing
  approximate unit of `B` lying in `𝔫_τ`.
* `TauCeti.IsTrace.isTrace_traceRegularization`,
  `TauCeti.IsTrace.isDenselyDefined_traceRegularization`: for densely defined `τ`, `τ'` is a
  densely defined trace.
* `TauCeti.IsTrace.le_traceRegularization`: every map lower semicontinuous on `B₊` and below `τ`
  there lies below `τ'`.
* `TauCeti.IsTrace.traceRegularization_eq_iff`: `τ' = τ` on `B₊` iff `τ` is lower
  semicontinuous.
* `TauCeti.IsTrace.exists_lowerSemicontinuous_regularization`: a densely defined trace has a
  largest lower semicontinuous trace below it, which is densely defined.

## References

* [WTK] Klaus Thomsen, *On weights, traces and K-theory*, arXiv:2211.03172, version of 15 March
  2024: Proposition 4.12.
-/

public section

open scoped ENNReal NNReal
open Filter Topology

namespace TauCeti

variable {B : Type*} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  {τ : B → ℝ≥0∞}

/-- The **regularization** of a map `τ : B → [0,∞]`:
`τ'(x) = sup {τ(e⋆xe) : e ∈ 𝔫_τ, ‖e‖ ≤ 1}`. For a densely defined trace `τ` it is the largest
lower semicontinuous trace below `τ` (`TauCeti.IsTrace.exists_lowerSemicontinuous_regularization`).
-/
noncomputable def traceRegularization (τ : B → ℝ≥0∞) (x : B) : ℝ≥0∞ :=
  ⨆ (e : B) (_ : e ∈ sqIntegrable τ ∧ ‖e‖ ≤ 1), τ (star e * x * e)

omit [PartialOrder B] [StarOrderedRing B] in
theorem traceRegularization_def (x : B) :
    traceRegularization τ x = ⨆ (e : B) (_ : e ∈ sqIntegrable τ ∧ ‖e‖ ≤ 1), τ (star e * x * e) :=
  (rfl)

omit [PartialOrder B] [StarOrderedRing B] in
/-- `τ'(x) ≤ c` iff every compression `τ(e⋆xe)` by a contraction `e ∈ 𝔫_τ` is at most `c`. -/
theorem traceRegularization_le_iff {x : B} {c : ℝ≥0∞} :
    traceRegularization τ x ≤ c ↔ ∀ e ∈ sqIntegrable τ, ‖e‖ ≤ 1 → τ (star e * x * e) ≤ c := by
  simp only [traceRegularization_def, iSup_le_iff, and_imp]

omit [PartialOrder B] [StarOrderedRing B] in
/-- `c < τ'(x)` iff some compression `τ(e⋆xe)` by a contraction `e ∈ 𝔫_τ` exceeds `c`. -/
theorem lt_traceRegularization_iff {x : B} {c : ℝ≥0∞} :
    c < traceRegularization τ x ↔ ∃ e ∈ sqIntegrable τ, ‖e‖ ≤ 1 ∧ c < τ (star e * x * e) := by
  simp only [traceRegularization_def, lt_iSup_iff, exists_prop, and_assoc]

omit [PartialOrder B] [StarOrderedRing B] in
/-- Each compression `τ(e⋆xe)` by a contraction `e ∈ 𝔫_τ` lies below `τ'(x)`. -/
theorem map_star_mul_mul_le_traceRegularization {e : B} (he : e ∈ sqIntegrable τ) (he₁ : ‖e‖ ≤ 1)
    (x : B) : τ (star e * x * e) ≤ traceRegularization τ x :=
  traceRegularization_le_iff.1 le_rfl e he he₁

namespace IsTrace

/-- Compression by a contraction `d`: `τ(d⋆(b⋆b)d) ≤ τ(bb⋆)`, by
`TauCeti.IsTrace.map_star_mul_mul_le_right` and the trace identity. -/
private theorem map_star_mul_star_mul_self_mul_le (hτ : IsTrace τ) (b : B) {d : B}
    (hd : ‖d‖ ≤ 1) : τ (star d * (star b * b) * d) ≤ τ (b * star b) := by
  have hdd : ‖d * star d‖₊ ≤ 1 := by
    rw [← NNReal.coe_le_one, coe_nnNorm, CStarRing.norm_self_mul_star]
    nlinarith [norm_nonneg d]
  calc τ (star d * (star b * b) * d) = τ (star (b * d) * (b * d)) := by
        simp only [star_mul, mul_assoc]
    _ ≤ ‖d * star d‖₊ * τ (star b * b) := hτ.map_star_mul_mul_le_right b d
    _ ≤ τ (star b * b) := mul_le_of_le_one_left' (ENNReal.coe_le_one_iff.2 hdd)
    _ = τ (b * star b) := hτ.map_star_mul_self b

/-- The exchange behind the regularization: for a contraction `d`, the trace identity turns the
compression of `(f⋆c)⋆(f⋆c)` by `d` into the compression of `c(dd⋆)c⋆ ≤ cc⋆` by `f`. -/
private theorem map_star_mul_star_mul_mul_le (hτ : IsTrace τ) (f c : B) {d : B} (hd : ‖d‖ ≤ 1) :
    τ (star d * (star (star f * c) * (star f * c)) * d) ≤ τ (star f * (c * star c) * f) := by
  simpa only [star_mul, star_star, mul_assoc] using
    hτ.map_star_mul_star_mul_self_mul_le (star f * c) hd

/-- **The regularization lies below the trace** on `B₊`: with `s = x^{1/2}`,
`τ(e⋆xe) = τ(e⋆(s⋆s)e) ≤ τ(ss⋆) = τ(x)`. -/
theorem traceRegularization_le (hτ : IsTrace τ) {x : B} (hx : 0 ≤ x) :
    traceRegularization τ x ≤ τ x := by
  refine traceRegularization_le_iff.2 fun e _ he₁ ↦ ?_
  have h := hτ.map_star_mul_star_mul_self_mul_le (CFC.sqrt x) he₁
  rwa [(CFC.sqrt_nonneg x).isSelfAdjoint.star_eq, CFC.sqrt_mul_sqrt_self x hx] at h

/-- **Lower semicontinuity of the regularization** on `B₊`, as a supremum of maps that are
continuous on `B₊`. -/
theorem lowerSemicontinuousOn_traceRegularization (hτ : IsTrace τ) :
    LowerSemicontinuousOn (traceRegularization τ) {x | 0 ≤ x} :=
  lowerSemicontinuousOn_biSup fun _ he ↦ ContinuousOn.lowerSemicontinuousOn fun _ _ ↦
    hτ.tendsto_map_star_mul_mul he.1 self_mem_nhdsWithin nhdsWithin_le_nhds

/-- **The regularization as a limit.** Along an increasing approximate unit of `B` lying in `𝔫_τ`,
`τ(f⋆xf) → τ'(x)` for every `x ∈ B₊`. -/
theorem tendsto_traceRegularization (hτ : IsTrace τ) {l : Filter B}
    (hl : l.IsIncreasingApproximateUnit) (hlτ : ∀ᶠ f in l, f ∈ sqIntegrable τ) {x : B}
    (hx : 0 ≤ x) :
    Tendsto (fun f ↦ τ (star f * x * f)) l (𝓝 (traceRegularization τ x)) := by
  set s := CFC.sqrt x
  have hs : star s = s := (CFC.sqrt_nonneg x).isSelfAdjoint.star_eq
  have hss : s * s = x := CFC.sqrt_mul_sqrt_self x hx
  refine tendsto_order.2 ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · -- A compression `τ(d⋆xd)` above `b` is a limit of the minorants `τ(d⋆s(ff⋆)sd) ≤ τ(f⋆xf)`.
    obtain ⟨d, hd, hd₁, hb⟩ := lt_traceRegularization_iff.1 hb
    have hlim := hτ.tendsto_map_star_mul_mul hd
      (Eventually.of_forall fun f ↦ star_mul_self_nonneg (star f * s))
      (by simpa [hs, hss] using (hl.tendsto_star_mul s).star.mul (hl.tendsto_star_mul s))
    filter_upwards [hlim.eventually (lt_mem_nhds hb)] with f hf
    exact hf.trans_le (by
      simpa [hs, hss] using hτ.map_star_mul_star_mul_mul_le f s hd₁)
  · filter_upwards [hlτ, hl.eventually_norm] with f hf hf₁
    exact (map_star_mul_mul_le_traceRegularization hf hf₁ x).trans_lt hb

/-- **Maximality of the regularization.** For a densely defined trace `τ`, every map `σ` that is
lower semicontinuous on `B₊` and lies below `τ` there lies below `τ'`
(Thomsen [WTK], Proposition 4.12 (b)). -/
theorem le_traceRegularization (hτ : IsTrace τ) (hd : IsDenselyDefined τ) {σ : B → ℝ≥0∞}
    (hσ : LowerSemicontinuousOn σ {x | 0 ≤ x}) (hστ : ∀ x : B, 0 ≤ x → σ x ≤ τ x) {x : B}
    (hx : 0 ≤ x) : σ x ≤ traceRegularization τ x := by
  obtain ⟨l, hl, hlτ⟩ :=
    hτ.exists_isIncreasingApproximateUnit (hτ.dense_sqIntegrable_of_isDenselyDefined hd)
  have := hl.neBot
  -- The positive compressions `f⋆xf` tend to `x`, and `σ(f⋆xf) ≤ τ(f⋆xf) ≤ τ'(x)`.
  have hv : Tendsto (fun f ↦ star f * x * f) l (𝓝[{x | 0 ≤ x}] x) :=
    tendsto_nhdsWithin_iff.2 ⟨hl.tendsto_star_mul_mul x,
      Eventually.of_forall fun f ↦ star_left_conjugate_nonneg hx f⟩
  refine le_of_forall_lt fun b hb ↦ ?_
  obtain ⟨f, hf, hfτ, hf₁⟩ := ((hv.eventually (hσ x hx b hb)).and
    (hlτ.and hl.eventually_norm)).exists
  exact hf.trans_le ((hστ _ (star_left_conjugate_nonneg hx f)).trans
    (map_star_mul_mul_le_traceRegularization hfτ hf₁ x))

/-- **The regularization is a trace** when `τ` is densely defined (Thomsen [WTK],
Proposition 4.12). -/
theorem isTrace_traceRegularization (hτ : IsTrace τ) (hd : IsDenselyDefined τ) :
    IsTrace (traceRegularization τ) := by
  obtain ⟨l, hl, hlτ⟩ :=
    hτ.exists_isIncreasingApproximateUnit (hτ.dense_sqIntegrable_of_isDenselyDefined hd)
  have := hl.neBot
  -- `τ'(a⋆a) ≤ τ'(aa⋆)`: compressions of `a⋆a` are limits of compressions of `a⋆ff⋆a`, which the
  -- trace identity bounds by compressions of `aa⋆` by `f`.
  have key (a : B) : traceRegularization τ (star a * a) ≤ traceRegularization τ (a * star a) := by
    refine traceRegularization_le_iff.2 fun e he he₁ ↦ le_of_tendsto
      (hτ.tendsto_map_star_mul_mul he
        (Eventually.of_forall fun f ↦ star_mul_self_nonneg (star f * a))
        ((hl.tendsto_star_mul a).star.mul (hl.tendsto_star_mul a))) ?_
    filter_upwards [hlτ, hl.eventually_norm] with f hf hf₁
    exact (hτ.map_star_mul_star_mul_mul_le f a he₁).trans
      (map_star_mul_mul_le_traceRegularization hf hf₁ _)
  refine ⟨fun x y hx hy ↦ ?_, fun c x hx ↦ ?_, fun a ↦ ?_⟩
  · refine tendsto_nhds_unique (hτ.tendsto_traceRegularization hl hlτ (add_nonneg hx hy))
      (((hτ.tendsto_traceRegularization hl hlτ hx).add
        (hτ.tendsto_traceRegularization hl hlτ hy)).congr fun f ↦ ?_)
    rw [← hτ.map_add_of_nonneg (star_left_conjugate_nonneg hx f)
      (star_left_conjugate_nonneg hy f), mul_add, add_mul]
  · simp only [traceRegularization_def, ENNReal.mul_iSup, mul_smul_comm, smul_mul_assoc,
      hτ.map_nnreal_smul_of_nonneg c (star_left_conjugate_nonneg hx _)]
  · refine le_antisymm (key a) ?_
    simpa using key (star a)

/-- The regularization of a densely defined trace is densely defined, since it lies below `τ`. -/
theorem isDenselyDefined_traceRegularization (hτ : IsTrace τ) (hd : IsDenselyDefined τ) :
    IsDenselyDefined (traceRegularization τ) :=
  hd.mono fun _ hx ↦ mem_finitePart.2
    ⟨(mem_finitePart.1 hx).1, (hτ.traceRegularization_le (mem_finitePart.1 hx).1).trans_lt
      (mem_finitePart.1 hx).2⟩

/-- A densely defined trace agrees with its regularization on `B₊` if and only if it is lower
semicontinuous (Thomsen [WTK], Proposition 4.12). -/
theorem traceRegularization_eq_iff (hτ : IsTrace τ) (hd : IsDenselyDefined τ) :
    (∀ x : B, 0 ≤ x → traceRegularization τ x = τ x) ↔ LowerSemicontinuousOn τ {x | 0 ≤ x} := by
  refine ⟨fun h x hx ↦ ?_, fun hσ x hx ↦ le_antisymm (hτ.traceRegularization_le hx)
    (hτ.le_traceRegularization hd hσ (fun _ _ ↦ le_rfl) hx)⟩
  exact (hτ.lowerSemicontinuousOn_traceRegularization x hx).congr_of_eventuallyEq hx
    (eventually_nhdsWithin_of_forall fun y hy ↦ by simp [h y hy])

/-- **The lower semicontinuous regularization** (Thomsen [WTK], Proposition 4.12). A densely
defined trace `τ` has a densely defined lower semicontinuous trace `τ' ≤ τ` that dominates every
map that is lower semicontinuous on `B₊` and lies below `τ` there; it is
`TauCeti.traceRegularization τ`. -/
theorem exists_lowerSemicontinuous_regularization (hτ : IsTrace τ) (hd : IsDenselyDefined τ) :
    ∃ τ' : B → ℝ≥0∞, IsTrace τ' ∧ LowerSemicontinuousOn τ' {x | 0 ≤ x} ∧
      IsDenselyDefined τ' ∧ (∀ x : B, 0 ≤ x → τ' x ≤ τ x) ∧
      ∀ σ : B → ℝ≥0∞, LowerSemicontinuousOn σ {x | 0 ≤ x} → (∀ x : B, 0 ≤ x → σ x ≤ τ x) →
        ∀ x : B, 0 ≤ x → σ x ≤ τ' x :=
  ⟨traceRegularization τ, hτ.isTrace_traceRegularization hd,
    hτ.lowerSemicontinuousOn_traceRegularization, hτ.isDenselyDefined_traceRegularization hd,
    fun _ ↦ hτ.traceRegularization_le, fun _ hσ hστ _ ↦ hτ.le_traceRegularization hd hσ hστ⟩

end IsTrace

end TauCeti
