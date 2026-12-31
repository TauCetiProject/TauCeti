/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Trace.ClosedDomain
public import TauCeti.Analysis.CStarAlgebra.Trace.LowerSemicontinuous
public import TauCeti.Topology.Semicontinuity.Envelope
import TauCeti.Analysis.CStarAlgebra.ApproximateUnit.Basic
import TauCeti.Analysis.CStarAlgebra.ApproximateUnit.LeftIdeal
import TauCeti.Analysis.CStarAlgebra.Hereditary.Ideal
import TauCeti.Analysis.CStarAlgebra.Representation.VectorFunctional
import TauCeti.Analysis.CStarAlgebra.Trace.Combes
import TauCeti.Analysis.CStarAlgebra.Trace.GNS.Basic
import TauCeti.Topology.MetricSpace.Equicontinuity

/-!
# The lower semicontinuous regularization of a trace

Let `τ` be a trace on a C⋆-algebra `B` (`TauCeti.IsTrace`), possibly unbounded. Its lower
semicontinuous envelope on `B₊`, `τ_*(x) = lim inf τ(y)` for `y → x` in `B₊` (`Set.lowerEnvelope`),
is the largest lower semicontinuous function below `τ` on `B₊`. We show that `τ_*` is again a trace
(`TauCeti.IsTrace.lowerEnvelope`), so it is the largest lower semicontinuous trace below `τ`. It is
densely defined if `τ` is.

The proof uses that `τ_*` is the supremum of the positive functionals below `τ`
(`TauCeti.IsTrace.lowerEnvelope_eq_iSup`, a form of Combes's theorem) and computes it along an
approximate identity.

* For `s ∈ 𝔫_τ` with `‖s‖ ≤ 1`, the functional `x ↦ τ(s⋆xs)` is finite and positive, and lies below
  `τ` because `τ(z⋆z)`, for `z = x^{1/2}s`, equals `τ(zz⋆) = τ(x^{1/2}ss⋆x^{1/2})`. So
  `τ(s⋆xs) ≤ τ_*(x)`.
* The ideal `𝔫_τ` contains contractions `e` with `ez → z` for every `z` in its closure, the closed
  domain `I_τ` of `τ` (`TauCeti.IsTrace.closedDomain`). For `z ∈ I_τ`,
  `τ((ez)⋆(ez)) = τ(ezz⋆e⋆) ≤ τ_*(zz⋆)`, while every positive functional `ω ≤ τ` has
  `ω(z⋆z) = lim ω((ez)⋆(ez)) ≤ lim inf τ((ez)⋆(ez))`. Hence `τ_*(z⋆z) ≤ τ_*(zz⋆)`, which is the
  trace identity by symmetry, and `τ(exe⋆) → τ_*(x)` for `x ∈ I_τ ∩ B₊`, which gives additivity on
  `I_τ ∩ B₊`.
* On the positive elements of the open set `B ∖ I_τ`, `τ = ∞` and so `τ_* = ∞`.

On the compact operators, the trace equal to `Tr` on positive finite-rank operators and to `∞` on
the other positive operators has the usual trace as its regularization, and a Dixmier trace, which
vanishes on finite-rank operators, has regularization `0`.

## Main results

* `TauCeti.IsTrace.tendsto_map_mul_mul_star`: `τ(exe⋆) → τ_*(x)` along contractions `e ∈ 𝔫_τ` with
  `ex → x`.
* `TauCeti.IsTrace.lowerEnvelope`, `TauCeti.IsDenselyDefined.lowerEnvelope`: the lower
  semicontinuous envelope of a trace is a trace, densely defined if the given one is.
* `TauCeti.IsTrace.lowerEnvelope_eq_top`: `τ_* = ∞` outside the closed domain.
* `TauCeti.IsTrace.exists_lowerSemicontinuous_regularization`: there is a largest lower
  semicontinuous trace below a given trace.

## References

* Klaus Thomsen, *On weights, traces and K-theory*, arXiv:2211.03172, Proposition 4.12: the
  regularization of a densely defined trace, first for separable algebras, along a sequential
  approximate identity, and then by restriction to separable subalgebras. The argument here also
  computes the trace along an approximate identity, but uses functionals below the trace in place of
  the reduction to separable algebras.
-/

public section

open scoped ENNReal NNReal ComplexOrder InnerProductSpace
open Filter Topology

namespace TauCeti

variable {B : Type*} [NonUnitalCStarAlgebra B] [PartialOrder B] {τ : B → ℝ≥0∞}

/-- The lower semicontinuous envelope of a densely defined trace is densely defined. -/
protected theorem IsDenselyDefined.lowerEnvelope (hd : IsDenselyDefined τ) :
    IsDenselyDefined ({x : B | 0 ≤ x}.lowerEnvelope τ) :=
  isDenselyDefined_iff.2 <| (isDenselyDefined_iff.1 hd).trans <| closure_mono fun x hx ↦ by
    rw [mem_finitePart] at hx ⊢
    exact ⟨hx.1, (lowerEnvelope_le hx.1 (by isBoundedDefault)).trans_lt hx.2⟩

variable [StarOrderedRing B]

namespace IsTrace

/-- For `s ∈ 𝔫_τ` with `‖s‖ ≤ 1`, the positive functional `x ↦ τ(s⋆xs)` lies below `τ`, hence below
its lower semicontinuous envelope. -/
theorem map_star_mul_mul_le_lowerEnvelope (hτ : IsTrace τ) {s : B} (hs : s ∈ sqIntegrable τ)
    (hs₁ : ‖s‖ ≤ 1) (x : B) :
    τ (star s * x * s) ≤ {x : B | 0 ≤ x}.lowerEnvelope τ x := by
  by_cases hx : 0 ≤ x
  swap
  · -- Off the closed set `B₊` the envelope is `∞`, as the limes inferior along the zero filter.
    have hbot : 𝓝[{x : B | 0 ≤ x}] x = ⊥ :=
      (notMem_closure_iff_nhdsWithin_eq_bot).1
        (by rwa [(CStarAlgebra.isClosed_nonneg (A := B)).closure_eq])
    rw [Set.lowerEnvelope_def, hbot, liminf_bot]
    exact le_top
  lift s to hτ.sqIntegrableSubmodule using hτ.mem_sqIntegrableSubmodule.2 hs
  set ω := hτ.gnsNonUnitalStarAlgHom.vectorPositiveFunctional (hτ.toGNS s)
  -- For `z = y^{1/2}s`, `ω(y) = τ(z⋆z)`.
  have hz {y : B} (hy : 0 ≤ y) :
      star (CFC.sqrt y * (s : B)) * (CFC.sqrt y * s) = star (s : B) * y * s := by
    rw [star_mul, (CFC.sqrt_nonneg y).isSelfAdjoint.star_eq, mul_assoc,
      ← mul_assoc (CFC.sqrt y), CFC.sqrt_mul_sqrt_self y, mul_assoc]
  have hω {y : B} (hy : 0 ≤ y) : ENNReal.ofReal (ω y).re = τ (star (s : B) * y * s) := by
    have hmem : star (s : B) * (y * s) ∈ finitePart τ := by
      rw [← mul_assoc, ← hz hy]
      exact star_mul_self_mem_finitePart_iff.2 (hτ.mul_mem_sqIntegrable_left _ hs)
    simp only [ω, NonUnitalStarAlgHom.vectorPositiveFunctional_apply,
      gnsNonUnitalStarAlgHom_apply_toGNS, inner_toGNS, bitrace_apply]
    rw [hτ.linearMap_apply_of_mem_finitePart hmem, Complex.ofReal_re,
      ENNReal.ofReal_toReal (mem_finitePart.1 hmem).2.ne, mul_assoc]
  rw [← hω hx, hτ.lowerEnvelope_eq_iSup hx]
  refine le_iSup₂_of_le ω (fun y hy ↦ ?_) le_rfl
  rw [hω hy, ← hz hy]
  refine (hτ.map_star_mul_mul_le_right _ _).trans ?_
  rw [(CFC.sqrt_nonneg y).isSelfAdjoint.star_eq, CFC.sqrt_mul_sqrt_self y]
  refine mul_le_of_le_one_left' (ENNReal.coe_le_one_iff.2 ?_)
  rw [← NNReal.coe_le_one, coe_nnNorm, CStarRing.norm_self_mul_star]
  nlinarith [norm_nonneg (s : B)]

/-- One has `τ((ez)⋆(ez)) ≤ τ_*(zz⋆)` for contractions `e ∈ 𝔫_τ`. -/
private theorem map_star_mul_mul_mul_le (hτ : IsTrace τ) {e : B} (he : e ∈ sqIntegrable τ)
    (he₁ : ‖e‖ ≤ 1) (z : B) :
    τ (star (e * z) * (e * z)) ≤ {x : B | 0 ≤ x}.lowerEnvelope τ (z * star z) := by
  rw [hτ.map_star_mul_self]
  simpa [star_mul, mul_assoc] using hτ.map_star_mul_mul_le_lowerEnvelope
    (hτ.star_mem_sqIntegrable he) (by rwa [norm_star]) (z * star z)

/-- If `ez → z`, then `τ_*(z⋆z)` is at most every frequent upper bound of `τ((ez)⋆(ez))`. -/
private theorem lowerEnvelope_le_of_frequently_le (hτ : IsTrace τ) {l : Filter B} {z : B}
    (hz : Tendsto (· * z) l (𝓝 z)) {c : ℝ≥0∞} (hc : ∃ᶠ e in l, τ (star (e * z) * (e * z)) ≤ c) :
    {x : B | 0 ≤ x}.lowerEnvelope τ (star z * z) ≤ c := by
  rw [hτ.lowerEnvelope_eq_iSup (star_mul_self_nonneg z)]
  refine iSup₂_le fun ω hω ↦ ?_
  have h : Tendsto (fun e ↦ ENNReal.ofReal (ω (star (e * z) * (e * z))).re) l
      (𝓝 (ENNReal.ofReal (ω (star z * z)).re)) :=
    ENNReal.tendsto_ofReal <| (Complex.continuous_re.comp (map_continuous ω)).continuousAt.tendsto
      |>.comp (hz.star.mul hz)
  exact le_of_tendsto_of_frequently h (hc.mono fun i hi ↦ (hω _ (star_mul_self_nonneg _)).trans hi)

/-- The ideal `𝔫_τ` contains contractions `e` with `ez → z` for every `z` in the closed
domain. -/
private theorem exists_tendsto_mul_of_mem_closedDomain (hτ : IsTrace τ) :
    ∃ l : Filter B, l.NeBot ∧ (∀ᶠ e in l, e ∈ sqIntegrable τ) ∧ (∀ᶠ e in l, ‖e‖ ≤ 1) ∧
      ∀ z ∈ hτ.closedDomain, Tendsto (· * z) l (𝓝 z) := by
  obtain ⟨l, hl, hmem, -, hnorm, -, hleft⟩ :=
    hτ.sqIntegrableSubmodule.exists_rightApproximateUnit fun a _ hy ↦
      hτ.mem_sqIntegrableSubmodule.2
        (hτ.mul_mem_sqIntegrable_left a (hτ.mem_sqIntegrableSubmodule.1 hy))
  refine ⟨l, hl, hmem.mono fun e he ↦ hτ.mem_sqIntegrableSubmodule.1 he, hnorm, fun z hz ↦ ?_⟩
  refine tendsto_of_mem_closure_of_lipschitzWith (K := 1) (f := id) (s := sqIntegrable τ)
    (hnorm.mono fun e he ↦ LipschitzWith.of_dist_le_mul fun x y ↦ ?_) continuousWithinAt_id
    (fun y hy ↦ hleft y (hτ.mem_sqIntegrableSubmodule.2 hy)
      (hτ.mem_sqIntegrableSubmodule.2 (hτ.star_mem_sqIntegrable hy)))
    (hτ.coe_closedDomain_eq_closure_sqIntegrable ▸ hz)
  rw [dist_eq_norm, dist_eq_norm, ← mul_sub, NNReal.coe_one]
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right he (norm_nonneg _))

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
      refine hτ.lowerEnvelope_le_of_frequently_le (hleft z hz) (Eventually.frequently ?_)
      filter_upwards [hmem, hnorm] with e he he₁ using hτ.map_star_mul_mul_mul_le he he₁ z
    · rw [hτ.lowerEnvelope_eq_top
        (mt (TwoSidedIdeal.mul_star_self_mem_iff_of_isClosed _).1 hz)]
      exact le_top
  exact (h z).antisymm (by simpa using h (star z))

/-- **The envelope along an approximate identity.** If `e` runs through contractions in `𝔫_τ` such
that `ex → x`, for some `x ∈ B₊`, then `τ(exe⋆) → τ_*(x)`. -/
theorem tendsto_map_mul_mul_star (hτ : IsTrace τ) {l : Filter B}
    (hmem : ∀ᶠ e in l, e ∈ sqIntegrable τ) (hnorm : ∀ᶠ e in l, ‖e‖ ≤ 1) {x : B} (hx : 0 ≤ x)
    (h : Tendsto (· * x) l (𝓝 x)) :
    Tendsto (fun e ↦ τ (e * x * star e)) l (𝓝 ({x : B | 0 ≤ x}.lowerEnvelope τ x)) := by
  set z := CFC.sqrt x
  have hz : star z = z := (CFC.sqrt_nonneg x).isSelfAdjoint.star_eq
  have hzz : z * z = x := CFC.sqrt_mul_sqrt_self x
  have hsq : Tendsto (· * z) l (𝓝 z) :=
    CStarAlgebra.tendsto_mul_of_tendsto_mul_mul_star hnorm (by rwa [hz, hzz])
  -- `τ(exe⋆) = τ((ez)(ez)⋆) = τ((ez)⋆(ez))`
  have he (e : B) : τ (e * x * star e) = τ (star (e * z) * (e * z)) := by
    rw [hτ.map_star_mul_self, star_mul, hz, ← hzz]
    simp only [mul_assoc]
  simp only [he]
  refine tendsto_order.2 ⟨fun c hc ↦ ?_, fun c hc ↦ ?_⟩
  · by_contra h
    refine hc.not_ge ?_
    have h' := hτ.lowerEnvelope_le_of_frequently_le hsq
      ((not_eventually.1 h).mono fun e he ↦ not_lt.1 he)
    rwa [hz, hzz] at h'
  · filter_upwards [hmem, hnorm] with e he he₁
    refine (hτ.map_star_mul_mul_mul_le he he₁ z).trans_lt ?_
    rwa [hz, hzz]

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
        (h (smul_nonneg c.coe_nonneg hx) (I.smul_mem_of_isClosed ((c : ℝ) : ℂ) hxI))
        ((ENNReal.Tendsto.const_mul (h hx hxI) (.inr ENNReal.coe_ne_top)).congr fun e ↦ ?_)
      rw [mul_smul_comm, smul_mul_assoc,
        hτ.map_nnreal_smul_of_nonneg c (star_right_conjugate_nonneg hx e)]
    · rw [hτ.lowerEnvelope_eq_top hxI, ENNReal.mul_top (by simpa using hc),
        hτ.lowerEnvelope_eq_top]
      refine fun hcx ↦ hxI ?_
      have h := I.smul_mem_of_isClosed (((c : ℝ)⁻¹ : ℝ) : ℂ) hcx
      rwa [Complex.coe_smul, inv_smul_smul₀ (NNReal.coe_ne_zero.2 hc)] at h

/-- **Lower semicontinuous regularization.** For every trace `τ` there is a lower semicontinuous
trace `τ' ≤ τ` on `B₊` which dominates every lower semicontinuous function below `τ`, in particular
every such trace. It is densely defined if `τ` is. One can take
`τ' = {x : B | 0 ≤ x}.lowerEnvelope τ`, which equals `τ` on `B₊` iff `τ` is lower semicontinuous
(`TauCeti.eqOn_lowerEnvelope_iff`). -/
theorem exists_lowerSemicontinuous_regularization (hτ : IsTrace τ) :
    ∃ τ' : B → ℝ≥0∞, IsTrace τ' ∧ LowerSemicontinuousOn τ' {x | 0 ≤ x} ∧
      (IsDenselyDefined τ → IsDenselyDefined τ') ∧ (∀ x : B, 0 ≤ x → τ' x ≤ τ x) ∧
      ∀ σ : B → ℝ≥0∞, LowerSemicontinuousOn σ {x | 0 ≤ x} →
        (∀ x : B, 0 ≤ x → σ x ≤ τ x) → ∀ x : B, 0 ≤ x → σ x ≤ τ' x :=
  ⟨_, hτ.lowerEnvelope, lowerSemicontinuousOn_lowerEnvelope fun _ _ ↦ by isBoundedDefault,
    IsDenselyDefined.lowerEnvelope, fun _ hx ↦ lowerEnvelope_le hx (by isBoundedDefault),
    fun _ hlsc h ↦ hlsc.le_lowerEnvelope h⟩

end IsTrace

end TauCeti
