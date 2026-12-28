/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Analysis.Asymptotics.Fourier.Endpoint
import TauCeti.Analysis.Asymptotics.Fourier.Watson
import TauCeti.Analysis.Asymptotics.Lemmas
import TauCeti.Analysis.Calculus.ContDiff.ClosedInterval
import TauCeti.Analysis.Calculus.IteratedDeriv.Within
import TauCeti.MeasureTheory.Integral.IntervalIntegral.PowerBounds

/-!
# Fourier integrals over a finite interval with an algebraic singularity at one end

Let `q` be smooth on `(0, b)`, with an expansion `q(t) ∼ ∑ c_s t^{α_s - 1}` as `t → 0+` that may
be differentiated termwise, where `Re α_s > 0`, and suppose that every derivative of `q` has a limit
at `b`, say `q^{(s)}(t) → L_s` as `t → b-`. Then both ends contribute to the Fourier integral: for
all `N` and `M`, as `x → +∞`,

`∫₀^b e^{ixt} q(t) dt = ∑_{s<N} e^{iπα_s/2} Γ(α_s) c_s x^{-α_s} - e^{ixb} ∑_{s<M} L_s (i/x)^{s+1}`
`  + O(x^{-Re α_N}) + O(x^{-M-1})`

(`Asymptotics.isBigO_integral_cexp_mul_sub_sum_add_sum`). The terms at `0` are those of the Fourier
analogue of Watson's lemma, DLMF 2.3.20 (`Asymptotics.hasAsymptoticExpansion_fourier`), and the
terms at `b` are those of the endpoint expansion DLMF 2.3.4
(`Asymptotics.isBigO_integral_cexp_smul_sub_sum`).

## Implementation notes

A smooth cutoff splits `q` into a function that is smooth on `(0, ∞)`, agrees with `q` near `0` and
vanishes near `b`, and one that vanishes near `0` and has the derivatives of `q` at `b`. The two
theorems above apply to the two parts.

## References

* [DLMF] *NIST Digital Library of Mathematical Functions*, §2.3(i) and §2.3(iv),
  <https://dlmf.nist.gov/2.3>.
* F. W. J. Olver, *Asymptotics and Special Functions*, Academic Press, 1974, Chapter 3, §§12–13.
-/

public section

noncomputable section

open Complex Filter Finset MeasureTheory Set intervalIntegral
open scoped ContDiff Real Topology

namespace Asymptotics

/-- A smooth function on `(0, b)` agrees near `0` with a smooth function on `(0, ∞)` that vanishes
beyond `2b/3`. -/
private theorem exists_contDiffOn_Ioi_eqOn {q : ℝ → ℂ} {b : ℝ} (hb : 0 < b)
    (hq : ContDiffOn ℝ ∞ q (Ioo 0 b)) :
    ∃ g : ℝ → ℂ, ContDiffOn ℝ ∞ g (Ioi 0) ∧ EqOn g q (Ioo 0 (b / 3)) ∧
      ∀ t, 2 * b / 3 < t → g t = 0 := by
  set χ : ℝ → ℝ := fun t => Real.smoothTransition (2 - 3 * t / b)
  have hχ : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp
    (contDiff_const.sub ((contDiff_const.mul contDiff_id).div_const b))
  have hχ0 : ∀ t, 2 * b / 3 < t → χ t = 0 := fun t ht => by
    refine Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 ((le_div_iff₀ hb).2 ?_))
    linarith
  have hχ1 : ∀ t, t < b / 3 → χ t = 1 := fun t ht => by
    have h : 3 * t / b ≤ 1 := (div_le_one hb).2 (by linarith)
    exact Real.smoothTransition.one_of_one_le (by linarith)
  refine ⟨fun t => (χ t : ℂ) * q t, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · replace ht : 0 < t := ht
    rcases lt_or_ge t b with htb | htb
    · have h1 : ContDiffAt ℝ ∞ (fun t => (χ t : ℂ)) t := (ofRealCLM.contDiff.comp hχ).contDiffAt
      exact (h1.mul (hq.contDiffAt (Ioo_mem_nhds ht htb))).contDiffWithinAt
    · have h0 : (fun t => (χ t : ℂ) * q t) =ᶠ[𝓝 t] fun _ => 0 := by
        filter_upwards [Ioi_mem_nhds (show 2 * b / 3 < t by linarith)] with s hs
        rw [hχ0 s hs, ofReal_zero, zero_mul]
      exact (contDiffAt_const.congr_of_eventuallyEq h0).contDiffWithinAt
  · beta_reduce
    rw [hχ1 t ht.2, ofReal_one, one_mul]
  · beta_reduce
    rw [hχ0 t ht, ofReal_zero, zero_mul]

/-- The Fourier analogue of Watson's lemma for an amplitude on `(0, ∞)` that vanishes beyond `b`,
together with the integrability of the amplitude. -/
private theorem intervalIntegrable_and_hasAsymptoticExpansion_of_eq_zero {g : ℝ → ℂ}
    {α c : ℕ → ℂ} {b : ℝ} (hb : 0 < b) (hα : ∀ s, 0 < (α s).re) (hg : ContDiffOn ℝ ∞ g (Ioi 0))
    (hexp : ∀ k N, (fun t : ℝ => iteratedDerivWithin k g (Ioi 0) t -
        ∑ s ∈ range N, c s * (descPochhammer ℂ k).eval (α s - 1) * (t : ℂ) ^ (α s - 1 - k))
      =O[𝓝[>] 0] fun t => t ^ ((α N).re - 1 - k))
    (hg0 : ∀ t, b < t → g t = 0) :
    IntervalIntegrable g volume 0 b ∧
      HasAsymptoticExpansion atTop (fun s (x : ℝ) => (x : ℂ) ^ (-α s))
        (fun s => cexp (π * I * α s / 2) * Gamma (α s) * c s)
        fun x => ∫ t in (0 : ℝ)..b, cexp (((x * t : ℝ) : ℂ) * I) * g t := by
  have hint : IntervalIntegrable g volume 0 b := by
    have h0 : g =O[𝓝[>] 0] fun t => t ^ ((α 0).re - 1) := by simpa using hexp 0 0
    have h1 : g =O[𝓟 (Ioc 0 b)] fun t => t ^ ((α 0).re - 1) :=
      h0.isBigO_principal_Ioc_of_continuousOn (hg.continuousOn.mono Ioc_subset_Ioi_self)
        (fun t ht => (Real.continuousAt_rpow_const t _ (Or.inl ht.1.ne')).continuousWithinAt)
        fun t ht => (norm_pos_iff.2 (Real.rpow_pos_of_pos ht.1 _).ne').ne'
    obtain ⟨C, hC⟩ := isBigO_principal.1 h1
    refine TauCeti.intervalIntegral.intervalIntegrable_of_norm_le_mul_sub_rpow_right (K := C)
      (u := (α 0).re - 1) (by linarith [hα 0]) hb.le
      ((hg.continuousOn.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => ?_)
    have h := hC t ht
    rw [Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _)] at h
    rwa [sub_zero]
  refine ⟨hint, hasAsymptoticExpansion_fourier hα hg hexp (fun k => ⟨0, fun ε hε => ⟨b, ?_⟩⟩)
    (Eventually.of_forall fun x => ?_)⟩
  · -- Beyond `b` every derivative vanishes.
    intro x _ T hT T' hT'
    have h : ∫ t in T..T', cexp (((x * t : ℝ) : ℂ) * I) * iteratedDerivWithin k g (Ioi 0) t =
        ∫ _t in T..T', (0 : ℂ) :=
      intervalIntegral.integral_congr_Ioo_of_le hT' fun t ht => by
        rw [TauCeti.iteratedDerivWithin_eq_zero_of_lt hg0 k (Ioi 0) (lt_of_le_of_lt hT ht.1),
          mul_zero]
    rw [h, intervalIntegral.integral_zero, norm_zero]
    exact hε.le
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop b] with T hT
    have hz : EqOn (fun _ => (0 : ℂ)) (fun t : ℝ => cexp (((x * t : ℝ) : ℂ) * I) * g t)
        (Ioo b T) := fun t ht => by
      beta_reduce
      rw [hg0 t ht.1, mul_zero]
    have h1 : IntervalIntegrable (fun t : ℝ => cexp (((x * t : ℝ) : ℂ) * I) * g t) volume 0 b :=
      hint.continuousOn_mul
        (by fun_prop : Continuous fun t : ℝ => cexp (((x * t : ℝ) : ℂ) * I)).continuousOn
    have h2 : IntervalIntegrable (fun t : ℝ => cexp (((x * t : ℝ) : ℂ) * I) * g t) volume b T :=
      (intervalIntegrable_const (c := (0 : ℂ))).congr_uIoo (by rwa [uIoo_of_le hT])
    rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2,
      ← intervalIntegral.integral_congr_Ioo_of_le hT hz, intervalIntegral.integral_zero, add_zero]

/-- The part of the amplitude supported away from `0`. Let `J` be a family of successive
derivatives, continuous on `[c, b]`, with `J_s(c) = 0` for all `s`. Then
`∫_c^b e^{ixt} J₀(t) dt + e^{ixb} ∑_{s<M} J_s(b) (i/x)^{s+1} = O(x^{-M-1})`. -/
private theorem isBigO_integral_cexp_mul_add_sum_of_eq_zero {J : ℕ → ℝ → ℂ} {c b : ℝ}
    (hcb : c < b) (hJc : ∀ j, ContinuousOn (J j) (Icc c b))
    (hJd : ∀ j, ∀ t ∈ Ioo c b, HasDerivAt (J j) (J (j + 1) t) t) (hJ0 : ∀ j, J j c = 0) (M : ℕ) :
    (fun x : ℝ => (∫ t in c..b, cexp (((x * t : ℝ) : ℂ) * I) * J 0 t) +
        cexp (((x * b : ℝ) : ℂ) * I) * ∑ s ∈ range M, J s b * (I / x) ^ (s + 1))
      =O[atTop] fun x : ℝ => x⁻¹ ^ (M + 1) := by
  have hC : ContDiffOn ℝ (M + 1 : ℕ) (J 0) (Icc c b) :=
    TauCeti.contDiffOn_Icc_of_continuous_jet (J := J) (fun _ _ => rfl) (fun j _ => hJc j)
      fun j _ => hJd j
  have hder : ∀ s < M, ∀ t ∈ Icc c b, iteratedDerivWithin s (J 0) (Icc c b) t = J s t :=
    fun s hs t ht => TauCeti.eqOn_iteratedDerivWithin_Icc_of_continuous_jet hcb (n := M) (J := J)
      (fun _ _ => rfl) (fun j _ => hJc j) (fun j _ => hJd j) hs.le ht
  refine (isBigO_integral_cexp_smul_sub_sum hcb.le hC).congr_left fun x => ?_
  simp only [smul_eq_mul]
  rw [sub_eq_add_neg]
  congr 1
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [hder s (Finset.mem_range.1 hs) c (left_mem_Icc.2 hcb.le),
    hder s (Finset.mem_range.1 hs) b (right_mem_Icc.2 hcb.le), hJ0]
  ring

/-- The splitting of the amplitude. If `q` is smooth on `(0, b)` with derivatives tending to `L_s`
at `b`, there are a function `g`, smooth on `(0, ∞)`, equal to `q` near `0` and zero beyond some
`b' < b`, and a family `J` of successive derivatives on some `[c, b]`, `c > 0`, with `J_s(c) = 0`,
`J_s(b) = L_s` and `q = g + J₀` on `(0, b)`, where `J₀ = 0` on `(0, c)`. -/
private theorem exists_split {q : ℝ → ℂ} {L : ℕ → ℂ} {b : ℝ} (hb : 0 < b)
    (hq : ContDiffOn ℝ ∞ q (Ioo 0 b))
    (hL : ∀ s, Tendsto (iteratedDerivWithin s q (Ioo 0 b)) (𝓝[<] b) (𝓝 (L s))) :
    ∃ (g : ℝ → ℂ) (J : ℕ → ℝ → ℂ) (c : ℝ), 0 < c ∧ c < b ∧ ContDiffOn ℝ ∞ g (Ioi 0) ∧
      (∀ k, ∀ᶠ t in 𝓝[>] 0, iteratedDerivWithin k g (Ioi 0) t =
        iteratedDerivWithin k q (Ioo 0 b) t) ∧
      (∀ t, b < t → g t = 0) ∧ (∀ j, ContinuousOn (J j) (Icc c b)) ∧
      (∀ j, ∀ t ∈ Ioo c b, HasDerivAt (J j) (J (j + 1) t) t) ∧ (∀ j, J j c = 0) ∧
      (∀ j, J j b = L j) ∧ (∀ t ∈ Ioo 0 b, q t = g t + J 0 t) ∧ ∀ t ∈ Ioo 0 c, J 0 t = 0 := by
  obtain ⟨g, hg, hgq, hg0⟩ := exists_contDiffOn_Ioi_eqOn hb hq
  -- Near `0` the derivatives of `g` and `q` agree.
  have hgk : ∀ k, ∀ t ∈ Ioo 0 (b / 3), iteratedDerivWithin k g (Ioi 0) t =
      iteratedDerivWithin k q (Ioo 0 b) t := fun k t ht => by
    have htb : t ∈ Ioo 0 b := ⟨ht.1, by linarith [ht.2]⟩
    rw [iteratedDerivWithin_of_isOpen isOpen_Ioi (mem_Ioi.2 ht.1),
      iteratedDerivWithin_of_isOpen isOpen_Ioo htb]
    refine Filter.EventuallyEq.iteratedDeriv_eq k ?_
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    exact hgq hs
  set J : ℕ → ℝ → ℂ := fun j t => Function.update (iteratedDerivWithin j q (Ioo 0 b)) b (L j) t -
    iteratedDerivWithin j g (Ioi 0) t with hJ
  have hJne : ∀ j t, t ≠ b → J j t = iteratedDerivWithin j q (Ioo 0 b) t -
      iteratedDerivWithin j g (Ioi 0) t := fun j t ht => by
    simp only [hJ, Function.update_of_ne ht]
  have hJ0 : ∀ j, ∀ t ∈ Ioo 0 (b / 3), J j t = 0 := fun j t ht => by
    rw [hJne j t (by linarith [ht.2] : t < b).ne, hgk j t ht, sub_self]
  refine ⟨g, J, b / 4, by linarith, by linarith, hg, fun k => ?_, fun t ht => hg0 t (by linarith),
    fun j => ?_, fun j t ht => ?_, fun j => hJ0 j (b / 4) ⟨by linarith, by linarith⟩, fun j => ?_,
    fun t ht => ?_, fun t ht => hJ0 0 t ⟨ht.1, by linarith [ht.2]⟩⟩
  · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < b / 3 by linarith)] with t ht
    exact hgk k t ht
  · have hsub : Icc (b / 4) b \ {b} ⊆ Ioo 0 b := fun t ht =>
      ⟨by linarith [ht.1.1], lt_of_le_of_ne ht.1.2 ht.2⟩
    have h1 : ContinuousOn (Function.update (iteratedDerivWithin j q (Ioo 0 b)) b (L j))
        (Icc (b / 4) b) :=
      continuousOn_update_iff.2 ⟨(hq.continuousOn_iteratedDerivWithin (by exact_mod_cast le_top)
        isOpen_Ioo.uniqueDiffOn).mono hsub,
        fun _ => (hL j).mono_left (nhdsWithin_mono b fun t ht => (hsub ht).2)⟩
    have h2 : ContinuousOn (iteratedDerivWithin j g (Ioi 0)) (Icc (b / 4) b) :=
      (hg.continuousOn_iteratedDerivWithin (by exact_mod_cast le_top) (uniqueDiffOn_Ioi 0)).mono
        fun t ht => lt_of_lt_of_le (by linarith) ht.1
    exact h1.sub h2
  · have ht0 : 0 < t := by linarith [ht.1]
    have h1 := hq.hasDerivAt_iteratedDerivWithin (k := j)
      (by exact_mod_cast ENat.natCast_lt_top j) (Ioo_mem_nhds ht0 ht.2)
    have h2 := hg.hasDerivAt_iteratedDerivWithin (k := j)
      (by exact_mod_cast ENat.natCast_lt_top j) (Ioi_mem_nhds ht0)
    rw [hJne (j + 1) t ht.2.ne]
    refine (h1.sub h2).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds ht.2] with s hs
    exact hJne j s (ne_of_lt hs)
  · simp only [hJ, Function.update_self]
    rw [TauCeti.iteratedDerivWithin_eq_zero_of_lt hg0 j (Ioi 0) (by linarith), sub_zero]
  · rw [hJne 0 t ht.2.ne, iteratedDerivWithin_zero, iteratedDerivWithin_zero, add_sub_cancel]

/-- If `q = g + h` on `(0, b)` and `h = 0` on `(0, d)`, the Fourier integral of `q` over `(0, b)` is
the sum of that of `g` over `(0, b)` and that of `h` over `(d, b)`. -/
private theorem integral_cexp_mul_eq_add {q g h : ℝ → ℂ} {b d : ℝ} (hd0 : 0 < d) (hdb : d < b)
    (hgi : IntervalIntegrable g volume 0 b) (hh : ContinuousOn h (Icc d b))
    (hq : ∀ t ∈ Ioo 0 b, q t = g t + h t) (hz : ∀ t ∈ Ioo 0 d, h t = 0) (x : ℝ) :
    ∫ t in (0 : ℝ)..b, cexp (((x * t : ℝ) : ℂ) * I) * q t =
      (∫ t in (0 : ℝ)..b, cexp (((x * t : ℝ) : ℂ) * I) * g t) +
        ∫ t in d..b, cexp (((x * t : ℝ) : ℂ) * I) * h t := by
  have he : Continuous fun t : ℝ => cexp (((x * t : ℝ) : ℂ) * I) := by fun_prop
  have hz' : EqOn (fun _ => (0 : ℂ)) (fun t : ℝ => cexp (((x * t : ℝ) : ℂ) * I) * h t)
      (Ioo 0 d) := fun t ht => by
    beta_reduce
    rw [hz t ht, mul_zero]
  have h1 : IntervalIntegrable (fun t : ℝ => cexp (((x * t : ℝ) : ℂ) * I) * h t) volume 0 d :=
    (intervalIntegrable_const (c := (0 : ℂ))).congr_uIoo (by rwa [uIoo_of_le hd0.le])
  have h2 : IntervalIntegrable (fun t : ℝ => cexp (((x * t : ℝ) : ℂ) * I) * h t) volume d b :=
    (he.continuousOn.mul hh).intervalIntegrable_of_Icc hdb.le
  have h3 : ∫ t in (0 : ℝ)..b, cexp (((x * t : ℝ) : ℂ) * I) * h t =
      ∫ t in d..b, cexp (((x * t : ℝ) : ℂ) * I) * h t := by
    rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2,
      ← intervalIntegral.integral_congr_Ioo_of_le hd0.le hz', intervalIntegral.integral_zero,
      zero_add]
  rw [← h3, ← intervalIntegral.integral_add (hgi.continuousOn_mul he.continuousOn) (h1.trans h2)]
  refine intervalIntegral.integral_congr_Ioo_of_le (hd0.trans hdb).le fun t ht => ?_
  rw [hq t ht, mul_add]

/-- **Fourier integrals over `(0, b)` with an algebraic singularity at `0`.** Let `Re α_s > 0`
for all `s`, and let `q` be smooth on `(0, b)` with, for all `k` and `N`,
`q^{(k)}(t) - ∑_{s<N} c_s (α_s - 1)⋯(α_s - k) t^{α_s - 1 - k} = O(t^{Re α_N - 1 - k})` as `t → 0+`,
and `q^{(k)}(t) → L_k` as `t → b-`, the derivatives taken within `(0, b)`. Then for all `N` and
`M`, as `x → +∞`,

`∫₀^b e^{ixt} q(t) dt - ∑_{s<N} e^{iπα_s/2} Γ(α_s) c_s x^{-α_s} + e^{ixb} ∑_{s<M} L_s (i/x)^{s+1}`
`  = O(x^{-Re α_N}) + O(x^{-M-1})`. -/
theorem isBigO_integral_cexp_mul_sub_sum_add_sum {q : ℝ → ℂ} {α c L : ℕ → ℂ} {b : ℝ} (hb : 0 < b)
    (hα : ∀ s, 0 < (α s).re) (hq : ContDiffOn ℝ ∞ q (Ioo 0 b))
    (hexp : ∀ k N, (fun t : ℝ => iteratedDerivWithin k q (Ioo 0 b) t -
        ∑ s ∈ range N, c s * (descPochhammer ℂ k).eval (α s - 1) * (t : ℂ) ^ (α s - 1 - k))
      =O[𝓝[>] 0] fun t => t ^ ((α N).re - 1 - k))
    (hL : ∀ k, Tendsto (iteratedDerivWithin k q (Ioo 0 b)) (𝓝[<] b) (𝓝 (L k))) (N M : ℕ) :
    (fun x : ℝ => (∫ t in (0 : ℝ)..b, cexp (((x * t : ℝ) : ℂ) * I) * q t) -
        ∑ s ∈ range N, (x : ℂ) ^ (-α s) * (cexp (π * I * α s / 2) * Gamma (α s) * c s) +
        cexp (((x * b : ℝ) : ℂ) * I) * ∑ s ∈ range M, L s * (I / x) ^ (s + 1))
      =O[atTop] fun x : ℝ => x ^ (-(α N).re) + x ^ (-((M : ℝ) + 1)) := by
  obtain ⟨g, J, d, hd0, hdb, hg, hgq, hg0, hJc, hJd, hJ0, hJb, hsplit, hJz⟩ := exists_split hb hq hL
  obtain ⟨hgi, hgE⟩ := intervalIntegrable_and_hasAsymptoticExpansion_of_eq_zero hb hα hg
    (fun k N => (hexp k N).congr' ((hgq k).mono fun t ht => by beta_reduce; rw [ht])
      EventuallyEq.rfl) hg0
  have hJE := isBigO_integral_cexp_mul_add_sum_of_eq_zero hdb hJc hJd hJ0 M
  have hadd := integral_cexp_mul_eq_add hd0 hdb hgi (hJc 0) hsplit hJz
  have hpos : ∀ᶠ x : ℝ in atTop, 0 < x := eventually_gt_atTop 0
  have h1 : (fun x : ℝ => (∫ t in (0 : ℝ)..b, cexp (((x * t : ℝ) : ℂ) * I) * g t) -
      ∑ s ∈ range N, (x : ℂ) ^ (-α s) • (cexp (π * I * α s / 2) * Gamma (α s) * c s))
      =O[atTop] fun x : ℝ => x ^ (-(α N).re) + x ^ (-((M : ℝ) + 1)) := by
    refine (hgE.isBigO N).trans (IsBigO.of_bound 1 ?_)
    filter_upwards [hpos] with x hx
    have h2 := Real.rpow_nonneg hx.le (-(α N).re)
    have h3 := Real.rpow_nonneg hx.le (-((M : ℝ) + 1))
    rw [norm_cpow_eq_rpow_re_of_pos hx, neg_re, one_mul, Real.norm_of_nonneg (add_nonneg h2 h3)]
    linarith
  have h2 : (fun x : ℝ => (∫ t in d..b, cexp (((x * t : ℝ) : ℂ) * I) * J 0 t) +
      cexp (((x * b : ℝ) : ℂ) * I) * ∑ s ∈ range M, J s b * (I / x) ^ (s + 1))
      =O[atTop] fun x : ℝ => x ^ (-(α N).re) + x ^ (-((M : ℝ) + 1)) := by
    refine hJE.trans (IsBigO.of_bound 1 ?_)
    filter_upwards [hpos] with x hx
    have h2 := Real.rpow_nonneg hx.le (-(α N).re)
    have h3 := Real.rpow_nonneg hx.le (-((M : ℝ) + 1))
    have h4 : x⁻¹ ^ (M + 1) = x ^ (-((M : ℝ) + 1)) := by
      rw [Real.rpow_neg hx.le, show (M : ℝ) + 1 = ((M + 1 : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_natCast, inv_pow]
    rw [h4, one_mul, Real.norm_of_nonneg h3, Real.norm_of_nonneg (add_nonneg h2 h3)]
    linarith
  refine (h1.add h2).congr_left fun x => ?_
  simp only [hadd x, hJb, smul_eq_mul]
  ring

end Asymptotics
