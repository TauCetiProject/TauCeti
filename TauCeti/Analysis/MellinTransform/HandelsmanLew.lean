/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.Analysis.Contour.Residue.Basic
public import TauCeti.Analysis.MellinTransform.Continued
import TauCeti.Analysis.MellinInversion
import TauCeti.Analysis.MellinTransform.Basic
import TauCeti.Analysis.MellinTransform.LineShift
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The Handelsman–Lew method (DLMF 2.5.29–2.5.36)

For `I(x) = ∫₀^∞ f(t) h(xt) dt`, the method of Handelsman and Lew splits `f` and `h` at `t = 1`
into the truncations (DLMF 2.5.21–2.5.24)

`f₁ = (Ioc 0 1).indicator f`, `f₂ = (Ioi 1).indicator f`, and likewise `h₁`, `h₂`,

so that `I = I₁₁ + I₁₂ + I₂₁ + I₂₂` with `I_{jk}(x) = ∫₀^∞ f_j(t) h_k(xt) dt` (DLMF 2.5.29–2.5.30)
for `x > 0`, and `I₂₁(x) = 0` for `x ≥ 1` (DLMF 2.5.31). Each truncation has a Mellin transform
converging on a half-plane (DLMF Table 2.5.1), so the pair `𝓜f_j(1 - z)`, `𝓜h_k(z)` converges
absolutely on a strip or half-plane `D_{jk}` (DLMF Table 2.5.2). The transforms of the truncations
are continued by the continued transforms `TauCeti.mellinContAtZero` and `TauCeti.mellinContAtTop`
with the complementary Mellin integral removed.

When `I_{jk}` is the Mellin inversion integral of a function `G` along a line `Re z = p`
(DLMF 2.5.33), for instance by the Parseval formula `TauCeti.integral_mul_comp_mul_eq_mellinInv`
with `G(z) = 𝓜f_j(1 - z) 𝓜h_k(z)` on that line for `p` in `D_{jk}`, and `G` continues to a
strip `p ≤ Re z ≤ q` with finitely many singularities and uniform decay (DLMF 2.5.34),
then shifting the line to `Re z = q` gives `I_{jk}(x) = -∑ Res(x^{-z} G(z)) + E_{jk}(x)` with
`E_{jk}(x) = o(x^{-q})` as `x → +∞` (DLMF 2.5.35–2.5.36), by the Riemann–Lebesgue lemma.

## Main results

* `TauCeti.integral_mul_comp_mul_eq_sum_indicator`: the splitting `I = ∑ I_{jk}` (DLMF
  2.5.29–2.5.30), for `x > 0` and `t ↦ f(t) h(xt)` integrable on `(0, ∞)`.
* `TauCeti.integral_indicator_Ioi_mul_indicator_Ioc_comp_mul_eq_zero`: `I₂₁(x) = 0` for `x ≥ 1`
  (DLMF 2.5.31).
* `TauCeti.mellinConvergent_indicator_Ioc_of_isBigO`,
  `TauCeti.mellinConvergent_indicator_Ioi_of_isBigO`: the half-planes of convergence of DLMF
  Table 2.5.1.
* `TauCeti.mellinConvergent_indicator_pairs`: absolute convergence of each pair
  `𝓜f_j(1 - z)`, `𝓜h_k(z)` on its domain `D_{jk}` of DLMF Table 2.5.2.
* `TauCeti.mellinContAtZero_indicator_Ioc`, `TauCeti.mellinContAtTop_indicator_Ioi`: the
  continued transforms of the truncations (DLMF 2.5.25, 2.5.27).
* `TauCeti.isLittleO_add_sum_residue_of_eventuallyEq_mellinInv`: the residue expansion with
  remainder `o(x^{-q})` for any function with the Mellin inversion representation 2.5.33, in
  particular for each `I_{jk}` (DLMF 2.5.35–2.5.36).

The decay hypotheses at `0+` and `+∞` are the bounds DLMF 2.5.19–2.5.20 together with the first
terms of the expansions 2.5.17–2.5.18 (`f = O(t^{Re α₀})` at `0+`, and `h = O(t^{-Re β₀})` at
`+∞` in the non-oscillatory case `κ = 0`).

The statements and proofs are adapted from B. Braams, `lean-DLMF`
(<https://github.com/bjbraams/lean-DLMF>), files
`DLMF/AsymptoticApproximations/Mellin/Transforms.lean` (`convolution_eq_sum_trunc`,
`integral_truncHigh_mul_truncLow`), `DLMF/AsymptoticApproximations/Mellin/Convolution.lean`
(`mellinConvergent_truncLow`, `mellinConvergent_truncHigh`, `mellinConvergent_pairs`) and
`DLMF/AsymptoticApproximations/Mellin/ContourAsymptotics.lean`
(`convolution_add_residues_isLittleO`), rebuilt on Tau Ceti's line shift
`TauCeti.mellinInv_eq_sum_residue_add` and Riemann–Lebesgue estimate
`TauCeti.mellinInv_isLittleO_atTop`.

## References

* [DLMF] *NIST Digital Library of Mathematical Functions*, §2.5(iii),
  <https://dlmf.nist.gov/2.5.iii>.
* R. A. Handelsman and J. S. Lew, Asymptotic expansion of Laplace transforms near the origin,
  *SIAM J. Math. Anal.* 1 (1970), 118–130.
* R. Wong, *Asymptotic Approximations of Integrals*, Academic Press, 1989, Chapter III.
-/

public section

noncomputable section

open Complex Filter Set MeasureTheory Asymptotics
open scoped Topology

namespace TauCeti

/-! ### The splitting of `I(x)` -/

section Splitting

variable {f h : ℝ → ℂ} {x : ℝ}

/-- A product of truncations `s.indicator f t * u.indicator h (x t)` is the integrand
`f(t) h(xt)` restricted to a measurable set, hence integrable with it. -/
private theorem integrableOn_indicator_mul_indicator_comp_mul
    (hI : IntegrableOn (fun t ↦ f t * h (x * t)) (Ioi 0)) {s u : Set ℝ} (hs : MeasurableSet s)
    (hu : MeasurableSet u) :
    IntegrableOn (fun t ↦ s.indicator f t * u.indicator h (x * t)) (Ioi 0) := by
  have heq : (fun t ↦ s.indicator f t * u.indicator h (x * t)) =
      (s ∩ (x * ·) ⁻¹' u).indicator fun t ↦ f t * h (x * t) := by
    funext t
    rw [inter_indicator_mul, ← indicator_comp_right, Function.comp_def]
  rw [heq]
  exact hI.indicator (hs.inter (hu.preimage (measurable_const_mul x)))

/-- For `t > 0`, `f(t)` splits as `f₁(t) + f₂(t)`. -/
private theorem indicator_Ioc_add_indicator_Ioi {g : ℝ → ℂ} {t : ℝ} (ht : 0 < t) :
    (Ioc 0 1).indicator g t + (Ioi 1).indicator g t = g t := by
  have hu := congrFun (indicator_union_of_disjoint (Ioc_disjoint_Ioi_same (a := (0 : ℝ))
    (b := 1)) g) t
  rw [Ioc_union_Ioi_eq_Ioi zero_le_one, indicator_of_mem (show t ∈ Ioi 0 from ht)] at hu
  exact hu.symm

/-- **DLMF 2.5.29–2.5.30.** For `x > 0`, with the truncations `f₁ = (Ioc 0 1).indicator f`,
`f₂ = (Ioi 1).indicator f` and likewise for `h`, the integral `I(x) = ∫₀^∞ f(t) h(xt) dt` splits
as `I₁₁(x) + I₁₂(x) + I₂₁(x) + I₂₂(x)` with `I_{jk}(x) = ∫₀^∞ f_j(t) h_k(xt) dt`, provided
`t ↦ f(t) h(xt)` is integrable on `(0, ∞)`. -/
theorem integral_mul_comp_mul_eq_sum_indicator (hx : 0 < x)
    (hI : IntegrableOn (fun t ↦ f t * h (x * t)) (Ioi 0)) :
    (∫ t in Ioi 0, f t * h (x * t)) =
      ((∫ t in Ioi 0, (Ioc 0 1).indicator f t * (Ioc 0 1).indicator h (x * t)) +
        ∫ t in Ioi 0, (Ioc 0 1).indicator f t * (Ioi 1).indicator h (x * t)) +
      ((∫ t in Ioi 0, (Ioi 1).indicator f t * (Ioc 0 1).indicator h (x * t)) +
        ∫ t in Ioi 0, (Ioi 1).indicator f t * (Ioi 1).indicator h (x * t)) := by
  have hint {s u : Set ℝ} (hs : MeasurableSet s) (hu : MeasurableSet u) :=
    integrableOn_indicator_mul_indicator_comp_mul hI hs hu
  rw [← integral_add (hint measurableSet_Ioc measurableSet_Ioc)
      (hint measurableSet_Ioc measurableSet_Ioi),
    ← integral_add (hint measurableSet_Ioi measurableSet_Ioc)
      (hint measurableSet_Ioi measurableSet_Ioi),
    ← integral_add]
  · refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    rw [← indicator_Ioc_add_indicator_Ioi (g := f) ht,
      ← indicator_Ioc_add_indicator_Ioi (g := h) (mul_pos hx ht)]
    ring
  · exact (hint measurableSet_Ioc measurableSet_Ioc).add (hint measurableSet_Ioc measurableSet_Ioi)
  · exact (hint measurableSet_Ioi measurableSet_Ioc).add (hint measurableSet_Ioi measurableSet_Ioi)

/-- **DLMF 2.5.31.** For `x ≥ 1`, `I₂₁(x) = ∫₀^∞ f₂(t) h₁(xt) dt = 0`: where `f₂(t) ≠ 0` we
have `t > 1`, hence `xt > 1` and `h₁(xt) = 0`. -/
theorem integral_indicator_Ioi_mul_indicator_Ioc_comp_mul_eq_zero (f h : ℝ → ℂ) (hx : 1 ≤ x) :
    (∫ t in Ioi 0, (Ioi 1).indicator f t * (Ioc 0 1).indicator h (x * t)) = 0 := by
  refine setIntegral_eq_zero_of_forall_eq_zero fun t _ ↦ ?_
  rcases le_or_gt t 1 with ht1 | ht1
  · rw [indicator_of_notMem (show t ∉ Ioi 1 from not_lt.mpr ht1), zero_mul]
  · have hxt : 1 < x * t := by nlinarith
    rw [indicator_of_notMem (show x * t ∉ Ioc 0 1 from fun h ↦ hxt.not_ge h.2), mul_zero]

end Splitting

/-! ### Domains of convergence (DLMF Tables 2.5.1 and 2.5.2) -/

section Convergence

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
  [NormedSpace ℂ F]

/-- **DLMF Table 2.5.1, first row.** If `f` is locally integrable on `(0, ∞)` and
`f(t) = O(t^α)` as `t → 0+`, the Mellin transform of the truncation `f₁ = (Ioc 0 1).indicator f`
converges absolutely on `Re z > -α`. -/
theorem mellinConvergent_indicator_Ioc_of_isBigO {f : ℝ → E} (hf : LocallyIntegrableOn f (Ioi 0))
    {α : ℝ} (hf0 : f =O[𝓝[>] 0] (· ^ α)) {z : ℂ} (hz : -α < z.re) :
    MellinConvergent ((Ioc 0 1).indicator f) z :=
  (mellinConvergent_indicator_iff_of_subset_Ioi measurableSet_Ioc Ioc_subset_Ioi_self).mpr
    (integrableOn_Ioc_cpow_smul_of_isBigO hf (by rwa [neg_neg]) hz)

/-- **DLMF Table 2.5.1, second row.** If `f` is locally integrable on `(0, ∞)` and
`f(t) = O(t^{-b})` as `t → +∞`, the Mellin transform of the truncation
`f₂ = (Ioi 1).indicator f` converges absolutely on `Re z < b`. -/
theorem mellinConvergent_indicator_Ioi_of_isBigO {f : ℝ → E} (hf : LocallyIntegrableOn f (Ioi 0))
    {b : ℝ} (hf1 : f =O[atTop] (· ^ (-b))) {z : ℂ} (hz : z.re < b) :
    MellinConvergent ((Ioi 1).indicator f) z :=
  (mellinConvergent_indicator_Ioi_iff zero_le_one).mpr
    (integrableOn_Ioi_cpow_smul_of_isBigO hf hf1 hz)

/-- **DLMF Table 2.5.2.** Let `f`, `h` be locally integrable on `(0, ∞)` with `f(t) = O(t^α)`
and `h(t) = O(t^c)` as `t → 0+`, and `f(t) = O(t^{-b})` and `h(t) = O(t^{-β})` as `t → +∞`.
Then the pairs `𝓜f_j(1 - z)`, `𝓜h_k(z)` of the transforms of the truncations
`f₁ = (Ioc 0 1).indicator f`, `f₂ = (Ioi 1).indicator f` (and likewise `h₁`, `h₂`) converge
absolutely on the domains
`D₁₁ : -c < Re z < 1 + α`, `D₁₂ : Re z < min (1 + α) β`, `D₂₁ : max (-c) (1 - b) < Re z`,
`D₂₂ : 1 - b < Re z < β`. -/
theorem mellinConvergent_indicator_pairs {f : ℝ → E} {h : ℝ → F} {α b c β : ℝ}
    (hf : LocallyIntegrableOn f (Ioi 0)) (hf0 : f =O[𝓝[>] 0] (· ^ α))
    (hf1 : f =O[atTop] (· ^ (-b))) (hh : LocallyIntegrableOn h (Ioi 0))
    (hh0 : h =O[𝓝[>] 0] (· ^ c)) (hh1 : h =O[atTop] (· ^ (-β))) (z : ℂ) :
    (-c < z.re → z.re < 1 + α → MellinConvergent ((Ioc 0 1).indicator f) (1 - z) ∧
      MellinConvergent ((Ioc 0 1).indicator h) z) ∧
    (z.re < 1 + α → z.re < β → MellinConvergent ((Ioc 0 1).indicator f) (1 - z) ∧
      MellinConvergent ((Ioi 1).indicator h) z) ∧
    (-c < z.re → 1 - b < z.re → MellinConvergent ((Ioi 1).indicator f) (1 - z) ∧
      MellinConvergent ((Ioc 0 1).indicator h) z) ∧
    (1 - b < z.re → z.re < β → MellinConvergent ((Ioi 1).indicator f) (1 - z) ∧
      MellinConvergent ((Ioi 1).indicator h) z) := by
  have hre : (1 - z).re = 1 - z.re := by simp
  have hf₁ (hz : z.re < 1 + α) : MellinConvergent ((Ioc 0 1).indicator f) (1 - z) :=
    mellinConvergent_indicator_Ioc_of_isBigO hf hf0 (by rw [hre]; linarith)
  have hf₂ (hz : 1 - b < z.re) : MellinConvergent ((Ioi 1).indicator f) (1 - z) :=
    mellinConvergent_indicator_Ioi_of_isBigO hf hf1 (by rw [hre]; linarith)
  have hh₁ (hz : -c < z.re) := mellinConvergent_indicator_Ioc_of_isBigO hh hh0 hz
  have hh₂ (hz : z.re < β) := mellinConvergent_indicator_Ioi_of_isBigO hh hh1 hz
  exact ⟨fun h1 h2 ↦ ⟨hf₁ h2, hh₁ h1⟩, fun h1 h2 ↦ ⟨hf₁ h1, hh₂ h2⟩,
    fun h1 h2 ↦ ⟨hf₂ h2, hh₁ h1⟩, fun h1 h2 ↦ ⟨hf₂ h1, hh₂ h2⟩⟩

end Convergence

/-! ### The continued transforms of the truncations -/

section Continuation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **DLMF 2.5.25.** The continuation of `𝓜f₁` through an expansion at `0+`, for the truncation
`f₁ = (Ioc 0 1).indicator f`, is that of `𝓜f` with the Mellin integral over `(1, ∞)` removed:
`∫₀¹ t^{z-1} (f(t) - ∑_{k<n} a_k t^{α_k}) dt + ∑_{k<n} a_k/(z + α_k)`. -/
theorem mellinContAtZero_indicator_Ioc (f : ℝ → E) (a : ℕ → E) (α : ℕ → ℂ) (n : ℕ) (z : ℂ) :
    mellinContAtZero ((Ioc 0 1).indicator f) a α n z =
      mellinContAtZero f a α n z - ∫ t : ℝ in Ioi 1, (t : ℂ) ^ (z - 1) • f t := by
  have h₁ : (∫ t : ℝ in Ioc 0 1, (t : ℂ) ^ (z - 1) •
      ((Ioc 0 1).indicator f t - ∑ k ∈ Finset.range n, (t : ℂ) ^ α k • a k)) =
      ∫ t : ℝ in Ioc 0 1, (t : ℂ) ^ (z - 1) •
        (f t - ∑ k ∈ Finset.range n, (t : ℂ) ^ α k • a k) :=
    setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by rw [indicator_of_mem ht]
  have h₂ : (∫ t : ℝ in Ioi 1, (t : ℂ) ^ (z - 1) • (Ioc 0 1).indicator f t) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun t (ht : 1 < t) ↦ by
      rw [indicator_of_notMem (show t ∉ Ioc 0 1 from fun h ↦ ht.not_ge h.2), smul_zero]
  rw [mellinContAtZero_def, mellinContAtZero_def, h₁, h₂]
  abel

/-- **DLMF 2.5.27.** The continuation of `𝓜f₂` through an expansion at `+∞`, for the truncation
`f₂ = (Ioi 1).indicator f`, is that of `𝓜f` with the Mellin integral over `(0, 1]` removed:
`∫₁^∞ t^{z-1} (f(t) - ∑_{k<n} b_k t^{-β_k}) dt - ∑_{k<n} b_k/(z - β_k)`. -/
theorem mellinContAtTop_indicator_Ioi (f : ℝ → E) (b : ℕ → E) (β : ℕ → ℂ) (n : ℕ) (z : ℂ) :
    mellinContAtTop ((Ioi 1).indicator f) b β n z =
      mellinContAtTop f b β n z - ∫ t : ℝ in Ioc 0 1, (t : ℂ) ^ (z - 1) • f t := by
  have h₁ : (∫ t : ℝ in Ioi 1, (t : ℂ) ^ (z - 1) •
      ((Ioi 1).indicator f t - ∑ k ∈ Finset.range n, (t : ℂ) ^ (-β k) • b k)) =
      ∫ t : ℝ in Ioi 1, (t : ℂ) ^ (z - 1) •
        (f t - ∑ k ∈ Finset.range n, (t : ℂ) ^ (-β k) • b k) :=
    setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by rw [indicator_of_mem ht]
  have h₂ : (∫ t : ℝ in Ioc 0 1, (t : ℂ) ^ (z - 1) • (Ioi 1).indicator f t) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ by
      rw [indicator_of_notMem (show t ∉ Ioi 1 from not_lt.mpr ht.2), smul_zero]
  rw [mellinContAtTop_def, mellinContAtTop_def, h₁, h₂]
  abel

end Continuation

/-! ### The residue expansion and its remainder -/

section Remainder

variable {G : ℂ → ℂ} {p q : ℝ}

/-- **DLMF 2.5.35–2.5.36.** Let `J(x)` be the Mellin inversion integral of `G` along `Re z = p`
for all large `x` (the Parseval representation 2.5.33 of `J = I_{jk}`). Let `G` be continuous on
the closed strip between the lines `Re z = p` and `Re z = q` except at a finite set `P` of points
of the open strip, complex differentiable on the open strip off `P`, integrable on both lines, and
with `G(σ + iT) → 0` as `|T| → ∞` uniformly for `σ ∈ [p, q]` (DLMF 2.5.34). Then
`J(x) + ∑_{z ∈ P} Res(x^{-·} G, z) = o(x^{-q})` as `x → +∞`. For `p ≤ q` the left side is the
remainder `E(x)`, the inversion integral along `Re z = q`; for `q < p` the set `P` is empty and
the estimate is weaker than `J(x) = o(x^{-p})`. -/
theorem isLittleO_add_sum_residue_of_eventuallyEq_mellinInv {J : ℝ → ℂ}
    (hJ : ∀ᶠ x in atTop, J x = mellinInv p G x) (P : Finset ℂ)
    (hP : ∀ z ∈ P, p < z.re ∧ z.re < q)
    (hGc : ContinuousOn G ({z : ℂ | p ≤ z.re ∧ z.re ≤ q} \ (P : Set ℂ)))
    (hGd : DifferentiableOn ℂ G ({z : ℂ | p < z.re ∧ z.re < q} \ (P : Set ℂ)))
    (hp : Integrable fun y : ℝ ↦ G (p + y * I)) (hq : Integrable fun y : ℝ ↦ G (q + y * I))
    (hdecay : Tendsto (fun w : ℝ × ℝ ↦ G (w.2 + w.1 * I)) (cocompact ℝ ×ˢ 𝓟 (Icc p q))
      (𝓝 0)) :
    (fun x : ℝ ↦ J x + ∑ z ∈ P, Contour.residue (fun w ↦ (x : ℂ) ^ (-w) * G w) z)
      =o[atTop] fun x ↦ x ^ (-q) := by
  rcases le_or_gt p q with hpq | hqp
  · refine (mellinInv_isLittleO_atTop G q).congr' ?_ EventuallyEq.rfl
    filter_upwards [hJ, eventually_ge_atTop 0] with x hJx hx
    rw [hJx, mellinInv_eq_sum_residue_add hpq hx P hP hGc hGd hq hp hdecay, add_comm]
  · have hP0 : P = ∅ := Finset.eq_empty_of_forall_notMem fun z hz ↦
      (((hP z hz).1.trans (hP z hz).2).trans hqp).false
    subst hP0
    refine ((mellinInv_isLittleO_atTop G p).trans_isBigO
      (isBigO_rpow_rpow_atTop_of_le (neg_le_neg hqp.le))).congr' ?_ EventuallyEq.rfl
    filter_upwards [hJ] with x hJx
    rw [hJx, Finset.sum_empty, add_zero]

end Remainder

end TauCeti
