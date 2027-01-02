/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import TauCeti.Analysis.Asymptotics.Expansion.Basic
import TauCeti.Analysis.Asymptotics.Sum.Dilates
import TauCeti.Analysis.MellinInversion
import TauCeti.Analysis.MellinTransform.Continued.Strip
import TauCeti.Analysis.MellinTransform.LineShift
import TauCeti.Analysis.MellinTransform.Muntz
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.MeasureTheory.Integral.Asymptotics
import TauCeti.NumberTheory.LSeries.RiemannZeta.Growth
import TauCeti.Topology.Compactness.Normed

/-!
# The small-parameter expansion of `∑ f(n x)`

Let `f` be continuous on `(0, ∞)` with `f = O(x^{-b})` at `+∞` for some `b > 1`, and suppose that
`f(x) ∼ ∑ a_k x^{β_k}` as `x → 0+` with `-1 < Re β_0 < Re β_1 < ⋯`. If the Mellin transform of `f`
decays faster than every power of `|t|` on one vertical line of its strip `-Re β_0 < Re z < b`, then
`∑_{n ≥ 1} f(n x) ∼ x⁻¹ ∫₀^∞ f + ∑ ζ(-β_k) a_k x^{β_k}` as `x → 0+`.

The Mellin transform of `x ↦ ∑ f(n x)` is `ζ(z) 𝓜f(z)`; the line of Mellin inversion is shifted to
the left across the pole of `ζ` at `1` and possible poles `-β_k` of the continued transform.

For `f(x) ∼ f₀ + ∑ A_k x^{α_k}` with `Re α_0 > 0` the constant term contributes `ζ(0) f₀ = -f₀/2`,
and the expansion is of Euler–Maclaurin form; for `α_k = k + 1` its coefficients are
`ζ(-k-1) = -B_{k+2}/(k+2)`. The decay of the transform cannot be dropped: `f(x) = max (1 - x) 0`
equals `1 - x` near `0`, but at `x = 1/M` the difference `∑ f(n x) - (1/(2x) - 1/2 + x/12)` is
`-x/12`.

## Main results

* `TauCeti.hasAsymptoticExpansion_tsum_comp_nat_add_one_mul`: the expansion for general exponents
  with real parts increasing from above `-1`.
* `TauCeti.isBigO_tsum_comp_nat_mul_sub_eulerMaclaurin`: the Euler–Maclaurin form.

## References

* R. B. Paris and D. Kaminski, *Asymptotics and Mellin–Barnes Integrals*, Cambridge University
  Press, 2001, §4.1.
* P. Flajolet, X. Gourdon and P. Dumas, *Mellin transforms and asymptotics: harmonic sums*,
  Theoret. Comput. Sci. 144 (1995), 3–58.
-/

public section

open Asymptotics Complex Filter MeasureTheory Set
open scoped Topology

namespace TauCeti

variable {f : ℝ → ℂ} {a β : ℕ → ℂ} {b : ℝ}

/-- Mellin inversion for `∑ f((n + 1) x)` on a line `Re z = c` with `1 < c < b`. -/
private theorem tsum_comp_nat_add_one_mul_eq_mellinInv (hfc : ContinuousOn f (Ioi 0))
    (hinf : f =O[atTop] fun x ↦ x ^ (-b))
    (hexp : HasAsymptoticExpansion (𝓝[>] 0) (fun k (t : ℝ) ↦ (t : ℂ) ^ β k) a f)
    (hβ : StrictMono fun k ↦ (β k).re) {c x : ℝ} (hc₀ : -(β 0).re < c) (hc₁ : 1 < c) (hcb : c < b)
    (hx : 0 < x) (n : ℕ)
    (hint : Integrable fun t : ℝ ↦
      riemannZeta (c + t * I) * mellinContAtZero f a β n (c + t * I)) :
    ∑' m : ℕ, f ((m + 1) * x) =
      mellinInv c (fun z ↦ riemannZeta z * mellinContAtZero f a β n z) x := by
  have hS {z : ℂ} (hz : z.re = c) : HasMellin (fun x : ℝ ↦ ∑' m : ℕ, f ((m + 1) * x)) z
      (riemannZeta z * mellinContAtZero f a β n z) := by
    have hconv := mellinConvergent_of_expansion (hfc.locallyIntegrableOn measurableSet_Ioi)
      hinf hexp (z := z) (by rwa [hz]) (by rwa [hz])
    rw [mellinContAtZero_eq_mellin hexp hβ hconv]
    exact HasMellin.tsum_comp_nat_add_one_mul ⟨hconv, rfl⟩ (by rwa [hz])
  have hline (t : ℝ) : mellin (fun x : ℝ ↦ ∑' m : ℕ, f ((m + 1) * x)) (c + t * I) =
      riemannZeta (c + t * I) * mellinContAtZero f a β n (c + t * I) := (hS (by simp)).2
  rw [← mellinInv_mellin_eq c _ hx (hS (ofReal_re c)).1 (hint.congr (.of_forall fun t ↦
    (hline t).symm)) ((hfc.tsum_comp_nat_add_one_mul hinf (by linarith)).continuousAt
      (Ioi_mem_nhds hx))]
  simp only [mellinInv, hline]

/-- If `M` is differentiable at `z` unless `z = -β_k` for some `k < n`, then `ζ M` is differentiable
at `z` unless `z = 1` or `z = -β_k` for some `k < n`. -/
private theorem differentiableAt_riemannZeta_mul {M : ℂ → ℂ} {n : ℕ} {z : ℂ}
    (hM : (∀ k < n, z + β k ≠ 0) → DifferentiableAt ℂ M z)
    (hP : z ∉ insert 1 ((Finset.range n).image fun k ↦ -β k)) :
    DifferentiableAt ℂ (fun z ↦ riemannZeta z * M z) z := by
  simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_range, not_or, not_exists,
    not_and] at hP
  exact (differentiableAt_riemannZeta hP.1).mul
    (hM fun k hk h ↦ hP.2 k hk (eq_neg_of_add_eq_zero_left h).symm)

/-- The residues of `x^{-z} ζ(z) M(z)`, with `M` the continued transform of `f`, at `1` and at the
points `-β_k`, `k < n`. -/
private theorem residue_riemannZeta_mul_mellinContAtZero (hb : 1 < b)
    (hfl : LocallyIntegrableOn f (Ioi 0)) (hinf : f =O[atTop] fun x ↦ x ^ (-b))
    (hβ₀ : -1 < (β 0).re) (hβ : StrictMono fun k ↦ (β k).re)
    (hexp : HasAsymptoticExpansion (𝓝[>] 0) (fun k (t : ℝ) ↦ (t : ℂ) ^ β k) a f) {n : ℕ}
    {x : ℝ} (hx : 0 < x) :
    Contour.residue (fun z ↦ (x : ℂ) ^ (-z) * (riemannZeta z * mellinContAtZero f a β n z)) 1 =
        (x : ℂ)⁻¹ * mellin f 1 ∧
      ∀ k < n, Contour.residue
          (fun z ↦ (x : ℂ) ^ (-z) * (riemannZeta z * mellinContAtZero f a β n z)) (-β k) =
        (x : ℂ) ^ β k * (riemannZeta (-β k) * a k) := by
  have hβ1 (k : ℕ) : -1 < (β k).re := hβ₀.trans_le (hβ.monotone k.zero_le)
  have hopen : IsOpen {z : ℂ | -(β n).re < z.re ∧ z.re < b} :=
    (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_re continuous_const)
  have hd {p : ℂ} (hp : -(β n).re < p.re) (hpb : p.re < b) : ∀ᶠ z in 𝓝[≠] p,
      DifferentiableAt ℂ (fun z ↦ riemannZeta z * mellinContAtZero f a β n z) z := by
    let P := insert 1 ((Finset.range n).image fun k ↦ -β k)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hopen.mem_nhds ⟨hp, hpb⟩),
      P.finite_toSet.eventually_cofinite_notMem.filter_mono (nhdsNE_le_cofinite p)] with z hz hz'
    exact differentiableAt_riemannZeta_mul
      (differentiableAt_mellinContAtZero hfl (hexp.isBigO n) hinf hz.1 hz.2) hz'
  refine ⟨?_, fun k hk ↦ ?_⟩
  · have hM := (differentiableAt_mellinContAtZero (z := 1) hfl (hexp.isBigO n) hinf
      (by simpa using neg_lt.mp (hβ1 n)) (by simpa using hb) fun k _ h ↦ by
        have := congrArg re h
        simp only [add_re, one_re, zero_re] at this
        linarith [hβ1 k]).continuousAt
    rw [residue_cpow_neg_mul (ofReal_ne_zero.mpr hx.ne')
      (hd (by simpa using neg_lt.mp (hβ1 n)) (by simpa using hb))
      ((riemannZeta_residue_one.mul (hM.tendsto.mono_left nhdsWithin_le_nhds)).congr fun z ↦ by
        ring), one_mul, cpow_neg_one, mellinContAtZero_eq_mellin hexp hβ
      (mellinConvergent_of_expansion hfl hinf hexp (by simpa using neg_lt.mp hβ₀)
        (by simpa using hb))]
  · have hkn : (β k).re < (β n).re := hβ hk
    have hkb : -(β k).re < b := by linarith [hβ1 k]
    have hζ : ContinuousAt riemannZeta (-β k) := (differentiableAt_riemannZeta fun h ↦ by
      have := congrArg re h
      simp only [neg_re, one_re] at this
      linarith [hβ1 k]).continuousAt
    have hlim := tendsto_add_smul_mellinContAtZero (hexp.isBigO n) hinf hk hkn hkb
      fun j _ hjk h ↦ hjk (hβ.injective (congrArg re h))
    rw [residue_cpow_neg_mul (ofReal_ne_zero.mpr hx.ne')
      (hd (by simpa using hkn) (by simpa using hkb))
      (((hζ.tendsto.mono_left nhdsWithin_le_nhds).mul hlim).congr fun z ↦ by
        rw [smul_eq_mul, sub_neg_eq_add]; ring), neg_neg]

/-- **The harmonic sum with a remainder integral.** For `d` between `-Re β_n` and all of `1` and
`-Re β_k`, `k < n`, the sum `∑ f((n + 1) x)` is the sum of the residues at `1` and `-β_k` and the
inverse Mellin transform of `ζ M` along `Re z = d`. -/
private theorem tsum_comp_nat_add_one_mul_eq_add_mellinInv (hb : 1 < b)
    (hfc : ContinuousOn f (Ioi 0)) (hinf : f =O[atTop] fun x ↦ x ^ (-b))
    (hβ₀ : -1 < (β 0).re) (hβ : StrictMono fun k ↦ (β k).re)
    (hexp : HasAsymptoticExpansion (𝓝[>] 0) (fun k (t : ℝ) ↦ (t : ℂ) ^ β k) a f) {n : ℕ}
    (hM : ∀ u v : ℝ, -(β n).re < u → v < b → ∀ K : ℝ,
      (fun q : ℝ × ℝ ↦ mellinContAtZero f a β n (q.1 + q.2 * I))
        =O[𝓟 (Icc u v) ×ˢ cocompact ℝ] fun q ↦ |q.2| ^ (-K))
    {d x : ℝ} (hdn : -(β n).re < d) (hd₁ : d < 1) (hdk : ∀ k < n, d < -(β k).re) (hx : 0 < x) :
    ∑' m : ℕ, f ((m + 1) * x) = (x : ℂ)⁻¹ * mellin f 1 +
      ∑ k ∈ Finset.range n, (x : ℂ) ^ β k * (riemannZeta (-β k) * a k) +
        mellinInv d (fun z ↦ riemannZeta z * mellinContAtZero f a β n z) x := by
  have hβ1 (k : ℕ) : -1 < (β k).re := hβ₀.trans_le (hβ.monotone k.zero_le)
  obtain ⟨c, hc₁, hcb⟩ := exists_between hb
  have hdc : d < c := hd₁.trans hc₁
  set H : ℂ → ℂ := fun z ↦ riemannZeta z * mellinContAtZero f a β n z
  set P : Finset ℂ := insert 1 ((Finset.range n).image fun k ↦ -β k) with hP
  have hPs (p) (hp : p ∈ P) : d < p.re ∧ p.re < c := by
    simp only [hP, Finset.mem_insert, Finset.mem_image, Finset.mem_range] at hp
    obtain rfl | ⟨k, hk, rfl⟩ := hp
    · simpa using ⟨hd₁, hc₁⟩
    · simpa using ⟨hdk k hk, by linarith [hβ1 k]⟩
  have hHd {z : ℂ} (hz : d ≤ z.re ∧ z.re ≤ c) (hzP : z ∉ P) : DifferentiableAt ℂ H z :=
    differentiableAt_riemannZeta_mul (differentiableAt_mellinContAtZero
      (hfc.locallyIntegrableOn measurableSet_Ioi) (hexp.isBigO n) hinf (hdn.trans_le hz.1)
      (hz.2.trans_lt hcb)) hzP
  have hHO := isBigO_riemannZeta_mul (hM d c hdn hcb) 2
  have hline {e : ℝ} (he : e ∈ Icc d c) (heP : ∀ p ∈ P, p.re ≠ e) :
      Integrable fun t : ℝ ↦ H (e + t * I) := by
    have hcts : Continuous fun t : ℝ ↦ H (e + t * I) := continuous_iff_continuousAt.mpr fun t ↦
      ContinuousAt.comp (f := fun t : ℝ ↦ (e + t * I : ℂ))
        (hHd (by simpa using he) fun h ↦ heP _ h (by simp)).continuousAt (by fun_prop)
    apply hcts.locallyIntegrable.integrable_of_isBigO_norm_rpow_neg (r := 2) (by simp)
    simpa only [Real.norm_eq_abs, Function.comp_def] using
      (hHO.comp_tendsto (k := fun t : ℝ ↦ (e, t))
        ((tendsto_principal.mpr (Eventually.of_forall fun _ ↦ he)).prodMk tendsto_id))
  have hlinec := hline ⟨hdc.le, le_rfl⟩ fun p hp ↦ (hPs p hp).2.ne
  have hlined := hline ⟨le_rfl, hdc.le⟩ fun p hp ↦ (hPs p hp).1.ne'
  have hlim : Tendsto (fun q : ℝ × ℝ ↦ H (q.2 + q.1 * I)) (cocompact ℝ ×ˢ 𝓟 (Icc d c))
      (𝓝 0) := by
    have h0 : Tendsto (fun q : ℝ × ℝ ↦ |q.2| ^ (-2 : ℝ)) (𝓟 (Icc d c) ×ˢ cocompact ℝ) (𝓝 0) :=
      ((tendsto_rpow_neg_atTop two_pos).comp tendsto_abs_cocompact_atTop).comp tendsto_snd
    exact (hHO.trans_tendsto h0).comp tendsto_prod_swap
  obtain ⟨hres₁, hresk⟩ := residue_riemannZeta_mul_mellinContAtZero (n := n) hb
    (hfc.locallyIntegrableOn measurableSet_Ioi) hinf hβ₀ hβ hexp hx
  have hinj : InjOn (fun k ↦ -β k) (Finset.range n : Set ℕ) := fun j _ k _ h ↦
    hβ.injective (congrArg re (neg_injective h))
  have h1P : (1 : ℂ) ∉ (Finset.range n).image fun k ↦ -β k := by
    simp only [Finset.mem_image, not_exists, not_and]
    intro k _ h
    have := congrArg re h
    simp only [neg_re, one_re] at this
    linarith [hβ1 k]
  rw [tsum_comp_nat_add_one_mul_eq_mellinInv hfc hinf hexp hβ (by linarith) hc₁ hcb hx n hlinec,
    mellinInv_eq_sum_residue_add hdc.le hx.le P hPs
      (fun z hz ↦ (hHd hz.1 hz.2).continuousAt.continuousWithinAt)
      (fun z hz ↦ (hHd ⟨hz.1.1.le, hz.1.2.le⟩ hz.2).differentiableWithinAt) hlinec hlined hlim,
    hP, Finset.sum_insert h1P, Finset.sum_image hinj, hres₁,
    Finset.sum_congr rfl fun k hk ↦ hresk k (Finset.mem_range.mp hk)]

/-- **The small-parameter expansion of a harmonic sum.** Let `f` be continuous on `(0, ∞)` with
`f = O(x^{-b})` at `+∞`, `b > 1`, and `f(x) ∼ ∑ a_k x^{β_k}` as `x → 0+` with
`-1 < Re β_0 < Re β_1 < ⋯`. If `𝓜f(σ + it) = O(|t| ^ (-K))` for every `K` on one line
`-Re β_0 < σ < b`, then `∑_{n ≥ 1} f(n x) - x⁻¹ ∫₀^∞ f ∼ ∑ ζ(-β_k) a_k x^{β_k}` as `x → 0+`. -/
theorem hasAsymptoticExpansion_tsum_comp_nat_add_one_mul (hb : 1 < b)
    (hfc : ContinuousOn f (Ioi 0)) (hinf : f =O[atTop] fun x ↦ x ^ (-b))
    (hβ₀ : -1 < (β 0).re) (hβ : StrictMono fun k ↦ (β k).re)
    (hexp : HasAsymptoticExpansion (𝓝[>] 0) (fun k (t : ℝ) ↦ (t : ℂ) ^ β k) a f)
    {σ : ℝ} (hσ : σ ∈ Ioo (-(β 0).re) b)
    (hdecay : ∀ K : ℝ, (fun t : ℝ ↦ mellin f (σ + t * I)) =O[cocompact ℝ] fun t ↦ |t| ^ (-K)) :
    HasAsymptoticExpansion (𝓝[>] 0) (fun k (x : ℝ) ↦ (x : ℂ) ^ β k)
      (fun k ↦ riemannZeta (-β k) * a k)
      (fun x : ℝ ↦ ∑' n : ℕ, f ((n + 1) * x) - (x : ℂ)⁻¹ * mellin f 1) := by
  refine HasAsymptoticExpansion.of_isLittleO fun N ↦ ?_
  have hσn : σ ∈ Ioo (-(β (N + 1)).re) b :=
    ⟨(neg_le_neg (hβ.monotone (Nat.zero_le _))).trans_lt hσ.1, hσ.2⟩
  have hM (u v : ℝ) (hu : -(β (N + 1)).re < u) (hv : v < b) (K : ℝ) :=
    isBigO_mellinContAtZero_abs_rpow_neg (hexp.isBigO (N + 1)) hinf hσn (fun K ↦
      (hdecay K).congr_left fun t ↦ (mellinContAtZero_eq_mellin hexp hβ
        (mellinConvergent_of_expansion (hfc.locallyIntegrableOn measurableSet_Ioi)
          hinf hexp (by simpa using hσ.1) (by simpa using hσ.2))
          _).symm) hu hv K
  obtain ⟨d, hdN, hd⟩ := exists_between (neg_lt_neg (hβ N.lt_succ_self))
  have hβN : -1 < (β N).re := hβ₀.trans_le (hβ.monotone N.zero_le)
  have hpow := (isBigO_refl (fun x : ℝ ↦ x ^ (-d)) (𝓝[>] 0)).nhdsGT_zero_rpow_of_le
    (show (β N).re ≤ -d by linarith)
  refine ((mellinInv_isLittleO_nhdsGT_zero
    (fun z ↦ riemannZeta z * mellinContAtZero f a β (N + 1) z) d).trans_isBigO
      (hpow.trans (isTheta_ofReal_cpow_rpow self_mem_nhdsWithin (β N)).isBigO_symm)).congr'
        ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  rw [tsum_comp_nat_add_one_mul_eq_add_mellinInv hb hfc hinf hβ₀ hβ hexp hM hdN (by linarith)
    (fun k hk ↦ hd.trans_le (neg_le_neg (hβ.monotone (Nat.lt_succ_iff.mp hk)))) hx]
  simp only [smul_eq_mul]
  ring

/-- **Euler–Maclaurin expansion of a harmonic sum.** Let `f` be continuous on `(0, ∞)` with
`f = O(x^{-b})` at `+∞`, `b > 1`, and `f(x) ∼ f₀ + ∑ A_k x^{α_k}` as `x → 0+` with
`0 < Re α_0 < Re α_1 < ⋯`. If the Mellin transform of `f` decays faster than every power of `|t|` on
one line `0 < Re z = σ < b`, then as `x → 0+`
`∑_{n ≥ 1} f(n x) ∼ x⁻¹ ∫₀^∞ f - f₀/2 + ∑ A_k ζ(-α_k) x^{α_k}`. -/
theorem isBigO_tsum_comp_nat_mul_sub_eulerMaclaurin {A α : ℕ → ℂ} {f₀ : ℂ} (hb : 1 < b)
    (hfc : ContinuousOn f (Ioi 0)) (hinf : f =O[atTop] fun x ↦ x ^ (-b))
    (hα₀ : 0 < (α 0).re) (hα : StrictMono fun k ↦ (α k).re)
    (hf : ∀ N, (fun x : ℝ ↦ f x - f₀ - ∑ k ∈ Finset.range N, A k * (x : ℂ) ^ α k)
      =O[𝓝[>] 0] fun x ↦ x ^ (α N).re)
    {σ : ℝ} (hσ : σ ∈ Ioo 0 b)
    (hdecay : ∀ K : ℝ, (fun t : ℝ ↦ mellin f (σ + t * I)) =O[cocompact ℝ] fun t ↦ |t| ^ (-K))
    (N : ℕ) :
    (fun x : ℝ ↦ ∑' n : ℕ, f ((n + 1) * x) - (mellin f 1 / x - f₀ / 2 +
        ∑ k ∈ Finset.range N, A k * riemannZeta (-α k) * (x : ℂ) ^ α k))
      =O[𝓝[>] 0] fun x ↦ x ^ (α N).re := by
  -- The constant term is the term of exponent `0` in front of the others.
  let β : ℕ → ℂ := fun k ↦ Nat.casesOn k 0 α
  let a : ℕ → ℂ := fun k ↦ Nat.casesOn k f₀ A
  have hpow (w : ℂ) := isTheta_ofReal_cpow_rpow
    (self_mem_nhdsWithin (a := 0) (s := Ioi (0 : ℝ))) w
  have hsum (c : ℕ → ℂ) (x : ℝ) (N : ℕ) : ∑ k ∈ Finset.range (N + 1), (x : ℂ) ^ β k • c k =
      c 0 + ∑ k ∈ Finset.range N, c (k + 1) * (x : ℂ) ^ α k := by
    rw [Finset.sum_range_succ', add_comm]
    simp [β, mul_comm]
  have hexp : HasAsymptoticExpansion (𝓝[>] 0) (fun k (t : ℝ) ↦ (t : ℂ) ^ β k) a f := by
    refine hasAsymptoticExpansion_iff.mpr fun N ↦ ?_
    rcases N with _ | N
    · have h1 : (fun x : ℝ ↦ x ^ (α 0).re) =O[𝓝[>] 0] fun _ ↦ (1 : ℂ) :=
        (((Real.continuousAt_rpow_const 0 _ (.inr hα₀.le)).tendsto.mono_left
          nhdsWithin_le_nhds).isBigO_one ℂ)
      have h := ((hf 0).trans h1).add (isBigO_const_const f₀ one_ne_zero _)
      simpa [β] using h
    · refine ((hf N).trans (hpow (α N)).isBigO_symm).congr_left fun x ↦ ?_
      rw [hsum, sub_add_eq_sub_sub]
      rfl
  have hβ : StrictMono fun k ↦ (β k).re := strictMono_nat_of_lt_succ fun k ↦ by
    cases k
    · simpa [β] using hα₀
    · exact hα (Nat.lt_succ_self _)
  have h := (hasAsymptoticExpansion_tsum_comp_nat_add_one_mul hb hfc hinf (by simp [β]) hβ hexp
    (σ := σ) (by simpa [β] using hσ) hdecay).isBigO (N + 1)
  refine (h.trans (hpow (α N)).isBigO).congr_left fun x ↦ ?_
  have h0 : riemannZeta (-β 0) * a 0 = -1 / 2 * f₀ := by simp [β, a, riemannZeta_zero]
  have hk (k : ℕ) : riemannZeta (-β (k + 1)) * a (k + 1) = A k * riemannZeta (-α k) := mul_comm _ _
  rw [hsum, h0]
  simp only [hk]
  ring

end TauCeti
