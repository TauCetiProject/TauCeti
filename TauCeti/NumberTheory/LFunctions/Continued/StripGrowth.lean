/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Continued.Convexity
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.Polynomial.AtInfinity

/-!
# Growth of continued and completed L-functions on vertical strips

For an analytic L-function record `d` of degree `n` with conductor `N`, gamma factor `γ`,
continued function `L = d.continuedL` and analytic conductor `𝔮 = d.analyticConductorAt`, this
file turns the convexity bound into polynomial bounds on arbitrary vertical strips, above the
poles.

* **Wide strips, uniformly in the conductor.** Fix `δ > 0` and a polynomial `P ≠ 0` clearing the
  poles of `L` on `-δ ≤ Re s ≤ 1 + δ`, and let `T₀` exceed the heights of the roots of `P`. Then
  `‖L(s)‖ ≤ C S 𝔮(s) ^ (deg P + 1/2 + δ)` on the whole half-plane `Re s ≥ -δ` at heights
  `|Im s| ≥ T₀`, where `S = ∑ ‖a(k)‖ k ^ (-(1 + δ))`
  (`exists_norm_continuedL_le_analyticConductorAt_rpow_of_le_abs_im`). The constant depends only
  on `δ`, the degree, a bound for the gamma shifts, their margin in the right half-plane, `P`
  and `T₀`, not on the conductor. Inside the convexity strip this is the convexity bound for the
  pole-cleared function divided by `‖P(s)‖`, which stays bounded below at those heights; to the
  right it is the bound of the Dirichlet series. Since `δ` is arbitrary, every closed strip
  `[a, b]` is covered.
* **Vertical-strip growth.** For a single record with Dirichlet agreement, meromorphic
  continuation with exact poles, a functional equation and finite order, the polar polynomial
  clears the poles of `L`, so `L`, the completed function `Λ(s) = N ^ (s/2) γ(s) L(s)` and the
  entire completion all have vertical-strip growth (`hasVerticalStripGrowth_continuedL`,
  `hasVerticalStripGrowth_completed`, `hasVerticalStripGrowth_entireCompletion`). The gamma
  factor contributes at most a power of `|Im s|` on each strip.
* **The completed function to the right of the strip.** On `1 < a ≤ Re s ≤ b`, `Λ` is bounded at
  large height (`exists_norm_completed_le_of_one_lt`): the exponential decay of `γ` beats every
  power of `|Im s|`. No such bound is uniform in an unbounded range of real parts, since
  `Λ(2m)` is unbounded as `m → ∞`.

These bounds feed the local zero counts of Jensen's formula on discs of fixed radius.

## References

* H. Iwaniec and E. Kowalski, *Analytic Number Theory* (2004), §5.2.
* E. C. Titchmarsh, *The Theory of the Riemann Zeta-Function*, 2nd ed. (1986), §§5.1 and 9.2.
-/

public section

open Complex Set Polynomial

namespace TauCeti.LFunctions.AnalyticLFunctionData

variable {d : AnalyticLFunctionData}

/-- **The continued function above its poles, uniformly in the conductor.** Fix `δ > 0`, a degree
`n`, a bound `M` for the gamma shifts, a margin `ε > 0` keeping the reflected shifts in the right
half-plane, a polynomial `P ≠ 0` and a height `T₀` above every root of `P`. There is `C > 0` such
that for every record `d` with these data, Dirichlet agreement, a functional equation and finite
order, in which `P` clears the poles of `L = d.continuedL` on the closed strip
`-δ ≤ Re s ≤ 1 + δ`,
`‖L(s)‖ ≤ C S 𝔮(s) ^ (deg P + 1/2 + δ)` whenever `Re s ≥ -δ` and `|Im s| ≥ T₀`,
where `S = ∑ ‖a(k)‖ k ^ (-(1 + δ))` and `𝔮 = d.analyticConductorAt`. The constant does not depend
on the conductor or on the record. -/
theorem exists_norm_continuedL_le_analyticConductorAt_rpow_of_le_abs_im {δ : ℝ} (hδ : 0 < δ)
    {ε : ℝ} (hε : 0 < ε) (n : ℕ) (M : ℝ) {P : ℂ[X]} (hP : P ≠ 0) {T₀ : ℝ}
    (hT₀ : ∀ r ∈ P.roots, |r.im| < T₀) :
    ∃ C > 0, ∀ d : AnalyticLFunctionData, d.degree = n →
      (∀ μ ∈ d.gammaR, ‖μ‖ ≤ M ∧ ε ≤ 1 + δ + μ.re) →
      (∀ ν ∈ d.gammaC, ‖ν‖ ≤ M ∧ ε ≤ 1 + δ + ν.re) →
      d.HasDirichletAgreement → d.HasFunctionalEquation → d.IsFiniteOrder →
      (∀ s : ℂ, s.re ∈ Icc (-δ) (1 + δ) →
        0 ≤ meromorphicOrderAt d.continuedL s + (P.rootMultiplicity s : ℕ)) →
      ∀ s : ℂ, -δ ≤ s.re → T₀ ≤ |s.im| →
        ‖d.continuedL s‖ ≤ C * (∑' k, ‖LSeries.term d.coeff (1 + δ : ℝ) k‖) *
          d.analyticConductorAt s ^ ((P.natDegree : ℝ) + 1 / 2 + δ) := by
  obtain ⟨C₀, hC₀, hconv⟩ :=
    exists_norm_poleClearedContinuedL_le_analyticConductorAt_rpow hδ hε n M P
  obtain ⟨κ, hκ, hPlow⟩ := Polynomial.exists_pos_le_norm_eval_of_le_abs_im hP hT₀
  set K : ℝ := (max M 0 + 2) ^ n
  have hK : 0 < K := by positivity
  refine ⟨max (C₀ * K ^ P.natDegree / κ) 1, by positivity, ?_⟩
  intro d hd hR hC hD hfe hfin hclear s hs ht
  subst hd
  set S := ∑' k, ‖LSeries.term d.coeff (1 + δ : ℝ) k‖
  set q := d.analyticConductorAt s
  have hq1 : 1 ≤ q := d.one_le_analyticConductorAt s
  have hq0 : 0 < q := zero_lt_one.trans_le hq1
  have hE : 1 ≤ q ^ ((P.natDegree : ℝ) + 1 / 2 + δ) := Real.one_le_rpow hq1 (by positivity)
  rcases le_or_gt s.re (1 + δ) with hσ | hσ
  swap
  · -- To the right of the strip, `L` is bounded by its Dirichlet series.
    calc ‖d.continuedL s‖ ≤ S := hD.norm_continuedL_le (by linarith) hσ.le
      _ = 1 * S * 1 := by ring
      _ ≤ _ := by gcongr; exact le_max_right _ _
  -- Inside the strip, divide the pole-cleared convexity bound by `‖P(s)‖ ≥ κ`.
  have hPs : κ ≤ ‖P.eval s‖ := hPlow s ht
  have hbound := hconv d rfl hR hC hD hfe hfin hclear s ⟨hs, hσ⟩
  rw [poleClearedContinuedL_eq_of_eval_ne_zero (norm_pos_iff.1 (hκ.trans_le hPs)),
    norm_mul] at hbound
  -- The height is at most a constant multiple of the analytic conductor, since `n ≥ 1`.
  have hheight : 1 + |s.im| ≤ K * q := by
    refine le_trans ?_ (d.abs_im_add_three_le_mul_analyticConductorAt (le_max_right M 0)
      (fun μ hμ ↦ (hR μ hμ).1.trans (le_max_left _ _))
      (fun ν hν ↦ (hC ν hν).1.trans (le_max_left _ _)) hD.degree_pos.ne' s)
    linarith
  have hexp : q ^ ((1 / 2 + δ) * (1 + δ - s.re) / (1 + 2 * δ)) ≤ q ^ (1 / 2 + δ) := by
    refine Real.rpow_le_rpow_of_exponent_le hq1 ?_
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hL : ‖d.continuedL s‖ ≤ C₀ * S * (1 + |s.im|) ^ P.natDegree *
      q ^ ((1 / 2 + δ) * (1 + δ - s.re) / (1 + 2 * δ)) / κ := by
    rw [le_div_iff₀ hκ]
    exact (mul_le_mul_of_nonneg_left hPs (norm_nonneg _)).trans (by rw [mul_comm]; exact hbound)
  calc ‖d.continuedL s‖
      ≤ C₀ * S * (K * q) ^ P.natDegree * q ^ (1 / 2 + δ) / κ := by
        refine hL.trans (div_le_div_of_nonneg_right ?_ hκ.le)
        gcongr
    _ = C₀ * K ^ P.natDegree / κ * S * q ^ ((P.natDegree : ℝ) + 1 / 2 + δ) := by
        rw [add_assoc, Real.rpow_add hq0 (P.natDegree : ℝ), Real.rpow_natCast, mul_pow]
        ring
    _ ≤ _ := by gcongr; exact le_max_left _ _

/-- A height above every recorded pole: every root of the polar polynomial has imaginary part
of absolute value less than `T₀`. -/
private theorem exists_abs_im_lt_of_mem_roots_polarPolynomial (d : AnalyticLFunctionData) :
    ∃ T₀ ≥ 0, ∀ r ∈ d.polarPolynomial.roots, |r.im| < T₀ := by
  have hnonneg : ∀ x ∈ d.polarPolynomial.roots.map fun r ↦ |r.im|, 0 ≤ x := fun x hx ↦ by
    obtain ⟨r, -, rfl⟩ := Multiset.mem_map.1 hx
    exact abs_nonneg _
  refine ⟨(d.polarPolynomial.roots.map fun r ↦ |r.im|).sum + 1,
    by linarith [Multiset.sum_nonneg hnonneg], fun r hr ↦ ?_⟩
  have := Multiset.single_le_sum hnonneg _ (Multiset.mem_map_of_mem (fun r : ℂ ↦ |r.im|) hr)
  linarith

/-- **Vertical-strip growth of the continued function.** For a record with Dirichlet agreement,
meromorphic continuation with exact poles, a functional equation and finite order, the continued
function `L = d.continuedL` is bounded at large height on every closed vertical strip by a power
of `1 + |Im s|`. -/
theorem hasVerticalStripGrowth_continuedL (hD : d.HasDirichletAgreement)
    (hm : d.HasMeromorphicContinuation) (hfe : d.HasFunctionalEquation) (hfin : d.IsFiniteOrder) :
    HasVerticalStripGrowth d.continuedL := by
  refine hasVerticalStripGrowth_iff.2 fun a b _ ↦ ?_
  obtain ⟨M, hM, hR, hC⟩ := d.exists_shift_norm_le
  obtain ⟨T₀, hT₀, hroots⟩ := exists_abs_im_lt_of_mem_roots_polarPolynomial d
  -- Widen the half-plane `Re s ≥ -δ` to contain `[a, b]` and keep the reflected shifts to the
  -- right.
  set δ : ℝ := max (-a) M + 1
  have hδ : 0 < δ := by positivity
  have hδa : -δ ≤ a := by linarith [le_max_left (-a) M]
  have hδM : M ≤ δ - 1 := by linarith [le_max_right (-a) M]
  have hmargin {μ : ℂ} (hμ : ‖μ‖ ≤ M) : 1 ≤ 1 + δ + μ.re := by
    linarith [neg_abs_le μ.re, abs_re_le_norm μ]
  obtain ⟨C, hC0, hbound⟩ := exists_norm_continuedL_le_analyticConductorAt_rpow_of_le_abs_im hδ
    one_pos d.degree M d.monic_polarPolynomial.ne_zero hroots
  set E : ℝ := (d.polarPolynomial.natDegree : ℝ) + 1 / 2 + δ
  set S := ∑' k, ‖LSeries.term d.coeff (1 + δ : ℝ) k‖
  set B : ℝ := max |a| |b|
  set X : ℝ := (B + M + 2) ^ d.degree * d.conductor * 3 ^ d.degree
  refine ⟨C * S * X ^ E + 1, by positivity, d.degree * E, by positivity, T₀, hT₀,
    fun s hs ht ↦ ?_⟩
  have hq : d.analyticConductorAt s ≤ X * (1 + |s.im|) ^ ((d.degree : ℕ) : ℝ) := by
    refine (d.analyticConductorAt_le (by positivity) hM hR hC
      (abs_le_max_abs_abs hs.1 hs.2)).trans ?_
    rw [Real.rpow_natCast]
    calc (B + M + 2) ^ d.degree * d.conductor * (|s.im| + 3) ^ d.degree
        ≤ (B + M + 2) ^ d.degree * d.conductor * (3 * (1 + |s.im|)) ^ d.degree := by
          gcongr
          linarith [abs_nonneg s.im]
      _ = X * (1 + |s.im|) ^ d.degree := by rw [mul_pow]; ring
  calc ‖d.continuedL s‖
      ≤ C * S * d.analyticConductorAt s ^ E :=
        hbound d rfl (fun μ hμ ↦ ⟨hR μ hμ, hmargin (hR μ hμ)⟩)
          (fun ν hν ↦ ⟨hC ν hν, hmargin (hC ν hν)⟩) hD hfe hfin
          (fun z _ ↦ by simpa using hm.meromorphicOrderAt_continuedL_add_polarOrder_nonneg z) s
          (hδa.trans hs.1) ht
    _ ≤ C * S * (X * (1 + |s.im|) ^ ((d.degree : ℕ) : ℝ)) ^ E := by
        gcongr
        exact (d.analyticConductorAt_pos s).le
    _ = C * S * X ^ E * (1 + |s.im|) ^ ((d.degree : ℝ) * E) := by
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity)]
        ring
    _ ≤ _ := by gcongr; linarith

/-- **Vertical-strip growth of the completed function.** For a record with Dirichlet agreement,
meromorphic continuation with exact poles, a functional equation and finite order, the completed
function `Λ(s) = N ^ (s/2) γ(s) L(s)` is bounded at large height on every closed vertical strip by
a power of `1 + |Im s|`. -/
theorem hasVerticalStripGrowth_completed (hD : d.HasDirichletAgreement)
    (hm : d.HasMeromorphicContinuation) (hfe : d.HasFunctionalEquation) (hfin : d.IsFiniteOrder) :
    HasVerticalStripGrowth d.completed := by
  have hN : HasVerticalStripGrowth fun s : ℂ ↦ ((d.conductor : ℕ) : ℂ) ^ (s / 2) :=
    (hasVerticalStripGrowth_congr fun s ↦ by push_cast; ring_nf).mp
      (hasVerticalStripGrowth_natCast_cpow_ofReal_mul d.conductor.ne_zero (1 / 2))
  refine ((hN.mul d.hasVerticalStripGrowth_gammaFactor).mul
    (hasVerticalStripGrowth_continuedL hD hm hfe hfin)).congr_of_le_abs_im fun a b _ ↦ ?_
  -- The gamma factor has no pole at large height, so the factorization holds there.
  obtain ⟨C, -, T, -, hγ⟩ := d.exists_abs_log_norm_gammaFactor_vertical_sub_le a b
  exact ⟨T, fun s hs ht ↦ (hm.completed_eq_mul_continuedL (hγ s hs ht).1).symm⟩

/-- **Vertical-strip growth of the entire completion.** For a record with Dirichlet agreement,
meromorphic continuation with exact poles, a functional equation and finite order, the entire
completion is bounded at large height on every closed vertical strip by a power of `1 + |Im s|`.
Being entire, it is then bounded by such a power on the whole strip
(`TauCeti.HasVerticalStripGrowth.exists_bound_of_continuousOn`). -/
theorem hasVerticalStripGrowth_entireCompletion (hD : d.HasDirichletAgreement)
    (hm : d.HasMeromorphicContinuation) (hfe : d.HasFunctionalEquation) (hfin : d.IsFiniteOrder) :
    HasVerticalStripGrowth d.entireCompletion := by
  obtain ⟨T₀, -, hroots⟩ := exists_abs_im_lt_of_mem_roots_polarPolynomial d
  refine (d.polarPolynomial.hasVerticalStripGrowth_eval.mul
    (hasVerticalStripGrowth_completed hD hm hfe hfin)).congr_of_le_abs_im fun _ _ _ ↦
      ⟨T₀, fun s _ ht ↦ (hm.entireCompletion_eq ?_).symm⟩
  -- Above the poles, the polar order vanishes.
  by_contra hs
  have hr : s ∈ d.polarPolynomial.roots := by
    rw [mem_roots d.monic_polarPolynomial.ne_zero, IsRoot.def, polarPolynomial_eval_eq_zero_iff]
    exact hs
  linarith [hroots s hr]

/-- **The completed function to the right of the critical strip.** For a record with Dirichlet
agreement and meromorphic continuation with exact poles, and real `1 < a`, the completed function
is bounded on the strip `a ≤ Re s ≤ b` at large height: the gamma factor decays exponentially in
`|Im s|` there, while `N ^ (s/2)` and the Dirichlet series stay bounded. The constant depends on
`b`; no bound holds uniformly on the half-plane `Re s ≥ a`. -/
theorem exists_norm_completed_le_of_one_lt (hD : d.HasDirichletAgreement)
    (hm : d.HasMeromorphicContinuation) {a : ℝ} (ha : 1 < a) (b : ℝ) :
    ∃ C > 0, ∃ T₀ ≥ 0, ∀ s : ℂ, s.re ∈ Icc a b → T₀ ≤ |s.im| → ‖d.completed s‖ ≤ C := by
  obtain ⟨C₁, hC₁, C₂, hC₂, T, -, hγ⟩ := d.exists_norm_gammaFactor_vertical_bounds a b
  set A : ℝ := max 0 (d.gammaLogExponent b)
  set c : ℝ := Real.pi * d.degree / 4
  have hc : 0 < c := by have := hD.degree_pos; positivity
  -- The exponential decay of the gamma factor beats the power `|Im s| ^ A`.
  obtain ⟨T₁, hT₁⟩ := Filter.eventually_atTop.1
    ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero A c hc).eventually (ge_mem_nhds zero_lt_one))
  set S := ∑' k, ‖LSeries.term d.coeff a k‖
  set N : ℝ := ((d.conductor : ℕ) : ℝ)
  have hN : 1 ≤ N := Nat.one_le_cast.mpr d.conductor.pos
  refine ⟨N ^ (b / 2) * C₂ * S + 1, by positivity, max (max T 1) T₁, by positivity,
    fun s hs ht ↦ ?_⟩
  have hT : T ≤ |s.im| := (le_max_left _ _).trans ((le_max_left _ _).trans ht)
  have h1 : 1 ≤ |s.im| := (le_max_right _ _).trans ((le_max_left _ _).trans ht)
  obtain ⟨hγlo, hγs⟩ := hγ s hs hT
  have hγ0 : d.gammaFactor s ≠ 0 := norm_pos_iff.1 <| (mul_pos (mul_pos hC₁ (Real.exp_pos _))
    (Real.rpow_pos_of_pos (by linarith) _)).trans_le hγlo
  have hexpA : d.gammaLogExponent s.re ≤ A :=
    (d.gammaLogExponent_mono hs.2).trans (le_max_right _ _)
  have hgamma : ‖d.gammaFactor s‖ ≤ C₂ := by
    calc ‖d.gammaFactor s‖
        ≤ C₂ * Real.exp (-c * |s.im|) * |s.im| ^ d.gammaLogExponent s.re := by
          simpa only [c, neg_mul] using hγs
      _ ≤ C₂ * (|s.im| ^ A * Real.exp (-c * |s.im|)) := by
          rw [mul_assoc, mul_comm (Real.exp _)]
          gcongr
      _ ≤ C₂ * 1 := mul_le_mul_of_nonneg_left (hT₁ _ ((le_max_right _ _).trans ht)) hC₂.le
      _ = C₂ := mul_one _
  have hcond : ‖((d.conductor : ℕ) : ℂ) ^ (s / 2)‖ ≤ N ^ (b / 2) := by
    rw [norm_natCast_cpow_of_pos d.conductor.pos]
    refine Real.rpow_le_rpow_of_exponent_le hN ?_
    rw [div_ofNat_re]
    linarith [hs.2]
  have hL : ‖d.continuedL s‖ ≤ S := hD.norm_continuedL_le ha hs.1
  rw [hm.completed_eq_mul_continuedL hγ0, norm_mul, norm_mul]
  calc ‖((d.conductor : ℕ) : ℂ) ^ (s / 2)‖ * ‖d.gammaFactor s‖ * ‖d.continuedL s‖
      ≤ N ^ (b / 2) * C₂ * S := by gcongr
    _ ≤ _ := le_add_of_nonneg_right zero_le_one

end TauCeti.LFunctions.AnalyticLFunctionData
