/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import TauCeti.NumberTheory.LFunctions.Data.Basic
public import Mathlib.Analysis.Complex.CauchyIntegral
public import TauCeti.Analysis.Calculus.FDeriv.Multiset
public import TauCeti.Analysis.SpecialFunctions.Gamma.Archimedean

/-!
# Analytic reciprocals of archimedean factors

The total reciprocals of Mathlib's `Gammaℝ` and `Gammaℂ` are entire, with zero
values at their poles. A finite product of shifted factors therefore has a
canonical entire reciprocal. This module supplies that reciprocal for every
analytic L-function record, without assuming a functional equation or any
properties of its completed function.

## Main results

* `invGammaFactor_eq_prod` expresses the reciprocal as a finite product.
* `differentiable_invGammaFactor` gives entirety; `meromorphic_gammaFactor` and
  `analyticAt_gammaFactor` give meromorphy and analyticity off exceptional values.
* `gammaFactor_eq_zero_iff` and `invGammaFactor_eq_zero_iff_exists` identify the shifted
  pole lattices; `gammaFactor_ne_zero_of_forall_im_add_ne_zero`,
  `gammaFactor_ne_zero_of_forall_abs_im_lt`, `gammaFactor_ne_zero_of_forall_re_add_pos`, and
  `log_norm_gammaFactor` record nonvanishing off those lattices and the additive log-norm
  decomposition.
* `exists_norm_gammaFactor_le_and_one_le_mul_norm`: on a compact rectangle to the right of the
  shifted poles, the gamma factor is bounded above and below, uniformly over the records of a
  given degree with bounded shifts.
* `invGammaFactor_eq_zero_iff_meromorphicOrderAt_pos` characterizes zeros by positive order.
* `analyticAt_dual_gammaFactor_one_sub_div`, `differentiableOn_dual_gammaFactor_one_sub_div`: the
  dual gamma quotient `γ^∨(1 - w) / γ(w)` is analytic wherever `γ^∨` is regular at `1 - w`, in
  particular on a left half-plane free of reflected poles.
* `meromorphicOrderAt_invGammaFactor` negates orders, and `invGammaFactor_dual` describes
  compatibility with duality.

## References

* H. Iwaniec and E. Kowalski, *Analytic Number Theory* (2004), §5.1.
-/

public section

open Complex

namespace TauCeti.LFunctions.AnalyticLFunctionData

variable (d : AnalyticLFunctionData)

/-- The entire reciprocal of the archimedean gamma factor, including its pole values. -/
noncomputable def invGammaFactor (s : ℂ) : ℂ := (d.gammaFactor s)⁻¹

/-- The defining pointwise reciprocal formula. -/
theorem invGammaFactor_def (s : ℂ) : d.invGammaFactor s = (d.gammaFactor s)⁻¹ := (rfl)

/-- The reciprocal identity as an equality of functions. -/
theorem invGammaFactor_eq_inv : d.invGammaFactor = d.gammaFactor⁻¹ := (rfl)

/-- The reciprocal is the product of the shifted reciprocal gamma factors. -/
theorem invGammaFactor_eq_prod (s : ℂ) :
    d.invGammaFactor s = (d.gammaR.map fun μ ↦ (Gammaℝ (s + μ))⁻¹).prod *
      (d.gammaC.map fun ν ↦ (Gammaℂ (s + ν))⁻¹).prod := by
  simp only [invGammaFactor_def, gammaFactor_def, mul_inv, Multiset.prod_map_inv]

/-- A degree-zero record has no gamma factors, so its analytic reciprocal is one. -/
theorem invGammaFactor_eq_one_of_degree_eq_zero (hd : d.degree = 0) (s : ℂ) :
    d.invGammaFactor s = 1 := by
  have hR : d.gammaR = 0 := by
    apply Multiset.card_eq_zero.mp
    rw [degree_def] at hd
    omega
  have hC : d.gammaC = 0 := by
    apply Multiset.card_eq_zero.mp
    rw [degree_def] at hd
    omega
  simp [invGammaFactor_eq_prod, hR, hC]

/-- The analytic reciprocal is entire, including at all shifted gamma poles. -/
@[fun_prop]
theorem differentiable_invGammaFactor : Differentiable ℂ d.invGammaFactor := by
  rw [funext (d.invGammaFactor_eq_prod)]
  apply Differentiable.mul
  · apply Differentiable.fun_multisetProd
    intro μ _
    exact differentiable_Gammaℝ_inv.comp (differentiable_id.add_const μ)
  · apply Differentiable.fun_multisetProd
    intro ν _
    exact differentiable_Gammaℂ_inv.comp (differentiable_id.add_const ν)

/-- The reciprocal is analytic at every point. -/
@[fun_prop]
theorem analyticAt_invGammaFactor (s : ℂ) : AnalyticAt ℂ d.invGammaFactor s :=
  d.differentiable_invGammaFactor.analyticAt s

@[simp]
theorem inv_invGammaFactor (s : ℂ) : (d.invGammaFactor s)⁻¹ = d.gammaFactor s := by
  rw [invGammaFactor_def, inv_inv]

/-- The archimedean factor is globally meromorphic. -/
@[fun_prop]
theorem meromorphic_gammaFactor : Meromorphic d.gammaFactor := by
  intro s
  have h := (d.analyticAt_invGammaFactor s).meromorphicAt.inv
  rw [invGammaFactor_eq_inv, inv_inv] at h
  exact h

/-- The gamma factor is analytic wherever its total value is nonzero. -/
theorem analyticAt_gammaFactor {s : ℂ} (hs : d.gammaFactor s ≠ 0) :
    AnalyticAt ℂ d.gammaFactor s := by
  have h := (d.analyticAt_invGammaFactor s).inv (by simpa [invGammaFactor_def] using hs)
  rw [invGammaFactor_eq_inv, inv_inv] at h
  exact h

@[simp]
theorem invGammaFactor_eq_zero_iff (s : ℂ) :
    d.invGammaFactor s = 0 ↔ d.gammaFactor s = 0 := by
  rw [invGammaFactor_def, inv_eq_zero]

/-- The total zero values of the gamma factor occur precisely on the shifted gamma
pole lattices. They are not zeros of its meromorphic germ. -/
theorem gammaFactor_eq_zero_iff (s : ℂ) :
    d.gammaFactor s = 0 ↔
      (∃ μ ∈ d.gammaR, ∃ n : ℕ, s + μ = -(2 * (n : ℂ))) ∨
      (∃ ν ∈ d.gammaC, ∃ n : ℕ, s + ν = -(n : ℂ)) := by
  simp only [gammaFactor_def, mul_eq_zero, Multiset.prod_eq_zero_iff, Multiset.mem_map,
    Gammaℝ_eq_zero_iff, Gammaℂ_eq_zero_iff]

/-- `d.gammaFactor s` is nonzero whenever `s + μ` and `s + ν` lie off the real axis for all shifts
`μ ∈ d.gammaR` and `ν ∈ d.gammaC`. -/
theorem gammaFactor_ne_zero_of_forall_im_add_ne_zero {s : ℂ}
    (hR : ∀ μ ∈ d.gammaR, s.im + μ.im ≠ 0) (hC : ∀ ν ∈ d.gammaC, s.im + ν.im ≠ 0) :
    d.gammaFactor s ≠ 0 := by
  rw [Ne, d.gammaFactor_eq_zero_iff]
  rintro (⟨μ, hμ, n, hn⟩ | ⟨ν, hν, n, hn⟩)
  · exact hR μ hμ (by simpa using congrArg im hn)
  · exact hC ν hν (by simpa using congrArg im hn)

/-- `d.gammaFactor s` is nonzero once `|s.im|` strictly exceeds the absolute values `|μ.im|` and
`|ν.im|` of the imaginary parts of all shifts. -/
theorem gammaFactor_ne_zero_of_forall_abs_im_lt {s : ℂ}
    (hR : ∀ μ ∈ d.gammaR, |μ.im| < |s.im|) (hC : ∀ ν ∈ d.gammaC, |ν.im| < |s.im|) :
    d.gammaFactor s ≠ 0 := by
  refine d.gammaFactor_ne_zero_of_forall_im_add_ne_zero (fun μ hμ h0 ↦ ?_) (fun ν hν h0 ↦ ?_)
  · have hμs : μ.im = -s.im := by linarith
    have habs : |μ.im| = |s.im| := by rw [hμs, abs_neg]
    exact (hR μ hμ).ne habs
  · have hνs : ν.im = -s.im := by linarith
    have habs : |ν.im| = |s.im| := by rw [hνs, abs_neg]
    exact (hC ν hν).ne habs

/-- `d.gammaFactor s` is nonzero whenever every shifted real part `s.re + μ.re` and `s.re + ν.re`
is strictly positive. -/
theorem gammaFactor_ne_zero_of_forall_re_add_pos {s : ℂ}
    (hR : ∀ μ ∈ d.gammaR, 0 < s.re + μ.re) (hC : ∀ ν ∈ d.gammaC, 0 < s.re + ν.re) :
    d.gammaFactor s ≠ 0 := by
  rw [Ne, d.gammaFactor_eq_zero_iff]
  rintro (⟨μ, hμ, n, hn⟩ | ⟨ν, hν, n, hn⟩)
  · have hre : s.re + μ.re = -(2 * (n : ℝ)) := by simpa using congrArg re hn
    linarith [hR μ hμ, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  · have hre : s.re + ν.re = -(n : ℝ) := by simpa using congrArg re hn
    linarith [hC ν hν, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

/-- If `Γ_ℝ` and `1 / Γ_ℝ` are bounded by `g` on a set `K` containing every shifted point `s + μ`,
`s + ν` and `s + ν + 1`, then `‖γ(s)‖ ≤ g ^ n` and `‖γ(s)‖⁻¹ ≤ g ^ n`, where `n` is the degree,
since `Γ_ℂ(z) = Γ_ℝ(z) Γ_ℝ(z + 1)`. -/
private theorem norm_gammaFactor_le_pow_degree_and_inv_le {K : Set ℂ} {g : ℝ} (hg : 0 ≤ g)
    (hK : ∀ z ∈ K, ‖Gammaℝ z‖ ≤ g ∧ ‖(Gammaℝ z)⁻¹‖ ≤ g) {s : ℂ}
    (hR : ∀ μ ∈ d.gammaR, s + μ ∈ K) (hC : ∀ ν ∈ d.gammaC, s + ν ∈ K ∧ s + ν + 1 ∈ K) :
    ‖d.gammaFactor s‖ ≤ g ^ d.degree ∧ ‖d.gammaFactor s‖⁻¹ ≤ g ^ d.degree := by
  -- A product over a multiset of factors of norm at most `c` has norm at most `c ^ card`.
  have hprod (m : Multiset ℂ) (f : ℂ → ℂ) (c : ℝ) (h : ∀ μ ∈ m, ‖f μ‖ ≤ c) :
      ‖(m.map f).prod‖ ≤ c ^ Multiset.card m := by
    rw [Multiset.norm_prod_map]
    calc (m.map (‖f ·‖)).prod ≤ (m.map fun _ ↦ c).prod :=
          Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ ↦ norm_nonneg _) h
      _ = c ^ Multiset.card m := by rw [Multiset.map_const', Multiset.prod_replicate]
  have hC' : ∀ ν ∈ d.gammaC, ‖Gammaℂ (s + ν)‖ ≤ g * g ∧ ‖(Gammaℂ (s + ν))⁻¹‖ ≤ g * g := by
    intro ν hν
    obtain ⟨h0, h1⟩ := hC ν hν
    rw [← Gammaℝ_mul_Gammaℝ_add_one, mul_inv, norm_mul, norm_mul]
    exact ⟨mul_le_mul (hK _ h0).1 (hK _ h1).1 (norm_nonneg _) hg,
      mul_le_mul (hK _ h0).2 (hK _ h1).2 (norm_nonneg _) hg⟩
  have hpow : g ^ Multiset.card d.gammaR * (g * g) ^ Multiset.card d.gammaC = g ^ d.degree := by
    rw [degree_def, pow_add, ← sq, ← pow_mul]
  refine ⟨?_, ?_⟩
  · rw [gammaFactor_def, norm_mul, ← hpow]
    exact mul_le_mul (hprod _ _ _ fun μ hμ ↦ (hK _ (hR μ hμ)).1)
      (hprod _ _ _ fun ν hν ↦ (hC' ν hν).1) (norm_nonneg _) (by positivity)
  · rw [← norm_inv, gammaFactor_def, mul_inv, ← Multiset.prod_map_inv, ← Multiset.prod_map_inv,
      norm_mul, ← hpow]
    exact mul_le_mul (hprod _ _ _ fun μ hμ ↦ (hK _ (hR μ hμ)).2)
      (hprod _ _ _ fun ν hν ↦ (hC' ν hν).2) (norm_nonneg _) (by positivity)

/-- **The gamma factor on a compact rectangle.** Fix a degree `n`, a bound `M` for the gamma
shifts and a margin `ε > 0`. There is `G > 0` such that for every record of degree `n` whose shifts
satisfy `‖μ‖ ≤ M` and `ε ≤ a + Re μ`, the gamma factor satisfies `‖γ(s)‖ ≤ G` and
`1 ≤ G ‖γ(s)‖` on `a ≤ Re s ≤ b`, `|Im s| ≤ H`. Every point `s + μ`, and `s + ν + 1`, lies in a
fixed compact subset of `Re z > 0`. -/
theorem exists_norm_gammaFactor_le_and_one_le_mul_norm {ε : ℝ} (hε : 0 < ε) (n : ℕ)
    (M a b H : ℝ) :
    ∃ G > 0, ∀ d : AnalyticLFunctionData, d.degree = n →
      (∀ μ ∈ d.gammaR, ‖μ‖ ≤ M ∧ ε ≤ a + μ.re) → (∀ ν ∈ d.gammaC, ‖ν‖ ≤ M ∧ ε ≤ a + ν.re) →
      ∀ s : ℂ, s.re ∈ Set.Icc a b → |s.im| ≤ H →
        ‖d.gammaFactor s‖ ≤ G ∧ 1 ≤ G * ‖d.gammaFactor s‖ := by
  set K : Set ℂ := Set.Icc ε (b + M + 1) ×ℂ Set.Icc (-(H + M)) (H + M)
  have hK : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
  have hinv : ContinuousOn (fun z ↦ (Gammaℝ z)⁻¹) K :=
    differentiable_Gammaℝ_inv.continuous.continuousOn
  have hdir : ContinuousOn Gammaℝ K :=
    (hinv.inv₀ fun z hz ↦ inv_ne_zero (Gammaℝ_ne_zero_of_re_pos (hε.trans_le hz.1.1))).congr
      fun z _ ↦ (inv_inv _).symm
  obtain ⟨b₁, hb₁⟩ := hK.exists_bound_of_continuousOn hdir
  obtain ⟨b₂, hb₂⟩ := hK.exists_bound_of_continuousOn hinv
  set g := max (max b₁ b₂) 1
  have hg : 0 < g := zero_lt_one.trans_le (le_max_right _ _)
  have hKg : ∀ z ∈ K, ‖Gammaℝ z‖ ≤ g ∧ ‖(Gammaℝ z)⁻¹‖ ≤ g := fun z hz ↦
    ⟨(hb₁ z hz).trans ((le_max_left _ _).trans (le_max_left _ _)),
      (hb₂ z hz).trans ((le_max_right _ _).trans (le_max_left _ _))⟩
  refine ⟨g ^ n, by positivity, fun d hd hR hC s hs ht ↦ ?_⟩
  -- The shifted points lie in `K`.
  have hmem {μ : ℂ} (hμ : ‖μ‖ ≤ M) (hμε : ε ≤ a + μ.re) : s + μ ∈ K ∧ s + μ + 1 ∈ K := by
    have h1 := re_le_norm μ
    have h2 := abs_le.1 (abs_im_le_norm μ)
    have h3 := abs_le.1 ht
    simp only [K, mem_reProdIm, add_re, add_im, one_re, one_im, Set.mem_Icc]
    refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [hs.1, hs.2]
  obtain ⟨hup, hinvle⟩ := hd ▸ d.norm_gammaFactor_le_pow_degree_and_inv_le hg.le hKg
    (fun μ hμ ↦ (hmem (hR μ hμ).1 (hR μ hμ).2).1) (fun ν hν ↦ hmem (hC ν hν).1 (hC ν hν).2)
  have hγ0 : d.gammaFactor s ≠ 0 :=
    d.gammaFactor_ne_zero_of_forall_re_add_pos (fun μ hμ ↦ by linarith [(hR μ hμ).2, hs.1])
      (fun ν hν ↦ by linarith [(hC ν hν).2, hs.1])
  refine ⟨hup, ?_⟩
  calc (1 : ℝ) = ‖d.gammaFactor s‖⁻¹ * ‖d.gammaFactor s‖ :=
        (inv_mul_cancel₀ (norm_pos_iff.2 hγ0).ne').symm
    _ ≤ g ^ n * ‖d.gammaFactor s‖ := by gcongr

/-- The dual gamma factor is nonzero at the reflected point `1 - s` whenever every reflected
shifted real part `1 - s.re + μ.re` and `1 - s.re + ν.re` is strictly positive: conjugating a
shift leaves its real part unchanged. -/
theorem dual_gammaFactor_one_sub_ne_zero {s : ℂ}
    (hR : ∀ μ ∈ d.gammaR, 0 < 1 - s.re + μ.re) (hC : ∀ ν ∈ d.gammaC, 0 < 1 - s.re + ν.re) :
    d.dual.gammaFactor (1 - s) ≠ 0 := by
  refine d.dual.gammaFactor_ne_zero_of_forall_re_add_pos (fun μ hμ ↦ ?_) (fun ν hν ↦ ?_)
  · rw [dual_gammaR] at hμ
    obtain ⟨μ₀, hμ₀, rfl⟩ := Multiset.mem_map.mp hμ
    simpa using hR μ₀ hμ₀
  · rw [dual_gammaC] at hν
    obtain ⟨ν₀, hν₀, rfl⟩ := Multiset.mem_map.mp hν
    simpa using hC ν₀ hν₀

/-- The dual gamma quotient `z ↦ γ^∨(1 - z) / γ(z)` of the functional equation is analytic at
every `s` at which the dual gamma factor is regular at `1 - s`: the reciprocal `1 / γ` is
entire. -/
theorem analyticAt_dual_gammaFactor_one_sub_div {s : ℂ} (hγ : d.dual.gammaFactor (1 - s) ≠ 0) :
    AnalyticAt ℂ (fun z ↦ d.dual.gammaFactor (1 - z) / d.gammaFactor z) s := by
  have h : AnalyticAt ℂ (fun z ↦ d.dual.gammaFactor (1 - z) * d.invGammaFactor z) s :=
    ((d.dual.analyticAt_gammaFactor hγ).comp (by fun_prop)).mul (d.analyticAt_invGammaFactor s)
  simpa only [invGammaFactor_def, ← div_eq_mul_inv] using h

/-- The dual gamma quotient `w ↦ γ^∨(1 - w) / γ(w)` of the functional equation is holomorphic on
the half-plane `Re w < κ` whenever `κ ≤ 1 + Re μ` and `κ ≤ 1 + Re ν` for all shifts: there the
dual factor at `1 - w` has no poles. -/
theorem differentiableOn_dual_gammaFactor_one_sub_div {κ : ℝ}
    (hR : ∀ μ ∈ d.gammaR, κ ≤ 1 + μ.re) (hC : ∀ ν ∈ d.gammaC, κ ≤ 1 + ν.re) :
    DifferentiableOn ℂ (fun w ↦ d.dual.gammaFactor (1 - w) / d.gammaFactor w)
      {w | w.re < κ} := fun w (hw : w.re < κ) ↦
  (d.analyticAt_dual_gammaFactor_one_sub_div (d.dual_gammaFactor_one_sub_ne_zero
    (fun μ hμ ↦ by linarith [hR μ hμ]) (fun ν hν ↦ by linarith [hC ν hν]))).differentiableAt
    |>.differentiableWithinAt

/-- Away from the poles of `d.gammaFactor`, `log ‖d.gammaFactor s‖` is the sum of the logarithms of
the norms of its shifted `Gammaℝ` and `Gammaℂ` factors. -/
theorem log_norm_gammaFactor {s : ℂ} (hs : d.gammaFactor s ≠ 0) :
    Real.log ‖d.gammaFactor s‖ =
      (d.gammaR.map fun μ ↦ Real.log ‖Gammaℝ (s + μ)‖).sum +
        (d.gammaC.map fun ν ↦ Real.log ‖Gammaℂ (s + ν)‖).sum := by
  rw [gammaFactor_def] at hs ⊢
  have hR_ne : (d.gammaR.map fun μ ↦ Gammaℝ (s + μ)).prod ≠ 0 := left_ne_zero_of_mul hs
  have hC_ne : (d.gammaC.map fun ν ↦ Gammaℂ (s + ν)).prod ≠ 0 := right_ne_zero_of_mul hs
  have hR_mem : ∀ x ∈ (d.gammaR.map fun μ ↦ ‖Gammaℝ (s + μ)‖), x ≠ 0 := by
    intro x hx
    obtain ⟨μ, hμ, rfl⟩ := Multiset.mem_map.mp hx
    exact norm_ne_zero_iff.2 fun h0 ↦ hR_ne
      (Multiset.prod_eq_zero (by
        simpa [h0] using Multiset.mem_map_of_mem (fun μ ↦ Gammaℝ (s + μ)) hμ))
  have hC_mem : ∀ x ∈ (d.gammaC.map fun ν ↦ ‖Gammaℂ (s + ν)‖), x ≠ 0 := by
    intro x hx
    obtain ⟨ν, hν, rfl⟩ := Multiset.mem_map.mp hx
    exact norm_ne_zero_iff.2 fun h0 ↦ hC_ne
      (Multiset.prod_eq_zero (by
        simpa [h0] using Multiset.mem_map_of_mem (fun ν ↦ Gammaℂ (s + ν)) hν))
  rw [norm_mul, Real.log_mul (norm_ne_zero_iff.2 hR_ne) (norm_ne_zero_iff.2 hC_ne),
    Multiset.norm_prod, Multiset.norm_prod]
  simp only [Multiset.map_map, Function.comp_def]
  rw [Real.log_multiset_prod hR_mem, Real.log_multiset_prod hC_mem]
  simp only [Multiset.map_map, Function.comp_def]

/-- The analytic reciprocal vanishes precisely on the shifted gamma pole lattices. -/
theorem invGammaFactor_eq_zero_iff_exists (s : ℂ) :
    d.invGammaFactor s = 0 ↔
      (∃ μ ∈ d.gammaR, ∃ n : ℕ, s + μ = -(2 * (n : ℂ))) ∨
      (∃ ν ∈ d.gammaC, ∃ n : ℕ, s + ν = -(n : ℂ)) := by
  rw [invGammaFactor_eq_zero_iff, gammaFactor_eq_zero_iff]

/-- Off the poles, the analytic reciprocal cancels the gamma factor pointwise. -/
theorem invGammaFactor_mul_gammaFactor {s : ℂ} (hs : d.gammaFactor s ≠ 0) :
    d.invGammaFactor s * d.gammaFactor s = 1 := by
  rw [invGammaFactor_def, inv_mul_cancel₀ hs]

/-- Taking the analytic reciprocal negates the meromorphic order. -/
theorem meromorphicOrderAt_invGammaFactor (s : ℂ) :
    meromorphicOrderAt d.invGammaFactor s = -meromorphicOrderAt d.gammaFactor s := by
  rw [invGammaFactor_eq_inv]
  exact meromorphicOrderAt_inv

/-- The analytic reciprocal vanishes exactly when its meromorphic order is positive. -/
theorem invGammaFactor_eq_zero_iff_meromorphicOrderAt_pos (s : ℂ) :
    d.invGammaFactor s = 0 ↔ 0 < meromorphicOrderAt d.invGammaFactor s := by
  have ha := d.analyticAt_invGammaFactor s
  rw [← ha.analyticOrderAt_ne_zero, ha.meromorphicOrderAt_eq]
  cases ho : analyticOrderAt d.invGammaFactor s with
  | top => simp
  | coe n => simp [ENat.map_natCast, Nat.pos_iff_ne_zero]

/-- Duality commutes with the analytic reciprocal. -/
theorem invGammaFactor_dual (s : ℂ) :
    d.dual.invGammaFactor s = star (d.invGammaFactor (star s)) := by
  simp only [invGammaFactor_def, gammaFactor_dual, Complex.star_def, map_inv₀]

end TauCeti.LFunctions.AnalyticLFunctionData
