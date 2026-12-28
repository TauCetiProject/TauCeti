/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Appell.F1.Continuation
public import TauCeti.Analysis.SpecialFunctions.Appell.F1.EulerIntegral

/-!
# The principal branch of Appell's `F₁`

For all parameters, the regularized Appell series `𝐅₁(α; β, β′; γ; x, y)` continues analytically
from the simplex `‖x‖ + ‖y‖ < 1` to the principal domain
`Complex.appellDomain1 = {1 - x ∈ slitPlane, 1 - y ∈ slitPlane}`
(`Complex.exists_isAppellContinuation_F1`, from Euler's integral and two contiguous relations).
The principal branch `Complex.regularizedAppellF1` is the value of that continuation, unique by
`Complex.IsAppellContinuation.eqOn_appellDomain1`, and `0` off `appellDomain1`;
`Complex.appellF1` is `Γ(γ) 𝐅₁`.

## Main definitions

* `Complex.regularizedAppellF1 a b b' c x y`: the principal branch of `𝐅₁(α; β, β′; γ; x, y)`.
* `Complex.appellF1 a b b' c x y`: the principal branch of `F₁ = Γ(γ) 𝐅₁`.

## Main results

* `Complex.isAppellContinuation_regularizedAppellF1`,
  `Complex.IsAppellContinuation.regularizedAppellF1_eq`: `𝐅₁` is a continuation of the series to
  `appellDomain1`, and equals every such continuation there.
* `Complex.IsAppellContinuation.regularizedAppellF1_eq_of_eq_zero` gives equality everywhere
  for continuations that vanish off `appellDomain1`.
* `Complex.regularizedAppellF1_eq_eulerIntegral`: Euler's integral for `0 < re α < re γ` on
  `appellDomain1` (DLMF 16.15.1); `Complex.appellF1_eq_integral`: its classical form with `Γ(γ)`
  in the numerator.
* `Complex.regularizedAppellF1_eq_series`, `Complex.appellF1_eq_appellF1Series`: agreement with the
  series on the bidisc.
* `Complex.regularizedAppellF1_swap`, `Complex.appellF1_swap`: exchanging the variables together
  with `β` and `β′`.
* `Complex.regularizedAppellF1_conj`, `Complex.appellF1_conj` give conjugation for all parameters
  and variables, including off the principal domain.

The conjugation proof adapts the arguments of `Complex.regularizedGaussHypergeometric_conj`
and `Complex.regularizedAppellF1_swap`.

## References

* K. Matsumoto, Appell and Lauricella hypergeometric functions, Chapter 3 of T. H. Koornwinder
  and J. V. Stokman (eds.), *Encyclopedia of Special Functions: The Askey–Bateman Project*,
  Vol. II, Cambridge University Press, 2020, §3.3 and Thm. 3.4.1.
* NIST *Digital Library of Mathematical Functions*, Release 1.2.8, 16.15.1,
  <https://dlmf.nist.gov/16.15>.
-/

public section

namespace Complex

open scoped Classical in
/-- The principal branch of the regularized Appell function `𝐅₁(α; β, β′; γ; x, y)`, for all
complex parameters and `(x, y) ∈ appellDomain1`: the value of the analytic continuation of the
regularized series from the simplex to `appellDomain1`, which exists
(`Complex.exists_isAppellContinuation_F1`) and is unique there
(`Complex.IsAppellContinuation.eqOn_appellDomain1`). The value `0` off `appellDomain1` is junk. -/
noncomputable def regularizedAppellF1 (a b b' c x y : ℂ) : ℂ :=
  if h : ∃ f, IsAppellContinuation appellDomain1
      (fun p => regularizedAppellF1Series a b b' c p.1 p.2) f then
    if (x, y) ∈ appellDomain1 then h.choose (x, y) else 0
  else 0

/-- The principal branch of Appell's `F₁(α; β, β′; γ; x, y) = Γ(γ) 𝐅₁(α; β, β′; γ; x, y)`; the
value `0` at `γ ∈ {0, -1, -2, …}` is Mathlib's junk value of `Γ`, and off `appellDomain1` it is
the junk value of `𝐅₁`. -/
noncomputable def appellF1 (a b b' c x y : ℂ) : ℂ :=
  Gamma c * regularizedAppellF1 a b b' c x y

/-- The defining formula of `Complex.appellF1`. -/
theorem appellF1_def (a b b' c x y : ℂ) :
    appellF1 a b b' c x y = Gamma c * regularizedAppellF1 a b b' c x y := (rfl)

/-- On `appellDomain1`, `𝐅₁` is the value of any continuation of its series to `appellDomain1`. -/
theorem IsAppellContinuation.regularizedAppellF1_eq {a b b' c : ℂ} {f : ℂ × ℂ → ℂ}
    (hf : IsAppellContinuation appellDomain1
      (fun p => regularizedAppellF1Series a b b' c p.1 p.2) f)
    {x y : ℂ} (hxy : (x, y) ∈ appellDomain1) :
    regularizedAppellF1 a b b' c x y = f (x, y) := by
  have h : ∃ f, IsAppellContinuation appellDomain1
      (fun p => regularizedAppellF1Series a b b' c p.1 p.2) f := ⟨f, hf⟩
  rw [regularizedAppellF1, dite_eq_left h, ite_eq_left hxy]
  exact h.choose_spec.eqOn_appellDomain1 hf hxy

/-- Off `appellDomain1`, `𝐅₁` has the junk value `0`. -/
@[simp]
theorem regularizedAppellF1_of_notMem_appellDomain1 {a b b' c x y : ℂ}
    (hxy : (x, y) ∉ appellDomain1) : regularizedAppellF1 a b b' c x y = 0 := by
  simp [regularizedAppellF1, hxy]

/-- A continuation of the regularized series that vanishes off `appellDomain1` agrees
with the principal branch of `𝐅₁` everywhere. -/
theorem IsAppellContinuation.regularizedAppellF1_eq_of_eq_zero {a b b' c : ℂ}
    {f : ℂ × ℂ → ℂ} (hf : IsAppellContinuation appellDomain1
      (fun p => regularizedAppellF1Series a b b' c p.1 p.2) f)
    (hz : ∀ p ∉ appellDomain1, f p = 0) (p : ℂ × ℂ) :
    regularizedAppellF1 a b b' c p.1 p.2 = f p := by
  by_cases h : p ∈ appellDomain1
  · exact hf.regularizedAppellF1_eq h
  · rw [regularizedAppellF1_of_notMem_appellDomain1 h, hz _ h]

/-- Off `appellDomain1`, `F₁` has the junk value `0`. -/
@[simp]
theorem appellF1_of_notMem_appellDomain1 {a b b' c x y : ℂ} (hxy : (x, y) ∉ appellDomain1) :
    appellF1 a b b' c x y = 0 := by
  rw [appellF1_def, regularizedAppellF1_of_notMem_appellDomain1 hxy, mul_zero]

/-- `𝐅₁` continues its series analytically from the simplex to `appellDomain1`. -/
theorem isAppellContinuation_regularizedAppellF1 (a b b' c : ℂ) :
    IsAppellContinuation appellDomain1 (fun p => regularizedAppellF1Series a b b' c p.1 p.2)
      (fun p => regularizedAppellF1 a b b' c p.1 p.2) := by
  obtain ⟨f, hf⟩ := exists_isAppellContinuation_F1 a b b' c
  exact hf.congr isOpen_appellDomain1 appellSimplex_subset_appellDomain1
    fun _ hz ↦ (hf.regularizedAppellF1_eq hz).symm

/-- **Euler's integral for `𝐅₁`** (DLMF 16.15.1, regularized): for `0 < re α < re γ` and
`(x, y) ∈ appellDomain1`,
`𝐅₁(α; β, β′; γ; x, y) = (Γ(α) Γ(γ − α))⁻¹ ∫₀¹ u^{α−1} (1 − u)^{γ−α−1} (1 − xu)^{−β}
(1 − yu)^{−β′} du`. -/
theorem regularizedAppellF1_eq_eulerIntegral {a b b' c x y : ℂ} (h : (x, y) ∈ appellDomain1)
    (ha : 0 < a.re) (hac : a.re < c.re) :
    regularizedAppellF1 a b b' c x y = appellF1EulerIntegral a b b' c x y := by
  refine IsAppellContinuation.regularizedAppellF1_eq
    ⟨analyticOnNhd_appellF1EulerIntegral b b' ha hac, fun z hz ↦ ?_⟩ h
  rw [regularizedAppellF1Series_def,
    (hasSum_appellF1EulerIntegral b b' ha hac (appellSimplex_subset_appellBidisc hz)).tsum_eq]

/-- **Euler's integral for `F₁`** (DLMF 16.15.1): for `0 < re α < re γ` and
`(x, y) ∈ appellDomain1`,
`F₁(α; β, β′; γ; x, y) = Γ(γ) / (Γ(α) Γ(γ − α)) ∫₀¹ u^{α−1} (1 − u)^{γ−α−1} (1 − xu)^{−β}
(1 − yu)^{−β′} du`. -/
theorem appellF1_eq_integral {a b b' c x y : ℂ} (h : (x, y) ∈ appellDomain1) (ha : 0 < a.re)
    (hac : a.re < c.re) :
    appellF1 a b b' c x y =
      Gamma c / (Gamma a * Gamma (c - a)) *
        ∫ u : ℝ in 0..1, (u : ℂ) ^ (a - 1) * (1 - (u : ℂ)) ^ (c - a - 1) *
          ((1 - x * u) ^ (-b) * (1 - y * u) ^ (-b')) := by
  rw [appellF1_def, regularizedAppellF1_eq_eulerIntegral h ha hac, appellF1EulerIntegral_def,
    div_eq_mul_inv, mul_assoc]

/-- `𝐅₁` is the sum of its regularized series on the bidisc `max(‖x‖, ‖y‖) < 1`, for all
parameters. -/
theorem regularizedAppellF1_eq_series (a b b' c : ℂ) {x y : ℂ} (h : (x, y) ∈ appellBidisc) :
    regularizedAppellF1 a b b' c x y = regularizedAppellF1Series a b b' c x y := by
  obtain ⟨f, hf, heq⟩ := exists_analyticOnNhd_eqOn_regularizedAppellF1Series a b b' c
  rw [IsAppellContinuation.regularizedAppellF1_eq ⟨hf, heq.mono appellSimplex_subset_appellBidisc⟩
    (appellBidisc_subset_appellDomain1 h)]
  exact heq h

/-- `F₁` is the sum of its classical series `Γ(γ) 𝐅₁` on the bidisc, for all parameters. -/
theorem appellF1_eq_appellF1Series (a b b' c : ℂ) {x y : ℂ} (h : (x, y) ∈ appellBidisc) :
    appellF1 a b b' c x y = appellF1Series a b b' c x y := by
  rw [appellF1_def, appellF1Series_def, regularizedAppellF1_eq_series a b b' c h]

/-- Exchanging the variables of `𝐅₁`, for all parameters and all `(x, y)`:
`𝐅₁(α; β, β′; γ; x, y) = 𝐅₁(α; β′, β; γ; y, x)`. -/
theorem regularizedAppellF1_swap (a b b' c x y : ℂ) :
    regularizedAppellF1 a b b' c x y = regularizedAppellF1 a b' b c y x := by
  -- Both sides are continuations of the same series to `appellDomain1`, which the exchange
  -- preserves, and both vanish off it.
  have hmem {p : ℂ × ℂ} : p.swap ∈ appellDomain1 ↔ p ∈ appellDomain1 := by
    simp only [mem_appellDomain1, Prod.fst_swap, Prod.snd_swap, and_comm]
  have hg : IsAppellContinuation appellDomain1
      (fun p => regularizedAppellF1Series a b b' c p.1 p.2)
      (fun p => regularizedAppellF1 a b' b c p.2 p.1) := by
    refine ⟨fun p hp => ?_, fun p hp => ?_⟩
    · exact ((isAppellContinuation_regularizedAppellF1 a b' b c).analyticOnNhd p.swap
        (hmem.2 hp)).comp (analyticAt_snd.prod analyticAt_fst)
    · have hp' : (p.2, p.1) ∈ appellBidisc :=
        mem_appellBidisc_swap (appellSimplex_subset_appellBidisc hp)
      exact (regularizedAppellF1_eq_series _ _ _ _ hp').trans
        (regularizedAppellF1Series_swap _ _ _ _ _ _).symm
  exact hg.regularizedAppellF1_eq_of_eq_zero
    (fun p hp => regularizedAppellF1_of_notMem_appellDomain1 (mt hmem.1 hp)) (x, y)

/-- Exchanging the variables of `F₁`, for all parameters and all `(x, y)`:
`F₁(α; β, β′; γ; x, y) = F₁(α; β′, β; γ; y, x)`. -/
theorem appellF1_swap (a b b' c x y : ℂ) :
    appellF1 a b b' c x y = appellF1 a b' b c y x := by
  rw [appellF1_def, appellF1_def, regularizedAppellF1_swap]

open ComplexConjugate

/-- **Conjugation**: `𝐅₁` at conjugate parameters and variables is the conjugate of `𝐅₁`, for all
parameters and all `(x, y)`. -/
theorem regularizedAppellF1_conj (a b b' c x y : ℂ) :
    regularizedAppellF1 (conj a) (conj b) (conj b') (conj c) (conj x) (conj y) =
      conj (regularizedAppellF1 a b b' c x y) := by
  have hc (w : ℂ) : 1 - conj w ∈ slitPlane ↔ 1 - w ∈ slitPlane := by
    simpa using conj_mem_slitPlane (z := 1 - w)
  have hmem {p : ℂ × ℂ} : (conj p.1, conj p.2) ∈ appellDomain1 ↔ p ∈ appellDomain1 := by
    simp only [mem_appellDomain1, hc]
  -- `p ↦ conj 𝐅₁(α; β, β′; γ; conj p)` continues the series at the conjugate parameters
  set F : ℂ × ℂ → ℂ := fun p ↦ regularizedAppellF1 a b b' c p.1 p.2
  have hg : IsAppellContinuation appellDomain1
      (fun p ↦ regularizedAppellF1Series (conj a) (conj b) (conj b') (conj c) p.1 p.2)
      (star ∘ F ∘ star) := by
    refine ⟨fun p hp ↦ ?_, fun p hp ↦ ?_⟩
    · have h := ((isAppellContinuation_regularizedAppellF1 a b b' c).analyticOnNhd (star p)
        (by simpa [star_def] using hmem.2 hp)).star_star
      rwa [star_star] at h
    · have hb : (conj p.1, conj p.2) ∈ appellBidisc := by
        simpa using appellSimplex_subset_appellBidisc hp
      simp only [Function.comp_apply, F, Prod.fst_star, Prod.snd_star, star_def]
      rw [regularizedAppellF1_eq_series _ _ _ _ hb, ← regularizedAppellF1Series_conj, conj_conj,
        conj_conj]
  have h := hg.regularizedAppellF1_eq_of_eq_zero (fun p hp ↦ by
    simp [F, regularizedAppellF1_of_notMem_appellDomain1 (mt hmem.1 hp)])
    (conj x, conj y)
  simpa [F, star_def] using h

/-- **Conjugation** for the classical principal branch: `F₁` at conjugate parameters and
variables is the conjugate of `F₁`. -/
theorem appellF1_conj (a b b' c x y : ℂ) :
    appellF1 (conj a) (conj b) (conj b') (conj c) (conj x) (conj y) =
      conj (appellF1 a b b' c x y) := by
  simp only [appellF1_def, map_mul, regularizedAppellF1_conj, Gamma_conj]

end Complex
