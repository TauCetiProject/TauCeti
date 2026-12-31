/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Appell.F2.Continuation
public import TauCeti.Analysis.SpecialFunctions.Appell.F2.EulerIntegral

/-!
# The principal branch of Appell's `F₂`

For all parameters, the regularized Appell series `𝐅₂(α; β, β′; γ, γ′; x, y)` continues
analytically from the simplex `‖x‖ + ‖y‖ < 1` to the principal domain
`Complex.appellDomain2 = {(x, y) | ∀ u v ∈ [0, 1], 1 - u x - v y ∈ slitPlane}`
(`Complex.exists_isAppellContinuation_F2`). The principal branch `Complex.regularizedAppellF2` is
the value of that continuation, unique by `Complex.IsAppellContinuation.eqOn_appellDomain2`, and
`0` off `appellDomain2`; `Complex.appellF2` is `Γ(γ) Γ(γ′) 𝐅₂`.

## Main definitions

* `Complex.regularizedAppellF2 a b b' c c' x y`: the principal branch of
  `𝐅₂(α; β, β′; γ, γ′; x, y)`.
* `Complex.appellF2 a b b' c c' x y`: the principal branch of `F₂ = Γ(γ) Γ(γ′) 𝐅₂`.

## Main results

* `Complex.isAppellContinuation_regularizedAppellF2`,
  `Complex.IsAppellContinuation.regularizedAppellF2_eq`: `𝐅₂` is a continuation of the series to
  `appellDomain2`, and equals every such continuation there.
* `Complex.regularizedAppellF2_eq_eulerIntegral`: Euler's double integral, for `0 < re β < re γ`
  and `0 < re β′ < re γ′`, on `appellDomain2` (DLMF 16.15.2); `Complex.appellF2_eq_integral`: its
  classical form with `Γ(γ) Γ(γ′)` in the numerator.
* `Complex.regularizedAppellF2_eq_gaussIntegral`: the single integral with a Gauss function, for
  `0 < re β < re γ`, on `appellDomain2`.
* `Complex.regularizedAppellF2_eq_series`, `Complex.appellF2_eq_appellF2Series`: agreement with the
  series on the simplex.
* `Complex.regularizedAppellF2_swap`, `Complex.appellF2_swap`: exchanging the variables together
  with `β`, `β′` and with `γ`, `γ′`.

## References

* K. Matsumoto, *Appell and Lauricella hypergeometric functions*, Chapter 3 of T. H. Koornwinder
  and J. V. Stokman (eds.), *Encyclopedia of Special Functions: The Askey–Bateman Project*,
  Vol. II, Cambridge University Press, 2020, §3.3 and Thm. 3.4.1.
* NIST *Digital Library of Mathematical Functions*, 16.15.2, <https://dlmf.nist.gov/16.15.E2>.
-/

public section

namespace Complex

open scoped Classical in
/-- The principal branch of the regularized Appell function `𝐅₂(α; β, β′; γ, γ′; x, y)`, for all
complex parameters and `(x, y) ∈ appellDomain2`: the value of the analytic continuation of the
regularized series from the simplex to `appellDomain2`, which exists
(`Complex.exists_isAppellContinuation_F2`) and is unique there
(`Complex.IsAppellContinuation.eqOn_appellDomain2`). The value `0` off `appellDomain2` is junk. -/
noncomputable def regularizedAppellF2 (a b b' c c' x y : ℂ) : ℂ :=
  if h : ∃ f, IsAppellContinuation appellDomain2
      (fun p => regularizedAppellF2Series a b b' c c' p.1 p.2) f then
    if (x, y) ∈ appellDomain2 then h.choose (x, y) else 0
  else 0

/-- The principal branch of Appell's
`F₂(α; β, β′; γ, γ′; x, y) = Γ(γ) Γ(γ′) 𝐅₂(α; β, β′; γ, γ′; x, y)`; the value `0` when `γ` or `γ′`
is in `{0, -1, -2, …}` is Mathlib's junk value of `Γ`, and off `appellDomain2` it is the junk value
of `𝐅₂`. -/
noncomputable def appellF2 (a b b' c c' x y : ℂ) : ℂ :=
  Gamma c * Gamma c' * regularizedAppellF2 a b b' c c' x y

/-- The defining formula of `Complex.appellF2`. -/
theorem appellF2_def (a b b' c c' x y : ℂ) :
    appellF2 a b b' c c' x y = Gamma c * Gamma c' * regularizedAppellF2 a b b' c c' x y := (rfl)

/-- On `appellDomain2`, `𝐅₂` is the value of any continuation of its series to `appellDomain2`. -/
theorem IsAppellContinuation.regularizedAppellF2_eq {a b b' c c' : ℂ} {f : ℂ × ℂ → ℂ}
    (hf : IsAppellContinuation appellDomain2
      (fun p => regularizedAppellF2Series a b b' c c' p.1 p.2) f)
    {x y : ℂ} (hxy : (x, y) ∈ appellDomain2) :
    regularizedAppellF2 a b b' c c' x y = f (x, y) := by
  have h : ∃ f, IsAppellContinuation appellDomain2
      (fun p => regularizedAppellF2Series a b b' c c' p.1 p.2) f := ⟨f, hf⟩
  rw [regularizedAppellF2, dite_eq_left h, ite_eq_left hxy]
  exact h.choose_spec.eqOn_appellDomain2 hf hxy

/-- Off `appellDomain2`, `𝐅₂` has the junk value `0`. -/
@[simp]
theorem regularizedAppellF2_of_notMem_appellDomain2 {a b b' c c' x y : ℂ}
    (hxy : (x, y) ∉ appellDomain2) : regularizedAppellF2 a b b' c c' x y = 0 := by
  rw [regularizedAppellF2]
  split_ifs <;> rfl

/-- Off `appellDomain2`, `F₂` has the junk value `0`. -/
@[simp]
theorem appellF2_of_notMem_appellDomain2 {a b b' c c' x y : ℂ} (hxy : (x, y) ∉ appellDomain2) :
    appellF2 a b b' c c' x y = 0 := by
  rw [appellF2_def, regularizedAppellF2_of_notMem_appellDomain2 hxy, mul_zero]

/-- `𝐅₂` continues its series analytically from the simplex to `appellDomain2`. -/
theorem isAppellContinuation_regularizedAppellF2 (a b b' c c' : ℂ) :
    IsAppellContinuation appellDomain2 (fun p => regularizedAppellF2Series a b b' c c' p.1 p.2)
      (fun p => regularizedAppellF2 a b b' c c' p.1 p.2) := by
  obtain ⟨f, hf⟩ := exists_isAppellContinuation_F2 a b b' c c'
  exact hf.congr isOpen_appellDomain2 appellSimplex_subset_appellDomain2
    fun _ hz => (hf.regularizedAppellF2_eq hz).symm

/-- **`𝐅₂` as a single integral**: for `0 < re β < re γ` and `(x, y) ∈ appellDomain2`,
`𝐅₂(α; β, β′; γ, γ′; x, y) = (Γ(β) Γ(γ − β))⁻¹
∫₀¹ u^{β−1} (1 − u)^{γ−β−1} (1 − xu)^{−α} 𝐅(α, β′; γ′; y / (1 − xu)) du`, for all `β′` and `γ′`. -/
theorem regularizedAppellF2_eq_gaussIntegral {a b b' c c' x y : ℂ} (h : (x, y) ∈ appellDomain2)
    (hb : 0 < b.re) (hbc : b.re < c.re) :
    regularizedAppellF2 a b b' c c' x y = appellF2GaussIntegral a b b' c c' x y :=
  (isAppellContinuation_appellF2GaussIntegral a b' c' hb hbc).regularizedAppellF2_eq h

/-- **Euler's integral for `𝐅₂`** (DLMF 16.15.2, regularized): when `0 < re β < re γ`,
`0 < re β′ < re γ′` and `(x, y) ∈ appellDomain2`, `𝐅₂(α; β, β′; γ, γ′; x, y)` is
`(Γ(β) Γ(β′) Γ(γ − β) Γ(γ′ − β′))⁻¹ ∫₀¹ ∫₀¹ u^{β−1} v^{β′−1} (1 − u)^{γ−β−1} (1 − v)^{γ′−β′−1}
(1 − ux − vy)^{−α} dv du`. -/
theorem regularizedAppellF2_eq_eulerIntegral {a b b' c c' x y : ℂ} (h : (x, y) ∈ appellDomain2)
    (hb : 0 < b.re) (hbc : b.re < c.re) (hb' : 0 < b'.re) (hbc' : b'.re < c'.re) :
    regularizedAppellF2 a b b' c c' x y = appellF2EulerIntegral a b b' c c' x y := by
  rw [appellF2EulerIntegral_eq_gaussIntegral a b c hb' hbc' h,
    regularizedAppellF2_eq_gaussIntegral h hb hbc]

/-- **Euler's integral for `F₂`** (DLMF 16.15.2): when `0 < re β < re γ`, `0 < re β′ < re γ′` and
`(x, y) ∈ appellDomain2`, `F₂(α; β, β′; γ, γ′; x, y)` is
`Γ(γ) Γ(γ′) / (Γ(β) Γ(β′) Γ(γ − β) Γ(γ′ − β′)) ∫₀¹ ∫₀¹ u^{β−1} v^{β′−1} (1 − u)^{γ−β−1}
(1 − v)^{γ′−β′−1} (1 − ux − vy)^{−α} dv du`. -/
theorem appellF2_eq_integral {a b b' c c' x y : ℂ} (h : (x, y) ∈ appellDomain2)
    (hb : 0 < b.re) (hbc : b.re < c.re) (hb' : 0 < b'.re) (hbc' : b'.re < c'.re) :
    appellF2 a b b' c c' x y =
      Gamma c * Gamma c' / (Gamma b * Gamma b' * Gamma (c - b) * Gamma (c' - b')) *
        ∫ u : ℝ in 0..1, ∫ v : ℝ in 0..1,
          (u : ℂ) ^ (b - 1) * (v : ℂ) ^ (b' - 1) * (1 - (u : ℂ)) ^ (c - b - 1) *
            (1 - (v : ℂ)) ^ (c' - b' - 1) * (1 - u * x - v * y) ^ (-a) := by
  rw [appellF2_def, regularizedAppellF2_eq_eulerIntegral h hb hbc hb' hbc',
    appellF2EulerIntegral_def, div_eq_mul_inv, mul_assoc (Gamma c * Gamma c')]

/-- `𝐅₂` is the sum of its regularized series on the simplex `‖x‖ + ‖y‖ < 1`, for all
parameters. -/
theorem regularizedAppellF2_eq_series (a b b' c c' : ℂ) {x y : ℂ} (h : (x, y) ∈ appellSimplex) :
    regularizedAppellF2 a b b' c c' x y = regularizedAppellF2Series a b b' c c' x y :=
  (isAppellContinuation_regularizedAppellF2 a b b' c c').eqOn_appellSimplex h

/-- `F₂` is the sum of its classical series `Γ(γ) Γ(γ′) 𝐅₂` on the simplex, for all parameters. -/
theorem appellF2_eq_appellF2Series (a b b' c c' : ℂ) {x y : ℂ} (h : (x, y) ∈ appellSimplex) :
    appellF2 a b b' c c' x y = appellF2Series a b b' c c' x y := by
  rw [appellF2_def, appellF2Series_def, regularizedAppellF2_eq_series a b b' c c' h]

/-- `𝐅₂` is symmetric under the exchange `(β, γ, x) ↔ (β′, γ′, y)`, for all parameters and
variables. -/
theorem regularizedAppellF2_swap (a b b' c c' x y : ℂ) :
    regularizedAppellF2 a b' b c' c y x = regularizedAppellF2 a b b' c c' x y := by
  by_cases h : (x, y) ∈ appellDomain2
  · have hs := isAppellContinuation_regularizedAppellF2 a b' b c' c
    refine (IsAppellContinuation.regularizedAppellF2_eq
      (f := fun p => regularizedAppellF2 a b' b c' c p.2 p.1) ⟨?_, fun p hp => ?_⟩ h).symm
    · exact hs.analyticOnNhd.comp (f := fun p : ℂ × ℂ => (p.2, p.1))
        (analyticOnNhd_snd.prod analyticOnNhd_fst) fun p hp => mem_appellDomain2_swap hp
    · exact (hs.eqOn_appellSimplex (mem_appellSimplex_swap hp)).trans
        (regularizedAppellF2Series_swap a b b' c c' p.1 p.2).symm
  · rw [regularizedAppellF2_of_notMem_appellDomain2 h,
      regularizedAppellF2_of_notMem_appellDomain2 fun h' => h (mem_appellDomain2_swap h')]

/-- `F₂` is symmetric under the exchange `(β, γ, x) ↔ (β′, γ′, y)`, for all parameters and
variables. -/
theorem appellF2_swap (a b b' c c' x y : ℂ) :
    appellF2 a b' b c' c y x = appellF2 a b b' c c' x y := by
  rw [appellF2_def, appellF2_def, regularizedAppellF2_swap, mul_comm (Gamma c')]

end Complex
