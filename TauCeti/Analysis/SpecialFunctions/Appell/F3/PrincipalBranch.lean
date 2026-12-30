/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Appell.F3.Continuation
public import TauCeti.Analysis.SpecialFunctions.Appell.F3.EulerIntegral

/-!
# The principal branch of Appell's `F₃`

For all parameters, the regularized Appell series `𝐅₃(α, α′; β, β′; γ; x, y)` continues analytically
from the simplex `‖x‖ + ‖y‖ < 1` to the principal domain
`Complex.appellDomain1 = {1 - x ∈ slitPlane, 1 - y ∈ slitPlane}`
(`Complex.exists_isAppellContinuation_F3`). The principal branch `Complex.regularizedAppellF3` is
the value of that continuation, unique by `Complex.IsAppellContinuation.eqOn_appellDomain1`, and
`0` off `appellDomain1`; `Complex.appellF3` is `Γ(γ) 𝐅₃`.

## Main definitions

* `Complex.regularizedAppellF3 a a' b b' c x y`: the principal branch of
  `𝐅₃(α, α′; β, β′; γ; x, y)`.
* `Complex.appellF3 a a' b b' c x y`: the principal branch of `F₃ = Γ(γ) 𝐅₃`.

## Main results

* `Complex.isAppellContinuation_regularizedAppellF3`,
  `Complex.IsAppellContinuation.regularizedAppellF3_eq`: `𝐅₃` is a continuation of the series to
  `appellDomain1`, and equals every such continuation there.
* `Complex.regularizedAppellF3_eq_eulerIntegral`: Euler's integral over the triangle, for `re β`,
  `re β′` and `re (γ − β − β′)` positive, on `appellDomain1` (DLMF 16.15.3);
  `Complex.appellF3_eq_integral`: its classical form with `Γ(γ)` in the numerator.
* `Complex.regularizedAppellF3_eq_gaussIntegral`: the single integral with a Gauss function, for
  `0 < re β < re γ`, on `appellDomain1`.
* `Complex.regularizedAppellF3_eq_series`, `Complex.appellF3_eq_appellF3Series`: agreement with the
  series on the bidisc.

## References

* K. Matsumoto, *Appell and Lauricella hypergeometric functions*, Chapter 3 of T. H. Koornwinder
  and J. V. Stokman (eds.), *Encyclopedia of Special Functions: The Askey–Bateman Project*,
  Vol. II, Cambridge University Press, 2020, §3.3 and Thm. 3.4.1.
* NIST *Digital Library of Mathematical Functions*, 16.15.3, <https://dlmf.nist.gov/16.15.E3>.
-/

public section

namespace Complex

open scoped Classical in
/-- The principal branch of the regularized Appell function `𝐅₃(α, α′; β, β′; γ; x, y)`, for all
complex parameters and `(x, y) ∈ appellDomain1`: the value of the analytic continuation of the
regularized series from the simplex to `appellDomain1`, which exists
(`Complex.exists_isAppellContinuation_F3`) and is unique there
(`Complex.IsAppellContinuation.eqOn_appellDomain1`). The value `0` off `appellDomain1` is junk. -/
noncomputable def regularizedAppellF3 (a a' b b' c x y : ℂ) : ℂ :=
  if h : ∃ f, IsAppellContinuation appellDomain1
      (fun p => regularizedAppellF3Series a a' b b' c p.1 p.2) f then
    if (x, y) ∈ appellDomain1 then h.choose (x, y) else 0
  else 0

/-- The principal branch of Appell's `F₃(α, α′; β, β′; γ; x, y) = Γ(γ) 𝐅₃(α, α′; β, β′; γ; x, y)`;
the value `0` at `γ ∈ {0, -1, -2, …}` is Mathlib's junk value of `Γ`, and off `appellDomain1` it is
the junk value of `𝐅₃`. -/
noncomputable def appellF3 (a a' b b' c x y : ℂ) : ℂ :=
  Gamma c * regularizedAppellF3 a a' b b' c x y

/-- The defining formula of `Complex.appellF3`. -/
theorem appellF3_def (a a' b b' c x y : ℂ) :
    appellF3 a a' b b' c x y = Gamma c * regularizedAppellF3 a a' b b' c x y := (rfl)

/-- On `appellDomain1`, `𝐅₃` is the value of any continuation of its series to `appellDomain1`. -/
theorem IsAppellContinuation.regularizedAppellF3_eq {a a' b b' c : ℂ} {f : ℂ × ℂ → ℂ}
    (hf : IsAppellContinuation appellDomain1
      (fun p => regularizedAppellF3Series a a' b b' c p.1 p.2) f)
    {x y : ℂ} (hxy : (x, y) ∈ appellDomain1) :
    regularizedAppellF3 a a' b b' c x y = f (x, y) := by
  have h : ∃ f, IsAppellContinuation appellDomain1
      (fun p => regularizedAppellF3Series a a' b b' c p.1 p.2) f := ⟨f, hf⟩
  rw [regularizedAppellF3, dite_eq_left h, ite_eq_left hxy]
  exact h.choose_spec.eqOn_appellDomain1 hf hxy

/-- Off `appellDomain1`, `𝐅₃` has the junk value `0`. -/
@[simp]
theorem regularizedAppellF3_of_notMem_appellDomain1 {a a' b b' c x y : ℂ}
    (hxy : (x, y) ∉ appellDomain1) : regularizedAppellF3 a a' b b' c x y = 0 := by
  simp [regularizedAppellF3, hxy]

/-- Off `appellDomain1`, `F₃` has the junk value `0`. -/
@[simp]
theorem appellF3_of_notMem_appellDomain1 {a a' b b' c x y : ℂ} (hxy : (x, y) ∉ appellDomain1) :
    appellF3 a a' b b' c x y = 0 := by
  rw [appellF3_def, regularizedAppellF3_of_notMem_appellDomain1 hxy, mul_zero]

/-- `𝐅₃` continues its series analytically from the simplex to `appellDomain1`. -/
theorem isAppellContinuation_regularizedAppellF3 (a a' b b' c : ℂ) :
    IsAppellContinuation appellDomain1 (fun p => regularizedAppellF3Series a a' b b' c p.1 p.2)
      (fun p => regularizedAppellF3 a a' b b' c p.1 p.2) := by
  obtain ⟨f, hf⟩ := exists_isAppellContinuation_F3 a a' b b' c
  exact hf.congr isOpen_appellDomain1 appellSimplex_subset_appellDomain1
    fun _ hz => (hf.regularizedAppellF3_eq hz).symm

/-- **`𝐅₃` as a single integral**: for `0 < re β < re γ` and `(x, y) ∈ appellDomain1`,
`𝐅₃(α, α′; β, β′; γ; x, y) =
(Γ(β))⁻¹ ∫₀¹ u^{β−1} (1 − u)^{γ−β−1} (1 − xu)^{−α} 𝐅(α′, β′; γ − β; y(1 − u)) du`, for every
`β′`. -/
theorem regularizedAppellF3_eq_gaussIntegral {a a' b b' c x y : ℂ} (h : (x, y) ∈ appellDomain1)
    (hb : 0 < b.re) (hbc : b.re < c.re) :
    regularizedAppellF3 a a' b b' c x y = appellF3GaussIntegral a a' b b' c x y :=
  (isAppellContinuation_appellF3GaussIntegral a a' b' hb hbc).regularizedAppellF3_eq h

/-- **Euler's integral for `𝐅₃`** (DLMF 16.15.3, regularized): when `re β`, `re β′` and
`re (γ − β − β′)` are positive and `(x, y) ∈ appellDomain1`, `𝐅₃(α, α′; β, β′; γ; x, y)` is
`(Γ(β) Γ(β′) Γ(γ − β − β′))⁻¹ ∫∫ u^{β−1} v^{β′−1} (1 − u − v)^{γ−β−β′−1} (1 − ux)^{−α}
(1 − vy)^{−α′} du dv` over the triangle `u ≥ 0`, `v ≥ 0`, `u + v ≤ 1`. -/
theorem regularizedAppellF3_eq_eulerIntegral {a a' b b' c x y : ℂ} (h : (x, y) ∈ appellDomain1)
    (hb : 0 < b.re) (hb' : 0 < b'.re) (hc : 0 < (c - b - b').re) :
    regularizedAppellF3 a a' b b' c x y = appellF3EulerIntegral a a' b b' c x y := by
  rw [appellF3EulerIntegral_eq_gaussIntegral a a' hb hb' hc h]
  refine regularizedAppellF3_eq_gaussIntegral h hb ?_
  simp only [sub_re] at hc
  linarith

/-- **Euler's integral for `F₃`** (DLMF 16.15.3): when `re β`, `re β′` and `re (γ − β − β′)` are
positive and `(x, y) ∈ appellDomain1`, `F₃(α, α′; β, β′; γ; x, y)` is
`Γ(γ) / (Γ(β) Γ(β′) Γ(γ − β − β′)) ∫∫ u^{β−1} v^{β′−1} (1 − u − v)^{γ−β−β′−1} (1 − ux)^{−α}
(1 − vy)^{−α′} du dv` over the triangle `u ≥ 0`, `v ≥ 0`, `u + v ≤ 1`. -/
theorem appellF3_eq_integral {a a' b b' c x y : ℂ} (h : (x, y) ∈ appellDomain1)
    (hb : 0 < b.re) (hb' : 0 < b'.re) (hc : 0 < (c - b - b').re) :
    appellF3 a a' b b' c x y =
      Gamma c / (Gamma b * Gamma b' * Gamma (c - b - b')) * ∫ p in appellTriangle,
        (p.1 : ℂ) ^ (b - 1) * (p.2 : ℂ) ^ (b' - 1) * (1 - (p.1 : ℂ) - p.2) ^ (c - b - b' - 1) *
          (1 - p.1 * x) ^ (-a) * (1 - p.2 * y) ^ (-a') := by
  rw [appellF3_def, regularizedAppellF3_eq_eulerIntegral h hb hb' hc, appellF3EulerIntegral_def,
    div_eq_mul_inv, mul_assoc (Gamma c)]

/-- `𝐅₃` is the sum of its regularized series on the bidisc `max(‖x‖, ‖y‖) < 1`, for all
parameters. -/
theorem regularizedAppellF3_eq_series (a a' b b' c : ℂ) {x y : ℂ} (h : (x, y) ∈ appellBidisc) :
    regularizedAppellF3 a a' b b' c x y = regularizedAppellF3Series a a' b b' c x y := by
  obtain ⟨f, hf, heq⟩ := exists_analyticOnNhd_eqOn_regularizedAppellF3Series a a' b b' c
  rw [IsAppellContinuation.regularizedAppellF3_eq ⟨hf, heq.mono appellSimplex_subset_appellBidisc⟩
    (appellBidisc_subset_appellDomain1 h)]
  exact heq h

/-- `F₃` is the sum of its classical series `Γ(γ) 𝐅₃` on the bidisc, for all parameters. -/
theorem appellF3_eq_appellF3Series (a a' b b' c : ℂ) {x y : ℂ} (h : (x, y) ∈ appellBidisc) :
    appellF3 a a' b b' c x y = appellF3Series a a' b b' c x y := by
  rw [appellF3_def, appellF3Series_def, regularizedAppellF3_eq_series a a' b b' c h]

end Complex
