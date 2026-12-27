/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Complex.KummerChart.Basic
public import TauCeti.RingTheory.Perfectoid.Chart.Presentation
import Mathlib.RingTheory.WittVector.DiscreteValuationRing
import TauCeti.Algebra.Polynomial.Derivative
import TauCeti.Analysis.Polynomial.DominantTerm
import TauCeti.Analysis.Normed.Ring.Ultra

/-!
# The different bound of a Kummer chart

Let `c` be a chart `Λ⟦z⟧ ⊆ A_inf` of `𝓞_ℂ_[p]`, with constants `Λ = W(𝔽_{p^f})`, ramification
index `e` and uniformizer `ϖ♭`, and let `P` be a monic polynomial of degree `e` over `Λ`, such as
the Eisenstein polynomial of the chart (`TauCeti.Perfectoid.Chart.exists_isEisensteinAt_mul_unit`),
for which `P(z) = E G` with `G` a unit of `A_inf` lying in the image `S` of `Λ⟦X⟧`. Write `θ(P')`
for the image of the derivative of `P` under `θ|_Λ`. Then `θ(P')(ϖ♭♯)` divides `e ϖ♭♯ ^ (e - 1)`
in `𝓞_ℂ_[p]`. Indeed `‖ϖ♭♯‖ ^ e = ‖p‖`, and `θ` of a nonzero constant has norm a power of
`‖p‖`, as `Λ` is a discrete valuation ring with uniformizer `p`. So the nonzero terms of
`θ(P')(ϖ♭♯)` have pairwise distinct norms, and the term of degree `e - 1`, which is
`e ϖ♭♯ ^ (e - 1)`, has norm at most `‖θ(P')(ϖ♭♯)‖`.

For a Kummer chart, `e ϖ♭♯ ^ (e - 1)` divides `p ^ d` with `d = differentBound`, the bound for
the different used in the depth estimates of Kisin modules. The abstract bound
`RingHom.map_aeval_derivative_X_pow_sub_dvd_pow` has the same exponent, for any pre-valuation ring
and under hypotheses of Weierstrass division and lifting of divisibility; for charts of `𝓞_ℂ_[p]`
the bound by `e ϖ♭♯ ^ (e - 1)` is sharper.

## Main results

* `TauCeti.PadicComplexInt.thetaConst_eq_zero_or_norm_eq_pow`: `θ` of a constant is `0` or has
  norm a power of `‖p‖`.
* `TauCeti.Perfectoid.Chart.norm_untilt_uniformizer_pow`: `‖ϖ♭♯‖ ^ e = ‖p‖`.
* `TauCeti.Perfectoid.Chart.eval_derivative_dvd_of_monic`: `θ(P')(ϖ♭♯) ∣ e ϖ♭♯ ^ (e - 1)` for
  every monic `P` of degree `e`.
* `TauCeti.Perfectoid.Chart.exists_seriesMap_eq_E_mul_and_eval_derivative_dvd`: some polynomial
  `P` with `P(z) = E G`, for a unit `G` of `A_inf` lying in `S`, satisfies
  `θ(P')(ϖ♭♯) ∣ e ϖ♭♯ ^ (e - 1)`.
* `TauCeti.PadicComplexInt.KummerChart.natCast_mul_untilt_pow_dvd_pow_differentBound`:
  `e ϖ♭♯ ^ (e - 1) ∣ p ^ d` for a Kummer chart.
* `TauCeti.PadicComplexInt.KummerChart.eval_derivative_dvd_pow_of_monic`,
  `TauCeti.PadicComplexInt.KummerChart.exists_seriesMap_eq_E_mul_and_eval_derivative_dvd_pow`:
  the different bound `θ(P')(ϖ♭♯) ∣ p ^ d`.

## References

* The statement of the different bound follows `New.Lift.KummerChart.exists_derivative_dvd_p_pow`
  in `src/Lib/PadicHodge/Kisin/KummerChartDeRham.lean` of
  https://github.com/leanprover-community/riemann-hypothesis at commit bc0e48a9c6, which bounds
  `θ(P'(z))` for `P = X ^ e - R` with `R` a Weierstrass remainder. Here `P` is the Eisenstein
  polynomial of the chart and the bound comes from the ultrametric inequality.
-/

public section

open Polynomial

namespace TauCeti

namespace PadicComplexInt

variable {p : ℕ} [Fact p.Prime]

/-- Let `Λ = W(𝔽_{p^f})` be the constants of a chart, `f ≠ 0`. Then `θ` of an element of `Λ` is
`0` or has norm a power of `‖p‖`: `Λ` is a discrete valuation ring with uniformizer `p`. -/
theorem thetaConst_eq_zero_or_norm_eq_pow {f : ℕ} (hf : f ≠ 0)
    (c : WittVector p (frobeniusFixedSubring (PreTilt 𝓞_ℂ_[p] p) p f)) :
    ((Perfectoid.Chart.thetaConst p 𝓞_ℂ_[p] f c : 𝓞_ℂ_[p]) : ℂ_[p]) = 0 ∨
      ∃ m : ℕ, ‖((Perfectoid.Chart.thetaConst p 𝓞_ℂ_[p] f c : 𝓞_ℂ_[p]) : ℂ_[p])‖ =
        ‖(p : ℂ_[p])‖ ^ m := by
  let := (isField_frobeniusFixedSubring (A := PreTilt 𝓞_ℂ_[p] p) (p := p) hf).toField
  let : PerfectRing (frobeniusFixedSubring (PreTilt 𝓞_ℂ_[p] p) p f) p :=
    perfectRing_frobeniusFixedSubring (PreTilt 𝓞_ℂ_[p] p) p f hf
  by_cases hc : c = 0
  · left
    rw [hc, map_zero, ZeroMemClass.coe_zero]
  -- `c = p ^ m b` with `b` a unit
  obtain ⟨m, b, rfl⟩ := WittVector.exists_eq_pow_p_mul' c hc
  right
  refine ⟨m, ?_⟩
  simp only [map_mul, map_pow, map_natCast, MulMemClass.coe_mul, SubmonoidClass.coe_pow,
    SubringClass.coe_natCast, norm_mul, norm_pow,
    PadicComplexInt.isUnit_iff_norm_coe_eq_one.mp (b.isUnit.map _), mul_one]

end PadicComplexInt

namespace Perfectoid.Chart

variable {p : ℕ} [Fact p.Prime] {f : ℕ} (c : Chart p 𝓞_ℂ_[p] f)

/-- The untilt `ϖ♭♯` of the uniformizer of a chart of `𝓞_ℂ_[p]` satisfies `‖ϖ♭♯‖ ^ e = ‖p‖`. -/
theorem norm_untilt_uniformizer_pow :
    ‖((c.uniformizer.untilt : 𝓞_ℂ_[p]) : ℂ_[p])‖ ^ c.e = ‖(p : ℂ_[p])‖ := by
  -- `ϖ♭♯ ^ e θ(A(z)) = -p` with `θ(A(z))` a unit
  have h := congrArg (fun x : 𝓞_ℂ_[p] ↦ ‖(x : ℂ_[p])‖) c.untilt_pow_mul_fontaineTheta_unitSeries
  simp only [MulMemClass.coe_mul, SubmonoidClass.coe_pow, NegMemClass.coe_neg,
    SubringClass.coe_natCast, norm_mul, norm_pow, norm_neg,
    PadicComplexInt.isUnit_iff_norm_coe_eq_one.mp c.isUnit_fontaineTheta_unitSeries,
    mul_one] at h
  exact h

/-- **The different of a chart of `𝓞_ℂ_[p]`.** For a monic polynomial `P` of degree `e` over the
constants `Λ`, the image `θ(P')` of its derivative under `θ|_Λ` satisfies
`θ(P')(ϖ♭♯) ∣ e ϖ♭♯ ^ (e - 1)`. -/
theorem eval_derivative_dvd_of_monic
    {P : Polynomial (WittVector p (frobeniusFixedSubring (PreTilt 𝓞_ℂ_[p] p) p f))}
    (hmon : P.Monic) (hdeg : P.natDegree = c.e) :
    (P.derivative.map (thetaConst p 𝓞_ℂ_[p] f)).eval c.uniformizer.untilt ∣
      c.e * c.uniformizer.untilt ^ (c.e - 1) := by
  set π := c.uniformizer.untilt
  -- the derivative of `P`, mapped to `ℂ_[p]`
  set D := P.derivative.map ((𝓞_ℂ_[p]).subtype.comp (thetaConst p 𝓞_ℂ_[p] f)) with hDdef
  have heval : (((P.derivative.map (thetaConst p 𝓞_ℂ_[p] f)).eval π : 𝓞_ℂ_[p]) : ℂ_[p]) =
      D.eval (π : ℂ_[p]) := by
    rw [hDdef, ← Polynomial.map_map, ← ValuationSubring.subtype_apply,
      ← ValuationSubring.subtype_apply π, Polynomial.eval_map_apply]
  have hD : D.natDegree < c.e := by
    rw [hDdef, ← hdeg]
    exact natDegree_map_le.trans_lt
      (natDegree_derivative_lt (by rw [hdeg]; exact c.e_ne_zero))
  have hc (i : ℕ) : D.coeff i = 0 ∨ ∃ m : ℤ, ‖D.coeff i‖ = ‖(p : ℂ_[p])‖ ^ m := by
    rw [hDdef, coeff_map, RingHom.comp_apply, ValuationSubring.subtype_apply]
    exact (PadicComplexInt.thetaConst_eq_zero_or_norm_eq_pow c.f_ne_zero _).imp_right
      fun ⟨m, hm⟩ ↦ ⟨m, by rw [zpow_natCast, hm]⟩
  -- the coefficient of degree `e - 1` of `P'` is `e`, as `P` is monic of degree `e`
  have hcoeff : D.coeff (c.e - 1) = c.e := by
    rw [hDdef, ← hdeg, coeff_map, coeff_derivative_natDegree_sub_one, hmon.leadingCoeff, one_mul,
      map_natCast]
  have key := norm_coeff_mul_pow_le_norm_eval_of_natDegree_lt
    (norm_pos_iff.mpr (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero))
    (PadicComplex.norm_p_lt_one p).ne c.norm_untilt_uniformizer_pow hD hc (c.e - 1)
  rw [hcoeff, ← heval] at key
  rw [PadicComplexInt.dvd_iff_norm_coe_le]
  simpa only [MulMemClass.coe_mul, SubmonoidClass.coe_pow, SubringClass.coe_natCast, norm_mul,
    norm_pow] using key

/-- **The different of a chart of `𝓞_ℂ_[p]`.** Some polynomial `P` over the constants `Λ`
satisfies `P(z) = E G` for a unit `G` of `A_inf` lying in `S`, and the image `θ(P')` of its
derivative under `θ|_Λ` satisfies `θ(P')(ϖ♭♯) ∣ e ϖ♭♯ ^ (e - 1)`. -/
theorem exists_seriesMap_eq_E_mul_and_eval_derivative_dvd :
    ∃ (P : Polynomial (WittVector p (frobeniusFixedSubring (PreTilt 𝓞_ℂ_[p] p) p f)))
      (G : WittVector p (PreTilt 𝓞_ℂ_[p] p)), G ∈ c.S ∧ IsUnit G ∧ c.seriesMap P = c.E * G ∧
      (P.derivative.map (thetaConst p 𝓞_ℂ_[p] f)).eval c.uniformizer.untilt ∣
        c.e * c.uniformizer.untilt ^ (c.e - 1) := by
  obtain ⟨P, U, hmon, -, hdeg, hPU⟩ := c.exists_isEisensteinAt_mul_unit
  refine ⟨P, c.seriesMap ↑U⁻¹, c.seriesMap_mem_S _, (U⁻¹).isUnit.map _, ?_,
    c.eval_derivative_dvd_of_monic hmon hdeg⟩
  have h := congrArg c.seriesMap hPU
  rw [c.seriesMap_X_pow_mul_add, map_mul] at h
  rw [h, mul_assoc, ← map_mul, Units.mul_inv, map_one, mul_one]

end Perfectoid.Chart

namespace PadicComplexInt.KummerChart

variable {p : ℕ} [Fact p.Prime] {Γ : Type*} [Group Γ]
  {j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)} {ε : PreTilt 𝓞_ℂ_[p] p} (k : KummerChart j ε)

/-- For a Kummer chart with ramification index `e` and uniformizer `ϖ♭`, `e ϖ♭♯ ^ (e - 1)`
divides `p ^ d` with `d = differentBound`. -/
theorem natCast_mul_untilt_pow_dvd_pow_differentBound :
    (k.chart.e : 𝓞_ℂ_[p]) * k.chart.uniformizer.untilt ^ (k.chart.e - 1) ∣
      (p : 𝓞_ℂ_[p]) ^ k.differentBound := by
  by_cases h1 : k.chart.e = 1
  · rw [h1, Nat.cast_one, one_mul, Nat.sub_self, pow_zero]
    exact one_dvd _
  have hπ : ‖((k.chart.uniformizer.untilt : 𝓞_ℂ_[p]) : ℂ_[p])‖ ≤ 1 :=
    PadicComplexInt.mem_iff_norm_le_one.mp k.chart.uniformizer.untilt.property
  rw [PadicComplexInt.dvd_iff_norm_coe_le]
  simp only [MulMemClass.coe_mul, SubmonoidClass.coe_pow, SubringClass.coe_natCast, norm_mul,
    norm_pow]
  rw [k.differentBound_of_ne_one h1, norm_natCast_eq_pow_multiplicity (Fact.out : p.Prime)
    (PadicComplex.norm_p_lt_one p) k.chart.e_ne_zero, ← Nat.padicValNat_def, pow_succ]
  -- `‖p‖ = ‖ϖ♭♯‖ ^ e ≤ ‖ϖ♭♯‖ ^ (e - 1)`
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (norm_nonneg _) _)
  rw [← k.chart.norm_untilt_uniformizer_pow]
  exact pow_le_pow_of_le_one (norm_nonneg _) hπ (Nat.sub_le _ _)

/-- **The different bound** for a Kummer chart. For a monic polynomial `P` of degree `e` over the
constants, `θ(P')(ϖ♭♯) ∣ p ^ d` with `d = differentBound`. -/
theorem eval_derivative_dvd_pow_of_monic
    {P : Polynomial (WittVector p (frobeniusFixedSubring (PreTilt 𝓞_ℂ_[p] p) p k.f))}
    (hmon : P.Monic) (hdeg : P.natDegree = k.chart.e) :
    (P.derivative.map (Perfectoid.Chart.thetaConst p 𝓞_ℂ_[p] k.f)).eval
      k.chart.uniformizer.untilt ∣ (p : 𝓞_ℂ_[p]) ^ k.differentBound :=
  (k.chart.eval_derivative_dvd_of_monic hmon hdeg).trans
    k.natCast_mul_untilt_pow_dvd_pow_differentBound

/-- **The different bound** for a Kummer chart. Some polynomial `P` over the constants
satisfies `P(z) = E G` for a unit `G` of `A_inf` lying in `S`, and `θ(P')(ϖ♭♯) ∣ p ^ d` with
`d = differentBound`. -/
theorem exists_seriesMap_eq_E_mul_and_eval_derivative_dvd_pow :
    ∃ (P : Polynomial (WittVector p (frobeniusFixedSubring (PreTilt 𝓞_ℂ_[p] p) p k.f)))
      (G : WittVector p (PreTilt 𝓞_ℂ_[p] p)), G ∈ k.chart.S ∧ IsUnit G ∧
      k.chart.seriesMap P = k.chart.E * G ∧
      (P.derivative.map (Perfectoid.Chart.thetaConst p 𝓞_ℂ_[p] k.f)).eval
        k.chart.uniformizer.untilt ∣ (p : 𝓞_ℂ_[p]) ^ k.differentBound := by
  obtain ⟨P, G, hG, hGu, hPG, hdvd⟩ :=
    k.chart.exists_seriesMap_eq_E_mul_and_eval_derivative_dvd
  exact ⟨P, G, hG, hGu, hPG, hdvd.trans k.natCast_mul_untilt_pow_dvd_pow_differentBound⟩

end PadicComplexInt.KummerChart

end TauCeti
