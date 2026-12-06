/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Ladyzhenskaya.Basic
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Multilinear
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.HessianEnergy
import TauCeti.MeasureTheory.Function.Lp.Duality

/-!
# The convective term of a field in `H²` in dimension two

Let `E` be a real inner product space of dimension two with its Lebesgue measure. This file
bounds the convective term `(b · ∇) v = V (b)` of the Navier–Stokes equations in `L²` when `v` has
two derivatives in `L²`, and derives the nonlinear part of the `H¹` energy estimate in the plane.

Ladyzhenskaya's inequality `‖u‖₄² ≤ ‖u‖₂ ‖∇u‖₂`
(`TauCeti.HasWeakFDerivOn.eLpNorm_four_sq_le_of_finrank_eq_two`) is stated for fields with values
in an inner product space. Applied to the two columns `V (e₁)`, `V (e₂)` of a field of operators
`V`, in an orthonormal basis `(e₁, e₂)`, it gives `‖V‖₄² ≤ 4 ‖V‖₂ ‖W‖₂` for `V` with weak derivative
`W` (`TauCeti.HasWeakFDerivOn.eLpNorm_four_sq_le_four_mul_of_finrank_eq_two`). With Hölder's
inequality `‖V (b)‖₂ ≤ ‖V‖₄ ‖b‖₄` this bounds the convective term
(`TauCeti.eLpNorm_apply_sq_le_of_finrank_eq_two`):

`‖V (b)‖₂² ≤ 4 ‖b‖₄² ‖V‖₂ ‖W‖₂`.

For the derivative `U` and the Hessian `V` of a field `u ∈ H²`, with `Δu = ∑ᵢ V (eᵢ) (eᵢ)`, the
Hessian is controlled by the Laplacian
(`TauCeti.HasWeakFDerivOn.eLpNorm_le_eLpNorm_sum_apply_apply`), and Young's inequality absorbs
the convective term into the dissipation
(`TauCeti.two_mul_abs_integral_inner_apply_le_of_finrank_eq_two`): for every `ν > 0`,

`2 |∫ ⟪(b · ∇) u, Δu⟫| ≤ ν ‖Δu‖₂² + 32 ν⁻³ ‖b‖₄⁴ ‖∇u‖₂²`.

For `b = u` Ladyzhenskaya's inequality turns the last term into `32 ν⁻³ ‖u‖₂² ‖∇u‖₂⁴`. This is
the bound behind the global `H¹` estimate of the two-dimensional Navier–Stokes equations, and it
applies equally to a mollified transporting field `b = ρ ⋆ u`, since `‖ρ ⋆ u‖₄ ≤ ‖ρ‖₁ ‖u‖₄`.

## Main statements

* `TauCeti.HasWeakFDerivOn.eLpNorm_four_sq_le_four_mul_of_finrank_eq_two`: Ladyzhenskaya's
  inequality for fields of operators.
* `TauCeti.eLpNorm_apply_sq_le_of_finrank_eq_two`: the `L²` bound of the convective term.
* `TauCeti.two_mul_abs_integral_inner_apply_le_of_finrank_eq_two`: the convective term against
  the Laplacian, absorbed into the dissipation.

## References

* O. A. Ladyzhenskaya, *The Mathematical Theory of Viscous Incompressible Flow*, Gordon and
  Breach, 1969, Chapter 1, §1, Lemma 1, and Chapter 6, §4.
* J. C. Robinson, J. L. Rodrigo, W. Sadowski, *The Three-Dimensional Navier–Stokes Equations*,
  Cambridge University Press, 2016, §6.1.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Module
open scoped ENNReal NNReal InnerProductSpace

variable {E F ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [CompleteSpace F] [Fintype ι]

/-- Ladyzhenskaya's inequality for one column `V (e)` of a field of operators, `‖e‖ = 1`. -/
private theorem eLpNorm_apply_four_sq_le (hE : finrank ℝ E = 2) {V : E → E →L[ℝ] F}
    {W : E → E →L[ℝ] E →L[ℝ] F} (hV : HasWeakFDerivOn volume ⊤ V W) (hV2 : MemLp V 2)
    (hW2 : MemLp W 2) {e : E} (he : ‖e‖ = 1) :
    eLpNorm (fun x ↦ V x e) 4 volume ^ 2 ≤ eLpNorm V 2 volume * eLpNorm W 2 volume := by
  set L := ContinuousLinearMap.apply ℝ F e
  have hle (A : E →L[ℝ] F) : ‖A e‖ ≤ ‖A‖ := by
    simpa [he] using A.le_opNorm e
  have hL : ‖L‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun A ↦ by simpa [L] using hle A
  have hLW (x : E) : ‖L.comp (W x)‖ ≤ ‖W x‖ :=
    (L.opNorm_comp_le (W x)).trans (mul_le_of_le_one_left (norm_nonneg _) hL)
  have h2 : MemLp (fun x ↦ L (V x)) 2 volume :=
    hV2.of_le_mul (c := 1) (L.continuous.comp_aestronglyMeasurable hV2.aestronglyMeasurable)
      (ae_of_all _ fun x ↦ by simpa [L] using hle (V x))
  have hWm : AEStronglyMeasurable (fun x ↦ L.comp (W x)) volume :=
    (continuous_const.clm_comp continuous_id).comp_aestronglyMeasurable hW2.aestronglyMeasurable
  have hW' : MemLp (fun x ↦ L.comp (W x)) 2 volume :=
    hW2.of_le_mul (g := W) (f := fun x ↦ L.comp (W x)) (c := 1) hWm
      (ae_of_all _ fun x ↦ (hLW x).trans_eq (one_mul _).symm)
  have h := (hV.clm_comp L).eLpNorm_four_sq_le_of_finrank_eq_two hE h2 hW'
  refine h.trans (mul_le_mul' (eLpNorm_mono h2.aestronglyMeasurable fun x ↦ ?_)
    (eLpNorm_mono (f := fun x ↦ L.comp (W x)) (g := W) hWm hLW))
  simpa [L] using hle (V x)

/-- **Ladyzhenskaya's inequality for fields of operators.** Let `E` have dimension two, and let
`V ∈ L²`, a field of operators `E →L[ℝ] F` into an inner product space, have a weak derivative
`W ∈ L²`. Then `‖V‖₄² ≤ 4 ‖V‖₂ ‖W‖₂`, with pointwise operator norms. The proof applies the scalar
inequality to the two columns of `V` in an orthonormal basis. -/
theorem HasWeakFDerivOn.eLpNorm_four_sq_le_four_mul_of_finrank_eq_two (hE : finrank ℝ E = 2)
    {V : E → E →L[ℝ] F} {W : E → E →L[ℝ] E →L[ℝ] F} (hV : HasWeakFDerivOn volume ⊤ V W)
    (hV2 : MemLp V 2) (hW2 : MemLp W 2) :
    eLpNorm V 4 volume ^ 2 ≤ 4 * (eLpNorm V 2 volume * eLpNorm W 2 volume) := by
  set b := (stdOrthonormalBasis ℝ E).reindex (finCongr hE)
  set P := eLpNorm V 2 volume * eLpNorm W 2 volume
  have hm (i : Fin 2) : AEStronglyMeasurable (fun x ↦ V x (b i)) volume :=
    (ContinuousLinearMap.apply ℝ F (b i)).continuous.comp_aestronglyMeasurable
      hV2.aestronglyMeasurable
  -- Pointwise, `‖V x‖ ≤ ‖V x (b 0)‖ + ‖V x (b 1)‖`.
  have hpt (x : E) : ‖V x‖ ≤ ‖‖V x (b 0)‖ + ‖V x (b 1)‖‖ := by
    have h := (V x).opNorm_sq_le_sum_norm_apply_sq_orthonormalBasis b
    rw [Fin.sum_univ_two] at h
    rw [Real.norm_of_nonneg (by positivity)]
    nlinarith [norm_nonneg (V x (b 0)), norm_nonneg (V x (b 1)), norm_nonneg (V x)]
  have h4 : eLpNorm V 4 volume ≤
      eLpNorm (fun x ↦ V x (b 0)) 4 volume + eLpNorm (fun x ↦ V x (b 1)) 4 volume := by
    calc eLpNorm V 4 volume ≤ eLpNorm (fun x ↦ ‖V x (b 0)‖ + ‖V x (b 1)‖) 4 volume :=
          eLpNorm_mono hV2.aestronglyMeasurable hpt
      _ ≤ eLpNorm (fun x ↦ ‖V x (b 0)‖) 4 volume + eLpNorm (fun x ↦ ‖V x (b 1)‖) 4 volume :=
          eLpNorm_add_le (by norm_num)
      _ = _ := by rw [eLpNorm_norm _ (hm 0), eLpNorm_norm _ (hm 1)]
  have hcol (i : Fin 2) := eLpNorm_apply_four_sq_le hE hV hV2 hW2 (b.orthonormal.1 i)
  have hsq := ENNReal.rpow_add_le_mul_rpow_add_rpow (eLpNorm (fun x ↦ V x (b 0)) 4 volume)
    (eLpNorm (fun x ↦ V x (b 1)) 4 volume) (p := 2) one_le_two
  simp only [ENNReal.rpow_two, show (2 : ℝ) - 1 = 1 by norm_num, ENNReal.rpow_one] at hsq
  calc eLpNorm V 4 volume ^ 2
      ≤ (eLpNorm (fun x ↦ V x (b 0)) 4 volume + eLpNorm (fun x ↦ V x (b 1)) 4 volume) ^ 2 :=
        pow_le_pow_left₀ zero_le h4 2
    _ ≤ 2 * (eLpNorm (fun x ↦ V x (b 0)) 4 volume ^ 2 +
          eLpNorm (fun x ↦ V x (b 1)) 4 volume ^ 2) := hsq
    _ ≤ 2 * (P + P) := by gcongr <;> exact hcol _
    _ = 4 * P := by ring

/-- `1 / 4 + 1 / 4 = 1 / 2`: the exponents of Hölder's inequality for the convective term. -/
private theorem holderTriple_four_four_two : ENNReal.HolderTriple 4 4 2 := ⟨by
  rw [← ENNReal.toReal_eq_toReal_iff' (by simp) (by simp),
    ENNReal.toReal_add (by simp) (by simp)]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  norm_num⟩

/-- **The convective term of a field in `H²`**, in dimension two. Let `V ∈ L²`, a field of
operators `E →L[ℝ] F`, have a weak derivative `W ∈ L²`, and let `b` be strongly measurable. Then
the convective term `(b · ∇) v = V (b)` satisfies

`‖V (b)‖₂² ≤ 4 ‖b‖₄² ‖V‖₂ ‖W‖₂`

with pointwise operator norms. When `V` and `W` are the derivative and the Hessian of a field
`v ∈ H²`, this is `‖(b · ∇) v‖₂² ≤ 4 ‖b‖₄² ‖∇v‖₂ ‖∇²v‖₂`. -/
theorem eLpNorm_apply_sq_le_of_finrank_eq_two (hE : finrank ℝ E = 2) {V : E → E →L[ℝ] F}
    {W : E → E →L[ℝ] E →L[ℝ] F} {b : E → E} (hV : HasWeakFDerivOn volume ⊤ V W)
    (hV2 : MemLp V 2) (hW2 : MemLp W 2) (hb : AEStronglyMeasurable b volume) :
    eLpNorm (fun x ↦ V x (b x)) 2 volume ^ 2 ≤
      4 * eLpNorm b 4 volume ^ 2 * (eLpNorm V 2 volume * eLpNorm W 2 volume) := by
  have := holderTriple_four_four_two
  have hH := eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (p := 4) (q := 4) (r := 2) (μ := volume)
    (fun (A : E →L[ℝ] F) (y : E) ↦ A y) 1 isBoundedBilinearMap_apply.continuous
    hV2.aestronglyMeasurable hb (ae_of_all _ fun x ↦ by simpa using (V x).le_opNorm (b x))
  rw [ENNReal.coe_one, one_mul] at hH
  calc eLpNorm (fun x ↦ V x (b x)) 2 volume ^ 2
      ≤ (eLpNorm V 4 volume * eLpNorm b 4 volume) ^ 2 := pow_le_pow_left₀ zero_le hH 2
    _ = eLpNorm b 4 volume ^ 2 * eLpNorm V 4 volume ^ 2 := by ring
    _ ≤ eLpNorm b 4 volume ^ 2 * (4 * (eLpNorm V 2 volume * eLpNorm W 2 volume)) := by
        gcongr
        exact hV.eLpNorm_four_sq_le_four_mul_of_finrank_eq_two hE hV2 hW2
    _ = _ := by ring

/-- The absorption behind `two_mul_abs_integral_inner_apply_le_of_finrank_eq_two`: if the
convective term has `L²` norm `N` with `N² ≤ 4 a d B²`, where `a` is the `L²` norm of the
gradient, `d` that of the Laplacian and `B` the `L⁴` norm of the transporting field, then
`2 N d ≤ ν d² + 32 ν⁻³ B⁴ a²`. It is Young's inequality, applied twice. -/
private theorem two_mul_mul_le_of_sq_le {ν N a d B : ℝ} (hν : 0 < ν)
    (hN2 : N ^ 2 ≤ 4 * a * d * B ^ 2) :
    2 * N * d ≤ ν * d ^ 2 + 32 / ν ^ 3 * B ^ 4 * a ^ 2 := by
  -- `2 N d ≤ ν d² / 2 + 2 N² / ν`, then `2 N² / ν ≤ 8 a d B² / ν ≤ ν d² / 2 + 32 a² B⁴ / ν³`.
  have h₁ : ν / 2 * d ^ 2 + 2 * N ^ 2 / ν - 2 * N * d = (ν * d - 2 * N) ^ 2 / (2 * ν) := by
    field_simp
    ring
  have h₂ : 2 * N ^ 2 / ν ≤ 8 * a * d * B ^ 2 / ν :=
    div_le_div_of_nonneg_right (by nlinarith) hν.le
  have h₃ : ν / 2 * d ^ 2 + 32 / ν ^ 3 * B ^ 4 * a ^ 2 - 8 * a * d * B ^ 2 / ν =
      (ν ^ 2 * d - 8 * a * B ^ 2) ^ 2 / (2 * ν ^ 3) := by
    field_simp
    ring
  nlinarith [div_nonneg (sq_nonneg (ν * d - 2 * N)) (by positivity : (0 : ℝ) ≤ 2 * ν),
    div_nonneg (sq_nonneg (ν ^ 2 * d - 8 * a * B ^ 2)) (by positivity : (0 : ℝ) ≤ 2 * ν ^ 3)]

/-- **The convective term against the Laplacian**, in dimension two. Let `u` have a weak
derivative `U ∈ L²` with a weak derivative `V ∈ L²`, let `Δu = ∑ᵢ V (eᵢ) (eᵢ)` in an orthonormal
basis `(eᵢ)`, and let `b ∈ L⁴`. For every `ν > 0`,

`2 |∫ ⟪(b · ∇) u, Δu⟫| ≤ ν ‖Δu‖₂² + 32 ν⁻³ ‖b‖₄⁴ ‖U‖₂²`.

For `b = u`, Ladyzhenskaya's inequality `‖u‖₄² ≤ ‖u‖₂ ‖U‖₂` makes the last term
`32 ν⁻³ ‖u‖₂² ‖U‖₂⁴`: this is the nonlinear part of the energy estimate
`d/dt ‖∇u‖₂² + ν ‖Δu‖₂² ≤ 32 ν⁻³ ‖u‖₂² ‖∇u‖₂⁴` of the two-dimensional Navier–Stokes equations. -/
theorem two_mul_abs_integral_inner_apply_le_of_finrank_eq_two (hE : finrank ℝ E = 2) {ν : ℝ}
    (hν : 0 < ν) {u b : E → E} {U : E → E →L[ℝ] E} {V : E → E →L[ℝ] E →L[ℝ] E}
    (hu : HasWeakFDerivOn volume ⊤ u U) (hU : HasWeakFDerivOn volume ⊤ U V) (hU2 : MemLp U 2)
    (hV2 : MemLp V 2) (hb : MemLp b 4) (e : OrthonormalBasis ι ℝ E) :
    2 * |∫ x, ⟪U x (b x), ∑ i, V x (e i) (e i)⟫_ℝ| ≤
      ν * (eLpNorm (fun x ↦ ∑ i, V x (e i) (e i)) 2 volume).toReal ^ 2 +
        32 / ν ^ 3 * (eLpNorm b 4 volume).toReal ^ 4 * (eLpNorm U 2 volume).toReal ^ 2 := by
  set Δ : E → E := fun x ↦ ∑ i, V x (e i) (e i)
  have hΔ : MemLp Δ 2 volume := memLp_finsetSum _ fun i _ ↦
    hV2.of_le_mul (g := V) (f := fun x ↦ V x (e i) (e i)) (c := ‖e i‖ * ‖e i‖)
      (((ContinuousLinearMap.apply ℝ E (e i)).continuous.comp
        (ContinuousLinearMap.apply ℝ (E →L[ℝ] E) (e i)).continuous).comp_aestronglyMeasurable
          hV2.aestronglyMeasurable)
      (ae_of_all _ fun x ↦ ((V x).le_opNorm₂ (e i) (e i)).trans_eq (by ring))
  -- The Hessian is controlled by the Laplacian: `‖V‖₂ ≤ ‖Δu‖₂`.
  have hw := hu.eLpNorm_le_eLpNorm_sum_apply_apply hU hU2 hV2 e
  -- `‖(b · ∇) u‖₂² ≤ 4 ‖b‖₄² ‖U‖₂ ‖Δu‖₂`, all finite.
  have hB : eLpNorm (fun x ↦ U x (b x)) 2 volume ^ 2 ≤
      4 * eLpNorm b 4 volume ^ 2 * (eLpNorm U 2 volume * eLpNorm Δ 2 volume) := by
    refine (eLpNorm_apply_sq_le_of_finrank_eq_two hE hU hU2 hV2 hb.aestronglyMeasurable).trans ?_
    gcongr
  have hfin : 4 * eLpNorm b 4 volume ^ 2 * (eLpNorm U 2 volume * eLpNorm Δ 2 volume) ≠ ∞ := by
    have := hb.eLpNorm_ne_top
    have := hU2.eLpNorm_ne_top
    have := hΔ.eLpNorm_ne_top
    finiteness
  have hNfin : eLpNorm (fun x ↦ U x (b x)) 2 volume ≠ ∞ := by
    intro h
    rw [h, ENNReal.top_pow two_ne_zero] at hB
    exact hfin (top_le_iff.1 hB)
  -- Cauchy–Schwarz in `L²`: `|∫ ⟪(b · ∇) u, Δu⟫| ≤ ‖(b · ∇) u‖₂ ‖Δu‖₂`.
  have hI : |∫ x, ⟪U x (b x), Δ x⟫_ℝ| ≤
      (eLpNorm (fun x ↦ U x (b x)) 2 volume).toReal * (eLpNorm Δ 2 volume).toReal := by
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top hNfin hΔ.eLpNorm_ne_top)
      (enorm_integral_inner_le (𝕜 := ℝ) (p := 2) (q := 2) (μ := volume)
        (u := fun x ↦ U x (b x)) (v := Δ))
    rwa [ENNReal.toReal_mul, toReal_eNorm, Real.norm_eq_abs] at h
  have hN := ENNReal.toReal_mono hfin hB
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofNat] at hN
  have key := two_mul_mul_le_of_sq_le (a := (eLpNorm U 2 volume).toReal)
    (d := (eLpNorm Δ 2 volume).toReal) (B := (eLpNorm b 4 volume).toReal) hν
    (by nlinarith [hN])
  nlinarith [hI, ENNReal.toReal_nonneg (a := eLpNorm Δ 2 volume)]

end TauCeti
