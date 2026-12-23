/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.RadialFunction
public import TauCeti.Analysis.PDE.Yamabe.Bubble.Homogeneous
public import TauCeti.Analysis.PDE.Yamabe.Bubble.SobolevQuotient
public import TauCeti.Analysis.PDE.Yamabe.SharpSobolev
public import TauCeti.Analysis.Sobolev.Homogeneous.H1.Basic
import TauCeti.Analysis.Sobolev.Homogeneous.Diamagnetic
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# The ground state `W` of the energy-critical equations

On a finite-dimensional real inner product space `E` of dimension `n > 2`, the **ground state** is

`W(x) = (1 + ‖x‖² / (n (n - 2))) ^ (-(n - 2) / 2)`.

It is the normalization of the Aubin–Talenti bubbles `U_{t,b}` (`TauCeti.Yamabe.bubble`) that
solves the critical Lane–Emden equation without constants,

`-ΔW = W ^ (pₙ - 1)`, where `pₙ - 1 = (n + 2) / (n - 2)`,

`pₙ = 2 n / (n - 2)` being the critical Sobolev exponent (`TauCeti.Yamabe.criticalExponent`).
Its kinetic energy `‖∇W‖₂²` (`TauCeti.Yamabe.kineticEnergyW`) and its energy
(`TauCeti.Yamabe.energyW`) are the thresholds of the focusing energy-critical Schrödinger and wave
equations, `i∂ₜu + Δu = -|u|^{pₙ - 2} u` and `∂ₜ²u - Δu = |u|^{pₙ - 2} u`. Below them Kenig and
Merle prove global existence and scattering in dimensions `3`, `4` and `5`: for radial data of
the Schrödinger equation (2006) and for all data of the wave equation (2008).

Writing `t = √(n (n - 2))`, the ground state is the multiple
`W = (n (n - 2) / 4) ^ ((n - 2) / 4) U_{t,0}` of the bubble of scale `t` centred at the origin
(`TauCeti.Yamabe.groundStateW_eq_mul_bubble`), and the multiple is the one for which the
factor `n (n - 2) / 4` of the bubble equation `-ΔU = (n (n - 2) / 4) U ^ (pₙ - 1)` disappears.
The identities for `W` follow from those for the bubbles by scaling:

`‖∇W‖₂² = ∫ W ^ pₙ = (n (n - 2) / 4) ^ (n / 2) |Sⁿ|`,

with `|Sⁿ| = 2 π ^ ((n + 1) / 2) / Γ((n + 1) / 2)` the area of the unit sphere of `ℝⁿ⁺¹`
(`TauCeti.roundSphereVolume`), so the energy of the focusing equations at `W` is
`‖∇W‖₂² / 2 - ∫ W ^ pₙ / pₙ = ‖∇W‖₂² / n`. Since `W` is an extremal of the sharp Sobolev
inequality, that inequality takes the form

`(∫ |u| ^ pₙ) ^ (2 / pₙ) ‖∇W‖₂² ≤ (∫ W ^ pₙ) ^ (2 / pₙ) ‖∇u‖₂²`

for every real `u` in the homogeneous space `D^{1,2}` (`TauCeti.D1p0`), to which `W` itself
belongs in every dimension `n > 2`, although it is square integrable only for `n > 4`. Through
the diamagnetic inequality `|∇|f|| ≤ |∇f|` the same inequality holds, with the same constant, for
every complex `f` in the homogeneous space `\dot H^1` (`TauCeti.HomogeneousH1`).

## Main declarations

* `TauCeti.Yamabe.groundStateW`: the ground state `W`.
* `TauCeti.Yamabe.groundStateW_pos`, `TauCeti.Yamabe.contDiff_groundStateW`,
  `TauCeti.Yamabe.isRadial_groundStateW`, `TauCeti.Yamabe.groundStateW_le_of_norm_le`: `W` is
  positive, smooth, radial and decreasing in `‖x‖`, with maximum `W(0) = 1`.
* `TauCeti.Yamabe.groundStateW_eq_mul_bubble`: `W` as a multiple of a bubble.
* `TauCeti.Yamabe.hasFDerivAt_groundStateW`: the differential of `W`.
* `TauCeti.Yamabe.neg_laplacian_groundStateW`: the equation `-ΔW = W ^ (pₙ - 1)`.
* `TauCeti.Yamabe.kineticEnergyW`, `TauCeti.Yamabe.energyW`: the kinetic energy and the energy
  of `W`.
* `TauCeti.Yamabe.integral_groundStateW_rpow_criticalExponent`,
  `TauCeti.Yamabe.kineticEnergyW_eq_rpow_mul_roundSphereVolume`: the identities
  `∫ W ^ pₙ = ‖∇W‖₂² = (n (n - 2) / 4) ^ (n / 2) |Sⁿ|`, and
  `TauCeti.Yamabe.energyW_eq_kineticEnergyW_div_finrank` for the energy.
* `TauCeti.Yamabe.exists_sobolevEmbeddingL_ae_eq_groundStateW`: `W` lies in `D^{1,2}`.
* `TauCeti.Yamabe.rpow_integral_sobolevEmbeddingL_mul_kineticEnergyW_le`:
  the sharp Sobolev inequality normalized by `W`.
* `TauCeti.Yamabe.rpow_integral_norm_sobolevEmbeddingL_mul_kineticEnergyW_le`: the same
  inequality for complex `f ∈ \dot H^1`.

## References

* C. E. Kenig and F. Merle, *Global well-posedness, scattering and blow-up for the
  energy-critical, focusing, non-linear Schrödinger equation in the radial case*, Invent. Math.
  166 (2006), 645–675, (3.1)–(3.3) and the identities on p. 8.
* C. E. Kenig and F. Merle, *Global well-posedness, scattering and blow-up for the
  energy-critical focusing non-linear wave equation*, Acta Math. 201 (2008), 147–212.
* T. Aubin, *Problèmes isopérimétriques et espaces de Sobolev*, J. Differential Geom. 11 (1976).
* G. Talenti, *Best constant in Sobolev inequality*, Ann. Mat. Pura Appl. 110 (1976), 353–372.
-/

public section

noncomputable section

namespace TauCeti.Yamabe

open InnerProductSpace Laplacian MeasureTheory Module Real Set TopologicalSpace
open scoped ENNReal Gradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable (E) in
/-- The **ground state** `W(x) = (1 + ‖x‖² / (n (n - 2))) ^ (-(n - 2) / 2)` of the critical
equation `-ΔW = W ^ ((n + 2) / (n - 2))`, where `n` is the dimension of `E`. It is meaningful for
`n > 2`; in lower dimensions the formula is evaluated with Lean's conventions. -/
def groundStateW (x : E) : ℝ :=
  (1 + ‖x‖ ^ 2 / (finrank ℝ E * (finrank ℝ E - 2))) ^ (-((finrank ℝ E : ℝ) - 2) / 2)

/-- Unfolding lemma for `TauCeti.Yamabe.groundStateW`. -/
theorem groundStateW_apply (x : E) :
    groundStateW E x =
      (1 + ‖x‖ ^ 2 / (finrank ℝ E * (finrank ℝ E - 2))) ^ (-((finrank ℝ E : ℝ) - 2) / 2) :=
  (rfl)

/-- `W(0) = 1`. -/
@[simp]
theorem groundStateW_zero : groundStateW E 0 = 1 := by
  simp [groundStateW_apply]

/-- In every dimension other than `1`, `0 ≤ n (n - 2)`. -/
private theorem finrank_mul_sub_two_nonneg (hn : finrank ℝ E ≠ 1) :
    0 ≤ (finrank ℝ E : ℝ) * (finrank ℝ E - 2) := by
  rcases Nat.lt_or_ge (finrank ℝ E) 2 with h | h
  · simp [show finrank ℝ E = 0 by omega]
  · have h2 : (2 : ℝ) ≤ finrank ℝ E := by exact_mod_cast h
    exact mul_nonneg (by linarith) (by linarith)

/-- In dimension `n > 2`, `0 < n (n - 2)`. -/
private theorem finrank_mul_sub_two_pos (hn : 2 < finrank ℝ E) :
    0 < (finrank ℝ E : ℝ) * (finrank ℝ E - 2) := by
  have h2 : (2 : ℝ) < finrank ℝ E := by exact_mod_cast hn
  exact mul_pos (by linarith) (by linarith)

/-- In dimension `n > 2`, `n - 2 ≠ 0`. -/
private theorem finrank_sub_two_ne_zero (hn : 2 < finrank ℝ E) : (finrank ℝ E : ℝ) - 2 ≠ 0 :=
  (sub_pos.2 (by exact_mod_cast hn : (2 : ℝ) < finrank ℝ E)).ne'

/-- In dimension `n > 2`, `0 < √(n (n - 2))`. -/
private theorem sqrt_finrank_mul_sub_two_pos (hn : 2 < finrank ℝ E) :
    0 < √((finrank ℝ E : ℝ) * (finrank ℝ E - 2)) :=
  Real.sqrt_pos.2 (finrank_mul_sub_two_pos hn)

/-- In every dimension other than `1`, the base `1 + ‖x‖² / (n (n - 2))` of `W` is positive. -/
private theorem one_add_norm_sq_div_pos (hn : finrank ℝ E ≠ 1) (x : E) :
    0 < 1 + ‖x‖ ^ 2 / (finrank ℝ E * (finrank ℝ E - 2) : ℝ) := by
  have := div_nonneg (sq_nonneg ‖x‖) (finrank_mul_sub_two_nonneg hn)
  linarith

/-- `W` is positive, in every dimension other than `1`. -/
theorem groundStateW_pos (hn : finrank ℝ E ≠ 1) (x : E) : 0 < groundStateW E x :=
  Real.rpow_pos_of_pos (one_add_norm_sq_div_pos hn x) _

/-- `W` is smooth, in every dimension other than `1`. -/
theorem contDiff_groundStateW (hn : finrank ℝ E ≠ 1) {m : WithTop ℕ∞} :
    ContDiff ℝ m (groundStateW E) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  have hcd : ContDiffAt ℝ m
      (fun y : E ↦ 1 + ‖y‖ ^ 2 / (finrank ℝ E * (finrank ℝ E - 2) : ℝ)) x :=
    contDiffAt_const.add ((contDiff_id.norm_sq ℝ).contDiffAt.div_const _)
  exact hcd.rpow_const_of_ne (one_add_norm_sq_div_pos hn x).ne'

/-- `W` is radial. -/
theorem isRadial_groundStateW : (groundStateW E).IsRadial := by
  rw [Function.isRadial_def]
  intro x y hxy
  simp only [groundStateW_apply, hxy]

/-- `W` is decreasing in `‖x‖`, in every dimension `n ≥ 2`. -/
theorem groundStateW_le_of_norm_le (hn : 2 ≤ finrank ℝ E) {x y : E} (hxy : ‖x‖ ≤ ‖y‖) :
    groundStateW E y ≤ groundStateW E x := by
  have h2 : (2 : ℝ) ≤ finrank ℝ E := by exact_mod_cast hn
  rw [groundStateW_apply, groundStateW_apply]
  refine Real.rpow_le_rpow_of_nonpos (one_add_norm_sq_div_pos (by omega) x) ?_
    (div_nonpos_of_nonpos_of_nonneg (by linarith) zero_le_two)
  exact add_le_add_right (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hxy 2)
    (finrank_mul_sub_two_nonneg (by omega))) 1

/-- `W ≤ 1`, in every dimension `n ≥ 2`: the maximum of `W` is `W(0) = 1`. -/
theorem groundStateW_le_one (hn : 2 ≤ finrank ℝ E) (x : E) : groundStateW E x ≤ 1 := by
  simpa using groundStateW_le_of_norm_le hn (x := 0) (y := x) (by simp)

/-- **`W` is a bubble**: in dimension `n > 2`, `W = (n (n - 2) / 4) ^ ((n - 2) / 4) U_{t,0}` with
`t = √(n (n - 2))`. -/
theorem groundStateW_eq_mul_bubble (hn : 2 < finrank ℝ E) :
    groundStateW E = fun x ↦
      ((finrank ℝ E : ℝ) * (finrank ℝ E - 2) / 4) ^ (((finrank ℝ E : ℝ) - 2) / 4) *
        bubble √((finrank ℝ E : ℝ) * (finrank ℝ E - 2)) 0 x := by
  funext x
  set d : ℝ := (finrank ℝ E : ℝ) * (finrank ℝ E - 2) with hd_def
  have hd : 0 < d := finrank_mul_sub_two_pos hn
  have hsq : √d ^ 2 = d := Real.sq_sqrt hd.le
  have hc : (d / 4) ^ (((finrank ℝ E : ℝ) - 2) / 4) = (√d / 2) ^ (((finrank ℝ E : ℝ) - 2) / 2) := by
    rw [show d / 4 = (√d / 2) ^ (2 : ℝ) by rw [Real.rpow_two, div_pow, hsq]; norm_num,
      ← Real.rpow_mul (by positivity)]
    ring_nf
  rw [hc, groundStateW_apply, bubble_apply, sub_zero, ← Real.mul_rpow (by positivity)
    (by positivity), neg_div, Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity)]
  congr 1
  rw [← hd_def, show √d / 2 * (2 * √d / (√d ^ 2 + ‖x‖ ^ 2)) = √d ^ 2 / (√d ^ 2 + ‖x‖ ^ 2) by ring,
    hsq]
  field_simp

variable (E) in
/-- The constant `c = (n (n - 2) / 4) ^ ((n - 2) / 4)` of
`TauCeti.Yamabe.groundStateW_eq_mul_bubble`. -/
private def groundStateCoeff : ℝ :=
  ((finrank ℝ E : ℝ) * (finrank ℝ E - 2) / 4) ^ (((finrank ℝ E : ℝ) - 2) / 4)

/-- In dimension `n > 2`, the constant `c` of `TauCeti.Yamabe.groundStateW_eq_mul_bubble` is
positive. -/
private theorem groundStateCoeff_pos (hn : 2 < finrank ℝ E) : 0 < groundStateCoeff E :=
  Real.rpow_pos_of_pos (div_pos (finrank_mul_sub_two_pos hn) four_pos) _

/-- `TauCeti.Yamabe.groundStateW_eq_mul_bubble` as an equality of functions:
`W = c • U_{t,0}`. -/
private theorem groundStateW_eq_smul_bubble (hn : 2 < finrank ℝ E) :
    groundStateW E = groundStateCoeff E • bubble √((finrank ℝ E : ℝ) * (finrank ℝ E - 2)) 0 := by
  funext x
  rw [Pi.smul_apply, smul_eq_mul, groundStateW_eq_mul_bubble hn, groundStateCoeff]

/-- In dimension `n > 2`, `DW = c DU_{t,0}`, with `c` and `t` as in
`TauCeti.Yamabe.groundStateW_eq_mul_bubble`. -/
private theorem fderiv_groundStateW_eq (hn : 2 < finrank ℝ E) (x : E) :
    fderiv ℝ (groundStateW E) x =
      groundStateCoeff E •
        fderiv ℝ (bubble √((finrank ℝ E : ℝ) * (finrank ℝ E - 2)) (0 : E)) x := by
  rw [groundStateW_eq_mul_bubble hn]
  exact fderiv_const_mul ((contDiff_bubble (m := 1) _ 0).differentiable one_ne_zero x) _

/-- **The differential of `W`**: in dimension `n > 2`,
`DW(x)[v] = -((n - 2) / (n (n - 2) + ‖x‖²)) W(x) ⟪x, v⟫`. -/
theorem hasFDerivAt_groundStateW (hn : 2 < finrank ℝ E) (x : E) :
    HasFDerivAt (groundStateW E)
      (toDualMap ℝ E (-(((finrank ℝ E : ℝ) - 2) /
        ((finrank ℝ E : ℝ) * (finrank ℝ E - 2) + ‖x‖ ^ 2) * groundStateW E x) • x)) x := by
  rw [groundStateW_eq_mul_bubble hn]
  refine ((hasFDerivAt_bubble _ 0 x).const_mul _).congr_fderiv ?_
  rw [← map_smul, smul_smul, sub_zero, Real.sq_sqrt (finrank_mul_sub_two_pos hn).le]
  congr 2
  ring

variable [FiniteDimensional ℝ E]

/-- **The ground state equation**: in dimension `n > 2`, `-ΔW = W ^ (pₙ - 1)`, where
`pₙ - 1 = (n + 2) / (n - 2)`. -/
theorem neg_laplacian_groundStateW (hn : 2 < finrank ℝ E) (x : E) :
    -Δ (groundStateW E) x = groundStateW E x ^ (criticalExponent (finrank ℝ E) - 1) := by
  have hd := finrank_mul_sub_two_pos hn
  have hd4 := div_pos hd four_pos
  -- The constant is the one for which `c ^ (pₙ - 1) = c (n (n - 2) / 4)`.
  have hcp : groundStateCoeff E ^ (criticalExponent (finrank ℝ E) - 1) =
      groundStateCoeff E * ((finrank ℝ E : ℝ) * (finrank ℝ E - 2) / 4) := by
    have hexp : ((finrank ℝ E : ℝ) - 2) / 4 * (criticalExponent (finrank ℝ E) - 1) =
        ((finrank ℝ E : ℝ) - 2) / 4 + 1 := by
      rw [criticalExponent_def]
      field_simp [finrank_sub_two_ne_zero hn]
      ring
    rw [groundStateCoeff, ← Real.rpow_mul hd4.le, hexp, Real.rpow_add_one hd4.ne']
  have ht := sqrt_finrank_mul_sub_two_pos hn
  rw [groundStateW_eq_smul_bubble hn, laplacian_smul _ (contDiff_bubble _ 0).contDiffAt,
    Pi.smul_apply, laplacian_bubble ht, smul_eq_mul, smul_eq_mul,
    Real.mul_rpow (groundStateCoeff_pos hn).le (bubble_pos ht 0 x).le, hcp]
  ring

variable [MeasurableSpace E] [BorelSpace E]

variable (E) in
/-- The **kinetic energy** `‖∇W‖₂² = ∫ ‖DW‖²` of the ground state `W`. -/
def kineticEnergyW : ℝ :=
  ∫ x, ‖fderiv ℝ (groundStateW E) x‖ ^ 2

/-- Unfolding lemma for `TauCeti.Yamabe.kineticEnergyW`. -/
theorem kineticEnergyW_def : kineticEnergyW E = ∫ x, ‖fderiv ℝ (groundStateW E) x‖ ^ 2 :=
  (rfl)

variable (E) in
/-- The **energy** `½ ‖∇W‖₂² - (1 / pₙ) ∫ W ^ pₙ` of the focusing energy-critical equations at
the ground state `W`. -/
def energyW : ℝ :=
  kineticEnergyW E / 2 -
    (∫ x, groundStateW E x ^ criticalExponent (finrank ℝ E)) / criticalExponent (finrank ℝ E)

/-- Unfolding lemma for `TauCeti.Yamabe.energyW`. -/
theorem energyW_def :
    energyW E = kineticEnergyW E / 2 -
      (∫ x, groundStateW E x ^ criticalExponent (finrank ℝ E)) / criticalExponent (finrank ℝ E) :=
  (rfl)

/-- In dimension `n > 2`, `∫ W ^ pₙ = c ^ pₙ ∫ U_{t,0} ^ pₙ`, with `c` and `t` as in
`TauCeti.Yamabe.groundStateW_eq_mul_bubble`. -/
private theorem integral_groundStateW_rpow_eq (hn : 2 < finrank ℝ E) :
    ∫ x, groundStateW E x ^ criticalExponent (finrank ℝ E) =
      groundStateCoeff E ^ criticalExponent (finrank ℝ E) *
        ∫ x, bubble √((finrank ℝ E : ℝ) * (finrank ℝ E - 2)) (0 : E) x ^
          criticalExponent (finrank ℝ E) := by
  rw [← integral_const_mul (μ := (volume : Measure E)), groundStateW_eq_smul_bubble hn]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  exact Real.mul_rpow (groundStateCoeff_pos hn).le
    (bubble_pos (sqrt_finrank_mul_sub_two_pos hn) 0 x).le

/-- In dimension `n > 2`, `‖∇W‖₂² = c ^ 2 ∫ ‖DU_{t,0}‖²`, with `c` and `t` as in
`TauCeti.Yamabe.groundStateW_eq_mul_bubble`. -/
private theorem kineticEnergyW_eq_sq_mul (hn : 2 < finrank ℝ E) :
    kineticEnergyW E = groundStateCoeff E ^ 2 *
      ∫ x, ‖fderiv ℝ (bubble √((finrank ℝ E : ℝ) * (finrank ℝ E - 2)) (0 : E)) x‖ ^ 2 := by
  rw [kineticEnergyW_def, ← integral_const_mul (μ := (volume : Measure E))]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [fderiv_groundStateW_eq hn, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The constant `(n (n - 2) / 4) ^ (n / 2)` of the identities for `W` is
`c ^ pₙ` for the constant `c` of `TauCeti.Yamabe.groundStateW_eq_mul_bubble`. -/
private theorem groundStateCoeff_rpow_criticalExponent (hn : 2 < finrank ℝ E) :
    groundStateCoeff E ^ criticalExponent (finrank ℝ E) =
      ((finrank ℝ E : ℝ) * (finrank ℝ E - 2) / 4) ^ ((finrank ℝ E : ℝ) / 2) := by
  rw [groundStateCoeff, ← Real.rpow_mul (div_pos (finrank_mul_sub_two_pos hn) four_pos).le,
    criticalExponent_def]
  congr 1
  field_simp [finrank_sub_two_ne_zero hn]
  ring

/-- **The critical norm of `W`**: in dimension `n > 2`,
`∫ W ^ pₙ = (n (n - 2) / 4) ^ (n / 2) |Sⁿ|`. -/
theorem integral_groundStateW_rpow_criticalExponent (hn : 2 < finrank ℝ E) :
    ∫ x, groundStateW E x ^ criticalExponent (finrank ℝ E) =
      ((finrank ℝ E : ℝ) * (finrank ℝ E - 2) / 4) ^ ((finrank ℝ E : ℝ) / 2) *
        roundSphereVolume (finrank ℝ E) := by
  rw [integral_groundStateW_rpow_eq hn, groundStateCoeff_rpow_criticalExponent hn,
    integral_bubble_rpow_criticalExponent_eq_roundSphereVolume (by omega) hn.ne'
      (sqrt_finrank_mul_sub_two_pos hn)]

/-- **The kinetic energy of `W`**: in dimension `n > 2`,
`‖∇W‖₂² = (n (n - 2) / 4) ^ (n / 2) |Sⁿ|`. -/
theorem kineticEnergyW_eq_rpow_mul_roundSphereVolume (hn : 2 < finrank ℝ E) :
    kineticEnergyW E =
      ((finrank ℝ E : ℝ) * (finrank ℝ E - 2) / 4) ^ ((finrank ℝ E : ℝ) / 2) *
        roundSphereVolume (finrank ℝ E) := by
  have hd := finrank_mul_sub_two_pos hn
  have hexp : (((finrank ℝ E : ℝ) - 2) / 4) * 2 + 1 = (finrank ℝ E : ℝ) / 2 := by ring
  rw [kineticEnergyW_eq_sq_mul hn,
    integral_norm_fderiv_bubble_sq_eq_roundSphereVolume hn (sqrt_finrank_mul_sub_two_pos hn),
    groundStateCoeff, ← mul_assoc, ← Real.rpow_mul_natCast
    (div_pos hd four_pos).le, ← Real.rpow_add_one (div_pos hd four_pos).ne']
  push_cast
  rw [hexp]

/-- **`‖∇W‖₂² = ∫ W ^ pₙ`**, in dimension `n > 2`. -/
theorem kineticEnergyW_eq_integral_rpow (hn : 2 < finrank ℝ E) :
    kineticEnergyW E = ∫ x, groundStateW E x ^ criticalExponent (finrank ℝ E) := by
  rw [kineticEnergyW_eq_rpow_mul_roundSphereVolume hn,
    integral_groundStateW_rpow_criticalExponent hn]

/-- In dimension `n > 2`, the kinetic energy `‖∇W‖₂²` of the ground state is positive. -/
theorem kineticEnergyW_pos (hn : 2 < finrank ℝ E) : 0 < kineticEnergyW E := by
  rw [kineticEnergyW_eq_rpow_mul_roundSphereVolume hn]
  exact mul_pos (Real.rpow_pos_of_pos (div_pos (finrank_mul_sub_two_pos hn) four_pos) _)
    (roundSphereVolume_pos _)

/-- **The energy of `W`**: in dimension `n > 2`, the energy
`½ ‖∇W‖₂² - (1 / pₙ) ∫ W ^ pₙ` of the focusing energy-critical equations at `W` is
`‖∇W‖₂² / n`. -/
theorem energyW_eq_kineticEnergyW_div_finrank (hn : 2 < finrank ℝ E) :
    energyW E = kineticEnergyW E / finrank ℝ E := by
  rw [energyW_def, ← kineticEnergyW_eq_integral_rpow hn, criticalExponent_def]
  field_simp [finrank_sub_two_ne_zero hn]
  ring

/-- In dimension `3`, `‖∇W‖₂² = (3 √3 / 4) π²`. By
`TauCeti.Yamabe.kineticEnergyW_eq_integral_rpow`, this is also the value of `∫ W⁶`. -/
theorem kineticEnergyW_of_finrank_eq_three (hn : finrank ℝ E = 3) :
    kineticEnergyW E = 3 * √3 / 4 * π ^ 2 := by
  rw [kineticEnergyW_eq_rpow_mul_roundSphereVolume (by omega), hn,
    roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma]
  have h3 : ((3 : ℕ) : ℝ) * ((3 : ℕ) - 2) / 4 = 3 / 4 := by norm_num
  have hΓ : ((((3 : ℕ) : ℝ) + 1) / 2) = 2 := by norm_num
  have hpow : (3 / 4 : ℝ) ^ (((3 : ℕ) : ℝ) / 2) = 3 / 4 * (√3 / 2) := by
    rw [show (((3 : ℕ) : ℝ) / 2) = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num),
      ← Real.sqrt_eq_rpow, show (3 / 4 : ℝ) = 3 / 2 ^ 2 by norm_num]
    simp
  rw [h3, hΓ, hpow, Real.Gamma_two, Real.rpow_two]
  ring

omit [FiniteDimensional ℝ E] in
/-- In dimension `n > 2`, `W` lies in `L^{pₙ}` for every additive Haar measure. -/
theorem memLp_groundStateW (μ : Measure E) [μ.IsAddHaarMeasure] (hn : 2 < finrank ℝ E) :
    MemLp (groundStateW E) (ENNReal.ofReal (criticalExponent (finrank ℝ E))) μ := by
  rw [groundStateW_eq_mul_bubble hn]
  exact (memLp_bubble μ hn (sqrt_finrank_mul_sub_two_pos hn) 0).const_mul _

/-- In dimension `n > 2`, the differential of `W` lies in `L²` for every additive Haar measure. -/
theorem memLp_fderiv_groundStateW (μ : Measure E) [μ.IsAddHaarMeasure] (hn : 2 < finrank ℝ E) :
    MemLp (fderiv ℝ (groundStateW E)) 2 μ := by
  rw [funext (fderiv_groundStateW_eq hn)]
  exact (memLp_fderiv_bubble μ hn (sqrt_finrank_mul_sub_two_pos hn) 0).const_smul
    (groundStateCoeff E)

/-- **`W` lies in the homogeneous space `D^{1,2}`**: in dimension `n > 2`, for every additive Haar
measure, `W` is the Sobolev embedding of an element of `D1p0 μ ⊤ 2` whose recorded gradient is
the classical gradient of `W`. This includes dimensions three and four, where `W` is not square
integrable. -/
theorem exists_sobolevEmbeddingL_ae_eq_groundStateW (μ : Measure E) [μ.IsAddHaarMeasure]
    (hn : 2 < finrank ℝ E) :
    ∃ u : D1p0 μ (⊤ : Opens E) 2,
      (D1p0.sobolevEmbeddingL (inv_ofReal_criticalExponent_add_inv_eq_inv hn) u : E → ℝ)
        =ᵐ[μ] groundStateW E ∧
      (u : Lp E 2 (μ.restrict (⊤ : Opens E))) =ᵐ[μ] ∇ (groundStateW E) := by
  obtain ⟨u, hu, hgrad⟩ :=
    exists_sobolevEmbeddingL_ae_eq_bubble μ hn (sqrt_finrank_mul_sub_two_pos hn) 0
  refine ⟨groundStateCoeff E • u, ?_, ?_⟩
  · have hs := Lp.coeFn_smul (groundStateCoeff E)
      (D1p0.sobolevEmbeddingL (inv_ofReal_criticalExponent_add_inv_eq_inv hn) u)
    filter_upwards [(ae_restrict_iff' (by simp)).1 hs, hu] with x hx hux
    rw [map_smul, hx (by simp), Pi.smul_apply, hux, groundStateW_eq_smul_bubble hn,
      Pi.smul_apply]
  · have hs := Lp.coeFn_smul (groundStateCoeff E) (u : Lp E 2 (μ.restrict (⊤ : Opens E)))
    filter_upwards [(ae_restrict_iff' (by simp)).1 hs, hgrad] with x hx hux
    rw [Submodule.coe_smul, hx (by simp), Pi.smul_apply, hux, groundStateW_eq_smul_bubble hn,
      gradient_const_smul, conj_trivial]

/-- In dimension `n > 2`, `W` attains the sharp Sobolev inequality:
`aₙ ‖∇W‖₂² = Y(Sⁿ) (∫ W ^ pₙ) ^ (2 / pₙ)`. -/
theorem conformalCoefficient_mul_kineticEnergyW_eq_sphereYamabeConstant (hn : 2 < finrank ℝ E) :
    conformalCoefficient (finrank ℝ E) * kineticEnergyW E =
      sphereYamabeConstant (finrank ℝ E) *
        (∫ x, groundStateW E x ^ criticalExponent (finrank ℝ E)) ^
          (2 / criticalExponent (finrank ℝ E)) := by
  have hp := criticalExponent_pos hn
  have hU := conformalCoefficient_mul_integral_norm_fderiv_bubble_sq_eq_sphereYamabeConstant hn
    (sqrt_finrank_mul_sub_two_pos hn) 0
  have hint : 0 ≤ ∫ x, bubble √((finrank ℝ E : ℝ) * (finrank ℝ E - 2)) (0 : E) x ^
      criticalExponent (finrank ℝ E) :=
    integral_nonneg fun x ↦
      (Real.rpow_pos_of_pos (bubble_pos (sqrt_finrank_mul_sub_two_pos hn) 0 x) _).le
  rw [kineticEnergyW_eq_sq_mul hn, integral_groundStateW_rpow_eq hn,
    Real.mul_rpow (Real.rpow_nonneg (groundStateCoeff_pos hn).le _) hint,
    ← Real.rpow_mul (groundStateCoeff_pos hn).le, mul_div_cancel₀ _ hp.ne', mul_left_comm, hU,
    Real.rpow_two]
  ring

/-- **The sharp Sobolev inequality normalized by `W`**: in dimension `n > 2`, every real
`u ∈ D^{1,2}` satisfies `(∫ |u| ^ pₙ) ^ (2 / pₙ) ‖∇W‖₂² ≤ (∫ W ^ pₙ) ^ (2 / pₙ) ‖∇u‖₂²`. The
constant is sharp, since `W` attains the sharp Sobolev inequality
(`TauCeti.Yamabe.conformalCoefficient_mul_kineticEnergyW_eq_sphereYamabeConstant`). -/
theorem rpow_integral_sobolevEmbeddingL_mul_kineticEnergyW_le
    (hn : 2 < finrank ℝ E) (u : D1p0 volume (⊤ : Opens E) 2) :
    (∫ x, |D1p0.sobolevEmbeddingL (inv_ofReal_criticalExponent_add_inv_eq_inv hn) u x| ^
        criticalExponent (finrank ℝ E)) ^ (2 / criticalExponent (finrank ℝ E)) *
        kineticEnergyW E ≤
      (∫ x, groundStateW E x ^ criticalExponent (finrank ℝ E)) ^
          (2 / criticalExponent (finrank ℝ E)) * ∫ x, ‖u.val x‖ ^ 2 := by
  have ha := conformalCoefficient_pos hn
  have hW := conformalCoefficient_mul_kineticEnergyW_eq_sphereYamabeConstant (E := E) hn
  have hu := sphereYamabeConstant_mul_rpow_sobolevEmbeddingL_le_conformalCoefficient_mul_integral
    hn u
  have hM : 0 ≤ (∫ x, groundStateW E x ^ criticalExponent (finrank ℝ E)) ^
      (2 / criticalExponent (finrank ℝ E)) :=
    Real.rpow_nonneg (integral_nonneg fun x ↦
      (Real.rpow_pos_of_pos (groundStateW_pos (by omega) x) _).le) _
  refine le_of_mul_le_mul_left ?_ ha
  calc conformalCoefficient (finrank ℝ E) *
        ((∫ x, |D1p0.sobolevEmbeddingL (inv_ofReal_criticalExponent_add_inv_eq_inv hn) u x| ^
          criticalExponent (finrank ℝ E)) ^ (2 / criticalExponent (finrank ℝ E)) *
          kineticEnergyW E)
      = (sphereYamabeConstant (finrank ℝ E) *
          (∫ x, |D1p0.sobolevEmbeddingL (inv_ofReal_criticalExponent_add_inv_eq_inv hn) u x| ^
            criticalExponent (finrank ℝ E)) ^ (2 / criticalExponent (finrank ℝ E))) *
          (∫ x, groundStateW E x ^ criticalExponent (finrank ℝ E)) ^
            (2 / criticalExponent (finrank ℝ E)) := by
        rw [mul_left_comm, hW]
        ring
    _ ≤ (conformalCoefficient (finrank ℝ E) * ∫ x, ‖u.val x‖ ^ 2) *
          (∫ x, groundStateW E x ^ criticalExponent (finrank ℝ E)) ^
            (2 / criticalExponent (finrank ℝ E)) :=
        mul_le_mul_of_nonneg_right hu hM
    _ = _ := by ring


/-- **The sharp Sobolev inequality on complex `\dot H^1`**, normalized by `W`: in dimension
`n > 2`, every `f ∈ \dot H^1(E)` satisfies
`(∫ |f| ^ pₙ) ^ (2 / pₙ) ‖∇W‖₂² ≤ (∫ W ^ pₙ) ^ (2 / pₙ) ‖∇f‖₂²`, with the constant of the real
inequality `TauCeti.Yamabe.rpow_integral_sobolevEmbeddingL_mul_kineticEnergyW_le`. The modulus
`|f|` lies in the real space `D^{1,2}` with no larger gradient
(`TauCeti.HomogeneousH1.exists_sobolevEmbeddingTopL_ae_eq_norm`), and the real inequality applies
to it. -/
theorem rpow_integral_norm_sobolevEmbeddingL_mul_kineticEnergyW_le
    (hn : 2 < finrank ℝ E) (f : HomogeneousH1 E) :
    (∫ x, ‖HomogeneousH1.sobolevEmbeddingL (inv_ofReal_criticalExponent_add_inv_eq_inv hn) f x‖ ^
        criticalExponent (finrank ℝ E)) ^ (2 / criticalExponent (finrank ℝ E)) *
        kineticEnergyW E ≤
      (∫ x, groundStateW E x ^ criticalExponent (finrank ℝ E)) ^
          (2 / criticalExponent (finrank ℝ E)) * ‖f‖ ^ 2 := by
  obtain ⟨w, hw, -, hwf⟩ := HomogeneousH1.exists_sobolevEmbeddingTopL_ae_eq_norm
    ENNReal.ofReal_ne_top (inv_ofReal_criticalExponent_add_inv_eq_inv hn) f
  have h := rpow_integral_sobolevEmbeddingL_mul_kineticEnergyW_le hn w
  rw [D1p0.coeFn_sobolevEmbeddingTopL] at hw
  have hint : ∫ x, |D1p0.sobolevEmbeddingL (inv_ofReal_criticalExponent_add_inv_eq_inv hn) w x| ^
        criticalExponent (finrank ℝ E) =
      ∫ x, ‖HomogeneousH1.sobolevEmbeddingL (inv_ofReal_criticalExponent_add_inv_eq_inv hn) f x‖ ^
        criticalExponent (finrank ℝ E) :=
    integral_congr_ae (hw.mono fun x hx ↦ by simp only [hx, abs_norm])
  have hgrad : ∫ x, ‖w.val x‖ ^ 2 = ‖w‖ ^ 2 := by
    rw [← Submodule.norm_coe, ← Lp.integral_norm_sq_eq_norm_sq]
    simp only [Opens.coe_top, Measure.restrict_univ]
  have hM : 0 ≤ (∫ x, groundStateW E x ^ criticalExponent (finrank ℝ E)) ^
      (2 / criticalExponent (finrank ℝ E)) :=
    Real.rpow_nonneg (integral_nonneg fun x ↦
      (Real.rpow_pos_of_pos (groundStateW_pos (by omega) x) _).le) _
  rw [hint, hgrad] at h
  exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hwf 2) hM)

end TauCeti.Yamabe
