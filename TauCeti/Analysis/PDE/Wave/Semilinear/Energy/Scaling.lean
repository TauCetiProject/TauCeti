/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Wave.Semilinear.Energy.Basic
public import TauCeti.Analysis.PDE.Wave.Semilinear.Energy.Solution
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.Dilation
import TauCeti.Analysis.Distribution.SchwartzSpace.Lp
import TauCeti.MeasureTheory.Integral.Dilation

/-!
# The scaling symmetry of semilinear wave equations

For `λ > 0` and a power `p ≠ 1`, the scaling

`u_λ(t, x) = λ^{2/(p-1)} u(λt, λx)`

maps solutions of the semilinear wave equation `∂ₜ²u - Δu + μ|u|^{p-1}u = 0` to solutions: the
two derivatives on the left produce `λ^{2/(p-1)+2}`, and so does the power nonlinearity, since
`2p/(p - 1) = 2/(p - 1) + 2`. A mass term `m²u` is scaled to `(λm)²u_λ`, so for the Klein–Gordon
equation the scaling changes the mass, while for the wave equation, `m = 0`, it is a symmetry.

On the energy space the scaling acts on the position `f` and the velocity `g` by
`f_λ = λ^{2/(p-1)} f(λ ·)` and `g_λ = λ^{2/(p-1)+1} g(λ ·)`. In terms of the normalized dilation
`D_r f = r ^ (-d/2) • f (r⁻¹ • ·)` of `L²` (`MeasureTheory.Measure.dilateLp`), where `d` is the
dimension of `E`, these are `λ^{a - d/2} • D_{λ⁻¹} f` with `a = 2/(p-1)` and `a = 2/(p-1) + 1`.

## Main results

* `TauCeti.IsNLWSolution.rescale`: if `(u, v)` is an energy-class solution of
  `∂ₜ²u - Δu + m²u + μ|u|^{p-1}u = 0` on `[0, T)`, then `(u_λ, ∂ₜu_λ)` is an energy-class
  solution of the equation with mass `λm` on `[0, T/λ)`.
* `TauCeti.NLW.eHomogeneousSobolevNorm_rpow_smul_dilateLp`: `‖∇f_λ‖₂ = λ^{1 - s_c} ‖∇f‖₂`, where
  `s_c = d/2 - 2/(p-1)` is the critical regularity of the power `p`.
* `TauCeti.NLW.energy_rpow_smul_dilateLp`: `E_{λm}(f_λ, g_λ) = λ^{4/(p-1) + 2 - d} E_m(f, g)`,
  that is, the energy is multiplied by `λ^{2(1 - s_c)}`.
* `TauCeti.NLW.forall_energy_rpow_smul_dilateLp_eq_iff`: for data of nonzero energy, the energy is
  invariant under every scaling exactly when `(d - 2)(p + 1) = 2d`, that is, for `d ≥ 3`, at the
  energy-critical power `p = (d + 2)/(d - 2)`.

## The argument

Every clause of `TauCeti.IsNLWSolution` is transported by the changes of variables `s = λt` in
time and `y = λx` in space. For the weak form of the equation, the pairing of a Schwartz function
`φ` with `λ^b w(λ ·)` is `λ^{b - d}` times the pairing of `φ(λ⁻¹ ·)` with `w`, and
`Δ(φ(λ⁻¹ ·)) = λ⁻² (Δφ)(λ⁻¹ ·)`; so the equation for `u_λ`, tested against `φ` at time `t`, is
`λ^{2/(p-1) + 1 - d}` times the equation for `u`, tested against `φ(λ⁻¹ ·)` at time `λt`.

## References

* T. Tao, *Nonlinear Dispersive Equations: Local and Global Analysis*, CBMS Regional Conference
  Series in Mathematics 106, AMS, 2006, (3.12) and Principle 3.1, pp. 114–119: the scaling
  symmetry and the critical regularity `s_c = d/2 - 2/(p-1)`. Tao's scaling
  `λ^{-2/(p-1)} u(t/λ, x/λ)` is the one here with `λ` replaced by `1/λ`.
* J. Shatah and M. Struwe, *Geometric Wave Equations*, Courant Lecture Notes in Mathematics 2,
  AMS, 1998, §5.2–§5.3: the symmetries of the semilinear wave equation.
-/

public section

noncomputable section

open MeasureTheory Module Set
open scoped ENNReal InnerProductSpace SchwartzMap Laplacian

namespace TauCeti

open NLW Semilinear

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ### Scaled functions and their pairings with test functions -/

section Pairing

variable {l : ℝ}

/-- `λ^{b - d/2} • D_{λ⁻¹} f` is the function `λ^b f(λ ·)`. -/
private theorem coeFn_smul_dilateLp (b : ℝ) (hl : 0 < l) (f : Lp ℂ 2 (volume : Measure E)) :
    ⇑(((l ^ (b - finrank ℝ E / 2) : ℝ) : ℂ) • Measure.dilateLp volume ℝ 2 l⁻¹ (inv_pos.2 hl) f)
      =ᵐ[volume] fun x ↦ ((l ^ b : ℝ) : ℂ) * f (l • x) := by
  filter_upwards [Lp.coeFn_smul (((l ^ (b - finrank ℝ E / 2) : ℝ) : ℂ))
      (Measure.dilateLp volume ℝ 2 l⁻¹ (inv_pos.2 hl) f),
    Measure.coeFn_dilateLp (𝕜 := ℝ) (inv_pos.2 hl) f] with x h₁ h₂
  rw [h₁, Pi.smul_apply, h₂, inv_inv, Complex.real_smul, smul_eq_mul, ← mul_assoc]
  congr 1
  rw [Real.inv_rpow hl.le, Real.rpow_neg hl.le, inv_inv, ENNReal.toReal_ofNat, ← Complex.ofReal_mul,
    ← Real.rpow_add hl, sub_add_cancel]

/-- Change of variables `y = λx` in the pairing of `φ` with `λ^b g(λ ·)`. -/
private theorem integral_inner_ofReal_mul_comp_smul (φ g : E → ℂ) (b : ℝ) (hl : 0 < l) :
    ∫ x, ⟪φ x, ((l ^ b : ℝ) : ℂ) * g (l • x)⟫_ℂ =
      ((l ^ (b - finrank ℝ E) : ℝ) : ℂ) * ∫ y, ⟪φ (l⁻¹ • y), g y⟫_ℂ := by
  have h := Measure.integral_comp_smul (volume : Measure E) (fun y ↦ ⟪φ (l⁻¹ • y), g y⟫_ℂ) l
  simp only [inv_smul_smul₀ hl.ne'] at h
  simp_rw [← smul_eq_mul (a := ((l ^ b : ℝ) : ℂ)), inner_smul_right]
  rw [integral_const_mul, h, Complex.real_smul, ← mul_assoc]
  congr 1
  rw [abs_of_pos (inv_pos.2 (pow_pos hl _)), ← Real.rpow_natCast, ← Real.rpow_neg hl.le,
    ← Complex.ofReal_mul, ← Real.rpow_add hl, sub_eq_add_neg]

omit [MeasurableSpace E] [BorelSpace E] in
/-- `Δ (φ(λ⁻¹ ·)) = λ⁻² (Δφ)(λ⁻¹ ·)`. -/
private theorem laplacian_dilate_inv_apply (hl : 0 < l) (φ : 𝓢(E, ℂ)) (y : E) :
    Δ (φ.dilate (inv_ne_zero hl.ne')) y = ((l⁻¹ ^ 2 : ℝ) : ℂ) * Δ φ (l⁻¹ • y) := by
  rw [SchwartzMap.laplacian_apply, SchwartzMap.laplacian_apply, SchwartzMap.coe_dilate,
    laplacian_comp_smul_right]
  exact Complex.real_smul

/-- The pairing of a Schwartz function `φ` with `λ^b f(λ ·)` is `λ^{b - d}` times the pairing of
`φ(λ⁻¹ ·)` with `f`. -/
private theorem inner_toLp_smul_dilateLp (φ : 𝓢(E, ℂ)) (b : ℝ) (hl : 0 < l)
    (f : Lp ℂ 2 (volume : Measure E)) :
    ⟪φ.toLp 2, ((l ^ (b - finrank ℝ E / 2) : ℝ) : ℂ) •
        Measure.dilateLp volume ℝ 2 l⁻¹ (inv_pos.2 hl) f⟫_ℂ =
      ((l ^ (b - finrank ℝ E) : ℝ) : ℂ) * ⟪(φ.dilate (inv_ne_zero hl.ne')).toLp 2, f⟫_ℂ := by
  rw [← SchwartzMap.integral_inner_eq_inner_toLp, ← SchwartzMap.integral_inner_eq_inner_toLp,
    integral_congr_ae (by
      filter_upwards [coeFn_smul_dilateLp b hl f] with x hx
      rw [hx]), integral_inner_ofReal_mul_comp_smul _ _ _ hl]
  simp_rw [SchwartzMap.dilate_apply]

/-- The pairing of `(Δφ)(λ⁻¹ ·)` with `f` is `λ²` times that of `Δ(φ(λ⁻¹ ·))`. -/
private theorem inner_toLp_dilate_inv_laplacian (φ : 𝓢(E, ℂ)) (hl : 0 < l)
    (f : Lp ℂ 2 (volume : Measure E)) :
    ⟪((Δ φ).dilate (inv_ne_zero hl.ne')).toLp 2, f⟫_ℂ =
      ((l ^ 2 : ℝ) : ℂ) * ⟪(Δ (φ.dilate (inv_ne_zero hl.ne'))).toLp 2, f⟫_ℂ := by
  rw [← SchwartzMap.integral_inner_eq_inner_toLp, ← SchwartzMap.integral_inner_eq_inner_toLp,
    ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only
  rw [laplacian_dilate_inv_apply hl φ y, SchwartzMap.dilate_apply]
  simp only [RCLike.inner_apply', map_mul, Complex.conj_ofReal]
  rw [← mul_assoc, ← mul_assoc, ← Complex.ofReal_mul, inv_pow, mul_inv_cancel₀ (by positivity),
    Complex.ofReal_one, one_mul]

end Pairing

/-! ### The scaling of the energy data -/

namespace NLW

variable {μ m p l : ℝ}

/-- **Scaling of the gradient norm.** The position `f_λ = λ^{2/(p-1)} f(λ ·)` has
`‖∇f_λ‖₂ = λ^{1 - s_c} ‖∇f‖₂`, where `s_c = d/2 - 2/(p-1)` is the critical regularity of the power
`p` and `d` the dimension of `E`. -/
theorem eHomogeneousSobolevNorm_rpow_smul_dilateLp (p : ℝ) (hl : 0 < l)
    (f : Lp ℂ 2 (volume : Measure E)) :
    Lp.eHomogeneousSobolevNorm (((l ^ (2 / (p - 1) - finrank ℝ E / 2) : ℝ) : ℂ) •
        Measure.dilateLp volume ℝ 2 l⁻¹ (inv_pos.2 hl) f) 1 =
      ENNReal.ofReal (l ^ (1 - (finrank ℝ E / 2 - 2 / (p - 1)))) *
        Lp.eHomogeneousSobolevNorm f 1 := by
  rw [Lp.eHomogeneousSobolevNorm_smul, Lp.eHomogeneousSobolevNorm_dilateLp, ← mul_assoc,
    ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _), Complex.norm_real,
    Real.norm_of_nonneg (by positivity), Real.inv_rpow hl.le, Real.rpow_neg hl.le, inv_inv,
    ← Real.rpow_add hl]
  ring_nf

/-- **Scaling of the energy.** For `p ≠ 1` and `λ > 0`, scale the position and velocity by
`f_λ = λ^{2/(p-1)} f(λ ·)` and `g_λ = λ^{2/(p-1)+1} g(λ ·)`. Then the energy with mass `λm` of
`(f_λ, g_λ)` is `λ^{4/(p-1) + 2 - d}` times the energy with mass `m` of `(f, g)`, where `d` is the
dimension of `E`. The exponent is `2(1 - s_c)`, with `s_c = d/2 - 2/(p-1)` the critical
regularity of the power `p`. -/
theorem energy_rpow_smul_dilateLp (μ m : ℝ) (hp : p ≠ 1) (hl : 0 < l)
    (f g : Lp ℂ 2 (volume : Measure E)) :
    energy μ (l * m) p
        (((l ^ (2 / (p - 1) - finrank ℝ E / 2) : ℝ) : ℂ) •
          Measure.dilateLp volume ℝ 2 l⁻¹ (inv_pos.2 hl) f)
        (((l ^ (2 / (p - 1) + 1 - finrank ℝ E / 2) : ℝ) : ℂ) •
          Measure.dilateLp volume ℝ 2 l⁻¹ (inv_pos.2 hl) g) =
      l ^ (4 / (p - 1) + 2 - finrank ℝ E) * energy μ m p f g := by
  have hp1 : p - 1 ≠ 0 := sub_ne_zero.2 hp
  set d : ℝ := (finrank ℝ E : ℝ)
  set c : ℝ := l ^ (4 / (p - 1) + 2 - d)
  -- Each of the four terms of the energy is multiplied by `c`.
  have h₁ : (l ^ (2 / (p - 1) + 1 - d / 2)) ^ 2 = c := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hl.le]
    congr 1
    field_simp
    ring
  have h₂ : (l ^ (2 / (p - 1) - d / 2) * l ^ (1 : ℝ)) ^ 2 = c := by
    rw [← Real.rpow_add hl, ← h₁]
    ring_nf
  have h₃ : l ^ 2 * (l ^ (2 / (p - 1) - d / 2)) ^ 2 = c := by
    rw [← h₂, mul_pow, Real.rpow_one, mul_comm]
  have h₄ : (l ^ (2 / (p - 1) - d / 2)) ^ (p + 1) * l⁻¹ ^ (-(d * (p - 1) / 2)) = c := by
    rw [← Real.rpow_mul hl.le, Real.inv_rpow hl.le, ← Real.rpow_neg hl.le, ← Real.rpow_add hl]
    congr 1
    field_simp
    ring
  have hn (b : ℝ) (h : Lp ℂ 2 (volume : Measure E)) :
      ‖((l ^ b : ℝ) : ℂ) • Measure.dilateLp volume ℝ 2 l⁻¹ (inv_pos.2 hl) h‖ = l ^ b * ‖h‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      LinearIsometryEquiv.norm_map]
  have hgrad : (Lp.eHomogeneousSobolevNorm (((l ^ (2 / (p - 1) - d / 2) : ℝ) : ℂ) •
      Measure.dilateLp volume ℝ 2 l⁻¹ (inv_pos.2 hl) f) 1).toReal =
      l ^ (2 / (p - 1) - d / 2) * l ^ (1 : ℝ) * (Lp.eHomogeneousSobolevNorm f 1).toReal := by
    rw [Lp.eHomogeneousSobolevNorm_smul, Lp.eHomogeneousSobolevNorm_dilateLp, ENNReal.toReal_mul,
      ENNReal.toReal_mul, toReal_eNorm, ENNReal.toReal_ofReal (by positivity), Complex.norm_real,
      Real.norm_of_nonneg (by positivity), Real.inv_rpow hl.le, Real.rpow_neg hl.le, inv_inv]
    ring
  have hpot : potentialEnergy p (((l ^ (2 / (p - 1) - d / 2) : ℝ) : ℂ) •
      Measure.dilateLp volume ℝ 2 l⁻¹ (inv_pos.2 hl) f) = c * potentialEnergy p f := by
    rw [potentialEnergy_smul, potentialEnergy_dilateLp, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), ← mul_assoc, h₄]
  rw [energy_def, energy_def, hn, hn, hgrad, hpot]
  linear_combination ‖g‖ ^ 2 / 2 * h₁ + (Lp.eHomogeneousSobolevNorm f 1).toReal ^ 2 / 2 * h₂ +
    m ^ 2 * ‖f‖ ^ 2 / 2 * h₃

/-- **The energy is scale invariant exactly at the energy-critical power.** For `p ≠ 1` and data
`(f, g)` of nonzero energy, the energy of the scaled data `(f_λ, g_λ)`, with the mass scaled to
`λm`, equals that of `(f, g)` for every `λ > 0` if and only if `(d - 2)(p + 1) = 2d`, where `d` is
the dimension of `E`; that is, `d ≠ 2` and `p = (d + 2)/(d - 2)`, which for `d ≥ 3` is the
energy-critical power. -/
theorem forall_energy_rpow_smul_dilateLp_eq_iff (μ m : ℝ) (hp : p ≠ 1)
    {f g : Lp ℂ 2 (volume : Measure E)} (hE : energy μ m p f g ≠ 0) :
    (∀ (l : ℝ) (hl : 0 < l), energy μ (l * m) p
        (((l ^ (2 / (p - 1) - finrank ℝ E / 2) : ℝ) : ℂ) •
          Measure.dilateLp volume ℝ 2 l⁻¹ (inv_pos.2 hl) f)
        (((l ^ (2 / (p - 1) + 1 - finrank ℝ E / 2) : ℝ) : ℂ) •
          Measure.dilateLp volume ℝ 2 l⁻¹ (inv_pos.2 hl) g) = energy μ m p f g) ↔
      ((finrank ℝ E : ℝ) - 2) * (p + 1) = 2 * finrank ℝ E := by
  have hp1 : p - 1 ≠ 0 := sub_ne_zero.2 hp
  -- Both sides say that the exponent `4/(p-1) + 2 - d` of the scaling law vanishes.
  have hexp : 4 / (p - 1) + 2 - (finrank ℝ E : ℝ) = 0 ↔
      ((finrank ℝ E : ℝ) - 2) * (p + 1) = 2 * finrank ℝ E := by
    rw [div_add' _ _ _ hp1, div_sub' hp1, div_eq_zero_iff, or_iff_left hp1]
    constructor <;> intro h <;> linarith
  rw [← hexp]
  constructor
  · intro h
    have h2 := h 2 two_pos
    rw [energy_rpow_smul_dilateLp μ m hp two_pos f g, mul_eq_right₀ hE] at h2
    exact (Real.rpow_right_inj two_pos (by norm_num)).1 (by rw [h2, Real.rpow_zero])
  · intro h l hl
    rw [energy_rpow_smul_dilateLp μ m hp hl f g, h, Real.rpow_zero, one_mul]

end NLW

/-! ### The scaling of energy-class solutions -/

variable {μ m p T l : ℝ} {u v : ℝ → Lp ℂ 2 (volume : Measure E)}

/-- `t ↦ λt` maps `[0, T/λ)` into `[0, T)`. -/
private theorem mapsTo_mul_Ico (hl : 0 < l) :
    MapsTo (fun t ↦ l * t) (Ico 0 (T / l)) (Ico 0 T) := fun t ht ↦
  ⟨mul_nonneg hl.le ht.1, by simpa [mul_comm] using (lt_div_iff₀ hl).1 ht.2⟩

/-- The `L^q` space-time integral of `λ^a u(λt, λx)` over `[0, T') × E` is a constant multiple of
that of `u` over `[0, λT') × E`. -/
private theorem lintegral_Ico_lintegral_smul_dilateLp (a : ℝ) {q : ℝ} (hq : 0 ≤ q) (hl : 0 < l)
    (T' : ℝ) :
    ∫⁻ t in Ico 0 T', ∫⁻ x, ‖⇑(((l ^ (a - finrank ℝ E / 2) : ℝ) : ℂ) •
        Measure.dilateLp volume ℝ 2 l⁻¹ (inv_pos.2 hl) (u (l * t))) x‖ₑ ^ q =
      ‖((l ^ a : ℝ) : ℂ)‖ₑ ^ q * ENNReal.ofReal |(l ^ finrank ℝ E)⁻¹| * ENNReal.ofReal l⁻¹ *
        ∫⁻ s in Ico 0 (l * T'), ∫⁻ x, ‖(u s : E → ℂ) x‖ₑ ^ q := by
  set F : ℝ → ℝ≥0∞ := fun s ↦ ∫⁻ x, ‖(u s : E → ℂ) x‖ₑ ^ q
  -- At each time, the change of variables `y = λx` in space.
  have hx (t : ℝ) : ∫⁻ x, ‖⇑(((l ^ (a - finrank ℝ E / 2) : ℝ) : ℂ) •
      Measure.dilateLp volume ℝ 2 l⁻¹ (inv_pos.2 hl) (u (l * t))) x‖ₑ ^ q =
      ‖((l ^ a : ℝ) : ℂ)‖ₑ ^ q * ENNReal.ofReal |(l ^ finrank ℝ E)⁻¹| * F (l * t) := by
    rw [lintegral_congr_ae (by
        filter_upwards [coeFn_smul_dilateLp a hl (u (l * t))] with x hx
        rw [hx, eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hq]),
      lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hq eNorm_ne_top),
      Measure.lintegral_comp_smul volume (fun y ↦ ‖(u (l * t) : E → ℂ) y‖ₑ ^ q) hl.ne', mul_assoc]
  -- The change of variables `s = λt` in time.
  have ht : ∫⁻ t in Ico 0 T', F (l * t) = ENNReal.ofReal l⁻¹ * ∫⁻ s in Ico 0 (l * T'), F s := by
    have hind (t : ℝ) : (Ico 0 T').indicator (fun t ↦ F (l * t)) t =
        (Ico 0 (l * T')).indicator F (l • t) := by
      have hmem : l • t ∈ Ico 0 (l * T') ↔ t ∈ Ico 0 T' := by
        simp only [smul_eq_mul, mem_Ico, mul_nonneg_iff_of_pos_left hl, mul_lt_mul_iff_right₀ hl]
      by_cases h : t ∈ Ico 0 T'
      · rw [indicator_of_mem h, indicator_of_mem (hmem.2 h), smul_eq_mul]
      · rw [indicator_of_notMem h, indicator_of_notMem (hmem.not.2 h)]
    rw [← lintegral_indicator measurableSet_Ico, ← lintegral_indicator measurableSet_Ico]
    simp_rw [hind]
    rw [Measure.lintegral_comp_smul volume _ hl.ne', finrank_self, pow_one,
      abs_of_pos (inv_pos.2 hl)]
  simp_rw [hx]
  rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hq eNorm_ne_top)
    ENNReal.ofReal_ne_top), ht]
  simp only [mul_assoc]

/-- The derivative of `t ↦ λ^{b} u(λt, λ ·)` is `λ^{b+1} (∂ₜu)(λt, λ ·)`. -/
private theorem hasDerivWithinAt_smul_dilateLp_comp_mul (b : ℝ) (hl : 0 < l) {s s' : Set ℝ}
    {t : ℝ} (hmaps : MapsTo (fun t ↦ l * t) s s') (hu : HasDerivWithinAt u (v (l * t)) s' (l * t)) :
    HasDerivWithinAt (fun t ↦ ((l ^ (b - finrank ℝ E / 2) : ℝ) : ℂ) •
        Measure.dilateLp volume ℝ 2 l⁻¹ (inv_pos.2 hl) (u (l * t)))
      (((l ^ (b + 1 - finrank ℝ E / 2) : ℝ) : ℂ) •
        Measure.dilateLp volume ℝ 2 l⁻¹ (inv_pos.2 hl) (v (l * t))) s t := by
  set D := Measure.dilateLp (F := ℂ) (volume : Measure E) ℝ 2 l⁻¹ (inv_pos.2 hl)
  have hlin : HasDerivAt (fun t : ℝ ↦ l * t) l t := by
    simpa using (hasDerivAt_id t).const_mul l
  have h := (D.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivWithinAt t
    (hu.scomp t hlin.hasDerivWithinAt hmaps)).const_smul
      (((l ^ (b - finrank ℝ E / 2) : ℝ) : ℂ))
  convert h using 1
  · funext r
    simp only [Pi.smul_apply, Function.comp_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv]
  have hc : ((l ^ (b + 1 - finrank ℝ E / 2) : ℝ) : ℂ) =
      ((l ^ (b - finrank ℝ E / 2) : ℝ) : ℂ) * (l : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.rpow_add_one hl.ne']
    ring_nf
  simp only [ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    map_smul]
  rw [hc, mul_smul, Complex.coe_smul l (D (v (l * t)))]
  -- The two sides differ only in the instance path of the real scalar action on `L²`:
  -- `Complex.coe_smul` produces the restriction of the complex one and the chain rule the real
  -- structure of `L²`. They agree by definition.
  rfl

/-- The lower-order terms of the weak form of the equation with mass `λm`, tested against `φ`, at
`λ^{2/(p-1)} w(λ ·)`, are `λ^{2/(p-1) + 2 - d}` times those of the equation with mass `m`, tested
against `φ(λ⁻¹ ·)`, at `w`. -/
private theorem integrand_smul_dilateLp (μ m : ℝ) (hp : p ≠ 1) (hl : 0 < l) (φ : 𝓢(E, ℂ))
    (w : Lp ℂ 2 (volume : Measure E)) :
    ⟪(Δ φ).toLp 2, ((l ^ (2 / (p - 1) - finrank ℝ E / 2) : ℝ) : ℂ) •
          Measure.dilateLp volume ℝ 2 l⁻¹ (inv_pos.2 hl) w⟫_ℂ -
        (((l * m) ^ 2 : ℝ) : ℂ) * ⟪φ.toLp 2, ((l ^ (2 / (p - 1) - finrank ℝ E / 2) : ℝ) : ℂ) •
          Measure.dilateLp volume ℝ 2 l⁻¹ (inv_pos.2 hl) w⟫_ℂ -
        ∫ x, ⟪φ x, powerNonlinearity μ p (((((l ^ (2 / (p - 1) - finrank ℝ E / 2) : ℝ) : ℂ) •
          Measure.dilateLp volume ℝ 2 l⁻¹ (inv_pos.2 hl) w : Lp ℂ 2 (volume : Measure E)) :
            E → ℂ) x)⟫_ℂ =
      ((l ^ (2 / (p - 1) + 2 - finrank ℝ E) : ℝ) : ℂ) *
        (⟪(Δ (φ.dilate (inv_ne_zero hl.ne'))).toLp 2, w⟫_ℂ -
          ((m ^ 2 : ℝ) : ℂ) * ⟪(φ.dilate (inv_ne_zero hl.ne')).toLp 2, w⟫_ℂ -
          ∫ x, ⟪φ.dilate (inv_ne_zero hl.ne') x, powerNonlinearity μ p ((w : E → ℂ) x)⟫_ℂ) := by
  set a : ℝ := 2 / (p - 1) with ha
  have hap : a * p - finrank ℝ E = a + 2 - finrank ℝ E := by
    rw [ha]
    field_simp [sub_ne_zero.2 hp]
    ring
  -- The power nonlinearity is homogeneous of degree `p`, and `a p = a + 2`.
  have hN : ∫ x, ⟪φ x, powerNonlinearity μ p (((((l ^ (a - finrank ℝ E / 2) : ℝ) : ℂ) •
      Measure.dilateLp volume ℝ 2 l⁻¹ (inv_pos.2 hl) w : Lp ℂ 2 (volume : Measure E)) :
        E → ℂ) x)⟫_ℂ =
      ((l ^ (a + 2 - finrank ℝ E) : ℝ) : ℂ) *
        ∫ x, ⟪φ.dilate (inv_ne_zero hl.ne') x, powerNonlinearity μ p ((w : E → ℂ) x)⟫_ℂ := by
    rw [integral_congr_ae (by
      filter_upwards [coeFn_smul_dilateLp a hl w] with x hx
      rw [hx, powerNonlinearity_ofReal_mul μ p (Real.rpow_pos_of_pos hl a),
        ← Real.rpow_mul hl.le]), integral_inner_ofReal_mul_comp_smul _
        (fun y ↦ powerNonlinearity μ p ((w : E → ℂ) y)) _ hl, hap]
    simp_rw [SchwartzMap.dilate_apply]
  have hpow : l ^ (a + 2 - finrank ℝ E) = l ^ (a - finrank ℝ E) * l ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hl]
    ring_nf
  rw [hN, inner_toLp_smul_dilateLp _ _ hl, inner_toLp_smul_dilateLp _ _ hl,
    inner_toLp_dilate_inv_laplacian _ hl, hpow]
  push_cast
  ring

/-- **The scaling symmetry of semilinear wave equations.** Let `p ≠ 1` and `λ > 0`. If `(u, v)` is
an energy-class solution of `∂ₜ²u - Δu + m²u + μ|u|^{p-1}u = 0` on `[0, T)`, then
`u_λ(t, x) = λ^{2/(p-1)} u(λt, λx)`, with velocity `v_λ(t, x) = λ^{2/(p-1)+1} v(λt, λx)`, is an
energy-class solution of the equation with mass `λm` on `[0, T/λ)`. In particular, for the wave
equation, `m = 0`, the scaling maps solutions to solutions.

Here `λ^{2/(p-1)} f(λ ·)` is written `λ^{2/(p-1) - d/2} • D_{λ⁻¹} f` through the normalized
dilation `D_r` of `L²` (`MeasureTheory.Measure.dilateLp`), where `d` is the dimension of `E`. -/
theorem IsNLWSolution.rescale (hu : IsNLWSolution μ m p T u v) (hp : p ≠ 1) (hl : 0 < l) :
    IsNLWSolution μ (l * m) p (T / l)
      (fun t ↦ ((l ^ (2 / (p - 1) - finrank ℝ E / 2) : ℝ) : ℂ) •
        Measure.dilateLp volume ℝ 2 l⁻¹ (inv_pos.2 hl) (u (l * t)))
      (fun t ↦ ((l ^ (2 / (p - 1) + 1 - finrank ℝ E / 2) : ℝ) : ℂ) •
        Measure.dilateLp volume ℝ 2 l⁻¹ (inv_pos.2 hl) (v (l * t))) := by
  have hmaps : MapsTo (fun t ↦ l * t) (Ico 0 (T / l)) (Ico 0 T) := mapsTo_mul_Ico hl
  have hcont : Continuous fun t : ℝ ↦ l * t := continuous_const.mul continuous_id
  refine ⟨fun t ht ↦ hasDerivWithinAt_smul_dilateLp_comp_mul _ hl hmaps
      (hu.hasDerivWithinAt (l * t) (hmaps ht)), ?_, fun t ht ↦ ?_, ?_, fun hd T' hT' ↦ ?_,
    fun φ t ht ↦ ?_⟩
  · exact ContinuousOn.smul (f := fun _ ↦ ((l ^ (2 / (p - 1) + 1 - finrank ℝ E / 2) : ℝ) : ℂ))
      (g := fun t ↦ Measure.dilateLp volume ℝ 2 l⁻¹ (inv_pos.2 hl) (v (l * t))) continuousOn_const
      ((LinearIsometryEquiv.continuous _).comp_continuousOn
        (hu.continuousOn_velocity.comp hcont.continuousOn hmaps))
  · rw [Lp.eHomogeneousSobolevNorm_smul, Lp.eHomogeneousSobolevNorm_dilateLp]
    exact ENNReal.mul_ne_top eNorm_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hu.eHomogeneousSobolevNorm_ne_top _ (hmaps ht)))
  · -- The gradient norm at time `t` is a constant multiple of that of `u` at time `λt`.
    have h (t : ℝ) : (Lp.eHomogeneousSobolevNorm (((l ^ (2 / (p - 1) - finrank ℝ E / 2) : ℝ) : ℂ) •
        Measure.dilateLp volume ℝ 2 l⁻¹ (inv_pos.2 hl) (u (l * t))) 1).toReal =
        (‖((l ^ (2 / (p - 1) - finrank ℝ E / 2) : ℝ) : ℂ)‖ₑ *
          ENNReal.ofReal (l⁻¹ ^ (-1 : ℝ))).toReal *
          (Lp.eHomogeneousSobolevNorm (u (l * t)) 1).toReal := by
      rw [Lp.eHomogeneousSobolevNorm_smul, Lp.eHomogeneousSobolevNorm_dilateLp, ← mul_assoc,
        ENNReal.toReal_mul]
    simp_rw [h]
    exact continuousOn_const.mul
      (hu.continuousOn_eHomogeneousSobolevNorm.comp hcont.continuousOn hmaps)
  · -- The space-time integrability, by the change of variables `(s, y) = (λt, λx)`.
    have hq : 0 ≤ strichartzExponent E := by
      rw [strichartzExponent_def]
      have : (3 : ℝ) ≤ finrank ℝ E := by exact_mod_cast hd
      exact div_nonneg (by positivity) (by linarith)
    rw [lintegral_Ico_lintegral_smul_dilateLp _ hq hl T']
    refine ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg hq eNorm_ne_top) ENNReal.ofReal_lt_top) ENNReal.ofReal_lt_top)
      (hu.lintegral_lt_top hd (l * T') ?_)
    rw [mul_comm]
    exact (lt_div_iff₀ hl).1 hT'
  · -- The weak form of the equation: test the equation for `u` against `φ(λ⁻¹ ·)` at time `λt`,
    -- and substitute `s ↦ λs` in the time integral.
    have hpow : l ^ (2 / (p - 1) + 2 - finrank ℝ E) = l ^ (2 / (p - 1) + 1 - finrank ℝ E) * l := by
      rw [← Real.rpow_add_one hl.ne']
      ring_nf
    have hchange := intervalIntegral.integral_comp_mul_left (a := 0) (b := t)
      (fun s ↦ ⟪(Δ (φ.dilate (inv_ne_zero hl.ne'))).toLp 2, u s⟫_ℂ -
        ((m ^ 2 : ℝ) : ℂ) * ⟪(φ.dilate (inv_ne_zero hl.ne')).toLp 2, u s⟫_ℂ -
        ∫ x, ⟪φ.dilate (inv_ne_zero hl.ne') x, powerNonlinearity μ p ((u s : E → ℂ) x)⟫_ℂ) hl.ne'
    simp_rw [integrand_smul_dilateLp μ m hp hl φ]
    rw [intervalIntegral.integral_const_mul, mul_zero, inner_toLp_smul_dilateLp _ _ hl,
      inner_toLp_smul_dilateLp _ _ hl, hchange, mul_zero,
      hu.inner_toLp_eq _ (l * t) (hmaps ht), Complex.real_smul, hpow]
    push_cast
    field_simp

end TauCeti
