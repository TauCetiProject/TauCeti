/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Fuchsian.LevelOne.Triangle.Deformation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo

/-!
# Growth of the deformed systolic words

The long lower-unipotent powers in an integral congruence word become elliptic powers in the
matrix deformation of the modular generators. After division by the level, they converge to
scalar multiples
of the lower nilpotent matrix. Multiplying these limits computes the leading trace of the two
words used for a congruence element that survives cusp filling. These results concern the
matrices; identifying them with the compact uniformization and comparing geodesic lengths
are separate steps. The integral words are in `TauCeti.NumberTheory.Modular.SystolicWitness`.

The power calculation uses `Matrix.SpecialLinearGroup.coe_zpow_eq_cos_smul_one_add`, and
`Real.continuous_sinc` controls the vanishing angle.

The deformation is the one in B. Bakker and J. Tsimerman, *p-torsion monodromy representations
of elliptic curves over geometric function fields*, Annals of Mathematics 184 (2016),
709–744, §3.2. The words replace the peripheral element in the proof of their Lemma 5.
-/

public section

noncomputable section

open Filter Real Topology Matrix
open scoped MatrixGroups

namespace TauCeti.TriangleDeformation

/-- A lower elliptic power whose exponent divided by the level tends to `a`, divided by the
level, tends to `sin (π*a)/π` times the lower nilpotent matrix. -/
theorem tendsto_scaled_slL_zpow {p : ℕ → ℕ} (hp : ∀ k, 6 ≤ p k)
    (hpt : Tendsto p atTop atTop) {n : ℕ → ℤ} {a : ℝ}
    (hn : Tendsto (fun k ↦ (n k : ℝ) / p k) atTop (𝓝 a)) :
    Tendsto (fun k ↦ (p k : ℝ)⁻¹ •
      ((slL (four_mul_sin_pi_div_sq_le_one (hp k)) ^ n k : SL(2, ℝ)) :
        Matrix (Fin 2) (Fin 2) ℝ)) atTop (𝓝 ((sin (π * a) / π) • !![0, 0; 1, 0])) := by
  have hp0 (k) : (p k : ℝ) ≠ 0 := by have := hp k; positivity
  have hθ := (tendsto_const_div_atTop_nhds_zero_nat π).comp hpt
  have hangle : Tendsto (fun k ↦ (n k : ℝ) * (π / p k)) atTop (𝓝 (π * a)) := by
    convert hn.const_mul π using 1
    funext k
    ring
  have hden : Tendsto (fun k ↦ sin (π / p k) * p k) atTop (𝓝 π) := by
    have h := ((Real.continuous_sinc.tendsto 0).comp hθ).mul_const π
    simp only [Real.sinc_zero, one_mul] at h
    refine h.congr' (Eventually.of_forall fun k ↦ ?_)
    dsimp only [Function.comp_def]
    rw [Real.sinc_of_ne_zero (div_ne_zero pi_ne_zero (hp0 k))]
    field_simp
  have hcoeff := (Real.continuous_sin.tendsto _ |>.comp hangle).div hden pi_ne_zero
  have hcos : Tendsto (fun k ↦ cos ((n k : ℝ) * (π / p k)) / p k) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero, div_eq_mul_inv] using
      (Real.continuous_cos.tendsto _ |>.comp hangle).mul
        ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).comp hpt)
  have hmatrix : Tendsto (fun k ↦ L (π / p k) - cos (π / p k) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
      atTop (𝓝 !![0, 0; 1, 0]) := by
    have hzero : (!![1, 0; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ) - 1 = !![0, 0; 1, 0] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    simpa only [Function.comp_def, cos_zero, one_smul, hzero] using
      (tendsto_L_pi_div.comp hpt).sub
        ((Real.continuous_cos.tendsto _ |>.comp hθ).smul
          (tendsto_const_nhds (x := (1 : Matrix (Fin 2) (Fin 2) ℝ))))
  have hlim := (hcos.smul (tendsto_const_nhds (x := (1 : Matrix (Fin 2) (Fin 2) ℝ)))).add
    (hcoeff.smul hmatrix)
  simp only [zero_smul, zero_add] at hlim
  refine hlim.congr' (Eventually.of_forall fun k ↦ ?_)
  have hpow := SpecialLinearGroup.coe_zpow_eq_cos_smul_one_add
    (A := slL (four_mul_sin_pi_div_sq_le_one (hp k))) (θ := π / p k) (by simp)
    (TauCeti.sin_pi_div_pos (by have := hp k; exact_mod_cast (by omega : 1 < p k))).ne' (n k)
  dsimp only [Function.comp_def, Pi.div_apply]
  rw [hpow]
  simp [coe_slL, smul_add, smul_smul, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]

/-- The deformed congruence word at level `3*r + (ε+1) + 6`, for the two residue
classes `ε : Fin 2`. Its integer counterpart has parameter `r + 2` and residue `ε + 1`. -/
def systolicWitness (r : ℕ) (ε : Fin 2) : SL(2, ℝ) :=
  let h := four_mul_sin_pi_div_sq_le_one (p := 3 * r + (ε.val + 1) + 6) (by omega)
  let u := slU h
  let l := slL h
  let first := l ^ (2 * (r : ℤ) + (ε.val + 1 : ℕ) + 3)
  let last := l ^ (-(r : ℤ) - 3)
  if ε = 0 then -(first * u ^ (3 : ℤ) * last * u ^ (3 : ℤ))
  else first * u ^ (-3 : ℤ) * last * u * l * u

/-- The two words defining the deformed witness, with the upper and lower elliptic
matrices evaluated at its level. -/
theorem systolicWitness_def (r : ℕ) (ε : Fin 2) :
    systolicWitness r ε =
      let h := four_mul_sin_pi_div_sq_le_one (p := 3 * r + (ε.val + 1) + 6) (by omega)
      let u := slU h
      let l := slL h
      let first := l ^ (2 * (r : ℤ) + (ε.val + 1 : ℕ) + 3)
      let last := l ^ (-(r : ℤ) - 3)
      if ε = 0 then -(first * u ^ (3 : ℤ) * last * u ^ (3 : ℤ))
      else first * u ^ (-3 : ℤ) * last * u * l * u :=
  (rfl)

private theorem tendsto_scaled_witness_power (x : ℕ) (a b : ℤ) :
    Tendsto (fun r : ℕ ↦ (3 * (r : ℝ) + x + 6)⁻¹ •
      ((slL (four_mul_sin_pi_div_sq_le_one (p := 3 * r + x + 6) (by omega)) ^
        (a * (r : ℤ) + b) : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ))
      atTop (𝓝 ((sin (π * ((a : ℝ) / 3)) / π) • !![0, 0; 1, 0])) := by
  have hp (r : ℕ) : 6 ≤ 3 * r + x + 6 := by omega
  have hpt : Tendsto (fun r : ℕ ↦ 3 * r + x + 6) atTop atTop :=
    tendsto_atTop_mono (fun r ↦ by dsimp; omega) tendsto_id
  have hn : Tendsto (fun r : ℕ ↦ ((a * (r : ℤ) + b : ℤ) : ℝ) / (3 * r + x + 6 : ℕ))
      atTop (𝓝 ((a : ℝ) / 3)) := by
    convert tendsto_add_mul_div_add_mul_atTop_nhds (b : ℝ) (x + 6) (a : ℝ)
      (by norm_num : (3 : ℝ) ≠ 0) using 1
    funext r
    push_cast
    ring
  simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using
    tendsto_scaled_slL_zpow hp hpt hn

private theorem trace_witness_limit_one :
    (-((sin (π * (2 / 3)) / π) • (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) *
      ((slU (θ := 0) (by simp) ^ (3 : ℤ) : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) *
      (sin (π * -(1 / 3)) / π) • !![0, 0; 1, 0] *
      ((slU (θ := 0) (by simp) ^ (3 : ℤ) : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ))).trace =
        27 / (4 * π ^ 2) := by
  -- Normalize the angles to match the standard special-angle sine identities.
  norm_num [SpecialLinearGroup.coe_pow, coe_slU, U_zero, pow_succ,
    Matrix.mul_fin_two, Matrix.trace_fin_two, Matrix.smul_apply, Matrix.mul_apply,
    Fin.sum_univ_two, show π * (2 / 3) = π - π / 3 by ring,
    show π * -(1 / 3) = -(π / 3) by ring, sin_pi_sub, sin_neg,
    show π * (1 / 3) = π / 3 by ring, sin_pi_div_three]
  field_simp
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

private theorem trace_witness_limit_two :
    ((sin (π * (2 / 3)) / π) • (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) *
      ((slU (θ := 0) (by simp) ^ (-3 : ℤ) : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) *
      (sin (π * -(1 / 3)) / π) • !![0, 0; 1, 0] *
      (slU (θ := 0) (by simp) : Matrix (Fin 2) (Fin 2) ℝ) *
      (slL (θ := 0) (by simp) : Matrix (Fin 2) (Fin 2) ℝ) *
      (slU (θ := 0) (by simp) : Matrix (Fin 2) (Fin 2) ℝ)).trace =
        27 / (4 * π ^ 2) := by
  -- Normalize the angles to match the standard special-angle sine identities.
  norm_num [zpow_negSucc, SpecialLinearGroup.coe_inv, SpecialLinearGroup.coe_pow,
    coe_slU, coe_slL, U_zero, L_zero, Matrix.adjugate_fin_two, pow_succ,
    Matrix.mul_fin_two, Matrix.trace_fin_two, Matrix.smul_apply, Matrix.mul_apply,
    Fin.sum_univ_two, show π * (2 / 3) = π - π / 3 by ring,
    show π * -(1 / 3) = -(π / 3) by ring, sin_pi_sub, sin_neg,
    show π * (1 / 3) = π / 3 by ring, sin_pi_div_three]
  field_simp
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

/-- In either nonzero residue class modulo three, the normalized trace of the deformed
congruence word tends to the positive constant `27/(4*π²)`. -/
theorem tendsto_trace_systolicWitness (ε : Fin 2) :
    Tendsto (fun r ↦ (systolicWitness r ε : Matrix (Fin 2) (Fin 2) ℝ).trace /
      (3 * (r : ℝ) + (ε.val + 1 : ℕ) + 6) ^ 2) atTop (𝓝 (27 / (4 * π ^ 2))) := by
  let p (r : ℕ) := 3 * r + (ε.val + 1) + 6
  have hp (r) : 6 ≤ p r := by dsimp [p]; omega
  have hpt : Tendsto p atTop atTop := by
    exact tendsto_atTop_mono (fun r ↦ by dsimp [p]; omega) tendsto_id
  have hu : Tendsto (fun r ↦ slU (four_mul_sin_pi_div_sq_le_one (hp r))) atTop
      (𝓝 (slU (θ := 0) (by simp))) := by
    apply tendsto_subtype_rng.2
    simpa only [Function.comp_def, coe_slU, U_zero] using tendsto_U_pi_div.comp hpt
  have hl : Tendsto (fun r ↦ slL (four_mul_sin_pi_div_sq_le_one (hp r))) atTop
      (𝓝 (slL (θ := 0) (by simp))) := by
    apply tendsto_subtype_rng.2
    simpa only [Function.comp_def, coe_slL, L_zero] using tendsto_L_pi_div.comp hpt
  have h₁ := tendsto_scaled_witness_power (ε.val + 1) 2 ((ε.val + 1 : ℕ) + 3)
  have h₂ := tendsto_scaled_witness_power (ε.val + 1) (-1) (-3)
  simp only [add_assoc, neg_one_mul] at h₁ h₂
  fin_cases ε
  · have h := (((h₁.mul (tendsto_subtype_rng.1 (hu.zpow (3 : ℤ)))).mul h₂).mul
      (tendsto_subtype_rng.1 (hu.zpow (3 : ℤ)))).neg
    have h := (continuous_id.matrix_trace.tendsto _).comp h
    norm_num only [id_eq] at h
    rw [trace_witness_limit_one] at h
    convert h using 1
    funext r
    dsimp only [Function.comp_def]
    simp [systolicWitness_def, p, SpecialLinearGroup.coe_neg, SpecialLinearGroup.coe_mul,
      smul_smul, Matrix.trace_smul, Matrix.trace_neg,
      div_eq_mul_inv]
    field_simp
    ring_nf
  · have h := (((((h₁.mul (tendsto_subtype_rng.1 (hu.zpow (-3 : ℤ)))).mul h₂).mul
      (tendsto_subtype_rng.1 hu)).mul (tendsto_subtype_rng.1 hl)).mul
      (tendsto_subtype_rng.1 hu))
    have h := (continuous_id.matrix_trace.tendsto _).comp h
    norm_num only [id_eq] at h
    rw [trace_witness_limit_two] at h
    convert h using 1
    funext r
    dsimp only [Function.comp_def]
    simp [systolicWitness_def, p, SpecialLinearGroup.coe_mul,
      smul_smul, Matrix.trace_smul, div_eq_mul_inv]
    field_simp
    simp only [Matrix.trace_fin_two]
    ring_nf

/-- For both nonzero residue classes modulo three, the deformed congruence words are
hyperbolic once the level is sufficiently large. In particular, their projective classes
are nonidentity. -/
theorem eventually_isHyperbolic_systolicWitness (ε : Fin 2) :
    ∀ᶠ r in atTop, (systolicWitness r ε : Matrix (Fin 2) (Fin 2) ℝ).IsHyperbolic := by
  have hp : Tendsto (fun r : ℕ ↦ 3 * (r : ℝ) + (ε.val + 1 : ℕ) + 6) atTop atTop := by
    exact tendsto_atTop_add_const_right _ 6 (tendsto_atTop_add_const_right _ ((ε.val + 1 : ℕ) : ℝ)
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 3)))
  have hzero : Tendsto (fun r : ℕ ↦ 2 / (3 * (r : ℝ) + (ε.val + 1 : ℕ) + 6) ^ 2) atTop (𝓝 0) := by
    simpa only [Pi.inv_apply, ← inv_pow, zero_pow (by decide : 2 ≠ 0),
      mul_zero, div_eq_mul_inv] using
      (hp.inv_tendsto_atTop.pow 2).const_mul 2
  have hlt := hzero.eventually_lt (tendsto_trace_systolicWitness ε)
    (by positivity : (0 : ℝ) < 27 / (4 * π ^ 2))
  filter_upwards [hlt] with r hr
  apply (isHyperbolic_iff_two_lt_abs_trace (systolicWitness r ε).det_coe).2
  have hpos : (0 : ℝ) < (3 * (r : ℝ) + (ε.val + 1 : ℕ) + 6) ^ 2 := by positivity
  exact lt_of_lt_of_le ((div_lt_div_iff_of_pos_right hpos).1 hr) (le_abs_self _)

end TauCeti.TriangleDeformation
