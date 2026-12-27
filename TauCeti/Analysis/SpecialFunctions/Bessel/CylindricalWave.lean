/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.SpecialFunctions.Bessel
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Analysis.Calculus.FDeriv.RestrictScalars
import TauCeti.Analysis.InnerProductSpace.Laplacian.Comp
import TauCeti.Analysis.SpecialFunctions.Bessel.J.Basic

/-!
# Cylindrical waves

For complex `R` and an integer `n`, the cylindrical wave `u(x) = Jₙ(R |x|) (x/|x|)ⁿ` on the
plane, with `x` read as a complex number, satisfies the Helmholtz equation `Δu = −R² u`. At the
origin `u` takes the value given by Lean's convention `0 / 0 = 0`, which is its continuous
extension, so the equation holds on the whole plane.

For `n = m ≥ 0` the wave is `Rᵐ xᵐ E_m(R² |x|²)`, with the entire Bessel function
`E_m(y) = 2⁻ᵐ 𝐅(m + 1; −y/4)` (`Complex.besselJEntire`, where `J_m(u) = uᵐ E_m(u²)`). This wave
is smooth (it is not holomorphic, since it depends on `|x|²`), and its Laplacian is computed from
the product rule, the harmonicity of `xᵐ`, the Laplacian of a holomorphic function of `|x|²`
(`ContDiffAt.laplacian_comp_ofReal_norm_sq`), the derivative `E_m′ = −E_{m+1}/2`
(`Complex.hasDerivAt_besselJEntire`) and the three-term recurrence of `E_m`
(`Complex.besselJEntire_eq_mul_sub_mul`). For `n = −m` the wave is `(−1)ᵐ` times the wave of
order `m` at the conjugate point, and the Laplacian commutes with conjugation.

## Main results

* `TauCeti.laplacian_cylindricalWave_complex`: `Δu = −R² u` on `ℂ`.
* `TauCeti.laplacian_cylindricalWave`: the same on `ℝ²`, with `x` read as the complex
  number `x₀ + x₁ i` through `Complex.orthonormalBasisOneI`.

## References

* N. Ja. Vilenkin and A. U. Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 1,
  Kluwer, 1991, §4.4.1; Vol. 2, 1993, §9.1.8.
* B. Braams, `lean-SFVK`, file `SFVK/MotionGroups/Hankel.lean` (`laplacian_cylindricalWave`), and
  B. Braams, `lean-DLMF`, file `DLMF/WaveEquation/Helmholtz.lean` (`helmholtz_cylinderWave`),
  <https://github.com/bjbraams/lean-SFVK>, <https://github.com/bjbraams/lean-DLMF>: the reduction
  to the series form `Rᵐ xᵐ E_m(R² |x|²)` and the conjugation step are adapted from there; the
  Laplacian is computed here with the holomorphic product and chain rules instead of Cartesian
  coordinates.
-/

public section

noncomputable section

open Complex Filter Topology InnerProductSpace
open scoped InnerProductSpace Laplacian ComplexConjugate

namespace TauCeti

/-- The derivative of the profile `t ↦ E_ν(R² t)`, with `E_ν = Complex.besselJEntire ν`. -/
private theorem hasDerivAt_besselJEntire_sq_mul (ν R t : ℂ) :
    HasDerivAt (fun t : ℂ => besselJEntire ν (R ^ 2 * t))
      (-R ^ 2 / 2 * besselJEntire (ν + 1) (R ^ 2 * t)) t := by
  refine ((hasDerivAt_besselJEntire ν (R ^ 2 * t)).comp t
    ((hasDerivAt_id t).const_mul (R ^ 2))).congr_deriv ?_
  ring

/-- The profile `t ↦ E_ν(R² t)` is complex smooth. -/
private theorem contDiff_besselJEntire_sq_mul (ν R : ℂ) {k : WithTop ℕ∞} :
    ContDiff ℂ k (fun t : ℂ => besselJEntire ν (R ^ 2 * t)) :=
  ((differentiable_besselJEntire ν).comp (differentiable_const _ |>.mul differentiable_id)).contDiff

/-- The wave `xᵐ E_m(R² |x|²)` is twice continuously differentiable over `ℝ`. -/
private theorem contDiff_pow_mul_besselJEntire (m : ℕ) (R : ℂ) :
    ContDiff ℝ 2 (fun w : ℂ => w ^ m * besselJEntire m (R ^ 2 * ((‖w‖ ^ 2 : ℝ) : ℂ))) :=
  ((contDiff_id.pow m : ContDiff ℂ 2 fun w : ℂ => w ^ m).restrict_scalars ℝ).mul
    (((contDiff_besselJEntire_sq_mul _ R).restrict_scalars ℝ).comp contDiff_ofReal_norm_sq)

/-- **The Helmholtz equation for the wave `xᵐ E_m(R² |x|²)`**:
`Δ (xᵐ E_m(R² |x|²)) = −R² xᵐ E_m(R² |x|²)` on all of `ℂ`. -/
private theorem laplacian_pow_mul_besselJEntire (m : ℕ) (R z : ℂ) :
    Δ (fun w : ℂ => w ^ m * besselJEntire m (R ^ 2 * ((‖w‖ ^ 2 : ℝ) : ℂ))) z =
      -R ^ 2 * (z ^ m * besselJEntire m (R ^ 2 * ((‖z‖ ^ 2 : ℝ) : ℂ))) := by
  have hGc := contDiff_besselJEntire_sq_mul (k := 2) (m : ℂ) R
  have hH : ContDiffAt ℝ 2 (fun w : ℂ => besselJEntire m (R ^ 2 * ((‖w‖ ^ 2 : ℝ) : ℂ))) z :=
    ((hGc.restrict_scalars ℝ).comp contDiff_ofReal_norm_sq).contDiffAt
  have hJ : ContDiffAt ℂ 2 (fun w : ℂ => w ^ m) z := (contDiff_id.pow m).contDiffAt
  have hHd (v : ℂ) : fderiv ℝ (fun w : ℂ => besselJEntire m (R ^ 2 * ((‖w‖ ^ 2 : ℝ) : ℂ))) z v =
      (2 * ⟪z, v⟫_ℝ : ℝ) * (-R ^ 2 / 2 * besselJEntire (m + 1) (R ^ 2 * ((‖z‖ ^ 2 : ℝ) : ℂ))) := by
    have h := ((hasDerivAt_besselJEntire_sq_mul (m : ℂ) R
      ((‖z‖ ^ 2 : ℝ) : ℂ)).hasFDerivAt.restrictScalars ℝ).comp z (hasFDerivAt_ofReal_norm_sq z)
    simp only [Function.comp_def] at h
    rw [h.fderiv]
    simp only [ContinuousLinearMap.comp_smulₛₗ, RingHom.id_apply, smul_apply,
      ContinuousLinearMap.comp_apply, coe_innerSL_apply, ofRealCLM_apply,
      ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply,
      smul_eq_mul, real_smul]
    push_cast
    ring
  have hJd (v : ℂ) : fderiv ℝ (fun w : ℂ => w ^ m) z v = v * (m * z ^ (m - 1)) := by
    rw [DifferentiableAt.fderiv_restrictScalars_eq_smul_deriv ℝ (hJ.differentiableAt
      (by norm_num)) v, (hasDerivAt_pow m z).deriv, smul_eq_mul]
  rw [(hJ.restrict_scalars ℝ).laplacian_fun_mul_complex hH, hJ.harmonicAt.2.self_of_nhds,
    hGc.contDiffAt.laplacian_comp_ofReal_norm_sq, hHd, hHd, hJd, hJd,
    funext fun t => (hasDerivAt_besselJEntire_sq_mul (m : ℂ) R t).deriv,
    ((hasDerivAt_besselJEntire_sq_mul _ R _).const_mul _).deriv]
  -- The three-term recurrence `E_m = 2 (m + 1) E_{m+1} - y E_{m+2}` at `y = R² |z|²`.
  have hc := besselJEntire_eq_mul_sub_mul (m : ℂ) (R ^ 2 * ((‖z‖ ^ 2 : ℝ) : ℂ))
  rw [show (m : ℂ) + 2 = m + 1 + 1 by ring] at hc
  have hpow : (m : ℂ) * z ^ (m - 1) * z = m * z ^ m := by
    rcases m with _ | m
    · simp
    · rw [Nat.add_sub_cancel, mul_assoc, ← pow_succ]
  simp only [ofReal_pow, neg_mul, real_smul, ofReal_mul, ofReal_ofNat, ofReal_natCast,
    Pi.zero_apply, mul_zero, add_zero, one_mul, Complex.inner, conj_re, mul_re, I_re, zero_mul,
    I_im, conj_im, mul_neg, sub_neg_eq_add, zero_add, Complex.finrank_real_complex] at hc ⊢
  linear_combination (R ^ 2 * z ^ m) * hc + (-2 * R ^ 2 * (m : ℂ) * z ^ (m - 1) *
      besselJEntire (m + 1) (R ^ 2 * (‖z‖ : ℂ) ^ 2)) * re_add_im z -
    (2 * R ^ 2 * besselJEntire (m + 1) (R ^ 2 * (‖z‖ : ℂ) ^ 2)) * hpow

/-- The cylindrical wave of order `m ≥ 0` is `Rᵐ zᵐ E_m(R² |z|²)`, with
`E_m = Complex.besselJEntire m`; at the origin both sides are `0` for `m > 0` and `1` for
`m = 0`. -/
private theorem besselJ_mul_div_norm_pow (m : ℕ) (R z : ℂ) :
    besselJ ((m : ℤ) : ℂ) (R * ‖z‖) * (z / ‖z‖) ^ (m : ℤ) =
      R ^ m * (z ^ m * besselJEntire m (R ^ 2 * ((‖z‖ ^ 2 : ℝ) : ℂ))) := by
  have harg : (R * ‖z‖) ^ 2 = R ^ 2 * ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    ring
  rw [Int.cast_natCast, besselJ_eq_cpow_mul_besselJEntire, cpow_natCast, harg, zpow_natCast]
  rcases eq_or_ne z 0 with rfl | hz
  · rcases m with _ | m <;> simp
  rw [mul_pow, div_pow]
  field_simp [ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz)]

/-- The cylindrical wave of order `−m` is `(−1)ᵐ` times the wave of order `m` at the conjugate
point. -/
private theorem besselJ_neg_mul_div_norm_zpow_neg (m : ℕ) (R z : ℂ) :
    besselJ ((-(m : ℤ) : ℤ) : ℂ) (R * ‖z‖) * (z / ‖z‖) ^ (-(m : ℤ)) =
      (-1) ^ m * (besselJ ((m : ℤ) : ℂ) (R * ‖conj z‖) * (conj z / ‖conj z‖) ^ (m : ℤ)) := by
  have hinv : (z / ‖z‖)⁻¹ = conj z / ‖z‖ := by
    rcases eq_or_ne z 0 with rfl | hz
    · simp
    refine inv_eq_of_mul_eq_one_right ?_
    rw [div_mul_div_comm, mul_conj, normSq_eq_norm_sq, ofReal_pow, ← sq]
    exact div_self (pow_ne_zero 2 (ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz)))
  rw [Int.cast_neg, besselJ_neg_int, zpow_neg, ← inv_zpow, hinv, norm_conj, zpow_natCast,
    zpow_natCast]
  ring

/-- The cylindrical wave of order `m ≥ 0` is the wave `Rᵐ wᵐ E_m(R² |w|²)`. -/
private theorem cylindricalWave_eq (R : ℂ) (m : ℕ) :
    (fun w : ℂ => besselJ ((m : ℤ) : ℂ) (R * ‖w‖) * (w / ‖w‖) ^ (m : ℤ)) =
      R ^ m • fun w : ℂ => w ^ m * besselJEntire m (R ^ 2 * ((‖w‖ ^ 2 : ℝ) : ℂ)) :=
  funext fun w => besselJ_mul_div_norm_pow m R w

/-- The cylindrical wave of order `m ≥ 0` is twice continuously differentiable over `ℝ`. -/
private theorem contDiff_cylindricalWave (R : ℂ) (m : ℕ) :
    ContDiff ℝ 2 (fun w : ℂ => besselJ ((m : ℤ) : ℂ) (R * ‖w‖) * (w / ‖w‖) ^ (m : ℤ)) := by
  rw [cylindricalWave_eq]
  exact (contDiff_pow_mul_besselJEntire m R).const_smul (R ^ m)

/-- The Helmholtz equation for the cylindrical wave of order `m ≥ 0`. -/
private theorem laplacian_cylindricalWave_complex_natCast (R : ℂ) (m : ℕ) (z : ℂ) :
    Δ (fun w : ℂ => besselJ ((m : ℤ) : ℂ) (R * ‖w‖) * (w / ‖w‖) ^ (m : ℤ)) z =
      -R ^ 2 * (besselJ ((m : ℤ) : ℂ) (R * ‖z‖) * (z / ‖z‖) ^ (m : ℤ)) := by
  rw [cylindricalWave_eq, laplacian_smul _ (contDiff_pow_mul_besselJEntire m R).contDiffAt,
    laplacian_pow_mul_besselJEntire, besselJ_mul_div_norm_pow m R z, smul_eq_mul]
  ring

/-- **The Helmholtz equation for the cylindrical wave** on `ℂ`: for complex `R` and an integer
`n`, `u(z) = Jₙ(R |z|) (z/|z|)ⁿ` satisfies `Δu = −R² u`. At the origin `u` is read with Lean's
conventions (`0 / 0 = 0`); with them the equation holds on all of `ℂ`. -/
theorem laplacian_cylindricalWave_complex (R : ℂ) (n : ℤ) (z : ℂ) :
    Δ (fun w : ℂ => besselJ n (R * ‖w‖) * (w / ‖w‖) ^ n) z =
      -R ^ 2 * (besselJ n (R * ‖z‖) * (z / ‖z‖) ^ n) := by
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · exact laplacian_cylindricalWave_complex_natCast R m z
  have heq : (fun w : ℂ => besselJ ((-(m : ℤ) : ℤ) : ℂ) (R * ‖w‖) * (w / ‖w‖) ^ (-(m : ℤ))) =
      ((-1 : ℂ) ^ m • fun w : ℂ =>
        besselJ ((m : ℤ) : ℂ) (R * ‖w‖) * (w / ‖w‖) ^ (m : ℤ)) ∘ conjLIE :=
    funext fun w => besselJ_neg_mul_div_norm_zpow_neg m R w
  rw [heq, laplacian_comp_linearIsometryEquiv_right, Function.comp_apply, conjLIE_apply,
    laplacian_smul _ (contDiff_cylindricalWave R m).contDiffAt,
    laplacian_cylindricalWave_complex_natCast R m, besselJ_neg_mul_div_norm_zpow_neg m R z,
    smul_eq_mul]
  ring

/-- **The Helmholtz equation for the cylindrical wave** on `ℝ²`: for complex `R` and an integer
`n`, `u(x) = Jₙ(R |x|) ((x₀ + x₁ i)/|x|)ⁿ` satisfies `Δu = −R² u`. -/
theorem laplacian_cylindricalWave (R : ℂ) (n : ℤ) (x : EuclideanSpace ℝ (Fin 2)) :
    Δ (fun y : EuclideanSpace ℝ (Fin 2) =>
        besselJ n (R * ‖y‖) * ((y 0 + y 1 * I) / ‖y‖) ^ n) x =
      -R ^ 2 * (besselJ n (R * ‖x‖) * ((x 0 + x 1 * I) / ‖x‖) ^ n) := by
  set e := Complex.orthonormalBasisOneI.repr.symm
  have hfun : (fun y : EuclideanSpace ℝ (Fin 2) =>
      besselJ n (R * ‖y‖) * ((y 0 + y 1 * I) / ‖y‖) ^ n) =
        (fun w : ℂ => besselJ n (R * ‖w‖) * (w / ‖w‖) ^ n) ∘ e := by
    ext y
    simp [e, ← Complex.orthonormalBasisOneI_repr_symm_apply]
  rw [hfun, laplacian_comp_linearIsometryEquiv_right, Function.comp_apply,
    laplacian_cylindricalWave_complex, LinearIsometryEquiv.norm_map,
    Complex.orthonormalBasisOneI_repr_symm_apply]

end TauCeti
