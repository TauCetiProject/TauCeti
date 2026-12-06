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
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Basic

/-!
# Cylindrical waves

For complex `R` and an integer `n`, the cylindrical wave `u(x) = Jₙ(R |x|) (x/|x|)ⁿ` on the
plane, with `x` read as a complex number, satisfies the Helmholtz equation `Δu = −R² u`. At the
origin `u` takes the value given by Lean's convention `0 / 0 = 0`, which is its continuous
extension, so the equation holds on the whole plane.

For `n = m ≥ 0` the wave is `(R/2)ᵐ xᵐ 𝐅(m + 1; −R² |x|²/4)`, with Mathlib's regularized series
`𝐅(b; w) = ₀F₁(; b; w)/Γ(b)`. This function is smooth, and its Laplacian is computed from the
product rule, the harmonicity of `xᵐ`, the Laplacian of a holomorphic function of `|x|²`
(`ContDiffAt.laplacian_comp_ofReal_norm_sq`) and the contiguous relation of `𝐅`. For `n = −m`
the wave is `(−1)ᵐ` times the wave of order `m` at the conjugate point, and the Laplacian commutes
with conjugation.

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
  to the entire wave `(R/2)ᵐ xᵐ 𝐅(m + 1; −R² |x|²/4)` and the conjugation step are adapted from
  there; the Laplacian is computed here with the holomorphic product and chain rules instead of
  Cartesian coordinates.
-/

public section

noncomputable section

open Complex Filter Topology InnerProductSpace
open scoped InnerProductSpace Laplacian ComplexConjugate

namespace TauCeti

/-- The derivative of the profile `w ↦ 𝐅(b; −R² w/4)`, as `HasDerivAt`. -/
private theorem hasDerivAt_regularizedHGFun_neg_sq_mul_div_four (R : ℂ) (b w : ℂ) :
    HasDerivAt (fun w : ℂ => regularizedHGFun 0 {b} (-R ^ 2 * w / 4))
      (-R ^ 2 / 4 * regularizedHGFun 0 {b + 1} (-R ^ 2 * w / 4)) w := by
  refine ((hasDerivAt_regularizedHGFun_zero_singleton b _).comp w
    (((hasDerivAt_id w).const_mul (-R ^ 2)).div_const 4)).congr_deriv ?_
  simp only [id]
  ring

/-- The derivative of the profile `w ↦ 𝐅(b; −R² w/4)`. -/
private theorem deriv_regularizedHGFun_neg_sq_mul_div_four (R b : ℂ) :
    deriv (fun w : ℂ => regularizedHGFun 0 {b} (-R ^ 2 * w / 4)) =
      fun w => -R ^ 2 / 4 * regularizedHGFun 0 {b + 1} (-R ^ 2 * w / 4) :=
  funext fun w => (hasDerivAt_regularizedHGFun_neg_sq_mul_div_four R b w).deriv

/-- The profile `w ↦ 𝐅(b; −R² w/4)` is complex smooth. -/
private theorem contDiff_regularizedHGFun_neg_sq_mul_div_four (R b : ℂ) {k : WithTop ℕ∞} :
    ContDiff ℂ k (fun w : ℂ => regularizedHGFun 0 {b} (-R ^ 2 * w / 4)) :=
  Differentiable.contDiff fun w =>
    (hasDerivAt_regularizedHGFun_neg_sq_mul_div_four R b w).differentiableAt

/-- The entire cylindrical wave `xᵐ 𝐅(m + 1; −R² |x|²/4)` is real smooth. -/
private theorem contDiff_pow_mul_regularizedHGFun (m : ℕ) (R : ℂ) :
    ContDiff ℝ 2 (fun w : ℂ =>
      w ^ m * regularizedHGFun 0 {(m : ℂ) + 1} (-R ^ 2 * ((‖w‖ ^ 2 : ℝ) : ℂ) / 4)) :=
  ((contDiff_id.pow m : ContDiff ℂ 2 fun w : ℂ => w ^ m).restrict_scalars ℝ).mul
    (((contDiff_regularizedHGFun_neg_sq_mul_div_four R _).restrict_scalars ℝ).comp
      (ofRealCLM.contDiff.comp (contDiff_norm_sq ℝ)))

/-- **The Helmholtz equation for the entire cylindrical wave**:
`Δ (xᵐ 𝐅(m + 1; −R² |x|²/4)) = −R² xᵐ 𝐅(m + 1; −R² |x|²/4)` on all of `ℂ`. -/
private theorem laplacian_pow_mul_regularizedHGFun (m : ℕ) (R z : ℂ) :
    Δ (fun w : ℂ =>
        w ^ m * regularizedHGFun 0 {(m : ℂ) + 1} (-R ^ 2 * ((‖w‖ ^ 2 : ℝ) : ℂ) / 4)) z =
      -R ^ 2 * (z ^ m * regularizedHGFun 0 {(m : ℂ) + 1} (-R ^ 2 * ((‖z‖ ^ 2 : ℝ) : ℂ) / 4)) := by
  have hGc := contDiff_regularizedHGFun_neg_sq_mul_div_four (k := 2) R ((m : ℂ) + 1)
  have hH : ContDiffAt ℝ 2 (fun w : ℂ =>
      regularizedHGFun 0 {(m : ℂ) + 1} (-R ^ 2 * ((‖w‖ ^ 2 : ℝ) : ℂ) / 4)) z :=
    ((hGc.restrict_scalars ℝ).comp (ofRealCLM.contDiff.comp (contDiff_norm_sq ℝ))).contDiffAt
  have hJ : ContDiffAt ℂ 2 (fun w : ℂ => w ^ m) z := (contDiff_id.pow m).contDiffAt
  have hn : HasFDerivAt (fun y : ℂ ↦ ‖y‖ ^ 2) ((2 : ℝ) • innerSL ℝ z) z := by
    have h := (hasStrictFDerivAt_norm_sq z).hasFDerivAt
    rwa [← ofNat_smul_eq_nsmul ℝ 2] at h
  have hφ : HasFDerivAt (fun y : ℂ ↦ ((‖y‖ ^ 2 : ℝ) : ℂ))
      (ofRealCLM.comp ((2 : ℝ) • innerSL ℝ z)) z :=
    ofRealCLM.hasFDerivAt.comp z hn
  have hHd (v : ℂ) : fderiv ℝ (fun w : ℂ =>
      regularizedHGFun 0 {(m : ℂ) + 1} (-R ^ 2 * ((‖w‖ ^ 2 : ℝ) : ℂ) / 4)) z v =
        (2 * ⟪z, v⟫_ℝ : ℝ) * (-R ^ 2 / 4 *
          regularizedHGFun 0 {(m : ℂ) + 1 + 1} (-R ^ 2 * ((‖z‖ ^ 2 : ℝ) : ℂ) / 4)) := by
    have h := ((hasDerivAt_regularizedHGFun_neg_sq_mul_div_four R ((m : ℂ) + 1)
      ((‖z‖ ^ 2 : ℝ) : ℂ)).hasFDerivAt.restrictScalars ℝ).comp z hφ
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
    deriv_regularizedHGFun_neg_sq_mul_div_four,
    ((hasDerivAt_regularizedHGFun_neg_sq_mul_div_four R _ _).const_mul _).deriv]
  have hc := regularizedHGFun_zero_singleton_eq_mul_add_mul ((m : ℂ) + 1)
    (-(R ^ 2 * (‖z‖ : ℂ) ^ 2) / 4)
  rw [show (m : ℂ) + 1 + 2 = m + 1 + 1 + 1 by ring] at hc
  have hpow : (m : ℂ) * z ^ (m - 1) * z = m * z ^ m := by
    rcases m with _ | m
    · simp
    · rw [Nat.add_sub_cancel, mul_assoc, ← pow_succ]
  simp only [ofReal_pow, neg_mul, real_smul, ofReal_mul, ofReal_ofNat, ofReal_natCast,
    Pi.zero_apply, mul_zero, add_zero, one_mul, Complex.inner, conj_re, mul_re, I_re, zero_mul,
    I_im, conj_im, mul_neg, sub_neg_eq_add, zero_add, Complex.finrank_real_complex]
  linear_combination (R ^ 2 * z ^ m) * hc + (-R ^ 2 * (m : ℂ) * z ^ (m - 1) *
      regularizedHGFun 0 {(m : ℂ) + 1 + 1} (-(R ^ 2 * (‖z‖ : ℂ) ^ 2) / 4)) * re_add_im z -
    (R ^ 2 * regularizedHGFun 0 {(m : ℂ) + 1 + 1} (-(R ^ 2 * (‖z‖ : ℂ) ^ 2) / 4)) * hpow

/-- The cylindrical wave of order `m ≥ 0` is the entire wave `(R/2)ᵐ zᵐ 𝐅(m + 1; −R² |z|²/4)`;
at the origin both sides are `0` for `m > 0` and `1` for `m = 0`. -/
private theorem besselJ_mul_div_norm_pow (m : ℕ) (R z : ℂ) :
    besselJ ((m : ℤ) : ℂ) (R * ‖z‖) * (z / ‖z‖) ^ (m : ℤ) =
      (R / 2) ^ m *
        (z ^ m * regularizedHGFun 0 {(m : ℂ) + 1} (-R ^ 2 * ((‖z‖ ^ 2 : ℝ) : ℂ) / 4)) := by
  rcases eq_or_ne z 0 with rfl | hz
  · rcases m with _ | m <;> simp [besselJ_def, Nat.cast_add_one_ne_zero]
  have harg : -(R * ‖z‖ / 2) ^ 2 = -R ^ 2 * ((‖z‖ ^ 2 : ℝ) : ℂ) / 4 := by
    push_cast
    ring
  simp only [besselJ_def, Int.cast_natCast, cpow_natCast, zpow_natCast, harg]
  rw [div_pow, div_pow, div_pow, mul_pow]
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

/-- The cylindrical wave of order `m ≥ 0` is the entire wave `(R/2)ᵐ wᵐ 𝐅(m + 1; −R² |w|²/4)`. -/
private theorem cylindricalWave_eq (R : ℂ) (m : ℕ) :
    (fun w : ℂ => besselJ ((m : ℤ) : ℂ) (R * ‖w‖) * (w / ‖w‖) ^ (m : ℤ)) =
      (R / 2) ^ m • fun w : ℂ =>
        w ^ m * regularizedHGFun 0 {(m : ℂ) + 1} (-R ^ 2 * ((‖w‖ ^ 2 : ℝ) : ℂ) / 4) :=
  funext fun w => besselJ_mul_div_norm_pow m R w

/-- The cylindrical wave of order `m ≥ 0` is real smooth. -/
private theorem contDiff_cylindricalWave (R : ℂ) (m : ℕ) :
    ContDiff ℝ 2 (fun w : ℂ => besselJ ((m : ℤ) : ℂ) (R * ‖w‖) * (w / ‖w‖) ^ (m : ℤ)) := by
  rw [cylindricalWave_eq]
  exact (contDiff_pow_mul_regularizedHGFun m R).const_smul ((R / 2) ^ m)

/-- The Helmholtz equation for the cylindrical wave of order `m ≥ 0`. -/
private theorem laplacian_cylindricalWave_complex_natCast (R : ℂ) (m : ℕ) (z : ℂ) :
    Δ (fun w : ℂ => besselJ ((m : ℤ) : ℂ) (R * ‖w‖) * (w / ‖w‖) ^ (m : ℤ)) z =
      -R ^ 2 * (besselJ ((m : ℤ) : ℂ) (R * ‖z‖) * (z / ‖z‖) ^ (m : ℤ)) := by
  rw [cylindricalWave_eq, laplacian_smul _ (contDiff_pow_mul_regularizedHGFun m R).contDiffAt,
    laplacian_pow_mul_regularizedHGFun, besselJ_mul_div_norm_pow m R z, smul_eq_mul]
  ring

/-- **The Helmholtz equation for the cylindrical wave** on `ℂ`: for complex `R` and an integer
`n`, `u(z) = Jₙ(R |z|) (z/|z|)ⁿ` satisfies `Δu = −R² u`. At the origin `u` is read with Lean's
conventions (`0 / 0 = 0`); with them `u` is smooth on all of `ℂ`. -/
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
