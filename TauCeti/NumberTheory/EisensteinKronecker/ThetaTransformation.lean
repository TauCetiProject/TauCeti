/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.EisensteinKronecker.Completed
public import TauCeti.NumberTheory.EisensteinKronecker.Dual

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Algebra.Module.ZLattice.ChangeOfVariables
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.Fourier.FourierCharDeriv
import TauCeti.Analysis.Fourier.Poisson.Lattice
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# The theta transformation formula of the Eisenstein–Kronecker theta function

Let `Λ ⊆ ℂ^ι` be a full lattice, `H(z, w) = ∑ᵢ hᵢ zᵢ conj wᵢ` a positive definite diagonal
Hermitian form, `Λ*` the dual of `Λ` for the alternating pairing `⟨z, w⟩ = Im H(z, w)` and
`vol_H Λ` its metric covolume. For the multi-index `ν = 0` the Eisenstein–Kronecker theta
function

`Θ(z, w, t; Λ) = ∑_{λ ∈ Λ, λ ≠ -z} exp(2πi ⟨λ, w⟩) exp(-π t H(z + λ, z + λ))`

satisfies, for `t > 0`, the transformation formula

`Θ(z, w, t; Λ) + δ_{z ∈ Λ} e(⟨w, z⟩) =
  e(⟨w, z⟩) / (vol_H Λ · t^d) · (Θ(w, z, 1/t; Λ*) + δ_{w ∈ Λ*} e(⟨z, w⟩))`,

where `e(x) = exp(2πi x)` and `d` is the cardinality of `ι`
(`TauCeti.EisensteinKronecker.kroneckerTheta_zero_functional_equation`). The two correction terms
restore the summands at `λ = -z` and at `μ = -w`, which `kroneckerTheta` omits. They are the
source of the two possible poles of the completed series `π^(-s) Γ(s) K⁰(z, w, s)`, at `s = 0`
and at `s = d`. The formula is the input for the meromorphic continuation of `K⁰` and its
functional equation exchanging `(Λ, z, w)` with `(Λ*, w, z)`: split the Mellin integral of
`TauCeti.EisensteinKronecker.mellin_kroneckerTheta` at `t = 1` and apply the formula to the part
near `0`.

The formula is Poisson summation over a lattice (`SchwartzMap.tsum_eq_tsum_dual_fourier`) applied
to the Gaussian `x ↦ exp(-π t H(x, x))` twisted by the character `x ↦ e(⟨x, w⟩)`. To apply it, the
space `ℂ^ι` is identified with the Euclidean space `EuclideanSpace ℂ ι` by `x ↦ (√hᵢ xᵢ)`, which
carries the real inner product `Re H` to the Euclidean one. Under this identification the
Euclidean covolume of `Λ` is `vol_H Λ`, and the Euclidean dual of `Λ` is `-i Λ*`, since
`Re H(-i u, m) = Im H(u, m)`. The Fourier transform of the twisted Gaussian is
`t^(-d) exp(-π H(ξ - i w, ξ - i w) / t)`, by `fourier_gaussian_innerProductSpace'`.

## Main results

* `TauCeti.EisensteinKronecker.kroneckerTheta_zero_functional_equation`: the theta transformation
  formula for `ν = 0`.

## References

* G. Kings and J. Sprang, *Eisenstein–Kronecker classes, integrality of critical values of
  Hecke L-functions and p-adic interpolation*, proof of Proposition 3.13.
* A. Weil, *Elliptic functions according to Eisenstein and Kronecker*.
-/

public section

noncomputable section

open Complex ComplexConjugate MeasureTheory
open scoped Real RealInnerProductSpace FourierTransform SchwartzMap

namespace TauCeti.EisensteinKronecker

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {h : ι → ℝ}

/-! ### The Euclidean model of `(ℂ^ι, Re H)` -/

/-- The complex-linear automorphism `x ↦ (√hᵢ xᵢ)` of `ℂ^ι`. -/
private def sqrtScale (hh : ∀ i, 0 < h i) : (ι → ℂ) ≃L[ℂ] (ι → ℂ) :=
  (LinearEquiv.piCongrRight fun i ↦ LinearEquiv.smulOfUnit
    (Units.mk0 ((√(h i) : ℝ) : ℂ)
      (ofReal_ne_zero.2 (Real.sqrt_pos.2 (hh i)).ne'))).toContinuousLinearEquiv

omit [DecidableEq ι] in
private theorem sqrtScale_apply (hh : ∀ i, 0 < h i) (x : ι → ℂ) (i : ι) :
    sqrtScale hh x i = (√(h i) : ℂ) * x i := by
  simp [sqrtScale, LinearEquiv.smulOfUnit]

/-- The real-linear isomorphism `u ↦ (uᵢ / √hᵢ)` from `EuclideanSpace ℂ ι` onto `ℂ^ι`. Its inverse
`x ↦ (√hᵢ xᵢ)` carries `Re H` to the Euclidean inner product. -/
private def euclideanModel (hh : ∀ i, 0 < h i) : EuclideanSpace ℂ ι ≃L[ℝ] (ι → ℂ) :=
  (PiLp.continuousLinearEquiv 2 ℝ fun _ : ι ↦ ℂ).trans ((sqrtScale hh).symm.restrictScalars ℝ)

omit [DecidableEq ι] in
private theorem euclideanModel_symm_apply (hh : ∀ i, 0 < h i) (x : ι → ℂ) (i : ι) :
    (euclideanModel hh).symm x i = (√(h i) : ℂ) * x i := by
  simp [euclideanModel, sqrtScale_apply]

/-- The Euclidean model carries `Re H` to the real inner product. -/
private theorem inner_euclideanModel_symm (hh : ∀ i, 0 < h i) (x y : ι → ℂ) :
    ⟪(euclideanModel hh).symm x, (euclideanModel hh).symm y⟫ = (hermitianPairing h x y).re := by
  rw [PiLp.inner_apply, hermitianPairing_apply, re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hs : ((√(h i) : ℝ) : ℂ) * (√(h i) : ℝ) = h i := by
    rw [← ofReal_mul, Real.mul_self_sqrt (hh i).le]
  rw [Complex.inner, euclideanModel_symm_apply, euclideanModel_symm_apply, ← conj_re]
  congr 1
  simp only [map_mul, conj_ofReal, conj_conj]
  linear_combination (x i * conj (y i)) * hs

private theorem norm_euclideanModel_symm_sq (hh : ∀ i, 0 < h i) (x : ι → ℂ) :
    ‖(euclideanModel hh).symm x‖ ^ 2 = (hermitianPairing h x x).re := by
  rw [← real_inner_self_eq_norm_sq, inner_euclideanModel_symm]

/-- The image of `Λ` in the Euclidean model. -/
private abbrev modelLattice (hh : ∀ i, 0 < h i) (Λ : Submodule ℤ (ι → ℂ)) :
    Submodule ℤ (EuclideanSpace ℂ ι) :=
  ZLattice.comap ℝ Λ (euclideanModel hh).toLinearMap

omit [DecidableEq ι] in
/-- The Euclidean covolume of the image of `Λ` is the metric covolume `vol_H Λ`. -/
private theorem covolume_modelLattice (hh : ∀ i, 0 < h i) (Λ : Submodule ℤ (ι → ℂ))
    [DiscreteTopology Λ] [IsZLattice ℝ Λ] :
    ZLattice.covolume (modelLattice hh Λ) = metricCovolume h Λ := by
  classical
  -- The coordinate map `ofLp` preserves volume, and `(sqrtScale hh)⁻¹` has complex determinant
  -- `∏ᵢ (√hᵢ)⁻¹`.
  have hofLp : MeasurePreserving (PiLp.continuousLinearEquiv 2 ℝ fun _ : ι ↦ ℂ) :=
    PiLp.volume_preserving_symm_measurableEquiv_toLp fun _ : ι ↦ ℂ
  have hdet : LinearMap.det ((sqrtScale hh).symm.toLinearMap : (ι → ℂ) →ₗ[ℂ] (ι → ℂ)) =
      ∏ i, (((√(h i) : ℝ) : ℂ))⁻¹ := by
    have : ((sqrtScale hh).symm.toLinearMap : (ι → ℂ) →ₗ[ℂ] (ι → ℂ)) =
        (Matrix.diagonal fun i ↦ (((√(h i) : ℝ) : ℂ))⁻¹).mulVecLin := by
      refine LinearMap.ext fun x ↦ funext fun i ↦ ?_
      rw [Matrix.mulVecLin_apply, Matrix.mulVec_diagonal]
      obtain ⟨y, rfl⟩ := (sqrtScale hh).surjective x
      have hi : ((√(h i) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 (hh i)).ne'
      simp [sqrtScale_apply, hi]
    rw [this, Matrix.det_mulVecLin, Matrix.det_diagonal]
  have hcomp : modelLattice hh Λ = ZLattice.comap ℝ
      (ZLattice.comap ℝ Λ ((sqrtScale hh).symm.restrictScalars ℝ).toLinearMap)
      (PiLp.continuousLinearEquiv 2 ℝ fun _ : ι ↦ ℂ).toLinearMap := by
    rw [ZLattice.comap_comp]
    rfl
  rw [hcomp]
  refine (ZLattice.covolume_comap
    (ZLattice.comap ℝ Λ ((sqrtScale hh).symm.restrictScalars ℝ).toLinearMap)
    (F := EuclideanSpace ℂ ι) (he := hofLp)).trans ?_
  refine (ZLattice.covolume_comap_restrictScalars Λ (sqrtScale hh).symm).trans ?_
  rw [hdet, metricCovolume_def, map_prod, ← Finset.prod_inv_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [normSq_inv, inv_inv, normSq_ofReal, Real.mul_self_sqrt (hh i).le]

/-- The Euclidean dual of the image of `Λ` is the image of `-i Λ*`: a vector `m` lies in it exactly
when `i m`, read back in `ℂ^ι`, lies in the alternating dual `Λ*`. -/
private theorem mem_dual_modelLattice (hh : ∀ i, 0 < h i) (Λ : Submodule ℤ (ι → ℂ))
    {m : EuclideanSpace ℂ ι} :
    m ∈ ZLattice.dual (modelLattice hh Λ) ↔ I • euclideanModel hh m ∈ alternatingDual h Λ := by
  -- `Re H(u, l) = Im H(i u, l)` turns one integrality condition into the other.
  have key (l : ι → ℂ) : ⟪m, (euclideanModel hh).symm l⟫ =
      (hermitianPairing h (I • euclideanModel hh m) l).im := by
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, I_mul_im, ← inner_euclideanModel_symm,
      ContinuousLinearEquiv.symm_apply_apply]
  rw [ZLattice.mem_dual, mem_alternatingDual]
  constructor
  · intro hm l hl
    obtain ⟨k, hk⟩ := hm ((euclideanModel hh).symm l) (by simpa using hl)
    exact ⟨k, by rw [← key, hk]⟩
  · intro hm y hy
    obtain ⟨k, hk⟩ := hm (euclideanModel hh y) hy
    refine ⟨k, ?_⟩
    rw [← (euclideanModel hh).symm_apply_apply y, key, hk]

omit [DecidableEq ι] in
/-- A sum over the image of `Λ` is a sum over `Λ`. -/
private theorem tsum_modelLattice (hh : ∀ i, 0 < h i) (Λ : Submodule ℤ (ι → ℂ))
    (F : EuclideanSpace ℂ ι → ℂ) :
    ∑' ℓ : modelLattice hh Λ, F ℓ = ∑' l : Λ, F ((euclideanModel hh).symm l) :=
  ((ZLattice.comap_equiv ℝ Λ (euclideanModel hh).toLinearEquiv).toEquiv.tsum_eq
    fun ℓ ↦ F ℓ).symm

/-- A sum over the Euclidean dual of the image of `Λ` is a sum over `Λ*`, through `μ ↦ -i μ`. -/
private theorem tsum_dual_modelLattice (hh : ∀ i, 0 < h i) (Λ : Submodule ℤ (ι → ℂ))
    (F : EuclideanSpace ℂ ι → ℂ) :
    ∑' m : ZLattice.dual (modelLattice hh Λ), F m =
      ∑' m : alternatingDual h Λ, F ((euclideanModel hh).symm (-I • (m : ι → ℂ))) := by
  let e : ZLattice.dual (modelLattice hh Λ) ≃ alternatingDual h Λ :=
    Equiv.subtypeEquiv
      { toFun := fun m ↦ I • euclideanModel hh m
        invFun := fun m ↦ (euclideanModel hh).symm (-I • m)
        left_inv := fun m ↦ by simp [smul_smul]
        right_inv := fun m ↦ by simp [smul_smul] }
      fun _ ↦ mem_dual_modelLattice hh Λ
  exact (e.symm.tsum_eq fun m ↦ F m).symm

/-! ### Poisson summation for the twisted Gaussian -/

/-- The twisted Gaussian `exp(-π t ‖x‖² + 2πi ⟪a, x⟫)` with `a = i w`, at the image of `y`. -/
private theorem cexp_euclideanModel_symm (hh : ∀ i, 0 < h i) (w y : ι → ℂ) (t : ℝ) :
    cexp (-((π * t : ℝ) : ℂ) * ‖(euclideanModel hh).symm y‖ ^ 2 +
        2 * π * I * ⟪(euclideanModel hh).symm (I • w), (euclideanModel hh).symm y⟫) =
      cexp (2 * π * I * (hermitianPairing h y w).im) *
        Real.exp (-π * (hermitianPairing h y y).re * t) := by
  have hphase : ⟪(euclideanModel hh).symm (I • w), (euclideanModel hh).symm y⟫ =
      (hermitianPairing h y w).im := by
    rw [inner_euclideanModel_symm, map_smul, LinearMap.smul_apply, smul_eq_mul, I_mul_re,
      im_hermitianPairing_swap, neg_neg]
  rw [hphase, ← ofReal_pow, norm_euclideanModel_symm_sq, ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- The Fourier transform of the twisted Gaussian, `t^(-d) exp(-π ‖a - ξ‖² / t)` with `a = i w`,
at the point `ξ = -i μ` of the Euclidean dual, times the phase `e(⟪z, ξ⟫)` of Poisson summation. -/
private theorem fourier_term_euclideanModel_symm (hh : ∀ i, 0 < h i) (z w m : ι → ℂ) (t : ℝ) :
    ((π : ℂ) / ((π * t : ℝ) : ℂ)) ^ ((Module.finrank ℝ (EuclideanSpace ℂ ι) : ℂ) / 2) *
        cexp (-(π : ℂ) ^ 2 *
          ‖(euclideanModel hh).symm (I • w) - (euclideanModel hh).symm (-I • m)‖ ^ 2 /
            ((π * t : ℝ) : ℂ)) *
        cexp (2 * π * I * ⟪(euclideanModel hh).symm z, (euclideanModel hh).symm (-I • m)⟫) =
      ((t ^ Fintype.card ι : ℝ) : ℂ)⁻¹ * (cexp (2 * π * I * (hermitianPairing h m z).im) *
        Real.exp (-π * (hermitianPairing h (w + m) (w + m)).re * t⁻¹)) := by
  have hnorm : (‖(euclideanModel hh).symm (I • w) - (euclideanModel hh).symm (-I • m)‖ : ℂ) ^ 2 =
      ((hermitianPairing h (w + m) (w + m)).re : ℂ) := by
    rw [← map_sub, neg_smul, sub_neg_eq_add, ← smul_add, ← ofReal_pow,
      norm_euclideanModel_symm_sq, re_hermitianPairing_self, re_hermitianPairing_self]
    simp
  have hphase : ⟪(euclideanModel hh).symm z, (euclideanModel hh).symm (-I • m)⟫ =
      (hermitianPairing h m z).im := by
    rw [inner_euclideanModel_symm, LinearMap.map_smulₛₗ, smul_eq_mul, map_neg, conj_I, neg_neg,
      I_mul_re, im_hermitianPairing_swap, neg_neg]
  -- `finrank ℝ ℂ^ι = 2d`, so the prefactor `(π / (π t))^(2d / 2)` is `t^(-d)`.
  have hfinrank : Module.finrank ℝ (EuclideanSpace ℂ ι) = 2 * Fintype.card ι := by
    rw [(euclideanModel hh).toLinearEquiv.finrank_eq, Module.finrank_pi_fintype,
      Complex.finrank_real_complex, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [hnorm, hphase, hfinrank, ofReal_mul, div_mul_cancel_left₀ hπ, Nat.cast_mul, Nat.cast_ofNat,
    mul_div_cancel_left₀ _ two_ne_zero, cpow_natCast, inv_pow, ofReal_pow, ofReal_exp,
    mul_assoc, mul_comm (cexp _)]
  congr 2
  push_cast
  field_simp

/-- **Poisson summation for the Eisenstein–Kronecker theta function.** For `t > 0`,
`∑_{λ ∈ Λ} e(⟨z + λ, w⟩) exp(-π t H(z + λ, z + λ)) =
  (vol_H Λ · t^d)⁻¹ ∑_{μ ∈ Λ*} e(⟨μ, z⟩) exp(-π H(w + μ, w + μ) / t)`. -/
private theorem tsum_cexp_mul_rexp_eq (hh : ∀ i, 0 < h i) (Λ : Submodule ℤ (ι → ℂ))
    [DiscreteTopology Λ] [IsZLattice ℝ Λ] (z w : ι → ℂ) {t : ℝ} (ht : 0 < t) :
    ∑' l : Λ, cexp (2 * π * I * (hermitianPairing h (z + l) w).im) *
        Real.exp (-π * (hermitianPairing h (z + l) (z + l)).re * t) =
      ((metricCovolume h Λ * t ^ Fintype.card ι : ℝ) : ℂ)⁻¹ *
        ∑' m : alternatingDual h Λ, cexp (2 * π * I * (hermitianPairing h m z).im) *
          Real.exp (-π * (hermitianPairing h (w + m) (w + m)).re * t⁻¹) := by
  have hb : 0 < ((π * t : ℝ) : ℂ).re := by simpa using mul_pos Real.pi_pos ht
  -- Poisson summation for the Gaussian `exp(-π t ‖x‖²)` twisted by the plane wave `e(⟪x, a⟫)`,
  -- `a = i w`, over the image of `Λ` in the Euclidean model.
  let f : 𝓢(EuclideanSpace ℂ ι, ℂ) :=
    SchwartzMap.smulLeftCLM ℂ (fun x ↦ (𝐞 ⟪x, (euclideanModel hh).symm (I • w)⟫ : ℂ))
      (SchwartzMap.gaussian hb)
  have hf : (f : EuclideanSpace ℂ ι → ℂ) = fun x ↦
      cexp (-((π * t : ℝ) : ℂ) * ‖x‖ ^ 2 + 2 * π * I * ⟪(euclideanModel hh).symm (I • w), x⟫) := by
    funext x
    rw [SchwartzMap.smulLeftCLM_apply_apply (Real.hasTemperateGrowth_fourierChar_inner _),
      SchwartzMap.gaussian_apply, Real.fourierChar_apply, smul_eq_mul, ← Complex.exp_add,
      real_inner_comm]
    congr 1
    push_cast
    ring
  have hP :=
    SchwartzMap.tsum_eq_tsum_dual_fourier f (modelLattice hh Λ) ((euclideanModel hh).symm z)
  rw [covolume_modelLattice, tsum_modelLattice hh Λ fun x ↦ f ((euclideanModel hh).symm z + x),
    tsum_dual_modelLattice hh Λ fun x ↦ 𝓕 (f : EuclideanSpace ℂ ι → ℂ) x *
      cexp (2 * π * I * ⟪(euclideanModel hh).symm z, x⟫)] at hP
  beta_reduce at hP
  simp only [← map_add, hf, fourier_gaussian_innerProductSpace' hb, cexp_euclideanModel_symm,
    fourier_term_euclideanModel_symm] at hP
  rw [hP, tsum_mul_left, ← mul_assoc, ofReal_mul, mul_inv]

/-! ### The theta transformation formula -/

open scoped Classical in
/-- The full theta sum over `Λ`, including the summand at `λ = -z`, is `kroneckerTheta` plus that
summand `e(⟨-z, w⟩) = e(⟨w, z⟩)` when `z ∈ Λ`. -/
private theorem tsum_cexp_mul_rexp_eq_kroneckerTheta (hh : ∀ i, 0 < h i)
    (Λ : Submodule ℤ (ι → ℂ)) [DiscreteTopology Λ] [IsZLattice ℝ Λ] (z w : ι → ℂ) {t : ℝ}
    (ht : 0 < t) :
    ∑' l : Λ, cexp (2 * π * I * (hermitianPairing h l w).im) *
        Real.exp (-π * (hermitianPairing h (z + l) (z + l)).re * t) =
      kroneckerTheta h Λ 0 z w t + if z ∈ Λ then cexp (2 * π * I * (hermitianPairing h w z).im)
        else 0 := by
  set c := cexp (2 * π * I * (hermitianPairing h w z).im) with hc
  -- The omitted summand at `-z`, as a family over `Λ`.
  have hsingle : HasSum (fun l : Λ ↦ if (l : ι → ℂ) = -z then c else 0)
      (if z ∈ Λ then c else 0) := by
    split_ifs with hz
    · convert hasSum_ite_eq (⟨-z, neg_mem hz⟩ : Λ) c using 2 with l
      simp [Subtype.ext_iff]
    · convert hasSum_zero with l
      refine ite_eq_right_iff.2 fun hl ↦ (hz ?_).elim
      rw [← neg_neg z, ← hl]
      exact neg_mem l.property
  refine (((hasSum_kroneckerTheta Λ 0 z w hh ht).add hsingle).congr_fun fun l ↦ ?_).tsum_eq
  by_cases hl : (l : ι → ℂ) = -z
  · simp only [hl, kroneckerThetaTerm_neg_self, ↓reduceIte, zero_add, add_neg_cancel, map_zero,
      zero_re, mul_zero, zero_mul, Real.exp_zero, ofReal_one, mul_one,
      map_neg, LinearMap.neg_apply, neg_im, hc, im_hermitianPairing_swap h z w]
  · simp [hl, kroneckerThetaTerm_of_ne _ z w t hl]

open scoped Classical in
/-- **The theta transformation formula** for the Eisenstein–Kronecker theta function with `ν = 0`.
For a full lattice `Λ ⊆ ℂ^ι`, a positive definite diagonal Hermitian form `H`, `z, w ∈ ℂ^ι` and
`t > 0`,

`Θ(z, w, t; Λ) + δ_{z ∈ Λ} e(⟨w, z⟩) =
  e(⟨w, z⟩) / (vol_H Λ · t^d) · (Θ(w, z, 1/t; Λ*) + δ_{w ∈ Λ*} e(⟨z, w⟩))`,

where `Θ = kroneckerTheta h · 0`, `⟨z, w⟩ = Im H(z, w)`, `e(x) = exp(2πi x)`, `Λ*` is the
alternating dual and `vol_H Λ` the metric covolume. The terms with `δ` are the summands at
`λ = -z` and at `μ = -w` that the theta function omits. -/
theorem kroneckerTheta_zero_functional_equation (hh : ∀ i, 0 < h i) (Λ : Submodule ℤ (ι → ℂ))
    [DiscreteTopology Λ] [IsZLattice ℝ Λ] (z w : ι → ℂ) {t : ℝ} (ht : 0 < t) :
    kroneckerTheta h Λ 0 z w t +
        (if z ∈ Λ then cexp (2 * π * I * (hermitianPairing h w z).im) else 0) =
      cexp (2 * π * I * (hermitianPairing h w z).im) /
          ((metricCovolume h Λ * t ^ Fintype.card ι : ℝ) : ℂ) *
        (kroneckerTheta h (alternatingDual h Λ) 0 w z t⁻¹ +
          if w ∈ alternatingDual h Λ then cexp (2 * π * I * (hermitianPairing h z w).im)
            else 0) := by
  have hh' (i : ι) : h i ≠ 0 := (hh i).ne'
  have := discreteTopology_alternatingDual Λ hh'
  have := isZLattice_alternatingDual Λ hh'
  -- `e(⟨z + λ, w⟩) = e(⟨z, w⟩) e(⟨λ, w⟩)`, and `e(⟨w, z⟩) e(⟨z, w⟩) = 1`.
  have hphase : cexp (2 * π * I * (hermitianPairing h w z).im) *
      cexp (2 * π * I * (hermitianPairing h z w).im) = 1 := by
    rw [← Complex.exp_add, im_hermitianPairing_swap, ofReal_neg]
    simp
  have hshift : ∑' l : Λ, cexp (2 * π * I * (hermitianPairing h (z + l) w).im) *
        Real.exp (-π * (hermitianPairing h (z + l) (z + l)).re * t) =
      cexp (2 * π * I * (hermitianPairing h z w).im) *
        ∑' l : Λ, cexp (2 * π * I * (hermitianPairing h l w).im) *
          Real.exp (-π * (hermitianPairing h (z + l) (z + l)).re * t) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun l ↦ ?_
    rw [map_add, LinearMap.add_apply, add_im, ofReal_add, mul_add, Complex.exp_add, mul_assoc]
  rw [← tsum_cexp_mul_rexp_eq_kroneckerTheta hh Λ z w ht,
    ← tsum_cexp_mul_rexp_eq_kroneckerTheta hh (alternatingDual h Λ) w z (inv_pos.2 ht),
    ← one_mul (∑' l : Λ, _), ← hphase, mul_assoc, ← hshift, tsum_cexp_mul_rexp_eq hh Λ z w ht,
    div_eq_mul_inv]
  ring

end TauCeti.EisensteinKronecker
