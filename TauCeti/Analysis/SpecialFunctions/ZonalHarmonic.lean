/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.Analysis.SpecialFunctions.ZonalPolynomial
public import TauCeti.RingTheory.MvPolynomial.Harmonic
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.InnerProductSpace.Laplacian.Zonal
import TauCeti.Analysis.MvPolynomial.Laplacian

/-!
# The zonal harmonics of `ℝⁿ`

For a vector `η` of `ℝⁿ` the zonal harmonic `Z_{l,η}(x) = |x|ˡ ω_{n,l}(⟪η, x⟫ / |x|)` is the
homogenization of the zonal polynomial `ω_{n,l}` (`TauCeti.zonalPolynomial`) in the linear form
`⟪η, x⟫` and the squared norm `|x|²`: the polynomial `∑_j c_j ⟪η, x⟫ʲ |x|^{l-j}` over
`j ≡ l (mod 2)`, where `c_j` are the coefficients of `ω_{n,l}`. For `n ≥ 2` and a unit vector `η`
it is a harmonic homogeneous polynomial of degree `l`, its restriction to the unit sphere is
`x ↦ ω_{n,l}(⟪η, x⟫)`, and it is invariant under the stabilizer of `η` in `SO(n)`
(Vilenkin–Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 2, §9.2.3 (3), p. 30
and §10.2.1, p. 173; Wawrzyńczyk, *Group Representations and Special Functions*,
(9.2.10)–(9.2.11), p. 330; Dieudonné, *Special Functions and Linear Representations of Lie
Groups*, §7, p. 23).

## Main definitions and results

* `TauCeti.linearForm η`: the linear form `x ↦ ⟪η, x⟫` as a polynomial.
* `TauCeti.zonalHarmonic n l η`: the zonal harmonic `Z_{l,η}`.
* `TauCeti.isHomogeneous_zonalHarmonic`: `Z_{l,η}` is homogeneous of degree `l`.
* `TauCeti.eval_zonalHarmonic_of_ne_zero`: `Z_{l,η}(x) = |x|ˡ ω_{n,l}(⟪η, x⟫ / |x|)` for
  `x ≠ 0` and `n ≥ 2`.
* `TauCeti.zonalHarmonic_mem_harmonicSubmodule`: for `n ≥ 2` and a unit vector `η`, `Z_{l,η}`
  is a harmonic homogeneous polynomial of degree `l`.
* `TauCeti.eval_zonalHarmonic`: for `n ≥ 2` and `|x| = 1`, `Z_{l,η}(x) = ω_{n,l}(⟪η, x⟫)`.
* `TauCeti.eval_smul_zonalHarmonic`: `Z_{l,η}(k x) = Z_{l,η}(x)` for every `k ∈ SO(n)` fixing
  `η`.

## Implementation notes

Harmonicity is proved analytically. Away from the origin `Z_{l,η}` is `|x|ˡ ω_{n,l}(t)` with
`t = ⟪η, x⟫ / |x|`, and the Laplacian of such a product
(`TauCeti.laplacian_norm_rpow_mul_comp_inner_div_norm`) is `|x|^{l-2}` times the differential
operator of `TauCeti.zonalPolynomial_ode` applied to `ω_{n,l}` at `t`, which vanishes. The
Laplacian of the polynomial is continuous, so it vanishes at the origin too, and the evaluation
of the formal Laplacian is the analytic one (`MvPolynomial.laplacian_eval_euclidean`).

The definitions and results are adapted from lean-SFVK
(<https://github.com/bjbraams/lean-SFVK>), files `SFVK/Spheres/Basic/Zonal.lean` and
`SFVK/Spheres/Zonal.lean`, with the rotation action of `SO(n)` replaced by Mathlib's action of
`Matrix.specialOrthogonalGroup` on `EuclideanSpace`.
-/

public section

open Polynomial

open scoped InnerProductSpace Topology

namespace TauCeti

/-- The linear form `x ↦ ⟪η, x⟫` as a polynomial on `ℝⁿ`. -/
noncomputable def linearForm {n : ℕ} (η : EuclideanSpace ℝ (Fin n)) : MvPolynomial (Fin n) ℝ :=
  ∑ i, MvPolynomial.C (η i) * MvPolynomial.X i

/-- The linear form is `∑ᵢ ηᵢ Xᵢ`. -/
theorem linearForm_def {n : ℕ} (η : EuclideanSpace ℝ (Fin n)) :
    linearForm η = ∑ i, MvPolynomial.C (η i) * MvPolynomial.X i := by
  rw [linearForm]

/-- Evaluation of the linear form at `x` is the inner product `⟪η, x⟫`. -/
@[simp]
theorem eval_linearForm {n : ℕ} (η x : EuclideanSpace ℝ (Fin n)) :
    MvPolynomial.eval (fun i ↦ x i) (linearForm η) = ⟪η, x⟫_ℝ := by
  simp [linearForm_def, PiLp.inner_apply, mul_comm]

/-- The linear form is homogeneous of degree `1`. -/
theorem isHomogeneous_linearForm {n : ℕ} (η : EuclideanSpace ℝ (Fin n)) :
    (linearForm η).IsHomogeneous 1 :=
  MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ ↦
    (MvPolynomial.isHomogeneous_C _ _).mul (MvPolynomial.isHomogeneous_X ℝ j)

/-- The **zonal harmonic** `Z_{l,η}(x) = |x|ˡ ω_{n,l}(⟪η, x⟫ / |x|)`: the homogenization of
`ω_{n,l}` in `⟪η, x⟫` and `|x|²`. Only the coefficients of the parity of `l` enter, and for
`n ≥ 2` these are all of them (`TauCeti.coeff_zonalPolynomial_eq_zero_of_not_even`). -/
noncomputable def zonalHarmonic (n l : ℕ) (η : EuclideanSpace ℝ (Fin n)) :
    MvPolynomial (Fin n) ℝ :=
  ∑ j ∈ Finset.range (l + 1),
    if Even (l - j) then
      MvPolynomial.C ((zonalPolynomial n l).coeff j) * linearForm η ^ j *
        MvPolynomial.normSq (Fin n) ℝ ^ ((l - j) / 2)
    else 0

/-- The zonal harmonic is `∑_j c_j ⟪η, x⟫ʲ |x|^{l-j}` over `j ≤ l` with `l - j` even. -/
theorem zonalHarmonic_def (n l : ℕ) (η : EuclideanSpace ℝ (Fin n)) :
    zonalHarmonic n l η = ∑ j ∈ Finset.range (l + 1),
      if Even (l - j) then
        MvPolynomial.C ((zonalPolynomial n l).coeff j) * linearForm η ^ j *
          MvPolynomial.normSq (Fin n) ℝ ^ ((l - j) / 2)
      else 0 := by
  rw [zonalHarmonic]

/-- The zonal harmonic is homogeneous of degree `l`. -/
theorem isHomogeneous_zonalHarmonic (n l : ℕ) (η : EuclideanSpace ℝ (Fin n)) :
    (zonalHarmonic n l η).IsHomogeneous l := by
  rw [zonalHarmonic_def]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun j hj ↦ ?_
  have hjl : j ≤ l := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  split_ifs with hpar
  · have hdegree : 0 + 1 * j + 2 * ((l - j) / 2) = l := by
      obtain ⟨t, ht⟩ := hpar
      omega
    simpa only [hdegree] using
      ((MvPolynomial.isHomogeneous_C (Fin n) ((zonalPolynomial n l).coeff j)).mul
        ((isHomogeneous_linearForm η).pow j)).mul
          ((MvPolynomial.isHomogeneous_normSq (Fin n) ℝ).pow ((l - j) / 2))
  · exact MvPolynomial.isHomogeneous_zero _ _ _

/-- Away from the origin, `Z_{l,η}(x) = |x|ˡ ω_{n,l}(⟪η, x⟫ / |x|)`, for `n ≥ 2`. -/
theorem eval_zonalHarmonic_of_ne_zero {n : ℕ} (hn : 2 ≤ n) (l : ℕ)
    (η : EuclideanSpace ℝ (Fin n)) {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    MvPolynomial.eval (fun i ↦ x i) (zonalHarmonic n l η) =
      ‖x‖ ^ l * (zonalPolynomial n l).eval (⟪η, x⟫_ℝ / ‖x‖) := by
  have hp := (zonalPolynomial n l).as_sum_range_C_mul_X_pow
  rw [natDegree_zonalPolynomial hn] at hp
  conv_rhs => rw [hp]
  simp only [zonalHarmonic_def, map_sum, apply_ite (MvPolynomial.eval _), map_zero, map_mul,
    map_pow, MvPolynomial.eval_C, eval_linearForm, MvPolynomial.eval_normSq,
    ← EuclideanSpace.real_norm_sq_eq, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjl : j ≤ l := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  by_cases hpar : Even (l - j)
  · rw [ite_eq_left hpar, div_pow, ← pow_mul]
    have he : l = 2 * ((l - j) / 2) + j := by
      obtain ⟨t, ht⟩ := hpar
      omega
    conv_rhs => lhs; rw [he, pow_add]
    field_simp [pow_ne_zero j (norm_ne_zero_iff.mpr hx)]
  · rw [ite_eq_right hpar, coeff_zonalPolynomial_eq_zero_of_not_even hn hpar, zero_mul, mul_zero]

/-- Away from the origin the Laplacian of `x ↦ Z_{l,η}(x)` vanishes, for `n ≥ 2` and a unit
vector `η`: there `Z_{l,η}` is `|x|ˡ ω_{n,l}(⟪η, x⟫ / |x|)`, whose Laplacian is the left side of
the differential equation of `ω_{n,l}`. -/
private theorem laplacian_eval_zonalHarmonic_of_ne_zero {n : ℕ} (hn : 2 ≤ n) (l : ℕ)
    {η : EuclideanSpace ℝ (Fin n)} (hη : ‖η‖ = 1) {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    Laplacian.laplacian (fun y : EuclideanSpace ℝ (Fin n) ↦
      MvPolynomial.eval (fun i ↦ y i) (zonalHarmonic n l η)) x = 0 := by
  set P := zonalPolynomial n l
  set t := ⟪η, x⟫_ℝ / ‖x‖
  have ho : (fun y : EuclideanSpace ℝ (Fin n) ↦
        MvPolynomial.eval (fun i ↦ y i) (zonalHarmonic n l η)) =ᶠ[𝓝 x]
      fun y ↦ ‖y‖ ^ (l : ℝ) * P.eval (⟪η, y⟫_ℝ / ‖y‖) :=
    (isOpen_compl_singleton.eventually_mem hx).mono fun y hy ↦ by
      dsimp only
      rw [Real.rpow_natCast, eval_zonalHarmonic_of_ne_zero hn l η hy]
  rw [(InnerProductSpace.laplacian_congr_nhds ho).self_of_nhds]
  have hd : ContDiffAt ℝ 2 (fun y : ℝ ↦ P.eval y) t := by
    simpa only [Polynomial.coe_aeval_eq_eval] using (P.contDiff_aeval (𝕜 := ℝ) 2).contDiffAt
  rw [laplacian_norm_rpow_mul_comp_inner_div_norm hη hx (l : ℝ) hd]
  have hderiv : deriv (fun s : ℝ ↦ P.eval s) = fun s ↦ P.derivative.eval s :=
    funext fun s ↦ P.deriv
  have he := congrArg (eval t) (zonalPolynomial_ode (by omega : n ≠ 1) l)
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_one, eval_X, eval_C, eval_zero] at he
  rw [hderiv, finrank_euclideanSpace_fin]
  simp only [Polynomial.deriv]
  rw [mul_eq_zero_of_right]
  linear_combination he

/-- **The zonal harmonic is harmonic of degree `l`**, for `n ≥ 2` and a unit vector `η`
(Vilenkin–Klimyk, Vol. 2, §10.2.1, p. 173; Wawrzyńczyk (9.2.10)–(9.2.11), p. 330). -/
theorem zonalHarmonic_mem_harmonicSubmodule {n : ℕ} (hn : 2 ≤ n) (l : ℕ)
    {η : EuclideanSpace ℝ (Fin n)} (hη : ‖η‖ = 1) :
    zonalHarmonic n l η ∈ MvPolynomial.harmonicSubmodule (Fin n) ℝ l := by
  refine MvPolynomial.mem_harmonicSubmodule_iff.2 ⟨isHomogeneous_zonalHarmonic n l η, ?_⟩
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  -- the Laplacian of the polynomial function is continuous and vanishes off the origin
  have hlap := congrFun (MvPolynomial.laplacian_eval_euclidean (zonalHarmonic n l η))
  have hzero : (fun x : EuclideanSpace ℝ (Fin n) ↦
      MvPolynomial.eval x (MvPolynomial.laplacian (zonalHarmonic n l η))) = fun _ ↦ 0 :=
    Continuous.ext_on (dense_compl_singleton 0)
      (AnalyticOnNhd.eval_continuousLinearMap
        (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap _).continuous continuous_const
      fun x hx ↦ (hlap x).symm.trans (laplacian_eval_zonalHarmonic_of_ne_zero hn l hη hx)
  exact MvPolynomial.funext fun y ↦ by simpa using congrFun hzero (WithLp.toLp 2 y)

/-- **Values on the sphere.** For `n ≥ 2` and `|x| = 1`, `Z_{l,η}(x) = ω_{n,l}(⟪η, x⟫)`. -/
theorem eval_zonalHarmonic {n : ℕ} (hn : 2 ≤ n) (l : ℕ) (η : EuclideanSpace ℝ (Fin n))
    {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ = 1) :
    MvPolynomial.eval (fun i ↦ x i) (zonalHarmonic n l η) =
      (zonalPolynomial n l).eval ⟪η, x⟫_ℝ := by
  rw [eval_zonalHarmonic_of_ne_zero hn l η (norm_ne_zero_iff.mp (by rw [hx]; norm_num)), hx]
  simp

/-- **Invariance.** The zonal harmonic is invariant under every rotation `k ∈ SO(n)` fixing
`η`: `Z_{l,η}(k x) = Z_{l,η}(x)`. -/
theorem eval_smul_zonalHarmonic {n : ℕ} (l : ℕ) (η : EuclideanSpace ℝ (Fin n))
    {k : Matrix.specialOrthogonalGroup (Fin n) ℝ}
    (hk : k ∈ MulAction.stabilizer (Matrix.specialOrthogonalGroup (Fin n) ℝ) η)
    (x : EuclideanSpace ℝ (Fin n)) :
    MvPolynomial.eval (fun i ↦ (k • x) i) (zonalHarmonic n l η) =
      MvPolynomial.eval (fun i ↦ x i) (zonalHarmonic n l η) := by
  -- an orthogonal matrix preserves the inner product
  have hinner (u v : EuclideanSpace ℝ (Fin n)) : ⟪k • u, k • v⟫_ℝ = ⟪u, v⟫_ℝ := by
    have hkk : star (k : Matrix (Fin n) (Fin n) ℝ) * k = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_specialOrthogonalGroup_iff.mp k.property).1
    -- the action of `k` is `Matrix.toEuclideanLin k`, whose adjoint is that of `kᴴ`
    change ⟪(k : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin u,
      (k : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin v⟫_ℝ = _
    calc _ = ⟪u, (star (k : Matrix (Fin n) (Fin n) ℝ) * k).toEuclideanLin v⟫_ℝ := by
          rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
          simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply,
            Matrix.star_eq_conjTranspose]
      _ = _ := by simp [hkk]
  have hη : ⟪η, k • x⟫_ℝ = ⟪η, x⟫_ℝ := by
    rw [← hinner η x, MulAction.mem_stabilizer_iff.mp hk]
  have hnorm : ∑ i, (k • x) i ^ 2 = ∑ i, x i ^ 2 := by
    rw [← EuclideanSpace.real_norm_sq_eq, ← EuclideanSpace.real_norm_sq_eq,
      ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hinner]
  simp only [zonalHarmonic_def, map_sum, apply_ite (MvPolynomial.eval _), map_zero, map_mul,
    map_pow, MvPolynomial.eval_C, eval_linearForm, MvPolynomial.eval_normSq, hη, hnorm]

end TauCeti
