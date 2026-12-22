/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.Analysis.Fourier.Poisson.FineLattice
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Order
import TauCeti.Algebra.Module.ZLattice.Determinant
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.Distribution.TemperateGrowth

/-!
# Lattice sums of polynomial Gaussians

Let `M` be a positive definite real matrix indexed by a finite type `ι` with `N` elements, and let
`P` be a complex polynomial in the coordinates of `ℝ^ι`. The sum of `P(v) exp (-vᵀMv/2)` over the
translated lattice `b + h ℤ^ι`, multiplied by the covolume `h ^ N`, equals the Gaussian integral
`∫ P(v) exp (-vᵀMv/2) dv` up to an error `O(h ^ K)` for every `K`, uniformly in the translate `b`.
The same holds if the sum is restricted to a window that contains the cube `|v i| ≤ ρ h ^ (-a)` for
fixed `ρ, a > 0`.

This replaces the local lattice sums in Laplace's method for `q`-series by Gaussian integrals. If
`q = ζ exp (-ε / m)` with `ζ` of order `m`, the summation variables in one congruence class modulo
`m` lie on a translate of `m √ε ℤ^ι` after rescaling about the saddle point, and the weight is
`exp (-vᵀHv / (2m))`. The covolume of this lattice is `(m √ε) ^ N`, not `√ε ^ N`. The results are
therefore also stated in the variable `ε`.

## Main results

* `Matrix.PosDef.exists_schwartzMap_eq_eval_mul_cexp`: polynomial Gaussians are Schwartz functions.
* `Matrix.PosDef.exists_norm_tsum_indicator_eval_mul_cexp_sub_integral_le`: the bound `C h ^ K` for
  the sum over a window, for `0 < h ≤ 1`.
* `Matrix.PosDef.isBigO_tsum_indicator_eval_mul_cexp_sub_integral`: the error `O(ε ^ K)` as
  `ε → 0⁺` for the mesh `m √ε` and the weight `exp (-vᵀHv / (2m))`, with a window that contains the
  cube `|v i| ≤ ε ^ (-a)`.
* `Matrix.PosDef.isBigO_tsum_eval_mul_cexp_sub_integral`: the same for the full sum.

The value of the integral for `P = 1` is `Matrix.PosDef.integral_cexp_neg_half_quadratic`.

## References

* S. Garoufalidis, D. Zagier, *Asymptotics of Nahm sums at roots of unity*, Ramanujan J. 55 (2021),
  §4.3, Claim 4. The covolume factor `m ^ N` is corrected here.
* M. Vlasenko, S. Zwegers, *Nahm's conjecture: asymptotic computations and counterexamples*,
  Commun. Number Theory Phys. 5 (2011), Theorem 2.3.
-/

public section

open Asymptotics Complex Filter MeasureTheory Metric MvPolynomial Set
open scoped Matrix SchwartzMap Topology

namespace Matrix.PosDef

variable {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ}

/-- For a positive definite real matrix `M` and a complex polynomial `P`, the function
`v ↦ P(v) exp (-vᵀMv/2)` is a Schwartz function. -/
theorem exists_schwartzMap_eq_eval_mul_cexp (hM : M.PosDef) (P : MvPolynomial ι ℂ) :
    ∃ f : 𝓢(EuclideanSpace ℝ ι, ℂ), ∀ x : EuclideanSpace ℝ ι,
      f x = eval (fun i ↦ (x i : ℂ)) P * cexp (-((x.ofLp ⬝ᵥ (M *ᵥ x.ofLp) : ℝ) : ℂ) / 2) := by
  classical
  -- Write `M = Bᵀ B` with `B` invertible, so that `vᵀMv = ‖B v‖²`.
  obtain ⟨B, hB, rfl⟩ : ∃ B : Matrix ι ι ℝ, IsUnit B ∧ M = star B * B := by
    open scoped Matrix.Norms.L2Operator MatrixOrder in
    exact CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.1 hM.isStrictlyPositive
  obtain ⟨A, hA⟩ : ∃ A : EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι,
      ∀ x, A x = toEuclideanCLM (𝕜 := ℝ) B x :=
    ⟨ContinuousLinearEquiv.unitsEquiv ℝ _
      (Units.map (toEuclideanCLM (n := ι) (𝕜 := ℝ)).toMonoidHom hB.unit), fun _ ↦ rfl⟩
  have hP : (fun x : EuclideanSpace ℝ ι ↦ eval (fun i ↦ (x i : ℂ)) P).HasTemperateGrowth := by
    simpa using Function.HasTemperateGrowth.mvPolynomial_eval_basis_repr (𝕜 := ℂ)
      (EuclideanSpace.basisFun ι ℝ).toBasis P
  refine ⟨SchwartzMap.smulLeftCLM ℂ (fun x : EuclideanSpace ℝ ι ↦ eval (fun i ↦ (x i : ℂ)) P)
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A
      (SchwartzMap.gaussian (b := 1 / 2) (by norm_num))), fun x ↦ ?_⟩
  have hnorm : ‖A x‖ ^ 2 = x.ofLp ⬝ᵥ ((star B * B) *ᵥ x.ofLp) := by
    rw [hA, ← real_inner_self_eq_norm_sq, inner_toEuclideanCLM, ofLp_toEuclideanCLM,
      ← mulVec_mulVec, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial,
      dotProduct_mulVec x.ofLp, vecMul_transpose]
  rw [SchwartzMap.smulLeftCLM_apply_apply hP, smul_eq_mul,
    SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
    SchwartzMap.gaussian_apply, ← hnorm]
  congr 2
  push_cast
  ring

/-- **Lattice sums of a polynomial Gaussian over a window.** Fix `ρ, a > 0` and `K`. If `W` contains
the cube `|v i| ≤ ρ h ^ (-a)`, then `h ^ N` times the sum of `P(v) exp (-vᵀMv/2)` over the points
`v = b + h n` in `W`, `n ∈ ℤ^ι`, differs from the integral over `ℝ^ι` by at most `C h ^ K` for
`0 < h ≤ 1`. The constant `C` does not depend on `b` or `W`. -/
theorem exists_norm_tsum_indicator_eval_mul_cexp_sub_integral_le (hM : M.PosDef)
    (P : MvPolynomial ι ℂ) {ρ a : ℝ} (hρ : 0 < ρ) (ha : 0 < a) (K : ℕ) :
    ∃ C, ∀ h ∈ Ioc (0 : ℝ) 1, ∀ b : ι → ℝ, ∀ W : Set (ι → ℝ), closedBall 0 (ρ * h ^ (-a)) ⊆ W →
      ‖((h ^ Fintype.card ι : ℝ) : ℂ) * ∑' n : ι → ℤ, W.indicator
          (fun v ↦ eval (fun i ↦ (v i : ℂ)) P * cexp (-((v ⬝ᵥ (M *ᵥ v) : ℝ) : ℂ) / 2))
          (fun i ↦ b i + h * n i) -
        ∫ v : ι → ℝ, eval (fun i ↦ (v i : ℂ)) P * cexp (-((v ⬝ᵥ (M *ᵥ v) : ℝ) : ℂ) / 2)‖ ≤
        C * h ^ K := by
  classical
  obtain ⟨f, hf⟩ := hM.exists_schwartzMap_eq_eval_mul_cexp P
  obtain ⟨o, ho⟩ : ∃ o : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι), ∀ x i, o.repr x i = x i :=
    ⟨EuclideanSpace.basisFun ι ℝ, fun x i ↦ EuclideanSpace.basisFun_repr ι ℝ x i⟩
  obtain ⟨C, hC⟩ := f.exists_norm_tsum_indicator_smul_sub_integral_le
    (Submodule.span ℤ (range o.toBasis)) hρ ha K
  refine ⟨C, fun h hh b W hW ↦ ?_⟩
  have hcov : ZLattice.covolume (Submodule.span ℤ (range o.toBasis)) = 1 := by
    have hu := ZLattice.isUnimodular_span_orthonormalBasis o
    rw [← o.coe_toBasis] at hu
    exact hu.covolume_eq_one
  have hball : closedBall (0 : EuclideanSpace ℝ ι) (ρ * h ^ (-a)) ⊆ WithLp.ofLp ⁻¹' W := by
    refine fun x hx ↦ hW ?_
    rw [mem_closedBall_zero_iff] at hx ⊢
    exact (pi_norm_le_iff_of_nonneg (norm_nonneg x)).2 (PiLp.norm_apply_le x) |>.trans hx
  have key := hC h hh (WithLp.toLp 2 b) (WithLp.ofLp ⁻¹' W) hball
  have hpt (n : ι → ℤ) :
      (WithLp.toLp 2 b + h • (o.latticeEquiv n : EuclideanSpace ℝ ι)).ofLp =
        fun i ↦ b i + h * n i := by
    ext i
    rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ← ho (o.latticeEquiv n), o.repr_latticeEquiv]
  have hint : ∫ x, f x =
      ∫ v : ι → ℝ, eval (fun i ↦ (v i : ℂ)) P * cexp (-((v ⬝ᵥ (M *ᵥ v) : ℝ) : ℂ) / 2) := by
    simp_rw [hf]
    exact (PiLp.volume_preserving_ofLp ι).integral_comp
      (MeasurableEquiv.toLp 2 (ι → ℝ)).symm.measurableEmbedding
      fun v : ι → ℝ ↦ eval (fun i ↦ (v i : ℂ)) P * cexp (-((v ⬝ᵥ (M *ᵥ v) : ℝ) : ℂ) / 2)
  rw [hcov, mul_one, finrank_euclideanSpace, ← o.latticeEquiv.toEquiv.tsum_eq, hint] at key
  simpa only [indicator_apply, mem_preimage, LinearEquiv.coe_toEquiv, hf, hpt] using key

/-- **Lattice sums of a polynomial Gaussian over a growing window.** Let `m, a > 0`, and let `W ε`
contain the cube `|v i| ≤ ε ^ (-a)` for small `ε > 0`. Then `(m √ε) ^ N` times the sum of
`P(v) exp (-vᵀHv / (2m))` over the points `v = b + m √ε n` in `W ε`, `n ∈ ℤ^ι`, equals the integral
over `ℝ^ι` up to `O(ε ^ K)` as `ε → 0⁺`, for every `K`. The factor `⊤` of the filter says that the
estimate is uniform in `b`. -/
theorem isBigO_tsum_indicator_eval_mul_cexp_sub_integral {H : Matrix ι ι ℝ} (hH : H.PosDef)
    (P : MvPolynomial ι ℂ) {m a : ℝ} (hm : 0 < m) (ha : 0 < a) {W : ℝ → Set (ι → ℝ)}
    (hW : ∀ᶠ ε in 𝓝[>] 0, closedBall 0 (ε ^ (-a)) ⊆ W ε) (K : ℕ) :
    (fun p : ℝ × (ι → ℝ) ↦
      (((m * √p.1) ^ Fintype.card ι : ℝ) : ℂ) * ∑' n : ι → ℤ, (W p.1).indicator
          (fun v ↦ eval (fun i ↦ (v i : ℂ)) P * cexp (-((v ⬝ᵥ (H *ᵥ v) : ℝ) : ℂ) / (2 * m)))
          (fun i ↦ p.2 i + m * √p.1 * n i) -
        ∫ v : ι → ℝ, eval (fun i ↦ (v i : ℂ)) P * cexp (-((v ⬝ᵥ (H *ᵥ v) : ℝ) : ℂ) / (2 * m)))
      =O[𝓝[>] 0 ×ˢ ⊤] fun p ↦ p.1 ^ K := by
  have hM : (m⁻¹ • H).PosDef := hH.smul (inv_pos.2 hm)
  obtain ⟨C, hC⟩ := hM.exists_norm_tsum_indicator_eval_mul_cexp_sub_integral_le
    P (Real.rpow_pos_of_pos hm (2 * a)) (mul_pos two_pos ha) (2 * K)
  have hexp (v : ι → ℝ) : -((v ⬝ᵥ ((m⁻¹ • H) *ᵥ v) : ℝ) : ℂ) / 2 =
      -((v ⬝ᵥ (H *ᵥ v) : ℝ) : ℂ) / (2 * m) := by
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
    push_cast
    field_simp
  simp only [hexp] at hC
  have hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), m * √ε ≤ 1 := by
    have : Tendsto (fun ε ↦ m * √ε) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((Real.continuous_sqrt.tendsto 0).const_mul m).mono_left nhdsWithin_le_nhds
    exact this.eventually_le_const one_pos
  refine .of_bound (C * m ^ (2 * K)) (mem_prod_top.2 ?_)
  filter_upwards [self_mem_nhdsWithin, hsmall, hW] with ε hε hε₁ hWε b
  replace hε : 0 < ε := hε
  -- In terms of `h = m √ε`, the radius `ε ^ (-a)` is `m ^ (2a) h ^ (-2a)`.
  have hradius : m ^ (2 * a) * (m * √ε) ^ (-(2 * a)) = ε ^ (-a) := by
    rw [Real.mul_rpow hm.le (Real.sqrt_nonneg ε), ← mul_assoc, ← Real.rpow_add hm,
      add_neg_cancel, Real.rpow_zero, one_mul, Real.sqrt_eq_rpow, ← Real.rpow_mul hε.le]
    congr 1
    ring
  have hpow : C * (m * √ε) ^ (2 * K) = C * m ^ (2 * K) * ‖ε ^ K‖ := by
    rw [Real.norm_of_nonneg (by positivity), mul_pow, pow_mul √ε, Real.sq_sqrt hε.le, mul_assoc]
  rw [← hpow]
  exact hC (m * √ε) ⟨by positivity, hε₁⟩ b (W ε) (hradius ▸ hWε)

/-- **Lattice sums of a polynomial Gaussian.** For `m > 0`, `(m √ε) ^ N` times the sum of
`P(v) exp (-vᵀHv / (2m))` over the points `v = b + m √ε n`, `n ∈ ℤ^ι`, equals the integral over
`ℝ^ι` up to `O(ε ^ K)` as `ε → 0⁺`, for every `K` and uniformly in `b`. -/
theorem isBigO_tsum_eval_mul_cexp_sub_integral {H : Matrix ι ι ℝ} (hH : H.PosDef)
    (P : MvPolynomial ι ℂ) {m : ℝ} (hm : 0 < m) (K : ℕ) :
    (fun p : ℝ × (ι → ℝ) ↦
      (((m * √p.1) ^ Fintype.card ι : ℝ) : ℂ) * ∑' n : ι → ℤ,
          eval (fun i ↦ ((p.2 i + m * √p.1 * n i : ℝ) : ℂ)) P *
            cexp (-(((fun i ↦ p.2 i + m * √p.1 * n i) ⬝ᵥ
              (H *ᵥ fun i ↦ p.2 i + m * √p.1 * n i) : ℝ) : ℂ) / (2 * m)) -
        ∫ v : ι → ℝ, eval (fun i ↦ (v i : ℂ)) P * cexp (-((v ⬝ᵥ (H *ᵥ v) : ℝ) : ℂ) / (2 * m)))
      =O[𝓝[>] 0 ×ˢ ⊤] fun p ↦ p.1 ^ K := by
  simpa only [indicator_univ] using
    hH.isBigO_tsum_indicator_eval_mul_cexp_sub_integral P hm one_pos (W := fun _ ↦ univ)
      (.of_forall fun _ ↦ subset_univ _) K

end Matrix.PosDef
