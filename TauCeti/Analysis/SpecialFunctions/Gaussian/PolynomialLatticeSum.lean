/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.Analysis.Fourier.Poisson.FineLattice
import Mathlib.Algebra.Order.Star.Real
import TauCeti.Algebra.Module.ZLattice.Determinant
import TauCeti.Analysis.Distribution.SchwartzSpace.PolynomialGaussian
import TauCeti.Analysis.Normed.Lp.PiLp.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics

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

* `Matrix.PosDef.exists_norm_tsum_indicator_eval_mul_cexp_sub_integral_le`: the bound `C h ^ K` for
  the sum over a window, for `0 < h ≤ 1`.
* `Matrix.PosDef.exists_tsum_indicator_compl_norm_eval_mul_cexp_le`: the bound `C h ^ K` for the
  absolute sum outside a window, for `0 < h`.
* `Matrix.PosDef.exists_mul_tsum_norm_eval_mul_cexp_le`: the absolute sum over the whole translated
  lattice, multiplied by the covolume `h ^ N`, is bounded for `0 < h ≤ 1`.
* `Matrix.PosDef.isBigO_tsum_indicator_eval_mul_cexp_sub_integral`: the error `O(ε ^ K)` as
  `ε → 0⁺` for the mesh `m √ε` and the weight `exp (-vᵀHv / (2m))`, with a window that contains the
  cube `|v i| ≤ ε ^ (-a)`.
* `Matrix.PosDef.isBigO_tsum_eval_mul_cexp_sub_integral`: the same for the full sum.
* `Matrix.PosDef.isBigO_tsum_nat_indicator_eval_mul_cexp_sub_integral`: the same for the sum over
  `n ∈ ℕ^ι` at the points `√ε (b i + m n i - s i / ε)`, for fixed `b` and `s` with `s i > 0`.

Polynomial Gaussians are Schwartz functions by
`Matrix.PosDef.exists_schwartzMap_eq_eval_mul_cexp`, in
`TauCeti.Analysis.Distribution.SchwartzSpace.PolynomialGaussian`. The value of the integral for
`P = 1` is `Matrix.PosDef.integral_cexp_neg_half_quadratic`.

## References

* S. Garoufalidis, D. Zagier, *Asymptotics of Nahm sums at roots of unity*, Ramanujan J. 55 (2021),
  §4.3, Claim 4. The covolume factor `m ^ N` is corrected here.
* M. Vlasenko, S. Zwegers, *Nahm's conjecture: asymptotic computations and counterexamples*,
  Commun. Number Theory Phys. 5 (2011), Theorem 2.3.
-/

public section

open Asymptotics Complex Filter MeasureTheory Metric MvPolynomial Set
open scoped Matrix Topology

namespace Matrix.PosDef

variable {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ}

/-- The standard orthonormal basis of `ℝ^ι`, with the coordinates as its only property. -/
private theorem exists_orthonormalBasis_repr_eq (ι : Type*) [Fintype ι] :
    ∃ o : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι), ∀ x i, o.repr x i = x i := by
  classical
  exact ⟨EuclideanSpace.basisFun ι ℝ, fun x i ↦ EuclideanSpace.basisFun_repr ι ℝ x i⟩

/-- The points of a translate of `h ℤ^ι` in coordinates. -/
private theorem toLp_add_smul_latticeEquiv {o : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι)}
    (ho : ∀ x i, o.repr x i = x i) (b : ι → ℝ) (h : ℝ) (n : ι → ℤ) :
    (WithLp.toLp 2 b + h • (o.latticeEquiv n : EuclideanSpace ℝ ι)).ofLp =
      fun i ↦ b i + h * n i := by
  ext i
  rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ← ho (o.latticeEquiv n), o.repr_latticeEquiv]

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
  obtain ⟨o, ho⟩ := exists_orthonormalBasis_repr_eq ι
  obtain ⟨C, hC⟩ := f.exists_norm_tsum_indicator_smul_sub_integral_le
    (Submodule.span ℤ (range o.toBasis)) hρ ha K
  refine ⟨C, fun h hh b W hW ↦ ?_⟩
  have hcov : ZLattice.covolume (Submodule.span ℤ (range o.toBasis)) = 1 := by
    have hu := ZLattice.isUnimodular_span_orthonormalBasis o
    rw [← o.coe_toBasis] at hu
    exact hu.covolume_eq_one
  have key := hC h hh (WithLp.toLp 2 b) (WithLp.ofLp ⁻¹' W)
    ((PiLp.closedBall_subset_preimage_ofLp_closedBall 0 _).trans (by simpa using preimage_mono hW))
  have hint : ∫ x, f x =
      ∫ v : ι → ℝ, eval (fun i ↦ (v i : ℂ)) P * cexp (-((v ⬝ᵥ (M *ᵥ v) : ℝ) : ℂ) / 2) := by
    simp_rw [hf]
    exact (PiLp.volume_preserving_ofLp ι).integral_comp
      (MeasurableEquiv.toLp 2 (ι → ℝ)).symm.measurableEmbedding
      fun v : ι → ℝ ↦ eval (fun i ↦ (v i : ℂ)) P * cexp (-((v ⬝ᵥ (M *ᵥ v) : ℝ) : ℂ) / 2)
  rw [hcov, mul_one, finrank_euclideanSpace, ← o.latticeEquiv.toEquiv.tsum_eq, hint] at key
  simpa only [indicator_apply, mem_preimage, LinearEquiv.coe_toEquiv, hf,
    toLp_add_smul_latticeEquiv ho] using key

/-- **Lattice points outside a growing window contribute negligibly.** Fix `ρ, a > 0` and `K`. The
absolute sum of `P(v) exp (-vᵀMv/2)` over the points `v = b + h n`, `n ∈ ℤ^ι`, outside a window `W`
that contains the cube `|v i| ≤ ρ h ^ (-a)` converges and is at most `C h ^ K`. The constant `C`
does not depend on `h > 0`, `b` or `W`. -/
theorem exists_tsum_indicator_compl_norm_eval_mul_cexp_le (hM : M.PosDef)
    (P : MvPolynomial ι ℂ) {ρ a : ℝ} (hρ : 0 < ρ) (ha : 0 < a) (K : ℕ) :
    ∃ C, ∀ h : ℝ, 0 < h → ∀ b : ι → ℝ, ∀ W : Set (ι → ℝ), closedBall 0 (ρ * h ^ (-a)) ⊆ W →
      Summable (fun n : ι → ℤ ↦ Wᶜ.indicator
        (fun v ↦ ‖eval (fun i ↦ (v i : ℂ)) P * cexp (-((v ⬝ᵥ (M *ᵥ v) : ℝ) : ℂ) / 2)‖)
        (fun i ↦ b i + h * n i)) ∧
      ∑' n : ι → ℤ, Wᶜ.indicator
        (fun v ↦ ‖eval (fun i ↦ (v i : ℂ)) P * cexp (-((v ⬝ᵥ (M *ᵥ v) : ℝ) : ℂ) / 2)‖)
        (fun i ↦ b i + h * n i) ≤ C * h ^ K := by
  classical
  obtain ⟨f, hf⟩ := hM.exists_schwartzMap_eq_eval_mul_cexp P
  obtain ⟨o, ho⟩ := exists_orthonormalBasis_repr_eq ι
  obtain ⟨C, hC⟩ := f.exists_tsum_indicator_compl_smul_le
    (Submodule.span ℤ (range o.toBasis)) hρ ha K
  refine ⟨C, fun h hh b W hW ↦ ?_⟩
  have hsum := (f.summable_norm_apply_add_smul (Submodule.span ℤ (range o.toBasis)) hh.ne'
    (WithLp.toLp 2 b)).indicator {ℓ | WithLp.toLp 2 b + h • (ℓ : EuclideanSpace ℝ ι) ∈
      (WithLp.ofLp ⁻¹' W)ᶜ}
  have key := hC h hh (WithLp.toLp 2 b) (WithLp.ofLp ⁻¹' W)
    ((PiLp.closedBall_subset_preimage_ofLp_closedBall 0 _).trans (by simpa using preimage_mono hW))
  rw [← o.latticeEquiv.toEquiv.tsum_eq] at key
  rw [← o.latticeEquiv.toEquiv.summable_iff] at hsum
  simp only [indicator_apply, mem_compl_iff, mem_preimage, mem_ofPred_eq, Function.comp_def,
    LinearEquiv.coe_toEquiv, hf, toLp_add_smul_latticeEquiv ho] at key hsum ⊢
  exact ⟨hsum, key⟩

/-- The samples of a polynomial Gaussian on a translate of a scaled lattice are absolutely
summable. -/
theorem summable_norm_eval_mul_cexp (hM : M.PosDef) (P : MvPolynomial ι ℂ) {h : ℝ} (hh : h ≠ 0)
    (b : ι → ℝ) :
    Summable fun n : ι → ℤ ↦ ‖eval (fun i ↦ ((b i + h * n i : ℝ) : ℂ)) P *
      cexp (-(((fun i ↦ b i + h * n i) ⬝ᵥ (M *ᵥ fun i ↦ b i + h * n i) : ℝ) : ℂ) / 2)‖ := by
  classical
  obtain ⟨f, hf⟩ := hM.exists_schwartzMap_eq_eval_mul_cexp P
  obtain ⟨o, ho⟩ := exists_orthonormalBasis_repr_eq ι
  have hsum := f.summable_norm_apply_add_smul (Submodule.span ℤ (range o.toBasis)) hh
    (WithLp.toLp 2 b)
  rw [← o.latticeEquiv.toEquiv.summable_iff] at hsum
  simpa only [Function.comp_def, LinearEquiv.coe_toEquiv, hf, toLp_add_smul_latticeEquiv ho]
    using hsum

/-- **Absolute lattice sums of a polynomial Gaussian are bounded.** The sum of the norms of
`P(v) exp (-vᵀMv/2)` over the points `v = b + h n`, `n ∈ ℤ^ι`, multiplied by the covolume `h ^ N`,
is bounded for `0 < h ≤ 1`, uniformly in the translate `b`. -/
theorem exists_mul_tsum_norm_eval_mul_cexp_le (hM : M.PosDef) (P : MvPolynomial ι ℂ) :
    ∃ C, ∀ h ∈ Ioc (0 : ℝ) 1, ∀ b : ι → ℝ,
      h ^ Fintype.card ι * ∑' n : ι → ℤ, ‖eval (fun i ↦ ((b i + h * n i : ℝ) : ℂ)) P *
        cexp (-(((fun i ↦ b i + h * n i) ⬝ᵥ (M *ᵥ fun i ↦ b i + h * n i) : ℝ) : ℂ) / 2)‖ ≤ C := by
  -- On real points `Q = 1 + P * conj P` has the value `1 + ‖P‖ ^ 2 ≥ ‖P‖`.
  set Q : MvPolynomial ι ℂ := 1 + P * MvPolynomial.map (starRingEnd ℂ) P
  have hQ (v : ι → ℝ) : eval (fun i ↦ (v i : ℂ)) Q =
      ((1 + ‖eval (fun i ↦ (v i : ℂ)) P‖ ^ 2 : ℝ) : ℂ) := by
    have h : eval (fun i ↦ (v i : ℂ)) (MvPolynomial.map (starRingEnd ℂ) P) =
        starRingEnd ℂ (eval (fun i ↦ (v i : ℂ)) P) := by
      rw [eval_map, ← eval₂_id, eval₂_comp_left (starRingEnd ℂ)]
      simp [Function.comp_def]
    simp [Q, h, Complex.mul_conj']
  obtain ⟨C, hC⟩ := hM.exists_norm_tsum_indicator_eval_mul_cexp_sub_integral_le Q one_pos one_pos 0
  refine ⟨C + ‖∫ v : ι → ℝ, eval (fun i ↦ (v i : ℂ)) Q *
    cexp (-((v ⬝ᵥ (M *ᵥ v) : ℝ) : ℂ) / 2)‖, fun h hh b ↦ ?_⟩
  have hnorm (v : ι → ℝ) : ‖eval (fun i ↦ (v i : ℂ)) P * cexp (-((v ⬝ᵥ (M *ᵥ v) : ℝ) : ℂ) / 2)‖ ≤
      ‖eval (fun i ↦ (v i : ℂ)) Q * cexp (-((v ⬝ᵥ (M *ᵥ v) : ℝ) : ℂ) / 2)‖ := by
    rw [norm_mul, norm_mul, hQ, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    gcongr
    nlinarith [sq_nonneg (‖eval (fun i ↦ (v i : ℂ)) P‖ - 1)]
  have hreal (v : ι → ℝ) : eval (fun i ↦ (v i : ℂ)) Q * cexp (-((v ⬝ᵥ (M *ᵥ v) : ℝ) : ℂ) / 2) =
      (‖eval (fun i ↦ (v i : ℂ)) Q * cexp (-((v ⬝ᵥ (M *ᵥ v) : ℝ) : ℂ) / 2)‖ : ℂ) := by
    rw [norm_mul, hQ, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      show -((v ⬝ᵥ (M *ᵥ v) : ℝ) : ℂ) / 2 = ((-(v ⬝ᵥ (M *ᵥ v)) / 2 : ℝ) : ℂ) by simp,
      norm_exp_ofReal, ofReal_mul, ofReal_exp]
  have key := (norm_le_norm_sub_add _ _).trans
    (add_le_add_left (hC h hh b univ (subset_univ _)) _)
  simp only [indicator_univ, pow_zero, mul_one] at key
  rw [tsum_congr fun n : ι → ℤ ↦ hreal fun i ↦ b i + h * n i, ← ofReal_tsum, ← ofReal_mul,
    Complex.norm_real] at key
  refine le_trans ?_ ((le_abs_self _).trans key)
  gcongr
  · exact (pow_pos hh.1 _).le
  · exact hM.summable_norm_eval_mul_cexp P hh.1.ne' b
  · exact hM.summable_norm_eval_mul_cexp Q hh.1.ne' b
  · exact hnorm fun i ↦ b i + h * _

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
    rw [Real.mul_rpow hm.le (Real.sqrt_nonneg ε), Real.sqrt_eq_rpow, ← Real.rpow_mul hε.le,
      Real.rpow_neg hm.le]
    field_simp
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

/-- For small `ε`, a cube of radius `ε ^ (-a')` lies in `W ε` and in the translated orthant
`v i > √ε c i - s i / √ε`. -/
private theorem eventually_closedBall_subset_inter {s : ι → ℝ} (hs : ∀ i, 0 < s i) (c : ι → ℝ)
    {a : ℝ} {W : ℝ → Set (ι → ℝ)} (hW : ∀ᶠ ε in 𝓝[>] 0, closedBall 0 (ε ^ (-a)) ⊆ W ε) :
    ∀ᶠ ε in 𝓝[>] 0, closedBall 0 (ε ^ (-min a (1 / 4))) ⊆
      W ε ∩ {v | ∀ i, ε * c i - s i < √ε * v i} := by
  have hquarter : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i, ε ^ (1 / 4 : ℝ) + ε * c i < s i := by
    refine eventually_all.2 fun i ↦ Tendsto.eventually_lt_const (hs i) ?_
    simpa using (TauCeti.tendsto_rpow_nhdsGT_zero (by norm_num : (0 : ℝ) < 1 / 4)).add
      ((tendsto_id.mono_left nhdsWithin_le_nhds).mul_const (c i))
  filter_upwards [hW, hquarter, Ioo_mem_nhdsGT one_pos] with ε hε hεs hε₁ v hv
  refine ⟨hε (closedBall_subset_closedBall (Real.rpow_le_rpow_of_exponent_ge hε₁.1 hε₁.2.le
    (neg_le_neg (min_le_left _ _))) hv), fun i ↦ ?_⟩
  have h₁ : |v i| ≤ ε ^ (-(1 / 4) : ℝ) :=
    ((norm_le_pi_norm v i).trans (mem_closedBall_zero_iff.1 hv)).trans
      (Real.rpow_le_rpow_of_exponent_ge hε₁.1 hε₁.2.le (neg_le_neg (min_le_right _ _)))
  have h₂ : √ε * ε ^ (-(1 / 4) : ℝ) = ε ^ (1 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hε₁.1]
    norm_num
  have h₃ := mul_le_mul_of_nonneg_left (abs_le.1 h₁).1 (Real.sqrt_nonneg ε)
  linarith [hεs i]

/-- **Lattice sums of a polynomial Gaussian over `ℕ^ι`.** Let `m, a > 0` and `s i > 0`, let `b` be
any real vector, and let `W ε` contain the cube `|v i| ≤ ε ^ (-a)` for small `ε > 0`. Then
`(m √ε) ^ N` times the sum of `P(v) exp (-vᵀHv / (2m))` over the points
`v = √ε (b + m n - s / ε)` in `W ε`, `n ∈ ℕ^ι`, equals the integral over `ℝ^ι` up to `O(ε ^ K)` as
`ε → 0⁺`, for every `K`. The restriction to `ℕ^ι` does not matter, as the points with a negative
coordinate `n i` satisfy `v i ≤ √ε (b i - m) - s i / √ε`. For integers `m` and `b i` this is a sum
over a congruence class modulo `m`. -/
theorem isBigO_tsum_nat_indicator_eval_mul_cexp_sub_integral {H : Matrix ι ι ℝ} (hH : H.PosDef)
    (P : MvPolynomial ι ℂ) {m a : ℝ} (hm : 0 < m) (ha : 0 < a) (b : ι → ℝ) {s : ι → ℝ}
    (hs : ∀ i, 0 < s i) {W : ℝ → Set (ι → ℝ)}
    (hW : ∀ᶠ ε in 𝓝[>] 0, closedBall 0 (ε ^ (-a)) ⊆ W ε) (K : ℕ) :
    (fun ε : ℝ ↦
      (((m * √ε) ^ Fintype.card ι : ℝ) : ℂ) * ∑' n : ι → ℕ, (W ε).indicator
          (fun v ↦ eval (fun i ↦ (v i : ℂ)) P * cexp (-((v ⬝ᵥ (H *ᵥ v) : ℝ) : ℂ) / (2 * m)))
          (fun i ↦ √ε * (b i + m * n i - s i / ε)) -
        ∫ v : ι → ℝ, eval (fun i ↦ (v i : ℂ)) P * cexp (-((v ⬝ᵥ (H *ᵥ v) : ℝ) : ℂ) / (2 * m)))
      =O[𝓝[>] 0] fun ε ↦ ε ^ K := by
  -- Apply the estimate over `ℤ^ι` to the points of `W ε` with coordinates `n i > -1`.
  refine ((hH.isBigO_tsum_indicator_eval_mul_cexp_sub_integral P hm (by positivity)
    (eventually_closedBall_subset_inter hs (fun i ↦ b i - m) hW) K).comp_tendsto
      (tendsto_id.prodMk (tendsto_top (f := fun ε i ↦ √ε * (b i - s i / ε))))).congr' ?_ .rfl
  filter_upwards [self_mem_nhdsWithin] with ε hε
  replace hε : 0 < ε := hε
  have hinj : Function.Injective fun (n : ι → ℕ) i ↦ (n i : ℤ) := fun n n' h ↦
    funext fun i ↦ Int.ofNat_injective (congrFun h i)
  have hpt (n : ι → ℤ) : (fun i ↦ √ε * (b i - s i / ε) + m * √ε * n i) =
      fun i ↦ √ε * (b i + m * n i - s i / ε) := funext fun i ↦ by ring
  have hmem (n : ι → ℤ) : (fun i ↦ √ε * (b i + m * n i - s i / ε)) ∈
      {v : ι → ℝ | ∀ i, ε * (b i - m) - s i < √ε * v i} ↔ ∀ i, 0 ≤ n i := by
    refine forall_congr' fun i ↦ ?_
    have h : √ε * (√ε * (b i + m * n i - s i / ε)) - (ε * (b i - m) - s i) =
        ε * m * ((n i + 1 : ℤ) : ℝ) := by
      rw [← mul_assoc, Real.mul_self_sqrt hε.le]
      push_cast
      field_simp
      ring
    rw [← sub_pos, h, mul_pos_iff_of_pos_left (by positivity), Int.cast_pos, Int.lt_add_one_iff]
  simp only [Function.comp_apply, id_eq, hpt]
  congr 2
  rw [← hinj.tsum_eq fun n hn ↦ ?_]
  · classical
    refine tsum_congr fun n ↦ ?_
    have h := (hmem fun i ↦ (n i : ℤ)).2 fun i ↦ Int.natCast_nonneg _
    simp only [Int.cast_natCast] at h
    simp only [Int.cast_natCast, indicator_apply, mem_inter_iff, h, and_true]
  · have h := (hmem n).1 (mem_of_indicator_ne_zero (Function.mem_support.1 hn)).2
    exact ⟨fun i ↦ (n i).toNat, funext fun i ↦ Int.toNat_of_nonneg (h i)⟩

end Matrix.PosDef
