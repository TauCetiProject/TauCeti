/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import TauCeti.Analysis.MvPolynomial.Sphere
public import TauCeti.RingTheory.MvPolynomial.PolynomialVectorFields
import TauCeti.Analysis.MvPolynomial.Laplacian
import TauCeti.Analysis.MvPolynomial.Sphere.Divergence
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Integral.IntegrableOn
import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# The Neumann problem on the unit ball with polynomial data

Let `B` be the unit ball and `S` the unit sphere of `EuclideanSpace ℝ σ`. For real polynomials `f`
and `g` the Neumann problem

`Δu = f` in `B`, `∂_ν u = g` on `S`

has a polynomial solution `u` exactly when `∫_B f = ∫_S g`, and the solution is unique up to an
additive constant. Since `ν x = x` on `S`, the normal derivative of `u` is the restriction to `S` of
the Euler derivative `∑ᵢ Xᵢ ∂ᵢu`.

The proof is algebraic. The Laplacian is surjective on polynomials
(`MvPolynomial.laplacian_surjective`), which reduces the problem to `f = 0`. By the Fischer
decomposition, the restriction of any polynomial to the sphere is a sum of restrictions of harmonic
homogeneous polynomials `h_d` of degree `d`. By Euler's identity `h_d` has normal derivative
`d h_d`, so `∑_{d ≥ 1} d⁻¹ h_d` is harmonic with normal derivative `∑_{d ≥ 1} h_d`. Only the
constant `h_0` is left over, and by the divergence theorem it is zero exactly under the
compatibility condition.

When the Neumann datum is the normal component `x · w` of a polynomial field `w`, the compatibility
condition is `∫_B f = ∫_B div w`.

Polynomial data are dense in the Lebesgue and Sobolev spaces of the ball. So these solutions, with
an a priori estimate for the second derivatives, give the solvability of the Neumann problem in
`W^{2,p}(B)`; that step is not in this file. The weak form of the problem in `H¹`, on general
domains, is in `TauCeti.Analysis.PDE.Neumann.Solvability`.

## Main results

* `MvPolynomial.exists_laplacian_eq_sphereEval_eq_iff`: the Neumann problem with polynomial data is
  solvable by a polynomial exactly when `∫_B f = ∫_S g`.
* `MvPolynomial.setIntegral_ball_laplacian`: the integral of `Δu` over the ball is the integral of
  the normal derivative of `u` over the sphere.
* `MvPolynomial.laplacian_eq_and_sphereEval_eq_iff`: two polynomials solve the same Neumann problem
  exactly when they differ by a constant.
* `TauCeti.exists_laplacian_polynomialEvalₗ_eq_iff`: the same criterion in terms of the
  Laplacian and the Fréchet derivative of polynomial functions, for the Neumann datum `x · w`.

## References

* S. Axler, P. Bourdon and W. Ramey, *Harmonic Function Theory*, 2nd ed., Springer GTM 137 (2001),
  Chapter 5 (harmonic polynomials and the decomposition of homogeneous polynomials).
-/

public section

open MeasureTheory Metric TauCeti
open scoped Laplacian

namespace MvPolynomial

variable {σ : Type*} [Fintype σ]

/-- Every polynomial `q` is, on the unit sphere and up to a constant, the normal derivative of a
harmonic polynomial. -/
private theorem exists_laplacian_eq_zero_sphereEval_eq_sub (q : MvPolynomial σ ℝ) :
    ∃ (h : MvPolynomial σ ℝ) (c : ℝ), laplacian h = 0 ∧
      sphereEval (∑ i, X i * pderiv i h) = sphereEval (q - C c) := by
  suffices H : ∀ y ∈ ⨆ d, LinearMap.range (harmonicSphereRestriction (R := ℝ) σ d),
      ∃ (h : MvPolynomial σ ℝ) (c : ℝ), laplacian h = 0 ∧
        sphereEval (∑ i, X i * pderiv i h) = y - sphereEval (C c) by
    simp only [map_sub sphereEval]
    refine H _ ?_
    rw [← range_sphereEval_eq_iSup_range_harmonicSphereRestriction]
    exact ⟨q, rfl⟩
  intro y hy
  induction hy using Submodule.iSup_induction' with
  | mem d y hy =>
    obtain ⟨⟨p, hp⟩, rfl⟩ := hy
    obtain ⟨hpd, hpΔ⟩ := mem_harmonicSubmodule_iff.1 hp
    rcases eq_or_ne d 0 with rfl | hd
    · -- a homogeneous polynomial of degree zero is a constant
      have hC := totalDegree_eq_zero_iff_eq_C.1 ((totalDegree_zero_iff_isHomogeneous σ).2 hpd)
      exact ⟨0, p.coeff 0, by simp, by rw [← hC]; simp⟩
    · refine ⟨(d : ℝ)⁻¹ • p, 0, by simp [hpΔ], ?_⟩
      have hE : ∑ i, X i * pderiv i ((d : ℝ)⁻¹ • p) = p := by
        simp_rw [(pderiv _).map_smul, mul_smul_comm]
        rw [← Finset.smul_sum, hpd.sum_X_mul_pderiv, ← Nat.cast_smul_eq_nsmul ℝ,
          inv_smul_smul₀ (Nat.cast_ne_zero.2 hd)]
      rw [hE, C_0, map_zero, sub_zero]
      simp
  | zero => exact ⟨0, 0, by simp, by simp⟩
  | add y z _ _ hy hz =>
    obtain ⟨h, c, hh, hc⟩ := hy
    obtain ⟨h', c', hh', hc'⟩ := hz
    refine ⟨h + h', c + c', by simp [hh, hh'], ?_⟩
    simp only [map_add, mul_add, Finset.sum_add_distrib] at hc hc' ⊢
    rw [hc, hc']
    abel

variable (μ : Measure (EuclideanSpace ℝ σ)) [μ.IsAddHaarMeasure]

/-- Green's formula for a polynomial `u`, tested with `1`: the integral of `Δu` over the unit ball
is the integral of the normal derivative `∑ᵢ Xᵢ ∂ᵢu` over the unit sphere. -/
theorem setIntegral_ball_laplacian (u : MvPolynomial σ ℝ) :
    ∫ x in ball (0 : EuclideanSpace ℝ σ) 1, polynomialEvalₗ σ (laplacian u) x ∂μ =
      ∫ θ, sphereEval (∑ i, X i * pderiv i u) θ ∂μ.toSphere := by
  simpa only [polyDivergence_apply, ← laplacian_apply] using
    setIntegral_ball_polyDivergence μ fun i ↦ pderiv i u

/-- **The Neumann problem on the unit ball with polynomial data.** For real polynomials `f` and `g`
there is a polynomial `u` with `Δu = f` and with normal derivative `g` on the unit sphere exactly
when `∫_B f = ∫_S g`. The normal derivative on the sphere is the Euler derivative `∑ᵢ Xᵢ ∂ᵢu`. -/
theorem exists_laplacian_eq_sphereEval_eq_iff (f g : MvPolynomial σ ℝ) :
    (∃ u, laplacian u = f ∧ sphereEval (∑ i, X i * pderiv i u) = sphereEval g) ↔
      ∫ x in ball (0 : EuclideanSpace ℝ σ) 1, polynomialEvalₗ σ f x ∂μ =
        ∫ θ, sphereEval g θ ∂μ.toSphere := by
  constructor
  · rintro ⟨u, rfl, hu⟩
    rw [setIntegral_ball_laplacian, hu]
  intro hfg
  rcases isEmpty_or_nonempty σ with hσ | hσ
  · -- In dimension zero the sphere is empty and the condition says that the constant `f` is zero.
    obtain ⟨c, rfl⟩ := C_surjective σ f
    have hc : c = 0 := by
      have hpos : μ.real (ball (0 : EuclideanSpace ℝ σ) 1) ≠ 0 :=
        (Metric.measureReal_ball_pos μ 0 one_pos).ne'
      simpa [integral_of_isEmpty, hpos] using hfg
    exact ⟨0, by simp [hc], by ext θ; exact isEmptyElim θ⟩
  obtain ⟨u, rfl⟩ := laplacian_surjective f
  obtain ⟨h, c, hh, hc⟩ := exists_laplacian_eq_zero_sphereEval_eq_sub
    (g - ∑ i, X i * pderiv i u)
  have hsum : sphereEval (∑ i, X i * pderiv i (u + h)) = sphereEval g - sphereEval (C c) := by
    simp only [map_add, mul_add, Finset.sum_add_distrib] at hc ⊢
    rw [hc]
    simp only [map_sub]
    abel
  -- The divergence theorem for `u + h` shows that the leftover constant `c` is zero.
  have hc0 : c = 0 := by
    have hint := setIntegral_ball_laplacian μ (u + h)
    have hg : Integrable (sphereEval g) μ.toSphere :=
      (sphereEval g).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
    rw [map_add, hh, add_zero, hsum, hfg] at hint
    have hpos : μ.toSphere.real Set.univ ≠ 0 := (Measure.toSphere_real_univ_pos (μ := μ)).ne'
    have hC (θ : sphere (0 : EuclideanSpace ℝ σ) 1) : sphereEval (C c) θ = c := by simp
    simp only [sub_apply, hC] at hint
    rw [integral_sub hg (integrable_const c), integral_const, eq_comm, sub_eq_self,
      smul_eq_zero] at hint
    exact hint.resolve_left hpos
  exact ⟨u + h, by simp [hh], by simpa [hc0] using hsum⟩

/-- **The energy identity**: a harmonic polynomial whose normal derivative vanishes on the unit
sphere is constant. -/
private theorem exists_eq_C_of_laplacian_eq_zero {u : MvPolynomial σ ℝ} (hu : laplacian u = 0)
    (hν : sphereEval (∑ i, X i * pderiv i u) = 0) : ∃ c, u = C c := by
  -- The divergence of `u ∇u` is `|∇u|²`, and its normal component on the sphere is zero.
  have hdiv : polyDivergence (fun i ↦ u * pderiv i u) = ∑ i, pderiv i u ^ 2 := by
    simp only [polyDivergence_apply, pderiv_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← laplacian_apply, hu, mul_zero, add_zero, sq]
  have hnormal : ∑ i, X i * (u * pderiv i u) = u * ∑ i, X i * pderiv i u := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ mul_left_comm _ _ _
  have hint := setIntegral_ball_polyDivergence volume fun i ↦ u * pderiv i u
  rw [hdiv, hnormal, map_mul, hν, mul_zero] at hint
  have hcont : Continuous (polynomialEvalₗ σ (∑ i, pderiv i u ^ 2)) :=
    (contDiff_polynomialEvalₗ (n := 0) _).continuous
  have hae := (setIntegral_eq_zero_iff_of_nonneg_ae
    (.of_forall fun x ↦ by simpa using Finset.sum_nonneg fun i _ ↦ sq_nonneg (eval _ (pderiv i u)))
    hcont.continuousOn.integrableOn_ball).1 (hint.trans (by simp))
  have heq := Measure.eqOn_open_of_ae_eq hae isOpen_ball hcont.continuousOn continuousOn_const
  have hpd (i : σ) : pderiv i u = 0 := by
    refine polynomialEvalₗ_eq_of_eqOn_isOpen isOpen_ball
      ⟨0, mem_ball_self (one_pos (α := ℝ))⟩ fun x hx ↦ ?_
    have h0 : ∑ j, eval (fun k ↦ x k) (pderiv j u) ^ 2 = 0 := by simpa using heq hx
    simpa using (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _).1 h0 i (Finset.mem_univ i)
  exact ⟨_, eq_C_constantCoeff_of_forall_pderiv_eq_zero hpd⟩

/-- **Uniqueness for the Neumann problem on the unit ball with polynomial data**: two polynomials
have the same Laplacian and the same normal derivative on the unit sphere exactly when they differ
by a constant. -/
theorem laplacian_eq_and_sphereEval_eq_iff {u v : MvPolynomial σ ℝ} :
    (laplacian u = laplacian v ∧
      sphereEval (∑ i, X i * pderiv i u) = sphereEval (∑ i, X i * pderiv i v)) ↔
      ∃ c, u = v + C c := by
  constructor
  · rintro ⟨hΔ, hν⟩
    obtain ⟨c, hc⟩ := exists_eq_C_of_laplacian_eq_zero (u := u - v) (by rw [map_sub, hΔ, sub_self])
      (by simp only [map_sub, mul_sub, Finset.sum_sub_distrib, hν, sub_self])
    exact ⟨c, by rw [← hc, add_sub_cancel]⟩
  · rintro ⟨c, rfl⟩
    simp

end MvPolynomial

namespace TauCeti

open MvPolynomial

variable {ι : Type*} [Fintype ι]

/-- **The Neumann problem on the unit ball for polynomial functions.** For a polynomial `f` and a
polynomial vector field `w` there is a polynomial function `u` on `EuclideanSpace ℝ ι` with `Δu = f`
and `Du(x) x = ∑ᵢ xᵢ wᵢ(x)` on the unit sphere, that is, with normal derivative the normal component
of `w`, exactly when `∫_B f = ∫_B div w`. -/
theorem exists_laplacian_polynomialEvalₗ_eq_iff (μ : Measure (EuclideanSpace ℝ ι))
    [μ.IsAddHaarMeasure] (f : MvPolynomial ι ℝ) (w : ι → MvPolynomial ι ℝ) :
    (∃ u : MvPolynomial ι ℝ, Δ (polynomialEvalₗ ι u) = polynomialEvalₗ ι f ∧
      ∀ x : EuclideanSpace ℝ ι, ‖x‖ = 1 →
        fderiv ℝ (polynomialEvalₗ ι u) x x = ∑ i, x i * polynomialEvalₗ ι (w i) x) ↔
      ∫ x in ball (0 : EuclideanSpace ℝ ι) 1, polynomialEvalₗ ι f x ∂μ =
        ∫ x in ball (0 : EuclideanSpace ℝ ι) 1, polynomialEvalₗ ι (polyDivergence w) x ∂μ := by
  rw [setIntegral_ball_polyDivergence, ← exists_laplacian_eq_sphereEval_eq_iff]
  refine exists_congr fun u ↦ and_congr ?_ ?_
  · have h : Δ (polynomialEvalₗ ι u) = polynomialEvalₗ ι (laplacian u) := by
      simpa only [← polynomialEvalₗ_apply] using laplacian_eval_euclidean u
    rw [h, (polynomialEvalₗ_injective ι).eq_iff]
  · simp [ContinuousMap.ext_iff, fderiv_polynomialEvalₗ_apply, mul_comm]

end TauCeti
