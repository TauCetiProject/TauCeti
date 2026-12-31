/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.HasLaw
public import TauCeti.Probability.RandomPolynomial.Kostlan
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.LineDeriv.Basic
import TauCeti.Analysis.Fredholm.LevelSet.FiniteDimensional
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.MeasureTheory.MeasurableSpace.Projection
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.Probability.Distributions.Gaussian.NullSets
import TauCeti.Probability.HasLaw

/-!
# Almost sure simplicity of common zeros of Gaussian systems

For a square system of independent Gaussian linear combinations of real functions, almost
surely every common zero where the functions are locally `C¹` and each equation has positive
variance is simple. The coefficient vectors may have arbitrary means and singular covariance
matrices. In particular the common real zeros of independent Kostlan polynomials are almost
surely simple for every choice of degrees. Thus counting points in these systems agrees almost
surely with counting simple zeros.

We apply finite-dimensional parametric transversality (`TauCeti.ae_isRegularParameterOn`) in
the space of standard Gaussian vectors *before* applying the covariance square roots and
adding the means. At each point, moving one standard vector along the square root applied to
the evaluation vector changes that equation at a rate equal to its variance, leaving the
other equations fixed.

## References

* A. Edelman and E. Kostlan, *How many zeros of a random polynomial are real?*, Bull. Amer.
  Math. Soc. 32 (1995), §7, for Gaussian systems.
* J.-M. Azaïs and M. Wschebor, *On the roots of a random system of equations. The theorem of
  Shub and Smale and some extensions*, Found. Comput. Math. 5 (2005), Theorem 3.
-/

public section

open Function Matrix MeasureTheory ProbabilityTheory WithLp
open scoped MatrixOrder Matrix.Norms.L2Operator

namespace TauCeti

variable {κ : Type*} [Fintype κ] {ι : κ → Type*} [∀ i, Fintype (ι i)]
  [∀ i, DecidableEq (ι i)] {S : ∀ i, Matrix (ι i) (ι i) ℝ}
  {φ : ∀ i, ι i → EuclideanSpace ℝ κ → ℝ} {B : Set (EuclideanSpace ℝ κ)}

/-- The regular parameters for the system parametrized by standard vectors have full
Lebesgue measure. -/
private theorem ae_det_fderiv_ne_zero_of_common_zero_volume
    (μ : ∀ i, EuclideanSpace ℝ (ι i)) (hS : ∀ i, (S i).PosSemidef)
    (hφ : ∀ t ∈ B, ∀ i j, ContDiffAt ℝ 1 (φ i j) t)
    (hq : ∀ t ∈ B, ∀ i, 0 < (φ i · t) ⬝ᵥ S i *ᵥ (φ i · t)) :
    ∀ᵐ x : ∀ i, EuclideanSpace ℝ (ι i), ∀ t ∈ B,
      (∀ i, ∑ j, (μ i + toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (S i)) (x i)) j * φ i j t = 0) →
      (fderiv ℝ (fun s ↦ toLp 2 fun i ↦
        ∑ j, (μ i + toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (S i)) (x i)) j * φ i j s) t).det ≠ 0 := by
  let L (i : κ) := toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (S i))
  let F : EuclideanSpace ℝ κ × (∀ i, EuclideanSpace ℝ (ι i)) → EuclideanSpace ℝ κ :=
    fun z ↦ toLp 2 fun i ↦ ∑ j, (μ i + L i (z.2 i)) j * φ i j z.1
  have hF : ∀ z, z.1 ∈ B → ContDiffAt ℝ 1 F z := by
    intro z hz
    refine (contDiffAt_piLp 2).2 fun i ↦ ContDiffAt.sum fun j _ ↦ ?_
    exact ContDiffAt.mul (by fun_prop) ((hφ _ hz i j).comp z contDiffAt_fst)
  have htotal : ∀ z, z.1 ∈ B → Surjective (fderiv ℝ F z) := by
    rintro ⟨t, x⟩ ht y
    choose u hu using fun i ↦
      (hS i).surjective_dotProduct_toEuclideanCLM_sqrt (hq t ht i).ne' (y i)
    simp only [dotProduct] at hu
    refine ⟨(0, u), ((hF _ ht).differentiableAt one_ne_zero).fderiv_apply_eq_of_add_smul
      (.of_forall fun r ↦ ?_)⟩
    ext i
    simp only [F, Prod.mk_add_mk, Prod.smul_mk, smul_zero, add_zero, Pi.add_apply,
      Pi.smul_apply, map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      ← add_assoc]
    simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, L, hu]
  have hreg := ae_isRegularParameterOn volume (f := F) (U := {z | z.1 ∈ B}) (c := 0)
    (fun z hz _ ↦ hF z hz) (fun z hz _ ↦ htotal z hz) (by simp)
  filter_upwards [hreg] with x hx t ht hzero
  have h0 : F (t, x) = 0 := by ext i; exact hzero i
  have hs := isRegularParameterOn_iff.1 hx t ht h0
  rw [← fderiv_slice_left ((hF (t, x) ht).differentiableAt one_ne_zero)] at hs
  exact (LinearMap.isUnit_det _ ((Module.End.isUnit_iff _).2
    ⟨LinearMap.injective_iff_surjective.2 hs, hs⟩)).ne_zero

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **Almost sure regularity of common zeros.** In a square system of independent
Gaussian linear combinations, assume the functions are `C¹` at each point of `B` and every
row has positive variance there. Almost surely the Jacobian determinant is nonzero at every
common zero in `B`. The index sets, means and covariances may vary by row. -/
theorem ae_det_fderiv_ne_zero_of_common_zero (hS : ∀ i, (S i).PosSemidef)
    {μ : ∀ i, EuclideanSpace ℝ (ι i)} {a : ∀ i, Ω → EuclideanSpace ℝ (ι i)}
    (ha : ∀ i, HasLaw (a i) (multivariateGaussian (μ i) (S i)) P) (hind : iIndepFun a P)
    (hφ : ∀ t ∈ B, ∀ i j, ContDiffAt ℝ 1 (φ i j) t)
    (hq : ∀ t ∈ B, ∀ i, 0 < (φ i · t) ⬝ᵥ S i *ᵥ (φ i · t)) :
    ∀ᵐ ω ∂P, ∀ t ∈ B, (∀ i, ∑ j, a i ω j * φ i j t = 0) →
      (fderiv ℝ (fun s ↦ toLp 2 fun i ↦ ∑ j, a i ω j * φ i j s) t).det ≠ 0 := by
  let ν (i : κ) := stdGaussian (EuclideanSpace ℝ (ι i))
  let L (i : κ) := toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (S i))
  have hmap := measurePreserving_pi ν (fun i ↦ multivariateGaussian (μ i) (S i))
    (f := fun i x ↦ μ i + L i x) fun i ↦ ⟨measurable_const.add (L i).continuous.measurable, rfl⟩
  have hac : Measure.pi ν ≪ volume :=
    Measure.AbsolutelyContinuous.pi fun _ ↦ Probability.stdGaussian_absolutelyContinuous_volume
  refine (hind.hasLaw_pi ha).ae (p := fun x ↦ ∀ t ∈ B, (∀ i, ∑ j, x i j * φ i j t = 0) →
    (fderiv ℝ (fun s ↦ toLp 2 fun i ↦ ∑ j, x i j * φ i j s) t).det ≠ 0) ?_
  -- No measurability of the exceptional set of coefficients or of B is needed.
  rw [← hmap.map_eq, ae_iff, Measure.map_apply_of_standardBorelSpace _ hmap.aemeasurable]
  exact ae_iff.1 (hac.ae_le (ae_det_fderiv_ne_zero_of_common_zero_volume μ hS hφ hq))

/-- **Simplicity of common real zeros for Kostlan weights.** For independent Gaussian
polynomials with diagonal Kostlan covariances and arbitrary means, almost surely the Jacobian
is nonsingular at every common real zero. This includes Kostlan polynomials (zero means),
constant equations and the empty system. -/
theorem ae_det_fderiv_ne_zero_of_common_zero_kostlan {m : ℕ} {d : Fin m → ℕ}
    {μ : ∀ i, EuclideanSpace ℝ (MultiIndex m (d i))}
    {a : ∀ i, Ω → EuclideanSpace ℝ (MultiIndex m (d i))}
    (ha : ∀ i, HasLaw (a i) (multivariateGaussian (μ i) (diagonal kostlanWeight)) P)
    (hind : iIndepFun a P) :
    ∀ᵐ ω ∂P, ∀ t : EuclideanSpace ℝ (Fin m), (∀ i, ∑ j, a i ω j * j.monomial t = 0) →
      (fderiv ℝ (fun s ↦ toLp 2 fun i ↦ ∑ j, a i ω j * j.monomial s) t).det ≠ 0 := by
  have h := ae_det_fderiv_ne_zero_of_common_zero
    (fun i ↦ PosSemidef.diagonal fun j ↦ (kostlanWeight_pos j).le) ha hind
    (B := Set.univ) (φ := fun _ j ↦ j.monomial)
    (fun _ _ _ j ↦ j.contDiff_monomial.contDiffAt) (fun t _ i ↦ by
      rw [monomial_dotProduct_diagonal_kostlanWeight_mulVec_monomial]
      positivity)
  simpa using h

end TauCeti
