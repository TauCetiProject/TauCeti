/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.Parabolic.DiscontinuousTimeStep
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.RingTheory.Polynomial.DegreeLT

/-!
# Operator-valued discontinuous Galerkin time steps

The discontinuous Galerkin method for `u' + A u = f` represents the solution on each time
interval by a polynomial with coefficients in the spatial trial space. `IsDGStep` expresses
the tested equation after rescaling the interval to `[0, 1]`, including the jump from the
previous nodal value. It requires a positive degree bound and integrable tested load moments.
`IsDGSolution` joins these steps through their right endpoint values.

`isDGStep_of_isDGHeatStep` reduces a homogeneous step along an eigenvector of `A` to the
scalar step. `isDGSolution_of_isDGHeatStep` iterates this construction: at the nodes the
amplification factor is the scalar polynomial's value at `1`. No self-adjointness or
finite-dimensionality is needed for this reduction.

The one-coefficient case is characterized by `isDGStep_one_iff`: it is the backward Euler
resolvent equation with the time-averaged forcing. For a finite-dimensional trial space,
`existsUnique_isDGStep` establishes unique solvability with integrable forcing when the
operator is symmetric positive semidefinite, the step length is nonnegative and the degree
bound is positive.

A local polynomial that solves the equation pointwise is a DG step
(`isDGStep_of_forall_dgPolyDeriv_add_eq`), a continuous linear map from a complete trial space
that intertwines the spatial operators maps steps to steps (`IsDGStep.map`), a step with
integrable load is also a step in the completion of the trial space (`IsDGStep.completion`), and
a step may be tested with any vector-valued polynomial of the same degree bound
(`IsDGStep.integral_inner_dgPoly`). On `[0, 1]` a local polynomial and its derivative are bounded
by the integral norm of the polynomial, with a constant that depends only on the degree bound
(`exists_norm_dgPoly_le_mul_integral_norm`).

## References

* V. Thomée, *Galerkin Finite Element Methods for Parabolic Problems*, 2nd ed., Springer,
  2006, (12.4), p. 204, and the unique solvability argument and (12.6), p. 205;
  the eigenvector reduction is on p. 206.
* The scalar DG form and its nondegeneracy are from the preceding scalar step theory,
  itself adapted from lean-NASC (see the references in the scalar step module).
-/

public section

noncomputable section

open MeasureTheory Polynomial UniformSpace
open scoped InnerProductSpace

namespace TauCeti

section Polynomial

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {q : ℕ}

/-- The local polynomial with coefficients `c`, in the rescaled time variable. -/
def dgPoly (c : Fin q → E) (τ : ℝ) : E :=
  ∑ i : Fin q, τ ^ (i : ℕ) • c i

/-- The derivative polynomial of `dgPoly c`. -/
def dgPolyDeriv (c : Fin q → E) (τ : ℝ) : E :=
  ∑ i : Fin q, ((i : ℕ) * τ ^ ((i : ℕ) - 1)) • c i

/-- Evaluation of the local DG polynomial as a finite sum. -/
theorem dgPoly_apply (c : Fin q → E) (τ : ℝ) :
    dgPoly c τ = ∑ i : Fin q, τ ^ (i : ℕ) • c i := (rfl)

/-- Evaluation of the derivative polynomial as a finite sum. -/
theorem dgPolyDeriv_apply (c : Fin q → E) (τ : ℝ) :
    dgPolyDeriv c τ = ∑ i : Fin q, ((i : ℕ) * τ ^ ((i : ℕ) - 1)) • c i := (rfl)

/-- At the left endpoint, the local DG polynomial is its constant coefficient. -/
@[simp]
theorem dgPoly_apply_zero (hq : 0 < q) (c : Fin q → E) :
    dgPoly c 0 = c ⟨0, hq⟩ := by
  rw [dgPoly_apply, Finset.sum_eq_single ⟨0, hq⟩]
  · simp
  · intro i _ hi
    have hi0 : (i : ℕ) ≠ 0 := fun h ↦ hi (Fin.ext h)
    simp [zero_pow hi0]
  · simp

/-- At the right endpoint, the local DG polynomial is the sum of its coefficients. -/
@[simp]
theorem dgPoly_apply_one (c : Fin q → E) : dgPoly c 1 = ∑ i, c i := by
  simp [dgPoly_apply]

/-- The derivative of the local DG polynomial is `dgPolyDeriv`. -/
theorem hasDerivAt_dgPoly (c : Fin q → E) (τ : ℝ) :
    HasDerivAt (dgPoly c) (dgPolyDeriv c τ) τ := by
  unfold dgPoly dgPolyDeriv
  apply HasDerivAt.fun_sum
  intro i _
  exact (hasDerivAt_pow (i : ℕ) τ).smul_const (c i)

/-- The local DG polynomial is continuous. -/
@[fun_prop]
theorem continuous_dgPoly (c : Fin q → E) : Continuous (dgPoly c) :=
  continuous_iff_continuousAt.2 fun τ ↦ (hasDerivAt_dgPoly c τ).continuousAt

/-- The derivative polynomial of the local DG polynomial is continuous. -/
@[fun_prop]
theorem continuous_dgPolyDeriv (c : Fin q → E) : Continuous (dgPolyDeriv c) := by
  unfold dgPolyDeriv
  fun_prop

/-- Evaluation of the zero coefficient vector gives the zero polynomial. -/
@[simp]
theorem dgPoly_zero (τ : ℝ) : dgPoly (0 : Fin q → E) τ = 0 := by
  simp [dgPoly_apply]

/-- The derivative polynomial of the zero coefficient vector is zero. -/
@[simp]
theorem dgPolyDeriv_zero (τ : ℝ) : dgPolyDeriv (0 : Fin q → E) τ = 0 := by
  simp [dgPolyDeriv_apply]

/-- Scaling the coefficients scales the local polynomial. -/
@[simp]
theorem dgPoly_smul (r : ℝ) (c : Fin q → E) (τ : ℝ) :
    dgPoly (r • c) τ = r • dgPoly c τ := by
  simp only [dgPoly_apply, Pi.smul_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ smul_comm _ _ _

/-- Scaling the coefficients scales the derivative polynomial. -/
@[simp]
theorem dgPolyDeriv_smul (r : ℝ) (c : Fin q → E) (τ : ℝ) :
    dgPolyDeriv (r • c) τ = r • dgPolyDeriv c τ := by
  simp only [dgPolyDeriv_apply, Pi.smul_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ smul_comm _ _ _

/-- Adding coefficient vectors adds their local polynomials. -/
@[simp]
theorem dgPoly_add (c d : Fin q → E) (τ : ℝ) :
    dgPoly (c + d) τ = dgPoly c τ + dgPoly d τ := by
  simp [dgPoly_apply, smul_add, Finset.sum_add_distrib]

/-- Adding coefficient vectors adds their derivative polynomials. -/
@[simp]
theorem dgPolyDeriv_add (c d : Fin q → E) (τ : ℝ) :
    dgPolyDeriv (c + d) τ = dgPolyDeriv c τ + dgPolyDeriv d τ := by
  simp [dgPolyDeriv_apply, smul_add, Finset.sum_add_distrib]

/-- Negating the coefficients negates the local polynomial. -/
@[simp]
theorem dgPoly_neg (c : Fin q → E) (τ : ℝ) :
    dgPoly (-c) τ = -dgPoly c τ := by
  simpa only [neg_one_smul] using dgPoly_smul (-1) c τ

/-- Negating the coefficients negates the derivative polynomial. -/
@[simp]
theorem dgPolyDeriv_neg (c : Fin q → E) (τ : ℝ) :
    dgPolyDeriv (-c) τ = -dgPolyDeriv c τ := by
  simpa only [neg_one_smul] using dgPolyDeriv_smul (-1) c τ

/-- Subtracting coefficient vectors subtracts their local polynomials. -/
@[simp]
theorem dgPoly_sub (c d : Fin q → E) (τ : ℝ) :
    dgPoly (c - d) τ = dgPoly c τ - dgPoly d τ := by
  simp [dgPoly_apply, smul_sub, Finset.sum_sub_distrib]

/-- Subtracting coefficient vectors subtracts their derivative polynomials. -/
@[simp]
theorem dgPolyDeriv_sub (c d : Fin q → E) (τ : ℝ) :
    dgPolyDeriv (c - d) τ = dgPolyDeriv c τ - dgPolyDeriv d τ := by
  simp [dgPolyDeriv_apply, smul_sub, Finset.sum_sub_distrib]

/-- A finite sum of coefficient vectors gives the sum of their local polynomials. -/
@[simp]
theorem dgPoly_sum {ι : Type*} (s : Finset ι) (c : ι → Fin q → E) (τ : ℝ) :
    dgPoly (∑ j ∈ s, c j) τ = ∑ j ∈ s, dgPoly (c j) τ := by
  simp only [dgPoly_apply, Finset.sum_apply, Finset.smul_sum]
  exact Finset.sum_comm

/-- A finite sum of coefficient vectors gives the sum of their derivative polynomials. -/
@[simp]
theorem dgPolyDeriv_sum {ι : Type*} (s : Finset ι) (c : ι → Fin q → E) (τ : ℝ) :
    dgPolyDeriv (∑ j ∈ s, c j) τ = ∑ j ∈ s, dgPolyDeriv (c j) τ := by
  simp only [dgPolyDeriv_apply, Finset.sum_apply, Finset.smul_sum]
  exact Finset.sum_comm

/-- A one-coefficient DG polynomial is constant. -/
@[simp]
theorem dgPoly_fin_one (c : Fin 1 → E) (τ : ℝ) : dgPoly c τ = c 0 := by
  simp [dgPoly_apply]

/-- The derivative of a one-coefficient DG polynomial vanishes. -/
@[simp]
theorem dgPolyDeriv_fin_one (c : Fin 1 → E) (τ : ℝ) : dgPolyDeriv c τ = 0 := by
  simp [dgPolyDeriv_apply]

/-- A linear map acts on a local DG polynomial through its coefficients. -/
@[simp]
theorem map_dgPoly {F 𝓕 : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FunLike 𝓕 E F]
    [LinearMapClass 𝓕 ℝ E F] (B : 𝓕) (c : Fin q → E) (τ : ℝ) :
    B (dgPoly c τ) = dgPoly (fun i ↦ B (c i)) τ := by
  simp [dgPoly_apply]

/-- A linear map acts on the derivative of a local DG polynomial through its coefficients. -/
@[simp]
theorem map_dgPolyDeriv {F 𝓕 : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FunLike 𝓕 E F]
    [LinearMapClass 𝓕 ℝ E F] (B : 𝓕) (c : Fin q → E) (τ : ℝ) :
    B (dgPolyDeriv c τ) = dgPolyDeriv (fun i ↦ B (c i)) τ := by
  simp [dgPolyDeriv_apply]

/-- The embedding into the completion acts on a local DG polynomial through its coefficients. -/
@[simp, norm_cast]
theorem coe_dgPoly (c : Fin q → E) (τ : ℝ) :
    ((dgPoly c τ : E) : Completion E) = dgPoly (fun i ↦ (c i : Completion E)) τ :=
  map_dgPoly (Completion.toComplL : E →L[ℝ] Completion E) c τ

/-- The embedding into the completion acts on the derivative of a local DG polynomial through its
coefficients. -/
@[simp, norm_cast]
theorem coe_dgPolyDeriv (c : Fin q → E) (τ : ℝ) :
    ((dgPolyDeriv c τ : E) : Completion E) = dgPolyDeriv (fun i ↦ (c i : Completion E)) τ :=
  map_dgPolyDeriv (Completion.toComplL : E →L[ℝ] Completion E) c τ

/-- The derivative of a local DG polynomial is a local DG polynomial with the same degree
bound. -/
theorem exists_dgPoly_eq_dgPolyDeriv (c : Fin q → E) :
    ∃ d : Fin q → E, ∀ τ, dgPoly d τ = dgPolyDeriv c τ := by
  obtain _ | m := q
  · exact ⟨c, fun τ ↦ by simp [dgPoly_apply, dgPolyDeriv_apply]⟩
  · refine ⟨Fin.snoc (fun i : Fin m ↦ ((i : ℝ) + 1) • c i.succ) 0, fun τ ↦ ?_⟩
    rw [dgPoly_apply, dgPolyDeriv_apply, Fin.sum_univ_castSucc, Fin.sum_univ_succ]
    simp [smul_smul, mul_comm]

/-- The scalar polynomial of degree less than `q` with coefficients `c` evaluates to `dgPoly c`. -/
private theorem eval_degreeLTEquiv_symm (c : Fin q → ℝ) (t : ℝ) :
    ((degreeLTEquiv ℝ q).symm c : ℝ[X]).eval t = dgPoly c t := by
  rw [eval_eq_sum_degreeLTEquiv ((degreeLTEquiv ℝ q).symm c).property, dgPoly_apply]
  simp only [Subtype.coe_eta, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_comm]

/-- The monomial moments on `[0, 1]` determine a scalar polynomial of degree less than `q`. -/
private theorem eq_zero_of_forall_integral_pow_mul_dgPoly_eq_zero {q : ℕ} {c : Fin q → ℝ}
    (h : ∀ j : Fin q, ∫ t in (0 : ℝ)..1, t ^ (j : ℕ) * dgPoly c t = 0) : c = 0 := by
  let p : degreeLT ℝ q := (degreeLTEquiv ℝ q).symm c
  have hp (t : ℝ) : (p : ℝ[X]).eval t = dgPoly c t := eval_degreeLTEquiv_symm c t
  have hself : ∫ t in (0 : ℝ)..1, dgPoly c t * (p : ℝ[X]).eval t = 0 :=
    integral_mul_eval_eq_zero_of_moments (m := q)
      ((continuous_dgPoly c).intervalIntegrable 0 1)
      (fun i hi ↦ by simpa only [mul_comm] using h ⟨i, hi⟩) p.property
  have hp0 : (p : ℝ[X]) = 0 := by
    by_contra hne
    have hpos := integral_eval_mul_self_pos hne zero_lt_one
    simp only [hp] at hpos hself
    exact hpos.ne' hself
  exact (LinearEquiv.map_eq_zero_iff _).1 (Subtype.ext hp0 : p = 0)

/-- The coefficients of a local DG polynomial of degree less than `q` are bounded by its integral
norm on `[0, 1]`, with a constant that depends only on `q`. -/
theorem exists_norm_coeff_le_mul_integral_norm_dgPoly (q : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (c : Fin q → E)
      (i : Fin q), ‖c i‖ ≤ K * ∫ t in (0 : ℝ)..1, ‖dgPoly c t‖ := by
  -- The moment map is injective on a finite-dimensional space, so it is bounded below.
  let T : (Fin q → ℝ) →ₗ[ℝ] (Fin q → ℝ) := LinearMap.pi fun j ↦
    intervalIntegralMulEval ((continuous_pow (j : ℕ)).intervalIntegrable (μ := volume) 0 1) ∘ₗ
      (degreeLT ℝ q).subtype ∘ₗ (degreeLTEquiv ℝ q).symm.toLinearMap
  have hTapply (c : Fin q → ℝ) (j : Fin q) :
      T c j = ∫ t in (0 : ℝ)..1, t ^ (j : ℕ) * dgPoly c t := by
    simp only [T, LinearMap.pi_apply, LinearMap.comp_apply, Submodule.subtype_apply,
      LinearEquiv.coe_toLinearMap, intervalIntegralMulEval_apply, eval_degreeLTEquiv_symm]
  have hker : LinearMap.ker T = ⊥ := LinearMap.ker_eq_bot'.2 fun c hc ↦
    eq_zero_of_forall_integral_pow_mul_dgPoly_eq_zero fun j ↦
      (hTapply c j).symm.trans (congrFun hc j)
  obtain ⟨K, -, hK⟩ := T.exists_antilipschitzWith hker
  refine ⟨K, K.coe_nonneg, fun E _ _ c i ↦ ?_⟩
  obtain ⟨φ, hφ, hφi⟩ := exists_dual_vector'' ℝ (c i)
  have hbound (t : ℝ) : ‖dgPoly (fun i ↦ φ (c i)) t‖ ≤ ‖dgPoly c t‖ := by
    rw [← map_dgPoly φ]
    exact φ.le_of_opNorm_le_of_le hφ le_rfl |>.trans_eq (one_mul _)
  have hnonneg : 0 ≤ ∫ t in (0 : ℝ)..1, ‖dgPoly c t‖ :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ norm_nonneg _
  have hT : ‖T fun i ↦ φ (c i)‖ ≤ ∫ t in (0 : ℝ)..1, ‖dgPoly c t‖ := by
    refine (pi_norm_le_iff_of_nonneg hnonneg).2 fun j ↦ ?_
    rw [hTapply]
    refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one
      (.of_forall fun t ht ↦ ?_) (by apply Continuous.intervalIntegrable; fun_prop)
    rw [norm_mul, norm_pow, Real.norm_of_nonneg ht.1.le]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ ht.1.le ht.2)).trans (hbound t)
  calc ‖c i‖ = ‖φ (c i)‖ := by rw [hφi]; simp
    _ ≤ ‖fun i ↦ φ (c i)‖ := norm_le_pi_norm (fun i ↦ φ (c i)) i
    _ ≤ K * ‖T fun i ↦ φ (c i)‖ := by
      simpa using hK.le_mul_dist (fun i ↦ φ (c i)) 0
    _ ≤ _ := by gcongr

/-- On `[0, 1]` a local DG polynomial of degree less than `q` and its derivative are bounded by the
integral norm of the polynomial, with a constant that depends only on `q`. -/
theorem exists_norm_dgPoly_le_mul_integral_norm (q : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (c : Fin q → E),
      ∀ τ ∈ Set.Icc (0 : ℝ) 1, ‖dgPoly c τ‖ ≤ K * ∫ t in (0 : ℝ)..1, ‖dgPoly c t‖ ∧
        ‖dgPolyDeriv c τ‖ ≤ K * ∫ t in (0 : ℝ)..1, ‖dgPoly c t‖ := by
  obtain ⟨K, hK, h⟩ := exists_norm_coeff_le_mul_integral_norm_dgPoly q
  refine ⟨∑ i : Fin q, ((i : ℝ) + 1) * K, by positivity, fun E _ _ c τ hτ ↦ ?_⟩
  have hsum (a : Fin q → ℝ) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ (i : ℝ) + 1) :
      ‖∑ i, a i • c i‖ ≤ (∑ i : Fin q, ((i : ℝ) + 1) * K) * ∫ t in (0 : ℝ)..1, ‖dgPoly c t‖ := by
    rw [Finset.sum_mul]
    refine norm_sum_le_of_le _ fun i _ ↦ ?_
    rw [norm_smul, Real.norm_of_nonneg (ha i).1, mul_assoc]
    exact mul_le_mul (ha i).2 (h E c i) (norm_nonneg _) (by positivity)
  have hpow (n : ℕ) : 0 ≤ τ ^ n ∧ τ ^ n ≤ 1 := ⟨pow_nonneg hτ.1 n, pow_le_one₀ hτ.1 hτ.2⟩
  constructor
  · rw [dgPoly_apply]
    exact hsum _ fun i ↦ ⟨(hpow i).1, (hpow i).2.trans (by simp)⟩
  · rw [dgPolyDeriv_apply]
    refine hsum _ fun i ↦ ⟨mul_nonneg i.val.cast_nonneg (hpow _).1, ?_⟩
    exact (mul_le_of_le_one_right i.val.cast_nonneg (hpow _).2).trans (by simp)

/-- Coefficients obtained from a scalar polynomial produce that polynomial times a vector. -/
theorem dgPoly_coeff_smul {P : ℝ[X]} (hP : P.natDegree < q) (x : E) (τ : ℝ) :
    dgPoly (fun i : Fin q ↦ P.coeff i • x) τ = P.eval τ • x := by
  rw [P.eval_eq_sum_range' hP]
  simp only [dgPoly_apply, Finset.sum_smul, smul_smul, mul_comm]
  exact Fin.sum_univ_eq_sum_range (fun i ↦ (τ ^ i * P.coeff i) • x) q

/-- The derivative of a scalar polynomial times a vector is its scalar derivative times
that vector. -/
theorem dgPolyDeriv_coeff_smul {P : ℝ[X]} (hP : P.natDegree < q) (x : E) (τ : ℝ) :
    dgPolyDeriv (fun i : Fin q ↦ P.coeff i • x) τ = P.derivative.eval τ • x := by
  have h := hasDerivAt_dgPoly (fun i : Fin q ↦ P.coeff i • x) τ
  have heq : dgPoly (fun i : Fin q ↦ P.coeff i • x) = fun t ↦ P.eval t • x :=
    funext (dgPoly_coeff_smul hP x)
  rw [heq] at h
  exact h.unique ((P.hasDerivAt τ).smul_const x)

end Polynomial

section Step

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
  {A : S →L[ℝ] S} {k : ℝ} {g : ℝ → S} {U₀ : S} {q : ℕ} {c : Fin q → S}

/-- A DG step of degree less than `q` for `u' + A u = f`, of length `k` and starting from
`U₀`, rescaled to `[0, 1]`. The load `g` is the forcing in the rescaled variable, and the
equation is tested against every monomial of degree less than `q` and every spatial vector.
The degree bound is positive and all tested load moments are interval integrable. -/
def IsDGStep (A : S →L[ℝ] S) (k : ℝ) (g : ℝ → S) (U₀ : S) {q : ℕ}
    (c : Fin q → S) : Prop :=
  0 < q ∧
  (∀ (l : Fin q) (ψ : S), IntervalIntegrable (fun τ ↦ ⟪g τ, ψ⟫_ℝ * τ ^ (l : ℕ))
    volume 0 1) ∧
  ∀ (l : Fin q) (ψ : S),
    (∫ τ in (0 : ℝ)..1,
      (⟪dgPolyDeriv c τ, ψ⟫_ℝ + k * ⟪A (dgPoly c τ), ψ⟫_ℝ) * τ ^ (l : ℕ)) +
      (if (l : ℕ) = 0 then ⟪dgPoly c 0 - U₀, ψ⟫_ℝ else 0) =
    k * ∫ τ in (0 : ℝ)..1, ⟪g τ, ψ⟫_ℝ * τ ^ (l : ℕ)

/-- A DG step has positive degree bound, integrable load moments, and satisfies the tested
equation for every monomial and spatial vector. -/
theorem isDGStep_iff :
    IsDGStep A k g U₀ c ↔ 0 < q ∧
      (∀ (l : Fin q) (ψ : S), IntervalIntegrable (fun τ ↦ ⟪g τ, ψ⟫_ℝ * τ ^ (l : ℕ))
        volume 0 1) ∧
      ∀ (l : Fin q) (ψ : S),
        (∫ τ in (0 : ℝ)..1,
          (⟪dgPolyDeriv c τ, ψ⟫_ℝ + k * ⟪A (dgPoly c τ), ψ⟫_ℝ) * τ ^ (l : ℕ)) +
          (if (l : ℕ) = 0 then ⟪dgPoly c 0 - U₀, ψ⟫_ℝ else 0) =
        k * ∫ τ in (0 : ℝ)..1, ⟪g τ, ψ⟫_ℝ * τ ^ (l : ℕ) := (Iff.rfl)

/-- Zero coefficients solve the homogeneous DG step from zero. -/
theorem isDGStep_zero (A : S →L[ℝ] S) (k : ℝ) {q : ℕ} (hq : 0 < q) :
    IsDGStep A k 0 0 (0 : Fin q → S) := by
  rw [isDGStep_iff]
  exact ⟨hq, by simp, by simp⟩

/-- A scalar multiple of a DG step solves the step with scaled load and initial value. -/
theorem IsDGStep.smul (hc : IsDGStep A k g U₀ c) (r : ℝ) :
    IsDGStep A k (r • g) (r • U₀) (r • c) := by
  obtain ⟨hq, hg, hc⟩ := isDGStep_iff.1 hc
  refine isDGStep_iff.2 ⟨hq, ?_, ?_⟩
  · intro l ψ
    simpa only [Pi.smul_apply, real_inner_smul_left, mul_assoc] using (hg l ψ).const_mul r
  intro l ψ
  have heq := hc l ψ
  have hi (τ : ℝ) :
      (⟪dgPolyDeriv (r • c) τ, ψ⟫_ℝ + k * ⟪A (dgPoly (r • c) τ), ψ⟫_ℝ) *
          τ ^ (l : ℕ) =
        r * ((⟪dgPolyDeriv c τ, ψ⟫_ℝ + k * ⟪A (dgPoly c τ), ψ⟫_ℝ) * τ ^ (l : ℕ)) := by
    simp only [dgPolyDeriv_smul, dgPoly_smul, map_smul, real_inner_smul_left]
    ring
  rw [intervalIntegral.integral_congr (fun τ _ ↦ hi τ),
    intervalIntegral.integral_const_mul]
  simp only [Pi.smul_apply, dgPoly_smul, ← smul_sub, real_inner_smul_left]
  simp_rw [mul_assoc r, intervalIntegral.integral_const_mul]
  split_ifs at heq ⊢ <;> linear_combination r * heq

/-- Adding two DG steps adds their loads, initial values and coefficients. -/
theorem IsDGStep.add {g' : ℝ → S} {U₀' : S} {d : Fin q → S}
    (hc : IsDGStep A k g U₀ c) (hd : IsDGStep A k g' U₀' d) :
    IsDGStep A k (g + g') (U₀ + U₀') (c + d) := by
  obtain ⟨hq, hg, hc⟩ := isDGStep_iff.1 hc
  obtain ⟨_, hg', hd⟩ := isDGStep_iff.1 hd
  refine isDGStep_iff.2 ⟨hq, ?_, ?_⟩
  · intro l ψ
    simpa only [Pi.add_apply, inner_add_left, add_mul] using (hg l ψ).add (hg' l ψ)
  intro l ψ
  have hint (b : Fin q → S) : IntervalIntegrable
      (fun τ ↦ (⟪dgPolyDeriv b τ, ψ⟫_ℝ + k * ⟪A (dgPoly b τ), ψ⟫_ℝ) * τ ^ (l : ℕ))
      volume 0 1 := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hi (τ : ℝ) :
      (⟪dgPolyDeriv (c + d) τ, ψ⟫_ℝ + k * ⟪A (dgPoly (c + d) τ), ψ⟫_ℝ) *
          τ ^ (l : ℕ) =
        (⟪dgPolyDeriv c τ, ψ⟫_ℝ + k * ⟪A (dgPoly c τ), ψ⟫_ℝ) * τ ^ (l : ℕ) +
        (⟪dgPolyDeriv d τ, ψ⟫_ℝ + k * ⟪A (dgPoly d τ), ψ⟫_ℝ) * τ ^ (l : ℕ) := by
    simp only [dgPolyDeriv_add, dgPoly_add, map_add, inner_add_left]
    ring
  rw [intervalIntegral.integral_congr (fun τ _ ↦ hi τ),
    intervalIntegral.integral_add (hint c) (hint d)]
  simp only [dgPoly_add, add_sub_add_comm, inner_add_left, Pi.add_apply, add_mul]
  rw [intervalIntegral.integral_add (hg l ψ) (hg' l ψ)]
  have hc' := hc l ψ
  have hd' := hd l ψ
  simp only [add_mul] at hc' hd'
  split_ifs at hc' hd' ⊢ <;> linear_combination hc' + hd'

/-- Negating a DG step negates its load, initial value and coefficients. -/
theorem IsDGStep.neg (hc : IsDGStep A k g U₀ c) :
    IsDGStep A k (-g) (-U₀) (-c) := by
  simpa only [neg_one_smul] using hc.smul (-1)

/-- Subtracting two DG steps subtracts their loads, initial values and coefficients. -/
theorem IsDGStep.sub {g' : ℝ → S} {U₀' : S} {d : Fin q → S}
    (hc : IsDGStep A k g U₀ c) (hd : IsDGStep A k g' U₀' d) :
    IsDGStep A k (g - g') (U₀ - U₀') (c - d) := by
  simpa only [sub_eq_add_neg] using hc.add hd.neg

/-- On an eigenvector, a scalar homogeneous DG step gives an operator-valued DG step. -/
theorem isDGStep_of_isDGHeatStep (A : S →L[ℝ] S) {lam : ℝ} {x : S}
    (hx : A x = lam • x) {k : ℝ} {q : ℕ} {P : ℝ[X]}
    (hP : IsDGHeatStep q (k * lam) P) :
    IsDGStep A k 0 x (fun i : Fin q ↦ P.coeff i • x) := by
  obtain ⟨hdeg, hstep⟩ := isDGHeatStep_iff.1 hP
  refine isDGStep_iff.2 ⟨lt_of_le_of_lt (Nat.zero_le _) hdeg, by simp, ?_⟩
  intro l ψ
  have hl : (Polynomial.X ^ (l : ℕ) : ℝ[X]).natDegree < q := by
    simp
  have h := hstep (Polynomial.X ^ (l : ℕ)) hl
  simp only [Polynomial.eval_pow, Polynomial.eval_X] at h
  have hi (τ : ℝ) :
      (⟪dgPolyDeriv (fun i : Fin q ↦ P.coeff i • x) τ, ψ⟫_ℝ +
        k * ⟪A (dgPoly (fun i : Fin q ↦ P.coeff i • x) τ), ψ⟫_ℝ) * τ ^ (l : ℕ) =
      ((P.derivative.eval τ + (k * lam) * P.eval τ) * τ ^ (l : ℕ)) * ⟪x, ψ⟫_ℝ := by
    rw [dgPolyDeriv_coeff_smul hdeg, dgPoly_coeff_smul hdeg, map_smul, hx]
    simp only [real_inner_smul_left]
    ring
  rw [intervalIntegral.integral_congr (fun τ _ ↦ hi τ),
    intervalIntegral.integral_mul_const, dgPoly_coeff_smul hdeg]
  simp only [Pi.zero_apply, inner_zero_left, zero_mul, intervalIntegral.integral_zero, mul_zero]
  have hj : P.eval 0 • x - x = (P.eval 0 - 1) • x := by
    rw [sub_smul, one_smul]
  rw [hj, real_inner_smul_left]
  by_cases hl0 : (l : ℕ) = 0
  · simp only [hl0, pow_zero, mul_one, ite_true] at h ⊢
    linear_combination ⟪x, ψ⟫_ℝ * h
  · simp only [hl0, ite_false, zero_pow hl0, mul_zero, add_zero] at h ⊢
    rw [h, zero_mul]

/-- A DG step depends only on the values of the load on the rescaled time interval. -/
theorem IsDGStep.congr_load (hc : IsDGStep A k g U₀ c) {g' : ℝ → S}
    (h : ∀ τ ∈ Set.Icc (0 : ℝ) 1, g τ = g' τ) : IsDGStep A k g' U₀ c := by
  obtain ⟨hq, hg, heq⟩ := isDGStep_iff.1 hc
  have h' (l : Fin q) (ψ : S) : Set.EqOn (fun τ ↦ ⟪g τ, ψ⟫_ℝ * τ ^ (l : ℕ))
      (fun τ ↦ ⟪g' τ, ψ⟫_ℝ * τ ^ (l : ℕ)) (Set.uIcc 0 1) := fun τ hτ ↦ by
    rw [Set.uIcc_of_le zero_le_one] at hτ
    simp only [h τ hτ]
  refine isDGStep_iff.2 ⟨hq, fun l ψ ↦ ?_, fun l ψ ↦ ?_⟩
  · exact (hg l ψ).congr fun τ hτ ↦ h' l ψ (Set.uIoc_subset_uIcc hτ)
  · rw [heq l ψ, intervalIntegral.integral_congr (h' l ψ)]

/-- A local polynomial that solves `u' + k A u = k g` on the rescaled time interval `[0, 1]` is a
DG step with load `g` from its own initial value, if the degree bound is positive and the tested
moments of `g` are integrable. -/
theorem isDGStep_of_forall_dgPolyDeriv_add_eq (hq : 0 < q)
    (hg : ∀ (l : Fin q) (ψ : S), IntervalIntegrable (fun τ ↦ ⟪g τ, ψ⟫_ℝ * τ ^ (l : ℕ)) volume 0 1)
    (h : ∀ τ ∈ Set.Icc (0 : ℝ) 1, dgPolyDeriv c τ + k • A (dgPoly c τ) = k • g τ) :
    IsDGStep A k g (dgPoly c 0) c := by
  refine isDGStep_iff.2 ⟨hq, hg, fun l ψ ↦ ?_⟩
  rw [sub_self, inner_zero_left, ite_self, add_zero, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
  rw [Set.uIcc_of_le zero_le_one] at hτ
  simp only [← real_inner_smul_left, ← inner_add_left, h τ hτ, ← mul_assoc]

/-- A continuous linear map from a complete trial space that intertwines the spatial operators
maps DG steps to DG steps. -/
theorem IsDGStep.map [CompleteSpace S] {S' : Type*} [NormedAddCommGroup S']
    [InnerProductSpace ℝ S'] {A' : S' →L[ℝ] S'} (hc : IsDGStep A k g U₀ c)
    (B : S →L[ℝ] S') (hB : ∀ x, B (A x) = A' (B x)) :
    IsDGStep A' k (fun τ ↦ B (g τ)) (B U₀) (fun i ↦ B (c i)) := by
  obtain ⟨hq, hg, heq⟩ := isDGStep_iff.1 hc
  -- Testing the image with `ψ` is testing the original step with `ψ' = B† ψ`.
  let ψ' (ψ : S') : S := (InnerProductSpace.toDual ℝ S).symm ((innerSL ℝ ψ).comp B)
  have hadj (x : S) (ψ : S') : ⟪B x, ψ⟫_ℝ = ⟪x, ψ' ψ⟫_ℝ := by
    rw [real_inner_comm, real_inner_comm _ x, InnerProductSpace.toDual_symm_apply]
    simp
  refine isDGStep_iff.2 ⟨hq, fun l ψ ↦ ?_, fun l ψ ↦ ?_⟩
  · simp only [hadj]
    exact hg l (ψ' ψ)
  · have hderiv (τ : ℝ) :
        ⟪dgPolyDeriv (fun i ↦ B (c i)) τ, ψ⟫_ℝ = ⟪dgPolyDeriv c τ, ψ' ψ⟫_ℝ := by
      rw [← map_dgPolyDeriv B, hadj]
    have hpoly (τ : ℝ) :
        ⟪A' (dgPoly (fun i ↦ B (c i)) τ), ψ⟫_ℝ = ⟪A (dgPoly c τ), ψ' ψ⟫_ℝ := by
      rw [← map_dgPoly B, ← hB, hadj]
    have hjump : ⟪dgPoly (fun i ↦ B (c i)) 0 - B U₀, ψ⟫_ℝ = ⟪dgPoly c 0 - U₀, ψ' ψ⟫_ℝ := by
      rw [← map_dgPoly B, ← map_sub, hadj]
    simp only [hderiv, hpoly, hjump, hadj]
    exact heq l (ψ' ψ)

/-- A DG step with integrable load is a DG step in the completion of the trial space. -/
theorem IsDGStep.completion (hc : IsDGStep A k g U₀ c) (hg : IntervalIntegrable g volume 0 1) :
    IsDGStep A.completion k (fun τ ↦ (g τ : Completion S)) U₀ fun i ↦ (c i : Completion S) := by
  obtain ⟨hq, -, heq⟩ := isDGStep_iff.1 hc
  have hg' : IntervalIntegrable (fun τ ↦ (g τ : Completion S)) volume 0 1 :=
    ⟨(Completion.toComplL : S →L[ℝ] Completion S).integrable_comp hg.1,
      (Completion.toComplL : S →L[ℝ] Completion S).integrable_comp hg.2⟩
  -- The load moments are pairings with a vector, hence continuous in the test vector.
  have hmoment (l : Fin q) (ψ : Completion S) :
      ∫ τ in (0 : ℝ)..1, ⟪(g τ : Completion S), ψ⟫_ℝ * τ ^ (l : ℕ) =
        ⟪∫ τ in (0 : ℝ)..1, τ ^ (l : ℕ) • (g τ : Completion S), ψ⟫_ℝ := by
    have h := (innerSL ℝ ψ).intervalIntegral_comp_comm
      (hg'.continuousOn_smul (f := fun τ : ℝ ↦ τ ^ (l : ℕ)) (by fun_prop))
    simp only [innerSL_apply_apply, real_inner_comm _ ψ, real_inner_smul_left] at h
    simpa only [mul_comm] using h
  refine isDGStep_iff.2 ⟨hq, fun l ψ ↦ ?_, fun l ψ ↦ ?_⟩
  · have hi : IntervalIntegrable (fun τ ↦ ⟪(g τ : Completion S), ψ⟫_ℝ) volume 0 1 :=
      ⟨hg'.1.inner_const ψ, hg'.2.inner_const ψ⟩
    exact hi.mul_continuousOn (by fun_prop)
  induction ψ using Completion.induction_on with
  | hp =>
    simp only [hmoment]
    refine isClosed_eq (.add ?_ (by split_ifs <;> fun_prop)) (by fun_prop)
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    fun_prop
  | ih ψ =>
    simpa only [← coe_dgPoly, ← coe_dgPolyDeriv, ContinuousLinearMap.completion_apply_coe,
      ← Completion.coe_sub, Completion.inner_coe] using heq l ψ

/-- The equation of a DG step tested against a vector-valued polynomial of the same degree
bound. -/
theorem IsDGStep.integral_inner_dgPoly (hc : IsDGStep A k g U₀ c) (d : Fin q → S) :
    (∫ τ in (0 : ℝ)..1, ⟪dgPolyDeriv c τ + k • A (dgPoly c τ), dgPoly d τ⟫_ℝ) +
        ⟪dgPoly c 0 - U₀, dgPoly d 0⟫_ℝ =
      ∫ τ in (0 : ℝ)..1, ⟪k • g τ, dgPoly d τ⟫_ℝ := by
  obtain ⟨_, hg, heq⟩ := isDGStep_iff.1 hc
  have hexp (v : S) (τ : ℝ) :
      ⟪v, dgPoly d τ⟫_ℝ = ∑ l : Fin q, ⟪v, d l⟫_ℝ * τ ^ (l : ℕ) := by
    simp only [dgPoly_apply, inner_sum, real_inner_smul_right, mul_comm]
  have hzero : ⟪dgPoly c 0 - U₀, dgPoly d 0⟫_ℝ =
      ∑ l : Fin q, if (l : ℕ) = 0 then ⟪dgPoly c 0 - U₀, d l⟫_ℝ else 0 := by
    rw [hexp]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    split_ifs with hl <;> simp [hl]
  rw [hzero]
  simp only [hexp]
  rw [intervalIntegral.integral_finsetSum fun l _ ↦ by
      apply Continuous.intervalIntegrable
      fun_prop,
    intervalIntegral.integral_finsetSum fun l _ ↦ by
      simpa only [real_inner_smul_left, mul_assoc] using (hg l (d l)).const_mul k,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simpa only [inner_add_left, real_inner_smul_left, mul_assoc,
    intervalIntegral.integral_const_mul] using heq l (d l)

/-- A DG equation tested in a left eigenmode of the spatial operator gives the scalar
upwind form, with arbitrary scalar polynomial tests of degree less than `q`. -/
theorem IsDGStep.dgHeatForm_inner (hc : IsDGStep A k g U₀ c) {ψ : S} {lam : ℝ}
    (hmode : ∀ y, ⟪ψ, A y⟫_ℝ = lam * ⟪ψ, y⟫_ℝ)
    {p : ℝ[X]} (hp : p ∈ degreeLT ℝ q) :
    dgHeatForm (k * lam) ((degreeLTEquiv ℝ q).symm (fun i ↦ ⟪ψ, c i⟫_ℝ) : ℝ[X]) p =
      k * (∫ t in (0 : ℝ)..1, ⟪ψ, g t⟫_ℝ * p.eval t) + ⟪ψ, U₀⟫_ℝ * p.eval 0 := by
  obtain ⟨hq, hg, heq⟩ := isDGStep_iff.1 hc
  have hload : IntervalIntegrable (fun t ↦ ⟪ψ, g t⟫_ℝ) volume 0 1 := by
    simpa only [Fin.val_mk, pow_zero, mul_one, real_inner_comm ψ] using hg ⟨0, hq⟩ ψ
  let P : degreeLT ℝ q := (degreeLTEquiv ℝ q).symm (fun i ↦ ⟪ψ, c i⟫_ℝ)
  have hEval (t : ℝ) : (P : ℝ[X]).eval t = ⟪ψ, dgPoly c t⟫_ℝ := by
    simpa only [innerSL_apply_apply] using
      (eval_degreeLTEquiv_symm _ t).trans (map_dgPoly (innerSL ℝ ψ) c t).symm
  have hDeriv (t : ℝ) : (P : ℝ[X]).derivative.eval t = ⟪ψ, dgPolyDeriv c t⟫_ℝ := by
    have hd := (P : ℝ[X]).hasDerivAt t
    rw [funext hEval] at hd
    simpa only [Function.comp_def, innerSL_apply_apply] using
      hd.unique ((innerSL ℝ ψ).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_dgPoly c t))
  let B : ℝ[X] →ₗ[ℝ] ℝ := dgHeatForm (k * lam) P -
    k • intervalIntegralMulEval hload - ⟪ψ, U₀⟫_ℝ • leval 0
  have hB := (LinearMap.forall_mem_degreeLT_map_eq_zero_iff B).2 (fun i hi ↦ by
    have h :
        (∫ t in (0 : ℝ)..1, ((P : ℝ[X]).derivative.eval t + (k * lam) * (P : ℝ[X]).eval t) *
          t ^ i) + (if i = 0 then (P : ℝ[X]).eval 0 - ⟪ψ, U₀⟫_ℝ else 0) =
        k * ∫ t in (0 : ℝ)..1, ⟪ψ, g t⟫_ℝ * t ^ i := by
      simpa only [hEval, hDeriv, Fin.val_mk, real_inner_comm ψ, inner_sub_right, hmode, ← mul_assoc]
        using heq ⟨i, hi⟩ ψ
    simp only [B, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, dgHeatForm_apply,
      eval_pow, eval_X, intervalIntegralMulEval_apply, leval_apply]
    by_cases h0 : i = 0
    · simp only [h0, pow_zero, mul_one, ite_true] at h ⊢
      linear_combination h
    · simp only [h0, ite_false, zero_pow h0, mul_zero, add_zero, sub_zero] at h ⊢
      linear_combination h)
  have h := hB p hp
  simp only [B, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
    intervalIntegralMulEval_apply, leval_apply] at h
  linear_combination h

end Step

section MomentMap

variable {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
  {A : S →L[ℝ] S} {k : ℝ} {q : ℕ}

/-- The polynomial residual of a DG step, weighted by the test monomial, is integrable. -/
theorem intervalIntegrable_pow_smul_dgPolyDeriv_add_smul_dgPoly (A : S →L[ℝ] S) (k : ℝ)
    (c : Fin q → S) (l : Fin q) :
    IntervalIntegrable (fun τ ↦ τ ^ (l : ℕ) • (dgPolyDeriv c τ + k • A (dgPoly c τ)))
      volume 0 1 :=
  (by fun_prop : Continuous fun τ ↦
    τ ^ (l : ℕ) • (dgPolyDeriv c τ + k • A (dgPoly c τ))).intervalIntegrable 0 1

/-- The DG moment operator integrates the scalar polynomial weights coefficientwise, so it
is defined on any normed trial space. The constant test monomial also contributes the
left-endpoint value. -/
def dgStepMap (A : S →L[ℝ] S) (k : ℝ) (q : ℕ) :
    (Fin q → S) →ₗ[ℝ] (Fin q → S) where
  toFun c l := (∑ i : Fin q, (
    (∫ τ in (0 : ℝ)..1, τ ^ (l : ℕ) * ((i : ℕ) * τ ^ ((i : ℕ) - 1))) • c i +
    (∫ τ in (0 : ℝ)..1, τ ^ (l : ℕ) * (k * τ ^ (i : ℕ))) • A (c i))) +
      if (l : ℕ) = 0 then dgPoly c 0 else 0
  map_add' c d := by
    ext l
    simp only [Pi.add_apply, dgPoly_add, map_add, smul_add,
      add_add_add_comm, Finset.sum_add_distrib]
    split_ifs <;> abel
  map_smul' r c := by
    ext l
    simp only [Pi.smul_apply, RingHom.id_apply, dgPoly_smul, map_smul,
      smul_add, Finset.smul_sum]
    split_ifs <;> simp [smul_comm _ r]

/-- The moment against a test monomial is a finite sum of the derivative and operator
contributions, with the scalar weight for each coefficient integrated separately. -/
theorem dgStepMap_apply_eq_sum (c : Fin q → S) (l : Fin q) :
    dgStepMap A k q c l = (∑ i : Fin q, (
      (∫ τ in (0 : ℝ)..1, τ ^ (l : ℕ) * ((i : ℕ) * τ ^ ((i : ℕ) - 1))) • c i +
      (∫ τ in (0 : ℝ)..1, τ ^ (l : ℕ) * (k * τ ^ (i : ℕ))) • A (c i))) +
        if (l : ℕ) = 0 then dgPoly c 0 else 0 := (rfl)

/-- In a complete trial space, the DG moment is the vector integral of the weighted
polynomial residual, plus the left-endpoint contribution for the constant monomial. -/
@[simp]
theorem dgStepMap_apply [CompleteSpace S] (c : Fin q → S) (l : Fin q) :
    dgStepMap A k q c l =
      (∫ τ in (0 : ℝ)..1, τ ^ (l : ℕ) • (dgPolyDeriv c τ + k • A (dgPoly c τ))) +
        if (l : ℕ) = 0 then dgPoly c 0 else 0 := by
  rw [dgStepMap_apply_eq_sum]
  congr 1
  symm
  simp_rw [dgPolyDeriv_apply, dgPoly_apply, map_sum, map_smul, smul_add, Finset.smul_sum,
    smul_smul, ← Finset.sum_add_distrib]
  rw [intervalIntegral.integral_finsetSum (fun i _ ↦
    Continuous.intervalIntegrable (by fun_prop) 0 1)]
  apply Finset.sum_congr rfl
  intro i _
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) 0 1)
    (Continuous.intervalIntegrable (by fun_prop) 0 1)]
  simp only [intervalIntegral.integral_smul_const]

end MomentMap

section Solvability

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
  {A : S →L[ℝ] S} {k : ℝ} {q : ℕ}

/-- For a positive degree bound and integrable forcing, the DG step equation is equivalent
to the vector moment system. -/
theorem isDGStep_iff_dgStepMap [CompleteSpace S] {g : ℝ → S}
    (hg : IntervalIntegrable g volume 0 1) (hq : 0 < q) (U₀ : S) (c : Fin q → S) :
    IsDGStep A k g U₀ c ↔
      dgStepMap A k q c = fun l : Fin q ↦
        k • (∫ τ in (0 : ℝ)..1, τ ^ (l : ℕ) • g τ) +
          if (l : ℕ) = 0 then U₀ else 0 := by
  have hload (l : Fin q) : IntervalIntegrable (fun τ ↦ τ ^ (l : ℕ) • g τ) volume 0 1 :=
    hg.continuousOn_smul (by fun_prop)
  have htest (l : Fin q) (ψ : S) :
      ⟪dgStepMap A k q c l, ψ⟫_ℝ =
        ⟪k • (∫ τ in (0 : ℝ)..1, τ ^ (l : ℕ) • g τ) +
          (if (l : ℕ) = 0 then U₀ else 0), ψ⟫_ℝ ↔
      (∫ τ in (0 : ℝ)..1,
        (⟪dgPolyDeriv c τ, ψ⟫_ℝ + k * ⟪A (dgPoly c τ), ψ⟫_ℝ) * τ ^ (l : ℕ)) +
        (if (l : ℕ) = 0 then ⟪dgPoly c 0 - U₀, ψ⟫_ℝ else 0) =
          k * ∫ τ in (0 : ℝ)..1, ⟪g τ, ψ⟫_ℝ * τ ^ (l : ℕ) := by
    rw [dgStepMap_apply, inner_add_left, inner_add_left, real_inner_smul_left]
    have hres := (innerSL ℝ ψ).intervalIntegral_comp_comm
      (intervalIntegrable_pow_smul_dgPolyDeriv_add_smul_dgPoly A k c l)
    have hfor := (innerSL ℝ ψ).intervalIntegral_comp_comm (hload l)
    simp only [innerSL_apply_apply, real_inner_comm _ ψ, inner_add_left,
      real_inner_smul_left] at hres hfor
    simp_rw [mul_comm (_ ^ (l : ℕ))] at hres hfor
    rw [← hres, ← hfor]
    split_ifs <;> simp only [inner_sub_left, inner_zero_left, add_zero]
    constructor <;> (intro h; linarith)
  rw [isDGStep_iff]
  constructor
  · rintro ⟨_, _, h⟩
    funext l
    exact ext_inner_right ℝ fun ψ ↦ (htest l ψ).2 (h l ψ)
  · intro h
    refine ⟨hq, ?_, fun l ψ ↦ (htest l ψ).1 (congrArg (fun f ↦ ⟪f l, ψ⟫_ℝ) h)⟩
    intro l ψ
    have hi : IntervalIntegrable (fun τ ↦ ⟪g τ, ψ⟫_ℝ) volume 0 1 :=
      ⟨hg.1.inner_const ψ, hg.2.inner_const ψ⟩
    exact hi.mul_continuousOn (by fun_prop)

/-- With one coefficient, the DG step is the backward Euler equation with the averaged load. -/
theorem isDGStep_one_iff [CompleteSpace S] {g : ℝ → S} {U₀ : S} {c : Fin 1 → S}
    (hg : IntervalIntegrable g volume 0 1) :
    IsDGStep A k g U₀ c ↔
      c 0 - U₀ + k • A (c 0) = k • ∫ τ in (0 : ℝ)..1, g τ := by
  rw [isDGStep_iff_dgStepMap hg (by decide) U₀ c, funext_iff, Fin.forall_fin_one]
  simp only [Fin.isValue, dgStepMap_apply, Fin.val_eq_zero, pow_zero, dgPolyDeriv_fin_one,
    dgPoly_fin_one, zero_add, one_smul, intervalIntegral.integral_smul,
    intervalIntegral.integral_const, sub_zero, reduceIte]
  rw [← sub_eq_iff_eq_add]
  abel_nf

/-- The inner product of a DG polynomial with a fixed vector is the scalar polynomial
whose coefficients are the corresponding inner products. -/
theorem dgPoly_inner_eq_eval (c : Fin q → S) (ψ : S) (τ : ℝ) :
    ⟪dgPoly c τ, ψ⟫_ℝ =
      ((degreeLTEquiv ℝ q).symm (fun i ↦ ⟪c i, ψ⟫_ℝ) : ℝ[X]).eval τ := by
  rw [eval_eq_sum_degreeLTEquiv (Subtype.prop _), dgPoly_apply, sum_inner,
    LinearEquiv.apply_symm_apply]
  simp only [real_inner_smul_left, mul_comm]

/-- The derivative of the scalar polynomial obtained by taking inner products of DG
coefficients evaluates to the inner product of the DG derivative with the fixed vector. -/
theorem dgPolyDeriv_inner_eq_eval (c : Fin q → S) (ψ : S) (τ : ℝ) :
    ⟪dgPolyDeriv c τ, ψ⟫_ℝ =
      ((degreeLTEquiv ℝ q).symm (fun i ↦ ⟪c i, ψ⟫_ℝ) : ℝ[X]).derivative.eval τ := by
  have hi := (innerSL ℝ ψ).hasFDerivAt.comp_hasDerivAt τ (hasDerivAt_dgPoly c τ)
  simp only [Function.comp_def, innerSL_apply_apply, real_inner_comm _ ψ] at hi
  rw [funext (dgPoly_inner_eq_eval c ψ)] at hi
  exact hi.unique (Polynomial.hasDerivAt _ _)

/-- A homogeneous DG step from zero has zero component along every eigenvector of the
symmetric operator whose eigenvalue multiplied by the step length is nonnegative. -/
theorem IsDGStep.inner_coeff_eq_zero_of_eigenvector {c : Fin q → S}
    (hc : IsDGStep A k 0 0 c) (hA : (A : S →ₗ[ℝ] S).IsSymmetric)
    {lam : ℝ} {ψ : S} (hψ : A ψ = lam • ψ) (hz : 0 ≤ k * lam) (i : Fin q) :
    ⟪c i, ψ⟫_ℝ = 0 := by
  obtain ⟨hq, _, heq⟩ := isDGStep_iff.1 hc
  let P : degreeLT ℝ q := (degreeLTEquiv ℝ q).symm (fun j ↦ ⟪c j, ψ⟫_ℝ)
  have hdeg : (P : ℝ[X]).natDegree < q := by
    rcases eq_or_ne (P : ℝ[X]) 0 with hp | hp
    · simpa [hp] using hq
    · exact (natDegree_lt_iff_degree_lt hp).2 (mem_degreeLT.mp P.property)
  have hzero : (P : ℝ[X]) = 0 := by
    apply eq_zero_of_forall_dgHeatForm_eq_zero hz hdeg
    suffices h : ∀ p ∈ degreeLT ℝ q, dgHeatForm (k * lam) P p = 0 by
      exact fun p hp ↦ h p (mem_degreeLT.mpr
        (degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hp)))
    rw [LinearMap.forall_mem_degreeLT_map_eq_zero_iff]
    intro l hlq
    have h := heq ⟨l, hlq⟩ ψ
    simp only [Pi.zero_apply, inner_zero_left, zero_mul, intervalIntegral.integral_zero,
      mul_zero, sub_zero] at h
    simp only [dgHeatForm_apply, eval_pow, eval_X]
    have hdiag (x : S) : ⟪A x, ψ⟫_ℝ = lam * ⟪x, ψ⟫_ℝ := by
      rw [hA.apply_clm, hψ, real_inner_smul_right]
    simp only [hdiag, dgPoly_inner_eq_eval, dgPolyDeriv_inner_eq_eval] at h
    by_cases hl : l = 0
    · simpa [P, hl, mul_assoc] using h
    · simpa [P, hl, zero_pow hl, mul_assoc] using h
  have hP0 : P = 0 := Subtype.ext hzero
  have hp : degreeLTEquiv ℝ q P = 0 := by rw [hP0, map_zero]
  simpa only [P, LinearEquiv.apply_symm_apply, Pi.zero_apply] using congrFun hp i

/-- The DG moment operator on a finite-dimensional real inner product space is bijective
for a symmetric positive semidefinite operator and nonnegative step length. -/
theorem dgStepMap_bijective [FiniteDimensional ℝ S]
    (hA : (A : S →ₗ[ℝ] S).IsSymmetric) (hpos : ∀ x, 0 ≤ ⟪A x, x⟫_ℝ)
    (hk : 0 ≤ k) :
    Function.Bijective (dgStepMap A k q) := by
  suffices hinj : Function.Injective (dgStepMap A k q) from
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).1 hinj⟩
  by_cases hq : 0 < q
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc
    have hs : IsDGStep A k 0 0 c :=
      (isDGStep_iff_dgStepMap (g := 0) IntervalIntegrable.zero hq 0 c).2 (by
        rw [hc]
        funext l
        simp)
    funext i
    apply InnerProductSpace.ext_inner_right_basis (hA.eigenvectorBasis rfl).toBasis
    intro j
    simp only [Pi.zero_apply, inner_zero_left, OrthonormalBasis.coe_toBasis]
    have hnonneg := eigenvalue_nonneg_of_nonneg
      (hA.hasEigenvalue_eigenvalues rfl j)
      (fun x ↦ by
        simpa only [RCLike.re_to_real, ContinuousLinearMap.coe_coe, real_inner_comm x] using hpos x)
    exact hs.inner_coeff_eq_zero_of_eigenvector hA (hA.apply_eigenvectorBasis rfl j)
      (mul_nonneg hk hnonneg) i
  · have hq0 : q = 0 := by omega
    subst q
    exact Function.injective_of_subsingleton _

/-- A DG time step of positive degree bound has a unique coefficient vector for a symmetric
positive semidefinite operator on a finite-dimensional real inner product space, a nonnegative
step length, and interval-integrable forcing. -/
theorem existsUnique_isDGStep [FiniteDimensional ℝ S]
    (A : S →L[ℝ] S) (hA : (A : S →ₗ[ℝ] S).IsSymmetric)
    (hpos : ∀ x, 0 ≤ ⟪A x, x⟫_ℝ) (hk : 0 ≤ k) {g : ℝ → S}
    (hg : IntervalIntegrable g volume 0 1) (U₀ : S) (hq : 0 < q) :
    ∃! c : Fin q → S, IsDGStep A k g U₀ c := by
  obtain ⟨hinj, hsurj⟩ := dgStepMap_bijective (q := q) hA hpos hk
  obtain ⟨c, hc⟩ := hsurj (fun l : Fin q ↦ k • (∫ τ in (0 : ℝ)..1, τ ^ (l : ℕ) • g τ) +
    if (l : ℕ) = 0 then U₀ else 0)
  exact ⟨c, (isDGStep_iff_dgStepMap hg hq U₀ c).2 hc, fun d hd ↦
    hinj (((isDGStep_iff_dgStepMap hg hq U₀ d).1 hd).trans hc.symm)⟩

end Solvability

section Nodal

variable {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] {q : ℕ}

/-- Nodal values of DG coefficients: the initial value at zero, and each local polynomial's
right endpoint thereafter. -/
def dgNodal (v : S) (c : ℕ → Fin q → S) : ℕ → S
  | 0 => v
  | n + 1 => dgPoly (c n) 1

/-- The initial DG node is the prescribed initial value. -/
@[simp]
theorem dgNodal_zero (v : S) (c : ℕ → Fin q → S) : dgNodal v c 0 = v := (rfl)

/-- Each positive DG node is the right endpoint of the preceding polynomial. -/
@[simp]
theorem dgNodal_succ (v : S) (c : ℕ → Fin q → S) (n : ℕ) :
    dgNodal v c (n + 1) = dgPoly (c n) 1 := (rfl)

/-- Iterating the same scalar step along a vector multiplies its nodal value by `P(1)`
at each step. -/
theorem dgNodal_coeff_smul {P : ℝ[X]} (hP : P.natDegree < q) (x : S) (n : ℕ) :
    dgNodal x (fun n (i : Fin q) ↦ P.eval 1 ^ n • (P.coeff i • x)) n =
      P.eval 1 ^ n • x := by
  cases n with
  | zero => simp
  | succ n =>
    rw [dgNodal_succ]
    have hc : (fun i : Fin q ↦ P.eval 1 ^ n • (P.coeff i • x)) =
        P.eval 1 ^ n • (fun i : Fin q ↦ P.coeff i • x) := rfl
    rw [hc, dgPoly_smul, dgPoly_coeff_smul hP, smul_smul, pow_succ]

end Nodal

section Solution

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {q : ℕ}

/-- A DG solution on uniform time steps, with initial value `v` and physical-time forcing `f`. -/
def IsDGSolution (A : S →L[ℝ] S) (k : ℝ) (f : ℝ → S) (v : S)
    {q : ℕ} (c : ℕ → Fin q → S) : Prop :=
  ∀ n : ℕ, IsDGStep A k (fun τ ↦ f ((n + τ) * k)) (dgNodal v c n) (c n)

/-- A DG solution satisfies the local step equation on every time interval. -/
theorem isDGSolution_iff {A : S →L[ℝ] S} {k : ℝ} {f : ℝ → S} {v : S}
    {c : ℕ → Fin q → S} :
    IsDGSolution A k f v c ↔
      ∀ n : ℕ, IsDGStep A k (fun τ ↦ f ((n + τ) * k)) (dgNodal v c n) (c n) := (Iff.rfl)

/-- Iterating a scalar DG heat step on an eigenvector solves the homogeneous operator problem. -/
theorem isDGSolution_of_isDGHeatStep (A : S →L[ℝ] S) {lam : ℝ} {x : S}
    (hx : A x = lam • x) {k : ℝ} {P : ℝ[X]} (hP : IsDGHeatStep q (k * lam) P) :
    IsDGSolution A k 0 x (fun n (i : Fin q) ↦ P.eval 1 ^ n • (P.coeff i • x)) := by
  rw [isDGSolution_iff]
  intro n
  have h := (isDGStep_of_isDGHeatStep A hx hP).smul (P.eval 1 ^ n)
  simpa only [Pi.smul_def, smul_zero, dgNodal_coeff_smul (isDGHeatStep_iff.1 hP).1,
    Pi.zero_def] using h

end Solution

end TauCeti
