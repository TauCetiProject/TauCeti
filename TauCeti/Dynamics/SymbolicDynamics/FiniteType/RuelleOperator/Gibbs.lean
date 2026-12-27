/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.SymbolicDynamics.FiniteType.Cylinder
public import TauCeti.Dynamics.SymbolicDynamics.FiniteType.RuelleOperator.Eigentriple
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import TauCeti.Dynamics.BirkhoffSum.Basic
import TauCeti.Dynamics.SymbolicDynamics.FiniteType.Primitive
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.MeasureTheory.Integral.ContinuousMap

/-!
# The Gibbs measure of an eigentriple of the Ruelle operator

Let `(r, h, ν)` be the eigentriple of the Ruelle operator `L` of a potential `φ` on a one-sided
subshift of finite type (`TauCeti.IsRuelleEigentriple`). Its *Gibbs measure* is the probability
`μ = h ν` (`TauCeti.ruelleGibbsMeasure h ν`).

It is invariant under the shift `σ`
(`TauCeti.IsRuelleEigentriple.measurePreserving_sftShift_ruelleGibbsMeasure`), since
`r ∫ (f ∘ σ) h dν = ∫ L ((f ∘ σ) h) dν = ∫ f L h dν = r ∫ f h dν`. More generally
`∫ (f ∘ σ^n) g dμ = ∫ f (r^(-n) L^n (g h)) dν`
(`TauCeti.IsRuelleEigentriple.integral_comp_sftShift_iterate_mul_ruelleGibbsMeasure`), which turns
the convergence of the iterates of `L` into mixing.

If the transition matrix is primitive and `φ` is Lipschitz for `d_θ`, `θ < 1`, the measures `ν` and
`μ` satisfy the **Gibbs bounds**: the mass of the cylinder of the first `n` coordinates of `x` is
`exp (-n log r + S_n φ x)` up to a factor that depends on neither `n` nor `x`
(`TauCeti.IsRuelleEigentriple.exists_measureReal_sftCylinder_div_mem_Icc`,
`TauCeti.IsRuelleEigentriple.exists_ruelleGibbsMeasure_real_sftCylinder_div_mem_Icc`). Indeed
`r^n ν(C) = ∫ L^n 1_C dν` for such a cylinder `C`. A fibre of `σ^n` meets `C` in at most one point,
at which `S_n φ` is within a constant of `S_n φ x`, and for a fixed `N` every fibre of `σ^(N + n)`
meets `C`.

## Main definitions

* `TauCeti.ruelleGibbsMeasure h ν`: the measure with density `h` with respect to `ν`.

## References

* W. Parry and M. Pollicott, *Zeta functions and the periodic orbit structure of hyperbolic
  dynamics*, Astérisque 187–188 (1990), Proposition 3.2 and Corollary 3.2.1 (for a normalized
  potential).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology

namespace TauCeti

variable {α : Type*} [TopologicalSpace α] [DiscreteTopology α] {A : α → α → Bool} [Fintype α]
  [MeasurableSpace α] {φ h : C(sftOneSided A, ℝ)} {θ r : ℝ} {ν : Measure (sftOneSided A)}

/-- The **Gibbs measure** `h ν` of an eigentriple `(r, h, ν)` of a Ruelle operator: the measure with
density `h` with respect to `ν`. It is a probability for every eigentriple
(`TauCeti.IsRuelleEigentriple.isProbabilityMeasure_ruelleGibbsMeasure`). -/
def ruelleGibbsMeasure (h : C(sftOneSided A, ℝ)) (ν : Measure (sftOneSided A)) :
    Measure (sftOneSided A) :=
  ν.withDensity fun x ↦ ENNReal.ofReal (h x)

omit [DiscreteTopology α] [Fintype α] in
theorem ruelleGibbsMeasure_def (h : C(sftOneSided A, ℝ)) (ν : Measure (sftOneSided A)) :
    ruelleGibbsMeasure h ν = ν.withDensity fun x ↦ ENNReal.ofReal (h x) :=
  (rfl)

omit [DiscreteTopology α] [Fintype α] in
/-- For the constant function `1`, the Gibbs measure is `ν`. -/
@[simp]
theorem ruelleGibbsMeasure_one (ν : Measure (sftOneSided A)) :
    ruelleGibbsMeasure (1 : C(sftOneSided A, ℝ)) ν = ν := by
  simp [ruelleGibbsMeasure]

namespace IsRuelleEigentriple

variable [MeasurableSingletonClass α]

/-- Integrals for the Gibbs measure `h ν` are integrals of `h f` for `ν`. -/
theorem integral_ruelleGibbsMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (H : IsRuelleEigentriple φ r h ν) (f : sftOneSided A → E) :
    ∫ x, f x ∂ruelleGibbsMeasure h ν = ∫ x, h x • f x ∂ν :=
  MeasureTheory.integral_withDensity_ofReal h.continuous.measurable.aemeasurable
    (ae_of_all _ fun x ↦ (H.eigenfunction_pos x).le) f

/-- The Gibbs measure of an eigentriple is a probability. -/
theorem isProbabilityMeasure_ruelleGibbsMeasure (H : IsRuelleEigentriple φ r h ν) :
    IsProbabilityMeasure (ruelleGibbsMeasure h ν) := by
  have := H.isProbabilityMeasure
  refine ⟨?_⟩
  rw [ruelleGibbsMeasure, withDensity_apply _ .univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (h.integrable ν)
      (ae_of_all _ fun x ↦ (H.eigenfunction_pos x).le), H.integral_eigenfunction,
    ENNReal.ofReal_one]

/-- **Correlations for the Gibbs measure.** For the Gibbs measure `μ = h ν` of an eigentriple,
`∫ (f ∘ σ^n) g dμ = ∫ f (r^(-n) L^n (g h)) dν`. -/
theorem integral_comp_sftShift_iterate_mul_ruelleGibbsMeasure (H : IsRuelleEigentriple φ r h ν)
    (f g : C(sftOneSided A, ℝ)) (n : ℕ) :
    ∫ x, f ((sftShift A)^[n] x) * g x ∂ruelleGibbsMeasure h ν =
      ∫ x, f x * ((r ^ n)⁻¹ • (ruelleOperator A φ ^ n) (g * h)) x ∂ν := by
  have hL := H.integral_ruelleOperator_pow n
    (f.comp ⟨(sftShift A)^[n], continuous_sftShift.iterate n⟩ * (g * h))
  rw [ruelleOperator_pow_comp_sftShift_iterate_mul] at hL
  have hr : r ^ n ≠ 0 := pow_ne_zero n H.eigenvalue_pos.ne'
  calc _ = ∫ x, (f.comp ⟨(sftShift A)^[n], continuous_sftShift.iterate n⟩ * (g * h)) x ∂ν := by
        rw [H.integral_ruelleGibbsMeasure]
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        simp only [mul_apply, ContinuousMap.comp_apply, ContinuousMap.coe_mk, smul_eq_mul]
        ring
    _ = (r ^ n)⁻¹ * ∫ x, (f * (ruelleOperator A φ ^ n) (g * h)) x ∂ν := by
        rw [hL, inv_mul_cancel_left₀ hr]
    _ = _ := by
        rw [← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        simp only [mul_apply, smul_apply, smul_eq_mul]
        ring

/-- For the Gibbs measure `μ = h ν` of an eigentriple, the correlation of `f ∘ σ^n` and `g` is the
integral of `f` against the error `r^(-n) L^n (g h) - (∫ g h dν) h` in the convergence of the
iterates of the Ruelle operator. -/
theorem integral_comp_sftShift_iterate_mul_sub_ruelleGibbsMeasure (H : IsRuelleEigentriple φ r h ν)
    (f g : C(sftOneSided A, ℝ)) (n : ℕ) :
    ∫ x, f ((sftShift A)^[n] x) * g x ∂ruelleGibbsMeasure h ν -
      (∫ x, f x ∂ruelleGibbsMeasure h ν) * ∫ x, g x ∂ruelleGibbsMeasure h ν =
        ∫ x, (f * ((r ^ n)⁻¹ • (ruelleOperator A φ ^ n) (g * h) -
          (∫ y, (g * h) y ∂ν) • h)) x ∂ν := by
  have := H.isProbabilityMeasure
  have hg : ∫ x, g x ∂ruelleGibbsMeasure h ν = ∫ x, (g * h) x ∂ν := by
    rw [H.integral_ruelleGibbsMeasure]
    simp only [mul_apply, smul_eq_mul, mul_comm]
  rw [H.integral_comp_sftShift_iterate_mul_ruelleGibbsMeasure, hg, H.integral_ruelleGibbsMeasure,
    ← integral_mul_const]
  refine (integral_sub ((f * ((r ^ n)⁻¹ • (ruelleOperator A φ ^ n) (g * h))).integrable ν)
    (((h * f).integrable ν).mul_const _)).symm.trans (integral_congr_ae (ae_of_all _ fun x ↦ ?_))
  simp only [mul_apply, sub_apply, smul_apply, smul_eq_mul]
  ring

/-- **Invariance.** The Gibbs measure of an eigentriple is invariant under the shift. -/
theorem measurePreserving_sftShift_ruelleGibbsMeasure (H : IsRuelleEigentriple φ r h ν) :
    MeasurePreserving (sftShift A) (ruelleGibbsMeasure h ν) (ruelleGibbsMeasure h ν) := by
  have := H.isProbabilityMeasure_ruelleGibbsMeasure
  have hσ : Continuous (sftShift A) := continuous_sftShift
  refine ⟨hσ.measurable, ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦ ?_⟩
  rw [integral_map hσ.measurable.aemeasurable f.continuous.aestronglyMeasurable]
  have h1 := H.integral_comp_sftShift_iterate_mul_ruelleGibbsMeasure f.toContinuousMap 1 1
  have h2 := H.ruelleOperator_pow_eigenfunction 1
  rw [one_mul, h2, inv_smul_smul₀ (pow_ne_zero 1 H.eigenvalue_pos.ne')] at h1
  rw [H.integral_ruelleGibbsMeasure f]
  simpa [mul_comm] using h1

/-! ### The Gibbs bounds -/

/-- The indicator function of a cylinder, as a continuous function. -/
private def cylinderIndicator (x : sftOneSided A) (n : ℕ) : C(sftOneSided A, ℝ) :=
  ⟨(sftCylinder x n).indicator 1, (isClopen_sftCylinder x n).continuous_indicator continuous_one⟩

omit [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α] in
private theorem cylinderIndicator_of_mem {x y : sftOneSided A} {n : ℕ} (hy : y ∈ sftCylinder x n) :
    cylinderIndicator x n y = 1 := by
  simp [cylinderIndicator, indicator_of_mem hy]

omit [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α] in
private theorem cylinderIndicator_of_notMem {x y : sftOneSided A} {n : ℕ}
    (hy : y ∉ sftCylinder x n) : cylinderIndicator x n y = 0 := by
  simp [cylinderIndicator, indicator_of_notMem hy]

/-- `r^m ν(C) = ∫ L^m 1_C dν` for every cylinder `C`. -/
private theorem pow_mul_measureReal_sftCylinder (H : IsRuelleEigentriple φ r h ν)
    (x : sftOneSided A) (m n : ℕ) :
    r ^ m * ν.real (sftCylinder x n) =
      ∫ y, (ruelleOperator A φ ^ m) (cylinderIndicator x n) y ∂ν := by
  rw [H.integral_ruelleOperator_pow]
  congr 1
  exact (integral_indicator_one (measurableSet_sftCylinder x n)).symm

omit [MeasurableSpace α] [MeasurableSingletonClass α] in
/-- A fibre of `σ^n` meets the cylinder `C` of the first `n` coordinates of `x` in at most one
point, so `L^n 1_C ≤ exp (S_n φ x + D)`, if `S_n φ` varies by at most `D` on `C`. -/
private theorem ruelleOperator_pow_cylinderIndicator_le {D : ℝ} {n : ℕ} {x : sftOneSided A}
    (hD : ∀ y ∈ sftCylinder x n,
      |birkhoffSum (sftShift A) φ n y - birkhoffSum (sftShift A) φ n x| ≤ D) (z : sftOneSided A) :
    (ruelleOperator A φ ^ n) (cylinderIndicator x n) z ≤
      Real.exp (birkhoffSum (sftShift A) φ n x + D) := by
  rw [ruelleOperator_pow_apply]
  by_cases hz : ∃ y ∈ sftCylinder x n, (sftShift A)^[n] y = z
  · obtain ⟨y, hy, rfl⟩ := hz
    rw [Finset.sum_eq_single_of_mem y (by simp) fun w hw hne ↦ ?_, cylinderIndicator_of_mem hy,
      mul_one, Real.exp_le_exp]
    · linarith [(abs_le.1 (hD y hy)).2]
    · rw [cylinderIndicator_of_notMem fun hwC ↦ hne ?_, mul_zero]
      exact injOn_sftShift_iterate_sftCylinder x n hwC hy (by simpa using hw)
  · push Not at hz
    refine (Finset.sum_nonpos fun w hw ↦ ?_).trans (Real.exp_pos _).le
    rw [cylinderIndicator_of_notMem fun hwC ↦ hz w hwC (by simpa using hw), mul_zero]

omit [MeasurableSpace α] [MeasurableSingletonClass α] in
/-- If the fibre of `σ^(N + n)` over `z` meets the cylinder `C` of the first `n` coordinates of `x`,
then `(L^(N + n) 1_C) z ≥ exp (S_n φ x - D - N ‖φ‖)`, if `S_n φ` varies by at most `D` on `C`. -/
private theorem le_ruelleOperator_pow_cylinderIndicator {D : ℝ} {N n : ℕ} {x y z : sftOneSided A}
    (hD : |birkhoffSum (sftShift A) φ n y - birkhoffSum (sftShift A) φ n x| ≤ D)
    (hy : y ∈ sftCylinder x n) (hyz : (sftShift A)^[N + n] y = z) :
    Real.exp (birkhoffSum (sftShift A) φ n x - D - N * ‖φ‖) ≤
      (ruelleOperator A φ ^ (N + n)) (cylinderIndicator x n) z := by
  have h0 : 0 ≤ cylinderIndicator x n := ContinuousMap.le_def.2 fun w ↦
    indicator_nonneg (fun _ _ ↦ zero_le_one) w
  refine le_trans ?_ (exp_birkhoffSum_mul_le_ruelleOperator_pow_apply φ (N + n) h0 hyz)
  rw [cylinderIndicator_of_mem hy, mul_one, Real.exp_le_exp, add_comm N,
    birkhoffSum_add_right_apply]
  have h1 := (abs_le.1 (abs_birkhoffSum_le_nsmul φ.norm_coe_le_norm (sftShift A) N
    ((sftShift A)^[n] y))).1
  rw [nsmul_eq_mul] at h1
  linarith [(abs_le.1 hD).1]

omit [MeasurableSpace α] [MeasurableSingletonClass α] [Fintype α] [DiscreteTopology α] in
/-- The Birkhoff sums over `n` steps of a Lipschitz potential vary by a bounded amount on the
cylinders of length `n`. -/
private theorem exists_forall_abs_birkhoffSum_sub_le (hθ₁ : θ < 1) (hφ : φ ∈ sftLipschitz A θ) :
    ∃ D, ∀ (n : ℕ) (x : sftOneSided A), ∀ y ∈ sftCylinder x n,
      |birkhoffSum (sftShift A) φ n y - birkhoffSum (sftShift A) φ n x| ≤ D := by
  obtain ⟨K, hK⟩ := mem_sftLipschitz_iff.1 hφ
  exact ⟨K / (1 - θ), fun n x y hy ↦ by
    simpa using abs_birkhoffSum_sftShift_sub_le hθ₁ hK n 0 (mem_sftCylinder.1 hy)⟩

variable [DecidableEq α]

/-- The Gibbs bounds for the eigenmeasure, as inequalities. -/
private theorem exists_le_measureReal_sftCylinder_le (H : IsRuelleEigentriple φ r h ν)
    (hA : (sftTransitionMatrix ℝ A).IsPrimitive) (hθ₁ : θ < 1) (hφ : φ ∈ sftLipschitz A θ) :
    ∃ a b : ℝ, 0 < a ∧ ∀ (n : ℕ) (x : sftOneSided A),
      a * Real.exp (-(n * Real.log r) + birkhoffSum (sftShift A) φ n x) ≤
          ν.real (sftCylinder x n) ∧
        ν.real (sftCylinder x n) ≤
          b * Real.exp (-(n * Real.log r) + birkhoffSum (sftShift A) φ n x) := by
  have := H.isProbabilityMeasure
  have hr := H.eigenvalue_pos
  obtain ⟨D, hD⟩ := exists_forall_abs_birkhoffSum_sub_le hθ₁ hφ
  obtain ⟨N, hN⟩ := exists_forall_exists_sftShift_iterate_eq hA
  have hexp (n : ℕ) : Real.exp (-(n * Real.log r)) = (r ^ n)⁻¹ := by
    rw [Real.exp_neg, Real.exp_natCast_mul, Real.exp_log hr]
  refine ⟨(r ^ N)⁻¹ * Real.exp (-D - N * ‖φ‖), Real.exp D, by positivity,
    fun n x ↦ ⟨?_, ?_⟩⟩
  · have hle (z : sftOneSided A) : Real.exp (birkhoffSum (sftShift A) φ n x - D - N * ‖φ‖) ≤
        (ruelleOperator A φ ^ (N + n)) (cylinderIndicator x n) z := by
      obtain ⟨y, hyz, hy⟩ := hN n z x
      have hyC : y ∈ sftCylinder x n := mem_sftCylinder.2 fun k hk ↦ hy k hk.le
      exact le_ruelleOperator_pow_cylinderIndicator (hD n x y hyC) hyC hyz
    have hint := integral_mono (μ := ν) (integrable_const _)
      (((ruelleOperator A φ ^ (N + n)) (cylinderIndicator x n)).integrable ν) hle
    rw [← H.pow_mul_measureReal_sftCylinder, integral_const, probReal_univ, one_smul, pow_add,
      sub_sub, sub_eq_add_neg, Real.exp_add, neg_add'] at hint
    rw [Real.exp_add, hexp, ← mul_assoc, mul_assoc, mul_assoc, inv_mul_le_iff₀ (by positivity),
      mul_left_comm, inv_mul_le_iff₀ (by positivity)]
    linarith
  · have hint := integral_mono (μ := ν)
      (((ruelleOperator A φ ^ n) (cylinderIndicator x n)).integrable ν) (integrable_const _)
      (ruelleOperator_pow_cylinderIndicator_le (hD n x))
    rw [← H.pow_mul_measureReal_sftCylinder, integral_const, probReal_univ, one_smul,
      Real.exp_add] at hint
    rw [Real.exp_add, hexp, mul_left_comm, le_inv_mul_iff₀ (by positivity)]
    linarith

/-- A quantity between positive multiples of `w > 0` has a quotient by `w` in `[C⁻¹, C]`, for a
constant `C ≥ 1` that depends only on the multiples. -/
private theorem exists_div_mem_Icc_of_le {ι : Type*} {u w : ι → ℝ} (hw : ∀ i, 0 < w i) {a b : ℝ}
    (ha : 0 < a) (h : ∀ i, a * w i ≤ u i ∧ u i ≤ b * w i) :
    ∃ C ≥ 1, ∀ i, u i / w i ∈ Icc C⁻¹ C :=
  ⟨max 1 (max a⁻¹ b), le_max_left _ _, fun i ↦
    ⟨(inv_le_of_inv_le₀ ha ((le_max_left _ _).trans (le_max_right _ _))).trans
      ((le_div_iff₀ (hw i)).2 (h i).1),
    ((div_le_iff₀ (hw i)).2 (h i).2).trans ((le_max_right _ _).trans (le_max_right _ _))⟩⟩

/-- **Gibbs bounds for the eigenmeasure.** Let the transition matrix be primitive and the potential
Lipschitz for `d_θ`, `θ < 1`. The mass that the eigenmeasure `ν` gives to the cylinder of the first
`n` coordinates of `x` is `exp (-n log r + S_n φ x)` up to a factor in `[C⁻¹, C]`, where `C` depends
on neither `n` nor `x`. -/
theorem exists_measureReal_sftCylinder_div_mem_Icc (H : IsRuelleEigentriple φ r h ν)
    (hA : (sftTransitionMatrix ℝ A).IsPrimitive) (hθ₁ : θ < 1) (hφ : φ ∈ sftLipschitz A θ) :
    ∃ C ≥ 1, ∀ (n : ℕ) (x : sftOneSided A), ν.real (sftCylinder x n) /
      Real.exp (-(n * Real.log r) + birkhoffSum (sftShift A) φ n x) ∈ Icc C⁻¹ C := by
  obtain ⟨a, b, ha, hab⟩ := H.exists_le_measureReal_sftCylinder_le hA hθ₁ hφ
  obtain ⟨C, hC, h⟩ := exists_div_mem_Icc_of_le (ι := ℕ × sftOneSided A)
    (fun _ ↦ Real.exp_pos _) ha fun i ↦ hab i.1 i.2
  exact ⟨C, hC, fun n x ↦ h (n, x)⟩

/-- **Gibbs bounds.** Let the transition matrix be primitive and the potential Lipschitz for `d_θ`,
`θ < 1`. The mass that the Gibbs measure `h ν` gives to the cylinder of the first `n` coordinates of
`x` is `exp (-n log r + S_n φ x)` up to a factor in `[C⁻¹, C]`, where `C` depends on neither `n` nor
`x`. Here `log r` is the topological pressure of `φ`
(`TauCeti.topologicalPressure_sftShift_eq_log_of_ruelleOperator_eq_smul`). -/
theorem exists_ruelleGibbsMeasure_real_sftCylinder_div_mem_Icc (H : IsRuelleEigentriple φ r h ν)
    (hA : (sftTransitionMatrix ℝ A).IsPrimitive) (hθ₁ : θ < 1) (hφ : φ ∈ sftLipschitz A θ) :
    ∃ C ≥ 1, ∀ (n : ℕ) (x : sftOneSided A), (ruelleGibbsMeasure h ν).real (sftCylinder x n) /
      Real.exp (-(n * Real.log r) + birkhoffSum (sftShift A) φ n x) ∈ Icc C⁻¹ C := by
  have := H.isProbabilityMeasure
  have := H.nonempty
  obtain ⟨a, b, ha, hab⟩ := H.exists_le_measureReal_sftCylinder_le hA hθ₁ hφ
  -- `m ≤ h ≤ ‖h‖` for the minimum `m > 0` of `h`.
  obtain ⟨x₀, -, hx₀⟩ := isCompact_univ.exists_isMinOn univ_nonempty h.continuous.continuousOn
  have hm : 0 < h x₀ := H.eigenfunction_pos x₀
  have hμ (n : ℕ) (x : sftOneSided A) : (ruelleGibbsMeasure h ν).real (sftCylinder x n) =
      ∫ y in sftCylinder x n, h y ∂ν := by
    rw [ruelleGibbsMeasure, measureReal_def, withDensity_apply _ (measurableSet_sftCylinder x n),
      ← ofReal_integral_eq_lintegral_ofReal (h.integrable ν).integrableOn
        (ae_of_all _ fun x ↦ (H.eigenfunction_pos x).le), ENNReal.toReal_ofReal]
    exact integral_nonneg fun x ↦ (H.eigenfunction_pos x).le
  have hbd (n : ℕ) (x : sftOneSided A) :
      h x₀ * ν.real (sftCylinder x n) ≤ (ruelleGibbsMeasure h ν).real (sftCylinder x n) ∧
        (ruelleGibbsMeasure h ν).real (sftCylinder x n) ≤ ‖h‖ * ν.real (sftCylinder x n) := by
    have hc (c : ℝ) : c * ν.real (sftCylinder x n) = ∫ _ in sftCylinder x n, c ∂ν := by
      rw [setIntegral_const, smul_eq_mul, mul_comm]
    rw [hμ, hc, hc]
    exact ⟨integral_mono (integrable_const _) (h.integrable ν).integrableOn
      fun y ↦ hx₀ (mem_univ y), integral_mono (h.integrable ν).integrableOn (integrable_const _)
      fun y ↦ h.apply_le_norm y⟩
  obtain ⟨C, hC, h'⟩ := exists_div_mem_Icc_of_le (ι := ℕ × sftOneSided A)
    (u := fun i ↦ (ruelleGibbsMeasure h ν).real (sftCylinder i.2 i.1))
    (fun i ↦ Real.exp_pos (-(i.1 * Real.log r) + birkhoffSum (sftShift A) φ i.1 i.2))
    (mul_pos hm ha) (b := ‖h‖ * b) fun i ↦ by
      refine ⟨le_trans ?_ (hbd i.1 i.2).1, (hbd i.1 i.2).2.trans ?_⟩
      · rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (hab i.1 i.2).1 hm.le
      · rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (hab i.1 i.2).2 (norm_nonneg h)
  exact ⟨C, hC, fun n x ↦ h' (n, x)⟩

end IsRuelleEigentriple

end TauCeti
