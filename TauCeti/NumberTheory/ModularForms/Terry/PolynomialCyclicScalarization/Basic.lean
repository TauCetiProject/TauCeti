/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Terry.PolynomialCyclicScalarization.Core
public import TauCeti.NumberTheory.ModularForms.Derivative.Serre.NormalizedJet
import Mathlib.LinearAlgebra.Dimension.Constructions
import TauCeti.Analysis.ODE.Complex.LinearSystem

/-!
# Local solution spaces for polynomial cyclic scalarization

This file completes the local scalarization extension described in
`TauCetiRoadmap/ModularCovariantDifferentialEquations/README.md`, accepted in
TauCetiRoadmap PR #5007. The frozen accepted-files packet has SHA256
`a5b3f7d59b738920afd55b87424cb0aecf9b22a00fa120067dda9b4c5dbdbeb6`.

It constructs the inverse linear equivalence of local solution spaces, proves the dimension and
initial-jet statements, and derives the Wronskian, normalized-derivative, and changing-weight
Serre-basis consequences from the cyclic construction in the imported core module.
-/

@[expose] public noncomputable section

open Complex Finset Matrix UpperHalfPlane
open scoped BigOperators ContDiff ENNReal Manifold ModularForm Topology

namespace TauCeti.PolynomialCyclicScalarization

/-- Local system solutions, represented uniquely by extending their values by zero outside `V`.
The domain is open; the differential equation and regularity hold at every point of `V`. -/
def systemSolutionSpaceOn {d : ℕ} (B : ℂ → Matrix (Fin d) (Fin d) ℂ)
    (V : Set ℂ) (_hV : IsOpen V) :
    Submodule ℂ (ℂ → Fin d → ℂ) where
  carrier := {X | (∀ z, z ∉ V → X z = 0) ∧
    (∀ z ∈ V, ∀ i, DifferentiableAt ℂ (fun w ↦ X w i) z) ∧
    ∀ z ∈ V, ∀ i, deriv (fun w ↦ X w i) z = (B z).mulVec (X z) i}
  zero_mem' := by
    refine ⟨?_, ?_, ?_⟩
    · simp
    · simp
    · simp
  add_mem' := by
    rintro X Y ⟨hX0, hXdiff, hXeq⟩ ⟨hY0, hYdiff, hYeq⟩
    refine ⟨?_, ?_, ?_⟩
    · intro z hz
      simp [hX0 z hz, hY0 z hz]
    · intro z hz i
      exact (hXdiff z hz i).add (hYdiff z hz i)
    · intro z hz i
      change deriv (fun w ↦ X w i + Y w i) z =
        (B z).mulVec (fun j ↦ X z j + Y z j) i
      rw [show (fun w ↦ X w i + Y w i) =
        (fun w ↦ X w i) + fun w ↦ Y w i by rfl]
      rw [deriv_add (hXdiff z hz i) (hYdiff z hz i), hXeq z hz i, hYeq z hz i]
      simp only [Matrix.mulVec, dotProduct, mul_add, sum_add_distrib]
  smul_mem' := by
    rintro c X ⟨hX0, hXdiff, hXeq⟩
    refine ⟨?_, ?_, ?_⟩
    · intro z hz
      simp [hX0 z hz]
    · intro z hz i
      exact (hXdiff z hz i).const_mul c
    · intro z hz i
      change deriv (fun w ↦ c * X w i) z = (B z).mulVec (fun j ↦ c * X z j) i
      rw [deriv_const_mul_field, hXeq z hz i]
      simp only [Matrix.mulVec, dotProduct, mul_left_comm, ← mul_sum]

/-- Matrix-vector multiplication as a continuous linear endomorphism. -/
def matrixMulVecContinuousLinearMap {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) :
    (Fin d → ℂ) →L[ℂ] Fin d → ℂ :=
  LinearMap.toContinuousLinearMap M.mulVecLin

@[simp]
theorem matrixMulVecContinuousLinearMap_apply {d : ℕ}
    (M : Matrix (Fin d) (Fin d) ℂ) (v : Fin d → ℂ) :
    matrixMulVecContinuousLinearMap M v = M.mulVec v :=
  rfl

/-- The continuous linear map sending a matrix to its multiplication endomorphism. -/
def matrixMulVecContinuousLinearMapLinear {d : ℕ} :
    Matrix (Fin d) (Fin d) ℂ →L[ℂ] ((Fin d → ℂ) →L[ℂ] Fin d → ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := matrixMulVecContinuousLinearMap
      map_add' := by
        intro M N
        ext v i
        simp [matrixMulVecContinuousLinearMap, Matrix.mulVec, dotProduct]
      map_smul' := by
        intro c M
        ext v i
        simp [matrixMulVecContinuousLinearMap, Matrix.mulVec, dotProduct, mul_sum] }

@[simp]
theorem matrixMulVecContinuousLinearMapLinear_apply {d : ℕ}
    (M : Matrix (Fin d) (Fin d) ℂ) :
    matrixMulVecContinuousLinearMapLinear M = matrixMulVecContinuousLinearMap M :=
  rfl

/-- Entrywise holomorphicity on a domain is enough for the induced endomorphism family. -/
theorem matrixMulVecContinuousLinearMap_contDiffOn {d : ℕ}
    (B : ℂ → Matrix (Fin d) (Fin d) ℂ) (V : Set ℂ)
    (hB : ∀ i j, ContDiffOn ℂ ∞ (fun z ↦ B z i j) V) :
    ContDiffOn ℂ ∞ (fun z ↦ matrixMulVecContinuousLinearMap (B z)) V := by
  exact matrixMulVecContinuousLinearMapLinear.contDiff.comp_contDiffOn
    (contDiffOn_pi.2 fun i ↦ contDiffOn_pi.2 fun j ↦ hB i j)

/-- Evaluation at an interior point is a linear map on the local system solution space. -/
def systemInitialValueLinearMapOn {d : ℕ} (B : ℂ → Matrix (Fin d) (Fin d) ℂ)
    (V : Set ℂ) (hV : IsOpen V) (z₀ : ℂ) : systemSolutionSpaceOn B V hV →ₗ[ℂ] Fin d → ℂ where
  toFun X := X.val z₀
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- A local system solution has the vector-valued derivative required by `LinearSystem`. -/
theorem systemSolution_hasDerivAt {d : ℕ} (B : ℂ → Matrix (Fin d) (Fin d) ℂ)
    (V : Set ℂ) (hV : IsOpen V) (X : systemSolutionSpaceOn B V hV) (z : ℂ) (hz : z ∈ V) :
    HasDerivAt X.val (matrixMulVecContinuousLinearMap (B z) (X.val z)) z := by
  apply hasDerivAt_pi.mpr
  intro i
  exact (X.property.2.1 z hz i).hasDerivAt.congr_deriv (X.property.2.2 z hz i)

/-- Local system solutions are differentiable as vector-valued functions. -/
theorem systemSolution_differentiableOn {d : ℕ}
    (B : ℂ → Matrix (Fin d) (Fin d) ℂ) (V : Set ℂ) (hV : IsOpen V)
    (X : systemSolutionSpaceOn B V hV) : DifferentiableOn ℂ X.val V :=
  differentiableOn_pi.2 fun i z hz ↦ (X.property.2.1 z hz i).differentiableWithinAt

/-- On a connected open domain, a system solution is determined by one initial value. -/
theorem systemInitialValueLinearMapOn_injective {d : ℕ}
    (B : ℂ → Matrix (Fin d) (Fin d) ℂ) (V : Set ℂ) (z₀ : ℂ)
    (hV : IsOpen V) (hV_conn : IsPreconnected V) (hz₀ : z₀ ∈ V)
    (hB : ∀ i j, ContDiffOn ℂ ∞ (fun z ↦ B z i j) V) :
    Function.Injective (systemInitialValueLinearMapOn B V hV z₀) := by
  intro X Y hXY
  apply Subtype.ext
  funext z i
  by_cases hz : z ∈ V
  · have hA := matrixMulVecContinuousLinearMap_contDiffOn B V hB
    have hAanalytic : AnalyticAt ℂ (fun w ↦ matrixMulVecContinuousLinearMap (B w)) z₀ :=
      (hA.differentiableOn (by simp)).analyticAt (hV.mem_nhds hz₀)
    have heq := TauCeti.eqOn_of_hasDerivAt_clm_apply_add
      (A := fun w ↦ matrixMulVecContinuousLinearMap (B w))
      (b := fun _ ↦ (0 : Fin d → ℂ)) hV hV_conn hz₀ hAanalytic
      (systemSolution_differentiableOn B V hV X) (systemSolution_differentiableOn B V hV Y)
      (Filter.eventually_of_mem (hV.mem_nhds hz₀) fun w hw ↦ by
        simpa using systemSolution_hasDerivAt B V hV X w hw)
      (Filter.eventually_of_mem (hV.mem_nhds hz₀) fun w hw ↦ by
        simpa using systemSolution_hasDerivAt B V hV Y w hw) hXY
    exact congrFun (heq hz) i
  · rw [X.property.1 z hz, Y.property.1 z hz]

/-- On a positive open disc, every initial vector is realized by a local system solution. -/
theorem systemInitialValueLinearMapOn_surjective_eball {d : ℕ}
    (B : ℂ → Matrix (Fin d) (Fin d) ℂ) (z₀ : ℂ) (r : ℝ≥0∞) (hr : 0 < r)
    (hB : ∀ i j, ContDiffOn ℂ ∞ (fun z ↦ B z i j) (Metric.eball z₀ r)) :
    Function.Surjective
      (systemInitialValueLinearMapOn B (Metric.eball z₀ r) Metric.isOpen_eball z₀) := by
  intro v₀
  let A : ℂ → (Fin d → ℂ) →L[ℂ] Fin d → ℂ :=
    fun z ↦ matrixMulVecContinuousLinearMap (B z)
  have hA : DifferentiableOn ℂ A (Metric.eball z₀ r) :=
    (matrixMulVecContinuousLinearMap_contDiffOn B (Metric.eball z₀ r) hB).differentiableOn
      (by simp)
  obtain ⟨v, _, hv₀, hv_ode, _⟩ :=
    TauCeti.exists_hasFPowerSeriesOnBall_hasDerivAt_clm_apply_add
      (A := A) (b := fun _ ↦ (0 : Fin d → ℂ)) hr hA
      (differentiableOn_const (c := (0 : Fin d → ℂ))) v₀
  let X₀ := (Set.indicator (Metric.eball z₀ r) v)
  have hXdiff : ∀ z ∈ Metric.eball z₀ r, ∀ i,
      DifferentiableAt ℂ (fun w ↦ X₀ w i) z := by
    intro z hz i
    have heq : (fun w ↦ X₀ w i) =ᶠ[𝓝 z] fun w ↦ v w i := by
      filter_upwards [Metric.isOpen_eball.mem_nhds hz] with w hw
      simp [X₀, hw]
    exact ((hasDerivAt_pi.mp (hv_ode z hz) i).differentiableAt).congr_of_eventuallyEq heq
  have hXode : ∀ z ∈ Metric.eball z₀ r, ∀ i,
      deriv (fun w ↦ X₀ w i) z = (B z).mulVec (X₀ z) i := by
    intro z hz i
    have heq : (fun w ↦ X₀ w i) =ᶠ[𝓝 z] fun w ↦ v w i := by
      filter_upwards [Metric.isOpen_eball.mem_nhds hz] with w hw
      simp [X₀, hw]
    rw [heq.deriv_eq]
    simpa [A, X₀, hz] using (hasDerivAt_pi.mp (hv_ode z hz) i).deriv
  let X : systemSolutionSpaceOn B (Metric.eball z₀ r) Metric.isOpen_eball :=
    ⟨X₀, by
      refine ⟨?_, hXdiff, hXode⟩
      intro z hz
      simp [X₀, hz]⟩
  refine ⟨X, ?_⟩
  change X₀ z₀ = v₀
  simp [X₀, Metric.mem_eball_self hr, hv₀]

/-- Initial value gives a linear equivalence for solutions on a positive open disc. -/
def systemInitialValueLinearEquivOnEball {d : ℕ}
    (B : ℂ → Matrix (Fin d) (Fin d) ℂ) (z₀ : ℂ) (r : ℝ≥0∞) (hr : 0 < r)
    (hB : ∀ i j, ContDiffOn ℂ ∞ (fun z ↦ B z i j) (Metric.eball z₀ r)) :
    systemSolutionSpaceOn B (Metric.eball z₀ r) Metric.isOpen_eball ≃ₗ[ℂ] Fin d → ℂ :=
  LinearEquiv.ofBijective
    (systemInitialValueLinearMapOn B (Metric.eball z₀ r) Metric.isOpen_eball z₀)
    ⟨systemInitialValueLinearMapOn_injective B (Metric.eball z₀ r) z₀ Metric.isOpen_eball
      Metric.isPreconnected_eball (Metric.mem_eball_self hr) hB,
      systemInitialValueLinearMapOn_surjective_eball B z₀ r hr hB⟩

/-- The full local analytic solution space of a `d`-dimensional system has dimension `d`. -/
theorem finrank_systemSolutionSpaceOn_eball {d : ℕ}
    (B : ℂ → Matrix (Fin d) (Fin d) ℂ) (z₀ : ℂ) (r : ℝ≥0∞) (hr : 0 < r)
    (hB : ∀ i j, ContDiffOn ℂ ∞ (fun z ↦ B z i j) (Metric.eball z₀ r)) :
    Module.finrank ℂ (systemSolutionSpaceOn B (Metric.eball z₀ r) Metric.isOpen_eball) = d := by
  rw [(systemInitialValueLinearEquivOnEball B z₀ r hr hB).finrank_eq]
  exact Module.finrank_fin_fun ℂ

theorem iteratedDeriv_add_of_differentiableOn (f g : ℂ → ℂ) (V : Set ℂ) (hV : IsOpen V)
    (hf : DifferentiableOn ℂ f V) (hg : DifferentiableOn ℂ g V)
    (z : ℂ) (hz : z ∈ V) (n : ℕ) :
    iteratedDeriv n (f + g) z = iteratedDeriv n f z + iteratedDeriv n g z := by
  apply iteratedDeriv_add
  · exact ((hf.contDiffOn hV : ContDiffOn ℂ n f V) z hz).contDiffAt (hV.mem_nhds hz)
  · exact ((hg.contDiffOn hV : ContDiffOn ℂ n g V) z hz).contDiffAt (hV.mem_nhds hz)

/-- Local scalar solutions of the monic equation, with the same canonical zero extension outside
`V` used for `systemSolutionSpaceOn`. -/
def scalarSolutionSpaceOn {d : ℕ} (a : ℂ → Row (d + 1)) (V : Set ℂ) (hV : IsOpen V) :
    Submodule ℂ (ℂ → ℂ) where
  carrier := {y | (∀ z, z ∉ V → y z = 0) ∧ DifferentiableOn ℂ y V ∧
    ∀ z ∈ V, iteratedDeriv (d + 1) y z + ∑ j, a z j * iteratedDeriv j y z = 0}
  zero_mem' := by
    refine ⟨?_, ?_, ?_⟩ <;> simp
  add_mem' := by
    rintro y u ⟨hy0, hydiff, hyeq⟩ ⟨hu0, hudiff, hueq⟩
    refine ⟨?_, hydiff.add hudiff, ?_⟩
    · intro z hz
      simp [hy0 z hz, hu0 z hz]
    · intro z hz
      rw [iteratedDeriv_add_of_differentiableOn y u V hV hydiff hudiff z hz]
      simp_rw [iteratedDeriv_add_of_differentiableOn y u V hV hydiff hudiff z hz]
      simp only [mul_add, sum_add_distrib]
      linear_combination hyeq z hz + hueq z hz
  smul_mem' := by
    rintro c y ⟨hy0, hydiff, hyeq⟩
    refine ⟨?_, hydiff.const_smul c, ?_⟩
    · intro z hz
      simp [hy0 z hz]
    · intro z hz
      change iteratedDeriv (d + 1) (fun w ↦ c * y w) z +
        ∑ j, a z j * iteratedDeriv j (fun w ↦ c * y w) z = 0
      simp_rw [iteratedDeriv_const_mul_field]
      simpa only [mul_add, mul_sum, mul_assoc, mul_left_comm, mul_comm, zero_mul, mul_zero] using
        congrArg (fun t ↦ c * t) (hyeq z hz)

/-- Scalarization as a complex-linear map between the local solution spaces. -/
def scalarizationLinearMapOn {d : ℕ}
    (B : ℂ → Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) (ℓ : ℂ → Row (d + 1))
    (V : Set ℂ) (hV : IsOpen V)
    (hB : ∀ i j, ContDiffOn ℂ ∞ (fun z ↦ B z i j) V)
    (hℓ : ∀ i, ContDiffOn ℂ ∞ (fun z ↦ ℓ z i) V)
    (hdet : ∀ z ∈ V, (cyclicMatrix B ℓ z).det ≠ 0) :
    systemSolutionSpaceOn B V hV →ₗ[ℂ]
      scalarSolutionSpaceOn (fun z ↦ scalarEquationCoeff B ℓ z) V hV where
  toFun X := by
    refine ⟨scalarize ℓ X, ?_⟩
    rcases X.property with ⟨hX0, hXdiff, hXeq⟩
    refine ⟨?_, ?_, ?_⟩
    · intro z hz
      simp [scalarize, hX0 z hz]
    · intro z hz
      exact (DifferentiableAt.fun_sum fun i _ ↦
        (((hℓ i z hz).contDiffAt (hV.mem_nhds hz)).differentiableAt (by simp)).mul
          (hXdiff z hz i)).differentiableWithinAt
    · intro z hz
      exact scalarize_satisfies_equation_on B ℓ X V hV hB hℓ hXdiff hXeq z hz (hdet z hz)
  map_add' X Y := by
    apply Subtype.ext
    funext z
    change scalarize ℓ (fun w i ↦ X.val w i + Y.val w i) z =
      scalarize ℓ X.val z + scalarize ℓ Y.val z
    simp only [scalarize, mul_add, sum_add_distrib]
  map_smul' c X := by
    apply Subtype.ext
    funext z
    change scalarize ℓ (fun w i ↦ c * X.val w i) z = c * scalarize ℓ X.val z
    simp only [scalarize, mul_sum]
    apply sum_congr rfl
    intro i _
    ring

/-- Holomorphicity on an open set propagates to every iterated derivative. -/
theorem iteratedDeriv_differentiableOn (y : ℂ → ℂ) (V : Set ℂ) (hV : IsOpen V)
    (hy : DifferentiableOn ℂ y V) (n : ℕ) :
    DifferentiableOn ℂ (iteratedDeriv n y) V := by
  induction n with
  | zero => simpa using hy
  | succ n ih =>
      rw [iteratedDeriv_succ]
      exact ih.deriv hV

/-- Reconstruction as a complex-linear map between the local solution spaces. -/
def reconstructionLinearMapOn {d : ℕ}
    (B : ℂ → Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) (ℓ : ℂ → Row (d + 1))
    (V : Set ℂ) (hV : IsOpen V)
    (hB : ∀ i j, ContDiffOn ℂ ∞ (fun z ↦ B z i j) V)
    (hℓ : ∀ i, ContDiffOn ℂ ∞ (fun z ↦ ℓ z i) V)
    (hdet : ∀ z ∈ V, (cyclicMatrix B ℓ z).det ≠ 0) :
    scalarSolutionSpaceOn (fun z ↦ scalarEquationCoeff B ℓ z) V hV →ₗ[ℂ]
      systemSolutionSpaceOn B V hV where
  toFun y := by
    refine ⟨(Set.indicator V (reconstruct B ℓ y)), ?_⟩
    rcases y.property with ⟨_, hydiff, hyeq⟩
    have hyjets : ∀ z ∈ V, ∀ j : Fin (d + 1),
        DifferentiableAt ℂ (iteratedDeriv j y.val) z := by
      intro z hz j
      exact (iteratedDeriv_differentiableOn y.val V hV hydiff j z hz).differentiableAt
        (hV.mem_nhds hz)
    refine ⟨?_, ?_, ?_⟩
    · intro z hz
      simp [hz]
    · intro z hz i
      have heq : (fun w ↦ (Set.indicator V (reconstruct B ℓ y)) w i) =ᶠ[𝓝 z]
          fun w ↦ reconstruct B ℓ y w i := by
        filter_upwards [hV.mem_nhds hz] with w hw
        simp [hw]
      exact (reconstruct_differentiableAt B ℓ y z
        (fun p q ↦ (hB p q z hz).contDiffAt (hV.mem_nhds hz))
        (fun p ↦ (hℓ p z hz).contDiffAt (hV.mem_nhds hz)) (hyjets z hz)
        (hdet z hz) i).congr_of_eventuallyEq heq
    · intro z hz i
      have heq : (fun w ↦ (Set.indicator V (reconstruct B ℓ y)) w i) =ᶠ[𝓝 z]
          fun w ↦ reconstruct B ℓ y w i := by
        filter_upwards [hV.mem_nhds hz] with w hw
        simp [hw]
      rw [heq.deriv_eq]
      simpa [hz] using
        reconstruct_satisfies_system B ℓ y V hV hB hℓ hyjets hyeq hdet z hz i
  map_add' y u := by
    apply Subtype.ext
    funext z i
    rcases y.property with ⟨_, hydiff, _⟩
    rcases u.property with ⟨_, hudiff, _⟩
    change (Set.indicator V (reconstruct B ℓ (fun w ↦ y.val w + u.val w))) z i =
      ((Set.indicator V (reconstruct B ℓ y.val)) z + (Set.indicator V (reconstruct B ℓ u.val)) z) i
    by_cases hz : z ∈ V
    · have hjet : scalarJet (d + 1) (fun w ↦ y.val w + u.val w) z =
          scalarJet (d + 1) y.val z + scalarJet (d + 1) u.val z := by
        funext j
        exact iteratedDeriv_add_of_differentiableOn y.val u.val V hV hydiff hudiff z hz j
      simp only [Set.indicator_of_mem hz, Pi.add_apply]
      change ((cyclicMatrix B ℓ z)⁻¹.mulVec
        (scalarJet (d + 1) (fun w ↦ y.val w + u.val w) z)) i = _
      rw [hjet, Matrix.mulVec_add]
      rfl
    · simp [hz]
  map_smul' c y := by
    apply Subtype.ext
    funext z i
    change (Set.indicator V (reconstruct B ℓ (fun w ↦ c * y.val w))) z i =
      (c • (Set.indicator V (reconstruct B ℓ y.val)) z) i
    by_cases hz : z ∈ V
    · have hjet : scalarJet (d + 1) (fun w ↦ c * y.val w) z =
          c • scalarJet (d + 1) y.val z := by
        funext j
        exact iteratedDeriv_const_mul_field c y.val
      simp only [Set.indicator_of_mem hz, Pi.smul_apply, smul_eq_mul]
      change ((cyclicMatrix B ℓ z)⁻¹.mulVec
        (scalarJet (d + 1) (fun w ↦ c * y.val w) z)) i = _
      rw [hjet, Matrix.mulVec_smul]
      rfl
    · simp [hz]

/-- Exact complex-linear equivalence between local system solutions and local scalar solutions. -/
def localSolutionLinearEquiv {d : ℕ}
    (B : ℂ → Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) (ℓ : ℂ → Row (d + 1))
    (V : Set ℂ) (hV : IsOpen V)
    (hB : ∀ i j, ContDiffOn ℂ ∞ (fun z ↦ B z i j) V)
    (hℓ : ∀ i, ContDiffOn ℂ ∞ (fun z ↦ ℓ z i) V)
    (hdet : ∀ z ∈ V, (cyclicMatrix B ℓ z).det ≠ 0) :
    systemSolutionSpaceOn B V hV ≃ₗ[ℂ]
      scalarSolutionSpaceOn (fun z ↦ scalarEquationCoeff B ℓ z) V hV where
  toLinearMap := scalarizationLinearMapOn B ℓ V hV hB hℓ hdet
  invFun := reconstructionLinearMapOn B ℓ V hV hB hℓ hdet
  left_inv X := by
    apply Subtype.ext
    funext z i
    rcases X.property with ⟨hX0, hXdiff, hXeq⟩
    by_cases hz : z ∈ V
    · change (Set.indicator V (reconstruct B ℓ (scalarize ℓ X.val))) z i = X.val z i
      rw [show (Set.indicator V (reconstruct B ℓ (scalarize ℓ X.val))) z =
        reconstruct B ℓ (scalarize ℓ X.val) z by simp [hz]]
      exact congrFun (reconstruct_scalarize_on B ℓ X.val V hV hB hℓ hXdiff hXeq z hz
        (hdet z hz)) i
    · change (Set.indicator V (reconstruct B ℓ (scalarize ℓ X.val))) z i = X.val z i
      simp [hz, hX0 z hz]
  right_inv y := by
    apply Subtype.ext
    funext z
    rcases y.property with ⟨hy0, _, _⟩
    by_cases hz : z ∈ V
    · change scalarize ℓ ((Set.indicator V (reconstruct B ℓ y.val))) z = y.val z
      change (∑ i, ℓ z i * (Set.indicator V (reconstruct B ℓ y.val)) z i) = y.val z
      rw [show (Set.indicator V (reconstruct B ℓ y.val)) z = reconstruct B ℓ y.val z by
        simp [hz]]
      simpa [scalarize] using scalarize_reconstruct B ℓ y.val z (hdet z hz) (by omega)
    · change scalarize ℓ ((Set.indicator V (reconstruct B ℓ y.val))) z = y.val z
      simp [scalarize, hz, hy0 z hz]

/-- The scalar equation obtained from a cyclic covector has the same finite dimension as the
underlying first-order system. -/
theorem finrank_scalarSolutionSpaceOn_eball {d : ℕ}
    (B : ℂ → Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) (ℓ : ℂ → Row (d + 1))
    (z₀ : ℂ) (r : ℝ≥0∞) (hr : 0 < r)
    (hB : ∀ i j, ContDiffOn ℂ ∞ (fun z ↦ B z i j) (Metric.eball z₀ r))
    (hℓ : ∀ i, ContDiffOn ℂ ∞ (fun z ↦ ℓ z i) (Metric.eball z₀ r))
    (hdet : ∀ z ∈ Metric.eball z₀ r, (cyclicMatrix B ℓ z).det ≠ 0) :
    Module.finrank ℂ
      (scalarSolutionSpaceOn (fun z ↦ scalarEquationCoeff B ℓ z)
        (Metric.eball z₀ r) Metric.isOpen_eball) = d + 1 := by
  have hdim := finrank_systemSolutionSpaceOn_eball B z₀ r hr hB
  exact (localSolutionLinearEquiv B ℓ (Metric.eball z₀ r) Metric.isOpen_eball
    hB hℓ hdet).finrank_eq.symm.trans hdim

/-- At the normalization center, scalar initial jets are exactly the vector coordinates; all
hypotheses are local to the prescribed open domain. -/
theorem scalarize_initialJet_on {d : ℕ} (U : Set ℂ) (hU : IsOpen U)
    (B : ℂ → Matrix (Fin d) (Fin d) ℂ) (z₀ : ℂ) (hz₀ : z₀ ∈ U)
    (X : ℂ → Fin d → ℂ) (hB : ∀ i j, ContDiffOn ℂ ∞ (fun z ↦ B z i j) U)
    (hXdiff : ∀ z ∈ U, ∀ i, DifferentiableAt ℂ (fun w ↦ X w i) z)
    (hX : ∀ z ∈ U, ∀ i, deriv (fun w ↦ X w i) z = ∑ k, B z i k * X z k)
    (j : Fin d) :
    iteratedDeriv j
      (scalarize (polynomialCovector (matrixJetAt B z₀) z₀) X) z₀ = X z₀ j := by
  classical
  let A := matrixJetAt B z₀
  let ℓ := polynomialCovector A z₀
  have hℓ : ∀ i, ContDiff ℂ ∞ (fun z ↦ ℓ z i) :=
    fun i ↦ polynomialCovector_contDiff A z₀ i
  rw [iteratedDeriv_scalarize_on B ℓ X U hU hB (fun i ↦ (hℓ i).contDiffOn)
    hXdiff hX j z₀ hz₀]
  change (∑ i, rowIter B (polynomialCovector (matrixJetAt B z₀) z₀) j z₀ i * X z₀ i) =
    X z₀ j
  rw [rowIter_polynomialCovector_at_center B z₀
    (fun p q ↦ (hB p q z₀ hz₀).contDiffAt (hU.mem_nhds hz₀)) j]
  simp only [basisRow]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    have hval : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
    simp [hval]
  · simp

/-- The actual derivative matrix of scalarized solution columns is the cyclic gauge times the
original solution matrix. The regularity and system equation are local to the open domain. -/
theorem scalarJetMatrix_eq_cyclicMatrix_mul {d : ℕ}
    (B : ℂ → Matrix (Fin d) (Fin d) ℂ) (ℓ : ℂ → Row d)
    (Ψ : ℂ → Matrix (Fin d) (Fin d) ℂ) (V : Set ℂ) (hV : IsOpen V)
    (hB : ∀ i j, ContDiffOn ℂ ∞ (fun w ↦ B w i j) V)
    (hℓ : ∀ i, ContDiffOn ℂ ∞ (fun w ↦ ℓ w i) V)
    (hΨdiff : ∀ w ∈ V, ∀ i j, DifferentiableAt ℂ (fun u ↦ Ψ u i j) w)
    (hΨ : ∀ w ∈ V, ∀ j i,
      deriv (fun u ↦ Ψ u i j) w = (B w).mulVec (fun k ↦ Ψ w k j) i)
    (z : ℂ) (hz : z ∈ V) :
    (fun i j : Fin d ↦ iteratedDeriv i (scalarize ℓ (fun w k ↦ Ψ w k j)) z) =
      cyclicMatrix B ℓ z * Ψ z := by
  ext i j
  rw [iteratedDeriv_scalarize_on B ℓ (fun w k ↦ Ψ w k j) V hV hB hℓ
    (fun w hw k ↦ hΨdiff w hw k j) (fun w hw k ↦ hΨ w hw j k) i z hz]
  rfl

/-- The Wronskian of the actual scalarized solution columns factors as `det C det Ψ`. -/
theorem scalarWronskian_eq_det_mul {d : ℕ}
    (B : ℂ → Matrix (Fin d) (Fin d) ℂ) (ℓ : ℂ → Row d)
    (Ψ : ℂ → Matrix (Fin d) (Fin d) ℂ) (V : Set ℂ) (hV : IsOpen V)
    (hB : ∀ i j, ContDiffOn ℂ ∞ (fun w ↦ B w i j) V)
    (hℓ : ∀ i, ContDiffOn ℂ ∞ (fun w ↦ ℓ w i) V)
    (hΨdiff : ∀ w ∈ V, ∀ i j, DifferentiableAt ℂ (fun u ↦ Ψ u i j) w)
    (hΨ : ∀ w ∈ V, ∀ j i,
      deriv (fun u ↦ Ψ u i j) w = (B w).mulVec (fun k ↦ Ψ w k j) i)
    (z : ℂ) (hz : z ∈ V) :
    Matrix.det (fun i j : Fin d ↦ iteratedDeriv i (scalarize ℓ (fun w k ↦ Ψ w k j)) z) =
      (cyclicMatrix B ℓ z).det * (Ψ z).det := by
  rw [scalarJetMatrix_eq_cyclicMatrix_mul B ℓ Ψ V hV hB hℓ hΨdiff hΨ z hz,
    Matrix.det_mul]

/-- Coefficients for converting a normalized equation
`Dᵈy + Σ j, a_j Dʲy = 0` to ordinary derivatives, where `D = (2πi)⁻¹ d/dz`. -/
def ordinaryCoeffFromNormalized (d j : ℕ) (a : ℂ) : ℂ :=
  (2 * Real.pi * I) ^ (d - j) * a

@[simp]
theorem ordinaryCoeffFromNormalized_self (d : ℕ) (a : ℂ) :
    ordinaryCoeffFromNormalized d d a = a := by
  simp [ordinaryCoeffFromNormalized]

/-- Coefficients for converting an ordinary monic equation to normalized derivatives. -/
def normalizedCoeffFromOrdinary (d j : ℕ) (a : ℂ) : ℂ :=
  ((2 * Real.pi * I)⁻¹) ^ (d - j) * a

/-- Converting normalized coefficients to ordinary derivatives and back is exact. -/
@[simp]
theorem normalizedCoeffFromOrdinary_ordinaryCoeffFromNormalized (d j : ℕ) (a : ℂ) :
    normalizedCoeffFromOrdinary d j (ordinaryCoeffFromNormalized d j a) = a := by
  have hq := Complex.two_pi_I_ne_zero
  simp only [normalizedCoeffFromOrdinary, ordinaryCoeffFromNormalized]
  rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hq, one_pow, one_mul]

/-- Converting ordinary coefficients to normalized derivatives and back is exact. -/
@[simp]
theorem ordinaryCoeffFromNormalized_normalizedCoeffFromOrdinary (d j : ℕ) (a : ℂ) :
    ordinaryCoeffFromNormalized d j (normalizedCoeffFromOrdinary d j a) = a := by
  have hq := Complex.two_pi_I_ne_zero
  simp only [normalizedCoeffFromOrdinary, ordinaryCoeffFromNormalized]
  rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hq, one_pow, one_mul]

/-! ### Normalized derivatives and the changing-weight Serre basis -/

/-- On the upper half-plane, the normalized iterates of `y` are the scaled ordinary iterated
derivatives of `y`. Only the germ of `y` at `z` matters. -/
theorem iterate_normalizedDerivOfComplex_apply_coe (y : ℂ → ℂ) (n : ℕ) (z : UpperHalfPlane) :
    (Derivative.normalizedDerivOfComplex^[n] (fun w ↦ y w)) z =
      ((2 * Real.pi * I)⁻¹) ^ n * iteratedDeriv n y z := by
  rw [TauCeti.iterate_normalizedDerivOfComplex_apply]
  congr 1
  apply Filter.EventuallyEq.iteratedDeriv_eq
  filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
  simp only [Function.comp_apply, ofComplex_apply_of_im_pos hw, coe_mk]

/-- The actual monic normalized equation is equivalent, in both directions, to the ordinary
monic equation with converted coefficients. -/
theorem normalized_monic_equation_iff_ordinary (y : ℂ → ℂ) (d : ℕ)
    (a : Fin d → ℂ) (z : UpperHalfPlane) :
    ((Derivative.normalizedDerivOfComplex^[d] (fun w ↦ y w)) z +
      ∑ j, a j * (Derivative.normalizedDerivOfComplex^[j] (fun w ↦ y w)) z = 0) ↔
    (iteratedDeriv d y z +
      ∑ j : Fin d, ordinaryCoeffFromNormalized d j (a j) * iteratedDeriv j y z = 0) := by
  have hq := Complex.two_pi_I_ne_zero
  have heq : (2 * Real.pi * I) ^ d *
      ((Derivative.normalizedDerivOfComplex^[d] (fun w ↦ y w)) z +
        ∑ j, a j * (Derivative.normalizedDerivOfComplex^[j] (fun w ↦ y w)) z) =
      iteratedDeriv d y z +
        ∑ j : Fin d, ordinaryCoeffFromNormalized d j (a j) * iteratedDeriv j y z := by
    simp_rw [iterate_normalizedDerivOfComplex_apply_coe]
    rw [mul_add, mul_sum]
    congr 1
    · rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hq, one_pow, one_mul]
    · apply Finset.sum_congr rfl
      intro j _
      rw [ordinaryCoeffFromNormalized, pow_sub₀ _ hq (by omega), ← inv_pow]
      ring
  rw [← heq, mul_eq_zero]
  simp only [pow_ne_zero _ hq, false_or]

/-- The actual local scalarization equation also holds in normalized derivatives, with the
inverse coefficient conversion. -/
theorem scalarize_satisfies_normalized_equation_on {d : ℕ}
    (B : ℂ → Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) (ℓ : ℂ → Row (d + 1))
    (X : ℂ → Fin (d + 1) → ℂ) (V : Set ℂ) (hV : IsOpen V)
    (hB : ∀ i j, ContDiffOn ℂ ∞ (fun w ↦ B w i j) V)
    (hℓ : ∀ i, ContDiffOn ℂ ∞ (fun w ↦ ℓ w i) V)
    (hXdiff : ∀ w ∈ V, ∀ i, DifferentiableAt ℂ (fun u ↦ X u i) w)
    (hX : ∀ w ∈ V, ∀ i, deriv (fun u ↦ X u i) w = (B w).mulVec (X w) i)
    (z : UpperHalfPlane) (hz : (z : ℂ) ∈ V) (hdet : (cyclicMatrix B ℓ z).det ≠ 0) :
    (Derivative.normalizedDerivOfComplex^[d + 1] (fun w ↦ scalarize ℓ X w)) z +
      ∑ j : Fin (d + 1), normalizedCoeffFromOrdinary (d + 1) j (scalarEquationCoeff B ℓ z j) *
        (Derivative.normalizedDerivOfComplex^[j] (fun w ↦ scalarize ℓ X w)) z = 0 := by
  apply (normalized_monic_equation_iff_ordinary (scalarize ℓ X) (d + 1)
    (fun j ↦ normalizedCoeffFromOrdinary (d + 1) j (scalarEquationCoeff B ℓ z j)) z).mpr
  simp only [ordinaryCoeffFromNormalized_normalizedCoeffFromOrdinary]
  exact scalarize_satisfies_equation_on B ℓ X V hV hB hℓ hXdiff hX z hz hdet

/-- Unique coefficients in the changing-weight Serre basis `serreIter k i`, obtained from
coefficients in the normalized-derivative basis through the unit triangular jet coordinate change
`normalizedCovariantJetMatrix`. Both vectors include the monic coefficient in degree `d`. -/
def serreCoeffFromNormalized (k : ℤ) (d : ℕ)
    (a : UpperHalfPlane → Fin (d + 1) → ℂ) (z : UpperHalfPlane) : Fin (d + 1) → ℂ :=
  (a z) ᵥ* (normalizedCovariantJetMatrix k (d + 1) z)⁻¹

/-- The converted Serre coefficients reproduce the original normalized coefficients. -/
theorem serreCoeffFromNormalized_vecMul (k : ℤ) (d : ℕ)
    (a : UpperHalfPlane → Fin (d + 1) → ℂ) (z : UpperHalfPlane) :
    (serreCoeffFromNormalized k d a z) ᵥ* normalizedCovariantJetMatrix k (d + 1) z = a z := by
  rw [serreCoeffFromNormalized, Matrix.vecMul_vecMul,
    Matrix.nonsing_inv_mul _ (by rw [normalizedCovariantJetMatrix_det]; exact isUnit_one),
    Matrix.vecMul_one]

/-- The basis change preserves the top coefficient; hence monic normalized equations become
monic equations in the changing-weight Serre basis. -/
@[simp]
theorem serreCoeffFromNormalized_last (k : ℤ) (d : ℕ)
    (a : UpperHalfPlane → Fin (d + 1) → ℂ) (z : UpperHalfPlane) :
    serreCoeffFromNormalized k d a z (Fin.last d) = a z (Fin.last d) := by
  have h := congrFun (serreCoeffFromNormalized_vecMul k d a z) (Fin.last d)
  change (∑ i, serreCoeffFromNormalized k d a z i *
      normalizedCovariantJetMatrix k (d + 1) z i (Fin.last d)) = a z (Fin.last d) at h
  rw [Finset.sum_eq_single (Fin.last d)] at h
  · simpa using h
  · intro i _ hi
    rw [normalizedCovariantJetMatrix_apply_eq_zero_of_lt k (d + 1) z i (Fin.last d)
      (Fin.lt_last_iff_ne_last.mpr hi), mul_zero]
  · simp

/-- The changing-weight Serre-basis conversion is unique. -/
theorem serreCoeffFromNormalized_unique (k : ℤ) (d : ℕ)
    (a : UpperHalfPlane → Fin (d + 1) → ℂ) (z : UpperHalfPlane)
    (b : Fin (d + 1) → ℂ)
    (hb : b ᵥ* normalizedCovariantJetMatrix k (d + 1) z = a z) :
    b = serreCoeffFromNormalized k d a z := by
  rw [serreCoeffFromNormalized, ← hb, Matrix.vecMul_vecMul,
    Matrix.mul_nonsing_inv _ (by rw [normalizedCovariantJetMatrix_det]; exact isUnit_one),
    Matrix.vecMul_one]

/-- Conversion of coefficients preserves the actual differential expression in the
changing-weight Serre basis. Only the germ of `F` at `z` is used: `F ∘ ofComplex` is analytic at
`z`, which holds for every function holomorphic on a neighbourhood of `z`. -/
theorem serreCoeffFromNormalized_equation {F : UpperHalfPlane → ℂ}
    (k : ℤ) (d : ℕ) (a : UpperHalfPlane → Fin (d + 1) → ℂ) (z : UpperHalfPlane)
    (hF : AnalyticAt ℂ (F ∘ ofComplex) (z : ℂ)) :
    (∑ i, serreCoeffFromNormalized k d a z i * serreIter k i F z) =
      ∑ j, a z j * (Derivative.normalizedDerivOfComplex^[j] F) z := by
  have hjet (i : Fin (d + 1)) : serreIter k i F z =
      (normalizedCovariantJetMatrix k (d + 1) z).mulVec
        (fun j : Fin (d + 1) ↦ (Derivative.normalizedDerivOfComplex^[(j : ℕ)] F) z) i := by
    rw [← normalizedCovariantJetEquiv_apply,
      normalizedCovariantJetEquiv_apply_normalizedJet k (d + 1) F z hF]
  simp_rw [hjet, Matrix.mulVec, dotProduct, mul_sum]
  rw [sum_comm]
  simp_rw [← mul_assoc, ← sum_mul]
  change (∑ j, (serreCoeffFromNormalized k d a z ᵥ* normalizedCovariantJetMatrix k (d + 1) z) j *
    (Derivative.normalizedDerivOfComplex^[(j : ℕ)] F) z) = _
  rw [serreCoeffFromNormalized_vecMul]

/-- The converted changing-weight Serre equation and normalized equation are equivalent in
both directions at `z`, for any `F` whose germ at `z` is holomorphic. -/
theorem serreCoeffFromNormalized_equation_iff {F : UpperHalfPlane → ℂ}
    (k : ℤ) (d : ℕ) (a : UpperHalfPlane → Fin (d + 1) → ℂ) (z : UpperHalfPlane)
    (hF : AnalyticAt ℂ (F ∘ ofComplex) (z : ℂ)) :
    (∑ i, serreCoeffFromNormalized k d a z i * serreIter k i F z) = 0 ↔
      (∑ j, a z j * (Derivative.normalizedDerivOfComplex^[j] F) z) = 0 := by
  rw [serreCoeffFromNormalized_equation k d a z hF]

/-- The actual local scalarization satisfies the converted changing-weight Serre equation at
every point of the upper half-plane lying in the open domain. The required holomorphy of the
scalarization near `z` is derived from the local hypotheses on `V`. -/
theorem scalarize_satisfies_serre_equation_on {d : ℕ}
    (B : ℂ → Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) (ℓ : ℂ → Row (d + 1))
    (X : ℂ → Fin (d + 1) → ℂ) (V : Set ℂ) (hV : IsOpen V)
    (hB : ∀ i j, ContDiffOn ℂ ∞ (fun w ↦ B w i j) V)
    (hℓ : ∀ i, ContDiffOn ℂ ∞ (fun w ↦ ℓ w i) V)
    (hXdiff : ∀ w ∈ V, ∀ i, DifferentiableAt ℂ (fun u ↦ X u i) w)
    (hX : ∀ w ∈ V, ∀ i, deriv (fun u ↦ X u i) w = (B w).mulVec (X w) i)
    (k : ℤ) (z : UpperHalfPlane) (hz : (z : ℂ) ∈ V)
    (hdet : (cyclicMatrix B ℓ z).det ≠ 0) :
    let a : UpperHalfPlane → Fin (d + 2) → ℂ := fun w ↦ Fin.lastCases 1
      (fun j ↦ normalizedCoeffFromOrdinary (d + 1) j (scalarEquationCoeff B ℓ w j))
    ∑ i, serreCoeffFromNormalized k (d + 1) a z i *
      serreIter k i (fun w ↦ scalarize ℓ X w) z = 0 := by
  dsimp only
  have hdiff : DifferentiableOn ℂ (scalarize ℓ X) V := fun w hw ↦
    (DifferentiableAt.fun_sum fun i _ ↦
      (((hℓ i w hw).contDiffAt (hV.mem_nhds hw)).differentiableAt (by simp)).mul
        (hXdiff w hw i)).differentiableWithinAt
  have hF : AnalyticAt ℂ ((fun w : UpperHalfPlane ↦ scalarize ℓ X w) ∘ ofComplex) (z : ℂ) := by
    refine (hdiff.analyticAt (hV.mem_nhds hz)).congr ?_
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
    simp only [Function.comp_apply, ofComplex_apply_of_im_pos hw, coe_mk]
  rw [serreCoeffFromNormalized_equation k (d + 1) _ z hF, Fin.sum_univ_castSucc]
  simp only [Fin.lastCases_castSucc, Fin.lastCases_last, one_mul]
  rw [add_comm]
  exact scalarize_satisfies_normalized_equation_on B ℓ X V hV hB hℓ hXdiff hX z hz hdet

end TauCeti.PolynomialCyclicScalarization
