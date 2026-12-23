/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Operator.RBounded.Hull
public import TauCeti.MeasureTheory.Integral.Bochner.Orbit
import Mathlib.MeasureTheory.Function.Holder

/-!
# L¹ integral means of operator families

The set `TauCeti.RBounded.l1IntegralMeans A` consists of bounded operators obtained
by integrating an operator field `A` against weights in the closed unit ball of
L¹. When each vector orbit is essentially bounded and strongly measurable,
every such weight defines an operator. If `A` takes values almost everywhere in
a family `S`, these integral means have family bound at most that of `S`, with
constant one.

The estimate holds for every field-symmetric probability law, including signs,
phases and Gaussians, at every output moment at least one and any input moment.
In particular it includes the infinite-moment endpoint for unit laws. There is
no operator-norm measurability or σ-finiteness assumption on the parameter space.
For a finite equal-moment family bound with a finite nonzero scalar moment,
strong measurability of each orbit suffices: singleton tests give its essential
bound. Constant fields on probability spaces show that the factor one is sharp.

The construction uses `TauCeti.orbitIntegralCLM`. The estimate uses the scalar
test `TauCeti.RBounded.familyBound_le_of_forall_enorm_apply_le`: each functional
of a weighted integral is bounded by the supremum of its values on the original
orbit. The exceptional set in an orbit formula may depend on the input vector.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Propositions 8.5.2–8.5.5, pp. 218–220.
-/

public section

open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal NNReal

namespace TauCeti.RBounded

variable {Ω 𝕜 X Y : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [RCLike 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
  [NormedSpace ℝ Y]
  {ν : Measure 𝕜} [IsProbabilityMeasure ν] {p q : ℝ≥0∞}
  {S : Set (X →L[𝕜] Y)}

/-- Bounded operators represented on every vector by integration against a
scalar weight in the L¹ unit ball. Weights are almost everywhere classes.
For essentially bounded, strongly measurable vector orbits, every weight in
that ball gives an operator (`exists_mem_l1IntegralMeans`). -/
def l1IntegralMeans (A : Ω → X →L[𝕜] Y) : Set (X →L[𝕜] Y) :=
  {T | ∃ φ : Lp 𝕜 1 μ, ‖φ‖ ≤ 1 ∧
    ∀ x, Integrable (fun t ↦ φ t • A t x) μ ∧ T x = ∫ t, φ t • A t x ∂μ}

/-- Membership in the family of L¹ integral means is the vectorwise integral formula. -/
@[simp]
theorem mem_l1IntegralMeans_iff (A : Ω → X →L[𝕜] Y) (T : X →L[𝕜] Y) :
    T ∈ l1IntegralMeans (μ := μ) A ↔
      ∃ φ : Lp 𝕜 1 μ, ‖φ‖ ≤ 1 ∧
        ∀ x, Integrable (fun t ↦ φ t • A t x) μ ∧ T x = ∫ t, φ t • A t x ∂μ := Iff.rfl

/-- **L¹ integral means preserve family bounds.** If `A` belongs almost everywhere
to `S`, its L¹ integral means have family bound at most that of `S`.
This holds for every field-symmetric law,
output moment `1 ≤ p`, and input moment `q`. -/
theorem familyBound_l1IntegralMeans_le [CompleteSpace Y]
    (hν : SymmetricLaw 𝕜 id ν) (hp : 1 ≤ p)
    (A : Ω → X →L[𝕜] Y) (hS : ∀ᵐ t ∂μ, A t ∈ S) :
    familyBound ν p q (l1IntegralMeans (μ := μ) A) ≤ familyBound ν p q S := by
  refine familyBound_le_of_forall_enorm_apply_le hν hp ?_
  rintro T ⟨φ, hφ, hT⟩ x f
  have hφ1 : (∫⁻ t, ‖φ t‖ₑ ∂μ) ≤ 1 := by
    rw [← eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable φ), ← Lp.eNorm_def]
    simpa only [← ofReal_norm, ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hφ
  rw [(hT x).2, ← f.integral_comp_comm (hT x).1]
  calc
    ‖∫ t, f (φ t • A t x) ∂μ‖ₑ ≤ ∫⁻ t, ‖f (φ t • A t x)‖ₑ ∂μ :=
      eNorm_integral_le_lintegral_eNorm _
    _ ≤ ∫⁻ t, ‖φ t‖ₑ * (⨆ U ∈ S, ‖f (U x)‖ₑ) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hS] with t ht
      simp only [map_smul, eNorm_smul]
      gcongr
      exact le_iSup₂_of_le (A t) ht le_rfl
    _ = (∫⁻ t, ‖φ t‖ₑ ∂μ) * (⨆ U ∈ S, ‖f (U x)‖ₑ) :=
      lintegral_mul_const'' _ (Lp.aestronglyMeasurable φ).eNorm
    _ ≤ 1 * (⨆ U ∈ S, ‖f (U x)‖ₑ) := by gcongr
    _ = _ := one_mul _

variable [CompleteSpace Y]

/-- Every scalar weight in the L¹ unit ball defines a bounded integral mean
when each vector orbit is essentially bounded and strongly measurable.
The integral exists separately on every vector. -/
theorem exists_mem_l1IntegralMeans [CompleteSpace X] [IsScalarTower ℝ 𝕜 Y]
    (A : Ω → X →L[𝕜] Y)
    (hA : ∀ x, MemLp (fun t ↦ A t x) ∞ μ) (φ : Lp 𝕜 1 μ) (hφ : ‖φ‖ ≤ 1) :
    ∃ T ∈ l1IntegralMeans (μ := μ) A,
      ∀ x, Integrable (fun t ↦ φ t • A t x) μ ∧ T x = ∫ t, φ t • A t x ∂μ := by
  have hint (x : X) : Integrable (fun t ↦ φ t • A t x) μ :=
    memLp_one_iff_integrable.1 ((Lp.memLp φ).smul (hA x))
  let T := orbitIntegralCLM (fun t ↦ φ t • A t) hint
  have hT (x : X) : Integrable (fun t ↦ φ t • A t x) μ ∧ T x = ∫ t, φ t • A t x ∂μ :=
    ⟨hint x, orbitIntegralCLM_apply _ _ x⟩
  exact ⟨T, ⟨φ, hφ, hT⟩, hT⟩

/-- For a finite family bound, strong measurability of the vector orbits suffices
for existence and the constant-one estimate for all L¹ integral means.
A finite nonzero scalar moment ensures that singleton tests bound the orbits. -/
theorem exists_l1IntegralMeans_of_familyBound_ne_top [CompleteSpace X] [IsScalarTower ℝ 𝕜 Y]
    (hν : SymmetricLaw 𝕜 id ν)
    (hp : 1 ≤ p) (h0 : eLpNorm id p ν ≠ 0) (htop : eLpNorm id p ν ≠ ∞)
    (A : Ω → X →L[𝕜] Y) (hA : ∀ x, AEStronglyMeasurable (fun t ↦ A t x) μ)
    (hS : ∀ᵐ t ∂μ, A t ∈ S) (hR : familyBound ν p p S ≠ ∞) :
    (∀ φ : Lp 𝕜 1 μ, ‖φ‖ ≤ 1 → ∃ T ∈ l1IntegralMeans (μ := μ) A,
      ∀ x, Integrable (fun t ↦ φ t • A t x) μ ∧ T x = ∫ t, φ t • A t x ∂μ) ∧
      familyBound ν p p (l1IntegralMeans (μ := μ) A) ≤ familyBound ν p p S := by
  let B : ℝ≥0 := (familyBound ν p p S).toNNReal
  have hB : (B : ℝ≥0∞) = familyBound ν p p S := ENNReal.coe_toNNReal hR
  have hmem (x : X) : MemLp (fun t ↦ A t x) ∞ μ := by
    refine memLp_top_of_bound_eNorm (hA x) (B * ‖x‖₊) ?_
    filter_upwards [hS] with t ht
    calc
      ‖A t x‖ₑ ≤ ‖A t‖ₑ * ‖x‖ₑ := (A t).le_opENorm x
      _ ≤ familyBound ν p p S * ‖x‖ₑ :=
        mul_le_mul' (eNorm_le_familyBound h0 htop ht) le_rfl
      _ = _ := by rw [ENNReal.coe_mul, hB, eNorm_eq_nnNorm]
  exact ⟨fun φ hφ ↦ exists_mem_l1IntegralMeans A hmem φ hφ,
    familyBound_l1IntegralMeans_le hν hp A hS⟩

/-- The constant one in the L¹ integral-means estimate is sharp: on a probability
parameter space, the integral means of a constant field have family bound
exactly the norm of its value. -/
theorem familyBound_l1IntegralMeans_const [IsProbabilityMeasure μ]
    (hν : SymmetricLaw 𝕜 id ν) (hp : 1 ≤ p)
    (h0 : eLpNorm id p ν ≠ 0) (htop : eLpNorm id p ν ≠ ∞) (T : X →L[𝕜] Y) :
    familyBound ν p p (l1IntegralMeans (μ := μ) (fun _ : Ω ↦ T)) = ‖T‖ₑ := by
  refine le_antisymm ?_ ?_
  · exact (familyBound_l1IntegralMeans_le hν hp (fun _ : Ω ↦ T)
      (.of_forall fun _ ↦ rfl)).trans
      (familyBound_singleton_le T)
  let φ : Lp 𝕜 1 μ := (memLp_const (p := 1) (μ := μ) (1 : 𝕜)).toLp (fun _ ↦ 1)
  have hφ : ‖φ‖ ≤ 1 := by
    rw [Lp.norm_toLp, eLpNorm_const' _ one_ne_zero ENNReal.one_ne_top]
    simp
  apply eNorm_le_familyBound h0 htop
  refine ⟨φ, hφ, fun x ↦ ⟨memLp_one_iff_integrable.1
    ((Lp.memLp φ).smul (memLp_top_const (T x))), ?_⟩⟩
  calc
    T x = ∫ _ : Ω, (1 : 𝕜) • T x ∂μ := by simp
    _ = ∫ t, φ t • T x ∂μ :=
      integral_congr_ae (((memLp_const (p := 1) (μ := μ) (1 : 𝕜)).coeFn_toLp.fun_comp
        fun z ↦ z • T x).symm)

end TauCeti.RBounded
