/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Operator.RBounded.Hull
public import TauCeti.MeasureTheory.Integral.Bochner.Orbit
import TauCeti.MeasureTheory.Function.Holder

/-!
# Integral means of operator families

The set `TauCeti.RBounded.integralMeans a μ A` consists of bounded operators obtained
by integrating an operator field `A` against scalar weights in the closed unit ball
of `Lᵃ(μ)`. For Banach spaces `X` and `Y`, if every vector orbit lies in `Lʳ` for
the conjugate exponent `r` of `a`, every such weight defines an operator,
namely the orbitwise integral `TauCeti.orbitIntegralCLM`.

For `a = 1`, if `A` takes values almost everywhere in a family `S`, these integral
means have family bound at most that of `S`, with constant one. The estimate holds
for every field-symmetric probability law, including signs, phases and Gaussians,
at every output moment at least one and any input moment. In particular it
includes the infinite-moment endpoint for unit laws. There is no operator-norm
measurability or σ-finiteness assumption on the parameter space.
When the equal-moment family bound of `S` is finite and the scalar moment is finite
and nonzero, strong measurability of each orbit puts it in `L∞`: singleton tests
give its essential bound. Constant fields on finite nonzero parameter spaces show
that the factor one is sharp.

The estimate uses the scalar test `TauCeti.RBounded.familyBound_le_of_forall_enorm_apply_le`:
each functional of a weighted integral is bounded by the supremum of its values on
the original orbit. Integrability and the integral formula are required separately
for each input vector, while `A t ∈ S` is required outside a single null set.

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
  {ν : Measure 𝕜} [IsProbabilityMeasure ν] {a r p q : ℝ≥0∞}
  {S : Set (X →L[𝕜] Y)}

/-- Bounded operators represented on every vector by integration against a
scalar weight in the closed unit ball of `Lᵃ(μ)`. Weights are almost everywhere
classes. For Banach spaces, if every vector orbit lies in the conjugate Lebesgue
space, every weight in that ball gives an operator
(`orbitIntegralCLM_mem_integralMeans`, `MeasureTheory.MemLp.integrable_smul`). -/
def integralMeans (a : ℝ≥0∞) (μ : Measure Ω) (A : Ω → X →L[𝕜] Y) : Set (X →L[𝕜] Y) :=
  {T | ∃ φ : Lp 𝕜 a μ, ‖φ‖ ≤ 1 ∧
    ∀ x, Integrable (fun t ↦ φ t • A t x) μ ∧ T x = ∫ t, φ t • A t x ∂μ}

/-- Membership in the family of integral means is the vectorwise integral formula. -/
@[simp]
theorem mem_integralMeans_iff (A : Ω → X →L[𝕜] Y) (T : X →L[𝕜] Y) :
    T ∈ integralMeans a μ A ↔
      ∃ φ : Lp 𝕜 a μ, ‖φ‖ ≤ 1 ∧
        ∀ x, Integrable (fun t ↦ φ t • A t x) μ ∧ T x = ∫ t, φ t • A t x ∂μ := Iff.rfl

/-- Membership in the family of integral means can be expressed using a function
weight in `Lᵃ` with extended norm at most one, without choosing an `Lp` class. -/
theorem mem_integralMeans_iff_exists_memLp (A : Ω → X →L[𝕜] Y) (T : X →L[𝕜] Y) :
    T ∈ integralMeans a μ A ↔
      ∃ φ : Ω → 𝕜, MemLp φ a μ ∧ eLpNorm φ a μ ≤ 1 ∧
        ∀ x, Integrable (fun t ↦ φ t • A t x) μ ∧ T x = ∫ t, φ t • A t x ∂μ := by
  rw [mem_integralMeans_iff]
  constructor
  · rintro ⟨φ, hφ, hT⟩
    refine ⟨φ, Lp.memLp φ, ?_, hT⟩
    apply (ENNReal.toReal_le_toReal (Lp.eLpNorm_ne_top φ) ENNReal.one_ne_top).1
    simpa only [← Lp.norm_def, ENNReal.toReal_one] using hφ
  · rintro ⟨φ, hφ, hφ1, hT⟩
    refine ⟨hφ.toLp φ, ?_, fun x ↦ ?_⟩
    · rw [Lp.norm_toLp]
      exact ENNReal.toReal_le_coe_of_le_coe hφ1
    · have hx : (fun t ↦ hφ.toLp φ t • A t x) =ᵐ[μ] fun t ↦ φ t • A t x := by
        filter_upwards [hφ.coeFn_toLp] with t ht
        rw [ht]
      exact ⟨(hT x).1.congr hx.symm, (hT x).2.trans (integral_congr_ae hx.symm)⟩

/-- Integral means depend on the operator field only through its vector orbits up to
null sets. The exceptional null set may depend on the vector. -/
theorem integralMeans_congr {A B : Ω → X →L[𝕜] Y}
    (h : ∀ x, (fun t ↦ A t x) =ᵐ[μ] fun t ↦ B t x) :
    integralMeans a μ A = integralMeans a μ B := by
  have key {A B : Ω → X →L[𝕜] Y} (h : ∀ x, (fun t ↦ A t x) =ᵐ[μ] fun t ↦ B t x) :
      integralMeans a μ A ⊆ integralMeans a μ B := by
    rintro T ⟨φ, hφ, hT⟩
    refine ⟨φ, hφ, fun x ↦ ?_⟩
    have hx : (fun t ↦ φ t • A t x) =ᵐ[μ] fun t ↦ φ t • B t x := by
      filter_upwards [h x] with t ht
      rw [ht]
    exact ⟨(hT x).1.congr hx, (hT x).2.trans (integral_congr_ae hx)⟩
  exact (key h).antisymm (key fun x ↦ (h x).symm)

/-- **L¹ integral means preserve family bounds.** If `A` belongs almost everywhere
to `S`, its L¹ integral means have family bound at most that of `S`.
This holds for every field-symmetric law,
output moment `1 ≤ p`, and input moment `q`. -/
theorem familyBound_integralMeans_one_le [CompleteSpace Y]
    (hν : SymmetricLaw 𝕜 id ν) (hp : 1 ≤ p)
    (A : Ω → X →L[𝕜] Y) (hS : ∀ᵐ t ∂μ, A t ∈ S) :
    familyBound ν p q (integralMeans 1 μ A) ≤ familyBound ν p q S := by
  refine familyBound_le_of_forall_enorm_apply_le hν hp ?_
  rintro T ⟨φ, hφ, hT⟩ x f
  have hφ1 : (∫⁻ t, ‖φ t‖ₑ ∂μ) ≤ 1 := by
    rw [← L1.ofReal_norm_eq_lintegral]
    exact ENNReal.ofReal_le_one.2 hφ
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

omit [NormedSpace ℝ Y] [IsProbabilityMeasure ν] in
/-- If `A` lies almost everywhere in `S`, its vector orbits are strongly measurable,
and the equal-moment family bound of `S` is finite for a finite nonzero scalar
moment, then every vector orbit is essentially bounded. Singleton tests bound the
operators in `S`. -/
theorem memLp_top_apply_of_familyBound_ne_top
    (h0 : eLpNorm id p ν ≠ 0) (htop : eLpNorm id p ν ≠ ∞)
    {A : Ω → X →L[𝕜] Y} (hA : ∀ x, AEStronglyMeasurable (fun t ↦ A t x) μ)
    (hS : ∀ᵐ t ∂μ, A t ∈ S) (hR : familyBound ν p p S ≠ ∞) (x : X) :
    MemLp (fun t ↦ A t x) ∞ μ := by
  let B : ℝ≥0 := (familyBound ν p p S).toNNReal
  have hB : (B : ℝ≥0∞) = familyBound ν p p S := ENNReal.coe_toNNReal hR
  refine memLp_top_of_bound_eNorm (hA x) (B * ‖x‖₊) ?_
  filter_upwards [hS] with t ht
  calc
    ‖A t x‖ₑ ≤ ‖A t‖ₑ * ‖x‖ₑ := (A t).le_opENorm x
    _ ≤ familyBound ν p p S * ‖x‖ₑ :=
      mul_le_mul' (eNorm_le_familyBound h0 htop ht) le_rfl
    _ = _ := by rw [ENNReal.coe_mul, hB, eNorm_eq_nnNorm]

variable [CompleteSpace Y]

/-- For Banach spaces, the orbitwise integral against a weight in the closed unit ball
of `Lᵃ` is an integral mean. -/
theorem orbitIntegralCLM_mem_integralMeans [CompleteSpace X] [IsScalarTower ℝ 𝕜 Y]
    (A : Ω → X →L[𝕜] Y) (φ : Lp 𝕜 a μ) (hφ : ‖φ‖ ≤ 1)
    (h : ∀ x, Integrable (fun t ↦ φ t • A t x) μ) :
    orbitIntegralCLM (fun t ↦ φ t • A t) h ∈ integralMeans a μ A :=
  ⟨φ, hφ, fun x ↦ ⟨h x, orbitIntegralCLM_apply _ h x⟩⟩

/-- For Banach spaces, if every vector orbit lies in `Lʳ`, every weight in the closed
unit ball of the conjugate space `Lᵃ` defines an integral mean. -/
theorem exists_mem_integralMeans [CompleteSpace X] [IsScalarTower ℝ 𝕜 Y]
    [ENNReal.HolderTriple a r 1] (A : Ω → X →L[𝕜] Y)
    (hA : ∀ x, MemLp (fun t ↦ A t x) r μ) (φ : Lp 𝕜 a μ) (hφ : ‖φ‖ ≤ 1) :
    ∃ T ∈ integralMeans a μ A, ∀ x, T x = ∫ t, φ t • A t x ∂μ :=
  ⟨_, orbitIntegralCLM_mem_integralMeans A φ hφ (fun x ↦ (Lp.memLp φ).integrable_smul (hA x)),
    orbitIntegralCLM_apply _ _⟩

/-- The constant one in the L¹ integral-means estimate is sharp: on a finite nonzero
parameter space, the integral means of a constant field have family bound
exactly the norm of its value. The normalized constant weight recovers it. -/
theorem familyBound_integralMeans_one_const [IsFiniteMeasure μ] [NeZero μ]
    (hν : SymmetricLaw 𝕜 id ν) (hp : 1 ≤ p)
    (h0 : eLpNorm id p ν ≠ 0) (htop : eLpNorm id p ν ≠ ∞) (T : X →L[𝕜] Y) :
    familyBound ν p p (integralMeans 1 μ (fun _ : Ω ↦ T)) = ‖T‖ₑ := by
  refine le_antisymm ?_ ?_
  · exact (familyBound_integralMeans_one_le hν hp (fun _ : Ω ↦ T)
      (.of_forall fun _ ↦ rfl)).trans
      (familyBound_singleton_le T)
  have hμ : 0 < μ.real univ := measureReal_univ_pos
  let c : 𝕜 := ((μ.real univ)⁻¹ : ℝ)
  let φ : Lp 𝕜 1 μ := Lp.const 1 μ c
  have hφ : ‖φ‖ ≤ 1 := by
    refine (Lp.norm_const_le _ _ _).trans_eq ?_
    simp [c, abs_of_pos hμ, inv_mul_cancel₀ hμ.ne']
  apply eNorm_le_familyBound h0 htop
  refine ⟨φ, hφ, fun x ↦ ⟨(L1.integrable_coeFn φ).smul_const (T x), ?_⟩⟩
  rw [integral_smul_const, integral_congr_ae (Lp.coeFn_const 1 μ c)]
  simp only [Function.const_apply]
  rw [integral_const, RCLike.real_smul_eq_coe_mul, ← RCLike.ofReal_mul,
    mul_inv_cancel₀ hμ.ne', RCLike.ofReal_one, one_smul]

end TauCeti.RBounded
