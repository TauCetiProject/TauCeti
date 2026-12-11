/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.PaleyWalsh.Cube
import TauCeti.Probability.Martingale.PaleyWalsh.InitialValue

/-!
# Finite Paley–Walsh bounds and their optimal constants

`TauCeti.UMD.CubeBound 𝕜 E p C` says that every deterministic unimodular transform of a
zero-start finite Paley–Walsh path has terminal Lᵖ seminorm at most `C` times that of the
original path. The tests use uniform probability on finite Boolean cubes. Their least
constant `beta` is an extended nonnegative real, equal to infinity if no finite bound exists.
Every finite upper bound on `beta` is admissible, so a finite optimal constant is attained.

Linear isometric embeddings pull bounds back to their source; isometric equivalences
preserve the optimal constant. A one-step path forces every admissible bound to be at
least one when the fibre has nontrivial topology and the exponent is nonzero.
The finite-prefix law identifies these tests with estimates for paths driven by arbitrary
independent fair bits, without assuming completeness of the fibre.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §4.2, pp. 281–285.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace TauCeti.UMD

variable (𝕜 E : Type*) [NormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- A common terminal Lᵖ bound for all finite Paley–Walsh transforms by deterministic
scalar phases. Both seminorms use uniform probability on the length-`n` Boolean cube.
Only the first `n` amplitudes and coefficients enter each test. -/
def CubeBound (p : ℝ≥0∞) (C : ℝ≥0) : Prop :=
  ∀ (n : ℕ) (v : (k : ℕ) → (Fin k → Bool) → E) (c : ℕ → 𝕜), (∀ k, ‖c k‖ = 1) →
    eLpNorm (paleyWalshCube 0 (fun k a ↦ c k • v k a) n) p (uniformOn Set.univ) ≤
      C * eLpNorm (paleyWalshCube 0 v n) p (uniformOn Set.univ)

/-- The least finite cube bound, with value infinity if no finite bound exists. -/
def beta (p : ℝ≥0∞) : ℝ≥0∞ := ⨅ C : {C : ℝ≥0 // CubeBound 𝕜 E p C}, (C.val : ℝ≥0∞)

variable {𝕜 E} {p : ℝ≥0∞} {C D : ℝ≥0}

/-- Characterization of an admissible finite cube bound by its phase tests. -/
theorem cubeBound_iff : CubeBound 𝕜 E p C ↔
    ∀ (n : ℕ) (v : (k : ℕ) → (Fin k → Bool) → E) (c : ℕ → 𝕜), (∀ k, ‖c k‖ = 1) →
      eLpNorm (paleyWalshCube 0 (fun k a ↦ c k • v k a) n) p (uniformOn Set.univ) ≤
        C * eLpNorm (paleyWalshCube 0 v n) p (uniformOn Set.univ) := (Iff.rfl)

/-- A larger constant preserves admissibility. -/
theorem CubeBound.mono (h : CubeBound 𝕜 E p C) (hCD : C ≤ D) : CubeBound 𝕜 E p D := by
  intro n v c hc
  exact (h n v c hc).trans (mul_le_mul_left (by exact_mod_cast hCD) _)

/-- The infimum defining the optimal bound. -/
theorem beta_def : beta 𝕜 E p =
    ⨅ C : {C : ℝ≥0 // CubeBound 𝕜 E p C}, (C.val : ℝ≥0∞) := (rfl)

/-- Every admissible constant bounds the optimal constant from above. -/
theorem CubeBound.beta_le (h : CubeBound 𝕜 E p C) : beta 𝕜 E p ≤ C := by
  rw [beta_def]
  exact iInf_le_of_le ⟨C, h⟩ le_rfl

/-- Lower bounds on the optimal constant are exactly lower bounds on all admissible constants. -/
theorem le_beta_iff {b : ℝ≥0∞} : b ≤ beta 𝕜 E p ↔
    ∀ C : ℝ≥0, CubeBound 𝕜 E p C → b ≤ C := by
  simp only [beta_def, le_iInf_iff, Subtype.forall]

/-- A finite constant is admissible exactly when it bounds the infimum. In particular,
a finite optimal constant is attained, rather than merely approached by admissible bounds. -/
theorem cubeBound_iff_beta_le : CubeBound 𝕜 E p C ↔ beta 𝕜 E p ≤ C := by
  refine ⟨CubeBound.beta_le, fun h ↦ ?_⟩
  rw [beta_def] at h
  obtain ⟨D, _⟩ := iInf_lt_iff.mp (h.trans_lt ENNReal.coe_lt_top :
    (⨅ D : {D : ℝ≥0 // CubeBound 𝕜 E p D}, (D.val : ℝ≥0∞)) < ∞)
  have : Nonempty {D : ℝ≥0 // CubeBound 𝕜 E p D} := ⟨D⟩
  intro n v c hc
  have hfinite : eLpNorm (paleyWalshCube 0 v n) p (uniformOn Set.univ) ≠ ∞ := by
    have heq : eLpNorm (paleyWalshCube 0 v n) p (uniformOn Set.univ) =
        eLpNorm (fun e ↦ ‖paleyWalshCube 0 v n e‖) p (uniformOn Set.univ) :=
      eLpNorm_congr_eNorm_ae .of_discrete .of_discrete (.of_forall fun _ ↦ by simp)
    rw [heq]
    exact (eLpNorm_lt_top_of_finite .of_discrete).ne
  calc
    _ ≤ (⨅ D : {D : ℝ≥0 // CubeBound 𝕜 E p D}, (D.val : ℝ≥0∞)) *
        eLpNorm (paleyWalshCube 0 v n) p (uniformOn Set.univ) := by
      rw [ENNReal.iInf_mul (by simp [hfinite])]
      exact le_iInf fun D ↦ D.property n v c hc
    _ ≤ C * eLpNorm (paleyWalshCube 0 v n) p (uniformOn Set.univ) :=
      mul_le_mul_left h _

/-- If the optimal constant is finite, its nonnegative real value is admissible. -/
theorem cubeBound_beta_toNNReal (h : beta 𝕜 E p ≠ ∞) :
    CubeBound 𝕜 E p (beta 𝕜 E p).toNNReal := by
  rw [cubeBound_iff_beta_le, ENNReal.coe_toNNReal h]

/-- Existence of a finite cube bound is equivalent to finiteness of the optimal constant. -/
theorem beta_ne_top_iff : beta 𝕜 E p ≠ ∞ ↔ ∃ C : ℝ≥0, CubeBound 𝕜 E p C := by
  constructor
  · intro h
    exact ⟨_, cubeBound_beta_toNNReal h⟩
  · rintro ⟨C, hC⟩
    exact ne_top_of_le_ne_top ENNReal.coe_ne_top hC.beta_le

/-- Every space has optimal constant zero at exponent zero, where the Lᵖ seminorm vanishes. -/
@[simp]
theorem beta_zero : beta 𝕜 E 0 = 0 := by
  apply le_antisymm _ zero_le
  exact CubeBound.beta_le (C := 0) (by intro n v c _; simp [eLpNorm_exponent_zero .of_discrete])

/-- On a fibre with zero seminorm all finite cube tests have bound zero. -/
theorem cubeBound_zero_of_indiscreteTopology [IndiscreteTopology E] :
    CubeBound 𝕜 E p 0 := by
  intro n v c _
  simp only [ENNReal.coe_zero, zero_mul, nonpos_iff_eq_zero]
  exact eLpNorm_zero_of_ae_eNorm_zero' .of_discrete
    (.of_forall fun e ↦ by simp [eNorm, indiscreteTopology_iff_forall_nnNorm_eq_zero.mp ‹_›])

/-- A zero-seminorm fibre has optimal constant zero. -/
@[simp]
theorem beta_of_indiscreteTopology [IndiscreteTopology E] : beta 𝕜 E p = 0 :=
  le_antisymm cubeBound_zero_of_indiscreteTopology.beta_le zero_le

/-- A one-step path in a fibre of nontrivial topology forces every admissible constant
to be at least one, at any nonzero exponent. -/
theorem CubeBound.one_le [NontrivialTopology E] (h : CubeBound 𝕜 E p C) (hp : p ≠ 0) :
    1 ≤ C := by
  obtain ⟨x, hx⟩ := exists_nnNorm_ne_zero E
  have hnorm : eLpNorm (paleyWalshCube 0 (fun _ _ ↦ x) 1) p (uniformOn Set.univ) =
      (‖x‖₊ : ℝ≥0∞) := by
    calc
      _ = eLpNorm (fun _ : Fin 1 → Bool ↦ (‖x‖₊ : ℝ≥0∞)) p (uniformOn Set.univ) := by
        refine eLpNorm_congr_eNorm_ae .of_discrete .of_discrete (.of_forall fun e ↦ ?_)
        simp only [paleyWalshCube_apply, zero_add, Fin.sum_univ_one]
        split <;> simp [eNorm]
      _ = _ := by simp [eLpNorm_const _ hp (NeZero.ne _)]
  have htest := h 1 (fun _ _ ↦ x) (fun _ ↦ 1) (fun _ ↦ norm_one)
  simp only [one_smul, hnorm] at htest
  exact_mod_cast (ENNReal.mul_le_mul_iff_left (by simpa using hx) ENNReal.coe_ne_top).mp
    (by simpa using htest : (1 : ℝ≥0∞) * ‖x‖₊ ≤ (C : ℝ≥0∞) * ‖x‖₊)

/-- The optimal bound is at least one at every nonzero exponent on a fibre with
nontrivial topology. -/
theorem one_le_beta [NontrivialTopology E] (hp : p ≠ 0) : 1 ≤ beta 𝕜 E p :=
  le_beta_iff.mpr fun _ h ↦ by exact_mod_cast h.one_le hp

/-- Linear isometric embeddings pull an admissible bound back to their source. -/
theorem CubeBound.of_linearIsometry {G : Type*} [SeminormedAddCommGroup G]
    [NormedSpace 𝕜 G] (h : CubeBound 𝕜 G p C) (T : E →ₗᵢ[𝕜] G) :
    CubeBound 𝕜 E p C := by
  intro n v c hc
  have hnorm (a : (k : ℕ) → (Fin k → Bool) → E) :
      eLpNorm (paleyWalshCube 0 (fun k e ↦ T (a k e)) n) p (uniformOn Set.univ) =
        eLpNorm (paleyWalshCube 0 a n) p (uniformOn Set.univ) := by
    refine eLpNorm_congr_eNorm_ae .of_discrete .of_discrete (.of_forall fun e ↦ ?_)
    rw [← T.map_zero, ← map_paleyWalshCube T]
    exact T.eNorm_map _
  have htest := h n (fun k e ↦ T (v k e)) c hc
  simp_rw [← T.map_smul] at htest
  rwa [hnorm, hnorm] at htest

/-- Uniform finite prefix laws transport cube bounds to zero-start paths. -/
theorem CubeBound.eLpNorm_paleyWalshProcess_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {r : ℕ → Ω → Bool} (h : CubeBound 𝕜 E p C)
    (n : ℕ) (v : (k : ℕ) → (Fin k → Bool) → E) (c : ℕ → 𝕜) (hc : ∀ k, ‖c k‖ = 1)
    (hr : AEMeasurable (bitPrefix r n) μ)
    (hlaw : μ.map (bitPrefix r n) = uniformOn Set.univ) :
    eLpNorm (paleyWalshProcess r 0 (fun k a ↦ c k • v k a) n) p μ ≤
      C * eLpNorm (paleyWalshProcess r 0 v n) p μ := by
  rw [eLpNorm_paleyWalshProcess_eq_cube _ _ _ _ hr hlaw,
    eLpNorm_paleyWalshProcess_eq_cube _ _ _ _ hr hlaw]
  exact h n v c hc

/-- A cube bound has the same constant for paths driven by any independent fair signs. -/
theorem CubeBound.eLpNorm_paleyWalshProcess_le_of_independent {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {r : ℕ → Ω → Bool} (h : CubeBound 𝕜 E p C)
    (hr : ∀ i, Measurable (r i)) (hind : iIndepFun r μ)
    (hfair : ∀ i b, μ (r i ⁻¹' {b}) = 2⁻¹)
    (n : ℕ) (v : (k : ℕ) → (Fin k → Bool) → E) (c : ℕ → 𝕜) (hc : ∀ k, ‖c k‖ = 1) :
    eLpNorm (paleyWalshProcess r 0 (fun k a ↦ c k • v k a) n) p μ ≤
      C * eLpNorm (paleyWalshProcess r 0 v n) p μ :=
  h.eLpNorm_paleyWalshProcess_le n v c hc (measurable_bitPrefix hr n).aemeasurable
    (map_bitPrefix_eq_uniformOn hr hind hfair n)

/-- On any realization with uniform finite prefix laws, the zero-start path tests characterize
exactly the same admissible constants as the finite uniform cubes. -/
theorem cubeBound_iff_paleyWalshProcess_transform_bound_zero_start {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {r : ℕ → Ω → Bool}
    (hr : ∀ n, AEMeasurable (bitPrefix r n) μ)
    (hlaw : ∀ n, μ.map (bitPrefix r n) = uniformOn Set.univ) :
    CubeBound 𝕜 E p C ↔
      ∀ (n : ℕ) (v : (k : ℕ) → (Fin k → Bool) → E) (c : ℕ → 𝕜), (∀ k, ‖c k‖ = 1) →
        eLpNorm (paleyWalshProcess r 0 (fun k a ↦ c k • v k a) n) p μ ≤
          C * eLpNorm (paleyWalshProcess r 0 v n) p μ := by
  refine ⟨fun h n v c hc ↦ h.eLpNorm_paleyWalshProcess_le n v c hc (hr n) (hlaw n), ?_⟩
  intro h n v c hc
  have htest := h n v c hc
  rwa [eLpNorm_paleyWalshProcess_eq_cube _ _ _ _ (hr n) (hlaw n),
    eLpNorm_paleyWalshProcess_eq_cube _ _ _ _ (hr n) (hlaw n)] at htest

/-- On any realization of independent fair bits, the zero-start path tests characterize
exactly the same admissible constants as the finite uniform cubes. -/
theorem cubeBound_iff_paleyWalshProcess_transform_bound_zero_start_of_independent
    {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {r : ℕ → Ω → Bool} (hr : ∀ i, Measurable (r i))
    (hind : iIndepFun r μ) (hfair : ∀ i b, μ (r i ⁻¹' {b}) = 2⁻¹) :
    CubeBound 𝕜 E p C ↔
      ∀ (n : ℕ) (v : (k : ℕ) → (Fin k → Bool) → E) (c : ℕ → 𝕜), (∀ k, ‖c k‖ = 1) →
        eLpNorm (paleyWalshProcess r 0 (fun k a ↦ c k • v k a) n) p μ ≤
          C * eLpNorm (paleyWalshProcess r 0 v n) p μ :=
  cubeBound_iff_paleyWalshProcess_transform_bound_zero_start
    (fun n ↦ (measurable_bitPrefix hr n).aemeasurable)
    (map_bitPrefix_eq_uniformOn hr hind hfair)

/-- Transforming the initial value as well as the differences gives exactly the finite
cube bound, with no change of constant, for any sequence with uniform finite prefix laws. -/
theorem cubeBound_iff_paleyWalshProcess_transform_bound_with_initial_value
    {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {r : ℕ → Ω → Bool}
    (hr : ∀ n, AEMeasurable (bitPrefix r n) μ)
    (hlaw : ∀ n, μ.map (bitPrefix r n) = uniformOn Set.univ) :
    CubeBound 𝕜 E p C ↔
      ∀ (n : ℕ) (x : E) (v : (k : ℕ) → (Fin k → Bool) → E) (c : ℕ → 𝕜),
        (∀ k, ‖c k‖ = 1) →
        eLpNorm (paleyWalshProcess r (c 0 • x) (fun k a ↦ c (k + 1) • v k a) n) p μ ≤
          C * eLpNorm (paleyWalshProcess r x v n) p μ := by
  have hpi (k : ℕ) : uniformOn (Set.univ : Set (Fin k → Bool)) =
      Measure.pi (fun _ : Fin k ↦ uniformOn (Set.univ : Set Bool)) := by
    simpa only [Set.pi_univ] using
      (uniformOn_pi (f := fun _ : Fin k ↦ (Set.univ : Set Bool)))
  have htail (n : ℕ) : MeasurePreserving
      (Fin.tail : (Fin (n + 1) → Bool) → (Fin n → Bool))
      (uniformOn Set.univ) (uniformOn Set.univ) := by
    simpa only [hpi, Function.comp_def, MeasurableEquiv.piFinSuccAbove_apply,
      Fin.insertNthEquiv_zero, Fin.consEquiv_symm_apply, Fin.succAbove_zero, ← Fin.tail_def] using
      (measurePreserving_snd (μ := uniformOn (Set.univ : Set Bool))
        (ν := Measure.pi fun _ : Fin n ↦ uniformOn (Set.univ : Set Bool))).comp
        (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦
          uniformOn (Set.univ : Set Bool)) 0)
  have hshift (n : ℕ) :
      IdentDistrib (bitPrefix (fun k ↦ r (k + 1)) n) (bitPrefix r n) μ μ := by
    have heq : bitPrefix (fun k ↦ r (k + 1)) n = Fin.tail ∘ bitPrefix r (n + 1) := by
      ext ω i
      simp [Fin.tail_def]
    refine ⟨heq ▸ (htail n).measurable.comp_aemeasurable (hr (n + 1)), hr n, ?_⟩
    rw [heq, ← AEMeasurable.map_map_of_aemeasurable
      (htail n).measurable.aemeasurable (hr (n + 1)), hlaw, (htail n).map_eq, hlaw]
  exact (cubeBound_iff_paleyWalshProcess_transform_bound_zero_start hr hlaw).trans
    (paleyWalshProcess_transform_bound_zero_start_iff_with_initial_value hshift
      {c : 𝕜 | ‖c‖ = 1} p C)

/-- Transforming the initial value as well as the differences gives exactly the finite
cube bound, with no change of constant, for any sequence of independent fair bits. -/
theorem cubeBound_iff_paleyWalshProcess_transform_bound_with_initial_value_of_independent
    {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {r : ℕ → Ω → Bool} (hr : ∀ i, Measurable (r i))
    (hind : iIndepFun r μ) (hfair : ∀ i b, μ (r i ⁻¹' {b}) = 2⁻¹) :
    CubeBound 𝕜 E p C ↔
      ∀ (n : ℕ) (x : E) (v : (k : ℕ) → (Fin k → Bool) → E) (c : ℕ → 𝕜),
        (∀ k, ‖c k‖ = 1) →
        eLpNorm (paleyWalshProcess r (c 0 • x) (fun k a ↦ c (k + 1) • v k a) n) p μ ≤
          C * eLpNorm (paleyWalshProcess r x v n) p μ :=
  cubeBound_iff_paleyWalshProcess_transform_bound_with_initial_value
    (fun n ↦ (measurable_bitPrefix hr n).aemeasurable)
    (map_bitPrefix_eq_uniformOn hr hind hfair)

end TauCeti.UMD

namespace LinearIsometry

open TauCeti.UMD

variable {𝕜 E G : Type*} [NormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- An isometrically embedded space has no larger optimal cube bound than its ambient space. -/
theorem beta_le (T : E →ₗᵢ[𝕜] G) (p : ℝ≥0∞) : beta 𝕜 E p ≤ beta 𝕜 G p :=
  le_beta_iff.mpr fun _ h ↦ (h.of_linearIsometry T).beta_le

end LinearIsometry

namespace LinearIsometryEquiv

open TauCeti.UMD

variable {𝕜 E G : Type*} [NormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- Isometric equivalences preserve every admissible cube bound. -/
theorem cubeBound_iff (T : E ≃ₗᵢ[𝕜] G) {p : ℝ≥0∞} {C : ℝ≥0} :
    CubeBound 𝕜 E p C ↔ CubeBound 𝕜 G p C :=
  ⟨fun h ↦ h.of_linearIsometry T.symm.toLinearIsometry,
    fun h ↦ h.of_linearIsometry T.toLinearIsometry⟩

/-- Isometric equivalences preserve the optimal cube constant. -/
theorem beta_eq (T : E ≃ₗᵢ[𝕜] G) (p : ℝ≥0∞) : beta 𝕜 E p = beta 𝕜 G p :=
  le_antisymm (T.toLinearIsometry.beta_le p) (T.symm.toLinearIsometry.beta_le p)

end LinearIsometryEquiv
