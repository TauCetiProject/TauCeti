/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Rademacher.Realization
public import TauCeti.Probability.RandomSums.UnitRandomization

/-!
# Finite tests for R-bounds of operator families

For a coefficient law `ν` on the scalar field and moments `p, q`, the bound
`TauCeti.RBounded.familyBound ν p q S` of a set `S` of bounded operators `X →L[𝕜] Y` is the
supremum of the ratios of the two sides of the finite tests

`‖∑ i, zᵢ • Tᵢ xᵢ‖_{Lᵖ} ≤ C * ‖∑ i, zᵢ • xᵢ‖_{L^q}`

over all finite tuples `Tᵢ ∈ S` and `xᵢ ∈ X`, where the `zᵢ` are independent with law `ν`.
The random norms are `MeasureTheory.Measure.lawNorm`. Repetitions in the tuple of operators are
allowed. When all input moments and `familyBound` are finite, `familyBound` is the least
constant `C` passing these tests (`TauCeti.RBounded.familyBound_le_iff`). A test whose input
moment is infinite contributes nothing (its ratio is `0`, even when the output moment is also
infinite), so in general `familyBound` need not pass such tests. A test whose input and output
both vanish contributes nothing (`0 / 0 = 0`), while a test with vanishing input and nonzero
output forces `familyBound = ∞`.
For finite positive `p, q`, uniform signs over ℝ or uniform phases over ℂ give two-moment
R-bounds; standard real or circular complex Gaussians normalized by `E|g|² = 1` give two-moment
γ-bounds. The usual equal-second-moment bounds correspond to `p = q = 2`, with the phase
convention for the complex R-bound.

The main statements are:

* `TauCeti.RBounded.familyBound_le_iff`: a finite constant bounds `familyBound` exactly when it
  passes every finite test, provided the input moments are finite.
* `TauCeti.RBounded.eNorm_le_familyBound` and `TauCeti.RBounded.familyBound_singleton`: testing
  one coefficient gives `‖T‖ₑ ≤ familyBound ν p p S` for `T ∈ S` whenever the scalar `p`-moment of
  `ν` is finite and nonzero, and a single operator has equal-moment bound exactly `‖T‖ₑ`.
* `TauCeti.RBounded.familyBound_le_familyBound_of_symmetricLaw`: for a field-symmetric law `g`
  (such as a standard Gaussian law) and an almost surely unimodular law `u` (such as signs or
  phases), the `g`-bound is at most the `u`-bound at every equal moment. Multiply the
  `g`-coefficients by independent `u`-coefficients and condition on the former.
* `TauCeti.RBounded.familyBound_rademacherMeasure_le_iff`: with real Rademacher coefficients the
  finite tests are those for `TauCeti.rademacherMoment`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §8.1.a, pp. 165–167.
-/

public noncomputable section

open MeasureTheory MeasureTheory.Measure ProbabilityTheory
open scoped ENNReal NNReal

namespace TauCeti.RBounded

section NontriviallyNormedField

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [MeasurableSpace 𝕜]
  {X Y : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
  {ν : Measure 𝕜} {p p' q q' : ℝ≥0∞} {S S' : Set (X →L[𝕜] Y)}

variable (ν p q) in
/-- The supremum of the finite-test ratios of a family of operators, with output moment `p`
and input moment `q` of random sums with independent coefficients of law `ν`. The supremum runs
over all finite tuples of operators in `S`, repetitions allowed, and of input vectors. A test with
infinite input moment has ratio `0`; when all input moments and this supremum are finite, this
is the optimal constant in the finite tests (`familyBound_le_iff`). -/
def familyBound (S : Set (X →L[𝕜] Y)) : ℝ≥0∞ :=
  ⨆ (k : ℕ) (T : Fin k → X →L[𝕜] Y) (_ : ∀ i, T i ∈ S) (x : Fin k → X),
    lawNorm ν p (fun i ↦ T i (x i)) / lawNorm ν q x

/-- The supremum-of-ratios formula for `familyBound`. -/
theorem familyBound_def : familyBound ν p q S =
    ⨆ (k : ℕ) (T : Fin k → X →L[𝕜] Y) (_ : ∀ i, T i ∈ S) (x : Fin k → X),
      lawNorm ν p (fun i ↦ T i (x i)) / lawNorm ν q x := (rfl)

/-- Every finite test ratio is bounded by `familyBound`. -/
theorem div_le_familyBound {k : ℕ} {T : Fin k → X →L[𝕜] Y} (hT : ∀ i, T i ∈ S)
    (x : Fin k → X) :
    lawNorm ν p (fun i ↦ T i (x i)) / lawNorm ν q x ≤ familyBound ν p q S := by
  rw [familyBound_def]
  exact le_iSup_of_le k <| le_iSup_of_le T <| le_iSup_of_le hT <| le_iSup_of_le x le_rfl

/-- A constant passing every finite test bounds `familyBound`. Infinite constants and
vanishing input norms are allowed. -/
theorem familyBound_le_of_forall {C : ℝ≥0∞}
    (h : ∀ (k : ℕ) (T : Fin k → X →L[𝕜] Y), (∀ i, T i ∈ S) → ∀ x : Fin k → X,
      lawNorm ν p (fun i ↦ T i (x i)) ≤ C * lawNorm ν q x) :
    familyBound ν p q S ≤ C := by
  rw [familyBound_def]
  exact iSup_le fun k ↦ iSup_le fun T ↦ iSup_le fun hT ↦ iSup_le fun x ↦
    ENNReal.div_le_of_le_mul (h k T hT x)

/-- A finite `familyBound` is an admissible constant in every finite test with finite input
moment. -/
theorem lawNorm_le_familyBound_mul (hS : familyBound ν p q S ≠ ∞) {k : ℕ}
    {T : Fin k → X →L[𝕜] Y} (hT : ∀ i, T i ∈ S) {x : Fin k → X} (hx : lawNorm ν q x ≠ ∞) :
    lawNorm ν p (fun i ↦ T i (x i)) ≤ familyBound ν p q S * lawNorm ν q x :=
  (ENNReal.div_le_iff_le_mul (.inr hS) (.inl hx)).1 (div_le_familyBound hT x)

/-- When all input moments are finite, a finite constant bounds `familyBound` exactly when it
passes every finite test. -/
theorem familyBound_le_iff {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hq : ∀ (k : ℕ) (x : Fin k → X), lawNorm ν q x ≠ ∞) :
    familyBound ν p q S ≤ C ↔
      ∀ (k : ℕ) (T : Fin k → X →L[𝕜] Y), (∀ i, T i ∈ S) → ∀ x : Fin k → X,
        lawNorm ν p (fun i ↦ T i (x i)) ≤ C * lawNorm ν q x := by
  refine ⟨fun h k T hT x ↦ ?_, familyBound_le_of_forall⟩
  exact (lawNorm_le_familyBound_mul (ne_top_of_le_ne_top hC h) hT (hq k x)).trans
    (mul_le_mul_left h _)

/-- Enlarging the family can only increase `familyBound`. -/
@[gcongr]
theorem familyBound_mono (h : S ⊆ S') : familyBound ν p q S ≤ familyBound ν p q S' := by
  rw [familyBound_def]
  exact iSup_le fun _ ↦ iSup_le fun _ ↦ iSup_le fun hT ↦ iSup_le fun x ↦
    div_le_familyBound (fun i ↦ h (hT i)) x

/-- The empty family has `familyBound` zero: only the empty tuple can be tested. -/
@[simp]
theorem familyBound_empty : familyBound ν p q (∅ : Set (X →L[𝕜] Y)) = 0 := by
  refine le_antisymm (familyBound_le_of_forall fun k T hT x ↦ ?_) bot_le
  cases k with
  | zero => simp
  | succ k => exact absurd (hT 0) (Set.notMem_empty _)

/-- On a probability space, `familyBound` increases with the output moment and decreases with
the input moment. -/
@[gcongr]
theorem familyBound_mono_exponent [IsProbabilityMeasure ν] (hp : p ≤ p') (hq : q' ≤ q) :
    familyBound ν p q S ≤ familyBound ν p' q' S := by
  rw [familyBound_def]
  exact iSup_le fun k ↦ iSup_le fun T ↦ iSup_le fun hT ↦ iSup_le fun x ↦
    (ENNReal.div_le_div (lawNorm_mono_exponent hp _) (lawNorm_mono_exponent hq _)).trans
      (div_le_familyBound hT x)

/-- A single operator has equal-moment `familyBound` at most its operator norm: the output sum is
the operator applied to the input sum. This holds for every coefficient law and moment. -/
theorem familyBound_singleton_le (T : X →L[𝕜] Y) : familyBound ν p p {T} ≤ ‖T‖ₑ := by
  refine familyBound_le_of_forall fun k F hF x ↦ ?_
  have hF' : F = fun _ ↦ T := funext hF
  subst hF'
  simp_rw [lawNorm_def, ← map_smul, ← _root_.map_sum]
  by_cases hm : AEStronglyMeasurable (fun z : Fin k → 𝕜 ↦ ∑ i, z i • x i)
    (Measure.pi fun _ ↦ ν)
  · exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' p (T.continuous.comp_aestronglyMeasurable hm)
      (.of_forall fun z ↦ T.le_opENorm _)
  -- A non-measurable input sum has infinite `eLpNorm`.
  rcases eq_or_ne ‖T‖ₑ 0 with hT | hT
  · have h0 : (fun z : Fin k → 𝕜 ↦ T (∑ i, z i • x i)) = 0 :=
      funext fun z ↦ by simpa [hT] using T.le_opENorm (∑ i, z i • x i)
    rw [h0, eLpNorm_zero]
    exact zero_le
  · rw [eLpNorm_of_not_aestronglyMeasurable hm, ENNReal.mul_top hT]
    exact le_top

variable [OpensMeasurableSpace 𝕜] [SecondCountableTopology 𝕜]

/-- Testing a single coefficient bounds the operator norm of each member by the
equal-moment `familyBound`, whenever the scalar moment of the law is finite and nonzero. -/
theorem eNorm_le_familyBound (h0 : eLpNorm id p ν ≠ 0) (htop : eLpNorm id p ν ≠ ∞)
    {T : X →L[𝕜] Y} (hT : T ∈ S) : ‖T‖ₑ ≤ familyBound ν p p S := by
  refine T.opENorm_le_bound fun x ↦ ?_
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have h := div_le_familyBound (ν := ν) (p := p) (q := p) (T := fun _ : Fin 1 ↦ T)
    (fun _ ↦ hT) fun _ ↦ x
  rw [lawNorm_of_subsingleton 0, lawNorm_of_subsingleton 0,
    ENNReal.mul_div_mul_left _ _ h0 htop] at h
  exact (ENNReal.div_le_iff_le_mul (.inl (eNorm_ne_zero.2 hx)) (.inl eNorm_ne_top)).1 h

/-- The uniform bound of a family is at most its equal-moment `familyBound`, whenever the scalar
moment of the law is finite and nonzero. -/
theorem iSup_eNorm_le_familyBound (h0 : eLpNorm id p ν ≠ 0) (htop : eLpNorm id p ν ≠ ∞) :
    ⨆ T ∈ S, ‖T‖ₑ ≤ familyBound ν p p S :=
  iSup₂_le fun _ hT ↦ eNorm_le_familyBound h0 htop hT

/-- A single operator has equal-moment `familyBound` equal to its operator norm, whenever the
scalar moment of the law is finite and nonzero. -/
theorem familyBound_singleton (h0 : eLpNorm id p ν ≠ 0) (htop : eLpNorm id p ν ≠ ∞)
    (T : X →L[𝕜] Y) : familyBound ν p p {T} = ‖T‖ₑ :=
  (familyBound_singleton_le T).antisymm (eNorm_le_familyBound h0 htop rfl)

end NontriviallyNormedField

section RCLike

variable {𝕜 : Type*} [RCLike 𝕜]
  {X Y : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
  {g u : Measure 𝕜} [IsProbabilityMeasure g] [IsProbabilityMeasure u] {p : ℝ≥0∞}

/-- The bound for a field-symmetric coefficient law, such as a standard Gaussian law, is at most
the bound for an almost surely unimodular law, such as signs or phases, at every equal moment. -/
theorem familyBound_le_familyBound_of_symmetricLaw (hg : SymmetricLaw 𝕜 id g)
    (hu : ∀ᵐ c ∂u, ‖c‖ = 1) (S : Set (X →L[𝕜] Y)) :
    familyBound g p p S ≤ familyBound u p p S := by
  rcases eq_or_ne (familyBound u p p S) ∞ with hR | hR
  · exact hR ▸ le_top
  have hmem : MemLp id p u :=
    (memLp_top_of_bound aestronglyMeasurable_id 1
      (hu.mono fun c hc ↦ hc.le)).mono_exponent le_top
  refine familyBound_le_of_forall fun k T hT x ↦ ?_
  rw [lawNorm_eq_eLpNorm_lawNorm_smul hg hu, lawNorm_eq_eLpNorm_lawNorm_smul hg hu]
  -- For fixed `g`-coefficients `z`, test the rescaled tuple `(zᵢ • xᵢ)ᵢ` with unit coefficients.
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' p ?_ (.of_forall fun z ↦ ?_)
  · have hf : AEStronglyMeasurable
        (fun ω : (Fin k → 𝕜) × (Fin k → 𝕜) ↦ ∑ i, ω.2 i • ω.1 i • T i (x i))
        ((Measure.pi fun _ ↦ g).prod (Measure.pi fun _ ↦ u)) := by fun_prop
    simpa only [lawNorm_def] using hf.eLpNorm_prod_right (p := p)
  · simp_rw [eNorm_eq_self, ← map_smul]
    exact lawNorm_le_familyBound_mul hR hT (hmem.lawNorm_ne_top _)

end RCLike

/-- With real Rademacher coefficients, a finite constant bounds `familyBound` exactly when it
bounds the finite tests for the Rademacher moments `TauCeti.rademacherMoment`. -/
theorem familyBound_rademacherMeasure_le_iff {X Y : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] {S : Set (X →L[ℝ] Y)}
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {A : ℝ≥0} :
    familyBound Probability.rademacherMeasure (.ofReal a) (.ofReal b) S ≤ A ↔
      ∀ (k : ℕ) (T : Fin k → X →L[ℝ] Y), (∀ i, T i ∈ S) → ∀ x : Fin k → X,
        rademacherMoment a (fun i ↦ T i (x i)) ≤ A * rademacherMoment b x := by
  rw [familyBound_le_iff ENNReal.coe_ne_top fun k x ↦ by
    simp [lawNorm_rademacherMeasure hb]]
  simp_rw [lawNorm_rademacherMeasure ha, lawNorm_rademacherMeasure hb,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul A.coe_nonneg,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg A.coe_nonneg (rademacherMoment_nonneg _ _))]

end TauCeti.RBounded
