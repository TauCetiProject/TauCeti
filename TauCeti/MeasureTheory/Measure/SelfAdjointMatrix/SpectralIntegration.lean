/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Eigenvalues.Basic
public import Mathlib.LinearAlgebra.Vandermonde
public import TauCeti.MeasureTheory.Measure.SelfAdjointMatrix.Basic
public import TauCeti.RepresentationTheory.Compact.Haar
public import TauCeti.Topology.Algebra.UnitaryGroup
import TauCeti.Analysis.Matrix.Eigenvalues.Continuous
import TauCeti.Topology.Algebra.Module.Determinant
import TauCeti.MeasureTheory.Measure.SelfAdjointMatrix.ChangeOfVariables
import TauCeti.MeasureTheory.Measure.SelfAdjointMatrix.SimpleSpectrum
import TauCeti.MeasureTheory.Integral.Lebesgue.PositiveDensity
import TauCeti.MeasureTheory.Integral.Prod.Basic
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Topology.Instances.Matrix
import TauCeti.Topology.Order.FiniteFamily

/-!
# Spectral integration on self-adjoint matrices

Use `exists_lintegral_selfAdjoint_spectral` to integrate a nonnegative test against Frobenius
volume, or `exists_volume_eq_smul_map_selfAdjointConj_diagonal` to express that volume as a
pushforward. The ordered diagonal ranges over the strictly decreasing chamber, and its frame
is integrated against Haar probability. For a conjugation-invariant test the Haar average equals
the test on the diagonal, so only the ordered-eigenvalue integral remains. The Haar average of a
nonnegative test over the conjugates of a matrix is the same for all conjugates of this matrix
(`lintegral_haarProb_selfAdjointConj_selfAdjointConj`).

The volume is a special case of an s-finite measure `μ` that is invariant under conjugation.
Averaging over the conjugations shows that `μ` is the image under `(d, U) ↦ U diag(d) U⋆` of the
product of its ordered eigenvalue marginal and Haar probability
(`map_prod_haarProb_eq_of_map_selfAdjointConj_eq`). Conversely every measure of this form is
invariant (`MeasureTheory.Measure.map_selfAdjointConj_map_prod_haarProb`,
`forall_map_selfAdjointConj_eq_iff`). No density and no assumption on the multiplicities of the
eigenvalues is needed.

The marginal formula `exists_lintegral_orderedEigenvalues_eq` gives this integral directly for
tests of the ordered eigenvalues.

Weighting Frobenius volume by a function of the ordered eigenvalues weights the chamber factor of
this decomposition by the same function, with an unchanged constant
(`exists_withDensity_comp_orderedEigenvalues_eq_smul_map`). For a probability law with such a
density the constant is fixed by the total mass, so the law is `n!` times a known measure on the
chamber, times Haar probability on the frames
(`eq_map_prod_haarProb_of_withDensity_eq_smul_restrict`). In particular this holds when the density
is `K w` for a function `w` of the eigenvalues and the measure on the chamber has density
`Z⁻¹ w |det V|^β` (`eq_map_prod_haarProb_of_withDensity_ofReal_mul`). Conversely,
`map_orderedEigenvalues_map_selfAdjointConj_diagonal` recovers a measure carried by the decreasing
tuples as the ordered eigenvalue law of its pushforward under `(d, U) ↦ U diag(d) U⋆`, which is
measurable by `measurable_selfAdjointConj_selfAdjointDiagonal`. The case of a multiple of a measure
restricted to the chamber is `map_orderedEigenvalues_map_selfAdjointConj_diagonal_smul_restrict`.

The spectral Jacobian and Haar disintegration are those of Anderson, Guionnet and Zeitouni,
*An Introduction to Random Matrices* (2010), proof of Theorem 2.5.2.
-/

public section

noncomputable section

open Filter Matrix MeasureTheory MeasureTheory.Measure Set UnitaryGroup selfAdjoint
open scoped ENNReal Matrix Topology TauCeti.SelfAdjointMatrix

namespace TauCeti

variable {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]

local notation "Herm" => selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) 𝕜)
local notation "Frames" => unitaryGroup (Fin n) 𝕜
local notation "Angles" => FinStrictUpper n → 𝕜
local notation "chamber" => Set.ofPred (fun d : Fin n → ℝ ↦ StrictAnti d)

section Measure

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜]

/-- The Haar average `∫⁻ f(U A U⋆) dU` of a nonnegative function over the conjugates of a
self-adjoint matrix `A` does not change if `A` is replaced by a conjugate `V A V⋆`. -/
theorem lintegral_haarProb_selfAdjointConj_selfAdjointConj {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : selfAdjoint.submodule ℝ (Matrix ι ι 𝕜) → ℝ≥0∞} (hf : Measurable f)
    (V : unitaryGroup ι 𝕜) (A : selfAdjoint.submodule ℝ (Matrix ι ι 𝕜)) :
    (∫⁻ U, f (selfAdjointConj U (selfAdjointConj V A)) ∂haarProb (unitaryGroup ι 𝕜)) =
      ∫⁻ U, f (selfAdjointConj U A) ∂haarProb (unitaryGroup ι 𝕜) := by
  have hm : Measurable (fun U : unitaryGroup ι 𝕜 ↦ f (selfAdjointConj U A)) :=
    hf.comp (continuous_selfAdjointConj.comp (continuous_const.prodMk continuous_id)).measurable
  simpa only [selfAdjointConj_mul_apply] using
    (measurePreserving_mul_right (haarProb (unitaryGroup ι 𝕜)) V).lintegral_comp hm

private theorem haarProb_spectralPatch_preimage {d₀ : Fin n → ℝ} (hd₀ : StrictAnti d₀)
    {B : Set Angles} (hJ : MeasurableSet (spectralMatrix 1 '' (chamber ×ˢ B)))
    (A : Herm) (hA : StrictAnti (orderedEigenvalues A)) :
    haarProb Frames ((fun U : Frames ↦ selfAdjointConj U A) ⁻¹'
      (spectralMatrix 1 '' (chamber ×ˢ B))) =
    haarProb Frames ((fun U : Frames ↦ selfAdjointConj U (selfAdjointDiagonal d₀)) ⁻¹'
      (spectralMatrix 1 '' (chamber ×ˢ B))) := by
  obtain ⟨V, hV⟩ := exists_selfAdjointConj_diagonal A
  let J : Set Herm := spectralMatrix 1 '' (chamber ×ˢ B)
  let f : Herm → ℝ≥0∞ := J.indicator (fun _ ↦ 1)
  have hf : Measurable f := measurable_const.indicator hJ
  have hm (M : Herm) : Measurable (fun U : Frames ↦ selfAdjointConj U M) :=
    (continuous_selfAdjointConj.comp (continuous_const.prodMk continuous_id)).measurable
  have hindicator (M : Herm) :
      (∫⁻ U : Frames, f (selfAdjointConj U M) ∂haarProb Frames) =
        haarProb Frames ((fun U : Frames ↦ selfAdjointConj U M) ⁻¹' J) := by
    simpa only [one_mul] using lintegral_indicator_const_comp (μ := haarProb Frames) (hm M) hJ 1
  have h := lintegral_haarProb_selfAdjointConj_selfAdjointConj hf V
    (selfAdjointDiagonal (orderedEigenvalues A))
  rw [← hV, hindicator, hindicator] at h
  refine h.trans ?_
  congr 1
  ext U
  exact conj_diagonal_mem_spectralPatch_iff hA hd₀ U

private theorem setLIntegral_ordered_spectralPatch {d₀ : Fin n → ℝ} (hd₀ : StrictAnti d₀)
    {B : Set Angles} (hJ : MeasurableSet (spectralMatrix 1 '' (chamber ×ˢ B)))
    {g : (Fin n → ℝ) → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ A : Herm in spectralMatrix 1 '' (chamber ×ˢ B), g (orderedEigenvalues A) ∂volume) =
      haarProb Frames ((fun U : Frames ↦ selfAdjointConj U (selfAdjointDiagonal d₀)) ⁻¹'
        (spectralMatrix 1 '' (chamber ×ˢ B))) * ∫⁻ A : Herm, g (orderedEigenvalues A) ∂volume :=
  setLIntegral_eq_mul_lintegral_of_measurePreserving continuous_selfAdjointConj.measurable
    (.of_forall measurePreserving_selfAdjointConj_volume) hJ
    ((ae_strictAnti_orderedEigenvalues (volume : Measure Herm) AbsolutelyContinuous.rfl).mono
      fun A hA ↦ haarProb_spectralPatch_preimage hd₀ hJ A hA)
    (hg.comp continuous_orderedEigenvalues.measurable)
    fun A U ↦ by simp only [orderedEigenvalues_selfAdjointConj]

omit [MeasurableSpace 𝕜] [BorelSpace 𝕜] in
private theorem measurable_vandermonde_weight :
    Measurable fun d : Fin n → ℝ ↦
      ENNReal.ofReal (|(vandermonde d).det| ^ Module.finrank ℝ 𝕜) :=
  (by fun_prop : Continuous fun d : Fin n → ℝ ↦
    |(vandermonde d).det| ^ Module.finrank ℝ 𝕜).measurable.ennreal_ofReal

/-- The map `(d, U) ↦ U diag(d) U⋆` from real tuples and unitary frames to self-adjoint matrices
is measurable. -/
theorem measurable_selfAdjointConj_selfAdjointDiagonal :
    Measurable fun p : (Fin n → ℝ) × Frames ↦
      selfAdjointConj p.2 (selfAdjointDiagonal (𝕜 := 𝕜) p.1) :=
  continuous_selfAdjointConj.measurable.comp
    ((selfAdjointDiagonal.continuous.measurable.comp measurable_fst).prodMk measurable_snd)

private theorem setLIntegral_spectralPatch_eq_prod
    {B : Set Angles} (hB : MeasurableSet B)
    (hinj : InjOn (spectralMatrix (1 : Frames)) (chamber ×ˢ B))
    (ν : Measure Angles) [SFinite ν] {c : ℝ≥0∞}
    (hc : (volume : Measure Herm).map selfAdjointCoordinates = c • volume.prod ν)
    {g : (Fin n → ℝ) → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ A : Herm in spectralMatrix 1 '' (chamber ×ˢ B), g (orderedEigenvalues A) ∂volume) =
      (c * ∫⁻ a in B, ENNReal.ofReal |(spectralAngularFDeriv a).det| ∂ν) *
        ∫⁻ d in chamber,
          ENNReal.ofReal (|(vandermonde d).det| ^ Module.finrank ℝ 𝕜) * g d ∂volume := by
  let j (a : Angles) := ENNReal.ofReal |(spectralAngularFDeriv a).det|
  let w (d : Fin n → ℝ) := ENNReal.ofReal (|(vandermonde d).det| ^ Module.finrank ℝ 𝕜) * g d
  have hj : Measurable j :=
    (continuous_abs_det_spectralAngularFDeriv (𝕜 := 𝕜)).measurable.ennreal_ofReal
  have hw : Measurable w := (measurable_vandermonde_weight (𝕜 := 𝕜)).mul hg
  have hs : MeasurableSet (chamber ×ˢ B) := isOpen_setOf_strictAnti.measurableSet.prod hB
  rw [lintegral_image_spectralMatrix volume 1 hs.nullMeasurableSet hinj
    (fun A : Herm ↦ g (orderedEigenvalues A)), hc, setLIntegral_smul_measure]
  have heq : (∫⁻ x in chamber ×ˢ B, ENNReal.ofReal (|(spectralAngularFDeriv x.2).det| *
      |(vandermonde x.1).det| ^ Module.finrank ℝ 𝕜) *
        g (orderedEigenvalues (spectralMatrix 1 x)) ∂volume.prod ν) =
        ∫⁻ x in chamber ×ˢ B, w x.1 * j x.2 ∂volume.prod ν := by
    refine setLIntegral_congr_fun hs fun ⟨d, a⟩ ⟨hd, _⟩ ↦ ?_
    rw [orderedEigenvalues_spectralMatrix 1 (d, a) (StrictAnti.antitone hd),
      ENNReal.ofReal_mul (abs_nonneg _)]
    dsimp only [w, j]
    ac_rfl
  rw [heq, ← Measure.prod_restrict, lintegral_prod_mul hw.aemeasurable hj.aemeasurable]
  rw [smul_eq_mul]
  dsimp only [j, w]
  ac_rfl

/-- The ordered eigenvalue marginal of Frobenius volume is Lebesgue measure on the decreasing
chamber weighted by the absolute Vandermonde determinant to power one over the reals and power
two over the complexes, up to a positive finite constant. -/
theorem exists_lintegral_orderedEigenvalues_eq :
    ∃ c : ℝ≥0∞, c ∈ Ioo 0 ⊤ ∧
      ∀ g : (Fin n → ℝ) → ℝ≥0∞, Measurable g →
        (∫⁻ A : Herm, g (orderedEigenvalues A) ∂volume) =
          c * ∫⁻ d in chamber,
            ENNReal.ofReal (|(vandermonde d).det| ^ Module.finrank ℝ 𝕜) * g d ∂volume := by
  let d₀ (i : Fin n) := -((i : ℕ) : ℝ)
  have hd₀ : StrictAnti d₀ := (Nat.strictMono_cast.comp (Fin.valOrderEmb n).strictMono).neg
  obtain ⟨r, hr, hslice, hD⟩ := exists_spectralMatrix_angularBall (𝕜 := 𝕜) d₀ hd₀
  let B := Metric.ball (0 : Angles) r
  let J : Set Herm := spectralMatrix 1 '' (chamber ×ˢ B)
  have hinj := injOn_spectralMatrix_one hslice
  have hB : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hJ : MeasurableSet J := (isOpen_setOf_strictAnti.measurableSet.prod hB)
    |>.image_of_continuousOn_injOn (contDiff_spectralMatrix (k := 0) 1).continuous.continuousOn hinj
  let P : Set Frames := (fun U : Frames ↦ selfAdjointConj U (selfAdjointDiagonal d₀)) ⁻¹' J
  let q := haarProb Frames P
  have hcF : Continuous (fun U : Frames ↦ selfAdjointConj U (selfAdjointDiagonal d₀)) :=
    continuous_selfAdjointConj.comp (continuous_const.prodMk continuous_id)
  have hq : 0 < q := Measure.measure_pos_of_nonempty_interior _ ⟨1, mem_interior_iff_mem_nhds.2
    (hcF.continuousAt.preimage_mem_nhds (by
      simpa only [selfAdjointConj_one, LinearIsometryEquiv.coe_refl, id_eq] using
        mem_interior_iff_mem_nhds.1 hD))⟩
  have hqfin : q ≠ ⊤ := measure_ne_top _ _
  let ν : Measure Angles := Measure.addHaar
  let μ := (volume : Measure Herm).map selfAdjointCoordinates
  have : μ.IsAddHaarMeasure :=
    (selfAdjointCoordinates (n := n) (𝕜 := 𝕜)).isAddHaarMeasure_map volume
  let c₀ := addHaarScalarFactor μ (volume.prod ν)
  have hc₀ : μ = (c₀ : ℝ≥0∞) • volume.prod ν := isAddLeftInvariant_eq_smul _ _
  have hc₀pos : 0 < c₀ := addHaarScalarFactor_pos_of_isAddHaarMeasure _ _
  let k := ∫⁻ a in B, ENNReal.ofReal |(spectralAngularFDeriv a).det| ∂ν
  have hk : k ∈ Ioo 0 ⊤ := ν.setLIntegral_ball_ofReal_mem_Ioo
    continuous_abs_det_spectralAngularFDeriv
    (by simp [spectralAngularFDeriv_zero, ContinuousLinearMap.det_id]) hr
  refine ⟨q⁻¹ * (c₀ * k), ⟨ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr hqfin)
    (ENNReal.mul_pos (ENNReal.coe_pos.mpr hc₀pos).ne' hk.1.ne').ne',
      ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr hq)
        (ENNReal.mul_lt_top ENNReal.coe_lt_top hk.2)⟩, ?_⟩
  intro g hg
  have h := (setLIntegral_ordered_spectralPatch hd₀ hJ hg).symm.trans
    (setLIntegral_spectralPatch_eq_prod hB hinj ν hc₀ hg)
  apply (ENNReal.mul_right_inj hq.ne' hqfin).mp
  rw [mul_assoc q⁻¹, ENNReal.mul_inv_cancel_left hq.ne' hqfin, h]

/-- Integration against the law of `U diag(x) U⋆`, for a random real vector `x` and an independent
Haar distributed matrix `U`. -/
private theorem lintegral_map_prod_haarProb (ν : Measure (Fin n → ℝ)) {f : Herm → ℝ≥0∞}
    (hf : AEMeasurable f ((ν.prod (haarProb Frames)).map
      fun p ↦ selfAdjointConj p.2 (selfAdjointDiagonal p.1))) :
    ∫⁻ A, f A ∂(ν.prod (haarProb Frames)).map
        (fun p ↦ selfAdjointConj p.2 (selfAdjointDiagonal p.1)) =
      ∫⁻ d, ∫⁻ U : Frames, f (selfAdjointConj U (selfAdjointDiagonal d)) ∂haarProb Frames ∂ν := by
  have hΦ := measurable_selfAdjointConj_selfAdjointDiagonal (n := n) (𝕜 := 𝕜)
  have hfΦ : AEMeasurable (fun p : (Fin n → ℝ) × Frames ↦
      f (selfAdjointConj p.2 (selfAdjointDiagonal p.1))) (ν.prod (haarProb Frames)) :=
    hf.comp_measurable hΦ
  rw [lintegral_map' hf hΦ.aemeasurable, lintegral_prod _ hfΦ]

/-- **An invariant measure in spectral coordinates.** An s-finite measure `μ` on self-adjoint
matrices that is invariant under conjugation by almost every orthogonal, respectively unitary,
matrix is the image under `(d, U) ↦ U diag(d) U⋆` of the product of the image of `μ` under the
decreasing eigenvalue vector and Haar probability. If `μ` is a probability measure, this says that
`μ` is the law of `U diag(λ) U⋆`, where `λ` is distributed as the decreasing eigenvalue vector and
`U` is independent of `λ` and Haar distributed. -/
theorem map_prod_haarProb_eq_of_map_selfAdjointConj_eq {μ : Measure Herm} [SFinite μ]
    (hμ : ∀ᵐ U : Frames ∂haarProb Frames, μ.map (selfAdjointConj U) = μ) :
    ((μ.map orderedEigenvalues).prod (haarProb Frames)).map
      (fun p ↦ selfAdjointConj p.2 (selfAdjointDiagonal p.1)) = μ := by
  have hL : Measurable (orderedEigenvalues : Herm → Fin n → ℝ) :=
    continuous_orderedEigenvalues.measurable
  have hconj : Measurable fun q : Herm × Frames ↦ selfAdjointConj q.2 q.1 :=
    continuous_selfAdjointConj.measurable
  refine Measure.ext_of_lintegral _ fun f hf ↦ ?_
  have hfΦ : Measurable fun p : (Fin n → ℝ) × Frames ↦
      f (selfAdjointConj p.2 (selfAdjointDiagonal p.1)) :=
    hf.comp measurable_selfAdjointConj_selfAdjointDiagonal
  rw [lintegral_map_prod_haarProb _ hf.aemeasurable, lintegral_map hfΦ.lintegral_prod_right' hL,
    lintegral_eq_lintegral_lintegral_of_measurePreserving hconj.aemeasurable
      (hμ.mono fun U hU ↦ ⟨(selfAdjointConj U).continuous.measurable, hU⟩) hf.aemeasurable]
  refine lintegral_congr fun A ↦ ?_
  -- Haar probability absorbs the unitary matrix that diagonalizes `A`.
  obtain ⟨V, hV⟩ := exists_selfAdjointConj_diagonal A
  conv_rhs => rw [hV]
  exact (lintegral_haarProb_selfAdjointConj_selfAdjointConj hf V
    (selfAdjointDiagonal (orderedEigenvalues A))).symm

/-- The image under `(d, U) ↦ U diag(d) U⋆` of the product of any measure on the real vectors and
Haar probability is invariant under conjugation. -/
theorem _root_.MeasureTheory.Measure.map_selfAdjointConj_map_prod_haarProb
    (ν : Measure (Fin n → ℝ)) (W : Frames) :
    ((ν.prod (haarProb Frames)).map
      fun p ↦ selfAdjointConj p.2 (selfAdjointDiagonal (𝕜 := 𝕜) p.1)).map (selfAdjointConj W) =
      (ν.prod (haarProb Frames)).map fun p ↦ selfAdjointConj p.2 (selfAdjointDiagonal p.1) := by
  have hW := (selfAdjointConj (𝕜 := 𝕜) W).continuous.measurable
  refine Measure.ext_of_lintegral _ fun f hf ↦ ?_
  rw [lintegral_map hf hW, lintegral_map_prod_haarProb ν hf.aemeasurable,
    lintegral_map_prod_haarProb ν (f := fun A ↦ f (selfAdjointConj W A))
      (hf.comp hW).aemeasurable]
  refine lintegral_congr fun d ↦ ?_
  simpa only [selfAdjointConj_mul_apply] using lintegral_mul_left_eq_self
    (μ := haarProb Frames) (fun U ↦ f (selfAdjointConj U (selfAdjointDiagonal d))) W

/-- **Characterization of the invariant measures.** An s-finite measure `μ` on self-adjoint matrices
is invariant under conjugation exactly when it is the image under `(d, U) ↦ U diag(d) U⋆` of the
product of the image of `μ` under the decreasing eigenvalue vector and Haar probability. If `μ` is a
probability measure, this product is the joint law of a vector distributed as the eigenvalues and an
independent Haar distributed matrix. -/
theorem forall_map_selfAdjointConj_eq_iff {μ : Measure Herm} [SFinite μ] :
    (∀ U : Frames, μ.map (selfAdjointConj U) = μ) ↔
      ((μ.map orderedEigenvalues).prod (haarProb Frames)).map
        (fun p ↦ selfAdjointConj p.2 (selfAdjointDiagonal p.1)) = μ := by
  refine ⟨fun h ↦ map_prod_haarProb_eq_of_map_selfAdjointConj_eq (.of_forall h), fun h U ↦ ?_⟩
  have := (μ.map orderedEigenvalues).map_selfAdjointConj_map_prod_haarProb (𝕜 := 𝕜) U
  rwa [h] at this

private theorem lintegral_map_spectral {f : Herm → ℝ≥0∞}
    (hf : AEMeasurable f
      ((((volume.restrict chamber).withDensity fun d ↦
        ENNReal.ofReal (|(vandermonde d).det| ^ Module.finrank ℝ 𝕜)).prod (haarProb Frames)).map
          (fun p ↦ selfAdjointConj p.2 (selfAdjointDiagonal p.1)))) :
    (∫⁻ A, f A ∂(((volume.restrict chamber).withDensity fun d ↦
      ENNReal.ofReal (|(vandermonde d).det| ^ Module.finrank ℝ 𝕜)).prod (haarProb Frames)).map
        (fun p ↦ selfAdjointConj p.2 (selfAdjointDiagonal p.1))) =
      ∫⁻ d in chamber, ENNReal.ofReal (|(vandermonde d).det| ^ Module.finrank ℝ 𝕜) *
        ∫⁻ U : Frames, f (selfAdjointConj U (selfAdjointDiagonal d)) ∂haarProb Frames := by
  have htest : AEMeasurable (fun p : (Fin n → ℝ) × Frames ↦
      f (selfAdjointConj p.2 (selfAdjointDiagonal p.1))) _ :=
    hf.comp_measurable measurable_selfAdjointConj_selfAdjointDiagonal
  rw [lintegral_map_prod_haarProb _ hf,
    lintegral_withDensity_eq_lintegral_mul₀' measurable_vandermonde_weight.aemeasurable
      htest.lintegral_prod_right']
  simp only [Pi.mul_apply]

/-- Frobenius volume on self-adjoint matrices is a positive finite multiple of the pushforward of
the chamber's weighted Lebesgue measure times Haar probability on unitary frames. The weight is
the absolute Vandermonde determinant to power one over the reals and power two over the
complexes. -/
theorem exists_volume_eq_smul_map_selfAdjointConj_diagonal :
    ∃ c : ℝ≥0∞, c ∈ Ioo 0 ⊤ ∧ (volume : Measure Herm) =
      c • (((volume.restrict chamber).withDensity fun d ↦
        ENNReal.ofReal (|(vandermonde d).det| ^ Module.finrank ℝ 𝕜)).prod (haarProb Frames)).map
          (fun p ↦ selfAdjointConj p.2 (selfAdjointDiagonal p.1)) := by
  obtain ⟨c, hc, h⟩ := exists_lintegral_orderedEigenvalues_eq (n := n) (𝕜 := 𝕜)
  -- The image of the volume under the ordered eigenvalues.
  have hL : (volume : Measure Herm).map orderedEigenvalues =
      c • (volume.restrict chamber).withDensity fun d ↦
        ENNReal.ofReal (|(vandermonde d).det| ^ Module.finrank ℝ 𝕜) := by
    refine Measure.ext_of_lintegral _ fun g hg ↦ ?_
    rw [lintegral_map hg continuous_orderedEigenvalues.measurable, h g hg, lintegral_smul_measure,
      smul_eq_mul, lintegral_withDensity_eq_lintegral_mul _ measurable_vandermonde_weight hg]
    simp only [Pi.mul_apply]
  refine ⟨c, hc, ?_⟩
  rw [← Measure.map_smul _ measurable_selfAdjointConj_selfAdjointDiagonal.aemeasurable,
    ← Measure.prod_smul_left, ← hL]
  exact (map_prod_haarProb_eq_of_map_selfAdjointConj_eq
    (.of_forall fun U ↦ (measurePreserving_selfAdjointConj_volume U).map_eq)).symm

/-- For every Frobenius-almost-everywhere measurable nonnegative test, integrate over the
strictly decreasing eigenvalues and average over Haar probability on the frames. The weight is
the absolute Vandermonde determinant to power one for real symmetric matrices and power two for
complex Hermitian matrices. The same positive finite constant works for every test. -/
theorem exists_lintegral_selfAdjoint_spectral :
    ∃ c : ℝ≥0∞, c ∈ Ioo 0 ⊤ ∧ ∀ f : Herm → ℝ≥0∞, AEMeasurable f volume →
      (∫⁻ A, f A ∂volume) = c * ∫⁻ d in chamber,
        ENNReal.ofReal (|(vandermonde d).det| ^ Module.finrank ℝ 𝕜) *
          ∫⁻ U : Frames, f (selfAdjointConj U (selfAdjointDiagonal d)) ∂haarProb Frames := by
  obtain ⟨c, hc, h⟩ := exists_volume_eq_smul_map_selfAdjointConj_diagonal (n := n) (𝕜 := 𝕜)
  refine ⟨c, hc, fun f hf ↦ ?_⟩
  rw [h] at hf
  rw [h, lintegral_smul_measure, smul_eq_mul,
    lintegral_map_spectral ((aemeasurable_smul_measure_iff hc.1.ne').mp hf)]

/-- The ordered eigenvalues of `U diag(d) U⋆` recover `d` when `d` is decreasing. So if a
measure on real tuples is carried by the decreasing tuples, the ordered eigenvalues of
`U diag(d) U⋆`, with `(d, U)` drawn from its product with Haar probability on unitary frames,
have that measure as their law. -/
theorem map_orderedEigenvalues_map_selfAdjointConj_diagonal {M : Measure (Fin n → ℝ)}
    (hM : ∀ᵐ d ∂M, Antitone d) :
    (((M.prod (haarProb Frames)).map fun p ↦ selfAdjointConj p.2 (selfAdjointDiagonal p.1)).map
      orderedEigenvalues) = M := by
  rw [Measure.map_map continuous_orderedEigenvalues.measurable
    measurable_selfAdjointConj_selfAdjointDiagonal]
  have hfst : ∀ᵐ p ∂M.prod (haarProb Frames), Antitone p.1 :=
    Measure.quasiMeasurePreserving_fst.ae hM
  rw [Measure.map_congr (g := Prod.fst) (hfst.mono fun p hp ↦ by
    simp only [Function.comp_apply, orderedEigenvalues_selfAdjointConj,
      orderedEigenvalues_selfAdjointDiagonal hp]), Measure.map_fst_prod, measure_univ, one_smul]

/-- Let `d` have as its law `c` times the restriction of a measure `M` to the strictly decreasing
tuples, and let `U` be an independent unitary frame with Haar probability law. Then the ordered
eigenvalues of `U diag(d) U⋆` have the same law as `d`. -/
theorem map_orderedEigenvalues_map_selfAdjointConj_diagonal_smul_restrict (c : ℝ≥0∞)
    (M : Measure (Fin n → ℝ)) : ((((c • M.restrict chamber).prod (haarProb Frames)).map fun p ↦
      selfAdjointConj p.2 (selfAdjointDiagonal p.1)).map orderedEigenvalues) =
        c • M.restrict chamber :=
  map_orderedEigenvalues_map_selfAdjointConj_diagonal <|
    (ae_smul_measure (ae_restrict_mem isOpen_setOf_strictAnti.measurableSet) c).mono
      fun _ hd ↦ hd.antitone

/-- Weighting Frobenius volume by a function `h` of the ordered eigenvalues weights the chamber
factor of its spectral decomposition by `h`. The weighted volume is a positive finite multiple,
independent of `h`, of the pushforward under `(d, U) ↦ U diag(d) U⋆` of the product of Lebesgue
measure on the strictly decreasing chamber with density `h(d)` times the absolute Vandermonde
determinant to power one over the reals and two over the complexes, and of Haar probability on
unitary frames. -/
theorem exists_withDensity_comp_orderedEigenvalues_eq_smul_map :
    ∃ c : ℝ≥0∞, c ∈ Ioo 0 ⊤ ∧ ∀ h : (Fin n → ℝ) → ℝ≥0∞, Measurable h →
      ((volume : Measure Herm).withDensity fun A ↦ h (orderedEigenvalues A)) =
        c • (((volume.restrict chamber).withDensity fun d ↦
          ENNReal.ofReal (|(vandermonde d).det| ^ Module.finrank ℝ 𝕜) * h d).prod
            (haarProb Frames)).map fun p ↦ selfAdjointConj p.2 (selfAdjointDiagonal p.1) := by
  obtain ⟨c, hc, hvol⟩ := exists_volume_eq_smul_map_selfAdjointConj_diagonal (n := n) (𝕜 := 𝕜)
  refine ⟨c, hc, fun h hh ↦ ?_⟩
  -- Pull the weight back along `(d, U) ↦ U diag(d) U⋆`; on the chamber it only sees `d`.
  have hchamber : ∀ᵐ d ∂(volume.restrict chamber).withDensity fun d : Fin n → ℝ ↦
      ENNReal.ofReal (|(vandermonde d).det| ^ Module.finrank ℝ 𝕜), StrictAnti d :=
    withDensity_absolutelyContinuous _ _ (ae_restrict_mem isOpen_setOf_strictAnti.measurableSet)
  have hpull : (fun A : Herm ↦ h (orderedEigenvalues A)) ∘
      (fun p : (Fin n → ℝ) × Frames ↦ selfAdjointConj p.2 (selfAdjointDiagonal p.1)) =ᵐ[
        ((volume.restrict chamber).withDensity fun d ↦
          ENNReal.ofReal (|(vandermonde d).det| ^ Module.finrank ℝ 𝕜)).prod (haarProb Frames)]
        fun p ↦ h p.1 :=
    (Measure.quasiMeasurePreserving_fst.ae hchamber).mono fun p hp ↦ by
      simp only [Function.comp_apply, orderedEigenvalues_selfAdjointConj,
        orderedEigenvalues_selfAdjointDiagonal hp.antitone]
  rw [hvol, withDensity_smul_measure, ← Measure.map_withDensity_comp
      measurable_selfAdjointConj_selfAdjointDiagonal.aemeasurable
      (g := fun A ↦ h (orderedEigenvalues A))
      (hh.comp continuous_orderedEigenvalues.measurable).aemeasurable,
    withDensity_congr_ae hpull, ← prod_withDensity_left hh,
    ← withDensity_mul _ measurable_vandermonde_weight hh, Pi.mul_def]

/-- **A probability law with a spectral density, in spectral coordinates.** Let `μ` be a
probability measure on self-adjoint matrices with density `h` of the ordered eigenvalues against
Frobenius volume, and let `M` be a measure on `Fin n → ℝ` giving the strictly decreasing chamber
mass `1 / n!`. If weighting Lebesgue measure on the chamber by `h` times the absolute Vandermonde
determinant, to power one over the reals and two over the complexes, gives a multiple of `M` on the
chamber, then `μ` is the law of `U diag(λ) U⋆` for independent `λ`, distributed as `n!` times `M`
on the chamber, and `U` with Haar probability law. -/
theorem eq_map_prod_haarProb_of_withDensity_eq_smul_restrict
    {μ : Measure Herm} [IsProbabilityMeasure μ] {h : (Fin n → ℝ) → ℝ≥0∞} (hh : Measurable h)
    (hμ : μ = volume.withDensity fun A ↦ h (orderedEigenvalues A)) {M : Measure (Fin n → ℝ)}
    (hM : M chamber = (n.factorial : ℝ≥0∞)⁻¹) {C : ℝ≥0∞}
    (hC : ((volume.restrict chamber).withDensity fun d ↦
      ENNReal.ofReal (|(vandermonde d).det| ^ Module.finrank ℝ 𝕜) * h d) = C • M.restrict chamber) :
    μ = (((n.factorial : ℝ≥0∞) • M.restrict chamber).prod (haarProb Frames)).map
      fun p ↦ selfAdjointConj p.2 (selfAdjointDiagonal p.1) := by
  obtain ⟨c, -, hspec⟩ := exists_withDensity_comp_orderedEigenvalues_eq_smul_map (n := n) (𝕜 := 𝕜)
  have hΦ := measurable_selfAdjointConj_selfAdjointDiagonal (n := n) (𝕜 := 𝕜)
  have hμ' : μ = (c * C) • ((M.restrict chamber).prod (haarProb Frames)).map
      fun p ↦ selfAdjointConj p.2 (selfAdjointDiagonal p.1) := by
    rw [hμ, hspec h hh, hC, Measure.prod_smul_left, Measure.map_smul _ hΦ.aemeasurable, smul_smul]
  -- Both sides are probability measures and the chamber has mass `1 / n!`.
  have hmass : c * C * (n.factorial : ℝ≥0∞)⁻¹ = 1 := by
    have h1 := congrArg (· univ) hμ'
    simp only [measure_univ, smul_apply, smul_eq_mul, Measure.map_apply hΦ MeasurableSet.univ,
      preimage_univ, ← univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ, hM,
      mul_one] at h1
    exact h1.symm
  have hcC : c * C = n.factorial := by
    rw [← one_mul (n.factorial : ℝ≥0∞), ← hmass, mul_assoc, ENNReal.inv_mul_cancel
      (by exact_mod_cast n.factorial_ne_zero) (ENNReal.natCast_ne_top _), mul_one]
  rw [hμ', hcC, Measure.prod_smul_left, Measure.map_smul _ hΦ.aemeasurable]

/-- **A probability law with a spectral density, against a normalized chamber law.** Let `μ` be a
probability measure on self-adjoint matrices with density `K w(λ)` against Frobenius volume, for a
constant `K ≥ 0` and a function `w` of the ordered eigenvalues `λ`. Let `M` be the measure on
`Fin n → ℝ` with density `Z⁻¹ w(x) |det V(x)| ^ β` for a constant `Z > 0`, where `V(x)` is the
Vandermonde matrix and `β` is one over the reals and two over the complexes. If `M` gives the
strictly decreasing chamber mass `1 / n!`, then `μ` is the law of `U diag(λ) U⋆` for independent
`λ`, distributed as `n!` times `M` on the chamber, and `U` with Haar probability law. -/
theorem eq_map_prod_haarProb_of_withDensity_ofReal_mul
    {μ : Measure Herm} [IsProbabilityMeasure μ] {w : (Fin n → ℝ) → ℝ} (hw : Measurable w)
    {K Z : ℝ} (hK : 0 ≤ K) (hZ : 0 < Z)
    (hμ : μ = volume.withDensity fun A ↦ ENNReal.ofReal (K * w (orderedEigenvalues A)))
    {M : Measure (Fin n → ℝ)} (hMw : M = volume.withDensity fun d ↦
      ENNReal.ofReal (Z⁻¹ * (w d * |(vandermonde d).det| ^ Module.finrank ℝ 𝕜)))
    (hM : M chamber = (n.factorial : ℝ≥0∞)⁻¹) :
    μ = (((n.factorial : ℝ≥0∞) • M.restrict chamber).prod (haarProb Frames)).map
      fun p ↦ selfAdjointConj p.2 (selfAdjointDiagonal p.1) := by
  refine eq_map_prod_haarProb_of_withDensity_eq_smul_restrict
    (h := fun d ↦ ENNReal.ofReal (K * w d)) (C := ENNReal.ofReal (K * Z))
    (hw.const_mul K).ennreal_ofReal hμ hM ?_
  rw [hMw, restrict_withDensity isOpen_setOf_strictAnti.measurableSet,
    ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  refine withDensity_congr_ae (ae_of_all _ fun d ↦ ?_)
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (mul_nonneg hK hZ.le)]
  congr 1
  field_simp

end Measure

end TauCeti
