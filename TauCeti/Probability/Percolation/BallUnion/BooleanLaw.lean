/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Probability.Percolation.BallUnion.Cluster
public import TauCeti.Probability.PointProcess.Poisson.Superposition.Law
public import TauCeti.Probability.StochasticOrder.UpperSets
import TauCeti.Probability.PointProcess.Poisson.Acceptance

/-!
# The Poisson Boolean model with random radii

The Poisson Boolean model on `ℝ^d` with intensity `γ` and radius law `ν` centres an open ball at
each point of a Poisson process of intensity `γ` and gives the balls independent radii of law `ν`.
Its configuration is a Poisson random measure on centres and radii, with intensity
`γ • (volume.prod ν)`; its law `TauCeti.booleanLaw d γ ν` is the Poisson law of that intensity,
on the configurations `Measure (EuclideanSpace ℝ (Fin d) × ℝ)` whose ball unions, clusters and
annulus crossings are studied in `TauCeti.Probability.Percolation.BallUnion.Cluster`. A radius
`≤ 0` gives an empty ball, so `ν` is any σ-finite measure on `ℝ`; a radius law is a probability
measure.

This file proves the two structural properties of the model used throughout subcritical
continuum percolation. The model at intensity `γ₁ + γ₂` is the superposition of independent
models at intensities `γ₁` and `γ₂`, and the model is invariant under moving the centres by a
measure-preserving map, in particular by a translation. The models at two intensities can be
coupled so that the configuration of the smaller intensity lies below that of the larger one. So an
event that persists when balls are added, such as percolation or an annulus crossing, has a
probability that is monotone in the intensity. Hence percolation has probability zero below the
critical intensity and positive probability above it, and the set of positive intensities at which
annulus crossings become unlikely at large scales is an interval, which has left end `0` unless it
is empty.

## Main definitions

* `TauCeti.booleanLaw d γ ν`: the law of the Poisson Boolean model.
* `TauCeti.booleanCriticalIntensity d ν`: the critical intensity `γ_c(ν)`, the supremum in
  `ℝ≥0∞` of the intensities at which percolation has probability `0`. The threshold
  `TauCeti.criticalIntensity` of `TauCeti.Probability.Percolation.BooleanModel.Basic` is that of the
  model with one fixed radius, percolation there being an infinite chain of atoms.
* `TauCeti.annulusSubcriticalSet d ν`: the set `Λ̂(ν)` of positive intensities at which the
  probability of crossing the annulus between the spheres of radii `r` and `2 * r` tends to `0`.

## Main results

* `TauCeti.booleanLaw_add`: superposition.
* `TauCeti.map_booleanLaw_of_measurePreserving`, `TauCeti.map_booleanLaw_translate`: invariance
  under measure-preserving maps of the centres, and under translations.
* `TauCeti.stochasticLE_booleanLaw_of_le`: the law increases stochastically with the intensity, so
  the probability of an upper set of configurations is monotone in the intensity.
* `TauCeti.booleanLaw_setOf_percolates_eq_zero_of_lt_booleanCriticalIntensity`: no percolation below
  the critical intensity.
* `TauCeti.booleanLaw_setOf_percolates_ne_zero_of_booleanCriticalIntensity_lt`: percolation with
  positive probability above the critical intensity.
* `TauCeti.mem_annulusSubcriticalSet_of_le`, `TauCeti.ordConnected_annulusSubcriticalSet`:
  `Λ̂(ν)` is an interval, which has left end `0` unless it is empty.

## References

* J.-B. Gouéré, *Subcritical regimes in the Poisson Boolean model of continuum percolation*,
  Ann. Probab. 36 (2008), 1209–1220.
* J.-B. Gouéré and M. Théret, *Equivalence of some subcritical properties in continuum
  percolation*, arXiv:1803.00793: the set `Λ̂(ν)`.
* G. Last and M. Penrose, *Lectures on the Poisson Process*, Cambridge University Press, 2018,
  Theorem 3.3 (superposition) and Theorem 5.1 (mapping).
-/

public section

open MeasureTheory Measure ProbabilityTheory Set Filter Topology TauCeti.Probability
open scoped ENNReal NNReal

namespace TauCeti

variable (d : ℕ) (γ : ℝ≥0) (ν : Measure ℝ) [SigmaFinite ν]

/-- The law of the **Poisson Boolean model** on `ℝ^d` with intensity `γ` and radius law `ν`: the
Poisson law of the intensity `γ • (volume.prod ν)` on pairs of a centre and a radius. -/
noncomputable def booleanLaw : Measure (Measure (EuclideanSpace ℝ (Fin d) × ℝ)) :=
  (γ • (volume : Measure (EuclideanSpace ℝ (Fin d))).prod ν).poissonLaw

theorem booleanLaw_def :
    booleanLaw d γ ν = (γ • (volume : Measure (EuclideanSpace ℝ (Fin d))).prod ν).poissonLaw :=
  (rfl)

instance : IsProbabilityMeasure (booleanLaw d γ ν) := by
  rw [booleanLaw_def]
  infer_instance

/-- Under the law of the Boolean model the configuration is a Poisson random measure with
intensity `γ • (volume.prod ν)`. -/
theorem isPoissonRandomMeasure_booleanLaw :
    IsPoissonRandomMeasure (booleanLaw d γ ν) id
      (γ • (volume : Measure (EuclideanSpace ℝ (Fin d))).prod ν) :=
  isPoissonRandomMeasure_poissonLaw _

/-- A measurable random configuration is a Poisson random measure with intensity
`γ • (volume.prod ν)` exactly when its law is that of the Boolean model. -/
theorem isPoissonRandomMeasure_iff_hasLaw_booleanLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure (EuclideanSpace ℝ (Fin d) × ℝ)} (hN : Measurable N) :
    IsPoissonRandomMeasure P N (γ • (volume : Measure (EuclideanSpace ℝ (Fin d))).prod ν) ↔
      HasLaw N (booleanLaw d γ ν) P :=
  isPoissonRandomMeasure_iff_hasLaw_poissonLaw hN

/-- At intensity `0` the configuration is empty. -/
@[simp]
theorem booleanLaw_zero : booleanLaw d 0 ν = dirac 0 := by
  simp [booleanLaw_def]

/-- **Superposition**: the Boolean model at intensity `γ₁ + γ₂` is the sum of independent
Boolean models at intensities `γ₁` and `γ₂`. -/
theorem booleanLaw_add (γ₁ γ₂ : ℝ≥0) :
    booleanLaw d (γ₁ + γ₂) ν =
      ((booleanLaw d γ₁ ν).prod (booleanLaw d γ₂ ν)).map (fun q ↦ q.1 + q.2) := by
  simp only [booleanLaw_def, add_smul, poissonLaw_add]

/-- The Boolean model is invariant under moving every centre by a measure-preserving map. -/
theorem map_booleanLaw_of_measurePreserving
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hg : MeasurePreserving g volume volume) :
    (booleanLaw d γ ν).map (fun μ ↦ μ.map (Prod.map g id)) = booleanLaw d γ ν := by
  have hT := (hg.prod (.id ν)).smul_measure γ
  have : SigmaFinite ((γ • (volume : Measure (EuclideanSpace ℝ (Fin d))).prod ν).map
      (Prod.map g id)) := by rw [hT.map_eq]; infer_instance
  rw [booleanLaw_def, map_poissonLaw _ hT.measurable]
  congr 1
  exact hT.map_eq

/-- **Translation invariance**: the Boolean model is invariant under translating every centre by
`x`. -/
theorem map_booleanLaw_translate (x : EuclideanSpace ℝ (Fin d)) :
    (booleanLaw d γ ν).map (fun μ ↦ μ.map (fun p ↦ (p.1 + x, p.2))) = booleanLaw d γ ν :=
  map_booleanLaw_of_measurePreserving d γ ν (measurePreserving_add_right volume x)

/-- **Monotone coupling**: the law of the Boolean model increases stochastically with the
intensity. So an event that persists when balls are added has a probability that is monotone in the
intensity. -/
theorem stochasticLE_booleanLaw_of_le {γ γ' : ℝ≥0} (h : γ ≤ γ') :
    StochasticLE (booleanLaw d γ ν) (booleanLaw d γ' ν) :=
  stochasticLE_poissonLaw_smul_of_le _ h

/-- The probability of percolation is monotone in the intensity. -/
theorem monotone_booleanLaw_setOf_percolates :
    Monotone fun γ : ℝ≥0 ↦ booleanLaw d γ ν {μ | μ.Percolates} := fun _ _ h ↦
  (stochasticLE_booleanLaw_of_le d ν h).measure_le measurableSet_setOf_percolates
    isUpperSet_setOf_percolates

/-- The probability of an annulus crossing at a fixed scale is monotone in the intensity. -/
theorem monotone_booleanLaw_setOf_crossesAnnulus (r : ℝ) :
    Monotone fun γ : ℝ≥0 ↦ booleanLaw d γ ν {μ | μ.CrossesAnnulus r} := fun _ _ h ↦
  (stochasticLE_booleanLaw_of_le d ν h).measure_le (measurableSet_setOf_crossesAnnulus r)
    (isUpperSet_setOf_crossesAnnulus r)

/-- At intensity `0` there is no ball, and percolation has probability `0`. -/
theorem booleanLaw_zero_setOf_percolates : booleanLaw d 0 ν {μ | μ.Percolates} = 0 := by
  rw [booleanLaw_zero, dirac_apply' _ measurableSet_setOf_percolates]
  simp [not_percolates_zero]

/-! ### The critical intensity -/

/-- The **critical intensity** `γ_c(ν)` of the Boolean model with radius law `ν`: the supremum,
in `ℝ≥0∞`, of the intensities at which percolation has probability `0`. Intensity `0` is one of
them (`TauCeti.booleanLaw_zero_setOf_percolates`). -/
noncomputable def booleanCriticalIntensity : ℝ≥0∞ :=
  ⨆ (γ : ℝ≥0) (_ : booleanLaw d γ ν {μ | μ.Percolates} = 0), (γ : ℝ≥0∞)

theorem booleanCriticalIntensity_def : booleanCriticalIntensity d ν =
    ⨆ (γ : ℝ≥0) (_ : booleanLaw d γ ν {μ | μ.Percolates} = 0), (γ : ℝ≥0∞) := (rfl)

variable {d γ ν}

/-- An intensity at which percolation has probability `0` is at most the critical intensity. -/
theorem le_booleanCriticalIntensity (h : booleanLaw d γ ν {μ | μ.Percolates} = 0) :
    (γ : ℝ≥0∞) ≤ booleanCriticalIntensity d ν :=
  le_iSup₂ (f := fun (γ : ℝ≥0) (_ : booleanLaw d γ ν {μ | μ.Percolates} = 0) ↦ (γ : ℝ≥0∞)) γ h

/-- A bound on all intensities at which percolation has probability `0` bounds the critical
intensity. -/
theorem booleanCriticalIntensity_le {a : ℝ≥0∞}
    (h : ∀ γ : ℝ≥0, booleanLaw d γ ν {μ | μ.Percolates} = 0 → (γ : ℝ≥0∞) ≤ a) :
    booleanCriticalIntensity d ν ≤ a :=
  iSup₂_le h

/-- **No percolation below the critical intensity.** -/
theorem booleanLaw_setOf_percolates_eq_zero_of_lt_booleanCriticalIntensity
    (h : (γ : ℝ≥0∞) < booleanCriticalIntensity d ν) :
    booleanLaw d γ ν {μ | μ.Percolates} = 0 := by
  obtain ⟨γ', h'⟩ := lt_iSup_iff.1 h
  obtain ⟨hγ', hlt⟩ := lt_iSup_iff.1 h'
  exact nonpos_iff_eq_zero.1
    ((monotone_booleanLaw_setOf_percolates d ν (ENNReal.coe_le_coe.1 hlt.le)).trans_eq hγ')

/-- Above the critical intensity percolation has positive probability. -/
theorem booleanLaw_setOf_percolates_ne_zero_of_booleanCriticalIntensity_lt
    (h : booleanCriticalIntensity d ν < γ) :
    booleanLaw d γ ν {μ | μ.Percolates} ≠ 0 :=
  fun h0 ↦ (le_booleanCriticalIntensity h0).not_gt h

/-! ### The annulus-subcritical intensities -/

variable (d ν) in
/-- The set `Λ̂(ν)` of **annulus-subcritical intensities**: the positive intensities `γ` at which
the probability that some component of the ball union meets both spheres of radii `r` and `2 * r`
about the origin tends to `0` as `r → ∞`. -/
def annulusSubcriticalSet : Set ℝ≥0 :=
  {γ | 0 < γ ∧ Tendsto (fun r : ℝ ↦ booleanLaw d γ ν {μ | μ.CrossesAnnulus r}) atTop (𝓝 0)}

theorem mem_annulusSubcriticalSet_iff : γ ∈ annulusSubcriticalSet d ν ↔
    0 < γ ∧ Tendsto (fun r : ℝ ↦ booleanLaw d γ ν {μ | μ.CrossesAnnulus r}) atTop (𝓝 0) :=
  Iff.rfl

/-- In dimension `0` there is no point of positive norm, so no annulus at a positive scale is
crossed, and every positive intensity is annulus-subcritical. -/
@[simp]
theorem annulusSubcriticalSet_zero (ν : Measure ℝ) [SigmaFinite ν] :
    annulusSubcriticalSet 0 ν = Ioi 0 := by
  ext γ
  refine mem_annulusSubcriticalSet_iff.trans (and_iff_left ?_)
  refine tendsto_const_nhds.congr' ((eventually_gt_atTop 0).mono fun r hr ↦ ?_)
  refine (measure_mono_null (t := ∅) (fun μ hμ ↦ ?_) measure_empty).symm
  obtain ⟨x, -, hx, -⟩ := crossesAnnulus_iff.1 hμ
  rw [Subsingleton.elim x 0, norm_zero] at hx
  exact hr.ne hx

/-- Every positive intensity below an annulus-subcritical one is annulus-subcritical. -/
theorem mem_annulusSubcriticalSet_of_le {γ' : ℝ≥0} (hγ : γ ∈ annulusSubcriticalSet d ν)
    (h0 : 0 < γ') (hle : γ' ≤ γ) : γ' ∈ annulusSubcriticalSet d ν :=
  ⟨h0, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hγ.2 (fun _ ↦ bot_le)
    fun r ↦ monotone_booleanLaw_setOf_crossesAnnulus d ν r hle⟩

variable (d ν) in
/-- The annulus-subcritical intensities form an interval, possibly empty. When it is nonempty its
left end is `0`, by `TauCeti.mem_annulusSubcriticalSet_of_le`. -/
theorem ordConnected_annulusSubcriticalSet : (annulusSubcriticalSet d ν).OrdConnected :=
  ⟨fun _ hx _ hy _ hz ↦ mem_annulusSubcriticalSet_of_le hy (hx.1.trans_le hz.1) hz.2⟩

end TauCeti
