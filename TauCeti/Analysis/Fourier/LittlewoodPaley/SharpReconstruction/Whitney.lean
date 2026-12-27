/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.LittlewoodPaley.SharpReconstruction
public import TauCeti.Analysis.Normed.Module.ProjectionFamily.Basic
import TauCeti.Analysis.Fourier.FinsetSum
import TauCeti.Analysis.Fourier.Multiplier.ProjectionFamily

/-!
# Sharp Whitney cube projections on Bochner spaces

A line Hilbert transform bound `C` gives a projection of norm at most `C^d` for each
individual Whitney cube in dimension `d`. The projections annihilate one another, and
summing over the shapes at one scale recovers the sharp shell projection on all of
`Lᵖ`. In positive dimension and for `1 < p < ∞`, even the finite sums of inverse
transforms of integrable data supported in distinct Whitney cubes are dense. Thus the
finite frequency tests for sharp Littlewood–Paley estimates cover a dense set of inputs.

The separate shape index allows independent randomization of the cubes in a shell.
Using a common coefficient for all shapes instead gives the shell randomization.
Reconstruction here uses complete shells with independent upper and lower cutoffs.
It does not require unconditional convergence of the cube projections.

The rectangle comparison follows
`dyadicFrequencyCubeProjectionSymbol_ae_eq_rectangleProjectionSymbol`.
The construction of the operators adapts `exists_sharp_dyadic_reconstruction`, and the passage
to a projection family follows `exists_dyadicFrequencyShellProjectionFamily`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §5.5.
-/

public noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal FourierTransform Topology

namespace TauCeti

variable {d X : Type*} [Fintype d] [DecidableEq d]
  [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- The projection symbol for the half-open Whitney cube indexed by scale and shape. -/
def dyadicWhitneyProjectionSymbol (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X]
    (q : ℤ × ↥(dyadicWhitneyShapes (ι := d))) : EuclideanSpace ℝ d → X →L[ℂ] X :=
  (WithLp.ofLp ⁻¹' dyadicCube q.1 (dyadicWhitneyPosition q.2.val)).indicator
    (fun _ ↦ ContinuousLinearMap.id ℂ X)

open Classical in
/-- On the cube the symbol is the identity, and off the cube it vanishes. -/
@[simp]
theorem dyadicWhitneyProjectionSymbol_apply (q : ℤ × ↥(dyadicWhitneyShapes (ι := d)))
    (ξ : EuclideanSpace ℝ d) :
    dyadicWhitneyProjectionSymbol X q ξ =
      if WithLp.ofLp ξ ∈ dyadicCube q.1 (dyadicWhitneyPosition q.2.val) then
        ContinuousLinearMap.id ℂ X else 0 := by
  simp only [dyadicWhitneyProjectionSymbol, indicator_apply, mem_preimage]

/-- Applying the Whitney symbol restricts the frequency datum to its half-open cube. -/
theorem dyadicWhitneyProjectionSymbol_apply_eq_indicator
    (q : ℤ × ↥(dyadicWhitneyShapes (ι := d))) (a : EuclideanSpace ℝ d → X) :
    (fun ξ ↦ dyadicWhitneyProjectionSymbol X q ξ (a ξ)) =
      (WithLp.ofLp ⁻¹' dyadicCube q.1 (dyadicWhitneyPosition q.2.val)).indicator a := by
  classical
  funext ξ
  simp only [dyadicWhitneyProjectionSymbol_apply, indicator_apply, mem_preimage]
  split <;> simp

/-- The boundary of a Whitney cube is negligible for the rectangle multiplier estimate. -/
theorem dyadicWhitneyProjectionSymbol_ae_eq_rectangleProjectionSymbol
    (q : ℤ × ↥(dyadicWhitneyShapes (ι := d))) :
    dyadicWhitneyProjectionSymbol X q =ᵐ[volume]
      rectangleProjectionSymbol X (fun i ↦ (dyadicWhitneyPosition q.2.val i : ℝ) * 2 ^ q.1)
        (fun i ↦ ((dyadicWhitneyPosition q.2.val i : ℝ) + 1) * 2 ^ q.1) := by
  have he : dyadicCube q.1 (dyadicWhitneyPosition q.2.val) =ᵐ[volume]
      interior (dyadicCube q.1 (dyadicWhitneyPosition q.2.val)) := by
    rw [interior_dyadicCube, dyadicCube_eq_pi]
    exact Measure.ae_eq_set_pi fun _ _ ↦ Ioo_ae_eq_Ico.symm
  have h := (PiLp.volume_preserving_ofLp d).quasiMeasurePreserving.preimage_ae_eq he
  have hr (a b : d → ℝ) :=
    comp_rectangleProjectionSymbol_eq_indicator a b (ContinuousLinearMap.id ℂ X)
  simp only [ContinuousLinearMap.id_comp] at hr
  rw [dyadicWhitneyProjectionSymbol]
  refine EventuallyEq.trans ?_ (hr _ _).symm.eventuallyEq
  refine indicator_ae_eq_of_ae_eq_set (h.trans (EventuallyEqSet.of_eq ?_))
  ext ξ
  simp only [mem_preimage, interior_dyadicCube, mem_univ_pi, mem_Ioo, mem_ofPred_eq]

/-- Each Whitney projection is a Fourier symbol on every complex normed fibre. -/
theorem isFourierSymbol_dyadicWhitneyProjectionSymbol
    (q : ℤ × ↥(dyadicWhitneyShapes (ι := d))) :
    IsFourierSymbol volume (dyadicWhitneyProjectionSymbol X q) :=
  (isFourierSymbol_rectangleProjectionSymbol _ _).congr
    (dyadicWhitneyProjectionSymbol_ae_eq_rectangleProjectionSymbol q).symm

/-- The half-open convention makes the projection identities exact even on cube faces. -/
theorem dyadicWhitneyProjectionSymbol_comp (q r : ℤ × ↥(dyadicWhitneyShapes (ι := d)))
    (ξ : EuclideanSpace ℝ d) :
    (dyadicWhitneyProjectionSymbol X q ξ).comp (dyadicWhitneyProjectionSymbol X r ξ) =
      if q = r then dyadicWhitneyProjectionSymbol X q ξ else 0 := by
  by_cases h : q = r
  · subst r
    simp only [dyadicWhitneyProjectionSymbol_apply, ite_true]
    split <;> simp
  rw [ite_eq_right h, dyadicWhitneyProjectionSymbol_apply, dyadicWhitneyProjectionSymbol_apply]
  split_ifs with hq hr
  · obtain ⟨hk, hs⟩ := eq_and_eq_of_mem_dyadicCube_whitneyPosition
      q.2.property r.2.property hq hr
    exact (h (Prod.ext hk (Subtype.ext hs))).elim
  all_goals simp

/-- At each scale the Whitney symbols sum pointwise to the sharp shell symbol. -/
theorem sum_dyadicWhitneyProjectionSymbol (k : ℤ) :
    ∑ s : ↥(dyadicWhitneyShapes (ι := d)), dyadicWhitneyProjectionSymbol X (k, s) =
      dyadicFrequencyShellProjectionSymbol X k := by
  classical
  let Q (s : d → Fin 4) := dyadicCube k (dyadicWhitneyPosition s)
  have hd : (dyadicWhitneyShapes (ι := d) : Set (d → Fin 4)).PairwiseDisjoint Q := by
    intro s _ t _ hst
    exact disjoint_dyadicCube.mpr (dyadicWhitneyPosition_injective.ne hst)
  funext ξ
  have he := Finset.indicator_biUnion_apply _ Q (f := fun _ ↦ ContinuousLinearMap.id ℂ X)
    hd (WithLp.ofLp ξ)
  rw [← Finset.sum_coe_sort] at he
  rw [Finset.sum_apply, dyadicFrequencyShellProjectionSymbol_apply, dyadicFrequencyShell_eq_biUnion]
  simpa only [Q, dyadicWhitneyProjectionSymbol_apply, indicator_apply] using he.symm

variable [CompleteSpace X] {p : ℝ≥0∞} {C : ℝ≥0}

/-- A line Hilbert bound controls each Whitney projection, independently of scale and shape. -/
theorem FourierMultiplierBound.dyadicWhitneyProjection_of_hilbert
    (h : FourierMultiplierBound p
      (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) C)
    (hp : 1 ≤ p) (q : ℤ × ↥(dyadicWhitneyShapes (ι := d))) :
    FourierMultiplierBound p (dyadicWhitneyProjectionSymbol X q) (C ^ Fintype.card d) :=
  (h.rectangleProjection_of_hilbert hp _ _).congr
    (dyadicWhitneyProjectionSymbol_ae_eq_rectangleProjectionSymbol q).symm

variable [Fact (1 ≤ p)]

/-- Any bounded realizations of the Whitney and shell symbols agree after summing the
Whitney projections of a fixed scale. No common bound on the realizations is needed. -/
theorem sum_dyadicWhitneyProjection_eq_shell (hp : p ≠ ∞) (k : ℤ)
    {D : ↥(dyadicWhitneyShapes (ι := d)) →
      Lp X p (volume : Measure (EuclideanSpace ℝ d)) →L[ℂ]
        Lp X p (volume : Measure (EuclideanSpace ℝ d))}
    (hD : ∀ s (a : EuclideanSpace ℝ d → X) (_ha : Integrable a)
      (hap : MemLp (𝓕⁻ a) p volume), (D s (hap.toLp (𝓕⁻ a)) : EuclideanSpace ℝ d → X)
        =ᵐ[volume] 𝓕⁻ (fun ξ ↦ dyadicWhitneyProjectionSymbol X (k, s) ξ (a ξ)))
    {P : Lp X p (volume : Measure (EuclideanSpace ℝ d)) →L[ℂ]
      Lp X p (volume : Measure (EuclideanSpace ℝ d))}
    (hP : ∀ (a : EuclideanSpace ℝ d → X) (_ha : Integrable a)
      (hap : MemLp (𝓕⁻ a) p volume), (P (hap.toLp (𝓕⁻ a)) : EuclideanSpace ℝ d → X)
        =ᵐ[volume] 𝓕⁻ (fun ξ ↦ dyadicFrequencyShellProjectionSymbol X k ξ (a ξ))) :
    ∑ s, D s = P := by
  apply DFunLike.coe_injective
  refine (fourierInvLpDomain.denseRange_toLp (V := EuclideanSpace ℝ d) (X := X) hp).equalizer
    (ContinuousLinearMap.continuous _) P.continuous ?_
  funext a
  have ha := fourierInvLpDomain.integrable a
  have hap := fourierInvLpDomain.memLp a
  have heq : (fun ξ ↦ dyadicFrequencyShellProjectionSymbol X k ξ ((a : _ → X) ξ)) =
      ∑ s : ↥(dyadicWhitneyShapes (ι := d)), fun ξ ↦
        dyadicWhitneyProjectionSymbol X (k, s) ξ ((a : _ → X) ξ) := by
    funext ξ
    simp only [← sum_dyadicWhitneyProjectionSymbol, Finset.sum_apply, sum_apply]
  have hsum := hP a ha hap
  rw [heq, Real.fourierInv_finsetSum _ (fun s _ ↦
    (isFourierSymbol_dyadicWhitneyProjectionSymbol (k, s)).integrable_apply ha)] at hsum
  simp only [Function.comp_apply, sum_apply, fourierInvLpDomain.toLp_def]
  apply Lp.ext
  refine (Lp.coeFn_finsetSum _ _).trans (EventuallyEq.trans ?_ hsum.symm)
  exact eventuallyEq_sum fun s _ ↦ hD s a ha hap

/-- A line Hilbert bound yields pairwise annihilating Whitney projections with the
prescribed full-core action. In positive dimension, summing over all the shapes between
two independent scale cutoffs reconstructs every input, so finite sums of ranges are dense. -/
theorem exists_dyadicWhitneyProjectionFamily [Nonempty d]
    (h : FourierMultiplierBound p
      (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) C)
    (hp : 1 < p) (hp_top : p ≠ ∞) :
    ∃ D : ProjectionFamily (ℤ × ↥(dyadicWhitneyShapes (ι := d))) ℂ
        (Lp X p (volume : Measure (EuclideanSpace ℝ d))),
      (∀ q, ‖D.component q‖ ≤ C ^ Fintype.card d) ∧
      (∀ q (a : EuclideanSpace ℝ d → X) (_ha : Integrable a)
        (hap : MemLp (𝓕⁻ a) p volume), (D.component q (hap.toLp (𝓕⁻ a)) : EuclideanSpace ℝ d → X)
          =ᵐ[volume] 𝓕⁻ (fun ξ ↦ dyadicWhitneyProjectionSymbol X q ξ (a ξ))) ∧
      (∀ f, Tendsto (fun mn : ℤ × ℤ ↦
        D.partialSum (Finset.Ico mn.1 mn.2 ×ˢ Finset.univ) f) (atBot ×ˢ atTop) (𝓝 f)) ∧
      Dense D.finiteSumsOfRanges := by
  have hb (q) := h.dyadicWhitneyProjection_of_hilbert (d := d) hp.le q
  have he (q) := exists_fourierMultiplier_extension hp_top
    (fun _ ha _ ↦ (hb q).isFourierSymbol.integrable_apply ha)
    (fun _ ha hap ↦ ((hb q).memLp_and_eLpNorm_le ha hap).2)
  choose T hnorm hT _ using he
  have horth : OrthogonalIdempotents T :=
    orthogonalIdempotents_of_fourier hp_top (fun q ↦ (hb q).isFourierSymbol)
      (fun q r ↦ .of_forall (dyadicWhitneyProjectionSymbol_comp q r)) T hT
  let D : ProjectionFamily (ℤ × ↥(dyadicWhitneyShapes (ι := d))) ℂ
      (Lp X p (volume : Measure (EuclideanSpace ℝ d))) := ⟨T, horth⟩
  obtain ⟨P, -, hP, hlim⟩ := exists_homogeneous_sharp_dyadic_reconstruction (d := d) h hp hp_top
  have hconv (f) : Tendsto (fun mn : ℤ × ℤ ↦
      D.partialSum (Finset.Ico mn.1 mn.2 ×ˢ Finset.univ) f) (atBot ×ˢ atTop) (𝓝 f) := by
    refine (hlim f).congr' (.of_forall fun mn ↦ ?_)
    simp only [D.partialSum_apply, Finset.sum_product]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← sum_dyadicWhitneyProjection_eq_shell hp_top k (D := fun s ↦ T (k, s))
      (fun s ↦ hT (k, s)) (hP k), sum_apply]
  refine ⟨D, hnorm, hT, hconv, fun f ↦ ?_⟩
  exact mem_closure_of_tendsto (hconv f)
    (.of_forall fun _ ↦ D.partialSum_mem_finiteSumsOfRanges _ f)

/-- If a projection family acts by frequency restrictions on the inverse Fourier core,
density of finite sums of ranges gives density of finite sums of inverse transforms
of core data supported in the corresponding sets. -/
theorem ProjectionFamily.dense_sum_fourierInv_of_indicator
    {V ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (D : ProjectionFamily ι ℂ (Lp X p (volume : Measure V))) (hp : p ≠ ∞)
    (hd : Dense D.finiteSumsOfRanges) {Q : ι → Set V}
    (hQ : ∀ i, NullMeasurableSet (Q i) volume)
    (hD : ∀ i (a : V → X) (_ha : Integrable a) (hap : MemLp (𝓕⁻ a) p volume),
      (D.component i (hap.toLp (𝓕⁻ a)) : V → X) =ᵐ[volume] 𝓕⁻ ((Q i).indicator a)) :
    Dense {f : Lp X p (volume : Measure V) |
      ∃ (S : Finset ι) (a : S → fourierInvLpDomain V X p),
        (∀ i : S, Function.support (a i : V → X) ⊆ Q i.val) ∧
        f = ∑ i, fourierInvLpDomain.toLp (a i)} := by
  intro f
  refine closure_minimal ?_ isClosed_closure (hd f)
  intro x hx
  obtain ⟨S, y, rfl⟩ := (D.mem_finiteSumsOfRanges_iff x).mp hx
  refine (fourierInvLpDomain.denseRange_toLp hp).induction_on y
    (isClosed_closure.preimage (D.partialSum S).continuous) fun a ↦ subset_closure ?_
  have ha := fourierInvLpDomain.integrable a
  have he (i : S) := hD i.val a ha (fourierInvLpDomain.memLp a)
  let b (i : S) : fourierInvLpDomain V X p :=
    ⟨(Q i.val).indicator (a : V → X), mem_fourierInvLpDomain.mpr
      ⟨ha.indicator₀ (hQ i.val), (Lp.memLp _).ae_eq (he i)⟩⟩
  refine ⟨S, b, fun _ ↦ Set.support_indicator_subset, ?_⟩
  rw [D.partialSum_apply, ← Finset.sum_coe_sort, fourierInvLpDomain.toLp_def a]
  exact Finset.sum_congr rfl fun i _ ↦
    Lp.ext ((he i).trans (fourierInvLpDomain.toLp_ae (b i)).symm)

/-- Finite sums of inverse transforms of integrable data supported in distinct Whitney
cubes are dense in Bochner `Lᵖ`. Each summand separately belongs to `Lᵖ`, as required
when testing a randomized inequality on the individual pieces. -/
theorem dense_sum_fourierInv_dyadicWhitney [Nonempty d]
    (h : FourierMultiplierBound p
      (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) C)
    (hp : 1 < p) (hp_top : p ≠ ∞) :
    Dense {f : Lp X p (volume : Measure (EuclideanSpace ℝ d)) |
      ∃ (S : Finset (ℤ × ↥(dyadicWhitneyShapes (ι := d))))
        (a : S → fourierInvLpDomain (EuclideanSpace ℝ d) X p),
        (∀ q : S, Function.support (a q : EuclideanSpace ℝ d → X) ⊆
          WithLp.ofLp ⁻¹' dyadicCube q.val.1 (dyadicWhitneyPosition q.val.2.val)) ∧
        f = ∑ q, fourierInvLpDomain.toLp (a q)} := by
  obtain ⟨D, -, hD, -, hd⟩ := exists_dyadicWhitneyProjectionFamily (d := d) h hp hp_top
  refine D.dense_sum_fourierInv_of_indicator hp_top hd
    (Q := fun q ↦ WithLp.ofLp ⁻¹' dyadicCube q.1 (dyadicWhitneyPosition q.2.val)) ?_ ?_
  · exact fun _ ↦ ((measurableSet_dyadicCube _ _).preimage
      (PiLp.continuous_ofLp 2 _).measurable).nullMeasurableSet
  · intro q a ha hap
    simpa only [dyadicWhitneyProjectionSymbol_apply_eq_indicator] using hD q a ha hap

end TauCeti
