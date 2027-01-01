/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.Basic
public import TauCeti.Geometry.Symplectic.Manifold.JHolomorphic.Regularity
public import TauCeti.Topology.Sets.KuratowskiLimit
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import TauCeti.Analysis.Calculus.Bilinear
import TauCeti.Geometry.Manifold.MFDeriv.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Vanishing
import TauCeti.Geometry.Manifold.MFDeriv.IsInvertible
import TauCeti.Geometry.Manifold.Riemannian.Distance.ExtChartAt
import TauCeti.Geometry.Symplectic.JHolomorphic.ClosestPoint.Basic
import TauCeti.Geometry.Symplectic.JHolomorphic.ClosestPoint.Limit
import TauCeti.Geometry.Symplectic.JHolomorphic.ComplexDifferentiable

/-!
# Intersections with limits of pseudoholomorphic curves persist

Let `C n` be closed sets in an almost complex manifold of real dimension at most four, each a union
of pseudoholomorphic discs, and suppose that they converge to a closed set `Z` in the sense of
Kuratowski. The limit `Z` can be very irregular when the areas of the `C n` are unbounded. This file
nevertheless proves the following for a `C¹` pseudoholomorphic map `u` near a compact set `D ⊆ ℂ`.
If `u` meets `Z` on `D`, but only at interior points of `D`, then `u` meets `C n` on `D` for all
large `n` (`TauCeti.IsPseudoholomorphicOn.eventually_exists_mem_of_isKuratowskiLimit`).

In each chart the squared distance between `u z` and a point of `C n`, measured by a form invariant
under the almost complex structure, obeys a maximum principle by
`TauCeti.exists_eventually_not_isLocalMin_sqDist_of_jHolomorphic`. The charts are compared
through one metric on the manifold (`TauCeti.exists_metricSpace_biLipschitz_extChartAt`), and
`TauCeti.eventually_exists_mem_of_isClosestPointPenaltyAt` gives the conclusion.

## Main definitions

* `TauCeti.HasPseudoholomorphicDiscs`: a set through each point of which passes an immersed
  pseudoholomorphic disc contained in the set.

## Main results

* `TauCeti.IsPseudoholomorphicOn.eventually_exists_mem_of_isKuratowskiLimit`: persistence of
  intersections.
* `TauCeti.IsPseudoholomorphic.hasPseudoholomorphicDiscs_range`,
  `TauCeti.IsEmbeddedPseudoholomorphicImage.hasPseudoholomorphicDiscs`,
  `TauCeti.HasPseudoholomorphicDiscs.iUnion`, `TauCeti.hasPseudoholomorphicDiscs_empty`: immersed
  curves, embedded curves, their unions and the empty set are examples.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*, J. Amer.
  Math. Soc. 9 (1996), 845–918, Section 6.
-/

public section

open Filter Metric Module Set Topology
open scoped ContDiff InnerProductSpace Manifold TauCeti.ComplexManifold

namespace TauCeti

/-! ### Sets that consist of pseudoholomorphic discs -/

section Discs

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}

/-- A set `S` in an almost complex manifold **consists of pseudoholomorphic discs** if through each
of its points passes a `C¹` pseudoholomorphic map from a neighborhood of `0` in `ℂ`, immersed at
`0`, with values in `S`. Embedded and immersed pseudoholomorphic curves and their unions have this
property. -/
def HasPseudoholomorphicDiscs {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
    [IsManifold I ∞ X] (J : SmoothAlmostComplexStructure I X) (S : Set X) : Prop :=
  ∀ p ∈ S, ∃ v : ℂ → X, v 0 = p ∧ mfderiv 𝓘(ℝ, ℂ) I v 0 ≠ 0 ∧ ∀ᶠ ζ in 𝓝 0, v ζ ∈ S ∧
    ContMDiffAt 𝓘(ℝ, ℂ) I 1 v ζ ∧
      IsPseudoholomorphicAt (AlmostComplexStructure.ofComplexModule ℂ).constSmooth J v ζ

/-- The defining property of a set that consists of pseudoholomorphic discs. -/
theorem hasPseudoholomorphicDiscs_iff {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
    [IsManifold I ∞ X] {J : SmoothAlmostComplexStructure I X} {S : Set X} :
    HasPseudoholomorphicDiscs J S ↔
      ∀ p ∈ S, ∃ v : ℂ → X, v 0 = p ∧ mfderiv 𝓘(ℝ, ℂ) I v 0 ≠ 0 ∧ ∀ᶠ ζ in 𝓝 0, v ζ ∈ S ∧
        ContMDiffAt 𝓘(ℝ, ℂ) I 1 v ζ ∧
          IsPseudoholomorphicAt (AlmostComplexStructure.ofComplexModule ℂ).constSmooth J v ζ :=
  Iff.rfl

/-- A union of sets that consist of pseudoholomorphic discs consists of pseudoholomorphic discs. -/
theorem HasPseudoholomorphicDiscs.iUnion {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
    [IsManifold I ∞ X] {J : SmoothAlmostComplexStructure I X} {κ : Sort*} {S : κ → Set X}
    (h : ∀ i, HasPseudoholomorphicDiscs J (S i)) : HasPseudoholomorphicDiscs J (⋃ i, S i) := by
  intro p hp
  obtain ⟨i, hi⟩ := mem_iUnion.1 hp
  obtain ⟨v, hv0, hv1, hv⟩ := h i p hi
  exact ⟨v, hv0, hv1, hv.mono fun ζ h ↦ ⟨mem_iUnion_of_mem i h.1, h.2⟩⟩

/-- The empty set consists of pseudoholomorphic discs. -/
@[simp]
theorem hasPseudoholomorphicDiscs_empty {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
    [IsManifold I ∞ X] (J : SmoothAlmostComplexStructure I X) :
    HasPseudoholomorphicDiscs J (∅ : Set X) :=
  fun _ hp ↦ hp.elim

/-- The centred inverse chart `ζ ↦ χ⁻¹ (χ b + ζ)` of a surface has an invertible derivative at
`0`. -/
private theorem isInvertible_mfderiv_chartAt_symm_add {S : Type*} [TopologicalSpace S]
    [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) 1 S] (b : S) :
    (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun ζ : ℂ ↦ (chartAt ℂ b).symm (chartAt ℂ b b + ζ))
      0).IsInvertible := by
  have htr : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun ζ : ℂ ↦ chartAt ℂ b b + ζ) 0).IsInvertible := by
    have hd : HasFDerivAt (fun ζ : ℂ ↦ chartAt ℂ b b + ζ) (.id ℝ ℂ) 0 :=
      (hasFDerivAt_id 0).const_add _
    rw [hd.hasMFDerivAt.mfderiv]
    exact ⟨.refl ℝ ℂ, rfl⟩
  have hsymm := isInvertible_mfderiv_extChartAt_symm (I := 𝓘(ℝ, ℂ)) (x := b)
    (y := chartAt ℂ b b + 0) (by simp)
  have he : (extChartAt 𝓘(ℝ, ℂ) b).symm ∘ (fun ζ : ℂ ↦ chartAt ℂ b b + ζ) =
      fun ζ ↦ (chartAt ℂ b).symm (chartAt ℂ b b + ζ) := by
    simp only [Function.comp_def, mfld_simps]
  have h := isInvertible_mfderiv_comp hsymm htr
  rw [he] at h
  exact h

/-- **Immersed curves consist of pseudoholomorphic discs.** The image of a `C¹` pseudoholomorphic
map with injective differentials from a Riemann surface consists of pseudoholomorphic discs. The
surface need not be compact or connected, and the map need not be injective. -/
theorem IsPseudoholomorphic.hasPseudoholomorphicDiscs_range {X S : Type*} [TopologicalSpace X]
    [ChartedSpace H X] [IsManifold I ∞ X] [TopologicalSpace S] [ChartedSpace ℂ S]
    [IsManifold 𝓘(ℂ) ∞ S] {J : SmoothAlmostComplexStructure I X} {f : S → X}
    (hJf : IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ S) J f)
    (hf : ContMDiff 𝓘(ℝ, ℂ) I 1 f) (himm : ∀ x, Function.Injective (mfderiv 𝓘(ℝ, ℂ) I f x)) :
    HasPseudoholomorphicDiscs J (range f) := by
  rintro _ ⟨b, rfl⟩
  set χ := chartAt ℂ b
  have hχ : ∀ᶠ ζ in 𝓝 (0 : ℂ), χ b + ζ ∈ χ.target := by
    have : Tendsto (fun ζ ↦ χ b + ζ) (𝓝 (0 : ℂ)) (𝓝 (χ b)) := by
      simpa using (continuous_const_add (χ b)).tendsto 0
    exact this.eventually (χ.open_target.mem_nhds (χ.map_source (mem_chart_source ℂ b)))
  have htr : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 fun ζ : ℂ ↦ χ b + ζ :=
    ContDiff.contMDiff (by fun_prop)
  have hsymm : ∀ᶠ ζ in 𝓝 (0 : ℂ), ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (fun ζ ↦ χ.symm (χ b + ζ)) ζ :=
    hχ.mono fun ζ hζ ↦ ((contMDiffOn_chart_symm (I := 𝓘(ℝ, ℂ))).contMDiffAt
      (χ.open_target.mem_nhds hζ)).comp ζ (htr ζ)
  refine ⟨f ∘ fun ζ ↦ χ.symm (χ b + ζ), by simp [χ], fun h ↦ ?_, ?_⟩
  · have h1 := (mfderiv_comp_eq_zero_iff_of_injective (himm _)
      (hsymm.self_of_nhds.mdifferentiableAt one_ne_zero)).1 h
    have h2 := (DFunLike.congr_fun h1 (1 : ℂ)).trans (zero_apply _)
    exact one_ne_zero (α := ℂ)
      ((isInvertible_mfderiv_chartAt_symm_add b).injective (h2.trans (map_zero _).symm))
  · filter_upwards [hχ, hsymm] with ζ hζ hζs
    refine ⟨mem_range_self _, hf.contMDiffAt.comp ζ hζs,
      (isPseudoholomorphic_iff.1 hJf _).comp
        ((isPseudoholomorphicAt_chartAt_symm hζ).comp ?_)⟩
    have htrJ : IsPseudoholomorphicOn (AlmostComplexStructure.ofComplexModule ℂ).constSmooth
        (AlmostComplexStructure.ofComplexModule ℂ).constSmooth (fun ζ : ℂ ↦ χ b + ζ) univ :=
      (isPseudoholomorphicOn_constSmooth_iff _ _ _ _).2
        (DifferentiableOn.isConstStructureJHolomorphicOn_ofComplexModule (by fun_prop))
    exact (htrJ.isPseudoholomorphicWithinAt (mem_univ ζ)).isPseudoholomorphicAt_of_mem_nhds
      univ_mem

/-- The image of an embedded closed pseudoholomorphic curve consists of pseudoholomorphic discs. -/
theorem IsEmbeddedPseudoholomorphicImage.hasPseudoholomorphicDiscs {X : Type}
    [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
    {J : SmoothAlmostComplexStructure I X} {S : Set X}
    (hS : IsEmbeddedPseudoholomorphicImage J S) : HasPseudoholomorphicDiscs J S := by
  obtain ⟨C, rfl⟩ := isEmbeddedPseudoholomorphicImage_iff.1 hS
  exact C.isPseudoholomorphic.hasPseudoholomorphicDiscs_range C.isImmersion.contMDiff
    (C.isImmersion.mfderiv_injective one_ne_zero)

end Discs

/-! ### An invariant form -/

section Form

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The sum of a fixed inner product on `E` and its pullback under `A`. If `A² = -1` then `A`
preserves it. -/
private noncomputable def invForm (A : E →L[ℝ] E) : E →L[ℝ] E →L[ℝ] ℝ :=
  let B := (innerSL ℝ : EuclideanSpace ℝ (Fin (finrank ℝ E)) →L[ℝ] _ →L[ℝ] ℝ).bilinearComp
    (toEuclidean : E ≃L[ℝ] _).toContinuousLinearMap (toEuclidean : E ≃L[ℝ] _).toContinuousLinearMap
  B + B.bilinearComp A A

private theorem invForm_apply (A : E →L[ℝ] E) (v w : E) :
    invForm A v w =
      ⟪toEuclidean v, toEuclidean w⟫_ℝ + ⟪toEuclidean (A v), toEuclidean (A w)⟫_ℝ := by
  simp [invForm]

/-- `invForm A` depends smoothly on `A`. -/
private theorem contDiffAt_invForm {n : ℕ∞ω} {J : E → E →L[ℝ] E} {x : E} (hJ : ContDiffAt ℝ n J x) :
    ContDiffAt ℝ n (fun y ↦ invForm (J y)) x :=
  contDiffAt_const.add (((contDiff_const.contDiffOn (s := univ)).clm_bilinearComp
    (contDiffOn_id) (contDiffOn_id) _ (mem_univ (J x))).contDiffAt univ_mem |>.comp x hJ)

/-- The forms `invForm A` are positive definite, uniformly in `A`. -/
private theorem exists_norm_sq_le_invForm (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] :
    ∃ a > 0, ∀ (A : E →L[ℝ] E) (v : E), ‖v‖ ^ 2 ≤ a * invForm A v v := by
  obtain ⟨a, ha, h⟩ : ∃ a > 0, ∀ v : E, ‖v‖ ≤ a * ‖toEuclidean v‖ := by
    refine ⟨‖(toEuclidean : E ≃L[ℝ] _).symm.toContinuousLinearMap‖ + 1, by positivity, fun v ↦ ?_⟩
    have := (toEuclidean : E ≃L[ℝ] _).symm.toContinuousLinearMap.le_opNorm (toEuclidean v)
    simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply] at this
    linarith [norm_nonneg (toEuclidean v)]
  refine ⟨a ^ 2, by positivity, fun A v ↦ ?_⟩
  rw [invForm_apply, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  calc ‖v‖ ^ 2 ≤ (a * ‖toEuclidean v‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (h v) 2
    _ = a ^ 2 * ‖toEuclidean v‖ ^ 2 := by ring
    _ ≤ _ := by gcongr; exact le_add_of_nonneg_right (by positivity)

/-- An upper bound for `invForm A` in terms of the norm of `A`. -/
private theorem invForm_self_le (A : E →L[ℝ] E) (v : E) :
    invForm A v v ≤ ‖(toEuclidean : E ≃L[ℝ] _).toContinuousLinearMap‖ ^ 2 * (1 + ‖A‖ ^ 2) *
      ‖v‖ ^ 2 := by
  set T := (toEuclidean : E ≃L[ℝ] _).toContinuousLinearMap
  have h1 (w : E) : ‖toEuclidean w‖ ≤ ‖T‖ * ‖w‖ := T.le_opNorm w
  have h2 : ‖toEuclidean (A v)‖ ≤ ‖T‖ * (‖A‖ * ‖v‖) := (h1 _).trans (by gcongr; exact A.le_opNorm v)
  rw [invForm_apply, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  calc _ ≤ (‖T‖ * ‖v‖) ^ 2 + (‖T‖ * (‖A‖ * ‖v‖)) ^ 2 :=
        add_le_add (pow_le_pow_left₀ (norm_nonneg _) (h1 v) 2)
          (pow_le_pow_left₀ (norm_nonneg _) h2 2)
    _ = _ := by ring

end Form

/-! ### The squared distance in a chart -/

section Chart

variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  {J : SmoothAlmostComplexStructure I X} {u : ℂ → X} {z : ℂ} {y : X}

/-- A pseudoholomorphic `C¹` map is `C²` in charts. -/
private theorem contDiffAt_extChartAt_comp_of_eventually
    (h : ∀ᶠ ζ in 𝓝 z, ContMDiffAt 𝓘(ℝ, ℂ) I 1 u ζ ∧
      IsPseudoholomorphicAt (AlmostComplexStructure.ofComplexModule ℂ).constSmooth J u ζ)
    (hy : u z ∈ (extChartAt I y).source) : ContDiffAt ℝ 2 (extChartAt I y ∘ u) z := by
  obtain ⟨s, hs, hso, hzs⟩ := _root_.eventually_nhds_iff.1 h
  have h1 : ContMDiffOn 𝓘(ℝ, ℂ) I ∞ u s := IsPseudoholomorphicOn.contMDiffOn
    (isPseudoholomorphicOn_iff.2 fun ζ hζ ↦ (hs ζ hζ).2.isPseudoholomorphicWithinAt) hso
    fun ζ hζ ↦ (hs ζ hζ).1.contMDiffWithinAt
  have h2 : ContMDiffAt 𝓘(ℝ, ℂ) I 2 u z :=
    (h1.contMDiffAt (hso.mem_nhds hzs)).of_le (by simp)
  have h3 : ContMDiffAt I 𝓘(ℝ, E) 2 (extChartAt I y) (u z) :=
    (contMDiffAt_extChartAt' (I := I) (n := ∞) (by simpa using hy)).of_le (by simp)
  exact (h3.comp z h2).contDiffAt

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- The Cauchy-Riemann equation of a pseudoholomorphic map in a chart, in terms of `fderiv`. -/
private theorem eventually_fderiv_extChartAt_comp_mul_I
    (h : ∀ᶠ ζ in 𝓝 z, ContMDiffAt 𝓘(ℝ, ℂ) I 1 u ζ ∧
      IsPseudoholomorphicAt (AlmostComplexStructure.ofComplexModule ℂ).constSmooth J u ζ)
    (hy : u z ∈ (extChartAt I y).source) :
    ∀ᶠ ζ in 𝓝 z, ∀ w, fderiv ℝ (extChartAt I y ∘ u) ζ (Complex.I * w) =
      J.inChart y ((extChartAt I y ∘ u) ζ) (fderiv ℝ (extChartAt I y ∘ u) ζ w) := by
  filter_upwards [h, h.self_of_nhds.1.continuousAt.eventually_mem
    ((isOpen_extChartAt_source y).mem_nhds hy)] with ζ hζ hζy w
  exact J.fderiv_extChartAt_comp_apply_eq_inChart y hζ.1.continuousAt hζy
    (by simpa using hζ.2.mfderiv_apply_commute w)

/-- The value at `(z, p)` of the invariant form of the almost complex structure at `u z` on the
difference of `p` and `u z`, all in the extended chart at `x₀`. It is comparable to the squared
distance between `p` and `u z` near `x₀`. -/
private noncomputable def penalty (J : SmoothAlmostComplexStructure I X) (x₀ : X) (u : ℂ → X)
    (y : ℂ × X) : ℝ :=
  invForm (J.inChart x₀ (extChartAt I x₀ (u y.1))) (extChartAt I x₀ y.2 - extChartAt I x₀ (u y.1))
    (extChartAt I x₀ y.2 - extChartAt I x₀ (u y.1))

omit [I.Boundaryless] in
private theorem penalty_apply (J : SmoothAlmostComplexStructure I X) (x₀ : X) (u : ℂ → X)
    (y : ℂ × X) :
    penalty J x₀ u y = invForm (J.inChart x₀ (extChartAt I x₀ (u y.1)))
      (extChartAt I x₀ y.2 - extChartAt I x₀ (u y.1))
      (extChartAt I x₀ y.2 - extChartAt I x₀ (u y.1)) :=
  rfl

omit [FiniteDimensional ℝ E] in
private theorem contDiffAt_inChart_self (J : SmoothAlmostComplexStructure I X) (x₀ : X) :
    ContDiffAt ℝ 2 (J.inChart x₀) (extChartAt I x₀ x₀) :=
  (J.contDiffAt_inChart _ (mem_extChartAt_target x₀)).of_le (by simp)

/-- The penalty is continuous near `(z₀, u z₀)`. -/
private theorem eventually_continuousAt_penalty (J : SmoothAlmostComplexStructure I X)
    (hu : ∀ᶠ ζ in 𝓝 z, ContinuousAt u ζ) :
    ∀ᶠ y in 𝓝 (z, u z), ContinuousAt (penalty J (u z) u) y := by
  have hsrc := (isOpen_extChartAt_source (I := I) (u z)).mem_nhds (mem_extChartAt_source (u z))
  have hA := (continuousAt_extChartAt (I := I) (u z)).comp (f := u) hu.self_of_nhds |>.eventually
    ((contDiffAt_inChart_self J (u z)).eventually (by simp))
  have hfst {p : ℂ → Prop} (h : ∀ᶠ z in 𝓝 z, p z) : ∀ᶠ y : ℂ × X in 𝓝 (z, u z), p y.1 :=
    (continuous_fst.tendsto (z, u z)).eventually h
  filter_upwards [(continuous_snd.tendsto (z, u z)).eventually hsrc,
    hfst (hu.self_of_nhds.eventually_mem hsrc), hfst hA, hfst hu] with y h1 h2 h3 h4
  have h5 : ContinuousAt (fun y : ℂ × X ↦ extChartAt I (u z) (u y.1)) y :=
    (continuousAt_extChartAt' (I := I) h2).comp (f := fun y : ℂ × X ↦ u y.1)
      (h4.comp (f := Prod.fst) continuousAt_fst)
  have h6 : ContinuousAt (fun y : ℂ × X ↦ extChartAt I (u z) y.2 - extChartAt I (u z) (u y.1)) y :=
    ((continuousAt_extChartAt' (I := I) h1).comp (f := Prod.snd) continuousAt_snd).sub h5
  change ContinuousAt (fun y ↦ penalty J (u z) u y) y
  simp only [penalty_apply]
  exact (((contDiffAt_invForm h3).continuousAt.comp
    (f := fun y : ℂ × X ↦ extChartAt I (u z) (u y.1)) h5).clm_apply h6).clm_apply h6

/-- The penalty is bounded by a multiple of the squared distance in the chart. -/
private theorem exists_eventually_penalty_le (J : SmoothAlmostComplexStructure I X)
    (hu : ContinuousAt u z) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ y : ℂ × X in 𝓝 (z, u z),
      penalty J (u z) u y ≤ B * ‖extChartAt I (u z) y.2 - extChartAt I (u z) (u y.1)‖ ^ 2 := by
  set T := ‖(toEuclidean : E ≃L[ℝ] _).toContinuousLinearMap‖
  set A : ℂ → E →L[ℝ] E := fun ζ ↦ J.inChart (u z) (extChartAt I (u z) (u ζ))
  have hA : ContinuousAt A z := (contDiffAt_inChart_self J (u z)).continuousAt.comp
    (f := extChartAt I (u z) ∘ u) ((continuousAt_extChartAt (I := I) (u z)).comp (f := u) hu)
  have hc : ContinuousAt (fun ζ ↦ T ^ 2 * (1 + ‖A ζ‖ ^ 2)) z :=
    continuousAt_const.mul (continuousAt_const.add (hA.norm.pow 2))
  refine ⟨T ^ 2 * (1 + ‖A z‖ ^ 2) + 1, by positivity, ?_⟩
  filter_upwards [(continuous_fst.tendsto (z, u z)).eventually
    (hc.tendsto.eventually_le_const (lt_add_one _))] with y hy
  rw [penalty_apply]
  exact (invForm_self_le _ _).trans (by gcongr)

/-- **The penalty has no interior minimum.** This is
`TauCeti.exists_eventually_not_isLocalMin_sqDist_of_jHolomorphic` in the extended chart at
`u z`, with constants that do not depend on the set `S`. -/
private theorem exists_eventually_not_penalty_le (hE : finrank ℝ E ≤ 4)
    (hu : ∀ᶠ ζ in 𝓝 z, ContMDiffAt 𝓘(ℝ, ℂ) I 1 u ζ ∧
      IsPseudoholomorphicAt (AlmostComplexStructure.ofComplexModule ℂ).constSmooth J u ζ) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ᶠ y : ℂ × X in 𝓝 (z, u z), ∀ S, HasPseudoholomorphicDiscs J S →
      y.2 ∈ S → u y.1 ∉ S → ∀ ψ : ℂ → ℝ, ContDiff ℝ 2 ψ →
      ‖extChartAt I (u z) y.2 - extChartAt I (u z) (u y.1)‖ * (1 + ‖fderiv ℝ ψ y.1‖) < 1 →
      C₀ * (1 + ‖fderiv ℝ ψ y.1‖) <
        fderiv ℝ (fderiv ℝ ψ) y.1 1 1 + fderiv ℝ (fderiv ℝ ψ) y.1 Complex.I Complex.I →
      ¬ ∀ᶠ x in 𝓝 y.1 ×ˢ 𝓝[S] y.2,
        penalty J (u z) u y * Real.exp (ψ x.1 - ψ y.1) ≤ penalty J (u z) u x := by
  set φ := extChartAt I (u z)
  have hsrc := (isOpen_extChartAt_source (I := I) (u z)).mem_nhds (mem_extChartAt_source (u z))
  have hsq : ∀ᶠ x in 𝓝 ((φ ∘ u) z), ∀ v, J.inChart (u z) x (J.inChart (u z) x v) = -v := by
    filter_upwards [extChartAt_target_mem_nhds (I := I) (u z)] with x hx v using
      J.inChart_inChart _ hx v
  have hu₀ : ContinuousAt u z := hu.self_of_nhds.1.continuousAt
  obtain ⟨a, ha, hcoer⟩ := exists_norm_sq_le_invForm E
  have hA := contDiffAt_inChart_self J (u z)
  obtain ⟨C₀, hC₀, hflat⟩ := exists_eventually_not_isLocalMin_sqDist_of_jHolomorphic hE
    (u := φ ∘ u) (z₀ := z) hA (contDiffAt_invForm hA) hsq
    (.of_forall fun x v w ↦ by
      rw [invForm_apply, invForm_apply, real_inner_comm,
        real_inner_comm (toEuclidean (J.inChart (u z) x w))])
    (hsq.mono fun x hx v w ↦ by
      rw [invForm_apply, invForm_apply, hx, hx, map_neg, map_neg, inner_neg_neg, add_comm])
    (fun v hv ↦ (mul_pos_iff_of_pos_left ha).1
      ((pow_pos (norm_pos_iff.2 hv) 2).trans_le (hcoer _ v)))
    (contDiffAt_extChartAt_comp_of_eventually hu (mem_extChartAt_source _))
    (eventually_fderiv_extChartAt_comp_mul_I hu (mem_extChartAt_source _))
  have hlim : Tendsto (fun y : ℂ × X ↦ (y.1, φ y.2)) (𝓝 (z, u z)) (𝓝 (z, φ (u z))) :=
    (continuous_fst.tendsto _).prodMk_nhds
      ((continuousAt_extChartAt (I := I) (u z)).tendsto.comp (continuous_snd.tendsto _))
  refine ⟨C₀, hC₀, ?_⟩
  filter_upwards [hlim.eventually hflat, (continuous_snd.tendsto (z, u z)).eventually hsrc,
    (continuous_fst.tendsto (z, u z)).eventually (hu₀.eventually_mem hsrc)]
    with y hy hys hyu S hS hyS huS ψ hψ h1 h2 h3
  obtain ⟨v, hv0, hv1, hv⟩ := hS y.2 hyS
  have hvs : v 0 ∈ φ.source := hv0 ▸ hys
  have hv' := hv.mono fun ζ h ↦ h.2
  have hv₁ := hv'.self_of_nhds.1
  refine hy (fun h ↦ huS ((extChartAt I (u z)).injOn hys hyu h ▸ hyS)) (φ ∘ v) ψ (congrArg φ hv0)
    (contDiffAt_extChartAt_comp_of_eventually hv' hvs)
    ((hv₁.continuousAt.fderiv_extChartAt_comp_eq_zero_iff hvs).not.2 hv1)
    (eventually_fderiv_extChartAt_comp_mul_I hv' hvs) hψ.contDiffAt h1 h2 ?_
  have hvt : Tendsto v (𝓝 0) (𝓝[S] y.2) := tendsto_nhdsWithin_iff.2
    ⟨hv0 ▸ hv₁.continuousAt.tendsto, hv.mono fun ζ h ↦ h.1⟩
  have ht : Tendsto (fun x : ℂ × ℂ ↦ (x.1, v x.2)) (𝓝 (y.1, 0)) (𝓝 y.1 ×ˢ 𝓝[S] y.2) := by
    rw [nhds_prod_eq]
    exact tendsto_id.prodMap hvt
  -- `h3` is stated with `penalty`, whose defining formula is the form in the chart at `u z`.
  simpa only [penalty_apply, Function.comp_apply] using ht.eventually h3

end Chart

/-! ### Persistence of intersections -/

variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- For a metric comparable to the chart at `u z₀`, the function `penalty` is a closest point
penalty for any family of sets that consist of pseudoholomorphic discs. -/
private theorem exists_isClosestPointPenaltyAt {ι : Type*} {X : Type*} [PseudoMetricSpace X]
    [ChartedSpace H X] [IsManifold I ∞ X] {J : SmoothAlmostComplexStructure I X} {u : ℂ → X}
    {z₀ : ℂ} (hE : finrank ℝ E ≤ 4)
    (hlip : ∃ L : ℝ, 0 < L ∧ ∀ᶠ y : X × X in 𝓝 (u z₀, u z₀),
      ‖extChartAt I (u z₀) y.1 - extChartAt I (u z₀) y.2‖ ≤ L * dist y.1 y.2 ∧
        dist y.1 y.2 ≤ L * ‖extChartAt I (u z₀) y.1 - extChartAt I (u z₀) y.2‖)
    (hu : ∀ᶠ ζ in 𝓝 z₀, ContMDiffAt 𝓘(ℝ, ℂ) I 1 u ζ ∧
      IsPseudoholomorphicAt (AlmostComplexStructure.ofComplexModule ℂ).constSmooth J u ζ)
    {C : ι → Set X} (hC : ∀ n, HasPseudoholomorphicDiscs J (C n)) :
    ∃ K F, IsClosestPointPenaltyAt C u z₀ K F := by
  obtain ⟨L, hL, hlip⟩ := hlip
  obtain ⟨a, ha, hcoer⟩ := exists_norm_sq_le_invForm E
  have hu₀ : ContinuousAt u z₀ := hu.self_of_nhds.1.continuousAt
  obtain ⟨B, hB, hle⟩ := exists_eventually_penalty_le J hu₀
  obtain ⟨C₀, hC₀, hmin⟩ := exists_eventually_not_penalty_le hE hu
  have hlip' := ((hu₀.tendsto.comp (continuous_fst.tendsto (z₀, u z₀))).prodMk_nhds
    (continuous_snd.tendsto _)).eventually hlip
  simp only [Function.comp_apply, norm_sub_rev (extChartAt I (u z₀) (u _))] at hlip'
  have hc (y : ℂ × X) : ‖extChartAt I (u z₀) y.2 - extChartAt I (u z₀) (u y.1)‖ ^ 2 ≤
      a * penalty J (u z₀) u y := by
    rw [penalty_apply]
    exact hcoer _ _
  have hF0 (y : ℂ × X) : 0 ≤ penalty J (u z₀) u y :=
    nonneg_of_mul_nonneg_right ((sq_nonneg _).trans (hc y)) ha
  have hLa : 0 < L ^ 2 * a := by positivity
  have hBL : 0 < B * L ^ 2 := by positivity
  refine ⟨1 + C₀ + a + L ^ 2 * a + B * L ^ 2, penalty J (u z₀) u, by linarith,
    eventually_continuousAt_penalty J (hu.mono fun _ h ↦ h.1.continuousAt), ?_, ?_, ?_⟩
  · filter_upwards [hlip'] with y hy
    calc dist (u y.1) y.2 ^ 2
        ≤ (L * ‖extChartAt I (u z₀) y.2 - extChartAt I (u z₀) (u y.1)‖) ^ 2 :=
          pow_le_pow_left₀ dist_nonneg hy.2 2
      _ ≤ L ^ 2 * (a * penalty J (u z₀) u y) := by rw [mul_pow]; gcongr; exact hc y
      _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by linarith) (hF0 y)
  · filter_upwards [hlip', hle] with y hy hy'
    calc _ ≤ B * ‖extChartAt I (u z₀) y.2 - extChartAt I (u z₀) (u y.1)‖ ^ 2 := hy'
      _ ≤ B * (L * dist (u y.1) y.2) ^ 2 := by gcongr; exact hy.1
      _ = B * L ^ 2 * dist (u y.1) y.2 ^ 2 := by ring
      _ ≤ _ := by gcongr; linarith
  · filter_upwards [hmin] with y hy n hyC huC ψ hψ h1 h2
    have hG : 0 ≤ ‖fderiv ℝ ψ y.1‖ := norm_nonneg _
    refine hy (C n) (hC n) hyC huC ψ hψ (lt_of_pow_lt_pow_left₀ 2 zero_le_one ?_)
      (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith) (by linarith)) h2)
    rw [one_pow, mul_pow]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right ((hc y).trans ?_) (sq_nonneg _)) h1
    exact mul_le_mul_of_nonneg_right (by linarith) (hF0 y)

/-- **Pseudoholomorphic discs meeting a limit of pseudoholomorphic curves meet the curves.** Let `X`
be an almost complex manifold of real dimension at most four. Let closed sets `C n` that consist of
pseudoholomorphic discs converge to `Z` in the sense of Kuratowski, and let `u` be a `C¹`
pseudoholomorphic map on a neighborhood of a compact set `D ⊆ ℂ`. If `u` meets `Z` on `D`, but only
at interior points of `D`, then eventually `u` meets `C n` on `D`. No bound on the area of the sets
`C n` is assumed. -/
theorem IsPseudoholomorphicOn.eventually_exists_mem_of_isKuratowskiLimit [TopologicalSpace X]
    [ChartedSpace H X] [IsManifold I ∞ X] {J : SmoothAlmostComplexStructure I X}
    [T2Space X] [SigmaCompactSpace X]
    {u : ℂ → X} {U D : Set ℂ}
    (hJu : IsPseudoholomorphicOn (AlmostComplexStructure.ofComplexModule ℂ).constSmooth J u U)
    (hE : finrank ℝ E ≤ 4) {ι : Type*} {l : Filter ι} {C : ι → Set X} {Z : Set X}
    (hZ : IsKuratowskiLimit l C Z)
    (hC : ∀ᶠ n in l, IsClosed (C n) ∧ HasPseudoholomorphicDiscs J (C n))
    (hU : IsOpen U) (hu : ContMDiffOn 𝓘(ℝ, ℂ) I 1 u U)
    (hD : IsCompact D) (hDU : D ⊆ U) (hmeet : ∃ z ∈ D, u z ∈ Z)
    (hint : ∀ z ∈ D, u z ∈ Z → z ∈ interior D) :
    ∀ᶠ n in l, ∃ z ∈ D, u z ∈ C n := by
  classical
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace H X
  obtain ⟨d, rfl, hd⟩ := exists_metricSpace_biLipschitz_extChartAt I X
  -- discard the indices for which `C n` is not as required
  set C' : ι → Set X := fun n ↦
    if IsClosed (C n) ∧ HasPseudoholomorphicDiscs J (C n) then C n else ∅ with hC'
  have hCC' : C =ᶠ[l] C' := hC.mono fun n hn ↦ by simp [hC', hn]
  have hC'c (n) : IsClosed (C' n) := by
    simp only [hC']; split_ifs with h
    exacts [h.1, isClosed_empty]
  have hC'd (n) : HasPseudoholomorphicDiscs J (C' n) := by
    simp only [hC']; split_ifs with h
    exacts [h.2, hasPseudoholomorphicDiscs_empty J]
  have hu' (z) (hz : z ∈ D) : ∀ᶠ ζ in 𝓝 z, ContMDiffAt 𝓘(ℝ, ℂ) I 1 u ζ ∧
      IsPseudoholomorphicAt (AlmostComplexStructure.ofComplexModule ℂ).constSmooth J u ζ := by
    filter_upwards [hU.mem_nhds (hDU hz)] with ζ hζ
    exact ⟨hu.contMDiffAt (hU.mem_nhds hζ),
      (isPseudoholomorphicOn_iff.1 hJu ζ hζ).isPseudoholomorphicAt_of_mem_nhds (hU.mem_nhds hζ)⟩
  have key := eventually_exists_mem_of_isClosestPointPenaltyAt (hZ.congr' hCC') hC'c hD
    (hu.continuousOn.mono hDU) hmeet hint
    fun z hz _ ↦ exists_isClosestPointPenaltyAt hE (hd (u z)) (hu' z hz) hC'd
  filter_upwards [key, hCC'] with n hn hn'
  rwa [hn']

end TauCeti
