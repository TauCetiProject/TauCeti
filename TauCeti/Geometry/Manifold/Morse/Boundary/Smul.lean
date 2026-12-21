/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.SignedChainComplex
public import TauCeti.Geometry.Manifold.Morse.PseudoGradient.Smul
public import TauCeti.Geometry.Manifold.Morse.ScalarComposition

/-!
# The integral Morse complex of a positive multiple of a Morse function

Let `f` be a Morse function on a compact boundaryless manifold, `X` a pseudo-gradient adapted to
`f` and `c > 0` a constant. Then `X` is adapted to `c • f`
(`TauCeti.IsAdaptedPseudoGradient.smul`), with the same flow and the same Morse–Smale condition,
and `c • f` has the critical points of `f`, with the same Morse indices. This file proves that the
integral Morse complex of `(c • f, X)` is that of `(f, X)`, signs included
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseComplexSmulIso`). This is the
positive-rescaling normalization of the Morse complex of a small autonomous Hamiltonian `ε f`.

The Morse chart `φ` of `f` at a critical point becomes the Morse chart of `c • f` with the same
chart and weights and coordinates multiplied by `√c` (`TauCeti.MorseChart.smul`). In it:

* the coordinates of negative weight are multiplied by `√c`, and their extension by zero is divided
  by `√c` (`TauCeti.MorseChart.smul_negativeCoord`, `TauCeti.MorseChart.smul_negativeExtend`);
* the linear flow is unchanged, so are the times of linear forward and backward flow;
* hence the normal coordinates of the stable manifolds are multiplied by `√c`, and the unstable
  frames are precomposed with division by `√c`
  (`TauCeti.IsAdaptedPseudoGradient.stableNormal_smul_apply`,
  `TauCeti.IsAdaptedPseudoGradient.unstableFrame_smul_apply`).

The differential of `c • f` is `c` times that of `f`. So the comparison map of a trajectory, whose
sign orients it, is that of `(f, X)` with its first component, the derivative of the function
along the unstable frame, multiplied by `c / √c = √c`, and its second component unchanged
(`TauCeti.IsAdaptedPseudoGradient.trajectoryComparison_smul_apply`). A positive multiple of a
coordinate preserves orientations, so the signs of the trajectories, for the orientations of the
unstable manifolds carried over unchanged, are those of `(f, X)`
(`TauCeti.IsAdaptedPseudoGradient.trajectorySign_smul`). The trajectories themselves are the same,
since the middle level of `c • f` between two critical points is the middle level of `f`.

Orientation data `𝔬` for `(f, X)` give orientation data `𝔬.smul hc` for `(c • f, X)`
(`TauCeti.MorseOrientation.smul`), and the identification of the critical points of `c • f` with
those of `f` intertwines the two integral Morse boundaries
(`TauCeti.IsAdaptedPseudoGradient.domLCongr_comp_signedMorseBoundary_smul`), over every ring.

## Main definitions

* `TauCeti.criticalPointsIndexSmulEquiv`: the critical points of `c • f` of index `n` are those of
  `f` of index `n`.
* `TauCeti.MorseOrientation.smul`: orientation data for `(f, X)` as orientation data for
  `(c • f, X)`.
* `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseComplexSmulIso`: the integral Morse
  complex of `(c • f, X)` is that of `(f, X)`.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `trajectoryComparison_smul_apply`: the comparison maps of `(c • f, X)` and `(f, X)`.
* `trajectorySign_smul`, `signedTrajectoryCount_smul`: the signs of the trajectories and the signed
  counts do not change.
* `signedMorseBoundaryCoeff_smul`, `domLCongr_comp_signedMorseBoundary_smul`: neither do the
  coefficients of the integral Morse boundary.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §2.3 (orientations of the descending manifolds and the signs
  of flow lines).
* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014,
  Chapter 4 (the Morse complex with integer coefficients).
-/

public section

noncomputable section

open CategoryTheory Function Set
open scoped ContDiff Manifold

namespace TauCeti

section CriticalPoints

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M] {f : M → ℝ} {c : ℝ}

/-- The critical points of `c • f` of index `n`, for `c > 0`, are those of `f` of index `n`: the
two functions have the same critical points (`TauCeti.criticalPoints_const_smul`), with the same
Morse indices (`TauCeti.manifoldMorseIndex_smul_of_pos`). -/
@[expose]
def criticalPointsIndexSmulEquiv (hc : 0 < c) (n : ℕ) :
    {p : criticalPoints I (c • f) // manifoldMorseIndex I (c • f) p = n} ≃
      {p : criticalPoints I f // manifoldMorseIndex I f p = n} :=
  (Set.equivOfEq (criticalPoints_const_smul hc.ne')).subtypeEquiv fun p ↦ by
    rw [manifoldMorseIndex_smul_of_pos hc]
    rfl

/-- The identification of the critical points of index `n` keeps the points. -/
@[simp]
theorem coe_coe_criticalPointsIndexSmulEquiv_apply (hc : 0 < c) (n : ℕ)
    (p : {p : criticalPoints I (c • f) // manifoldMorseIndex I (c • f) p = n}) :
    ((criticalPointsIndexSmulEquiv I hc n p : criticalPoints I f) : M) = p :=
  rfl

/-- The inverse identification of the critical points of index `n` keeps the points. -/
@[simp]
theorem coe_coe_criticalPointsIndexSmulEquiv_symm_apply (hc : 0 < c) (n : ℕ)
    (p : {p : criticalPoints I f // manifoldMorseIndex I f p = n}) :
    (((criticalPointsIndexSmulEquiv I hc n).symm p : criticalPoints I (c • f)) : M) = p :=
  rfl

end CriticalPoints

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {c : ℝ} (hc : 0 < c)

namespace MorseChart

variable {x : M} (φ : MorseChart E f x)

include hc in
/-- The rescaled Morse chart multiplies the coordinates of negative weight by `√c`. -/
@[simp]
theorem smul_negativeCoord : (φ.smul hc).negativeCoord = √c • φ.negativeCoord := by
  ext v i
  simp

/-- The rescaled Morse chart divides the extension by zero of the coordinates of negative weight
by `√c`. -/
@[simp]
theorem smul_negativeExtend : (φ.smul hc).negativeExtend = (√c)⁻¹ • φ.negativeExtend := by
  have hc' : √c ≠ 0 := Real.sqrt_ne_zero'.2 hc
  refine LinearMap.ext fun v ↦ (φ.smul hc).coord.injective (funext fun i ↦ ?_)
  have h : (φ.smul hc).coord (((√c)⁻¹ • φ.negativeExtend) v) = φ.coord (φ.negativeExtend v) := by
    rw [LinearMap.smul_apply, smul_coord_apply, map_smul, smul_smul, mul_inv_cancel₀ hc',
      one_smul]
  rw [h]
  by_cases hi : φ.weight i < 0
  · exact (coord_negativeExtend_of_weight_neg (φ.smul hc) v ⟨i, hi⟩).trans
      (coord_negativeExtend_of_weight_neg φ v ⟨i, hi⟩).symm
  · exact (coord_negativeExtend_of_not_weight_neg (φ.smul hc) v hi).trans
      (coord_negativeExtend_of_not_weight_neg φ v hi).symm

/-- **The linear flow does not change.** Read in the coordinates of the rescaled chart, the linear
flow of the weights moves a vector of the model as it does in the coordinates of `φ`. -/
theorem smul_coord_symm_linearFlow (t : ℝ) (z : E) :
    (φ.smul hc).coord.symm ((φ.smul hc).linearFlow t ((φ.smul hc).coord z)) =
      φ.coord.symm (φ.linearFlow t (φ.coord z)) := by
  refine (φ.smul hc).coord.injective ?_
  rw [LinearEquiv.apply_symm_apply, smul_coord_apply, smul_coord_apply,
    LinearEquiv.apply_symm_apply]
  ext i
  simp only [MorseBottChart.linearFlow_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- **The target orientation of the rescaled chart.** Carrying the orientation `oq` of the
coordinates of negative weight of `φ` over to the rescaled chart, by recasting its index type,
recasts the target orientation of the trajectories ending at the centre. -/
theorem trajectoryTargetOrientation_smul {p : M}
    (oq : Orientation ℝ ({i // φ.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f x)))
    (hpq : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f x + 1)
    (hpq' : manifoldMorseIndex 𝓘(ℝ, E) (c • f) p = manifoldMorseIndex 𝓘(ℝ, E) (c • f) x + 1) :
    (φ.smul hc).trajectoryTargetOrientation
        (Orientation.reindex ℝ _ (finCongr (manifoldMorseIndex_smul_of_pos hc f x).symm) oq) hpq' =
      Orientation.reindex ℝ _ (finCongr (manifoldMorseIndex_smul_of_pos hc f p).symm)
        (φ.trajectoryTargetOrientation oq hpq) := by
  rw [trajectoryTargetOrientation_def, trajectoryTargetOrientation_def,
    Orientation.prod_reindex_finCongr_right, Orientation.reindex_finCongr_reindex_finCongr,
    Orientation.reindex_finCongr_reindex_finCongr]

include hc in
/-- **A positive multiple of the first coordinate preserves the target orientation.** -/
private theorem map_prodCongr_smulOfNeZero_trajectoryTargetOrientation {p : M}
    (oq : Orientation ℝ ({i // φ.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f x)))
    (hpq : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f x + 1) :
    Orientation.map _ ((LinearEquiv.smulOfNeZero ℝ ℝ √c (Real.sqrt_ne_zero'.2 hc)).prodCongr
        (LinearEquiv.refl ℝ ({i // φ.weight i < 0} → ℝ))) (φ.trajectoryTargetOrientation oq hpq) =
      φ.trajectoryTargetOrientation oq hpq := by
  rw [trajectoryTargetOrientation_def, Orientation.map_reindex, Orientation.map_prod,
    Orientation.map_smulOfNeZero_of_pos _ (Real.sqrt_pos.2 hc), Orientation.map_refl,
    Equiv.refl_apply]

end MorseChart

namespace MorseOrientation

/-- **Orientation data for a positive multiple.** Orientation data `𝔬` for `(f, X)` give orientation
data for `(c • f, X)`: at a critical point `p`, the rescaled Morse chart of `𝔬` at `p`
(`TauCeti.MorseChart.smul`), with the orientation of `𝔬` at `p`, its index type recast along the
equality of the Morse indices. -/
-- The body is exposed: the type of `orientation` depends on `chart`, and stating
-- `smul_orientation` needs `(𝔬.smul hc).chart` to reduce to the rescaled charts.
@[expose]
def smul (𝔬 : MorseOrientation f X) : MorseOrientation (c • f) X where
  chart p := (𝔬.chart (Set.equivOfEq (criticalPoints_const_smul hc.ne') p)).smul hc
  coord_mfderiv_chart p :=
    (𝔬.chart (Set.equivOfEq (criticalPoints_const_smul hc.ne') p)).coord_mfderiv_smul hc
      (𝔬.coord_mfderiv_chart _)
  orientation p := Orientation.reindex ℝ _ (finCongr (manifoldMorseIndex_smul_of_pos hc f p).symm)
    (𝔬.orientation (Set.equivOfEq (criticalPoints_const_smul hc.ne') p))

variable (𝔬 : MorseOrientation f X)

/-- The Morse charts of the rescaled orientation data are the rescaled Morse charts. -/
@[simp]
theorem smul_chart (p : criticalPoints 𝓘(ℝ, E) (c • f)) :
    (𝔬.smul hc).chart p = (𝔬.chart (Set.equivOfEq (criticalPoints_const_smul hc.ne') p)).smul hc :=
  rfl

/-- The orientations of the rescaled orientation data are those of `𝔬`, with their index types
recast. -/
@[simp]
theorem smul_orientation (p : criticalPoints 𝓘(ℝ, E) (c • f)) :
    (𝔬.smul hc).orientation p =
      Orientation.reindex ℝ _ (finCongr (manifoldMorseIndex_smul_of_pos hc f p).symm)
        (𝔬.orientation (Set.equivOfEq (criticalPoints_const_smul hc.ne') p)) :=
  rfl

end MorseOrientation

namespace IsAdaptedPseudoGradient

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M]
  (hX : IsAdaptedPseudoGradient f X)

/-! ### Trajectories, frames and comparison maps -/

/-- **The trajectories do not change**: the middle level of `c • f` between two points is the middle
level of `f`. -/
@[simp]
theorem morseTrajectorySlice_smul (p q : M) :
    (hX.smul hc).morseTrajectorySlice p q = hX.morseTrajectorySlice p q := by
  ext z
  simp only [mem_morseTrajectorySlice, hX.smul_flow hc, Pi.smul_apply, smul_eq_mul, ← mul_add,
    mul_div_assoc, mul_right_inj' hc.ne']

variable {x : M} (φ : MorseChart E f x)

/-- The times of linear forward flow in the rescaled chart are those in `φ`. -/
@[simp]
theorem linearForwardTimes_smul (y : M) :
    (hX.smul hc).linearForwardTimes (φ.smul hc) y = hX.linearForwardTimes φ y := by
  ext T
  rw [mem_linearForwardTimes, mem_linearForwardTimes, hX.smul_flow hc]
  refine and_congr Iff.rfl (forall₂_congr fun t _ ↦ ?_)
  rw [MorseChart.smul_coord_symm_linearFlow]

/-- The times of linear backward flow in the rescaled chart are those in `φ`. -/
@[simp]
theorem linearBackwardTimes_smul (y : M) :
    (hX.smul hc).linearBackwardTimes (φ.smul hc) y = hX.linearBackwardTimes φ y := by
  ext T
  rw [mem_linearBackwardTimes, mem_linearBackwardTimes, hX.smul_flow hc]
  refine and_congr Iff.rfl (forall₂_congr fun t _ ↦ ?_)
  rw [MorseChart.smul_coord_symm_linearFlow]

variable {φ}
  (hφ : ∀ y ∈ φ.toChart.source,
    φ.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart y (X y)) =
      fun i ↦ -(φ.weight i * φ.coord (φ.toChart y) i))
include hφ

/-- **The normal coordinates are multiplied by `√c`.** At a point `y` of `W^s(x)`, the normal
coordinates of the stable manifold in the rescaled chart are `√c` times those in `φ`. -/
theorem stableNormal_smul_apply {y : M} (hy : y ∈ hX.flow.stableSet x)
    (w : TangentSpace 𝓘(ℝ, E) y) :
    (hX.smul hc).stableNormal (φ.smul hc) y w = √c • hX.stableNormal φ y w := by
  obtain ⟨T, hT⟩ := (hX.eventually_mem_linearForwardTimes hφ hy).exists
  have hT' : T ∈ (hX.smul hc).linearForwardTimes (φ.smul hc) y := by
    rwa [linearForwardTimes_smul]
  rw [stableNormal_apply (φ.coord_mfderiv_smul hc hφ) hT', stableNormal_apply hφ hT,
    hX.smul_flow hc, MorseChart.smul_toChart, MorseChart.smul_negativeCoord]
  exact smul_comm (Real.exp (-T)) √c _

/-- **The unstable frame is divided by `√c`.** At a point `y` of `W^u(x)`, the unstable frame in
the rescaled chart sends `v` to the unstable frame in `φ` of `v / √c`. -/
theorem unstableFrame_smul_apply (hf : IsMorse 𝓘(ℝ, E) f) {y : M}
    (hy : y ∈ hX.flow.unstableSet x) (v : {i // φ.weight i < 0} → ℝ) :
    (hX.smul hc).unstableFrame (φ.smul hc) y v = hX.unstableFrame φ y ((√c)⁻¹ • v) := by
  obtain ⟨T, hT⟩ := (hX.eventually_mem_linearBackwardTimes hφ hf hy).exists
  have hT' : T ∈ (hX.smul hc).linearBackwardTimes (φ.smul hc) y := by
    rwa [linearBackwardTimes_smul]
  -- Both sides have the same image under the invertible derivative of `φ ∘ Φ_{-T}` at `y`.
  refine (isInvertible_mfderiv_toChart_comp_flow ((mem_linearBackwardTimes hX φ).1 hT).1).injective
    ?_
  have h := mfderiv_unstableFrame (φ.coord_mfderiv_smul hc hφ) hT' v
  rw [hX.smul_flow hc, MorseChart.smul_toChart, MorseChart.smul_negativeExtend,
    LinearMap.smul_apply] at h
  rw [h, mfderiv_unstableFrame hφ hT, map_smul, smul_comm]

omit hφ

/-- **The comparison maps.** At a point `y` of a trajectory from `p` to `q`, the comparison map of
`(c • f, X)` in the rescaled charts is that of `(f, X)` in `φp` and `φq` with its first component
multiplied by `√c`: the differential of `c • f` is `c` times that of `f`, the unstable frame is
divided by `√c` and the normal coordinates are multiplied by `√c`. -/
theorem trajectoryComparison_smul_apply (hf : IsMorse 𝓘(ℝ, E) f) {p q : M}
    {φp : MorseChart E f p} {φq : MorseChart E f q}
    (hφp : ∀ y ∈ φp.toChart.source,
      φp.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φp.toChart y (X y)) =
        fun i ↦ -(φp.weight i * φp.coord (φp.toChart y) i))
    (hφq : ∀ y ∈ φq.toChart.source,
      φq.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φq.toChart y (X y)) =
        fun i ↦ -(φq.weight i * φq.coord (φq.toChart y) i))
    {y : M} (hy : y ∈ hX.flow.unstableSet p ∩ hX.flow.stableSet q)
    (v : {i // φp.weight i < 0} → ℝ) :
    (hX.smul hc).trajectoryComparison (φp.smul hc) (φq.smul hc) y v =
      (√c * (hX.trajectoryComparison φp φq y v).1, (hX.trajectoryComparison φp φq y v).2) := by
  have hc' : √c ≠ 0 := Real.sqrt_ne_zero'.2 hc
  have hc2 : (√c)⁻¹ * c = √c := by
    calc (√c)⁻¹ * c = (√c)⁻¹ * (√c * √c) := by rw [Real.mul_self_sqrt hc.le]
      _ = √c := by field_simp
  rw [trajectoryComparison_apply, trajectoryComparison_apply,
    unstableFrame_smul_apply hc hX hφp hf hy.1, stableNormal_smul_apply hc hX hφq hy.2,
    mvfderiv_const_smul_field]
  refine Prod.ext ?_ ?_
  · simp [← mul_assoc, hc2]
  · simp only [map_smul, smul_smul, mul_inv_cancel₀ hc', one_smul]

/-! ### Signs and signed counts -/

variable {p q : M} {φp : MorseChart E f p} {φq : MorseChart E f q}
  (hφp : ∀ y ∈ φp.toChart.source,
    φp.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φp.toChart y (X y)) =
      fun i ↦ -(φp.weight i * φp.coord (φp.toChart y) i))
  (hφq : ∀ y ∈ φq.toChart.source,
    φq.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φq.toChart y (X y)) =
      fun i ↦ -(φq.weight i * φq.coord (φq.toChart y) i))
  (op : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f p)))
  (oq : Orientation ℝ ({i // φq.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f q)))
  (hpq : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f q + 1)
  (hpq' : manifoldMorseIndex 𝓘(ℝ, E) (c • f) p = manifoldMorseIndex 𝓘(ℝ, E) (c • f) q + 1)

include hφp hφq

/-- **The signs of the trajectories do not change.** The sign of the trajectory of `X` through `y`
for `c • f`, in the rescaled charts and for the orientations `op` and `oq` carried over to them, is
its sign for `f` in `φp` and `φq`. -/
theorem trajectorySign_smul (hf : IsMorse 𝓘(ℝ, E) f) {y : M}
    (hy : y ∈ hX.flow.unstableSet p ∩ hX.flow.stableSet q) :
    (hX.smul hc).trajectorySign (φp.smul hc) (φq.smul hc)
        (Orientation.reindex ℝ _ (finCongr (manifoldMorseIndex_smul_of_pos hc f p).symm) op)
        (Orientation.reindex ℝ _ (finCongr (manifoldMorseIndex_smul_of_pos hc f q).symm) oq)
        hpq' y =
      hX.trajectorySign φp φq op oq hpq y := by
  rw [trajectorySign_def, trajectorySign_def,
    MorseChart.trajectoryTargetOrientation_smul hc φq oq hpq hpq',
    Orientation.linearMapSign_reindex]
  -- The comparison map for `c • f` is that for `f` followed by multiplication of the first
  -- coordinate by `√c`, which preserves the target orientation.
  have h := Orientation.linearMapSign_map_map (o := op)
    (o' := φq.trajectoryTargetOrientation oq hpq)
    (L := (hX.trajectoryComparison φp φq y).toLinearMap)
    (L' := ((hX.smul hc).trajectoryComparison (φp.smul hc) (φq.smul hc) y).toLinearMap)
    (LinearEquiv.refl ℝ _) ((LinearEquiv.smulOfNeZero ℝ ℝ √c (Real.sqrt_ne_zero'.2 hc)).prodCongr
      (LinearEquiv.refl ℝ _)) fun v ↦ by
    simp [trajectoryComparison_smul_apply hc hX hf hφp hφq hy]
  rwa [Orientation.map_refl, Equiv.refl_apply,
    MorseChart.map_prodCongr_smulOfNeZero_trajectoryTargetOrientation] at h

/-- **The signed counts do not change.** The signed count of the trajectories of `X` from `p` to `q`
for `c • f`, in the rescaled charts and for the orientations `op` and `oq` carried over to them, is
their signed count for `f`. -/
theorem signedTrajectoryCount_smul (hf : IsMorse 𝓘(ℝ, E) f) :
    (hX.smul hc).signedTrajectoryCount (φp.smul hc) (φq.smul hc)
        (Orientation.reindex ℝ _ (finCongr (manifoldMorseIndex_smul_of_pos hc f p).symm) op)
        (Orientation.reindex ℝ _ (finCongr (manifoldMorseIndex_smul_of_pos hc f q).symm) oq)
        hpq' =
      hX.signedTrajectoryCount φp φq op oq hpq := by
  rw [signedTrajectoryCount_def, signedTrajectoryCount_def, morseTrajectorySlice_smul hc hX]
  refine finsum_mem_congr rfl fun y hy ↦ ?_
  rw [mem_morseTrajectorySlice] at hy
  exact trajectorySign_smul hc hX hφp hφq op oq hpq hpq' hf ⟨hy.1, hy.2.1⟩

omit hφp hφq op oq hpq hpq'

/-! ### The integral Morse boundary -/

variable (𝔬 : MorseOrientation f X) (hf : IsMorse 𝓘(ℝ, E) f)
include hf

/-- **The boundary coefficients do not change.** The coefficient of `q` in the integral Morse
boundary of `p` for `(c • f, X)`, with the rescaled orientation data, is their coefficient for
`(f, X)` and `𝔬`. -/
theorem signedMorseBoundaryCoeff_smul (p q : criticalPoints 𝓘(ℝ, E) (c • f)) :
    (hX.smul hc).signedMorseBoundaryCoeff (𝔬.smul hc) p q =
      hX.signedMorseBoundaryCoeff 𝔬 (Set.equivOfEq (criticalPoints_const_smul hc.ne') p)
        (Set.equivOfEq (criticalPoints_const_smul hc.ne') q) := by
  have hp := manifoldMorseIndex_smul_of_pos (I := 𝓘(ℝ, E)) hc f p
  have hq := manifoldMorseIndex_smul_of_pos (I := 𝓘(ℝ, E)) hc f q
  by_cases hpq : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f q + 1
  · have hpq' : manifoldMorseIndex 𝓘(ℝ, E) (c • f) p =
        manifoldMorseIndex 𝓘(ℝ, E) (c • f) q + 1 := by
      rw [hp, hq, hpq]
    rw [signedMorseBoundaryCoeff_of_morseIndex_eq_add_one hpq',
      signedMorseBoundaryCoeff_of_morseIndex_eq_add_one (p := Set.equivOfEq _ p) hpq]
    exact signedTrajectoryCount_smul hc hX (𝔬.coord_mfderiv_chart _) (𝔬.coord_mfderiv_chart _) _ _
      hpq hpq' hf
  · rw [signedMorseBoundaryCoeff_eq_zero_of_morseIndex_ne_add_one (p := Set.equivOfEq _ p) hpq,
      signedMorseBoundaryCoeff_eq_zero_of_morseIndex_ne_add_one]
    rwa [hp, hq]

/-- **The integral Morse boundary does not change.** The identification of the critical points of
`c • f` with those of `f` intertwines the integral Morse boundary of `(c • f, X)`, for the rescaled
orientation data, with that of `(f, X)` for `𝔬`, over every ring of coefficients. -/
theorem domLCongr_comp_signedMorseBoundary_smul (R : Type*) [Ring R] :
    (Finsupp.domLCongr (Set.equivOfEq (criticalPoints_const_smul hc.ne'))).toLinearMap ∘ₗ
        (hX.smul hc).signedMorseBoundary (𝔬.smul hc) (hf.const_smul hc.ne') R =
      hX.signedMorseBoundary 𝔬 hf R ∘ₗ
        (Finsupp.domLCongr (Set.equivOfEq (criticalPoints_const_smul hc.ne'))).toLinearMap := by
  refine Finsupp.lhom_ext fun p a ↦ Finsupp.ext fun q ↦ ?_
  obtain ⟨q, rfl⟩ := (Set.equivOfEq (criticalPoints_const_smul hc.ne')).surjective q
  simp [Finsupp.domLCongr_apply, signedMorseBoundaryCoeff_smul hc hX 𝔬 hf]

/-! ### The integral Morse chain complex -/

omit hf

namespace IsMorseSmale

variable {hX} (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f) (R : Type*) [Ring R]

/-- **The integral Morse complex of a positive multiple.** For `c > 0`, the integral Morse chain
complex of `(c • f, X)`, with the orientation data `𝔬` carried over to `c • f`, is isomorphic to
that of `(f, X)` for `𝔬`. In each degree the isomorphism identifies the critical points of `c • f`
with those of `f`, which are the same points with the same Morse indices
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseComplexSmulIso_hom_f_apply`); the signs
of the trajectories do not change. -/
def signedMorseComplexSmulIso :
    ((hX.isMorseSmale_smul_iff hc).2 h).signedMorseComplex (𝔬.smul hc) (hf.const_smul hc.ne') R ≅
      h.signedMorseComplex 𝔬 hf R :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ (Finsupp.domLCongr (criticalPointsIndexSmulEquiv 𝓘(ℝ, E) hc n)).toModuleIso) <| by
    rintro _ n rfl
    rw [signedMorseComplex_d, signedMorseComplex_d]
    refine ModuleCat.hom_ext (Finsupp.lhom_ext fun p a ↦ Finsupp.ext fun q ↦ ?_)
    obtain ⟨q, rfl⟩ := (criticalPointsIndexSmulEquiv 𝓘(ℝ, E) hc n).surjective q
    -- The terms of `signedMorseComplex` are the graded chain modules only by definition, so the
    -- goal is stated on the underlying chains.
    change hX.signedMorseBoundaryAt 𝔬 hf R n
        (Finsupp.domLCongr (R := R) (criticalPointsIndexSmulEquiv 𝓘(ℝ, E) hc (n + 1))
          (Finsupp.single p a)) (criticalPointsIndexSmulEquiv 𝓘(ℝ, E) hc n q) =
      Finsupp.domLCongr (R := R) (criticalPointsIndexSmulEquiv 𝓘(ℝ, E) hc n)
        ((hX.smul hc).signedMorseBoundaryAt (𝔬.smul hc) (hf.const_smul hc.ne') R n
          (Finsupp.single p a)) (criticalPointsIndexSmulEquiv 𝓘(ℝ, E) hc n q)
    simp only [Finsupp.domLCongr_apply, Finsupp.domCongr_apply, Finsupp.equivMapDomain_single,
      Finsupp.equivMapDomain_apply, Equiv.symm_apply_apply, signedMorseBoundaryAt_single_apply,
      signedMorseBoundaryCoeff_smul hc hX 𝔬 hf]
    -- The critical points of `f` read off the two identifications are the same points.
    rfl

/-- The isomorphism identifies each critical point of `c • f` with the same point as a critical
point of `f`. -/
@[simp]
theorem signedMorseComplexSmulIso_hom_f_apply (n : ℕ)
    (x : {p : criticalPoints 𝓘(ℝ, E) (c • f) // manifoldMorseIndex 𝓘(ℝ, E) (c • f) p = n} →₀ R) :
    (h.signedMorseComplexSmulIso hc 𝔬 hf R).hom.f n x =
      Finsupp.domLCongr (R := R) (criticalPointsIndexSmulEquiv 𝓘(ℝ, E) hc n) x :=
  (rfl)

/-- The inverse isomorphism identifies each critical point of `f` with the same point as a critical
point of `c • f`. -/
@[simp]
theorem signedMorseComplexSmulIso_inv_f_apply (n : ℕ)
    (x : {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n} →₀ R) :
    (h.signedMorseComplexSmulIso hc 𝔬 hf R).inv.f n x =
      Finsupp.domLCongr (R := R) (criticalPointsIndexSmulEquiv 𝓘(ℝ, E) hc n).symm x :=
  (rfl)

end IsMorseSmale

end IsAdaptedPseudoGradient

end TauCeti
