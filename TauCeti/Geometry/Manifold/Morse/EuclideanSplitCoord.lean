/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Lp.ProdLp.Congr
public import TauCeti.Geometry.Manifold.Morse.PseudoGradient.Passage
import TauCeti.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.Normed.Lp.PiLp.Basic
import TauCeti.Geometry.Manifold.Morse.Stable.Gluing

/-!
# Euclidean split coordinates of a Morse chart

The split coordinates `TauCeti.MorseChart.splitCoord` of a Morse chart `φ` are a pair `(u, v)` of
vectors with the sup norm, so that the boxes `‖u‖ ≤ ε`, `‖v‖ ≤ ε` are coordinate cubes. This file
reads the same pair with the Euclidean norm on each factor
(`TauCeti.MorseChart.euclideanSplitCoord`). The faces `‖u‖ = ε` and `‖v‖ = ε` of the Euclidean box
are then round, hence smooth, which is needed to glue trajectories through several boxes. In these
coordinates `f = f x + (‖u‖² - ‖v‖²) / 2`.

The model flow `TauCeti.splitQuadraticFlow` has the same formula for both norms, and a Euclidean
box of radius `ε` lies in the cube of radius `ε`. So the flow of an adapted pseudo-gradient that is
linear in `φ` is the model flow in Euclidean split coordinates too.

## Main definitions

* `TauCeti.MorseChart.euclideanSplitCoord`: the split coordinates of a point, with the Euclidean
  norm on each factor.
* `TauCeti.MorseChart.ofEuclideanSplitCoord`: the point of the chart with given Euclidean split
  coordinates.

## Main results

* `TauCeti.MorseChart.apply_ofEuclideanSplitCoord`: the Morse normal form in these coordinates.
* `TauCeti.MorseChart.eq_of_splitQuadraticFlow_euclideanSplitCoord_eq`: a model orbit meets a level
  of `f` once.
* `TauCeti.IsAdaptedPseudoGradient.flow_ofEuclideanSplitCoord`: the flow of a pseudo-gradient that
  is linear in the chart is the model flow, as long as the model orbit stays in the box, and
  `TauCeti.IsAdaptedPseudoGradient.eventually_flow_eq_ofEuclideanSplitCoord`: near a point of the
  box, it is the model flow for short times.

## References

* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014,
  Chapters 2 and 3.
-/

public section

open Filter Set Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] {f : M → ℝ} {x : M}

namespace MorseChart

/-- The split coordinates `(u, v)` of a point in a Morse chart, with the Euclidean norm on each of
the two factors. -/
noncomputable def euclideanSplitCoord (φ : MorseChart E f x) (w : M) :
    WithLp 2 (EuclideanSpace ℝ {i // φ.weight i = 1} ×
      EuclideanSpace ℝ {i // ¬φ.weight i = 1}) :=
  WithLp.toLp 2 (WithLp.toLp 2 (φ.splitCoord (φ.coord (φ.toChart w))).fst,
    WithLp.toLp 2 (φ.splitCoord (φ.coord (φ.toChart w))).snd)

/-- The point of a Morse chart with given Euclidean split coordinates. -/
noncomputable def ofEuclideanSplitCoord (φ : MorseChart E f x)
    (a : WithLp 2 (EuclideanSpace ℝ {i // φ.weight i = 1} ×
      EuclideanSpace ℝ {i // ¬φ.weight i = 1})) : M :=
  φ.toChart.symm (φ.coord.symm (φ.splitCoord.symm
    ((EuclideanSpace.equiv _ ℝ).withLpProdCongr 2 (EuclideanSpace.equiv _ ℝ) a)))

variable (φ : MorseChart E f x)
  {a : WithLp 2 (EuclideanSpace ℝ {i // φ.weight i = 1} × EuclideanSpace ℝ {i // ¬φ.weight i = 1})}
  {w : M}

theorem euclideanSplitCoord_def (w : M) :
    φ.euclideanSplitCoord w =
      WithLp.toLp 2 (WithLp.toLp 2 (φ.splitCoord (φ.coord (φ.toChart w))).fst,
        WithLp.toLp 2 (φ.splitCoord (φ.coord (φ.toChart w))).snd) :=
  (rfl)

theorem ofEuclideanSplitCoord_def (a) :
    φ.ofEuclideanSplitCoord a = φ.toChart.symm (φ.coord.symm (φ.splitCoord.symm
      ((EuclideanSpace.equiv _ ℝ).withLpProdCongr 2 (EuclideanSpace.equiv _ ℝ) a))) :=
  (rfl)

/-- The contracting Euclidean split coordinate has the entries of the contracting split
coordinate. -/
@[simp]
theorem fst_euclideanSplitCoord (w : M) :
    (φ.euclideanSplitCoord w).fst =
      WithLp.toLp 2 (φ.splitCoord (φ.coord (φ.toChart w))).fst :=
  (rfl)

/-- The expanding Euclidean split coordinate has the entries of the expanding split coordinate. -/
@[simp]
theorem snd_euclideanSplitCoord (w : M) :
    (φ.euclideanSplitCoord w).snd =
      WithLp.toLp 2 (φ.splitCoord (φ.coord (φ.toChart w))).snd :=
  (rfl)

/-- Forgetting the Euclidean norms gives back the split coordinates. -/
theorem withLpProdCongr_euclideanSplitCoord (w : M) :
    (EuclideanSpace.equiv _ ℝ).withLpProdCongr 2 (EuclideanSpace.equiv _ ℝ)
      (φ.euclideanSplitCoord w) = φ.splitCoord (φ.coord (φ.toChart w)) :=
  WithLp.ofLp_injective 2 (Prod.ext (by simp [EuclideanSpace.equiv_apply])
    (by simp [EuclideanSpace.equiv_apply]))

/-- A point of the chart is the point with its Euclidean split coordinates. -/
@[simp]
theorem ofEuclideanSplitCoord_euclideanSplitCoord (hw : w ∈ φ.toChart.source) :
    φ.ofEuclideanSplitCoord (φ.euclideanSplitCoord w) = w := by
  rw [ofEuclideanSplitCoord_def, withLpProdCongr_euclideanSplitCoord,
    φ.toChart_symm_coord_symm_splitCoord_symm_splitCoord_coord_toChart hw]

/-- The sup norms of the two factors are at most the Euclidean norms. -/
theorem norm_withLpProdCongr_le (a : WithLp 2 (EuclideanSpace ℝ {i // φ.weight i = 1} ×
      EuclideanSpace ℝ {i // ¬φ.weight i = 1})) :
    ‖((EuclideanSpace.equiv _ ℝ).withLpProdCongr 2 (EuclideanSpace.equiv _ ℝ) a).fst‖ ≤ ‖a.fst‖ ∧
      ‖((EuclideanSpace.equiv _ ℝ).withLpProdCongr 2 (EuclideanSpace.equiv _ ℝ) a).snd‖ ≤
        ‖a.snd‖ := by
  rw [ContinuousLinearEquiv.fst_withLpProdCongr, ContinuousLinearEquiv.snd_withLpProdCongr,
    EuclideanSpace.equiv_apply, EuclideanSpace.equiv_apply]
  exact ⟨PiLp.norm_ofLp_le a.fst, PiLp.norm_ofLp_le a.snd⟩

/-- A Euclidean box of radius `ε` lies in the chart when the cube of radius `ε` does. -/
theorem coord_symm_splitCoord_symm_withLpProdCongr_mem_target {ε : ℝ}
    (hε : ∀ z, ‖z‖ ≤ ε → φ.coord.symm z ∈ φ.toChart.target) (h₁ : ‖a.fst‖ ≤ ε)
    (h₂ : ‖a.snd‖ ≤ ε) :
    φ.coord.symm (φ.splitCoord.symm ((EuclideanSpace.equiv _ ℝ).withLpProdCongr 2
      (EuclideanSpace.equiv _ ℝ) a)) ∈ φ.toChart.target :=
  coord_symm_splitCoord_symm_mem_target_of_norm_le hε
    ((φ.norm_withLpProdCongr_le a).1.trans h₁) ((φ.norm_withLpProdCongr_le a).2.trans h₂)

/-- The point with Euclidean split coordinates in a box inside the chart lies in the chart. -/
theorem ofEuclideanSplitCoord_mem_source {ε : ℝ}
    (hε : ∀ z, ‖z‖ ≤ ε → φ.coord.symm z ∈ φ.toChart.target) (h₁ : ‖a.fst‖ ≤ ε)
    (h₂ : ‖a.snd‖ ≤ ε) : φ.ofEuclideanSplitCoord a ∈ φ.toChart.source :=
  φ.toChart.map_target (φ.coord_symm_splitCoord_symm_withLpProdCongr_mem_target hε h₁ h₂)

/-- The point with Euclidean split coordinates `a`, in a box inside the chart, has these Euclidean
split coordinates. -/
theorem euclideanSplitCoord_ofEuclideanSplitCoord {ε : ℝ}
    (hε : ∀ z, ‖z‖ ≤ ε → φ.coord.symm z ∈ φ.toChart.target) (h₁ : ‖a.fst‖ ≤ ε)
    (h₂ : ‖a.snd‖ ≤ ε) : φ.euclideanSplitCoord (φ.ofEuclideanSplitCoord a) = a := by
  refine ((EuclideanSpace.equiv _ ℝ).withLpProdCongr 2 (EuclideanSpace.equiv _ ℝ)).injective ?_
  rw [withLpProdCongr_euclideanSplitCoord, ofEuclideanSplitCoord_def,
    φ.splitCoord_coord_toChart_toChart_symm_coord_symm_splitCoord_symm
      (φ.coord_symm_splitCoord_symm_withLpProdCongr_mem_target hε h₁ h₂)]

/-- **The Morse normal form in Euclidean split coordinates.** At the point with Euclidean split
coordinates `(u, v)`, `f = f x + (‖u‖² - ‖v‖²) / 2`. -/
theorem apply_ofEuclideanSplitCoord {ε : ℝ}
    (hε : ∀ z, ‖z‖ ≤ ε → φ.coord.symm z ∈ φ.toChart.target) (h₁ : ‖a.fst‖ ≤ ε)
    (h₂ : ‖a.snd‖ ≤ ε) :
    f (φ.ofEuclideanSplitCoord a) = f x + 2⁻¹ * (‖a.fst‖ ^ 2 - ‖a.snd‖ ^ 2) := by
  rw [ofEuclideanSplitCoord_def, φ.apply_toChart_symm_coord_symm_splitCoord_symm
    (φ.coord_symm_splitCoord_symm_withLpProdCongr_mem_target hε h₁ h₂)]
  simp [EuclideanSpace.norm_sq_eq, EuclideanSpace.equiv_apply]

/-- The split flow commutes with the change of norms on the two factors. -/
theorem withLpProdCongr_splitQuadraticFlow (t : ℝ)
    (a : WithLp 2 (EuclideanSpace ℝ {i // φ.weight i = 1} ×
      EuclideanSpace ℝ {i // ¬φ.weight i = 1})) :
    (EuclideanSpace.equiv _ ℝ).withLpProdCongr 2 (EuclideanSpace.equiv _ ℝ)
        (splitQuadraticFlow t a) =
      splitQuadraticFlow t ((EuclideanSpace.equiv _ ℝ).withLpProdCongr 2
        (EuclideanSpace.equiv _ ℝ) a) := by
  simp [EuclideanSpace.equiv_apply]

/-- **A model orbit meets a level of `f` once**, in Euclidean split coordinates: two points of the
chart on a common level of `f` whose Euclidean split coordinates lie on one orbit of the split flow
are equal. -/
theorem eq_of_splitQuadraticFlow_euclideanSplitCoord_eq {w w' : M} (hw : w ∈ φ.toChart.source)
    (hw' : w' ∈ φ.toChart.source) (hf : f w = f w') {t t' : ℝ}
    (h : splitQuadraticFlow t (φ.euclideanSplitCoord w) =
      splitQuadraticFlow t' (φ.euclideanSplitCoord w')) : w = w' := by
  refine φ.eq_of_splitQuadraticFlow_eq hw hw' hf (t := t) (t' := t') ?_
  rw [← withLpProdCongr_euclideanSplitCoord, ← withLpProdCongr_euclideanSplitCoord,
    ← withLpProdCongr_splitQuadraticFlow, ← withLpProdCongr_splitQuadraticFlow, h]

/-- If the passage map of the cube of radius `ε` joins the entrance point of the model orbit of `m`
to the exit point of the model orbit of `m'`, then the Euclidean split coordinates of `m` and `m'`
lie on one model orbit. -/
theorem exists_splitQuadraticFlow_euclideanSplitCoord_eq {ε : ℝ} {m m' : M}
    (h : splitPassage ε (splitQuadraticFlow
        (splitEntryTime ε (φ.splitCoord (φ.coord (φ.toChart m))))
        (φ.splitCoord (φ.coord (φ.toChart m)))) =
      splitQuadraticFlow (splitExitTime ε (φ.splitCoord (φ.coord (φ.toChart m'))))
        (φ.splitCoord (φ.coord (φ.toChart m')))) :
    ∃ s, φ.euclideanSplitCoord m' = splitQuadraticFlow s (φ.euclideanSplitCoord m) := by
  rw [splitPassage_apply, ← Flow.map_add] at h
  have h' := congrArg (splitQuadraticFlow
    (-splitExitTime ε (φ.splitCoord (φ.coord (φ.toChart m'))))) h
  rw [Flow.map_neg_apply_map, ← Flow.map_add] at h'
  refine ⟨-splitExitTime ε (φ.splitCoord (φ.coord (φ.toChart m'))) + (splitExitTime ε
    (splitQuadraticFlow (splitEntryTime ε (φ.splitCoord (φ.coord (φ.toChart m))))
      (φ.splitCoord (φ.coord (φ.toChart m)))) +
        splitEntryTime ε (φ.splitCoord (φ.coord (φ.toChart m)))), ?_⟩
  apply ((EuclideanSpace.equiv _ ℝ).withLpProdCongr 2 (EuclideanSpace.equiv _ ℝ)).injective
  rw [φ.withLpProdCongr_splitQuadraticFlow, φ.withLpProdCongr_euclideanSplitCoord,
    φ.withLpProdCongr_euclideanSplitCoord]
  exact h'.symm

variable [FiniteDimensional ℝ E]

/-- The Euclidean split coordinates are continuous at the points of the chart. -/
theorem continuousAt_euclideanSplitCoord (hw : w ∈ φ.toChart.source) :
    ContinuousAt φ.euclideanSplitCoord w := by
  have h := ((EuclideanSpace.equiv {i // φ.weight i = 1} ℝ).withLpProdCongr 2
    (EuclideanSpace.equiv {i // ¬φ.weight i = 1} ℝ)).symm.continuous.continuousAt.comp
      (φ.continuousAt_splitCoord_coord_toChart hw)
  refine h.congr (.of_forall fun w' ↦ ?_)
  rw [Function.comp_apply, ← withLpProdCongr_euclideanSplitCoord,
    ContinuousLinearEquiv.symm_apply_apply]

/-- The point with given Euclidean split coordinates depends continuously on them, in a box inside
the chart. -/
theorem continuousAt_ofEuclideanSplitCoord {ε : ℝ}
    (hε : ∀ z, ‖z‖ ≤ ε → φ.coord.symm z ∈ φ.toChart.target) (h₁ : ‖a.fst‖ ≤ ε)
    (h₂ : ‖a.snd‖ ≤ ε) : ContinuousAt φ.ofEuclideanSplitCoord a :=
  (φ.continuousAt_toChart_symm_coord_symm_splitCoord_symm
    (φ.coord_symm_splitCoord_symm_withLpProdCongr_mem_target hε h₁ h₂)).comp
      ((EuclideanSpace.equiv {i // φ.weight i = 1} ℝ).withLpProdCongr 2
        (EuclideanSpace.equiv {i // ¬φ.weight i = 1} ℝ)).continuous.continuousAt

/-- The exit point of the model orbit through a point of the chart off the stable plane depends
continuously on the point, in Euclidean split coordinates. -/
theorem continuousAt_splitQuadraticFlow_splitExitTime_euclideanSplitCoord {ε : ℝ} (hε : 0 < ε)
    (hw : w ∈ φ.toChart.source) (hv : (φ.euclideanSplitCoord w).snd ≠ 0) :
    ContinuousAt (fun w ↦ splitQuadraticFlow (splitExitTime ε (φ.euclideanSplitCoord w))
      (φ.euclideanSplitCoord w)) w := by
  have hΦ := φ.continuousAt_euclideanSplitCoord hw
  have ht : ContinuousAt (fun w ↦ splitExitTime ε (φ.euclideanSplitCoord w)) w := by
    simp only [splitExitTime_def]
    exact (continuousAt_const.div ((WithLp.continuous_snd 2 _ _).norm.continuousAt.comp hΦ)
      (norm_pos_iff.2 hv).ne').log (div_pos hε (norm_pos_iff.2 hv)).ne'
  exact ContinuousAt.comp (g := Function.uncurry splitQuadraticFlow)
    splitQuadraticFlow.cont'.continuousAt (ht.prodMk hΦ)

/-- The entrance point of the model orbit through a point of the chart off the unstable plane
depends continuously on the point, in Euclidean split coordinates. -/
theorem continuousAt_splitQuadraticFlow_splitEntryTime_euclideanSplitCoord {ε : ℝ} (hε : 0 < ε)
    (hw : w ∈ φ.toChart.source) (hu : (φ.euclideanSplitCoord w).fst ≠ 0) :
    ContinuousAt (fun w ↦ splitQuadraticFlow (splitEntryTime ε (φ.euclideanSplitCoord w))
      (φ.euclideanSplitCoord w)) w := by
  have hΦ := φ.continuousAt_euclideanSplitCoord hw
  have ht : ContinuousAt (fun w ↦ splitEntryTime ε (φ.euclideanSplitCoord w)) w := by
    simp only [splitEntryTime_def]
    exact (((WithLp.continuous_fst 2 _ _).norm.continuousAt.comp hΦ).div_const ε).log
      (div_pos (norm_pos_iff.2 hu) hε).ne'
  exact ContinuousAt.comp (g := Function.uncurry splitQuadraticFlow)
    splitQuadraticFlow.cont'.continuousAt (ht.prodMk hΦ)

end MorseChart

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M]
  {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}

/-- **The flow in Euclidean split coordinates.** Let `X` be linear in the Morse chart `φ`, whose
cube of radius `ε` lies in the chart. As long as the model orbit of `a` stays in the Euclidean box
of radius `ε`, it is the orbit of `X`. -/
theorem IsAdaptedPseudoGradient.flow_ofEuclideanSplitCoord (hX : IsAdaptedPseudoGradient f X)
    (φ : MorseChart E f x)
    (hφ : ∀ y ∈ φ.toChart.source, φ.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart y (X y)) =
      fun i ↦ -(φ.weight i * φ.coord (φ.toChart y) i))
    {ε : ℝ} (hε : ∀ z, ‖z‖ ≤ ε → φ.coord.symm z ∈ φ.toChart.target)
    {a : WithLp 2 (EuclideanSpace ℝ {i // φ.weight i = 1} ×
      EuclideanSpace ℝ {i // ¬φ.weight i = 1})} {t : ℝ}
    (ha : ∀ s ∈ uIcc 0 t,
      ‖(splitQuadraticFlow s a).fst‖ ≤ ε ∧ ‖(splitQuadraticFlow s a).snd‖ ≤ ε) :
    hX.flow t (φ.ofEuclideanSplitCoord a) = φ.ofEuclideanSplitCoord (splitQuadraticFlow t a) := by
  rw [φ.ofEuclideanSplitCoord_def, φ.ofEuclideanSplitCoord_def,
    φ.withLpProdCongr_splitQuadraticFlow]
  refine hX.flow_toChart_symm_splitCoord_symm φ hφ hε fun s hs ↦ ?_
  have hle := φ.norm_withLpProdCongr_le (splitQuadraticFlow s a)
  rw [φ.withLpProdCongr_splitQuadraticFlow] at hle
  exact ⟨hle.1.trans (ha s hs).1, hle.2.trans (ha s hs).2⟩

/-- **A short piece of orbit in a Euclidean box is a model orbit.** Let `σ` be a time depending on
the Euclidean split coordinates, continuous and zero at those of a point `y` of the box of radius
`ε`. Near `y`, the flow of `X` for the time `σ` is the model flow. -/
theorem IsAdaptedPseudoGradient.eventually_flow_eq_ofEuclideanSplitCoord
    (hX : IsAdaptedPseudoGradient f X) (φ : MorseChart E f x)
    (hφ : ∀ y ∈ φ.toChart.source, φ.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart y (X y)) =
      fun i ↦ -(φ.weight i * φ.coord (φ.toChart y) i))
    {ε : ℝ} (hε : 0 < ε) (hε₂ : ∀ z, ‖z‖ ≤ 2 * ε → φ.coord.symm z ∈ φ.toChart.target)
    {y : M} (hyφ : y ∈ φ.toChart.source) (hy₁ : ‖(φ.euclideanSplitCoord y).fst‖ ≤ ε)
    (hy₂ : ‖(φ.euclideanSplitCoord y).snd‖ ≤ ε)
    {σ : WithLp 2 (EuclideanSpace ℝ {i // φ.weight i = 1} ×
      EuclideanSpace ℝ {i // ¬φ.weight i = 1}) → ℝ}
    (hσ : ContinuousAt σ (φ.euclideanSplitCoord y)) (hσ₀ : σ (φ.euclideanSplitCoord y) = 0) :
    ∀ᶠ m in 𝓝 y, hX.flow (σ (φ.euclideanSplitCoord m)) m =
      φ.ofEuclideanSplitCoord (splitQuadraticFlow (σ (φ.euclideanSplitCoord m))
        (φ.euclideanSplitCoord m)) := by
  -- For times near `0` and points near `y`, the model orbit stays in the box of radius `2 ε`.
  obtain ⟨η, hη, hstay⟩ := exists_forall_abs_lt_norm_splitQuadraticFlow_le
    (z := φ.euclideanSplitCoord y) (c := 2 * ε) (by linarith) (by linarith)
  have hE := φ.continuousAt_euclideanSplitCoord hyφ
  have hση : ∀ᶠ m in 𝓝 y, |σ (φ.euclideanSplitCoord m)| < η := by
    have h : ContinuousAt (fun m ↦ |σ (φ.euclideanSplitCoord m)|) y :=
      continuous_abs.continuousAt.comp (hσ.comp hE)
    exact h.eventually (gt_mem_nhds (by beta_reduce; rwa [hσ₀, abs_zero]))
  have hsrc : ∀ᶠ m in 𝓝 y, m ∈ φ.toChart.source := φ.toChart.open_source.mem_nhds hyφ
  refine (hsrc.and ((hE.eventually hstay).and hση)).mono fun m ⟨hmφ, hm, hmη⟩ ↦ ?_
  have h := hX.flow_ofEuclideanSplitCoord φ hφ hε₂ (a := φ.euclideanSplitCoord m)
    (t := σ (φ.euclideanSplitCoord m)) fun s hs ↦
      hm s (lt_of_le_of_lt (by simpa using abs_sub_left_of_mem_uIcc hs) hmη)
  rwa [φ.ofEuclideanSplitCoord_euclideanSplitCoord hmφ] at h

end TauCeti
