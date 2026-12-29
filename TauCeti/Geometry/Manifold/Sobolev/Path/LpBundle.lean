/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import TauCeti.Geometry.Manifold.Sobolev.Path.Manifold
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.MFDeriv.Tangent
import TauCeti.Analysis.Calculus.ParametricFDeriv
import TauCeti.Geometry.Manifold.MFDeriv.ModelChart
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Basic

/-!
# The Banach bundle of `Lᵖ` vector fields along Sobolev paths

Let `N` be a manifold modelled on a finite-dimensional space `E`, let `x, y ∈ N`, and let
`1 ≤ p < ∞`. Over the Banach manifold `P^{1,p}(x, y)` of Sobolev paths from `x` to `y`
(`TauCeti.SobolevPathSpace`) there is a smooth Banach bundle whose fibre at a path `β` is the space
of `Lᵖ` vector fields along `β`. Its model fibre is `Lᵖ(ℝ, E)`. The equation `β' = X(β)` for the
trajectories of a vector field `X` from `x` to `y` is the vanishing of a section of this bundle.

A tube `Θ` from `x` to `y` (`TauCeti.IsPathTube`) whose image contains the graph of `β` identifies
the tangent space of `N` at `β s` with `E`, by the derivative of the fibre component of
`Θ⁻¹ (s, ·)` (`TauCeti.pathTubeTangentCoord`). A vector field along `β` thus has a coordinate
function `ℝ → E` in each such tube, and two of them differ by the derivative, in the fibre, of the
change of coordinates between the tubes. The bundle `TauCeti.SobolevPathSpace.lpBundleCore` is
glued from the trivial bundles over the domains of the charts of the tubes by these derivatives,
which act on `Lᵖ(ℝ, E)` by multiplication and depend smoothly on the path for the operator norm.

An element `v` of the fibre at `β` has an underlying vector field `TauCeti.SobolevPathSpace.lpField`
along `β`, whose coordinate function in every tube represents the coordinates of `v` in the
corresponding trivialization. This identifies the fibre with the vector fields along `β` which are
`p`-integrable in a tube, up to equality almost everywhere, and it does not matter in which tube.
No metric on `N` is used.

A tangent vector of the path space at `β` is itself a vector field along `β`, whose value at `s` is
its image under the derivative of the evaluation at `s`. This gives an injective smooth bundle map
from the tangent bundle, with fibre `W^{1,p}(ℝ, E)`, to the bundle of `Lᵖ` vector fields.

## Main definitions

* `TauCeti.pathTubeTangentCoord`: the coordinates of tangent vectors of `N` in a tube.
* `TauCeti.SobolevPathSpace.lpBundleCore`: the bundle of `Lᵖ` vector fields along Sobolev paths. Its
  fibres are `(TauCeti.SobolevPathSpace.lpBundleCore J hp x y).Fiber`.
* `TauCeti.SobolevPathSpace.lpField`: the vector field along `β` given by an element of the fibre.
* `TauCeti.SobolevPathSpace.tangentToLp`: the inclusion of the tangent space of the path space.

## Main results

* `TauCeti.SobolevPathSpace.instIsContMDiffLpBundleCore`: the bundle is smooth.
* `TauCeti.SobolevPathSpace.pathTubeTangentCoord_lpField_ae`: the coordinates of the underlying
  vector field in any tube.
* `TauCeti.SobolevPathSpace.lpField_ae_eq_iff`, `TauCeti.SobolevPathSpace.exists_lpField_ae_eq_iff`:
  the elements of a fibre are the `p`-integrable vector fields, up to equality almost everywhere.
* `TauCeti.SobolevPathSpace.lpField_tangentToLp_ae`: the vector field of a tangent vector consists
  of its images under the derivatives of the evaluations.
* `TauCeti.SobolevPathSpace.contMDiff_tangentToLp`: the inclusion of the tangent bundle is smooth.

## References

* M. Schwarz, *Morse Homology*, Progress in Mathematics 111, Birkhäuser, 1993, Section 2.1 and
  Appendix A.
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Set TopologicalSpace TauCeti.WeakDerivStep
open scoped ContDiff ENNReal Manifold Topology

namespace TauCeti

variable {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} [TopologicalSpace N] [ChartedSpace H N]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {hp : p ≠ (⊤ : ℝ≥0∞)} {x y : N}

local notation "μ₀" => (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))

/-! ### Coordinates of tangent vectors in a tube -/

/-- The coordinates in a tube `Θ`, at time `s`, of the tangent vectors at `n`: the derivative at `n`
of the fibre component of `Θ⁻¹ (s, ·)`. -/
def pathTubeTangentCoord (J : ModelWithCorners ℝ E H)
    (Θ : OpenPartialHomeomorph (ℝ × E) (ℝ × N)) (s : ℝ) (n : N) : TangentSpace J n →L[ℝ] E :=
  mvfderiv J (fun m ↦ (Θ.symm (s, m)).2) n

/-- The coordinates of tangent vectors in a tube, as a derivative. -/
theorem pathTubeTangentCoord_def (Θ : OpenPartialHomeomorph (ℝ × E) (ℝ × N)) (s : ℝ) (n : N) :
    pathTubeTangentCoord J Θ s n = mvfderiv J (fun m ↦ (Θ.symm (s, m)).2) n :=
  (rfl)

namespace IsPathTube

variable {Θ Θ' : OpenPartialHomeomorph (ℝ × E) (ℝ × N)}

/-- The inverse of a tube at a fixed time, as a partial diffeomorphism from `N` to `E`. -/
private def symmSlice (h : IsPathTube J x y Θ) (s : ℝ) : PartialDiffeomorph J 𝓘(ℝ, E) N E ∞ where
  toFun m := (Θ.symm (s, m)).2
  invFun v := (Θ (s, v)).2
  source := {m | (s, m) ∈ Θ.target}
  target := {v | (s, v) ∈ Θ.source}
  map_source' m hm := by
    rw [mem_ofPred_eq, ← h.symm_apply_mk hm]
    exact Θ.map_target hm
  map_target' v hv := by
    rw [mem_ofPred_eq, ← h.apply_mk hv]
    exact Θ.map_source hv
  left_inv' m hm := by rw [← h.symm_apply_mk hm, Θ.right_inv hm]
  right_inv' v hv := by rw [← h.apply_mk hv, Θ.left_inv hv]
  open_source := Θ.open_target.preimage (Continuous.prodMk_right s)
  open_target := Θ.open_source.preimage (Continuous.prodMk_right s)
  contMDiffOn_toFun := contMDiff_snd.comp_contMDiffOn (h.contMDiffOn_symm.comp
    (contMDiff_const.prodMk contMDiff_id).contMDiffOn fun _ hm ↦ hm)
  contMDiffOn_invFun := contMDiff_snd.comp_contMDiffOn (h.contMDiffOn.comp
    (contMDiff_const.prodMk contMDiff_id).contMDiffOn fun _ hv ↦ hv)

/-- The fibre component of the inverse of a tube is differentiable at every time. -/
theorem mdifferentiableAt_symm_mk (h : IsPathTube J x y Θ) {s : ℝ} {n : N}
    (hn : (s, n) ∈ Θ.target) : MDifferentiableAt J 𝓘(ℝ, E) (fun m ↦ (Θ.symm (s, m)).2) n :=
  (h.symmSlice s).mdifferentiableAt (by simp) hn

/-- The coordinates of tangent vectors in a tube are an isomorphism. -/
theorem isInvertible_pathTubeTangentCoord (h : IsPathTube J x y Θ) {s : ℝ} {n : N}
    (hn : (s, n) ∈ Θ.target) : (pathTubeTangentCoord J Θ s n).IsInvertible :=
  ContinuousLinearMap.isInvertible_equiv.comp
    (((h.symmSlice s).isLocalDiffeomorphAt J 𝓘(ℝ, E) ∞ hn).isInvertible_mfderiv (by simp))

/-- The derivative in the fibre of the change of coordinates between two tubes changes the
coordinates of tangent vectors. -/
theorem fderiv_pathTubeTransition_apply (h : IsPathTube J x y Θ)
    (h' : IsPathTube J x y Θ') {s : ℝ} {n : N} (hn : (s, n) ∈ Θ.target)
    (hn' : (s, n) ∈ Θ'.target) (v : TangentSpace J n) :
    fderiv ℝ (pathTubeTransition Θ Θ') (s, (Θ.symm (s, n)).2)
      (0, pathTubeTangentCoord J Θ s n v) = pathTubeTangentCoord J Θ' s n v := by
  have hmem : (s, (Θ.symm (s, n)).2) ∈ (Θ.trans Θ'.symm).source := by
    rw [← h.symm_apply_mk hn, Θ.trans_source, Θ'.symm_source]
    exact ⟨Θ.map_target hn, by rwa [mem_preimage, Θ.right_inv hn]⟩
  have hd := hasFDerivAt_timeSlice (((h.contDiffOn_pathTubeTransition h').contDiffAt
    ((Θ.trans Θ'.symm).open_source.mem_nhds hmem)).differentiableAt (by simp))
  have heq : (fun m ↦ (Θ'.symm (s, m)).2) =ᶠ[𝓝 n]
      (fun w ↦ pathTubeTransition Θ Θ' (s, w)) ∘ fun m ↦ (Θ.symm (s, m)).2 := by
    filter_upwards [(Continuous.prodMk_right s).continuousAt.preimage_mem_nhds
      (Θ.open_target.mem_nhds hn)] with m hm
    rw [Function.comp_apply, pathTubeTransition_apply, ← h.symm_apply_mk hm, Θ.right_inv hm]
  rw [pathTubeTangentCoord_def Θ', heq.mvfderiv_eq,
    mvfderiv_comp_apply n hd.differentiableAt.mdifferentiableAt (h.mdifferentiableAt_symm_mk hn),
    mvfderiv_eq_fderiv, hd.fderiv, ContinuousLinearMap.comp_apply, spatialFDeriv_apply]
  -- What is left is `fromTangentSpace` applied to `mfderiv`, which is how `mvfderiv` is defined.
  rfl

end IsPathTube

namespace SobolevPathSpace

variable [ProperSpace E]

/-! ### The bundle -/

/-- The change of coordinates between two tubes on `Lᵖ` vector fields along a path: multiplication
by the derivative in the fibre of the change of coordinates between the tubes. -/
private def lpCoordChange (i j : {Θ // IsPathTube J x y Θ}) (β : SobolevPathSpace J hp x y) :
    Lp E p μ₀ →L[ℝ] Lp E p μ₀ :=
  lineMultiplication hp (fun z ↦ spatialFDeriv (𝕜 := ℝ) (pathTubeTransition i.val j.val) z.2 z.1)
    (i.property.sobolevChart hp β)

omit [ProperSpace E] in
private theorem exists_isStationaryAtEnds_spatialFDeriv (i j : {Θ // IsPathTube J x y Θ}) :
    ∃ a b : ℝ, IsStationaryAtEnds a b (i.val.trans j.val.symm).source
      fun z ↦ spatialFDeriv (𝕜 := ℝ) (pathTubeTransition i.val j.val) z.2 z.1 := by
  obtain ⟨a, b, hs, -⟩ := i.property.exists_isStationaryAtEnds_pathTubeTransition j.property
  refine ⟨a, b, ?_⟩
  simpa only [spatialFDeriv_def] using
    (hs.fderiv (i.val.trans j.val.symm).open_source
      ((i.property.contDiffOn_pathTubeTransition j.property).differentiableOn (by simp))).comp_left
        fun A ↦ A.comp (.inr ℝ ℝ E)

omit [ProperSpace E] in
private theorem contDiffOn_spatialFDeriv (i j : {Θ // IsPathTube J x y Θ}) :
    ContDiffOn ℝ ∞ (fun z ↦ spatialFDeriv (𝕜 := ℝ) (pathTubeTransition i.val j.val) z.2 z.1)
      (i.val.trans j.val.symm).source :=
  (i.property.contDiffOn_pathTubeTransition j.property).spatialFDeriv_of_isOpen
    (i.val.trans j.val.symm).open_source (by simp)

private theorem forall_mk_mem {i j : {Θ // IsPathTube J x y Θ}} {β : SobolevPathSpace J hp x y}
    (hi : β ∈ (i.property.sobolevChart hp).source) (hj : β ∈ (j.property.sobolevChart hp).source) :
    i.property.sobolevChart hp β ∈
      {ξ : SobolevPath p E | ∀ s, (s, toZeroAtInfty hp ξ s) ∈ (i.val.trans j.val.symm).source} := by
  rw [← i.property.sobolevChart_symm_trans_source j.property, PartialEquiv.trans_source]
  exact ⟨(i.property.sobolevChart hp).map_source hi, by
    rwa [mem_preimage, (i.property.sobolevChart hp).left_inv hi]⟩

/-- The change of coordinates between two tubes on `Lᵖ` vector fields is a smooth function of the
path, for the operator norm. -/
private theorem contMDiffOn_lpCoordChange (i j : {Θ // IsPathTube J x y Θ}) :
    ContMDiffOn 𝓘(ℝ, SobolevPath p E) 𝓘(ℝ, Lp E p μ₀ →L[ℝ] Lp E p μ₀) ∞
      (lpCoordChange (hp := hp) i j)
      ((i.property.sobolevChart hp).source ∩ (j.property.sobolevChart hp).source) := by
  obtain ⟨a, b, hs⟩ := exists_isStationaryAtEnds_spatialFDeriv i j
  have hc := contDiffOn_lineMultiplication (p := p) hp hs
    (i.val.trans j.val.symm).open_source (n := ⊤) (contDiffOn_spatialFDeriv i j)
  have h := hc.contMDiffOn.comp ((i.property.contMDiffOn_sobolevChart (hp := hp)).mono
    (inter_subset_left (t := (j.property.sobolevChart hp).source)))
    fun _ hβ ↦ forall_mk_mem hβ.1 hβ.2
  exact h.congr fun _ _ ↦ by rw [lpCoordChange, Function.comp_apply]

private theorem lpCoordChange_ae_eq {i j : {Θ // IsPathTube J x y Θ}}
    {β : SobolevPathSpace J hp x y} (hi : β ∈ (i.property.sobolevChart hp).source)
    (hj : β ∈ (j.property.sobolevChart hp).source) (η : Lp E p μ₀) :
    lpCoordChange i j β η =ᵐ[μ₀]
      fun s ↦ fderiv ℝ (pathTubeTransition i.val j.val) (s, (i.val.symm (s, β s)).2) (0, η s) := by
  obtain ⟨a, b, hs⟩ := exists_isStationaryAtEnds_spatialFDeriv i j
  filter_upwards [coeFn_lineMultiplication hp hs (i.val.trans j.val.symm).open_source
    (contDiffOn_spatialFDeriv i j).continuousOn (forall_mk_mem hi hj) η] with s h
  rw [lpCoordChange, h, spatialFDeriv_apply, i.property.toZeroAtInfty_sobolevChart_apply hi]

/-- If a function represents the coordinates in one tube of a vector field along a path, then its
image under the change of coordinates represents the coordinates in the other tube. -/
private theorem lpCoordChange_ae {i j : {Θ // IsPathTube J x y Θ}} {β : SobolevPathSpace J hp x y}
    (hi : β ∈ (i.property.sobolevChart hp).source) (hj : β ∈ (j.property.sobolevChart hp).source)
    {η : Lp E p μ₀} {V : ∀ s, TangentSpace J (β s)}
    (hV : ∀ᵐ s ∂μ₀, pathTubeTangentCoord J i.val s (β s) (V s) = η s) :
    ∀ᵐ s ∂μ₀, pathTubeTangentCoord J j.val s (β s) (V s) = lpCoordChange i j β η s := by
  filter_upwards [lpCoordChange_ae_eq hi hj η, hV] with s h₁ h₂
  rw [h₁, ← h₂, i.property.fderiv_pathTubeTransition_apply j.property
    (i.property.mem_sobolevChart_source.1 hi s) (j.property.mem_sobolevChart_source.1 hj s)]

/-- The vector field along a path with given coordinates in a tube. -/
private def fieldOf (i : {Θ // IsPathTube J x y Θ}) (β : SobolevPathSpace J hp x y)
    (η : Lp E p μ₀) (s : ℝ) : TangentSpace J (β s) :=
  (pathTubeTangentCoord J i.val s (β s)).inverse (η s)

private theorem pathTubeTangentCoord_fieldOf {i : {Θ // IsPathTube J x y Θ}}
    {β : SobolevPathSpace J hp x y} (hi : β ∈ (i.property.sobolevChart hp).source) (η : Lp E p μ₀)
    (s : ℝ) : pathTubeTangentCoord J i.val s (β s) (fieldOf i β η s) = η s :=
  (i.property.isInvertible_pathTubeTangentCoord
    (i.property.mem_sobolevChart_source.1 hi s)).self_apply_inverse _

variable (J hp x y) in
/-- **The Banach bundle of `Lᵖ` vector fields along Sobolev paths** from `x` to `y`. Its
trivializations are indexed by the tubes from `x` to `y`. That of a tube `Θ` is defined over the
domain of the chart of `Θ` and reads a vector field along `β` in the coordinates of `Θ`. The
preferred trivialization at a path is that of its preferred tube
`TauCeti.SobolevPathSpace.pathTubeAt`. -/
def lpBundleCore : VectorBundleCore ℝ (SobolevPathSpace J hp x y)
    (Lp E p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))) {Θ // IsPathTube J x y Θ} where
  baseSet i := (i.property.sobolevChart hp).source
  isOpen_baseSet i := by
    obtain ⟨e, -, he⟩ := i.property.exists_mem_atlas_toPartialEquiv_eq (hp := hp)
    rw [← he]
    exact e.open_source
  indexAt β := ⟨β.pathTubeAt, β.isPathTube_pathTubeAt⟩
  mem_baseSet_at := mem_sobolevChart_pathTubeAt_source
  coordChange := lpCoordChange
  coordChange_self i β hi η := by
    refine Lp.ext ?_
    filter_upwards [lpCoordChange_ae hi hi (.of_forall (pathTubeTangentCoord_fieldOf hi η))]
      with s hs
    rw [← hs, pathTubeTangentCoord_fieldOf hi]
  continuousOn_coordChange i j := (contMDiffOn_lpCoordChange i j).continuousOn
  coordChange_comp i j k β hβ η := by
    obtain ⟨⟨hi, hj⟩, hk⟩ := hβ
    have h : ∀ᵐ s ∂μ₀, _ := .of_forall (pathTubeTangentCoord_fieldOf hi η)
    refine Lp.ext ?_
    filter_upwards [lpCoordChange_ae hj hk (lpCoordChange_ae hi hj h), lpCoordChange_ae hi hk h]
      with s h₁ h₂
    rw [← h₁, h₂]

/-- **The bundle of `Lᵖ` vector fields along Sobolev paths is smooth.** -/
instance instIsContMDiffLpBundleCore :
    (lpBundleCore J hp x y).IsContMDiff 𝓘(ℝ, SobolevPath p E) ∞ where
  contMDiffOn_coordChange := contMDiffOn_lpCoordChange

/-- The trivialization of a tube is defined over the domain of its chart. -/
@[simp]
theorem lpBundleCore_localTriv_baseSet (i : {Θ // IsPathTube J x y Θ}) :
    ((lpBundleCore J hp x y).localTriv i).baseSet = (i.property.sobolevChart hp).source :=
  (rfl)

/-- The preferred trivialization at a path is that of its preferred tube. -/
@[simp]
theorem lpBundleCore_indexAt (β : SobolevPathSpace J hp x y) :
    (lpBundleCore J hp x y).indexAt β = ⟨β.pathTubeAt, β.isPathTube_pathTubeAt⟩ :=
  (rfl)

/-- **The transition maps of the bundle** multiply by the derivative, in the fibre, of the change of
coordinates between the tubes along the path. -/
theorem coeFn_lpBundleCore_coordChange (i j : {Θ // IsPathTube J x y Θ})
    {β : SobolevPathSpace J hp x y} (hi : β ∈ (i.property.sobolevChart hp).source)
    (hj : β ∈ (j.property.sobolevChart hp).source)
    (η : Lp E p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))) :
    (lpBundleCore J hp x y).coordChange i j β η =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)]
      fun s ↦ fderiv ℝ (pathTubeTransition i.val j.val) (s, (i.val.symm (s, β s)).2) (0, η s) :=
  lpCoordChange_ae_eq hi hj η

/-! ### The vector field of an element of a fibre -/

variable {β : SobolevPathSpace J hp x y}

/-- **The vector field along a path given by an element of the fibre** of
`TauCeti.SobolevPathSpace.lpBundleCore`. It depends on the choice of a representative in `Lᵖ`, so it
is determined up to equality almost everywhere. -/
def lpField (v : (lpBundleCore J hp x y).Fiber β) (s : ℝ) : TangentSpace J (β s) :=
  fieldOf ⟨β.pathTubeAt, β.isPathTube_pathTubeAt⟩ β v s

/-- **The coordinates of the vector field of an element of the fibre**, in any tube, represent its
image under the trivialization of the tube. -/
theorem pathTubeTangentCoord_lpField_ae {Θ : OpenPartialHomeomorph (ℝ × E) (ℝ × N)}
    (h : IsPathTube J x y Θ) (hβ : β ∈ (h.sobolevChart hp).source)
    (v : (lpBundleCore J hp x y).Fiber β) :
    ∀ᵐ s ∂volume.restrict ((⊤ : Opens ℝ) : Set ℝ), pathTubeTangentCoord J Θ s (β s) (lpField v s) =
      ((lpBundleCore J hp x y).localTriv ⟨Θ, h⟩ ⟨β, v⟩).2 s := by
  rw [VectorBundleCore.localTriv_apply]
  exact lpCoordChange_ae (i := ⟨β.pathTubeAt, β.isPathTube_pathTubeAt⟩) (j := ⟨Θ, h⟩)
    β.mem_sobolevChart_pathTubeAt_source hβ (.of_forall
      (pathTubeTangentCoord_fieldOf (i := ⟨β.pathTubeAt, β.isPathTube_pathTubeAt⟩)
        β.mem_sobolevChart_pathTubeAt_source v))

/-- A vector field along `β` is that of an element `v` of the fibre, up to equality almost
everywhere, if and only if its coordinates in a tube represent the image of `v` under the
trivialization of the tube. -/
theorem lpField_ae_eq_iff_localTriv {Θ : OpenPartialHomeomorph (ℝ × E) (ℝ × N)}
    (h : IsPathTube J x y Θ) (hβ : β ∈ (h.sobolevChart hp).source)
    (v : (lpBundleCore J hp x y).Fiber β) {V : ∀ s, TangentSpace J (β s)} :
    (∀ᵐ s ∂volume.restrict ((⊤ : Opens ℝ) : Set ℝ), lpField v s = V s) ↔
      ∀ᵐ s ∂volume.restrict ((⊤ : Opens ℝ) : Set ℝ), pathTubeTangentCoord J Θ s (β s) (V s) =
        ((lpBundleCore J hp x y).localTriv ⟨Θ, h⟩ ⟨β, v⟩).2 s := by
  refine eventually_congr ?_
  filter_upwards [pathTubeTangentCoord_lpField_ae h hβ v] with s hs
  rw [← hs, eq_comm]
  exact ((h.isInvertible_pathTubeTangentCoord
    (h.mem_sobolevChart_source.1 hβ s)).injective.eq_iff).symm

/-- **An element of the fibre is determined by its vector field**: two elements are equal if and
only if their vector fields agree almost everywhere. -/
theorem lpField_ae_eq_iff {v w : (lpBundleCore J hp x y).Fiber β} :
    (∀ᵐ s ∂volume.restrict ((⊤ : Opens ℝ) : Set ℝ), lpField v s = lpField w s) ↔ v = w := by
  refine ⟨fun h ↦ Lp.ext ?_, fun h ↦ .of_forall fun _ ↦ by rw [h]⟩
  filter_upwards [h] with s hs
  rw [← pathTubeTangentCoord_fieldOf (i := ⟨_, β.isPathTube_pathTubeAt⟩)
      β.mem_sobolevChart_pathTubeAt_source v s,
    ← pathTubeTangentCoord_fieldOf (i := ⟨_, β.isPathTube_pathTubeAt⟩)
      β.mem_sobolevChart_pathTubeAt_source w s]
  exact congrArg _ hs

/-- **The fibre consists of the `Lᵖ` vector fields along the path**: a vector field along `β` is
given by an element of the fibre if and only if its coordinates in a tube are `p`-integrable. The
tube can be any tube whose image contains the graph of `β`. -/
theorem exists_lpField_ae_eq_iff {Θ : OpenPartialHomeomorph (ℝ × E) (ℝ × N)}
    (h : IsPathTube J x y Θ) (hβ : β ∈ (h.sobolevChart hp).source)
    {V : ∀ s, TangentSpace J (β s)} :
    (∃ v : (lpBundleCore J hp x y).Fiber β,
      ∀ᵐ s ∂volume.restrict ((⊤ : Opens ℝ) : Set ℝ), lpField v s = V s) ↔
      MemLp (fun s ↦ pathTubeTangentCoord J Θ s (β s) (V s)) p
        (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)) := by
  simp only [lpField_ae_eq_iff_localTriv h hβ]
  refine ⟨fun ⟨v, hv⟩ ↦ (memLp_congr_ae hv).2 (Lp.memLp _), fun hV ↦ ?_⟩
  refine ⟨((lpBundleCore J hp x y).localTriv ⟨Θ, h⟩).symm β hV.toLp, ?_⟩
  rw [Trivialization.apply_mk_symm _ hβ]
  exact hV.coeFn_toLp.symm

/-- The vector field of a sum is the sum of the vector fields. -/
theorem lpField_add_ae (v w : (lpBundleCore J hp x y).Fiber β) :
    ∀ᵐ s ∂volume.restrict ((⊤ : Opens ℝ) : Set ℝ),
      lpField (v + w) s = lpField v s + lpField w s := by
  filter_upwards [Lp.coeFn_add (show Lp E p μ₀ from v) (show Lp E p μ₀ from w)] with s hs
  exact (congrArg _ hs).trans (map_add _ _ _)

/-- The vector field of a multiple is the multiple of the vector field. -/
theorem lpField_smul_ae (c : ℝ) (v : (lpBundleCore J hp x y).Fiber β) :
    ∀ᵐ s ∂volume.restrict ((⊤ : Opens ℝ) : Set ℝ), lpField (c • v) s = c • lpField v s := by
  filter_upwards [Lp.coeFn_smul c (show Lp E p μ₀ from v)] with s hs
  exact (congrArg _ hs).trans (map_smul _ _ _)

/-! ### The tangent bundle of the path space -/

/-- The derivative of the chart of a tube reads a tangent vector of the path space in the
coordinates of the tube: its value at `s` consists of the coordinates of the image of the tangent
vector under the derivative of the evaluation at `s`. -/
theorem _root_.TauCeti.IsPathTube.toZeroAtInfty_mvfderiv_sobolevChart_apply
    {Θ : OpenPartialHomeomorph (ℝ × E) (ℝ × N)} (h : IsPathTube J x y Θ)
    (hβ : β ∈ (h.sobolevChart hp).source) (v : TangentSpace 𝓘(ℝ, SobolevPath p E) β) (s : ℝ) :
    toZeroAtInfty hp (mvfderiv 𝓘(ℝ, SobolevPath p E) (h.sobolevChart hp) β v) s =
      pathTubeTangentCoord J Θ s (β s)
        (mfderiv 𝓘(ℝ, SobolevPath p E) J (fun γ : SobolevPathSpace J hp x y ↦ γ s) β v) := by
  have hnhds : (h.sobolevChart hp).source ∈ 𝓝 β :=
    ((lpBundleCore J hp x y).isOpen_baseSet ⟨Θ, h⟩).mem_nhds hβ
  have hchart := ((h.contMDiffOn_sobolevChart (hp := hp)).contMDiffAt hnhds).mdifferentiableAt
    (by simp)
  have hev := (contMDiff_eval (J := J) (hp := hp) (x := x) (y := y) s β).mdifferentiableAt
    (by simp)
  set A : SobolevPath p E →L[ℝ] E := (ZeroAtInftyContinuousMap.evalCLM ℝ s).comp (toZeroAtInfty hp)
  have hA' (ξ : SobolevPath p E) : A ξ = toZeroAtInfty hp ξ s :=
    ZeroAtInftyContinuousMap.evalCLM_apply ℝ s _
  have heq : A ∘ h.sobolevChart hp =ᶠ[𝓝 β]
      (fun m ↦ (Θ.symm (s, m)).2) ∘ fun γ : SobolevPathSpace J hp x y ↦ γ s := by
    filter_upwards [hnhds] with γ hγ
    rw [Function.comp_apply, hA', h.toZeroAtInfty_sobolevChart_apply hγ, Function.comp_apply]
  have key := DFunLike.congr_fun (heq.mvfderiv_eq (I := 𝓘(ℝ, SobolevPath p E))) v
  rw [mvfderiv_comp_apply β A.differentiableAt.mdifferentiableAt hchart, mvfderiv_eq_fderiv,
    A.fderiv, mvfderiv_comp_apply β
      (h.mdifferentiableAt_symm_mk (h.mem_sobolevChart_source.1 hβ s)) hev] at key
  rw [← hA', pathTubeTangentCoord_def]
  exact key

/-- **The inclusion of the tangent space of the path space** at `β` into the `Lᵖ` vector fields
along `β`: the derivative at `β` of the chart of the preferred tube, followed by the inclusion of
`W^{1,p}(ℝ, E)` into `Lᵖ(ℝ, E)`. In every tube it is this inclusion
(`TauCeti.SobolevPathSpace.localTriv_tangentToLp`). -/
def tangentToLp (β : SobolevPathSpace J hp x y) :
    TangentSpace 𝓘(ℝ, SobolevPath p E) β →L[ℝ] (lpBundleCore J hp x y).Fiber β :=
  (prevL (ContinuousLinearMap.id ℝ (Lp E p μ₀))).comp
    (mvfderiv 𝓘(ℝ, SobolevPath p E) (β.isPathTube_pathTubeAt.sobolevChart hp) β)

/-- **The vector field of a tangent vector of the path space** has as its value at `s` the image of
the tangent vector under the derivative of the evaluation at `s`. -/
theorem lpField_tangentToLp_ae (v : TangentSpace 𝓘(ℝ, SobolevPath p E) β) :
    ∀ᵐ s ∂volume.restrict ((⊤ : Opens ℝ) : Set ℝ), lpField (tangentToLp β v) s =
      mfderiv 𝓘(ℝ, SobolevPath p E) J (fun γ : SobolevPathSpace J hp x y ↦ γ s) β v := by
  have hβ := β.mem_sobolevChart_pathTubeAt_source
  filter_upwards [ae_restrict_of_ae (prev_ae_eq_toZeroAtInfty hp
    (mvfderiv 𝓘(ℝ, SobolevPath p E) (β.isPathTube_pathTubeAt.sobolevChart hp) β v))] with s hs
  refine (β.isPathTube_pathTubeAt.isInvertible_pathTubeTangentCoord
    (β.isPathTube_pathTubeAt.mem_sobolevChart_source.1 hβ s)).injective ?_
  rw [← β.isPathTube_pathTubeAt.toZeroAtInfty_mvfderiv_sobolevChart_apply hβ v s, ← hs]
  exact (pathTubeTangentCoord_fieldOf (i := ⟨_, β.isPathTube_pathTubeAt⟩) hβ _ s).trans
    (congrArg (fun η : Lp E p μ₀ ↦ η s) (prevL_apply _ _))

/-- The trivialization of a tube reads the inclusion of the tangent space as the inclusion of
`W^{1,p}(ℝ, E)` into `Lᵖ(ℝ, E)`. -/
theorem localTriv_tangentToLp {Θ : OpenPartialHomeomorph (ℝ × E) (ℝ × N)}
    (h : IsPathTube J x y Θ) (hβ : β ∈ (h.sobolevChart hp).source)
    (v : TangentSpace 𝓘(ℝ, SobolevPath p E) β) :
    ((lpBundleCore J hp x y).localTriv ⟨Θ, h⟩ ⟨β, tangentToLp β v⟩).2 =
      prevL (ContinuousLinearMap.id ℝ (Lp E p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))))
        (mvfderiv 𝓘(ℝ, SobolevPath p E) (h.sobolevChart hp) β v) := by
  refine Lp.ext ?_
  filter_upwards [(lpField_ae_eq_iff_localTriv h hβ _).1 (lpField_tangentToLp_ae v),
    ae_restrict_of_ae (prev_ae_eq_toZeroAtInfty hp
      (mvfderiv 𝓘(ℝ, SobolevPath p E) (h.sobolevChart hp) β v))] with s h₁ h₂
  rw [← h₁, prevL_apply, h₂, h.toZeroAtInfty_mvfderiv_sobolevChart_apply hβ]

/-- The preferred trivialization of the tangent bundle at `β₀` is the derivative of the chart of the
preferred tube at `β₀`. -/
private theorem trivializationAt_tangentSpace_apply {β₀ : SobolevPathSpace J hp x y}
    (hβ : β ∈ (β₀.isPathTube_pathTubeAt.sobolevChart hp).source)
    (v : TangentSpace 𝓘(ℝ, SobolevPath p E) β) :
    (trivializationAt (SobolevPath p E) (TangentSpace 𝓘(ℝ, SobolevPath p E)) β₀ ⟨β, v⟩).2 =
      mvfderiv 𝓘(ℝ, SobolevPath p E) (β₀.isPathTube_pathTubeAt.sobolevChart hp) β v := by
  rw [← toPartialEquiv_chartAt] at hβ ⊢
  rw [OpenPartialHomeomorph.coe_toPartialEquiv, mvfderiv, mfderiv_chartAt_eq_tangentCoordChange hβ,
    TangentBundle.trivializationAt_apply]
  -- Both sides are now the derivative of the change of charts, by the definition of
  -- `tangentCoordChange`; `fromTangentSpace` is the identity.
  rfl

/-- A tangent vector of the path space is determined by its `Lᵖ` vector field. -/
theorem tangentToLp_injective (β : SobolevPathSpace J hp x y) :
    Function.Injective (tangentToLp β) := by
  have h := isInvertible_mvfderiv_chart (𝕜 := ℝ) (IsManifold.chart_mem_maximalAtlas (n := 1) β)
    (mem_chart_source (SobolevPath p E) β)
  rw [← OpenPartialHomeomorph.coe_toPartialEquiv, toPartialEquiv_chartAt] at h
  exact (prevL_injective _).comp h.injective

/-- **The inclusion of the tangent bundle of the path space into the bundle of `Lᵖ` vector fields is
a smooth bundle map.** -/
theorem contMDiff_tangentToLp :
    ContMDiff (𝓘(ℝ, SobolevPath p E).prod 𝓘(ℝ, SobolevPath p E))
      (𝓘(ℝ, SobolevPath p E).prod 𝓘(ℝ, Lp E p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))) ∞
      fun v : TangentBundle 𝓘(ℝ, SobolevPath p E) (SobolevPathSpace J hp x y) ↦
        TotalSpace.mk' (Lp E p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))
          (E := (lpBundleCore J hp x y).Fiber) v.proj (tangentToLp v.proj v.snd) := by
  refine contMDiff_bundleMap_of_constant_coordinates (E₁ := TangentSpace 𝓘(ℝ, SobolevPath p E))
    (E₂ := (lpBundleCore J hp x y).Fiber) (fun β v ↦ tangentToLp β v) (prevL _) fun β₀ β hβ v ↦ ?_
  have hβ₀ : β ∈ (β₀.isPathTube_pathTubeAt.sobolevChart hp).source := hβ.2
  rw [trivializationAt_tangentSpace_apply hβ₀]
  exact localTriv_tangentToLp β₀.isPathTube_pathTubeAt hβ₀ v

end SobolevPathSpace

end TauCeti
