/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Morse.Gluing.Corner
public import TauCeti.Geometry.Manifold.Morse.PseudoGradient.Passage
public import TauCeti.Geometry.Manifold.Morse.Stable.Gluing
import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Analysis.Calculus.InverseFunctionTheorem.Sphere
import TauCeti.Geometry.Manifold.Morse.Gluing.Broken
import TauCeti.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.Normed.Lp.PiLp.Basic
import TauCeti.Analysis.Normed.Lp.ProdLp.Congr
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# Gluing a twice-broken Morse trajectory through two Morse boxes

Let `f` be a Morse function on a compact boundaryless manifold `M` and `X` a Morse–Smale
pseudo-gradient adapted to `f`. Near a trajectory from `p` to `q₃` broken twice, at critical
points `q₁` and `q₂` with `ind p = ind q₁ + 1 = ind q₂ + 2`, the compactified space of trajectories
from `p` to `q₃` is expected to have a corner, with one gluing parameter at each break. This file
instantiates the model of that corner in two split hyperbolic boxes
(`TauCeti.exists_homeomorph_closure_biUnion_splitGluingPairs_corner`) for the flow of `X`, in Morse
charts `φ₁` at `q₁` and `φ₂` at `q₂` in which `X` is linear
(`IsMorseSmale.exists_homeomorph_closure_biUnion_splitGluingPairs_corner`, in the namespace
`TauCeti.IsAdaptedPseudoGradient`).

The model needs four inputs, which the Morse–Smale condition supplies.

* **The entrance trace of `W^u(p)` in the first box**, a Lipschitz graph `y ↦ (g y, y)` in the
  entrance face, from the level cut `W^u(p) ∩ {f = f y₁}`, transverse to the stable plane of `q₁`
  (`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.exists_unstableSet_level_param`).
* **A family `σ` of exit directions from the first box**, on the sphere of radius `ε` of its
  expanding factor, whose image under the flow `Ψ` from the first box to the second is transverse to
  the stable plane of `q₂`. The level cut of `W^u(q₁)` through the entrance point `y₃` into the
  second box is transverse to that plane. Flowed back to the unstable plane of `q₁` and pushed
  radially to the sphere, it gives `σ`. The radial direction is the direction of the flow, which
  `Ψ` carries into the stable plane of `q₂`, so `Ψ` carries the directions of `σ` onto the
  expanding factor of `φ₂` as the level cut does. The same transversality shows that `σ` reaches
  every point of the sphere near the exit direction of `y₂`, by the inverse function theorem
  applied to `(z, t) ↦ eᵗ σ z`.
* **Injectivity of the reading in the second box**: two points of the first box near the broken exit
  point, on the sphere, whose images under `Ψ` lie on one model orbit of the second box, lie on one
  orbit of `X` at a short time apart, hence on one model orbit of the first box, which meets the
  sphere once.
* **The exit trace of `W^s(q₃)` in the second box**, from the level cut `W^s(q₃) ∩ {f = f y₄}`,
  a family of discs with a parameter in `ℝᵐ` when `ind q₂ = ind q₃ + m + 1`.

The faces of a box of a Morse chart are cubes for the sup norms of its split coordinates, and a
strictly differentiable family of exit directions cannot pass through a corner of a cube with
injective derivative. So the first box is read with Euclidean norms on the two factors (through
`ContinuousLinearEquiv.withLpProdCongr` applied to `EuclideanSpace.equiv`), in which its exit face
is a round sphere; the model flow and the gluing are the same, and a Euclidean box of
radius `ε` lies in the sup-norm box of the same radius.

The two boxes exist at every twice-broken trajectory: the first, with round faces, at `q₁`
(`TauCeti.IsAdaptedPseudoGradient.exists_euclideanMorseBox_of_broken`), and the second at `q₂`, with
the flow carrying the exit point of the first to the entrance point of the second
(`exists_morseBoxes_of_twiceBroken`). Near the four points where the broken trajectory crosses
their faces, the stable or unstable set of the centre of each box lies in a coordinate plane, as
the corner chart requires.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `IsMorseSmale.exists_homeomorph_closure_biUnion_splitGluingPairs_corner`: the corner chart of
  glued trajectories at a twice-broken trajectory, in the split coordinates of the two boxes.
* `exists_morseBoxes_of_twiceBroken`: the two Morse boxes at a twice-broken trajectory, with the
  four crossing points of its faces.

## References

* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014,
  Chapter 3 (gluing of broken trajectories, using a pseudo-gradient that is linear near the
  critical points).
* J.-F. Barraud, O. Cornea, *Lagrangian intersections and the Serre spectral sequence*, Ann. of
  Math. (2) 166 (2007), 657–722, Appendix A (the compactified trajectory spaces are manifolds with
  corners).
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 5 (Theorem 5.2.1).
-/

public section

open Filter Metric Set Topology
open scoped Manifold ContDiff NNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M] in
/-- Read with Euclidean norms on the two factors, the point `(0, v)` of the unstable plane of a
Morse chart `φ`, where `v` is the expanding split coordinate of a point `w` on that plane, is the
split coordinate of `w`. -/
private theorem withLpProdCongr_toLp_zero_snd_splitCoord {x : M} (φ : MorseChart E f x) {w : M}
    (hw : (φ.splitCoord (φ.coord (φ.toChart w))).fst = 0) :
    (EuclideanSpace.equiv _ ℝ).withLpProdCongr 2 (EuclideanSpace.equiv _ ℝ)
        (WithLp.toLp 2 (0, WithLp.toLp 2 (φ.splitCoord (φ.coord (φ.toChart w))).snd)) =
      φ.splitCoord (φ.coord (φ.toChart w)) := by
  rw [ContinuousLinearEquiv.withLpProdCongr_toLp]
  exact WithLp.ofLp_injective 2 (Prod.ext (by simp [hw]) (by simp [EuclideanSpace.equiv_apply]))

namespace IsAdaptedPseudoGradient

variable (hX : IsAdaptedPseudoGradient f X)

/-- **The flow reads the level cut back.** Let `y₂` lie on the unstable plane of `φ₁`, near which
`W^u(q₁)` lies in that plane, and `y₃ = Φ_T y₂` in `φ₂`. For a family `ι` of points of `W^u(q₁)`
through `y₃`, flowing `ι z` back by `T`, reading its expanding coordinate in `φ₁`, and flowing the
point `(0, ·)` forward by `T` gives back `ι z`. -/
private theorem eventually_flow_withLpProdCongr_toLp_zero_eq {q₁ q₂ : M} (φ₁ : MorseChart E f q₁)
    (φ₂ : MorseChart E f q₂) {y₂ y₃ : M} (hy₂φ : y₂ ∈ φ₁.toChart.source)
    (hloc₂ : ∀ᶠ w in 𝓝 y₂, w ∈ hX.flow.unstableSet q₁ →
      (φ₁.splitCoord (φ₁.coord (φ₁.toChart w))).fst = 0)
    {T : ℝ} (hT : hX.flow T y₂ = y₃) (hy₃φ : y₃ ∈ φ₂.toChart.source) {F : Type*}
    [TopologicalSpace F] [Zero F] {ι : F → M} (hι : ContinuousAt ι 0) (hι0 : ι 0 = y₃)
    (hιs : ∀ᶠ z in 𝓝 0, ι z ∈ hX.flow.unstableSet q₁) :
    ∀ᶠ z in 𝓝 0, φ₂.splitCoord (φ₂.coord (φ₂.toChart (hX.flow T (φ₁.toChart.symm (φ₁.coord.symm
      (φ₁.splitCoord.symm ((EuclideanSpace.equiv _ ℝ).withLpProdCongr 2 (EuclideanSpace.equiv _ ℝ)
        (WithLp.toLp 2 (0, WithLp.toLp 2 (φ₁.splitCoord (φ₁.coord (φ₁.toChart (hX.flow (-T)
          (φ₂.toChart.symm (φ₂.coord.symm (φ₂.splitCoord.symm
            (φ₂.splitCoord (φ₂.coord (φ₂.toChart (ι z))))))))))).snd))))))))) =
      φ₂.splitCoord (φ₂.coord (φ₂.toChart (ι z))) := by
  have hy₂' : hX.flow (-T) y₃ = y₂ := by
    rw [← hT, Flow.map_neg_apply_map]
  have hm : ContinuousAt (fun z ↦ hX.flow (-T) (ι z)) 0 :=
    (hX.contMDiff_flow_apply (-T)).continuous.continuousAt.comp hι
  have h₁ : ∀ᶠ z in 𝓝 0, hX.flow (-T) (ι z) ∈ φ₁.toChart.source ∧
      (hX.flow (-T) (ι z) ∈ hX.flow.unstableSet q₁ →
        (φ₁.splitCoord (φ₁.coord (φ₁.toChart (hX.flow (-T) (ι z))))).fst = 0) := by
    refine hm.eventually (p := fun w ↦ w ∈ φ₁.toChart.source ∧
      (w ∈ hX.flow.unstableSet q₁ → (φ₁.splitCoord (φ₁.coord (φ₁.toChart w))).fst = 0)) ?_
    beta_reduce
    rw [hι0, hy₂']
    exact Filter.Eventually.and (φ₁.toChart.open_source.mem_nhds hy₂φ) hloc₂
  have h₂ : ∀ᶠ z in 𝓝 0, ι z ∈ φ₂.toChart.source :=
    hι.eventually (by rw [hι0]; exact φ₂.toChart.open_source.mem_nhds hy₃φ)
  filter_upwards [h₁, h₂, hιs] with z hz₁ hz₂ hz₃
  have hmu : hX.flow (-T) (ι z) ∈ hX.flow.unstableSet q₁ :=
    (Flow.apply_mem_unstableSet_iff _ _).2 hz₃
  rw [φ₂.toChart_symm_coord_symm_splitCoord_symm_splitCoord_coord_toChart hz₂,
    withLpProdCongr_toLp_zero_snd_splitCoord φ₁ (hz₁.2 hmu),
    φ₁.toChart_symm_coord_symm_splitCoord_symm_splitCoord_coord_toChart hz₁.1, ← Flow.map_add,
    add_neg_cancel, Flow.map_zero_apply]

/-- The flow at time `T` from the split coordinates of `φ₁`, read with Euclidean norms, to those of
`φ₂` is strictly differentiable at a point reading a point `y₂` of the first chart sent into the
second. -/
private theorem hasStrictFDerivAt_flow_withLpProdCongr {q₁ q₂ : M} (φ₁ : MorseChart E f q₁)
    (φ₂ : MorseChart E f q₂) {T : ℝ} {y₂ : M} (hy₂φ : y₂ ∈ φ₁.toChart.source)
    (hTy₂ : hX.flow T y₂ ∈ φ₂.toChart.source)
    {a : WithLp 2 (EuclideanSpace ℝ {i // φ₁.weight i = 1} ×
      EuclideanSpace ℝ {i // ¬φ₁.weight i = 1})}
    (ha : (EuclideanSpace.equiv _ ℝ).withLpProdCongr 2 (EuclideanSpace.equiv _ ℝ) a =
      φ₁.splitCoord (φ₁.coord (φ₁.toChart y₂))) :
    HasStrictFDerivAt (fun a ↦ φ₂.splitCoord (φ₂.coord (φ₂.toChart (hX.flow T (φ₁.toChart.symm
      (φ₁.coord.symm (φ₁.splitCoord.symm ((EuclideanSpace.equiv _ ℝ).withLpProdCongr 2
        (EuclideanSpace.equiv _ ℝ) a))))))))
      (fderiv ℝ (fun a ↦ φ₂.splitCoord (φ₂.coord (φ₂.toChart (hX.flow T (φ₁.toChart.symm
        (φ₁.coord.symm (φ₁.splitCoord.symm ((EuclideanSpace.equiv _ ℝ).withLpProdCongr 2
          (EuclideanSpace.equiv _ ℝ) a)))))))) a) a := by
  have hG : ContDiffAt ℝ ∞ (fun b ↦ φ₂.splitCoord (φ₂.coord (φ₂.toChart (hX.flow T
      (φ₁.toChart.symm (φ₁.coord.symm (φ₁.splitCoord.symm b)))))))
      ((EuclideanSpace.equiv _ ℝ).withLpProdCongr 2 (EuclideanSpace.equiv _ ℝ) a) := by
    rw [ha]
    exact hX.contDiffAt_splitCoord_flow φ₁ φ₂ hy₂φ hTy₂
  have hc := hG.comp a
    (((EuclideanSpace.equiv {i // φ₁.weight i = 1} ℝ).withLpProdCongr 2
      (EuclideanSpace.equiv {i // ¬φ₁.weight i = 1} ℝ)).contDiff.contDiffAt (n := ∞))
  -- Elaborating the derivative before matching it against the goal avoids a costly unification.
  have := hc.hasStrictFDerivAt_fderiv (by simp)
  exact this

/-- **The flow direction lies in the stable plane of the second box.** Let `y₂` lie on the unstable
plane of `φ₁`, in which `X` is linear, with expanding coordinate `w₀` of Euclidean norm `ε`, and let
`y₃ = Φ_T y₂ ∈ W^s(q₂)` lie in `φ₂`, near which `W^s(q₂)` is the stable plane. Along the radial
curve `s ↦ (0, eˢ w₀)`, the flow `Ψ` at time `T` follows the orbit of `y₃`, so the derivative of
`Ψ` at `(0, w₀)` in the direction `(0, w₀)` has no expanding component. -/
private theorem sndL_fderiv_flow_withLpProdCongr_toLp_zero {q₁ q₂ : M} (φ₁ : MorseChart E f q₁)
    (φ₂ : MorseChart E f q₂)
    (hφ₁ : ∀ y ∈ φ₁.toChart.source, φ₁.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ₁.toChart y (X y)) =
      fun i ↦ -(φ₁.weight i * φ₁.coord (φ₁.toChart y) i))
    {ε : ℝ} (hε : 0 < ε) (hε₂ : ∀ z, ‖z‖ ≤ 2 * ε → φ₁.coord.symm z ∈ φ₁.toChart.target)
    {y₂ y₃ : M} (hy₂φ : y₂ ∈ φ₁.toChart.source)
    (hy₂fst : (φ₁.splitCoord (φ₁.coord (φ₁.toChart y₂))).fst = 0)
    (hy₂ε : ‖(WithLp.toLp 2 (φ₁.splitCoord (φ₁.coord (φ₁.toChart y₂))).snd :
      EuclideanSpace ℝ {i // ¬φ₁.weight i = 1})‖ = ε)
    {T : ℝ} (hT : hX.flow T y₂ = y₃) (hy₃φ : y₃ ∈ φ₂.toChart.source)
    (hy₃ : y₃ ∈ hX.flow.stableSet q₂)
    (hloc₃ : ∀ᶠ w in 𝓝 y₃, w ∈ hX.flow.stableSet q₂ →
      (φ₂.splitCoord (φ₂.coord (φ₂.toChart w))).snd = 0) :
    WithLp.sndL 2 ℝ _ _ (fderiv ℝ (fun a ↦ φ₂.splitCoord (φ₂.coord (φ₂.toChart (hX.flow T
      (φ₁.toChart.symm (φ₁.coord.symm (φ₁.splitCoord.symm
        ((EuclideanSpace.equiv _ ℝ).withLpProdCongr 2 (EuclideanSpace.equiv _ ℝ) a))))))))
      (WithLp.toLp 2 (0, WithLp.toLp 2 (φ₁.splitCoord (φ₁.coord (φ₁.toChart y₂))).snd))
      (WithLp.toLp 2 (0, WithLp.toLp 2 (φ₁.splitCoord (φ₁.coord (φ₁.toChart y₂))).snd))) = 0 := by
  set w₀ : EuclideanSpace ℝ {i // ¬φ₁.weight i = 1} :=
    WithLp.toLp 2 (φ₁.splitCoord (φ₁.coord (φ₁.toChart y₂))).snd
  set Ψ := fun a ↦ φ₂.splitCoord (φ₂.coord (φ₂.toChart (hX.flow T (φ₁.toChart.symm
    (φ₁.coord.symm (φ₁.splitCoord.symm ((EuclideanSpace.equiv _ ℝ).withLpProdCongr 2
      (EuclideanSpace.equiv _ ℝ) a))))))) with hΨdef
  have hΨ : HasFDerivAt Ψ (fderiv ℝ Ψ (WithLp.toLp 2 (0, w₀))) (WithLp.toLp 2 (0, w₀)) :=
    (hX.hasStrictFDerivAt_flow_withLpProdCongr φ₁ φ₂ hy₂φ (by rw [hT]; exact hy₃φ)
      (withLpProdCongr_toLp_zero_snd_splitCoord φ₁ hy₂fst)).hasFDerivAt
  -- The radial curve `s ↦ (0, eˢ w₀)`, with velocity `(0, w₀)` at `s = 0`.
  have hc : HasDerivAt (fun s : ℝ ↦ WithLp.toLp 2
      ((0 : EuclideanSpace ℝ {i // φ₁.weight i = 1}), Real.exp s • w₀))
      (WithLp.toLp 2 (0, w₀)) 0 := by
    have := (Real.hasDerivAt_exp 0).smul_const w₀
    rw [Real.exp_zero, one_smul] at this
    exact (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ {i // φ₁.weight i = 1})
      (EuclideanSpace ℝ {i // ¬φ₁.weight i = 1})).symm.hasFDerivAt.comp_hasDerivAt 0
        ((hasDerivAt_const (0 : ℝ) (0 : EuclideanSpace ℝ {i // φ₁.weight i = 1})).prodMk this)
  have hd := (WithLp.sndL 2 ℝ ({i // φ₂.weight i = 1} → ℝ)
    ({i // ¬φ₂.weight i = 1} → ℝ)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (hΨ.comp_hasDerivAt_of_eq (0 : ℝ) hc (by simp))
  -- Along the radial curve, `Ψ` reads the orbit of `y₃`, whose expanding coordinate vanishes.
  have hev : (fun _ : ℝ ↦ (0 : {i // ¬φ₂.weight i = 1} → ℝ)) =ᶠ[𝓝 0]
      fun s ↦ WithLp.sndL 2 ℝ _ _ (Ψ (WithLp.toLp 2 (0, Real.exp s • w₀))) := by
    have hlog : ∀ᶠ s : ℝ in 𝓝 0, |s| ≤ Real.log 2 :=
      (continuous_abs.tendsto' 0 0 abs_zero).eventually (Iic_mem_nhds (Real.log_pos one_lt_two))
    have hloc : ∀ᶠ s : ℝ in 𝓝 0, hX.flow s y₃ ∈ hX.flow.stableSet q₂ →
        (φ₂.splitCoord (φ₂.coord (φ₂.toChart (hX.flow s y₃)))).snd = 0 := by
      refine (hX.flow.continuous continuous_id continuous_const).continuousAt.eventually
        (p := fun w ↦ w ∈ hX.flow.stableSet q₂ →
          (φ₂.splitCoord (φ₂.coord (φ₂.toChart w))).snd = 0) ?_
      simpa only [id_eq, Flow.map_zero_apply] using hloc₃
    have hy₂snd : ‖(φ₁.splitCoord (φ₁.coord (φ₁.toChart y₂))).snd‖ ≤ ε := by
      rw [← hy₂ε]
      exact PiLp.norm_ofLp_le w₀
    filter_upwards [hlog, hloc] with s hs hsloc
    have hw : (EuclideanSpace.equiv _ ℝ).withLpProdCongr 2 (EuclideanSpace.equiv _ ℝ)
        (WithLp.toLp 2 (0, Real.exp s • w₀)) =
        splitQuadraticFlow s (φ₁.splitCoord (φ₁.coord (φ₁.toChart y₂))) := by
      rw [ContinuousLinearEquiv.withLpProdCongr_toLp, splitQuadraticFlow_apply, hy₂fst, smul_zero,
        map_zero, map_smul]
      simp [w₀, EuclideanSpace.equiv_apply]
    have hflow₁ := hX.flow_toChart_symm_splitCoord_symm_of_abs_le φ₁ hφ₁ hε₂
      (by rw [hy₂fst, norm_zero]; exact hε.le) hy₂snd hs
    rw [φ₁.toChart_symm_coord_symm_splitCoord_symm_splitCoord_coord_toChart hy₂φ] at hflow₁
    have hΨs : Ψ (WithLp.toLp 2 (0, Real.exp s • w₀)) =
        φ₂.splitCoord (φ₂.coord (φ₂.toChart (hX.flow s y₃))) := by
      simp only [hΨdef, hw, ← hflow₁]
      rw [← hT, ← Flow.map_add, ← Flow.map_add, add_comm]
    rw [hΨs, WithLp.sndL_apply, hsloc ((Flow.apply_mem_stableSet_iff _ _).2 hy₃)]
  exact (hd.congr_of_eventuallyEq hev).unique (hasDerivAt_const _ _)

variable {hX}

/-- **Exit directions from the first box, transverse after the flow.** Let `y₂` be a point of a
trajectory from `q₁` to `q₂`, `ind q₁ = ind q₂ + 1`, on the unstable plane of a Morse chart `φ₁` at
`q₁` in which `X` is linear, with Euclidean norm `ε` of its expanding split coordinate, and let
`y₃ = Φ_T y₂` lie in a Morse chart `φ₂` at `q₂` near which the stable manifold of `q₂` is the
stable plane. Then there is a family `σ` of points of the Euclidean sphere of radius `ε` in the
expanding factor of `φ₁`, through the expanding coordinate of `y₂`, strictly differentiable at `0`,
such that the flow `Ψ` from the split coordinates of `φ₁` (with Euclidean norms) to those of `φ₂`
at time `T` carries the unstable directions `(0, σ' h)` onto the expanding factor of `φ₂`. -/
private theorem exists_exitDirection (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f) {q₁ q₂ : M}
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f q₁ = manifoldMorseIndex 𝓘(ℝ, E) f q₂ + 1)
    (φ₁ : MorseChart E f q₁) (φ₂ : MorseChart E f q₂)
    (hφ₁ : ∀ y ∈ φ₁.toChart.source, φ₁.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ₁.toChart y (X y)) =
      fun i ↦ -(φ₁.weight i * φ₁.coord (φ₁.toChart y) i))
    {ε : ℝ} (hε : 0 < ε) (hε₂ : ∀ z, ‖z‖ ≤ 2 * ε → φ₁.coord.symm z ∈ φ₁.toChart.target)
    {y₂ y₃ : M} (hy₂ : y₂ ∈ hX.flow.unstableSet q₁ ∩ hX.flow.stableSet q₂)
    (hy₂φ : y₂ ∈ φ₁.toChart.source)
    (hloc₂ : ∀ᶠ w in 𝓝 y₂, w ∈ hX.flow.unstableSet q₁ →
      (φ₁.splitCoord (φ₁.coord (φ₁.toChart w))).fst = 0)
    (hy₂ε : ‖(WithLp.toLp 2 (φ₁.splitCoord (φ₁.coord (φ₁.toChart y₂))).snd :
      EuclideanSpace ℝ {i // ¬φ₁.weight i = 1})‖ = ε)
    {T : ℝ} (hT : hX.flow T y₂ = y₃) (hy₃φ : y₃ ∈ φ₂.toChart.source)
    (hloc₃ : ∀ᶠ w in 𝓝 y₃, w ∈ hX.flow.stableSet q₂ →
      (φ₂.splitCoord (φ₂.coord (φ₂.toChart w))).snd = 0) :
    ∃ (F : Submodule ℝ E) (σ : F → EuclideanSpace ℝ {i // ¬φ₁.weight i = 1})
      (σ' : F →L[ℝ] EuclideanSpace ℝ {i // ¬φ₁.weight i = 1}),
      HasStrictFDerivAt σ σ' 0 ∧
      σ 0 = WithLp.toLp 2 (φ₁.splitCoord (φ₁.coord (φ₁.toChart y₂))).snd ∧
      (∀ᶠ z in 𝓝 0, ‖σ z‖ = ε) ∧
      (WithLp.sndL 2 ℝ _ _ ∘L
        fderiv ℝ (fun a ↦ φ₂.splitCoord (φ₂.coord (φ₂.toChart (hX.flow T (φ₁.toChart.symm
          (φ₁.coord.symm (φ₁.splitCoord.symm ((EuclideanSpace.equiv _ ℝ).withLpProdCongr 2
            (EuclideanSpace.equiv _ ℝ) a))))))))
          (WithLp.toLp 2 (0, σ 0)) ∘L
        (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap ∘L
        ContinuousLinearMap.inr ℝ _ _ ∘L σ').IsInvertible ∧
      ∀ U' ∈ 𝓝 (0 : F), ∀ᶠ u in 𝓝 (WithLp.toLp 2
        (φ₁.splitCoord (φ₁.coord (φ₁.toChart y₂))).snd), ‖u‖ = ε → ∃ z ∈ U', σ z = u := by
  -- Outline: flow the level cut of `W^u(q₁)` through `y₃` back to the unstable plane of `φ₁`
  -- (`v`), push it radially to the sphere (`σ`), compute the expanding component of `Ψ` on the
  -- directions of `σ` from the level cut and the radial direction (`hinv`), and deduce that `σ`
  -- covers the sphere near `w₀` (`hcov`).
  set Φ₁ : M → WithLp 2 (({i // φ₁.weight i = 1} → ℝ) × ({i // ¬φ₁.weight i = 1} → ℝ)) :=
    fun w ↦ φ₁.splitCoord (φ₁.coord (φ₁.toChart w)) with hΦ₁
  set Φ₂ : M → WithLp 2 (({i // φ₂.weight i = 1} → ℝ) × ({i // ¬φ₂.weight i = 1} → ℝ)) :=
    fun w ↦ φ₂.splitCoord (φ₂.coord (φ₂.toChart w)) with hΦ₂
  have hy₃ : y₃ ∈ hX.flow.unstableSet q₁ ∩ hX.flow.stableSet q₂ :=
    hT ▸ hX.flow.isInvariant_unstableSet_inter_stableSet q₁ q₂ T hy₂
  have hy₂' : hX.flow (-T) y₃ = y₂ := by
    rw [← hT, Flow.map_neg_apply_map]
  -- The level cut of `W^u(q₁)` through `y₃`, transverse to the stable plane of `φ₂`.
  obtain ⟨F, ι, ψ', hι0, hι, hιs, hψ, hψinv, -⟩ :=
    h.exists_unstableSet_level_param hf hind φ₂ hy₃ hy₃φ hloc₃
  -- The flow back from the second chart to the first, at time `-T`, is smooth at `y₃`.
  set K := fun b ↦ φ₁.splitCoord (φ₁.coord (φ₁.toChart (hX.flow (-T)
    (φ₂.toChart.symm (φ₂.coord.symm (φ₂.splitCoord.symm b)))))) with hKdef
  have hK : HasStrictFDerivAt K (fderiv ℝ K (Φ₂ y₃)) (Φ₂ (ι 0)) := by
    rw [hι0]
    exact (hX.contDiffAt_splitCoord_flow φ₂ φ₁ hy₃φ
      (by rw [hy₂']; exact hy₂φ)).hasStrictFDerivAt_fderiv (by simp)
  have hK0 : K (Φ₂ y₃) = Φ₁ y₂ := by
    simp only [hKdef, hΦ₂, φ₂.toChart_symm_coord_symm_splitCoord_symm_splitCoord_coord_toChart hy₃φ,
      hy₂', hΦ₁]
  -- The expanding coordinates in `φ₁` of the level cut flowed back, with Euclidean norm.
  set v : F → EuclideanSpace ℝ {i // ¬φ₁.weight i = 1} :=
    fun z ↦ WithLp.toLp 2 (K (Φ₂ (ι z))).snd with hvdef
  set w₀ : EuclideanSpace ℝ {i // ¬φ₁.weight i = 1} := WithLp.toLp 2 (Φ₁ y₂).snd with hw₀def
  have hv : HasStrictFDerivAt v ((EuclideanSpace.equiv _ ℝ).symm.toContinuousLinearMap ∘L
      WithLp.sndL 2 ℝ _ _ ∘L fderiv ℝ K (Φ₂ y₃) ∘L ψ') 0 := by
    have hKψ : HasStrictFDerivAt (fun z ↦ K (Φ₂ (ι z))) (fderiv ℝ K (Φ₂ y₃) ∘L ψ') 0 :=
      hK.comp (0 : F) hψ
    have hL := ((EuclideanSpace.equiv {i // ¬φ₁.weight i = 1} ℝ).symm.toContinuousLinearMap ∘L
      WithLp.sndL 2 ℝ ({i // φ₁.weight i = 1} → ℝ)
        ({i // ¬φ₁.weight i = 1} → ℝ)).hasStrictFDerivAt (x := K (Φ₂ (ι 0)))
    -- Elaborating the composite before matching it against the goal avoids a costly unification.
    have := hL.comp (0 : F) hKψ
    exact this
  have hv0 : v 0 = w₀ := by
    simp only [hvdef, hι0, hK0, hw₀def]
  -- Normalizing to the sphere of radius `ε`.
  obtain ⟨c, hσ, hσ0, hσε⟩ :=
    exists_hasStrictFDerivAt_div_norm_smul hε hv (by rw [hv0]; exact hy₂ε)
  rw [hv0] at hσ
  set σ : F → EuclideanSpace ℝ {i // ¬φ₁.weight i = 1} := fun z ↦ (ε / ‖v z‖) • v z
  set σ' := (ContinuousLinearMap.id ℝ _ + c.smulRight w₀) ∘L
    ((EuclideanSpace.equiv {i // ¬φ₁.weight i = 1} ℝ).symm.toContinuousLinearMap ∘L
      WithLp.sndL 2 ℝ _ _ ∘L fderiv ℝ K (Φ₂ y₃) ∘L ψ') with hσ'def
  replace hσ0 : σ 0 = w₀ := hσ0.trans hv0
  set Ψ := fun a ↦ Φ₂ (hX.flow T (φ₁.toChart.symm (φ₁.coord.symm (φ₁.splitCoord.symm
    ((EuclideanSpace.equiv _ ℝ).withLpProdCongr 2 (EuclideanSpace.equiv _ ℝ) a)))))
  set L₀ := (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ {i // φ₁.weight i = 1})
    (EuclideanSpace ℝ {i // ¬φ₁.weight i = 1})).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ {i // φ₁.weight i = 1})
      (EuclideanSpace ℝ {i // ¬φ₁.weight i = 1}) with hL₀def
  have hL₀ (u : EuclideanSpace ℝ {i // ¬φ₁.weight i = 1}) : L₀ u = WithLp.toLp 2 (0, u) := by
    simp [hL₀def]
  have hy₂fst : (Φ₁ y₂).fst = 0 := hloc₂.self_of_nhds hy₂.1
  -- `Ψ` is smooth at the broken exit point.
  have hΨ : HasStrictFDerivAt Ψ (fderiv ℝ Ψ (WithLp.toLp 2 (0, w₀)))
      (WithLp.toLp 2 (0, w₀)) :=
    hX.hasStrictFDerivAt_flow_withLpProdCongr φ₁ φ₂ hy₂φ (by rw [hT]; exact hy₃φ)
      (withLpProdCongr_toLp_zero_snd_splitCoord φ₁ hy₂fst)
  set Ψ' := fderiv ℝ Ψ (WithLp.toLp 2 (0, w₀))
  set v' := (EuclideanSpace.equiv {i // ¬φ₁.weight i = 1} ℝ).symm.toContinuousLinearMap ∘L
    WithLp.sndL 2 ℝ _ _ ∘L fderiv ℝ K (Φ₂ y₃) ∘L ψ'
  -- Along the level cut flowed back to the unstable plane of `φ₁`, `Ψ` reads the level cut.
  have h2b : (fun z ↦ Φ₂ (ι z)) =ᶠ[𝓝 0] fun z ↦ Ψ (L₀ (v z)) := by
    filter_upwards [hX.eventually_flow_withLpProdCongr_toLp_zero_eq φ₁ φ₂ hy₂φ hloc₂ hT hy₃φ hι hι0
      (hιs.mono fun _ h ↦ h.1)] with z hz
    rw [hL₀]
    exact hz.symm
  have h2 : Ψ' ∘L (L₀ ∘L v') = ψ' := by
    have hΨv : HasStrictFDerivAt Ψ Ψ' (L₀ (v 0)) := by rw [hL₀, hv0]; exact hΨ
    have hL₀v : HasStrictFDerivAt (fun z ↦ L₀ (v z)) (L₀ ∘L v') 0 :=
      L₀.hasStrictFDerivAt.comp (0 : F) hv
    have h2a := hΨv.comp (0 : F) hL₀v
    exact (h2a.hasFDerivAt.congr_of_eventuallyEq h2b).unique hψ.hasFDerivAt
  -- Along the radial direction `w₀`, `Ψ` follows the orbit of `y₃`, in the stable plane of `φ₂`.
  have h3 : WithLp.sndL 2 ℝ _ _ (Ψ' (L₀ w₀)) = 0 := by
    rw [hL₀]
    exact hX.sndL_fderiv_flow_withLpProdCongr_toLp_zero φ₁ φ₂ hφ₁ hε hε₂ hy₂φ hy₂fst hy₂ε hT hy₃φ
      hy₃.2 hloc₃
  -- Hence the transverse component is that of the derivative of the level cut.
  have hfin : WithLp.sndL 2 ℝ _ _ ∘L Ψ' ∘L
      (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ {i // φ₁.weight i = 1})
        (EuclideanSpace ℝ {i // ¬φ₁.weight i = 1})).symm.toContinuousLinearMap ∘L
      ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ {i // φ₁.weight i = 1})
        (EuclideanSpace ℝ {i // ¬φ₁.weight i = 1}) ∘L
      (ContinuousLinearMap.id ℝ _ + c.smulRight w₀) ∘L v' =
      WithLp.sndL 2 ℝ _ _ ∘L ψ' := by
    ext1 z
    have h2z := congrArg (fun L ↦ WithLp.sndL 2 ℝ _ _ (L z)) h2
    simp only [ContinuousLinearMap.comp_apply, hL₀def] at h2z h3
    simp only [ContinuousLinearMap.comp_apply, add_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, map_add, map_smul]
    rw [h2z, h3, smul_zero, add_zero]
  have hinv : (WithLp.sndL 2 ℝ _ _ ∘L Ψ' ∘L
      (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ {i // φ₁.weight i = 1})
        (EuclideanSpace ℝ {i // ¬φ₁.weight i = 1})).symm.toContinuousLinearMap ∘L
      ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ {i // φ₁.weight i = 1})
        (EuclideanSpace ℝ {i // ¬φ₁.weight i = 1}) ∘L σ').IsInvertible := by
    rw [hσ'def, hfin]
    exact hψinv
  -- Every point of the sphere near `w₀` is reached: the transverse component kills `w₀` only.
  have hdim : Module.finrank ℝ F + 1 =
      Module.finrank ℝ (EuclideanSpace ℝ {i // ¬φ₁.weight i = 1}) := by
    obtain ⟨e, -⟩ := hψinv
    rw [e.toLinearEquiv.finrank_eq, φ₂.finrank_snd_splitCoord, finrank_euclideanSpace,
      ← Module.finrank_fintype_fun_eq_card (R := ℝ), φ₁.finrank_snd_splitCoord, hind]
  have hcov : ∀ U' ∈ 𝓝 (0 : F), ∀ᶠ u in 𝓝 w₀, ‖u‖ = ε → ∃ z ∈ U', σ z = u := fun _ hU' ↦
    eventually_exists_eq_of_norm_eq_of_injective (A := WithLp.sndL 2 ℝ _ _ ∘L Ψ' ∘L L₀)
      hε.ne' hσ hσ0 hσε (by simpa only [ContinuousLinearMap.comp_apply] using h3)
      (by simpa only [hL₀def, ContinuousLinearMap.comp_assoc] using hinv.isHomeomorph.injective)
      hdim hU'
  refine ⟨F, σ, σ', hσ, hσ0, hσε, ?_, hcov⟩
  rw [hσ0]
  exact hinv

/-- **The entry into the second box determines the point on the first slice.** With `Ψ` the flow at
time `T` from the split coordinates of `φ₁`, with Euclidean norms, to those of `φ₂`, and `X` linear
in both charts, two points `a` and `a'` near the broken exit point `(0, w₀)` whose expanding
coordinates have Euclidean norm `ε`, and whose images under `Ψ` lie on one model orbit of `φ₂`, are
equal. Indeed their points on `M` then lie on one orbit of `X`, at a short time `t` apart, so `a'`
is the image of `a` under the split hyperbolic flow at time `t`, which multiplies the expanding
coordinate by `eᵗ`. -/
private theorem exists_mem_nhds_eq_of_splitEntryTime_eq {q₁ q₂ : M} (φ₁ : MorseChart E f q₁)
    (φ₂ : MorseChart E f q₂)
    (hφ₁ : ∀ y ∈ φ₁.toChart.source, φ₁.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ₁.toChart y (X y)) =
      fun i ↦ -(φ₁.weight i * φ₁.coord (φ₁.toChart y) i))
    (hφ₂ : ∀ y ∈ φ₂.toChart.source, φ₂.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ₂.toChart y (X y)) =
      fun i ↦ -(φ₂.weight i * φ₂.coord (φ₂.toChart y) i))
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hε₂ : ∀ z, ‖z‖ ≤ 2 * ε → φ₁.coord.symm z ∈ φ₁.toChart.target)
    (hδ₂ : ∀ z, ‖z‖ ≤ 2 * δ → φ₂.coord.symm z ∈ φ₂.toChart.target)
    {y₂ y₃ : M} (hy₂φ : y₂ ∈ φ₁.toChart.source)
    (hy₂fst : (φ₁.splitCoord (φ₁.coord (φ₁.toChart y₂))).fst = 0)
    {T : ℝ} (hT : hX.flow T y₂ = y₃) (hy₃φ : y₃ ∈ φ₂.toChart.source)
    (hy₃snd : (φ₂.splitCoord (φ₂.coord (φ₂.toChart y₃))).snd = 0)
    (hy₃δ : ‖(φ₂.splitCoord (φ₂.coord (φ₂.toChart y₃))).fst‖ = δ) :
    ∃ A ∈ 𝓝 (WithLp.toLp 2 (0, WithLp.toLp 2 (φ₁.splitCoord (φ₁.coord (φ₁.toChart y₂))).snd) :
        WithLp 2 (EuclideanSpace ℝ {i // φ₁.weight i = 1} ×
          EuclideanSpace ℝ {i // ¬φ₁.weight i = 1})),
      ∀ a ∈ A, ∀ a' ∈ A, ‖a.snd‖ = ε → ‖a'.snd‖ = ε →
        splitQuadraticFlow (splitEntryTime δ (φ₂.splitCoord (φ₂.coord (φ₂.toChart (hX.flow T
          (φ₁.toChart.symm (φ₁.coord.symm (φ₁.splitCoord.symm
            ((EuclideanSpace.equiv _ ℝ).withLpProdCongr 2 (EuclideanSpace.equiv _ ℝ) a)))))))))
          (φ₂.splitCoord (φ₂.coord (φ₂.toChart (hX.flow T
            (φ₁.toChart.symm (φ₁.coord.symm (φ₁.splitCoord.symm
              ((EuclideanSpace.equiv _ ℝ).withLpProdCongr 2 (EuclideanSpace.equiv _ ℝ) a)))))))) =
        splitQuadraticFlow (splitEntryTime δ (φ₂.splitCoord (φ₂.coord (φ₂.toChart (hX.flow T
          (φ₁.toChart.symm (φ₁.coord.symm (φ₁.splitCoord.symm
            ((EuclideanSpace.equiv _ ℝ).withLpProdCongr 2 (EuclideanSpace.equiv _ ℝ) a')))))))))
          (φ₂.splitCoord (φ₂.coord (φ₂.toChart (hX.flow T
            (φ₁.toChart.symm (φ₁.coord.symm (φ₁.splitCoord.symm
              ((EuclideanSpace.equiv _ ℝ).withLpProdCongr 2 (EuclideanSpace.equiv _ ℝ) a')))))))) →
        a = a' := by
  -- Outline: choose a neighbourhood of the broken exit point on which the entry times into the
  -- second box are short and the flow there is the model flow; then two points with the same entry
  -- lie on one orbit a short time apart, which in the first box scales the expanding coordinate.
  set S := (EuclideanSpace.equiv {i // φ₁.weight i = 1} ℝ).withLpProdCongr 2
    (EuclideanSpace.equiv {i // ¬φ₁.weight i = 1} ℝ) with hS
  set Φ₁i : WithLp 2 (({i // φ₁.weight i = 1} → ℝ) × ({i // ¬φ₁.weight i = 1} → ℝ)) → M :=
    fun b ↦ φ₁.toChart.symm (φ₁.coord.symm (φ₁.splitCoord.symm b)) with hΦ₁i
  set Φ₂ : M → WithLp 2 (({i // φ₂.weight i = 1} → ℝ) × ({i // ¬φ₂.weight i = 1} → ℝ)) :=
    fun w ↦ φ₂.splitCoord (φ₂.coord (φ₂.toChart w)) with hΦ₂
  set N := fun a ↦ hX.flow T (Φ₁i (S a))
    with hN
  set a₀ : WithLp 2 (EuclideanSpace ℝ {i // φ₁.weight i = 1} ×
    EuclideanSpace ℝ {i // ¬φ₁.weight i = 1}) :=
    WithLp.toLp 2 (0, WithLp.toLp 2 (φ₁.splitCoord (φ₁.coord (φ₁.toChart y₂))).snd)
  have h₀ : S a₀ =
      φ₁.splitCoord (φ₁.coord (φ₁.toChart y₂)) := withLpProdCongr_toLp_zero_snd_splitCoord φ₁ hy₂fst
  have hN0 : N a₀ = y₃ := by
    simp only [hN, h₀, hΦ₁i, hT,
      φ₁.toChart_symm_coord_symm_splitCoord_symm_splitCoord_coord_toChart hy₂φ]
  -- `N` and its reading in `φ₂` are continuous at the broken exit point.
  have hNc : ContinuousAt N a₀ := by
    have htgt : φ₁.coord.symm (φ₁.splitCoord.symm
        (S a₀)) ∈ φ₁.toChart.target := by
      rw [h₀]
      simpa using φ₁.toChart.map_source hy₂φ
    exact (hX.contMDiff_flow_apply T).continuous.continuousAt.comp
      ((φ₁.continuousAt_toChart_symm_coord_symm_splitCoord_symm htgt).comp
        (S).continuous.continuousAt)
  have hΨc : ContinuousAt (fun a ↦ Φ₂ (N a)) a₀ := by
    have hΦ₂c : ContinuousAt Φ₂ (N a₀) := by
      rw [hN0]
      exact φ₂.continuousAt_splitCoord_coord_toChart hy₃φ
    exact hΦ₂c.comp hNc
  have hy₃fst : (Φ₂ (N a₀)).fst ≠ 0 := by
    rw [hN0]
    exact norm_ne_zero_iff.1 (hy₃δ.trans_ne hδ.ne')
  have hτc : ContinuousAt (fun a ↦ splitEntryTime δ (Φ₂ (N a))) a₀ := by
    simp only [splitEntryTime_def]
    exact (((WithLp.continuous_fst 2 _ _).norm.continuousAt.comp hΨc).div_const δ).log
      (div_pos (norm_pos_iff.2 hy₃fst) hδ).ne'
  have hτ0 : splitEntryTime δ (Φ₂ (N a₀)) = 0 := by
    rw [hN0]
    exact splitEntryTime_eq_zero hy₃δ
  have hlog : 0 < Real.log 2 / 2 := by positivity
  refine ⟨{a | ‖(S a).fst‖ ≤ ε ∧
    N a ∈ φ₂.toChart.source ∧
    ‖(Φ₂ (N a)).fst‖ < 2 * δ ∧ ‖(Φ₂ (N a)).snd‖ < δ ∧
    |splitEntryTime δ (Φ₂ (N a))| ≤ Real.log 2 / 2}, ?_, ?_⟩
  · have hfst : ∀ᶠ a in 𝓝 a₀,
        ‖(S a).fst‖ ≤ ε := by
      refine ((WithLp.continuous_fst 2 _ _).norm.comp
        (S).continuous).continuousAt
        |>.eventually (Iic_mem_nhds ?_)
      simp only [Function.comp_apply, h₀, hy₂fst, norm_zero, hε]
    have hsrc : ∀ᶠ a in 𝓝 a₀, N a ∈ φ₂.toChart.source :=
      hNc.eventually (by rw [hN0]; exact φ₂.toChart.open_source.mem_nhds hy₃φ)
    have h₁ : ∀ᶠ a in 𝓝 a₀, ‖(Φ₂ (N a)).fst‖ < 2 * δ :=
      ((WithLp.continuous_fst 2 _ _).norm.continuousAt.comp hΨc).eventually
        (Iio_mem_nhds (by simp only [Function.comp_apply, hN0, hΦ₂, hy₃δ]; linarith))
    have h₂ : ∀ᶠ a in 𝓝 a₀, ‖(Φ₂ (N a)).snd‖ < δ :=
      ((WithLp.continuous_snd 2 _ _).norm.continuousAt.comp hΨc).eventually
        (Iio_mem_nhds (by simp only [Function.comp_apply, hN0, hΦ₂, hy₃snd, norm_zero, hδ]))
    have h₃ : ∀ᶠ a in 𝓝 a₀, |splitEntryTime δ (Φ₂ (N a))| ≤ Real.log 2 / 2 :=
      (continuous_abs.continuousAt.comp hτc).eventually
        (Iic_mem_nhds (by simp only [Function.comp_apply, hτ0, abs_zero, hlog]))
    filter_upwards [hfst, hsrc, h₁, h₂, h₃] with a ha₁ ha₂ ha₃ ha₄ ha₅
    exact ⟨ha₁, ha₂, ha₃, ha₄, ha₅⟩
  rintro a ⟨ha₁, haφ, ha₂, ha₃, ha₄⟩ a' ⟨ha₁', haφ', ha₂', ha₃', ha₄'⟩ hεa hεa' heq
  -- The points of `a` and `a'` on `M` lie on one orbit, at a short time apart.
  have he := hX.flow_splitEntryTime_of_norm_lt φ₂ hφ₂ hδ hδ₂ haφ ha₂ ha₃
  have he' := hX.flow_splitEntryTime_of_norm_lt φ₂ hφ₂ hδ hδ₂ haφ' ha₂' ha₃'
  set τ := splitEntryTime δ (Φ₂ (N a))
  set τ' := splitEntryTime δ (Φ₂ (N a'))
  have hflow : hX.flow τ (N a) = hX.flow τ' (N a') := by
    rw [he, he']
    exact congrArg (fun b ↦ φ₂.toChart.symm (φ₂.coord.symm (φ₂.splitCoord.symm b))) heq
  have hm : Φ₁i (S a') =
      hX.flow (τ - τ') (Φ₁i (S a)) := by
    have := congrArg (hX.flow (-(τ' + T))) hflow
    simp only [hN, ← Flow.map_add] at this
    have h₁ : -(τ' + T) + (τ' + T) = 0 := neg_add_cancel _
    have h₂ : -(τ' + T) + (τ + T) = τ - τ' := by ring
    rw [h₁, Flow.map_zero_apply, h₂] at this
    exact this.symm
  -- In the first box this is the split hyperbolic flow, which scales the expanding coordinate.
  have hsup : ∀ b : WithLp 2 (EuclideanSpace ℝ {i // φ₁.weight i = 1} ×
      EuclideanSpace ℝ {i // ¬φ₁.weight i = 1}), ‖b.snd‖ = ε →
      ‖(S b).snd‖ ≤ ε := fun b hb ↦ by
    rw [ContinuousLinearEquiv.snd_withLpProdCongr, EuclideanSpace.equiv_apply, ← hb]
    exact PiLp.norm_ofLp_le b.snd
  have ht : |τ - τ'| ≤ Real.log 2 :=
    (abs_sub _ _).trans (by linarith)
  have hm₂ := hX.flow_toChart_symm_splitCoord_symm_of_abs_le φ₁ hφ₁ hε₂ ha₁ (hsup a hεa) ht
  have key : S a' =
      splitQuadraticFlow (τ - τ') (S a) := by
    refine φ₁.injOn_toChart_symm_coord_symm_splitCoord_symm ?_ ?_ (hm.trans hm₂)
    · exact MorseChart.coord_symm_splitCoord_symm_mem_target_of_norm_le hε₂ (by linarith)
        (by linarith [hsup a' hεa'])
    · obtain ⟨h₁, h₂⟩ :=
        norm_fst_le_and_norm_snd_le_splitQuadraticFlow_of_abs_le ha₁ (hsup a hεa) ht
      exact MorseChart.coord_symm_splitCoord_symm_mem_target_of_norm_le hε₂ h₁ h₂
  -- The expanding coordinates have the same norm, so the time is zero.
  have hflow' : splitQuadraticFlow (τ - τ') a = a' := S.injective <| by
    rw [key]
    simp [hS, EuclideanSpace.equiv_apply]
  have ht0 : τ - τ' = 0 := eq_zero_of_norm_snd_splitQuadraticFlow_eq
    (by rw [hflow', hεa', hεa]) (norm_ne_zero_iff.1 (hεa.trans_ne hε.ne'))
  rwa [ht0, Flow.map_zero_apply] at hflow'

/-- **The entrance trace of an unstable manifold, with Euclidean norms.** Let `y₁` be a point of a
trajectory from `p` to `q₁`, `ind p = ind q₁ + 1`, near which the stable manifold of `q₁` is the
stable plane of a Morse chart `φ₁`, with Euclidean norm `ε` of its contracting split coordinate.
Read with Euclidean norms on the two factors of the split coordinates, the entrance points into the
box of radius `ε` of the model orbits of the points of `W^u(p) ∩ {f = f y₁}` near `y₁` form, near
the broken entrance point, a Lipschitz graph `y ↦ (g y, y)` in the entrance face. -/
private theorem exists_entranceGraph (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f) {p q₁ : M}
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f q₁ + 1)
    (φ₁ : MorseChart E f q₁) {ε : ℝ} (hε : 0 < ε) {y₁ : M}
    (hy₁ : y₁ ∈ hX.flow.unstableSet p ∩ hX.flow.stableSet q₁) (hy₁φ : y₁ ∈ φ₁.toChart.source)
    (hloc₁ : ∀ᶠ w in 𝓝 y₁, w ∈ hX.flow.stableSet q₁ →
      (φ₁.splitCoord (φ₁.coord (φ₁.toChart w))).snd = 0)
    (hy₁ε : ‖(WithLp.toLp 2 (φ₁.splitCoord (φ₁.coord (φ₁.toChart y₁))).fst :
      EuclideanSpace ℝ {i // φ₁.weight i = 1})‖ = ε) {U : Set M} (hU : U ∈ 𝓝 y₁) :
    ∃ s₀ > 0, ∃ (K : ℝ≥0) (g : EuclideanSpace ℝ {i // ¬φ₁.weight i = 1} →
        EuclideanSpace ℝ {i // φ₁.weight i = 1}),
      LipschitzOnWith K g (closedBall 0 s₀) ∧
      g 0 = WithLp.toLp 2 (φ₁.splitCoord (φ₁.coord (φ₁.toChart y₁))).fst ∧
      ∀ y ∈ closedBall 0 s₀, ‖g y‖ = ε ∧ ∃ w ∈ U, w ∈ hX.flow.unstableSet p ∧ f w = f y₁ ∧
        splitQuadraticFlow (splitEntryTime ε (WithLp.toLp 2
            (WithLp.toLp 2 (φ₁.splitCoord (φ₁.coord (φ₁.toChart w))).fst,
              WithLp.toLp 2 (φ₁.splitCoord (φ₁.coord (φ₁.toChart w))).snd)))
          (WithLp.toLp 2 (WithLp.toLp 2 (φ₁.splitCoord (φ₁.coord (φ₁.toChart w))).fst,
            WithLp.toLp 2 (φ₁.splitCoord (φ₁.coord (φ₁.toChart w))).snd)) =
          WithLp.toLp 2 (g y, y) := by
  obtain ⟨F, ι, ψ', hι0, hι, hιs, hψ, hψinv, -⟩ :=
    h.exists_unstableSet_level_param hf hind φ₁ hy₁ hy₁φ hloc₁
  set S := ((EuclideanSpace.equiv {i // φ₁.weight i = 1} ℝ).withLpProdCongr 2
    (EuclideanSpace.equiv {i // ¬φ₁.weight i = 1} ℝ)).symm with hS
  -- The level cut read with Euclidean norms.
  have hψE : HasStrictFDerivAt (fun z ↦ S (φ₁.splitCoord (φ₁.coord (φ₁.toChart (ι z)))))
      (S.toContinuousLinearMap ∘L ψ') 0 := S.hasStrictFDerivAt.comp (0 : F) hψ
  have hψE' : (WithLp.sndL 2 ℝ _ _ ∘L S.toContinuousLinearMap ∘L ψ').IsInvertible := by
    have : WithLp.sndL 2 ℝ _ _ ∘L S.toContinuousLinearMap ∘L ψ' =
        (EuclideanSpace.equiv {i // ¬φ₁.weight i = 1} ℝ).symm.toContinuousLinearMap ∘L
          (WithLp.sndL 2 ℝ _ _ ∘L ψ') := by
      ext1 z
      simp [hS]
    rw [this]
    exact ContinuousLinearMap.isInvertible_equiv.comp hψinv
  have hψ₀ : S (φ₁.splitCoord (φ₁.coord (φ₁.toChart (ι 0)))) = WithLp.toLp 2
      (WithLp.toLp 2 (φ₁.splitCoord (φ₁.coord (φ₁.toChart y₁))).fst, 0) := by
    rw [hι0, hS]
    simp [hloc₁.self_of_nhds hy₁.2]
  -- Parameters near `0` give points of the level cut in `U`.
  have hU₁ : {z | ι z ∈ U ∧ ι z ∈ hX.flow.unstableSet p ∧ f (ι z) = f y₁} ∈ 𝓝 (0 : F) := by
    filter_upwards [hι.eventually (by rw [hι0]; exact hU), hιs] with z hz₁ hz₂
    exact ⟨hz₁, hz₂⟩
  obtain ⟨s₀, hs₀, K, g, hg, hg₀, hpts, -⟩ :=
    exists_splitQuadraticFlow_splitEntryTime_eq_graph hψE hψE' hψ₀ hy₁ε hε hU₁
  refine ⟨s₀, hs₀, K, g, hg, hg₀, fun y hy ↦ ?_⟩
  obtain ⟨hgy, z, ⟨hzU, hzu, hzf⟩, hz⟩ := hpts y hy
  simp only [hS, ContinuousLinearEquiv.withLpProdCongr_symm,
    ContinuousLinearEquiv.withLpProdCongr_apply, PiLp.continuousLinearEquiv_symm_apply] at hz
  exact ⟨hgy, ι z, hzU, hzu, hzf, hz⟩

/-- **The exit trace of a stable manifold, as a family of discs.** For a point `y₄` of a trajectory
from `q₂` to `q₃`, `ind q₂ = ind q₃ + m + 1`, near which the unstable manifold of `q₂` is the
unstable plane of a Morse chart `φ₂`, the level cut `W^s(q₃) ∩ {f = f y₄}` is a disc through `y₄`
with a parameter `d` in `ℝᵐ` whose slices are transverse to the unstable plane, and the parameter of
a point of the cut near `y₄` is determined by its model orbit. -/
private theorem exists_exitDisc (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f) {q₂ q₃ : M}
    {m : ℕ} (hind : manifoldMorseIndex 𝓘(ℝ, E) f q₂ = manifoldMorseIndex 𝓘(ℝ, E) f q₃ + m + 1)
    (φ₂ : MorseChart E f q₂) {y₄ : M} (hy₄ : y₄ ∈ hX.flow.unstableSet q₂ ∩ hX.flow.stableSet q₃)
    (hy₄φ : y₄ ∈ φ₂.toChart.source)
    (hloc₄ : ∀ᶠ w in 𝓝 y₄, w ∈ hX.flow.unstableSet q₂ →
      (φ₂.splitCoord (φ₂.coord (φ₂.toChart w))).fst = 0)
    {V : Set M} (hV : V ∈ 𝓝 y₄) :
    ∃ (G : Submodule ℝ E) (ι : G → M)
      (χ' : G →L[ℝ] WithLp 2 (({i // φ₂.weight i = 1} → ℝ) × ({i // ¬φ₂.weight i = 1} → ℝ)))
      (d : G →L[ℝ] EuclideanSpace ℝ (Fin m)) (V' : Set G),
      HasStrictFDerivAt (fun z ↦ φ₂.splitCoord (φ₂.coord (φ₂.toChart (ι z)))) χ' 0 ∧
      (d.prod (WithLp.fstL 2 ℝ _ _ ∘L χ')).IsInvertible ∧
      φ₂.splitCoord (φ₂.coord (φ₂.toChart (ι 0))) =
        WithLp.toLp 2 (0, (φ₂.splitCoord (φ₂.coord (φ₂.toChart y₄))).snd) ∧
      V' ∈ 𝓝 0 ∧ (∀ z ∈ V', ι z ∈ V ∧ ι z ∈ hX.flow.stableSet q₃ ∧ f (ι z) = f y₄) ∧
      (∀ z ∈ V', ∀ z' ∈ V', ∀ t t' : ℝ,
        splitQuadraticFlow t (φ₂.splitCoord (φ₂.coord (φ₂.toChart (ι z)))) =
          splitQuadraticFlow t' (φ₂.splitCoord (φ₂.coord (φ₂.toChart (ι z')))) → z = z') ∧
      ∀ V'' ∈ 𝓝 (0 : G), ∀ᶠ w in 𝓝 y₄, w ∈ hX.flow.stableSet q₃ → f w = f y₄ →
        ∃ z ∈ V'', ι z = w := by
  obtain ⟨G, ι, χ', hι0, hι, hιs, hχ, hχs, hdim, hinj, hexh⟩ :=
    h.exists_stableSet_level_param_of_ne hf (by rintro rfl; omega) φ₂ hy₄ hy₄φ hloc₄
  obtain ⟨d, hd⟩ := ContinuousLinearMap.exists_isInvertible_prod_of_surjective
    (F := EuclideanSpace ℝ (Fin m)) hχs
    (by have := φ₂.finrank_fst_splitCoord_add_manifoldMorseIndex
        rw [finrank_euclideanSpace_fin]; omega)
  obtain ⟨V', hV'0, hV', hχV⟩ := φ₂.exists_mem_nhds_eq_of_splitQuadraticFlow_eq hι
    (hι0 ▸ hy₄φ) (hι0 ▸ hιs) hinj (hι0 ▸ hV)
  refine ⟨G, ι, χ', d, V', hχ, hd, ?_, hV'0, fun z hz ↦ ?_, hχV, hexh⟩
  · rw [hι0]
    exact WithLp.ofLp_injective 2 (Prod.ext (by simpa using hloc₄.self_of_nhds hy₄.1) (by simp))
  · obtain ⟨h₁, h₂, h₃⟩ := hV' z hz
    exact ⟨h₁, h₂, hι0 ▸ h₃⟩

/-- **Gluing a twice-broken trajectory through two Morse boxes.** Let `p`, `q₁`, `q₂`, `q₃` be
critical points of a Morse function with `ind p = ind q₁ + 1 = ind q₂ + 2` and
`ind q₂ = ind q₃ + m + 1`, for a Morse–Smale adapted pseudo-gradient `X` that is linear in Morse
charts `φ₁` at `q₁` and `φ₂` at `q₂`. Consider a broken trajectory from `p` to `q₃` through `q₁` and
`q₂`: it enters the first box at a point `y₁` of `W^u(p) ∩ W^s(q₁)`, leaves it at a point `y₂` of
`W^u(q₁) ∩ W^s(q₂)`, which the flow carries at time `T` to the point `y₃` where it enters the second
box, and leaves the second box at a point `y₄` of `W^u(q₂) ∩ W^s(q₃)`. The first box is read with
Euclidean norms on the two factors of the split coordinates of `φ₁`, of radius `ε`, and the second
with the sup norms of `φ₂`, of radius `δ`.

The theorem provides the entrance trace `y ↦ (g y, y)` of `W^u(p)` in the first box, and maps `g₂`
and `k` describing the entrance and exit faces of the second box, such that, writing `P(r, v)` for
the split coordinates in `φ₂` of the point carried by the flow at time `T` from the point
`(r g(r v), v)` of the first box, and `E(r, v)` for the entrance point into the second box of its
model orbit:

* the closure of the union over `(r, t)` in a closed ball of `ℝ × ℝᵐ` of the arcs
  `splitGluingPairs δ r₀ (g₂ (r, ·)) (k (t, ·))` is homeomorphic to `[0, r₀]` times this ball, the
  broken pairs sitting at gluing parameter `0`;
* the entrance points of the broken pairs and of the arcs of the member `(r, t)` are points
  `E(r, v)` with `v` on the Euclidean sphere of radius `ε`, in a prescribed neighbourhood `O` of the
  exit direction of `y₂`, and with `‖r v‖ ≤ s₀`, and their exit points are those of points of
  `W^s(q₃) ∩ {f = f y₄}` in a prescribed neighbourhood `V` of `y₄`;
* conversely, for `(r, v)` near `(0, w₀)`, `w₀` the exit direction of `y₂`, with `‖v‖ = ε`, and
  `w ∈ W^s(q₃) ∩ {f = f y₄}` near `y₄`, if the expanding coordinate of `E(r, v)` is nonzero, so that
  the passage map of the second box is defined there, and that passage map joins `E(r, v)` to the
  exit point of `w`, then this pair lies on the arc of a member `(r, t)`.

For `0 < r` the point `(r g(r v), v)` lies on the model orbit entering the first box at
`(g(r v), r v)`, on the trace of `W^u(p)` (as `‖r v‖ ≤ s₀`), and for `r = 0` it is the point
`(0, v)` of the unstable plane of `q₁`. The parameter `r` of the statement also takes negative
values, for which `(r g(r v), v)` does not come from `W^u(p)`: only the members with `r ≥ 0`
correspond to trajectories from `p`. Restricted to `r ≥ 0`, the second-box gluing parameter in
`[0, r₀]` and the parameter `(r, t)` in the half `r ≥ 0` of the closed ball of radius `ρ` of
`ℝ × ℝᵐ`, with `r` the gluing parameter at the first break, form a product of two half-spaces near
`0`. This is the local model, in the split coordinates of the two boxes, of the corner of the
compactified space of trajectories from `p` to `q₃` at a trajectory broken at `q₁` and `q₂`, with a
codimension-two stratum of twice-broken trajectories, of dimension `m`. The theorem does not
itself build a chart of that space of trajectories. -/
theorem IsMorseSmale.exists_homeomorph_closure_biUnion_splitGluingPairs_corner
    (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f) {p q₁ q₂ q₃ y₁ y₂ y₃ y₄ : M} {m : ℕ}
    (hpq₁ : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f q₁ + 1)
    (hq₁q₂ : manifoldMorseIndex 𝓘(ℝ, E) f q₁ = manifoldMorseIndex 𝓘(ℝ, E) f q₂ + 1)
    (hq₂q₃ : manifoldMorseIndex 𝓘(ℝ, E) f q₂ = manifoldMorseIndex 𝓘(ℝ, E) f q₃ + m + 1)
    (φ₁ : MorseChart E f q₁) (φ₂ : MorseChart E f q₂)
    (hφ₁ : ∀ y ∈ φ₁.toChart.source, φ₁.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ₁.toChart y (X y)) =
      fun i ↦ -(φ₁.weight i * φ₁.coord (φ₁.toChart y) i))
    (hφ₂ : ∀ y ∈ φ₂.toChart.source, φ₂.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ₂.toChart y (X y)) =
      fun i ↦ -(φ₂.weight i * φ₂.coord (φ₂.toChart y) i))
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hε₂ : ∀ z, ‖z‖ ≤ 2 * ε → φ₁.coord.symm z ∈ φ₁.toChart.target)
    (hδ₂ : ∀ z, ‖z‖ ≤ 2 * δ → φ₂.coord.symm z ∈ φ₂.toChart.target)
    (hy₁ : y₁ ∈ hX.flow.unstableSet p ∩ hX.flow.stableSet q₁) (hy₁φ : y₁ ∈ φ₁.toChart.source)
    (hloc₁ : ∀ᶠ w in 𝓝 y₁, w ∈ hX.flow.stableSet q₁ →
      (φ₁.splitCoord (φ₁.coord (φ₁.toChart w))).snd = 0)
    (hy₁ε : ‖(WithLp.toLp 2 (φ₁.splitCoord (φ₁.coord (φ₁.toChart y₁))).fst :
      EuclideanSpace ℝ {i // φ₁.weight i = 1})‖ = ε)
    (hy₂ : y₂ ∈ hX.flow.unstableSet q₁ ∩ hX.flow.stableSet q₂) (hy₂φ : y₂ ∈ φ₁.toChart.source)
    (hloc₂ : ∀ᶠ w in 𝓝 y₂, w ∈ hX.flow.unstableSet q₁ →
      (φ₁.splitCoord (φ₁.coord (φ₁.toChart w))).fst = 0)
    (hy₂ε : ‖(WithLp.toLp 2 (φ₁.splitCoord (φ₁.coord (φ₁.toChart y₂))).snd :
      EuclideanSpace ℝ {i // ¬φ₁.weight i = 1})‖ = ε)
    {T : ℝ} (hT : hX.flow T y₂ = y₃) (hy₃φ : y₃ ∈ φ₂.toChart.source)
    (hloc₃ : ∀ᶠ w in 𝓝 y₃, w ∈ hX.flow.stableSet q₂ →
      (φ₂.splitCoord (φ₂.coord (φ₂.toChart w))).snd = 0)
    (hy₃δ : ‖(φ₂.splitCoord (φ₂.coord (φ₂.toChart y₃))).fst‖ = δ)
    (hy₄ : y₄ ∈ hX.flow.unstableSet q₂ ∩ hX.flow.stableSet q₃) (hy₄φ : y₄ ∈ φ₂.toChart.source)
    (hloc₄ : ∀ᶠ w in 𝓝 y₄, w ∈ hX.flow.unstableSet q₂ →
      (φ₂.splitCoord (φ₂.coord (φ₂.toChart w))).fst = 0)
    (hy₄δ : ‖(φ₂.splitCoord (φ₂.coord (φ₂.toChart y₄))).snd‖ = δ)
    {U V : Set M} {O : Set (EuclideanSpace ℝ {i // ¬φ₁.weight i = 1})} (hU : U ∈ 𝓝 y₁)
    (hO : O ∈ 𝓝 (WithLp.toLp 2 (φ₁.splitCoord (φ₁.coord (φ₁.toChart y₂))).snd))
    (hV : V ∈ 𝓝 y₄) :
    ∃ (r₀ ρ s₀ : ℝ) (hr₀ : 0 < r₀) (_ : 0 < ρ) (_ : 0 < s₀)
      (g : EuclideanSpace ℝ {i // ¬φ₁.weight i = 1} → EuclideanSpace ℝ {i // φ₁.weight i = 1})
      (g₂ : ℝ × ({i // ¬φ₂.weight i = 1} → ℝ) → {i // φ₂.weight i = 1} → ℝ)
      (k : EuclideanSpace ℝ (Fin m) × ({i // φ₂.weight i = 1} → ℝ) → {i // ¬φ₂.weight i = 1} → ℝ),
      g 0 = WithLp.toLp 2 (φ₁.splitCoord (φ₁.coord (φ₁.toChart y₁))).fst ∧
      g₂ 0 = (φ₂.splitCoord (φ₂.coord (φ₂.toChart y₃))).fst ∧
      k 0 = (φ₂.splitCoord (φ₂.coord (φ₂.toChart y₄))).snd ∧
      (∀ y, ‖y‖ ≤ s₀ → ‖g y‖ = ε ∧ ∃ w ∈ U, w ∈ hX.flow.unstableSet p ∧ f w = f y₁ ∧
        splitQuadraticFlow (splitEntryTime ε (WithLp.toLp 2
            (WithLp.toLp 2 (φ₁.splitCoord (φ₁.coord (φ₁.toChart w))).fst,
              WithLp.toLp 2 (φ₁.splitCoord (φ₁.coord (φ₁.toChart w))).snd)))
          (WithLp.toLp 2 (WithLp.toLp 2 (φ₁.splitCoord (φ₁.coord (φ₁.toChart w))).fst,
            WithLp.toLp 2 (φ₁.splitCoord (φ₁.coord (φ₁.toChart w))).snd)) =
          WithLp.toLp 2 (g y, y)) ∧
      (∃ e : (Icc 0 r₀ ×ˢ closedBall (0 : ℝ × EuclideanSpace ℝ (Fin m)) ρ :
          Set (ℝ × (ℝ × EuclideanSpace ℝ (Fin m)))) ≃ₜ
          closure (⋃ q ∈ closedBall (0 : ℝ × EuclideanSpace ℝ (Fin m)) ρ,
            splitGluingPairs δ r₀ (fun y ↦ g₂ (q.1, y)) (fun x ↦ k (q.2, x))),
        (∀ w, (e.symm w : ℝ × (ℝ × EuclideanSpace ℝ (Fin m))).1 = ‖w.val.1.snd‖ / δ) ∧
        (∀ q : (Icc 0 r₀ ×ˢ closedBall (0 : ℝ × EuclideanSpace ℝ (Fin m)) ρ :
            Set (ℝ × (ℝ × EuclideanSpace ℝ (Fin m)))),
          0 < (q : ℝ × (ℝ × EuclideanSpace ℝ (Fin m))).1 → (e q).val ∈ splitGluingPairs δ r₀
            (fun y ↦ g₂ ((q : ℝ × (ℝ × EuclideanSpace ℝ (Fin m))).2.1, y))
            (fun x ↦ k ((q : ℝ × (ℝ × EuclideanSpace ℝ (Fin m))).2.2, x))) ∧
        ∀ q (hq : q ∈ closedBall (0 : ℝ × EuclideanSpace ℝ (Fin m)) ρ),
          (e ⟨(0, q), left_mem_Icc.2 hr₀.le, hq⟩).val =
            (WithLp.toLp 2 (g₂ (q.1, 0), 0), WithLp.toLp 2 (0, k (q.2, 0)))) ∧
      closure (⋃ q ∈ closedBall (0 : ℝ × EuclideanSpace ℝ (Fin m)) ρ,
          splitGluingPairs δ r₀ (fun y ↦ g₂ (q.1, y)) (fun x ↦ k (q.2, x))) =
        (⋃ q ∈ closedBall (0 : ℝ × EuclideanSpace ℝ (Fin m)) ρ,
          splitGluingPairs δ r₀ (fun y ↦ g₂ (q.1, y)) (fun x ↦ k (q.2, x))) ∪
        (fun q ↦ (WithLp.toLp 2 (g₂ (q.1, 0), 0), WithLp.toLp 2 (0, k (q.2, 0)))) ''
          closedBall (0 : ℝ × EuclideanSpace ℝ (Fin m)) ρ ∧
      (∀ q ∈ closedBall (0 : ℝ × EuclideanSpace ℝ (Fin m)) ρ,
        (∃ v ∈ O, ‖v‖ = ε ∧ ‖q.1 • v‖ ≤ s₀ ∧
          splitQuadraticFlow (splitEntryTime δ
            (φ₂.splitCoord (φ₂.coord (φ₂.toChart (hX.flow T
              (φ₁.toChart.symm (φ₁.coord.symm (φ₁.splitCoord.symm (WithLp.toLp 2
                (WithLp.ofLp (q.1 • g (q.1 • v)), WithLp.ofLp v))))))))))
            (φ₂.splitCoord (φ₂.coord (φ₂.toChart (hX.flow T
              (φ₁.toChart.symm (φ₁.coord.symm (φ₁.splitCoord.symm (WithLp.toLp 2
                (WithLp.ofLp (q.1 • g (q.1 • v)), WithLp.ofLp v))))))))) =
            WithLp.toLp 2 (g₂ (q.1, 0), 0)) ∧
        ∃ w ∈ V, w ∈ hX.flow.stableSet q₃ ∧ f w = f y₄ ∧
          splitQuadraticFlow (splitExitTime δ (φ₂.splitCoord (φ₂.coord (φ₂.toChart w))))
            (φ₂.splitCoord (φ₂.coord (φ₂.toChart w))) = WithLp.toLp 2 (0, k (q.2, 0))) ∧
      (∀ q ∈ closedBall (0 : ℝ × EuclideanSpace ℝ (Fin m)) ρ,
        ∀ a ∈ splitGluingPairs δ r₀ (fun y ↦ g₂ (q.1, y)) (fun x ↦ k (q.2, x)),
        (∃ v ∈ O, ‖v‖ = ε ∧ ‖q.1 • v‖ ≤ s₀ ∧ splitQuadraticFlow (splitEntryTime δ
          (φ₂.splitCoord (φ₂.coord (φ₂.toChart (hX.flow T
            (φ₁.toChart.symm (φ₁.coord.symm (φ₁.splitCoord.symm (WithLp.toLp 2
              (WithLp.ofLp (q.1 • g (q.1 • v)), WithLp.ofLp v))))))))))
          (φ₂.splitCoord (φ₂.coord (φ₂.toChart (hX.flow T
            (φ₁.toChart.symm (φ₁.coord.symm (φ₁.splitCoord.symm (WithLp.toLp 2
              (WithLp.ofLp (q.1 • g (q.1 • v)), WithLp.ofLp v))))))))) = a.1) ∧
        ∃ w ∈ V, w ∈ hX.flow.stableSet q₃ ∧ f w = f y₄ ∧
          splitQuadraticFlow (splitExitTime δ (φ₂.splitCoord (φ₂.coord (φ₂.toChart w))))
            (φ₂.splitCoord (φ₂.coord (φ₂.toChart w))) = a.2) ∧
      ∀ᶠ x : (ℝ × EuclideanSpace ℝ {i // ¬φ₁.weight i = 1}) × M in
        𝓝 ((0, WithLp.toLp 2 (φ₁.splitCoord (φ₁.coord (φ₁.toChart y₂))).snd), y₄),
        ‖x.1.2‖ = ε → x.2 ∈ hX.flow.stableSet q₃ → f x.2 = f y₄ →
        (splitQuadraticFlow (splitEntryTime δ
          (φ₂.splitCoord (φ₂.coord (φ₂.toChart (hX.flow T
            (φ₁.toChart.symm (φ₁.coord.symm (φ₁.splitCoord.symm (WithLp.toLp 2
              (WithLp.ofLp (x.1.1 • g (x.1.1 • x.1.2)), WithLp.ofLp x.1.2))))))))))
          (φ₂.splitCoord (φ₂.coord (φ₂.toChart (hX.flow T
            (φ₁.toChart.symm (φ₁.coord.symm (φ₁.splitCoord.symm (WithLp.toLp 2
              (WithLp.ofLp (x.1.1 • g (x.1.1 • x.1.2)), WithLp.ofLp x.1.2)))))))))).snd ≠ 0 →
        splitPassage δ (splitQuadraticFlow (splitEntryTime δ
          (φ₂.splitCoord (φ₂.coord (φ₂.toChart (hX.flow T
            (φ₁.toChart.symm (φ₁.coord.symm (φ₁.splitCoord.symm (WithLp.toLp 2
              (WithLp.ofLp (x.1.1 • g (x.1.1 • x.1.2)), WithLp.ofLp x.1.2))))))))))
          (φ₂.splitCoord (φ₂.coord (φ₂.toChart (hX.flow T
            (φ₁.toChart.symm (φ₁.coord.symm (φ₁.splitCoord.symm (WithLp.toLp 2
              (WithLp.ofLp (x.1.1 • g (x.1.1 • x.1.2)), WithLp.ofLp x.1.2)))))))))) =
          splitQuadraticFlow (splitExitTime δ (φ₂.splitCoord (φ₂.coord (φ₂.toChart x.2))))
            (φ₂.splitCoord (φ₂.coord (φ₂.toChart x.2))) →
        ∃ t, (x.1.1, t) ∈ closedBall (0 : ℝ × EuclideanSpace ℝ (Fin m)) ρ ∧
          (splitQuadraticFlow (splitEntryTime δ
            (φ₂.splitCoord (φ₂.coord (φ₂.toChart (hX.flow T
              (φ₁.toChart.symm (φ₁.coord.symm (φ₁.splitCoord.symm (WithLp.toLp 2
                (WithLp.ofLp (x.1.1 • g (x.1.1 • x.1.2)), WithLp.ofLp x.1.2))))))))))
            (φ₂.splitCoord (φ₂.coord (φ₂.toChart (hX.flow T
              (φ₁.toChart.symm (φ₁.coord.symm (φ₁.splitCoord.symm (WithLp.toLp 2
                (WithLp.ofLp (x.1.1 • g (x.1.1 • x.1.2)), WithLp.ofLp x.1.2))))))))),
            splitQuadraticFlow (splitExitTime δ (φ₂.splitCoord (φ₂.coord (φ₂.toChart x.2))))
              (φ₂.splitCoord (φ₂.coord (φ₂.toChart x.2)))) ∈
            splitGluingPairs δ r₀ (fun y ↦ g₂ (x.1.1, y)) (fun x' ↦ k (t, x')) := by
  -- Outline: build the four inputs of the two-box model, apply
  -- `TauCeti.exists_homeomorph_closure_biUnion_splitGluingPairs_corner`, and translate its
  -- conclusions from parameters of the discs to points of the sphere and of the level cut.
  have hy₂fst : (φ₁.splitCoord (φ₁.coord (φ₁.toChart y₂))).fst = 0 := hloc₂.self_of_nhds hy₂.1
  have hy₃ : y₃ ∈ hX.flow.unstableSet q₁ ∩ hX.flow.stableSet q₂ :=
    hT ▸ hX.flow.isInvariant_unstableSet_inter_stableSet q₁ q₂ T hy₂
  have hy₃snd : (φ₂.splitCoord (φ₂.coord (φ₂.toChart y₃))).snd = 0 := hloc₃.self_of_nhds hy₃.2
  -- The inputs of the model gluing: the entrance trace of `W^u(p)`, the exit directions from the
  -- first box, the injectivity of the reading in the second box, and the exit trace of `W^s(q₃)`.
  obtain ⟨s₀, hs₀, K, g, hg, hg₀, hgpts⟩ :=
    exists_entranceGraph h hf hpq₁ φ₁ hε hy₁ hy₁φ hloc₁ hy₁ε hU
  obtain ⟨F, σ, σ', hσ, hσ0, hσε, hinv, hcov⟩ :=
    exists_exitDirection h hf hq₁q₂ φ₁ φ₂ hφ₁ hε hε₂ hy₂ hy₂φ hloc₂ hy₂ε hT hy₃φ hloc₃
  obtain ⟨A, hA, hΨA⟩ := exists_mem_nhds_eq_of_splitEntryTime_eq (hX := hX) φ₁ φ₂ hφ₁ hφ₂ hε hδ
    hε₂ hδ₂ hy₂φ hy₂fst hT hy₃φ hy₃snd hy₃δ
  obtain ⟨G, ι, χ', d, V', hχ, hd, hχ₀, hV'0, hV', hχinj, hexh⟩ :=
    exists_exitDisc h hf hq₂q₃ φ₂ hy₄ hy₄φ hloc₄ hV
  -- The flow from the first box to the second.
  set Ψ := fun a ↦ φ₂.splitCoord (φ₂.coord (φ₂.toChart (hX.flow T (φ₁.toChart.symm
    (φ₁.coord.symm (φ₁.splitCoord.symm ((EuclideanSpace.equiv _ ℝ).withLpProdCongr 2
      (EuclideanSpace.equiv _ ℝ) a))))))) with hΨdef
  have h₀ : (EuclideanSpace.equiv _ ℝ).withLpProdCongr 2
    (EuclideanSpace.equiv _ ℝ) (WithLp.toLp 2 (0, σ 0)) =
      φ₁.splitCoord (φ₁.coord (φ₁.toChart y₂)) := by
    rw [hσ0]
    exact withLpProdCongr_toLp_zero_snd_splitCoord φ₁ hy₂fst
  have hΨ : HasStrictFDerivAt Ψ (fderiv ℝ Ψ (WithLp.toLp 2 (0, σ 0))) (WithLp.toLp 2 (0, σ 0)) :=
    hX.hasStrictFDerivAt_flow_withLpProdCongr φ₁ φ₂ hy₂φ (by rw [hT]; exact hy₃φ) h₀
  have hΨ₀ : Ψ (WithLp.toLp 2 (0, σ 0)) =
      WithLp.toLp 2 ((φ₂.splitCoord (φ₂.coord (φ₂.toChart y₃))).fst, 0) := by
    simp only [hΨdef, h₀, φ₁.toChart_symm_coord_symm_splitCoord_symm_splitCoord_coord_toChart hy₂φ,
      hT]
    exact WithLp.ofLp_injective 2 (Prod.ext (by simp) (by simpa using hy₃snd))
  have hσc : ContinuousAt (fun q : ℝ × F ↦ σ q.2) 0 :=
    hσ.continuousAt.comp_of_eq continuousAt_snd rfl
  -- The first box's entrance points stay on the part `‖y‖ ≤ s₀` of the trace of `W^u(p)`.
  have hUc : {q : ℝ × F | σ q.2 ∈ O ∧ ‖σ q.2‖ = ε ∧ ‖q.1 • σ q.2‖ ≤ s₀} ∈ 𝓝 (0 : ℝ × F) := by
    filter_upwards [hσc.preimage_mem_nhds (by rw [Prod.snd_zero, hσ0]; exact hO),
      (continuous_snd.tendsto' (0 : ℝ × F) 0 rfl).eventually hσε,
      (continuousAt_fst.smul hσc).norm.eventually_lt continuousAt_const (by simpa using hs₀)]
      with q h₁ h₂ h₃ using ⟨h₁, h₂, h₃.le⟩
  have hχV : ∀ z ∈ V', ∀ z' ∈ V',
      splitQuadraticFlow (splitExitTime δ (φ₂.splitCoord (φ₂.coord (φ₂.toChart (ι z)))))
          (φ₂.splitCoord (φ₂.coord (φ₂.toChart (ι z)))) =
        splitQuadraticFlow (splitExitTime δ (φ₂.splitCoord (φ₂.coord (φ₂.toChart (ι z')))))
          (φ₂.splitCoord (φ₂.coord (φ₂.toChart (ι z')))) → d z = d z' :=
    fun z hz z' hz' heq ↦ by rw [hχinj z hz z' hz' _ _ heq]
  obtain ⟨r₀, ρ, hr₀, hρ, g₂, k, hg₂, hk, he, hcl, hbroken, hpairs, hev⟩ :=
    TauCeti.exists_homeomorph_closure_biUnion_splitGluingPairs_corner hg (closedBall_mem_nhds 0 hs₀)
      (fun y hy ↦ (hgpts y hy).1) hε hσ hσε hΨ hinv hΨ₀ hy₃δ (hσ0 ▸ hA) hΨA hχ
      d.hasStrictFDerivAt hd hχ₀ (map_zero d) hy₄δ hδ hUc hV'0 hχV
  -- The model's entrance and exit points, read on the sphere and on the level cut.
  have hpts : ∀ (r : ℝ) t x₁ x₂, ((∃ h', (r, h') ∈
          {q : ℝ × F | σ q.2 ∈ O ∧ ‖σ q.2‖ = ε ∧ ‖q.1 • σ q.2‖ ≤ s₀} ∧
          splitQuadraticFlow (splitEntryTime δ (Ψ (WithLp.toLp 2 (r • g (r • σ h'), σ h'))))
            (Ψ (WithLp.toLp 2 (r • g (r • σ h'), σ h'))) = x₁) ∧
        ∃ z ∈ V', d z = t ∧ splitQuadraticFlow
          (splitExitTime δ (φ₂.splitCoord (φ₂.coord (φ₂.toChart (ι z)))))
          (φ₂.splitCoord (φ₂.coord (φ₂.toChart (ι z)))) = x₂) →
      (∃ v ∈ O, ‖v‖ = ε ∧ ‖r • v‖ ≤ s₀ ∧
          splitQuadraticFlow (splitEntryTime δ (Ψ (WithLp.toLp 2 (r • g (r • v), v))))
            (Ψ (WithLp.toLp 2 (r • g (r • v), v))) = x₁) ∧
        ∃ w ∈ V, w ∈ hX.flow.stableSet q₃ ∧ f w = f y₄ ∧
          splitQuadraticFlow (splitExitTime δ (φ₂.splitCoord (φ₂.coord (φ₂.toChart w))))
            (φ₂.splitCoord (φ₂.coord (φ₂.toChart w))) = x₂ := by
    rintro r t x₁ x₂ ⟨⟨h', ⟨hh'O, hh'ε, hh's⟩, hh'e⟩, z, hz, -, hze⟩
    obtain ⟨hzV, hzs, hzf⟩ := hV' z hz
    exact ⟨⟨σ h', hh'O, hh'ε, hh's, hh'e⟩, ι z, hzV, hzs, hzf, hze⟩
  refine ⟨r₀, ρ, s₀, hr₀, hρ, hs₀, g, g₂, k, hg₀, hg₂, hk,
    fun y hy ↦ hgpts y (mem_closedBall_zero_iff.2 hy), he, hcl, fun q hq ↦ ?_,
    fun q hq a ha ↦ ?_, ?_⟩
  · simpa only [hΨdef, ContinuousLinearEquiv.withLpProdCongr_toLp, EuclideanSpace.equiv_apply]
      using hpts _ _ _ _ (hbroken q hq)
  · simpa only [hΨdef, ContinuousLinearEquiv.withLpProdCongr_toLp, EuclideanSpace.equiv_apply]
      using hpts _ _ _ _ (hpairs q hq a ha)
  · -- Points of the sphere near `w₀` and of the level cut near `y₄` come from small parameters.
    obtain ⟨B, hB, C, hC, hBC⟩ := mem_nhds_prod_iff.1 hev
    obtain ⟨B₁, hB₁, B₂, hB₂, hB₁₂⟩ := mem_nhds_prod_iff.1 hB
    have hB₁' : ∀ᶠ r : ℝ in 𝓝 0, r ∈ B₁ := hB₁
    filter_upwards [(hB₁'.prodMk_nhds (hcov B₂ hB₂)).prodMk_nhds (hexh C hC)] with
      x ⟨⟨hr, hv⟩, hw⟩ hxε hxs hxf hne hpass
    obtain ⟨h', hh'B, hσh'⟩ := hv hxε
    obtain ⟨z, hzC, hιz⟩ := hw hxs hxf
    obtain ⟨hball, hgood⟩ := hBC (mk_mem_prod (hB₁₂ (mk_mem_prod hr hh'B)) hzC)
    simp only [hΨdef, ContinuousLinearEquiv.withLpProdCongr_toLp, hσh', hιz] at hball hgood
    exact ⟨d z, hball, hgood hne hpass⟩

/-! ### Morse boxes at a twice-broken trajectory -/

/-- Near a point of a Morse chart `φ` at `q` lying in a cube of radius `ρ` on which the stable and
unstable sets of `q` are the coordinate planes, these sets still lie in the coordinate planes. -/
private theorem eventually_mem_coordPlanes_of_norm_coord_lt {q y : M} (φ : MorseChart E f q)
    {ρ : ℝ} (hloc : ∀ w ∈ φ.toChart.source, ‖φ.coord (φ.toChart w)‖ < ρ →
      (w ∈ hX.flow.stableSet q ↔ (φ.splitCoord (φ.coord (φ.toChart w))).snd = 0) ∧
      (w ∈ hX.flow.unstableSet q ↔ (φ.splitCoord (φ.coord (φ.toChart w))).fst = 0))
    (hy : y ∈ φ.toChart.source) (hyρ : ‖φ.coord (φ.toChart y)‖ < ρ) :
    ∀ᶠ w in 𝓝 y,
      (w ∈ hX.flow.stableSet q → (φ.splitCoord (φ.coord (φ.toChart w))).snd = 0) ∧
      (w ∈ hX.flow.unstableSet q → (φ.splitCoord (φ.coord (φ.toChart w))).fst = 0) := by
  have hcont : ContinuousAt (fun w ↦ ‖φ.coord (φ.toChart w)‖) y :=
    φ.continuous_coord.norm.continuousAt.comp (φ.toChart.continuousAt hy)
  filter_upwards [φ.toChart.open_source.mem_nhds hy, hcont.eventually (gt_mem_nhds hyρ)]
    with w hw hwρ
  exact ⟨(hloc w hw hwρ).1.1, (hloc w hw hwρ).2.1⟩

/-- **Two Morse boxes at a twice-broken trajectory.** Let `a₁`, `a₂` and `a₃` be points of
trajectories from `p` to `q₁`, from `q₁` to `q₂` and from `q₂` to `q₃`, with `p ≠ q₁`, `q₁ ≠ q₂` and
`q₂ ≠ q₃`. There are Morse charts `φ₁` at `q₁` and `φ₂` at `q₂` in which `X` is linear, and boxes
in them, of radius `ε` read with Euclidean norms on the two split factors of `φ₁` and of radius `δ`
read with the sup norms of `φ₂`, such that the broken trajectory

* enters the first box at the point `y₁ = Φ_{T₁} a₁` of its entrance face `‖u‖₂ = ε`, `v = 0`;
* leaves it at the point `y₂ = Φ_{T₂} a₂` of its exit face `u = 0`, `‖v‖₂ = ε`;
* enters the second box at the point `y₃ = Φ_T y₂` of its entrance face `‖u‖ = δ`, `v = 0`;
* leaves it at the point `y₄ = Φ_{T₄} a₃` of its exit face `u = 0`, `‖v‖ = δ`.

The cubes of radii `2 ε` and `2 δ` lie in the two charts, on cubes of radii `ρ₁ > 2 ε` and
`ρ₂ > 2 δ` the stable and unstable sets of `q₁` and `q₂` are the coordinate planes, and near each of
the four points the stable or unstable set of the centre of its box lies in the corresponding
coordinate plane. These are the data of a twice-broken trajectory that the corner chart of glued
trajectories `IsMorseSmale.exists_homeomorph_closure_biUnion_splitGluingPairs_corner` takes. -/
theorem exists_morseBoxes_of_twiceBroken (hf : IsMorse 𝓘(ℝ, E) f) {p q₁ q₂ q₃ a₁ a₂ a₃ : M}
    (hpq₁ : p ≠ q₁) (hq₁q₂ : q₁ ≠ q₂) (hq₂q₃ : q₂ ≠ q₃)
    (ha₁ : a₁ ∈ hX.flow.unstableSet p ∩ hX.flow.stableSet q₁)
    (ha₂ : a₂ ∈ hX.flow.unstableSet q₁ ∩ hX.flow.stableSet q₂)
    (ha₃ : a₃ ∈ hX.flow.unstableSet q₂ ∩ hX.flow.stableSet q₃) :
    ∃ (φ₁ : MorseChart E f q₁) (φ₂ : MorseChart E f q₂) (ε δ ρ₁ ρ₂ T₁ T₂ T T₄ : ℝ)
      (y₁ y₂ y₃ y₄ : M),
      (∀ y ∈ φ₁.toChart.source, φ₁.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ₁.toChart y (X y)) =
        fun i ↦ -(φ₁.weight i * φ₁.coord (φ₁.toChart y) i)) ∧
      (∀ y ∈ φ₂.toChart.source, φ₂.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ₂.toChart y (X y)) =
        fun i ↦ -(φ₂.weight i * φ₂.coord (φ₂.toChart y) i)) ∧
      0 < ε ∧ 0 < δ ∧ 2 * ε < ρ₁ ∧ 2 * δ < ρ₂ ∧
      (∀ z, ‖z‖ ≤ 2 * ε → φ₁.coord.symm z ∈ φ₁.toChart.target) ∧
      (∀ z, ‖z‖ ≤ 2 * δ → φ₂.coord.symm z ∈ φ₂.toChart.target) ∧
      (∀ w ∈ φ₁.toChart.source, ‖φ₁.coord (φ₁.toChart w)‖ < ρ₁ →
        (w ∈ hX.flow.stableSet q₁ ↔ (φ₁.splitCoord (φ₁.coord (φ₁.toChart w))).snd = 0) ∧
        (w ∈ hX.flow.unstableSet q₁ ↔ (φ₁.splitCoord (φ₁.coord (φ₁.toChart w))).fst = 0)) ∧
      (∀ w ∈ φ₂.toChart.source, ‖φ₂.coord (φ₂.toChart w)‖ < ρ₂ →
        (w ∈ hX.flow.stableSet q₂ ↔ (φ₂.splitCoord (φ₂.coord (φ₂.toChart w))).snd = 0) ∧
        (w ∈ hX.flow.unstableSet q₂ ↔ (φ₂.splitCoord (φ₂.coord (φ₂.toChart w))).fst = 0)) ∧
      hX.flow T₁ a₁ = y₁ ∧ hX.flow T₂ a₂ = y₂ ∧ hX.flow T y₂ = y₃ ∧ hX.flow T₄ a₃ = y₄ ∧
      y₁ ∈ hX.flow.unstableSet p ∩ hX.flow.stableSet q₁ ∧ y₁ ∈ φ₁.toChart.source ∧
      (∀ᶠ w in 𝓝 y₁, w ∈ hX.flow.stableSet q₁ →
        (φ₁.splitCoord (φ₁.coord (φ₁.toChart w))).snd = 0) ∧
      ‖(WithLp.toLp 2 (φ₁.splitCoord (φ₁.coord (φ₁.toChart y₁))).fst :
        EuclideanSpace ℝ {i // φ₁.weight i = 1})‖ = ε ∧
      y₂ ∈ hX.flow.unstableSet q₁ ∩ hX.flow.stableSet q₂ ∧ y₂ ∈ φ₁.toChart.source ∧
      (∀ᶠ w in 𝓝 y₂, w ∈ hX.flow.unstableSet q₁ →
        (φ₁.splitCoord (φ₁.coord (φ₁.toChart w))).fst = 0) ∧
      ‖(WithLp.toLp 2 (φ₁.splitCoord (φ₁.coord (φ₁.toChart y₂))).snd :
        EuclideanSpace ℝ {i // ¬φ₁.weight i = 1})‖ = ε ∧
      y₃ ∈ φ₂.toChart.source ∧
      (∀ᶠ w in 𝓝 y₃, w ∈ hX.flow.stableSet q₂ →
        (φ₂.splitCoord (φ₂.coord (φ₂.toChart w))).snd = 0) ∧
      ‖(φ₂.splitCoord (φ₂.coord (φ₂.toChart y₃))).fst‖ = δ ∧
      y₄ ∈ hX.flow.unstableSet q₂ ∩ hX.flow.stableSet q₃ ∧ y₄ ∈ φ₂.toChart.source ∧
      (∀ᶠ w in 𝓝 y₄, w ∈ hX.flow.unstableSet q₂ →
        (φ₂.splitCoord (φ₂.coord (φ₂.toChart w))).fst = 0) ∧
      ‖(φ₂.splitCoord (φ₂.coord (φ₂.toChart y₄))).snd‖ = δ := by
  -- The first box, with round faces, at `q₁`, and the second box at `q₂`.
  obtain ⟨φ₁, ε, ρ₁, T₁, T₂, _, _, hφ₁, hε, hερ, hε₂, hloc₁, rfl, rfl, hy₁φ, hy₂φ, -, hy₁ε, -,
    hy₂ε, hy₁ρ, hy₂ρ⟩ := hX.exists_euclideanMorseBox_of_broken hf hpq₁ hq₁q₂ ha₁ ha₂
  obtain ⟨φ₂, δ, ρ₂, T₃, T₄, _, _, hφ₂, hδ, hδρ, hδ₂, hloc₂, rfl, rfl, hy₃φ, hy₄φ, hy₃s, hy₃δ,
    hy₄u, hy₄δ⟩ := hX.exists_morseBox_of_broken hf hq₁q₂ hq₂q₃ ha₂ ha₃
  -- The faces of the second box lie in the cube of radius `δ`.
  have hn₃ := φ₂.max_norm_fst_norm_snd_splitCoord (φ₂.coord (φ₂.toChart (hX.flow T₃ a₂)))
  rw [hy₃s, norm_zero, max_eq_left (norm_nonneg _), hy₃δ] at hn₃
  have hn₄ := φ₂.max_norm_fst_norm_snd_splitCoord (φ₂.coord (φ₂.toChart (hX.flow T₄ a₃)))
  rw [hy₄u, norm_zero, max_eq_right (norm_nonneg _), hy₄δ] at hn₄
  refine ⟨φ₁, φ₂, ε, δ, ρ₁, ρ₂, T₁, T₂, T₃ - T₂, T₄, _, _, _, _, hφ₁, hφ₂, hε, hδ, hερ, hδρ, hε₂,
    hδ₂, hloc₁, hloc₂, rfl, rfl, by rw [← Flow.map_add, sub_add_cancel], rfl,
    hX.flow.isInvariant_unstableSet_inter_stableSet p q₁ T₁ ha₁, hy₁φ,
    (hX.eventually_mem_coordPlanes_of_norm_coord_lt φ₁ hloc₁ hy₁φ (by linarith)).mono
      fun _ h ↦ h.1, hy₁ε,
    hX.flow.isInvariant_unstableSet_inter_stableSet q₁ q₂ T₂ ha₂, hy₂φ,
    (hX.eventually_mem_coordPlanes_of_norm_coord_lt φ₁ hloc₁ hy₂φ (by linarith)).mono
      fun _ h ↦ h.2, hy₂ε, hy₃φ,
    (hX.eventually_mem_coordPlanes_of_norm_coord_lt φ₂ hloc₂ hy₃φ (by linarith)).mono
      fun _ h ↦ h.1, hy₃δ,
    hX.flow.isInvariant_unstableSet_inter_stableSet q₂ q₃ T₄ ha₃, hy₄φ,
    (hX.eventually_mem_coordPlanes_of_norm_coord_lt φ₂ hloc₂ hy₄φ (by linarith)).mono
      fun _ h ↦ h.2, hy₄δ⟩

end IsAdaptedPseudoGradient

end TauCeti
