/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.MFDeriv.Curve
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import TauCeti.Geometry.Manifold.IsManifold.Basic

/-!
# Velocity lifts of manifold-valued curves

A curve and its velocity determine a curve in the tangent bundle. On a set `s` satisfying
`UniqueDiffOn 𝕜 s`, regularity of this lift characterizes the next order of differentiability of
the original differentiable curve. A regular lift by prescribed velocities suffices on any set.

The argument uses only a `C¹` atlas, even at smooth and analytic orders. Regularity above
the order of the atlas is understood in the preferred charts in the definition of
`ContMDiffWithinAt`. No change of charts of that higher order is needed.

## Main results

* `TauCeti.Manifold.curveVelocityLiftWithin` and `TauCeti.Manifold.curveVelocityLift`: the
  corresponding curves in the tangent bundle, together with their projection and fibre formulas.
  By `Filter.EventuallyEq.curveVelocityLiftWithin_eq`, the velocity lift within `s` at `t`
  depends only on the germ of the curve within `s` at `t` and on its value at `t`, and by
  `TauCeti.Manifold.curveVelocityLiftWithin_congr_set` only on the germ of `s` at `t`. In
  particular one-sided velocity lifts can be computed within closed intervals,
  `TauCeti.Manifold.curveVelocityLiftWithin_Icc_eq_Ici` and
  `TauCeti.Manifold.curveVelocityLiftWithin_Icc_eq_Iic`.
* `TauCeti.Manifold.tangentMap_curveVelocityLiftWithin`: tangent maps carry velocity lifts to
  velocity lifts, with `TauCeti.Manifold.tangentMap_curveVelocityLift` as its unrestricted form.
* `TauCeti.Manifold.eq_curveVelocityLiftWithin_of_hasMFDerivWithinAt`: a curve in the tangent
  bundle whose velocity projects to the curve itself is the velocity lift of its base curve, as
  along integral curves of second-order vector fields, with
  `TauCeti.Manifold.eq_curveVelocityLift_of_hasMFDerivAt` as its unrestricted form.
* `ContMDiffOn.contMDiffOn_curveVelocityLiftWithin`: the within-domain velocity lift of a
  `C^(m + 1)` curve is `C^m` on a unique-differentiability domain, and
  `ContMDiffOn.continuousOn_curveVelocityLiftWithin` is its continuous case, with open-domain and
  unrestricted forms for `curveVelocityLift`.
* `ContMDiffWithinAt.contMDiffWithinAt_curveVelocityLiftWithin` and
  `ContMDiffAt.contMDiffAt_curveVelocityLift`: regularity of the velocity lift at a parameter.
* `ContMDiffWithinAt.succ_of_eventually_hasMFDerivWithinAt`: a curve is `C^(n + 1)`
  where a lift by locally prescribed velocities is `C^n`.
* `UniqueDiffOn.contMDiffOn_succ_iff_contMDiffOn_curveVelocityLiftWithin`: under
  `UniqueDiffOn 𝕜 s`, a curve is `C^(n + 1)` on `s` exactly when it is differentiable there
  with `C^n` velocity lift. Only the implication from curve to lift needs uniqueness.
* `TauCeti.Manifold.extChartAt_tangent_curveVelocityLift`: the velocity lift of a curve has
  coordinates `(ψ ∘ c, (ψ ∘ c)')` in a tangent-bundle chart.
* `TauCeti.Manifold.curveVelocityLift_mem_extChartAt_tangent_source`: the velocity lift of a curve
  through the source of an extended chart lies in the source of the tangent-bundle chart over it.
* `TauCeti.Manifold.curveVelocityLift_eq_of_mdifferentiableAt_if_le`: two real curves meeting at
  `c`, whose concatenation at `c` is differentiable there, have the same velocity at `c`.
* `TauCeti.Manifold.curveVelocity_cast_eq_of_curveVelocityLift_eq`: equality of the velocity
  lifts at `0` and `1` gives endpoint matching of the velocities.
* `TauCeti.Manifold.curveVelocityLift_add_smul_zero`: the velocity lift at `0` of the affine line
  `t ↦ p + t • v` in a normed space is `v` at `p`.
-/

public section

open scoped ContDiff Manifold Topology

noncomputable section

namespace TauCeti.Manifold

open Bundle

variable
  {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {γ : 𝕜 → M} {s : Set 𝕜} {t : 𝕜}

variable (I) in
/-- **The velocity lift** of a curve to the tangent bundle: the curve `t ↦ (γ t, γ' t)`, with the
velocity taken within the parameter set `s`. It inherits the junk values of
`TauCeti.Manifold.curveVelocityWithin` where `γ` is not differentiable within `s`. -/
def curveVelocityLiftWithin (γ : 𝕜 → M) (s : Set 𝕜) (t : 𝕜) : TangentBundle I M :=
  TotalSpace.mk' E (γ t) (curveVelocityWithin I γ s t)

variable (I) in
/-- The velocity lift of a curve, with unrestricted velocity. This is the `s = Set.univ` case of
`TauCeti.Manifold.curveVelocityLiftWithin`. -/
def curveVelocityLift (γ : 𝕜 → M) : 𝕜 → TangentBundle I M :=
  curveVelocityLiftWithin I γ Set.univ

/-- The defining formula for the velocity lift. -/
theorem curveVelocityLiftWithin_apply (γ : 𝕜 → M) (s : Set 𝕜) (t : 𝕜) :
    curveVelocityLiftWithin I γ s t =
      TotalSpace.mk' E (γ t) (curveVelocityWithin I γ s t) := (rfl)

/-- The defining formula for the unrestricted velocity lift. -/
theorem curveVelocityLift_apply (γ : 𝕜 → M) (t : 𝕜) :
    curveVelocityLift I γ t = TotalSpace.mk' E (γ t) (curveVelocity I γ t) := by
  rw [curveVelocityLift, curveVelocityLiftWithin_apply, curveVelocityWithin_univ]

/-- The velocity lift taken within the whole parameter space is the unrestricted lift. -/
@[simp]
theorem curveVelocityLiftWithin_univ (γ : 𝕜 → M) :
    curveVelocityLiftWithin I γ Set.univ = curveVelocityLift I γ := (rfl)

/-- The velocity lift lies over the curve. -/
@[simp]
theorem curveVelocityLiftWithin_proj (γ : 𝕜 → M) (s : Set 𝕜) (t : 𝕜) :
    (curveVelocityLiftWithin I γ s t).proj = γ t := (rfl)

/-- The fibre component of the velocity lift is the velocity of the curve. -/
@[simp]
theorem curveVelocityLiftWithin_snd (γ : 𝕜 → M) (s : Set 𝕜) (t : 𝕜) :
    (curveVelocityLiftWithin I γ s t).snd = curveVelocityWithin I γ s t := (rfl)

/-- The unrestricted velocity lift lies over the curve. -/
@[simp]
theorem curveVelocityLift_proj (γ : 𝕜 → M) (t : 𝕜) :
    (curveVelocityLift I γ t).proj = γ t := (rfl)

/-- The fibre component of the unrestricted velocity lift is the velocity of the curve. -/
@[simp]
theorem curveVelocityLift_snd (γ : 𝕜 → M) (t : 𝕜) :
    (curveVelocityLift I γ t).snd = curveVelocity I γ t := by
  rw [curveVelocityLift_apply]

/-- On a parameter set which is a neighbourhood of `t`, the restricted velocity lift is the
unrestricted one. -/
theorem curveVelocityLiftWithin_of_mem_nhds (hs : s ∈ 𝓝 t) :
    curveVelocityLiftWithin I γ s t = curveVelocityLift I γ t := by
  rw [curveVelocityLiftWithin_apply, curveVelocityLift_apply, curveVelocityWithin_of_mem_nhds hs]

/-- The velocity lift of a constant curve within any parameter set is the zero vector at its
value. -/
@[simp]
theorem curveVelocityLiftWithin_const (x : M) :
    curveVelocityLiftWithin I (fun _ : 𝕜 ↦ x) s t = TotalSpace.mk' E x (0 : TangentSpace I x) := by
  rw [curveVelocityLiftWithin_apply, curveVelocityWithin_const]

/-- The velocity lift of a constant curve is the zero vector at its value. This is the
unrestricted case of `TauCeti.Manifold.curveVelocityLiftWithin_const`. -/
@[simp]
theorem curveVelocityLift_const (x : M) :
    curveVelocityLift I (fun _ : 𝕜 ↦ x) t = TotalSpace.mk' E x (0 : TangentSpace I x) :=
  curveVelocityLiftWithin_const x

/-- The velocity lift at time `0` of the affine line `t ↦ p + t • v` in a normed space is the
vector `v` at the point `p`. -/
theorem curveVelocityLift_add_smul_zero (p v : E) :
    curveVelocityLift 𝓘(𝕜, E) (fun t : 𝕜 ↦ p + t • v) 0 =
      TotalSpace.mk' E p (v : TangentSpace 𝓘(𝕜, E) p) := by
  have h : HasDerivAt (fun t : 𝕜 ↦ p + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : 𝕜)).smul_const v).const_add p
  have hp : p = p + (0 : 𝕜) • v := by rw [zero_smul, add_zero]
  rw [curveVelocityLift_apply, curveVelocity_eq_deriv, h.deriv]
  exact TotalSpace.ext hp.symm (TauCeti.heq_tangentSpaceCast (I := 𝓘(𝕜, E)) hp v)

/-- Velocity matching at any two parameter values from equality of their velocity lifts. -/
theorem curveVelocity_cast_eq_of_curveVelocityLift_eq {s t : 𝕜} (h : γ t = γ s)
    (hvel : curveVelocityLift I γ s = curveVelocityLift I γ t) :
    h ▸ curveVelocity I γ t = curveVelocity I γ s := by
  have h' : (TotalSpace.mk' E (γ s) (curveVelocity I γ s) : TangentBundle I M) =
      TotalSpace.mk' E (γ t) (curveVelocity I γ t) := by
    rw [← curveVelocityLift_apply (I := I) γ s, ← curveVelocityLift_apply (I := I) γ t]
    exact hvel
  exact eq_of_heq (rec_heq_of_heq h (TotalSpace.ext_iff.mp h').2.symm)

/-- Two curves which agree within `s` near `t`, and at `t`, have the same velocity lift within
`s` at `t`. No differentiability is assumed; the velocities are compared as points of the tangent
bundle, since the two curves pass through `t` at propositionally equal points. -/
theorem _root_.Filter.EventuallyEq.curveVelocityLiftWithin_eq {δ : 𝕜 → M}
    (h : γ =ᶠ[𝓝[s] t] δ) (ht : γ t = δ t) :
    curveVelocityLiftWithin I γ s t = curveVelocityLiftWithin I δ s t := by
  have hv : curveVelocityWithin I γ s t =
      tangentSpaceCast I (δ t) (γ t) (curveVelocityWithin I δ s t) := by
    -- The cast is the identity on the model space.
    exact h.curveVelocityWithin_eq (I := I) ht
  refine TotalSpace.ext ht ?_
  rw [curveVelocityLiftWithin_snd, curveVelocityLiftWithin_snd, hv]
  exact TauCeti.heq_tangentSpaceCast ht.symm _

/-- The velocity lift within a set only depends on the germ of the set at the parameter. -/
theorem curveVelocityLiftWithin_congr_set {u : Set 𝕜} (h : s =ᶠ[𝓝 t] u) :
    curveVelocityLiftWithin I γ s t = curveVelocityLiftWithin I γ u t := by
  rw [curveVelocityLiftWithin_apply, curveVelocityLiftWithin_apply,
    curveVelocityWithin_congr_set h]

variable
  {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners 𝕜 G H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {f : M → N} {u : Set 𝕜}

/-- Applying the tangent map of a curve to the canonical unit tangent vector of its parameter
space gives its velocity lift. -/
theorem tangentMapWithin_unit_eq_curveVelocityLiftWithin {u : Set 𝕜} (t : 𝕜) :
    tangentMapWithin 𝓘(𝕜, 𝕜) I γ u
        (TotalSpace.mk' 𝕜 t ((NormedSpace.fromTangentSpace (𝕜 := 𝕜) t).symm 1)) =
      curveVelocityLiftWithin I γ u t := by
  rw [curveVelocityLiftWithin_apply, curveVelocityWithin_apply]
  ext <;> simp only [tangentMapWithin_proj, tangentMapWithin_snd, heq_eq_eq]
  rw [NormedSpace.fromTangentSpace_symm_apply]

/-- Tangent maps carry the velocity lift within a parameter set to the velocity lift of the
image curve. This is the tangent-bundle form of the within-domain chain rule. -/
theorem tangentMap_curveVelocityLiftWithin
    (hf : MDifferentiableAt I J f (γ t))
    (hγ : MDifferentiableWithinAt 𝓘(𝕜, 𝕜) I γ u t) :
    tangentMap I J f (curveVelocityLiftWithin I γ u t) =
      curveVelocityLiftWithin J (f ∘ γ) u t := by
  by_cases hu : UniqueMDiffWithinAt 𝓘(𝕜, 𝕜) u t
  · rw [← tangentMapWithin_unit_eq_curveVelocityLiftWithin,
      ← tangentMapWithin_unit_eq_curveVelocityLiftWithin, ← tangentMapWithin_univ,
      ← tangentMapWithin_comp_at _ hf.mdifferentiableWithinAt hγ
        (fun _ _ ↦ Set.mem_univ _) hu]
  · -- Without unique derivatives both velocities are the junk value `0`.
    have hu' : ¬ UniqueDiffWithinAt 𝕜 u t := fun h ↦ hu h.uniqueMDiffWithinAt
    rw [curveVelocityLiftWithin_apply, curveVelocityLiftWithin_apply,
      curveVelocityWithin_eq_zero_of_not_uniqueDiffWithinAt hu',
      curveVelocityWithin_eq_zero_of_not_uniqueDiffWithinAt hu']
    exact TotalSpace.ext rfl (heq_of_eq (map_zero _))

/-- Tangent maps carry the unrestricted velocity lift of a differentiable curve to the velocity
lift of its image. -/
theorem tangentMap_curveVelocityLift
    (hf : MDifferentiableAt I J f (γ t))
    (hγ : MDifferentiableAt 𝓘(𝕜, 𝕜) I γ t) :
    tangentMap I J f (curveVelocityLift I γ t) =
      curveVelocityLift J (f ∘ γ) t := by
  simpa only [curveVelocityLiftWithin_univ] using
    tangentMap_curveVelocityLiftWithin (u := Set.univ) hf hγ.mdifferentiableWithinAt

section IsManifold

variable [IsManifold I 1 M]

/-- **A curve in `TM` over the velocity of its base curve is a velocity lift.** If the velocity `w`
of a curve `z` in the tangent bundle at `t`, within a parameter set `s` with unique derivatives at
`t`, projects under the derivative of the bundle projection to the point `z t` itself, then `z t`
is the velocity within `s` of the base curve `r ↦ (z r).proj` at `t`. This holds along every
integral curve of a second-order vector field on `TM`. -/
theorem eq_curveVelocityLiftWithin_of_hasMFDerivWithinAt {z : 𝕜 → TangentBundle I M} {s : Set 𝕜}
    {t : 𝕜} {w : TangentSpace I.tangent (z t)} (hs : UniqueDiffWithinAt 𝕜 s t)
    (hz : HasMFDerivWithinAt 𝓘(𝕜, 𝕜) I.tangent z s t ((1 : 𝕜 →L[𝕜] 𝕜).smulRight w))
    (hw : mfderiv I.tangent I (π E (TangentSpace I)) (z t) w = (z t).snd) :
    z t = curveVelocityLiftWithin I (fun r ↦ (z r).proj) s t := by
  have hvel : curveVelocityWithin I (fun r ↦ (z r).proj) s t = (z t).snd := by
    refine (curveVelocityWithin_map (f := π E (TangentSpace I))
      ((contMDiff_proj (TangentSpace I) (z t)).mdifferentiableAt (n := 1) one_ne_zero)
      hs hz.mdifferentiableWithinAt).trans ?_
    rw [curveVelocityWithin_eq_of_hasMFDerivWithinAt hz hs, hw]
  rw [curveVelocityLiftWithin_apply, hvel]

/-- The all-time case of `TauCeti.Manifold.eq_curveVelocityLiftWithin_of_hasMFDerivWithinAt`: a
curve in `TM` whose velocity at `t` projects to `z t` is the velocity lift of its base curve at
`t`. -/
theorem eq_curveVelocityLift_of_hasMFDerivAt {z : 𝕜 → TangentBundle I M} {t : 𝕜}
    {w : TangentSpace I.tangent (z t)}
    (hz : HasMFDerivAt 𝓘(𝕜, 𝕜) I.tangent z t ((1 : 𝕜 →L[𝕜] 𝕜).smulRight w))
    (hw : mfderiv I.tangent I (π E (TangentSpace I)) (z t) w = (z t).snd) :
    z t = curveVelocityLift I (fun s ↦ (z s).proj) t := by
  rw [← curveVelocityLiftWithin_univ]
  exact eq_curveVelocityLiftWithin_of_hasMFDerivWithinAt uniqueDiffWithinAt_univ
    hz.hasMFDerivWithinAt hw

/-- The within-domain velocity lift of a curve that is `C^n` within a set with unique
manifold derivatives is `C^m` there when `m + 1 ≤ n`. -/
theorem _root_.ContMDiffWithinAt.contMDiffWithinAt_curveVelocityLiftWithin
    {m n : ℕ∞ω} {u : Set 𝕜}
    (hγ : ContMDiffWithinAt 𝓘(𝕜, 𝕜) I n γ u t) (ht : t ∈ u) (hmn : m + 1 ≤ n)
    (hu : UniqueMDiffOn 𝓘(𝕜, 𝕜) u) :
    ContMDiffWithinAt 𝓘(𝕜, 𝕜) I.tangent m (curveVelocityLiftWithin I γ u) u t := by
  let ι : 𝕜 → TangentBundle 𝓘(𝕜, 𝕜) 𝕜 := fun r ↦
    TotalSpace.mk' 𝕜 r ((NormedSpace.fromTangentSpace (𝕜 := 𝕜) r).symm 1)
  have hι : ContMDiffAt 𝓘(𝕜, 𝕜) 𝓘(𝕜, 𝕜).tangent m ι t := by
    simp only [ι, NormedSpace.fromTangentSpace_symm_apply]
    exact contMDiffAt_vectorSpace_iff_contDiffAt.2 contDiffAt_const
  have hcomp := (hγ.contMDiffWithinAt_tangentMapWithin (x₀ := ι t) ht hmn hu).comp t
    hι.contMDiffWithinAt (fun _ hr ↦ hr)
  exact hcomp.congr (fun r _ ↦
    (tangentMapWithin_unit_eq_curveVelocityLiftWithin (I := I) (u := u) r).symm)
    (tangentMapWithin_unit_eq_curveVelocityLiftWithin (I := I) (u := u) t).symm

/-- The within-domain velocity lift of a `C^n` curve is `C^m` on a domain with unique manifold
derivatives, when `m + 1 ≤ n`. -/
theorem _root_.ContMDiffOn.contMDiffOn_curveVelocityLiftWithin {m n : ℕ∞ω} {u : Set 𝕜}
    (hγ : ContMDiffOn 𝓘(𝕜, 𝕜) I n γ u) (hmn : m + 1 ≤ n)
    (hu : UniqueMDiffOn 𝓘(𝕜, 𝕜) u) :
    ContMDiffOn 𝓘(𝕜, 𝕜) I.tangent m (curveVelocityLiftWithin I γ u) u :=
  fun t ht ↦ (hγ t ht).contMDiffWithinAt_curveVelocityLiftWithin ht hmn hu

/-- The velocity lift of a curve that is `C^n` at a parameter is `C^m` there when
`m + 1 ≤ n`. -/
theorem _root_.ContMDiffAt.contMDiffAt_curveVelocityLift {m n : ℕ∞ω}
    (hγ : ContMDiffAt 𝓘(𝕜, 𝕜) I n γ t) (hmn : m + 1 ≤ n) :
    ContMDiffAt 𝓘(𝕜, 𝕜) I.tangent m (curveVelocityLift I γ) t := by
  simpa only [contMDiffWithinAt_univ, curveVelocityLiftWithin_univ] using
    hγ.contMDiffWithinAt.contMDiffWithinAt_curveVelocityLiftWithin (Set.mem_univ t) hmn
      uniqueMDiffOn_univ

/-- The velocity lift of a `C^n` curve is `C^m` when `m + 1 ≤ n`. -/
theorem _root_.ContMDiff.contMDiff_curveVelocityLift {m n : ℕ∞ω}
    (hγ : ContMDiff 𝓘(𝕜, 𝕜) I n γ) (hmn : m + 1 ≤ n) :
    ContMDiff 𝓘(𝕜, 𝕜) I.tangent m (curveVelocityLift I γ) :=
  fun _ ↦ hγ.contMDiffAt.contMDiffAt_curveVelocityLift hmn

/-- The within-domain velocity lift of a `C¹` curve is continuous on a domain with unique
manifold derivatives. -/
theorem _root_.ContMDiffOn.continuousOn_curveVelocityLiftWithin {u : Set 𝕜}
    (hγ : ContMDiffOn 𝓘(𝕜, 𝕜) I 1 γ u)
    (hu : UniqueMDiffOn 𝓘(𝕜, 𝕜) u) :
    ContinuousOn (curveVelocityLiftWithin I γ u) u :=
  (hγ.contMDiffOn_curveVelocityLiftWithin (m := 0) (by simp) hu).continuousOn

/-- The velocity lift of a `C¹` curve is continuous on an open parameter set. The openness
ensures that the unrestricted velocity in `curveVelocityLift` agrees with the derivative within
the parameter set. -/
theorem _root_.ContMDiffOn.continuousOn_curveVelocityLift {u : Set 𝕜}
    (hγ : ContMDiffOn 𝓘(𝕜, 𝕜) I 1 γ u) (hu : IsOpen u) :
    ContinuousOn (curveVelocityLift I γ) u := by
  refine (ContMDiffOn.continuousOn_curveVelocityLiftWithin hγ hu.uniqueMDiffOn).congr
    fun t ht ↦ ?_
  rw [curveVelocityLiftWithin_apply, curveVelocityLift_apply,
    curveVelocityWithin_of_mem_nhds (hu.mem_nhds ht)]

/-- The unrestricted case of `ContMDiffOn.continuousOn_curveVelocityLift`. -/
theorem _root_.ContMDiff.continuous_curveVelocityLift
    (hγ : ContMDiff 𝓘(𝕜, 𝕜) I 1 γ) : Continuous (curveVelocityLift I γ) := by
  rw [← continuousOn_univ, ← curveVelocityLiftWithin_univ]
  exact ContMDiffOn.continuousOn_curveVelocityLiftWithin hγ.contMDiffOn uniqueMDiffOn_univ

open Filter in
/-- A curve is `C^(n + 1)` within `s` at `t` if a lift by prescribed velocities is `C^n` there.
Only velocities at `t` and nearby parameters in `s` must be derivatives within `s`. They need
not be unique, and `t` need not belong to `s`. -/
theorem _root_.ContMDiffWithinAt.succ_of_eventually_hasMFDerivWithinAt {n : ℕ∞ω}
    {V : ∀ t, TangentSpace I (γ t)}
    (hlift : ContMDiffWithinAt 𝓘(𝕜, 𝕜) I.tangent n
      (fun t ↦ (⟨γ t, V t⟩ : TangentBundle I M)) s t)
    (hγ : ∀ᶠ r in 𝓝[insert t s] t,
      HasMFDerivWithinAt 𝓘(𝕜, 𝕜) I γ s r ((1 : 𝕜 →L[𝕜] 𝕜).smulRight (V r))) :
    ContMDiffWithinAt 𝓘(𝕜, 𝕜) I (n + 1) γ s t := by
  obtain ⟨hbase, hfibre⟩ := Bundle.contMDiffWithinAt_totalSpace_iff.mp hlift
  -- At smooth and analytic orders adding one leaves the order unchanged.
  by_cases hn : n = ∞ ∨ n = ω
  · rcases hn with rfl | rfl <;> exact hbase
  have hc : ContinuousWithinAt γ s t := hbase.continuousWithinAt
  rw [contMDiffWithinAt_iff_target]
  refine ⟨hc, contMDiffWithinAt_iff_contDiffWithinAt.mpr ?_⟩
  -- The fibre component gives a derivative of the curve in the chart at γ t.
  let v := fun r ↦ tangentCoordChange I (γ r) (γ t) (γ r) (V r)
  have hv : ContDiffWithinAt 𝕜 n v s t := by
    simpa only [v, TangentBundle.trivializationAt_snd_eq_tangentCoordChange]
      using hfibre.contDiffWithinAt
  have hd : ∀ᶠ r in 𝓝[insert t s] t, HasDerivWithinAt (extChartAt I (γ t) ∘ γ) (v r) s r := by
    filter_upwards [hγ, hc.insert.preimage_mem_nhdsWithin
      (extChartAt_source_mem_nhds (I := I) _)] with r hr hsrc
    exact hr.hasDerivWithinAt_extChartAt_comp hsrc
  rw [contDiffWithinAt_succ_iff_hasFDerivWithinAt' (mt Or.inl hn)]
  exact ⟨_, inter_mem self_mem_nhdsWithin hd, Set.inter_subset_left,
    fun h ↦ (hn (.inr h)).elim, fun r ↦ (1 : 𝕜 →L[𝕜] 𝕜).smulRight (v r),
    fun r hr ↦ hasDerivWithinAt_iff_hasFDerivWithinAt.mp hr.2, contDiffWithinAt_const.smulRight hv⟩

/-- **A curve gains one derivative over its velocity lift.** A differentiable curve whose
velocity lift within a parameter set is `C^n` there is `C^(n + 1)` there. -/
theorem _root_.MDifferentiableOn.contMDiffOn_succ_of_contMDiffOn_curveVelocityLiftWithin {n : ℕ∞ω}
    (hγ : MDifferentiableOn 𝓘(𝕜, 𝕜) I γ s)
    (hlift : ContMDiffOn 𝓘(𝕜, 𝕜) I.tangent n (curveVelocityLiftWithin I γ s) s) :
    ContMDiffOn 𝓘(𝕜, 𝕜) I (n + 1) γ s :=
  fun t ht ↦ (hlift t ht).succ_of_eventually_hasMFDerivWithinAt (by
    rw [Set.insert_eq_of_mem ht]
    exact eventually_nhdsWithin_of_forall fun r hr ↦
      hasMFDerivWithinAt_curveVelocityWithin (hγ r hr))

/-- **Regularity of a curve through its velocity lift.** On a parameter set with unique
derivatives, a curve is `C^(n + 1)` exactly when it is differentiable and its velocity lift is
`C^n`. -/
theorem _root_.UniqueDiffOn.contMDiffOn_succ_iff_contMDiffOn_curveVelocityLiftWithin {n : ℕ∞ω}
    (hs : UniqueDiffOn 𝕜 s) :
    ContMDiffOn 𝓘(𝕜, 𝕜) I (n + 1) γ s ↔
      MDifferentiableOn 𝓘(𝕜, 𝕜) I γ s ∧
        ContMDiffOn 𝓘(𝕜, 𝕜) I.tangent n (curveVelocityLiftWithin I γ s) s :=
  ⟨fun hγ ↦ ⟨hγ.mdifferentiableOn (by simp),
      hγ.contMDiffOn_curveVelocityLiftWithin le_rfl hs.uniqueMDiffOn⟩,
    fun h ↦ h.1.contMDiffOn_succ_of_contMDiffOn_curveVelocityLiftWithin h.2⟩

/-- **The velocity lift in a tangent-bundle chart.** A curve `c` differentiable at `t`, with `c t`
in the source of the extended chart `ψ` at `w₀.proj`, has velocity lift with coordinates
`(ψ (c t), (ψ ∘ c)'(t))` in the tangent-bundle chart at `w₀`. -/
theorem extChartAt_tangent_curveVelocityLift {c : 𝕜 → M} {t : 𝕜}
    (hc : MDifferentiableAt 𝓘(𝕜, 𝕜) I c t) (w₀ : TangentBundle I M)
    (hsrc : c t ∈ (extChartAt I w₀.proj).source) :
    extChartAt I.tangent w₀ (curveVelocityLift I c t) =
      (extChartAt I w₀.proj (c t), deriv (extChartAt I w₀.proj ∘ c) t) := by
  rw [((hasMFDerivAt_curveVelocity hc).hasDerivAt_extChartAt_comp hsrc).deriv]
  refine Prod.ext ?_ ?_
  · simp only [extChartAt_coe, Function.comp_apply, modelWithCorners_prod_coe, Prod.map_fst,
      TangentBundle.coe_chartAt_fst, curveVelocityLift_proj]
  · simp only [extChartAt_coe, Function.comp_apply, modelWithCorners_prod_coe, Prod.map_snd,
      modelWithCornersSelf_coe, id_eq, TangentBundle.coe_chartAt_snd, curveVelocityLift_proj,
      curveVelocityLift_snd]

/-- The velocity lift of a curve `c` at `t`, with `c t` in the source of the extended chart at
`w₀.proj`, lies in the source of the tangent-bundle chart at `w₀`. -/
theorem curveVelocityLift_mem_extChartAt_tangent_source {c : 𝕜 → M} {t : 𝕜}
    (w₀ : TangentBundle I M) (hc : c t ∈ (extChartAt I w₀.proj).source) :
    curveVelocityLift I c t ∈ (extChartAt I.tangent w₀).source := by
  simpa [extChartAt_source, curveVelocityLift_proj] using hc

end IsManifold

end TauCeti.Manifold

namespace TauCeti.Manifold

open Set

variable {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace N] [ChartedSpace H N]
  {γ : ℝ → N}

/-- The right velocity lift at `t < b` can be computed within `[t, b]`. -/
theorem curveVelocityLiftWithin_Icc_eq_Ici (γ : ℝ → N) {t b : ℝ} (htb : t < b) :
    curveVelocityLiftWithin I γ (Icc t b) t = curveVelocityLiftWithin I γ (Ici t) t :=
  curveVelocityLiftWithin_congr_set <| by
    filter_upwards [Iio_mem_nhds htb] with s hs using
      ⟨fun h ↦ h.1, fun h ↦ ⟨h, (mem_Iio.1 hs).le⟩⟩

/-- The left velocity lift at `t > a` can be computed within `[a, t]`. -/
theorem curveVelocityLiftWithin_Icc_eq_Iic (γ : ℝ → N) {a t : ℝ} (hat : a < t) :
    curveVelocityLiftWithin I γ (Icc a t) t = curveVelocityLiftWithin I γ (Iic t) t :=
  curveVelocityLiftWithin_congr_set <| by
    filter_upwards [Ioi_mem_nhds hat] with s hs using
      ⟨fun h ↦ h.2, fun h ↦ ⟨(mem_Ioi.1 hs).le, h⟩⟩

/-- **Velocities at a differentiable junction.** Let `δ` and `γ` be real curves which meet at the
parameter `c` and are differentiable there. If the curve which follows `δ` up to `c` and `γ`
after `c` is differentiable at `c`, then `δ` and `γ` have the same velocity at `c`: their
velocity lifts at `c` are the same point of the tangent bundle. -/
theorem curveVelocityLift_eq_of_mdifferentiableAt_if_le {δ : ℝ → N} {c : ℝ}
    (hjoin : δ c = γ c) (hδ : MDifferentiableAt 𝓘(ℝ, ℝ) I δ c)
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ c)
    (hη : MDifferentiableAt 𝓘(ℝ, ℝ) I (fun t ↦ if t ≤ c then δ t else γ t) c) :
    curveVelocityLift I δ c = curveVelocityLift I γ c := by
  set η : ℝ → N := fun t ↦ if t ≤ c then δ t else γ t
  have hηc : η c = δ c := ite_eq_left le_rfl
  have hL : η =ᶠ[𝓝[Iic c] c] δ := eventually_nhdsWithin_of_forall fun _ ht ↦ ite_eq_left ht
  have hR : η =ᶠ[𝓝[Ici c] c] γ := eventually_nhdsWithin_of_forall fun t ht ↦ by
    rcases (mem_Ici.1 ht).eq_or_lt with rfl | hlt
    · exact hηc.trans hjoin
    · exact ite_eq_right hlt.not_ge
  have hlift {β : ℝ → N} {u : Set ℝ} (hβ : MDifferentiableAt 𝓘(ℝ, ℝ) I β c)
      (hu : UniqueDiffWithinAt ℝ u c) :
      curveVelocityLiftWithin I β u c = curveVelocityLift I β c := by
    rw [curveVelocityLiftWithin_apply, curveVelocityLift_apply,
      curveVelocityWithin_subset (subset_univ u) hu hβ.mdifferentiableWithinAt,
      curveVelocityWithin_univ]
  calc curveVelocityLift I δ c = curveVelocityLiftWithin I δ (Iic c) c :=
        (hlift hδ (uniqueDiffWithinAt_Iic c)).symm
    _ = curveVelocityLiftWithin I η (Iic c) c := (hL.curveVelocityLiftWithin_eq hηc).symm
    _ = curveVelocityLiftWithin I η (Ici c) c := by
        rw [hlift hη (uniqueDiffWithinAt_Iic c), hlift hη (uniqueDiffWithinAt_Ici c)]
    _ = curveVelocityLiftWithin I γ (Ici c) c := hR.curveVelocityLiftWithin_eq (hηc.trans hjoin)
    _ = curveVelocityLift I γ c := hlift hγ (uniqueDiffWithinAt_Ici c)

end TauCeti.Manifold
