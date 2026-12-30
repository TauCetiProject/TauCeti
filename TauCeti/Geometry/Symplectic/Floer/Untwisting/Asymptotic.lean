/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Diffeomorph.Tangent.Basic
public import TauCeti.Geometry.Manifold.Flow.TimeDependent.Path
public import TauCeti.Geometry.Symplectic.Floer.Untwisting.Basic
public import TauCeti.Topology.Homotopy.CylinderLoops

/-!
# Asymptotics under untwisting by the Hamiltonian flow

Let `X` be a jointly `C¹` time-dependent vector field on a boundaryless manifold `M` whose
suspension is complete, and `φ_{r, t} = timeDependentFlowOf X r t` its flow. Moving a map
`v : ℝ × ℝ → M` by the flow gives

`w(s, t) = φ_{r, t} (v(s, t))`,

which, for the Hamiltonian vector fields of a Hamiltonian `H`, turns solutions of the unperturbed
Cauchy–Riemann equation with the seam `v(s, t + 1) = ψ⁻¹ (v(s, t))`, for the time-one map `ψ`,
into Floer cylinders of `H` (`TauCeti.Geometry.Symplectic.Floer.Untwisting.Basic`). This file
transports the behaviour at the ends `s → ±∞` along this dictionary, in both directions.

* **Loops.** Moving paths `[0, 1] → M` by the flow, `γ ↦ (t ↦ φ_{r, t} (γ t))`, is a homeomorphism
  of `C(I, M)` for the compact-open topology (`TauCeti.timeDependentFlowPathHomeomorph`, in
  `TauCeti.Geometry.Manifold.Flow.TimeDependent.Path`). The paths `t ↦ w(s, t)` are the images of
  the paths `t ↦ v(s, t)` (`TauCeti.cylinderLoops_timeDependentFlowOf`), so along any filter, such
  as `s → ±∞`, the paths of `w` converge to the image of `γ` exactly when those of `v` converge to
  `γ` (`TauCeti.tendsto_cylinderLoops_timeDependentFlowOf_iff`).
* **Fixed points and orbits.** The constant path at the point `x r` of a `1`-periodic solution `x`
  is carried to the loop of `x` itself
  (`TauCeti.timeDependentFlowPathHomeomorph_const_eq_orbitLoop`, in the same file). So the paths
  of `v` converge to the constant path at a fixed point of the return map exactly when the loops of
  `w` converge to the loop of the corresponding periodic orbit
  (`TauCeti.tendsto_cylinderLoops_timeDependentFlowOf_orbitLoop_iff`): the asymptotic generators
  of the seamed equation are those of the Hamiltonian one.
* **Closed loops.** For a `1`-periodic Hamiltonian and the flow from any base time, `w` is
  `1`-periodic in `t` exactly when `v` satisfies the seam condition
  (`TauCeti.SmoothTwoForm.forall_timeDependentFlowOf_add_one_eq_iff`). In particular the paths
  of `w` then close up, `w(s, 0) = w(s, 1)`. Together with the
  convergence of its loops at both ends, this is what `TauCeti.cylinderLoopHomotopy` asks of `w`
  to sweep out a free homotopy between the loops of its two asymptotic orbits, and so to have a
  class relative to caps of these orbits.
* **Derivatives.** For the Hamiltonian vector fields `X_{H t}` of a two-form, the perturbed
  derivative `dw - X_H dt` of `w` is the differential of the flow applied to the derivative of
  `v` (`TauCeti.SmoothTwoForm.perturbedMFDeriv_timeDependentFlowOf`). Read in the tangent
  bundle, this is the tangent map of the time-`t` flow, a homeomorphism of the tangent bundle.
  So, at every fixed time `t`, the derivatives of `v` converge in the tangent bundle exactly when
  the perturbed derivatives of `w` converge to their images
  (`TauCeti.SmoothTwoForm.tendsto_perturbedMFDeriv_timeDependentFlowOf_iff`); in particular the
  derivatives of `v` decay to `0` over a point `p` exactly when the perturbed derivatives of `w`
  decay to `0` over `φ_{r, t} p`
  (`TauCeti.SmoothTwoForm.tendsto_perturbedMFDeriv_timeDependentFlowOf_zero_iff`).

The convergence of the paths is uniform in `t ∈ [0, 1]`, as the compact-open topology of `C(I, M)`
is; the convergence of the derivatives is stated at each fixed `t`.

## Main results

* `TauCeti.tendsto_cylinderLoops_timeDependentFlowOf_iff`: the paths of `w` converge exactly when
  those of `v` do, to the corresponding limit.
* `TauCeti.tendsto_cylinderLoops_timeDependentFlowOf_orbitLoop_iff`: the loops of `w` converge to
  a periodic orbit exactly when the paths of `v` converge to its fixed point.
* `TauCeti.SmoothTwoForm.tendsto_perturbedMFDeriv_timeDependentFlowOf_iff`: the derivatives of
  `v` converge exactly when the perturbed derivatives of `w` converge.

## References

* A. Floer, *Symplectic fixed points and holomorphic spheres*, Comm. Math. Phys. 120 (1989),
  575–611.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 1.
-/

public section

noncomputable section

open Filter Function Topology
open scoped Manifold ContDiff

namespace TauCeti

variable {E H' M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H'} [TopologicalSpace M] [ChartedSpace H' M] [T2Space M]
  [BoundarylessManifold I M]

/-! ### Paths and loops -/

section Paths

variable [CompleteSpace E] [IsManifold I 1 M] {X : ℝ → (x : M) → TangentSpace I x}
  (hc : IsCompleteVectorField (timeDependentSuspensionField X))
  (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
    (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)))
include hc hX

/-- **The paths of a map moved by the flow.** The path `t ↦ φ_{r, t} (v(s, t))` of the map moved
by the flow at height `s` is the path `t ↦ v(s, t)` of `v` moved by the flow. -/
theorem cylinderLoops_timeDependentFlowOf (r : ℝ) {v : ℝ × ℝ → M} (hv : Continuous v)
    (hw : Continuous fun z : ℝ × ℝ ↦ timeDependentFlowOf X r z.2 (v z)) (s : ℝ) :
    cylinderLoops (fun z : ℝ × ℝ ↦ timeDependentFlowOf X r z.2 (v z)) hw s =
      timeDependentFlowPathHomeomorph hc hX r (cylinderLoops v hv s) :=
  ContinuousMap.ext fun t ↦ by
    rw [cylinderLoops_apply, timeDependentFlowPathHomeomorph_apply, cylinderLoops_apply]

/-- **Asymptotics of the paths under untwisting.** Along any filter `l` of heights, such as
`s → ±∞`, the paths `t ↦ φ_{r, t} (v(s, t))` of the map moved by the flow converge in `C(I, M)` to
the path `γ` moved by the flow exactly when the paths `t ↦ v(s, t)` converge to `γ`. -/
theorem tendsto_cylinderLoops_timeDependentFlowOf_iff (r : ℝ) {v : ℝ × ℝ → M}
    (hv : Continuous v) (hw : Continuous fun z : ℝ × ℝ ↦ timeDependentFlowOf X r z.2 (v z))
    {l : Filter ℝ} {γ : C(unitInterval, M)} :
    Tendsto (cylinderLoops (fun z : ℝ × ℝ ↦ timeDependentFlowOf X r z.2 (v z)) hw) l
        (𝓝 (timeDependentFlowPathHomeomorph hc hX r γ)) ↔
      Tendsto (cylinderLoops v hv) l (𝓝 γ) := by
  rw [(timeDependentFlowPathHomeomorph hc hX r).isInducing.tendsto_nhds_iff
    (f := cylinderLoops v hv)]
  exact Iff.of_eq (congrArg (Tendsto · l _)
    (funext (cylinderLoops_timeDependentFlowOf hc hX r hv hw)))

/-- **Asymptotic orbits under untwisting.** For a contractible `1`-periodic solution `x` of `X`,
the loops `t ↦ φ_{r, t} (v(s, t))` of the map moved by the flow converge along `l` in `C(I, M)` to
the loop of `x` exactly when the paths `t ↦ v(s, t)` converge to the constant path at `x r`, a fixed
point of the return map `φ_{r, r + 1}`. -/
theorem tendsto_cylinderLoops_timeDependentFlowOf_orbitLoop_iff (r : ℝ) {v : ℝ × ℝ → M}
    (hv : Continuous v) (hw : Continuous fun z : ℝ × ℝ ↦ timeDependentFlowOf X r z.2 (v z))
    {l : Filter ℝ} (x : contractiblePeriodicSolutions X 1) :
    Tendsto (cylinderLoops (fun z : ℝ × ℝ ↦ timeDependentFlowOf X r z.2 (v z)) hw) l
        (𝓝 (orbitLoop x).toContinuousMap) ↔
      Tendsto (cylinderLoops v hv) l (𝓝 (ContinuousMap.const unitInterval (x.val r))) := by
  rw [← timeDependentFlowPathHomeomorph_const_eq_orbitLoop hc hX r,
    tendsto_cylinderLoops_timeDependentFlowOf_iff]

end Paths

/-! ### Derivatives -/

namespace SmoothTwoForm

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] {σ : SmoothTwoForm I M} {H : ℝ → M → ℝ}
  (hc : IsCompleteVectorField
    (timeDependentSuspensionField fun t ↦ σ.hamiltonianVectorField (H t)))
  (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
    (fun p : ℝ × M ↦ (⟨p.2, σ.hamiltonianVectorField (H p.1) p.2⟩ : TangentBundle I M)))
include hc hX

/-- **Asymptotics of the derivatives under untwisting.** Fix a time `t` and a direction `e`, and
let `l` be a filter of heights, such as `s → ±∞`, along which `v` is eventually differentiable at
the points `(s, t)`. Then the perturbed derivatives `(dw - X_H dt)(e)` of
`w(s', t) = φ_{r, t} (v(s', t))` at `(s, t)` converge in the tangent bundle to the image of a vector
`q` under the tangent map of the time-`t` flow exactly when the derivatives `dv(e)` of `v` at
`(s, t)` converge to `q`. -/
theorem tendsto_perturbedMFDeriv_timeDependentFlowOf_iff (r t : ℝ) {v : ℝ × ℝ → M}
    {l : Filter ℝ}
    (hv : ∀ᶠ s in l, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I v (s, t)) (e : ℝ × ℝ)
    {q : TangentBundle I M} :
    Tendsto (fun s ↦ (⟨timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H t)) r t
        (v (s, t)), σ.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2)
          (fun w ↦ timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H t)) r w.2 (v w))
          (s, t) e⟩ : TangentBundle I M)) l
        (𝓝 (tangentMap I I (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H t)) r t)
          q)) ↔
      Tendsto (fun s ↦ (⟨v (s, t), mfderiv 𝓘(ℝ, ℝ × ℝ) I v (s, t) e⟩ : TangentBundle I M)) l
        (𝓝 q) := by
  -- The time-`t` flow is a `C¹` diffeomorphism, so its tangent map is a homeomorphism of the
  -- tangent bundle, carrying the derivatives of `v` to the perturbed derivatives of `w`.
  set Φ := (timeDependentFlowDiffeomorph hc le_rfl hX r t).tangentHomeomorph (by simp)
  have hΦ : ⇑Φ = tangentMap I I
      (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H t)) r t) := by
    rw [Diffeomorph.coe_tangentHomeomorph]
    exact congrArg (tangentMap I I) (funext (timeDependentFlowDiffeomorph_apply hc le_rfl hX r t))
  rw [Φ.isInducing.tendsto_nhds_iff (f := fun s ↦ (⟨v (s, t),
    mfderiv 𝓘(ℝ, ℝ × ℝ) I v (s, t) e⟩ : TangentBundle I M)), hΦ]
  refine tendsto_congr' (hv.mono fun s hs ↦ ?_)
  -- The perturbed derivative of `w` is the differential of the flow applied to that of `v`.
  simp only [comp_apply, tangentMap, perturbedMFDeriv_timeDependentFlowOf hX hc r hs]
  -- A composite of continuous linear maps applied to `e` is the second applied to the first; the
  -- tangent-space types block `ContinuousLinearMap.comp_apply` as a rewrite.
  rfl

/-- **Decay of the derivatives under untwisting.** Fix a time `t` and a direction `e`, and let `l`
be a filter of heights along which `v` is eventually differentiable at the points `(s, t)`. The
perturbed derivatives `(dw - X_H dt)(e)` of `w(s', t) = φ_{r, t} (v(s', t))` at `(s, t)` converge in
the tangent bundle to the zero vector at `φ_{r, t} p` exactly when the derivatives `dv(e)` of `v`
converge to the zero vector at `p`. -/
theorem tendsto_perturbedMFDeriv_timeDependentFlowOf_zero_iff (r t : ℝ) {v : ℝ × ℝ → M}
    {l : Filter ℝ}
    (hv : ∀ᶠ s in l, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I v (s, t)) (e : ℝ × ℝ) (p : M) :
    Tendsto (fun s ↦ (⟨timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H t)) r t
        (v (s, t)), σ.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2)
          (fun w ↦ timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H t)) r w.2 (v w))
          (s, t) e⟩ : TangentBundle I M)) l
        (𝓝 ⟨timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H t)) r t p, 0⟩) ↔
      Tendsto (fun s ↦ (⟨v (s, t), mfderiv 𝓘(ℝ, ℝ × ℝ) I v (s, t) e⟩ : TangentBundle I M)) l
        (𝓝 ⟨p, 0⟩) := by
  rw [← tendsto_perturbedMFDeriv_timeDependentFlowOf_iff hc hX r t hv e]
  -- The tangent map of the flow sends the zero vector at `p` to the zero vector at its image.
  simp only [tangentMap, map_zero]

end SmoothTwoForm

end TauCeti
