/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.Analysis.PDE.Stokes.Stress
import TauCeti.Analysis.Calculus.FDeriv.Matrix

/-!
# Local work and reciprocity identities of Stokes flow

For a velocity field `u : (ι → ℝ) → ι → ℝ`, a pressure `p : (ι → ℝ) → ℝ` and a constant real
viscosity `μ` on the coordinate space `ι → ℝ`, this file defines

* the velocity gradient `(Du)ᵢⱼ = ∂ⱼ uᵢ` (`TauCeti.Stokes.velocityGradient`), the matrix of
  `fderiv ℝ u x` in the standard basis, whose trace is the divergence `div u`;
* the stress field `σ(u,p)(x) = -p(x) I + μ (Du(x) + Du(x)ᵀ)` (`TauCeti.Stokes.stress`);
* the row divergence `(Div σ)ᵢ = ∑ⱼ ∂ⱼ σᵢⱼ` of a matrix field (`TauCeti.Stokes.stressDivergence`),
  so that the momentum equation of steady Stokes flow with body force `f` reads
  `stressDivergence (stress μ u p) x + f x = 0`;
* the predicate `TauCeti.Stokes.IsStokesSolutionAt`, consisting of exactly the momentum equation
  and the incompressibility condition `div u = 0` at a point.

The velocity gradient, the stress and the row divergence are additive at points of
differentiability (`TauCeti.Stokes.velocityGradient_add`, `TauCeti.Stokes.stress_add`,
`TauCeti.Stokes.stressDivergence_add` and their `_sub` forms) and commute with scaling everywhere
(their `_const_smul` forms). In turn, `TauCeti.Stokes.IsStokesSolutionAt.add` adds solutions
when the velocities are differentiable near the point and the stress entries are differentiable
at the point. `TauCeti.Stokes.IsStokesSolutionAt.const_smul` scales solutions without extra
regularity. `TauCeti.Stokes.IsStokesSolutionAt.finsetSum` extends addition to a finite family
under the same regularity assumptions, using `TauCeti.Stokes.stress_finsetSum` for the
stress of the summed fields. These results combine the body forces along with the velocities and
pressures.

The main results are the pointwise identities behind the work–dissipation identity and the
Lorentz reciprocal theorem (Kim–Karrila, *Microhydrodynamics*, §2.2–2.3). For the work flux
`σ(u,p) v` of a stress against a comparison velocity `v`,

* `TauCeti.Stokes.trace_velocityGradient_stress_mulVec`:
  `div (σ(u,p) v) = v · Div σ(u,p) + 2μ e(u) : e(v) - p div v`;
* `TauCeti.Stokes.trace_velocityGradient_stress_mulVec_of_stressDivergence_add_eq_zero`: for a
  solution of the momentum equation with force `f`, `div (σ(u,p) v) = 2μ e(u) : e(v) - p div v -
  v · f`. The comparison field `v` only needs to be differentiable at the point and need not solve
  any equation.

For the reciprocal flux `J = σ(u,p) v - σ(v,q) u`,

* `TauCeti.Stokes.trace_velocityGradient_reciprocalFlux`:
  `div J = v · Div σ(u,p) - u · Div σ(v,q) - p div v + q div u`;
* `TauCeti.Stokes.trace_velocityGradient_reciprocalFlux_of_isStokesSolutionAt`: for two
  incompressible solutions with forces `f` and `g`, `div J = u · g - v · f`.

Here `e(A) = (A + Aᵀ)/2` is `TauCeti.PDE.coefficientSymmetricPart` and `A : B = tr (Aᵀ B)` is the
trace pairing. The single-flow identity and the zero-force specializations are recorded as
corollaries. All identities hold for every real `μ` and every finite index type. Only
pointwise differentiability is assumed: the velocities whose stress is differentiated are twice
differentiable at the point (`DifferentiableAt ℝ (fderiv ℝ u) x`), and the pressures are
differentiable there. Since the stress is symmetric, `σ v = σᵀ v`, so the work flux is the
flux `σᵀ v` whose normal component `v · σ n` is the work of the traction.

Finally, `TauCeti.Stokes.contDiffAt_stress_apply`, `TauCeti.Stokes.contDiffAt_stress_mulVec` and
`TauCeti.Stokes.contDiffAt_reciprocalFlux` give the regularity of the stress, the work flux and the
reciprocal flux from `C^{k+1}` velocities and `C^k` pressures, as needed to integrate these
identities; `TauCeti.Stokes.differentiableAt_stress_mulVec` and
`TauCeti.Stokes.differentiableAt_reciprocalFlux` are their pointwise differentiable counterparts.
`TauCeti.Stokes.continuousOn_velocityGradient`, `TauCeti.Stokes.continuousOn_stress` and
`TauCeti.Stokes.continuousOn_stress_mulVec` give continuity of the gradient, stress and work
flux on a set. `TauCeti.Stokes.fderiv_velocityGradient_apply` computes the derivatives of the
entries of the velocity gradient as second derivatives of the velocity.
`TauCeti.Stokes.stress_mulVec_dotProduct` pairs the work flux with an arbitrary normal to give
the work of the traction. `TauCeti.Stokes.dotProduct_stressDivergence` reads the component
`a · Div σ` of the row divergence along a constant vector `a` as the divergence of `σᵀ a`.

## References

* Sangtae Kim and Seppo J. Karrila, *Microhydrodynamics: Principles and Selected Applications*,
  Butterworth–Heinemann, 1991, §1.2 and §2.2–2.3.
-/

public section

open Matrix TauCeti.PDE
open scoped Topology

namespace TauCeti.Stokes

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Velocity gradient, stress field and row divergence -/

/-- The velocity gradient `(Du)ᵢⱼ = ∂ⱼ uᵢ` of a vector field `u` at `x`: the matrix of the Fréchet
derivative `fderiv ℝ u x` in the standard basis. Its trace is the divergence `div u`. -/
noncomputable def velocityGradient (u : (ι → ℝ) → ι → ℝ) (x : ι → ℝ) : Matrix ι ι ℝ :=
  LinearMap.toMatrix' (fderiv ℝ u x : (ι → ℝ) →ₗ[ℝ] ι → ℝ)

theorem velocityGradient_def (u : (ι → ℝ) → ι → ℝ) (x : ι → ℝ) :
    velocityGradient u x = LinearMap.toMatrix' (fderiv ℝ u x : (ι → ℝ) →ₗ[ℝ] ι → ℝ) := (rfl)

@[simp]
theorem velocityGradient_apply (u : (ι → ℝ) → ι → ℝ) (x : ι → ℝ) (i j : ι) :
    velocityGradient u x i j = fderiv ℝ u x (Pi.single j 1) i := by
  simp [velocityGradient, LinearMap.toMatrix'_apply]

/-- At a point of differentiability, the entries of the velocity gradient are the partial
derivatives `∂ⱼ uᵢ` of the components of `u`. -/
theorem velocityGradient_apply_of_differentiableAt {u : (ι → ℝ) → ι → ℝ} {x : ι → ℝ}
    (hu : DifferentiableAt ℝ u x) (i j : ι) :
    velocityGradient u x i j = fderiv ℝ (fun y => u y i) x (Pi.single j 1) := by
  rw [velocityGradient_apply, fderiv_apply hu, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply]

/-- The trace of the velocity gradient is the divergence `∑ᵢ ∂ᵢ uᵢ`, in the form used by
Mathlib's divergence theorem on a box. -/
theorem trace_velocityGradient_eq_sum (u : (ι → ℝ) → ι → ℝ) (x : ι → ℝ) :
    (velocityGradient u x).trace = ∑ i, fderiv ℝ u x (Pi.single i 1) i := by
  simp [Matrix.trace]

/-- The trace of the velocity gradient is the coordinate-free divergence, the trace of the
Fréchet derivative. -/
theorem trace_velocityGradient (u : (ι → ℝ) → ι → ℝ) (x : ι → ℝ) :
    (velocityGradient u x).trace = LinearMap.trace ℝ (ι → ℝ) (fderiv ℝ u x) := by
  rw [LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ℝ ι), LinearMap.toMatrix_eq_toMatrix',
    velocityGradient]

/-- The velocity gradient at `x` only depends on the field near `x`. -/
theorem _root_.Filter.EventuallyEq.velocityGradient_eq {u v : (ι → ℝ) → ι → ℝ} {x : ι → ℝ}
    (h : u =ᶠ[𝓝 x] v) : velocityGradient u x = velocityGradient v x := by
  rw [velocityGradient, velocityGradient, h.fderiv_eq]

/-- Velocity fields that agree near `x` have velocity gradients that agree near `x`. -/
theorem _root_.Filter.EventuallyEq.velocityGradient {u v : (ι → ℝ) → ι → ℝ} {x : ι → ℝ}
    (h : u =ᶠ[𝓝 x] v) : velocityGradient u =ᶠ[𝓝 x] velocityGradient v :=
  h.eventuallyEq_nhds.mono fun _ hy => hy.velocityGradient_eq

/-- The `velocityGradient` of the zero velocity field is zero at every point. -/
@[simp]
theorem velocityGradient_zero (x : ι → ℝ) : velocityGradient 0 x = 0 := by
  ext i j
  simp only [velocityGradient_apply, fderiv_zero, zero_apply, Pi.zero_apply,
    Matrix.zero_apply]

/-- The velocity gradient is additive on fields differentiable at the point. -/
theorem velocityGradient_add {u v : (ι → ℝ) → ι → ℝ} {x : ι → ℝ} (hu : DifferentiableAt ℝ u x)
    (hv : DifferentiableAt ℝ v x) :
    velocityGradient (u + v) x = velocityGradient u x + velocityGradient v x := by
  rw [velocityGradient, velocityGradient, velocityGradient, fderiv_add hu hv,
    ContinuousLinearMap.toLinearMap_add, map_add]

/-- The `velocityGradient` of a finite sum is the sum of the velocity gradients at a point
where each summand is differentiable. -/
theorem velocityGradient_finsetSum {κ : Type*} {s : Finset κ} {x : ι → ℝ}
    {u : κ → (ι → ℝ) → ι → ℝ} (hu : ∀ a ∈ s, DifferentiableAt ℝ (u a) x) :
    velocityGradient (∑ a ∈ s, u a) x = ∑ a ∈ s, velocityGradient (u a) x := by
  ext i j
  simp only [velocityGradient_apply, fderiv_sum hu, sum_apply, Matrix.sum_apply, Finset.sum_apply]

/-- The velocity gradient commutes with subtraction of fields differentiable at the point. -/
theorem velocityGradient_sub {u v : (ι → ℝ) → ι → ℝ} {x : ι → ℝ} (hu : DifferentiableAt ℝ u x)
    (hv : DifferentiableAt ℝ v x) :
    velocityGradient (u - v) x = velocityGradient u x - velocityGradient v x := by
  rw [velocityGradient, velocityGradient, velocityGradient, fderiv_sub hu hv,
    ContinuousLinearMap.toLinearMap_sub, map_sub]

/-- The velocity gradient commutes with scaling the field. -/
theorem velocityGradient_const_smul (c : ℝ) (u : (ι → ℝ) → ι → ℝ) (x : ι → ℝ) :
    velocityGradient (c • u) x = c • velocityGradient u x := by
  rw [velocityGradient, velocityGradient, fderiv_const_smul_field c, Pi.smul_apply,
    ContinuousLinearMap.toLinearMap_smul, map_smul]

/-- The Newtonian stress field `σ(u,p)(x) = -p(x) I + μ (Du(x) + Du(x)ᵀ)` of a velocity `u` and a
pressure `p` with constant viscosity `μ`. -/
noncomputable def stress (μ : ℝ) (u : (ι → ℝ) → ι → ℝ) (p : (ι → ℝ) → ℝ) (x : ι → ℝ) :
    Matrix ι ι ℝ :=
  newtonianStress μ (p x) (velocityGradient u x)

theorem stress_def (μ : ℝ) (u : (ι → ℝ) → ι → ℝ) (p : (ι → ℝ) → ℝ) (x : ι → ℝ) :
    stress μ u p x = newtonianStress μ (p x) (velocityGradient u x) := (rfl)

/-- The `stress` field of zero velocity and pressure vanishes at any viscosity `μ`. -/
@[simp]
theorem stress_zero (μ : ℝ) : stress μ (0 : (ι → ℝ) → ι → ℝ) 0 = 0 :=
  funext fun x => by
    simp only [stress_def, Pi.zero_apply, velocityGradient_zero, newtonianStress_zero]

@[simp]
theorem transpose_stress (μ : ℝ) (u : (ι → ℝ) → ι → ℝ) (p : (ι → ℝ) → ℝ) (x : ι → ℝ) :
    (stress μ u p x)ᵀ = stress μ u p x :=
  transpose_newtonianStress μ (p x) _

/-- Velocities and pressures that agree near `x` have stress fields that agree near `x`. -/
theorem _root_.Filter.EventuallyEq.stress {u v : (ι → ℝ) → ι → ℝ} {p q : (ι → ℝ) → ℝ}
    {x : ι → ℝ} (hu : u =ᶠ[𝓝 x] v) (hp : p =ᶠ[𝓝 x] q) (μ : ℝ) :
    stress μ u p =ᶠ[𝓝 x] stress μ v q := by
  filter_upwards [hu.velocityGradient, hp] with y hy hpy
  rw [stress_def, stress_def, hy, hpy]

/-- The stress is additive in the pair `(u, p)` at a point where both velocities are
differentiable. -/
theorem stress_add (μ : ℝ) {u v : (ι → ℝ) → ι → ℝ} (p q : (ι → ℝ) → ℝ) {x : ι → ℝ}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    stress μ (u + v) (p + q) x = stress μ u p x + stress μ v q x := by
  rw [stress_def, stress_def, stress_def, velocityGradient_add hu hv, Pi.add_apply,
    newtonianStress_add]

/-- The `stress` of a finite sum of velocities and pressures is the sum of their stresses
at a point where every summand velocity is differentiable. -/
theorem stress_finsetSum {κ : Type*} (μ : ℝ) {s : Finset κ} {x : ι → ℝ}
    {u : κ → (ι → ℝ) → ι → ℝ} {p : κ → (ι → ℝ) → ℝ}
    (hu : ∀ a ∈ s, DifferentiableAt ℝ (u a) x) :
    stress μ (∑ a ∈ s, u a) (∑ a ∈ s, p a) x = ∑ a ∈ s, stress μ (u a) (p a) x := by
  simp only [stress_def, Finset.sum_apply, velocityGradient_finsetSum hu, newtonianStress_sum]

/-- The stress commutes with subtraction in the pair `(u, p)` at a point where both velocities
are differentiable. -/
theorem stress_sub (μ : ℝ) {u v : (ι → ℝ) → ι → ℝ} (p q : (ι → ℝ) → ℝ) {x : ι → ℝ}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    stress μ (u - v) (p - q) x = stress μ u p x - stress μ v q x := by
  rw [stress_def, stress_def, stress_def, velocityGradient_sub hu hv, Pi.sub_apply,
    newtonianStress_sub]

/-- The stress commutes with scaling the pair `(u, p)`. -/
theorem stress_const_smul (μ c : ℝ) (u : (ι → ℝ) → ι → ℝ) (p : (ι → ℝ) → ℝ) (x : ι → ℝ) :
    stress μ (c • u) (c • p) x = c • stress μ u p x := by
  rw [stress_def, stress_def, velocityGradient_const_smul, Pi.smul_apply, smul_eq_mul,
    newtonianStress_smul]

/-- The row divergence `(Div σ)ᵢ = ∑ⱼ ∂ⱼ σᵢⱼ` of a matrix field `σ` at `x`. For the stress field
`σ(u,p)`, the momentum equation of steady Stokes flow with body force `f` is
`stressDivergence (stress μ u p) x + f x = 0`. The definition is meant for `σ` with entries
differentiable at `x`; an entry that is not contributes `0` by convention. -/
noncomputable def stressDivergence (σ : (ι → ℝ) → Matrix ι ι ℝ) (x : ι → ℝ) : ι → ℝ :=
  fun i => ∑ j, fderiv ℝ (fun y => σ y i j) x (Pi.single j 1)

@[simp]
theorem stressDivergence_apply (σ : (ι → ℝ) → Matrix ι ι ℝ) (x : ι → ℝ) (i : ι) :
    stressDivergence σ x i = ∑ j, fderiv ℝ (fun y => σ y i j) x (Pi.single j 1) := (rfl)

/-- The row divergence is additive on matrix fields whose entries are differentiable at `x`. -/
theorem stressDivergence_add {σ τ : (ι → ℝ) → Matrix ι ι ℝ} {x : ι → ℝ}
    (hσ : ∀ i j, DifferentiableAt ℝ (fun y => σ y i j) x)
    (hτ : ∀ i j, DifferentiableAt ℝ (fun y => τ y i j) x) :
    stressDivergence (σ + τ) x = stressDivergence σ x + stressDivergence τ x := by
  funext i
  simp only [stressDivergence_apply, Pi.add_apply, Matrix.add_apply, ← Finset.sum_add_distrib,
    fderiv_fun_add (hσ i _) (hτ i _), add_apply]

/-- The row divergence commutes with subtraction of matrix fields whose entries are
differentiable at `x`. -/
theorem stressDivergence_sub {σ τ : (ι → ℝ) → Matrix ι ι ℝ} {x : ι → ℝ}
    (hσ : ∀ i j, DifferentiableAt ℝ (fun y => σ y i j) x)
    (hτ : ∀ i j, DifferentiableAt ℝ (fun y => τ y i j) x) :
    stressDivergence (σ - τ) x = stressDivergence σ x - stressDivergence τ x := by
  funext i
  simp only [stressDivergence_apply, Pi.sub_apply, Matrix.sub_apply, ← Finset.sum_sub_distrib,
    fderiv_fun_sub (hσ i _) (hτ i _), sub_apply]

/-- The row divergence commutes with scaling the matrix field. -/
theorem stressDivergence_const_smul (c : ℝ) (σ : (ι → ℝ) → Matrix ι ι ℝ) (x : ι → ℝ) :
    stressDivergence (c • σ) x = c • stressDivergence σ x := by
  funext i
  rw [stressDivergence_apply, Pi.smul_apply, stressDivergence_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hc : (fun y => (c • σ) y i j) = c • fun y => σ y i j :=
    funext fun y => by rw [Pi.smul_apply, Pi.smul_apply, Matrix.smul_apply]
  rw [hc, fderiv_const_smul_field, Pi.smul_apply, smul_apply, smul_eq_mul]

/-- The row divergence at `x` only depends on the matrix field near `x`. -/
theorem _root_.Filter.EventuallyEq.stressDivergence_eq {σ τ : (ι → ℝ) → Matrix ι ι ℝ}
    {x : ι → ℝ} (h : σ =ᶠ[𝓝 x] τ) : stressDivergence σ x = stressDivergence τ x := by
  funext i
  refine Finset.sum_congr rfl fun j _ => ?_
  have hij : (fun y => σ y i j) =ᶠ[𝓝 x] fun y => τ y i j :=
    h.mono fun y hy => congrArg (fun M : Matrix ι ι ℝ => M i j) hy
  rw [hij.fderiv_eq]

/-- The incompressible steady Stokes equations at a point `x`, with viscosity `μ`, velocity `u`,
pressure `p` and body-force density `f`: the momentum equation `Div σ(u,p) + f = 0` and the
incompressibility condition `div u = 0`. It is meant for `u` twice and `p` once differentiable at
`x`. -/
structure IsStokesSolutionAt (μ : ℝ) (u : (ι → ℝ) → ι → ℝ) (p : (ι → ℝ) → ℝ)
    (f : (ι → ℝ) → ι → ℝ) (x : ι → ℝ) : Prop where
  /-- The momentum equation `Div σ(u,p) + f = 0` at `x`. -/
  stressDivergence_add_eq_zero : stressDivergence (stress μ u p) x + f x = 0
  /-- The incompressibility condition `div u = 0` at `x`. -/
  trace_velocityGradient_eq_zero : (velocityGradient u x).trace = 0

/-- Zero velocity, pressure and body force satisfy `IsStokesSolutionAt` at any point `x` and
viscosity `μ`. -/
theorem IsStokesSolutionAt.zero (μ : ℝ) (x : ι → ℝ) : IsStokesSolutionAt μ 0 0 0 x := by
  refine ⟨funext fun i => ?_, ?_⟩
  · simp [stressDivergence_apply]
  · simp

/-- Two pointwise Stokes solutions at the same viscosity can be added if their velocities
are differentiable near `x` and their stress entries are differentiable at `x`. -/
theorem IsStokesSolutionAt.add {μ : ℝ} {u v f g : (ι → ℝ) → ι → ℝ}
    {p q : (ι → ℝ) → ℝ} {x : ι → ℝ}
    (h : IsStokesSolutionAt μ u p f x) (h' : IsStokesSolutionAt μ v q g x)
    (hu : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ u y)
    (hv : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ v y)
    (hσ : ∀ i j, DifferentiableAt ℝ (fun y => stress μ u p y i j) x)
    (hτ : ∀ i j, DifferentiableAt ℝ (fun y => stress μ v q y i j) x) :
    IsStokesSolutionAt μ (u + v) (p + q) (f + g) x := by
  have hstress : stress μ (u + v) (p + q) =ᶠ[𝓝 x] stress μ u p + stress μ v q :=
    (hu.and hv).mono fun y hy => stress_add μ p q hy.1 hy.2
  have hdiv : stressDivergence (stress μ (u + v) (p + q)) x =
      stressDivergence (stress μ u p) x + stressDivergence (stress μ v q) x :=
    hstress.stressDivergence_eq.trans (stressDivergence_add hσ hτ)
  constructor
  · rw [hdiv, Pi.add_apply, add_add_add_comm]
    simp only [h.stressDivergence_add_eq_zero, h'.stressDivergence_add_eq_zero, add_zero]
  · simp only [velocityGradient_add hu.self_of_nhds hv.self_of_nhds, Matrix.trace_add,
      h.trace_velocityGradient_eq_zero, h'.trace_velocityGradient_eq_zero, add_zero]

/-- Scaling velocity, pressure and body force by a real constant preserves
`IsStokesSolutionAt` at fixed viscosity, without additional regularity. -/
theorem IsStokesSolutionAt.const_smul {μ : ℝ} {u f : (ι → ℝ) → ι → ℝ}
    {p : (ι → ℝ) → ℝ} {x : ι → ℝ} (h : IsStokesSolutionAt μ u p f x) (c : ℝ) :
    IsStokesSolutionAt μ (c • u) (c • p) (c • f) x := by
  have hstress : stress μ (c • u) (c • p) = c • stress μ u p :=
    funext (stress_const_smul μ c u p)
  have hdiv : stressDivergence (stress μ (c • u) (c • p)) x =
      c • stressDivergence (stress μ u p) x := by
    rw [hstress, stressDivergence_const_smul]
  constructor
  · simp only [hdiv, Pi.smul_apply, ← smul_add, h.stressDivergence_add_eq_zero, smul_zero]
  · simp only [velocityGradient_const_smul, Matrix.trace_smul, h.trace_velocityGradient_eq_zero,
      smul_zero]

/-- Finite sums preserve `IsStokesSolutionAt` at fixed viscosity if each summand has
velocity differentiable near `x` and stress entries differentiable at `x`. -/
theorem IsStokesSolutionAt.finsetSum {κ : Type*} {μ : ℝ} {x : ι → ℝ} {s : Finset κ}
    {u f : κ → (ι → ℝ) → ι → ℝ} {p : κ → (ι → ℝ) → ℝ}
    (h : ∀ a ∈ s, IsStokesSolutionAt μ (u a) (p a) (f a) x)
    (hu : ∀ a ∈ s, ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (u a) y)
    (hσ : ∀ a ∈ s, ∀ i j, DifferentiableAt ℝ (fun y => stress μ (u a) (p a) y i j) x) :
    IsStokesSolutionAt μ (∑ a ∈ s, u a) (∑ a ∈ s, p a) (∑ a ∈ s, f a) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using IsStokesSolutionAt.zero μ x
  | @insert a s ha ih =>
    simp only [Finset.forall_mem_insert] at h hu hσ
    have hnear : ∀ᶠ y in 𝓝 x, ∀ b ∈ s, DifferentiableAt ℝ (u b) y :=
      (Filter.eventually_all_finset s).2 hu.2
    simp only [Finset.sum_insert ha]
    refine h.1.add (ih h.2 hu.2 hσ.2) hu.1 (hnear.mono fun _ hy => DifferentiableAt.sum hy) hσ.1 ?_
    intro i j
    have hd : DifferentiableAt ℝ (fun y => ∑ b ∈ s, stress μ (u b) (p b) y i j) x :=
      DifferentiableAt.fun_sum fun b hb => hσ.2 b hb i j
    refine hd.congr_of_eventuallyEq (hnear.mono fun y hy => ?_)
    simp only [stress_finsetSum μ hy, Matrix.sum_apply]

/-! ### Regularity of the stress and the work flux -/

/-- The entries of the velocity gradient of a velocity that is twice differentiable at `x` are
differentiable at `x`. -/
theorem differentiableAt_velocityGradient_apply {u : (ι → ℝ) → ι → ℝ} {x : ι → ℝ}
    (hu : DifferentiableAt ℝ (fderiv ℝ u) x) (i j : ι) :
    DifferentiableAt ℝ (fun y => velocityGradient u y i j) x := by
  simp only [velocityGradient_apply]
  exact differentiableAt_pi.1 (hu.clm_apply (differentiableAt_const _)) i

/-- The derivative of the entry `∂ⱼ uᵢ` of the velocity gradient in a direction `v` is the
second derivative `D²u x (v, eⱼ)` in the `i`-th component, for a velocity twice differentiable at
`x`. -/
theorem fderiv_velocityGradient_apply {u : (ι → ℝ) → ι → ℝ} {x : ι → ℝ}
    (hu : DifferentiableAt ℝ (fderiv ℝ u) x) (i j : ι) (v : ι → ℝ) :
    fderiv ℝ (fun y => velocityGradient u y i j) x v =
      fderiv ℝ (fderiv ℝ u) x v (Pi.single j 1) i := by
  simp only [velocityGradient_apply]
  rw [fderiv_apply (hu.clm_apply (differentiableAt_const _)) i,
    fderiv_clm_apply hu (differentiableAt_const _)]
  simp

/-- The entries of the stress are differentiable at `x` when the velocity is twice differentiable
and the pressure is differentiable at `x`. -/
theorem differentiableAt_stress_apply (μ : ℝ) {u : (ι → ℝ) → ι → ℝ} {p : (ι → ℝ) → ℝ}
    {x : ι → ℝ} (hu : DifferentiableAt ℝ (fderiv ℝ u) x) (hp : DifferentiableAt ℝ p x)
    (i j : ι) : DifferentiableAt ℝ (fun y => stress μ u p y i j) x := by
  simp only [stress_def, newtonianStress_apply]
  refine ((differentiableAt_velocityGradient_apply hu i j).add
    (differentiableAt_velocityGradient_apply hu j i)).const_mul μ |>.sub ?_
  split_ifs
  · exact hp
  · exact differentiableAt_const _

/-- The entries of the velocity gradient of a `C^{k+1}` velocity are `C^k`. -/
theorem contDiffAt_velocityGradient_apply {k : WithTop ℕ∞} {u : (ι → ℝ) → ι → ℝ} {x : ι → ℝ}
    (hu : ContDiffAt ℝ (k + 1) u x) (i j : ι) :
    ContDiffAt ℝ k (fun y => velocityGradient u y i j) x := by
  simp only [velocityGradient_apply]
  exact contDiffAt_pi.1 ((hu.fderiv_right le_rfl).clm_apply contDiffAt_const) i

/-- The entries of the stress of a `C^{k+1}` velocity and a `C^k` pressure are `C^k`. -/
theorem contDiffAt_stress_apply (μ : ℝ) {k : WithTop ℕ∞} {u : (ι → ℝ) → ι → ℝ}
    {p : (ι → ℝ) → ℝ} {x : ι → ℝ} (hu : ContDiffAt ℝ (k + 1) u x) (hp : ContDiffAt ℝ k p x)
    (i j : ι) : ContDiffAt ℝ k (fun y => stress μ u p y i j) x := by
  simp only [stress_def, newtonianStress_apply]
  refine (contDiffAt_const.mul ((contDiffAt_velocityGradient_apply hu i j).add
    (contDiffAt_velocityGradient_apply hu j i))).sub ?_
  split_ifs
  · exact hp
  · exact contDiffAt_const

/-- The velocity gradient is continuous on a set where the velocity is `C¹` at each point. -/
theorem continuousOn_velocityGradient {s : Set (ι → ℝ)} {u : (ι → ℝ) → ι → ℝ}
    (hu : ∀ x ∈ s, ContDiffAt ℝ 1 u x) : ContinuousOn (velocityGradient u) s :=
  continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j x hx ↦
    (contDiffAt_velocityGradient_apply (k := 0) (hu x hx) i j).continuousAt.continuousWithinAt

/-- The stress is continuous on a set where the velocity is `C¹` at each point and the pressure
is continuous on the set. -/
theorem continuousOn_stress (μ : ℝ) {s : Set (ι → ℝ)} {u : (ι → ℝ) → ι → ℝ}
    {p : (ι → ℝ) → ℝ} (hu : ∀ x ∈ s, ContDiffAt ℝ 1 u x) (hp : ContinuousOn p s) :
    ContinuousOn (stress μ u p) s := by
  have hstress : stress μ u p = fun x ↦
      μ • (velocityGradient u x + (velocityGradient u x)ᵀ) - p x • 1 :=
    funext fun x ↦ (stress_def μ u p x).trans (newtonianStress_def μ (p x) (velocityGradient u x))
  rw [hstress]
  have hA := continuousOn_velocityGradient hu
  have hAt : ContinuousOn (fun x ↦ (velocityGradient u x)ᵀ) s :=
    continuous_id.matrix_transpose.comp_continuousOn hA
  exact ((hA.add hAt).const_smul μ).sub (hp.smul continuousOn_const)

/-- The work flux is continuous on a set where the velocity is `C¹` at each point and the
pressure and comparison field are continuous. -/
theorem continuousOn_stress_mulVec (μ : ℝ) {s : Set (ι → ℝ)} {u v : (ι → ℝ) → ι → ℝ}
    {p : (ι → ℝ) → ℝ} (hu : ∀ x ∈ s, ContDiffAt ℝ 1 u x)
    (hp : ContinuousOn p s) (hv : ContinuousOn v s) :
    ContinuousOn (fun x ↦ stress μ u p x *ᵥ v x) s :=
  continuousOn_iff_continuous_domRestrict.mpr
    ((continuousOn_stress μ hu hp).domRestrict.matrix_mulVec hv.domRestrict)

/-- The work flux `σ(u,p) v` of a `C^{k+1}` velocity `u` and a `C^k` pressure `p` against a `C^k`
velocity `v` is `C^k`. -/
theorem contDiffAt_stress_mulVec (μ : ℝ) {k : WithTop ℕ∞} {u v : (ι → ℝ) → ι → ℝ}
    {p : (ι → ℝ) → ℝ} {x : ι → ℝ} (hu : ContDiffAt ℝ (k + 1) u x) (hp : ContDiffAt ℝ k p x)
    (hv : ContDiffAt ℝ k v x) : ContDiffAt ℝ k (fun y => stress μ u p y *ᵥ v y) x := by
  refine contDiffAt_pi.2 fun i => ?_
  simp only [mulVec, dotProduct]
  exact ContDiffAt.sum fun j _ =>
    (contDiffAt_stress_apply μ hu hp i j).mul (contDiffAt_pi.1 hv j)

/-- The work flux `σ(u,p) v` is differentiable at `x` when the velocity `u` is twice
differentiable and the pressure `p` and the velocity `v` are differentiable at `x`. -/
theorem differentiableAt_stress_mulVec (μ : ℝ) {u v : (ι → ℝ) → ι → ℝ} {p : (ι → ℝ) → ℝ}
    {x : ι → ℝ} (hu : DifferentiableAt ℝ (fderiv ℝ u) x) (hp : DifferentiableAt ℝ p x)
    (hv : DifferentiableAt ℝ v x) : DifferentiableAt ℝ (fun y => stress μ u p y *ᵥ v y) x :=
  differentiableAt_mulVec (differentiableAt_stress_apply μ hu hp) hv

/-! ### The product rule for the divergence of a matrix times a vector -/

/-- The divergence of `A v`, for a differentiable matrix field `A` and vector field `v`, is
`tr (A Dv) + v · Div Aᵀ`. -/
theorem trace_velocityGradient_mulVec {A : (ι → ℝ) → Matrix ι ι ℝ} {v : (ι → ℝ) → ι → ℝ}
    {x : ι → ℝ} (hA : ∀ i j, DifferentiableAt ℝ (fun y => A y i j) x)
    (hv : DifferentiableAt ℝ v x) :
    (velocityGradient (fun y => A y *ᵥ v y) x).trace =
      (A x * velocityGradient v x).trace + v x ⬝ᵥ stressDivergence (fun y => (A y)ᵀ) x := by
  have hv' : ∀ j, DifferentiableAt ℝ (fun y => v y j) x := differentiableAt_pi.1 hv
  have hAv : DifferentiableAt ℝ (fun y => A y *ᵥ v y) x := differentiableAt_mulVec hA hv
  have hDv : Matrix.of (fun j i => fderiv ℝ (fun y => v y j) x (Pi.single i 1)) =
      velocityGradient v x := by
    ext j i
    rw [velocityGradient_apply_of_differentiableAt hv, Matrix.of_apply]
  have h := Matrix.sum_fderiv_mulVec_eq_trace_add A v (fun i => Pi.single i 1) x hA hv'
  rw [hDv] at h
  rw [Matrix.trace]
  simp only [diag_apply, velocityGradient_apply_of_differentiableAt hAv]
  rw [h]
  simp only [dotProduct, stressDivergence_apply, transpose_apply]

/-- The row divergence paired with a constant vector `a` is the divergence of `σᵀ a`:
`a · Div σ = div (σᵀ a)`, for a matrix field `σ` whose entries are differentiable at `x`. -/
theorem dotProduct_stressDivergence {σ : (ι → ℝ) → Matrix ι ι ℝ} {x : ι → ℝ}
    (hσ : ∀ i j, DifferentiableAt ℝ (fun y => σ y i j) x) (a : ι → ℝ) :
    a ⬝ᵥ stressDivergence σ x = (velocityGradient (fun y => (σ y)ᵀ *ᵥ a) x).trace := by
  have h := trace_velocityGradient_mulVec (A := fun y => (σ y)ᵀ) (fun i j => hσ j i)
    (differentiableAt_const a)
  have h0 : velocityGradient (fun _ : ι → ℝ => a) x = 0 := by
    ext i j
    simp [velocityGradient_apply]
  simp only [h0, Matrix.mul_zero, trace_zero, zero_add, transpose_transpose] at h
  exact h.symm

/-! ### The pairing identity for the work flux -/

/-- **Pairing identity.** The divergence of the work flux `σ(u,p) v` of the stress of `(u,p)`
against a velocity `v` is `v · Div σ(u,p) + 2μ e(u) : e(v) - p div v`. The velocity `u` is twice
differentiable at `x`, the pressure `p` and the comparison velocity `v` are differentiable at `x`,
and no equation is assumed. -/
theorem trace_velocityGradient_stress_mulVec (μ : ℝ) {u v : (ι → ℝ) → ι → ℝ}
    {p : (ι → ℝ) → ℝ} {x : ι → ℝ} (hu : DifferentiableAt ℝ (fderiv ℝ u) x)
    (hp : DifferentiableAt ℝ p x) (hv : DifferentiableAt ℝ v x) :
    (velocityGradient (fun y => stress μ u p y *ᵥ v y) x).trace =
      v x ⬝ᵥ stressDivergence (stress μ u p) x +
        2 * μ * ((coefficientSymmetricPart (velocityGradient u x))ᵀ *
          coefficientSymmetricPart (velocityGradient v x)).trace -
        p x * (velocityGradient v x).trace := by
  rw [trace_velocityGradient_mulVec (differentiableAt_stress_apply μ hu hp) hv]
  simp only [transpose_stress]
  rw [← transpose_stress μ u p x, stress_def, trace_transpose_newtonianStress_mul]
  ring

/-- The pairing identity for a solution of the momentum equation `Div σ(u,p) + f = 0` at `x`:
`div (σ(u,p) v) = 2μ e(u) : e(v) - p div v - v · f`, for any comparison velocity `v` that is
differentiable at `x`. Neither field is assumed incompressible. -/
theorem trace_velocityGradient_stress_mulVec_of_stressDivergence_add_eq_zero (μ : ℝ)
    {u v f : (ι → ℝ) → ι → ℝ} {p : (ι → ℝ) → ℝ} {x : ι → ℝ}
    (hu : DifferentiableAt ℝ (fderiv ℝ u) x) (hp : DifferentiableAt ℝ p x)
    (hv : DifferentiableAt ℝ v x) (huf : stressDivergence (stress μ u p) x + f x = 0) :
    (velocityGradient (fun y => stress μ u p y *ᵥ v y) x).trace =
      2 * μ * ((coefficientSymmetricPart (velocityGradient u x))ᵀ *
          coefficientSymmetricPart (velocityGradient v x)).trace -
        p x * (velocityGradient v x).trace - v x ⬝ᵥ f x := by
  rw [trace_velocityGradient_stress_mulVec μ hu hp hv, eq_neg_of_add_eq_zero_left huf,
    dotProduct_neg]
  ring

/-- **Single-flow identity.** For a solution of the momentum equation `Div σ(u,p) + f = 0` at `x`,
`div (σ(u,p) u) = 2μ e(u) : e(u) - p div u - u · f`. -/
theorem trace_velocityGradient_stress_mulVec_self (μ : ℝ) {u f : (ι → ℝ) → ι → ℝ}
    {p : (ι → ℝ) → ℝ} {x : ι → ℝ} (hu₁ : DifferentiableAt ℝ u x)
    (hu : DifferentiableAt ℝ (fderiv ℝ u) x) (hp : DifferentiableAt ℝ p x)
    (huf : stressDivergence (stress μ u p) x + f x = 0) :
    (velocityGradient (fun y => stress μ u p y *ᵥ u y) x).trace =
      2 * μ * ((coefficientSymmetricPart (velocityGradient u x))ᵀ *
          coefficientSymmetricPart (velocityGradient u x)).trace -
        p x * (velocityGradient u x).trace - u x ⬝ᵥ f x :=
  trace_velocityGradient_stress_mulVec_of_stressDivergence_add_eq_zero μ hu hp hu₁ huf

/-- **Single-flow identity, incompressible case.** For an incompressible solution with force `f`
at `x`, `div (σ(u,p) u) = 2μ e(u) : e(u) - u · f`. -/
theorem IsStokesSolutionAt.trace_velocityGradient_stress_mulVec_self {μ : ℝ}
    {u f : (ι → ℝ) → ι → ℝ} {p : (ι → ℝ) → ℝ} {x : ι → ℝ} (h : IsStokesSolutionAt μ u p f x)
    (hu₁ : DifferentiableAt ℝ u x) (hu : DifferentiableAt ℝ (fderiv ℝ u) x)
    (hp : DifferentiableAt ℝ p x) :
    (velocityGradient (fun y => stress μ u p y *ᵥ u y) x).trace =
      2 * μ * ((coefficientSymmetricPart (velocityGradient u x))ᵀ *
          coefficientSymmetricPart (velocityGradient u x)).trace - u x ⬝ᵥ f x := by
  rw [_root_.TauCeti.Stokes.trace_velocityGradient_stress_mulVec_self μ hu₁ hu hp
      h.stressDivergence_add_eq_zero,
    h.trace_velocityGradient_eq_zero, mul_zero, sub_zero]

/-- **Local dissipation.** For an incompressible solution with zero body force at `x`,
`div (σ(u,p) u) = 2μ e(u) : e(u)`. -/
theorem IsStokesSolutionAt.trace_velocityGradient_stress_mulVec_self_of_force_eq_zero {μ : ℝ}
    {u : (ι → ℝ) → ι → ℝ} {p : (ι → ℝ) → ℝ} {x : ι → ℝ} (h : IsStokesSolutionAt μ u p 0 x)
    (hu₁ : DifferentiableAt ℝ u x) (hu : DifferentiableAt ℝ (fderiv ℝ u) x)
    (hp : DifferentiableAt ℝ p x) :
    (velocityGradient (fun y => stress μ u p y *ᵥ u y) x).trace =
      2 * μ * ((coefficientSymmetricPart (velocityGradient u x))ᵀ *
          coefficientSymmetricPart (velocityGradient u x)).trace := by
  rw [h.trace_velocityGradient_stress_mulVec_self hu₁ hu hp, Pi.zero_apply, dotProduct_zero,
    sub_zero]

/-! ### The reciprocal flux -/

/-- The reciprocal flux `J = σ(u,p) v - σ(v,q) u` of two flows `(u,p)` and `(v,q)` with the same
viscosity `μ`. Since the stress is symmetric, this is `σ(u,p)ᵀ v - σ(v,q)ᵀ u`, and its normal
component `J · n = v · σ(u,p) n - u · σ(v,q) n` is the difference of the reciprocal tractions'
works (`TauCeti.Stokes.reciprocalFlux_dotProduct`). -/
noncomputable def reciprocalFlux (μ : ℝ) (u : (ι → ℝ) → ι → ℝ) (p : (ι → ℝ) → ℝ)
    (v : (ι → ℝ) → ι → ℝ) (q : (ι → ℝ) → ℝ) (x : ι → ℝ) : ι → ℝ :=
  stress μ u p x *ᵥ v x - stress μ v q x *ᵥ u x

theorem reciprocalFlux_def (μ : ℝ) (u : (ι → ℝ) → ι → ℝ) (p : (ι → ℝ) → ℝ)
    (v : (ι → ℝ) → ι → ℝ) (q : (ι → ℝ) → ℝ) (x : ι → ℝ) :
    reciprocalFlux μ u p v q x = stress μ u p x *ᵥ v x - stress μ v q x *ᵥ u x := (rfl)

/-- The reciprocal flux is the difference of the work fluxes `σ(u,p) v` and `σ(v,q) u`, as
functions. -/
theorem reciprocalFlux_eq_sub (μ : ℝ) (u : (ι → ℝ) → ι → ℝ) (p : (ι → ℝ) → ℝ)
    (v : (ι → ℝ) → ι → ℝ) (q : (ι → ℝ) → ℝ) :
    reciprocalFlux μ u p v q =
      (fun y => stress μ u p y *ᵥ v y) - fun y => stress μ v q y *ᵥ u y :=
  funext fun y => by rw [reciprocalFlux_def, Pi.sub_apply]

/-- The reciprocal flux is differentiable at `x` when the velocities are twice differentiable and
the pressures are differentiable at `x`. -/
theorem differentiableAt_reciprocalFlux (μ : ℝ) {u v : (ι → ℝ) → ι → ℝ} {p q : (ι → ℝ) → ℝ}
    {x : ι → ℝ} (hu₁ : DifferentiableAt ℝ u x) (hv₁ : DifferentiableAt ℝ v x)
    (hu : DifferentiableAt ℝ (fderiv ℝ u) x) (hv : DifferentiableAt ℝ (fderiv ℝ v) x)
    (hp : DifferentiableAt ℝ p x) (hq : DifferentiableAt ℝ q x) :
    DifferentiableAt ℝ (reciprocalFlux μ u p v q) x := by
  rw [reciprocalFlux_eq_sub]
  exact (differentiableAt_stress_mulVec μ hu hp hv₁).sub
    (differentiableAt_stress_mulVec μ hv hq hu₁)

/-- The reciprocal flux of `C^{k+1}` velocities and `C^k` pressures is `C^k`. -/
theorem contDiffAt_reciprocalFlux (μ : ℝ) {k : WithTop ℕ∞} {u v : (ι → ℝ) → ι → ℝ}
    {p q : (ι → ℝ) → ℝ} {x : ι → ℝ} (hu : ContDiffAt ℝ (k + 1) u x)
    (hv : ContDiffAt ℝ (k + 1) v x) (hp : ContDiffAt ℝ k p x) (hq : ContDiffAt ℝ k q x) :
    ContDiffAt ℝ k (reciprocalFlux μ u p v q) x := by
  rw [reciprocalFlux_eq_sub]
  exact (contDiffAt_stress_mulVec μ hu hp (hv.of_le le_self_add)).sub
    (contDiffAt_stress_mulVec μ hv hq (hu.of_le le_self_add))

/-- The normal component of the work flux is the work `v · σ(u,p) ν` of the traction. -/
theorem stress_mulVec_dotProduct (μ : ℝ) (u : (ι → ℝ) → ι → ℝ) (p : (ι → ℝ) → ℝ)
    (v : (ι → ℝ) → ι → ℝ) (x ν : ι → ℝ) :
    (stress μ u p x *ᵥ v x) ⬝ᵥ ν = v x ⬝ᵥ (stress μ u p x *ᵥ ν) := by
  rw [dotProduct_comm (stress μ u p x *ᵥ v x) ν]
  exact Matrix.IsSymm.dotProduct_mulVec_comm (transpose_stress μ u p x)

/-- The normal component of the reciprocal flux is the difference of the works
`v · σ(u,p) n - u · σ(v,q) n` of the two tractions on a surface with normal `n`. -/
theorem reciprocalFlux_dotProduct (μ : ℝ) (u : (ι → ℝ) → ι → ℝ) (p : (ι → ℝ) → ℝ)
    (v : (ι → ℝ) → ι → ℝ) (q : (ι → ℝ) → ℝ) (x ν : ι → ℝ) :
    reciprocalFlux μ u p v q x ⬝ᵥ ν =
      v x ⬝ᵥ (stress μ u p x *ᵥ ν) - u x ⬝ᵥ (stress μ v q x *ᵥ ν) := by
  simp only [reciprocalFlux_def, sub_dotProduct, stress_mulVec_dotProduct]

/-- **Reciprocal flux identity.** For velocities `u`, `v` twice differentiable at `x` and
pressures `p`, `q` differentiable at `x`,
`div J = v · Div σ(u,p) - u · Div σ(v,q) - p div v + q div u`. No equation is assumed. -/
theorem trace_velocityGradient_reciprocalFlux (μ : ℝ) {u v : (ι → ℝ) → ι → ℝ}
    {p q : (ι → ℝ) → ℝ} {x : ι → ℝ} (hu₁ : DifferentiableAt ℝ u x)
    (hv₁ : DifferentiableAt ℝ v x) (hu : DifferentiableAt ℝ (fderiv ℝ u) x)
    (hv : DifferentiableAt ℝ (fderiv ℝ v) x) (hp : DifferentiableAt ℝ p x)
    (hq : DifferentiableAt ℝ q x) :
    (velocityGradient (reciprocalFlux μ u p v q) x).trace =
      v x ⬝ᵥ stressDivergence (stress μ u p) x - u x ⬝ᵥ stressDivergence (stress μ v q) x -
        p x * (velocityGradient v x).trace + q x * (velocityGradient u x).trace := by
  rw [reciprocalFlux_eq_sub, velocityGradient_sub (differentiableAt_stress_mulVec μ hu hp hv₁)
      (differentiableAt_stress_mulVec μ hv hq hu₁), trace_sub,
    trace_velocityGradient_mulVec (differentiableAt_stress_apply μ hu hp) hv₁,
    trace_velocityGradient_mulVec (differentiableAt_stress_apply μ hv hq) hu₁]
  simp only [transpose_stress]
  rw [← transpose_stress μ u p x, ← transpose_stress μ v q x, stress_def, stress_def]
  have h := trace_transpose_newtonianStress_mul_sub μ (p x) (q x) (velocityGradient u x)
    (velocityGradient v x)
  linear_combination h

/-- **Local reciprocity.** For incompressible solutions `(u,p)` with force `f` and `(v,q)` with
force `g` at `x`, of the Stokes equations with the same viscosity `μ`, the reciprocal flux
satisfies `div J = u · g - v · f`. -/
theorem trace_velocityGradient_reciprocalFlux_of_isStokesSolutionAt {μ : ℝ}
    {u v f g : (ι → ℝ) → ι → ℝ} {p q : (ι → ℝ) → ℝ} {x : ι → ℝ}
    (huf : IsStokesSolutionAt μ u p f x) (hvg : IsStokesSolutionAt μ v q g x)
    (hu₁ : DifferentiableAt ℝ u x) (hv₁ : DifferentiableAt ℝ v x)
    (hu : DifferentiableAt ℝ (fderiv ℝ u) x) (hv : DifferentiableAt ℝ (fderiv ℝ v) x)
    (hp : DifferentiableAt ℝ p x) (hq : DifferentiableAt ℝ q x) :
    (velocityGradient (reciprocalFlux μ u p v q) x).trace = u x ⬝ᵥ g x - v x ⬝ᵥ f x := by
  rw [trace_velocityGradient_reciprocalFlux μ hu₁ hv₁ hu hv hp hq,
    eq_neg_of_add_eq_zero_left huf.stressDivergence_add_eq_zero,
    eq_neg_of_add_eq_zero_left hvg.stressDivergence_add_eq_zero,
    huf.trace_velocityGradient_eq_zero, hvg.trace_velocityGradient_eq_zero,
    dotProduct_neg, dotProduct_neg]
  ring

/-- **Local reciprocity, zero-force case.** The reciprocal flux of two incompressible solutions
with zero body force at `x` is divergence free there. -/
theorem trace_velocityGradient_reciprocalFlux_eq_zero {μ : ℝ} {u v : (ι → ℝ) → ι → ℝ}
    {p q : (ι → ℝ) → ℝ} {x : ι → ℝ} (hu₀ : IsStokesSolutionAt μ u p 0 x)
    (hv₀ : IsStokesSolutionAt μ v q 0 x) (hu₁ : DifferentiableAt ℝ u x)
    (hv₁ : DifferentiableAt ℝ v x) (hu : DifferentiableAt ℝ (fderiv ℝ u) x)
    (hv : DifferentiableAt ℝ (fderiv ℝ v) x) (hp : DifferentiableAt ℝ p x)
    (hq : DifferentiableAt ℝ q x) :
    (velocityGradient (reciprocalFlux μ u p v q) x).trace = 0 := by
  rw [trace_velocityGradient_reciprocalFlux_of_isStokesSolutionAt hu₀ hv₀ hu₁ hv₁ hu hv hp hq]
  simp

end TauCeti.Stokes
