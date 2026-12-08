/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Covering.FundamentalGroupCircle
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Path
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.ActionAngle.Hamiltonian
public import TauCeti.Topology.Homotopy.AddCircle
import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Topology.FiberBundle.Separation

/-!
# Periodic orbits of functions of the actions on `T*Tⁿ`

Let `p > 0`, let `Tⁿ = ι → AddCircle p` be the torus and `I = (I_j)` the actions of its cotangent
bundle (`TauCeti.CotangentBundle.torusActions`), with the canonical symplectic form `ω = -dλ`. A
Hamiltonian `H = h(I)` that depends on the actions alone moves the covector `κ(θ, I)` linearly on
its invariant torus, with the frequencies `a = ∇h(I)`, `a_j = ∂h/∂I_j`
(`TauCeti.CotangentBundle.isMIntegralCurve_actionAngleCover_add_smul`). This file describes the
periodic orbits of `X_H` completely, for `h` of class `C²`: which orbits close up, in which free
homotopy class, and with which action. These are the generators of the Floer complexes of such
Hamiltonians, for instance of the radial Hamiltonians of a flat metric, from which the symplectic
homology of `T*Tⁿ` is computed.

* Every orbit of `X_H` is a linear motion: the orbit through `κ(θ, I)` is
  `t ↦ κ(θ + t a, I)` (`TauCeti.CotangentBundle.eq_actionAngleCover_add_smul_of_isMIntegralCurve`,
  in `TauCeti.Geometry.Symplectic.Cotangent.Bundle.ActionAngle.Hamiltonian`).
* The linear motion with frequencies `a` is `T`-periodic exactly when `T a ∈ p ℤ^ι`
  (`TauCeti.CotangentBundle.periodic_actionAngleCover_add_smul_iff`). So an orbit of `X_H` is
  `T`-periodic exactly when `T ∇h(I) ∈ p ℤ^ι` at its actions `I`
  (`TauCeti.CotangentBundle.periodic_iff_of_isMIntegralCurve`). This only depends on the actions,
  so the `T`-periodic orbits fill out the invariant tori `I⁻¹(I₀)` over the actions with
  `T ∇h(I₀) ∈ p ℤ^ι`: they come in `n`-dimensional families, never isolated when `n ≥ 1`.
* The free homotopy class of a `T`-periodic orbit is its vector of winding numbers in the factors
  of the torus. Over a period, the `j`-th angle turns `T a_j / p` times around its circle: the loop
  it traces has winding number `m_j` with `m_j p = T a_j`
  (`TauCeti.CotangentBundle.windingNumber_loop_proj_mul_eq_of_isMIntegralCurve`). In particular
  the `1`-periodic orbits in the class `m ∈ ℤ^ι` are those on the invariant tori over the actions
  with `∇h(I) = p m`.
* The integral of the Liouville form `λ = ∑ j, I_j dθ_j` along an orbit, minus the integral of `H`,
  is the time elapsed times `⟨I, ∇h(I)⟩ - h(I)`
  (`TauCeti.CotangentBundle.pathIntegral_sub_integral_of_isMIntegralCurve`). For a `1`-periodic
  orbit this is its Hamiltonian action `∫_γ λ - ∫₀¹ H(γ t) dt`, the action for which the
  differential of a Floer complex decreases the action; for convex `h` it is the Legendre transform
  of `h` at the frequencies `∇h(I)`. For a function `h(I) = φ(|I|)` of the Euclidean norm of the
  actions it reads `c φ'(c) - φ(c)` on the level `|I| = c`, which is the action of the orbits of a
  radial Hamiltonian on any Liouville completion
  (`TauCeti.IsLiouvilleCompletion.neg_pathIntegral_sub_integral_of_isMIntegralCurve`).

For the cotangent bundle `T*S¹` of the circle (`ι` a singleton) and a strictly convex `h`, the
`1`-periodic orbits winding `m` times around the circle are the points of the single circle
`I⁻¹(I₀)` over the action `I₀` with `h'(I₀) = p m`, when there is one; for `m = 0` they are the
constant orbits over the minimum of `h`.

## References

* V. I. Arnold, *Mathematical Methods of Classical Mechanics*, 2nd ed., Graduate Texts in
  Mathematics 60, Springer, 1989, Sections 49–51 (action–angle variables, resonant tori).
* M. Abouzaid, *Symplectic cohomology and Viterbo's theorem*, in *Free loop spaces in geometry and
  topology*, IRMA Lect. Math. Theor. Phys. 24, EMS (2015), §§1.5–1.6 (the orbits of quadratic
  Hamiltonians on cotangent bundles, indexed by the free homotopy classes of loops).
-/

public section

noncomputable section

open Bundle Function
open scoped Manifold ContDiff Topology

namespace TauCeti

namespace CotangentBundle

variable (p : ℝ) [Fact (0 < p)] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Periods of the linear motions -/

omit [DecidableEq ι] in
/-- **Periods of a linear motion on an invariant torus.** The motion `t ↦ κ(θ + t a, I)` with
frequencies `a` has period `T` exactly when `T a ∈ p ℤ^ι`, that is, when over the time `T` every
angle turns a whole number of times around its circle. -/
theorem periodic_actionAngleCover_add_smul_iff (θ I a : ι → ℝ) (T : ℝ) :
    Periodic (fun t ↦ actionAngleCover p (θ + t • a, I)) T ↔
      ∃ m : ι → ℤ, ∀ j, T * a j = m j * p := by
  refine ⟨fun h ↦ ?_, fun ⟨m, hm⟩ t ↦ ?_⟩
  · have h0 : actionAngleCover p (θ + T • a, I) = actionAngleCover p (θ, I) := by
      simpa using h 0
    obtain ⟨-, m, hm⟩ := (actionAngleCover_eq_actionAngleCover_iff p).1 h0.symm
    exact ⟨m, fun j ↦ by simpa using congrFun hm j⟩
  · -- After the time `T` the angles have moved by `p m`, which the covering map does not see.
    have : θ + (t + T) • a = (θ + t • a) + fun j ↦ m j * p := by
      ext j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← hm j]
      ring
    simp only
    rw [this, actionAngleCover_add_intCast_mul]

/-! ### Periodic orbits of a function of the actions -/

/-- **Periodic orbits of a function of the actions.** For `H = h(I)` with `h` of class `C²`, an
integral curve of `X_H` has period `T` exactly when `T ∇h(I) ∈ p ℤ^ι` at its actions `I`. Since the
actions are constant along the curve, this only depends on the invariant torus the curve lies on. -/
theorem periodic_iff_of_isMIntegralCurve {h : (ι → ℝ) → ℝ} (hh : ContDiff ℝ 2 h)
    {γ : ℝ → CotangentBundle (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (ι → AddCircle p)}
    (hγ : IsMIntegralCurve γ ((symplecticForm (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ))
      (ι → AddCircle p)).hamiltonianVectorField (h ∘ torusActions p))) (T : ℝ) :
    Periodic γ T ↔ ∃ m : ι → ℤ, ∀ j,
      T * fderiv ℝ h (torusActions p (γ 0)) (Pi.single j 1) = m j * p := by
  obtain ⟨⟨θ, I⟩, hz⟩ := surjective_actionAngleCover (ι := ι) p (γ 0)
  rw [eq_actionAngleCover_add_smul_of_isMIntegralCurve p hh hγ hz.symm]
  simp only [zero_smul, add_zero, torusActions_actionAngleCover]
  exact periodic_actionAngleCover_add_smul_iff p θ I _ T

/-- **The free homotopy class of a periodic orbit.** For `H = h(I)` with `h` of class `C²`, let `γ`
be a `T`-periodic integral curve of `X_H` with actions `I`. Over any period, the `j`-th angle of `γ`
traces a loop in its circle `AddCircle p` whose winding number `m_j` satisfies `m_j p = T ∂h/∂I_j`.
These winding numbers determine the free homotopy class of `γ`: `T*Tⁿ` deformation retracts onto
the torus, whose free homotopy classes of loops are their vectors of winding numbers. -/
theorem windingNumber_loop_proj_mul_eq_of_isMIntegralCurve {h : (ι → ℝ) → ℝ}
    (hh : ContDiff ℝ 2 h)
    {γ : ℝ → CotangentBundle (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (ι → AddCircle p)}
    (hγ : IsMIntegralCurve γ ((symplecticForm (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ))
      (ι → AddCircle p)).hamiltonianVectorField (h ∘ torusActions p)))
    {T : ℝ} (hT : Periodic γ T) (j : ι) (s : ℝ) :
    (AddCircle.windingNumber (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        ((hT.comp fun z ↦ z.proj j).loop
          ((continuous_apply j).comp ((FiberBundle.continuous_proj _ _).comp hγ.continuous)) s)))
        : ℝ) * p =
      T * fderiv ℝ h (torusActions p (γ 0)) (Pi.single j 1) := by
  obtain ⟨⟨θ, I⟩, hz⟩ := surjective_actionAngleCover (ι := ι) p (γ 0)
  have hγeq := eq_actionAngleCover_add_smul_of_isMIntegralCurve p hh hγ hz.symm
  rw [← hz, torusActions_actionAngleCover]
  -- The angle `t ↦ θ_j + (s + t T) ∂h/∂I_j` lifts the loop to `ℝ`, and moves by `T ∂h/∂I_j`.
  set v : ℝ := fderiv ℝ h I (Pi.single j 1)
  rw [AddCircle.windingNumber_eq_div _ ⟨fun t ↦ θ j + (s + t * T) * v, by fun_prop⟩
    (funext fun t ↦ by simp [hγeq, v])]
  simp only [ContinuousMap.coe_mk, Set.Icc.coe_one, Set.Icc.coe_zero]
  field_simp [(Fact.out : 0 < p).ne']
  ring

/-! ### The action of the orbits -/

/-- **The action of the orbits of a function of the actions.** For `H = h(I)` with `h` of class
`C²` and an integral curve `γ` of `X_H` with actions `I`, the integral of the Liouville form
`λ = ∑ j, I_j dθ_j` along `γ` from `a` to `b`, minus the integral of `H` along `γ`, is
`(b - a) (⟨I, ∇h(I)⟩ - h(I))`. For a `1`-periodic orbit, over one period, this is its Hamiltonian
action `∫_γ λ - ∫₀¹ H(γ t) dt`; for convex `h` it is the Legendre transform of `h` at `∇h(I)`. -/
theorem pathIntegral_sub_integral_of_isMIntegralCurve {h : (ι → ℝ) → ℝ} (hh : ContDiff ℝ 2 h)
    {γ : ℝ → CotangentBundle (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (ι → AddCircle p)}
    (hγ : IsMIntegralCurve γ ((symplecticForm (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ))
      (ι → AddCircle p)).hamiltonianVectorField (h ∘ torusActions p))) (a b : ℝ) :
    pathIntegral (liouvilleForm (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (ι → AddCircle p)).val
        γ a b - ∫ t in a..b, (h ∘ torusActions p) (γ t) =
      (b - a) * (∑ j, torusActions p (γ 0) j * fderiv ℝ h (torusActions p (γ 0)) (Pi.single j 1) -
        h (torusActions p (γ 0))) := by
  obtain ⟨⟨θ, I⟩, hz⟩ := surjective_actionAngleCover (ι := ι) p (γ 0)
  have hγeq := eq_actionAngleCover_add_smul_of_isMIntegralCurve p hh hγ hz.symm
  rw [← hz, torusActions_actionAngleCover]
  set v : ι → ℝ := fun j ↦ fderiv ℝ h I (Pi.single j 1)
  -- Along the orbit the Liouville form takes the constant value `⟨I, ∇h(I)⟩` on the velocity.
  have hlam (t : ℝ) :
      (liouvilleForm (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (ι → AddCircle p)).val (γ t)
        (fun _ ↦ Manifold.curveVelocity ((ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod
          𝓘(ℝ, (ι → ℝ) →L[ℝ] ℝ)) γ t) = ∑ j, I j * v j := by
    have hline : HasDerivAt (fun t : ℝ ↦ (θ + t • v, I)) (v, 0) t := by
      simpa using HasDerivAt.prodMk (((hasDerivAt_id t).smul_const v).const_add θ)
        (hasDerivAt_const t I)
    have hκ := (contMDiff_actionAngleCover (ι := ι) p (θ + t • v, I)).mdifferentiableAt (by simp)
    have hvel := hκ.curveVelocity_comp_mfderiv hline
    have key := mpullback_liouvilleForm_actionAngleCover_apply p (θ + t • v, I) fun _ ↦ (v, 0)
    rw [hγeq]
    refine (Eq.trans ?_ key).trans (by simp)
    exact (congrArg _ (funext fun _ ↦ hvel)).trans (mpullback_apply _ _ _ _).symm
  have hH (t : ℝ) : (h ∘ torusActions p) (γ t) = h I := by
    simp [hγeq, torusActions_actionAngleCover]
  rw [pathIntegral_def]
  simp only [hlam, hH, intervalIntegral.integral_const, smul_eq_mul]
  ring

end CotangentBundle

end TauCeti
