/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Circle.NonlinearODE
public import TauCeti.Geometry.Symplectic.Floer.AsymptoticOperator
import TauCeti.Geometry.Symplectic.Hamiltonian.Variation

/-!
# The loop operator of an orbit as a linearization

Let `(E, ω)` be a finite-dimensional complex vector space with a real symplectic form, and `H` a
one-periodic, jointly `C²` time-dependent Hamiltonian, with Hamiltonian vector fields
`X_{H_t}`, `ω(X_{H_t}, ·) = dH_t`. Read on the circle `ℝ / ℤ`, the field `X_{H_t}` and its spatial
derivative `dX_{H_t}` are continuous maps on `(ℝ / ℤ) × E`
(`TauCeti.SymplecticForm.exists_continuousMap_eq_hamiltonianVectorField`). So the operator

`γ ↦ γ' - X_{H_t}(γ)`,  `H¹(E) → H⁰(E)`

on one-periodic Sobolev loops, `TauCeti.CircleSobolev.vectorFieldOperator`, is defined, and it is
`C¹`. Up to the pointwise complex structure, this is the `L²` gradient of the action functional,
and its zeros are the one-periodic orbits of `H`.

At a zero, an orbit `x`, its derivative is the loop operator `ζ ↦ ζ' - dX_{H_t}(x(t)) ζ` of the
linearized Hamiltonian equation. So, when the suspended vector field
`ω.timeDependentHamiltonianSuspension H` is globally Lipschitz, which the time-one map requires,
the derivative is invertible exactly when the orbit is nondegenerate, that is, when `x(0)` is a
nondegenerate fixed point of the time-one map
(`TauCeti.SymplecticForm.isInvertible_fderiv_vectorFieldOperator_iff_isNondegenerateFixedPt`).
So the nondegenerate one-periodic orbits are exactly the zeros at which the operator is
transverse to zero.

## Main results

* `TauCeti.SymplecticForm.exists_continuousMap_eq_hamiltonianVectorField`: the Hamiltonian vector
  fields of a one-periodic `C²` Hamiltonian and their spatial derivatives descend to continuous
  maps on `(ℝ / ℤ) × E`.
* `TauCeti.SymplecticForm.hasFDerivAt_hamiltonianVectorField_of_continuousMap`: the descended
  derivatives are the derivatives of the descended fields, so that
  `TauCeti.CircleSobolev.contDiff_vectorFieldOperator` applies.
* `TauCeti.SymplecticForm.isInvertible_fderiv_vectorFieldOperator_iff_isNondegenerateFixedPt`:
  when the suspended vector field is globally Lipschitz, the derivative of `γ ↦ γ' - X_{H_t}(γ)`
  at a one-periodic orbit is invertible exactly when the orbit is nondegenerate.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 1 (the gradient of the action functional) and Lecture 2 (the
  linearized operator at a nondegenerate orbit).
-/

public section

open Function
open scoped Manifold NNReal

namespace TauCeti

namespace SymplecticForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  (ω : SymplecticForm E) {H : ℝ → E → ℝ}

/-- **The Hamiltonian vector fields on the circle.** For a one-periodic, jointly `C²`
time-dependent Hamiltonian `H`, the Hamiltonian vector fields `X_{H_t}` and their spatial
derivatives `dX_{H_t}` descend to continuous maps on `(ℝ / ℤ) × E`. -/
theorem exists_continuousMap_eq_hamiltonianVectorField (hH : ContDiff ℝ 2 (uncurry H))
    (hHp : Periodic H 1) :
    ∃ (v : C(AddCircle (1 : ℝ) × E, E)) (D : C(AddCircle (1 : ℝ) × E, E →L[ℝ] E)),
      (∀ (t : ℝ) x, v (t, x) = ω.hamiltonianVectorField (H t) x) ∧
        ∀ (t : ℝ) x, D (t, x) = fderiv ℝ (ω.hamiltonianVectorField (H t)) x := by
  have hq : Topology.IsQuotientMap (Prod.map ((↑) : ℝ → AddCircle (1 : ℝ)) (id : E → E)) :=
    (QuotientAddGroup.isOpenQuotientMap_mk.prodMap IsOpenQuotientMap.id).isQuotientMap
  have hXp : Periodic (fun t ↦ ω.hamiltonianVectorField (H t)) 1 := fun t ↦ by simp only [hHp t]
  have hDp : Periodic (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (H t))) 1 := fun t ↦ by
    simp only [hHp t]
  -- `(t, x) ↦ X_{H_t}(x)` is jointly `C¹`, so its spatial derivative is jointly continuous.
  have hX : ContDiff ℝ 1 fun p : ℝ × E ↦ ω.hamiltonianVectorField (H p.1) p.2 :=
    ω.contDiff_hamiltonianVectorField_uncurry (n := 1) hH
  have hD : Continuous fun p : ℝ × E ↦ fderiv ℝ (ω.hamiltonianVectorField (H p.1)) p.2 :=
    continuous_fderiv_slice_right (f := fun t ↦ ω.hamiltonianVectorField (H t)) hX
  refine ⟨⟨fun p ↦ hXp.lift p.1 p.2, hq.continuous_iff.2 ?_⟩,
    ⟨fun p ↦ hDp.lift p.1 p.2, hq.continuous_iff.2 ?_⟩, fun t x ↦ ?_, fun t x ↦ ?_⟩
  · have hXc : Continuous fun p : ℝ × E ↦ ω.hamiltonianVectorField (H p.1) p.2 := hX.continuous
    simpa only [comp_def, Prod.map_fst, Prod.map_snd, id_eq, hXp.lift_coe] using hXc
  · simpa only [comp_def, Prod.map_fst, Prod.map_snd, id_eq, hDp.lift_coe] using hD
  · simp [hXp.lift_coe]
  · simp [hDp.lift_coe]

/-- **The descended derivatives are the derivatives of the descended fields.** If `v` and `D` are
the Hamiltonian vector fields `X_{H_t}` and their spatial derivatives, read on the circle, for a
jointly `C²` Hamiltonian, then `D(t, x)` is the derivative of `v(t, ·)` at `x`. -/
theorem hasFDerivAt_hamiltonianVectorField_of_continuousMap (hH : ContDiff ℝ 2 (uncurry H))
    {v : C(AddCircle (1 : ℝ) × E, E)} {D : C(AddCircle (1 : ℝ) × E, E →L[ℝ] E)}
    (hv : ∀ (t : ℝ) x, v (t, x) = ω.hamiltonianVectorField (H t) x)
    (hD : ∀ (t : ℝ) x, D (t, x) = fderiv ℝ (ω.hamiltonianVectorField (H t)) x)
    (t : AddCircle (1 : ℝ)) (x : E) : HasFDerivAt (fun y ↦ v (t, y)) (D (t, x)) x := by
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective t
  have hs : (fun y ↦ v (s, y)) = ω.hamiltonianVectorField (H s) := funext (hv s)
  rw [hs, hD]
  exact ((ω.contDiff_hamiltonianVectorField_uncurry (n := 1) hH).comp
    (contDiff_const.prodMk contDiff_id)).differentiable one_ne_zero x |>.hasFDerivAt

/-- **The linearization of the Hamiltonian loop operator at an orbit.** Let `H` be a one-periodic,
jointly `C²` Hamiltonian whose suspended vector field is globally Lipschitz, and let `v` and `D`
be its Hamiltonian vector fields `X_{H_t}` and their spatial derivatives, read on the circle. At a
zero `a ∈ H¹` of `γ ↦ γ' - X_{H_t}(γ)`, whose continuous representative `x` is a one-periodic
orbit, the derivative of this operator is invertible exactly when `x(0)` is a nondegenerate fixed
point of the time-one map. -/
theorem isInvertible_fderiv_vectorFieldOperator_iff_isNondegenerateFixedPt {K : ℝ≥0}
    (hX : LipschitzWith K (ω.timeDependentHamiltonianSuspension H))
    (hH : ContDiff ℝ 2 (uncurry H)) (hHp : Periodic H 1)
    {v : C(AddCircle (1 : ℝ) × E, E)} {D : C(AddCircle (1 : ℝ) × E, E →L[ℝ] E)}
    (hv : ∀ (t : ℝ) x, v (t, x) = ω.hamiltonianVectorField (H t) x)
    (hD : ∀ (t : ℝ) x, D (t, x) = fderiv ℝ (ω.hamiltonianVectorField (H t)) x)
    {a : CircleSobolev 1 E} (ha : CircleSobolev.vectorFieldOperator 1 v a = 0) :
    (fderiv ℝ (CircleSobolev.vectorFieldOperator 1 v) a).IsInvertible ↔
      IsNondegenerateFixedPt 𝓘(ℝ, E) (ω.timeDependentHamiltonianFlow H hX 0 1)
        (CircleSobolev.toContinuousMap 1 (by norm_num) a 0) := by
  rw [CircleSobolev.fderiv_vectorFieldOperator 1
    (ω.hasFDerivAt_hamiltonianVectorField_of_continuousMap hH hv hD) a]
  set γ := CircleSobolev.toContinuousMap (E := E) 1 (by norm_num) a
  -- The continuous representative of the zero `a` is a one-periodic orbit.
  have hx (t : ℝ) : HasDerivAt (fun s : ℝ ↦ γ s) (ω.hamiltonianVectorField (H t) (γ t)) t := by
    simpa [hv] using (CircleSobolev.vectorFieldOperator_eq_zero_iff 1 v a).1 ha t
  have hxp : Periodic (fun s : ℝ ↦ γ s) 1 := fun s ↦ by simp only [AddCircle.coe_add_period]
  simpa using ω.isInvertible_loopOperator_iff_isNondegenerateFixedPt hX hH hHp hx hxp
    (S := D.comp ((ContinuousMap.id _).prodMk γ)) fun t ↦ by simp [hD]

end SymplecticForm

end TauCeti
