/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Plane.End.Lift
public import TauCeti.Geometry.Symplectic.Hamiltonian.TimeDependent
import TauCeti.Algebra.Ring.Periodic

/-!
# The data on the end of a PSS plane

Let `K` be a perturbation and `J` almost complex structures on the plane which, beyond a height `T₀`
of the end lift `φ(s, t) = exp (2π (s + i t))` of the positive PSS plane, are `H(t) dt` and `J_e(t)`
for a period-one Hamiltonian `H`. This file derives the properties of the end data `(H, J_e)` from
those of `K` and `J`: they are as smooth, and `J_e` has period one in `t`.

The end of the negative PSS plane of `H` is a positive end for the reversed data `-H(-t)` and
`J_e(-t)`: the end lifts of the two planes differ by `(s, t) ↦ (-s, -t)`, and the one-periodic
orbits of `-H(-t)` are those of `H` run backwards. This file proves the statement on the lifts, and
that the reversed Hamiltonian has nondegenerate orbits in a set when `H` has.

## Main results

* `TauCeti.Floer.PSSPlane.periodic_endStructure_of_eq`: the end structures have period one.
* `TauCeti.Floer.PSSPlane.contDiff_and_periodic_endData`: the regularity and the periodicity of the
  end data.
* `TauCeti.Floer.PSSPlane.realChart_negative_cylindricalEndLift_neg`: the end lift of the negative
  plane in terms of that of the positive plane.
* `TauCeti.SymplecticForm.forall_isNondegenerateFixedPt_timeDependentHamiltonianFlow_reverse`: if
  the one-periodic orbits of `H` in a set are nondegenerate, then so are those of `-H(-t)`.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  ends of the PSS planes.
-/

public section

open Function
open TauCeti.Complex (realChart)
open scoped NNReal Manifold

namespace TauCeti

namespace Floer.PSSPlane

/-- The end lift of the negative plane at `(-s, -t)` is that of the positive plane at `(s, t)`. -/
theorem realChart_negative_cylindricalEndLift_neg (s t : ℝ) :
    realChart negative.cylindricalEndLift (-s, -t) =
      realChart positive.cylindricalEndLift (s, t) := by
  simp [TauCeti.Complex.realChart_apply, cylindricalEndLift_negative, ← map_neg]

/-- **End structures have period one.** If a map `J` of the plane, read in the end lift, is beyond
the height `T₀` a function `J_e(t)` of the end coordinate `t`, then `J_e` has period one. -/
theorem periodic_endStructure_of_eq {X : Type*} {J : ℝ × ℝ → X} {Je : ℝ → X} {T₀ : ℝ}
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (realChart positive.cylindricalEndLift ζ) = Je ζ.2) :
    Periodic Je 1 :=
  periodic_of_forall_comp_eq (realChart_cylindricalEndLift_add_one positive T₀)
    fun t ↦ hJeq (T₀, t) le_rfl

/-- **The end data are as regular as the data of the plane.** Beyond the height `T₀` of the end of
the positive plane, let the perturbation `K` be `H(t) dt`, for a `1`-periodic `H`, and let the
structures `J` read in the end lift be `J_e(t)`. If `K` is `Cⁿ` and `J` is `Cᵐ`, then `H` is `Cⁿ`
and `J_e` is `Cᵐ`, and `J_e` has period one. -/
theorem contDiff_and_periodic_endData {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] {K : ℂ → X → ℂ →L[ℝ] ℝ} {H : ℝ → X → ℝ} {T₀ : ℝ}
    {J : ℝ × ℝ → X → AlmostComplexStructure X} {Je : ℝ → X → AlmostComplexStructure X}
    {m n : WithTop ℕ∞}
    (hKH : ∀ w x, w ≠ 0 → T₀ ≤ (positive.endCoord w).re →
      K w x = H (positive.endCoord w).im x • positive.endAngularForm w)
    (hH : Periodic H 1)
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
    (hKs : ContDiff ℝ n (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1))
    (hKt : ContDiff ℝ n (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I))
    (hJ : ContDiff ℝ m
      (fun p : (ℝ × ℝ) × X ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)) :
    ContDiff ℝ n (uncurry H) ∧
      ContDiff ℝ m (fun p : ℝ × X ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap) ∧
      Periodic Je 1 :=
  ⟨contDiff_uncurry_of_forall_eq_smul_endAngularForm (p := positive) (T₀ := T₀)
      (by simpa using hKH) hH hKs hKt,
    contDiff_uncurry_endStructure_of_eq (fun ζ hζ ↦ hJeq ζ hζ.le) hJ,
    periodic_endStructure_of_eq hJeq⟩

end Floer.PSSPlane

namespace SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **Nondegeneracy of the orbits in a set passes to the reversed Hamiltonian.** Let `H` be a
one-periodic, jointly `C²` Hamiltonian whose suspended vector field is globally Lipschitz. If every
one-periodic orbit of `H` in a set `B` is nondegenerate, then so is every one-periodic orbit in `B`
of the reversed Hamiltonian `-H_{-t}`: run backwards, it is an orbit of `H` in `B`. -/
theorem forall_isNondegenerateFixedPt_timeDependentHamiltonianFlow_reverse
    (omega : SymplecticForm V) {H : ℝ → V → ℝ} {K K' : ℝ≥0}
    (hX : LipschitzWith K (omega.timeDependentHamiltonianSuspension H))
    (hX' : LipschitzWith K' (omega.timeDependentHamiltonianSuspension fun t y ↦ -H (-t) y))
    (hH : ContDiff ℝ 2 (uncurry H)) (hHp : Periodic H 1) {B : Set V}
    (hnd : ∀ x : ℝ → V, Periodic x 1 →
      (∀ t, HasDerivAt x (omega.hamiltonianVectorField (H t) (x t)) t) → (∀ t, x t ∈ B) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (omega.timeDependentHamiltonianFlow H hX 0 1) (x 0))
    (x : ℝ → V) (hxp : Periodic x 1)
    (hx : ∀ t, HasDerivAt x (omega.hamiltonianVectorField (fun y ↦ -H (-t) y) (x t)) t)
    (hxB : ∀ t, x t ∈ B) :
    IsNondegenerateFixedPt 𝓘(ℝ, V)
      (omega.timeDependentHamiltonianFlow (fun t y ↦ -H (-t) y) hX' 0 1) (x 0) :=
  omega.isNondegenerateFixedPt_timeDependentHamiltonianFlow_reverse hX hX' hH hHp hxp hx <| by
    simpa only [neg_zero] using hnd (fun t ↦ x (-t)) hxp.comp_neg
      (omega.hasDerivAt_comp_neg_of_hasDerivAt_hamiltonianVectorField_reverse hx) fun t ↦ hxB (-t)

end SymplecticForm

end TauCeti
