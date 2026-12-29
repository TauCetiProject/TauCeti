/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Plane.End.Lift
import TauCeti.Algebra.Ring.Periodic

/-!
# The data on the end of a PSS plane

Let `K` be a perturbation and `J` almost complex structures on the plane which, beyond a height `T₀`
of the end lift `φ(s, t) = exp (2π (s + i t))` of the positive PSS plane, are `H(t) dt` and `J_e(t)`
for a period-one Hamiltonian `H`. This file derives the properties of the end data `(H, J_e)` from
those of `K` and `J`: they are as smooth, `J_e` has period one in `t`, and `J_e` is compatible with
a symplectic form, or tamed by it, where `J` is.

## Main results

* `TauCeti.Floer.PSSPlane.periodic_endStructure_of_eq`: the end structures have period one.
* `TauCeti.SymplecticForm.compatible_endStructure_of_eq` and
  `TauCeti.SymplecticForm.tames_endStructure_of_eq`: the end structures are compatible with a
  symplectic form, or tamed by it, at the points where the structures on the plane are.
* `TauCeti.Floer.PSSPlane.contDiff_and_periodic_endData`: the regularity and the periodicity of the
  end data.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  ends of the PSS planes.
-/

public section

open Function
open TauCeti.Complex (realChart)

namespace TauCeti

namespace Floer.PSSPlane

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

open Floer.PSSPlane

/-- Let `J` be almost complex structures which beyond the height `T₀` of the end lift are a family
`J_e(t)` of the end coordinate. If at the target point `x` they are compatible with `ω`, then so are
the end structures `J_e(t)` at `x`. -/
theorem compatible_endStructure_of_eq {W : Type*} [AddCommGroup W] [Module ℝ W]
    {ω : SymplecticForm W} {J : ℝ × ℝ → W → AlmostComplexStructure W}
    {Je : ℝ → W → AlmostComplexStructure W} {T₀ : ℝ} {x : W}
    (hJc : ∀ z, ω.Compatible (J z x))
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
    (t : ℝ) : ω.Compatible (Je t x) := by
  rw [← hJeq (T₀, t) le_rfl]
  exact hJc _

/-- Let `J` be almost complex structures which beyond the height `T₀` of the end lift are a family
`J_e(t)` of the end coordinate. If at the target point `x` they are tamed by `ω`, then so are the
end structures `J_e(t)` at `x`. -/
theorem tames_endStructure_of_eq {W : Type*} [AddCommGroup W] [Module ℝ W]
    {ω : SymplecticForm W} {J : ℝ × ℝ → W → AlmostComplexStructure W}
    {Je : ℝ → W → AlmostComplexStructure W} {T₀ : ℝ} {x : W} (hJt : ∀ z, ω.Tames (J z x))
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
    (t : ℝ) : ω.Tames (Je t x) := by
  rw [← hJeq (T₀, t) le_rfl]
  exact hJt _

end SymplecticForm

end TauCeti
