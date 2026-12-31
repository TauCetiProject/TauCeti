/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Chart
public import TauCeti.Geometry.Symplectic.Floer.Plane.End.Lift
import TauCeti.Geometry.Symplectic.Floer.Plane.End.Data
import TauCeti.Geometry.Symplectic.Floer.Plane.Orbit.Manifold

/-!
# The almost complex structures on the end of a PSS plane in a manifold

Let `J(z, x)` be almost complex structures on a manifold `M`, parametrized by the plane, which on
the end of a PSS plane `p` with end sign `ε` are structures `J_e(t)` that do not depend on the
height. Read in the end lift of the positive plane they are `J_e(ε t)`. This file shows that these
structures inherit the properties of `J`: they are as regular in the charts of `M`, they are tamed
by a two-form if `J` is, and they have period one. These are the hypotheses on the structures of
the Floer cylinders which break off along the end.

## Main results

In the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`:

* `contDiffOn_and_tames_and_periodic_endStructure`: the statement for the positive plane.
* `apply_eq_and_contDiffOn_and_tames_and_periodic_endStructure`: the statement for a plane of either
  sign, with the reading of `J` on the end of the positive plane.
* `contDiffOn_and_tames_and_periodic_endStructure_of_apply_eq`: the statement for the structures
  `J_e` themselves on a plane of either sign.

The corresponding results for a symplectic vector space are in
`TauCeti.Geometry.Symplectic.Floer.Plane.End.Data`.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  ends of the PSS planes.
-/

public section

open Function Set
open TauCeti.Complex (realChart)
open scoped Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer Floer.PSSPlane

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M]
  [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M} {T₀ : ℝ} {n : WithTop ℕ∞}
  {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {Jₑ : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}

/-- **The structures on the end of the positive plane.** Structures `J(z, x)` on the plane which are
`J_e(t)` at the image of `(s, t)`, `s ≥ T₀`, under the end lift of the positive plane determine
`J_e`, which is as regular as `J` in the charts of `M`, tamed by `ω` if `J` is, and of period
one. -/
theorem contDiffOn_and_tames_and_periodic_endStructure (hω : ω.IsNondegenerate)
    (hJ : ∀ α, ContDiffOn ℝ n (almostComplexInChartAt I α J) (univ ×ˢ (extChartAt I α).target))
    (hJt : ∀ z x, (hω.symplecticFormAt x).Tames (J z x))
    (hJe : ∀ s t x, T₀ ≤ s → J (realChart positive.cylindricalEndLift (s, t)) x = Jₑ t x) :
    (∀ α, ContDiffOn ℝ n (almostComplexInChartAt I α Jₑ) (univ ×ˢ (extChartAt I α).target)) ∧
      (∀ t x, (hω.symplecticFormAt x).Tames (Jₑ t x)) ∧ Periodic Jₑ 1 :=
  ⟨fun α ↦ contDiffOn_almostComplexInChartAt_end (hJ α) hJe, fun t x ↦ hJe T₀ t x le_rfl ▸ hJt _ x,
    periodic_endStructure_of_eq fun ζ hζ ↦ funext (hJe ζ.1 ζ.2 · hζ)⟩

/-- **The structures on the end of a PSS plane, read on the end of the positive plane.** Let the
structures `J(z, x)` on the plane be `J_e(t)` at the image of `(s, t)`, `ε s ≥ T₀`, under the end
lift of the PSS plane `p` with end sign `ε`. Then they are `J_e(ε t)` at the image of `(s, t)`,
`s ≥ T₀`, under that of the positive plane, and the structures `J_e(ε t)` are as regular as `J` in
the charts of `M`, tamed by `ω` if `J` is, and of period one. -/
theorem apply_eq_and_contDiffOn_and_tames_and_periodic_endStructure (hω : ω.IsNondegenerate)
    {p : PSSPlane}
    (hJ : ∀ α, ContDiffOn ℝ n (almostComplexInChartAt I α J) (univ ×ˢ (extChartAt I α).target))
    (hJt : ∀ z x, (hω.symplecticFormAt x).Tames (J z x))
    (hJe : ∀ ζ : ℝ × ℝ, T₀ ≤ p.endSign * ζ.1 → ∀ y,
      J (realChart p.cylindricalEndLift ζ) y = Jₑ ζ.2 y) :
    (∀ s t y, T₀ ≤ s →
        J (realChart positive.cylindricalEndLift (s, t)) y = Jₑ (p.endSign * t) y) ∧
      (∀ α, ContDiffOn ℝ n (almostComplexInChartAt I α fun t ↦ Jₑ (p.endSign * t))
        (univ ×ˢ (extChartAt I α).target)) ∧
      (∀ t x, (hω.symplecticFormAt x).Tames (Jₑ (p.endSign * t) x)) ∧
      Periodic (fun t ↦ Jₑ (p.endSign * t)) 1 := by
  have h (s t : ℝ) (y : M) (hs : T₀ ≤ s) :
      J (realChart positive.cylindricalEndLift (s, t)) y = Jₑ (p.endSign * t) y :=
    congrFun (p.apply_realChart_positive_cylindricalEndLift_eq (fun ζ hζ ↦ funext (hJe ζ hζ))
      (ζ := (s, t)) hs) y
  exact ⟨h, hω.contDiffOn_and_tames_and_periodic_endStructure hJ hJt h⟩

/-- **The structures on the end of a PSS plane.** Structures `J(z, x)` on the plane which are
`J_e(t)` at the image of `(s, t)`, `ε s ≥ T₀`, under the end lift of the PSS plane `p` with end sign
`ε` determine `J_e`, which is as regular as `J` in the charts of `M`, tamed by `ω` if `J` is, and of
period one. -/
theorem contDiffOn_and_tames_and_periodic_endStructure_of_apply_eq (hω : ω.IsNondegenerate)
    {p : PSSPlane}
    (hJ : ∀ α, ContDiffOn ℝ n (almostComplexInChartAt I α J) (univ ×ˢ (extChartAt I α).target))
    (hJt : ∀ z x, (hω.symplecticFormAt x).Tames (J z x))
    (hJe : ∀ ζ : ℝ × ℝ, T₀ ≤ p.endSign * ζ.1 → ∀ y,
      J (realChart p.cylindricalEndLift ζ) y = Jₑ ζ.2 y) :
    (∀ α, ContDiffOn ℝ n (almostComplexInChartAt I α Jₑ) (univ ×ˢ (extChartAt I α).target)) ∧
      (∀ t x, (hω.symplecticFormAt x).Tames (Jₑ t x)) ∧ Periodic Jₑ 1 := by
  obtain ⟨-, hs, ht, hp⟩ :=
    hω.apply_eq_and_contDiffOn_and_tames_and_periodic_endStructure hJ hJt hJe
  -- Undo the reflection `t ↦ ε t`, an involution.
  have hε (t : ℝ) : p.endSign * (p.endSign * t) = t := by
    rw [← mul_assoc, endSign_mul_endSign, one_mul]
  refine ⟨fun α ↦ ?_, fun t x ↦ hε t ▸ ht (p.endSign * t) x, ?_⟩
  · simpa only [hε] using contDiffOn_almostComplexInChartAt_comp (f := (p.endSign * ·))
      (S := univ ×ˢ (extChartAt I α).target) (hs α) (contDiff_const.mul contDiff_id)
      fun _ hq ↦ ⟨mem_univ _, hq.2⟩
  · cases p
    · simpa using hp
    · simpa [Periodic, add_comm] using fun t ↦ (hp (-t - 1)).symm

end TauCeti.SmoothTwoForm.IsNondegenerate
