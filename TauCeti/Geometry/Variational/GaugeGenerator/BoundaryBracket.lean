/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.Geometry.Variational.GaugeGenerator.Interval

/-!
# The boundary term in the generator bracket

The bracket of full generators is the full generator of the pointwise parameter bracket.
When Gauss holds, its value reduces to the signed endpoint pairing. The ambient bracket
is computed before imposing the constraint.

## References

* J. D. Brown and M. Henneaux, *On the Poisson brackets of differentiable generators
  in classical field theory*, J. Math. Phys. **27** (1986), 489–491, DOI 10.1063/1.527249.

The following identities are direct calculations for the interval model.
-/

public section

noncomputable section

open MeasureTheory unitInterval

namespace TauCeti.GaugeGenerator

open CotangentField

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] (B : L →L[ℝ] L →L[ℝ] L)
  (hB : ∀ a b, B a b = -B b a)
  (hJ : ∀ a b u, B a (B b u) = B (B a b) u + B b (B a u))
  {α dα β dβ : C(ℝ, L)} (q : C(ℝ, L)) {p dp : C(ℝ, StrongDual ℝ L)}
  (hα : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt α (dα x) x)
  (hβ : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt β (dβ x) x)
  (hp : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt p (dp x) x)

omit [NormedSpace ℝ L] in
private theorem restrict_add (a b : C(ℝ, L)) :
    (a + b).restrict I = a.restrict I + b.restrict I := by
  ext x
  simp

include hB hJ hα hβ hp

/-- The derivative of the `α` generator along the `β` variation is the sum of
the bulk and the signed surface term for the pointwise parameter bracket. -/
theorem fderiv_gaugeGenerator_variation_eq_bulk_add_surface :
    fderiv ℝ (gaugeGenerator B (α.restrict I) (dα.restrict I) volume) (onInterval q p)
        (variation B (β.restrict I) (dβ.restrict I) (onInterval q p)) =
      bulk B (bracket B α β) q p dp + surface ((bracket B α β).restrict I) (onInterval q p) := by
  have hd (x : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
      HasDerivAt (bracket B α β) ((bracket B dα β + bracket B α dβ) x) x := by
    simpa using hasDerivAt_bracket B (hα x hx) (hβ x hx)
  rw [bulk_add_surface _ _ _ _ _ _ hd hp,
    fderiv_gaugeGenerator_variation B _ _ _ _ volume hB hJ]
  simp only [bracket_restrict, restrict_add]

/-- On Gauss data the derivative of the `α` generator along the `β` variation
is the signed endpoint pairing of momentum with the parameter bracket. -/
theorem fderiv_gaugeGenerator_variation_eq_of_gauss_eq_zero
    (h : ∀ x ∈ I, gauss B (q x) (p x) (dp x) = 0) :
    fderiv ℝ (gaugeGenerator B (α.restrict I) (dα.restrict I) volume) (onInterval q p)
        (variation B (β.restrict I) (dβ.restrict I) (onInterval q p)) =
      p 0 (B (α 0) (β 0)) - p 1 (B (α 1) (β 1)) := by
  rw [fderiv_gaugeGenerator_variation_eq_bulk_add_surface B hB hJ q hα hβ hp]
  rw [bulk_eq_zero_of_gauss_eq_zero _ _ _ _ _ h, zero_add, surface_apply]
  simp only [onInterval_apply, ContinuousMap.restrict_apply, bracket_apply, Set.Icc.coe_zero,
    Set.Icc.coe_one]

end TauCeti.GaugeGenerator
