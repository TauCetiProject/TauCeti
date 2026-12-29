/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.Chart
public import TauCeti.Geometry.Symplectic.Floer.Pullback

/-!
# The perturbation datum of a sphere with moving input ends in its end charts

On a sphere with moving input ends all ends are read in positive end charts
(`TauCeti.Floer.movingEndChart`). This file shows that a perturbation datum which far out is
`H_i(t) dt` on the input end `i` and `H_∞(t) dt` on the output end is there `H_i(t) dt` on the input
end `i`, and `H'_∞(t) dt` with `H'_∞(t, x) = -H_∞(-t, x)` on the output end, whose positive end
chart reverses both coordinates. These are the end Hamiltonians `e.elim (fun t y ↦ -Hout (-t) y) H`
of the associativity family in `TauCeti.Geometry.Symplectic.Floer.PairOfPants.Associativity`.

## Main results

* `TauCeti.Floer.perturbationPullback_movingEndChart`: in the chart of every end the datum is the
  end Hamiltonian times `dt`.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on spheres with moving punctures in the associativity of the pair-of-pants
  product.
-/

public section

open TauCeti.ThricePuncturedSphere TauCeti.ThricePuncturedSphere.Puncture

namespace TauCeti.Floer

variable {ι X : Type*}

/-- **The datum of a sphere with moving input ends in its end charts.** Let the datum `K` be
`H_i(t) dt` beyond the height `T₀` on every input end `i`, in the coordinates of the end lift
`z ↦ c i + a i φ₀(z)`, and `H_∞(t) dt` beyond `T₀` on the output end, in those of `φ_∞`. Then in the
positive end chart of every end it is there the end Hamiltonian times `dt`: `H i` on the input end
`i`, and `(t, x) ↦ -Hout (-t) x` on the output end `none`. The datum
`TauCeti.Floer.puncturedSpherePerturbation` satisfies the hypotheses with `T₀ = 2`
(`TauCeti.Floer.puncturedSpherePerturbation_cylindricalEndLift`,
`TauCeti.Floer.puncturedSpherePerturbation_cylindricalEndLift_inf`). -/
theorem perturbationPullback_movingEndChart {K : ℂ → X → ℂ →L[ℝ] ℝ} {c a : ι → ℂ}
    {H : ι → ℝ → X → ℝ} {Hout : ℝ → X → ℝ} {T₀ : ℝ}
    (hKH : ∀ i z x v, T₀ ≤ z.re →
      K (c i + a i * zero.cylindricalEndLift z) x (a i * (deriv zero.cylindricalEndLift z * v)) =
        v.im * H i z.im x)
    (hKH' : ∀ z x v, z.re ≤ -T₀ →
      K (inf.cylindricalEndLift z) x (deriv inf.cylindricalEndLift z * v) = v.im * Hout z.im x)
    (e : Option ι) {ζ : ℝ × ℝ} (hζ : T₀ ≤ ζ.1) (v : ℝ × ℝ) :
    perturbationPullback (movingEndChart c a e)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) v ζ =
      fun x ↦ v.2 * e.elim (fun t y ↦ -Hout (-t) y) H ζ.2 x := by
  funext x
  cases e with
  | none =>
    rw [movingEndChart_none, perturbationPullback_positiveEndChart,
      perturbationPullback_endChart_eq_cylindricalEndLift]
    dsimp only
    rw [hKH' _ _ _ (by simpa using hζ)]
    simp
  | some i =>
    rw [movingEndChart_some,
      perturbationPullback_realChart K (hasDerivAt_add_mul_cylindricalEndLift _ _ _), mul_assoc,
      hKH i _ _ _ (by simpa using hζ)]
    simp

end TauCeti.Floer
