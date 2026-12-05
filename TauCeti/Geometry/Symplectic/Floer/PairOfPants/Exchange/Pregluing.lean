/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Pregluing.Affine
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Exchange

/-!
# Pre-gluing a Floer cylinder at the output end of the input-exchange family

The output end of the input-exchange family `TauCeti.Floer.exchangePerturbation H c` is the output
end of the pair of pants recentred at `c`, read through `z ↦ c + φ_∞(z)`: it is the end `∞` moved
by the affine map `w ↦ c + w`, so a Floer cylinder breaking off it can be pre-glued there
(`TauCeti.Floer.preglueAffineEnd`, in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Pregluing.Affine`).

* **The pre-gluing error is exponentially small.** For `0 ≤ c ≤ 1` the moved datum is
  `H_∞(t) dt` far out on the output end, so when a solution `u` of the Floer equation of the family
  converges to an orbit `x` in `C¹` at an exponential rate in the recentred chart
  `ζ ↦ φ'_∞(ζ) + (c, 0)`, the Floer operator of the pre-glued map in that chart is at most
  `C' e^{-κR}` for large `R`
  (`TauCeti.SymplecticForm.`
  `exists_eventually_norm_floerOperator_preglueAffineEnd_comp_le_of_exchange`).

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the gluing of Floer cylinders to the ends of a pair of pants and the
  family behind the commutativity of the product.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Chapter 10,
  on the pre-gluing construction and its error estimate.
-/

public section

open Filter Set Function ContinuousLinearMap TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open TauCeti.Complex (realChart realChart_ofReal_add)

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

namespace SymplecticForm

open Floer

variable [FiniteDimensional ℝ V]

/-- **The pre-gluing error at the output end of the input-exchange family.** For `0 ≤ c ≤ 1`, let
`u` solve the Floer equation of the input-exchange datum `TauCeti.Floer.exchangePerturbation H c`
at the points of the recentred output end chart `ζ ↦ φ'_∞(ζ) + (c, 0)` beyond the height `2`,
for an almost complex structure which is `J_∞(t)` there, with `J_∞` continuous, and for
one-periodic `C²` Hamiltonians `H`. Let `x` be a one-periodic orbit of the end Hamiltonian `H'_∞`
of the positive output end, and `v` a Floer cylinder for `J_∞`, `H'_∞`, of period one in `t`. If
`u` read in the recentred chart converges to `x` in `C¹` at the exponential rate `κ > 0` as
`s → ∞`, and `v` as `s → -∞`, then for every large `R` the Floer operator of the pre-glued map at
the recentred output end, read in the recentred chart, is at most `C' e^{-κR}` on
`(2, ∞) × [0, 1]`. -/
theorem exists_eventually_norm_floerOperator_preglueAffineEnd_comp_le_of_exchange
    (ω : SymplecticForm V) {H : Puncture → ℝ → V → ℝ} (hH : Periodic (H inf) 1)
    (hHs : ContDiff ℝ 2 (uncurry (H inf))) {c : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) {x : ℝ → V}
    {u v : ℝ × ℝ → V} {J : ℝ × ℝ → V → AlmostComplexStructure V}
    {Jq : ℝ → V → AlmostComplexStructure V} {C κ : ℝ}
    (hJq : ∀ ζ : ℝ × ℝ, 2 ≤ ζ.1 → J (positiveEndChart inf ζ + (c, 0)) = Jq ζ.2)
    (hJc : Continuous (uncurry fun t y ↦ (Jq t y).toLinearMap.toContinuousLinearMap))
    (hu : ∀ ζ : ℝ × ℝ, 2 < ζ.1 → DifferentiableAt ℝ u (positiveEndChart inf ζ + (c, 0)))
    (hfloer : ∀ ζ : ℝ × ℝ, 2 < ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (positiveEndChart inf ζ + (c, 0)) (u (positiveEndChart inf ζ + (c, 0))))
      (ω.perturbedFDeriv (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I) u
        (positiveEndChart inf ζ + (c, 0)) : ℝ × ℝ →ₗ[ℝ] V))
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t)) t)
    (hxper : Periodic x 1) (hκ : 0 < κ)
    (hu' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖u (positiveEndChart inf (s, t) + (c, 0)) - x t‖ ≤
        C * Real.exp (-(κ * s)))
    (hdu : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (fun ζ ↦ u (positiveEndChart inf ζ + (c, 0))) (s, t) -
        (snd ℝ ℝ ℝ).smulRight
          (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t))‖ ≤
        C * Real.exp (-(κ * s)))
    (hvd : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ v (s, t))
    (hv : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdv : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t))‖ ≤
          C * Real.exp (κ * s))
    (hvper : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1,
      ω.floerOperator (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun p ↦ positiveEndHamiltonian H inf p.2) v z = 0) :
    ∃ C', ∀ᶠ R in atTop, ∀ z ∈ Ioi 2 ×ˢ Icc (0 : ℝ) 1,
      ‖ω.floerOperator (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun p ↦ positiveEndHamiltonian H inf p.2)
        (fun ζ ↦ preglueAffineEnd c 1 inf x u v R (positiveEndChart inf ζ + (c, 0))) z‖ ≤
          C' * Real.exp (-(κ * R)) := by
  -- Far out on the output end, the input-exchange datum recentred at `c` is `H_∞(t) dt`.
  have hKH (w : ℂ) (y : V) (hw : 2 ≤ inf.endSign * (inf.endCoord w).re) :
      (exchangePerturbation H c (c + 1 * w) y).comp (ContinuousLinearMap.mul ℝ ℂ 1) =
        H inf (inf.endCoord w).im y • inf.endAngularForm w := by
    rw [endSign_inf, neg_one_mul] at hw
    rw [one_mul, add_comm, ← exchangePerturbation_add_eq_smul_endAngularForm hc₀ hc₁ hw y]
    ext v
    simp
  -- The recentred chart `w ↦ c + 1 w` is the translation by `(c, 0)`.
  have hA (z : ℝ × ℝ) : realChart (fun w ↦ (c : ℂ) + 1 * w) z = z + (c, 0) := by
    simp only [one_mul, realChart_ofReal_add]
  simp only [← hA] at hJq hu hfloer hu' hdu
  simpa only [comp_def, hA] using
    ω.exists_eventually_norm_floerOperator_preglueAffineEnd_comp_le_of_floer one_ne_zero hKH hH
      hHs hJq hJc hu hfloer hx hxper hκ hu' hdu hvd hv hdv hvper hvF

end SymplecticForm

end TauCeti
