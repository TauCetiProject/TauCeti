/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Associativity
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.Pregluing.Kernel

/-!
# The kernel along the associativity family pre-glued at its output end

The associativity family `K_τ = TauCeti.Floer.associativityPerturbation H Hout G G' L τ` lives on
spheres with three input ends at the moving punctures `c_i = associativityCenter f τ i`, of scales
`a_i = associativityScale f τ i` for the plumbing factor `f = e^{-2πL} / 4`, and an output end at
`∞`, charted by the positive end chart `φ'_∞`. At the boundary of the one-dimensional moduli spaces
of the family, a member `u` at a fixed parameter `τ` breaks off a Floer cylinder `v` at the output
end. Gluing the broken configuration starts from the map `w_R = preglueEnd ∞ x u v R` pre-glued at
the output end (`TauCeti.Floer.preglueEnd`), and the expected tangent space of the glued solutions
near `w_R`, with `τ` fixed, is the kernel of the realization `D_{w_R} : W^{1,2}_0 → L²` of the
linearized Floer operator of `K_τ` along `w_R`, on the sphere minus the centers for the weight
`TauCeti.Floer.movingEndsWeight`.

This file identifies that kernel for a rigid regular member glued to a regular Floer cylinder of
index one: it is the line spanned by the glued translation of the cylinder, for every long neck,
by the theorem
`exists_eventually_ker_floerConformalSobolevOperator_preglueEnd_eq_span_singleton_of_associativity`
in the namespace `TauCeti.SymplecticForm`. It is the identification of the kernel at the output
end of a sphere with moving input ends,
`exists_eventually_ker_floerConformalSobolevOperator_preglueEnd_eq_span_singleton_of_movingEnds`
in the same namespace, applied to the configuration at `τ`:

* the configuration has nonzero scales, disjoint input discs and centers in the disc
  `|w| ≤ 2 exp (2π)`
  (`TauCeti.Floer.associativityScale_ne_zero_and_pairwise_add_le_norm_sub_and_norm_add_le`);
* the family is `C²` off the centers (`TauCeti.Floer.contDiffAt_uncurry_associativityPerturbation`);
* beyond the height `2` of the output end it is the pair-of-pants datum whose only nonzero
  Hamiltonian is `Hout`
  (`TauCeti.Floer.associativityPerturbation_eq_pairOfPantsPerturbation_single_inf`), whose end
  Hamiltonian in the positive end chart is `H'(t, y) = -Hout(-t, y)`.

The target is a symplectic vector space. The input ends of the family are not treated here.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the associativity of the pair-of-pants product through spheres with moving
  input ends, and on gluing Floer cylinders to their ends.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Chapter 10,
  on the kernel of the linearized operator along a pre-glued curve.
-/

public section

open Set Function Filter MeasureTheory Real TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped ENNReal NNReal

namespace TauCeti.SymplecticForm

open Floer ContinuousLinearMap

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {H : Fin 3 → ℝ → V → ℝ} {Hout G G' : ℝ → V → ℝ} {L : ℝ}

/-- **The kernel along a rigid member of the associativity family glued to an index-one cylinder
at its output end.** Let the Hamiltonians `H i`, `Hout`, `G` and `G'` be jointly `C²` of period
one, let `L > 4`, and let `K_τ` be the associativity family at the parameter `τ`, on the sphere
minus the centers `c_i`, with output-end chart `φ'_∞`. Let `J` be `C¹` on the sphere minus the
centers jointly with the target point and equal beyond the height `2` of `φ'_∞` to the `C¹` family
`J_∞(t)`. Let `u` be `C¹` on the sphere minus the centers and solve the Floer equation of `K_τ`
beyond the height `2` of the output end, and let `v` be a `C³` Floer cylinder for `J_∞(t)` and the
end Hamiltonian `H'(t, y) = -Hout(-t, y)`, of period one in `t`, with bounded coefficients.
Suppose that `u ∘ φ'_∞` converges in `C¹` at the exponential rate `κ > 0` to an orbit `x` of `H'`
as `s → ∞`, and `v` as `s → -∞`, and that the coefficient field of `D_u` is essentially bounded.
Suppose that the realizations `D_u : W^{1,2}_0 → L²`, on the sphere minus the centers for the
weight `TauCeti.Floer.movingEndsWeight`, and `D_v : W^{1,2}(ℝ × S¹) → L²` have bounded right
inverses, that `D_u` has zero kernel and `D_v` a one-dimensional kernel, that `v` is not
stationary, `∂s v ≠ 0` somewhere, and that the jet of `∂s v` is square integrable on the cylinder.

Then the class `ξ` of the jet of `∂s v` is a nonzero element of `W^{1,2}`, and for every bound
`C₁`, every large gluing parameter `R` and every right inverse `Q` of the linearized operator
`D_{w_R}` of `K_τ` along `w_R = preglueEnd ∞ x u v R` with `‖Q‖ ≤ C₁`, the kernel of `D_{w_R}` is
the line spanned by the glued translation `p - Q (D_{w_R} p)`, `p = transfer (β_R ξ(· - 2R, ·))`
the pregluing of `(0, ξ)` along the far-end transfer `TauCeti.Floer.movingEndFarTransfer` of the
output end of the configuration at `τ`. -/
theorem
exists_eventually_ker_floerConformalSobolevOperator_preglueEnd_eq_span_singleton_of_associativity
    (ω : SymplecticForm V) (hL : 4 < L) (τ : ℝ) (hH : ∀ i, Periodic (H i) 1)
    (hHs : ∀ i, ContDiff ℝ 2 (uncurry (H i))) (hHout : Periodic Hout 1)
    (hHouts : ContDiff ℝ 2 (uncurry Hout)) (hG : Periodic G 1) (hGs : ContDiff ℝ 2 (uncurry G))
    (hG' : Periodic G' 1) (hG's : ContDiff ℝ 2 (uncurry G'))
    {Jout : ℝ → V → AlmostComplexStructure V}
    (hJout : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jout p.1 p.2).toLinearMap.toContinuousLinearMap)
    {J : ℝ × ℝ → V → AlmostComplexStructure V}
    (hJ : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i) → ∀ y, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, y))
    (hJoutq : ∀ ζ : ℝ × ℝ, 2 < ζ.1 → J (positiveEndChart inf ζ) = Jout ζ.2)
    {x : ℝ → V} (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (fun y ↦ -Hout (-t) y) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V}
    (hu : ContDiffOn ℝ 1 u {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i})
    (hFout : ∀ ζ : ℝ × ℝ, 2 < ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (positiveEndChart inf ζ) (u (positiveEndChart inf ζ)))
      (ω.perturbedFDeriv
        (fun z y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦
          associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y Complex.I)
        u (positiveEndChart inf ζ) : ℝ × ℝ →ₗ[ℝ] V))
    (hv : ContDiff ℝ 3 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Jout p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p y ↦ -Hout (-p.2) y) v z = 0)
    {Bv : ℝ}
    (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Jout p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p y ↦ -Hout (-p.2) y) v ζ‖ ≤ Bv)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ positiveEndChart inf) (s, t) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ positiveEndChart inf) (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (fun y ↦ -Hout (-t) y) (x t))‖ ≤ C * Real.exp (-(κ * s)))
    (hvx' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (fun y ↦ -Hout (-t) y) (x t))‖ ≤ C * Real.exp (κ * s))
    (hM : MemLp (ω.floerConformalJetCoeff
        (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦
          associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y Complex.I)
        u) ∞ (volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}))
    {Qu : Lp V 2 (volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}) →L[ℝ]
      ConformalSobolev.H1 V {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}
        (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))}
    (hQu : (ω.floerConformalSobolevOperator {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}
        (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦
          associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y Complex.I)
        u).comp Qu = ContinuousLinearMap.id ℝ _)
    {Qv : Lp V 2 StripSobolev.stripMeasure →L[ℝ] CylinderSobolev.W1p V 2}
    (hQv : (ω.floerSobolevOperator 2
      (fun p y ↦ (Jout p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
      (fun p y ↦ -Hout (-p.2) y) v).comp Qv = ContinuousLinearMap.id ℝ _)
    (hDu : (ω.floerConformalSobolevOperator {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}
        (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦
          associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y Complex.I)
        u).ker = ⊥)
    (hj : MemLp (StripSobolev.jet fun z ↦ fderiv ℝ v z (1, 0)) 2 StripSobolev.stripMeasure)
    (hne : ∃ z, fderiv ℝ v z (1, 0) ≠ 0)
    (hdim : Module.finrank ℝ (ω.floerSobolevOperator 2
      (fun p y ↦ (Jout p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
      (fun p y ↦ -Hout (-p.2) y) v).ker = 1) :
    ∃ ξ : CylinderSobolev.W1p V 2, ξ ≠ 0 ∧
      (ξ : Lp (V × V × V) 2 StripSobolev.stripMeasure) =
        hj.toLp (StripSobolev.jet fun z ↦ fderiv ℝ v z (1, 0)) ∧
      ∀ C₁ : ℝ, ∀ᶠ R in atTop,
        ∀ (Q : Lp V 2 (volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
              associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}) →L[ℝ]
            ConformalSobolev.H1 V {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
              associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}
              (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)))
          (hQ : Function.RightInverse Q (ω.floerConformalSobolevOperator
            {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
              associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}
            (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z y ↦
              associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
            (fun z y ↦
              associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y
                Complex.I)
            (preglueEnd inf x u v R))),
          ‖Q‖ ≤ C₁ →
          (ω.floerConformalSobolevOperator
            {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
              associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}
            (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z y ↦
              associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
            (fun z y ↦
              associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y
                Complex.I)
            (preglueEnd inf x u v R)).ker =
            ℝ ∙ ((ω.floerConformalSobolevOperator
                {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
                  associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}
                (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))
                (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
                (fun z y ↦
                  associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
                (fun z y ↦
                  associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y
                    Complex.I)
                (preglueEnd inf x u v R)).projKerOfRightInverse Q hQ
              (ConformalBandChart.endPreglue (S₁ := Unit) (S₂ := Unit)
                (movingEndFarTransfer
                  (associativityScale_ne_zero_and_pairwise_add_le_norm_sub_and_norm_add_le
                    (L := L) (by linarith) τ).1
                  (associativityScale_ne_zero_and_pairwise_add_le_norm_sub_and_norm_add_le
                    (L := L) (by linarith) τ).2.1
                  (associativityScale_ne_zero_and_pairwise_add_le_norm_sub_and_norm_add_le
                    (L := L) (by linarith) τ).2.2 none)
                R ((0, ()), (ξ, ()))).1 :
              ConformalSobolev.H1 V {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
                associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}
                (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))) := by
  have hcfg := associativityScale_ne_zero_and_pairwise_add_le_norm_sub_and_norm_add_le (L := L)
    (by linarith) τ
  -- In the positive end chart the end Hamiltonian of the datum with output Hamiltonian `Hout` is
  -- `H'(t, y) = -Hout(-t, y)`.
  have hE (t : ℝ) : positiveEndHamiltonian (Pi.single inf Hout) inf t = fun y ↦ -Hout (-t) y := by
    funext y
    simp [positiveEndHamiltonian_apply, endSign_inf]
  -- Beyond the height `2` of the output end the family is the pair-of-pants datum of `Hout`.
  have hK (ζ : ℝ × ℝ) (hζ : 3 ≤ ζ.1) :
      associativityPerturbation H Hout G G' L τ
          (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) =
        pairOfPantsPerturbation (Pi.single inf Hout)
          (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) := by
    refine associativityPerturbation_eq_pairOfPantsPerturbation_single_inf (by linarith) τ hHout ?_
    rw [← fst_positiveEndCoord, fst_positiveEndCoord_positiveEndChart]
    linarith
  -- The structures on the output end have period one, as the end chart does.
  have hJoutp : Periodic Jout 1 := fun t ↦ by
    rw [← hJoutq (3, t + 1) (by norm_num), ← hJoutq (3, t) (by norm_num), positiveEndChart_add_one]
  -- The Hamiltonians of the datum with output Hamiltonian `Hout` have period one.
  have hHq (q : Puncture) : Periodic ((Pi.single inf Hout : Puncture → ℝ → V → ℝ) q) 1 := by
    rcases eq_or_ne q inf with rfl | hq
    · simpa using hHout
    · rw [Pi.single_eq_of_ne hq]
      exact fun _ ↦ rfl
  exact
    exists_eventually_ker_floerConformalSobolevOperator_preglueEnd_eq_span_singleton_of_movingEnds
    ω (H := Pi.single inf Hout) hHq (by simpa using hHouts) hJout hJoutp hcfg.1 hcfg.2.1 hcfg.2.2
    (fun z hz ↦ hJ z hz) (T₀ := 3) (by norm_num) (fun ζ hζ ↦ hJoutq ζ (by linarith))
    (fun z hz y ↦ contDiffAt_uncurry_associativityPerturbation hH hHs hHout hHouts hG hGs hG' hG's
      hL hz y 1)
    (fun z hz y ↦ contDiffAt_uncurry_associativityPerturbation hH hHs hHout hHouts hG hGs hG' hG's
      hL hz y Complex.I)
    (fun ζ hζ ↦ by simp only [hK ζ hζ, and_self]) (by simpa only [hE] using hx) hxp hu
    (fun ζ hζ ↦ hFout ζ (by linarith)) hv hvp (by simpa only [hE] using hvF)
    (by simpa only [hE] using hvB) hκ hux' (by simpa only [hE] using hdux') hvx'
    (by simpa only [hE] using hdvx') hM hQu (by simpa only [hE] using hQv) hDu hj hne
    (by rw [funext fun p : ℝ × ℝ ↦ hE p.2]; exact hdim)

end TauCeti.SymplecticForm
