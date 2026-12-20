/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Associativity
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.Pregluing.InputEnd.DetLine

/-!
# The determinant line along the associativity family pre-glued at an input end

The associativity family `K_τ = TauCeti.Floer.associativityPerturbation H Hout G G' L τ` lives on
spheres with three input ends at the moving punctures `c_i = associativityCenter f τ i`, of complex
scales `a_i = associativityScale f τ i` for the plumbing factor `f = e^{-2πL} / 4`, and an output
end at `∞`. The input end `i` is the end `0` of the pair of pants moved by the affine map
`A_i(w) = c_i + a_i w`, read in the chart `ψ_i = A_i ∘ φ'_0`
(`TauCeti.Floer.movingEndChart c a (some i)`). At the boundary of the one-dimensional moduli spaces
of the family, at a fixed parameter `τ`, a member `u` breaks off a Floer cylinder `v` at an orbit
`x` of the input end `i`. Counting these boundaries with signs, as the associativity of the
pair-of-pants product requires, needs the orientation of the glued solutions near the broken
configuration `(u, v)` to be the product of the orientations of the pieces, through the isomorphism

`det D_u ⊗ det D_v ≃ det D_w`

of determinant lines of the linearized operators, for `D_u : W^{1,2}_0 → L²` on the sphere minus
the centers (for the weight `TauCeti.Floer.movingEndsWeight`), `D_v : W^{1,2}(ℝ × S¹, V) → L²` of
the end datum `H_i(t) dt` along `v`, and `D_w` along a map `w` glued from `u` and `v` at the input
end, such as the pre-glued map `w_R = preglueAffineEnd c_i a_i 0 x u v R`
(`TauCeti.Floer.preglueAffineEnd`). For regular pieces it is
`TauCeti.SymplecticForm.rotationEndGluingDetLineEquiv`, for the band chart of the input end `i`
(`TauCeti.Floer.movingEndBandChart` at the end `some i`), its far-end transfer
(`TauCeti.Floer.movingEndFarTransfer`) and the unit tangent of the input end
(`TauCeti.Floer.movingEndsInputUnitTangent`). It takes as a hypothesis that the pregluing of the
kernels followed by the projection `p ↦ p - Q (D_w p)` along a right inverse `Q` of `D_w` is a
bijection `ker D_u × ker D_v ≃ ker D_w`, as it is along `w_R` for long necks and right inverses of
bounded norm (`eventually_forall_projKerOfRightInverse_endPreglue_bijective_preglueAffineEnd_of_`
`associativity`).

This file proves that for long necks this glued orientation is well defined
(`eventually_forall_exists_pos_rotationEndGluingDetLineEquiv_apply_eq_smul_of_associativity`, in
the namespace `TauCeti.SymplecticForm`): for every bound `C₁` and every large `R`, the isomorphisms
built from any two right inverses of `D_{w_R}` of norm at most `C₁` differ by a positive factor.
It is the independence along a sphere with moving input ends pre-glued at an input end,
`eventually_forall_exists_pos_rotationEndGluingDetLineEquiv_apply_eq_smul_of_movingEnds` in the
same namespace, for the configuration at `τ`:

* the configuration has nonzero scales, disjoint input discs and centers in the disc
  `|w| ≤ 2 exp (2π)`
  (`TauCeti.Floer.associativityScale_ne_zero_and_pairwise_add_le_norm_sub_and_norm_add_le`);
* the family is `C²` off the centers (`TauCeti.Floer.contDiffAt_uncurry_associativityPerturbation`);
* beyond the height `2` of the input end `i` it reads as `H_i(t) dt`
  (`TauCeti.Floer.associativityPerturbation_add_mul_comp_mul_eq_smul_endAngularForm`).

This is the counterpart at the input ends of the statement at the output end,
`eventually_forall_exists_pos_preglueEndDetLineEquiv_apply_eq_smul_of_associativity`. The target is
a symplectic vector space.

## Main results

* `eventually_forall_exists_pos_rotationEndGluingDetLineEquiv_apply_eq_smul_of_associativity`, in
  the namespace `TauCeti.SymplecticForm`: for long necks the glued orientation along the
  associativity family pre-glued at an input end does not depend on the right inverse.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the associativity of the pair-of-pants product through spheres with moving
  input ends, and on gluing Floer cylinders to their ends.
* A. Floer and H. Hofer, *Coherent orientations for periodic orbit problems in symplectic
  geometry*, Math. Z. 212 (1993), 13–38 (gluing of determinant lines along necks).
-/

public section

open Set Function Filter Topology MeasureTheory TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture Real
open scoped ENNReal NNReal

namespace TauCeti.SymplecticForm

open Floer ContinuousLinearMap

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {H : Fin 3 → ℝ → V → ℝ} {Hout G G' : ℝ → V → ℝ} {L : ℝ}

/-- **For long necks the glued orientation along the associativity family pre-glued at an input
end does not depend on the right inverse.** Let the Hamiltonians `H i`, `Hout`, `G` and `G'` be
jointly `C²` of period one, let `L > 4`, and let `K_τ` be the associativity family at the parameter
`τ`, on the sphere minus the centers `c_j`, with the chart `ψ_i` of the input end `i`. Let `J` be
`C¹` on the sphere minus the centers jointly with the target point and equal beyond the height
`R₁` of `ψ_i` to the `C¹` family `J_i(t)`. Let `u` be `C¹` on the sphere minus the centers and
solve the Floer equation of `K_τ` beyond the height `R₁` of the input end, and let `v` be a `C¹`
Floer cylinder for `J_i(t)` and `H_i(t)`, of period one in `t`, with bounded coefficients. Suppose
that `u ∘ ψ_i` converges in `C¹` at the exponential rate `κ > 0` to an orbit `x` of `H_i` as
`s → ∞`, and `v` as `s → -∞`, that the coefficient field of `D_u` is essentially bounded, and that
`D_u` and `D_v` have bounded right inverses `Q_u` and `Q_v` and finite-dimensional kernels, as for
regular pieces. Fix a bound `C₁`. For every large gluing parameter `R` and any two right inverses
`Q` and `Q'` of the linearized operator `D_{w_R}` of `K_τ` along
`w_R = preglueAffineEnd c_i a_i 0 x u v R` with `‖Q‖ ≤ C₁` and `‖Q'‖ ≤ C₁`, the gluing
isomorphisms `det D_u ⊗ det D_v ≃ det D_{w_R}` built from `Q` and from `Q'`
(`TauCeti.SymplecticForm.rotationEndGluingDetLineEquiv` for the band chart, the far-end transfer
and the unit tangent of the input end `i` of the configuration at `τ`) differ by a positive factor,
so they carry an orientation of `det D_u ⊗ det D_v` to the same orientation of `det D_{w_R}`. Here
`h` and `h'` are the bijectivity of the kernel gluing maps along `Q` and `Q'`, which hold for every
large `R`
(`eventually_forall_projKerOfRightInverse_endPreglue_bijective_preglueAffineEnd_of_associativity`).
-/
theorem
    eventually_forall_exists_pos_rotationEndGluingDetLineEquiv_apply_eq_smul_of_associativity
    (ω : SymplecticForm V) (hL : 4 < L) (τ : ℝ) (i : Fin 3) (hH : ∀ i, Periodic (H i) 1)
    (hHs : ∀ i, ContDiff ℝ 2 (uncurry (H i))) (hHout : Periodic Hout 1)
    (hHouts : ContDiff ℝ 2 (uncurry Hout)) (hG : Periodic G 1) (hGs : ContDiff ℝ 2 (uncurry G))
    (hG' : Periodic G' 1) (hG's : ContDiff ℝ 2 (uncurry G'))
    {Ji : ℝ → V → AlmostComplexStructure V}
    (hJi : ContDiff ℝ 1 fun p : ℝ × V ↦ (Ji p.1 p.2).toLinearMap.toContinuousLinearMap)
    {J : ℝ × ℝ → V → AlmostComplexStructure V}
    (hJ : ∀ z : ℝ × ℝ, (∀ j, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j) → ∀ y, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, y))
    {R₁ : ℝ}
    (hJiq : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 →
      J (movingEndChart (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)
        (associativityScale (Real.exp (-(2 * π * L)) / 4) τ) (some i) ζ) = Ji ζ.2)
    {x : ℝ → V} (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H i t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V}
    (hu : ContDiffOn ℝ 1 u {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j})
    (hFin : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (movingEndChart (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)
          (associativityScale (Real.exp (-(2 * π * L)) / 4) τ) (some i) ζ)
        (u (movingEndChart (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)
          (associativityScale (Real.exp (-(2 * π * L)) / 4) τ) (some i) ζ)))
      (ω.perturbedFDeriv
        (fun z y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦
          associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y Complex.I)
        u (movingEndChart (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)
          (associativityScale (Real.exp (-(2 * π * L)) / 4) τ) (some i) ζ) :
          ℝ × ℝ →ₗ[ℝ] V))
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Ji p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H i p.2) v z = 0)
    {Bv : ℝ}
    (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Ji p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H i p.2) v ζ‖ ≤ Bv)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖u (movingEndChart (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)
        (associativityScale (Real.exp (-(2 * π * L)) / 4) τ) (some i) (s, t)) - x t‖ ≤
          C * Real.exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ movingEndChart (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)
          (associativityScale (Real.exp (-(2 * π * L)) / 4) τ) (some i)) (s, t) -
        (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H i t) (x t))‖ ≤
          C * Real.exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H i t) (x t))‖ ≤
        C * Real.exp (κ * s))
    (hM : MemLp (ω.floerConformalJetCoeff
        (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦
          associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y Complex.I)
        u) ∞ (volume.restrict {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j}))
    {Qu : Lp V 2 (volume.restrict {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j}) →L[ℝ]
      ConformalSobolev.H1 V {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j}
        (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))}
    (hQu : (ω.floerConformalSobolevOperator {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j}
      (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦
        associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y Complex.I)
      u).comp Qu = ContinuousLinearMap.id ℝ _)
    {Qv : Lp V 2 StripSobolev.stripMeasure →L[ℝ] CylinderSobolev.W1p V 2}
    (hQv : (ω.floerSobolevOperator 2 (fun p y ↦ (Ji p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H i p.2) v).comp Qv = ContinuousLinearMap.id ℝ _)
    [FiniteDimensional ℝ (ω.floerConformalSobolevOperator
      {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j}
      (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ associativityPerturbation H Hout G G' L τ
        (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ associativityPerturbation H Hout G G' L τ
        (Complex.equivRealProdCLM.symm z) y Complex.I)
      u).ker]
    [FiniteDimensional ℝ (ω.floerSobolevOperator 2
      (fun p y ↦ (Ji p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H i p.2) v).ker]
    (C₁ : ℝ) :
    ∀ᶠ R in atTop,
      ∀ (Q Q' : Lp V 2 (volume.restrict {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
            associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j}) →L[ℝ]
          ConformalSobolev.H1 V {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
            associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j}
            (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)))
        (hQ : Function.RightInverse Q
          (ω.floerConformalSobolevOperator {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
              associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j}
            (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z y ↦ associativityPerturbation H Hout G G' L τ
              (Complex.equivRealProdCLM.symm z) y 1)
            (fun z y ↦ associativityPerturbation H Hout G G' L τ
              (Complex.equivRealProdCLM.symm z) y Complex.I)
            (preglueAffineEnd (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i)
              (associativityScale (Real.exp (-(2 * π * L)) / 4) τ i) zero x u v R)))
        (hQ' : Function.RightInverse Q'
          (ω.floerConformalSobolevOperator {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
              associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j}
            (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z y ↦ associativityPerturbation H Hout G G' L τ
              (Complex.equivRealProdCLM.symm z) y 1)
            (fun z y ↦ associativityPerturbation H Hout G G' L τ
              (Complex.equivRealProdCLM.symm z) y Complex.I)
            (preglueAffineEnd (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i)
              (associativityScale (Real.exp (-(2 * π * L)) / 4) τ i) zero x u v R))),
        ‖Q‖ ≤ C₁ → ‖Q'‖ ≤ C₁ →
        ∀ h h',
          ∃ c' : ℝ, 0 < c' ∧ ∀ t,
            rotationEndGluingDetLineEquiv ω (Hv := fun p ↦ H i p.2)
                ((hHs i).comp (contDiff_fst.snd.prodMk contDiff_snd)) hJi
                (continuous_movingEndsInputUnitTangent _)
                (fst_movingEndsInputUnitTangent_sq_add_snd_sq
                  ((associativityScale_ne_zero_and_pairwise_add_le_norm_sub_and_norm_add_le
                    (L := L) (by linarith) τ).1 i))
                (movingEndBandChart (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)
                  (associativityScale (Real.exp (-(2 * π * L)) / 4) τ) (some i) fun j _ ↦
                    (associativityScale_ne_zero_and_pairwise_add_le_norm_sub_and_norm_add_le
                      (L := L) (by linarith) τ).1 j)
                (movingEndFarTransfer
                  (associativityScale_ne_zero_and_pairwise_add_le_norm_sub_and_norm_add_le
                    (L := L) (by linarith) τ).1
                  (associativityScale_ne_zero_and_pairwise_add_le_norm_sub_and_norm_add_le
                    (L := L) (by linarith) τ).2.1
                  (associativityScale_ne_zero_and_pairwise_add_le_norm_sub_and_norm_add_le
                    (L := L) (by linarith) τ).2.2 (some i))
                hv hvB (rightInverse_of_comp hQu).surjective (rightInverse_of_comp hQv).surjective R
                hQ' h' t =
              c' • rotationEndGluingDetLineEquiv ω (Hv := fun p ↦ H i p.2)
                ((hHs i).comp (contDiff_fst.snd.prodMk contDiff_snd)) hJi
                (continuous_movingEndsInputUnitTangent _)
                (fst_movingEndsInputUnitTangent_sq_add_snd_sq
                  ((associativityScale_ne_zero_and_pairwise_add_le_norm_sub_and_norm_add_le
                    (L := L) (by linarith) τ).1 i))
                (movingEndBandChart (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)
                  (associativityScale (Real.exp (-(2 * π * L)) / 4) τ) (some i) fun j _ ↦
                    (associativityScale_ne_zero_and_pairwise_add_le_norm_sub_and_norm_add_le
                      (L := L) (by linarith) τ).1 j)
                (movingEndFarTransfer
                  (associativityScale_ne_zero_and_pairwise_add_le_norm_sub_and_norm_add_le
                    (L := L) (by linarith) τ).1
                  (associativityScale_ne_zero_and_pairwise_add_le_norm_sub_and_norm_add_le
                    (L := L) (by linarith) τ).2.1
                  (associativityScale_ne_zero_and_pairwise_add_le_norm_sub_and_norm_add_le
                    (L := L) (by linarith) τ).2.2 (some i))
                hv hvB (rightInverse_of_comp hQu).surjective (rightInverse_of_comp hQv).surjective R
                hQ h t := by
  obtain ⟨ha, hsep, hout⟩ :=
    associativityScale_ne_zero_and_pairwise_add_le_norm_sub_and_norm_add_le (L := L)
      (by linarith) τ
  -- Beyond the height `max R₁ 2` of the input end `i` the family reads as `H_i(t) dt`, with the
  -- structures `J_i(t)`.
  exact eventually_forall_exists_pos_rotationEndGluingDetLineEquiv_apply_eq_smul_of_movingEnds
    ω ha hsep hout i (T₀ := max R₁ 2) (by positivity)
    (fun _ y hw ↦ associativityPerturbation_add_mul_comp_mul_eq_smul_endAngularForm (by linarith) τ
      (hH i) ((le_max_right R₁ 2).trans hw) y)
    (hH i) (hHs i) hJi (fun z hz ↦ hJ z hz) (fun ζ hζ ↦ hJiq ζ ((le_max_left _ _).trans hζ))
    (fun z hz y ↦ contDiffAt_uncurry_associativityPerturbation hH hHs hHout hHouts hG hGs hG' hG's
      hL hz y 1)
    (fun z hz y ↦ contDiffAt_uncurry_associativityPerturbation hH hHs hHout hHouts hG hGs hG' hG's
      hL hz y Complex.I)
    hx hxp hu (fun ζ hζ ↦ hFin ζ ((le_max_left _ _).trans hζ)) hv hvp hvF hvB hκ hux hdux hvx hdvx
    hM hQu hQv C₁

end TauCeti.SymplecticForm
