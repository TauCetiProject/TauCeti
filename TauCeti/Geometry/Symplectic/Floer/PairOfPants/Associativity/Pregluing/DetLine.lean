/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.ContDiff.Prod
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Associativity
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.Pregluing.DetLine
import TauCeti.Algebra.Ring.Periodic
import TauCeti.Analysis.Normed.Operator.Prod
import TauCeti.Analysis.Sobolev.Strip.Glued.Basic
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.Gluing.DetLine
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.Kernel

/-!
# The determinant line along the associativity family pre-glued at its output end

The associativity family `K_τ = TauCeti.Floer.associativityPerturbation H Hout G G' L τ` lives on
spheres with three input ends at the moving punctures `c_i = associativityCenter f τ i`, of scales
`a_i = associativityScale f τ i` for the plumbing factor `f = e^{-2πL} / 4`, and an output end at
`∞`, charted by the positive end chart `φ'_∞`. At the boundary of the one-dimensional moduli spaces
of the family, a member `u` at a fixed parameter `τ` breaks off a Floer cylinder `v` at the output
end. Counting these boundaries with signs, as the associativity of the pair-of-pants product
requires, needs the orientation of the glued solutions near the broken configuration `(u, v)` to
be the product of the orientations of the pieces. Orientations of moduli spaces are orientations
of the determinant lines of their linearized operators, so the product is an isomorphism

`det D_u ⊗ det D_v ≃ det D_w`

for the realizations `D_u : W^{1,2}_0 → L²` on the sphere minus the centers (for the weight
`TauCeti.Floer.movingEndsWeight`), `D_v : W^{1,2}(ℝ × S¹, V) → L²` of the end datum
`H'(t, y) = -Hout(-t, y)` along `v`, and `D_w` along a map `w` glued from `u` and `v` at the output
end, such as the pre-glued map `w_R = preglueEnd ∞ x u v R` (`TauCeti.Floer.preglueEnd`). For
regular pieces, `D_u` and `D_v` onto, it is the gluing isomorphism of a Floer cylinder into an end,
`TauCeti.SymplecticForm.preglueEndDetLineEquiv`, for the puncture `∞`, the chart of the output end
as a band chart of the sphere minus the centers (`TauCeti.Floer.movingEndBandChart` at the end
`none`) and the far-end transfer `TauCeti.Floer.movingEndFarTransfer` of the configuration at `τ`.
It takes as a hypothesis that the pregluing of the kernels followed by the projection
`p ↦ p - Q (D_w p)` along a right inverse `Q` of `D_w` is a bijection
`ker D_u × ker D_v ≃ ker D_w`, as it is along `w_R` for long necks and right inverses of bounded
norm (`eventually_forall_projKerOfRightInverse_endPreglue_bijective_preglueEnd_of_associativity`).
Right inverses of norm bounded independently of `R` exist
(`exists_eventually_exists_rightInverse_floerConformalSobolevOperator_preglueEnd_of_associativity`).

This file proves that for long necks this glued orientation is well defined
(`eventually_forall_exists_pos_preglueEndDetLineEquiv_apply_eq_smul_of_associativity`, in the
namespace `TauCeti.SymplecticForm`): for every bound `C₁` and every large `R`, the isomorphisms
built from any two right inverses of `D_{w_R}` of norm at most `C₁` differ by a positive factor.
It is the independence along a sphere with moving input ends pre-glued at its output end,
`eventually_forall_exists_pos_preglueEndDetLineEquiv_apply_eq_smul_of_movingEnds` in the same
namespace, for the configuration at `τ`:

* the configuration has nonzero scales, disjoint input discs and centers in the disc
  `|w| ≤ 2 exp (2π)`
  (`TauCeti.Floer.associativityScale_ne_zero_and_pairwise_add_le_norm_sub_and_norm_add_le`);
* the family is `C²` off the centers (`TauCeti.Floer.contDiffAt_uncurry_associativityPerturbation`);
* beyond the height `2` of the output end it is the pair-of-pants datum whose only nonzero
  Hamiltonian is `Hout` (`TauCeti.Floer.associativityPerturbation_components_positiveEndChart_inf`),
  whose end Hamiltonian in the positive end chart is `H'(t, y) = -Hout(-t, y)`
  (`TauCeti.Floer.positiveEndHamiltonian_single_inf`).

The isomorphisms are stated for the end Hamiltonian `H'` itself, as are the kernel and the right
inverses along the family, rather than for its form `positiveEndHamiltonian (Pi.single ∞ Hout) ∞`
in the moving-ends statements. The target is a symplectic vector space, and the input ends are not
treated here.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the associativity of the pair-of-pants product through spheres with moving
  input ends, and on gluing Floer cylinders to their ends.
* A. Floer and H. Hofer, *Coherent orientations for periodic orbit problems in symplectic
  geometry*, Math. Z. 212 (1993), 13–38 (gluing of determinant lines along necks).
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Sections 3.3
  and A.2 (linear gluing and determinant line bundles).
-/

public section

open Set Function Filter Topology MeasureTheory Real TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped ENNReal

namespace TauCeti.SymplecticForm

open Floer ContinuousLinearMap StripSobolev

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {H : Fin 3 → ℝ → V → ℝ} {Hout G G' : ℝ → V → ℝ} {L : ℝ}

/-- **For long necks the glued orientation of regular pieces along the associativity family
pre-glued at its output end does not depend on the right inverse.** Under the hypotheses of
`exists_eventually_exists_rightInverse_floerConformalSobolevOperator_preglueEnd_of_associativity`,
let `D_u` and `D_v` have bounded right inverses `Q_u` and `Q_v` and finite-dimensional kernels, as
for regular pieces, and fix a bound `C₁`. For every large gluing parameter `R` and any two right
inverses `Q` and `Q'` of the linearized operator `D_{w_R}` of `K_τ` along
`w_R = preglueEnd ∞ x u v R` with `‖Q‖ ≤ C₁` and `‖Q'‖ ≤ C₁`, the gluing isomorphisms
`det D_u ⊗ det D_v ≃ det D_{w_R}` built from `Q` and from `Q'`
(`TauCeti.SymplecticForm.preglueEndDetLineEquiv` for the chart of the output end as a band chart of
the sphere minus the centers and the far-end transfer `TauCeti.Floer.movingEndFarTransfer` of the
configuration at `τ`) differ by a positive factor, so they carry an orientation of
`det D_u ⊗ det D_v` to the same orientation of `det D_{w_R}`. Here `h` and `h'` are the
bijectivity of the kernel gluing maps along `Q` and `Q'`, which the isomorphisms take as
hypotheses; it holds for every large `R` and every such right inverse
(`eventually_forall_projKerOfRightInverse_endPreglue_bijective_preglueEnd_of_associativity`). -/
theorem eventually_forall_exists_pos_preglueEndDetLineEquiv_apply_eq_smul_of_associativity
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
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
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
    (hQu : (ω.floerConformalSobolevOperator
        {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}
        (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ associativityPerturbation H Hout G G' L τ
          (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ associativityPerturbation H Hout G G' L τ
          (Complex.equivRealProdCLM.symm z) y Complex.I)
        u).comp Qu =
        ContinuousLinearMap.id ℝ _)
    {Qv : Lp V 2 stripMeasure →L[ℝ] CylinderSobolev.W1p V 2}
    (hQv : (ω.floerSobolevOperator 2
        (fun p y ↦ (Jout p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun p y ↦ -Hout (-p.2) y) v).comp Qv =
        ContinuousLinearMap.id ℝ _)
    [FiniteDimensional ℝ (ω.floerConformalSobolevOperator
        {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}
        (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ associativityPerturbation H Hout G G' L τ
          (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ associativityPerturbation H Hout G G' L τ
          (Complex.equivRealProdCLM.symm z) y Complex.I)
        u).ker]
    [FiniteDimensional ℝ (ω.floerSobolevOperator 2
        (fun p y ↦ (Jout p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun p y ↦ -Hout (-p.2) y) v).ker]
    (C₁ : ℝ) :
    ∀ᶠ R in atTop,
      ∀ (Q Q' : Lp V 2 (volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
            associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}) →L[ℝ]
          ConformalSobolev.H1 V {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
            associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}
            (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)))
        (hQ : Function.RightInverse Q (ω.floerConformalSobolevOperator
          {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
            associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}
          (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z y ↦ associativityPerturbation H Hout G G' L τ
            (Complex.equivRealProdCLM.symm z) y 1)
          (fun z y ↦ associativityPerturbation H Hout G G' L τ
            (Complex.equivRealProdCLM.symm z) y Complex.I)
          (preglueEnd inf x u v R)))
        (hQ' : Function.RightInverse Q' (ω.floerConformalSobolevOperator
          {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
            associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}
          (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z y ↦ associativityPerturbation H Hout G G' L τ
            (Complex.equivRealProdCLM.symm z) y 1)
          (fun z y ↦ associativityPerturbation H Hout G G' L τ
            (Complex.equivRealProdCLM.symm z) y Complex.I)
          (preglueEnd inf x u v R))),
        ‖Q‖ ≤ C₁ → ‖Q'‖ ≤ C₁ →
        ∀ h h',
          ∃ c' : ℝ, 0 < c' ∧ ∀ t,
            preglueEndDetLineEquiv ω inf
                (movingEndBandChart _ _ none fun i _ ↦
                  (associativityScale_ne_zero_and_pairwise_add_le_norm_sub_and_norm_add_le
                    (L := L) (by linarith) τ).1 i)
                (movingEndFarTransfer
                  (associativityScale_ne_zero_and_pairwise_add_le_norm_sub_and_norm_add_le
                    (L := L) (by linarith) τ).1
                  (associativityScale_ne_zero_and_pairwise_add_le_norm_sub_and_norm_add_le
                    (L := L) (by linarith) τ).2.1
                  (associativityScale_ne_zero_and_pairwise_add_le_norm_sub_and_norm_add_le
                    (L := L) (by linarith) τ).2.2 none)
                (hHouts.uncurry_neg_comp_neg.uncurry_comp_snd :
                  ContDiff ℝ 2 (uncurry fun (p : ℝ × ℝ) (y : V) ↦ -Hout (-p.2) y))
                hJout hv hvB (rightInverse_of_comp hQu).surjective
                (rightInverse_of_comp hQv).surjective R hQ' h' t =
              c' • preglueEndDetLineEquiv ω inf
                (movingEndBandChart _ _ none fun i _ ↦
                  (associativityScale_ne_zero_and_pairwise_add_le_norm_sub_and_norm_add_le
                    (L := L) (by linarith) τ).1 i)
                (movingEndFarTransfer
                  (associativityScale_ne_zero_and_pairwise_add_le_norm_sub_and_norm_add_le
                    (L := L) (by linarith) τ).1
                  (associativityScale_ne_zero_and_pairwise_add_le_norm_sub_and_norm_add_le
                    (L := L) (by linarith) τ).2.1
                  (associativityScale_ne_zero_and_pairwise_add_le_norm_sub_and_norm_add_le
                    (L := L) (by linarith) τ).2.2 none)
                (hHouts.uncurry_neg_comp_neg.uncurry_comp_snd :
                  ContDiff ℝ 2 (uncurry fun (p : ℝ × ℝ) (y : V) ↦ -Hout (-p.2) y))
                hJout hv hvB (rightInverse_of_comp hQu).surjective
                (rightInverse_of_comp hQv).surjective R hQ h t := by
  have hcfg := associativityScale_ne_zero_and_pairwise_add_le_norm_sub_and_norm_add_le (L := L)
    (by linarith) τ
  -- The end Hamiltonian of the output end in the positive end chart is `H'(t, y) = -Hout(-t, y)`.
  have hE := positiveEndHamiltonian_single_inf Hout
  have hHv : ContDiff ℝ 2 (uncurry fun (p : ℝ × ℝ) (y : V) ↦ -Hout (-p.2) y) :=
    hHouts.uncurry_neg_comp_neg.uncurry_comp_snd
  -- The coefficient fields of `D_{w_R}` are glued from those of `D_u` and of the cylinder piece.
  obtain ⟨hN, hMG, hNG, B, hglued⟩ :=
    exists_forall_pos_eventually_floerConformalJetCoeff_preglueEnd_glued_of_movingEnds ω
      (H := Pi.single inf Hout) (hHout.piSingle_apply inf) (by simpa using hHouts) hJout
      (fun i ↦ (le_add_of_nonneg_right (by positivity)).trans (hcfg.2.2 i)) (fun z hz ↦ hJ z hz)
      (T₀ := 3) (by norm_num) (fun ζ hζ ↦ hJoutq ζ (by linarith))
      (fun z hz y ↦ contDiffAt_uncurry_associativityPerturbation hH hHs hHout hHouts hG hGs hG'
        hG's hL hz y 1)
      (fun z hz y ↦ contDiffAt_uncurry_associativityPerturbation hH hHs hHout hHouts hG hGs hG'
        hG's hL hz y Complex.I)
      (fun _ hζ ↦ associativityPerturbation_components_positiveEndChart_inf (by linarith) τ hHout
        (by linarith))
      (by simpa only [hE] using hx) hxp hu (fun ζ hζ ↦ hFout ζ (by linarith)) hv hvp
      (by simpa only [hE] using hvF) (by simpa only [hE] using hvB) hκ hux'
      (by simpa only [hE] using hdux') hvx' (by simpa only [hE] using hdvx') hM
  simp only [hE] at hN hMG hNG hglued
  have := finiteDimensional_ker_jetOperator_floerConformalJetCoeff
    {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}
    (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)) ω
    (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
    (fun z y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
    (fun z y ↦
      associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y Complex.I) u
  have := finiteDimensional_ker_jetOperator_endModelRotation_comp_floerJetCoeff_of_contDiff ω inf
    hHv hJout hv hvB
  -- The right inverses of the pieces stabilized by the zero maps on `Unit`.
  obtain ⟨⟨_, hQ₁⟩, _, hQ₂⟩ :=
    exists_comp_eq_id_coprod_zero_of_comp_eq_id ω inf hHv hJout hv hvB hQu hQv
  -- The independence of the right inverse at the output end, for the coefficient fields of `D_u`,
  -- of the cylinder piece and of `D_{w_R}`.
  obtain ⟨δ, hδ, R₀, hR₀⟩ :=
    exists_forall_ge_exists_pos_endGluingDetLineEquiv_apply_eq_smul_of_movingEnds hcfg.1
      hcfg.2.1 hcfg.2.2 none hM hN
      (by simpa only [movingEndChart_none, transferCoeff_movingEndBandChart_none] using hMG)
      hNG (T := 0) (fun σ ↦ ae_zero_apply_eq_zero σ) (fun σ ↦ ae_zero_apply_eq_zero σ) hQ₁ hQ₂ B C₁
  filter_upwards [hglued δ hδ, eventually_ge_atTop R₀] with R ⟨hM', hMB, hcore, hend⟩ hR
  intro Q Q' hQ hQ' hQn hQ'n h h'
  exact exists_pos_preglueEndDetLineEquiv_apply_eq_smul_of_endGluingDetLineEquiv ω inf _ _ _ hJout
    hv hvB _ _ R hQ hQ' (hR₀ R hR _ hM' hMB (by simpa only [movingEndCoord_none] using hcore)
      (by simpa only [movingEndChart_none, transferCoeff_movingEndBandChart_none] using hend) _ _
      (rightInverse_prod_zero_coprod_endGluedStabilizer_zero ω _ R hQ)
      (rightInverse_prod_zero_coprod_endGluedStabilizer_zero ω _ R hQ')
      (by rwa [opNorm_prod_zero]) (by rwa [opNorm_prod_zero])) h h'

end TauCeti.SymplecticForm
