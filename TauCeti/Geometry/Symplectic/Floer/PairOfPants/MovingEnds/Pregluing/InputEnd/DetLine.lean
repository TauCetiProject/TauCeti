/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.Pregluing.InputEnd
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.BandChart.Gluing.DetLine
import TauCeti.Algebra.Ring.Periodic
import TauCeti.Analysis.Normed.Operator.Prod
import TauCeti.Analysis.Sobolev.Strip.Glued.Basic
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.Gluing.DetLine
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Coprod

/-!
# The determinant line along a sphere with moving input ends pre-glued at an input end

A sphere with moving input ends is the plane minus the centers `c j` of its input ends, with
nonzero complex scales `a j`, and an output end at `∞`; the associativity family of the
pair-of-pants product lives on such spheres. The input end `i` is the end `0` of the pair of pants
moved by `A(w) = c i + a i w`, read in the chart `ψ_i = A ∘ φ'_0`
(`TauCeti.Floer.movingEndChart c a (some i)`). At the boundary of a one-dimensional moduli space a
member `u` breaks off a Floer cylinder `v` at the input end `i`, and the orientation of the glued
solutions near the broken configuration `(u, v)` must be the product of the orientations of the
pieces. Orientations of moduli spaces are orientations of the determinant lines of their linearized
operators, so the product is an isomorphism

`det D_u ⊗ det D_v ≃ det D_w`

for the realizations `D_u : W^{1,2}_0 → L²` on the sphere minus the centers (for the weight
`TauCeti.Floer.movingEndsWeight c`), `D_v : W^{1,2}(ℝ × S¹, V) → L²` of the end datum `H(t) dt`
along `v`, and `D_w` along a map `w` glued from `u` and `v` at the input end, such as the pre-glued
map `w_R = preglueAffineEnd (c i) (a i) 0 x u v R` (`TauCeti.Floer.preglueAffineEnd`).

Read in the chart `ψ_i`, the operator of the cylinder piece is `D_v` followed by the rotation of
`J_i(t)` along `v` by the unit tangent `|a i|⁻¹ a i τ₀` of the input end
(`TauCeti.Floer.movingEndsInputUnitTangent`), where `τ₀` is the unit tangent of `φ'_0`. For a scale
`a i` that is not a positive real number this is not the rotation of the end chart of a puncture of
the pair of pants (`TauCeti.Floer.endModelRotation`), along which the isomorphism of a pair of pants
(`TauCeti.SymplecticForm.preglueEndDetLineEquiv`) is built. The isomorphism at an input end is the
gluing isomorphism of a Floer cylinder read through a rotation by unit vectors
(`TauCeti.SymplecticForm.rotationEndGluingDetLineEquiv`), for the band chart of the input end `i`
(`TauCeti.Floer.movingEndBandChart` at the end `some i`), its far-end transfer
(`TauCeti.Floer.movingEndFarTransfer`) and the unit tangent of the input end. This file proves, in
the namespace `TauCeti.SymplecticForm`:

* **Independence of the right inverse**
  (`eventually_forall_exists_pos_rotationEndGluingDetLineEquiv_apply_eq_smul_of_movingEnds`). For
  every bound `C₁` and every large gluing parameter `R`, the isomorphisms along `w_R` built from
  any two right inverses of `D_{w_R}` of norm at most `C₁` differ by a positive factor. Right
  inverses of norm bounded independently of `R` exist
  (`exists_eventually_exists_rightInverse_floerConformalSobolevOperator_preglueAffineEnd_of_`
  `movingEnds`), so for long necks the glued orientation is well defined. This is the independence
  at an end of a sphere with moving input ends
  (`TauCeti.Floer.exists_forall_ge_exists_pos_endGluingDetLineEquiv_apply_eq_smul_of_movingEnds`)
  at the input end `i`, applied to the coefficient fields of `D_u`, of `D_v` read in the chart and
  of `D_{w_R}`, which satisfy its hypotheses by
  `exists_forall_pos_eventually_floerConformalJetCoeff_preglueAffineEnd_glued_of_movingEnds`.

This is the counterpart at an input end of the statement at the output end,
`eventually_forall_exists_pos_preglueEndDetLineEquiv_apply_eq_smul_of_movingEnds`. The target is a
symplectic vector space.

## Main results

* `eventually_forall_exists_pos_rotationEndGluingDetLineEquiv_apply_eq_smul_of_movingEnds`, in the
  namespace `TauCeti.SymplecticForm`: for long necks the glued orientation along a sphere with
  moving input ends pre-glued at an input end does not depend on the right inverse.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Sections 3.3
  and A.2 (linear gluing and determinant line bundles).
* A. Floer and H. Hofer, *Coherent orientations for periodic orbit problems in symplectic
  geometry*, Math. Z. 212 (1993), 13–38 (gluing of determinant lines along necks).
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on spheres with moving punctures in the associativity of the pair-of-pants
  product, and on gluing Floer cylinders to their ends.
-/

public section

open Set Function Filter Topology MeasureTheory TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped ENNReal NNReal TensorProduct

namespace TauCeti.SymplecticForm

open Floer ContinuousLinearMap

-- Stabilized kernels `(D₁.coprod D₂).ker` are finite-dimensional when `D₁.ker` and `Λ` are.
attribute [local instance] finiteDimensional_ker_coprod

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ι : Type*} [Fintype ι]

/-- **For long necks the glued orientation of regular pieces along a sphere with moving input
ends pre-glued at an input end does not depend on the right inverse.** Let the scales `a j` be
nonzero and the discs `|w - c j| < |a j| / 2` pairwise disjoint and contained in the disc
`|w| ≤ 2 exp (2π)`. Let `(J, K)`, `u`, `x` and `v` be as in
`exists_forall_pos_eventually_floerConformalJetCoeff_preglueAffineEnd_glued_of_movingEnds`: data on
the sphere minus the centers which beyond the height `T₀ > 0` of the input end `i` read as the end
datum `H(t) dt` with the structures `J_i(t)`, a map `u` solving the Floer equation there and
converging exponentially to the orbit `x`, and a Floer cylinder `v` of the end datum breaking off
there. Let `D_u` and `D_v` have bounded right inverses `Q_u` and `Q_v` and finite-dimensional
kernels, as for regular pieces, and fix a bound `C₁`. For every large gluing parameter `R` and any
two right inverses `Q` and `Q'` of the linearized operator `D_{w_R}` along
`w_R = preglueAffineEnd (c i) (a i) 0 x u v R` with `‖Q‖ ≤ C₁` and `‖Q'‖ ≤ C₁`, the gluing
isomorphisms `det D_u ⊗ det D_v ≃ det D_{w_R}` built from `Q` and from `Q'`
(`TauCeti.SymplecticForm.rotationEndGluingDetLineEquiv` for the band chart, the far-end transfer
and the unit tangent of the input end `i`) differ by a positive factor, so they carry an orientation
of `det D_u ⊗ det D_v` to the same orientation of `det D_{w_R}`. Here `h` and `h'` are the
bijectivity of the kernel gluing maps along `Q` and `Q'`, which the isomorphisms take as
hypotheses; it holds for every large `R` and every such right inverse
(`eventually_forall_projKerOfRightInverse_endPreglue_bijective_preglueAffineEnd_of_movingEnds`),
and such right inverses exist for a suitable `C₁` and every large `R`
(`exists_eventually_exists_rightInverse_floerConformalSobolevOperator_preglueAffineEnd_of_`
`movingEnds`). -/
theorem eventually_forall_exists_pos_rotationEndGluingDetLineEquiv_apply_eq_smul_of_movingEnds
    (ω : SymplecticForm V) {c a : ι → ℂ} (ha : ∀ j, a j ≠ 0)
    (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ j, ‖c j‖ + ‖a j‖ / 2 ≤ 2 * Real.exp (2 * Real.pi)) (i : ι)
    {K : ℂ → V → ℂ →L[ℝ] ℝ} {H : ℝ → V → ℝ} {T₀ : ℝ} (hT₀ : 0 < T₀)
    (hKH : ∀ w y, T₀ ≤ zero.endSign * (zero.endCoord w).re →
      (K (c i + a i * w) y).comp (ContinuousLinearMap.mul ℝ ℂ (a i)) =
        H (zero.endCoord w).im y • zero.endAngularForm w)
    (hH : Periodic H 1) (hHs : ContDiff ℝ 2 (uncurry H)) {Ji : ℝ → V → AlmostComplexStructure V}
    (hJi : ContDiff ℝ 1 fun p : ℝ × V ↦ (Ji p.1 p.2).toLinearMap.toContinuousLinearMap)
    {J : ℝ × ℝ → V → AlmostComplexStructure V}
    (hJ : ∀ z ∈ {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠ c j}, ∀ y, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, y))
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (movingEndChart c a (some i) ζ) = Ji ζ.2)
    (hKs : ∀ z ∈ {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠ c j}, ∀ y,
      ContDiffAt ℝ 2 (uncurry fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1) (z, y))
    (hKt : ∀ z ∈ {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠ c j}, ∀ y,
      ContDiffAt ℝ 2 (uncurry fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I) (z, y))
    {x : ℝ → V} (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V}
    (hu : ContDiffOn ℝ 1 u {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠ c j})
    (hF : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (movingEndChart c a (some i) ζ) (u (movingEndChart c a (some i) ζ)))
      (ω.perturbedFDeriv (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I) u
        (movingEndChart c a (some i) ζ) : ℝ × ℝ →ₗ[ℝ] V))
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Ji p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H p.2) v z = 0)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Ji p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H p.2) v ζ‖ ≤ Bv)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖u (movingEndChart c a (some i) (s, t)) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ movingEndChart c a (some i)) (s, t) -
        (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤ C * Real.exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
        C * Real.exp (κ * s))
    (hM : MemLp (ω.floerConformalJetCoeff (movingEndsWeight c)
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I) u) ∞
        (volume.restrict {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠ c j}))
    {Qu : Lp V 2 (volume.restrict {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠ c j}) →L[ℝ]
      ConformalSobolev.H1 V {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠ c j}
        (movingEndsWeight c)}
    (hQu : (ω.floerConformalSobolevOperator
      {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠ c j} (movingEndsWeight c)
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I) u).comp Qu =
        ContinuousLinearMap.id ℝ _)
    {Qv : Lp V 2 StripSobolev.stripMeasure →L[ℝ] CylinderSobolev.W1p V 2}
    (hQv : (ω.floerSobolevOperator 2 (fun p y ↦ (Ji p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H p.2) v).comp Qv = ContinuousLinearMap.id ℝ _)
    [FiniteDimensional ℝ (ω.floerConformalSobolevOperator
      {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠ c j} (movingEndsWeight c)
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I) u).ker]
    [FiniteDimensional ℝ (ω.floerSobolevOperator 2
      (fun p y ↦ (Ji p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
      (fun p ↦ H p.2) v).ker]
    (C₁ : ℝ) :
    ∀ᶠ R in atTop,
      ∀ (Q Q' : Lp V 2 (volume.restrict {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠ c j})
          →L[ℝ] ConformalSobolev.H1 V
            {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠ c j} (movingEndsWeight c))
        (hQ : Function.RightInverse Q (ω.floerConformalSobolevOperator
          {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠ c j} (movingEndsWeight c)
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1)
          (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I)
          (preglueAffineEnd (c i) (a i) zero x u v R)))
        (hQ' : Function.RightInverse Q' (ω.floerConformalSobolevOperator
          {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠ c j} (movingEndsWeight c)
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1)
          (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I)
          (preglueAffineEnd (c i) (a i) zero x u v R))),
        ‖Q‖ ≤ C₁ → ‖Q'‖ ≤ C₁ →
        ∀ h h',
          ∃ c' : ℝ, 0 < c' ∧ ∀ t,
            rotationEndGluingDetLineEquiv ω (Hv := fun p ↦ H p.2)
                (hHs.comp (contDiff_fst.snd.prodMk contDiff_snd)) hJi
                (continuous_movingEndsInputUnitTangent (a i))
                (fst_movingEndsInputUnitTangent_sq_add_snd_sq (ha i))
                (movingEndBandChart c a (some i) fun j _ ↦ ha j)
                (movingEndFarTransfer ha hsep hout (some i)) hv hvB
                (rightInverse_of_comp hQu).surjective (rightInverse_of_comp hQv).surjective R hQ'
                h' t =
              c' • rotationEndGluingDetLineEquiv ω (Hv := fun p ↦ H p.2)
                (hHs.comp (contDiff_fst.snd.prodMk contDiff_snd)) hJi
                (continuous_movingEndsInputUnitTangent (a i))
                (fst_movingEndsInputUnitTangent_sq_add_snd_sq (ha i))
                (movingEndBandChart c a (some i) fun j _ ↦ ha j)
                (movingEndFarTransfer ha hsep hout (some i)) hv hvB
                (rightInverse_of_comp hQu).surjective (rightInverse_of_comp hQv).surjective R hQ
                h t := by
  -- The structures `J_i(t)` have period one, as the chart of the input end does.
  have hJip : Periodic Ji 1 := periodic_of_forall_comp_eq
    (fun t ↦ movingEndChart_add_one _ _ _ T₀ t) fun t ↦ hJeq (T₀, t) le_rfl
  obtain ⟨hNm, hMG, hNG, B, hglued⟩ :=
    exists_forall_pos_eventually_floerConformalJetCoeff_preglueAffineEnd_glued_of_movingEnds ω ha
      hsep i hT₀ hKH hH hHs hJi hJip hJ hJeq hKs hKt hx hxp hu hF hv hvp hvF hvB hκ hux hdux hvx
      hdvx hM
  have hHv : ContDiff ℝ 2 (uncurry fun (p : ℝ × ℝ) ↦ H p.2) :=
    hHs.comp (contDiff_fst.snd.prodMk contDiff_snd)
  have hτc := continuous_movingEndsInputUnitTangent (a i)
  have hτ := fst_movingEndsInputUnitTangent_sq_add_snd_sq (ha i)
  obtain ⟨hRot, hRot', hFv⟩ := ω.memLp_rotation_and_floerJetCoeff hHv hJi hv hτc hτ hvB
  have := finiteDimensional_ker_jetOperator_floerConformalJetCoeff
    {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠ c j} (movingEndsWeight c) ω
    (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
    (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1)
    (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I) u
  have := Module.Finite.equiv (LinearEquiv.ofEq _ _
    (ω.ker_jetOperator_rotation_comp_floerJetCoeff hHv hJi hv hτc hτ hvB).symm)
  -- The right inverses of the pieces stabilized by the zero maps on `Unit`, the one of `D_v` read
  -- in the chart of the input end.
  rw [floerConformalSobolevOperator_def] at hQu
  rw [floerSobolevOperator_def] at hQv
  have hQ₁ := (coprod_zero_comp_prod_zero (M₂ := Unit) _ Qu).trans hQu
  have hQ₂ := (coprod_zero_comp_prod_zero (M₂ := Unit) _ _).trans
    (jetOperator_comp_comp_operatorMultiplication_eq_id hRot hRot' hFv
      (.of_forall fun ζ ↦ (Ji ζ.2 (v ζ)).rotation_comp_rotation_neg (hτ ζ)) hQv)
  -- The independence of the right inverse at the input end `i`, for the coefficient fields of
  -- `D_u`, of the cylinder piece and of `D_{w_R}`.
  obtain ⟨δ, hδ, R₀, hR₀⟩ :=
    exists_forall_ge_exists_pos_endGluingDetLineEquiv_apply_eq_smul_of_movingEnds ha hsep hout
      (some i) hM hNm hMG hNG (T := 0) (fun σ ↦ StripSobolev.ae_zero_apply_eq_zero σ)
      (fun σ ↦ StripSobolev.ae_zero_apply_eq_zero σ) hQ₁ hQ₂ B C₁
  filter_upwards [hglued δ hδ, eventually_ge_atTop R₀] with R ⟨hM', hMB, hcore, hend⟩ hR
  intro Q Q' hQ hQ' hQn hQ'n h h'
  exact exists_pos_rotationEndGluingDetLineEquiv_apply_eq_smul_of_endGluingDetLineEquiv ω hHv hJi
    hτc hτ _ _ hv hvB _ _ R hQ hQ' (hR₀ R hR _ hM' hMB hcore hend _ _
      (rightInverse_prod_zero_coprod_endGluedStabilizer_zero ω
        (movingEndBandChart c a (some i) fun j _ ↦ ha j) R hQ)
      (rightInverse_prod_zero_coprod_endGluedStabilizer_zero ω
        (movingEndBandChart c a (some i) fun j _ ↦ ha j) R hQ')
      (by rwa [opNorm_prod_zero]) (by rwa [opNorm_prod_zero])) h h'

end TauCeti.SymplecticForm
