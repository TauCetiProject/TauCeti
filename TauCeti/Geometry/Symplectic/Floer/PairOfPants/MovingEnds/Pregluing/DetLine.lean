/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.Pregluing.Linearization
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.DetLine
import TauCeti.Analysis.Normed.Operator.Prod
import TauCeti.Analysis.Sobolev.Strip.Glued.Basic
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.Gluing.DetLine
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.Kernel
import TauCeti.MeasureTheory.Function.Holder

/-!
# The determinant line along a sphere with moving input ends pre-glued at its output end

Associativity of the pair-of-pants product counts the members of the associativity family, which
live on spheres with moving input ends: the plane minus the centers `c i` of the input ends, with
an output end at `∞` charted by the positive end chart `φ'_∞` of the pair of pants, in the real
coordinates `ℝ × ℝ ≃ ℂ`. At the boundary of a one-dimensional moduli space a member `u` breaks off
a Floer cylinder `v` at the output end, and the orientation of the glued solutions near the broken
configuration `(u, v)` must be the product of the orientations of the pieces. Orientations of
moduli spaces are orientations of the determinant lines of their linearized operators, so the
product is an isomorphism

`det D_u ⊗ det D_v ≃ det D_w`

for the realizations `D_u : W^{1,2}_0 → L²` on the sphere minus the centers (for the weight
`TauCeti.Floer.movingEndsWeight c`), `D_v : W^{1,2}(ℝ × S¹, V) → L²` and `D_w` along a map `w`
glued from `u` and `v` at the output end, such as the pre-glued map `w_R = preglueEnd ∞ x u v R`
(`TauCeti.Floer.preglueEnd`). It is the gluing isomorphism of a Floer cylinder into an end
(`TauCeti.SymplecticForm.floerCylinderEndGluingDetLineEquiv`, and for regular pieces
`TauCeti.SymplecticForm.preglueEndDetLineEquiv`) for the puncture `∞`, the chart of the output end
as a band chart of the sphere minus the centers (`TauCeti.Floer.movingEndBandChart` at the end
`none`) and the far-end transfer `TauCeti.Floer.movingEndFarTransfer`.

This file proves, in the namespace `TauCeti.SymplecticForm`, that for long necks this glued
orientation is well defined:

* the gluing isomorphisms of any two choices of stabilizers and of right inverses of norm at most
  `C₁` differ by a positive factor
  (`eventually_exists_pos_floerCylinderEndGluingDetLineEquiv_apply_eq_smul_of_movingEnds`);
* for regular pieces, the gluing isomorphisms of any two right inverses of norm at most `C₁` differ
  by a positive factor
  (`eventually_forall_exists_pos_preglueEndDetLineEquiv_apply_eq_smul_of_movingEnds`). Right
  inverses of norm bounded independently of `R` exist
  (`exists_eventually_exists_rightInverse_floerConformalSobolevOperator_preglueEnd_of_movingEnds`).

Both are the independence at an end of a sphere with moving input ends
(`TauCeti.Floer.exists_forall_ge_exists_pos_endGluingDetLineEquiv_apply_eq_smul_of_movingEnds`
and its form for two choices of stabilizers), applied to the coefficient fields of `D_u`, of `D_v`
read in the end chart and of `D_{w_R}`, which satisfy its hypotheses by
`exists_forall_pos_eventually_floerConformalJetCoeff_preglueEnd_glued_of_movingEnds`. These are the
counterparts for spheres with moving input ends of the statements for the pair of pants
(`TauCeti.SymplecticForm.eventually_forall_exists_pos_preglueEndDetLineEquiv_apply_eq_smul`) and
for the recentred output end of the input-exchange family. The target is a symplectic vector space.
The input ends are treated in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.Pregluing.InputEnd.DetLine`.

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
open scoped ENNReal

namespace TauCeti.SymplecticForm

open Floer ContinuousLinearMap StripSobolev

-- Stabilized kernels `(D₁.coprod D₂).ker` are finite-dimensional when `D₁.ker` and `Λ` are.
attribute [local instance] finiteDimensional_ker_coprod

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ι : Type*} [Fintype ι]

/-- **For long necks the glued orientation along a sphere with moving input ends pre-glued at its
output end does not depend on the choices.** Let the centers `c i` and nonzero scales `a i` of a
sphere with moving input ends be such that the discs `|w - c i| < |a i| / 2` are pairwise disjoint
and lie in the disc `|w| ≤ 2 exp (2π)`. Let `(J, K_s, K_t)`, `u`, `x` and `v` be as in
`exists_forall_pos_eventually_floerConformalJetCoeff_preglueEnd_glued_of_movingEnds`: data on the
sphere minus the centers which are those of the output end of a pair of pants beyond the height
`T₀ ≥ 2` of the output end, a map `u` solving the Floer equation there and converging
exponentially to the orbit `x`, and a Floer cylinder `v` of the end datum breaking off there. Let
`(ι₁, ι₂)` and `(ι₁', ι₂')` be two choices of finite-dimensional stabilizers of `D_u` and of the
reading `N` of `D_v` in the end chart, supported away from the glued ends and making the stabilized
operators onto with bounded right inverses. Then for every bound `C₁` and every large gluing
parameter `R`, and any right inverses `Q` and `Q'` of norm at most `C₁` of `D_{w_R}`, for
`w_R = preglueEnd ∞ x u v R`, stabilized by the glued stabilizers of the first and of the second
choice, the gluing maps along `Q` and `Q'` are bijective, and the isomorphisms
`det D_u ⊗ det D_v ≃ det D_{w_R}` that they induce
(`TauCeti.SymplecticForm.floerCylinderEndGluingDetLineEquiv`, for the chart of the output end as a
band chart of the sphere minus the centers and the far-end transfer
`TauCeti.Floer.movingEndFarTransfer`) differ by a positive factor. So over `ℝ` they transport an
orientation of `det D_u ⊗ det D_v` to the same orientation of `det D_{w_R}`. -/
theorem eventually_exists_pos_floerCylinderEndGluingDetLineEquiv_apply_eq_smul_of_movingEnds
    {S₁ S₂ S₁' S₂' : Type*} [NormedAddCommGroup S₁] [NormedSpace ℝ S₁] [FiniteDimensional ℝ S₁]
    [NormedAddCommGroup S₂] [NormedSpace ℝ S₂] [FiniteDimensional ℝ S₂]
    [NormedAddCommGroup S₁'] [NormedSpace ℝ S₁'] [FiniteDimensional ℝ S₁']
    [NormedAddCommGroup S₂'] [NormedSpace ℝ S₂'] [FiniteDimensional ℝ S₂']
    (ω : SymplecticForm V) {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ContDiff ℝ 2 (uncurry (H inf))) {Jq : ℝ → V → AlmostComplexStructure V}
    (hJq : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jq p.1 p.2).toLinearMap.toContinuousLinearMap)
    {c a : ι → ℂ} (ha : ∀ i, a i ≠ 0)
    (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * Real.pi))
    {J : ℝ × ℝ → V → AlmostComplexStructure V}
    (hJ : ∀ z ∈ {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}, ∀ y, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, y))
    {T₀ : ℝ} (hT₀ : 2 ≤ T₀)
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart inf ζ) = Jq ζ.2)
    {Ks Kt : ℝ × ℝ → V → ℝ}
    (hKs : ∀ z ∈ {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}, ∀ y,
      ContDiffAt ℝ 2 (uncurry Ks) (z, y))
    (hKt : ∀ z ∈ {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}, ∀ y,
      ContDiffAt ℝ 2 (uncurry Kt) (z, y))
    (hK : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 →
      Ks (positiveEndChart inf ζ) = (fun y ↦ pairOfPantsPerturbation H
        (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) y 1) ∧
      Kt (positiveEndChart inf ζ) = fun y ↦ pairOfPantsPerturbation H
        (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) y Complex.I)
    {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V}
    (hu : ContDiffOn ℝ 1 u {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i})
    (hF : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (positiveEndChart inf ζ) (u (positiveEndChart inf ζ)))
      (ω.perturbedFDeriv Ks Kt u (positiveEndChart inf ζ) : ℝ × ℝ →ₗ[ℝ] V))
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H inf p.2) v z = 0)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H inf p.2) v ζ‖ ≤ Bv)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ positiveEndChart inf) (s, t) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ positiveEndChart inf) (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t))‖ ≤
          C * Real.exp (-(κ * s)))
    (hvx' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t))‖ ≤
          C * Real.exp (κ * s))
    (hM : MemLp (ω.floerConformalJetCoeff (movingEndsWeight c)
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u) ∞
        (volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}))
    {ι₁ : S₁ →L[ℝ] Lp V 2
      (volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i})}
    {ι₂ : S₂ →L[ℝ] Lp V 2 stripMeasure} {T : ℝ}
    (hι₁ : ∀ σ, ∀ᵐ z ∂(volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}),
      T < (positiveEndCoord inf z).1 → ι₁ σ z = 0)
    (hι₂ : ∀ σ, ∀ᵐ ζ ∂stripMeasure, ζ.1 < -T → ι₂ σ ζ = 0)
    {Q₁ : Lp V 2 (volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}) →L[ℝ]
      ConformalSobolev.H1 V {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}
        (movingEndsWeight c) × S₁}
    (hQ₁ : (((jetOperator 2
      (volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i})
        (ω.floerConformalJetCoeff (movingEndsWeight c)
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u)).comp
      (ConformalSobolev.H1 V {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}
        (movingEndsWeight c)).subtypeL).coprod ι₁).comp Q₁ = ContinuousLinearMap.id ℝ _)
    {Q₂ : Lp V 2 stripMeasure →L[ℝ] CylinderSobolev.H1 V × S₂}
    (hQ₂ : (((jetOperator 2 stripMeasure fun ζ ↦
        (endModelRotation inf (fun t ↦ Jq t (v (ζ.1, t))) ζ).comp
          (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
            (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H inf p.2) v ζ)).comp
          (CylinderSobolev.H1 V).subtypeL).coprod ι₂).comp Q₂ = ContinuousLinearMap.id ℝ _)
    {ι₁' : S₁' →L[ℝ] Lp V 2
      (volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i})}
    {ι₂' : S₂' →L[ℝ] Lp V 2 stripMeasure} {T' : ℝ}
    (hι₁' : ∀ σ, ∀ᵐ z ∂(volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}),
      T' < (positiveEndCoord inf z).1 → ι₁' σ z = 0)
    (hι₂' : ∀ σ, ∀ᵐ ζ ∂stripMeasure, ζ.1 < -T' → ι₂' σ ζ = 0)
    {Q₁' : Lp V 2 (volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}) →L[ℝ]
      ConformalSobolev.H1 V {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}
        (movingEndsWeight c) × S₁'}
    (hQ₁' : (((jetOperator 2
      (volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i})
        (ω.floerConformalJetCoeff (movingEndsWeight c)
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u)).comp
      (ConformalSobolev.H1 V {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}
        (movingEndsWeight c)).subtypeL).coprod ι₁').comp Q₁' = ContinuousLinearMap.id ℝ _)
    {Q₂' : Lp V 2 stripMeasure →L[ℝ] CylinderSobolev.H1 V × S₂'}
    (hQ₂' : (((jetOperator 2 stripMeasure fun ζ ↦
        (endModelRotation inf (fun t ↦ Jq t (v (ζ.1, t))) ζ).comp
          (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
            (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H inf p.2) v ζ)).comp
          (CylinderSobolev.H1 V).subtypeL).coprod ι₂').comp Q₂' = ContinuousLinearMap.id ℝ _)
    [FiniteDimensional ℝ ((jetOperator 2
      (volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i})
        (ω.floerConformalJetCoeff (movingEndsWeight c)
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u)).comp
      (ConformalSobolev.H1 V {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}
        (movingEndsWeight c)).subtypeL).ker]
    [FiniteDimensional ℝ ((jetOperator 2 stripMeasure fun ζ ↦
        (endModelRotation inf (fun t ↦ Jq t (v (ζ.1, t))) ζ).comp
          (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
            (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H inf p.2) v ζ)).comp
          (CylinderSobolev.H1 V).subtypeL).ker]
    (C₁ : ℝ) :
    ∀ᶠ R in atTop, ∀ (Q : Lp V 2
        (volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}) →L[ℝ]
        ConformalSobolev.H1 V {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}
          (movingEndsWeight c) × (S₁ × S₂))
      (Q' : Lp V 2
        (volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}) →L[ℝ]
        ConformalSobolev.H1 V {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}
          (movingEndsWeight c) × (S₁' × S₂'))
      (hQ : Function.RightInverse Q (((jetOperator 2
          (volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i})
            (ω.floerConformalJetCoeff (movingEndsWeight c)
              (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
                (preglueEnd inf x u v R))).comp
            (ConformalSobolev.H1 V {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}
              (movingEndsWeight c)).subtypeL).coprod
              ((movingEndBandChart c a none fun i _ ↦ ha i).endGluedStabilizer ι₁ ι₂ R)))
      (hQ' : Function.RightInverse Q' (((jetOperator 2
          (volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i})
            (ω.floerConformalJetCoeff (movingEndsWeight c)
              (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
                (preglueEnd inf x u v R))).comp
            (ConformalSobolev.H1 V {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}
              (movingEndsWeight c)).subtypeL).coprod
              ((movingEndBandChart c a none fun i _ ↦ ha i).endGluedStabilizer ι₁' ι₂' R))),
      ‖Q‖ ≤ C₁ → ‖Q'‖ ≤ C₁ →
        ∃ (h : Function.Bijective
            ((movingEndBandChart c a none fun i _ ↦ ha i).endGluingKerMap
              (movingEndFarTransfer ha hsep hout none)
              (ω.floerConformalJetCoeff (movingEndsWeight c)
                (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u)
              (fun ζ ↦ (endModelRotation inf (fun t ↦ Jq t (v (ζ.1, t))) ζ).comp
                (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
                  (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H inf p.2) v ζ)) hQ))
          (h' : Function.Bijective
            ((movingEndBandChart c a none fun i _ ↦ ha i).endGluingKerMap
              (movingEndFarTransfer ha hsep hout none)
              (ω.floerConformalJetCoeff (movingEndsWeight c)
                (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u)
              (fun ζ ↦ (endModelRotation inf (fun t ↦ Jq t (v (ζ.1, t))) ζ).comp
                (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
                  (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H inf p.2) v ζ)) hQ'))
          (c' : ℝ), 0 < c' ∧
          ∀ (hA₁ : Function.Surjective (((jetOperator 2
              (volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i})
                (ω.floerConformalJetCoeff (movingEndsWeight c)
                  (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u)).comp
              (ConformalSobolev.H1 V {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}
                (movingEndsWeight c)).subtypeL).coprod ι₁))
            (hA₂ : Function.Surjective (((jetOperator 2 stripMeasure fun ζ ↦
              (endModelRotation inf (fun t ↦ Jq t (v (ζ.1, t))) ζ).comp
                (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
                  (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H inf p.2) v ζ)).comp
              (CylinderSobolev.H1 V).subtypeL).coprod ι₂))
            (hA₁' : Function.Surjective (((jetOperator 2
              (volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i})
                (ω.floerConformalJetCoeff (movingEndsWeight c)
                  (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u)).comp
              (ConformalSobolev.H1 V {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}
                (movingEndsWeight c)).subtypeL).coprod ι₁'))
            (hA₂' : Function.Surjective (((jetOperator 2 stripMeasure fun ζ ↦
              (endModelRotation inf (fun t ↦ Jq t (v (ζ.1, t))) ζ).comp
                (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
                  (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H inf p.2) v ζ)).comp
              (CylinderSobolev.H1 V).subtypeL).coprod ι₂')) t,
            ω.floerCylinderEndGluingDetLineEquiv inf
                (contDiff_uncurry_positiveEndHamiltonian_snd hHs) hJq hv hvB hQ' hA₁' hA₂' h' t =
              c' • ω.floerCylinderEndGluingDetLineEquiv inf
                (contDiff_uncurry_positiveEndHamiltonian_snd hHs) hJq hv hvB hQ hA₁ hA₂ h t := by
  obtain ⟨-, hMG, hNG, B, hglued⟩ :=
    exists_forall_pos_eventually_floerConformalJetCoeff_preglueEnd_glued_of_movingEnds ω hH hHs
      hJq (fun i ↦ by linarith [hout i, norm_nonneg (a i)]) hJ hT₀ hJeq hKs hKt hK hx hxp hu
      hF hv hvp hvF hvB hκ hux' hdux' hvx' hdvx' hM
  obtain ⟨hRot, -, hFv⟩ := memLp_endModelRotation_and_floerJetCoeff ω hHs hJq hv hvB
  obtain ⟨δ, hδ, R₀, hpos⟩ :=
    exists_forall_ge_exists_pos_endGluingDetLineEquiv_apply_eq_smul_of_stabilizers_of_movingEnds
      ha hsep hout none hM (hRot.clm_comp ∞ hFv)
      (by simpa only [movingEndChart_none, transferCoeff_movingEndBandChart_none] using hMG) hNG
      (by simpa only [movingEndCoord_none] using hι₁) hι₂
      (by simpa only [movingEndCoord_none] using hι₁') hι₂' hQ₁ hQ₂ hQ₁' hQ₂' B C₁
  filter_upwards [hglued δ hδ, eventually_ge_atTop R₀] with R ⟨hM', hM'B, hcore, hend⟩ hR
  intro Q Q' hQ hQ' hQC hQ'C
  obtain ⟨h, h', c', hc', hct⟩ := hpos R hR _ hM' hM'B
    (by simpa only [movingEndCoord_none] using hcore)
    (by simpa only [movingEndChart_none, transferCoeff_movingEndBandChart_none] using hend)
    Q Q' hQ hQ' hQC hQ'C
  -- Both isomorphisms are the gluing isomorphisms at the end after the same isomorphism
  -- `det D_v ≃ det N` on the second factor.
  refine ⟨h, h', c', hc', fun hA₁ hA₂ hA₁' hA₂' t ↦ ?_⟩
  rw [floerCylinderEndGluingDetLineEquiv_apply, floerCylinderEndGluingDetLineEquiv_apply]
  exact hct hA₁ hA₂ hA₁' hA₂' _

/-- **For long necks the glued orientation of regular pieces along a sphere with moving input
ends pre-glued at its output end does not depend on the right inverse.** Under the hypotheses of
`exists_eventually_exists_rightInverse_floerConformalSobolevOperator_preglueEnd_of_movingEnds`, let
`D_u` and `D_v` have bounded right inverses `Q_u` and `Q_v`, as for regular pieces, and fix a
bound `C₁`. For every large gluing parameter `R` and any two right inverses `Q` and `Q'` of the
linearized operator `D_{w_R}` along `w_R = preglueEnd ∞ x u v R` with `‖Q‖ ≤ C₁` and
`‖Q'‖ ≤ C₁`, the gluing isomorphisms `det D_u ⊗ det D_v ≃ det D_{w_R}` built from `Q` and from
`Q'` (`TauCeti.SymplecticForm.preglueEndDetLineEquiv` for the chart of the output end as a band
chart of the sphere minus the centers and the far-end transfer
`TauCeti.Floer.movingEndFarTransfer`) differ by a positive factor, so they carry an orientation of
`det D_u ⊗ det D_v` to the same orientation of `det D_{w_R}`. Here `h` and `h'` are the
bijectivity of the kernel gluing maps along `Q` and `Q'`, which the isomorphisms take as
hypotheses; it holds for every large `R` and every such right inverse, by
`TauCeti.Floer.exists_forall_ge_forall_projKerOfRightInverse_endPreglue_bijective_of_movingEnds`
applied to the glued coefficient field of `D_{w_R}`, and such right inverses exist for a suitable
`C₁` and every large `R`
(`exists_eventually_exists_rightInverse_floerConformalSobolevOperator_preglueEnd_of_movingEnds`).
The end Hamiltonian `positiveEndHamiltonian H ∞` is written as any `E` equal to it, so that the
statement applies to the form in which a family writes it, such as `-Hout(-t, y)` for the
associativity family. -/
theorem eventually_forall_exists_pos_preglueEndDetLineEquiv_apply_eq_smul_of_movingEnds
    (ω : SymplecticForm V) {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ContDiff ℝ 2 (uncurry (H inf))) {Jq : ℝ → V → AlmostComplexStructure V}
    (hJq : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jq p.1 p.2).toLinearMap.toContinuousLinearMap)
    {c a : ι → ℂ} (ha : ∀ i, a i ≠ 0)
    (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * Real.pi))
    {J : ℝ × ℝ → V → AlmostComplexStructure V}
    (hJ : ∀ z ∈ {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}, ∀ y, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, y))
    {T₀ : ℝ} (hT₀ : 2 ≤ T₀)
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart inf ζ) = Jq ζ.2)
    {Ks Kt : ℝ × ℝ → V → ℝ}
    (hKs : ∀ z ∈ {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}, ∀ y,
      ContDiffAt ℝ 2 (uncurry Ks) (z, y))
    (hKt : ∀ z ∈ {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}, ∀ y,
      ContDiffAt ℝ 2 (uncurry Kt) (z, y))
    (hK : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 →
      Ks (positiveEndChart inf ζ) = (fun y ↦ pairOfPantsPerturbation H
        (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) y 1) ∧
      Kt (positiveEndChart inf ζ) = fun y ↦ pairOfPantsPerturbation H
        (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) y Complex.I)
    {E : ℝ → V → ℝ} (hE : positiveEndHamiltonian H inf = E) {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (E t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V}
    (hu : ContDiffOn ℝ 1 u {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i})
    (hF : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (positiveEndChart inf ζ) (u (positiveEndChart inf ζ)))
      (ω.perturbedFDeriv Ks Kt u (positiveEndChart inf ζ) : ℝ × ℝ →ₗ[ℝ] V))
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ E p.2) v z = 0)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ E p.2) v ζ‖ ≤ Bv)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ positiveEndChart inf) (s, t) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ positiveEndChart inf) (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (E t) (x t))‖ ≤ C * Real.exp (-(κ * s)))
    (hvx' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (E t) (x t))‖ ≤ C * Real.exp (κ * s))
    (hM : MemLp (ω.floerConformalJetCoeff (movingEndsWeight c)
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u) ∞
        (volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}))
    {Qu : Lp V 2 (volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}) →L[ℝ]
      ConformalSobolev.H1 V {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}
        (movingEndsWeight c)}
    (hQu : (ω.floerConformalSobolevOperator
      {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} (movingEndsWeight c)
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).comp Qu =
        ContinuousLinearMap.id ℝ _)
    {Qv : Lp V 2 StripSobolev.stripMeasure →L[ℝ] CylinderSobolev.W1p V 2}
    (hQv : (ω.floerSobolevOperator 2 (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ E p.2) v).comp Qv =
        ContinuousLinearMap.id ℝ _)
    [FiniteDimensional ℝ (ω.floerConformalSobolevOperator
      {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} (movingEndsWeight c)
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).ker]
    [FiniteDimensional ℝ (ω.floerSobolevOperator 2
      (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun p ↦ E p.2) v).ker]
    (C₁ : ℝ) :
    ∀ᶠ R in atTop,
      ∀ (Q Q' : Lp V 2
          (volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}) →L[ℝ]
          ConformalSobolev.H1 V {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}
            (movingEndsWeight c))
        (hQ : Function.RightInverse Q (ω.floerConformalSobolevOperator
          {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} (movingEndsWeight c)
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt (preglueEnd inf x u v R)))
        (hQ' : Function.RightInverse Q' (ω.floerConformalSobolevOperator
          {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} (movingEndsWeight c)
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt (preglueEnd inf x u v R))),
        ‖Q‖ ≤ C₁ → ‖Q'‖ ≤ C₁ →
        ∀ h h',
          ∃ c' : ℝ, 0 < c' ∧ ∀ t,
            preglueEndDetLineEquiv ω inf (movingEndBandChart c a none fun i _ ↦ ha i)
                (movingEndFarTransfer ha hsep hout none)
                (hE ▸ contDiff_uncurry_positiveEndHamiltonian_snd hHs) hJq hv hvB
                (rightInverse_of_comp hQu).surjective (rightInverse_of_comp hQv).surjective R hQ'
                h' t =
              c' • preglueEndDetLineEquiv ω inf (movingEndBandChart c a none fun i _ ↦ ha i)
                (movingEndFarTransfer ha hsep hout none)
                (hE ▸ contDiff_uncurry_positiveEndHamiltonian_snd hHs) hJq hv hvB
                (rightInverse_of_comp hQu).surjective (rightInverse_of_comp hQv).surjective R hQ
                h t := by
  subst hE
  obtain ⟨hN, hMG, hNG, B, hglued⟩ :=
    exists_forall_pos_eventually_floerConformalJetCoeff_preglueEnd_glued_of_movingEnds ω hH hHs
      hJq (fun i ↦ by linarith [hout i, norm_nonneg (a i)]) hJ hT₀ hJeq hKs hKt hK hx hxp hu
      hF hv hvp hvF hvB hκ hux' hdux' hvx' hdvx' hM
  have := finiteDimensional_ker_jetOperator_floerConformalJetCoeff
    {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} (movingEndsWeight c) ω
    (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u
  have :=
    finiteDimensional_ker_jetOperator_endModelRotation_comp_floerJetCoeff ω inf hHs hJq hv hvB
  -- The right inverses of the pieces stabilized by the zero maps on `Unit`.
  obtain ⟨⟨_, hQ₁⟩, _, hQ₂⟩ := exists_comp_eq_id_coprod_zero_of_comp_eq_id ω inf
    (contDiff_uncurry_positiveEndHamiltonian_snd hHs) hJq hv hvB hQu hQv
  -- The independence of the right inverse at the output end, for the coefficient fields of `D_u`,
  -- of the cylinder piece and of `D_{w_R}`.
  obtain ⟨δ, hδ, R₀, hR₀⟩ :=
    exists_forall_ge_exists_pos_endGluingDetLineEquiv_apply_eq_smul_of_movingEnds ha hsep hout none
      hM hN (by simpa only [movingEndChart_none, transferCoeff_movingEndBandChart_none] using hMG)
      hNG (T := 0) (fun σ ↦ StripSobolev.ae_zero_apply_eq_zero σ)
      (fun σ ↦ StripSobolev.ae_zero_apply_eq_zero σ) hQ₁ hQ₂ B C₁
  filter_upwards [hglued δ hδ, eventually_ge_atTop R₀] with R ⟨hM', hMB, hcore, hend⟩ hR
  intro Q Q' hQ hQ' hQn hQ'n h h'
  exact exists_pos_preglueEndDetLineEquiv_apply_eq_smul_of_endGluingDetLineEquiv ω inf _ _ _ hJq hv
    hvB _ _ R hQ hQ' (hR₀ R hR _ hM' hMB (by simpa only [movingEndCoord_none] using hcore)
      (by simpa only [movingEndChart_none, transferCoeff_movingEndBandChart_none] using hend) _ _
      (rightInverse_prod_zero_coprod_endGluedStabilizer_zero ω
        (movingEndBandChart c a none fun i _ ↦ ha i) R hQ)
      (rightInverse_prod_zero_coprod_endGluedStabilizer_zero ω
        (movingEndBandChart c a none fun i _ ↦ ha i) R hQ')
      (by rwa [opNorm_prod_zero]) (by rwa [opNorm_prod_zero])) h h'

end TauCeti.SymplecticForm
