/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.DeterminantLine.Gluing
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.End.DetLine
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Gluing.ExactSequence
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Gluing.Index
import TauCeti.Analysis.Normed.Module.Basic

/-!
# The determinant line of a cylinder operator glued into an end of a pair-of-pants operator

The moduli spaces of Floer pairs of pants are oriented through the determinant lines of their
linearized operators, and at the boundary of a one-dimensional moduli space, where a pair of pants
breaks off a Floer cylinder at one of its ends, the orientation of the glued solutions must be the
product of the orientations of the pieces. This file constructs the isomorphism of determinant
lines behind that product, for a first-order operator on the pair of pants `S = ℂ ∖ {0, 1}` into
one of whose ends the operator of a cylinder is glued, and proves that the orientation it
transports does not depend on the auxiliary choices.

The setting is that of `TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Gluing.Index`. The
operator `D` of the pair of pants and the operator `D_N` of the cylinder, with coefficient fields
`M` and `N`, are stabilized by `ι₁ : S₁ → L²(S)` and `ι₂ : S₂ → L²`, so that
`A₁ (ξ, σ) = D ξ + ι₁ σ` and `A₂ (ξ, σ) = D_N ξ + ι₂ σ` are onto with kernels `E₁` and `E₂`. An
operator `D'` on `S`, glued from `D` and `D_N` along a neck of length `2 R` up to a tolerance, is
stabilized by the glued stabilizer `j_R` (`TauCeti.ConformalBandChart.endGluedStabilizer`), and
for a right inverse `Q` of `A' (ξ, σ₁, σ₂) = D' ξ + j_R (σ₁, σ₂)` the gluing map
`TauCeti.ConformalBandChart.endGluingKerMap : E₁ × E₂ → E'` is a linear isomorphism for long necks
(`TauCeti.Floer.exists_forall_ge_forall_endGluingKerMap_bijective`). Through the stabilizations it
induces the ordered isomorphism

`det D ⊗ det D_N ≃ det D'`

(`TauCeti.Floer.endGluingDetLineEquiv`), an instance of the general stabilized gluing isomorphism
`ContinuousLinearMap.detLineGluingEquiv`.

* **The exact sequence of linear gluing.** Up to an explicit sign, the gluing isomorphism is the
  four-term isomorphism (`TauCeti.detLineFourTermEquiv`) of the exact sequence
  `0 → ker D' → E₁ × E₂ → S₁ × S₂ → coker D' → 0`
  (`TauCeti.Floer.exact_endGluingKerInclusion_endGluingObstruction`), whose middle map is the
  obstruction map `TauCeti.Floer.endGluingObstruction`
  (`TauCeti.Floer.endGluingDetLineEquiv_detLineStabilizationEquiv_tmul_eq_detLineFourTermEquiv`).
* **Independence of the right inverse.** If every right inverse of norm at most `C` gives a
  bijective gluing map, the gluing isomorphisms along two such right inverses differ by a positive
  factor (`TauCeti.Floer.exists_pos_endGluingDetLineEquiv_apply_eq_smul`): the gluing maps along
  the right inverses `(1 - s) Q + s Q'` are affine in `s` and all invertible
  (`ContinuousLinearMap.exists_pos_detLineGluingEquiv_apply_eq_smul_of_rightInverse`). For long
  necks this holds for every bound `C`
  (`TauCeti.Floer.exists_forall_ge_exists_pos_endGluingDetLineEquiv_apply_eq_smul`).
* **Independence of the stabilizers.** Enlarging the stabilizers along injective maps, together
  with the right inverse, does not change the gluing isomorphism
  (`TauCeti.Floer.endGluingDetLineEquiv_rightInverse_prodMap_comp`). Two choices of stabilizers
  have a common enlargement, so for long necks their gluing isomorphisms differ by a positive
  factor
  (`TauCeti.Floer.exists_forall_ge_exists_pos_endGluingDetLineEquiv_apply_eq_smul_of_stabilizers`).
* **Floer cylinders.** For the linearized operator `D_v` of a Floer cylinder `v` of the end datum,
  the operator glued into the end is its reading `N = G ∘ D_v` in the end chart, and composing the
  gluing isomorphism with `det D_v ≃ det N`
  (`TauCeti.SymplecticForm.detLineEndModelRotationEquiv`) gives the isomorphism
  `det D ⊗ det D_v ≃ det D'`
  (`TauCeti.SymplecticForm.floerCylinderEndGluingDetLineEquiv`).

So the orientation of `det D'` glued from orientations of `det D` and `det D_N` depends neither on
the right inverse nor on the stabilizers. This is the analogue, for a cylinder glued into an end of
the pair of pants, of the gluing of determinant lines over the strip
(`TauCeti.StripSobolev.gluingDetLineEquiv`), and the proofs follow those there.

## Main definitions

* `TauCeti.Floer.endGluingDetLineEquiv`: the ordered isomorphism `det D ⊗ det D_N ≃ det D'`
  induced by a bijective gluing map at an end.
* `TauCeti.SymplecticForm.floerCylinderEndGluingDetLineEquiv`: the isomorphism
  `det D ⊗ det D_v ≃ det D'` of gluing the linearized operator of a Floer cylinder into an end.

## Main results

* `TauCeti.Floer.endGluingDetLineEquiv_detLineStabilizationEquiv_tmul_eq_detLineFourTermEquiv`:
  the gluing isomorphism is the four-term isomorphism of the exact sequence of linear gluing, up to
  sign.
* `TauCeti.Floer.exists_forall_ge_exists_pos_endGluingDetLineEquiv_apply_eq_smul`: for long necks,
  any two right inverses of norm at most a given bound give gluing isomorphisms differing by a
  positive factor.
* `TauCeti.Floer.exists_forall_ge_exists_pos_endGluingDetLineEquiv_apply_eq_smul_of_stabilizers`:
  for long necks, the gluing isomorphisms of any two choices of stabilizers differ by a positive
  factor.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Sections 3.3
  and A.2 (linear gluing, stabilization and determinant line bundles).
* A. Floer and H. Hofer, *Coherent orientations for periodic orbit problems in symplectic
  geometry*, Math. Z. 212 (1993), 13–38 (gluing of determinant lines along necks).
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on gluing Floer cylinders to the ends of a pair of pants.
-/

public section

open Set Filter MeasureTheory Module TensorProduct TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped ENNReal

namespace TauCeti.Floer

open StripSobolev ContinuousLinearMap

-- Stabilized kernels `(D₁.coprod D₂).ker` are finite-dimensional when `D₁.ker` and `Λ` are.
attribute [local instance] finiteDimensional_ker_coprod

variable {V W S₁ S₂ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup S₁] [NormedSpace ℝ S₁] [NormedAddCommGroup S₂] [NormedSpace ℝ S₂]
  [FiniteDimensional ℝ S₁] [FiniteDimensional ℝ S₂] {M N : ℝ × ℝ → V × V × V →L[ℝ] W}
  {ι₁ : S₁ →L[ℝ] Lp W 2 (volume.restrict thricePuncturedSphereReal)}
  {ι₂ : S₂ →L[ℝ] Lp W 2 stripMeasure}
  [FiniteDimensional ℝ ((jetOperator 2 (volume.restrict thricePuncturedSphereReal) M).comp
    (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).ker]
  [FiniteDimensional ℝ ((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).ker]

section Definition

variable {q : Puncture} {R : ℝ} {M' : ℝ × ℝ → V × V × V →L[ℝ] W}
  {Q : Lp W 2 (volume.restrict thricePuncturedSphereReal) →L[ℝ]
    ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight × (S₁ × S₂)}
  (hQ : Function.RightInverse Q (((jetOperator 2 (volume.restrict thricePuncturedSphereReal)
    M').comp (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).coprod
      ((positiveEndBandChart q).endGluedStabilizer ι₁ ι₂ R)))

/-- **The determinant-line isomorphism of gluing a cylinder into an end of the pair of pants.**
Let the stabilized pieces `A₁ (ξ, σ) = D ξ + ι₁ σ` and `A₂ (ξ, σ) = D_N ξ + ι₂ σ` be onto, and let
the gluing map `E₁ × E₂ → E'` along the right inverse `Q` of the stabilized glued operator `A'` be
bijective (`TauCeti.ConformalBandChart.endGluingKerMap`), as it is for long necks. The ordered
isomorphism

`det D ⊗ det D_N ≃ det D'`

of determinant lines induced by the gluing map through the stabilizations
(`ContinuousLinearMap.detLineGluingEquiv`, which carries the Koszul sign of its ordering). -/
noncomputable def endGluingDetLineEquiv
    (h₁ : Function.Surjective (((jetOperator 2 (volume.restrict thricePuncturedSphereReal) M).comp
      (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).coprod ι₁))
    (h₂ : Function.Surjective
      (((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).coprod ι₂))
    (h : Function.Bijective ((positiveEndBandChart q).endGluingKerMap (farEndTransfer q) M N hQ)) :
    (((jetOperator 2 (volume.restrict thricePuncturedSphereReal) M).comp
        (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL :
          ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight →L[ℝ]
            Lp W 2 (volume.restrict thricePuncturedSphereReal)) :
        ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight →ₗ[ℝ]
          Lp W 2 (volume.restrict thricePuncturedSphereReal)).detLine ⊗[ℝ]
      (((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL :
          CylinderSobolev.H1 V →L[ℝ] Lp W 2 stripMeasure) :
        CylinderSobolev.H1 V →ₗ[ℝ] Lp W 2 stripMeasure).detLine ≃ₗ[ℝ]
      (((jetOperator 2 (volume.restrict thricePuncturedSphereReal) M').comp
        (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL :
          ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight →L[ℝ]
            Lp W 2 (volume.restrict thricePuncturedSphereReal)) :
        ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight →ₗ[ℝ]
          Lp W 2 (volume.restrict thricePuncturedSphereReal)).detLine :=
  detLineGluingEquiv h₁ h₂ hQ.surjective
    (LinearEquiv.ofBijective
      ((positiveEndBandChart q).endGluingKerMap (farEndTransfer q) M N hQ).toLinearMap h)

/-- `TauCeti.Floer.endGluingDetLineEquiv` is the general stabilized gluing isomorphism
`ContinuousLinearMap.detLineGluingEquiv` of the gluing map at the end. -/
theorem endGluingDetLineEquiv_def
    (h₁ : Function.Surjective (((jetOperator 2 (volume.restrict thricePuncturedSphereReal) M).comp
      (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).coprod ι₁))
    (h₂ : Function.Surjective
      (((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).coprod ι₂))
    (h : Function.Bijective ((positiveEndBandChart q).endGluingKerMap (farEndTransfer q) M N hQ)) :
    endGluingDetLineEquiv hQ h₁ h₂ h = detLineGluingEquiv h₁ h₂ hQ.surjective
      (LinearEquiv.ofBijective
        ((positiveEndBandChart q).endGluingKerMap (farEndTransfer q) M N hQ).toLinearMap h) :=
  (rfl)

/-- **The gluing isomorphism at an end and the exact sequence of linear gluing.** For `x₁` in
`det E₁ ⊗ (det S₁)^*` and `x₂` in `det E₂ ⊗ (det S₂)^*`, the gluing isomorphism sends the tensor
product of their images in `det D` and `det D_N` to the image of their product in
`det (E₁ × E₂) ⊗ (det (S₁ × S₂))^*` (`TauCeti.detLineTensorDualProdEquiv`) under the four-term
isomorphism (`TauCeti.detLineFourTermEquiv`) of the exact sequence of linear gluing

`0 → ker D' → E₁ × E₂ → S₁ × S₂ → coker D' → 0`,

whose middle map is the obstruction map `b_R`, times the sign
`(-1) ^ (dim S₁ * (dim E₂ + dim S₂) + dim coker D' * dim (S₁ × S₂))`. -/
theorem endGluingDetLineEquiv_detLineStabilizationEquiv_tmul_eq_detLineFourTermEquiv
    [FiniteDimensional ℝ ((jetOperator 2 (volume.restrict thricePuncturedSphereReal) M').comp
      (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).ker]
    (h₁ : Function.Surjective (((jetOperator 2 (volume.restrict thricePuncturedSphereReal) M).comp
      (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).coprod ι₁))
    (h₂ : Function.Surjective
      (((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).coprod ι₂))
    (h : Function.Bijective ((positiveEndBandChart q).endGluingKerMap (farEndTransfer q) M N hQ))
    (x₁ : TauCeti.detLine ℝ (((jetOperator 2 (volume.restrict thricePuncturedSphereReal) M).comp
      (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).coprod
        ι₁).ker ⊗[ℝ] Dual ℝ (TauCeti.detLine ℝ S₁))
    (x₂ : TauCeti.detLine ℝ (((jetOperator 2 stripMeasure N).comp
      (CylinderSobolev.H1 V).subtypeL).coprod ι₂).ker ⊗[ℝ] Dual ℝ (TauCeti.detLine ℝ S₂)) :
    endGluingDetLineEquiv hQ h₁ h₂ h (detLineStabilizationEquiv _ _ h₁ x₁ ⊗ₜ
        detLineStabilizationEquiv _ _ h₂ x₂) =
      (-1 : ℝ) ^ (finrank ℝ S₁ * (finrank ℝ
          (((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).coprod ι₂).ker +
            finrank ℝ S₂) +
        finrank ℝ (Lp W 2 (volume.restrict thricePuncturedSphereReal) ⧸
          ((jetOperator 2 (volume.restrict thricePuncturedSphereReal) M').comp
            (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).range) *
          finrank ℝ (S₁ × S₂)) •
        TauCeti.detLineFourTermEquiv (endGluingKerInclusion_injective hQ h)
          (exact_endGluingKerInclusion_endGluingObstruction hQ h)
          (exact_endGluingObstruction_parameterToCoker hQ h.2)
          ((parameterToCoker_surjective_iff_coprod_surjective _ _).2 hQ.surjective)
          (TauCeti.detLineTensorDualProdEquiv ℝ _ _ _ _ (x₁ ⊗ₜ x₂)) := by
  -- The obstruction map is the stabilizer component of the gluing map.
  have hb : ∀ k, endGluingObstruction M N hQ k =
      parameterProj _ ((positiveEndBandChart q).endGluedStabilizer ι₁ ι₂ R)
      (LinearEquiv.ofBijective
        ((positiveEndBandChart q).endGluingKerMap (farEndTransfer q) M N hQ).toLinearMap h k) := by
    intro k
    simp [endGluingObstruction_apply]
  exact detLineGluingEquiv_detLineStabilizationEquiv_tmul_eq_detLineFourTermEquiv h₁ h₂
    hQ.surjective
    (LinearEquiv.ofBijective
      ((positiveEndBandChart q).endGluingKerMap (farEndTransfer q) M N hQ).toLinearMap h)
    (fK := endGluingKerInclusion hQ h)
    (b := (endGluingObstruction M N hQ : _ →ₗ[ℝ] S₁ × S₂))
    (endGluingKerMap_endGluingKerInclusion hQ h) hb (endGluingKerInclusion_injective hQ h)
    (exact_endGluingKerInclusion_endGluingObstruction hQ h)
    (exact_endGluingObstruction_parameterToCoker hQ h.2) x₁ x₂

end Definition

section RightInverse

/-- **The gluing isomorphism at an end does not depend on the right inverse, up to a positive
factor.** Suppose that for some bound `C` the gluing map along every right inverse of `A'` of norm
at most `C` is bijective; for long necks this holds for every `C`
(`TauCeti.Floer.exists_forall_ge_forall_endGluingKerMap_bijective`). Then the gluing isomorphisms
along two right inverses `Q` and `Q'` of norm at most `C` differ by a positive factor, so over `ℝ`
they transport orientations of `det D ⊗ det D_N` to the same orientation of `det D'`. -/
theorem exists_pos_endGluingDetLineEquiv_apply_eq_smul {q : Puncture} {R : ℝ}
    {M' : ℝ × ℝ → V × V × V →L[ℝ] W}
    (h₁ : Function.Surjective (((jetOperator 2 (volume.restrict thricePuncturedSphereReal) M).comp
      (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).coprod ι₁))
    (h₂ : Function.Surjective
      (((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).coprod ι₂))
    {C : ℝ} (hC : ∀ (Q : Lp W 2 (volume.restrict thricePuncturedSphereReal) →L[ℝ]
        ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight × (S₁ × S₂))
      (hQ : Function.RightInverse Q (((jetOperator 2 (volume.restrict thricePuncturedSphereReal)
        M').comp (ConformalSobolev.H1 V thricePuncturedSphereReal
          cylindricalWeight).subtypeL).coprod
            ((positiveEndBandChart q).endGluedStabilizer ι₁ ι₂ R))),
        ‖Q‖ ≤ C →
          Function.Bijective ((positiveEndBandChart q).endGluingKerMap (farEndTransfer q) M N hQ))
    {Q Q' : Lp W 2 (volume.restrict thricePuncturedSphereReal) →L[ℝ]
      ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight × (S₁ × S₂)}
    (hQ : Function.RightInverse Q (((jetOperator 2 (volume.restrict thricePuncturedSphereReal)
      M').comp (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).coprod
        ((positiveEndBandChart q).endGluedStabilizer ι₁ ι₂ R)))
    (hQ' : Function.RightInverse Q' (((jetOperator 2 (volume.restrict thricePuncturedSphereReal)
      M').comp (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).coprod
        ((positiveEndBandChart q).endGluedStabilizer ι₁ ι₂ R)))
    (hQC : ‖Q‖ ≤ C) (hQ'C : ‖Q'‖ ≤ C) :
    ∃ c : ℝ, 0 < c ∧ ∀ t, endGluingDetLineEquiv hQ' h₁ h₂ (hC Q' hQ' hQ'C) t =
      c • endGluingDetLineEquiv hQ h₁ h₂ (hC Q hQ hQC) t := by
  exact exists_pos_detLineGluingEquiv_apply_eq_smul_of_rightInverse h₁ h₂
    (fun Q hQ ↦ (positiveEndBandChart q).endGluingKerMap (farEndTransfer q) M N hQ)
    (fun Q Q' hQ hQ' a b hab ↦ LinearMap.ext (endGluingKerMap_smul_add_smul M N hQ hQ' hab))
    hQ hQ' (hC Q hQ hQC) (hC Q' hQ' hQ'C) fun s hs ↦
      hC _ _ (norm_one_sub_smul_add_smul_le (x := Q) (y := Q') hQC hQ'C hs)

variable [CompleteSpace W] in
/-- **For long necks the glued orientation at an end does not depend on the right inverse.** Let
`D` be a first-order operator on the pair of pants and `D_N` one on the cylinder, with essentially
bounded coefficient fields whose ends match at the end `q`, and let `ι₁`, `ι₂` be finite-dimensional
stabilizers supported away from the glued ends, such that the stabilized operators have bounded
right inverses. Fix bounds `B` and `C`. Then there are `δ > 0` and `R₀` such that for every
`R ≥ R₀`, every operator `D'` glued from `D` and `D_N` along the neck `R` up to `δ` with
coefficient field bounded by `B`, and any two right inverses `Q`, `Q'` of the stabilized operator
`A'` of norm at most `C`, the gluing maps along `Q` and `Q'` are isomorphisms `E₁ × E₂ ≃ E'`, and
the gluing isomorphisms `det D ⊗ det D_N ≃ det D'` that they induce differ by a positive
factor. -/
theorem exists_forall_ge_exists_pos_endGluingDetLineEquiv_apply_eq_smul (q : Puncture)
    (hM : MemLp M ∞ (volume.restrict thricePuncturedSphereReal)) (hN : MemLp N ∞ stripMeasure)
    {G : ℝ → V × V × V →L[ℝ] W}
    (hMG : TendstoUniformlyOn (fun s t ↦ (M (positiveEndChart q (s, t))).comp
      ((positiveEndBandChart q).transferCoeff cylindricalWeight (fun _ ↦ 1) (s, t))) G atTop
        (Icc 0 1))
    (hNG : TendstoUniformlyOn (Function.curry N) G atBot (Icc 0 1)) {T : ℝ}
    (hι₁ : ∀ σ, ∀ᵐ z ∂(volume.restrict thricePuncturedSphereReal),
      T < (positiveEndCoord q z).1 → ι₁ σ z = 0)
    (hι₂ : ∀ σ, ∀ᵐ ζ ∂stripMeasure, ζ.1 < -T → ι₂ σ ζ = 0)
    {Q₁ : Lp W 2 (volume.restrict thricePuncturedSphereReal) →L[ℝ]
      ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight × S₁}
    (hQ₁ : (((jetOperator 2 (volume.restrict thricePuncturedSphereReal) M).comp
      (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).coprod
        ι₁).comp Q₁ = ContinuousLinearMap.id ℝ _)
    {Q₂ : Lp W 2 stripMeasure →L[ℝ] CylinderSobolev.H1 V × S₂}
    (hQ₂ : (((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).coprod ι₂).comp
      Q₂ = ContinuousLinearMap.id ℝ _) (B C : ℝ) :
    ∃ δ > 0, ∃ R₀ : ℝ, ∀ R ≥ R₀, ∀ M' : ℝ × ℝ → V × V × V →L[ℝ] W,
      MemLp M' ∞ (volume.restrict thricePuncturedSphereReal) →
      (∀ᵐ z ∂(volume.restrict thricePuncturedSphereReal), ‖M' z‖ ≤ B) →
      (∀ᵐ z ∂(volume.restrict thricePuncturedSphereReal),
        (positiveEndCoord q z).1 < R → ‖M' z - M z‖ ≤ δ) →
      (∀ᵐ ζ ∂stripMeasure, R ≤ ζ.1 →
        ‖(M' (positiveEndChart q ζ)).comp
            ((positiveEndBandChart q).transferCoeff cylindricalWeight (fun _ ↦ 1) ζ) -
          N (ζ.1 - 2 * R, ζ.2)‖ ≤ δ) →
      ∀ (Q Q' : Lp W 2 (volume.restrict thricePuncturedSphereReal) →L[ℝ]
          ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight × (S₁ × S₂))
        (hQ : Function.RightInverse Q (((jetOperator 2
          (volume.restrict thricePuncturedSphereReal) M').comp
            (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).coprod
              ((positiveEndBandChart q).endGluedStabilizer ι₁ ι₂ R)))
        (hQ' : Function.RightInverse Q' (((jetOperator 2
          (volume.restrict thricePuncturedSphereReal) M').comp
            (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).coprod
              ((positiveEndBandChart q).endGluedStabilizer ι₁ ι₂ R))),
        ‖Q‖ ≤ C → ‖Q'‖ ≤ C →
          ∃ (h : Function.Bijective
              ((positiveEndBandChart q).endGluingKerMap (farEndTransfer q) M N hQ))
            (h' : Function.Bijective
              ((positiveEndBandChart q).endGluingKerMap (farEndTransfer q) M N hQ'))
            (c : ℝ), 0 < c ∧
            ∀ (hA₁ : Function.Surjective (((jetOperator 2
                (volume.restrict thricePuncturedSphereReal) M).comp
                  (ConformalSobolev.H1 V thricePuncturedSphereReal
                    cylindricalWeight).subtypeL).coprod ι₁))
              (hA₂ : Function.Surjective
                (((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).coprod ι₂))
              t, endGluingDetLineEquiv hQ' hA₁ hA₂ h' t =
                c • endGluingDetLineEquiv hQ hA₁ hA₂ h t := by
  obtain ⟨δ, hδ, R₀, hR₀⟩ := exists_forall_ge_forall_endGluingKerMap_bijective q hM hN hMG hNG hι₁
    hι₂ hQ₁ hQ₂ B C
  -- The right inverses `Qᵢ` make the stabilized pieces onto.
  have hA₁ : Function.Surjective (((jetOperator 2 (volume.restrict thricePuncturedSphereReal)
      M).comp (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).coprod
        ι₁) := fun y ↦ ⟨Q₁ y, DFunLike.congr_fun hQ₁ y⟩
  have hA₂ : Function.Surjective
      (((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).coprod ι₂) :=
    fun y ↦ ⟨Q₂ y, DFunLike.congr_fun hQ₂ y⟩
  refine ⟨δ, hδ, R₀, fun R hR M' hM' hMB hcore hend Q Q' hQ hQ' hQC hQ'C ↦ ?_⟩
  have hC := hR₀ R hR M' hM' hMB hcore hend
  obtain ⟨c, hc, hct⟩ := exists_pos_endGluingDetLineEquiv_apply_eq_smul hA₁ hA₂ hC hQ hQ' hQC hQ'C
  exact ⟨_, _, c, hc, fun _ _ ↦ hct⟩

end RightInverse

section Stabilizer

variable {S₁' S₂' : Type*} [NormedAddCommGroup S₁'] [NormedSpace ℝ S₁']
  [NormedAddCommGroup S₂'] [NormedSpace ℝ S₂'] [FiniteDimensional ℝ S₁'] [FiniteDimensional ℝ S₂']
  {ι₁' : S₁' →L[ℝ] Lp W 2 (volume.restrict thricePuncturedSphereReal)}
  {ι₂' : S₂' →L[ℝ] Lp W 2 stripMeasure}

/-- **The gluing isomorphism at an end does not change when the stabilizers are enlarged.** Let
the stabilizers factor as `ιᵢ = ιᵢ' ∘ κᵢ` through injective maps `κᵢ : Sᵢ → Sᵢ'`, and let `Q` be a
right inverse of the stabilized glued operator `A'`, so that `(id × (κ₁ × κ₂)) ∘ Q` is a right
inverse of the operator stabilized by the glued stabilizer of `ι₁'` and `ι₂'`
(`TauCeti.Floer.rightInverse_prodMap_comp_coprod_endGluedStabilizer`). If the gluing maps along
both right inverses are bijective, they induce the same isomorphism `det D ⊗ det D_N ≃ det D'`. -/
theorem endGluingDetLineEquiv_rightInverse_prodMap_comp {q : Puncture} {R : ℝ}
    {M' : ℝ × ℝ → V × V × V →L[ℝ] W} {κ₁ : S₁ →L[ℝ] S₁'} {κ₂ : S₂ →L[ℝ] S₂'}
    (hκ₁ : ∀ l, ι₁' (κ₁ l) = ι₁ l) (hκ₂ : ∀ l, ι₂' (κ₂ l) = ι₂ l)
    (hκ₁' : Function.Injective κ₁) (hκ₂' : Function.Injective κ₂)
    {Q : Lp W 2 (volume.restrict thricePuncturedSphereReal) →L[ℝ]
      ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight × (S₁ × S₂)}
    (hQ : Function.RightInverse Q (((jetOperator 2 (volume.restrict thricePuncturedSphereReal)
      M').comp (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).coprod
        ((positiveEndBandChart q).endGluedStabilizer ι₁ ι₂ R)))
    (h₁ : Function.Surjective (((jetOperator 2 (volume.restrict thricePuncturedSphereReal) M).comp
      (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).coprod ι₁))
    (h₂ : Function.Surjective
      (((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).coprod ι₂))
    (h : Function.Bijective ((positiveEndBandChart q).endGluingKerMap (farEndTransfer q) M N hQ))
    (h' : Function.Bijective
      ((positiveEndBandChart q).endGluingKerMap (farEndTransfer q) M N
        (rightInverse_prodMap_comp_coprod_endGluedStabilizer hκ₁ hκ₂ hQ))) :
    endGluingDetLineEquiv (rightInverse_prodMap_comp_coprod_endGluedStabilizer hκ₁ hκ₂ hQ)
        (surjective_coprod_of_comp (ι := (κ₁ : S₁ →ₗ[ℝ] S₁')) hκ₁ h₁)
        (surjective_coprod_of_comp (ι := (κ₂ : S₂ →ₗ[ℝ] S₂')) hκ₂ h₂) h' =
      endGluingDetLineEquiv hQ h₁ h₂ h :=
  detLineGluingEquiv_eq_of_kerCoprodMap h₁ h₂ hQ.surjective
    (κ₁ := (κ₁ : S₁ →ₗ[ℝ] S₁')) (κ₂ := (κ₂ : S₂ →ₗ[ℝ] S₂')) hκ₁ hκ₂ (fun σ ↦ by simp [hκ₁, hκ₂])
    hκ₁' hκ₂' _ _ (endGluingKerMap_kerCoprodMap hκ₁ hκ₂ hQ)
    (fun k ↦ by simpa using (endGluingKerMap_snd_sub_mem_range hκ₁ hκ₂ hQ k).1)
    (fun k ↦ by simpa using (endGluingKerMap_snd_sub_mem_range hκ₁ hκ₂ hQ k).2)

/-- **Comparing two stabilizations at an end through a common enlargement, at a fixed neck.** Let
`(ι₁, ι₂)` and `(ι₁', ι₂')` be two choices of stabilizers which both factor through a third choice
`(ι₁'', ι₂'')`, as `ιᵢ = ιᵢ'' ∘ κᵢ` and `ιᵢ' = ιᵢ'' ∘ κᵢ'` for injective `κᵢ` and `κᵢ'`, and suppose
that the third choice makes the stabilized pieces onto and that every right inverse of norm at
most `C` of `D'` stabilized by its glued stabilizer gives a bijective gluing map. Let `Q` and `Q'`
be right inverses of `D'` stabilized by the glued stabilizers of the first and of the second
choice, with bijective gluing maps, whose enlargements `(id × (κ₁ × κ₂)) ∘ Q` and
`(id × (κ₁' × κ₂')) ∘ Q'` have norm at most `C`. Then the gluing isomorphisms
`det D ⊗ det D_N ≃ det D'` along `Q` and `Q'` differ by a positive factor. -/
theorem exists_pos_endGluingDetLineEquiv_apply_eq_smul_of_enlargement {q : Puncture} {R : ℝ}
    {M' : ℝ × ℝ → V × V × V →L[ℝ] W} {S₁'' S₂'' : Type*} [NormedAddCommGroup S₁'']
    [NormedSpace ℝ S₁''] [NormedAddCommGroup S₂''] [NormedSpace ℝ S₂''] [FiniteDimensional ℝ S₁'']
    [FiniteDimensional ℝ S₂'']
    {ι₁'' : S₁'' →L[ℝ] Lp W 2 (volume.restrict thricePuncturedSphereReal)}
    {ι₂'' : S₂'' →L[ℝ] Lp W 2 stripMeasure}
    {κ₁ : S₁ →L[ℝ] S₁''} {κ₂ : S₂ →L[ℝ] S₂''} {κ₁' : S₁' →L[ℝ] S₁''} {κ₂' : S₂' →L[ℝ] S₂''}
    (hκ₁ : ∀ l, ι₁'' (κ₁ l) = ι₁ l) (hκ₂ : ∀ l, ι₂'' (κ₂ l) = ι₂ l)
    (hκ₁' : ∀ l, ι₁'' (κ₁' l) = ι₁' l) (hκ₂' : ∀ l, ι₂'' (κ₂' l) = ι₂' l)
    (hκ₁i : Function.Injective κ₁) (hκ₂i : Function.Injective κ₂)
    (hκ₁i' : Function.Injective κ₁') (hκ₂i' : Function.Injective κ₂')
    (hA₁'' : Function.Surjective (((jetOperator 2 (volume.restrict thricePuncturedSphereReal)
      M).comp (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).coprod
        ι₁''))
    (hA₂'' : Function.Surjective
      (((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).coprod ι₂''))
    {C : ℝ} (hC : ∀ (Q'' : Lp W 2 (volume.restrict thricePuncturedSphereReal) →L[ℝ]
        ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight × (S₁'' × S₂''))
      (hQ'' : Function.RightInverse Q'' (((jetOperator 2
        (volume.restrict thricePuncturedSphereReal) M').comp (ConformalSobolev.H1 V
          thricePuncturedSphereReal cylindricalWeight).subtypeL).coprod
            ((positiveEndBandChart q).endGluedStabilizer ι₁'' ι₂'' R))),
        ‖Q''‖ ≤ C →
          Function.Bijective ((positiveEndBandChart q).endGluingKerMap (farEndTransfer q) M N hQ''))
    {Q : Lp W 2 (volume.restrict thricePuncturedSphereReal) →L[ℝ]
      ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight × (S₁ × S₂)}
    {Q' : Lp W 2 (volume.restrict thricePuncturedSphereReal) →L[ℝ]
      ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight × (S₁' × S₂')}
    (hQ : Function.RightInverse Q (((jetOperator 2 (volume.restrict thricePuncturedSphereReal)
      M').comp (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).coprod
        ((positiveEndBandChart q).endGluedStabilizer ι₁ ι₂ R)))
    (hQ' : Function.RightInverse Q' (((jetOperator 2 (volume.restrict thricePuncturedSphereReal)
      M').comp (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).coprod
        ((positiveEndBandChart q).endGluedStabilizer ι₁' ι₂' R)))
    (hQC : ‖((ContinuousLinearMap.id ℝ _).prodMap (κ₁.prodMap κ₂)).comp Q‖ ≤ C)
    (hQ'C : ‖((ContinuousLinearMap.id ℝ _).prodMap (κ₁'.prodMap κ₂')).comp Q'‖ ≤ C)
    (h : Function.Bijective ((positiveEndBandChart q).endGluingKerMap (farEndTransfer q) M N hQ))
    (h' : Function.Bijective
      ((positiveEndBandChart q).endGluingKerMap (farEndTransfer q) M N hQ')) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (hA₁ : Function.Surjective (((jetOperator 2 (volume.restrict thricePuncturedSphereReal)
          M).comp (ConformalSobolev.H1 V thricePuncturedSphereReal
            cylindricalWeight).subtypeL).coprod ι₁))
        (hA₂ : Function.Surjective
          (((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).coprod ι₂))
        (hA₁' : Function.Surjective (((jetOperator 2 (volume.restrict thricePuncturedSphereReal)
          M).comp (ConformalSobolev.H1 V thricePuncturedSphereReal
            cylindricalWeight).subtypeL).coprod ι₁'))
        (hA₂' : Function.Surjective
          (((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).coprod ι₂'))
        t, endGluingDetLineEquiv hQ' hA₁' hA₂' h' t = c • endGluingDetLineEquiv hQ hA₁ hA₂ h t := by
  -- Each gluing isomorphism equals that of the third choice along the enlarged right inverse,
  -- and the two enlarged right inverses give gluing isomorphisms differing by a positive factor.
  have hE := hC _ (rightInverse_prodMap_comp_coprod_endGluedStabilizer hκ₁ hκ₂ hQ) hQC
  have hE' := hC _ (rightInverse_prodMap_comp_coprod_endGluedStabilizer hκ₁' hκ₂' hQ') hQ'C
  obtain ⟨c, hc, hct⟩ := exists_pos_endGluingDetLineEquiv_apply_eq_smul hA₁'' hA₂'' hC
    (rightInverse_prodMap_comp_coprod_endGluedStabilizer hκ₁ hκ₂ hQ)
    (rightInverse_prodMap_comp_coprod_endGluedStabilizer hκ₁' hκ₂' hQ') hQC hQ'C
  refine ⟨c, hc, fun hA₁ hA₂ hA₁' hA₂' t ↦ ?_⟩
  rw [← endGluingDetLineEquiv_rightInverse_prodMap_comp hκ₁' hκ₂' hκ₁i' hκ₂i' hQ' hA₁' hA₂' h' hE',
    ← endGluingDetLineEquiv_rightInverse_prodMap_comp hκ₁ hκ₂ hκ₁i hκ₂i hQ hA₁ hA₂ h hE]
  exact hct t

variable [CompleteSpace W] in
/-- **Comparing two stabilizations at an end through a common enlargement.** In the setting of
`TauCeti.Floer.exists_forall_ge_exists_pos_endGluingDetLineEquiv_apply_eq_smul`, let
`(ι₁, ι₂)` and `(ι₁', ι₂')` be two choices of finite-dimensional stabilizers which both factor
through a third choice `(ι₁'', ι₂'')`, as `ιᵢ = ιᵢ'' ∘ κᵢ` and `ιᵢ' = ιᵢ'' ∘ κᵢ'` for injective
`κᵢ` and `κᵢ'`. Suppose that all three are supported away from the glued ends and that the first
two make the stabilized pieces onto with bounded right inverses. Fix bounds `B` and `C`. Then
there are `δ > 0` and `R₀` such that for every `R ≥ R₀`, every operator `D'` glued along the neck
`R` up to `δ` with coefficient field bounded by `B`, and any right inverses `Q` and `Q'` of norm
at most `C` of `D'` stabilized by the glued stabilizers of the first and of the second choice, the
gluing maps along `Q` and `Q'` are isomorphisms, and the gluing isomorphisms
`det D ⊗ det D_N ≃ det D'` that they induce differ by a positive factor. -/
theorem exists_forall_ge_exists_pos_endGluingDetLineEquiv_apply_eq_smul_of_enlargement
    {S₁'' S₂'' : Type*} [NormedAddCommGroup S₁''] [NormedSpace ℝ S₁''] [NormedAddCommGroup S₂'']
    [NormedSpace ℝ S₂''] [FiniteDimensional ℝ S₁''] [FiniteDimensional ℝ S₂'']
    {ι₁'' : S₁'' →L[ℝ] Lp W 2 (volume.restrict thricePuncturedSphereReal)}
    {ι₂'' : S₂'' →L[ℝ] Lp W 2 stripMeasure}
    {κ₁ : S₁ →L[ℝ] S₁''} {κ₂ : S₂ →L[ℝ] S₂''} {κ₁' : S₁' →L[ℝ] S₁''} {κ₂' : S₂' →L[ℝ] S₂''}
    (hκ₁ : ∀ l, ι₁'' (κ₁ l) = ι₁ l) (hκ₂ : ∀ l, ι₂'' (κ₂ l) = ι₂ l)
    (hκ₁' : ∀ l, ι₁'' (κ₁' l) = ι₁' l) (hκ₂' : ∀ l, ι₂'' (κ₂' l) = ι₂' l)
    (hκ₁i : Function.Injective κ₁) (hκ₂i : Function.Injective κ₂)
    (hκ₁i' : Function.Injective κ₁') (hκ₂i' : Function.Injective κ₂') (q : Puncture)
    (hM : MemLp M ∞ (volume.restrict thricePuncturedSphereReal)) (hN : MemLp N ∞ stripMeasure)
    {G : ℝ → V × V × V →L[ℝ] W}
    (hMG : TendstoUniformlyOn (fun s t ↦ (M (positiveEndChart q (s, t))).comp
      ((positiveEndBandChart q).transferCoeff cylindricalWeight (fun _ ↦ 1) (s, t))) G atTop
        (Icc 0 1))
    (hNG : TendstoUniformlyOn (Function.curry N) G atBot (Icc 0 1)) {T T' T'' : ℝ}
    (hι₁ : ∀ σ, ∀ᵐ z ∂(volume.restrict thricePuncturedSphereReal),
      T < (positiveEndCoord q z).1 → ι₁ σ z = 0)
    (hι₂ : ∀ σ, ∀ᵐ ζ ∂stripMeasure, ζ.1 < -T → ι₂ σ ζ = 0)
    (hι₁' : ∀ σ, ∀ᵐ z ∂(volume.restrict thricePuncturedSphereReal),
      T' < (positiveEndCoord q z).1 → ι₁' σ z = 0)
    (hι₂' : ∀ σ, ∀ᵐ ζ ∂stripMeasure, ζ.1 < -T' → ι₂' σ ζ = 0)
    (hι₁'' : ∀ σ, ∀ᵐ z ∂(volume.restrict thricePuncturedSphereReal),
      T'' < (positiveEndCoord q z).1 → ι₁'' σ z = 0)
    (hι₂'' : ∀ σ, ∀ᵐ ζ ∂stripMeasure, ζ.1 < -T'' → ι₂'' σ ζ = 0)
    {Q₁ : Lp W 2 (volume.restrict thricePuncturedSphereReal) →L[ℝ]
      ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight × S₁}
    {Q₂ : Lp W 2 stripMeasure →L[ℝ] CylinderSobolev.H1 V × S₂}
    {Q₁' : Lp W 2 (volume.restrict thricePuncturedSphereReal) →L[ℝ]
      ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight × S₁'}
    {Q₂' : Lp W 2 stripMeasure →L[ℝ] CylinderSobolev.H1 V × S₂'}
    (hQ₁ : (((jetOperator 2 (volume.restrict thricePuncturedSphereReal) M).comp
      (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).coprod
        ι₁).comp Q₁ = ContinuousLinearMap.id ℝ _)
    (hQ₂ : (((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).coprod ι₂).comp
      Q₂ = ContinuousLinearMap.id ℝ _)
    (hQ₁' : (((jetOperator 2 (volume.restrict thricePuncturedSphereReal) M).comp
      (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).coprod
        ι₁').comp Q₁' = ContinuousLinearMap.id ℝ _)
    (hQ₂' : (((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).coprod
      ι₂').comp Q₂' = ContinuousLinearMap.id ℝ _) (B C : ℝ) :
    ∃ δ > 0, ∃ R₀ : ℝ, ∀ R ≥ R₀, ∀ M' : ℝ × ℝ → V × V × V →L[ℝ] W,
      MemLp M' ∞ (volume.restrict thricePuncturedSphereReal) →
      (∀ᵐ z ∂(volume.restrict thricePuncturedSphereReal), ‖M' z‖ ≤ B) →
      (∀ᵐ z ∂(volume.restrict thricePuncturedSphereReal),
        (positiveEndCoord q z).1 < R → ‖M' z - M z‖ ≤ δ) →
      (∀ᵐ ζ ∂stripMeasure, R ≤ ζ.1 →
        ‖(M' (positiveEndChart q ζ)).comp
            ((positiveEndBandChart q).transferCoeff cylindricalWeight (fun _ ↦ 1) ζ) -
          N (ζ.1 - 2 * R, ζ.2)‖ ≤ δ) →
      ∀ (Q : Lp W 2 (volume.restrict thricePuncturedSphereReal) →L[ℝ]
          ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight × (S₁ × S₂))
        (Q' : Lp W 2 (volume.restrict thricePuncturedSphereReal) →L[ℝ]
          ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight × (S₁' × S₂'))
        (hQ : Function.RightInverse Q (((jetOperator 2
          (volume.restrict thricePuncturedSphereReal) M').comp
            (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).coprod
              ((positiveEndBandChart q).endGluedStabilizer ι₁ ι₂ R)))
        (hQ' : Function.RightInverse Q' (((jetOperator 2
          (volume.restrict thricePuncturedSphereReal) M').comp
            (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).coprod
              ((positiveEndBandChart q).endGluedStabilizer ι₁' ι₂' R))),
        ‖Q‖ ≤ C → ‖Q'‖ ≤ C →
          ∃ (h : Function.Bijective
              ((positiveEndBandChart q).endGluingKerMap (farEndTransfer q) M N hQ))
            (h' : Function.Bijective
              ((positiveEndBandChart q).endGluingKerMap (farEndTransfer q) M N hQ'))
            (c : ℝ), 0 < c ∧
            ∀ (hA₁ : Function.Surjective (((jetOperator 2
                (volume.restrict thricePuncturedSphereReal) M).comp
                  (ConformalSobolev.H1 V thricePuncturedSphereReal
                    cylindricalWeight).subtypeL).coprod ι₁))
              (hA₂ : Function.Surjective
                (((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).coprod ι₂))
              (hA₁' : Function.Surjective (((jetOperator 2
                (volume.restrict thricePuncturedSphereReal) M).comp
                  (ConformalSobolev.H1 V thricePuncturedSphereReal
                    cylindricalWeight).subtypeL).coprod ι₁'))
              (hA₂' : Function.Surjective
                (((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).coprod ι₂'))
              t, endGluingDetLineEquiv hQ' hA₁' hA₂' h' t =
                c • endGluingDetLineEquiv hQ hA₁ hA₂ h t := by
  -- The right inverses `(id × κᵢ) ∘ Qᵢ` of the pieces stabilized by the third choice:
  have hQ₁'' : (((jetOperator 2 (volume.restrict thricePuncturedSphereReal) M).comp
      (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).coprod
        ι₁'').comp (((ContinuousLinearMap.id ℝ _).prodMap κ₁).comp Q₁) =
          ContinuousLinearMap.id ℝ _ :=
    ContinuousLinearMap.ext fun y ↦ by simpa [hκ₁] using DFunLike.congr_fun hQ₁ y
  have hQ₂'' : (((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).coprod
      ι₂'').comp (((ContinuousLinearMap.id ℝ _).prodMap κ₂).comp Q₂) =
        ContinuousLinearMap.id ℝ _ :=
    ContinuousLinearMap.ext fun y ↦ by simpa [hκ₂] using DFunLike.congr_fun hQ₂ y
  -- Long necks for the two choices with the bound `C`, and for the enlargement with the bound
  -- `C''` of the enlarged right inverses `Φ ∘ Q` and `Φ' ∘ Q'`.
  set Φ := (ContinuousLinearMap.id ℝ
    (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight)).prodMap (κ₁.prodMap κ₂)
  set Φ' := (ContinuousLinearMap.id ℝ
    (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight)).prodMap (κ₁'.prodMap κ₂')
  obtain ⟨δ₁, hδ₁, R₁, hR₁⟩ := exists_forall_ge_forall_endGluingKerMap_bijective q hM hN hMG hNG
    hι₁ hι₂ hQ₁ hQ₂ B C
  obtain ⟨δ₂, hδ₂, R₂, hR₂⟩ := exists_forall_ge_forall_endGluingKerMap_bijective q hM hN hMG hNG
    hι₁' hι₂' hQ₁' hQ₂' B C
  obtain ⟨δ₃, hδ₃, R₃, hR₃⟩ := exists_forall_ge_forall_endGluingKerMap_bijective q hM hN hMG hNG
    hι₁'' hι₂'' hQ₁'' hQ₂'' B (max (‖Φ‖ * C) (‖Φ'‖ * C))
  refine ⟨min δ₁ (min δ₂ δ₃), lt_min hδ₁ (lt_min hδ₂ hδ₃), max R₁ (max R₂ R₃),
    fun R hR M' hM' hMB hcore hend Q Q' hQ hQ' hQC hQ'C ↦ ?_⟩
  obtain ⟨hR₁R, hR₂R, hR₃R⟩ : R₁ ≤ R ∧ R₂ ≤ R ∧ R₃ ≤ R := by
    simpa only [max_le_iff] using hR
  -- The tolerance `min δ₁ (min δ₂ δ₃)` is within each of the three tolerances.
  have hcore' := fun {δ'} (hδ' : min δ₁ (min δ₂ δ₃) ≤ δ') ↦ hcore.mono fun z h hz ↦ (h hz).trans hδ'
  have hend' := fun {δ'} (hδ' : min δ₁ (min δ₂ δ₃) ≤ δ') ↦ hend.mono fun ζ h hζ ↦ (h hζ).trans hδ'
  have hδ₁' : min δ₁ (min δ₂ δ₃) ≤ δ₁ := min_le_left _ _
  have hδ₂' : min δ₁ (min δ₂ δ₃) ≤ δ₂ := (min_le_right _ _).trans (min_le_left _ _)
  have hδ₃' : min δ₁ (min δ₂ δ₃) ≤ δ₃ := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨c, hc, hct⟩ := exists_pos_endGluingDetLineEquiv_apply_eq_smul_of_enlargement hκ₁ hκ₂
    hκ₁' hκ₂' hκ₁i hκ₂i hκ₁i' hκ₂i' (fun y ↦ ⟨_, DFunLike.congr_fun hQ₁'' y⟩)
    (fun y ↦ ⟨_, DFunLike.congr_fun hQ₂'' y⟩) (hR₃ R hR₃R M' hM' hMB (hcore' hδ₃') (hend' hδ₃'))
    hQ hQ' ((opNorm_comp_le _ _).trans <|
      (mul_le_mul_of_nonneg_left hQC (norm_nonneg _)).trans (le_max_left _ _))
    ((opNorm_comp_le _ _).trans <|
      (mul_le_mul_of_nonneg_left hQ'C (norm_nonneg _)).trans (le_max_right _ _))
    (hR₁ R hR₁R M' hM' hMB (hcore' hδ₁') (hend' hδ₁') Q hQ hQC)
    (hR₂ R hR₂R M' hM' hMB (hcore' hδ₂') (hend' hδ₂') Q' hQ' hQ'C)
  exact ⟨_, _, c, hc, hct⟩

variable [CompleteSpace W] in
/-- **For long necks the glued orientation at an end does not depend on the stabilizers.** In the
setting of `TauCeti.Floer.exists_forall_ge_exists_pos_endGluingDetLineEquiv_apply_eq_smul`, let
`(ι₁, ι₂)` and `(ι₁', ι₂')` be two choices of finite-dimensional stabilizers supported away from
the glued ends, each making the stabilized pieces onto with bounded right inverses. Fix bounds `B`
and `C`. Then there are `δ > 0` and `R₀` such that for every `R ≥ R₀`, every operator `D'` glued
along the neck `R` up to `δ` with coefficient field bounded by `B`, and any right inverses `Q` and
`Q'` of norm at most `C` of `D'` stabilized by the glued stabilizers of the first and of the
second choice, the gluing maps along `Q` and `Q'` are isomorphisms, and the gluing isomorphisms
`det D ⊗ det D_N ≃ det D'` that they induce differ by a positive factor. So the orientation of
`det D'` glued from orientations of `det D` and `det D_N` depends neither on the stabilizers nor on
the right inverses. -/
theorem exists_forall_ge_exists_pos_endGluingDetLineEquiv_apply_eq_smul_of_stabilizers
    (q : Puncture) (hM : MemLp M ∞ (volume.restrict thricePuncturedSphereReal))
    (hN : MemLp N ∞ stripMeasure) {G : ℝ → V × V × V →L[ℝ] W}
    (hMG : TendstoUniformlyOn (fun s t ↦ (M (positiveEndChart q (s, t))).comp
      ((positiveEndBandChart q).transferCoeff cylindricalWeight (fun _ ↦ 1) (s, t))) G atTop
        (Icc 0 1))
    (hNG : TendstoUniformlyOn (Function.curry N) G atBot (Icc 0 1)) {T T' : ℝ}
    (hι₁ : ∀ σ, ∀ᵐ z ∂(volume.restrict thricePuncturedSphereReal),
      T < (positiveEndCoord q z).1 → ι₁ σ z = 0)
    (hι₂ : ∀ σ, ∀ᵐ ζ ∂stripMeasure, ζ.1 < -T → ι₂ σ ζ = 0)
    (hι₁' : ∀ σ, ∀ᵐ z ∂(volume.restrict thricePuncturedSphereReal),
      T' < (positiveEndCoord q z).1 → ι₁' σ z = 0)
    (hι₂' : ∀ σ, ∀ᵐ ζ ∂stripMeasure, ζ.1 < -T' → ι₂' σ ζ = 0)
    {Q₁ : Lp W 2 (volume.restrict thricePuncturedSphereReal) →L[ℝ]
      ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight × S₁}
    {Q₂ : Lp W 2 stripMeasure →L[ℝ] CylinderSobolev.H1 V × S₂}
    {Q₁' : Lp W 2 (volume.restrict thricePuncturedSphereReal) →L[ℝ]
      ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight × S₁'}
    {Q₂' : Lp W 2 stripMeasure →L[ℝ] CylinderSobolev.H1 V × S₂'}
    (hQ₁ : (((jetOperator 2 (volume.restrict thricePuncturedSphereReal) M).comp
      (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).coprod
        ι₁).comp Q₁ = ContinuousLinearMap.id ℝ _)
    (hQ₂ : (((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).coprod ι₂).comp
      Q₂ = ContinuousLinearMap.id ℝ _)
    (hQ₁' : (((jetOperator 2 (volume.restrict thricePuncturedSphereReal) M).comp
      (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).coprod
        ι₁').comp Q₁' = ContinuousLinearMap.id ℝ _)
    (hQ₂' : (((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).coprod
      ι₂').comp Q₂' = ContinuousLinearMap.id ℝ _) (B C : ℝ) :
    ∃ δ > 0, ∃ R₀ : ℝ, ∀ R ≥ R₀, ∀ M' : ℝ × ℝ → V × V × V →L[ℝ] W,
      MemLp M' ∞ (volume.restrict thricePuncturedSphereReal) →
      (∀ᵐ z ∂(volume.restrict thricePuncturedSphereReal), ‖M' z‖ ≤ B) →
      (∀ᵐ z ∂(volume.restrict thricePuncturedSphereReal),
        (positiveEndCoord q z).1 < R → ‖M' z - M z‖ ≤ δ) →
      (∀ᵐ ζ ∂stripMeasure, R ≤ ζ.1 →
        ‖(M' (positiveEndChart q ζ)).comp
            ((positiveEndBandChart q).transferCoeff cylindricalWeight (fun _ ↦ 1) ζ) -
          N (ζ.1 - 2 * R, ζ.2)‖ ≤ δ) →
      ∀ (Q : Lp W 2 (volume.restrict thricePuncturedSphereReal) →L[ℝ]
          ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight × (S₁ × S₂))
        (Q' : Lp W 2 (volume.restrict thricePuncturedSphereReal) →L[ℝ]
          ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight × (S₁' × S₂'))
        (hQ : Function.RightInverse Q (((jetOperator 2
          (volume.restrict thricePuncturedSphereReal) M').comp
            (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).coprod
              ((positiveEndBandChart q).endGluedStabilizer ι₁ ι₂ R)))
        (hQ' : Function.RightInverse Q' (((jetOperator 2
          (volume.restrict thricePuncturedSphereReal) M').comp
            (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).coprod
              ((positiveEndBandChart q).endGluedStabilizer ι₁' ι₂' R))),
        ‖Q‖ ≤ C → ‖Q'‖ ≤ C →
          ∃ (h : Function.Bijective
              ((positiveEndBandChart q).endGluingKerMap (farEndTransfer q) M N hQ))
            (h' : Function.Bijective
              ((positiveEndBandChart q).endGluingKerMap (farEndTransfer q) M N hQ'))
            (c : ℝ), 0 < c ∧
            ∀ (hA₁ : Function.Surjective (((jetOperator 2
                (volume.restrict thricePuncturedSphereReal) M).comp
                  (ConformalSobolev.H1 V thricePuncturedSphereReal
                    cylindricalWeight).subtypeL).coprod ι₁))
              (hA₂ : Function.Surjective
                (((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).coprod ι₂))
              (hA₁' : Function.Surjective (((jetOperator 2
                (volume.restrict thricePuncturedSphereReal) M).comp
                  (ConformalSobolev.H1 V thricePuncturedSphereReal
                    cylindricalWeight).subtypeL).coprod ι₁'))
              (hA₂' : Function.Surjective
                (((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).coprod ι₂'))
              t, endGluingDetLineEquiv hQ' hA₁' hA₂' h' t =
                c • endGluingDetLineEquiv hQ hA₁ hA₂ h t := by
  -- Both choices factor through their common enlargement, stabilized by `ι₁ + ι₁'` on `S₁ × S₁'`
  -- and by `ι₂ + ι₂'` on `S₂ × S₂'`, which is supported away from the glued ends.
  have hι₁'' : ∀ σ, ∀ᵐ z ∂(volume.restrict thricePuncturedSphereReal),
      max T T' < (positiveEndCoord q z).1 → ι₁.coprod ι₁' σ z = 0 :=
    ae_coprod_apply_eq_zero_of_max_lt hι₁ hι₁'
  have hι₂'' : ∀ σ, ∀ᵐ ζ ∂stripMeasure, ζ.1 < -max T T' → ι₂.coprod ι₂' σ ζ = 0 :=
    ae_coprod_apply_eq_zero_of_lt_neg_max hι₂ hι₂'
  exact exists_forall_ge_exists_pos_endGluingDetLineEquiv_apply_eq_smul_of_enlargement
    (κ₁ := ContinuousLinearMap.inl ℝ S₁ S₁') (κ₂ := ContinuousLinearMap.inl ℝ S₂ S₂')
    (κ₁' := ContinuousLinearMap.inr ℝ S₁ S₁') (κ₂' := ContinuousLinearMap.inr ℝ S₂ S₂')
    (by simp) (by simp) (by simp) (by simp) LinearMap.inl_injective LinearMap.inl_injective
    LinearMap.inr_injective LinearMap.inr_injective q hM hN hMG hNG hι₁ hι₂ hι₁' hι₂' hι₁'' hι₂''
    hQ₁ hQ₂ hQ₁' hQ₂' B C

end Stabilizer

end TauCeti.Floer

namespace TauCeti.SymplecticForm

open Function Floer ContinuousLinearMap StripSobolev

section FloerCylinder

attribute [local instance] finiteDimensional_ker_coprod

variable {V S₁ S₂ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup S₁] [NormedSpace ℝ S₁] [FiniteDimensional ℝ S₁]
  [NormedAddCommGroup S₂] [NormedSpace ℝ S₂] [FiniteDimensional ℝ S₂]

/-- **The determinant-line isomorphism of gluing a Floer cylinder into an end of the pair of
pants.** Let `D` and `D'` be the operators on `W^{1,2}_0(S)` of the coefficient fields `M` and
`M'` on the pair of pants, and let `v` be a Floer cylinder of the end datum of `q`, with linearized
operator `D_v` and its reading `N = G ∘ D_v` in the end chart
(`TauCeti.SymplecticForm.detLineEndModelRotationEquiv`). Let `D` and `N`, stabilized by `ι₁` and
`ι₂`, be onto, and let the gluing map along a right inverse `Q` of `D'` stabilized by the glued
stabilizer be bijective. The gluing isomorphism at the end `q`
(`TauCeti.Floer.endGluingDetLineEquiv`) after `det D_v ≃ det N` on the second factor is the
isomorphism `det D ⊗ det D_v ≃ det D'`. -/
noncomputable def floerCylinderEndGluingDetLineEquiv (ω : SymplecticForm V) (q : Puncture)
    {H : Puncture → ℝ → V → ℝ} (hHs : ContDiff ℝ 2 (uncurry (H q)))
    {Jq : ℝ → V → AlmostComplexStructure V}
    (hJq : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jq p.1 p.2).toLinearMap.toContinuousLinearMap)
    {v : ℝ × ℝ → V} (hv : ContDiff ℝ 1 v) {Bv : ℝ}
    (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v ζ‖ ≤ Bv)
    {M M' : ℝ × ℝ → V × V × V →L[ℝ] V}
    {ι₁ : S₁ →L[ℝ] Lp V 2 (volume.restrict thricePuncturedSphereReal)}
    {ι₂ : S₂ →L[ℝ] Lp V 2 stripMeasure}
    [FiniteDimensional ℝ ((jetOperator 2 (volume.restrict thricePuncturedSphereReal) M).comp
      (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).ker]
    [FiniteDimensional ℝ ((jetOperator 2 stripMeasure fun ζ ↦
      (endModelRotation q (fun t ↦ Jq t (v (ζ.1, t))) ζ).comp
        (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          (fun p ↦ positiveEndHamiltonian H q p.2) v ζ)).comp (CylinderSobolev.H1 V).subtypeL).ker]
    {R : ℝ} {Q : Lp V 2 (volume.restrict thricePuncturedSphereReal) →L[ℝ]
      ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight × (S₁ × S₂)}
    (hQ : Function.RightInverse Q (((jetOperator 2 (volume.restrict thricePuncturedSphereReal)
      M').comp (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).coprod
        ((positiveEndBandChart q).endGluedStabilizer ι₁ ι₂ R)))
    (h₁ : Function.Surjective (((jetOperator 2 (volume.restrict thricePuncturedSphereReal) M).comp
      (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).coprod ι₁))
    (h₂ : Function.Surjective (((jetOperator 2 stripMeasure fun ζ ↦
      (endModelRotation q (fun t ↦ Jq t (v (ζ.1, t))) ζ).comp
        (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          (fun p ↦ positiveEndHamiltonian H q p.2) v ζ)).comp
            (CylinderSobolev.H1 V).subtypeL).coprod ι₂))
    (h : Function.Bijective ((positiveEndBandChart q).endGluingKerMap (farEndTransfer q) M
      (fun ζ ↦ (endModelRotation q (fun t ↦ Jq t (v (ζ.1, t))) ζ).comp
        (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          (fun p ↦ positiveEndHamiltonian H q p.2) v ζ)) hQ)) :
    (((jetOperator 2 (volume.restrict thricePuncturedSphereReal) M).comp
        (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL :
          ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight →L[ℝ]
            Lp V 2 (volume.restrict thricePuncturedSphereReal)) :
        ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight →ₗ[ℝ]
          Lp V 2 (volume.restrict thricePuncturedSphereReal)).detLine ⊗[ℝ]
      ((ω.floerSobolevOperator 2 (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
        (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v :
          CylinderSobolev.W1p V 2 →L[ℝ] Lp V 2 stripMeasure) :
        CylinderSobolev.W1p V 2 →ₗ[ℝ] Lp V 2 stripMeasure).detLine ≃ₗ[ℝ]
      (((jetOperator 2 (volume.restrict thricePuncturedSphereReal) M').comp
        (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL :
          ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight →L[ℝ]
            Lp V 2 (volume.restrict thricePuncturedSphereReal)) :
        ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight →ₗ[ℝ]
          Lp V 2 (volume.restrict thricePuncturedSphereReal)).detLine :=
  (TensorProduct.congr (LinearEquiv.refl ℝ _)
    (ω.detLineEndModelRotationEquiv q hHs hJq hv hvB)).trans (endGluingDetLineEquiv hQ h₁ h₂ h)

/-- `TauCeti.SymplecticForm.floerCylinderEndGluingDetLineEquiv` is the gluing isomorphism at the
end after the isomorphism `det D_v ≃ det N` on the second factor. -/
theorem floerCylinderEndGluingDetLineEquiv_apply (ω : SymplecticForm V) (q : Puncture)
    {H : Puncture → ℝ → V → ℝ} (hHs : ContDiff ℝ 2 (uncurry (H q)))
    {Jq : ℝ → V → AlmostComplexStructure V}
    (hJq : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jq p.1 p.2).toLinearMap.toContinuousLinearMap)
    {v : ℝ × ℝ → V} (hv : ContDiff ℝ 1 v) {Bv : ℝ}
    (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v ζ‖ ≤ Bv)
    {M M' : ℝ × ℝ → V × V × V →L[ℝ] V}
    {ι₁ : S₁ →L[ℝ] Lp V 2 (volume.restrict thricePuncturedSphereReal)}
    {ι₂ : S₂ →L[ℝ] Lp V 2 stripMeasure}
    [FiniteDimensional ℝ ((jetOperator 2 (volume.restrict thricePuncturedSphereReal) M).comp
      (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).ker]
    [FiniteDimensional ℝ ((jetOperator 2 stripMeasure fun ζ ↦
      (endModelRotation q (fun t ↦ Jq t (v (ζ.1, t))) ζ).comp
        (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          (fun p ↦ positiveEndHamiltonian H q p.2) v ζ)).comp (CylinderSobolev.H1 V).subtypeL).ker]
    {R : ℝ} {Q : Lp V 2 (volume.restrict thricePuncturedSphereReal) →L[ℝ]
      ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight × (S₁ × S₂)}
    (hQ : Function.RightInverse Q (((jetOperator 2 (volume.restrict thricePuncturedSphereReal)
      M').comp (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).coprod
        ((positiveEndBandChart q).endGluedStabilizer ι₁ ι₂ R)))
    (h₁ : Function.Surjective (((jetOperator 2 (volume.restrict thricePuncturedSphereReal) M).comp
      (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).coprod ι₁))
    (h₂ : Function.Surjective (((jetOperator 2 stripMeasure fun ζ ↦
      (endModelRotation q (fun t ↦ Jq t (v (ζ.1, t))) ζ).comp
        (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          (fun p ↦ positiveEndHamiltonian H q p.2) v ζ)).comp
            (CylinderSobolev.H1 V).subtypeL).coprod ι₂))
    (h : Function.Bijective ((positiveEndBandChart q).endGluingKerMap (farEndTransfer q) M
      (fun ζ ↦ (endModelRotation q (fun t ↦ Jq t (v (ζ.1, t))) ζ).comp
        (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          (fun p ↦ positiveEndHamiltonian H q p.2) v ζ)) hQ)) (t) :
    ω.floerCylinderEndGluingDetLineEquiv q hHs hJq hv hvB hQ h₁ h₂ h t =
      endGluingDetLineEquiv hQ h₁ h₂ h (TensorProduct.congr (LinearEquiv.refl ℝ _)
        (ω.detLineEndModelRotationEquiv q hHs hJq hv hvB) t) :=
  (rfl)

/-- On pure tensors, `TauCeti.SymplecticForm.floerCylinderEndGluingDetLineEquiv` glues the first
factor with the image of the second in `det N`. -/
theorem floerCylinderEndGluingDetLineEquiv_tmul (ω : SymplecticForm V) (q : Puncture)
    {H : Puncture → ℝ → V → ℝ} (hHs : ContDiff ℝ 2 (uncurry (H q)))
    {Jq : ℝ → V → AlmostComplexStructure V}
    (hJq : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jq p.1 p.2).toLinearMap.toContinuousLinearMap)
    {v : ℝ × ℝ → V} (hv : ContDiff ℝ 1 v) {Bv : ℝ}
    (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v ζ‖ ≤ Bv)
    {M M' : ℝ × ℝ → V × V × V →L[ℝ] V}
    {ι₁ : S₁ →L[ℝ] Lp V 2 (volume.restrict thricePuncturedSphereReal)}
    {ι₂ : S₂ →L[ℝ] Lp V 2 stripMeasure}
    [FiniteDimensional ℝ ((jetOperator 2 (volume.restrict thricePuncturedSphereReal) M).comp
      (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).ker]
    [FiniteDimensional ℝ ((jetOperator 2 stripMeasure fun ζ ↦
      (endModelRotation q (fun t ↦ Jq t (v (ζ.1, t))) ζ).comp
        (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          (fun p ↦ positiveEndHamiltonian H q p.2) v ζ)).comp (CylinderSobolev.H1 V).subtypeL).ker]
    {R : ℝ} {Q : Lp V 2 (volume.restrict thricePuncturedSphereReal) →L[ℝ]
      ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight × (S₁ × S₂)}
    (hQ : Function.RightInverse Q (((jetOperator 2 (volume.restrict thricePuncturedSphereReal)
      M').comp (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).coprod
        ((positiveEndBandChart q).endGluedStabilizer ι₁ ι₂ R)))
    (h₁ : Function.Surjective (((jetOperator 2 (volume.restrict thricePuncturedSphereReal) M).comp
      (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).coprod ι₁))
    (h₂ : Function.Surjective (((jetOperator 2 stripMeasure fun ζ ↦
      (endModelRotation q (fun t ↦ Jq t (v (ζ.1, t))) ζ).comp
        (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          (fun p ↦ positiveEndHamiltonian H q p.2) v ζ)).comp
            (CylinderSobolev.H1 V).subtypeL).coprod ι₂))
    (h : Function.Bijective ((positiveEndBandChart q).endGluingKerMap (farEndTransfer q) M
      (fun ζ ↦ (endModelRotation q (fun t ↦ Jq t (v (ζ.1, t))) ζ).comp
        (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          (fun p ↦ positiveEndHamiltonian H q p.2) v ζ)) hQ)) (a b) :
    ω.floerCylinderEndGluingDetLineEquiv q hHs hJq hv hvB hQ h₁ h₂ h (a ⊗ₜ b) =
      endGluingDetLineEquiv hQ h₁ h₂ h (a ⊗ₜ ω.detLineEndModelRotationEquiv q hHs hJq hv hvB b) :=
  (rfl)

end FloerCylinder

end TauCeti.SymplecticForm
