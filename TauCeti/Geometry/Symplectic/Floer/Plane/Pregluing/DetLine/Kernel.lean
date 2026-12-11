/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Plane.Pregluing.DetLine
import TauCeti.Analysis.Fredholm.DeterminantLine.Surjective
import TauCeti.Analysis.Fredholm.DeterminantLine.SurjectiveGluing
import TauCeti.Analysis.Normed.Operator.Prod
import TauCeti.Analysis.Sobolev.Conformal.BandChart.Gluing
import TauCeti.Analysis.Sobolev.Conformal.BandChart.Gluing.Index
import TauCeti.Analysis.Sobolev.Strip.Glued.Basic
import TauCeti.LinearAlgebra.Determinant.DirectSum.Bijective
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Coprod

/-!
# The glued orientation along the pre-glued PSS plane, read through the kernels

Let `u` be a map of the positive PSS plane `ℂ` whose end converges exponentially to a one-periodic
orbit `x`, `v` a Floer cylinder breaking off that end at `x`, and `w_R = preglueEnd x u v R` the
pre-glued plane. For regular pieces, `D_u` and `D_v` onto, the gluing isomorphism
`det D_u ⊗ det D_v ≃ det D_{w_R}` (`TauCeti.Floer.PSSPlane.preglueEndDetLineEquiv`) gives the
orientation of the glued planes near the broken plane `(u, v)`. Since the three operators are onto,
their determinant lines are those of their kernels (`LinearMap.detLineEquivOfSurjective`). This file
reads the gluing isomorphism through the kernels, in the namespace `TauCeti.Floer.PSSPlane`.

* **The kernels** (`TauCeti.Floer.PSSPlane.preglueEndKerEquiv`). When the pregluing of the kernels
  followed by the projection `p ↦ p - Q (D_{w_R} p)` along a right inverse `Q` of `D_{w_R}` is a
  bijection, as for long necks, it is a linear isomorphism `ker D_u × ker D_v ≃ ker D_{w_R}`.
* **No sign** (`TauCeti.Floer.PSSPlane.detLineEquivOfSurjective_preglueEndDetLineEquiv`). Read
  through the kernels, the gluing isomorphism sends `a ⊗ b` to the exterior product of `a` and `b`
  transported along this isomorphism of kernels. So it sends `a₁ ∧ ⋯ ∧ aₙ` tensored with
  `b₁ ∧ ⋯ ∧ bₘ`, for kernel bases of `D_u` and `D_v`, to the exterior product of the glued basis
  (`coe_detLineEquivOfSurjective_preglueEndDetLineEquiv_detLineEquivOfSurjective_symm_tmul`).
* **A rigid plane**
  (`TauCeti.Floer.PSSPlane.coe_detLineEquivOfSurjective_preglueEndDetLineEquiv_eq_ι`,
  `coe_detLineEquivOfSurjective_preglueEndDetLineEquiv_of_finrank_eq_zero`). For `D_u` bijective
  and `ker D_v` a line, the isomorphism sends the canonical orientation of `det D_u` tensored with
  `ξ ∈ ker D_v` to the glued vector of `ξ`. For a regular cylinder of index one, `ξ = ∂s v` and its
  glued vector spans `ker D_{w_R}`
  (`exists_forall_eventually_ker_floerConformalSobolevOperator_preglueEnd_eq_span_singleton`), so
  the glued orientation is that of the glued translation.

The comparison of the glued translation with the derivative of the glued planes in the neck length,
the boundary orientation of the moduli space, is not treated here.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Section A.2
  (determinant line bundles).
-/

public section

open Set Function Filter Topology MeasureTheory
open scoped ENNReal NNReal TensorProduct

namespace TauCeti.Floer.PSSPlane

open SymplecticForm ContinuousLinearMap
open StripSobolev (stripMeasure)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- If `D_v` is onto, so is the operator of its coefficient field. -/
private theorem surjective_jetOperator_floerJetCoeff (ω : SymplecticForm V)
    {H : ℝ → V → ℝ} {Je : ℝ → V → AlmostComplexStructure V}
    {v : ℝ × ℝ → V} (hDv : Function.Surjective (ω.floerSobolevOperator 2
      (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun p ↦ H p.2) v)) :
    Function.Surjective ((jetOperator 2 stripMeasure
      (ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun p ↦ H p.2) v)).comp (CylinderSobolev.H1 V).subtypeL) := by
  rw [← floerSobolevOperator_def]
  exact hDv

/-- The gluing map of the stabilized kernels along the right inverse `Q × 0` reads, on the first
component, the pregluing followed by the projection `p ↦ p - Q (D_{w_R} p)`. -/
private theorem coe_endGluingKerMap_fst_eq_projKerOfRightInverse (ω : SymplecticForm V)
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt : ℝ × ℝ → V → ℝ}
    (R : ℝ) {M N : ℝ × ℝ → V × V × V →L[ℝ] V} {w : ℝ × ℝ → V}
    {Q : Lp V 2 (volume.restrict (univ : Set (ℝ × ℝ))) →L[ℝ]
      ConformalSobolev.H1 V univ cylindricalWeight}
    (hQ : Function.RightInverse Q (ω.floerConformalSobolevOperator univ
      cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt w))
    (k : (((jetOperator 2 (volume.restrict (univ : Set (ℝ × ℝ))) M).comp
        (ConformalSobolev.H1 V univ cylindricalWeight).subtypeL).coprod
          (0 : Unit →L[ℝ] Lp V 2 (volume.restrict (univ : Set (ℝ × ℝ))))).ker ×
      (((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).coprod
        (0 : Unit →L[ℝ] Lp V 2 stripMeasure)).ker) :
    (endLiftBandChart.endGluingKerMap farEndTransfer M N
        (rightInverse_prod_zero_coprod_endGluedStabilizer_zero ω R hQ) k :
        ConformalSobolev.H1 V univ cylindricalWeight × (Unit × Unit)).1 =
      (ω.floerConformalSobolevOperator univ cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt w).projKerOfRightInverse Q hQ
        (ConformalBandChart.endPreglue farEndTransfer R
          ((k.1 : _ × Unit), (k.2 : _ × Unit))).1 := by
  rw [ConformalBandChart.coe_endGluingKerMap_apply,
    ContinuousLinearMap.coe_projKerOfRightInverse_apply]
  simp [floerConformalSobolevOperator_def]

/-- **The gluing isomorphism of the kernels along the pre-glued plane.** If the pregluing
of the kernels followed by the projection `p ↦ p - Q (D_{w_R} p)` along a right inverse `Q` of
`D_{w_R}` is a bijection `ker D_u × ker D_v → ker D_{w_R}`, as it is for long necks and right
inverses of bounded norm
(`eventually_forall_projKerOfRightInverse_endPreglue_bijective_preglueEnd`), this is that bijection
as a linear isomorphism. -/
noncomputable def preglueEndKerEquiv (ω : SymplecticForm V) {H : ℝ → V → ℝ}
    {Je : ℝ → V → AlmostComplexStructure V}
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt : ℝ × ℝ → V → ℝ} (x : ℝ → V)
    {u v : ℝ × ℝ → V} (R : ℝ) {Q : Lp V 2 (volume.restrict (univ : Set (ℝ × ℝ))) →L[ℝ]
      ConformalSobolev.H1 V univ cylindricalWeight}
    (hQ : Function.RightInverse Q (ω.floerConformalSobolevOperator univ
      cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
        (preglueEnd x u v R)))
    (h : Function.Bijective fun k : (ω.floerConformalSobolevOperator univ
        cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).ker ×
        (ω.floerSobolevOperator 2 (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
          (fun _ _ ↦ 0) (fun p ↦ H p.2) v).ker ↦
      (ω.floerConformalSobolevOperator univ cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
          (preglueEnd x u v R)).projKerOfRightInverse Q hQ
        (ConformalBandChart.endPreglue (S₁ := Unit) (S₂ := Unit) farEndTransfer R
          (((k.1 : _), ()), ((k.2 : _), ()))).1) :
    ((ω.floerConformalSobolevOperator univ cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).ker ×
      (ω.floerSobolevOperator 2 (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
        (fun _ _ ↦ 0) (fun p ↦ H p.2) v).ker) ≃ₗ[ℝ]
      (ω.floerConformalSobolevOperator univ cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt (preglueEnd x u v R)).ker :=
  LinearEquiv.ofBijective
    { toFun := fun k ↦ (ω.floerConformalSobolevOperator univ cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
          (preglueEnd x u v R)).projKerOfRightInverse Q hQ
        (ConformalBandChart.endPreglue (S₁ := Unit) (S₂ := Unit) farEndTransfer R
          (((k.1 : _), ()), ((k.2 : _), ()))).1
      map_add' := fun k k' ↦ by
        rw [← map_add, ← Prod.fst_add, ← map_add]
        -- The pairs `((k₁, ()), (k₂, ()))` add componentwise, and `Unit` has a single element.
        rfl
      map_smul' := fun c k ↦ by
        rw [RingHom.id_apply, ← map_smul, ← Prod.smul_fst, ← map_smul]
        -- Scalars act on the pairs `((k₁, ()), (k₂, ()))` componentwise.
        rfl }
    h

/-- `TauCeti.Floer.PSSPlane.preglueEndKerEquiv` sends `(k₁, k₂)` to the projection
`p - Q (D_{w_R} p)` to the kernel of the pregluing `p` of `(k₁, k₂)`. -/
@[simp]
theorem preglueEndKerEquiv_apply (ω : SymplecticForm V) {H : ℝ → V → ℝ}
    {Je : ℝ → V → AlmostComplexStructure V}
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt : ℝ × ℝ → V → ℝ} (x : ℝ → V)
    {u v : ℝ × ℝ → V} (R : ℝ) {Q : Lp V 2 (volume.restrict (univ : Set (ℝ × ℝ))) →L[ℝ]
      ConformalSobolev.H1 V univ cylindricalWeight}
    (hQ : Function.RightInverse Q (ω.floerConformalSobolevOperator univ
      cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
        (preglueEnd x u v R)))
    (h : Function.Bijective fun k : (ω.floerConformalSobolevOperator univ
        cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).ker ×
        (ω.floerSobolevOperator 2 (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
          (fun _ _ ↦ 0) (fun p ↦ H p.2) v).ker ↦
      (ω.floerConformalSobolevOperator univ cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
          (preglueEnd x u v R)).projKerOfRightInverse Q hQ
        (ConformalBandChart.endPreglue (S₁ := Unit) (S₂ := Unit) farEndTransfer R
          (((k.1 : _), ()), ((k.2 : _), ()))).1)
    (k : (ω.floerConformalSobolevOperator univ cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).ker ×
      (ω.floerSobolevOperator 2 (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
        (fun _ _ ↦ 0) (fun p ↦ H p.2) v).ker) :
    preglueEndKerEquiv ω x R hQ h k =
      (ω.floerConformalSobolevOperator univ cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
          (preglueEnd x u v R)).projKerOfRightInverse Q hQ
        (ConformalBandChart.endPreglue (S₁ := Unit) (S₂ := Unit) farEndTransfer R
          (((k.1 : _), ()), ((k.2 : _), ()))).1 :=
  (rfl)

/-- **The glued orientation of regular pieces, read through the kernels.** Under the hypotheses of
`TauCeti.Floer.PSSPlane.preglueEndDetLineEquiv`, read the determinant lines of the surjective
operators `D_u`, `D_v` and `D_{w_R}` as the determinant lines of their kernels
(`LinearMap.detLineEquivOfSurjective`). Then the gluing isomorphism
`det D_u ⊗ det D_v ≃ det D_{w_R}` sends `a ⊗ b` to the exterior product of `a` and `b`
(`TauCeti.detLineProdEquiv`) transported along the gluing isomorphism of the kernels
`ker D_u × ker D_v ≃ ker D_{w_R}` (`TauCeti.Floer.PSSPlane.preglueEndKerEquiv`), with no sign.
So the glued orientation of `ker D_{w_R}` is that of the glued images of an oriented basis of
`ker D_u` followed by an oriented basis of `ker D_v`. -/
theorem detLineEquivOfSurjective_preglueEndDetLineEquiv (ω : SymplecticForm V)
    {H : ℝ → V → ℝ}
    (hHs : ContDiff ℝ 2 (uncurry H)) {Je : ℝ → V → AlmostComplexStructure V}
    (hJe : ContDiff ℝ 1 fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap)
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt : ℝ × ℝ → V → ℝ} (x : ℝ → V)
    {u v : ℝ × ℝ → V} (hv : ContDiff ℝ 1 v)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H p.2) v ζ‖ ≤ Bv)
    [FiniteDimensional ℝ (ω.floerConformalSobolevOperator univ
      cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).ker]
    [FiniteDimensional ℝ (ω.floerSobolevOperator 2
      (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun p ↦ H p.2) v).ker]
    (hDu : Function.Surjective (ω.floerConformalSobolevOperator univ
      cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u))
    (hDv : Function.Surjective (ω.floerSobolevOperator 2
      (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun p ↦ H p.2) v))
    (R : ℝ) {Q : Lp V 2 (volume.restrict (univ : Set (ℝ × ℝ))) →L[ℝ]
      ConformalSobolev.H1 V univ cylindricalWeight}
    (hQ : Function.RightInverse Q (ω.floerConformalSobolevOperator univ
      cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
        (preglueEnd x u v R)))
    (h : Function.Bijective fun k : (ω.floerConformalSobolevOperator univ
        cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).ker ×
        (ω.floerSobolevOperator 2 (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
          (fun _ _ ↦ 0) (fun p ↦ H p.2) v).ker ↦
      (ω.floerConformalSobolevOperator univ cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
          (preglueEnd x u v R)).projKerOfRightInverse Q hQ
        (ConformalBandChart.endPreglue (S₁ := Unit) (S₂ := Unit) farEndTransfer R
          (((k.1 : _), ()), ((k.2 : _), ()))).1)
    (a : TauCeti.detLine ℝ (ω.floerConformalSobolevOperator univ
      cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).ker)
    (b : TauCeti.detLine ℝ (ω.floerSobolevOperator 2
      (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun p ↦ H p.2) v).ker) :
    LinearMap.detLineEquivOfSurjective hQ.surjective
        (preglueEndDetLineEquiv ω hHs hJe x hv hvB hDu hDv R hQ h
          ((LinearMap.detLineEquivOfSurjective hDu).symm a ⊗ₜ
            (LinearMap.detLineEquivOfSurjective hDv).symm b)) =
      (preglueEndKerEquiv ω x R hQ h).detLineCongr (TauCeti.detLineProdEquiv ℝ _ _ (a ⊗ₜ b)) := by
  have hker := ker_jetOperator_endRotation_comp_floerJetCoeff ω hHs hJe hv hvB
  have :=
    finiteDimensional_ker_jetOperator_endRotation_comp_floerJetCoeff ω hHs hJe hv hvB
  have := finiteDimensional_ker_jetOperator_floerConformalJetCoeff ω J Ks Kt u
  have hQ' := rightInverse_prod_zero_coprod_endGluedStabilizer_zero ω R hQ
  have hA₂ :=
    surjective_jetOperator_endRotation_comp_floerJetCoeff_coprod_zero ω hHs hJe hv hvB hDv
  -- The operators of the coefficient fields of `D_u`, `D_{w_R}`, `D_v` and the rotated `D_v`.
  have hDu' := hDu
  have hQw := hQ
  have hDv' := hDv
  have hDv'' := hA₂
  rw [floerConformalSobolevOperator_def] at hDu' hQw
  rw [floerSobolevOperator_def] at hDv'
  rw [coprod_zero_right, coe_comp] at hDv''
  -- Read the gluing isomorphism on the kernels of the coefficient fields.
  rw [preglueEndDetLineEquiv_apply ω hHs hJe x hv hvB hDu hDv R hQ h hQ'
      (by rw [coprod_zero_right, coe_comp]; exact hDu'.comp Prod.fst_surjective) hA₂
      (bijective_endGluingKerMap_preglueEnd ω hHs hJe x hv hvB R hQ h),
    floerCylinderEndGluingDetLineEquiv_apply,
    LinearMap.detLineEquivOfSurjective_detLineCongrOfEq hQw.surjective hQ.surjective,
    TensorProduct.congr_tmul, TensorProduct.congr_tmul, LinearEquiv.refl_apply,
    LinearEquiv.refl_apply, LinearMap.detLineCongrOfEq_detLineEquivOfSurjective_symm hDu hDu',
    LinearEquiv.trans_apply, LinearMap.detLineCongrOfEq_detLineEquivOfSurjective_symm hDv hDv',
    detLineJetOperatorCompEquiv_def,
    LinearMap.detLineCongr_detLineEquivOfSurjective_symm hDv' hDv''.of_comp,
    -- The gluing isomorphism of the kernels, read on the kernels of the coefficient fields.
    ConformalBandChart.detLineEquivOfSurjective_endGluingDetLineEquiv _ hQw hQ' hDu' hDv''.of_comp
      _ _ _
      (((LinearEquiv.ofEq _ _ (by rw [floerConformalSobolevOperator_def])).prodCongr
        (LinearEquiv.ofEq _ _ hker.symm)).symm ≪≫ₗ (preglueEndKerEquiv ω x R hQ h ≪≫ₗ
          LinearEquiv.ofEq _ _ (by rw [floerConformalSobolevOperator_def])))
      (fun k ↦ by
        simp only [LinearEquiv.trans_apply, LinearEquiv.prodCongr_symm,
          LinearEquiv.prodCongr_apply, LinearEquiv.coe_ofEq_apply, LinearEquiv.ofEq_symm,
          preglueEndKerEquiv_apply, coe_projKerOfRightInverse_apply,
          floerConformalSobolevOperator_def])]
  -- Collect the transports of the factors into a transport of `det (ker D_u × ker D_v)`.
  rw [← LinearEquiv.trans_apply b, ← LinearEquiv.detLineCongr_trans, ← TensorProduct.congr_tmul,
    ← TauCeti.detLineCongr_prodCongr_detLineProdEquiv]
  -- Merge the three successive transports into one, along the composite of the isomorphisms.
  rw [← LinearEquiv.trans_apply (TauCeti.detLineProdEquiv ℝ _ _ (a ⊗ₜ b)),
    ← LinearEquiv.detLineCongr_trans,
    ← LinearEquiv.trans_apply (TauCeti.detLineProdEquiv ℝ _ _ (a ⊗ₜ b)),
    ← LinearEquiv.detLineCongr_trans]
  -- All the identifications of kernels are the identity on the underlying sections.
  refine congrArg (LinearEquiv.detLineCongr · _) (LinearEquiv.ext fun k ↦ Subtype.ext ?_)
  simp only [LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply, LinearEquiv.prodCongr_symm,
    LinearEquiv.coe_ofEq_apply, LinearEquiv.ofEq_symm, LinearEquiv.ofSubmodules_apply,
    LinearEquiv.refl_apply, preglueEndKerEquiv_apply, coe_projKerOfRightInverse_apply]

/-- **Gluing a rigid PSS plane to a cylinder.** Under the hypotheses of
`TauCeti.Floer.PSSPlane.preglueEndDetLineEquiv`, suppose that `D_u` has zero kernel, as for a rigid
regular PSS plane, so that `det D_u` has the canonical generator `1`. Then for every family
`ξ₁, …, ξₙ` in the kernel of `D_v`, `n = dim ker D_v`, the gluing isomorphism sends
`1 ⊗ (ξ₁ ∧ ⋯ ∧ ξₙ)`, read through the kernels, to the exterior product of the glued vectors
`preglueEndKerEquiv (0, ξᵢ)`, the projections `p - Q (D_{w_R} p)` of the pregluings `p` of
`(0, ξᵢ)`, as elements of the exterior algebra of `ker D_{w_R}`. For a Floer cylinder `v` of index
one, `n = 1` and `ker D_v` is the line spanned by its translation `ξ = ∂s v`
(`exists_ker_floerSobolevOperator_eq_span_singleton_of_finrank_eq_one`), and `ker D_{w_R}` is
spanned by the glued translation
(`exists_forall_eventually_ker_floerConformalSobolevOperator_preglueEnd_eq_span_singleton`): the
glued orientation of `ker D_{w_R}` is the one given by the glued translation of `v`. -/
theorem coe_detLineEquivOfSurjective_preglueEndDetLineEquiv_of_finrank_eq_zero
    (ω : SymplecticForm V) {H : ℝ → V → ℝ}
    (hHs : ContDiff ℝ 2 (uncurry H)) {Je : ℝ → V → AlmostComplexStructure V}
    (hJe : ContDiff ℝ 1 fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap)
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt : ℝ × ℝ → V → ℝ} (x : ℝ → V)
    {u v : ℝ × ℝ → V} (hv : ContDiff ℝ 1 v)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H p.2) v ζ‖ ≤ Bv)
    [FiniteDimensional ℝ (ω.floerConformalSobolevOperator univ
      cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).ker]
    [FiniteDimensional ℝ (ω.floerSobolevOperator 2
      (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun p ↦ H p.2) v).ker]
    (hDu : Function.Surjective (ω.floerConformalSobolevOperator univ
      cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u))
    (hDv : Function.Surjective (ω.floerSobolevOperator 2
      (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun p ↦ H p.2) v))
    (R : ℝ) {Q : Lp V 2 (volume.restrict (univ : Set (ℝ × ℝ))) →L[ℝ]
      ConformalSobolev.H1 V univ cylindricalWeight}
    (hQ : Function.RightInverse Q (ω.floerConformalSobolevOperator univ
      cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
        (preglueEnd x u v R)))
    (h : Function.Bijective fun k : (ω.floerConformalSobolevOperator univ
        cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).ker ×
        (ω.floerSobolevOperator 2 (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
          (fun _ _ ↦ 0) (fun p ↦ H p.2) v).ker ↦
      (ω.floerConformalSobolevOperator univ cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
          (preglueEnd x u v R)).projKerOfRightInverse Q hQ
        (ConformalBandChart.endPreglue (S₁ := Unit) (S₂ := Unit) farEndTransfer R
          (((k.1 : _), ()), ((k.2 : _), ()))).1)
    (hu0 : Module.finrank ℝ (ω.floerConformalSobolevOperator univ
      cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).ker = 0)
    (ξ : Fin (Module.finrank ℝ (ω.floerSobolevOperator 2
      (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun p ↦ H p.2) v).ker) →
      (ω.floerSobolevOperator 2 (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
        (fun _ _ ↦ 0) (fun p ↦ H p.2) v).ker) :
    (LinearMap.detLineEquivOfSurjective hQ.surjective
        (preglueEndDetLineEquiv ω hHs hJe x hv hvB hDu hDv R hQ h
          ((LinearMap.detLineEquivOfSurjective hDu).symm
              ((TauCeti.detLineEquivOfFinrankEqZero hu0).symm 1) ⊗ₜ
            (LinearMap.detLineEquivOfSurjective hDv).symm (exteriorPower.ιMulti ℝ _ ξ))) :
          ExteriorAlgebra ℝ (ω.floerConformalSobolevOperator univ
            cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
              (preglueEnd x u v R)).ker) =
      ExteriorAlgebra.ιMulti ℝ _ fun i ↦ preglueEndKerEquiv ω x R hQ h (0, ξ i) := by
  have : Subsingleton (ω.floerConformalSobolevOperator univ
      cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).ker :=
    Module.finrank_zero_iff.1 hu0
  -- With a zero first factor, the kernel of `D_v` is the product of the kernels.
  let e := LinearEquiv.ofBijective (LinearMap.inr ℝ
    (ω.floerConformalSobolevOperator univ cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).ker
    (ω.floerSobolevOperator 2 (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H p.2) v).ker)
    ⟨LinearMap.inr_injective, fun k ↦ ⟨k.2, Prod.ext (Subsingleton.elim _ _) rfl⟩⟩
  -- `e` is `LinearMap.inr`, so its second component is the identity.
  have he (k) : (e k).2 = k := rfl
  rw [detLineEquivOfSurjective_preglueEndDetLineEquiv,
    TauCeti.detLineProdEquiv_detLineEquivOfFinrankEqZero_symm_one_tmul hu0 e he,
    ← LinearEquiv.trans_apply, ← LinearEquiv.detLineCongr_trans,
    LinearEquiv.coe_detLineCongr_of_coe_eq_ιMulti _ (exteriorPower.ιMulti_apply_coe _ _ ξ)]
  refine congrArg (ExteriorAlgebra.ιMulti ℝ _) (funext fun i ↦ ?_)
  rw [Function.comp_apply, LinearEquiv.trans_apply]
  exact congrArg _ (Prod.ext (Subsingleton.elim _ _) (he _))

/-- **The glued orientation of regular pieces is the orientation of the glued kernel basis.**
Under the hypotheses of `TauCeti.Floer.PSSPlane.preglueEndDetLineEquiv`, the operators `D_u`, `D_v`
and `D_{w_R}` are onto, so their determinant lines are those of their kernels
(`LinearMap.detLineEquivOfSurjective`), oriented by ordered bases. Let `a` and `b` be families of
`dim ker D_u` and `dim ker D_v` kernel elements, and let `c` be their gluing: `c i` is the pregluing
of `(a i, 0)`, for the first `dim ker D_u` indices, and of `(0, b i)` for the others, projected to
`ker D_{w_R}` along the range of `Q`. Then the gluing isomorphism sends `a₁ ∧ ⋯ ∧ aₙ` tensored with
`b₁ ∧ ⋯ ∧ bₘ` to `c₁ ∧ ⋯ ∧ cₙ₊ₘ`, with no sign. -/
theorem coe_detLineEquivOfSurjective_preglueEndDetLineEquiv_detLineEquivOfSurjective_symm_tmul
    (ω : SymplecticForm V) {H : ℝ → V → ℝ}
    (hHs : ContDiff ℝ 2 (uncurry H)) {Je : ℝ → V → AlmostComplexStructure V}
    (hJe : ContDiff ℝ 1 fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap)
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt : ℝ × ℝ → V → ℝ} (x : ℝ → V)
    {u v : ℝ × ℝ → V} (hv : ContDiff ℝ 1 v)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H p.2) v ζ‖ ≤ Bv)
    [FiniteDimensional ℝ (ω.floerConformalSobolevOperator univ
      cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).ker]
    [FiniteDimensional ℝ (ω.floerSobolevOperator 2
      (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun p ↦ H p.2) v).ker]
    (hDu : Function.Surjective (ω.floerConformalSobolevOperator univ
      cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u))
    (hDv : Function.Surjective (ω.floerSobolevOperator 2
      (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun p ↦ H p.2) v))
    (R : ℝ) {Q : Lp V 2 (volume.restrict (univ : Set (ℝ × ℝ))) →L[ℝ]
      ConformalSobolev.H1 V univ cylindricalWeight}
    (hQ : Function.RightInverse Q (ω.floerConformalSobolevOperator univ
      cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
        (preglueEnd x u v R)))
    (h : Function.Bijective fun k : (ω.floerConformalSobolevOperator univ
        cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).ker ×
        (ω.floerSobolevOperator 2 (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
          (fun _ _ ↦ 0) (fun p ↦ H p.2) v).ker ↦
      (ω.floerConformalSobolevOperator univ cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
          (preglueEnd x u v R)).projKerOfRightInverse Q hQ
        (ConformalBandChart.endPreglue (S₁ := Unit) (S₂ := Unit) farEndTransfer R
          (((k.1 : _), ()), ((k.2 : _), ()))).1)
    (a : Fin (Module.finrank ℝ (ω.floerConformalSobolevOperator univ
      cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).ker) →
        (ω.floerConformalSobolevOperator univ cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).ker)
    (b : Fin (Module.finrank ℝ (ω.floerSobolevOperator 2
      (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun p ↦ H p.2) v).ker) →
        (ω.floerSobolevOperator 2 (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
          (fun _ _ ↦ 0) (fun p ↦ H p.2) v).ker)
    (c : Fin (Module.finrank ℝ (ω.floerConformalSobolevOperator univ
      cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).ker +
        Module.finrank ℝ (ω.floerSobolevOperator 2
          (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
            (fun p ↦ H p.2) v).ker) →
        (ω.floerConformalSobolevOperator univ cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
            (preglueEnd x u v R)).ker)
    (hc : ∀ i, c i = (ω.floerConformalSobolevOperator univ cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
          (preglueEnd x u v R)).projKerOfRightInverse Q hQ
        (ConformalBandChart.endPreglue (S₁ := Unit) (S₂ := Unit) farEndTransfer R
          ((((Fin.append (fun k ↦ (a k, 0)) (fun k ↦ (0, b k)) i).1 : _), ()),
            (((Fin.append (fun k ↦ (a k, 0)) (fun k ↦ (0, b k)) i).2 : _), ()))).1) :
    (LinearMap.detLineEquivOfSurjective hQ.surjective
        (preglueEndDetLineEquiv ω hHs hJe x hv hvB hDu hDv R hQ h
          ((LinearMap.detLineEquivOfSurjective hDu).symm (exteriorPower.ιMulti ℝ _ a) ⊗ₜ
            (LinearMap.detLineEquivOfSurjective hDv).symm (exteriorPower.ιMulti ℝ _ b))) :
        ExteriorAlgebra ℝ (ω.floerConformalSobolevOperator univ
          cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
            (preglueEnd x u v R)).ker) =
      ExteriorAlgebra.ιMulti ℝ _ c := by
  have hker := ker_jetOperator_endRotation_comp_floerJetCoeff ω hHs hJe hv hvB
  have := finiteDimensional_ker_jetOperator_endRotation_comp_floerJetCoeff ω hHs hJe hv hvB
  have := finiteDimensional_ker_jetOperator_floerConformalJetCoeff ω J Ks Kt u
  have hA₁ := surjective_jetOperator_floerConformalJetCoeff_coprod_zero ω hDu
  have hA₂ :=
    surjective_jetOperator_endRotation_comp_floerJetCoeff_coprod_zero ω hHs hJe hv hvB hDv
  have hU : Module.finrank ℝ Unit = 0 := Module.finrank_zero_of_subsingleton
  have hDv' := surjective_jetOperator_floerJetCoeff ω hDv
  -- Read each determinant line on the kernel of the operator of its coefficient field.
  rw [preglueEndDetLineEquiv_apply ω hHs hJe x hv hvB hDu hDv R hQ h
      (rightInverse_prod_zero_coprod_endGluedStabilizer_zero ω R hQ) hA₁ hA₂
      (bijective_endGluingKerMap_preglueEnd ω hHs hJe x hv hvB R hQ h),
    TensorProduct.congr_tmul, floerCylinderEndGluingDetLineEquiv_apply, TensorProduct.congr_tmul,
    LinearEquiv.refl_apply, LinearEquiv.refl_apply, LinearEquiv.trans_apply,
    detLineJetOperatorCompEquiv_def]
  simp only [LinearMap.detLineCongrOfEq_eq_detLineCongr]
  rw [LinearMap.detLineCongr_detLineEquivOfSurjective_symm hDu
      (surjective_of_surjective_coprod_of_finrank_eq_zero hA₁ hU),
    LinearMap.detLineCongr_detLineEquivOfSurjective_symm hDv hDv',
    LinearMap.detLineCongr_detLineEquivOfSurjective_symm hDv'
      (surjective_of_surjective_coprod_of_finrank_eq_zero hA₂ hU),
    ConformalBandChart.endGluingDetLineEquiv_def,
    LinearMap.detLineEquivOfSurjective_detLineCongr
      (surjective_of_surjective_coprod_of_finrank_eq_zero
        (rightInverse_prod_zero_coprod_endGluedStabilizer_zero ω R hQ).surjective
        Module.finrank_zero_of_subsingleton) hQ.surjective,
    LinearEquiv.coe_detLineCongr,
    -- The gluing isomorphism of the operators of the coefficient fields sends the transported
    -- kernel bases to the glued basis.
    coe_detLineEquivOfSurjective_detLineGluingEquiv_detLineEquivOfSurjective_symm_tmul hA₁ hA₂
      (rightInverse_prod_zero_coprod_endGluedStabilizer_zero ω R hQ).surjective _ hU hU
      (by rw [floerConformalSobolevOperator_def]) (by rw [hker])
      (fun k ↦ ⟨(a k : _), by simpa [floerConformalSobolevOperator_def] using (a k).property⟩)
      (fun k ↦ ⟨(b k : _), by rw [hker]; exact (b k).property⟩) ?hx₁ ?hx₂
      (fun i ↦ ⟨(c i : _), by simpa [floerConformalSobolevOperator_def] using (c i).property⟩) ?hu,
    ExteriorAlgebra.map_apply_ιMulti]
  -- The glued family, read in the stabilized kernel: on the first component it is the projected
  -- pregluing of the statement, and the stabilizer component lies in `Unit × Unit`. After the
  -- cases, the two sides differ only by `(0, ()) = 0` in `H¹ × Unit`, the zero of a product.
  case hu =>
    intro i
    refine Subtype.ext (Prod.ext ?_ (Subsingleton.elim _ _))
    rw [LinearEquiv.ofBijective_apply, ContinuousLinearMap.coe_coe,
      coe_endGluingKerMap_fst_eq_projKerOfRightInverse, ContinuousLinearMap.kerCoprodHom_apply,
      hc i]
    induction i using Fin.addCases <;>
      simp only [Fin.append_left, Fin.append_right, Function.comp_apply, LinearMap.inl_apply,
        LinearMap.inr_apply, ContinuousLinearMap.kerCoprodHom_apply] <;> rfl
  -- The transports between kernels are the identity on the underlying vectors.
  all_goals
    try simp only [LinearEquiv.coe_detLineCongr, exteriorPower.ιMulti_apply_coe,
      ExteriorAlgebra.map_apply_ιMulti]
    exact congrArg _ (funext fun _ ↦ Subtype.ext (by
      simp only [LinearEquiv.coe_toLinearMap, Function.comp_apply, LinearEquiv.ofSubmodules_apply,
        LinearEquiv.refl_apply]))

/-- **The gluing isomorphism along a rigid PSS plane and a cylinder with a line of kernel.**
Let `u` be a PSS plane with `D_u` bijective and `v` a cylinder at its end with `D_v` onto
and `ker D_v` one-dimensional, and let `ξ ∈ ker D_v` be arbitrary. Then the gluing isomorphism sends
the canonical orientation of `det D_u` (`LinearMap.detLineEquivOfBijective`) tensored with `ξ`, read
in `det D_v` through `LinearMap.detLineEquivOfSurjective`, to the glued vector
`p - Q (D_{w_R} p)` in the line `ker D_{w_R}`, where `p` is the pregluing of `(0, ξ)`. When
`ξ ≠ 0` both sides are orientations. This is
`coe_detLineEquivOfSurjective_preglueEndDetLineEquiv_detLineEquivOfSurjective_symm_tmul`
for the empty family in `ker D_u` and the family `ξ` in `ker D_v`.

The intended application, not proved here, is the boundary of a one-dimensional moduli space of
PSS planes: for `u` rigid, `v` of index one and `ξ` the translation vector `∂s v`, it compares
the glued orientation with the glued infinitesimal translation. -/
theorem coe_detLineEquivOfSurjective_preglueEndDetLineEquiv_eq_ι
    (ω : SymplecticForm V) {H : ℝ → V → ℝ}
    (hHs : ContDiff ℝ 2 (uncurry H)) {Je : ℝ → V → AlmostComplexStructure V}
    (hJe : ContDiff ℝ 1 fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap)
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt : ℝ × ℝ → V → ℝ} (x : ℝ → V)
    {u v : ℝ × ℝ → V} (hv : ContDiff ℝ 1 v)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H p.2) v ζ‖ ≤ Bv)
    [FiniteDimensional ℝ (ω.floerConformalSobolevOperator univ
      cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).ker]
    [FiniteDimensional ℝ (ω.floerSobolevOperator 2
      (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun p ↦ H p.2) v).ker]
    (hDu : Function.Bijective (ω.floerConformalSobolevOperator univ
      cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u))
    (hDv : Function.Surjective (ω.floerSobolevOperator 2
      (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun p ↦ H p.2) v))
    (R : ℝ) {Q : Lp V 2 (volume.restrict (univ : Set (ℝ × ℝ))) →L[ℝ]
      ConformalSobolev.H1 V univ cylindricalWeight}
    (hQ : Function.RightInverse Q (ω.floerConformalSobolevOperator univ
      cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
        (preglueEnd x u v R)))
    (h : Function.Bijective fun k : (ω.floerConformalSobolevOperator univ
        cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).ker ×
        (ω.floerSobolevOperator 2 (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
          (fun _ _ ↦ 0) (fun p ↦ H p.2) v).ker ↦
      (ω.floerConformalSobolevOperator univ cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
          (preglueEnd x u v R)).projKerOfRightInverse Q hQ
        (ConformalBandChart.endPreglue (S₁ := Unit) (S₂ := Unit) farEndTransfer R
          (((k.1 : _), ()), ((k.2 : _), ()))).1)
    (hv₁ : Module.finrank ℝ (ω.floerSobolevOperator 2
      (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun p ↦ H p.2) v).ker = 1)
    (ξ : (ω.floerSobolevOperator 2 (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H p.2) v).ker) :
    (LinearMap.detLineEquivOfSurjective hQ.surjective
        (preglueEndDetLineEquiv ω hHs hJe x hv hvB hDu.2 hDv R hQ h
          ((LinearMap.detLineEquivOfBijective hDu).symm 1 ⊗ₜ
            (LinearMap.detLineEquivOfSurjective hDv).symm (exteriorPower.ιMulti ℝ _ fun _ ↦ ξ))) :
        ExteriorAlgebra ℝ (ω.floerConformalSobolevOperator univ
          cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
            (preglueEnd x u v R)).ker) =
      ExteriorAlgebra.ι ℝ ((ω.floerConformalSobolevOperator univ
        cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
          (preglueEnd x u v R)).projKerOfRightInverse Q hQ
        (ConformalBandChart.endPreglue (S₁ := Unit) (S₂ := Unit) farEndTransfer R
          ((0, ()), ((ξ : _), ()))).1) := by
  have h₀ := LinearMap.finrank_ker_eq_zero_of_injective hDu.1
  -- The canonical orientation of `det D_u` is the empty exterior product of `ker D_u = 0`.
  have hu₀ : (LinearMap.detLineEquivOfBijective hDu).symm 1 =
      (LinearMap.detLineEquivOfSurjective hDu.2).symm (exteriorPower.ιMulti ℝ _ 0) := by
    exact (LinearMap.detLineEquivOfBijective_symm_one_eq_ιMulti_tmul hDu).trans
      (LinearMap.detLineEquivOfSurjective_symm_apply hDu.2 _ _ 0
        (TauCeti.detLineEquivOfFinrankEqZero_ιMulti _ 0)).symm
  rw [hu₀,
    coe_detLineEquivOfSurjective_preglueEndDetLineEquiv_detLineEquivOfSurjective_symm_tmul ω hHs
      hJe x hv hvB hDu.2 hDv R hQ h _ _
      (fun _ ↦ (ω.floerConformalSobolevOperator univ
        cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
          (preglueEnd x u v R)).projKerOfRightInverse Q hQ
        (ConformalBandChart.endPreglue (S₁ := Unit) (S₂ := Unit) farEndTransfer R
          ((0, ()), ((ξ : _), ()))).1) ?_]
  · -- The glued family is one vector, indexed by `Fin (0 + 1)`.
    have hι : ∀ {n : ℕ} (_ : n = 1) (η : (ω.floerConformalSobolevOperator
        univ cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt (preglueEnd x u v R)).ker),
        ExteriorAlgebra.ιMulti ℝ n (fun _ ↦ η) = ExteriorAlgebra.ι ℝ η := by
      rintro n rfl η
      simp
    exact hι ((congrArg₂ (· + ·) h₀ hv₁).trans (zero_add 1)) _
  · intro i
    induction i using Fin.addCases with
    | left k => exact (Fin.cast h₀ k).elim0
    | right k => simp

end TauCeti.Floer.PSSPlane
