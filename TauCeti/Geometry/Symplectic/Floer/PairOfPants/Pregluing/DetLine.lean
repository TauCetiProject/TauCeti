/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.Linearization
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Gluing.DetLine
import TauCeti.Analysis.Normed.Operator.Prod
import TauCeti.Analysis.Sobolev.Conformal.BandChart.Gluing
import TauCeti.Analysis.Sobolev.Strip.Glued.Basic
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Coprod

/-!
# The determinant line along the pre-glued pair of pants

Let `u` be a Floer pair of pants on `S = ℂ ∖ {0, 1}` whose end `q` converges exponentially to a
one-periodic orbit `x`, and let `v` be a Floer cylinder breaking off that end at `x`. At the
boundary of a one-dimensional moduli space of pairs of pants, the orientation of the glued
solutions near the broken configuration `(u, v)` must be the product of the orientations of the
pieces. Orientations of moduli spaces are orientations of the determinant lines of their linearized
operators, so the product is an isomorphism

`det D_u ⊗ det D_v ≃ det D_{w_R}`

for the realizations `D_u : W^{1,2}_0(S, V) → L²(S, V)` (for the cylindrical weight),
`D_v : W^{1,2}(ℝ × S¹, V) → L²` and `D_{w_R}` along the pre-glued pair of pants
`w_R = preglueEnd q x u v R` (`TauCeti.Floer.preglueEnd`). This file constructs it for regular
pieces, `D_u` and `D_v` onto, and proves that for long necks the orientation it transports does not
depend on the right inverse of `D_{w_R}` used to build it, in the namespace
`TauCeti.SymplecticForm`.

* **The isomorphism** (`TauCeti.SymplecticForm.preglueEndDetLineEquiv`). Stabilize `D_u`, `D_v` and
  `D_{w_R}` by the zero maps on `Unit`. For a right inverse `Q` of `D_{w_R}`, the map `Q × 0` is a
  right inverse of the stabilized `D_{w_R}`. If the pregluing of the kernels followed by the
  projection `p ↦ p - Q (D_{w_R} p)` is a bijection `ker D_u × ker D_v ≃ ker D_{w_R}`, as it is for
  long necks (`eventually_forall_projKerOfRightInverse_endPreglue_bijective_preglueEnd`), then the
  stabilized gluing map is a bijection too, and the gluing isomorphism of determinant lines at the
  end `q` (`TauCeti.Floer.endGluingDetLineEquiv`) applies. Read in the end chart, the operator of
  the cylinder piece is `D_v` followed by multiplication by the rotation `a' + b' J_t(v)` of the
  end chart, an invertible field of maps; its determinant line is identified with that of `D_v` by
  `TauCeti.detLineJetOperatorCompEquiv`, the transport of determinant lines along the commuting
  square of the identity and this multiplication.
* **Independence of the right inverse**
  (`TauCeti.SymplecticForm.eventually_forall_exists_pos_preglueEndDetLineEquiv_apply_eq_smul`). If
  `D_u` and `D_v` have bounded right inverses, then for every bound `C₁` and every large `R`, the
  isomorphisms built from any two right inverses of `D_{w_R}` of norm at most `C₁` differ by a
  positive factor, so they carry an orientation of `det D_u ⊗ det D_v` to the same orientation of
  `det D_{w_R}`. Right inverses of norm bounded independently of `R` exist
  (`exists_eventually_exists_rightInverse_floerConformalSobolevOperator_preglueEnd`), so the glued
  orientation is well defined for long necks. This is the linear gluing statement
  `TauCeti.Floer.exists_forall_ge_exists_pos_endGluingDetLineEquiv_apply_eq_smul` applied to the
  coefficient fields of `D_u`, of the rotated `D_v` and of `D_{w_R}`, which satisfy its hypotheses
  by `exists_forall_pos_eventually_floerConformalJetCoeff_preglueEnd_glued`.

The identification of the glued orientation with the boundary orientation of the one-dimensional
moduli space, and orientations of pieces that are not regular, are not treated here.

## Main definitions

* `TauCeti.detLineJetOperatorCompEquiv`: the determinant line of the operator of a coefficient
  field `N` is that of the operator of `G ∘ N`, for an invertible field `G` of maps.
* `TauCeti.SymplecticForm.preglueEndDetLineEquiv`: the gluing isomorphism
  `det D_u ⊗ det D_v ≃ det D_{w_R}` along the pre-glued pair of pants.

## Main results

* `TauCeti.SymplecticForm.eventually_forall_exists_pos_preglueEndDetLineEquiv_apply_eq_smul`: for
  long necks the gluing isomorphisms of any two right inverses of bounded norm differ by a positive
  factor.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Sections 3.3
  and A.2 (linear gluing and determinant line bundles).
* A. Floer and H. Hofer, *Coherent orientations for periodic orbit problems in symplectic
  geometry*, Math. Z. 212 (1993), 13–38 (gluing of determinant lines along necks).
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on gluing Floer cylinders to the ends of a pair of pants.
-/

public section

open Set Function Filter Topology MeasureTheory TauCeti.ThricePuncturedSphere
open scoped ENNReal NNReal TensorProduct

namespace TauCeti

section JetOperator

variable {V W U X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup X] [NormedSpace ℝ X] {p : ℝ≥0∞} [Fact (1 ≤ p)] {μ : Measure (ℝ × ℝ)}
  {G : ℝ × ℝ → W →L[ℝ] U} {G' : ℝ × ℝ → U →L[ℝ] W} {N : ℝ × ℝ → V × V × V →L[ℝ] W}

/-- **The determinant line after an invertible field of maps.** If the essentially bounded field
`G` of maps has essentially bounded pointwise two-sided inverses `G'`, then on a space of jets
mapped in by `ι` the operator of the composite field `G ∘ N` is the operator of `N` followed by the
invertible multiplication by `G`. This is the transport of determinant lines
(`LinearMap.detLineCongr`) along that commuting square: it is the identity on the common kernel and
the map induced by the multiplication on cokernels. -/
noncomputable def detLineJetOperatorCompEquiv (hG : MemLp G ∞ μ) (hG' : MemLp G' ∞ μ)
    (hN : MemLp N ∞ μ) (hGG' : ∀ᵐ z ∂μ, (G z).comp (G' z) = ContinuousLinearMap.id ℝ U)
    (hG'G : ∀ᵐ z ∂μ, (G' z).comp (G z) = ContinuousLinearMap.id ℝ W)
    (ι : X →L[ℝ] Lp (V × V × V) p μ) :
    (((jetOperator p μ N).comp ι : X →L[ℝ] Lp W p μ) : X →ₗ[ℝ] Lp W p μ).detLine ≃ₗ[ℝ]
      (((jetOperator p μ fun z ↦ (G z).comp (N z)).comp ι : X →L[ℝ] Lp U p μ) :
        X →ₗ[ℝ] Lp U p μ).detLine :=
  LinearMap.detLineCongr _ (LinearEquiv.refl ℝ X)
    (LinearEquiv.ofLinearMap
      (Lp.operatorMultiplication p (hG.toLp G) : Lp W p μ →ₗ[ℝ] Lp U p μ)
      (Lp.operatorMultiplication p (hG'.toLp G'))
      (congrArg ContinuousLinearMap.toLinearMap
        (Lp.operatorMultiplication_comp_operatorMultiplication_eq_id_of_comp_eq_id hG' hG hGG'))
      (congrArg ContinuousLinearMap.toLinearMap
        (Lp.operatorMultiplication_comp_operatorMultiplication_eq_id_of_comp_eq_id hG hG' hG'G)))
    (LinearMap.ext fun ξ ↦
      congrArg (fun T ↦ T (ι ξ)) (jetOperator_comp_eq_operatorMultiplication_comp hG hN))

end JetOperator

namespace Floer

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- With the zero stabilizers on `Unit`, if the pregluing followed by the projection
`p ↦ p - Q (D' p)` is a bijection from `ker D × ker D_N` onto `ker D'`, then so is the gluing map
of the stabilized kernels at an end: an element `(ξ, ())` lies in a stabilized kernel exactly when
`ξ` lies in the kernel, and the gluing map reads the projection on the first component. -/
private theorem bijective_endGluingKerMap_of_bijective_projKerOfRightInverse_endPreglue
    (q : Puncture) (R : ℝ) {M N M' : ℝ × ℝ → V × V × V →L[ℝ] W}
    {D D' : ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight →L[ℝ]
      Lp W 2 (volume.restrict thricePuncturedSphereReal)}
    {DN : CylinderSobolev.H1 V →L[ℝ] Lp W 2 StripSobolev.stripMeasure}
    (hD : D = (jetOperator 2 (volume.restrict thricePuncturedSphereReal) M).comp
      (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL)
    (hD' : D' = (jetOperator 2 (volume.restrict thricePuncturedSphereReal) M').comp
      (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL)
    (hDN : ((jetOperator 2 StripSobolev.stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).ker =
      DN.ker)
    {Q : Lp W 2 (volume.restrict thricePuncturedSphereReal) →L[ℝ]
      ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight}
    (hQ : Function.RightInverse Q D')
    (hQ' : Function.RightInverse (Q.prod (0 : _ →L[ℝ] Unit × Unit))
      (((jetOperator 2 (volume.restrict thricePuncturedSphereReal) M').comp
        (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).coprod
          ((positiveEndBandChart q).endGluedStabilizer
            (0 : Unit →L[ℝ] Lp W 2 (volume.restrict thricePuncturedSphereReal))
            (0 : Unit →L[ℝ] Lp W 2 StripSobolev.stripMeasure) R)))
    (h : Function.Bijective fun k : D.ker × DN.ker ↦
      D'.projKerOfRightInverse Q hQ
          (ConformalBandChart.endPreglue (S₁ := Unit) (S₂ := Unit) (farEndTransfer q) R
            (((k.1 : _), ()), ((k.2 : _), ()))).1) :
    Function.Bijective
      ((positiveEndBandChart q).endGluingKerMap (farEndTransfer q) M N hQ') := by
  subst hD hD'
  rw [← hDN] at h
  -- On the first component, the stabilized gluing map is the map of the statement.
  have hcoe : ∀ (k₁ : ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight)
      (k₂ : CylinderSobolev.H1 V) h₁ h₂,
      ((positiveEndBandChart q).endGluingKerMap (farEndTransfer q) M N hQ'
        (⟨(k₁, ()), h₁⟩, ⟨(k₂, ()), h₂⟩) :
        ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight × (Unit × Unit)).1 =
      ((jetOperator 2 (volume.restrict thricePuncturedSphereReal) M').comp
        (ConformalSobolev.H1 V thricePuncturedSphereReal
          cylindricalWeight).subtypeL).projKerOfRightInverse Q hQ
          (ConformalBandChart.endPreglue (S₁ := Unit) (S₂ := Unit) (farEndTransfer q) R
            ((k₁, ()), (k₂, ()))).1 := by
    intro k₁ k₂ h₁ h₂
    rw [ConformalBandChart.coe_endGluingKerMap_apply,
      ContinuousLinearMap.coe_projKerOfRightInverse_apply]
    simp
  refine ⟨fun a b hab ↦ ?_, fun ⟨⟨η, σ⟩, hη⟩ ↦ ?_⟩
  · obtain ⟨⟨⟨a₁, ⟨⟩⟩, ha₁⟩, ⟨⟨a₂, ⟨⟩⟩, ha₂⟩⟩ := a
    obtain ⟨⟨⟨b₁, ⟨⟩⟩, hb₁⟩, ⟨⟨b₂, ⟨⟩⟩, hb₂⟩⟩ := b
    have hk := @h.1 (⟨a₁, ContinuousLinearMap.mem_ker_coprod_zero_iff.1 ha₁⟩,
        ⟨a₂, ContinuousLinearMap.mem_ker_coprod_zero_iff.1 ha₂⟩)
      (⟨b₁, ContinuousLinearMap.mem_ker_coprod_zero_iff.1 hb₁⟩,
        ⟨b₂, ContinuousLinearMap.mem_ker_coprod_zero_iff.1 hb₂⟩)
      (Subtype.ext ((hcoe _ _ ha₁ ha₂).symm.trans ((congrArg (Prod.fst ∘ Subtype.val)
          hab).trans (hcoe _ _ hb₁ hb₂))))
    simp only [Prod.mk.injEq, Subtype.mk.injEq] at hk
    obtain ⟨rfl, rfl⟩ := hk
    rfl
  · -- An element `(η, σ)` of the stabilized kernel of `D'` has `η ∈ ker D'`.
    rw [ConformalBandChart.endGluedStabilizer_zero] at hη
    obtain ⟨k, hk⟩ := h.2 ⟨η, ContinuousLinearMap.mem_ker_coprod_zero_iff.1 hη⟩
    refine ⟨(⟨((k.1 : _), ()), ContinuousLinearMap.mem_ker_coprod_zero_iff.2 k.1.property⟩,
      ⟨((k.2 : _), ()), ContinuousLinearMap.mem_ker_coprod_zero_iff.2 k.2.property⟩),
        Subtype.ext (Prod.ext ((hcoe _ _ _ _).trans (congrArg Subtype.val hk))
          (Subsingleton.elim _ _))⟩

end Floer

namespace SymplecticForm

open Floer ContinuousLinearMap

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- Read in the end chart, the operator of the cylinder piece is `D_v` followed by the invertible
multiplication by the rotation `a' + b' J_t(v)` of the end chart, so it has the kernel of `D_v`. -/
private theorem ker_jetOperator_endModelRotation_comp_floerJetCoeff (ω : SymplecticForm V)
    {H : Puncture → ℝ → V → ℝ} (q : Puncture) (hHs : ContDiff ℝ 2 (uncurry (H q)))
    {Jq : ℝ → V → AlmostComplexStructure V}
    (hJq : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jq p.1 p.2).toLinearMap.toContinuousLinearMap)
    {v : ℝ × ℝ → V} (hv : ContDiff ℝ 1 v)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v ζ‖ ≤ Bv) :
    ((jetOperator 2 StripSobolev.stripMeasure fun ζ ↦
      (endModelRotation q (fun t ↦ Jq t (v (ζ.1, t))) ζ).comp
        (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          (fun p ↦ positiveEndHamiltonian H q p.2) v ζ)).comp
            (CylinderSobolev.H1 V).subtypeL).ker =
      (ω.floerSobolevOperator 2 (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
        (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v).ker := by
  obtain ⟨hRot, -, hFv⟩ := memLp_endModelRotation_and_floerJetCoeff ω hHs hJq hv hvB
  rw [floerSobolevOperator_def]
  exact ker_jetOperator_comp_comp hRot hFv
    (.of_forall fun ζ ↦ Function.LeftInverse.injective
      (DFunLike.congr_fun (endModelRotation_neg_comp_endModelRotation q _ ζ))) _

/-- The kernel of the linearized operator of a map of the pair of pants is finite-dimensional when
it is as a kernel of the first-order operator of its coefficient field. -/
private theorem finiteDimensional_ker_jetOperator_floerConformalJetCoeff (ω : SymplecticForm V)
    (J : ℝ × ℝ → V → AlmostComplexStructure V) (Ks Kt : ℝ × ℝ → V → ℝ) (u : ℝ × ℝ → V)
    [FiniteDimensional ℝ (ω.floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).ker] :
    FiniteDimensional ℝ ((jetOperator 2 (volume.restrict thricePuncturedSphereReal)
      (ω.floerConformalJetCoeff cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u)).comp
          (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).ker := by
  rw [← floerConformalSobolevOperator_def]
  infer_instance

/-- If `D_v` has a finite-dimensional kernel, so has the operator of the cylinder piece read in the
end chart. -/
private theorem finiteDimensional_ker_jetOperator_endModelRotation_comp_floerJetCoeff
    (ω : SymplecticForm V) {H : Puncture → ℝ → V → ℝ} (q : Puncture)
    (hHs : ContDiff ℝ 2 (uncurry (H q))) {Jq : ℝ → V → AlmostComplexStructure V}
    (hJq : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jq p.1 p.2).toLinearMap.toContinuousLinearMap)
    {v : ℝ × ℝ → V} (hv : ContDiff ℝ 1 v)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v ζ‖ ≤ Bv)
    [FiniteDimensional ℝ (ω.floerSobolevOperator 2
      (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun p ↦ positiveEndHamiltonian H q p.2) v).ker] :
    FiniteDimensional ℝ ((jetOperator 2 StripSobolev.stripMeasure fun ζ ↦
      (endModelRotation q (fun t ↦ Jq t (v (ζ.1, t))) ζ).comp
        (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          (fun p ↦ positiveEndHamiltonian H q p.2) v ζ)).comp
            (CylinderSobolev.H1 V).subtypeL).ker := by
  rw [ker_jetOperator_endModelRotation_comp_floerJetCoeff ω q hHs hJq hv hvB]
  infer_instance

/-- If `D_v` is onto, so is the operator of the cylinder piece read in the end chart, stabilized by
the zero map on `Unit`: it is `D_v` followed by an invertible multiplication. -/
private theorem surjective_jetOperator_endModelRotation_comp_floerJetCoeff_coprod_zero
    (ω : SymplecticForm V) {H : Puncture → ℝ → V → ℝ} (q : Puncture)
    (hHs : ContDiff ℝ 2 (uncurry (H q))) {Jq : ℝ → V → AlmostComplexStructure V}
    (hJq : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jq p.1 p.2).toLinearMap.toContinuousLinearMap)
    {v : ℝ × ℝ → V} (hv : ContDiff ℝ 1 v)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v ζ‖ ≤ Bv)
    (hDv : Function.Surjective (ω.floerSobolevOperator 2
      (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun p ↦ positiveEndHamiltonian H q p.2) v)) :
    Function.Surjective (((jetOperator 2 StripSobolev.stripMeasure fun ζ ↦
      (endModelRotation q (fun t ↦ Jq t (v (ζ.1, t))) ζ).comp
        (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          (fun p ↦ positiveEndHamiltonian H q p.2) v ζ)).comp
            (CylinderSobolev.H1 V).subtypeL).coprod
        (0 : Unit →L[ℝ] Lp V 2 StripSobolev.stripMeasure)) := fun y ↦ by
  obtain ⟨hRot, hRot', hFv⟩ := memLp_endModelRotation_and_floerJetCoeff ω hHs hJq hv hvB
  obtain ⟨ξ, hξ⟩ := hDv (Lp.operatorMultiplication 2 (hRot'.toLp _) y)
  refine ⟨(ξ, ()), ?_⟩
  rw [coprod_apply, zero_apply, add_zero, ContinuousLinearMap.comp_apply,
    jetOperator_comp_eq_operatorMultiplication_comp hRot hFv,
    ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply (jetOperator 2 _ _),
    ← floerSobolevOperator_def, hξ, ← ContinuousLinearMap.comp_apply,
    Lp.operatorMultiplication_comp_operatorMultiplication_eq_id_of_comp_eq_id hRot' hRot
      (.of_forall fun ζ ↦ endModelRotation_comp_endModelRotation_neg q _ ζ), id_apply]

/-- A right inverse `P` of the linearized operator `D_w` of a map `w` of the pair of pants gives the
right inverse `P × 0` of `D_w` stabilized by the glued stabilizer of the zero maps on `Unit`. -/
private theorem rightInverse_prod_zero_coprod_endGluedStabilizer_zero (ω : SymplecticForm V)
    (q : Puncture) (R : ℝ) {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt : ℝ × ℝ → V → ℝ}
    {w : ℝ × ℝ → V} {P : Lp V 2 (volume.restrict thricePuncturedSphereReal) →L[ℝ]
      ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight}
    (hP : Function.RightInverse P (ω.floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt w)) :
    Function.RightInverse (P.prod (0 : _ →L[ℝ] Unit × Unit))
      (((jetOperator 2 (volume.restrict thricePuncturedSphereReal)
        (ω.floerConformalJetCoeff cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt w)).comp
        (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).coprod
          ((positiveEndBandChart q).endGluedStabilizer
            (0 : Unit →L[ℝ] Lp V 2 (volume.restrict thricePuncturedSphereReal))
            (0 : Unit →L[ℝ] Lp V 2 StripSobolev.stripMeasure) R)) := fun y ↦ by
  have hy := hP y
  rw [floerConformalSobolevOperator_def] at hy
  simpa using hy

/-- **The determinant-line isomorphism along the pre-glued pair of pants.** Let `D_u` be the
linearized operator of a pair of pants `u` for the cylindrical weight, and `D_v` that of a Floer
cylinder `v` of the end datum of the end `q`, both onto with finite-dimensional kernels, as for
regular pieces. Let `Q` be a right inverse of the linearized operator `D_{w_R}` along the pre-glued
pair of pants `w_R = preglueEnd q x u v R`, such that the pregluing of the kernels followed by the
projection `p ↦ p - Q (D_{w_R} p)` is a bijection `ker D_u × ker D_v → ker D_{w_R}`, as it is for
long necks and right inverses of bounded norm
(`eventually_forall_projKerOfRightInverse_endPreglue_bijective_preglueEnd`). This is the ordered
isomorphism

`det D_u ⊗ det D_v ≃ det D_{w_R}`

of the gluing of determinant lines at the end `q` (`TauCeti.Floer.endGluingDetLineEquiv`), for the
stabilizations by the zero maps on `Unit` and the right inverse `Q × 0`, after identifying the
determinant line of `D_v` with that of its rotation in the end chart
(`TauCeti.detLineJetOperatorCompEquiv`). -/
noncomputable def preglueEndDetLineEquiv (ω : SymplecticForm V) {H : Puncture → ℝ → V → ℝ}
    (q : Puncture) (hHs : ContDiff ℝ 2 (uncurry (H q))) {Jq : ℝ → V → AlmostComplexStructure V}
    (hJq : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jq p.1 p.2).toLinearMap.toContinuousLinearMap)
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt : ℝ × ℝ → V → ℝ} (x : ℝ → V)
    {u v : ℝ × ℝ → V} (hv : ContDiff ℝ 1 v)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v ζ‖ ≤ Bv)
    [FiniteDimensional ℝ (ω.floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).ker]
    [FiniteDimensional ℝ (ω.floerSobolevOperator 2
      (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun p ↦ positiveEndHamiltonian H q p.2) v).ker]
    (hDu : Function.Surjective (ω.floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u))
    (hDv : Function.Surjective (ω.floerSobolevOperator 2
      (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun p ↦ positiveEndHamiltonian H q p.2) v))
    (R : ℝ) {Q : Lp V 2 (volume.restrict thricePuncturedSphereReal) →L[ℝ]
      ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight}
    (hQ : Function.RightInverse Q (ω.floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
        (preglueEnd q x u v R)))
    (h : Function.Bijective fun k : (ω.floerConformalSobolevOperator thricePuncturedSphereReal
        cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).ker ×
        (ω.floerSobolevOperator 2 (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
          (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v).ker ↦
      (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
          (preglueEnd q x u v R)).projKerOfRightInverse Q hQ
        (ConformalBandChart.endPreglue (S₁ := Unit) (S₂ := Unit) (farEndTransfer q) R
          (((k.1 : _), ()), ((k.2 : _), ()))).1) :
    ((ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u :
          ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight →L[ℝ]
            Lp V 2 (volume.restrict thricePuncturedSphereReal)) :
          ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight →ₗ[ℝ]
            Lp V 2 (volume.restrict thricePuncturedSphereReal)).detLine ⊗[ℝ]
      ((ω.floerSobolevOperator 2 (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
        (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v :
          CylinderSobolev.W1p V 2 →L[ℝ] Lp V 2 StripSobolev.stripMeasure) :
          CylinderSobolev.W1p V 2 →ₗ[ℝ] Lp V 2 StripSobolev.stripMeasure).detLine ≃ₗ[ℝ]
      ((ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt (preglueEnd q x u v R) :
          ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight →L[ℝ]
            Lp V 2 (volume.restrict thricePuncturedSphereReal)) :
          ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight →ₗ[ℝ]
            Lp V 2 (volume.restrict thricePuncturedSphereReal)).detLine :=
  have hRot := memLp_endModelRotation_and_floerJetCoeff ω hHs hJq hv hvB
  have hker := ker_jetOperator_endModelRotation_comp_floerJetCoeff ω q hHs hJq hv hvB
  haveI :=
    finiteDimensional_ker_jetOperator_endModelRotation_comp_floerJetCoeff ω q hHs hJq hv hvB
  haveI := finiteDimensional_ker_jetOperator_floerConformalJetCoeff ω J Ks Kt u
  have hQ' := rightInverse_prod_zero_coprod_endGluedStabilizer_zero ω q R hQ
  -- The stabilized gluing map is a bijection, since the gluing map of the kernels is.
  have hb : Function.Bijective ((positiveEndBandChart q).endGluingKerMap (farEndTransfer q)
      (ω.floerConformalJetCoeff cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u)
      (fun ζ ↦ (endModelRotation q (fun t ↦ Jq t (v (ζ.1, t))) ζ).comp
        (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          (fun p ↦ positiveEndHamiltonian H q p.2) v ζ)) hQ') :=
    bijective_endGluingKerMap_of_bijective_projKerOfRightInverse_endPreglue q R
      (floerConformalSobolevOperator_def ..) (floerConformalSobolevOperator_def ..) hker hQ hQ' h
  (TensorProduct.congr
      (LinearMap.detLineCongrOfEq (congrArg ContinuousLinearMap.toLinearMap
        (floerConformalSobolevOperator_def (U := thricePuncturedSphereReal)
          (ρ := cylindricalWeight) ω _ Ks Kt u)))
      ((LinearMap.detLineCongrOfEq (congrArg ContinuousLinearMap.toLinearMap
        (floerSobolevOperator_def ω 2 _ _ _ v))).trans
        (detLineJetOperatorCompEquiv hRot.1 hRot.2.1 hRot.2.2
          (.of_forall fun ζ ↦ endModelRotation_comp_endModelRotation_neg q _ ζ)
          (.of_forall fun ζ ↦ endModelRotation_neg_comp_endModelRotation q _ ζ)
          (CylinderSobolev.H1 V).subtypeL))).trans
    ((endGluingDetLineEquiv hQ' (fun y ↦ by
        obtain ⟨ξ, hξ⟩ := hDu y
        rw [floerConformalSobolevOperator_def] at hξ
        exact ⟨(ξ, ()), by simpa using hξ⟩)
      (surjective_jetOperator_endModelRotation_comp_floerJetCoeff_coprod_zero ω q hHs hJq hv hvB
        hDv) hb).trans
      (LinearMap.detLineCongrOfEq (congrArg ContinuousLinearMap.toLinearMap
        (floerConformalSobolevOperator_def (U := thricePuncturedSphereReal)
          (ρ := cylindricalWeight) ω _ Ks Kt (preglueEnd q x u v R))).symm))

/-- **For long necks the glued orientation along the pre-glued pair of pants does not depend on the
right inverse.** Under the hypotheses of
`eventually_forall_projKerOfRightInverse_endPreglue_bijective_preglueEnd`, where `D_u` and `D_v`
have bounded right inverses `Q_u` and `Q_v`, fix a bound `C₁`. For every large gluing parameter `R`
and any two right inverses `Q` and `Q'` of the linearized operator `D_{w_R}` along the pre-glued
pair of pants `w_R = preglueEnd q x u v R` with `‖Q‖ ≤ C₁` and `‖Q'‖ ≤ C₁`, the gluing isomorphisms
`det D_u ⊗ det D_v ≃ det D_{w_R}` built from `Q` and from `Q'`
(`TauCeti.SymplecticForm.preglueEndDetLineEquiv`) differ by a positive factor, so they carry an
orientation of `det D_u ⊗ det D_v` to the same orientation of `det D_{w_R}`. Here `h` and `h'` are
the bijectivity of the kernel gluing maps along `Q` and `Q'`, which the isomorphisms take as
hypotheses; it holds for every large `R` and every such right inverse
(`eventually_forall_projKerOfRightInverse_endPreglue_bijective_preglueEnd`), and such right
inverses exist for a suitable `C₁` and every large `R`
(`exists_eventually_exists_rightInverse_floerConformalSobolevOperator_preglueEnd`). -/
theorem eventually_forall_exists_pos_preglueEndDetLineEquiv_apply_eq_smul
    (ω : SymplecticForm V) {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (q : Puncture) (hHs : ContDiff ℝ 2 (uncurry (H q))) {Jq : ℝ → V → AlmostComplexStructure V}
    (hJq : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jq p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJqp : Periodic Jq 1) {J : ℝ × ℝ → V → AlmostComplexStructure V}
    (hJ : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, y))
    {T₀ : ℝ} (hT₀ : 2 ≤ T₀)
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart q ζ) = Jq ζ.2)
    {Ks Kt : ℝ × ℝ → V → ℝ}
    (hKs : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ContDiffAt ℝ 2 (uncurry Ks) (z, y))
    (hKt : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ContDiffAt ℝ 2 (uncurry Kt) (z, y))
    (hK : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 →
      Ks (positiveEndChart q ζ) = (fun y ↦ pairOfPantsPerturbation H
        (Complex.equivRealProdCLM.symm (positiveEndChart q ζ)) y 1) ∧
      Kt (positiveEndChart q ζ) = fun y ↦ pairOfPantsPerturbation H
        (Complex.equivRealProdCLM.symm (positiveEndChart q ζ)) y Complex.I)
    {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
    (hF : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (positiveEndChart q ζ) (u (positiveEndChart q ζ)))
      (ω.perturbedFDeriv Ks Kt u (positiveEndChart q ζ) : ℝ × ℝ →ₗ[ℝ] V))
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v z = 0)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v ζ‖ ≤ Bv)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ positiveEndChart q) (s, t) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ positiveEndChart q) (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t))‖ ≤
          C * Real.exp (-(κ * s)))
    (hvx' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t))‖ ≤ C * Real.exp (κ * s))
    (hM : MemLp (ω.floerConformalJetCoeff cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u) ∞
        (volume.restrict thricePuncturedSphereReal))
    {Qu : Lp V 2 (volume.restrict thricePuncturedSphereReal) →L[ℝ]
      ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight}
    (hQu : (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).comp Qu =
        ContinuousLinearMap.id ℝ _)
    {Qv : Lp V 2 StripSobolev.stripMeasure →L[ℝ] CylinderSobolev.W1p V 2}
    (hQv : (ω.floerSobolevOperator 2 (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v).comp Qv =
        ContinuousLinearMap.id ℝ _)
    [FiniteDimensional ℝ (ω.floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).ker]
    [FiniteDimensional ℝ (ω.floerSobolevOperator 2
      (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun p ↦ positiveEndHamiltonian H q p.2) v).ker]
    (C₁ : ℝ) :
    ∀ᶠ R in atTop,
      ∀ (Q Q' : Lp V 2 (volume.restrict thricePuncturedSphereReal) →L[ℝ]
          ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight)
        (hQ : Function.RightInverse Q (ω.floerConformalSobolevOperator thricePuncturedSphereReal
          cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
            (preglueEnd q x u v R)))
        (hQ' : Function.RightInverse Q' (ω.floerConformalSobolevOperator
          thricePuncturedSphereReal cylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt (preglueEnd q x u v R))),
        ‖Q‖ ≤ C₁ → ‖Q'‖ ≤ C₁ →
        ∀ h h',
          ∃ c : ℝ, 0 < c ∧ ∀ t,
            preglueEndDetLineEquiv ω q hHs hJq (J := J) (Ks := Ks) (Kt := Kt) x (u := u) hv hvB
                (rightInverse_of_comp hQu).surjective (rightInverse_of_comp hQv).surjective R hQ' h'
                t =
              c • preglueEndDetLineEquiv ω q hHs hJq (J := J) (Ks := Ks) (Kt := Kt) x (u := u) hv
                hvB (rightInverse_of_comp hQu).surjective (rightInverse_of_comp hQv).surjective R
                hQ h t := by
  obtain ⟨hN, hMG, hNG, B, hglued⟩ :=
    exists_forall_pos_eventually_floerConformalJetCoeff_preglueEnd_glued ω hH q hHs hJq hJqp hJ
      hT₀ hJeq hKs hKt hK hx hxp hu hF hv hvp hvF hvB hκ hux' hdux' hvx' hdvx' hM
  obtain ⟨hRot, hRot', hFv⟩ := memLp_endModelRotation_and_floerJetCoeff ω hHs hJq hv hvB
  have := finiteDimensional_ker_jetOperator_floerConformalJetCoeff ω J Ks Kt u
  have :=
    finiteDimensional_ker_jetOperator_endModelRotation_comp_floerJetCoeff ω q hHs hJq hv hvB
  have hQu' := hQu
  have hQv' := hQv
  rw [floerConformalSobolevOperator_def] at hQu'
  rw [floerSobolevOperator_def] at hQv'
  -- The orientation statement of linear gluing at the end `q`, for the stabilizations by the zero
  -- maps on `Unit` and the coefficient fields of `D_u`, of the rotated `D_v` and of `D_{w_R}`.
  obtain ⟨δ, hδ, R₀, hR₀⟩ := exists_forall_ge_exists_pos_endGluingDetLineEquiv_apply_eq_smul q hM hN
    hMG hNG (T := 0) (ι₁ := (0 : Unit →L[ℝ] Lp V 2 (volume.restrict thricePuncturedSphereReal)))
    (ι₂ := (0 : Unit →L[ℝ] Lp V 2 StripSobolev.stripMeasure))
    (fun _ ↦ (Lp.coeFn_zero V 2 _).mono fun z hz _ ↦ by rw [zero_apply]; exact hz)
    (fun σ ↦ StripSobolev.ae_zero_apply_eq_zero σ)
    ((coprod_zero_comp_prod_zero (M₂ := Unit) _ Qu).trans hQu')
    ((coprod_zero_comp_prod_zero (M₂ := Unit) _ _).trans
      (jetOperator_comp_comp_operatorMultiplication_eq_id hRot hRot' hFv
        (.of_forall fun ζ ↦ endModelRotation_comp_endModelRotation_neg q _ ζ) hQv')) B C₁
  filter_upwards [hglued δ hδ, eventually_ge_atTop R₀] with R ⟨hM', hM'B, hcore, hend⟩ hR
  intro Q Q' hQ hQ' hQn hQ'n h h'
  obtain ⟨hb, hb', c, hc, hct⟩ := hR₀ R hR _ hM' hM'B hcore hend _ _
    (rightInverse_prod_zero_coprod_endGluedStabilizer_zero ω q R hQ)
    (rightInverse_prod_zero_coprod_endGluedStabilizer_zero ω q R hQ')
    (by rwa [opNorm_prod_zero]) (by rwa [opNorm_prod_zero])
  refine ⟨c, hc, fun t ↦ ?_⟩
  unfold preglueEndDetLineEquiv
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    LinearEquiv.trans_apply]
  exact (congrArg _ (hct _ _ _)).trans (LinearEquiv.map_smul _ _ _)

end SymplecticForm

end TauCeti
