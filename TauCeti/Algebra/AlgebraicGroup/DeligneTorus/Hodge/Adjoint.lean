/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.InnerConjugation
public import TauCeti.Algebra.AlgebraicGroup.DeligneTorus.Hodge
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Representation

/-!
# The adjoint Hodge condition for the Deligne torus

A homomorphism from the Deligne torus to a real affine algebraic group acts on the group's
Lie algebra through the adjoint representation. We form the Hodge components of this action
and express the Shimura axiom SV1 as the vanishing of the components outside
`{(-1, 1), (0, 0), (1, -1)}`. Conjugating the homomorphism transports each component by
the adjoint action of the conjugating point.

See J. S. Milne, *Introduction to Shimura varieties*, Definition 5.5.
-/

public section

open CategoryTheory WithConv
open scoped TensorProduct

namespace TauCeti.DeligneTorus

variable {H : CommHopfAlgCat ℝ} [Module.Finite ℝ (Bialgebra.CotangentSpace ℝ H)]

local notation "𝔤" => Module.Dual ℝ (Bialgebra.CotangentSpace ℝ H)

/-- The `(p,q)` component of the complexified Lie algebra of the group with coordinate algebra
`H`, for the adjoint representation restricted along the Deligne torus homomorphism
represented by `h`. -/
noncomputable def adjointHodgeComponent (h : H ⟶ CommHopfAlgCat.of ℝ S) (p q : ℤ) :
    Submodule ℂ (ℂ ⊗[ℝ] 𝔤) :=
  letI := Derivation.adjointComodule (R := ℝ) (H := H)
  letI := Comodule.Corestrict (M := 𝔤) h.hom.toCoalgHom
  hodgeComponent 𝔤 p q

/-- The adjoint Hodge component is the Hodge component for the restricted adjoint comodule. -/
theorem adjointHodgeComponent_def (h : H ⟶ CommHopfAlgCat.of ℝ S) (p q : ℤ) :
    adjointHodgeComponent h p q =
      (letI := Derivation.adjointComodule (R := ℝ) (H := H)
       letI := Comodule.Corestrict (M := 𝔤) h.hom.toCoalgHom
       hodgeComponent 𝔤 p q) :=
  (rfl)

/-- Complex conjugation exchanges the two indices of an adjoint Hodge component. -/
@[simp]
theorem map_conj_adjointHodgeComponent (h : H ⟶ CommHopfAlgCat.of ℝ S) (p q : ℤ) :
    (adjointHodgeComponent h p q).map (Hodge.complexificationConjugation 𝔤).toEquiv.toLinearMap =
      adjointHodgeComponent h q p := by
  let := Derivation.adjointComodule (R := ℝ) (H := H)
  let := Comodule.Corestrict (M := 𝔤) h.hom.toCoalgHom
  rw [adjointHodgeComponent_def, adjointHodgeComponent_def]
  exact map_conj_hodgeComponent p q

private theorem adjoint_endOfPoint_eq (h : H ⟶ CommHopfAlgCat.of ℝ S)
    (A : CommAlgCat ℝ) (s : HopfAlgebra.points (H := S) A) (v : A ⊗[ℝ] 𝔤) :
    (letI := Derivation.adjointComodule (R := ℝ) (H := H)
     letI := Comodule.Corestrict (M := 𝔤) h.hom.toCoalgHom
     Comodule.endOfPoint 𝔤 s.ofConv v) =
      (Derivation.adjointActionHom A (h.mapPointsFunctor.app A s)).val v := by
  let := Derivation.adjointComodule (R := ℝ) (H := H)
  rw [Comodule.endOfPoint_corestrict h.hom, CommHopfAlgCat.Hom.mapPointsFunctor_app_apply]
  exact Derivation.adjointComodule_endOfPoint_eq_adjointActionHom A _ v

/-- Membership in an adjoint Hodge component is the eigenvector equation at the universal
point of the complex split torus. -/
theorem mem_adjointHodgeComponent_iff (h : H ⟶ CommHopfAlgCat.of ℝ S)
    {p q : ℤ} {v : ℂ ⊗[ℝ] 𝔤} :
    v ∈ adjointHodgeComponent h p q ↔
      (Derivation.adjointActionHom _ (h.mapPointsFunctor.app
          (CommAlgCat.of ℝ (MonoidAlgebra ℂ (Multiplicative (ℤ × ℤ)))) splittingPoint)).val
          (LinearMap.rTensor 𝔤
            (IsScalarTower.toAlgHom ℝ ℂ (MonoidAlgebra ℂ (Multiplicative (ℤ × ℤ)))).toLinearMap v) =
        MonoidAlgebra.single (Multiplicative.ofAdd (-p, -q)) (1 : ℂ) •
          LinearMap.rTensor 𝔤
            (IsScalarTower.toAlgHom ℝ ℂ (MonoidAlgebra ℂ (Multiplicative (ℤ × ℤ)))).toLinearMap
            v := by
  let := Derivation.adjointComodule (R := ℝ) (H := H)
  let := Comodule.Corestrict (M := 𝔤) h.hom.toCoalgHom
  unfold adjointHodgeComponent
  rw [mem_hodgeComponent_iff]
  let A := CommAlgCat.of ℝ (MonoidAlgebra ℂ (Multiplicative (ℤ × ℤ)))
  have he := adjoint_endOfPoint_eq h A splittingPoint
    (LinearMap.rTensor 𝔤 (IsScalarTower.toAlgHom ℝ ℂ A).toLinearMap v)
  exact ⟨fun hv ↦ he.symm.trans hv, fun hv ↦ he.trans hv⟩

/-- A Deligne torus point acts on an adjoint Hodge vector by the split character
`(-p,-q)`, after extending scalars to the point's value algebra. -/
theorem adjointActionHom_of_mem_adjointHodgeComponent
    (h : H ⟶ CommHopfAlgCat.of ℝ S) {R : Type*} [CommRing R] [Algebra ℂ R]
    (s : WithConv (S →ₐ[ℝ] R)) {p q : ℤ} {v : ℂ ⊗[ℝ] 𝔤}
    (hv : v ∈ adjointHodgeComponent h p q) :
    (Derivation.adjointActionHom (CommAlgCat.of ℝ R)
        (h.mapPointsFunctor.app (CommAlgCat.of ℝ R) s)).val
        (LinearMap.rTensor 𝔤 (IsScalarTower.toAlgHom ℝ ℂ R).toLinearMap v) =
      (characterGroup R (.ofAdd (-p, -q)) s : R) •
        LinearMap.rTensor 𝔤 (IsScalarTower.toAlgHom ℝ ℂ R).toLinearMap v := by
  let := Derivation.adjointComodule (R := ℝ) (H := H)
  let := Comodule.Corestrict (M := 𝔤) h.hom.toCoalgHom
  unfold adjointHodgeComponent at hv
  exact (adjoint_endOfPoint_eq h (CommAlgCat.of ℝ R) s _).symm.trans
    (endOfPoint_rTensor_of_mem_hodgeComponent s hv)

/-- The adjoint Hodge components for a conjugated Deligne torus homomorphism are the images
of the original components under the adjoint action of the conjugating point. -/
theorem map_adjointHodgeComponent_innerConjugationIso (h : H ⟶ CommHopfAlgCat.of ℝ S)
    (g : HopfAlgebra.points (H := H) (CommAlgCat.of ℝ ℝ)) (p q : ℤ) :
    (adjointHodgeComponent h p q).map
        (Derivation.adjointActionHom (CommAlgCat.of ℝ ℂ)
          (HopfAlgebra.extendPoint H (CommAlgCat.of ℝ ℂ) g)).toLinearEquiv.toLinearMap =
      adjointHodgeComponent ((H.innerConjugationIso g).hom ≫ h) p q := by
  let A := CommAlgCat.of ℝ (MonoidAlgebra ℂ (Multiplicative (ℤ × ℤ)))
  let C := CommAlgCat.of ℝ ℂ
  let φ := IsScalarTower.toAlgHom ℝ ℂ A
  let e := (Derivation.adjointActionHom C (HopfAlgebra.extendPoint H C g)).toLinearEquiv
  let t := HopfAlgebra.extendPoint H A g
  let x : HopfAlgebra.points (H := H) A := h.mapPointsFunctor.app A splittingPoint
  have hcomp :
      ((H.innerConjugationIso g).hom ≫ h).mapPointsFunctor.app A splittingPoint =
        t * x * t⁻¹ := by
    rw [CommHopfAlgCat.Hom.mapPointsFunctor_comp_app_apply,
      CommHopfAlgCat.mapPointsFunctor_innerConjugationIso_hom]
    exact HopfAlgebra.innerConjugationPointNatIso_hom_app_apply H g A x
  -- The conjugated point acts after transporting a vector by the extended conjugating point.
  have hcomm (w : A ⊗[ℝ] 𝔤) :
      (Derivation.adjointActionHom A (t * x * t⁻¹)).val
          ((Derivation.adjointActionHom A t).val w) =
        (Derivation.adjointActionHom A t).val ((Derivation.adjointActionHom A x).val w) := by
    have hmul : (t * x * t⁻¹) * t = t * x := by simp [mul_assoc]
    simpa only [map_mul, Units.val_mul, mul_apply_eq_comp] using
      DFunLike.congr_fun (congrArg Units.val (congrArg (Derivation.adjointActionHom A) hmul)) w
  have hnat (v : ℂ ⊗[ℝ] 𝔤) :
      φ.toLinearMap.rTensor 𝔤 (e v) =
        (Derivation.adjointActionHom A t).val (φ.toLinearMap.rTensor 𝔤 v) := by
    have hn := Derivation.rTensor_adjointActionHom φ (HopfAlgebra.extendPoint H C g) v
    rw [HopfAlgebra.mapValue_extendPoint H (A := C) (B := A) φ g] at hn
    simpa only [e, LinearMap.GeneralLinearGroup.coe_toLinearEquiv] using hn
  ext w
  obtain ⟨v, rfl⟩ := e.surjective w
  rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply, mem_adjointHodgeComponent_iff,
    mem_adjointHodgeComponent_iff]
  rw [hcomp, hnat, hcomm]
  rw [← (Derivation.adjointActionHom A t).val.map_smul]
  exact (Derivation.adjointActionHom A t).toLinearEquiv.injective.eq_iff.symm

/-- Shimura axiom SV1 for a homomorphism from the Deligne torus. The only permitted adjoint
Hodge types are `(-1,1)`, `(0,0)` and `(1,-1)`. -/
def HasShimuraAdjointHodgeTypes (h : H ⟶ CommHopfAlgCat.of ℝ S) : Prop :=
  ∀ p q, p + q ≠ 0 ∨ p < -1 ∨ 1 < p → adjointHodgeComponent h p q = ⊥

/-- The adjoint Hodge condition is the vanishing of the components outside weight zero and
first index between `-1` and `1`. -/
theorem hasShimuraAdjointHodgeTypes_iff (h : H ⟶ CommHopfAlgCat.of ℝ S) :
    HasShimuraAdjointHodgeTypes h ↔
      ∀ p q, p + q ≠ 0 ∨ p < -1 ∨ 1 < p → adjointHodgeComponent h p q = ⊥ :=
  (Iff.rfl)

/-- Shimura axiom SV1 is invariant under real conjugation of the Deligne torus homomorphism. -/
@[simp]
theorem HasShimuraAdjointHodgeTypes.innerConjugationIso_iff
    {h : H ⟶ CommHopfAlgCat.of ℝ S} (g : HopfAlgebra.points (H := H) (CommAlgCat.of ℝ ℝ)) :
    HasShimuraAdjointHodgeTypes ((H.innerConjugationIso g).hom ≫ h) ↔
      HasShimuraAdjointHodgeTypes h := by
  simp only [hasShimuraAdjointHodgeTypes_iff, ← map_adjointHodgeComponent_innerConjugationIso,
    Submodule.map_eq_bot_iff]

/-- The complexified Lie algebra is the internal direct sum of its adjoint Hodge components. -/
theorem isInternal_adjointHodgeComponent (h : H ⟶ CommHopfAlgCat.of ℝ S) :
    DirectSum.IsInternal (fun pq : ℤ × ℤ ↦ adjointHodgeComponent h pq.1 pq.2) := by
  let := Derivation.adjointComodule (R := ℝ) (H := H)
  let := Comodule.Corestrict (M := 𝔤) h.hom.toCoalgHom
  unfold adjointHodgeComponent
  exact isInternal_hodgeComponent 𝔤

/-- Under SV1 the adjoint Hodge components give a real Hodge decomposition of weight zero. -/
theorem HasShimuraAdjointHodgeTypes.isHodgeDecomposition
    {h : H ⟶ CommHopfAlgCat.of ℝ S} (hh : HasShimuraAdjointHodgeTypes h) :
    Hodge.IsHodgeDecomposition (Hodge.complexificationConjugation 𝔤) 0
      (fun p ↦ adjointHodgeComponent h p (-p)) := by
  let := Derivation.adjointComodule (R := ℝ) (H := H)
  let := Comodule.Corestrict (M := 𝔤) h.hom.toCoalgHom
  rw [hasShimuraAdjointHodgeTypes_iff] at hh
  unfold adjointHodgeComponent
  simpa only [zero_sub] using
    isHodgeDecomposition_hodgeComponent (V := 𝔤) (n := 0) (fun p q hpq ↦ hh p q (Or.inl hpq))

/-- For a commutative target group, the entire complexified Lie algebra has type `(0,0)`. -/
@[simp]
theorem adjointHodgeComponent_zero_zero_eq_top_of_isCocomm
    [_root_.Coalgebra.IsCocomm ℝ H] (h : H ⟶ CommHopfAlgCat.of ℝ S) :
    adjointHodgeComponent h 0 0 = ⊤ := by
  rw [eq_top_iff]
  intro v _
  rw [mem_adjointHodgeComponent_iff]
  let A := CommAlgCat.of ℝ (MonoidAlgebra ℂ (Multiplicative (ℤ × ℤ)))
  let w := LinearMap.rTensor 𝔤 (IsScalarTower.toAlgHom ℝ ℂ A).toLinearMap v
  have ha := Derivation.tangentScalarExtensionEquiv_adjointActionHom A
    (h.mapPointsFunctor.app A splittingPoint) w
  rw [Derivation.adDerivation_eq_self_of_isCocomm] at ha
  have hχ : MonoidAlgebra.single (Multiplicative.ofAdd (-(0 : ℤ), -(0 : ℤ))) (1 : ℂ) = 1 := by
    rw [neg_zero]
    exact MonoidAlgebra.one_def.symm
  simpa only [hχ, one_smul] using
    (Derivation.tangentScalarExtensionEquiv (R := ℝ) (A := H)).injective ha

/-- Every Deligne torus homomorphism into a commutative group satisfies SV1. -/
theorem hasShimuraAdjointHodgeTypes_of_isCocomm [_root_.Coalgebra.IsCocomm ℝ H]
    (h : H ⟶ CommHopfAlgCat.of ℝ S) : HasShimuraAdjointHodgeTypes h := by
  rw [hasShimuraAdjointHodgeTypes_iff]
  intro p q hpq
  have hne : (p, q) ≠ (0, 0) := by
    rintro he
    have hp : p = 0 := congrArg Prod.fst he
    have hq : q = 0 := congrArg Prod.snd he
    omega
  have hi := (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mp
    (isInternal_adjointHodgeComponent h)
  have hd := hi.1.pairwiseDisjoint hne
  simpa only [Function.onFun, adjointHodgeComponent_zero_zero_eq_top_of_isCocomm,
    disjoint_top] using hd

end TauCeti.DeligneTorus
