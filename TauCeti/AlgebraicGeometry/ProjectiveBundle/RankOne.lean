/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveBundle.TwistingSheaf
public import TauCeti.AlgebraicGeometry.RelativeProj.TwistingSheaf.NonvanishingLocus
import TauCeti.AlgebraicGeometry.LineBundle.Epimorphism
import TauCeti.AlgebraicGeometry.LineBundle.Power.Sections
import TauCeti.AlgebraicGeometry.Modules.Tensor.HomExt
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.Basic
import TauCeti.LinearAlgebra.SymmetricAlgebra.BasisComparison
import TauCeti.RingTheory.TensorProduct.IsBaseChange

/-!
# The projective bundle of a line bundle

The projection from the projective bundle of an invertible sheaf to its base is an isomorphism.
Over a trivializing affine open the graded algebra of sections is a polynomial algebra with one
degree-one variable. The coefficient projection is an isomorphism by
`AlgebraicGeometry.Proj.isIso_toSpecCoeff_unique`, since the single standard affine chart covers
the projective spectrum.
The inverse of the projection gives a canonical section without choosing a trivialization.
The tautological quotient identifies the pullback of the original line bundle with the twist
`𝒪(1)` on its projective bundle. Hence `𝒪(n)` is the pullback of `L^{⊗ n}` for every integer `n`.

The convention is that of quotients: `P(L) = Proj_S (Sym L)` parametrizes invertible quotients of
`L`, and `𝒪(1)` is the pullback of `L` itself, not of its dual. So `𝒪(-n)` is the pullback of the
`n`-th tensor power of the dual of `L`, for `n ≥ 0`.

## Main declarations

* `isIso_projection_of_isInvertible` and `rankOne`: the projection `P(L) ⟶ S` is an isomorphism.
* `rankOne_inv_comp_relativeProjMap` and `rankOne_inv_comp_relativeProjMap_assoc`: its inverse is
  natural in `L` along isomorphisms.
* `universalQuotientIso`: the tautological quotient as an isomorphism `π^* L ≅ 𝒪(1)`.
* `tensorZPowPullbackIsoTwistingSheaf`: `(π^* L)^{⊗ n} ≅ 𝒪(n)` for every `n ∈ ℤ`, compatible with
  multiplication by `π^* L ≅ 𝒪(1)`.
* `pullbackTensorZPowIsoTwistingSheaf`: `π^* (L^{⊗ n}) ≅ 𝒪(n)` for every `n ∈ ℤ`; in degree one
  its inverse sends the section `e / 1` of `𝒪(1)` to the pullback of `e`
  (`pullbackTensorZPowIsoTwistingSheaf_one_inv_app_relativeProjToTwistingSheaf`).
* `pullbackTensorZPowIsoTwistingSheaf_natCast_hom_hom_app_pullbackSections`: for every `n ∈ ℕ`,
  `π^* (L^{⊗ n}) ≅ 𝒪(n)` sends the pullback of a section `t` of `L^{⊗ n}` to the section `s / 1`
  of `𝒪(n)`, where `s` is the image of `t` under the multiplication `L^{⊗ n} ⟶ Symⁿ L`; as
  morphisms of sheaves this is `tensorPowToGradedSymmetricAlgebra_comp_relativeProjToTwistingSheaf`,
  and for the inverse it is
  `pullbackTensorZPowIsoTwistingSheaf_natCast_inv_app_relativeProjToTwistingSheaf`.
* `relativeProjBasicOpen_tensorPowToGradedSymmetricAlgebra_app`: the standard open of `P(L)`
  attached to the image `s` in `Symⁿ L` of a section `t` of `L^{⊗ n}` is the preimage of the
  nonvanishing locus of `t`.

## References

* [The Stacks Project, Section 27.21, Projective bundles](https://stacks.math.columbia.edu/tag/01OA)
-/

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle

attribute [local instance] MvPolynomial.gradedAlgebra

variable {S : Scheme.{u}} {E : S.Modules}

/-- If the sections of a quasi-coherent module `E` on an affine open `U` are free of rank one,
the projection of its projective bundle restricted over `U` is an isomorphism. -/
theorem isIso_projection_morphismRestrict_of_linearEquiv [E.IsQuasicoherent] {U : S.Opens}
    (hU : IsAffineOpen U) (e : Γ(E, U) ≃ₗ[Γ(S, U)] Γ(S, U)) : IsIso (projection S E ∣_ U) := by
  let F : QuasicoherentSheaf S := ⟨E, inferInstance⟩
  let A := ((gradedSymmetricAlgebra S).obj F).obj
  let b : Module.Basis PUnit.{u + 1} Γ(S, U) ((Scheme.Modules.sectionsFunctor U).obj F.obj) :=
    (Module.Basis.singleton PUnit.{u + 1} Γ(S, U)).map e.symm
  let p := _root_.SymmetricAlgebra.equivMvPolynomial b
  let a := gradedSymmetricAlgebraSectionsEquiv F hU
  have hgrade (n : ℕ) (x : MvPolynomial PUnit.{u + 1} Γ(S, U))
      (hx : x ∈ MvPolynomial.homogeneousSubmodule PUnit.{u + 1} Γ(S, U) n) :
      (p.symm.trans a) x ∈ A.gradedSectionsGrading U n := by
    rw [AlgEquiv.trans_apply]
    apply (gradedSymmetricAlgebraSectionsEquiv_mem_grade_iff F hU n _).2
    apply (_root_.SymmetricAlgebra.equivMvPolynomial_isHomogeneous_iff _ _ b n _).1
    simpa [p] using (MvPolynomial.mem_homogeneousSubmodule _ _).1 hx
  let c := p.symm.trans a
  let f : MvPolynomial.homogeneousSubmodule PUnit.{u + 1} Γ(S, U) →+*ᵍ A.gradedSectionsGrading U :=
    ⟨c.toRingHom, hgrade _ _⟩
  -- The coordinate isomorphism presents the affine chart as projective space over the same ring.
  have hf : f.toRingHom = c.toRingHom := rfl
  have hfR : ∀ r : Γ(S, U), f (algebraMap Γ(S, U) _ r) = algebraMap Γ(S, U) _ r := by
    rw [← GradedRingHom.coe_toRingHom, hf]
    exact c.commutes
  have hc : IsBaseChange Γ(S, U) (AlgHom.mk f.toRingHom hfR
      (map_smul_of_commutes _ (map_mul f.toRingHom) hfR)).toLinearMap := by
    apply IsBaseChange.of_surjective_algebraMap Function.surjective_id
    rw [AlgHom.coe_toLinearMap, AlgHom.coe_mk, hf]
    exact c.bijective
  have hchart := (Proj.isPullback_map_of_isBaseChange _ f hfR hc).isIso_snd_of_isIso
  rw [projection_def]
  exact (A.relativeProjToBase_morphismRestrict_iff (.isomorphisms _) hU).mpr hchart

/-- The projection `P(L) ⟶ S` of the projective bundle of an invertible module is an isomorphism. -/
instance isIso_projection_of_isInvertible [SheafOfModules.isInvertible S E] :
    IsIso (projection S E) := by
  apply IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict (P := .isomorphisms _) fun x ↦ ?_
  obtain ⟨V, t, hx⟩ := Scheme.Modules.exists_mem_trivialization E x
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, hUV⟩ := S.isBasis_affineOpens.exists_subset_of_mem_open hx V.isOpen
  exact ⟨U, hxU, isIso_projection_morphismRestrict_of_linearEquiv hU
    (Scheme.Modules.trivializationCoordinate E t (homOfLE hUV))⟩

/-- The canonical isomorphism from the projective bundle of an invertible sheaf to its base. -/
noncomputable def rankOne (L : InvertibleSheaf S) : projectiveBundle S L.obj ≅ S :=
  asIso (projection S L.obj)

/-- The forward map of the rank-one comparison is the projective-bundle projection. -/
@[simp]
theorem rankOne_hom (L : InvertibleSheaf S) : (rankOne L).hom = projection S L.obj :=
  asIso_hom _

/-- The inverse of the rank-one comparison is a section of the projection. -/
@[reassoc (attr := simp)]
theorem rankOne_inv_projection (L : InvertibleSheaf S) :
    (rankOne L).inv ≫ projection S L.obj = 𝟙 S := by
  rw [← rankOne_hom, Iso.inv_hom_id]

/-- **The rank-one comparison is natural in the invertible sheaf.** An isomorphism `e : L ≅ M`
induces the isomorphism `P(M) ⟶ P(L)` of relative `Proj`s of graded symmetric algebras over `S`,
which carries the inverse of `P(M) ≅ S` to the inverse of `P(L) ≅ S`. -/
theorem rankOne_inv_comp_relativeProjMap {L M : InvertibleSheaf S} (e : L ≅ M) :
    (rankOne M).inv ≫
        CommMon.relativeProjMap
          ((gradedSymmetricAlgebra S).mapIso ((InvertibleSheaf.toQuasicoherent S).mapIso e)).hom.hom
          (fun U _ ↦ CommMon.irrelevant_le_map_of_isIso ((gradedSymmetricAlgebra S).mapIso
            ((InvertibleSheaf.toQuasicoherent S).mapIso e)).hom.hom U) =
      (rankOne L).inv := by
  refine (cancel_mono (rankOne L).hom).mp ?_
  rw [Iso.inv_hom_id, rankOne_hom]
  -- `projectiveBundle S L.obj` and its projection are the relative `Proj` of `Sym L` and its
  -- structure morphism only after unfolding `InvertibleSheaf.toQuasicoherent`, so the steps are
  -- terms.
  exact (Category.assoc _ _ _).trans ((congrArg ((rankOne M).inv ≫ ·)
    (CommMon.relativeProjMap_relativeProjToBase _ _)).trans (rankOne_inv_projection M))

/-- `rankOne_inv_comp_relativeProjMap`, followed by any morphism out of `P(L)`. It is stated by
hand: `P(L)` is the relative `Proj` of `Sym L` only after unfolding
`InvertibleSheaf.toQuasicoherent`, so `@[reassoc]` cannot reassociate the composite. -/
theorem rankOne_inv_comp_relativeProjMap_assoc {L M : InvertibleSheaf S} (e : L ≅ M) {Z : Scheme}
    (h : projectiveBundle S L.obj ⟶ Z) :
    (rankOne M).inv ≫
        CommMon.relativeProjMap
          ((gradedSymmetricAlgebra S).mapIso ((InvertibleSheaf.toQuasicoherent S).mapIso e)).hom.hom
          (fun U _ ↦ CommMon.irrelevant_le_map_of_isIso ((gradedSymmetricAlgebra S).mapIso
            ((InvertibleSheaf.toQuasicoherent S).mapIso e)).hom.hom U) ≫ h =
      (rankOne L).inv ≫ h :=
  (Category.assoc _ _ _).symm.trans (congrArg (· ≫ h) (rankOne_inv_comp_relativeProjMap e))

/-- On the projective bundle of a line bundle, the tautological quotient is the isomorphism
from its pullback to `𝒪(1)`. -/
instance isIso_universalQuotient_of_isInvertible [SheafOfModules.isInvertible S E] :
    IsIso (universalQuotient S E) :=
  Scheme.Modules.Hom.isIso_of_epi_of_isInvertible _

section TensorPower

open MonoidalCategory

variable (L : InvertibleSheaf S)

local notation "π" => projection S L.obj

/-- **The tautological quotient of the projective bundle of a line bundle**, as an isomorphism
`π^* L ≅ 𝒪(1)` of line bundles on `P(L)`. -/
noncomputable def universalQuotientIso :
    (InvertibleSheaf.pullback π).obj L ≅ twistingSheaf S L.obj 1 :=
  ObjectProperty.isoMk _
    (eqToIso (InvertibleSheaf.pullback_obj_obj π L) ≪≫ asIso (universalQuotient S L.obj))

/-- The morphism of sheaves underlying `universalQuotientIso L` is the tautological quotient. -/
@[simp]
theorem universalQuotientIso_hom_hom :
    (universalQuotientIso L).hom.hom =
      eqToHom (InvertibleSheaf.pullback_obj_obj π L) ≫ universalQuotient S L.obj :=
  (rfl)

/-- **`(π^* L)^{⊗ n} ≅ 𝒪(n)` on the projective bundle of a line bundle, for every `n ∈ ℤ`.** The
isomorphism at `n = 0` is `𝒪 ≅ 𝒪(0)`, and the tautological quotient `π^* L ≅ 𝒪(1)` followed by
multiplication `𝒪(1) ⊗ 𝒪(n) ≅ 𝒪(n + 1)` relates the isomorphisms at `n` and `n + 1`. -/
noncomputable def tensorZPowPullbackIsoTwistingSheaf (n : ℤ) :
    ((InvertibleSheaf.pullback π).obj L).tensorZPow n ≅ twistingSheaf S L.obj n :=
  InvertibleSheaf.tensorZPowIsoOfSucc (tensorUnitIsoTwistingSheafZero S L.obj) (fun n ↦
    whiskerRightIso (universalQuotientIso L) (twistingSheaf S L.obj n) ≪≫
      twistingSheafTensorObjIso S L.obj 1 n ≪≫
        eqToIso (congrArg (twistingSheaf S L.obj) (add_comm 1 n))) n

/-- `(π^* L)^{⊗ 0} ≅ 𝒪(0)` is the identification of the monoidal unit with `𝒪(0)`. -/
@[simp]
theorem tensorZPowPullbackIsoTwistingSheaf_zero :
    tensorZPowPullbackIsoTwistingSheaf L 0 = tensorUnitIsoTwistingSheafZero S L.obj :=
  InvertibleSheaf.tensorZPowIsoOfSucc_zero _ _

/-- The isomorphisms `(π^* L)^{⊗ n} ≅ 𝒪(n)` turn multiplication by `π^* L` into the tautological
quotient `π^* L ≅ 𝒪(1)` followed by `𝒪(1) ⊗ 𝒪(n) ≅ 𝒪(1 + n)`, for every `n ∈ ℤ`. -/
theorem tensorZPowSuccIso_trans_tensorZPowPullbackIsoTwistingSheaf (n : ℤ) :
    ((InvertibleSheaf.pullback π).obj L).tensorZPowSuccIso n ≪≫
        tensorZPowPullbackIsoTwistingSheaf L (n + 1) =
      whiskerLeftIso _ (tensorZPowPullbackIsoTwistingSheaf L n) ≪≫
        whiskerRightIso (universalQuotientIso L) (twistingSheaf S L.obj n) ≪≫
          twistingSheafTensorObjIso S L.obj 1 n ≪≫
            eqToIso (congrArg (twistingSheaf S L.obj) (add_comm 1 n)) :=
  InvertibleSheaf.tensorZPowSuccIso_trans_tensorZPowIsoOfSucc _ _ n

/-- `(π^* L)^{⊗ 1} ≅ 𝒪(1)` is the right unitor followed by the tautological quotient. -/
@[simp]
theorem tensorZPowPullbackIsoTwistingSheaf_one :
    tensorZPowPullbackIsoTwistingSheaf L 1 = ρ_ _ ≪≫ universalQuotientIso L := by
  refine (InvertibleSheaf.tensorZPowIsoOfSucc_one _ _).trans (Iso.ext ?_)
  have h := twistingSheafTensorObjIso_right_unitality S L.obj 1
  simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, eqToIso.hom]
  rw [← rightUnitor_naturality]
  refine (whisker_exchange_assoc _ _ _).trans ?_
  exact congrArg _ h

/-- **`π^* (L^{⊗ n}) ≅ 𝒪(n)` on the projective bundle of a line bundle, for every `n ∈ ℤ`.** -/
noncomputable def pullbackTensorZPowIsoTwistingSheaf (n : ℤ) :
    (InvertibleSheaf.pullback π).obj (L.tensorZPow n) ≅ twistingSheaf S L.obj n :=
  InvertibleSheaf.pullbackTensorZPowIso π L n ≪≫ tensorZPowPullbackIsoTwistingSheaf L n

/-- The isomorphism `π^* (L^{⊗ n}) ≅ 𝒪(n)` is `π^* (L^{⊗ n}) ≅ (π^* L)^{⊗ n}` followed by
`tensorZPowPullbackIsoTwistingSheaf L n`. -/
theorem pullbackTensorZPowIsoTwistingSheaf_def (n : ℤ) :
    pullbackTensorZPowIsoTwistingSheaf L n =
      InvertibleSheaf.pullbackTensorZPowIso π L n ≪≫ tensorZPowPullbackIsoTwistingSheaf L n :=
  (rfl)

/-- `π^* (L^{⊗ 0}) ≅ 𝒪(0)` is the comparison `π^* 𝒪 ≅ 𝒪` followed by the identification of the
monoidal unit with `𝒪(0)`. -/
@[simp]
theorem pullbackTensorZPowIsoTwistingSheaf_zero :
    pullbackTensorZPowIsoTwistingSheaf L 0 =
      (Functor.Monoidal.εIso (InvertibleSheaf.pullback π)).symm ≪≫
        tensorUnitIsoTwistingSheafZero S L.obj := by
  rw [pullbackTensorZPowIsoTwistingSheaf_def, tensorZPowPullbackIsoTwistingSheaf_zero,
    ← Functor.mapTensorPowIso_zero (InvertibleSheaf.pullback π) L]
  -- the exponent `0 : ℤ` is a cast from `ℕ`, where the comparison is `mapTensorPowIso`
  exact congrArg (· ≪≫ _) (InvertibleSheaf.pullbackTensorZPowIso_natCast π L 0)

/-- `π^* (L^{⊗ 1}) ≅ 𝒪(1)` is the pullback of the right unitor of `L` followed by the tautological
quotient `π^* L ≅ 𝒪(1)`. -/
@[simp]
theorem pullbackTensorZPowIsoTwistingSheaf_one :
    pullbackTensorZPowIsoTwistingSheaf L 1 =
      (InvertibleSheaf.pullback π).mapIso (ρ_ L) ≪≫ universalQuotientIso L := by
  rw [pullbackTensorZPowIsoTwistingSheaf_def, tensorZPowPullbackIsoTwistingSheaf_one,
    ← Functor.mapTensorPowIso_one_trans_rightUnitor, Iso.trans_assoc]
  -- the exponent `1 : ℤ` is a cast from `ℕ`, where the comparison is `mapTensorPowIso`
  exact congrArg (· ≪≫ _) (InvertibleSheaf.pullbackTensorZPowIso_natCast π L 1)

/-- The inverse of `π^* (L^{⊗ 1}) ≅ 𝒪(1)` sends the section `e / 1` of `𝒪(1)` attached to a
section `e` of `L` over `U` to the pullback of `e`, read in `L ⊗ 𝒪_S` through the right
unitor. -/
theorem pullbackTensorZPowIsoTwistingSheaf_one_inv_app_relativeProjToTwistingSheaf
    (U : S.Opens) (e : Γ(L.obj, U)) :
    ((ObjectProperty.ι _).mapIso (pullbackTensorZPowIsoTwistingSheaf L 1).symm ≪≫
        eqToIso (InvertibleSheaf.pullback_obj_obj π (L.tensorZPow 1))).hom.app (π ⁻¹ᵁ U)
      ((((gradedSymmetricAlgebra S).obj
        ((InvertibleSheaf.toQuasicoherent S).obj L)).obj.relativeProjToTwistingSheaf
          Nat.cast_one).app U
        ((gradedSymmetricAlgebraXOneIso ((InvertibleSheaf.toQuasicoherent S).obj L)).inv.app U e)) =
      Scheme.Hom.pullbackSections π _ U ((ρ_ L).inv.hom.app U e) := by
  -- `e / 1` is the tautological quotient of `π^* e`, and `π^* (L^{⊗ 1}) ≅ 𝒪(1)` is the pullback
  -- of the right unitor followed by that quotient
  refine (congrArg _ (universalQuotient_app_pullbackSections S L.obj U e).symm).trans ?_
  refine Eq.trans ?_ (Scheme.Hom.pullbackSections_naturality _ _ _ (ρ_ L).inv.hom _)
  rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app]
  refine congrArg (fun φ ↦ (Scheme.Modules.Hom.app φ _) _) ?_
  have hu : universalQuotient S L.obj ≫ (universalQuotientIso L).inv.hom =
      eqToHom (InvertibleSheaf.pullback_obj_obj π L).symm := by
    rw [← cancel_epi (eqToHom (InvertibleSheaf.pullback_obj_obj _ L)), ← Category.assoc,
      ← universalQuotientIso_hom_hom, ← ObjectProperty.FullSubcategory.comp_hom,
      Iso.hom_inv_id, eqToHom_trans, eqToHom_refl, ObjectProperty.FullSubcategory.id_hom]
  rw [pullbackTensorZPowIsoTwistingSheaf_one]
  simp only [Iso.trans_symm, Iso.trans_hom, Functor.mapIso_hom, Functor.mapIso_inv, Iso.symm_hom,
    ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.ι_map, reassoc_of% hu,
    InvertibleSheaf.pullback_map, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    Category.assoc, eqToIso.hom, eqToHom_trans]
  -- the remaining transport is between two presentations of the same module
  exact Category.comp_id _

/-! ### Pulled-back sections of `L^{⊗ n}` are the sections `s / 1`

On `P(L)`, the isomorphism `π^* (L^{⊗ n}) ≅ 𝒪(n)` sends the pullback of a section `t` of
`L^{⊗ n}` to the section `s / 1` of `𝒪(n)`, where `s` is the image of `t` under the multiplication
`L^{⊗ n} ⟶ Symⁿ L`. The proof is by induction on `n`: in degree zero both sides are `1`, and both
sides are multiplicative.
-/

/-- The isomorphism `(π^* L)^{⊗(n + 1)} ≅ 𝒪(n + 1)` sends the product `z ⊗ y` of sections of
`π^* L` and `(π^* L)^{⊗ n}`, a section of `π^* L ⊗ (π^* L)^{⊗ n}`, to the product of the
tautological quotient of `z` with the image of `y`. -/
private theorem tensorZPowPullbackIsoTwistingSheaf_succ_hom_hom_app_tmulRight (n : ℕ)
    (W : (projectiveBundle S L.obj).Opens)
    (y : Γ((TauCeti.tensorPow ((InvertibleSheaf.pullback π).obj L) n).obj, W))
    (z : Γ(((InvertibleSheaf.pullback π).obj L).obj, W)) :
    (tensorZPowPullbackIsoTwistingSheaf L ((n : ℤ) + 1)).hom.hom.app W
        (Scheme.Modules.tmulRight _ y z) =
      (eqToHom (congrArg (twistingSheaf S L.obj) (add_comm 1 (n : ℤ)))).hom.app W
        ((symAlg S L.obj).relativeProjTwistingSheafMul W 1 n
          ((universalQuotientIso L).hom.hom.app W z)
          ((tensorZPowPullbackIsoTwistingSheaf L n).hom.hom.app W y)) := by
  have h := congrArg Iso.hom (tensorZPowSuccIso_trans_tensorZPowPullbackIsoTwistingSheaf L n)
  rw [InvertibleSheaf.tensorZPowSuccIso_natCast, Iso.refl_trans] at h
  rw [h]
  -- the factors act one after the other on the product of sections
  refine Eq.trans (congrArg (fun v ↦ (eqToHom (congrArg (twistingSheaf S L.obj)
    (add_comm 1 (n : ℤ)))).hom.app W ((twistingSheafTensorObjIso S L.obj 1 n).hom.hom.app W v))
    ((congrArg (fun v ↦ ((universalQuotientIso L).hom.hom ▷ (twistingSheaf S L.obj n).obj).app W v)
      (Scheme.Modules.whiskerLeft_app_tmulRight _ _ _ _)).trans
        (Scheme.Modules.whiskerRight_app_tmulRight _ _ _ _))) ?_
  exact congrArg _ (twistingSheafTensorObjIso_hom_hom_app_tmulRight S L.obj 1 n W _ _)

/-- A change of degree of the twisting sheaves of `P(L)` acts on sections over the preimage of `U`
as the corresponding change of degree of their direct images to `S`. -/
private theorem eqToHom_app_pushforward_twistingSheaf {k k' : ℕ} (h : k = k') (U : S.Opens)
    (x : Γ((twistingSheaf S L.obj k).obj, π ⁻¹ᵁ U)) :
    (eqToHom (congrArg (fun k : ℕ ↦ (Scheme.Modules.pushforward
      (symAlg S L.obj).relativeProjToBase).obj
        ((symAlg S L.obj).relativeProjTwistingSheaf (k : ℤ))) h)).app U x =
      (eqToHom (congrArg (fun k : ℕ ↦ twistingSheaf S L.obj k) h)).hom.app (π ⁻¹ᵁ U) x := by
  subst h
  rfl

/-- `tensorPowToGradedSymmetricAlgebra_comp_relativeProjToTwistingSheaf` in degree zero: both
sides are the unit `𝒪_S ⟶ π_* π^* 𝒪_S` followed by `π^* 𝒪_S ≅ 𝒪(0)`. -/
private theorem tensorPowToGradedSymmetricAlgebra_zero_comp_relativeProjToTwistingSheaf :
    tensorPowToGradedSymmetricAlgebra ⟨L.obj, inferInstance⟩ 0 ≫
        (symAlg S L.obj).relativeProjToTwistingSheaf (j := 0) rfl =
      (L.objTensorPowIso 0).hom.hom ≫
        (Scheme.Modules.pullbackPushforwardAdjunction π).unit.app _ ≫
          (Scheme.Modules.pushforward π).map (pullbackTensorZPowIsoTwistingSheaf L 0).hom.hom := by
  rw [tensorPowToGradedSymmetricAlgebra_zero]
  -- `one_comp_relativeProjToTwistingSheaf` is stated for the twist `0`, which is the twist
  -- `((0 : ℕ) : ℤ)` of the goal by definition of the cast
  refine (CommMon.one_comp_relativeProjToTwistingSheaf (symAlg S L.obj)).trans ?_
  have h := congrArg (fun e ↦ e.hom.hom) (pullbackTensorZPowIsoTwistingSheaf_zero L)
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.Monoidal.εIso_inv,
    ObjectProperty.FullSubcategory.comp_hom, InvertibleSheaf.pullback_η_hom,
    tensorUnitIsoTwistingSheafZero_hom_hom, unitIsoTwistingSheafZero_def] at h
  refine Eq.trans ?_ (congrArg (· ≫ _) (InvertibleSheaf.objTensorPowIso_zero_hom_hom L).symm)
  exact ((congrArg (fun φ ↦ (Scheme.Modules.pullbackPushforwardAdjunction π).unit.app
    (𝟙_ S.Modules) ≫ (Scheme.Modules.pushforward π).map φ) h).trans
      (Category.id_comp _).symm).symm

/-- The section `s / 1` of `𝒪(n + 1)` attached to the image in `Symⁿ⁺¹ L` of a product `e ⊗ t` of
sections of `L` and `L^{⊗ n}`, a section of `L ⊗ L^{⊗ n}`, is the product of the sections `e / 1`
and `s' / 1` attached to `e` and to the image `s'` of `t` in `Symⁿ L`. -/
private theorem tensorPowToGradedSymmetricAlgebra_succ_comp_app_tmulRight (n : ℕ)
    (U : S.Opens) (e : Γ(L.obj, U)) (t : Γ(TauCeti.tensorPow L.obj n, U)) :
    (tensorPowToGradedSymmetricAlgebra ⟨L.obj, inferInstance⟩ (n + 1) ≫
        (symAlg S L.obj).relativeProjToTwistingSheaf (j := n + 1) rfl).app U
          (Scheme.Modules.tmulRight _ t e) =
      (eqToHom (congrArg (fun k : ℕ ↦ (Scheme.Modules.pushforward
        (symAlg S L.obj).relativeProjToBase).obj
          ((symAlg S L.obj).relativeProjTwistingSheaf (k : ℤ))) (add_comm 1 n))).app U
        ((symAlg S L.obj).relativeProjTwistingSheafMul _ 1 n
          (((symAlg S L.obj).relativeProjToTwistingSheaf (j := 1) rfl).app U
            ((gradedSymmetricAlgebraXOneIso ⟨L.obj, inferInstance⟩).inv.app U e))
          (((symAlg S L.obj).relativeProjToTwistingSheaf (j := n) rfl).app U
            ((tensorPowToGradedSymmetricAlgebra ⟨L.obj, inferInstance⟩ n).app U t))) := by
  rw [tensorPowToGradedSymmetricAlgebra_succ]
  refine Eq.trans (b := ((symAlg S L.obj).relativeProjToTwistingSheaf (j := n + 1) rfl).app U
    ((eqToHom (congrArg (symAlg S L.obj).X (add_comm 1 n))).app U
      (GradedMonoid.GMul.mul (A := fun k ↦ Γ((symAlg S L.obj).X k, U))
        ((gradedSymmetricAlgebraXOneIso ⟨L.obj, inferInstance⟩).inv.app U e)
        ((tensorPowToGradedSymmetricAlgebra ⟨L.obj, inferInstance⟩ n).app U t)))) ?_ ?_
  · rw [CommMon.sections_gMul_eq_mul_app_tmulRight, ← Scheme.Modules.tensorHom_app_tmulRight]
    -- the left side applies the composite `Sym¹ L ⊗ Symⁿ L ⟶ Sym¹⁺ⁿ L ⟶ Symⁿ⁺¹ L ⟶ π_* 𝒪(n + 1)`
    -- to `e ⊗ t`, the right side applies its factors one at a time. `rw [Hom.comp_app]` cannot
    -- split the composite, as `Sym L` as a quasicoherent sheaf and as a sheaf of modules agree
    -- only after unfolding, so the remaining step is definitional.
    rfl
  · rw [CommMon.relativeProjToTwistingSheaf_app_eqToHom _ (add_comm 1 n) rfl,
      CommMon.relativeProjTwistingSheafMul_relativeProjToTwistingSheaf_app]
    -- change the twist `1 + n` of the product to `n + 1`
    exact (CommMon.eqToHom_app_relativeProjToTwistingSheaf_app _ _ (by push_cast; omega) U _).symm

/-- The isomorphism `π^* (L^{⊗(n + 1)}) ≅ 𝒪(n + 1)` sends the pullback of a product `e ⊗ t` of
sections of `L` and `L^{⊗ n}`, a section of `L ⊗ L^{⊗ n}`, to the product of the tautological
quotient of `π^* e` with the image of `π^* t` under `π^* (L^{⊗ n}) ≅ 𝒪(n)`. -/
private theorem pullbackTensorZPowIsoTwistingSheaf_succ_hom_app_pullbackSections_tmulRight
    (n : ℕ) (U : S.Opens) (e : Γ(L.obj, U)) (t : Γ(TauCeti.tensorPow L.obj n, U)) :
    (L.obj ◁ (L.objTensorPowIso n).hom.hom ≫
        (Scheme.Modules.pullbackPushforwardAdjunction π).unit.app _ ≫
          (Scheme.Modules.pushforward π).map
            (pullbackTensorZPowIsoTwistingSheaf L (n + 1 : ℕ)).hom.hom).app U
        (Scheme.Modules.tmulRight _ t e) =
      (eqToHom (congrArg (fun k : ℕ ↦ twistingSheaf S L.obj k) (add_comm 1 n))).hom.app (π ⁻¹ᵁ U)
        ((symAlg S L.obj).relativeProjTwistingSheafMul _ 1 n
          ((universalQuotientIso L).hom.hom.app (π ⁻¹ᵁ U)
            ((projection S L.obj).pullbackSections L.obj U e))
          ((pullbackTensorZPowIsoTwistingSheaf L n).hom.hom.app (π ⁻¹ᵁ U)
            ((projection S L.obj).pullbackSections _ U
              ((L.objTensorPowIso n).hom.hom.app U t)))) := by
  -- `π^* (L^{⊗(n + 1)}) ≅ 𝒪(n + 1)` is `π^* (L^{⊗(n + 1)}) ≅ (π^* L)^{⊗(n + 1)} ≅ 𝒪(n + 1)`,
  -- and the left-hand side is a composite applied to `e ⊗ t`; the steps are chained with
  -- `Eq.trans` as the categories of modules agree only up to unfolding
  refine Eq.trans (b := (tensorZPowPullbackIsoTwistingSheaf L ((n : ℤ) + 1)).hom.hom.app
    (π ⁻¹ᵁ U) (((InvertibleSheaf.pullback π).mapTensorPowIso L (n + 1)).hom.hom.app (π ⁻¹ᵁ U)
      ((projection S L.obj).pullbackSections _ U
        ((L.obj ◁ (L.objTensorPowIso n).hom.hom).app U (Scheme.Modules.tmulRight L.obj t e)))))
    ?_ ?_
  · rw [pullbackTensorZPowIsoTwistingSheaf_def, InvertibleSheaf.pullbackTensorZPowIso_natCast]
    simp only [Iso.trans_hom, ObjectProperty.FullSubcategory.comp_hom,
      Scheme.Hom.pullbackSections_apply]
    rfl
  · rw [Scheme.Modules.whiskerLeft_app_tmulRight,
      InvertibleSheaf.mapTensorPowIso_succ_hom_hom_app_pullbackSections_tmulRight,
      pullbackTensorZPowIsoTwistingSheaf_def, InvertibleSheaf.pullbackTensorZPowIso_natCast]
    exact tensorZPowPullbackIsoTwistingSheaf_succ_hom_hom_app_tmulRight L n _ _ _

/-- **The multiplication `L^{⊗ n} ⟶ Symⁿ L` followed by the graded map is the unit of the
adjunction**: on the projective bundle `π : P(L) ⟶ S` of a line bundle, the composite
`L^{⊗ n} ⟶ Symⁿ L ⟶ π_* 𝒪(n)` of the multiplication (`tensorPowToGradedSymmetricAlgebra`) with
the graded map (`CategoryTheory.CommMon.relativeProjToTwistingSheaf`) is the unit
`L^{⊗ n} ⟶ π_* π^* L^{⊗ n}` followed by the direct image of `π^* (L^{⊗ n}) ≅ 𝒪(n)`. -/
theorem tensorPowToGradedSymmetricAlgebra_comp_relativeProjToTwistingSheaf (n : ℕ) :
    tensorPowToGradedSymmetricAlgebra ⟨L.obj, inferInstance⟩ n ≫
        (symAlg S L.obj).relativeProjToTwistingSheaf (j := n) rfl =
      (L.objTensorPowIso n).hom.hom ≫
        (Scheme.Modules.pullbackPushforwardAdjunction π).unit.app _ ≫
          (Scheme.Modules.pushforward π).map (pullbackTensorZPowIsoTwistingSheaf L n).hom.hom := by
  induction n with
  | zero => exact tensorPowToGradedSymmetricAlgebra_zero_comp_relativeProjToTwistingSheaf L
  | succ n ih =>
    -- compare the two sides on products `e ⊗ t` of sections of `L` and `L^{⊗ n}`: both are the
    -- product of `e / 1` with the section of `𝒪(n)` given by the induction hypothesis
    refine Scheme.Modules.tensor_hom_ext_of_isAffineOpen fun U _ e t ↦ ?_
    refine (tensorPowToGradedSymmetricAlgebra_succ_comp_app_tmulRight L n U e t).trans
      ((eqToHom_app_pushforward_twistingSheaf L (add_comm 1 n) U _).trans ?_)
    have hih : (pullbackTensorZPowIsoTwistingSheaf L n).hom.hom.app (π ⁻¹ᵁ U)
        ((projection S L.obj).pullbackSections _ U ((L.objTensorPowIso n).hom.hom.app U t)) =
        ((symAlg S L.obj).relativeProjToTwistingSheaf (j := n) rfl).app U
          ((tensorPowToGradedSymmetricAlgebra ⟨L.obj, inferInstance⟩ n).app U t) := by
      rw [Scheme.Hom.pullbackSections_apply]
      exact (congrArg (fun φ ↦ φ.app U t) ih).symm
    have hq : (universalQuotientIso L).hom.hom.app (π ⁻¹ᵁ U)
        ((projection S L.obj).pullbackSections L.obj U e) =
        ((symAlg S L.obj).relativeProjToTwistingSheaf (j := 1) rfl).app U
          ((gradedSymmetricAlgebraXOneIso ⟨L.obj, inferInstance⟩).inv.app U e) := by
      rw [universalQuotientIso_hom_hom]
      exact universalQuotient_app_pullbackSections S L.obj U e
    rw [← hih, ← hq, InvertibleSheaf.objTensorPowIso_succ_hom_hom]
    exact (pullbackTensorZPowIsoTwistingSheaf_succ_hom_app_pullbackSections_tmulRight
      L n U e t).symm

/-- **`π^* (L^{⊗ n}) ≅ 𝒪(n)` sends pulled-back sections to the sections `s / 1`**: on the
projective bundle `π : P(L) ⟶ S` of a line bundle, the isomorphism sends the pullback of a section
`t` of `L^{⊗ n}` over `U` to the section `s / 1` of `𝒪(n)`
(`CategoryTheory.CommMon.relativeProjToTwistingSheaf`) attached to the image `s` of `t` under the
multiplication `L^{⊗ n} ⟶ Symⁿ L` (`tensorPowToGradedSymmetricAlgebra`). -/
theorem pullbackTensorZPowIsoTwistingSheaf_natCast_hom_hom_app_pullbackSections (n : ℕ)
    (U : S.Opens) (t : Γ(TauCeti.tensorPow L.obj n, U)) :
    (pullbackTensorZPowIsoTwistingSheaf L n).hom.hom.app (π ⁻¹ᵁ U)
        (Scheme.Hom.pullbackSections π _ U ((L.objTensorPowIso n).hom.hom.app U t)) =
      ((symAlg S L.obj).relativeProjToTwistingSheaf (j := n) rfl).app U
        ((tensorPowToGradedSymmetricAlgebra ⟨L.obj, inferInstance⟩ n).app U t) := by
  rw [Scheme.Hom.pullbackSections_apply]
  exact (congrArg (fun φ ↦ φ.app U t)
    (tensorPowToGradedSymmetricAlgebra_comp_relativeProjToTwistingSheaf L n)).symm

/-- The inverse of `π^* (L^{⊗ n}) ≅ 𝒪(n)` sends the section `s / 1` of `𝒪(n)` attached to the image
`s` of a section `t` of `L^{⊗ n}` under the multiplication `L^{⊗ n} ⟶ Symⁿ L` to the pullback of
`t`. -/
theorem pullbackTensorZPowIsoTwistingSheaf_natCast_inv_app_relativeProjToTwistingSheaf (n : ℕ)
    (U : S.Opens) (t : Γ(TauCeti.tensorPow L.obj n, U)) :
    ((ObjectProperty.ι _).mapIso (pullbackTensorZPowIsoTwistingSheaf L n).symm ≪≫
        eqToIso (InvertibleSheaf.pullback_obj_obj π (L.tensorZPow n))).hom.app (π ⁻¹ᵁ U)
      (((symAlg S L.obj).relativeProjToTwistingSheaf (j := n) rfl).app U
        ((tensorPowToGradedSymmetricAlgebra ⟨L.obj, inferInstance⟩ n).app U t)) =
      Scheme.Hom.pullbackSections π _ U ((L.objTensorPowIso n).hom.hom.app U t) := by
  rw [← pullbackTensorZPowIsoTwistingSheaf_natCast_hom_hom_app_pullbackSections]
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, ObjectProperty.ι_map, eqToIso.hom]
  rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
  refine (congrArg _ (((ObjectProperty.ι _).mapIso
    (pullbackTensorZPowIsoTwistingSheaf L n)).modules_hom_inv_id_app_apply _ _)).trans ?_
  -- the remaining transport is between two presentations of the same module
  rfl

/-- **Standard opens of the projective bundle of a line bundle.** Let `t` be a section of
`L^{⊗ n}` over `U` and `s` its image under the multiplication `L^{⊗ n} ⟶ Symⁿ L`. The standard open
`D₊(s)` of `P(L) = Proj_S(Sym L)` is the preimage under `π : P(L) ≅ S` of the nonvanishing locus of
`t`: by `CommMon.nonvanishingLocus_relativeProjToTwistingSheaf_app` it is the nonvanishing locus of
`s / 1`, which `π^* (L^{⊗ n}) ≅ 𝒪(n)` identifies with the pullback of `t`. -/
theorem relativeProjBasicOpen_tensorPowToGradedSymmetricAlgebra_app (n : ℕ) (U : S.Opens)
    (t : Γ(TauCeti.tensorPow L.obj n, U)) :
    (symAlg S L.obj).relativeProjBasicOpen (DirectSum.of (fun k ↦ Γ((symAlg S L.obj).X k, U)) n
        ((tensorPowToGradedSymmetricAlgebra ⟨L.obj, inferInstance⟩ n).app U t)) =
      π ⁻¹ᵁ (TauCeti.tensorPow L.obj n).nonvanishingLocus t := by
  -- the source of the module isomorphism underlying `π^* (L^{⊗ n}) ≅ 𝒪(n)` is invertible
  have : SheafOfModules.isInvertible _
      ((ObjectProperty.ι _).obj ((InvertibleSheaf.pullback π).obj (L.tensorZPow n))) :=
    ((InvertibleSheaf.pullback π).obj (L.tensorZPow n)).property
  have : SheafOfModules.isInvertible _ ((ObjectProperty.ι _).obj (twistingSheaf S L.obj n)) :=
    (twistingSheaf S L.obj n).property
  have : SheafOfModules.isInvertible _ ((ObjectProperty.ι _).obj (L.tensorZPow n)) :=
    (L.tensorZPow n).property
  have : SheafOfModules.isInvertible _ ((ObjectProperty.ι _).obj (L.objTensorPow n)) :=
    (L.objTensorPow n).property
  -- `P(L)` is the relative `Proj` of `Sym L` only up to unfolding, so the steps are chained with
  -- `Eq.trans` rather than `calc`
  refine (CommMon.nonvanishingLocus_relativeProjToTwistingSheaf_app _
    (iSup_basicOpen_symAlg_eq_top S L.obj) _).symm.trans ?_
  refine (congrArg (twistingSheaf S L.obj n).obj.nonvanishingLocus
    (pullbackTensorZPowIsoTwistingSheaf_natCast_hom_hom_app_pullbackSections L n U t).symm).trans ?_
  refine (Scheme.Modules.nonvanishingLocus_hom_app
    ((ObjectProperty.ι _).mapIso (pullbackTensorZPowIsoTwistingSheaf L n)) _).trans ?_
  refine (Scheme.Hom.nonvanishingLocus_pullbackSections π _).trans ?_
  exact congrArg (π ⁻¹ᵁ ·)
    (Scheme.Modules.nonvanishingLocus_hom_app ((ObjectProperty.ι _).mapIso (L.objTensorPowIso n)) t)

end TensorPower

end TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle
