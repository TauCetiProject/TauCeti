/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveBundle.TwistingSheaf
import TauCeti.AlgebraicGeometry.LineBundle.Epimorphism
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
* `universalQuotientIso`: the tautological quotient as an isomorphism `π^* L ≅ 𝒪(1)`.
* `tensorZPowPullbackIsoTwistingSheaf`: `(π^* L)^{⊗ n} ≅ 𝒪(n)` for every `n ∈ ℤ`, compatible with
  multiplication by `π^* L ≅ 𝒪(1)`.
* `pullbackTensorZPowIsoTwistingSheaf`: `π^* (L^{⊗ n}) ≅ 𝒪(n)` for every `n ∈ ℤ`.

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

end TensorPower

end TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle
