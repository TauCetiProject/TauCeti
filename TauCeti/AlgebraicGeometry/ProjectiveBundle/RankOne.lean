/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.SymmetricPower.TensorPow
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.TwistingSheaf
import TauCeti.AlgebraicGeometry.LineBundle.Epimorphism
import TauCeti.AlgebraicGeometry.Modules.Pullback.TensorSections
import TauCeti.AlgebraicGeometry.Modules.Tensor.HomExt
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.Basic
import TauCeti.CategoryTheory.Monoidal.EqToHom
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
* `pullbackTensorZPowIsoTwistingSheaf`: `π^* (L^{⊗ n}) ≅ 𝒪(n)` for every `n ∈ ℤ`; in degree one
  its inverse sends the section `e / 1` of `𝒪(1)` to the pullback of `e`
  (`pullbackTensorZPowIsoTwistingSheaf_one_inv_app_relativeProjToTwistingSheaf`).
* `pullbackTensorZPowIsoTwistingSheaf_natCast_hom_app_pullbackSections`: for every `n ∈ ℕ`,
  `π^* (L^{⊗ n}) ≅ 𝒪(n)` sends the pullback of a section `t` of `L^{⊗ n}` to the section `s / 1`
  of `𝒪(n)`, where `s` is the image of `t` under the multiplication `L^{⊗ n} ⟶ Symⁿ L`; as
  morphisms of sheaves this is `tensorPowToSymmetricPower_comp_relativeProjToTwistingSheaf`, and
  for the inverse it is
  `pullbackTensorZPowIsoTwistingSheaf_natCast_inv_app_relativeProjToTwistingSheaf`.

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

/-- The multiplication `L^{⊗ n} ⟶ Symⁿ L`, with values in the degree-`n` component of the graded
symmetric algebra. -/
private noncomputable def tensorPowToSymAlg (n : ℕ) :
    TauCeti.tensorPow L.obj n ⟶ (symAlg S L.obj).X n :=
  SheafOfModules.tensorPowToSymmetricPower (R := S.sheaf) L.obj n ≫
    eqToHom (gradedSymmetricAlgebra_obj_obj_X ⟨L.obj, inferInstance⟩ n).symm

/-- Moving the identifications of a family `Z` with a family `Y` across a tensor product and a
multiplication. -/
private theorem tensorHom_comp_eqToHom_comp {C : Type*} [Category C] [MonoidalCategory C]
    {Y Z : ℕ → C} (h : ∀ k, Z k = Y k) {M N : C} {n : ℕ} (a : M ⟶ Y 1) (b : N ⟶ Y n)
    (mul : Y 1 ⊗ Y n ⟶ Y (1 + n)) :
    ((a ⊗ₘ b) ≫ mul ≫ eqToHom (congrArg Y (add_comm 1 n))) ≫ eqToHom (h (n + 1)).symm =
      ((a ≫ eqToHom (h 1).symm) ⊗ₘ (b ≫ eqToHom (h n).symm)) ≫
        (eqToHom (by rw [h, h]) ≫ mul ≫ eqToHom (h (1 + n)).symm) ≫
          eqToHom (congrArg Z (add_comm 1 n)) := by
  obtain rfl : Z = Y := funext h
  simp

/-- The multiplication `L^{⊗(n + 1)} ⟶ Symⁿ⁺¹ L` multiplies the first factor, in `Sym¹ L ≅ L`,
with the image of the remaining `n` factors. -/
private theorem tensorPowToSymAlg_succ (n : ℕ) :
    tensorPowToSymAlg L (n + 1) =
      ((gradedSymmetricAlgebraXOneIso ⟨L.obj, inferInstance⟩).inv ⊗ₘ tensorPowToSymAlg L n) ≫
        (symAlg S L.obj).toMon.mul 1 n ≫ eqToHom (congrArg (symAlg S L.obj).X (add_comm 1 n)) := by
  unfold tensorPowToSymAlg
  -- the symmetric powers of `L` as sheaves of modules and as `𝒪_S`-modules agree only up to
  -- unfolding
  erw [SheafOfModules.tensorPowToSymmetricPower_succ (R := S.sheaf) L.obj n]
  rw [gradedSymmetricAlgebraXOneIso_inv, mul_gradedSymmetricAlgebra]
  exact tensorHom_comp_eqToHom_comp
    (fun k ↦ gradedSymmetricAlgebra_obj_obj_X ⟨L.obj, inferInstance⟩ k) _ _ _

/-- Pulling back the product `x ⊗ e` of sections of `L^{⊗ n}` and `L` and comparing
`g^* (L^{⊗(n + 1)})` with `(g^* L)^{⊗(n + 1)}` gives the product of the comparison of `g^* x` with
`g^* e`. -/
private theorem mapTensorPowIso_succ_hom_hom_app_pullbackSections_tmulRight {T : Scheme.{u}}
    (g : T ⟶ S) (n : ℕ) (U : S.Opens) (e : Γ(L.obj, U))
    (x : Γ((TauCeti.tensorPow L n).obj, U)) :
    ((InvertibleSheaf.pullback g).mapTensorPowIso L (n + 1)).hom.hom.app (g ⁻¹ᵁ U)
        (g.pullbackSections _ U (Scheme.Modules.tmulRight L.obj x e)) =
      Scheme.Modules.tmulRight ((Scheme.Modules.pullback g).obj L.obj)
        (((InvertibleSheaf.pullback g).mapTensorPowIso L n).hom.hom.app (g ⁻¹ᵁ U)
          (g.pullbackSections _ U x))
        (g.pullbackSections _ U e) := by
  rw [Functor.mapTensorPowIso_succ_hom]
  have h := g.δ_app_pullbackSectionsLE_tmulRight L.obj (TauCeti.tensorPow L n).obj (g ⁻¹ᵁ U)
    le_rfl x e
  rw [Scheme.Hom.pullbackSectionsLE_self, Scheme.Hom.pullbackSectionsLE_self,
    Scheme.Hom.pullbackSectionsLE_self] at h
  have hδ : (Functor.OplaxMonoidal.δ (InvertibleSheaf.pullback g) L
      (TauCeti.tensorPow L n)).hom.app (g ⁻¹ᵁ U)
        (g.pullbackSections _ U (Scheme.Modules.tmulRight L.obj x e)) =
      Scheme.Modules.tmulRight ((Scheme.Modules.pullback g).obj L.obj)
        (g.pullbackSections _ U x) (g.pullbackSections _ U e) := by
    rw [InvertibleSheaf.pullback_δ_hom, TauCeti.eqToHom_tensorHom_eqToHom]
    exact h
  exact (congrArg (fun y ↦ (((InvertibleSheaf.pullback g).obj L).obj ◁
    ((InvertibleSheaf.pullback g).mapTensorPowIso L n).hom.hom).app (g ⁻¹ᵁ U) y) hδ).trans
      (Scheme.Modules.whiskerLeft_app_tmulRight _ _ _ _)

/-- The isomorphism `(π^* L)^{⊗(n + 1)} ≅ 𝒪(n + 1)` sends the product `y ⊗ z` of sections of
`(π^* L)^{⊗ n}` and `π^* L` to the product of the tautological quotient of `z` with the image of
`y`. -/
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

/-- Changing the degree `j` of a section along `j = j'` commutes with the graded map to the
twisting sheaves. -/
private theorem relativeProjToTwistingSheaf_app_eqToHom {X : Scheme.{u}}
    (A : CommMon (GradedObject ℕ X.Modules)) [∀ n, (A.X n).IsQuasicoherent] {j j' : ℕ}
    (hj : j = j') (V : X.Opens) (a : Γ(A.X j, V)) :
    (A.relativeProjToTwistingSheaf (j := j') rfl).app V ((eqToHom (congrArg A.X hj)).app V a) =
      (eqToHom (congrArg (fun k : ℕ ↦ (Scheme.Modules.pushforward A.relativeProjToBase).obj
        (A.relativeProjTwistingSheaf (k : ℤ))) hj)).app V
        ((A.relativeProjToTwistingSheaf (j := j) rfl).app V a) := by
  subst hj
  rfl

/-- The product of homogeneous sections of a graded algebra is its multiplication applied to their
tensor product. -/
private theorem gMul_eq_mul_app_tmulRight {X : Scheme.{u}}
    (A : CommMon (GradedObject ℕ X.Modules)) {i j : ℕ} (V : X.Opens) (a : Γ(A.X i, V))
    (b : Γ(A.X j, V)) :
    GradedMonoid.GMul.mul (A := fun n ↦ Γ(A.X n, V)) a b =
      (A.toMon.mul i j).app V (Scheme.Modules.tmulRight (A.X i) b a) := by
  rw [CommMon.sections_gMul_def, Scheme.Modules.tmulRight_apply]
  rfl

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

/-- `tensorPowToSymAlg_comp_relativeProjToTwistingSheaf` in degree zero: both sides are the unit
`𝒪_S ⟶ π_* π^* 𝒪_S` followed by `π^* 𝒪_S ≅ 𝒪(0)`. -/
private theorem tensorPowToSymAlg_zero_comp_relativeProjToTwistingSheaf :
    tensorPowToSymAlg L 0 ≫ (symAlg S L.obj).relativeProjToTwistingSheaf (j := 0) rfl =
      (L.objTensorPowIso 0).hom.hom ≫
        (Scheme.Modules.pullbackPushforwardAdjunction π).unit.app _ ≫
          (Scheme.Modules.pushforward π).map (pullbackTensorZPowIsoTwistingSheaf L 0).hom.hom := by
  have h0 : tensorPowToSymAlg L 0 = (symAlg S L.obj).toMon.one := by
    unfold tensorPowToSymAlg
    exact (congrArg (· ≫ _)
      (SheafOfModules.tensorPowToSymmetricPower_zero (R := S.sheaf) L.obj)).trans
      (one_gradedSymmetricAlgebra ⟨L.obj, inferInstance⟩).symm
  rw [h0]
  refine (CommMon.one_comp_relativeProjToTwistingSheaf (symAlg S L.obj)).trans ?_
  have h := congrArg (fun e ↦ e.hom.hom) (pullbackTensorZPowIsoTwistingSheaf_zero L)
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.Monoidal.εIso_inv,
    ObjectProperty.FullSubcategory.comp_hom, InvertibleSheaf.pullback_η_hom,
    tensorUnitIsoTwistingSheafZero_hom_hom, unitIsoTwistingSheafZero_def] at h
  refine Eq.trans ?_ (congrArg (· ≫ _) (InvertibleSheaf.objTensorPowIso_zero_hom_hom L).symm)
  exact ((congrArg (fun φ ↦ (Scheme.Modules.pullbackPushforwardAdjunction π).unit.app
    (𝟙_ S.Modules) ≫ (Scheme.Modules.pushforward π).map φ) h).trans
      (Category.id_comp _).symm).symm

/-- The section `s / 1` of `𝒪(n + 1)` attached to the image in `Symⁿ⁺¹ L` of a product `t ⊗ e` of
sections of `L^{⊗ n}` and `L` is the product of the sections `e / 1` and `s' / 1` attached to `e`
and to the image `s'` of `t` in `Symⁿ L`. -/
private theorem tensorPowToSymAlg_succ_comp_relativeProjToTwistingSheaf_app_tmulRight (n : ℕ)
    (U : S.Opens) (e : Γ(L.obj, U)) (t : Γ(TauCeti.tensorPow L.obj n, U)) :
    (tensorPowToSymAlg L (n + 1) ≫
        (symAlg S L.obj).relativeProjToTwistingSheaf (j := n + 1) rfl).app U
          (Scheme.Modules.tmulRight _ t e) =
      (eqToHom (congrArg (fun k : ℕ ↦ (Scheme.Modules.pushforward
        (symAlg S L.obj).relativeProjToBase).obj
          ((symAlg S L.obj).relativeProjTwistingSheaf (k : ℤ))) (add_comm 1 n))).app U
        ((symAlg S L.obj).relativeProjTwistingSheafMul _ 1 n
          (((symAlg S L.obj).relativeProjToTwistingSheaf (j := 1) rfl).app U
            ((gradedSymmetricAlgebraXOneIso ⟨L.obj, inferInstance⟩).inv.app U e))
          (((symAlg S L.obj).relativeProjToTwistingSheaf (j := n) rfl).app U
            ((tensorPowToSymAlg L n).app U t))) := by
  rw [tensorPowToSymAlg_succ]
  refine Eq.trans (b := ((symAlg S L.obj).relativeProjToTwistingSheaf (j := n + 1) rfl).app U
    ((eqToHom (congrArg (symAlg S L.obj).X (add_comm 1 n))).app U
      (GradedMonoid.GMul.mul (A := fun k ↦ Γ((symAlg S L.obj).X k, U))
        ((gradedSymmetricAlgebraXOneIso ⟨L.obj, inferInstance⟩).inv.app U e)
        ((tensorPowToSymAlg L n).app U t)))) ?_ ?_
  · rw [gMul_eq_mul_app_tmulRight, ← Scheme.Modules.tensorHom_app_tmulRight]
    rfl
  · rw [relativeProjToTwistingSheaf_app_eqToHom _ (add_comm 1 n),
      CommMon.relativeProjTwistingSheafMul_relativeProjToTwistingSheaf_app]

/-- The isomorphism `π^* (L^{⊗(n + 1)}) ≅ 𝒪(n + 1)` sends the pullback of a product `t ⊗ e` of
sections of `L^{⊗ n}` and `L` to the product of the tautological quotient of `π^* e` with the image
of `π^* t` under `π^* (L^{⊗ n}) ≅ 𝒪(n)`. -/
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
  -- and the left-hand side is a composite applied to `t ⊗ e`; the steps are chained with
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
      mapTensorPowIso_succ_hom_hom_app_pullbackSections_tmulRight,
      pullbackTensorZPowIsoTwistingSheaf_def, InvertibleSheaf.pullbackTensorZPowIso_natCast]
    exact tensorZPowPullbackIsoTwistingSheaf_succ_hom_hom_app_tmulRight L n _ _ _

/-- `tensorPowToSymmetricPower_comp_relativeProjToTwistingSheaf`, stated with
`tensorPowToSymAlg`. -/
private theorem tensorPowToSymAlg_comp_relativeProjToTwistingSheaf (n : ℕ) :
    tensorPowToSymAlg L n ≫ (symAlg S L.obj).relativeProjToTwistingSheaf (j := n) rfl =
      (L.objTensorPowIso n).hom.hom ≫
        (Scheme.Modules.pullbackPushforwardAdjunction π).unit.app _ ≫
          (Scheme.Modules.pushforward π).map (pullbackTensorZPowIsoTwistingSheaf L n).hom.hom := by
  induction n with
  | zero => exact tensorPowToSymAlg_zero_comp_relativeProjToTwistingSheaf L
  | succ n ih =>
    -- compare the two sides on products `t ⊗ e` of sections of `L^{⊗ n}` and `L`: both are the
    -- product of `e / 1` with the section of `𝒪(n)` given by the induction hypothesis
    refine Scheme.Modules.tensor_hom_ext_of_isAffineOpen fun U _ e t ↦ ?_
    refine (tensorPowToSymAlg_succ_comp_relativeProjToTwistingSheaf_app_tmulRight L n U e t).trans
      ((eqToHom_app_pushforward_twistingSheaf L (add_comm 1 n) U _).trans ?_)
    have hih : (pullbackTensorZPowIsoTwistingSheaf L n).hom.hom.app (π ⁻¹ᵁ U)
        ((projection S L.obj).pullbackSections _ U ((L.objTensorPowIso n).hom.hom.app U t)) =
        ((symAlg S L.obj).relativeProjToTwistingSheaf (j := n) rfl).app U
          ((tensorPowToSymAlg L n).app U t) := by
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

/-- **The multiplication `L^{⊗ n} ⟶ Symⁿ L` followed by the graded map is the unit of the
adjunction**: on the projective bundle `π : P(L) ⟶ S` of a line bundle, the composite
`L^{⊗ n} ⟶ Symⁿ L ⟶ π_* 𝒪(n)` of the multiplication with the graded map
(`CategoryTheory.CommMon.relativeProjToTwistingSheaf`) is the unit `L^{⊗ n} ⟶ π_* π^* L^{⊗ n}`
followed by the direct image of `π^* (L^{⊗ n}) ≅ 𝒪(n)`. -/
theorem tensorPowToSymmetricPower_comp_relativeProjToTwistingSheaf (n : ℕ) :
    SheafOfModules.tensorPowToSymmetricPower (R := S.sheaf) L.obj n ≫
        eqToHom (gradedSymmetricAlgebra_obj_obj_X ⟨L.obj, inferInstance⟩ n).symm ≫
          (symAlg S L.obj).relativeProjToTwistingSheaf (j := n) rfl =
      (L.objTensorPowIso n).hom.hom ≫
        (Scheme.Modules.pullbackPushforwardAdjunction π).unit.app _ ≫
          (Scheme.Modules.pushforward π).map (pullbackTensorZPowIsoTwistingSheaf L n).hom.hom :=
  (Category.assoc _ _ _).symm.trans (tensorPowToSymAlg_comp_relativeProjToTwistingSheaf L n)

/-- **`π^* (L^{⊗ n}) ≅ 𝒪(n)` sends pulled-back sections to the sections `s / 1`**: on the
projective bundle `π : P(L) ⟶ S` of a line bundle, the isomorphism sends the pullback of a section
`t` of `L^{⊗ n}` over `U` to the section `s / 1` of `𝒪(n)` attached to the image `s` of `t` under
the multiplication `L^{⊗ n} ⟶ Symⁿ L` (`CategoryTheory.CommMon.relativeProjToTwistingSheaf`). -/
theorem pullbackTensorZPowIsoTwistingSheaf_natCast_hom_app_pullbackSections (n : ℕ)
    (U : S.Opens) (t : Γ(TauCeti.tensorPow L.obj n, U)) :
    (pullbackTensorZPowIsoTwistingSheaf L n).hom.hom.app (π ⁻¹ᵁ U)
        (Scheme.Hom.pullbackSections π _ U ((L.objTensorPowIso n).hom.hom.app U t)) =
      ((symAlg S L.obj).relativeProjToTwistingSheaf (j := n) rfl).app U
        (Scheme.Modules.Hom.app (SheafOfModules.tensorPowToSymmetricPower (R := S.sheaf) L.obj n ≫
          eqToHom (gradedSymmetricAlgebra_obj_obj_X ⟨L.obj, inferInstance⟩ n).symm :
            TauCeti.tensorPow L.obj n ⟶ (symAlg S L.obj).X n) U t) := by
  rw [Scheme.Hom.pullbackSections_apply]
  exact (congrArg (fun φ ↦ φ.app U t)
    (tensorPowToSymAlg_comp_relativeProjToTwistingSheaf L n)).symm

/-- An isomorphism `α` of line bundles followed by its inverse and a transport `e` acts on
sections as `e`. -/
private theorem inv_hom_comp_eqToHom_app_hom_hom_app {X : Scheme.{u}} {M N : InvertibleSheaf X}
    (α : M ≅ N) {P : X.Modules} (e : M.obj = P) (W : X.Opens) (x : Γ(M.obj, W)) :
    (α.inv.hom ≫ eqToHom e).app W (α.hom.hom.app W x) = (eqToHom e).app W x := by
  rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app, ← Category.assoc,
    ← ObjectProperty.FullSubcategory.comp_hom, Iso.hom_inv_id,
    ObjectProperty.FullSubcategory.id_hom, Category.id_comp]

/-- The inverse of `π^* (L^{⊗ n}) ≅ 𝒪(n)` sends the section `s / 1` of `𝒪(n)` attached to the image
`s` of a section `t` of `L^{⊗ n}` under the multiplication `L^{⊗ n} ⟶ Symⁿ L` to the pullback of
`t`. -/
theorem pullbackTensorZPowIsoTwistingSheaf_natCast_inv_app_relativeProjToTwistingSheaf (n : ℕ)
    (U : S.Opens) (t : Γ(TauCeti.tensorPow L.obj n, U)) :
    ((ObjectProperty.ι _).mapIso (pullbackTensorZPowIsoTwistingSheaf L n).symm ≪≫
        eqToIso (InvertibleSheaf.pullback_obj_obj π (L.tensorZPow n))).hom.app (π ⁻¹ᵁ U)
      (((symAlg S L.obj).relativeProjToTwistingSheaf (j := n) rfl).app U
        (Scheme.Modules.Hom.app (SheafOfModules.tensorPowToSymmetricPower (R := S.sheaf) L.obj n ≫
          eqToHom (gradedSymmetricAlgebra_obj_obj_X ⟨L.obj, inferInstance⟩ n).symm :
            TauCeti.tensorPow L.obj n ⟶ (symAlg S L.obj).X n) U t)) =
      Scheme.Hom.pullbackSections π _ U ((L.objTensorPowIso n).hom.hom.app U t) := by
  rw [← pullbackTensorZPowIsoTwistingSheaf_natCast_hom_app_pullbackSections]
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, ObjectProperty.ι_map, eqToIso.hom]
  refine (inv_hom_comp_eqToHom_app_hom_hom_app _ _ _ _).trans ?_
  -- the remaining transport is between two presentations of the same module
  rfl

end TensorPower

end TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle
