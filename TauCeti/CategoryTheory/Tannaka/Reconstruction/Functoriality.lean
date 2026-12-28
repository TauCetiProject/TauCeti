/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.Tannaka.Functoriality
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.ClosedImmersion
public import TauCeti.CategoryTheory.Tannaka.Reconstruction.HopfAlgebra
import TauCeti.Algebra.Coalgebra.Comodule.Finite.Corestrict.Surjective

/-!
# Functoriality of the Hopf algebra of a rigid neutral Tannakian category

Let `K` be a field, and let `ω : C ⥤ ModuleCat K` and `ω' : D ⥤ ModuleCat K` be fibre functors of
rigid neutral Tannakian categories, with reconstructed commutative Hopf algebras
`B = ω.ReconstructionCoalgebra` and `B' = ω'.ReconstructionCoalgebra`. A lax monoidal functor
`U : C ⥤ D` together with a monoidal isomorphism `α : U ⋙ ω' ≅ ω` of fibre functors induces a map
of Hopf algebras `ω.reconstructionBialgHom U α : B → B'`, that is, a homomorphism of affine group
schemes `Spec B' → Spec B` from the group of `D` to the group of `C`. Under the reconstruction
equivalences, `U` becomes the restriction of representations along this homomorphism. The functor
`U` is only assumed lax monoidal; every strong monoidal functor is an instance.

The map is `TauCeti.Tannaka.bialgHomOfFunctor` of the functor `E⁻¹ ⋙ U ⋙ E'` between finite
comodules, where `E` and `E'` are the reconstruction equivalences. It is determined by its values
on matrix coefficients: the coefficient of `ω X` at `x` and `φ` goes to the coefficient of
`ω' (U X)` at the vector and the functional that correspond to them under `α`. This gives its
independence of the choice of `E⁻¹`, its invariance under natural isomorphisms of `U` that are
compatible with the comparisons of fibre functors, and its identity and composition laws. It also
gives the criterion of Deligne and Milne for `Spec B' → Spec B` to be a closed immersion: every
object of `D` is a subquotient of an object `U X`.

## Main definitions

* `CategoryTheory.Functor.reconstructionBialgHom`: the map of Hopf algebras induced by `U` and `α`.
* `CategoryTheory.Functor.compToReconstructionComoduleIso`: `U` corresponds to corestriction along
  this map, by an isomorphism whose components are those of `α`. It is monoidal, by an instance.

## Main results

* `CategoryTheory.Functor.reconstructionBialgHom_matrixCoefficient` and
  `CategoryTheory.Functor.eq_reconstructionBialgHom_iff`: the value on matrix coefficients, which
  characterizes the map.
* `CategoryTheory.Functor.reconstructionBialgHom_eq_bialgHomOfFunctor`: the map is
  `TauCeti.Tannaka.bialgHomOfFunctor` of any functor between finite comodules that corresponds
  to `U` compatibly with the comparisons of fibre functors, so it does not depend on the inverse of
  the reconstruction equivalence.
* `CategoryTheory.Functor.reconstructionBialgHom_congr`: invariance under natural transformations
  of `U` that are compatible with the comparisons of fibre functors.
* `CategoryTheory.Functor.reconstructionBialgHom_id` and
  `CategoryTheory.Functor.reconstructionBialgHom_comp`: the identity and composition laws.
* `CategoryTheory.Functor.reconstructionBialgHom_surjective_iff` and
  `CategoryTheory.Functor.isClosedImmersion_hopfSpec_map_reconstructionBialgHom_iff`: the
  criterion for a closed immersion.

## References

* P. Deligne and J. S. Milne, *Tannakian categories*, in *Hodge cycles, motives, and Shimura
  varieties*, Lecture Notes in Math. 900 (1982), Corollary 2.9 and Proposition 2.21(b).
-/

public section

open CategoryTheory MonoidalCategory Limits TauCeti

universe w₁ w₂ w₃ v₁ v₂ v₃ u

namespace CategoryTheory.Functor

variable {K : Type u} [Field K]
  {C : Type v₁} [Category.{w₁} C] [EssentiallySmall.{u} C] [Abelian C]
  (ω : C ⥤ ModuleCat.{u} K) [ω.Additive] [PreservesFiniteLimits ω]
  [ω.PreservesEpimorphisms] [∀ X, Module.Finite K (ω.obj X)]
  [CategoryTheory.Linear K C] [ω.Linear K] [ω.Faithful]
  [MonoidalCategory C] [BraidedCategory C] [ω.Braided] [LeftRigidCategory C]
  {D : Type v₂} [Category.{w₂} D] [EssentiallySmall.{u} D] [Abelian D]
  {ω' : D ⥤ ModuleCat.{u} K} [ω'.Additive] [PreservesFiniteLimits ω']
  [ω'.PreservesEpimorphisms] [∀ X, Module.Finite K (ω'.obj X)]
  [CategoryTheory.Linear K D] [ω'.Linear K] [ω'.Faithful]
  [MonoidalCategory D] [BraidedCategory D] [ω'.Braided] [LeftRigidCategory D]
  (U : C ⥤ D) (α : U ⋙ ω' ≅ ω)

section Lift

/-- The comparison `α`, read on the finite comodules attached to the objects of `C`. -/
private noncomputable def liftFiberIso :
    (U ⋙ ω'.toReconstructionComodule) ⋙
        forget₂ (FGComoduleCat.{u, u, u} K ω'.ReconstructionCoalgebra) (SemimoduleCat.{u} K) ≅
      ω.toReconstructionComodule ⋙
        forget₂ (FGComoduleCat.{u, u, u} K ω.ReconstructionCoalgebra) (SemimoduleCat.{u} K) :=
  associator _ _ _ ≪≫ isoWhiskerLeft U ω'.reconstructionFiberIso ≪≫ (associator _ _ _).symm ≪≫
    isoWhiskerRight α ModuleCat.equivalenceSemimoduleCat.functor ≪≫ ω.reconstructionFiberIso.symm

/-- The fibre comparison of the functor `E⁻¹ ⋙ U ⋙ E'` between finite comodules given by `α`,
where `E` and `E'` are the reconstruction equivalences. -/
private noncomputable def comoduleFiberIso :
    (ω.reconstructionEquivalence.inverse ⋙ U ⋙ ω'.toReconstructionComodule) ⋙
        forget₂ (FGComoduleCat.{u, u, u} K ω'.ReconstructionCoalgebra) (SemimoduleCat.{u} K) ≅
      forget₂ (FGComoduleCat.{u, u, u} K ω.ReconstructionCoalgebra) (SemimoduleCat.{u} K) :=
  associator _ _ _ ≪≫ Iso.inverseCompIso (G := ω.reconstructionEquivalence) (ω.liftFiberIso U α)

omit [LeftRigidCategory C] [LeftRigidCategory D] in
/-- On underlying vector spaces, the components of `liftFiberIso` are those of `α`. -/
private theorem liftFiberIso_hom_app_hom (X : C) :
    ((ω.liftFiberIso U α).hom.app X).hom = (α.hom.app X).hom := by
  refine LinearMap.ext fun x ↦ ?_
  simp only [liftFiberIso, Iso.trans_hom, NatTrans.comp_app, associator_hom_app,
    isoWhiskerLeft_hom, whiskerLeft_app, Iso.symm_hom, associator_inv_app, isoWhiskerRight_hom,
    whiskerRight_app, Category.id_comp, SemimoduleCat.hom_comp, LinearMap.comp_apply]
  -- What remains is the composite of `α` with the two comparisons `reconstructionFiberIso`, whose
  -- components are identities on elements. `ModuleCat.equivalenceSemimoduleCat.functor.map f` has
  -- the underlying linear map `f.hom`.
  exact (ω.reconstructionFiberIso_inv_app_hom_apply X _).trans <|
    congrArg (α.hom.app X).hom (ω'.reconstructionFiberIso_hom_app_hom_apply (U.obj X) x)

omit [LeftRigidCategory C] [LeftRigidCategory D] in
/-- At the comodule attached to `X`, the comparison `comoduleFiberIso` is that of `α` at `X`, read
through the unit of the reconstruction equivalence. -/
private theorem map_unitIso_comp_comoduleFiberIso (X : C) :
    (forget₂ _ (SemimoduleCat.{u} K)).map (ω'.toReconstructionComodule.map
        (U.map (ω.reconstructionEquivalence.unitIso.hom.app X))) ≫
      (ω.comoduleFiberIso U α).hom.app (ω.toReconstructionComodule.obj X) =
      (ω.liftFiberIso U α).hom.app X := by
  have h : (ω.comoduleFiberIso U α).hom.app (ω.toReconstructionComodule.obj X) =
      (ω.liftFiberIso U α).hom.app
          (ω.reconstructionEquivalence.inverse.obj (ω.toReconstructionComodule.obj X)) ≫
        (forget₂ _ (SemimoduleCat.{u} K)).map
          (ω.reconstructionEquivalence.counitIso.hom.app (ω.toReconstructionComodule.obj X)) := by
    rw [comoduleFiberIso, Iso.trans_hom, NatTrans.comp_app, associator_hom_app, Category.id_comp]
    exact Iso.inverseCompIso_hom_app _ _
  rw [h]
  -- Slide the unit past `liftFiberIso` and cancel it against the counit by the triangle identity.
  -- The functor of `ω.reconstructionEquivalence` is `ω.toReconstructionComodule`.
  refine ((ω.liftFiberIso U α).hom.naturality_assoc
    (ω.reconstructionEquivalence.unitIso.hom.app X) _).trans <|
      (congrArg _ ?_).trans (Category.comp_id _)
  exact ((forget₂ _ _).map_comp _ _).symm.trans <|
    (congrArg (forget₂ _ (SemimoduleCat.{u} K)).map
      (ω.reconstructionEquivalence.functor_unitIso_comp X)).trans ((forget₂ _ _).map_id _)

variable [U.LaxMonoidal] [NatTrans.IsMonoidal α.hom]

private instance : NatTrans.IsMonoidal (ω.liftFiberIso U α).hom := by
  unfold liftFiberIso
  infer_instance

private instance : NatTrans.IsMonoidal (ω.comoduleFiberIso U α).hom := by
  -- The functor of `ω.reconstructionEquivalence` is `ω.toReconstructionComodule`.
  let i : (U ⋙ ω'.toReconstructionComodule) ⋙ forget₂ _ _ ≅
      ω.reconstructionEquivalence.functor ⋙ forget₂ _ _ := ω.liftFiberIso U α
  have : NatTrans.IsMonoidal i.hom :=
    inferInstanceAs (NatTrans.IsMonoidal (ω.liftFiberIso U α).hom)
  exact inferInstanceAs (NatTrans.IsMonoidal (associator _ _ _ ≪≫ Iso.inverseCompIso i).hom)

end Lift

variable [U.LaxMonoidal] [NatTrans.IsMonoidal α.hom]

/-- **The Hopf algebra map of a tensor functor.** The map `B → B'` between the Hopf algebras of `ω`
and `ω'` induced by a lax monoidal functor `U : C ⥤ D` and a monoidal isomorphism `α : U ⋙ ω' ≅ ω`:
the map `TauCeti.Tannaka.bialgHomOfFunctor` of the functor between finite comodules that
corresponds to `U` under the reconstruction equivalences. It is characterized by its values on
matrix coefficients (`eq_reconstructionBialgHom_iff`). -/
noncomputable def reconstructionBialgHom :
    ω.ReconstructionCoalgebra →ₐc[K] ω'.ReconstructionCoalgebra :=
  Tannaka.bialgHomOfFunctor
    (ω.reconstructionEquivalence.inverse ⋙ U ⋙ ω'.toReconstructionComodule)
    (ω.comoduleFiberIso U α)

/-- Under the reconstruction equivalences, `U` corresponds to corestriction along
`ω.reconstructionBialgHom U α`, that is, to restriction of representations along the homomorphism
of group schemes. The components are those of `α`. -/
noncomputable def compToReconstructionComoduleIso :
    U ⋙ ω'.toReconstructionComodule ≅ ω.toReconstructionComodule ⋙
      FGComoduleCat.corestrict (ω.reconstructionBialgHom U α).toCoalgHom :=
  Iso.isoInverseComp (G := ω.reconstructionEquivalence.symm) (Tannaka.fiberIsoCorestrict _ _)

/-- `U` corresponds to corestriction along `ω.reconstructionBialgHom U α` as a monoidal functor. -/
instance isMonoidal_compToReconstructionComoduleIso_hom :
    NatTrans.IsMonoidal (ω.compToReconstructionComoduleIso U α).hom := by
  -- The functor of `ω.reconstructionEquivalence.symm` is `ω.reconstructionEquivalence.inverse`, and
  -- its inverse is `ω.toReconstructionComodule`.
  let i : ω.reconstructionEquivalence.symm.functor ⋙ U ⋙ ω'.toReconstructionComodule ≅
      FGComoduleCat.corestrict (ω.reconstructionBialgHom U α).toCoalgHom :=
    Tannaka.fiberIsoCorestrict _ (ω.comoduleFiberIso U α)
  have : NatTrans.IsMonoidal i.hom :=
    Tannaka.isMonoidal_fiberIsoCorestrict_hom _ (ω.comoduleFiberIso U α)
  have h : NatTrans.IsMonoidal (Iso.isoInverseComp i).hom := by
    unfold Iso.isoInverseComp
    infer_instance
  exact h

/-- On underlying vector spaces, the components of `compToReconstructionComoduleIso` are those of
`α`. -/
@[simp]
theorem compToReconstructionComoduleIso_hom_app_toLinearMap (X : C) :
    ((ω.compToReconstructionComoduleIso U α).hom.app X).hom.toLinearMap = (α.hom.app X).hom := by
  -- The inverse counit of `ω.reconstructionEquivalence.symm` is the unit of
  -- `ω.reconstructionEquivalence`, and its inverse functor is `ω.toReconstructionComodule`.
  have h : (ω.compToReconstructionComoduleIso U α).hom.app X =
      ω'.toReconstructionComodule.map (U.map (ω.reconstructionEquivalence.unitIso.hom.app X)) ≫
        (Tannaka.fiberIsoCorestrict _ (ω.comoduleFiberIso U α)).hom.app
          (ω.toReconstructionComodule.obj X) :=
    Iso.isoInverseComp_hom_app (G := ω.reconstructionEquivalence.symm) _ X
  have hf : ((Tannaka.fiberIsoCorestrict _ (ω.comoduleFiberIso U α)).hom.app
      (ω.toReconstructionComodule.obj X)).hom.toLinearMap =
        ((ω.comoduleFiberIso U α).hom.app (ω.toReconstructionComodule.obj X)).hom := by
    rw [Tannaka.fiberIsoCorestrict_hom_app_toLinearMap, Tannaka.fiberLinearEquiv_toLinearMap]
  have hg : (ω'.toReconstructionComodule.map
      (U.map (ω.reconstructionEquivalence.unitIso.hom.app X))).hom.toLinearMap =
        ((forget₂ _ (SemimoduleCat.{u} K)).map (ω'.toReconstructionComodule.map
          (U.map (ω.reconstructionEquivalence.unitIso.hom.app X)))).hom := by
    rw [FGComoduleCat.forget₂_semimoduleCat_map, ComoduleCat.forget₂_map, SemimoduleCat.hom_ofHom]
  rw [h, ← liftFiberIso_hom_app_hom, ← map_unitIso_comp_comoduleFiberIso]
  -- The source of the component of `fiberIsoCorestrict` is the value of the composite functor
  -- `E⁻¹ ⋙ U ⋙ E'`, equal to the target of the first map only by unfolding the composite. So the
  -- two composites are computed by terms, as `rw` does not match them.
  exact (FGComoduleCat.toLinearMap_comp _ _).trans <|
    (congrArg₂ (· ∘ₗ ·) hf hg).trans (SemimoduleCat.hom_comp _ _).symm

/-- On underlying vector spaces, the inverse components of `compToReconstructionComoduleIso` are
those of `α`. -/
@[simp]
theorem compToReconstructionComoduleIso_inv_app_toLinearMap (X : C) :
    ((ω.compToReconstructionComoduleIso U α).inv.app X).hom.toLinearMap = (α.inv.app X).hom :=
  -- `(forget₂ _ _).map f` has the underlying linear map `f.hom.toLinearMap`
  -- (`FGComoduleCat.forget₂_semimoduleCat_map` and `ComoduleCat.forget₂_map`), and the carrier of
  -- `ω'.toReconstructionComodule.obj (U.obj X)` is `ω'.obj (U.obj X)`.
  SemimoduleCat.inv_hom_eq_symm_toLinearMap
    ((forget₂ _ (SemimoduleCat.{u} K)).mapIso ((ω.compToReconstructionComoduleIso U α).app X))
    (f := (α.app X).toLinearEquiv)
    (ω.compToReconstructionComoduleIso_hom_app_toLinearMap U α X)

/-- **The value on matrix coefficients.** The map of Hopf algebras sends the coefficient of `ω X` at
`x` and `φ` to the coefficient of `ω' (U X)` at the vector and the functional that correspond to
them under `α`. -/
@[simp]
theorem reconstructionBialgHom_matrixCoefficient (X : C)
    (φ : Module.Dual K (ω.toReconstructionComodule.obj X))
    (x : ω.toReconstructionComodule.obj X) :
    ω.reconstructionBialgHom U α
        (Comodule.matrixCoefficient (C := ω.ReconstructionCoalgebra) φ x) =
      -- The type ascription selects the comodule attached to `U X`, whose carrier is `ω' (U X)`.
      (Comodule.matrixCoefficient (C := ω'.ReconstructionCoalgebra) :
        Module.Dual K (ω'.toReconstructionComodule.obj (U.obj X)) →
          ω'.toReconstructionComodule.obj (U.obj X) → ω'.ReconstructionCoalgebra)
        (φ ∘ₗ (α.hom.app X).hom) ((α.inv.app X).hom x) := by
  have hx : ((ω.compToReconstructionComoduleIso U α).hom.app X).hom.toLinearMap
      ((α.inv.app X).hom x) = x := by
    rw [compToReconstructionComoduleIso_hom_app_toLinearMap]
    -- The carrier of `ω.toReconstructionComodule.obj X` is `ω.obj X`.
    exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (α.inv_hom_id_app X)) x
  have h := Comodule.matrixCoefficient_map ((ω.compToReconstructionComoduleIso U α).hom.app X).hom
    φ ((α.inv.app X).hom x)
  rw [compToReconstructionComoduleIso_hom_app_toLinearMap] at h
  -- Corestriction does not change the carrier, so `φ` and `x` are also a functional and a vector of
  -- the corestricted comodule.
  refine ((ω.reconstructionBialgHom U α).toCoalgHom.matrixCoefficient_corestrict φ x).symm.trans
    (Eq.trans ?_ h)
  exact congrArg _ hx.symm

/-- `ω.reconstructionBialgHom U α` is the only map of bialgebras with the values of
`reconstructionBialgHom_matrixCoefficient` on matrix coefficients. -/
theorem eq_reconstructionBialgHom_iff
    (ψ : ω.ReconstructionCoalgebra →ₐc[K] ω'.ReconstructionCoalgebra) :
    ψ = ω.reconstructionBialgHom U α ↔
      ∀ (X : C) (φ : Module.Dual K (ω.toReconstructionComodule.obj X))
        (x : ω.toReconstructionComodule.obj X),
        ψ (Comodule.matrixCoefficient (C := ω.ReconstructionCoalgebra) φ x) =
          (Comodule.matrixCoefficient (C := ω'.ReconstructionCoalgebra) :
            Module.Dual K (ω'.toReconstructionComodule.obj (U.obj X)) →
              ω'.toReconstructionComodule.obj (U.obj X) → ω'.ReconstructionCoalgebra)
            (φ ∘ₗ (α.hom.app X).hom) ((α.inv.app X).hom x) := by
  refine ⟨fun h X φ x ↦ h ▸ ω.reconstructionBialgHom_matrixCoefficient U α X φ x, fun h ↦ ?_⟩
  have key : (ψ : ω.ReconstructionCoalgebra →ₗ[K] ω'.ReconstructionCoalgebra) =
      (ω.reconstructionBialgHom U α : ω.ReconstructionCoalgebra →ₗ[K] ω'.ReconstructionCoalgebra) :=
    reconstructionCoalgebra_linearMap_ext fun X φ x ↦
      (h X φ x).trans (ω.reconstructionBialgHom_matrixCoefficient U α X φ x).symm
  exact BialgHom.ext fun b ↦ LinearMap.congr_fun key b

/-- **Independence of the inverse equivalence.** Let `F` be a lax monoidal functor between finite
comodules with a monoidal comparison `e` of the forgetful functors. If `F` corresponds to `U` under
the reconstruction equivalences, compatibly with `e` and `α`, then the map of Hopf algebras of `U`
is that of `F`. In particular every quasi-inverse of the reconstruction equivalence of `ω` gives
the same map. -/
theorem reconstructionBialgHom_eq_bialgHomOfFunctor
    (F : FGComoduleCat.{u, u, u} K ω.ReconstructionCoalgebra ⥤
      FGComoduleCat.{u, u, u} K ω'.ReconstructionCoalgebra) [F.LaxMonoidal]
    (e : F ⋙ forget₂ _ (SemimoduleCat.{u} K) ≅ forget₂ _ (SemimoduleCat.{u} K))
    [NatTrans.IsMonoidal e.hom]
    (i : ω.toReconstructionComodule ⋙ F ⟶ U ⋙ ω'.toReconstructionComodule)
    (h : ∀ (X : C) (y : F.obj (ω.toReconstructionComodule.obj X)),
      (α.hom.app X).hom (i.app X y) = (e.hom.app (ω.toReconstructionComodule.obj X)).hom y) :
    ω.reconstructionBialgHom U α = Tannaka.bialgHomOfFunctor F e := by
  refine ((ω.eq_reconstructionBialgHom_iff U α _).2 fun X φ x ↦ ?_).symm
  obtain ⟨y, rfl⟩ := (Tannaka.fiberLinearEquiv F e _).surjective x
  rw [Tannaka.bialgHomOfFunctor_matrixCoefficient, LinearEquiv.symm_apply_apply]
  -- The carrier of `ω'.toReconstructionComodule.obj (U.obj X)` is `ω'.obj (U.obj X)`, so `α` acts
  -- on the values of `(i.app X).hom`, here and in the last step.
  have hy : (α.inv.app X).hom (Tannaka.fiberLinearEquiv F e _ y) = (i.app X).hom y := by
    rw [Tannaka.fiberLinearEquiv_apply]
    exact (congrArg _ (h X y).symm).trans
      (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (α.hom_inv_id_app X)) _)
  refine Eq.trans ?_ ((Comodule.matrixCoefficient_map (i.app X).hom _ y).symm.trans
    (congrArg _ hy.symm))
  exact congrArg (Comodule.matrixCoefficient (C := ω'.ReconstructionCoalgebra) · y)
    (LinearMap.ext fun z ↦ congrArg φ
      ((Tannaka.fiberLinearEquiv_apply F e _ z).trans (h X z).symm))

variable {ω U α} in
/-- The map of Hopf algebras is the same for two functors related by a natural transformation that
is compatible with the comparisons of fibre functors. Such a transformation is automatically an
isomorphism, since `ω'` is faithful and exact. -/
theorem reconstructionBialgHom_congr {U' : C ⥤ D} [U'.LaxMonoidal] {α' : U' ⋙ ω' ≅ ω}
    [NatTrans.IsMonoidal α'.hom] (i : U ⟶ U') (h : whiskerRight i ω' ≫ α'.hom = α.hom) :
    ω.reconstructionBialgHom U α = ω.reconstructionBialgHom U' α' := by
  refine (ω.eq_reconstructionBialgHom_iff U' α' _).2 fun X φ x ↦ ?_
  have hX : (α'.hom.app X).hom ∘ₗ (ω'.map (i.app X)).hom = (α.hom.app X).hom := by
    rw [← h, NatTrans.comp_app, whiskerRight_app, ModuleCat.hom_comp]
  have hinv : (ω'.map (i.app X)).hom ∘ₗ (α.inv.app X).hom = (α'.inv.app X).hom := by
    have h' : α.inv ≫ whiskerRight i ω' = α'.inv := by rw [Iso.inv_comp_eq, ← h]; simp
    rw [← h', NatTrans.comp_app, whiskerRight_app, ModuleCat.hom_comp]
  -- The carrier of `ω.toReconstructionComodule.obj X` is `ω.obj X`.
  have hx : (ω'.map (i.app X)).hom ((α.inv.app X).hom x) = (α'.inv.app X).hom x :=
    LinearMap.congr_fun hinv x
  rw [reconstructionBialgHom_matrixCoefficient, ← hX, ← hx]
  -- `ω'.toReconstructionComodule.map` acts as `ω'.map` on elements.
  exact (Comodule.matrixCoefficient_map (ω'.toReconstructionComodule.map (i.app X)).hom
    (φ ∘ₗ (α'.hom.app X).hom) ((α.inv.app X).hom x)).symm

/-- The identity functor, with the canonical comparison `ω.leftUnitor` of fibre functors, induces
the identity map. -/
@[simp]
theorem reconstructionBialgHom_id :
    ω.reconstructionBialgHom (𝟭 C) ω.leftUnitor = BialgHom.id K ω.ReconstructionCoalgebra :=
  ((ω.eq_reconstructionBialgHom_iff (𝟭 C) ω.leftUnitor _).2 fun _ _ _ ↦
    -- The components of the left unitor are identities.
    rfl).symm

section Comp

variable {E : Type v₃} [Category.{w₃} E] [EssentiallySmall.{u} E] [Abelian E]
  {ω'' : E ⥤ ModuleCat.{u} K} [ω''.Additive] [PreservesFiniteLimits ω'']
  [ω''.PreservesEpimorphisms] [∀ X, Module.Finite K (ω''.obj X)]
  [CategoryTheory.Linear K E] [ω''.Linear K] [ω''.Faithful]
  [MonoidalCategory E] [BraidedCategory E] [ω''.Braided] [LeftRigidCategory E]
  (V : D ⥤ E) [V.LaxMonoidal] (β : V ⋙ ω'' ≅ ω') [NatTrans.IsMonoidal β.hom]

/-- **The composition law.** The map of Hopf algebras of a composite functor is the composite of the
maps, in the same order; the homomorphisms of group schemes compose in the opposite order. -/
@[simp]
theorem reconstructionBialgHom_comp :
    ω.reconstructionBialgHom (U ⋙ V) (associator U V ω'' ≪≫ isoWhiskerLeft U β ≪≫ α) =
      (ω'.reconstructionBialgHom V β).comp (ω.reconstructionBialgHom U α) :=
  ((ω.eq_reconstructionBialgHom_iff _ _ _).2 fun X φ x ↦ by
    have h₁ : (associator U V ω'' ≪≫ isoWhiskerLeft U β ≪≫ α).hom.app X =
        β.hom.app (U.obj X) ≫ α.hom.app X := by simp
    have h₂ : (associator U V ω'' ≪≫ isoWhiskerLeft U β ≪≫ α).inv.app X =
        α.inv.app X ≫ β.inv.app (U.obj X) := by simp
    rw [h₁, h₂, BialgHom.comp_apply, reconstructionBialgHom_matrixCoefficient, ModuleCat.hom_comp,
      ModuleCat.hom_comp]
    -- The two sides differ by `LinearMap.comp_assoc` and `LinearMap.comp_apply`, which hold by
    -- definition. The carrier of `ω'.toReconstructionComodule.obj (U.obj X)` is `ω'.obj (U.obj X)`.
    exact ω'.reconstructionBialgHom_matrixCoefficient V β (U.obj X) _ _).symm

end Comp

/-- **The criterion for surjectivity.** The map of Hopf algebras induced by `U` is surjective
exactly when every object of `D` is a subquotient of `U X` for some object `X` of `C`. -/
theorem reconstructionBialgHom_surjective_iff :
    Function.Surjective (ω.reconstructionBialgHom U α) ↔
      ∀ Y : D, ∃ (X : C) (Z : D) (i : Z ⟶ U.obj X) (p : Z ⟶ Y), Mono i ∧ Epi p := by
  refine (CoalgHom.surjective_iff_forall_exists_mono_epi.{u, u, u, u}
    (ω.reconstructionBialgHom U α).toCoalgHom).trans ⟨fun h Y ↦ ?_, fun h M ↦ ?_⟩
  · obtain ⟨M, Z, i, p, hi, hp⟩ := h (ω'.toReconstructionComodule.obj Y)
    let e : (FGComoduleCat.corestrict (ω.reconstructionBialgHom U α).toCoalgHom).obj M ≅
        ω'.toReconstructionComodule.obj (U.obj (ω.toReconstructionComodule.objPreimage M)) :=
      (FGComoduleCat.corestrict _).mapIso (ω.toReconstructionComodule.objObjPreimageIso M).symm ≪≫
        ((ω.compToReconstructionComoduleIso U α).app _).symm
    let q := ω'.toReconstructionComodule.objObjPreimageIso Z
    refine ⟨_, _, ω'.toReconstructionComodule.preimage (q.hom ≫ i ≫ e.hom),
      ω'.toReconstructionComodule.preimage (q.hom ≫ p), ?_, ?_⟩
    · apply ω'.toReconstructionComodule.mono_of_mono_map
      rw [map_preimage]
      infer_instance
    · apply ω'.toReconstructionComodule.epi_of_epi_map
      rw [map_preimage]
      infer_instance
  · obtain ⟨X, Z, i, p, hi, hp⟩ := h (ω'.toReconstructionComodule.objPreimage M)
    exact ⟨ω.toReconstructionComodule.obj X, ω'.toReconstructionComodule.obj Z,
      ω'.toReconstructionComodule.map i ≫ ((ω.compToReconstructionComoduleIso U α).app X).hom,
      ω'.toReconstructionComodule.map p ≫ (ω'.toReconstructionComodule.objObjPreimageIso M).hom,
      inferInstance, inferInstance⟩

open AlgebraicGeometry in
/-- **The criterion for a closed immersion.** The homomorphism `Spec B' → Spec B` of affine group
schemes induced by `U` is a closed immersion exactly when every object of `D` is a subquotient of
`U X` for some object `X` of `C` (Deligne–Milne, Proposition 2.21(b)). -/
theorem isClosedImmersion_hopfSpec_map_reconstructionBialgHom_iff :
    IsClosedImmersion ((hopfSpec (CommRingCat.of K)).map
      (CommHopfAlgCat.ofHom (ω.reconstructionBialgHom U α)).op).hom.hom.left ↔
      ∀ Y : D, ∃ (X : C) (Z : D) (i : Z ⟶ U.obj X) (p : Z ⟶ Y), Mono i ∧ Epi p :=
  (TauCeti.CommHopfAlgCat.isClosedImmersion_hopfSpec_map_iff _).trans
    (ω.reconstructionBialgHom_surjective_iff U α)

end CategoryTheory.Functor
