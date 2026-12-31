/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.MonoidScheme.UniversalBundle
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
import TauCeti.AlgebraicGeometry.Rigidity.GroupScheme

/-!
# The Picard bidual homomorphism

The bidual map defined by switching the universal bundle preserves the unit. Relative
rigidity then identifies it as a homomorphism for proper flat geometrically integral
monoid schemes with the structure sheaf pushforward property and separated bidual.
The switched-family construction is the one in Milne, *Abelian Varieties*, I, Theorem 8.9.
-/

public section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
  Opposite TauCeti.AlgebraicGeometry TauCeti.GroupScheme

open scoped CategoryTheory.MonObj

namespace CategoryTheory.Functor.RepresentableBy

universe u

noncomputable section

variable {S : Scheme.{u}} {G P Q : Over S} [MonObj G]
  (hP : (rigidifiedPicardZeroFunctor G ⋙ forget CommGrpCat).RepresentableBy P)
  (hQ : letI := CommGrpObj.ofRepresentableBy P _ hP
    (rigidifiedPicardZeroFunctor P ⋙ forget CommGrpCat).RepresentableBy Q)

local notation "L" => hP.rigidifiedPicardZeroUniversalBundle

/-- On a test scheme, the underlying class of the bidual point is the corresponding
restriction of the switched universal line bundle. -/
theorem toLineBundleClass_homEquiv'_comp_rigidifiedPicardZeroBidualMap {T : Over S} (a : T ⟶ G) :
    letI := CommGrpObj.ofRepresentableBy P _ hP
    RigidifiedLineBundleClass.toLineBundleClass
        ((rigidifiedPicardZeroFunctorι P).app (op T)
          (hQ.homEquiv' (a ≫ hP.rigidifiedPicardZeroBidualMap hQ))) =
      LineBundleClass.pullback
        (baseChangeMap P.hom a ≫ (pullbackSymmetry G.hom P.hom).hom)
        (LineBundleClass.mk (L).lineBundle) := by
  let := CommGrpObj.ofRepresentableBy P _ hP
  let Lₛ := hP.universalRigidifiedLineBundleSwap (rigidifiedPicardZeroFunctorι G)
    L hP.mk_rigidifiedPicardZeroUniversalBundle
  have e : Lₛ.lineBundle =
      (InvertibleSheaf.pullback (pullbackSymmetry G.hom P.hom).hom).obj (L).lineBundle :=
    hP.universalRigidifiedLineBundleSwap_lineBundle (rigidifiedPicardZeroFunctorι G)
      L hP.mk_rigidifiedPicardZeroUniversalBundle
  rw [homEquiv'_comp_rigidifiedPicardZeroBidualMap, rigidifiedPicardZeroFunctor_map_mk,
    rigidifiedPicardZeroFunctorι_app_mk, RigidifiedLineBundleClass.toLineBundleClass_pullback,
    RigidifiedLineBundleClass.toLineBundleClass_mk]
  -- The map of classes uses the underlying map of the base change of `a`.
  change LineBundleClass.pullback (baseChangeMap P.hom a)
    (LineBundleClass.mk Lₛ.lineBundle) = _
  rw [e, ← LineBundleClass.pullback_mk, LineBundleClass.pullback_comp]

/-- Composing the bidual map with pullback along `f` classifies the switched universal
family pulled back along `f` in its parameter factor. -/
theorem toLineBundleClass_homEquiv'_comp_rigidifiedPicardZeroBidualMap_pullback
    {H D : Over S} [MonObj H]
    (hD : (rigidifiedPicardZeroFunctor H ⋙ forget CommGrpCat).RepresentableBy D)
    (f : H ⟶ P) :
    letI := CommGrpObj.ofRepresentableBy P _ hP
    ∀ [IsMonHom f],
    RigidifiedLineBundleClass.toLineBundleClass
        ((rigidifiedPicardZeroFunctorι H).app (op G)
          (hD.homEquiv' (hP.rigidifiedPicardZeroBidualMap hQ ≫
            hD.rigidifiedPicardZeroPullbackMap hQ f))) =
      LineBundleClass.pullback ((pullbackSymmetry G.hom H.hom).hom ≫ baseChangeMap G.hom f)
        (LineBundleClass.mk (L).lineBundle) := by
  let := CommGrpObj.ofRepresentableBy P _ hP
  intro hf
  rw [homEquiv'_comp_rigidifiedPicardZeroPullbackMap,
    Over.Hom.toLineBundleClass_rigidifiedPicardZeroFunctorPullback_app]
  have h := hP.toLineBundleClass_homEquiv'_comp_rigidifiedPicardZeroBidualMap hQ (𝟙 G)
  rw [Category.id_comp, baseChangeMap_id, Category.id_comp] at h
  rw [h, LineBundleClass.pullback_comp, pullbackLeftMap_comp_pullbackSymmetry_hom]

/-- The Picard bidual morphism classifies the trivial bundle at the identity. -/
@[reassoc (attr := simp)]
theorem one_comp_rigidifiedPicardZeroBidualMap :
    letI := CommGrpObj.ofRepresentableBy P _ hP
    letI := CommGrpObj.ofRepresentableBy Q _ hQ
    η[G] ≫ hP.rigidifiedPicardZeroBidualMap hQ = η[Q] := by
  let := CommGrpObj.ofRepresentableBy P _ hP
  let := CommGrpObj.ofRepresentableBy Q _ hQ
  apply hQ.homEquiv'.injective
  have hone : hQ.homEquiv' (η[Q]) = 1 := by
    -- Expose the represented unit as the inverse image of the unit class.
    change hQ.homEquiv' (hQ.homEquiv'.symm 1 : (𝟙_ (Over S)) ⟶ Q) = 1
    exact hQ.homEquiv'.apply_symm_apply 1
  rw [hone]
  apply toLineBundleClass_ι_injective P (𝟙_ (Over S))
  have hι := map_one ((rigidifiedPicardZeroFunctorι P).app (op (𝟙_ (Over S)))).hom
  calc
    _ = _ := toLineBundleClass_homEquiv'_comp_rigidifiedPicardZeroBidualMap hP hQ η[G]
    _ = 1 := ?_
    _ = _ := RigidifiedLineBundleClass.toLineBundleClass_one.symm.trans
      (congrArg RigidifiedLineBundleClass.toLineBundleClass hι).symm
  have haxis : baseChangeMap P.hom η[G] ≫ (pullbackSymmetry G.hom P.hom).hom =
      pullback.snd (𝟙_ (Over S)).hom P.hom ≫
        baseChangeSection G.hom η[G].left (η[G].w.trans Over.tensorUnit_hom) P := by
    apply pullback.hom_ext
    · simp
    · simp only [Category.assoc, pullbackSymmetry_hom_comp_snd, baseChangeMap_fst,
        baseChangeSection_snd]
      exact congrArg (fun t ↦ t ≫ η[G].left) (by
        simpa only [Over.tensorUnit_hom, Category.comp_id] using
          (pullback.condition (f := (𝟙_ (Over S)).hom) (g := P.hom)))
  rw [haxis, ← LineBundleClass.pullback_comp]
  simpa only [RigidifiedLineBundleClass.toLineBundleClass_mk, LineBundleClass.pullback_one] using
    congrArg (LineBundleClass.pullback (pullback.snd (𝟙_ (Over S)).hom P.hom))
      (RigidifiedLineBundleClass.lineBundleClassPullback_toLineBundleClass_eq_one
        (RigidifiedLineBundleClass.mk L))

/-- The bidual map is a homomorphism if `G` is proper, flat and geometrically integral over
`S`, the structure sheaf of `S` maps isomorphically to its pushforward from `G`, and `Q` is
separated over `S`. -/
theorem isMonHom_rigidifiedPicardZeroBidualMap [IsProper G.hom] [Flat G.hom]
    [GeometricallyIntegral G.hom] [IsSeparated Q.hom]
    (hG : ∀ V : S.affineOpens, IsIso (G.hom.app V)) :
    letI := CommGrpObj.ofRepresentableBy P _ hP
    letI := CommGrpObj.ofRepresentableBy Q _ hQ
    IsMonHom (hP.rigidifiedPicardZeroBidualMap hQ) := by
  let := CommGrpObj.ofRepresentableBy P _ hP
  let := CommGrpObj.ofRepresentableBy Q _ hQ
  exact isMonHom_of_one_hom_of_flat hG _ (hP.one_comp_rigidifiedPicardZeroBidualMap hQ)

/-- Over a field, the bidual morphism of a proper geometrically integral monoid scheme is a
homomorphism whenever the dual and bidual representatives are supplied. -/
theorem isMonHom_rigidifiedPicardZeroBidualMap_of_field {K : Type u} [Field K]
    {A B C : Over (Spec (.of K))} [MonObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
    (hB : (rigidifiedPicardZeroFunctor A ⋙ forget CommGrpCat).RepresentableBy B)
    (hC : letI := CommGrpObj.ofRepresentableBy B _ hB
      (rigidifiedPicardZeroFunctor B ⋙ forget CommGrpCat).RepresentableBy C) :
    letI := CommGrpObj.ofRepresentableBy B _ hB
    letI := CommGrpObj.ofRepresentableBy C _ hC
    IsMonHom (hB.rigidifiedPicardZeroBidualMap hC) := by
  let := CommGrpObj.ofRepresentableBy B _ hB
  let := CommGrpObj.ofRepresentableBy C _ hC
  exact isMonHom_of_one_hom _ (hB.one_comp_rigidifiedPicardZeroBidualMap hC)

end

end CategoryTheory.Functor.RepresentableBy
