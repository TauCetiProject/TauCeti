/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.Torsor.FiniteHom
public import TauCeti.AlgebraicGeometry.VectorBundle.ResolutionProperty.Basic
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor.AutSheaf
import TauCeti.CategoryTheory.Monoidal.Cartesian.Grp.RepresentableBy
import TauCeti.AlgebraicGeometry.RelativeSpec.SectionScheme

/-!
# The stabilizer of a torsor on a proper scheme over a field

For a torsor on a proper scheme over a field, the stabilizer on the base
field is the section scheme of its automorphism scheme. Yoneda gives it the
group law induced by composition of automorphisms.
-/

public section

open AlgebraicGeometry CategoryTheory Opposite
open TauCeti.AlgebraicGeometry
open scoped MonObj

universe u

namespace TauCeti.GroupScheme

variable {k : Type u} [Field k] {X : Scheme.{u}} {G : Grp (Over X)}

/-- The group-valued automorphism functor of a torsor over a fixed scheme
over a field. Over a test scheme it gives the equivariant automorphisms of
the torsor pulled back to the product with that test scheme. -/
noncomputable def stabilizerFunctor (f : X ⟶ Spec (.of k))
    (P : ((Scheme.fppfTopology.over X).torsorProperty G).FullSubcategory) :
    (Over (Spec (.of k)))ᵒᵖ ⥤ GrpCat.{u + 1} :=
  letI : (Scheme.fppfTopology.over X).WEqualsLocallyBijective (Type (u + 1)) :=
    GrothendieckTopology.wEqualsLocallyBijective_type_max.{0, u, u + 1} _
  (Over.pullback f).op ⋙ P.property.toTorsor.{u + 1}.autSheaf.obj

variable [X.HasResolutionProperty] (f : X ⟶ Spec (.of k)) [IsProper f]
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

/-- The automorphism functor of a torsor on a proper scheme over a field with
the resolution property is represented by an affine group scheme of finite
type over the field. The functor takes group values by composition. -/
theorem exists_representableBy_stabilizer
    (P : ((Scheme.fppfTopology.over X).torsorProperty G).FullSubcategory) :
    ∃ (H : Grp (Over (Spec (.of k)))) (_ : IsAffineHom H.X.hom) (_ : LocallyOfFiniteType H.X.hom),
      Nonempty (yonedaGrp.obj H ⋙ GrpCat.uliftFunctor.{u + 1, u} ≅ stabilizerFunctor f P) := by
  let J := Scheme.fppfTopology.over X
  let : J.WEqualsLocallyBijective (Type (u + 1)) :=
    GrothendieckTopology.wEqualsLocallyBijective_type_max.{0, u, u + 1} _
  let F := P.property.toTorsor.{u + 1}
  let Y := J.uliftYonedaMulActionSheaf.{u + 1} G P.obj.X
  let Z := F.contractedProductScheme P.obj.X
  have : LocallyOfFiniteType Z.hom := locallyOfFiniteType_contractedProductScheme P P
  obtain ⟨R, hA, hF, ⟨e⟩⟩ := Over.exists_affine_representableBy_sections_of_isProper f Z
  let K := (Over.pullback f).op
  let W := K ⋙ F.autSheaf.obj
  let eZ := Sheaf.Torsor.contractedProductSchemeRepresentableBy.{u + 1, u} F P.obj.X
  have hY : (Sheaf.Torsor.toMulActionSheaf _).obj F = Y :=
    P.property.toTorsor_toMulActionSheaf
  have eqF : F.isomSheaf F = F.contractedProduct Y := by
    rw [F.isomSheaf_eq_contractedProduct, hY]
  have hW : W ⋙ forget GrpCat.{u + 1} = K ⋙ (F.contractedProduct Y).obj :=
    congrArg (fun a : Sheaf J (Type (u + 1)) ↦ K ⋙ a.obj) eqF
  let r : (K ⋙ (F.contractedProduct Y).obj).RepresentableBy R :=
    { homEquiv := fun {_} ↦ e.homEquiv.trans eZ.homEquiv
      homEquiv_comp := fun g t ↦ by
        change eZ.homEquiv (e.homEquiv (g ≫ t)) = _
        rw [e.homEquiv_comp]
        exact eZ.homEquiv_comp ((Over.pullback f).map g) (e.homEquiv t) }
  let h : (W ⋙ forget GrpCat.{u + 1}).RepresentableBy R := r.ofIso (eqToIso hW.symm)
  let : GrpObj R := GrpObj.ofRepresentableBy R W h
  refine ⟨Grp.mk R, hA, hF, ⟨NatIso.ofComponents
    (fun T ↦ (MulEquiv.ulift.trans (h.homMulEquiv T.unop)).toGrpIso) ?_⟩⟩
  intro T T' g
  apply GrpCat.hom_ext
  apply MonoidHom.ext
  intro t
  change h.homMulEquiv T'.unop (g.unop ≫ t.down) =
    (W.map g).hom (h.homMulEquiv T.unop t.down)
  exact (h.homMulEquiv_apply (g.unop ≫ t.down)).trans
    ((h.homEquiv_comp g.unop t.down).trans
      (congrArg (W.map g).hom (h.homMulEquiv_apply t.down).symm))

end TauCeti.GroupScheme
