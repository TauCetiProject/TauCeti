/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Sites.EtalePoint
public import Mathlib.Topology.Sheaves.Stalks
public import TauCeti.AlgebraicGeometry.Sites.Etale.Opens

/-!
# Strict local rings of schemes

`Scheme.strictLocalRing` is the fibre of the structure presheaf at
`Scheme.pointSmallEtale`. The open neighbourhoods of the image point give
`Scheme.stalkToEtaleFiber`, the comparison from the stalk of a restricted étale presheaf.
For the structure presheaf this yields `Scheme.stalkToStrictLocalRing`.

See [Stacks Project, Definition 59.33.2](https://stacks.math.columbia.edu/tag/03PS).
-/

public section

open CategoryTheory Limits Opposite TopologicalSpace

universe u w

namespace AlgebraicGeometry.Scheme

variable {S : Scheme.{u}} {Ω : Type u} [Field Ω]

/-- The strict local ring at a geometric point `s : Spec Ω ⟶ S`, the colimit of the
rings of sections of its étale neighbourhoods. -/
noncomputable abbrev strictLocalRing (S : Scheme.{u}) [IsSepClosed Ω]
    (s : Spec (.of Ω) ⟶ S) : CommRingCat.{u} :=
  (pointSmallEtale s).presheafFiber.obj ((Etale.forget S ⋙ Over.forget S).op ⋙ Scheme.Γ)

/-- If the image of the unique point of `Spec Ω` lies in `U`, the canonical lift
to `U` is a morphism over `S`. -/
noncomputable def Opens.liftSpecOfMem (U : S.Opens)
    {s : Spec (.of Ω) ⟶ S} (hs : s default ∈ U) : Over.mk s ⟶ Over.mk U.ι :=
  let hr : Set.range s ⊆ Set.range U.ι :=
    Set.range_subset_iff.mpr fun y =>
      (Opens.range_ι U).symm ▸ (Subsingleton.elim default y ▸ hs)
  Over.homMk (IsOpenImmersion.lift U.ι s hr) (IsOpenImmersion.lift_fac _ _ _)

/-- The underlying map of `liftSpecOfMem` followed by the open immersion is `s`. -/
@[reassoc (attr := simp)]
lemma Opens.liftSpecOfMem_left_ι (U : S.Opens) {s : Spec (.of Ω) ⟶ S}
    (hs : s default ∈ U) : (U.liftSpecOfMem hs).left ≫ U.ι = s :=
  Over.w (U.liftSpecOfMem hs)

/-- The lift of a field-valued point to an open is the unique morphism over `S`. -/
lemma Opens.eq_liftSpecOfMem (U : S.Opens) {s : Spec (.of Ω) ⟶ S}
    (hs : s default ∈ U) (f : Over.mk s ⟶ Over.mk U.ι) :
    f = U.liftSpecOfMem hs := by
  ext1
  exact (cancel_mono U.ι).mp ((Over.w f).trans (U.liftSpecOfMem_left_ι hs).symm)

variable [IsSepClosed Ω]

section

variable {C : Type w} [Category.{u} C] [HasColimitsOfSize.{u, u} C]

/-- The cocone from Zariski neighbourhoods to the fibre of an étale presheaf at a geometric
point, using the canonical lifts of that point to each open neighbourhood. -/
private noncomputable def stalkToEtaleFiberCocone (S : Scheme.{u}) (s : Spec (.of Ω) ⟶ S)
    (F : S.Etaleᵒᵖ ⥤ C) :
    Cocone ((OpenNhds.inclusion (s default)).op ⋙ (S.opensToEtale.op ⋙ F)) :=
  let E := S.opensToEtale
  let I := OpenNhds.inclusion (s default)
  let lift (U : OpenNhds (s default)) : (pointSmallEtale s).fiber.obj (E.obj (I.obj U)) :=
    Opens.liftSpecOfMem (I.obj U) U.property
  { pt := (pointSmallEtale s).presheafFiber.obj F
    ι :=
      { app := fun U =>
          (pointSmallEtale s).toPresheafFiber (E.obj (I.obj U.unop)) (lift U.unop) F
        naturality := by
          intro U V i
          have hlift : (pointSmallEtale s).fiber.map (E.map (I.map i.unop)) (lift V.unop) =
              lift U.unop :=
            Opens.eq_liftSpecOfMem (I.obj U.unop) U.unop.property _
          rw [Functor.comp_map, Functor.comp_map, Functor.const_obj_map]
          calc
            _ = (pointSmallEtale s).toPresheafFiber (E.obj (I.obj U.unop)) (lift U.unop) F := by
              rw [← hlift]
              exact (pointSmallEtale s).toPresheafFiber_w (E.map (I.map i.unop)) (lift V.unop) F
            _ = _ := (Category.comp_id _).symm } }

/-- The comparison from the stalk of the restriction of an étale presheaf to its geometric
point fibre. -/
noncomputable def stalkToEtaleFiber (S : Scheme.{u}) (s : Spec (.of Ω) ⟶ S)
    (F : S.Etaleᵒᵖ ⥤ C) :
    TopCat.Presheaf.stalk (S.opensToEtale.op ⋙ F) (s default) ⟶
      (pointSmallEtale s).presheafFiber.obj F :=
  colimit.desc _ (stalkToEtaleFiberCocone S s F)

/-- The comparison sends an open-neighbourhood germ to the corresponding étale germ. -/
@[reassoc (attr := simp)]
lemma germ_stalkToEtaleFiber (S : Scheme.{u}) (s : Spec (.of Ω) ⟶ S)
    (F : S.Etaleᵒᵖ ⥤ C) (U : S.Opens) (hs : s default ∈ U) :
    TopCat.Presheaf.germ (S.opensToEtale.op ⋙ F) U (s default) hs ≫ S.stalkToEtaleFiber s F =
      (pointSmallEtale s).toPresheafFiber (S.opensToEtale.obj U)
        (U.liftSpecOfMem hs) F := by
  let V : OpenNhds (s default) := ⟨U, hs⟩
  exact colimit.ι_desc (stalkToEtaleFiberCocone S s F) (op V)

end

/-- The comparison from the Zariski stalk at the image of `s` to `S.strictLocalRing s` induced
by viewing each open neighbourhood of the image as an étale neighbourhood of `s`. -/
noncomputable def stalkToStrictLocalRing (S : Scheme.{u}) (s : Spec (.of Ω) ⟶ S) :
    S.presheaf.stalk (s default) ⟶ S.strictLocalRing s :=
  (TopCat.Presheaf.stalkFunctor CommRingCat (s default)).map S.restrictFunctorΓ.inv ≫
    S.stalkToEtaleFiber s ((Etale.forget S ⋙ Over.forget S).op ⋙ Scheme.Γ)

/-- After `stalkToStrictLocalRing`, a Zariski germ over `U` is the étale germ given by
the canonical lift of `s` to `U`. -/
@[reassoc (attr := simp)]
lemma germ_stalkToStrictLocalRing (S : Scheme.{u}) (s : Spec (.of Ω) ⟶ S)
    (U : S.Opens) (hs : s default ∈ U) :
    S.presheaf.germ U (s default) hs ≫ S.stalkToStrictLocalRing s =
      S.restrictFunctorΓ.inv.app (op U) ≫
        (pointSmallEtale s).toPresheafFiber (S.opensToEtale.obj U)
          (U.liftSpecOfMem hs) ((Etale.forget S ⋙ Over.forget S).op ⋙ Scheme.Γ) := by
  let P := (Etale.forget S ⋙ Over.forget S).op ⋙ Scheme.Γ
  let γ : S.presheaf ⟶ S.opensToEtale.op ⋙ P := S.restrictFunctorΓ.inv
  calc
    _ = γ.app (op U) ≫
        TopCat.Presheaf.germ (S.opensToEtale.op ⋙ P) U (s default) hs ≫
          S.stalkToEtaleFiber s P :=
      TopCat.Presheaf.stalkFunctor_map_germ_assoc U (s default) hs γ _
    _ = _ := congrArg (γ.app (op U) ≫ ·) (S.germ_stalkToEtaleFiber s P U hs)

end AlgebraicGeometry.Scheme
