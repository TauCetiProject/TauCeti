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
`Scheme.pointSmallEtale`. The open neighbourhoods of the image point give the comparison
`Scheme.stalkToStrictLocalRing` from the Zariski stalk.

See [Stacks Project, Definition 59.33.2](https://stacks.math.columbia.edu/tag/03PS).
-/

public section

open CategoryTheory Limits Opposite TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme

variable {S : Scheme.{u}} {Ω : Type u} [Field Ω]

/-- The strict local ring at a geometric point `s : Spec Ω ⟶ S`, the colimit of the
rings of sections of its étale neighbourhoods. -/
noncomputable abbrev strictLocalRing (S : Scheme.{u}) [IsSepClosed Ω]
    (s : Spec (.of Ω) ⟶ S) : CommRingCat.{u} :=
  (pointSmallEtale s).presheafFiber.obj ((Etale.forget S ⋙ Over.forget S).op ⋙ Scheme.Γ)

/-- If the image of the unique point of `Spec Ω` lies in `U`, the canonical lift
to `U` is a morphism over `S`. -/
noncomputable abbrev _root_.TopologicalSpace.Opens.liftSpecOfMem (U : S.Opens)
    {s : Spec (.of Ω) ⟶ S} (hs : s default ∈ U) : Over.mk s ⟶ Over.mk U.ι :=
  let hr : Set.range s ⊆ Set.range U.ι := by
    rw [Opens.range_ι]
    rintro _ ⟨y, rfl⟩
    rw [Subsingleton.elim y default]
    exact hs
  Over.homMk (IsOpenImmersion.lift U.ι s hr) (IsOpenImmersion.lift_fac _ _ _)

variable [IsSepClosed Ω]

/-- The cocone with vertex `S.strictLocalRing s` whose legs are the étale germs
associated to the lifts of `s` to Zariski neighbourhoods of its image. -/
noncomputable abbrev strictLocalRingCocone (S : Scheme.{u}) (s : Spec (.of Ω) ⟶ S) :
    Cocone ((OpenNhds.inclusion (s default)).op ⋙ S.presheaf) :=
  let P := (Etale.forget S ⋙ Over.forget S).op ⋙ Scheme.Γ
  let F := S.opensToEtale
  let x := s default
  let I := OpenNhds.inclusion x
  let lift (U : OpenNhds x) : (pointSmallEtale s).fiber.obj (F.obj (I.obj U)) :=
    Opens.liftSpecOfMem (I.obj U) U.property
  let γ : S.presheaf ⟶ F.op ⋙ P := S.restrictFunctorΓ.inv
  { pt := S.strictLocalRing s
    ι :=
      { app := fun U => γ.app (I.op.obj U) ≫
          (pointSmallEtale s).toPresheafFiber (F.obj (I.obj U.unop)) (lift U.unop) P
        naturality := by
          intro U V i
          have hlift : (pointSmallEtale s).fiber.map (F.map (I.map i.unop)) (lift V.unop) =
              lift U.unop := by
            let W : S.Opens := I.obj U.unop
            let a : Over.mk s ⟶ Over.mk W.ι :=
              (pointSmallEtale s).fiber.map (F.map (I.map i.unop)) (lift V.unop)
            let b : Over.mk s ⟶ Over.mk W.ι := lift U.unop
            have hab : a = b := by
              ext1
              exact (cancel_mono W.ι).mp ((Over.w a).trans (Over.w b).symm)
            exact hab
          have hw :=
            (pointSmallEtale s).toPresheafFiber_w (F.map (I.map i.unop)) (lift V.unop) P
          have hγ : S.presheaf.map (I.op.map i) ≫ γ.app (I.op.obj V) =
              γ.app (I.op.obj U) ≫ P.map (F.map (I.map i.unop)).op :=
            γ.naturality (I.op.map i)
          rw [Functor.comp_map, Functor.const_obj_map]
          calc
            _ = γ.app (I.op.obj U) ≫
                (pointSmallEtale s).toPresheafFiber (F.obj (I.obj U.unop)) (lift U.unop) P := by
                  rw [← Category.assoc, hγ, Category.assoc, hw, hlift]
            _ = _ := (Category.comp_id _).symm } }

/-- The comparison from the Zariski stalk at the image of `s` to `S.strictLocalRing s` induced
by viewing each open neighbourhood of the image as an étale neighbourhood of `s`. -/
noncomputable def stalkToStrictLocalRing (S : Scheme.{u}) (s : Spec (.of Ω) ⟶ S) :
    S.presheaf.stalk (s default) ⟶ S.strictLocalRing s :=
  colimit.desc _ (S.strictLocalRingCocone s)

/-- After `stalkToStrictLocalRing`, a Zariski germ over `U` is the étale germ given by
the canonical lift of `s` to `U`. -/
@[reassoc (attr := simp)]
lemma stalkToStrictLocalRing_germ (S : Scheme.{u}) (s : Spec (.of Ω) ⟶ S)
    (U : S.Opens) (hs : s default ∈ U) :
    S.presheaf.germ U (s default) hs ≫ S.stalkToStrictLocalRing s =
      S.restrictFunctorΓ.inv.app (op U) ≫
        (pointSmallEtale s).toPresheafFiber (S.opensToEtale.obj U)
          (Opens.liftSpecOfMem U hs) ((Etale.forget S ⋙ Over.forget S).op ⋙ Scheme.Γ) := by
  let V : OpenNhds (s default) := ⟨U, hs⟩
  exact colimit.ι_desc (S.strictLocalRingCocone s) (op V)

end AlgebraicGeometry.Scheme
