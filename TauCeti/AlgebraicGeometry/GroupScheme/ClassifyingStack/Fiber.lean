/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.ClassifyingStack
public import TauCeti.CategoryTheory.Bicategory.Functor.Pi
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Restrict
public import TauCeti.CategoryTheory.Monoidal.Cartesian.Mon
import TauCeti.CategoryTheory.Aut.Conjugation
import TauCeti.CategoryTheory.Equivalence.Conj

/-!
# The trivial torsor and the classes of torsors under an affine group scheme

Let `G` be a group scheme affine over a scheme `S`. The fibre over `W` of the stack
`TauCeti.GroupScheme.torsorPseudofunctor G` is the groupoid of fppf torsors under the base change
`G_W = G ×_S W`. This file describes its trivial object and its isomorphism classes.

Over every `W` there is the trivial torsor (`TauCeti.GroupScheme.torsorPseudofunctor.trivial`),
whose automorphism group is the group of sections of `G` over `W`
(`TauCeti.GroupScheme.torsorPseudofunctor.autTrivialMulEquiv`). Pullback along `a : W' ⟶ W` takes
the trivial torsor to the trivial torsor
(`TauCeti.GroupScheme.torsorPseudofunctor.mapTrivialIso`), and on automorphisms it restricts the
sections along `a`
(`TauCeti.GroupScheme.torsorPseudofunctor.autTrivialMulEquiv_autMulEquivOfIso_mapAut`).

Up to isomorphism, the torsors under `G_W` are classified by the first cohomology `H¹(W, G)` of the
sheaf of points of `G` on the slice over `W` of the big fppf site of `S`
(`TauCeti.GroupScheme.torsorPseudofunctor.torsorClass`), with the trivial torsor as base point. A
torsor is trivial if and only if the scheme underlying it has a section over `W`
(`TauCeti.GroupScheme.torsorPseudofunctor.nonempty_iso_trivial_iff_exists_section`), so the trivial
torsor is isomorphic to `G_W` acting on itself
(`TauCeti.GroupScheme.torsorPseudofunctor.trivialIsoRegular`). Pullback of torsors is
restriction of classes
(`TauCeti.GroupScheme.torsorPseudofunctor.torsorClass_map`).

## Main declarations

* `TauCeti.GroupScheme.torsorPseudofunctor.trivial`: the trivial torsor over `W`.
* `TauCeti.GroupScheme.torsorPseudofunctor.autTrivialMulEquiv`: its automorphism group is the group
  of sections of `G` over `W`.
* `TauCeti.GroupScheme.torsorPseudofunctor.mapTrivialIso`: its pullbacks are trivial, compatibly
  with composition (`TauCeti.GroupScheme.torsorPseudofunctor.isMapCompCompatible_mapTrivialIso`).
* `TauCeti.GroupScheme.torsorPseudofunctor.trivialPoint`: the trivial torsors over the schemes
  `Φ T`, for a functor `Φ` to schemes over `S`, as a point of the stack of torsors.
* `TauCeti.GroupScheme.torsorPseudofunctor.map_map_comp_mapTrivialIso_hom_eq_iff`,
  `TauCeti.GroupScheme.torsorPseudofunctor.map_map_asIso_hom_eq_iff`: comparison of pullbacks of
  its automorphisms, in terms of the corresponding sections of `G`.
* `TauCeti.GroupScheme.torsorPseudofunctor.torsorClass`: the class of a torsor in `H¹(W, G)`, which
  classifies torsors up to isomorphism
  (`TauCeti.GroupScheme.torsorPseudofunctor.torsorClass_eq_torsorClass_iff` and
  `TauCeti.GroupScheme.torsorPseudofunctor.torsorClass_surjective`).
* `TauCeti.GroupScheme.torsorPseudofunctor.nonempty_iso_trivial_iff_exists_section`: a torsor is
  trivial if and only if it has a section.
* `TauCeti.GroupScheme.torsorPseudofunctor.restrict_torsorClass_eq_one_iff_exists_lift`: the class
  of a torsor becomes trivial along `a : W' ⟶ W` if and only if `a` lifts to the torsor.

## References

* [Stacks Project, Lemma 78.24.1 (044X)](https://stacks.math.columbia.edu/tag/044X), for the stack
  of torsors under a group scheme.
-/

public section

open scoped CategoryTheory.Obj

open CategoryTheory Limits Opposite AlgebraicGeometry
open scoped MonObj

universe u

namespace TauCeti.GroupScheme.torsorPseudofunctor

variable {S : Scheme.{u}} (G : Grp (Over S)) [IsAffineHom G.X.hom]

/-- **The trivial torsor** under `G_W`, as an object of the fibre of `torsorPseudofunctor G` over
`W`: the torsor attached by `torsorOverEquivalence` to the trivial torsor under the sheaf of points
of `G` on the slice over `W`. -/
-- The body is exposed so that statements about the automorphisms of the trivial torsor, such as
-- `autTrivialMulEquiv_symm_apply_asIso_hom`, can name them as images of endomorphisms of the
-- trivial torsor of points.
@[expose]
noncomputable def trivial (W : Over S) : (torsorPseudofunctor G).obj (.mk (op W)) :=
  (torsorOverEquivalence.{u + 1} G W).functor.obj
    (Sheaf.Torsor.trivial (((Scheme.fppfTopology.over S).uliftYonedaGrp.{u + 1}.obj G).over W))

/-- The trivial torsor is the image of the trivial torsor of points under the fibre
equivalence. -/
lemma trivial_def (W : Over S) :
    trivial G W = (torsorOverEquivalence.{u + 1} G W).functor.obj
      (Sheaf.Torsor.trivial
        (((Scheme.fppfTopology.over S).uliftYonedaGrp.{u + 1}.obj G).over W)) :=
  (rfl)

/-- **The automorphisms of the trivial torsor** under `G_W` are the sections of `G` over `W`, that
is, the morphisms `W ⟶ G` of schemes over `S`. A section `s` acts by right multiplication with
`s⁻¹` (`autTrivialMulEquiv_symm_apply_asIso_hom`). -/
noncomputable def autTrivialMulEquiv (W : Over S) : Aut (trivial G W) ≃* (W ⟶ G.X) :=
  (((torsorOverEquivalence.{u + 1} G
      W).fullyFaithfulFunctor.autMulEquivOfFullyFaithful _).symm.trans
    (Aut.unitsEndEquivAut _).symm).trans <|
  (Units.mapEquiv (Sheaf.Torsor.trivialOverEndEquiv _ _)).trans <|
  toUnits.symm.trans (GrothendieckTopology.uliftYonedaGrpObjEquiv G _)

/-- The automorphism of the trivial torsor given by a section `s` of `G` is the image under the
fibre equivalence of the endomorphism of the trivial torsor of points given by `s`, which is right
multiplication with `s⁻¹` (`Sheaf.Torsor.trivialOverEndEquiv_symm_apply_asHom_hom_hom_app`). -/
lemma autTrivialMulEquiv_symm_apply_asIso_hom (W : Over S) (s : W ⟶ G.X) :
    ((autTrivialMulEquiv G W).symm s).asIso.hom =
      (torsorOverEquivalence.{u + 1} G W).functor.map
        ((Sheaf.Torsor.trivialOverEndEquiv _ _).symm
          ((GrothendieckTopology.uliftYonedaGrpObjEquiv G _).symm s)).asHom :=
  (rfl)

variable {W W' : Over S}

/-- **Pullback of the trivial torsor.** The pullback along `a : W' ⟶ W` of the trivial torsor under
`G_W` is the trivial torsor under `G_{W'}`: the restriction of the trivial torsor of points is the
trivial torsor of points (`Sheaf.Torsor.restrictTrivialIso`). -/
noncomputable def mapTrivialIso (a : W' ⟶ W) :
    ((torsorPseudofunctor G).map a.op.toLoc).toFunctor.obj (trivial G W) ≅ trivial G W' :=
  -- By definition, pullback along `a` is `E.inverse ⋙ Sheaf.Torsor.overMapPullback a ⋙ E'.functor`
  -- for the fibre equivalences `E` over `W` and `E'` over `W'`
  -- (`torsorPseudofunctor_map_toFunctor` and `Sheaf.torsorPseudofunctor_map_toFunctor`), and the
  -- trivial torsors are images under `E.functor` and `E'.functor` (`trivial_def`). Restricting the
  -- sheaf of points on the slice over `W` along `Over.map a` gives that on the slice over `W'`, so
  -- `restrictTrivialIso` ends in the trivial torsor of points over `W'`.
  (torsorOverEquivalence.{u + 1} G W').functor.mapIso
    ((Sheaf.Torsor.overMapPullback a).mapIso
        ((torsorOverEquivalence.{u + 1} G W).unitIso.app _).symm ≪≫
      Sheaf.Torsor.restrictTrivialIso ((Scheme.fppfTopology.over S).over W') (Over.map a)
        (((Scheme.fppfTopology.over S).uliftYonedaGrp.{u + 1}.obj G).over W))

/-- The identification `mapTrivialIso` is the image under the fibre equivalence over `W'` of the
restriction of the inverse unit of the fibre equivalence over `W`, followed by the identification
`Sheaf.Torsor.restrictTrivialIso` of the restriction of the trivial torsor of points. -/
lemma mapTrivialIso_def (a : W' ⟶ W) :
    mapTrivialIso G a = (torsorOverEquivalence.{u + 1} G W').functor.mapIso
      ((Sheaf.Torsor.overMapPullback a).mapIso
          ((torsorOverEquivalence.{u + 1} G W).unitIso.app _).symm ≪≫
        Sheaf.Torsor.restrictTrivialIso ((Scheme.fppfTopology.over S).over W') (Over.map a)
          (((Scheme.fppfTopology.over S).uliftYonedaGrp.{u + 1}.obj G).over W)) :=
  (rfl)

/-- **Pullback of the trivial torsor along a composite.** The identifications `mapTrivialIso` are
compatible with the composition isomorphisms of `torsorPseudofunctor G`. -/
theorem isMapCompCompatible_mapTrivialIso :
    Stack.terminal.IsMapCompCompatible (K := torsorPseudofunctor G) (trivial G)
      (mapTrivialIso G) :=
  -- By definition, `torsorPseudofunctor G` is the transport along the equivalences
  -- `torsorOverEquivalence`, and `trivial` and `mapTrivialIso` are the objects and isomorphisms of
  -- the general statement.
  Sheaf.isMapCompCompatible_torsorPseudofunctor_transport
    (G := (Scheme.fppfTopology.over S).uliftYonedaGrp.{u + 1}.obj G)
    fun T ↦ torsorOverEquivalence.{u + 1} G T

/-- **Pullback of automorphisms of the trivial torsor.** Under pullback along `a : W' ⟶ W`, with the
pullback of the trivial torsor identified with the trivial torsor by `mapTrivialIso`, the
automorphism given by a section `s` of `G` over `W` becomes the automorphism given by its
restriction `a ≫ s` to `W'`. -/
theorem autTrivialMulEquiv_autMulEquivOfIso_mapAut (a : W' ⟶ W) (φ : Aut (trivial G W)) :
    autTrivialMulEquiv G W' (Aut.autMulEquivOfIso (mapTrivialIso G a) (Functor.mapAut _ _ φ)) =
      a ≫ autTrivialMulEquiv G W φ := by
  obtain ⟨s, rfl⟩ := (autTrivialMulEquiv G W).symm.surjective φ
  rw [MulEquiv.apply_symm_apply, ← MulEquiv.eq_symm_apply]
  ext1
  apply Iso.ext
  -- Restricting the section `s` of the sheaf of points of `G` is precomposition.
  have hs : (GrothendieckTopology.uliftYonedaGrpObjEquiv G (op W')).symm (a ≫ s) =
      ((Scheme.fppfTopology.over S).uliftYonedaGrp.{u + 1}.obj G).obj.map a.op
        ((GrothendieckTopology.uliftYonedaGrpObjEquiv G (op W)).symm s) :=
    (MulEquiv.symm_apply_eq _).2 (by
      rw [GrothendieckTopology.uliftYonedaGrpObjEquiv_map, MulEquiv.apply_symm_apply]
      rfl)
  rw [autTrivialMulEquiv_symm_apply_asIso_hom, hs,
    ← Sheaf.Torsor.overMapPullback_map_trivialOverEndEquiv_symm, Aut.autMulEquivOfIso_apply_asIso,
    Functor.mapAut_apply_asIso, Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, mapTrivialIso_def]
  -- Pullback is, by definition, `E.inverse ⋙ R ⋙ E'.functor` for the fibre equivalences `E` over
  -- `W` and `E'` over `W'` and the restriction `R` of torsors of points
  -- (`torsorPseudofunctor_map_toFunctor`), and the automorphism given by `s` is `E.functor.map ψ`
  -- for the endomorphism `ψ` of the trivial torsor of points
  -- (`autTrivialMulEquiv_symm_apply_asIso_hom`).
  exact Equivalence.inverse_comp_comp_functor_map_conj _ _ _ _ _ _

/-- **Pullback of automorphisms, as a criterion.** Let `φ` and `ψ` be automorphisms of the trivial
torsors over `W` and `W'`. The pullback of `φ` along `a : W' ⟶ W` corresponds to `ψ` under
`mapTrivialIso` if and only if the section of `G` given by `ψ` is the restriction along `a` of the
section given by `φ`. -/
theorem map_map_comp_mapTrivialIso_hom_eq_iff (a : W' ⟶ W) (φ : Aut (trivial G W))
    (ψ : Aut (trivial G W')) :
    ((torsorPseudofunctor G).map a.op.toLoc).toFunctor.map φ.asIso.hom ≫ (mapTrivialIso G a).hom =
        (mapTrivialIso G a).hom ≫ ψ.asIso.hom ↔
      a ≫ autTrivialMulEquiv G W φ = autTrivialMulEquiv G W' ψ := by
  rw [← autTrivialMulEquiv_autMulEquivOfIso_mapAut, EmbeddingLike.apply_eq_iff_eq,
    Aut.autMulEquivOfIso_eq_iff, Functor.mapAut_apply_asIso, Functor.mapIso_hom]

/-- The pullbacks along `a : W' ⟶ W` of two automorphisms of the trivial torsor over `W` agree if
and only if the sections of `G` that they correspond to have the same restriction along `a`. -/
theorem map_map_asIso_hom_eq_iff (a : W' ⟶ W) (φ ψ : Aut (trivial G W)) :
    ((torsorPseudofunctor G).map a.op.toLoc).toFunctor.map φ.asIso.hom =
        ((torsorPseudofunctor G).map a.op.toLoc).toFunctor.map ψ.asIso.hom ↔
      a ≫ autTrivialMulEquiv G W φ = a ≫ autTrivialMulEquiv G W ψ := by
  rw [← autTrivialMulEquiv_autMulEquivOfIso_mapAut, ← autTrivialMulEquiv_autMulEquivOfIso_mapAut,
    EmbeddingLike.apply_eq_iff_eq, EmbeddingLike.apply_eq_iff_eq, Aut.ext_iff, Iso.ext_iff,
    Functor.mapAut_apply_asIso, Functor.mapAut_apply_asIso, Functor.mapIso_hom, Functor.mapIso_hom]

/-! ### The trivial torsor as a point of the stack -/

section Point

universe v w

open scoped Pseudofunctor.StrongTrans

variable {C : Type w} [Category.{v} C] {Φ Ψ : C ⥤ Over S}

variable (Φ) in
-- Exposed so that the components of `trivialPointIso` can be stated.
/-- **The trivial torsors as a point of the stack of torsors.** For a functor `Φ : C ⥤ Over S`, the
trivial torsors over the schemes `Φ T` form a point of the pullback along `Φ` of the stack of
torsors under `G`. -/
@[expose]
noncomputable def trivialPoint :
    Stack.terminal.{u + 1, u} (C := C) ⟶ Φ.op.toPseudofunctor.comp (torsorPseudofunctor G) :=
  Stack.terminal.pointComp Φ (isMapCompCompatible_mapTrivialIso G)

/-- Over `T`, the point `trivialPoint G Φ` is the trivial torsor over `Φ T`. -/
@[simp]
lemma trivialPoint_app_toFunctor (T : LocallyDiscrete Cᵒᵖ) :
    ((trivialPoint G Φ).app T).toFunctor =
      (Functor.const _).obj (trivial G (Φ.obj T.as.unop)) :=
  Stack.terminal.pointComp_app_toFunctor _ _ T

/-- The naturality isomorphisms of `trivialPoint G Φ` are the inverses of the identifications
`mapTrivialIso` of the pullbacks of trivial torsors. -/
@[simp]
lemma trivialPoint_naturality_hom_app {T T' : LocallyDiscrete Cᵒᵖ} (g : T ⟶ T')
    (z : (Stack.terminal.{u + 1, u} (C := C)).obj T) :
    ((trivialPoint G Φ).naturality g).hom.toNatTrans.app z =
      (mapTrivialIso G (Φ.map g.as.unop)).inv :=
  Stack.terminal.pointComp_naturality_hom_app _ _ g z

/-- The inverses of the naturality isomorphisms of `trivialPoint G Φ` are the identifications
`mapTrivialIso` of the pullbacks of trivial torsors. -/
@[simp]
lemma trivialPoint_naturality_inv_app {T T' : LocallyDiscrete Cᵒᵖ} (g : T ⟶ T')
    (z : (Stack.terminal.{u + 1, u} (C := C)).obj T) :
    ((trivialPoint G Φ).naturality g).inv.toNatTrans.app z =
      (mapTrivialIso G (Φ.map g.as.unop)).hom :=
  Stack.terminal.pointComp_naturality_inv_app _ _ g z

/-- **Pullback of the trivial torsors along a natural transformation** `α : Ψ ⟶ Φ`: the pullbacks
along the morphisms `α T` of the trivial torsors over the schemes `Φ T` are the trivial torsors over
the schemes `Ψ T`. -/
noncomputable def trivialPointIso (α : Ψ ⟶ Φ) :
    trivialPoint G Φ ≫ (torsorPseudofunctor G).mapNatTrans (NatTrans.op α) ≅ trivialPoint G Ψ :=
  Stack.terminal.pointCompIso _ α

/-- The components of `trivialPointIso` are the identifications `mapTrivialIso`. -/
@[simp]
lemma trivialPointIso_hom_as_app_toNatTrans_app (α : Ψ ⟶ Φ) (T : LocallyDiscrete Cᵒᵖ)
    (z : (Stack.terminal.{u + 1, u} (C := C)).obj T) :
    ((trivialPointIso G α).hom.as.app T).toNatTrans.app z =
      (mapTrivialIso G (α.app T.as.unop)).hom := (rfl)

/-- The components of the inverse of `trivialPointIso` are the inverses of the identifications
`mapTrivialIso`. -/
@[simp]
lemma trivialPointIso_inv_as_app_toNatTrans_app (α : Ψ ⟶ Φ) (T : LocallyDiscrete Cᵒᵖ)
    (z : (Stack.terminal.{u + 1, u} (C := C)).obj T) :
    ((trivialPointIso G α).inv.as.app T).toNatTrans.app z =
      (mapTrivialIso G (α.app T.as.unop)).inv := (rfl)

end Point

/-! ### Classification by nonabelian cohomology -/

/-- **The class of a torsor** under `G_W` in the first cohomology `H¹(W, G)` of the sheaf of points
of `G` on the slice over `W` of the big fppf site of `S`: the class of its torsor of points. It
classifies torsors up to isomorphism (`torsorClass_eq_torsorClass_iff` and
`torsorClass_surjective`), and the trivial torsor has the trivial class (`torsorClass_trivial`). -/
noncomputable def torsorClass (P : (torsorPseudofunctor G).obj (.mk (op W))) :
    Sheaf.NonabelianH1 (((Scheme.fppfTopology.over S).uliftYonedaGrp.{u + 1}.obj G).over W) :=
  Sheaf.NonabelianH1.mk ((torsorOverEquivalence.{u + 1} G W).inverse.obj P)

/-- The class of a torsor is the class of its torsor of points. -/
lemma torsorClass_def (P : (torsorPseudofunctor G).obj (.mk (op W))) :
    torsorClass G P =
      Sheaf.NonabelianH1.mk ((torsorOverEquivalence.{u + 1} G W).inverse.obj P) :=
  (rfl)

/-- The class of the torsor attached by the fibre equivalence to a torsor `P` under the sheaf of
points of `G` is the class of `P`. -/
@[simp]
lemma torsorClass_torsorOverEquivalence_functor_obj
    (P : Sheaf.Torsor (((Scheme.fppfTopology.over S).uliftYonedaGrp.{u + 1}.obj G).over W)) :
    torsorClass G ((torsorOverEquivalence.{u + 1} G W).functor.obj P) =
      Sheaf.NonabelianH1.mk P :=
  (torsorClass_def G _).trans <| Sheaf.NonabelianH1.mk_eq_mk_iff.2
    ⟨((torsorOverEquivalence.{u + 1} G W).unitIso.app P).symm⟩

/-- **Isomorphism classes of torsors are cohomology classes.** Two torsors under `G_W` have the same
class in `H¹(W, G)` if and only if they are isomorphic. -/
theorem torsorClass_eq_torsorClass_iff {P Q : (torsorPseudofunctor G).obj (.mk (op W))} :
    torsorClass G P = torsorClass G Q ↔ Nonempty (P ≅ Q) := by
  rw [torsorClass_def, torsorClass_def, Sheaf.NonabelianH1.mk_eq_mk_iff]
  exact ⟨fun ⟨e⟩ ↦ ⟨(torsorOverEquivalence.{u + 1} G W).inverse.preimageIso e⟩,
    fun ⟨e⟩ ↦ ⟨(torsorOverEquivalence.{u + 1} G W).inverse.mapIso e⟩⟩

variable (W) in
/-- **Every class in `H¹(W, G)` is the class of a torsor under `G_W`.** -/
theorem torsorClass_surjective : Function.Surjective (torsorClass G (W := W)) := by
  intro x
  obtain ⟨P, rfl⟩ := Sheaf.NonabelianH1.mk_surjective x
  exact ⟨_, torsorClass_torsorOverEquivalence_functor_obj G P⟩

variable (W) in
/-- The trivial torsor has the trivial class, the base point of `H¹(W, G)`. -/
@[simp]
theorem torsorClass_trivial : torsorClass G (trivial G W) = 1 := by
  rw [trivial_def, torsorClass_torsorOverEquivalence_functor_obj, Sheaf.NonabelianH1.mk_trivial]

/-- A torsor under `G_W` is trivial if and only if its class in `H¹(W, G)` is trivial. -/
theorem torsorClass_eq_one_iff (P : (torsorPseudofunctor G).obj (.mk (op W))) :
    torsorClass G P = 1 ↔ Nonempty (P ≅ trivial G W) := by
  rw [← torsorClass_trivial G W, torsorClass_eq_torsorClass_iff]

/-- **Section criterion for triviality after pullback.** The class of a torsor `P` under `G_W`
becomes trivial in `H¹(W', G)` along `a : W' ⟶ W` if and only if `a` lifts to the scheme underlying
`P`. For `a = 𝟙 W` this is `torsorClass_eq_one_iff_exists_section`. -/
theorem restrict_torsorClass_eq_one_iff_exists_lift (a : W' ⟶ W)
    (P : (torsorPseudofunctor G).obj (.mk (op W))) :
    Sheaf.NonabelianH1.restrict ((Scheme.fppfTopology.over S).over W') (Over.map a)
        (torsorClass G P) = 1 ↔
      ∃ s : W'.left ⟶ P.obj.X.left, s ≫ P.obj.X.hom = a.left := by
  rw [torsorClass_def, Sheaf.NonabelianH1.restrict_mk, Sheaf.NonabelianH1.mk_eq_one_iff]
  let E := torsorOverEquivalence.{u + 1} G W
  let Q := E.inverse.obj P
  let F := (Scheme.fppfTopology.over W.left).toTorsorFunctor.{u + 1}
    ((Over.pullback W.hom).mapGrp.obj G)
  -- The torsor of points of `P` is the torsor `Q` of the slice over `W`, restricted to the big
  -- site of `W`.
  let c : F.obj P ≅ (torsorOverPointsEquivalence.{u + 1} G W).functor.obj Q :=
    F.mapIso (E.counitIso.app P).symm ≪≫ (torsorOverEquivalenceFunctorCompIso.{u + 1} G W).app Q
  let b : (Over.map a).obj (Over.mk (𝟙 W')) ≅ W.iteratedSliceEquiv.inverse.obj (Over.mk a.left) :=
    Over.isoMk (Over.isoMk (Iso.refl _))
  -- So a section of `Q` over `a` is a morphism over `W` from `a.left` to the scheme underlying `P`,
  -- and a global section of the restriction of `Q` is its value at the terminal object `𝟙 W'`.
  constructor
  · rintro ⟨s, -⟩
    let t := P.property.toTorsorSectionEquiv (op (Over.mk a.left))
      (c.inv.hom.hom.app _ (Q.sheaf.obj.map b.inv.op (s (op (Over.mk (𝟙 W'))))))
    exact ⟨t.left, Over.w t⟩
  · rintro ⟨s, hs⟩
    let t := Q.sheaf.obj.map b.hom.op (c.hom.hom.hom.app _
      ((P.property.toTorsorSectionEquiv (op (Over.mk a.left))).symm (Over.homMk s hs)))
    exact Functor.nonempty_sections_of_isInitial (Q.restrict _ (Over.map a)).sheaf.obj
      (initialOpOfTerminal Over.mkIdTerminal) t

/-- A torsor under `G_W` has the trivial class in `H¹(W, G)` if and only if the scheme underlying
it has a section over `W`. -/
theorem torsorClass_eq_one_iff_exists_section (P : (torsorPseudofunctor G).obj (.mk (op W))) :
    torsorClass G P = 1 ↔ ∃ s : W.left ⟶ P.obj.X.left, s ≫ P.obj.X.hom = 𝟙 W.left :=
  -- The sheaf of points on the slice over `W` and its restriction along `𝟙 W` agree by definition,
  -- hence so do the trivial classes; and `(𝟙 W).left` is `𝟙 W.left` by definition (`Over.id_left`).
  (Eq.congr_left (Sheaf.NonabelianH1.restrict_overMap_id (Scheme.fppfTopology.over S) _ W
    (torsorClass G P))).symm.trans (restrict_torsorClass_eq_one_iff_exists_lift G (𝟙 W) P)

/-- **Section criterion for triviality.** A torsor `P` under `G_W` is isomorphic to the trivial
torsor if and only if the scheme underlying `P` has a section over `W` (Stacks, Lemma 21.4.2
(03AI)). -/
theorem nonempty_iso_trivial_iff_exists_section (P : (torsorPseudofunctor G).obj (.mk (op W))) :
    Nonempty (P ≅ trivial G W) ↔ ∃ s : W.left ⟶ P.obj.X.left, s ≫ P.obj.X.hom = 𝟙 W.left :=
  (torsorClass_eq_one_iff G P).symm.trans (torsorClass_eq_one_iff_exists_section G P)

variable (W) in
/-- **`G_W` acting on itself**, by left multiplication, as an object of the fibre of
`torsorPseudofunctor G` over `W`: it is a torsor by `GrothendieckTopology.isTorsor_self`. It is
isomorphic to the trivial torsor (`trivialIsoRegular`). -/
-- Expose the underlying scheme to evaluate the conjugated automorphisms on points.
@[expose]
noncomputable def regular : (torsorPseudofunctor G).obj (.mk (op W)) :=
  ⟨Mod.regular ((Over.pullback W.hom).mapGrp.obj G).X,
    (Scheme.fppfTopology.over W.left).isTorsor_self _⟩

variable (W) in
/-- The scheme with `G_W`-action underlying `regular G W` is `G_W` acting on itself. -/
@[simp]
theorem regular_obj :
    (regular G W).obj = Mod.regular ((Over.pullback W.hom).mapGrp.obj G).X :=
  (rfl)

section Regular

attribute [local instance] ModObj.regular

open GrothendieckTopology

variable (T : Over S)

-- On the big site of T the regular sheaf torsor maps to the points of the regular
-- geometric torsor by transposing each section along the pullback adjunction.
private noncomputable def regularTorsorPointsHom :
    (torsorOverPointsEquivalence.{u + 1} G T).functor.obj
        (Sheaf.Torsor.trivial
          (((Scheme.fppfTopology.over S).uliftYonedaGrp.{u + 1}.obj G).over T)) ⟶
      IsTorsor.toTorsor ((Scheme.fppfTopology.over T.left).isTorsor_self
        ((Over.pullback T.hom).mapGrp.obj G)) := by
  let e := uliftYonedaGrpOverIso.{u + 1} G T
  let H := (Over.pullback T.hom).mapGrp.obj G
  let h := (Scheme.fppfTopology.over T.left).isTorsor_self H
  refine ⟨ObjectProperty.homMk
    { app W := ↾fun x ↦ (h.toTorsorSectionEquiv W).symm
        (uliftYonedaGrpObjEquiv H W (e.hom.hom.app W x))
      naturality W W' f := ?_ }, ?_⟩
  · ext x
    -- Restriction of the regular torsor uses the restriction map of e's source.
    exact (congrArg (h.toTorsorSectionEquiv W').symm
      ((congrArg (uliftYonedaGrpObjEquiv H W') (e.hom.hom.naturality_apply f x)).trans
        (uliftYonedaGrpObjEquiv_map H f _))).trans (h.toTorsorSectionEquiv_symm_map f _).symm
  · intro W g x
    apply (h.toTorsorSectionEquiv W).injective
    -- The action on the restricted torsor is left multiplication through e.inv.
    let R := (T.iteratedSliceBackward.sheafPushforwardContinuous GrpCat.{u + 1}
      (Scheme.fppfTopology.over T.left) ((Scheme.fppfTopology.over S).over T)).obj
        (((Scheme.fppfTopology.over S).uliftYonedaGrp.{u + 1}.obj G).over T)
    let x' : R.obj.obj W := x
    change h.toTorsorSectionEquiv W ((h.toTorsorSectionEquiv W).symm
      (uliftYonedaGrpObjEquiv H W (e.hom.hom.app W (e.inv.hom.app W g * x')))) = _
    have hg : e.hom.hom.app W (e.inv.hom.app W g) = g :=
      congrArg (fun φ ↦ (φ.hom.app W).hom g) e.inv_hom_id
    rw [Equiv.apply_symm_apply, map_mul, hg, map_mul, IsTorsor.toTorsorSectionEquiv_smul]
    -- The regular module action on points is multiplication.
    exact congrArg (uliftYonedaGrpObjEquiv H W g * ·) (Equiv.apply_symm_apply _ _).symm

omit [IsAffineHom G.X.hom] in
private lemma regularTorsorPointsHom_apply {W : Over T.left}
    (v : ((Scheme.fppfTopology.over S).uliftYonedaGrp.{u + 1}.obj G).obj.obj
      (op (T.iteratedSliceBackward.obj W).left)) :
    ((Scheme.fppfTopology.over T.left).isTorsor_self
      ((Over.pullback T.hom).mapGrp.obj G)).toTorsorSectionEquiv (op W)
      ((regularTorsorPointsHom G T).hom.hom.app (op W) v) =
        (Over.mapPullbackAdj T.hom).homMulEquivOfMonObj W G.X (uliftYonedaGrpObjEquiv G _ v) := by
  -- Unfolding regularTorsorPointsHom gives the inverse section equivalence
  -- applied to the point obtained from uliftYonedaGrpOverIso. The left side is a point of
  -- ((Over.pullback T.hom).mapGrp.obj G).X and the right side one of (Over.pullback T.hom).obj G.X.
  -- These objects and their group structures agree by definition (`Functor.mapGrp_obj_X`,
  -- `Functor.mapGrp_obj_grp_mul`).
  refine (Equiv.apply_symm_apply _ _).trans ?_
  rw [uliftYonedaGrpObjEquiv_uliftYonedaGrpOverIso_hom, Adjunction.homMulEquivOfMonObj_apply]

/-- The trivial torsor is the pullback group scheme acting on itself by left multiplication.
The isomorphism is induced by the base change identification on points. -/
noncomputable def trivialIsoRegular :
    trivial G T ≅ regular G T :=
  let i := @asIso _ _ _ _ (regularTorsorPointsHom G T) (IsGroupoid.all_isIso _)
  ((Scheme.fppfTopology.over T.left).fullyFaithfulToTorsorFunctor
    ((Over.pullback T.hom).mapGrp.obj G)).preimageIso
    ((torsorOverEquivalenceFunctorCompIso G T).app _ ≪≫ i)

private lemma mapIso_trivialIsoRegular :
    ((Scheme.fppfTopology.over T.left).toTorsorFunctor.{u + 1}
      ((Over.pullback T.hom).mapGrp.obj G)).mapIso (trivialIsoRegular G T) =
        (torsorOverEquivalenceFunctorCompIso G T).app
          (Sheaf.Torsor.trivial
            (((Scheme.fppfTopology.over S).uliftYonedaGrp.{u + 1}.obj G).over T)) ≪≫
          @asIso _ _ _ _ (regularTorsorPointsHom G T) (IsGroupoid.all_isIso _) := by
  -- The inverse of isoEquiv is the preimageIso defining trivialIsoRegular.
  exact ((Scheme.fppfTopology.over T.left).fullyFaithfulToTorsorFunctor
    ((Over.pullback T.hom).mapGrp.obj G)).isoEquiv.apply_symm_apply _

/-- On sections over `W`, the trivialization sends a point of `G` to its transpose
under the pullback adjunction for `T.hom`. -/
lemma trivialIsoRegular_hom_apply {W : Over T.left}
    (v : ((Scheme.fppfTopology.over S).uliftYonedaGrp.{u + 1}.obj G).obj.obj
      (op (T.iteratedSliceBackward.obj W).left)) :
    ((Scheme.fppfTopology.over T.left).isTorsor_self
      ((Over.pullback T.hom).mapGrp.obj G)).toTorsorSectionEquiv (op W)
      (((torsorOverEquivalenceFunctorCompIso.{u + 1} G T).inv.app
          (Sheaf.Torsor.trivial
            (((Scheme.fppfTopology.over S).uliftYonedaGrp.{u + 1}.obj G).over T)) ≫
        ((Scheme.fppfTopology.over T.left).toTorsorFunctor.{u + 1}
          ((Over.pullback T.hom).mapGrp.obj G)).map
          (trivialIsoRegular G T).hom).hom.hom.app (op W) v) =
        (Over.mapPullbackAdj T.hom).homMulEquivOfMonObj W G.X (uliftYonedaGrpObjEquiv G _ v) := by
  -- The fibre of torsorPseudofunctor unfolds to the full subcategory of geometric torsors.
  erw [← Functor.mapIso_hom, mapIso_trivialIsoRegular]
  erw [Iso.trans_hom, Iso.app_hom, Iso.inv_hom_id_app_assoc]
  -- As in regularTorsorPointsHom_apply, the two forms of the pullback agree by
  -- `Functor.mapGrp_obj_X`.
  exact regularTorsorPointsHom_apply G T v

private lemma regularTorsorPointsHom_comp_map_conj (g : T ⟶ G.X) :
    regularTorsorPointsHom G T ≫
        ((Scheme.fppfTopology.over T.left).toTorsorFunctor.{u + 1}
          ((Over.pullback T.hom).mapGrp.obj G)).map
          ((trivialIsoRegular G T).inv ≫ ((autTrivialMulEquiv G T).symm g).asIso.hom ≫
            (trivialIsoRegular G T).hom) =
      (torsorOverPointsEquivalence.{u + 1} G T).functor.map
        (((Sheaf.Torsor.trivialOverEndEquiv
          ((Scheme.fppfTopology.over S).uliftYonedaGrp.{u + 1}.obj G) T).symm
            ((uliftYonedaGrpObjEquiv G _).symm g)).asHom) ≫ regularTorsorPointsHom G T := by
  let d := regularTorsorPointsHom G T
  have := IsGroupoid.all_isIso d
  let e := torsorOverEquivalenceFunctorCompIso.{u + 1} G T
  let ψ := ((Sheaf.Torsor.trivialOverEndEquiv
    ((Scheme.fppfTopology.over S).uliftYonedaGrp.{u + 1}.obj G) T).symm
      ((uliftYonedaGrpObjEquiv G _).symm g)).asHom
  have he := congrArg (fun f ↦ e.inv.app _ ≫ f ≫ d) (e.hom.naturality ψ)
  simp only [Functor.comp_map, Category.assoc, Iso.inv_hom_id_app_assoc] at he
  rw [autTrivialMulEquiv_symm_apply_asIso_hom]
  -- The fibre of torsorPseudofunctor is the full subcategory of geometric torsors.
  erw [Functor.map_comp, Functor.map_comp]
  erw [← Functor.mapIso_inv, ← Functor.mapIso_hom, mapIso_trivialIsoRegular]
  erw [Iso.trans_inv, Category.assoc]
  exact (IsIso.hom_inv_id_assoc d _).trans he

/-- On points of the pullback group, the automorphism given by `g` is right multiplication
by the inverse of the restriction of `g`. Here `W` is viewed over `S` by composition. -/
lemma comp_trivialIsoRegular_inv_autTrivialMulEquiv_symm_hom
    (g : T ⟶ G.X) {W : Over T.left} (y : W ⟶ (Over.pullback T.hom).obj G.X) :
    y ≫ ((trivialIsoRegular G T).inv ≫ ((autTrivialMulEquiv G T).symm g).asIso.hom ≫
        (trivialIsoRegular G T).hom).hom.hom =
      y * ((Over.mapPullbackAdj T.hom).homMulEquivOfMonObj W G.X
        ((T.iteratedSliceBackward.obj W).hom ≫ g))⁻¹ := by
  let H := (Scheme.fppfTopology.over S).uliftYonedaGrp.{u + 1}.obj G
  let U := T.iteratedSliceBackward.obj W
  let b := (Over.mapPullbackAdj T.hom).homMulEquivOfMonObj W G.X
  let z : H.obj.obj (op ((Over.map T.hom).obj W)) :=
    (uliftYonedaGrpObjEquiv G _).symm (b.symm y)
  let x : H.obj.obj (op T) := (uliftYonedaGrpObjEquiv G _).symm g
  let h := (Scheme.fppfTopology.over T.left).isTorsor_self ((Over.pullback T.hom).mapGrp.obj G)
  have he := congrArg (fun f ↦ h.toTorsorSectionEquiv (op W) (f.hom.hom.app (op W) z))
    (regularTorsorPointsHom_comp_map_conj G T g)
  let φ := (trivialIsoRegular G T).inv ≫ ((autTrivialMulEquiv G T).symm g).asIso.hom ≫
    (trivialIsoRegular G T).hom
  let d := (regularTorsorPointsHom G T).hom.hom.app (op W)
  -- Evaluate the two composites at z. Pushforward is evaluation at U and
  -- torsorOverPointsEquivalence_functor_map_hom keeps the underlying sheaf map.
  rw [Sheaf.Torsor.comp_hom, torsorOverPointsEquivalence_functor_map_hom] at he
  change h.toTorsorSectionEquiv (op W)
      ((((Scheme.fppfTopology.over T.left).toTorsorFunctor.{u + 1}
        ((Over.pullback T.hom).mapGrp.obj G)).map φ).hom.hom.app (op W) (d z)) =
    h.toTorsorSectionEquiv (op W)
      (d (((Sheaf.Torsor.trivialOverEndEquiv H T).symm x).asHom.hom.hom.app (op U) z)) at he
  -- The fibre morphism φ is a morphism of geometric torsors after unfolding
  -- torsorPseudofunctor, and the trivial sheaf torsor over T evaluates at U.left.
  erw [toTorsorFunctor_map, IsTorsor.toTorsorSectionEquiv_toTorsorHomEquiv_symm_apply,
    Sheaf.Torsor.trivialOverEndEquiv_symm_apply_asHom_hom_hom_app] at he
  -- The underlying object of U is (Over.map T.hom).obj W by definition.
  erw [regularTorsorPointsHom_apply, regularTorsorPointsHom_apply] at he
  simp only [map_mul, map_inv] at he
  have hz : b (uliftYonedaGrpObjEquiv G (op ((Over.map T.hom).obj W)) z) = y := by
    rw [MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
  have hx : uliftYonedaGrpObjEquiv G (op ((Over.map T.hom).obj W)) (H.obj.map U.hom.op x) =
      U.hom ≫ g := by
    rw [uliftYonedaGrpObjEquiv_map, MulEquiv.apply_symm_apply, Quiver.Hom.unop_op]
  rw [hz, hx] at he
  -- he is an equation of points of ((Over.pullback T.hom).mapGrp.obj G).X, and the goal is one of
  -- points of (Over.pullback T.hom).obj G.X. The two agree by definition (`Functor.mapGrp_obj_X`).
  exact he

end Regular

/-- **Pullback of torsors is restriction of classes.** The class of the pullback of a torsor along
`a : W' ⟶ W` is the restriction of its class along `Over.map a`. It is tagged `simp↓`, so that it
applies before `torsorPseudofunctor_map_toFunctor` unfolds the pullback functor. -/
@[simp↓]
theorem torsorClass_map (a : W' ⟶ W) (P : (torsorPseudofunctor G).obj (.mk (op W))) :
    torsorClass G (((torsorPseudofunctor G).map a.op.toLoc).toFunctor.obj P) =
      Sheaf.NonabelianH1.restrict ((Scheme.fppfTopology.over S).over W') (Over.map a)
        (torsorClass G P) := by
  rw [torsorClass_def G P, Sheaf.NonabelianH1.restrict_mk]
  -- The pullback of `P` is, by definition, the torsor attached by the fibre equivalence over `W'`
  -- to the restriction of the torsor of points of `P` (`torsorPseudofunctor_map_toFunctor`).
  exact torsorClass_torsorOverEquivalence_functor_obj G _

end TauCeti.GroupScheme.torsorPseudofunctor
