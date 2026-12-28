/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.ClassifyingStack
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Restrict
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
(`TauCeti.GroupScheme.torsorPseudofunctor.nonempty_trivial_iso_regular`). Pullback of torsors is
restriction of classes
(`TauCeti.GroupScheme.torsorPseudofunctor.torsorClass_map`).

## Main declarations

* `TauCeti.GroupScheme.torsorPseudofunctor.trivial`: the trivial torsor over `W`.
* `TauCeti.GroupScheme.torsorPseudofunctor.autTrivialMulEquiv`: its automorphism group is the group
  of sections of `G` over `W`.
* `TauCeti.GroupScheme.torsorPseudofunctor.mapTrivialIso`: its pullbacks are trivial.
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

omit [IsAffineHom G.X.hom] in
/-- The torsor of points of the trivial torsor under `G_W`: the restriction to the big site of `W`
of the trivial torsor of points of `G` on the slice over `W` has a global section, the image of
the unit section under `Sheaf.Torsor.restrictTrivialIso`, so its class is trivial. -/
private lemma mk_torsorOverPointsEquivalence_functor_obj_trivial (W : Over S) :
    Sheaf.NonabelianH1.mk ((torsorOverPointsEquivalence.{u + 1} G W).functor.obj
      (Sheaf.Torsor.trivial
        (((Scheme.fppfTopology.over S).uliftYonedaGrp.{u + 1}.obj G).over W))) = 1 :=
  (Sheaf.NonabelianH1.mk_eq_one_iff _).2
    ⟨_, (Sheaf.Torsor.trivialHomEquiv _ (Sheaf.Torsor.restrictTrivialIso _ _ _).inv).property⟩

/-- **Section criterion for triviality.** A torsor `P` under `G_W` is isomorphic to the trivial
torsor if and only if the scheme underlying `P` has a section over `W` (Stacks, Lemma 21.4.2
(03AI)). -/
theorem nonempty_iso_trivial_iff_exists_section (P : (torsorPseudofunctor G).obj (.mk (op W))) :
    Nonempty (P ≅ trivial G W) ↔ ∃ s : W.left ⟶ P.obj.X.left, s ≫ P.obj.X.hom = 𝟙 W.left := by
  rw [← GroupScheme.mk_toTorsor_eq_one_iff.{u + 1} P.property,
    ← mk_torsorOverPointsEquivalence_functor_obj_trivial G W, Sheaf.NonabelianH1.mk_eq_mk_iff]
  -- The functor of points is fully faithful, and sends the trivial torsor to the restricted
  -- trivial torsor of points by `torsorOverEquivalenceFunctorCompIso`.
  let F := (Scheme.fppfTopology.over W.left).toTorsorFunctor.{u + 1}
    ((Over.pullback W.hom).mapGrp.obj G)
  let c := (torsorOverEquivalenceFunctorCompIso.{u + 1} G W).app
    (Sheaf.Torsor.trivial (((Scheme.fppfTopology.over S).uliftYonedaGrp.{u + 1}.obj G).over W))
  exact ⟨fun ⟨e⟩ ↦ ⟨F.mapIso e ≪≫ c⟩,
    fun ⟨e⟩ ↦ ⟨(GrothendieckTopology.fullyFaithfulToTorsorFunctor _).preimageIso (e ≪≫ c.symm)⟩⟩

/-- A torsor under `G_W` has the trivial class in `H¹(W, G)` if and only if the scheme underlying
it has a section over `W`. -/
theorem torsorClass_eq_one_iff_exists_section (P : (torsorPseudofunctor G).obj (.mk (op W))) :
    torsorClass G P = 1 ↔ ∃ s : W.left ⟶ P.obj.X.left, s ≫ P.obj.X.hom = 𝟙 W.left :=
  (torsorClass_eq_one_iff G P).trans (nonempty_iso_trivial_iff_exists_section G P)

variable (W) in
/-- **`G_W` acting on itself**, by left multiplication, as an object of the fibre of
`torsorPseudofunctor G` over `W`: it is a torsor by `GrothendieckTopology.isTorsor_self`. It is
isomorphic to the trivial torsor (`nonempty_trivial_iso_regular`). -/
noncomputable def regular : (torsorPseudofunctor G).obj (.mk (op W)) :=
  ⟨Mod.regular ((Over.pullback W.hom).mapGrp.obj G).X,
    (Scheme.fppfTopology.over W.left).isTorsor_self _⟩

variable (W) in
/-- The scheme with `G_W`-action underlying `regular G W` is `G_W` acting on itself. -/
@[simp]
theorem regular_obj :
    (regular G W).obj = Mod.regular ((Over.pullback W.hom).mapGrp.obj G).X :=
  (rfl)

variable (W) in
/-- **The trivial torsor is `G_W` acting on itself**, up to isomorphism: `G_W` has the unit section
over `W`. -/
theorem nonempty_trivial_iso_regular : Nonempty (trivial G W ≅ regular G W) :=
  have ⟨e⟩ := (nonempty_iso_trivial_iff_exists_section G (regular G W)).2
    ⟨η[((Over.pullback W.hom).mapGrp.obj G).X].left, Over.w _⟩
  ⟨e.symm⟩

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
    exact ⟨_, (Types.isLimitEquivSections (limitOfDiagramInitial
      (initialOpOfTerminal Over.mkIdTerminal) (Q.restrict _ (Over.map a)).sheaf.obj) t).property⟩

end TauCeti.GroupScheme.torsorPseudofunctor
