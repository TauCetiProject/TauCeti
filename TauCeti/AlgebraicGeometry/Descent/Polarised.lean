/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Descent.FiniteLocallyFreeSheaf.Fpqc
public import TauCeti.AlgebraicGeometry.Descent.ModuleDatum.Fpqc
public import TauCeti.AlgebraicGeometry.Descent.RelativelyAmple
public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveMap.BaseChange
public import TauCeti.AlgebraicGeometry.LineBundle.SectionAlgebra
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.Descent
public import TauCeti.AlgebraicGeometry.Sites.Fpqc

/-!
# Polarised descent, with the polarisation

Along an fpqc cover `p : S' ⟶ S`, a descent datum `D` on a scheme
`X ⟶ S'` carrying a relatively ample invertible sheaf `L` with a compatible descent datum `φ` is
effective (in `TauCeti.DescentDatum`, this is
`exists_baseChange_hom_isIso_of_invertibleSheaf_of_isRelativelyAmple`), with descended scheme
`Y ⟶ S` and quotient map `q : X ≅ Y ×_S S' ⟶ Y`, a base change of `p`
(`TauCeti.DescentDatum.Hom.isPullback_hom`). This file descends the polarisation together with the
scheme. The quotient map identifies the action space of `D` with the kernel pair of `q`, so `φ` is
a descent datum along `q` (`TauCeti.DescentDatum.ModuleDatum.descentData`), and fpqc descent of
invertible sheaves descends `L` to an invertible sheaf `L'` on `Y` with `q^* L' ≅ L`
(`TauCeti.DescentDatum.ModuleDatum.pullback_mk_eq_mk_of_iso_descentData`). Since relative
ampleness can be tested after the base change `p`
(`TauCeti.AlgebraicGeometry.LineBundleClass.isRelativelyAmple_pullback_iff_of_isPullback`), the
sheaf `L'` is relatively ample over `S`.

The descended polarisation commutes with base change. For `t : T ⟶ S`, the descent datum
`D.pullbackAlong t` is effective with descended scheme `Y ×_S T`
(`TauCeti.DescentDatum.Hom.baseChangePullbackAlong`), and the pullback of `L'` to `Y ×_S T` is
relatively ample over `T` and is the invertible sheaf descended from the base-changed datum
`φ.pullbackAlong t` (`TauCeti.DescentDatum.ModuleDatum.baseChangeDescentDataIso`). The specified
comparison of descent data for invertible sheaves is
`TauCeti.DescentDatum.ModuleDatum.baseChangeInvertibleSheafDescentDataIso`; its component formula
identifies the two ways of pulling back the polarisation comparison
(`TauCeti.DescentDatum.ModuleDatum.pullbackIsoOfIsoDescentData_baseChange_comm`).

The section algebras of the polarisation and of the descended polarisation are related by base
change. The quotient map `q : X ⟶ Y` is a base change of the flat `p`, and `q^* L' ≅ L`
(`TauCeti.DescentDatum.ModuleDatum.pullbackIsoOfIsoDescentData`), so flat base change of section
algebras (`TauCeti.AlgebraicGeometry.InvertibleSheaf.sectionAlgebraBaseChangeIso`) identifies the
section algebra `⨁ₙ (X ⟶ S')_* Symⁿ L` of the polarisation, with its multiplication, with the
pullback along `p` of the section algebra `⨁ₙ (Y ⟶ S)_* Symⁿ L'` of the descended polarisation
(`TauCeti.DescentDatum.ModuleDatum.pullbackSectionAlgebraIso`). This identification carries the
descent datum of the section algebra induced by `φ` to the canonical one of a pullback along `p`.
The action space `S' ×_S X` lies over `S' ×_S S'` through `(s, x) ↦ (s, π x)`, as the base change
of `X ⟶ S'` along both projections (`TauCeti.DescentDatum.isPullback_act_actionSpaceToKernelPair`,
`TauCeti.DescentDatum.isPullback_snd_actionSpaceToKernelPair`), so flat base change of section
algebras along these two squares turns `φ` into a gluing isomorphism between the two pullbacks of
the section algebra to `S' ×_S S'` (`TauCeti.DescentDatum.ModuleDatum.sectionAlgebraGluing`).
Under `p^* A' ≅ A` it is the canonical identification of the two pullbacks of `A'`
(`TauCeti.DescentDatum.ModuleDatum.pullbackSectionAlgebraIso_comm`). On the polarisations this is
the statement that `q^* L' ≅ L` carries `φ` to the canonical gluing of `q^* L'`
(`TauCeti.DescentDatum.ModuleDatum.pullbackIsoOfIsoDescentData_comm`). Consequently, when `p` is
moreover an fpqc cover and `L` is relatively ample, the gluing of the section algebra satisfies
the cocycle condition over `S' ×_S S' ×_S S'`
(`TauCeti.DescentDatum.ModuleDatum.sectionAlgebraGluing_cocycle`) and the unit condition over the
diagonal (`TauCeti.DescentDatum.ModuleDatum.pullback_map_sectionAlgebraGluing_hom`), as
morphisms of graded quasicoherent algebras, since a gluing carried to the canonical gluing of a
pullback satisfies them
(`TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra.cocycle_of_pullback_map_comp_eq`).
Since morphisms of graded quasicoherent algebras descend along fpqc covers, the section
algebra `A'` of the descended polarisation is, up to unique isomorphism, the only graded algebra on
`S` descending `A` with this gluing
(`ModuleDatum.existsUnique_iso_pullback_map_hom_comp_pullbackSectionAlgebraIso_hom`, by
`GradedQuasicoherentAlgebra.existsUnique_iso_pullback_map_hom_comp_eq`).

The descended scheme is recovered from the descended section algebra by relative `Proj`, as in
SGA 1, Exposé VIII, §7. When `L'` is relatively globally generated, so is `L`
(`TauCeti.DescentDatum.ModuleDatum.isRelativelyGloballyGenerated_of_iso_descentData`), and both
have their morphisms `X ⟶ Proj_{S'}(A)` and `Y ⟶ Proj_S(A')` to the relative `Proj` of their
section algebras (`TauCeti.AlgebraicGeometry.InvertibleSheaf.toRelativeProjSectionAlgebra`). Flat
base change of section algebras along the quotient map, followed by the identification
`q^* L' ≅ L`, gives a morphism `π : Proj_{S'}(A) ⟶ Proj_S(A')`, cartesian over `p`
(`TauCeti.AlgebraicGeometry.InvertibleSheaf.relativeProjSectionAlgebraPullbackHom`,
`TauCeti.AlgebraicGeometry.InvertibleSheaf.isPullback_relativeProjSectionAlgebraPullbackHom`), and
the square formed by the quotient map `X ⟶ Y`, the two morphisms to relative `Proj` and `π` is
cartesian (`TauCeti.DescentDatum.ModuleDatum.isPullback_toRelativeProjSectionAlgebra`). So the
image of `X` in `Proj_{S'}(A)` is the preimage under `π` of the image of `Y`
(`AlgebraicGeometry.Scheme.Pullback.range_snd_of_isPullback` applied to that square), and,
`p` being surjective, the image of `Y` in `Proj_S(A')` is the image under `π` of the image of `X`
(`TauCeti.DescentDatum.ModuleDatum.range_toRelativeProjSectionAlgebra`). When `L'` is moreover
relatively ample, `Y ⟶ Proj_S(A')` is an open immersion
(`TauCeti.AlgebraicGeometry.InvertibleSheaf.isOpenImmersion_toRelativeProjSectionAlgebra`), so
the descended scheme is the open subscheme of `Proj_S(A')` whose points are the image under `π`
of those of `X`.

Morphisms descend together with the polarisations. Let `D` and `D₁` be effective with descended
schemes `Y` and `Y₁` and polarisations `L'` and `L₁'` descended from module data `φ` on `L` and
`φ₁` on `L₁`. A morphism `h : D₁ ⟶ D` of descent data descends to `u : Y₁ ⟶ Y` over `S`
(`TauCeti.DescentDatum.Hom.descendMap`), and `u^* L'` is the invertible sheaf descended from the
pulled-back module datum `φ.comapHom h` on `h^* L`
(`TauCeti.DescentDatum.ModuleDatum.descendMapDescentDataIso`). By fpqc descent of morphisms of
quasi-coherent sheaves, an identification of the descent data of `h^* L` and of `L₁` therefore
descends to `u^* L' ≅ L₁'` (`TauCeti.DescentDatum.ModuleDatum.descendMapPullbackIso`, in
`TauCeti.AlgebraicGeometry.Descent.ModuleDatum.Fpqc`).

## Main declarations

* `TauCeti.DescentDatum.ModuleDatum.pullbackIsoOfIsoDescentData` and
  `TauCeti.DescentDatum.ModuleDatum.pullback_mk_eq_mk_of_iso_descentData`: an invertible sheaf on
  `T` whose canonical descent datum along `q` is isomorphic to that of `φ` pulls back to the
  invertible sheaf carrying `φ`, and so to its class.
* `exists_baseChange_hom_isIso_and_isRelativelyAmple_invertibleSheaf_of_isRelativelyAmple`, in
  `TauCeti.DescentDatum`: **polarised descent, with the polarisation**. The scheme descends, and
  its relatively ample invertible sheaf descends to a relatively ample invertible sheaf on the
  descended scheme.
* `isRelativelyAmple_pullback_and_nonempty_iso_descentData_pullbackAlong`, in
  `TauCeti.DescentDatum`: **base change of the descended polarisation**. Base change along any
  `T ⟶ S` of the descended scheme and polarisation is the descent of the base-changed data.
* `TauCeti.DescentDatum.ModuleDatum.pullback_descendMap_mk_eq_mk`: **descent of morphisms of
  polarised schemes**. The morphism descended from a morphism of descent data pulls the descended
  polarisation back to the descended one, as soon as their descent data correspond.
* `TauCeti.DescentDatum.ModuleDatum.pullbackSectionAlgebraIso`: **base change of the section
  algebra**. The section algebra of the polarisation is the pullback of the section algebra of the
  descended polarisation, as graded quasicoherent algebras (`pullbackSectionAlgebraIso_hom`).
* `TauCeti.DescentDatum.ModuleDatum.sectionAlgebraGluing`: the gluing `r₁^* A ≅ r₂^* A` of the
  two pullbacks of the section algebra to `S' ×_S S'` induced by `φ`
  (`ModuleDatum.invertibleSheafIso`, as an isomorphism of invertible sheaves).
* `TauCeti.DescentDatum.ModuleDatum.pullbackSectionAlgebraIso_comm`: **descent of the section
  algebra with its descent datum**. The identification of section algebras carries the gluing
  induced by `φ` to the canonical gluing of the pullback of the descended section algebra.
* `TauCeti.DescentDatum.ModuleDatum.sectionAlgebraGluing_cocycle` and
  `TauCeti.DescentDatum.ModuleDatum.pullback_map_sectionAlgebraGluing_hom`: **the cocycle and unit
  conditions** for the gluing of the section algebra, as morphisms of graded algebras.
* `ModuleDatum.existsUnique_iso_pullback_map_hom_comp_pullbackSectionAlgebraIso_hom`, in
  `TauCeti.DescentDatum`: **uniqueness of the descended section algebra**. Along an fpqc cover, the
  section algebra of the descended polarisation is the unique descent of the section algebra with
  its gluing, up to unique isomorphism.
* `TauCeti.DescentDatum.ModuleDatum.isPullback_toRelativeProjSectionAlgebra`: **base change of
  the morphism to relative `Proj`**. The morphism of `X` to the relative `Proj` of its section
  algebra is the base change of that of the descended scheme `Y`.
* `TauCeti.DescentDatum.ModuleDatum.range_toRelativeProjSectionAlgebra`: the image of `Y` in
  `Proj_S(A')` is the image of the image of `X` in `Proj_{S'}(A)`.

## References

* A. Grothendieck, *Revêtements étales et groupe fondamental* (SGA 1), Exposé VIII, §1 and §7.
* The Stacks Project, Chapter *Descent*, Sections *Descent of quasi-coherent sheaves* and
  *Descent data for schemes over schemes*.
-/

public noncomputable section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
  TauCeti.AlgebraicGeometry.Descent

universe u

namespace TauCeti.DescentDatum

variable {S S' T : Scheme.{u}} {p : S' ⟶ S} {X : Over S'}

/-- The second projection `S' ×_S X ⟶ X`. -/
local notation "pr₂" => pullback.snd p (X.hom ≫ p)

/-- The isomorphism `φ : D.act^* L ≅ pr₂^* L` of a compatible descent datum on an invertible sheaf
`L`, as an isomorphism of invertible sheaves on the action space. -/
def ModuleDatum.invertibleSheafIso {D : DescentDatum p X} {L : InvertibleSheaf X.left}
    (φ : D.ModuleDatum L.obj) :
    (InvertibleSheaf.pullback D.act).obj L ≅ (InvertibleSheaf.pullback pr₂).obj L :=
  ObjectProperty.isoMk _ φ.iso

/-- The underlying morphism of sheaves of modules of `invertibleSheafIso φ` is the isomorphism of
`φ`. -/
@[simp]
lemma ModuleDatum.invertibleSheafIso_hom_hom {D : DescentDatum p X} {L : InvertibleSheaf X.left}
    (φ : D.ModuleDatum L.obj) : φ.invertibleSheafIso.hom.hom = φ.iso.hom :=
  (rfl)

/-- If the canonical descent datum along `q` of an invertible sheaf `L'` on `T` is isomorphic to
the descent datum `φ.descentData hq` of an invertible sheaf `L` on `X`, then `q^* L' ≅ L`, by the
component of that isomorphism on `X`. -/
def ModuleDatum.pullbackIsoOfIsoDescentData {D : DescentDatum p X} {q : X.left ⟶ T}
    {L : InvertibleSheaf X.left} (φ : D.ModuleDatum L.obj) (hq : IsPullback D.act pr₂ q q)
    {L' : InvertibleSheaf T}
    (e : (qcohPseudofunctor.toDescentData (fun _ : Unit ↦ q)).obj
      ((InvertibleSheaf.toQuasicoherent T).obj L') ≅ φ.descentData hq) :
    (InvertibleSheaf.pullback q).obj L' ≅ L :=
  -- `InvertibleSheaf.toQuasicoherent` only forgets invertibility, so the underlying sheaf of its
  -- value at `L'` is `L'.obj`.
  ObjectProperty.isoMk _ (eqToIso (InvertibleSheaf.pullback_obj_obj q L') ≪≫
    qcohPullbackIsoOfToDescentDataIso e () ≪≫ eqToIso (φ.descentData_obj_obj hq ()))

/-- On underlying sheaves, `q^* L' ≅ L` is the component on `X` of the isomorphism of descent
data. -/
@[simp]
lemma ModuleDatum.pullbackIsoOfIsoDescentData_hom_hom {D : DescentDatum p X} {q : X.left ⟶ T}
    {L : InvertibleSheaf X.left} (φ : D.ModuleDatum L.obj) (hq : IsPullback D.act pr₂ q q)
    {L' : InvertibleSheaf T}
    (e : (qcohPseudofunctor.toDescentData (fun _ : Unit ↦ q)).obj
      ((InvertibleSheaf.toQuasicoherent T).obj L') ≅ φ.descentData hq) :
    (φ.pullbackIsoOfIsoDescentData hq e).hom.hom =
      eqToHom (InvertibleSheaf.pullback_obj_obj q L') ≫ (e.hom.hom ()).hom ≫
        eqToHom (φ.descentData_obj_obj hq ()) := by
  rw [← qcohPullbackIsoOfToDescentDataIso_hom]
  -- The hom of a composite of isomorphisms is the composite of their homs (`Iso.trans_hom`,
  -- `eqToIso.hom`); `simp` does not apply them here, because the composite mixes the category
  -- structures of `T.Modules` and of `SheafOfModules`.
  rfl

/-- If the canonical descent datum along `q` of an invertible sheaf `L'` on `T` is isomorphic to
the descent datum `φ.descentData hq` of an invertible sheaf `L` on `X`, then `q^* L' ≅ L`: the
class of `L` is the pullback of the class of `L'`. -/
theorem ModuleDatum.pullback_mk_eq_mk_of_iso_descentData {D : DescentDatum p X} {q : X.left ⟶ T}
    {L : InvertibleSheaf X.left} (φ : D.ModuleDatum L.obj) (hq : IsPullback D.act pr₂ q q)
    {L' : InvertibleSheaf T}
    (e : (qcohPseudofunctor.toDescentData (fun _ : Unit ↦ q)).obj
      ((InvertibleSheaf.toQuasicoherent T).obj L') ≅ φ.descentData hq) :
    LineBundleClass.pullback q (LineBundleClass.mk L') = LineBundleClass.mk L := by
  rw [LineBundleClass.pullback_mk, LineBundleClass.mk_eq_mk_iff]
  exact ⟨(ObjectProperty.ι _).mapIso (φ.pullbackIsoOfIsoDescentData hq e)⟩

/-- **Polarised descent, with the polarisation.** Along an fpqc cover `p : S' ⟶ S`, let `D` be a
descent datum on `X ⟶ S'` and `L` a relatively ample invertible sheaf on `X` with a compatible
descent datum `φ`. Then `D` is effective, with descended scheme `Y ⟶ S` and `g : Y ×_S S' ≅ X`, and
`L` descends along the quotient map `X ≅ Y ×_S S' ⟶ Y` to an invertible sheaf `L'` on `Y`,
relatively ample over `S`: the canonical descent datum of `L'` along the quotient map is
isomorphic to the one given by `φ`. -/
theorem exists_baseChange_hom_isIso_and_isRelativelyAmple_invertibleSheaf_of_isRelativelyAmple
    [IsFpqcCover p] (D : DescentDatum p X) (L : InvertibleSheaf X.left)
    (φ : D.ModuleDatum L.obj) (hL : (LineBundleClass.mk L).IsRelativelyAmple X.hom) :
    ∃ (Y : Over S) (g : Hom (baseChange p Y) D) (_ : IsIso g.hom) (L' : InvertibleSheaf Y.left),
      (LineBundleClass.mk L').IsRelativelyAmple Y.hom ∧
        Nonempty ((qcohPseudofunctor.toDescentData
          (fun _ : Unit ↦ CategoryTheory.inv g.hom.left ≫ pullback.fst Y.hom p)).obj
            ((InvertibleSheaf.toQuasicoherent Y.left).obj L') ≅
          φ.descentData g.isPullback_act_snd) := by
  obtain ⟨Y, g, hg⟩ := exists_baseChange_hom_isIso_of_invertibleSheaf_of_isRelativelyAmple D L φ hL
  -- The quotient map `X ≅ Y ×_S S' ⟶ Y` is a base change of `p`, so an fpqc cover.
  have : MorphismProperty.RespectsIso @IsFpqcCover.{u} :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  have : IsFpqcCover (CategoryTheory.inv g.hom.left ≫ pullback.fst Y.hom p) :=
    (MorphismProperty.cancel_left_of_respectsIso @IsFpqcCover _ _).mpr inferInstance
  obtain ⟨L', ⟨e⟩⟩ := exists_invertibleSheaf_nonempty_iso_of_mem_fpqcTopology _
    (by
      rw [Sieve.ofArrows, Presieve.ofArrows_pUnit.{0}]
      exact ((isFpqcCover_iff_flat_and_generate_singleton_mem_fpqcTopology _).mp ‹_›).2)
    (φ.descentData g.isPullback_act_snd) fun i ↦ (φ.descentData_obj_obj _ i).symm ▸ L.property
  refine ⟨Y, g, hg, L', ?_, ⟨e⟩⟩
  rw [← LineBundleClass.isRelativelyAmple_pullback_iff_of_isPullback g.isPullback_hom,
    φ.pullback_mk_eq_mk_of_iso_descentData _ e]
  exact hL

/-- The isomorphism of descent data identifying the pullback of a descended invertible sheaf
with the base change of its compatible module datum. This retains the specified comparison,
rather than only the isomorphism class of the descended polarisation. -/
def ModuleDatum.baseChangeInvertibleSheafDescentDataIso
    {D : DescentDatum p X} {Y : Over S} (g : Hom (baseChange p Y) D) [IsIso g.hom]
    {M : X.left.Modules} [M.IsQuasicoherent] (φ : D.ModuleDatum M)
    {L' : InvertibleSheaf Y.left}
    (e : (qcohPseudofunctor.toDescentData
      (fun _ : Unit ↦ CategoryTheory.inv g.hom.left ≫ pullback.fst Y.hom p)).obj
        ((InvertibleSheaf.toQuasicoherent Y.left).obj L') ≅ φ.descentData g.isPullback_act_snd)
    (t : T ⟶ S) :
    (qcohPseudofunctor.toDescentData (fun _ : Unit ↦
      CategoryTheory.inv (g.baseChangePullbackAlong t).hom.left ≫
        pullback.fst ((Over.pullback t).obj Y).hom (pullback.fst t p))).obj
          ((InvertibleSheaf.toQuasicoherent _).obj
            ((InvertibleSheaf.pullback (pullback.fst Y.hom t)).obj L')) ≅
      (φ.pullbackAlong t).descentData (g.baseChangePullbackAlong t).isPullback_act_snd :=
  (qcohPseudofunctor.toDescentData _).mapIso
    (ObjectProperty.isoMk _ (eqToIso (InvertibleSheaf.pullback_obj_obj (pullback.fst Y.hom t) L') ≪≫
      eqToIso (qcohPseudofunctor_map_toFunctor_obj_obj (pullback.fst Y.hom t).op.toLoc
        ((InvertibleSheaf.toQuasicoherent Y.left).obj L')).symm)) ≪≫
    ModuleDatum.baseChangeDescentDataIso g t φ e

/-- On underlying modules, base change of the specified descent comparison is the inverse
comparison around the quotient square, followed by the pullback of the original comparison. -/
@[simp]
lemma ModuleDatum.baseChangeInvertibleSheafDescentDataIso_hom_hom_hom
    {D : DescentDatum p X} {Y : Over S} (g : Hom (baseChange p Y) D) [IsIso g.hom]
    {M : X.left.Modules} [M.IsQuasicoherent] (φ : D.ModuleDatum M)
    {L' : InvertibleSheaf Y.left}
    (e : (qcohPseudofunctor.toDescentData
      (fun _ : Unit ↦ CategoryTheory.inv g.hom.left ≫ pullback.fst Y.hom p)).obj
        ((InvertibleSheaf.toQuasicoherent Y.left).obj L') ≅ φ.descentData g.isPullback_act_snd)
    (t : T ⟶ S) :
    ((φ.baseChangeInvertibleSheafDescentDataIso g e t).hom.hom ()).hom =
      (Scheme.Modules.pullbackCompIsoOfCommSq
        (CommSq.mk (g.pullback_fst_comp_inv_hom_left_comp_fst t))).inv.app L'.obj ≫
        (Scheme.Modules.pullback (pullback.fst X.hom (pullback.snd t p))).map
          (e.hom.hom ()).hom := by
  rw [baseChangeInvertibleSheafDescentDataIso, Iso.trans_hom,
    Pseudofunctor.DescentData.comp_hom]
  -- The component category is presented by the pseudofunctor; use the underlying-module
  -- composition formula explicitly before simplifying the transport of its source.
  refine (ObjectProperty.FullSubcategory.comp_hom _ _ _).trans ?_
  refine (congrArg₂ (· ≫ ·) ?_
    (baseChangeDescentDataIso_hom_hom_hom g t φ e)).trans (Category.id_comp _)
  refine (qcohPseudofunctor_toDescentData_map_hom_hom _ _ ()).trans ?_
  -- Both descriptions of the pulled-back invertible sheaf have the same underlying module;
  -- their transport is its identity, by `InvertibleSheaf.pullback_obj_obj`.
  exact (Scheme.Modules.pullback _).map_id _

/-- **Base change of the descended polarisation.** Let `g : Y ×_S S' ≅ X` make the descent datum
`D` effective, and let `L'` be a relatively ample invertible sheaf on `Y` descended from a module
datum `φ` compatible with `D`: the canonical descent datum of `L'` along the quotient map
`X ≅ Y ×_S S' ⟶ Y` is isomorphic to `φ.descentData`. This is the output of
`exists_baseChange_hom_isIso_and_isRelativelyAmple_invertibleSheaf_of_isRelativelyAmple`. Then for
every `t : T ⟶ S`, the base change `(Y ×_S T, L'_T)`, where `L'_T` is the pullback of `L'`, is the
same output for the base-changed data: `g.baseChangePullbackAlong t` makes `D.pullbackAlong t`
effective with descended scheme `Y ×_S T`, the sheaf `L'_T` is relatively ample over `T`, and it is
the invertible sheaf descended from the base-changed module datum `φ.pullbackAlong t`. -/
theorem isRelativelyAmple_pullback_and_nonempty_iso_descentData_pullbackAlong
    {D : DescentDatum p X} {Y : Over S} (g : Hom (baseChange p Y) D) [IsIso g.hom]
    {M : X.left.Modules} [M.IsQuasicoherent] (φ : D.ModuleDatum M) {L' : InvertibleSheaf Y.left}
    (hL' : (LineBundleClass.mk L').IsRelativelyAmple Y.hom)
    (e : (qcohPseudofunctor.toDescentData
      (fun _ : Unit ↦ CategoryTheory.inv g.hom.left ≫ pullback.fst Y.hom p)).obj
        ((InvertibleSheaf.toQuasicoherent Y.left).obj L') ≅ φ.descentData g.isPullback_act_snd)
    (t : T ⟶ S) :
    LineBundleClass.IsRelativelyAmple ((Over.pullback t).obj Y).hom
        (LineBundleClass.mk ((InvertibleSheaf.pullback (pullback.fst Y.hom t)).obj L')) ∧
      Nonempty ((qcohPseudofunctor.toDescentData (fun _ : Unit ↦
        CategoryTheory.inv (g.baseChangePullbackAlong t).hom.left ≫
          pullback.fst ((Over.pullback t).obj Y).hom (pullback.fst t p))).obj
            ((InvertibleSheaf.toQuasicoherent _).obj
              ((InvertibleSheaf.pullback (pullback.fst Y.hom t)).obj L')) ≅
        (φ.pullbackAlong t).descentData (g.baseChangePullbackAlong t).isPullback_act_snd) := by
  refine ⟨?_, ⟨φ.baseChangeInvertibleSheafDescentDataIso g e t⟩⟩
  rw [← LineBundleClass.pullback_mk]
  exact hL'.of_isPullback (IsPullback.of_hasPullback Y.hom t)

/-- **The section algebra of the descended polarisation.** Let `g : Y ×_S S' ≅ X` make the
descent datum `D` effective along a flat `p : S' ⟶ S`, and let `L'` be an invertible sheaf on `Y`
descended from a module datum `φ` on an invertible sheaf `L` on `X`, compatible with `D`: the
canonical descent datum of `L'` along the quotient map `X ≅ Y ×_S S' ⟶ Y` is isomorphic to
`φ.descentData`. This is the output of
`exists_baseChange_hom_isIso_and_isRelativelyAmple_invertibleSheaf_of_isRelativelyAmple`. Then
the section algebra `⨁ₙ (X ⟶ S')_* Symⁿ L` of `L` is, as a graded quasicoherent algebra, the
pullback along `p` of the section algebra `⨁ₙ (Y ⟶ S)_* Symⁿ L'` of `L'`, compatibly with the
multiplications. It is flat base change of section algebras
(`InvertibleSheaf.sectionAlgebraBaseChangeIso`) along the cartesian square of the quotient map,
followed by the identification `q^* L' ≅ L` (`ModuleDatum.pullbackIsoOfIsoDescentData`). It is
compatible with the descent datum `φ` (`ModuleDatum.pullbackSectionAlgebraIso_comm`). -/
def ModuleDatum.pullbackSectionAlgebraIso [Flat p] {D : DescentDatum p X} {Y : Over S}
    (g : Hom (baseChange p Y) D) [IsIso g.hom] {L : InvertibleSheaf X.left}
    (φ : D.ModuleDatum L.obj) {L' : InvertibleSheaf Y.left}
    (e : (qcohPseudofunctor.toDescentData
      (fun _ : Unit ↦ CategoryTheory.inv g.hom.left ≫ pullback.fst Y.hom p)).obj
        ((InvertibleSheaf.toQuasicoherent Y.left).obj L') ≅ φ.descentData g.isPullback_act_snd)
    [QuasiCompact Y.hom] [QuasiSeparated Y.hom] [QuasiCompact X.hom] [QuasiSeparated X.hom] :
    (GradedQuasicoherentAlgebra.pullback p).obj ((InvertibleSheaf.sectionAlgebra Y.hom).obj L') ≅
      (InvertibleSheaf.sectionAlgebra X.hom).obj L :=
  InvertibleSheaf.sectionAlgebraBaseChangeIso g.isPullback_hom L' ≪≫
    (InvertibleSheaf.sectionAlgebra X.hom).mapIso
      (φ.pullbackIsoOfIsoDescentData g.isPullback_act_snd e)

/-- The isomorphism `p^* A' ≅ A` of section algebras is flat base change of section algebras
followed by the section algebra of `q^* L' ≅ L`. -/
@[simp]
lemma ModuleDatum.pullbackSectionAlgebraIso_hom [Flat p] {D : DescentDatum p X} {Y : Over S}
    (g : Hom (baseChange p Y) D) [IsIso g.hom] {L : InvertibleSheaf X.left}
    (φ : D.ModuleDatum L.obj) {L' : InvertibleSheaf Y.left}
    (e : (qcohPseudofunctor.toDescentData
      (fun _ : Unit ↦ CategoryTheory.inv g.hom.left ≫ pullback.fst Y.hom p)).obj
        ((InvertibleSheaf.toQuasicoherent Y.left).obj L') ≅ φ.descentData g.isPullback_act_snd)
    [QuasiCompact Y.hom] [QuasiSeparated Y.hom] [QuasiCompact X.hom] [QuasiSeparated X.hom] :
    (φ.pullbackSectionAlgebraIso g e).hom =
      (InvertibleSheaf.sectionAlgebraBaseChangeIso g.isPullback_hom L').hom ≫
        (InvertibleSheaf.sectionAlgebra X.hom).map
          (φ.pullbackIsoOfIsoDescentData g.isPullback_act_snd e).hom :=
  (rfl)

/-- The morphism `S' ×_S X ⟶ S' ×_S S'`, `(s, x) ↦ (s, π x)`, is a base change of `π`, so it is
quasi-compact when `π` is. -/
instance {K : Scheme.{u}} {r₁ r₂ : K ⟶ S'} {hK : IsPullback r₁ r₂ p p} [QuasiCompact X.hom] :
    QuasiCompact (actionSpaceToKernelPair X hK) :=
  MorphismProperty.of_isPullback (isPullback_snd_actionSpaceToKernelPair hK) ‹_›

/-- The morphism `S' ×_S X ⟶ S' ×_S S'`, `(s, x) ↦ (s, π x)`, is a base change of `π`, so it is
quasi-separated when `π` is. -/
instance {K : Scheme.{u}} {r₁ r₂ : K ⟶ S'} {hK : IsPullback r₁ r₂ p p} [QuasiSeparated X.hom] :
    QuasiSeparated (actionSpaceToKernelPair X hK) :=
  MorphismProperty.of_isPullback (isPullback_snd_actionSpaceToKernelPair hK) ‹_›

/-- **The identification `q^* L' ≅ L` carries the module datum to the canonical gluing.** On the
action space, viewed as the kernel pair `X ×_T X` of `q`, the isomorphism
`φ : D.act^* L ≅ pr₂^* L` corresponds under `q^* L' ≅ L` (`ModuleDatum.pullbackIsoOfIsoDescentData`)
to the canonical identification `D.act^* q^* L' ≅ (D.act ≫ q)^* L' = (pr₂ ≫ q)^* L' ≅ pr₂^* q^* L'`.
This is the compatibility of the isomorphism of descent data `e` with the gluing morphisms on the
action space. -/
theorem ModuleDatum.pullbackIsoOfIsoDescentData_comm {D : DescentDatum p X} {q : X.left ⟶ T}
    {L : InvertibleSheaf X.left} (φ : D.ModuleDatum L.obj) (hq : IsPullback D.act pr₂ q q)
    {L' : InvertibleSheaf T}
    (e : (qcohPseudofunctor.toDescentData (fun _ : Unit ↦ q)).obj
      ((InvertibleSheaf.toQuasicoherent T).obj L') ≅ φ.descentData hq) :
    (InvertibleSheaf.pullbackComp D.act q).inv.app L' ≫
        (InvertibleSheaf.pullback D.act).map (φ.pullbackIsoOfIsoDescentData hq e).hom ≫
          φ.invertibleSheafIso.hom =
      (eqToHom (congrArg InvertibleSheaf.pullback hq.w)).app L' ≫
        (InvertibleSheaf.pullbackComp pr₂ q).inv.app L' ≫
          (InvertibleSheaf.pullback pr₂).map (φ.pullbackIsoOfIsoDescentData hq e).hom := by
  have hE := (qcohPseudofunctor_toDescentData_obj_hom_comp_iff (fun _ : Unit ↦ q) hq.toCommSq
    ((InvertibleSheaf.toQuasicoherent T).obj L') (e.hom.hom ()) (e.hom.hom ()) (qcohHom φ)).1
    (by rw [← φ.descentData_hom_act_snd hq]
        exact e.hom.comm (D.act ≫ q) D.act pr₂ rfl hq.w.symm (i₁ := ()) (i₂ := ()))
  rw [qcohHom_hom] at hE
  apply ObjectProperty.hom_ext
  simp only [ObjectProperty.FullSubcategory.comp_hom, InvertibleSheaf.pullbackComp_inv_app_hom,
    InvertibleSheaf.pullback_map, ModuleDatum.pullbackIsoOfIsoDescentData_hom_hom,
    ModuleDatum.invertibleSheafIso_hom_hom, CategoryTheory.Functor.map_comp, Category.assoc]
  rw [InvertibleSheaf.eqToHom_app_pullback_hom hq.w]
  -- On underlying modules both sides are `hE` between transports along equalities of objects that
  -- hold by definition; they are compared with the objects generalised.
  have key {N : T.Modules} {M : X.left.Modules} (E : (Scheme.Modules.pullback q).obj N ⟶ M)
      (ψ : (Scheme.Modules.pullback D.act).obj M ⟶ (Scheme.Modules.pullback pr₂).obj M)
      (hE : (Scheme.Modules.pullback D.act).map E ≫ ψ =
        (Scheme.Modules.pullbackCompIsoOfCommSq hq.toCommSq).hom.app N ≫
          (Scheme.Modules.pullback pr₂).map E)
      (h₁ : (Scheme.Modules.pullback D.act).obj ((Scheme.Modules.pullback q).obj N) =
        (Scheme.Modules.pullback D.act).obj ((Scheme.Modules.pullback q).obj N))
      (h₂ : (Scheme.Modules.pullback q).obj N = (Scheme.Modules.pullback q).obj N)
      (h₃ : M = M) (h₄ : (Scheme.Modules.pullback D.act).obj M =
        (Scheme.Modules.pullback D.act).obj M)
      (h₅ : (Scheme.Modules.pullback pr₂).obj ((Scheme.Modules.pullback q).obj N) =
        (Scheme.Modules.pullback pr₂).obj ((Scheme.Modules.pullback q).obj N))
      (h₆ : (Scheme.Modules.pullback q).obj N = (Scheme.Modules.pullback q).obj N)
      (h₇ : M = M) (h₈ : (Scheme.Modules.pullback pr₂).obj M =
        (Scheme.Modules.pullback pr₂).obj M) :
      (Scheme.Modules.pullbackComp D.act q).inv.app N ≫ eqToHom h₁ ≫
          (Scheme.Modules.pullback D.act).map (eqToHom h₂) ≫
            (Scheme.Modules.pullback D.act).map (E ≫ eqToHom h₃) ≫ eqToHom h₄ ≫ ψ =
        (Scheme.Modules.pullbackCongr hq.w).hom.app N ≫
          (Scheme.Modules.pullbackComp pr₂ q).inv.app N ≫ eqToHom h₅ ≫
            (Scheme.Modules.pullback pr₂).map (eqToHom h₆) ≫
              (Scheme.Modules.pullback pr₂).map (E ≫ eqToHom h₇) ≫ eqToHom h₈ := by
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id, CategoryTheory.Functor.map_id]
    rw [hE, Scheme.Modules.pullbackCompIsoOfCommSq_hom_app]
    simp
  exact key (e.hom.hom ()).hom φ.iso.hom hE rfl rfl rfl rfl rfl rfl rfl rfl

/-- **The gluing of the section algebra induced by a module datum.** Let `r₁, r₂ : S' ×_S S' ⟶ S'`
be the projections and `A = ⨁ₙ (X ⟶ S')_* Symⁿ L` the section algebra of an invertible sheaf `L`
on `X`. The action space `S' ×_S X` is the base change of `X` along `r₁` through the action and
along `r₂` through the second projection (`isPullback_act_actionSpaceToKernelPair`,
`isPullback_snd_actionSpaceToKernelPair`), so flat base change of section algebras along these
two squares turns the isomorphism `φ : D.act^* L ≅ pr₂^* L` of a module datum into an isomorphism
`r₁^* A ≅ r₂^* A` of graded quasicoherent algebras. -/
def ModuleDatum.sectionAlgebraGluing [Flat p] {D : DescentDatum p X} {L : InvertibleSheaf X.left}
    (φ : D.ModuleDatum L.obj) [QuasiCompact X.hom] [QuasiSeparated X.hom] :
    (GradedQuasicoherentAlgebra.pullback (pullback.fst p p)).obj
        ((InvertibleSheaf.sectionAlgebra X.hom).obj L) ≅
      (GradedQuasicoherentAlgebra.pullback (pullback.snd p p)).obj
        ((InvertibleSheaf.sectionAlgebra X.hom).obj L) :=
  InvertibleSheaf.sectionAlgebraBaseChangeIso
      (isPullback_act_actionSpaceToKernelPair D (IsPullback.of_hasPullback p p)) L ≪≫
    (InvertibleSheaf.sectionAlgebra
      (actionSpaceToKernelPair X (IsPullback.of_hasPullback p p))).mapIso φ.invertibleSheafIso ≪≫
    (InvertibleSheaf.sectionAlgebraBaseChangeIso
      (isPullback_snd_actionSpaceToKernelPair (IsPullback.of_hasPullback p p)) L).symm

/-- The gluing `r₁^* A ≅ r₂^* A` is flat base change along the action, followed by the section
algebra of `φ` and by the inverse of flat base change along the second projection. -/
lemma ModuleDatum.sectionAlgebraGluing_hom [Flat p] {D : DescentDatum p X}
    {L : InvertibleSheaf X.left} (φ : D.ModuleDatum L.obj) [QuasiCompact X.hom]
    [QuasiSeparated X.hom] :
    φ.sectionAlgebraGluing.hom =
      (InvertibleSheaf.sectionAlgebraBaseChangeIso
          (isPullback_act_actionSpaceToKernelPair D (IsPullback.of_hasPullback p p)) L).hom ≫
        (InvertibleSheaf.sectionAlgebra
          (actionSpaceToKernelPair X (IsPullback.of_hasPullback p p))).map
            φ.invertibleSheafIso.hom ≫
          (InvertibleSheaf.sectionAlgebraBaseChangeIso
            (isPullback_snd_actionSpaceToKernelPair (IsPullback.of_hasPullback p p)) L).inv :=
  (rfl)

/-- **The section algebra descends together with its descent datum.** In the situation of
`ModuleDatum.pullbackSectionAlgebraIso`, with section algebras `A = ⨁ₙ (X ⟶ S')_* Symⁿ L` and
`A' = ⨁ₙ (Y ⟶ S)_* Symⁿ L'`, let `r₁, r₂ : S' ×_S S' ⟶ S'` be the projections. Under
`p^* A' ≅ A` (`ModuleDatum.pullbackSectionAlgebraIso`) the gluing `r₁^* A ≅ r₂^* A` induced by the
module datum `φ` (`ModuleDatum.sectionAlgebraGluing`) is the canonical identification
`r₁^* p^* A' ≅ r₂^* p^* A'` of the two pullbacks of `A'` to `S' ×_S S'`: the section algebra `A`,
with its multiplication and the descent datum induced by `φ`, is the base change of the section
algebra `A'` of the descended polarisation. -/
theorem ModuleDatum.pullbackSectionAlgebraIso_comm [Flat p] {D : DescentDatum p X} {Y : Over S}
    (g : Hom (baseChange p Y) D) [IsIso g.hom]
    {L : InvertibleSheaf X.left} (φ : D.ModuleDatum L.obj) {L' : InvertibleSheaf Y.left}
    (e : (qcohPseudofunctor.toDescentData
      (fun _ : Unit ↦ CategoryTheory.inv g.hom.left ≫ pullback.fst Y.hom p)).obj
        ((InvertibleSheaf.toQuasicoherent Y.left).obj L') ≅ φ.descentData g.isPullback_act_snd)
    [QuasiCompact Y.hom] [QuasiSeparated Y.hom] [QuasiCompact X.hom] [QuasiSeparated X.hom] :
    (GradedQuasicoherentAlgebra.pullback (pullback.fst p p)).map
          (φ.pullbackSectionAlgebraIso g e).hom ≫ φ.sectionAlgebraGluing.hom =
      (GradedQuasicoherentAlgebra.pullbackCompIsoOfCommSq
          (IsPullback.of_hasPullback p p).toCommSq).hom.app
            ((InvertibleSheaf.sectionAlgebra Y.hom).obj L') ≫
        (GradedQuasicoherentAlgebra.pullback (pullback.snd p p)).map
            (φ.pullbackSectionAlgebraIso g e).hom := by
  rw [sectionAlgebraGluing_hom, ← cancel_mono (InvertibleSheaf.sectionAlgebraBaseChangeIso
      (isPullback_snd_actionSpaceToKernelPair (IsPullback.of_hasPullback p p)) L).hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [pullbackSectionAlgebraIso_hom]
  exact InvertibleSheaf.sectionAlgebraBaseChangeIso_gluing_comm
    g.isPullback_hom (isPullback_act_actionSpaceToKernelPair D (IsPullback.of_hasPullback p p))
    (isPullback_snd_actionSpaceToKernelPair (IsPullback.of_hasPullback p p))
    (IsPullback.of_hasPullback p p).toCommSq _ _ g.isPullback_act_snd.w
    (φ.pullbackIsoOfIsoDescentData_comm g.isPullback_act_snd e)

/-- **The gluing of the section algebra satisfies the cocycle condition.** Along an fpqc cover
`p : S' ⟶ S`, let `φ` be a module datum compatible with the descent datum `D` on a relatively
ample invertible sheaf `L` on `X`, with section algebra
`A = ⨁ₙ (X ⟶ S')_* Symⁿ L` and gluing `ψ : r₁^* A ≅ r₂^* A` over `S' ×_S S'`
(`ModuleDatum.sectionAlgebraGluing`). For `d₀, d₁, d₂ : T ⟶ S' ×_S S'` with
`d₁ ≫ r₁ = d₀ ≫ r₁`, `d₁ ≫ r₂ = d₂ ≫ r₁` and `d₂ ≫ r₂ = d₀ ≫ r₂`, such as the three projections
of `S' ×_S S' ×_S S'`, it satisfies `d₁^* ψ ≫ d₂^* ψ = d₀^* ψ` as morphisms of graded
quasicoherent algebras, up to the comparisons identifying the pullbacks along equal composites
(`GradedQuasicoherentAlgebra.pullbackCompIsoOfCommSq`). -/
theorem ModuleDatum.sectionAlgebraGluing_cocycle [IsFpqcCover p] {D : DescentDatum p X}
    {L : InvertibleSheaf X.left} (φ : D.ModuleDatum L.obj)
    (hL : (LineBundleClass.mk L).IsRelativelyAmple X.hom) [QuasiCompact X.hom]
    [QuasiSeparated X.hom] {d₀ d₁ d₂ : T ⟶ pullback p p}
    (h₁ : CommSq d₁ d₀ (pullback.fst p p) (pullback.fst p p))
    (h₂ : CommSq d₁ d₂ (pullback.snd p p) (pullback.fst p p))
    (h₃ : CommSq d₂ d₀ (pullback.snd p p) (pullback.snd p p)) :
    (GradedQuasicoherentAlgebra.pullback d₁).map φ.sectionAlgebraGluing.hom ≫
        (GradedQuasicoherentAlgebra.pullbackCompIsoOfCommSq h₂).hom.app
          ((InvertibleSheaf.sectionAlgebra X.hom).obj L) ≫
          (GradedQuasicoherentAlgebra.pullback d₂).map φ.sectionAlgebraGluing.hom ≫
            (GradedQuasicoherentAlgebra.pullbackCompIsoOfCommSq h₃).hom.app
              ((InvertibleSheaf.sectionAlgebra X.hom).obj L) =
      (GradedQuasicoherentAlgebra.pullbackCompIsoOfCommSq h₁).hom.app
          ((InvertibleSheaf.sectionAlgebra X.hom).obj L) ≫
        (GradedQuasicoherentAlgebra.pullback d₀).map φ.sectionAlgebraGluing.hom := by
  obtain ⟨Y, g, _, L', hL', ⟨e⟩⟩ :=
    exists_baseChange_hom_isIso_and_isRelativelyAmple_invertibleSheaf_of_isRelativelyAmple D L φ hL
  have := hL'.quasiCompact
  have := hL'.quasiSeparated
  exact GradedQuasicoherentAlgebra.cocycle_of_pullback_map_comp_eq
    (IsPullback.of_hasPullback p p).toCommSq h₁ h₂ h₃ (φ.pullbackSectionAlgebraIso g e)
    (φ.pullbackSectionAlgebraIso_comm g e)

/-- **The gluing of the section algebra satisfies the unit condition.** In the situation of
`ModuleDatum.sectionAlgebraGluing_cocycle`, for `d : T ⟶ S' ×_S S'` with `d ≫ r₁ = d ≫ r₂`, such
as the diagonal `S' ⟶ S' ×_S S'`, the pullback along `d` of the gluing `ψ : r₁^* A ≅ r₂^* A` is
the comparison `d^* r₁^* A ≅ d^* r₂^* A` of the pullbacks of `A` along the equal composites. -/
theorem ModuleDatum.pullback_map_sectionAlgebraGluing_hom [IsFpqcCover p]
    {D : DescentDatum p X} {L : InvertibleSheaf X.left} (φ : D.ModuleDatum L.obj)
    (hL : (LineBundleClass.mk L).IsRelativelyAmple X.hom) [QuasiCompact X.hom]
    [QuasiSeparated X.hom] {d : T ⟶ pullback p p}
    (h : CommSq d d (pullback.fst p p) (pullback.snd p p)) :
    (GradedQuasicoherentAlgebra.pullback d).map φ.sectionAlgebraGluing.hom =
      (GradedQuasicoherentAlgebra.pullbackCompIsoOfCommSq h).hom.app
        ((InvertibleSheaf.sectionAlgebra X.hom).obj L) := by
  obtain ⟨Y, g, _, L', hL', ⟨e⟩⟩ :=
    exists_baseChange_hom_isIso_and_isRelativelyAmple_invertibleSheaf_of_isRelativelyAmple D L φ hL
  have := hL'.quasiCompact
  have := hL'.quasiSeparated
  exact GradedQuasicoherentAlgebra.pullback_map_eq_of_pullback_map_comp_eq
    (IsPullback.of_hasPullback p p).toCommSq (φ.pullbackSectionAlgebraIso g e)
    (φ.pullbackSectionAlgebraIso_comm g e) h

/-- **The section algebra of the descended polarisation is the descended section algebra.** In
the situation of `ModuleDatum.pullbackSectionAlgebraIso`, let `p` be an fpqc cover. The section
algebra `A' = ⨁ₙ (Y ⟶ S)_* Symⁿ L'` of the descended polarisation is, up to unique isomorphism, the
only graded quasicoherent algebra on `S` descending the section algebra
`A = ⨁ₙ (X ⟶ S')_* Symⁿ L` with its gluing induced by `φ` (`ModuleDatum.sectionAlgebraGluing`):
for every graded algebra `B` on `S` and every isomorphism `Ψ : p^* B ≅ A` carrying this gluing to
the canonical gluing of the pullback, there is a unique isomorphism `b : B ≅ A'` with
`p^* b ≫ (p^* A' ≅ A) = Ψ`. -/
theorem ModuleDatum.existsUnique_iso_pullback_map_hom_comp_pullbackSectionAlgebraIso_hom
    [IsFpqcCover p] {D : DescentDatum p X} {Y : Over S} (g : Hom (baseChange p Y) D) [IsIso g.hom]
    {L : InvertibleSheaf X.left} (φ : D.ModuleDatum L.obj) {L' : InvertibleSheaf Y.left}
    (e : (qcohPseudofunctor.toDescentData
      (fun _ : Unit ↦ CategoryTheory.inv g.hom.left ≫ pullback.fst Y.hom p)).obj
        ((InvertibleSheaf.toQuasicoherent Y.left).obj L') ≅ φ.descentData g.isPullback_act_snd)
    [QuasiCompact Y.hom] [QuasiSeparated Y.hom] [QuasiCompact X.hom] [QuasiSeparated X.hom]
    {B : GradedQuasicoherentAlgebra S}
    (Ψ : (GradedQuasicoherentAlgebra.pullback p).obj B ≅
      (InvertibleSheaf.sectionAlgebra X.hom).obj L)
    (hΨ : (GradedQuasicoherentAlgebra.pullback (pullback.fst p p)).map Ψ.hom ≫
        φ.sectionAlgebraGluing.hom =
      (GradedQuasicoherentAlgebra.pullbackCompIsoOfCommSq
          (IsPullback.of_hasPullback p p).toCommSq).hom.app B ≫
        (GradedQuasicoherentAlgebra.pullback (pullback.snd p p)).map Ψ.hom) :
    ∃! b : B ≅ (InvertibleSheaf.sectionAlgebra Y.hom).obj L',
      (GradedQuasicoherentAlgebra.pullback p).map b.hom ≫ (φ.pullbackSectionAlgebraIso g e).hom =
        Ψ.hom :=
  GradedQuasicoherentAlgebra.existsUnique_iso_pullback_map_hom_comp_eq
    (IsPullback.of_hasPullback p p)
    (by
      rw [Sieve.ofArrows, Presieve.ofArrows_pUnit.{0}]
      exact ((isFpqcCover_iff_flat_and_generate_singleton_mem_fpqcTopology _).mp ‹_›).2)
    Ψ (φ.pullbackSectionAlgebraIso g e) hΨ (φ.pullbackSectionAlgebraIso_comm g e)

/-- **The polarisation is relatively globally generated as soon as the descended polarisation
is.** Let `g : Y ×_S S' ≅ X` make the descent datum `D` effective, and let `L'` be an invertible
sheaf on `Y` descended from a module datum `φ` on an invertible sheaf `L` on `X`. If `L'` is
relatively globally generated over `S`, then `L ≅ q^* L'` is relatively globally generated
over `S'`, where `q : X ≅ Y ×_S S' ⟶ Y` is the quotient map. -/
theorem ModuleDatum.isRelativelyGloballyGenerated_of_iso_descentData {D : DescentDatum p X}
    {Y : Over S} (g : Hom (baseChange p Y) D) [IsIso g.hom] {L : InvertibleSheaf X.left}
    (φ : D.ModuleDatum L.obj) {L' : InvertibleSheaf Y.left}
    (e : (qcohPseudofunctor.toDescentData
      (fun _ : Unit ↦ CategoryTheory.inv g.hom.left ≫ pullback.fst Y.hom p)).obj
        ((InvertibleSheaf.toQuasicoherent Y.left).obj L') ≅ φ.descentData g.isPullback_act_snd)
    [QuasiCompact X.hom] [QuasiSeparated X.hom]
    (hL' : (LineBundleClass.mk L').IsRelativelyGloballyGenerated Y.hom) :
    (LineBundleClass.mk L).IsRelativelyGloballyGenerated X.hom := by
  rw [← φ.pullback_mk_eq_mk_of_iso_descentData g.isPullback_act_snd e]
  exact hL'.pullback_of_commSq g.isPullback_hom.toCommSq

section RelativeProj

variable [Flat p] {D : DescentDatum p X} {Y : Over S} (g : Hom (baseChange p Y) D) [IsIso g.hom]
  {L : InvertibleSheaf X.left} (φ : D.ModuleDatum L.obj) {L' : InvertibleSheaf Y.left}
  (e : (qcohPseudofunctor.toDescentData
    (fun _ : Unit ↦ CategoryTheory.inv g.hom.left ≫ pullback.fst Y.hom p)).obj
      ((InvertibleSheaf.toQuasicoherent Y.left).obj L') ≅ φ.descentData g.isPullback_act_snd)
  [QuasiCompact Y.hom] [QuasiSeparated Y.hom] [QuasiCompact X.hom] [QuasiSeparated X.hom]

/-- **The morphism to the relative `Proj` of the section algebra is a base change of the descended
one.** In the situation of `ModuleDatum.pullbackSectionAlgebraIso`, with section algebras
`A = ⨁ₙ (X ⟶ S')_* Symⁿ L` and `A' = ⨁ₙ (Y ⟶ S)_* Symⁿ L'`, let `L'` be relatively globally
generated. The square formed by the quotient map `q : X ⟶ Y`, the morphisms `X ⟶ Proj_{S'}(A)` and
`Y ⟶ Proj_S(A')` to the relative `Proj`s of the section algebras, and the flat base change morphism
`Proj_{S'}(A) ⟶ Proj_S(A')` (`InvertibleSheaf.relativeProjSectionAlgebraPullbackHom`, at the
identification `q^* L' ≅ L` of `ModuleDatum.pullbackIsoOfIsoDescentData`) is cartesian: `X` is the
fibre product of `Y` and `Proj_{S'}(A)` over `Proj_S(A')`. -/
theorem ModuleDatum.isPullback_toRelativeProjSectionAlgebra
    (hL' : (LineBundleClass.mk L').IsRelativelyGloballyGenerated Y.hom) :
    IsPullback (CategoryTheory.inv g.hom.left ≫ pullback.fst Y.hom p)
      (InvertibleSheaf.toRelativeProjSectionAlgebra L X.hom
        (φ.isRelativelyGloballyGenerated_of_iso_descentData g e hL'))
      (InvertibleSheaf.toRelativeProjSectionAlgebra L' Y.hom hL')
      (InvertibleSheaf.relativeProjSectionAlgebraPullbackHom g.isPullback_hom L'
        (φ.pullbackIsoOfIsoDescentData g.isPullback_act_snd e)) :=
  InvertibleSheaf.isPullback_toRelativeProjSectionAlgebra _ _ hL' _ _

/-- **The image of the descended scheme in the relative `Proj` of the descended section
algebra.** If `p` is surjective, the image of `Y` in `Proj_S(A')` is the image under the flat base
change morphism `Proj_{S'}(A) ⟶ Proj_S(A')` of the image of `X` in `Proj_{S'}(A)`. -/
theorem ModuleDatum.range_toRelativeProjSectionAlgebra [Surjective p]
    (hL' : (LineBundleClass.mk L').IsRelativelyGloballyGenerated Y.hom) :
    Set.range (InvertibleSheaf.toRelativeProjSectionAlgebra L' Y.hom hL') =
      InvertibleSheaf.relativeProjSectionAlgebraPullbackHom g.isPullback_hom L'
          (φ.pullbackIsoOfIsoDescentData g.isPullback_act_snd e) ''
        Set.range (InvertibleSheaf.toRelativeProjSectionAlgebra L X.hom
          (φ.isRelativelyGloballyGenerated_of_iso_descentData g e hL')) :=
  have : Surjective (CategoryTheory.inv g.hom.left ≫ pullback.fst Y.hom p) :=
    MorphismProperty.of_isPullback g.isPullback_hom.flip ‹Surjective p›
  InvertibleSheaf.range_toRelativeProjSectionAlgebra _ _ hL' _ _

end RelativeProj

section BaseChange

variable {D : DescentDatum p X} {Y : Over S} (g : Hom (baseChange p Y) D) [IsIso g.hom]
  {L : InvertibleSheaf X.left} (φ : D.ModuleDatum L.obj) {L' : InvertibleSheaf Y.left}
  (e : (qcohPseudofunctor.toDescentData
    (fun _ : Unit ↦ CategoryTheory.inv g.hom.left ≫ pullback.fst Y.hom p)).obj
      ((InvertibleSheaf.toQuasicoherent Y.left).obj L') ≅ φ.descentData g.isPullback_act_snd)
  (t : T ⟶ S)

/-- The comparison of a descended polarisation with its pullback commutes with base change,
through the composition comparisons around the square of quotient maps. -/
theorem ModuleDatum.pullbackIsoOfIsoDescentData_baseChange_comm :
    (InvertibleSheaf.pullbackComp (pullback.fst X.hom (pullback.snd t p))
          (CategoryTheory.inv g.hom.left ≫ pullback.fst Y.hom p)).inv.app L' ≫
        (InvertibleSheaf.pullback (pullback.fst X.hom (pullback.snd t p))).map
          (φ.pullbackIsoOfIsoDescentData g.isPullback_act_snd e).hom =
      (eqToHom (congrArg InvertibleSheaf.pullback
        (g.pullback_fst_comp_inv_hom_left_comp_fst t))).app L' ≫
        (InvertibleSheaf.pullbackComp
          (CategoryTheory.inv (g.baseChangePullbackAlong t).hom.left ≫
            pullback.fst ((Over.pullback t).obj Y).hom (pullback.fst t p))
          (pullback.fst Y.hom t)).inv.app L' ≫
        ((φ.pullbackAlong t).pullbackIsoOfIsoDescentData
          (g.baseChangePullbackAlong t).isPullback_act_snd
          (φ.baseChangeInvertibleSheafDescentDataIso g e t)).hom := by
  apply ObjectProperty.hom_ext
  simp only [ObjectProperty.FullSubcategory.comp_hom]
  -- The module datum is on the module pullback, identified with the underlying line-bundle
  -- pullback by `InvertibleSheaf.pullback_obj_obj`.
  erw [ModuleDatum.pullbackIsoOfIsoDescentData_hom_hom
    (L := (InvertibleSheaf.pullback (pullback.fst X.hom (pullback.snd t p))).obj L)
    (φ.pullbackAlong t) (g.baseChangePullbackAlong t).isPullback_act_snd
    (φ.baseChangeInvertibleSheafDescentDataIso g e t)]
  rw [InvertibleSheaf.eqToHom_app_pullback_hom
    (g.pullback_fst_comp_inv_hom_left_comp_fst t) L']
  simp only [InvertibleSheaf.pullbackComp_inv_app_hom, InvertibleSheaf.pullback_map,
    ModuleDatum.pullbackIsoOfIsoDescentData_hom_hom,
    ModuleDatum.baseChangeInvertibleSheafDescentDataIso_hom_hom_hom,
    CategoryTheory.Functor.map_comp, Scheme.Modules.pullbackCompIsoOfCommSq_inv_app,
    Category.assoc]
  -- Read the transports in the ambient module category. Their types above retain the
  -- line-bundle wrappers, so simplification cannot match the identity laws directly.
  have key {C E : Type (u + 1)} [Category.{u} C] [Category.{u} E] (F : C ⥤ E)
      {M N : C} {A B K : E}
      (h : A ⟶ F.obj M) (i : A ≅ B) (j : K ≅ B) (d : M ⟶ N)
      (h₁ : F.obj M = F.obj M) (h₂ : M = M) (h₃ : N = N)
      (h₄ : F.obj N = F.obj N) (h₅ : K = K) (h₆ : F.obj N = F.obj N) :
      h ≫ eqToHom h₁ ≫ F.map (eqToHom h₂) ≫ F.map (d ≫ eqToHom h₃) ≫ eqToHom h₄ =
        i.hom ≫ j.inv ≫ eqToHom h₅ ≫ (j.hom ≫ i.inv ≫ h ≫ F.map d) ≫ eqToHom h₆ := by simp
  exact key (Scheme.Modules.pullback (pullback.fst X.hom (pullback.snd t p)))
    ((Scheme.Modules.pullbackComp (pullback.fst X.hom (pullback.snd t p))
      (CategoryTheory.inv g.hom.left ≫ pullback.fst Y.hom p)).inv.app L'.obj)
    ((Scheme.Modules.pullbackCongr
      (g.pullback_fst_comp_inv_hom_left_comp_fst t)).app L'.obj)
    ((Scheme.Modules.pullbackComp
      (CategoryTheory.inv (g.baseChangePullbackAlong t).hom.left ≫
        pullback.fst ((Over.pullback t).obj Y).hom (pullback.fst t p))
      (pullback.fst Y.hom t)).app L'.obj) (e.hom.hom ()).hom rfl rfl rfl rfl rfl rfl

end BaseChange

section Morphism

variable [Surjective p] [Flat p] [QuasiCompact p] {X₁ : Over S'} {D : DescentDatum p X}
  {D₁ : DescentDatum p X₁} (h : Hom D₁ D) {Y Y₁ : Over S} (g : Hom (baseChange p Y) D)
  [IsIso g.hom] (g₁ : Hom (baseChange p Y₁) D₁) [IsIso g₁.hom]

/-- **Descent of morphisms of polarised schemes, with the polarisations.** Along a surjective, flat
and quasi-compact `p : S' ⟶ S`, let `g : Y ×_S S' ≅ X` and `g₁ : Y₁ ×_S S' ≅ X₁` make the descent
data `D` and `D₁` effective, and let `L'` on `Y` and `L₁'` on `Y₁` be invertible sheaves descended
from module data `φ` on `L` and `φ₁` on `L₁`, compatible with `D` and `D₁`. This is the output of
`exists_baseChange_hom_isIso_and_isRelativelyAmple_invertibleSheaf_of_isRelativelyAmple`. A morphism
`h : D₁ ⟶ D` of descent data, together with an identification `ψ` of the descent data of `h^* L`
and of `L₁` along the quotient map of `D₁`, descends to the morphism `u = h.descendMap g₁ g`, and
`u` pulls the class of `L'` back to the class of `L₁'`. -/
theorem ModuleDatum.pullback_descendMap_mk_eq_mk {L : InvertibleSheaf X.left}
    (φ : D.ModuleDatum L.obj) {L₁ : InvertibleSheaf X₁.left} (φ₁ : D₁.ModuleDatum L₁.obj)
    {L' : InvertibleSheaf Y.left} {L₁' : InvertibleSheaf Y₁.left}
    (e : (qcohPseudofunctor.toDescentData
      (fun _ : Unit ↦ CategoryTheory.inv g.hom.left ≫ pullback.fst Y.hom p)).obj
        ((InvertibleSheaf.toQuasicoherent Y.left).obj L') ≅ φ.descentData g.isPullback_act_snd)
    (e₁ : (qcohPseudofunctor.toDescentData
      (fun _ : Unit ↦ CategoryTheory.inv g₁.hom.left ≫ pullback.fst Y₁.hom p)).obj
        ((InvertibleSheaf.toQuasicoherent Y₁.left).obj L₁') ≅
          φ₁.descentData g₁.isPullback_act_snd)
    (ψ : (φ.comapHom h).descentData g₁.isPullback_act_snd ≅ φ₁.descentData g₁.isPullback_act_snd) :
    LineBundleClass.pullback (h.descendMap g₁ g).left (LineBundleClass.mk L') =
      LineBundleClass.mk L₁' := by
  rw [LineBundleClass.pullback_mk, LineBundleClass.mk_eq_mk_iff]
  -- The underlying sheaf of the pulled-back invertible sheaf is the underlying sheaf of the
  -- quasi-coherent pullback of `L'` (`InvertibleSheaf.pullback_obj_obj`,
  -- `qcohPseudofunctor_map_toFunctor_obj_obj`), and `InvertibleSheaf.toQuasicoherent` only forgets
  -- invertibility.
  exact ⟨eqToIso (InvertibleSheaf.pullback_obj_obj _ L') ≪≫
    eqToIso (qcohPseudofunctor_map_toFunctor_obj_obj (h.descendMap g₁ g).left.op.toLoc
      ((InvertibleSheaf.toQuasicoherent Y.left).obj L')).symm ≪≫
    (QuasicoherentSheaf.toModules Y₁.left).mapIso
      (φ.descendMapPullbackIso h g g₁ φ₁ e e₁ ψ)⟩

end Morphism

end TauCeti.DescentDatum
