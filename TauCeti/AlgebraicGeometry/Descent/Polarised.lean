/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Descent.FiniteLocallyFreeSheaf.Fpqc
public import TauCeti.AlgebraicGeometry.Descent.ModuleDatum.PullFunctor
public import TauCeti.AlgebraicGeometry.Descent.RelativelyAmple
public import TauCeti.AlgebraicGeometry.LineBundle.SectionAlgebra
public import TauCeti.AlgebraicGeometry.Sites.Fpqc

/-!
# Polarised descent, with the polarisation

Along a surjective, flat and quasi-compact `p : S' ⟶ S`, a descent datum `D` on a scheme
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
`φ.pullbackAlong t` (`TauCeti.DescentDatum.ModuleDatum.baseChangeDescentDataIso`).

The section algebras of the polarisation and of the descended polarisation are related by base
change. The quotient map `q : X ⟶ Y` is a base change of the flat `p`, and `q^* L' ≅ L`
(`TauCeti.DescentDatum.ModuleDatum.pullbackIsoOfIsoDescentData`), so flat base change of section
algebras (`TauCeti.AlgebraicGeometry.InvertibleSheaf.sectionAlgebraBaseChangeIso`) identifies the
section algebra `⨁ₙ (X ⟶ S')_* Symⁿ L` of the polarisation, with its multiplication, with the
pullback along `p` of the section algebra `⨁ₙ (Y ⟶ S)_* Symⁿ L'` of the descended polarisation
(`TauCeti.DescentDatum.ModuleDatum.pullbackSectionAlgebraIso`). The compatibility of this
identification with the descent datum `φ` is not proved here. SGA 1, Exposé VIII, §7 uses this
graded quasicoherent algebra; when the descended polarisation is relatively ample, the descended
scheme is an open subscheme of its relative `Proj` (all of it when the scheme is proper).

Morphisms descend together with the polarisations. Let `D` and `D₁` be effective with descended
schemes `Y` and `Y₁` and polarisations `L'` and `L₁'` descended from module data `φ` on `L` and
`φ₁` on `L₁`. A morphism `h : D₁ ⟶ D` of descent data descends to `u : Y₁ ⟶ Y` over `S`
(`TauCeti.DescentDatum.Hom.descendMap`), and `u^* L'` is the invertible sheaf descended from the
pulled-back module datum `φ.comapHom h` on `h^* L`
(`TauCeti.DescentDatum.ModuleDatum.descendMapDescentDataIso`). By fpqc descent of morphisms of
quasi-coherent sheaves, an identification of the descent data of `h^* L` and of `L₁` therefore
descends to `u^* L' ≅ L₁'` (`TauCeti.DescentDatum.ModuleDatum.descendMapPullbackIso`).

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
* `TauCeti.DescentDatum.ModuleDatum.descendMapPullbackIso` and
  `TauCeti.DescentDatum.ModuleDatum.pullback_descendMap_mk_eq_mk`: **descent of morphisms of
  polarised schemes**. The morphism descended from a morphism of descent data pulls the descended
  quasi-coherent sheaf, and in particular the descended polarisation, back to the descended one,
  as soon as their descent data correspond.
* `TauCeti.DescentDatum.ModuleDatum.pullbackSectionAlgebraIso`: **base change of the section
  algebra**. The section algebra of the polarisation is the pullback of the section algebra of the
  descended polarisation, as graded quasicoherent algebras (`pullbackSectionAlgebraIso_hom`); its
  compatibility with the descent datum is not proved here.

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

/-- **Polarised descent, with the polarisation.** Along a surjective, flat and quasi-compact
`p : S' ⟶ S`, let `D` be a descent datum on `X ⟶ S'` and `L` a relatively ample invertible sheaf on
`X` with a compatible descent datum `φ`. Then `D` is effective, with descended scheme `Y ⟶ S` and
`g : Y ×_S S' ≅ X`, and `L` descends along the quotient map `X ≅ Y ×_S S' ⟶ Y` to an invertible
sheaf `L'` on `Y`, relatively ample over `S`: the canonical descent datum of `L'` along the quotient
map is isomorphic to the one given by `φ`. -/
theorem exists_baseChange_hom_isIso_and_isRelativelyAmple_invertibleSheaf_of_isRelativelyAmple
    [Surjective p] [Flat p] [QuasiCompact p] (D : DescentDatum p X) (L : InvertibleSheaf X.left)
    (φ : D.ModuleDatum L.obj) (hL : (LineBundleClass.mk L).IsRelativelyAmple X.hom) :
    ∃ (Y : Over S) (g : Hom (baseChange p Y) D) (_ : IsIso g.hom) (L' : InvertibleSheaf Y.left),
      (LineBundleClass.mk L').IsRelativelyAmple Y.hom ∧
        Nonempty ((qcohPseudofunctor.toDescentData
          (fun _ : Unit ↦ CategoryTheory.inv g.hom.left ≫ pullback.fst Y.hom p)).obj
            ((InvertibleSheaf.toQuasicoherent Y.left).obj L') ≅
          φ.descentData g.isPullback_act_snd) := by
  obtain ⟨Y, g, hg⟩ := exists_baseChange_hom_isIso_of_invertibleSheaf_of_isRelativelyAmple D L φ hL
  obtain ⟨L', ⟨e⟩⟩ := exists_invertibleSheaf_nonempty_iso_of_mem_fpqcTopology _
    (Scheme.Hom.ofArrows_mem_fpqcTopology _) (φ.descentData g.isPullback_act_snd)
    fun i ↦ (φ.descentData_obj_obj _ i).symm ▸ L.property
  refine ⟨Y, g, hg, L', ?_, ⟨e⟩⟩
  rw [← LineBundleClass.isRelativelyAmple_pullback_iff_of_isPullback g.isPullback_hom,
    φ.pullback_mk_eq_mk_of_iso_descentData _ e]
  exact hL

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
  -- The quasi-coherent form of the pulled-back invertible sheaf and the quasi-coherent pullback
  -- of `L'` have the same underlying sheaf of modules, by `InvertibleSheaf.pullback_obj_obj` and
  -- `qcohPseudofunctor_map_toFunctor_obj_obj`.
  refine ⟨?_, ⟨(qcohPseudofunctor.toDescentData _).mapIso
    (ObjectProperty.isoMk _ (eqToIso (InvertibleSheaf.pullback_obj_obj (pullback.fst Y.hom t) L') ≪≫
      eqToIso (qcohPseudofunctor_map_toFunctor_obj_obj (pullback.fst Y.hom t).op.toLoc
        ((InvertibleSheaf.toQuasicoherent Y.left).obj L')).symm)) ≪≫
    ModuleDatum.baseChangeDescentDataIso g t φ e⟩⟩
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
followed by the identification `q^* L' ≅ L` (`ModuleDatum.pullbackIsoOfIsoDescentData`). Its
compatibility with the descent datum `φ` is not proved here. -/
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

section Morphism

variable [Surjective p] [Flat p] [QuasiCompact p] {X₁ : Over S'} {D : DescentDatum p X}
  {D₁ : DescentDatum p X₁} (h : Hom D₁ D) {Y Y₁ : Over S} (g : Hom (baseChange p Y) D)
  [IsIso g.hom] (g₁ : Hom (baseChange p Y₁) D₁) [IsIso g₁.hom]

/-- **Descended sheaves along a descended morphism.** Along a surjective, flat and quasi-compact
`p : S' ⟶ S`, let `g : Y ×_S S' ≅ X` and `g₁ : Y₁ ×_S S' ≅ X₁` make the descent data `D` and `D₁`
effective, and let `h : D₁ ⟶ D` be a morphism of descent data, with descended morphism
`u = h.descendMap g₁ g : Y₁ ⟶ Y`. Let `E` on `Y` and `E₁` on `Y₁` be quasi-coherent sheaves
descended, through `e` and `e₁`, from module data `φ` on `M` and `φ₁` on `M₁` compatible with `D`
and `D₁`. An isomorphism `ψ` between the descent data of `φ.comapHom h` on `h^* M` and of `φ₁` along
the quotient map of `D₁` descends to an isomorphism `u^* E ≅ E₁`, characterized by
`toDescentData_map_descendMapPullbackIso_hom`. -/
def ModuleDatum.descendMapPullbackIso {M : X.left.Modules} [M.IsQuasicoherent]
    (φ : D.ModuleDatum M) {M₁ : X₁.left.Modules} [M₁.IsQuasicoherent] (φ₁ : D₁.ModuleDatum M₁)
    {E : QuasicoherentSheaf Y.left} {E₁ : QuasicoherentSheaf Y₁.left}
    (e : (qcohPseudofunctor.toDescentData
      (fun _ : Unit ↦ CategoryTheory.inv g.hom.left ≫ pullback.fst Y.hom p)).obj E ≅
        φ.descentData g.isPullback_act_snd)
    (e₁ : (qcohPseudofunctor.toDescentData
      (fun _ : Unit ↦ CategoryTheory.inv g₁.hom.left ≫ pullback.fst Y₁.hom p)).obj E₁ ≅
        φ₁.descentData g₁.isPullback_act_snd)
    (ψ : (φ.comapHom h).descentData g₁.isPullback_act_snd ≅ φ₁.descentData g₁.isPullback_act_snd) :
    (qcohPseudofunctor.map (h.descendMap g₁ g).left.op.toLoc).toFunctor.obj E ≅ E₁ :=
  (qcohPseudofunctor.fullyFaithfulToDescentData _ (Scheme.Hom.ofArrows_mem_fpqcTopology
    (CategoryTheory.inv g₁.hom.left ≫ pullback.fst Y₁.hom p))).preimageIso
      (ModuleDatum.descendMapDescentDataIso h g g₁ φ e ≪≫ ψ ≪≫ e₁.symm)

/-- On canonical descent data along the quotient map of `D₁`, the isomorphism
`descendMapPullbackIso` is the composite of `descendMapDescentDataIso`, `ψ` and `e₁⁻¹`. -/
@[simp]
lemma ModuleDatum.toDescentData_map_descendMapPullbackIso_hom {M : X.left.Modules}
    [M.IsQuasicoherent] (φ : D.ModuleDatum M) {M₁ : X₁.left.Modules} [M₁.IsQuasicoherent]
    (φ₁ : D₁.ModuleDatum M₁) {E : QuasicoherentSheaf Y.left} {E₁ : QuasicoherentSheaf Y₁.left}
    (e : (qcohPseudofunctor.toDescentData
      (fun _ : Unit ↦ CategoryTheory.inv g.hom.left ≫ pullback.fst Y.hom p)).obj E ≅
        φ.descentData g.isPullback_act_snd)
    (e₁ : (qcohPseudofunctor.toDescentData
      (fun _ : Unit ↦ CategoryTheory.inv g₁.hom.left ≫ pullback.fst Y₁.hom p)).obj E₁ ≅
        φ₁.descentData g₁.isPullback_act_snd)
    (ψ : (φ.comapHom h).descentData g₁.isPullback_act_snd ≅ φ₁.descentData g₁.isPullback_act_snd) :
    (qcohPseudofunctor.toDescentData
      (fun _ : Unit ↦ CategoryTheory.inv g₁.hom.left ≫ pullback.fst Y₁.hom p)).map
        (φ.descendMapPullbackIso h g g₁ φ₁ e e₁ ψ).hom =
      (ModuleDatum.descendMapDescentDataIso h g g₁ φ e).hom ≫ ψ.hom ≫ e₁.inv :=
  Functor.FullyFaithful.map_preimage _ _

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
    (ObjectProperty.ι (SheafOfModules.isQuasicoherent Y₁.left.ringCatSheaf)).mapIso
      (φ.descendMapPullbackIso h g g₁ φ₁ e e₁ ψ)⟩

end Morphism

end TauCeti.DescentDatum
