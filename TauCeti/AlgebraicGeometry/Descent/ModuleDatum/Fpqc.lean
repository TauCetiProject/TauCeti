/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Descent.ModuleDatum.PullFunctor
public import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.Fpqc
public import TauCeti.AlgebraicGeometry.Sites.Fpqc

/-!
# Fpqc descent of quasi-coherent sheaves along descended morphisms

Along a surjective, flat and quasi-compact `p : S' ⟶ S`, let `D` and `D₁` be effective descent
data with descended schemes `Y` and `Y₁`, and let `h : D₁ ⟶ D` be a morphism of descent data,
with descended morphism `u : Y₁ ⟶ Y` (`TauCeti.DescentDatum.Hom.descendMap`). Let `E` on `Y` and
`E₁` on `Y₁` be quasi-coherent sheaves descended from module data `φ` and `φ₁`. The pullback
`u^* E` is the sheaf descended from the pulled-back module datum `φ.comapHom h`
(`TauCeti.DescentDatum.ModuleDatum.descendMapDescentDataIso`). The quotient map of `D₁` is a base
change of `p`, so it is an fpqc covering, along which quasi-coherent sheaves satisfy descent
(`TauCeti.AlgebraicGeometry.Descent.qcohPseudofunctor_isStack_fpqcTopology`); the canonical functor
to descent data is therefore fully faithful. Hence an identification of the descent data of
`φ.comapHom h` and of `φ₁` descends to an isomorphism `u^* E ≅ E₁`.

## Main declarations

* `TauCeti.DescentDatum.ModuleDatum.descendMapPullbackIso`: **descent of quasi-coherent sheaves
  along a descended morphism**. The morphism descended from a morphism of descent data pulls the
  descended quasi-coherent sheaf back to the descended one, as soon as their descent data
  correspond; it is characterized on descent data by
  `TauCeti.DescentDatum.ModuleDatum.toDescentData_map_descendMapPullbackIso_hom`.

## References

* A. Grothendieck, *Revêtements étales et groupe fondamental* (SGA 1), Exposé VIII, §1.
* The Stacks Project, Chapter *Descent*, Section *Descent of quasi-coherent sheaves*.
-/

public noncomputable section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
  TauCeti.AlgebraicGeometry.Descent

universe u

namespace TauCeti.DescentDatum

variable {S S' : Scheme.{u}} {p : S' ⟶ S} [Surjective p] [Flat p] [QuasiCompact p] {X X₁ : Over S'}
  {D : DescentDatum p X} {D₁ : DescentDatum p X₁} (h : Hom D₁ D) {Y Y₁ : Over S}
  (g : Hom (baseChange p Y) D) [IsIso g.hom] (g₁ : Hom (baseChange p Y₁) D₁) [IsIso g₁.hom]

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

end TauCeti.DescentDatum
