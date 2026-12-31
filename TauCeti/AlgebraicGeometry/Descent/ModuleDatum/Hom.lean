/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Inserter.Basic
public import TauCeti.AlgebraicGeometry.Descent.ModuleDatum.Effective
public import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.Prestack
import TauCeti.AlgebraicGeometry.Modules.Pullback.Fpqc

/-!
# Morphisms of descent data on sheaves of modules, and their descent

Let `D` be a descent datum relative to `p : S' ⟶ S` on `X ⟶ S'`, with action
`D.act : S' ×_S X ⟶ X`, and let `φ : D.act^* M ≅ pr₂^* M` and `ψ : D.act^* N ≅ pr₂^* N` be
compatible descent data on sheaves of modules `M` and `N` on `X`
(`TauCeti.DescentDatum.ModuleDatum`). A morphism `φ ⟶ ψ` is a morphism `a : M ⟶ N` with
`D.act^* a ≫ ψ = φ ≫ pr₂^* a`. These are the morphisms `φ.toInserter ⟶ ψ.toInserter` of Mathlib's
inserter category `CategoryTheory.Inserter` of the pullback functors `D.act^*` and `pr₂^*`, between
the objects `(M, φ)` and `(N, ψ)` (`TauCeti.DescentDatum.ModuleDatum.toInserter`). Their
identities, composites and inverses are those of that category, where a morphism is an isomorphism
exactly when its underlying morphism of sheaves of modules is one
(`CategoryTheory.Inserter.isIso_iff`).

Suppose that `q : X ⟶ T` identifies the action space with the kernel pair `X ×_T X`, as the quotient
map of an effective `D` does, and that `M` and `N` are quasi-coherent. Then `φ` and `ψ` are descent
data along `q` (`TauCeti.DescentDatum.ModuleDatum.descentData`), and the morphisms `φ ⟶ ψ` are
exactly the morphisms between these
(`TauCeti.DescentDatum.ModuleDatum.homEquivDescentDataHom`): compatibility with the gluing morphisms
need only be checked on the action space, which is the kernel pair of `q`.

If moreover `q` generates a covering sieve of the fpqc topology, then pullback along `q` is fully
faithful from quasi-coherent sheaves on `T` into descent data, since quasi-coherent sheaves form a
prestack for the fpqc topology. Hence, for quasi-coherent sheaves `E` and `F` on `T` descended
from `φ` and `ψ`, the morphisms `E ⟶ F` are the morphisms `φ ⟶ ψ`
(`TauCeti.DescentDatum.ModuleDatum.descendHomEquiv`). That any two quasi-coherent sheaves `E` and
`F` descended from `φ` are isomorphic by a unique isomorphism compatible with the chosen
identifications `q^* E ≅ M` and `q^* F ≅ M` is the case of the family with one member `q` of
`TauCeti.AlgebraicGeometry.Descent.existsUnique_iso_pullback_map_hom_eq_of_mem_fpqcTopology`. With
`M` a relatively ample invertible sheaf this is the uniqueness of the descended polarisation in
polarised descent, again up to a unique isomorphism compatible with these identifications.
A quasi-compact fpqc cover generates such a sieve by
`AlgebraicGeometry.Scheme.Hom.ofArrows_mem_fpqcTopology`. The quotient map of a descent datum
effective along an fpqc cover `p` is an fpqc cover, since the square of the quotient exhibits it as
a base change of `p` (`TauCeti.AlgebraicGeometry.IsFpqcCover.isStableUnderBaseChange`).

SGA 1 takes a faithfully flat quasi-compact morphism `S' ⟶ S`, sheaves on `S'`, and descent data on
`S' ×_S S'`. The Stacks Project takes an arbitrary fpqc covering family, whose members need not be
quasi-compact. The statements here are the full faithfulness in the Stacks result for a family
with one member `q`, which is only required to generate a covering sieve of the fpqc topology, as
it does when `{q}` is an fpqc covering. The sheaves live on a scheme `X` with a descent datum, and
the kernel pair `X ×_T X` is presented by the action space of `D`, since that is the form in which
polarised descent produces them.

## Main declarations

* `TauCeti.DescentDatum.ModuleDatum.toInserter`: a descent datum on a sheaf of modules as an object
  of the inserter category of the two pullback functors, whose morphisms are the morphisms of
  descent data on sheaves of modules.
* `TauCeti.DescentDatum.ModuleDatum.homEquivDescentDataHom`: they are the morphisms of the
  associated descent data along a quotient map.
* `TauCeti.DescentDatum.ModuleDatum.descendHomEquiv`: **descent of morphisms**. Along a quotient
  map generating a covering sieve of the fpqc topology, they are the morphisms between the
  descended sheaves.

## References

* A. Grothendieck, *Revêtements étales et groupe fondamental* (SGA 1), Exposé VIII, Théorème 1.1,
  p. 153 of the edition of 2003: a faithfully flat quasi-compact morphism is a morphism of
  effective descent for quasi-coherent sheaves. The full faithfulness in that statement is what is
  used here.
* The Stacks Project, Chapter *Descent*, Section *Fpqc descent of quasi-coherent sheaves*,
  Proposition 35.5.2, Tag 023T.
-/

public noncomputable section

open CategoryTheory Limits AlgebraicGeometry Opposite
  Pseudofunctor.LocallyDiscreteOpToCat TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Descent

universe u

namespace TauCeti.DescentDatum.ModuleDatum

variable {S S' T : Scheme.{u}} {p : S' ⟶ S} {X : Over S'} {D : DescentDatum p X}
  {M N P : X.left.Modules}

/-- The second projection `S' ×_S X ⟶ X`. -/
local notation "pr₂" => pullback.snd p (X.hom ≫ p)

-- Exposed: a morphism `a : φ.toInserter ⟶ ψ.toInserter` has `a.hom : M ⟶ N` only once the
-- underlying objects reduce to `M` and `N`.
/-- A descent datum `φ` on a sheaf of modules `M`, compatible with `D`, as an object of the
inserter category of the pullback functors along the action and along the second projection: the
sheaf `M` with the morphism `D.act^* M ⟶ pr₂^* M` of `φ`. A morphism `φ.toInserter ⟶ ψ.toInserter`
is a morphism of descent data from `φ` on `M` to `ψ` on `N`: a morphism `M ⟶ N` whose pullbacks
along the action and along the second projection are intertwined by the isomorphisms of `φ` and
`ψ`. -/
@[expose] def toInserter (φ : D.ModuleDatum M) :
    Inserter (Scheme.Modules.pullback D.act) (Scheme.Modules.pullback pr₂) where
  obj := M
  hom := φ.iso.hom

/-- The sheaf of modules underlying `φ.toInserter` is the one carrying `φ`. -/
@[simp]
lemma toInserter_obj (φ : D.ModuleDatum M) : φ.toInserter.obj = M :=
  (rfl)

/-- The structure morphism of `φ.toInserter` is the isomorphism of `φ`. -/
@[simp]
lemma toInserter_hom (φ : D.ModuleDatum M) : φ.toInserter.hom = φ.iso.hom :=
  (rfl)

variable [M.IsQuasicoherent] [N.IsQuasicoherent] [P.IsQuasicoherent] {q : X.left ⟶ T}
  (φ : D.ModuleDatum M) (ψ : D.ModuleDatum N) (χ : D.ModuleDatum P)
  (hq : IsPullback D.act (pullback.snd p (X.hom ≫ p)) q q)

/-- A morphism `a` of quasi-coherent sheaves from `M` to `N` commutes with the gluing morphisms
`qcohHom φ` and `qcohHom ψ` on the action space if and only if its underlying morphism of sheaves
of modules commutes with the isomorphisms of `φ` and `ψ`. -/
lemma map_comp_qcohHom_eq_iff
    (a : (⟨M, inferInstance⟩ : QuasicoherentSheaf X.left) ⟶ ⟨N, inferInstance⟩) :
    (qcohPseudofunctor.map D.act.op.toLoc).toFunctor.map a ≫ qcohHom ψ =
        qcohHom φ ≫ (qcohPseudofunctor.map (pr₂).op.toLoc).toFunctor.map a ↔
      (Scheme.Modules.pullback D.act).map a.hom ≫ ψ.iso.hom =
        φ.iso.hom ≫ (Scheme.Modules.pullback pr₂).map a.hom := by
  rw [← qcohHom_hom φ, ← qcohHom_hom ψ]
  exact qcohPseudofunctor_map_comp_eq_comp_map_iff a a (qcohHom φ) (qcohHom ψ)

/-- A morphism of descent data `a : φ.toInserter ⟶ ψ.toInserter` on quasi-coherent sheaves is a
morphism between the descent data `φ.descentData hq` and `ψ.descentData hq` along a quotient map
`q` of `D`: on the action space, which is the kernel pair of `q`, the two compatibilities are the
same. -/
def descentDataHom (a : φ.toInserter ⟶ ψ.toInserter) : φ.descentData hq ⟶ ψ.descentData hq :=
  Pseudofunctor.DescentData.homMkOfIsPullback (fun _ ↦ ObjectProperty.homMk a.hom)
    (fun _ _ ↦ hq) fun _ _ ↦ by
      rw [descentData_hom_act_snd, descentData_hom_act_snd]
      exact (map_comp_qcohHom_eq_iff φ ψ (ObjectProperty.homMk a.hom)).mpr a.comm

/-- The underlying morphism of `descentDataHom φ ψ hq a` is that of `a`. -/
@[simp]
lemma descentDataHom_hom_hom (a : φ.toInserter ⟶ ψ.toInserter) :
    ((descentDataHom φ ψ hq a).hom ()).hom = a.hom :=
  congrArg InducedCategory.Hom.hom (Pseudofunctor.DescentData.homMkOfIsPullback_hom
    (D₁ := φ.descentData hq) (D₂ := ψ.descentData hq) (fun _ ↦ ObjectProperty.homMk a.hom)
    (fun _ _ ↦ hq) _ ())

/-- The morphism of descent data along `q` given by the identity of `φ.toInserter` is the
identity. -/
@[simp]
lemma descentDataHom_id : descentDataHom φ φ hq (𝟙 φ.toInserter) = 𝟙 (φ.descentData hq) :=
  qcohDescentData_hom_ext fun _ ↦ ((descentDataHom_hom_hom φ φ hq _).trans
    (Inserter.id_hom _)).trans ((congrArg InducedCategory.Hom.hom
      (Pseudofunctor.DescentData.id_hom (φ.descentData hq) ())).trans
        (ObjectProperty.FullSubcategory.id_hom _
          (⟨M, inferInstance⟩ : QuasicoherentSheaf X.left))).symm

/-- The morphism of descent data along `q` given by a composite is the composite. -/
@[simp]
lemma descentDataHom_comp (a : φ.toInserter ⟶ ψ.toInserter) (b : ψ.toInserter ⟶ χ.toInserter) :
    descentDataHom φ χ hq (a ≫ b) = descentDataHom φ ψ hq a ≫ descentDataHom ψ χ hq b :=
  qcohDescentData_hom_ext fun _ ↦
    ((descentDataHom_hom_hom φ χ hq _).trans (Inserter.comp_hom a b)).trans
      ((qcohDescentData_comp_hom_hom _ _ ()).trans (congrArg₂ (· ≫ ·)
        (descentDataHom_hom_hom φ ψ hq a) (descentDataHom_hom_hom ψ χ hq b))).symm

/-- Every morphism between the descent data `φ.descentData hq` and `ψ.descentData hq` along a
quotient map `q` of `D` is a morphism of descent data `φ.toInserter ⟶ ψ.toInserter`: its
compatibility with the gluing morphisms on the action space is the compatibility with `φ` and
`ψ`. -/
def ofDescentDataHom (f : φ.descentData hq ⟶ ψ.descentData hq) : φ.toInserter ⟶ ψ.toInserter where
  hom := (f.hom ()).hom
  comm := by
    have h := f.comm (D.act ≫ q) (i₁ := ()) (i₂ := ()) D.act pr₂ rfl hq.w.symm
    rw [descentData_hom_act_snd, descentData_hom_act_snd] at h
    rw [toInserter_hom, toInserter_hom]
    exact (map_comp_qcohHom_eq_iff φ ψ (f.hom ())).mp h

/-- The underlying morphism of `ofDescentDataHom φ ψ hq f` is that of `f`. -/
@[simp]
lemma ofDescentDataHom_hom (f : φ.descentData hq ⟶ ψ.descentData hq) :
    (ofDescentDataHom φ ψ hq f).hom = (f.hom ()).hom :=
  (rfl)

/-- `ofDescentDataHom` is a left inverse of `descentDataHom`. -/
@[simp]
lemma ofDescentDataHom_descentDataHom (a : φ.toInserter ⟶ ψ.toInserter) :
    ofDescentDataHom φ ψ hq (descentDataHom φ ψ hq a) = a :=
  Inserter.hom_ext ((ofDescentDataHom_hom φ ψ hq _).trans (descentDataHom_hom_hom φ ψ hq a))

/-- `ofDescentDataHom` is a right inverse of `descentDataHom`. -/
@[simp]
lemma descentDataHom_ofDescentDataHom (f : φ.descentData hq ⟶ ψ.descentData hq) :
    descentDataHom φ ψ hq (ofDescentDataHom φ ψ hq f) = f :=
  qcohDescentData_hom_ext fun _ ↦
    (descentDataHom_hom_hom φ ψ hq _).trans (ofDescentDataHom_hom φ ψ hq f)

/-- `ofDescentDataHom` sends the identity of `φ.descentData hq` to the identity. -/
@[simp]
lemma ofDescentDataHom_id : ofDescentDataHom φ φ hq (𝟙 (φ.descentData hq)) = 𝟙 φ.toInserter := by
  rw [← descentDataHom_id, ofDescentDataHom_descentDataHom]

/-- `ofDescentDataHom` sends a composite to the composite. -/
@[simp]
lemma ofDescentDataHom_comp (f : φ.descentData hq ⟶ ψ.descentData hq)
    (g : ψ.descentData hq ⟶ χ.descentData hq) :
    ofDescentDataHom φ χ hq (f ≫ g) = ofDescentDataHom φ ψ hq f ≫ ofDescentDataHom ψ χ hq g := by
  rw [← ofDescentDataHom_descentDataHom φ χ hq (_ ≫ _), descentDataHom_comp,
    descentDataHom_ofDescentDataHom, descentDataHom_ofDescentDataHom]

/-- `ofDescentDataHom` sends an isomorphism of descent data along `q` to an isomorphism. -/
instance isIso_ofDescentDataHom (f : φ.descentData hq ⟶ ψ.descentData hq) [IsIso f] :
    IsIso (ofDescentDataHom φ ψ hq f) := by
  rw [Inserter.isIso_iff, ofDescentDataHom_hom, ← asIso_hom f, ← qcohDescentDataIsoApp_hom]
  exact (qcohDescentDataIsoApp (asIso f) ()).isIso_hom

/-- `ofDescentDataHom` sends the inverse of an isomorphism to the inverse. -/
@[simp]
lemma ofDescentDataHom_inv (f : φ.descentData hq ⟶ ψ.descentData hq) [IsIso f] :
    ofDescentDataHom ψ φ hq (inv f) = inv (ofDescentDataHom φ ψ hq f) :=
  IsIso.eq_inv_of_hom_inv_id <| by
    rw [← ofDescentDataHom_comp, IsIso.hom_inv_id, ofDescentDataHom_id]

/-- Morphisms of descent data `φ.toInserter ⟶ ψ.toInserter` on quasi-coherent sheaves are the
morphisms between the descent data `φ.descentData hq` and `ψ.descentData hq` along a quotient map
`q` of `D`. -/
def homEquivDescentDataHom :
    (φ.toInserter ⟶ ψ.toInserter) ≃ (φ.descentData hq ⟶ ψ.descentData hq) where
  toFun := descentDataHom φ ψ hq
  invFun := ofDescentDataHom φ ψ hq
  left_inv := ofDescentDataHom_descentDataHom φ ψ hq
  right_inv := descentDataHom_ofDescentDataHom φ ψ hq

/-- `homEquivDescentDataHom` sends a morphism of descent data to `descentDataHom`. -/
@[simp]
lemma homEquivDescentDataHom_apply (a : φ.toInserter ⟶ ψ.toInserter) :
    homEquivDescentDataHom φ ψ hq a = descentDataHom φ ψ hq a :=
  (rfl)

/-- The inverse of `homEquivDescentDataHom` is `ofDescentDataHom`. -/
@[simp]
lemma homEquivDescentDataHom_symm_apply (f : φ.descentData hq ⟶ ψ.descentData hq) :
    (homEquivDescentDataHom φ ψ hq).symm f = ofDescentDataHom φ ψ hq f :=
  (rfl)

/-- The morphism between the descent data along a quotient map `q` of `D` given by an isomorphism
of descent data `a : φ.toInserter ⟶ ψ.toInserter` on quasi-coherent sheaves is an isomorphism. -/
instance isIso_descentDataHom (a : φ.toInserter ⟶ ψ.toInserter) [IsIso a] :
    IsIso (descentDataHom φ ψ hq a) :=
  ⟨descentDataHom ψ φ hq (inv a),
    by rw [← descentDataHom_comp, IsIso.hom_inv_id, descentDataHom_id],
    by rw [← descentDataHom_comp, IsIso.inv_hom_id, descentDataHom_id]⟩

/-- The morphism of descent data along `q` given by the inverse of an isomorphism is the inverse. -/
@[simp]
lemma descentDataHom_inv (a : φ.toInserter ⟶ ψ.toInserter) [IsIso a] :
    descentDataHom ψ φ hq (inv a) = inv (descentDataHom φ ψ hq a) :=
  IsIso.eq_inv_of_hom_inv_id <| by
    rw [← descentDataHom_comp, IsIso.hom_inv_id, descentDataHom_id]

section Descent

variable {E F : QuasicoherentSheaf T}
  (hc : Sieve.ofArrows (fun _ : Unit ↦ X.left) (fun _ ↦ q) ∈ Scheme.fpqcTopology T)
  (e : (qcohPseudofunctor.toDescentData (fun _ : Unit ↦ q)).obj E ≅ φ.descentData hq)
  (e' : (qcohPseudofunctor.toDescentData (fun _ : Unit ↦ q)).obj F ≅ ψ.descentData hq)

/-- **Descent of morphisms of quasi-coherent sheaves.** Let the quotient map `q : X ⟶ T` of the
descent datum `D` generate a covering sieve of the fpqc topology, and let the quasi-coherent
sheaves `E` and `F` on `T` be descended from the module data `φ` on `M` and `ψ` on `N`: their
canonical descent data along `q` are isomorphic to `φ.descentData hq` and `ψ.descentData hq`. Then
the morphisms `E ⟶ F` are the morphisms of descent data `φ.toInserter ⟶ ψ.toInserter`, that is, the
morphisms `M ⟶ N` compatible with `φ` and `ψ`. -/
def descendHomEquiv : (φ.toInserter ⟶ ψ.toInserter) ≃ (E ⟶ F) :=
  (homEquivDescentDataHom φ ψ hq).trans ((Iso.homCongr e e').symm.trans
    (qcohPseudofunctor.fullyFaithfulToDescentData (fun _ : Unit ↦ q) hc).homEquiv.symm)

/-- The morphism descended from `a : φ.toInserter ⟶ ψ.toInserter` is the preimage, under pullback
along `q` into descent data, of `a` conjugated by the identifications of the descent data of `E`
and `F` with those of `φ` and `ψ`. -/
lemma descendHomEquiv_apply (a : φ.toInserter ⟶ ψ.toInserter) :
    descendHomEquiv φ ψ hq hc e e' a = (qcohPseudofunctor.fullyFaithfulToDescentData
      (fun _ : Unit ↦ q) hc).preimage (e.hom ≫ descentDataHom φ ψ hq a ≫ e'.inv) :=
  -- Unfolds `descendHomEquiv`: a composite of `homEquivDescentDataHom`, conjugation by `e` and
  -- `e'` (`Iso.homCongr_symm`, `Iso.homCongr_apply`), and the inverse of the bijection of a fully
  -- faithful functor.
  (rfl)

/-- The morphism of descent data given by a morphism `b : E ⟶ F` of descended sheaves is the
canonical morphism of descent data of `b`, conjugated by the identifications of the descent data
of `E` and `F` with those of `φ` and `ψ`. -/
lemma descendHomEquiv_symm_apply (b : E ⟶ F) :
    (descendHomEquiv φ ψ hq hc e e').symm b = ofDescentDataHom φ ψ hq
      (e.inv ≫ (qcohPseudofunctor.toDescentData (fun _ : Unit ↦ q)).map b ≫ e'.hom) :=
  -- Unfolds the inverse of `descendHomEquiv`: the bijection of a fully faithful functor,
  -- conjugation by `e` and `e'` (`Iso.homCongr_apply`), and `homEquivDescentDataHom_symm_apply`.
  (rfl)

/-- The canonical morphism of descent data along `q` given by the morphism descended from
`a : φ.toInserter ⟶ ψ.toInserter` is `a`, up to the identifications of the descent data of `E` and
`F` with those of `φ` and `ψ`. -/
@[simp]
lemma toDescentData_map_descendHomEquiv (a : φ.toInserter ⟶ ψ.toInserter) :
    (qcohPseudofunctor.toDescentData (fun _ : Unit ↦ q)).map (descendHomEquiv φ ψ hq hc e e' a) =
      e.hom ≫ descentDataHom φ ψ hq a ≫ e'.inv := by
  rw [descendHomEquiv_apply]
  exact Functor.FullyFaithful.map_preimage _ _

/-- The pullback along the quotient map of the morphism descended from
`a : φ.toInserter ⟶ ψ.toInserter` is `a`, up to the identifications `q^* E ≅ M` and `q^* F ≅ N`. -/
@[simp]
lemma pullback_map_descendHomEquiv_hom (a : φ.toInserter ⟶ ψ.toInserter) :
    (Scheme.Modules.pullback q).map (descendHomEquiv φ ψ hq hc e e' a).hom =
      (e.hom.hom ()).hom ≫ a.hom ≫ (e'.inv.hom ()).hom := by
  rw [← qcohPseudofunctor_toDescentData_map_hom_hom (fun _ : Unit ↦ q) _ (),
    toDescentData_map_descendHomEquiv]
  exact (qcohDescentData_comp_hom_hom _ _ ()).trans (congrArg ((e.hom.hom ()).hom ≫ ·)
    ((qcohDescentData_comp_hom_hom _ _ ()).trans
      (congrArg (· ≫ (e'.inv.hom ()).hom) (descentDataHom_hom_hom φ ψ hq a))))

/-- The morphism of descent data given by a morphism `b : E ⟶ F` of descended sheaves is the
pullback of `b` along the quotient map, up to the identifications `q^* E ≅ M` and `q^* F ≅ N`. -/
@[simp]
lemma descendHomEquiv_symm_hom (b : E ⟶ F) :
    ((descendHomEquiv φ ψ hq hc e e').symm b).hom =
      (e.inv.hom ()).hom ≫ (Scheme.Modules.pullback q).map b.hom ≫ (e'.hom.hom ()).hom := by
  rw [descendHomEquiv_symm_apply, ofDescentDataHom_hom]
  exact (qcohDescentData_comp_hom_hom _ _ ()).trans (congrArg ((e.inv.hom ()).hom ≫ ·)
    ((qcohDescentData_comp_hom_hom _ _ ()).trans (congrArg (· ≫ (e'.hom.hom ()).hom)
      (qcohPseudofunctor_toDescentData_map_hom_hom (fun _ : Unit ↦ q) b ()))))

/-- A morphism `b : E ⟶ F` of descended sheaves whose pullback along the quotient map is
`a : φ.toInserter ⟶ ψ.toInserter`, up to the identifications `q^* E ≅ M` and `q^* F ≅ N`, is the
morphism descended from `a`. -/
lemma eq_descendHomEquiv_of_pullback_map_hom_eq
    {a : φ.toInserter ⟶ ψ.toInserter} {b : E ⟶ F} (h : (Scheme.Modules.pullback q).map b.hom =
      (e.hom.hom ()).hom ≫ a.hom ≫ (e'.inv.hom ()).hom) :
    b = descendHomEquiv φ ψ hq hc e e' a :=
  ObjectProperty.hom_ext _ (Scheme.Modules.Hom.ext_of_fpqc _ _ (fun _ : Unit ↦ q) hc fun _ ↦
    h.trans (pullback_map_descendHomEquiv_hom φ ψ hq hc e e' a).symm)

/-- The morphism descended from the identity of `φ.toInserter`, between two copies of the same
descended sheaf, is the identity. -/
@[simp]
lemma descendHomEquiv_id : descendHomEquiv φ φ hq hc e e (𝟙 φ.toInserter) = 𝟙 E := by
  rw [descendHomEquiv_apply, descentDataHom_id, Category.id_comp, Iso.hom_inv_id]
  exact Functor.FullyFaithful.preimage_id _

/-- Descent of morphisms of quasi-coherent sheaves is compatible with composition. -/
lemma descendHomEquiv_comp {G : QuasicoherentSheaf T}
    (e'' : (qcohPseudofunctor.toDescentData (fun _ : Unit ↦ q)).obj G ≅ χ.descentData hq)
    (a : φ.toInserter ⟶ ψ.toInserter) (b : ψ.toInserter ⟶ χ.toInserter) :
    descendHomEquiv φ χ hq hc e e'' (a ≫ b) =
      descendHomEquiv φ ψ hq hc e e' a ≫ descendHomEquiv ψ χ hq hc e' e'' b := by
  rw [descendHomEquiv_apply, descendHomEquiv_apply, descendHomEquiv_apply, descentDataHom_comp]
  -- Conjugation by `e` and `e'` is `e.symm.homCongr e'.symm` (`Iso.homCongr_apply`).
  exact (congrArg _ (Iso.homCongr_comp e.symm e'.symm e''.symm _ _)).trans
    (Functor.FullyFaithful.preimage_comp _ _ _)

/-- An isomorphism of descent data descends to an isomorphism of the descended sheaves. -/
instance isIso_descendHomEquiv (a : φ.toInserter ⟶ ψ.toInserter) [IsIso a] :
    IsIso (descendHomEquiv φ ψ hq hc e e' a) := by
  apply +allowSynthFailures
    (qcohPseudofunctor.fullyFaithfulToDescentData (fun _ : Unit ↦ q) hc).isIso_of_isIso_map
  rw [toDescentData_map_descendHomEquiv]
  infer_instance

/-- The morphism descended from the inverse of an isomorphism of descent data is the inverse of the
descended isomorphism, with the identifications of the descent data of `E` and `F` exchanged. -/
@[simp]
lemma descendHomEquiv_inv (a : φ.toInserter ⟶ ψ.toInserter) [IsIso a] :
    descendHomEquiv ψ φ hq hc e' e (inv a) = inv (descendHomEquiv φ ψ hq hc e e' a) :=
  IsIso.eq_inv_of_hom_inv_id <| by
    rw [← descendHomEquiv_comp, IsIso.hom_inv_id, descendHomEquiv_id]

/-- The identity of a descended sheaf is given by the identity of `φ.toInserter`. -/
@[simp]
lemma descendHomEquiv_symm_id :
    (descendHomEquiv φ φ hq hc e e).symm (𝟙 E) = 𝟙 φ.toInserter := by
  rw [Equiv.symm_apply_eq, descendHomEquiv_id]

/-- The inverse of `descendHomEquiv` sends a composite to the composite. -/
lemma descendHomEquiv_symm_comp {G : QuasicoherentSheaf T}
    (e'' : (qcohPseudofunctor.toDescentData (fun _ : Unit ↦ q)).obj G ≅ χ.descentData hq)
    (b : E ⟶ F) (c : F ⟶ G) :
    (descendHomEquiv φ χ hq hc e e'').symm (b ≫ c) =
      (descendHomEquiv φ ψ hq hc e e').symm b ≫ (descendHomEquiv ψ χ hq hc e' e'').symm c := by
  rw [Equiv.symm_apply_eq, descendHomEquiv_comp φ ψ χ hq hc e e' e'', Equiv.apply_symm_apply,
    Equiv.apply_symm_apply]

/-- The inverse of `descendHomEquiv` sends an isomorphism to an isomorphism. -/
instance isIso_descendHomEquiv_symm (b : E ⟶ F) [hb : IsIso b] :
    IsIso ((descendHomEquiv φ ψ hq hc e e').symm b) := by
  -- `b` is a morphism of `QuasicoherentSheaf T`, which is `qcohPseudofunctor.obj` only after
  -- unfolding, so instance search does not find `hb` for its image and it is given by name.
  have := @Functor.map_isIso _ _ _ _ _ _ (qcohPseudofunctor.toDescentData (fun _ : Unit ↦ q)) b hb
  rw [descendHomEquiv_symm_apply]
  infer_instance

/-- The inverse of `descendHomEquiv` sends the inverse of an isomorphism to the inverse, with the
identifications of the descent data of `E` and `F` exchanged. -/
@[simp]
lemma descendHomEquiv_symm_inv (b : E ⟶ F) [IsIso b] :
    (descendHomEquiv ψ φ hq hc e' e).symm (inv b) =
      inv ((descendHomEquiv φ ψ hq hc e e').symm b) :=
  IsIso.eq_inv_of_hom_inv_id <| by
    rw [← descendHomEquiv_symm_comp, IsIso.hom_inv_id, descendHomEquiv_symm_id]

end Descent

end TauCeti.DescentDatum.ModuleDatum
