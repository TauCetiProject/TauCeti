/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGrassmannian.BeilinsonDrinfeld.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.FrobeniusTwist
public import TauCeti.CategoryTheory.Inserter.UniversalProperty
import TauCeti.CategoryTheory.Functor.Basic

/-!
# Global shtukas for `GL_n`

Let `k` be a finite field with `q` elements, `X` a scheme over `k` (in the applications a smooth
projective curve) and `S` a scheme over `k`. Let `(x_i)_{i ∈ I}` be a finite family of points
`x_i : S ⟶ X`, the _legs_, and let `c : I → Fin m` be an ordered partition of `I` into `m` possibly
empty blocks. A _global shtuka_ of rank `n` over `S` is a chain of modifications

```text
E₀ ⤳ E₁ ⤳ ⋯ ⤳ E_m,      (Frob_S × id_X)^* E₀ ≅ E_m,
```

of vector bundles of rank `n` on `S × X`, in which `E_j ⤳ E_{j + 1}` is an isomorphism away from the
graphs of the legs `x_i` with `c i = j`. The Frobenius acts on `S` and not on `X`: the absolute
Frobenius of `S × X` gives a different moduli problem.

The poles of the modifications along the graphs are arbitrary. A bound on them is a condition on the
chain, so shtukas bounded by given coweights form a full subcategory. The case of two legs and the
two smallest minuscule bounds is `TauCeti.AlgebraicGeometry.TwoLegShtuka`; the comparison is in
`TauCeti/AlgebraicGeometry/Shtuka/Global/TwoLeg.lean`.

The category of shtukas with given legs is the full subcategory of Mathlib's `Inserter` of the two
functors `(E_j) ↦ (Frob_S × id_X)^* E₀` and `(E_j) ↦ E_m` on chains of modifications, on the objects
whose structure morphism is an isomorphism. The moduli problem uses the isomorphisms of this
category.

## Main declarations

* `TauCeti.AlgebraicGeometry.GlobalShtuka`: global shtukas of rank `n` over `S` with given legs;
* `TauCeti.AlgebraicGeometry.GlobalShtuka.chain`, `TauCeti.AlgebraicGeometry.GlobalShtuka.forget`:
  the chain of modifications of a shtuka;
* `TauCeti.AlgebraicGeometry.GlobalShtuka.frobeniusIso`: its Frobenius isomorphism;
* `TauCeti.AlgebraicGeometry.GlobalShtuka.hom_ext_of_app`: on a smooth curve a morphism of shtukas
  is determined by its value on any one of the bundles;
* `TauCeti.AlgebraicGeometry.GlobalShtuka.lift`: functors into the category of shtukas;
* `TauCeti.AlgebraicGeometry.GlobalShtuka.ofBundle`: the constant shtuka of a bundle on `X`;
* `TauCeti.AlgebraicGeometry.GlobalShtuka.restrict`: change of legs, when the modifications remain
  isomorphisms away from the new legs;
* `TauCeti.AlgebraicGeometry.GlobalShtuka.reindexEquivalence`: if legs in the same block coincide,
  shtukas are the same as those with one leg in place of the coinciding ones.

## References

* V. Lafforgue, *Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale*,
  J. Amer. Math. Soc. 31 (2018), Definition 2.1.
-/

public section

open CategoryTheory Limits

universe w w' u

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme
open FiniteLocallyFreeSheaf (FixedRank)

noncomputable section

variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] {a : ℕ}
  {X : Scheme.{u}} {f : X ⟶ Spec (.of k)} {S : Over (Spec (.of k))}
  {I : Type w} [Fintype I] {J : Type w'} [Fintype J] {m : ℕ}

/-- The condition that the structure morphism `(Frob_S × id_X)^* E₀ ⟶ E_m` of a chain of
modifications is an isomorphism. The modifications of the chain are defined on `legsCompl c x`, away
from the legs.
-/
abbrev isGlobalShtuka (ha : Nat.card k = p ^ a) (c : I → Fin m) (n : ℕ) (x : I → (S ⟶ Over.mk f)) :
    ObjectProperty (Inserter
      (ModificationChain.bundleFunctor n (legsCompl c x) 0 ⋙ FixedRank.toFiniteLocallyFree _ n ⋙
        FiniteLocallyFreeSheaf.pullback
          (partialFrobenius (IsPullback.of_hasPullback S.hom f).flip ha))
      (ModificationChain.bundleFunctor n (legsCompl c x) (Fin.last m) ⋙
        FixedRank.toFiniteLocallyFree _ n)) :=
  fun E ↦ IsIso E.hom

/-- A **global shtuka** of rank `n` over `S` with legs `x_i : S ⟶ X`, for `i ∈ I`, and ordered
partition `c : I → Fin m` of the legs: a chain `E₀ ⤳ E₁ ⤳ ⋯ ⤳ E_m` of modifications of vector
bundles of rank `n` on `S × X`, in which `E_j ⤳ E_{j + 1}` is defined on `legsCompl c x j`, together
with an isomorphism `(Frob_S × id_X)^* E₀ ≅ E_m`. If `f` is separated, `legsCompl c x j` is the
complement of the graphs of the legs `x_i` with `c i = j`. Here `ha : Nat.card k = p ^ a` records
the number of elements `q = p ^ a` of the finite field `k`. -/
abbrev GlobalShtuka (ha : Nat.card k = p ^ a) (c : I → Fin m) (n : ℕ)
    (x : I → (S ⟶ Over.mk f)) :=
  (isGlobalShtuka ha c n x).FullSubcategory

namespace GlobalShtuka

variable {ha : Nat.card k = p ^ a} {c : I → Fin m} {n : ℕ} {x : I → (S ⟶ Over.mk f)}

/-- The chain of modifications `E₀ ⤳ E₁ ⤳ ⋯ ⤳ E_m` of a global shtuka. -/
abbrev chain (E : GlobalShtuka ha c n x) : ModificationChain n (legsCompl c x) := E.obj.obj

/-- The isomorphism `(Frob_S × id_X)^* E₀ ≅ E_m` of a global shtuka. -/
def frobeniusIso (E : GlobalShtuka ha c n x) :
    (FiniteLocallyFreeSheaf.pullback
      (partialFrobenius (IsPullback.of_hasPullback S.hom f).flip ha)).obj (E.chain.bundle 0).obj ≅
        (E.chain.bundle (Fin.last m)).obj :=
  haveI : IsIso E.obj.hom := E.property
  (asIso E.obj.hom :)

/-- The Frobenius isomorphism is the structure morphism of the underlying object of the inserter. -/
theorem frobeniusIso_hom (E : GlobalShtuka ha c n x) : E.frobeniusIso.hom = E.obj.hom := (rfl)

/-- The global shtuka given by a chain of modifications and an isomorphism
`(Frob_S × id_X)^* E₀ ≅ E_m`. -/
@[expose]
def mk (C : ModificationChain n (legsCompl c x))
    (e : (FiniteLocallyFreeSheaf.pullback
      (partialFrobenius (IsPullback.of_hasPullback S.hom f).flip ha)).obj (C.bundle 0).obj ≅
        (C.bundle (Fin.last m)).obj) : GlobalShtuka ha c n x :=
  Inserter.IsoInserter.mk C e

/-- The chain of `mk C e` is `C`. -/
@[simp]
theorem mk_chain (C : ModificationChain n (legsCompl c x)) (e) :
    (mk (ha := ha) C e).chain = C := (rfl)

/-- The Frobenius isomorphism of `mk C e` is `e`. -/
@[simp]
theorem mk_frobeniusIso (C : ModificationChain n (legsCompl c x)) (e) :
    (mk (ha := ha) C e).frobeniusIso = e := Iso.ext rfl

/-- A global shtuka is given by its chain and its Frobenius isomorphism. -/
@[simp]
theorem mk_chain_frobeniusIso (E : GlobalShtuka ha c n x) : mk E.chain E.frobeniusIso = E := (rfl)

variable (ha c n x) in
/-- The functor forgetting the Frobenius isomorphism of a global shtuka. -/
@[expose]
def forget : GlobalShtuka ha c n x ⥤ ModificationChain n (legsCompl c x) :=
  (isGlobalShtuka ha c n x).ι ⋙ Inserter.proj _ _

@[simp] theorem forget_obj (E : GlobalShtuka ha c n x) : (forget ha c n x).obj E = E.chain := (rfl)

@[simp] theorem forget_map {E F : GlobalShtuka ha c n x} (φ : E ⟶ F) :
    (forget ha c n x).map φ = φ.hom.hom := (rfl)

instance : (forget ha c n x).Faithful :=
  inferInstanceAs ((isGlobalShtuka ha c n x).ι ⋙ Inserter.proj _ _).Faithful

instance : (forget ha c n x).ReflectsIsomorphisms :=
  inferInstanceAs ((isGlobalShtuka ha c n x).ι ⋙ Inserter.proj _ _).ReflectsIsomorphisms

/-- A morphism of global shtukas is an isomorphism if and only if the underlying morphism of chains
is. -/
theorem isIso_iff {E F : GlobalShtuka ha c n x} (φ : E ⟶ F) : IsIso φ ↔ IsIso φ.hom.hom :=
  (isIso_iff_of_reflects_iso φ (forget ha c n x)).symm

/-- Composites of morphisms of global shtukas are computed on every bundle. -/
-- Not a `simp` lemma: the `simp` lemmas on composites in full subcategories, inserters and chains
-- already prove it.
@[reassoc]
theorem comp_hom_hom_app {E F G : GlobalShtuka ha c n x} (φ : E ⟶ F) (ψ : F ⟶ G)
    (j : Fin (m + 1)) : (φ ≫ ψ).hom.hom.app j = φ.hom.hom.app j ≫ ψ.hom.hom.app j := by
  rw [ObjectProperty.FullSubcategory.comp_hom, Inserter.comp_hom, ModificationChain.comp_app]

/-- Morphisms of global shtukas commute with the Frobenius isomorphisms. -/
@[reassoc]
theorem frobeniusIso_hom_app_last {E F : GlobalShtuka ha c n x} (φ : E ⟶ F) :
    E.frobeniusIso.hom ≫ φ.hom.hom.app (Fin.last m) =
      (FiniteLocallyFreeSheaf.pullback
        (partialFrobenius (IsPullback.of_hasPullback S.hom f).flip ha)).map (φ.hom.hom.app 0) ≫
        F.frobeniusIso.hom :=
  -- The two sides agree by evaluating the functors that define the inserter, which are composites
  -- of `bundleFunctor`, the inclusion of the bundles of rank `n` and the pullback.
  φ.hom.comm.symm

section FrobeniusIsoOfEq

variable {i₀ i₁ : Fin (m + 1)} (h₀ : i₀ = 0) (h₁ : i₁ = Fin.last m)

/-- The Frobenius isomorphism `(Frob_S × id_X)^* E₀ ≅ E_m` of a global shtuka, with `E₀` and `E_m`
written as `E_{i₀}` and `E_{i₁}` for indices `i₀ = 0` and `i₁ = m`. -/
def frobeniusIsoOfEq (E : GlobalShtuka ha c n x) :
    (FiniteLocallyFreeSheaf.frobeniusTwist f S ha).obj (E.chain.bundle i₀).obj ≅
      (E.chain.bundle i₁).obj :=
  (FiniteLocallyFreeSheaf.frobeniusTwist f S ha).mapIso
      (eqToIso (congrArg (fun i ↦ (E.chain.bundle i).obj) h₀)) ≪≫
    E.frobeniusIso ≪≫ eqToIso (congrArg (fun i ↦ (E.chain.bundle i).obj) h₁.symm)

/-- For the indices `0` and `m` themselves, `frobeniusIsoOfEq` is the Frobenius isomorphism. -/
@[simp]
theorem frobeniusIsoOfEq_rfl (E : GlobalShtuka ha c n x) :
    E.frobeniusIsoOfEq rfl rfl = E.frobeniusIso := by
  simp [frobeniusIsoOfEq]

/-- Morphisms of global shtukas commute with the transported Frobenius isomorphisms. This is
`frobeniusIso_hom_app_last` for indices equal to `0` and `m`. -/
@[reassoc]
theorem frobeniusIsoOfEq_hom_naturality {E F : GlobalShtuka ha c n x} (φ : E ⟶ F) :
    (FiniteLocallyFreeSheaf.frobeniusTwist f S ha).map (φ.hom.hom.app i₀) ≫
        (F.frobeniusIsoOfEq h₀ h₁).hom =
      (E.frobeniusIsoOfEq h₀ h₁).hom ≫ φ.hom.hom.app i₁ := by
  subst h₀ h₁
  simp [frobeniusIso_hom_app_last]

end FrobeniusIsoOfEq

/-- A morphism of chains that commutes with the Frobenius isomorphisms is a morphism of shtukas. -/
def homMk {E F : GlobalShtuka ha c n x} (φ : E.chain ⟶ F.chain)
    (h : E.frobeniusIso.hom ≫ φ.app (Fin.last m) =
      (FiniteLocallyFreeSheaf.pullback
        (partialFrobenius (IsPullback.of_hasPullback S.hom f).flip ha)).map (φ.app 0) ≫
        F.frobeniusIso.hom) : E ⟶ F :=
  ObjectProperty.homMk ⟨φ, h.symm⟩

@[simp]
theorem homMk_hom_hom {E F : GlobalShtuka ha c n x} (φ : E.chain ⟶ F.chain) (h) :
    (homMk φ h).hom.hom = φ := (rfl)

/-- An isomorphism of chains that commutes with the Frobenius isomorphisms is an isomorphism of
shtukas. -/
def isoMk {E F : GlobalShtuka ha c n x} (e : E.chain ≅ F.chain)
    (h : E.frobeniusIso.hom ≫ e.hom.app (Fin.last m) =
      (FiniteLocallyFreeSheaf.pullback
        (partialFrobenius (IsPullback.of_hasPullback S.hom f).flip ha)).map (e.hom.app 0) ≫
        F.frobeniusIso.hom) : E ≅ F :=
  Inserter.IsoInserter.isoMk e h.symm

@[simp]
theorem isoMk_hom_hom_hom {E F : GlobalShtuka ha c n x} (e : E.chain ≅ F.chain) (h) :
    (isoMk e h).hom.hom.hom = e.hom := (rfl)

@[simp]
theorem isoMk_inv_hom_hom {E F : GlobalShtuka ha c n x} (e : E.chain ≅ F.chain) (h) :
    (isoMk e h).inv.hom.hom = e.inv := (rfl)

/-- If an isomorphism of global shtukas is given by `b` on the `j`-th bundles, its inverse is given
by the inverse of `b`. -/
theorem inv_hom_hom_app_eq {E F : GlobalShtuka ha c n x} (e : E ≅ F) (j : Fin (m + 1))
    (b : (E.chain.bundle j).obj ≅ (F.chain.bundle j).obj) (h : e.hom.hom.hom.app j = b.hom) :
    e.inv.hom.hom.app j = b.inv :=
  -- The components of `mapIso` are `e.hom.hom.hom.app j` and `e.inv.hom.hom.app j`, by definition.
  (Iso.inv_eq_inv ((forget ha c n x ⋙ ModificationChain.bundleFunctor n _ j ⋙
    FixedRank.toFiniteLocallyFree _ n).mapIso e) b).mpr h

/-- Two morphisms of global shtukas are equal if they agree on all bundles. -/
@[ext]
theorem hom_ext {E F : GlobalShtuka ha c n x} {φ ψ : E ⟶ F}
    (h : ∀ j, φ.hom.hom.app j = ψ.hom.hom.app j) : φ = ψ :=
  (forget ha c n x).map_injective (ModificationChain.hom_ext h)

/-- Let `X` be separated and smooth of relative dimension one over `k`. Then a morphism of global
shtukas is determined by its value on any one of the bundles `E_j`. -/
theorem hom_ext_of_app [IsSeparated f] [SmoothOfRelativeDimension 1 f]
    {E F : GlobalShtuka ha c n x} {φ ψ : E ⟶ F} (j : Fin (m + 1))
    (h : φ.hom.hom.app j = ψ.hom.hom.app j) : φ = ψ :=
  (forget ha c n x).map_injective
    (ModificationChain.hom_ext_of_app (fun _ ↦ inferInstance) j h)

section Lift

variable {C : Type*} [Category* C]

/-- A functor `H` to chains of modifications, with a natural isomorphism between the Frobenius twist
of the first bundle of `H A` and the last bundle of `H A`, gives a functor to global shtukas. -/
@[expose]
def lift (H : C ⥤ ModificationChain n (legsCompl c x))
    (η : H ⋙ ModificationChain.bundleFunctor n _ 0 ⋙ FixedRank.toFiniteLocallyFree _ n ⋙
        FiniteLocallyFreeSheaf.pullback
          (partialFrobenius (IsPullback.of_hasPullback S.hom f).flip ha) ≅
      H ⋙ ModificationChain.bundleFunctor n _ (Fin.last m) ⋙ FixedRank.toFiniteLocallyFree _ n) :
    C ⥤ GlobalShtuka ha c n x :=
  Inserter.IsoInserter.lift H η

variable (H : C ⥤ ModificationChain n (legsCompl c x))
  (η : H ⋙ ModificationChain.bundleFunctor n _ 0 ⋙ FixedRank.toFiniteLocallyFree _ n ⋙
      FiniteLocallyFreeSheaf.pullback
        (partialFrobenius (IsPullback.of_hasPullback S.hom f).flip ha) ≅
    H ⋙ ModificationChain.bundleFunctor n _ (Fin.last m) ⋙ FixedRank.toFiniteLocallyFree _ n)

@[simp] theorem lift_obj_chain (A : C) : ((lift H η).obj A).chain = H.obj A := (rfl)

@[simp] theorem lift_obj_frobeniusIso (A : C) :
    ((lift H η).obj A).frobeniusIso = η.app A := Iso.ext rfl

@[simp] theorem lift_map_hom_hom {A B : C} (g : A ⟶ B) :
    ((lift H η).map g).hom.hom = H.map g := (rfl)

@[simp] theorem lift_comp_forget : lift H η ⋙ forget ha c n x = H := (rfl)

/-- A natural isomorphism between the underlying chains of two functors to global shtukas is a
natural isomorphism of the functors if it commutes with the Frobenius isomorphisms. -/
def natIsoMk {G G' : C ⥤ GlobalShtuka ha c n x}
    (e : G ⋙ forget ha c n x ≅ G' ⋙ forget ha c n x)
    (h : ∀ A, (G.obj A).frobeniusIso.hom ≫ (e.hom.app A).app (Fin.last m) =
      (FiniteLocallyFreeSheaf.pullback
        (partialFrobenius (IsPullback.of_hasPullback S.hom f).flip ha)).map ((e.hom.app A).app 0) ≫
        (G'.obj A).frobeniusIso.hom) : G ≅ G' :=
  Inserter.IsoInserter.natIsoMk e fun A ↦ (h A).symm

@[simp] theorem natIsoMk_hom_app_hom_hom {G G' : C ⥤ GlobalShtuka ha c n x}
    (e : G ⋙ forget ha c n x ≅ G' ⋙ forget ha c n x) (h) (A : C) :
    ((natIsoMk e h).hom.app A).hom.hom = e.hom.app A := (rfl)

@[simp] theorem natIsoMk_inv_app_hom_hom {G G' : C ⥤ GlobalShtuka ha c n x}
    (e : G ⋙ forget ha c n x ≅ G' ⋙ forget ha c n x) (h) (A : C) :
    ((natIsoMk e h).inv.app A).hom.hom = e.inv.app A := (rfl)

end Lift

variable (ha c n x) in
/-- The **constant shtuka** of a vector bundle `V` of rank `n` on `X`, with any legs: every bundle
is the pullback `V_S` of `V` to `S × X`, every modification is the identity, and the Frobenius
isomorphism is the canonical isomorphism `(Frob_S × id_X)^* V_S ≅ V_S`. -/
-- The body is exposed because the statements of `ofBundle_obj_frobeniusIso` and
-- `ofBundle_map_hom_hom` typecheck only by unfolding it.
@[expose]
def ofBundle : FixedRank X n ⥤ GlobalShtuka ha c n x :=
  lift (FixedRank.pullback (pullback.snd S.hom f) ⋙ ModificationChain.const n (legsCompl c x))
    (Functor.isoWhiskerLeft (FixedRank.toFiniteLocallyFree X n)
      (FiniteLocallyFreeSheaf.pullbackCompIsoOfEq
        (partialFrobenius_fst (IsPullback.of_hasPullback S.hom f).flip ha)))

@[simp] theorem ofBundle_obj_chain (V : FixedRank X n) :
    ((ofBundle ha c n x).obj V).chain = (ModificationChain.const n (legsCompl c x)).obj
      ((FixedRank.pullback (pullback.snd S.hom f)).obj V) := (rfl)

@[simp] theorem ofBundle_obj_frobeniusIso (V : FixedRank X n) :
    ((ofBundle ha c n x).obj V).frobeniusIso = (FiniteLocallyFreeSheaf.pullbackCompIsoOfEq
      (partialFrobenius_fst (IsPullback.of_hasPullback S.hom f).flip ha)).app V.obj :=
  lift_obj_frobeniusIso _ _ V

@[simp] theorem ofBundle_map_hom_hom {V W : FixedRank X n} (g : V ⟶ W) :
    ((ofBundle ha c n x).map g).hom.hom = (ModificationChain.const n (legsCompl c x)).map
      ((FixedRank.pullback (pullback.snd S.hom f)).map g) := (rfl)

/-- On every bundle, the image of a morphism `g` under `ofBundle` is the pullback of `g`. -/
-- Not a `simp` lemma: `ofBundle_map_hom_hom` already applies to the left-hand side.
theorem ofBundle_map_hom_hom_app {V W : FixedRank X n} (g : V ⟶ W) (j : Fin (m + 1)) :
    ((ofBundle ha c n x).map g).hom.hom.app j =
      (FiniteLocallyFreeSheaf.pullback (pullback.snd S.hom f)).map g.hom := by
  rw [ofBundle_map_hom_hom, ModificationChain.const_map_app]
  -- The bundles on the two sides agree by definition (`FixedRank.pullback_obj_obj`), so that the
  -- morphisms `eqToHom` in `FixedRank.pullback_map_hom` are identities. As the types agree only by
  -- unfolding, `rw` does not find these morphisms.
  exact (FixedRank.pullback_map_hom _ g).trans ((Category.id_comp _).trans (Category.comp_id _))

section Restrict

variable {d : J → Fin m} {y : J → (S ⟶ Over.mk f)}

/-- **Change of legs.** If each open `legsCompl d y j` is contained in `legsCompl c x j`, a global
shtuka with legs `x` is also one with legs `y`: restrict its modifications and keep the bundles and
the Frobenius isomorphism. This covers adding legs to a block and repeating legs. -/
@[expose]
def restrict (h : ∀ j, legsCompl d y j ≤ legsCompl c x j) :
    GlobalShtuka ha c n x ⥤ GlobalShtuka ha d n y :=
  lift (forget ha c n x ⋙ ModificationChain.restrict h)
    (NatIso.ofComponents frobeniusIso fun φ ↦ (frobeniusIso_hom_app_last φ).symm)

@[simp] theorem restrict_obj_chain (h : ∀ j, legsCompl d y j ≤ legsCompl c x j)
    (E : GlobalShtuka ha c n x) :
    ((restrict h).obj E).chain = (ModificationChain.restrict h).obj E.chain := (rfl)

@[simp] theorem restrict_obj_frobeniusIso (h : ∀ j, legsCompl d y j ≤ legsCompl c x j)
    (E : GlobalShtuka ha c n x) : ((restrict h).obj E).frobeniusIso = E.frobeniusIso :=
  lift_obj_frobeniusIso _ _ E

@[simp] theorem restrict_map_hom_hom (h : ∀ j, legsCompl d y j ≤ legsCompl c x j)
    {E F : GlobalShtuka ha c n x} (φ : E ⟶ F) :
    ((restrict h).map φ).hom.hom = (ModificationChain.restrict h).map φ.hom.hom := (rfl)

/-- Restricting a global shtuka to the same legs does nothing. -/
def restrictRefl : restrict (fun j ↦ le_refl (legsCompl c x j)) ≅ 𝟭 (GlobalShtuka ha c n x) :=
  natIsoMk (Functor.isoWhiskerLeft (forget ha c n x) ModificationChain.restrictRefl) fun E ↦ by
    rw [restrict_obj_frobeniusIso]
    exact Functor.comp_eq_map_comp_of_eq_id _ E.frobeniusIso.hom
      (ModificationChain.restrictRefl_hom_app_app _ _)
      (ModificationChain.restrictRefl_hom_app_app _ _)

@[simp] theorem restrictRefl_hom_app_hom_hom (E : GlobalShtuka ha c n x) :
    (restrictRefl.hom.app E).hom.hom = ModificationChain.restrictRefl.hom.app E.chain := (rfl)

@[simp] theorem restrictRefl_inv_app_hom_hom (E : GlobalShtuka ha c n x) :
    (restrictRefl.inv.app E).hom.hom = ModificationChain.restrictRefl.inv.app E.chain := (rfl)

/-- Changing the legs twice is changing them once. -/
def restrictTrans {I' : Type*} [Fintype I'] {c' : I' → Fin m} {x' : I' → (S ⟶ Over.mk f)}
    (h : ∀ j, legsCompl d y j ≤ legsCompl c x j) (h' : ∀ j, legsCompl c' x' j ≤ legsCompl d y j) :
    restrict (ha := ha) (n := n) h ⋙ restrict h' ≅ restrict fun j ↦ (h' j).trans (h j) :=
  natIsoMk (Functor.isoWhiskerLeft (forget ha c n x) (ModificationChain.restrictTrans h h'))
    fun E ↦ by
    simp only [Functor.comp_obj, restrict_obj_frobeniusIso]
    exact Functor.comp_eq_map_comp_of_eq_id _ E.frobeniusIso.hom
      (ModificationChain.restrictTrans_hom_app_app h h' _ _)
      (ModificationChain.restrictTrans_hom_app_app h h' _ _)

@[simp] theorem restrictTrans_hom_app_hom_hom {I' : Type*} [Fintype I'] {c' : I' → Fin m}
    {x' : I' → (S ⟶ Over.mk f)} (h : ∀ j, legsCompl d y j ≤ legsCompl c x j)
    (h' : ∀ j, legsCompl c' x' j ≤ legsCompl d y j) (E : GlobalShtuka ha c n x) :
    ((restrictTrans h h').hom.app E).hom.hom =
      (ModificationChain.restrictTrans h h').hom.app E.chain := (rfl)

@[simp] theorem restrictTrans_inv_app_hom_hom {I' : Type*} [Fintype I'] {c' : I' → Fin m}
    {x' : I' → (S ⟶ Over.mk f)} (h : ∀ j, legsCompl d y j ≤ legsCompl c x j)
    (h' : ∀ j, legsCompl c' x' j ≤ legsCompl d y j) (E : GlobalShtuka ha c n x) :
    ((restrictTrans h h').inv.app E).hom.hom =
      (ModificationChain.restrictTrans h h').inv.app E.chain := (rfl)

/-- If the opens `legsCompl d y j` and `legsCompl c x j` agree, global shtukas with legs `x` and
with legs `y` are the same. -/
def restrictEquivalence (h : ∀ j, legsCompl d y j = legsCompl c x j) :
    GlobalShtuka ha c n x ≌ GlobalShtuka ha d n y where
  functor := restrict fun j ↦ (h j).le
  inverse := restrict fun j ↦ (h j).ge
  unitIso := restrictRefl.symm ≪≫ (restrictTrans _ _).symm
  counitIso := restrictTrans _ _ ≪≫ restrictRefl
  -- On chains the two natural isomorphisms are those of `ModificationChain.restrictEquivalence`, by
  -- definition.
  functor_unitIso_comp E := by
    exact (forget ha d n y).map_injective
      ((ModificationChain.restrictEquivalence h).functor_unitIso_comp E.chain)

@[simp] theorem restrictEquivalence_functor (h : ∀ j, legsCompl d y j = legsCompl c x j) :
    (restrictEquivalence (ha := ha) (n := n) h).functor = restrict fun j ↦ (h j).le := (rfl)

@[simp] theorem restrictEquivalence_inverse (h : ∀ j, legsCompl d y j = legsCompl c x j) :
    (restrictEquivalence (ha := ha) (n := n) h).inverse = restrict fun j ↦ (h j).ge := (rfl)

/-- **Coalescence of legs.** Let `ζ : I → J` be surjective. Global shtukas with legs `(y_j)_{j ∈ J}`
and partition `d` of `J` are the same as global shtukas with the repeated legs `(y_{ζ i})_{i ∈ I}`
and partition `d ∘ ζ` of `I`, for which the legs repeating one `y_j` lie in the same block. So over
the diagonal `X^J ⟶ X^I` the global shtukas with legs indexed by `I` and partition `d ∘ ζ` are those
with legs indexed by `J` and partition `d`. This says nothing about partitions of `I` that separate
coinciding legs. -/
def reindexEquivalence {ζ : I → J} (hζ : ζ.Surjective) (d : J → Fin m) (y : J → (S ⟶ Over.mk f)) :
    GlobalShtuka ha d n y ≌ GlobalShtuka ha (d ∘ ζ) n (y ∘ ζ) :=
  restrictEquivalence (legsCompl_comp_of_surjective hζ d y)

@[simp] theorem reindexEquivalence_functor {ζ : I → J} (hζ : ζ.Surjective) (d : J → Fin m)
    (y : J → (S ⟶ Over.mk f)) : (reindexEquivalence (ha := ha) (n := n) hζ d y).functor =
      restrict fun j ↦ (legsCompl_comp_of_surjective hζ d y j).le := (rfl)

@[simp] theorem reindexEquivalence_inverse {ζ : I → J} (hζ : ζ.Surjective) (d : J → Fin m)
    (y : J → (S ⟶ Over.mk f)) : (reindexEquivalence (ha := ha) (n := n) hζ d y).inverse =
      restrict fun j ↦ (legsCompl_comp_of_surjective hζ d y j).ge := (rfl)

end Restrict

end GlobalShtuka
end
end TauCeti.AlgebraicGeometry
