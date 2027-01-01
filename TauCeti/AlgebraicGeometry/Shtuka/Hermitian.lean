/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.ModificationChain.Hermitian
public import TauCeti.CategoryTheory.Inserter.UniversalProperty

/-!
# Hermitian shtukas

Let `k` be a finite field with `q` elements, `ν : X' ⟶ X` a morphism of schemes over `k` with an
involution `σ` of `X'` over `X` (in the applications a double cover of smooth projective curves) and
`L` a line bundle on `X`. Let `S` be a scheme over `k` and `x₀, …, x_{r-1} : S ⟶ X'` morphisms over
`k`, the _legs_. A _hermitian shtuka_ of rank `n` over `S` consists of

* hermitian bundles `(E₀, h₀), …, (E_r, h_r)` of rank `n` on `S × X'` with values in `L`;
* for `0 ≤ i < r` a vector bundle `E♭_i` with injections `E♭_i ⟶ E_i` and `E♭_i ⟶ E_{i + 1}`, whose
  cokernels are line bundles on the graphs of `x_i` and of `σ ∘ x_i`, such that `h_i` and
  `h_{i + 1}` induce the same map from `E♭_i` to its `σ`-conjugate dual;
* an isomorphism `(Frob_S × id)^* (E₀, h₀) ≅ (E_r, h_r)` of hermitian bundles.

The Frobenius acts on `S` and not on `X'`. The first two items are a
`TauCeti.AlgebraicGeometry.HermitianChain` along the graphs of the legs; the graph of the conjugate
leg `σ ∘ x_i` is the image of the graph of `x_i` under `id_S × σ`
(`TauCeti.AlgebraicGeometry.InvolutionOver.graphSection_comp_overHom`).

Hermitian bundles are those of `TauCeti.AlgebraicGeometry.HermitianBundle`, for the involution
`id_S × σ` of `S × X'`, and their Frobenius twist is
`TauCeti.AlgebraicGeometry.HermitianBundle.frobeniusTwist`. As for
`TauCeti.AlgebraicGeometry.GlobalShtuka`, the category of hermitian shtukas is the
`CategoryTheory.Inserter.IsoInserter` of two functors on chains, here to hermitian bundles, so
morphisms of shtukas preserve the forms. The moduli problem uses the isomorphisms.

## Main declarations

* `TauCeti.AlgebraicGeometry.HermitianShtuka`: hermitian shtukas, with their
  `TauCeti.AlgebraicGeometry.HermitianShtuka.chain` and
  `TauCeti.AlgebraicGeometry.HermitianShtuka.frobeniusIso`;
* `TauCeti.AlgebraicGeometry.HermitianShtuka.mk`, `TauCeti.AlgebraicGeometry.HermitianShtuka.homMk`
  and `TauCeti.AlgebraicGeometry.HermitianShtuka.isoMk`: hermitian shtukas and their morphisms and
  isomorphisms from those of chains;
* `TauCeti.AlgebraicGeometry.HermitianShtuka.lift`: functors into the category of hermitian
  shtukas;
* `TauCeti.AlgebraicGeometry.HermitianShtuka.ofBundle`: the constant shtuka without legs of
  a hermitian bundle on `X'`.

## References

* T. Feng, Z. Yun, W. Zhang, *Higher Siegel–Weil formula for unitary groups: the non-singular
  terms*, Invent. Math. 235 (2024), §6, Definitions 6.3, 6.5 and 6.6. There the Frobenius
  isomorphism goes from `E_r` to the twist of `E₀`, and the legs and the `E♭_i` are numbered from
  `1`.
-/

public section

open CategoryTheory

universe u

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme

noncomputable section

variable {k : Type u} [Field k] {X X' : Scheme.{u}} {r : ℕ} {ν : X' ⟶ X} (σ : InvolutionOver ν)
  (f : X ⟶ Spec (.of k)) (L : FiniteLocallyFreeSheaf X) (n : ℕ) {S : Over (Spec (.of k))}

variable {p : ℕ} [Fact p.Prime] [CharP k p] {a : ℕ}

/-- A **hermitian shtuka** of rank `n` over `S` with values in `L` and legs `x₀, …, x_{r-1}`: a
chain of modifications of hermitian bundles `E₀, …, E_r` at the legs, with an isomorphism
`(Frob_S × id)^* E₀ ≅ E_r` that preserves the forms. Here `ha : Nat.card k = p ^ a` records the
number of elements `q = p ^ a` of the finite field `k`. -/
abbrev HermitianShtuka (ha : Nat.card k = p ^ a) (x : Fin r → (S ⟶ Over.mk (ν ≫ f))) :=
  Inserter.IsoInserter
    (HermitianChain.bundleFunctor (σ.baseChange S.hom f) L n (fun i ↦ graphSection (x i)) 0 ⋙
      HermitianBundle.frobeniusTwist ha)
    (HermitianChain.bundleFunctor (σ.baseChange S.hom f) L n (fun i ↦ graphSection (x i))
      (Fin.last r))

namespace HermitianShtuka

variable {σ f L n} {ha : Nat.card k = p ^ a} {x : Fin r → (S ⟶ Over.mk (ν ≫ f))}

/-- The chain of modifications of hermitian bundles of a hermitian shtuka. -/
abbrev chain (E : HermitianShtuka σ f L n ha x) :
    HermitianChain (σ.baseChange S.hom f) L n fun i ↦ graphSection (x i) := E.obj.obj

/-- The isometry `(Frob_S × id)^* E₀ ≅ E_r` of a hermitian shtuka. -/
def frobeniusIso (E : HermitianShtuka σ f L n ha x) :
    (HermitianBundle.frobeniusTwist ha).obj (E.chain.bundle 0) ≅ E.chain.bundle (Fin.last r) :=
  (Inserter.IsoInserter.structureIso _ _).app E

/-- The Frobenius isomorphism is the structure morphism of the underlying object of the inserter. -/
theorem frobeniusIso_hom (E : HermitianShtuka σ f L n ha x) : E.frobeniusIso.hom = E.obj.hom :=
  (rfl)

/-- The hermitian shtuka given by a chain of modifications and an isometry
`(Frob_S × id)^* E₀ ≅ E_r`. -/
@[expose]
def mk (C : HermitianChain (σ.baseChange S.hom f) L n fun i ↦ graphSection (x i))
    (e : (HermitianBundle.frobeniusTwist ha).obj (C.bundle 0) ≅ C.bundle (Fin.last r)) :
    HermitianShtuka σ f L n ha x :=
  Inserter.IsoInserter.mk C e

/-- The chain of `mk C e` is `C`. -/
@[simp]
theorem mk_chain (C : HermitianChain (σ.baseChange S.hom f) L n fun i ↦ graphSection (x i)) (e) :
    (mk (ha := ha) C e).chain = C := (rfl)

/-- The Frobenius isomorphism of `mk C e` is `e`. -/
@[simp]
theorem mk_frobeniusIso (C : HermitianChain (σ.baseChange S.hom f) L n fun i ↦ graphSection (x i))
    (e) : (mk (ha := ha) C e).frobeniusIso = e := Iso.ext rfl

/-- A hermitian shtuka is given by its chain and its Frobenius isomorphism. -/
@[simp]
theorem mk_chain_frobeniusIso (E : HermitianShtuka σ f L n ha x) : mk E.chain E.frobeniusIso = E :=
  (rfl)

/-- The modification `E♭_i ⟶ E_{i + 1}` of a hermitian shtuka lies on the graph of the conjugate leg
`σ ∘ x_i`. -/
theorem isElementaryModification_right (E : HermitianShtuka σ f L n ha x) (i : Fin r) :
    (E.chain.right i).hom.IsElementaryModification (graphSection (x i ≫ σ.overHom f)) := by
  rw [InvolutionOver.graphSection_comp_overHom]
  exact E.chain.isElementaryModification_right i

variable (σ f L n ha x) in
/-- The functor sending a hermitian shtuka to its chain of modifications. -/
@[expose]
def forget :
    HermitianShtuka σ f L n ha x ⥤
      HermitianChain (σ.baseChange S.hom f) L n fun i ↦ graphSection (x i) :=
  Inserter.IsoInserter.forget _ _

@[simp]
theorem forget_obj (E : HermitianShtuka σ f L n ha x) : (forget σ f L n ha x).obj E = E.chain :=
  (rfl)

@[simp]
theorem forget_map {E F : HermitianShtuka σ f L n ha x} (φ : E ⟶ F) :
    (forget σ f L n ha x).map φ = φ.hom.hom := (rfl)

instance : (forget σ f L n ha x).Faithful :=
  inferInstanceAs (Inserter.IsoInserter.forget _ _).Faithful

/-- A morphism of hermitian shtukas is an isomorphism if it is one on the chains. -/
instance : (forget σ f L n ha x).ReflectsIsomorphisms :=
  inferInstanceAs (Inserter.IsoInserter.forget _ _).ReflectsIsomorphisms

/-- Composites of morphisms of hermitian shtukas are computed on every bundle. -/
-- Not a `simp` lemma: the `simp` lemmas on composites in full subcategories, inserters and chains
-- already prove it.
@[reassoc]
theorem comp_hom_hom_app {E F G : HermitianShtuka σ f L n ha x} (φ : E ⟶ F) (ψ : F ⟶ G)
    (j : Fin (r + 1)) : (φ ≫ ψ).hom.hom.app j = φ.hom.hom.app j ≫ ψ.hom.hom.app j := by
  rw [ObjectProperty.FullSubcategory.comp_hom, Inserter.comp_hom, HermitianChain.comp_app]

/-- Morphisms of hermitian shtukas commute with the Frobenius isomorphisms. -/
@[reassoc]
theorem frobeniusIso_hom_app_last {E F : HermitianShtuka σ f L n ha x} (φ : E ⟶ F) :
    E.frobeniusIso.hom ≫ φ.hom.hom.app (Fin.last r) =
      (HermitianBundle.frobeniusTwist ha).map (φ.hom.hom.app 0) ≫ F.frobeniusIso.hom :=
  -- The functors that define the inserter are evaluated by definition.
  φ.hom.comm.symm

/-- A morphism of chains that commutes with the Frobenius isomorphisms is a morphism of hermitian
shtukas. -/
def homMk {E F : HermitianShtuka σ f L n ha x} (φ : E.chain ⟶ F.chain)
    (h : E.frobeniusIso.hom ≫ φ.app (Fin.last r) =
      (HermitianBundle.frobeniusTwist ha).map (φ.app 0) ≫ F.frobeniusIso.hom) : E ⟶ F :=
  ObjectProperty.homMk ⟨φ, h.symm⟩

/-- The morphism of chains underlying `homMk` is the given one. -/
@[simp]
theorem homMk_hom_hom {E F : HermitianShtuka σ f L n ha x} (φ : E.chain ⟶ F.chain) (h) :
    (homMk φ h).hom.hom = φ := (rfl)

/-- An isomorphism of chains that commutes with the Frobenius isomorphisms is an isomorphism of
hermitian shtukas. -/
def isoMk {E F : HermitianShtuka σ f L n ha x} (e : E.chain ≅ F.chain)
    (h : E.frobeniusIso.hom ≫ e.hom.app (Fin.last r) =
      (HermitianBundle.frobeniusTwist ha).map (e.hom.app 0) ≫ F.frobeniusIso.hom) : E ≅ F :=
  Inserter.IsoInserter.isoMk e h.symm

/-- The morphism of chains underlying `isoMk` is the given one. -/
@[simp]
theorem isoMk_hom_hom_hom {E F : HermitianShtuka σ f L n ha x} (e : E.chain ≅ F.chain) (h) :
    (isoMk e h).hom.hom.hom = e.hom := (rfl)

/-- The morphism of chains underlying the inverse of `isoMk` is the inverse of the given one. -/
@[simp]
theorem isoMk_inv_hom_hom {E F : HermitianShtuka σ f L n ha x} (e : E.chain ≅ F.chain) (h) :
    (isoMk e h).inv.hom.hom = e.inv := (rfl)

/-- Two morphisms of hermitian shtukas are equal if they agree on the hermitian bundles. -/
@[ext]
theorem hom_ext {E F : HermitianShtuka σ f L n ha x} {φ ψ : E ⟶ F}
    (h : ∀ j, φ.hom.hom.app j = ψ.hom.hom.app j) : φ = ψ :=
  (forget σ f L n ha x).map_injective (HermitianChain.hom_ext h)

section Lift

variable {C : Type*} [Category* C]

/-- A functor `H` to chains of modifications of hermitian bundles, with a natural isometry between
the Frobenius twist of the first bundle of `H A` and the last bundle of `H A`, gives a functor to
hermitian shtukas. -/
@[expose]
def lift (H : C ⥤ HermitianChain (σ.baseChange S.hom f) L n fun i ↦ graphSection (x i))
    (η : H ⋙ HermitianChain.bundleFunctor _ L n _ 0 ⋙ HermitianBundle.frobeniusTwist ha ≅
      H ⋙ HermitianChain.bundleFunctor _ L n _ (Fin.last r)) : C ⥤ HermitianShtuka σ f L n ha x :=
  Inserter.IsoInserter.lift H η

variable (H : C ⥤ HermitianChain (σ.baseChange S.hom f) L n fun i ↦ graphSection (x i))
  (η : H ⋙ HermitianChain.bundleFunctor _ L n _ 0 ⋙ HermitianBundle.frobeniusTwist ha ≅
    H ⋙ HermitianChain.bundleFunctor _ L n _ (Fin.last r))

@[simp]
theorem lift_obj_chain (A : C) : ((lift H η).obj A).chain = H.obj A := (rfl)

@[simp]
theorem lift_obj_frobeniusIso (A : C) : ((lift H η).obj A).frobeniusIso = η.app A := Iso.ext rfl

@[simp]
theorem lift_map_hom_hom {A A' : C} (g : A ⟶ A') : ((lift H η).map g).hom.hom = H.map g := (rfl)

@[simp]
theorem lift_comp_forget : lift H η ⋙ forget σ f L n ha x = H := (rfl)

/-- A natural isomorphism between the underlying chains of two functors to hermitian shtukas is a
natural isomorphism of the functors if it commutes with the Frobenius isomorphisms. -/
def natIsoMk {G G' : C ⥤ HermitianShtuka σ f L n ha x}
    (e : G ⋙ forget σ f L n ha x ≅ G' ⋙ forget σ f L n ha x)
    (h : ∀ A, (G.obj A).frobeniusIso.hom ≫ (e.hom.app A).app (Fin.last r) =
      (HermitianBundle.frobeniusTwist ha).map ((e.hom.app A).app 0) ≫
        (G'.obj A).frobeniusIso.hom) : G ≅ G' :=
  Inserter.IsoInserter.natIsoMk e fun A ↦ (h A).symm

@[simp]
theorem natIsoMk_hom_app_hom_hom {G G' : C ⥤ HermitianShtuka σ f L n ha x}
    (e : G ⋙ forget σ f L n ha x ≅ G' ⋙ forget σ f L n ha x) (h) (A : C) :
    ((natIsoMk e h).hom.app A).hom.hom = e.hom.app A := (rfl)

@[simp]
theorem natIsoMk_inv_app_hom_hom {G G' : C ⥤ HermitianShtuka σ f L n ha x}
    (e : G ⋙ forget σ f L n ha x ≅ G' ⋙ forget σ f L n ha x) (h) (A : C) :
    ((natIsoMk e h).inv.app A).hom.hom = e.inv.app A := (rfl)

end Lift

/-! ### Constant shtukas -/

/-- The **constant hermitian shtuka** without legs of a hermitian bundle `E` on `X'`, as a functor
of `E`: its bundle is the pullback `E_S` of `E` to `S × X'`, with the canonical isometry
`(Frob_S × id)^* E_S ≅ E_S`. -/
-- The body is exposed because the statements of its lemmas typecheck only by unfolding it.
@[expose]
def ofBundle (ha : Nat.card k = p ^ a) (x : Fin 0 → (S ⟶ Over.mk (ν ≫ f))) :
    HermitianBundle σ L n ⥤ HermitianShtuka σ f L n ha x :=
  lift
    (HermitianBundle.pullbackSnd σ f L n S ⋙
      HermitianChain.const _ L n fun i ↦ graphSection (x i))
    -- Every bundle of a chain of length `0` is the given one by definition.
    (HermitianBundle.pullbackSndTwistIso σ f L n S ha)

/-- The chain of the constant shtuka of `E` consists of the pullback of `E`. -/
@[simp]
theorem ofBundle_obj_chain (ha : Nat.card k = p ^ a) (x : Fin 0 → (S ⟶ Over.mk (ν ≫ f)))
    (E : HermitianBundle σ L n) : ((ofBundle ha x).obj E).chain =
      (HermitianChain.const _ L n fun i ↦ graphSection (x i)).obj
        ((HermitianBundle.pullbackSnd σ f L n S).obj E) := (rfl)

/-- The Frobenius isomorphism of the constant shtuka of `E` is the canonical one. -/
@[simp]
theorem ofBundle_obj_frobeniusIso (ha : Nat.card k = p ^ a) (x : Fin 0 → (S ⟶ Over.mk (ν ≫ f)))
    (E : HermitianBundle σ L n) : ((ofBundle ha x).obj E).frobeniusIso =
      (HermitianBundle.pullbackSndTwistIso σ f L n S ha).app E := Iso.ext rfl

/-- The morphism of constant shtukas given by `φ` is the pullback of `φ`. -/
@[simp]
theorem ofBundle_map_hom_hom (ha : Nat.card k = p ^ a) (x : Fin 0 → (S ⟶ Over.mk (ν ≫ f)))
    {E F : HermitianBundle σ L n} (φ : E ⟶ F) : ((ofBundle ha x).map φ).hom.hom =
      (HermitianChain.const _ L n fun i ↦ graphSection (x i)).map
        ((HermitianBundle.pullbackSnd σ f L n S).map φ) :=
  (rfl)

end HermitianShtuka

end

end TauCeti.AlgebraicGeometry
