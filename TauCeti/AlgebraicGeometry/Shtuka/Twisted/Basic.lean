/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGrassmannian.BeilinsonDrinfeld.Basic
public import TauCeti.AlgebraicGeometry.Shtuka.Twisted.FrobeniusDivisors
public import TauCeti.AlgebraicGeometry.VectorBundle.Iwahori.HeckeChain
public import TauCeti.CategoryTheory.Inserter.UniversalProperty
public import TauCeti.Data.Finsupp.Coboundary
import TauCeti.CategoryTheory.Thin

/-!
# Shtukas with a fractional twist at infinity

Let `k` be a finite field with `q` elements, `X` a scheme over `k` (in the applications a smooth
projective curve) and `S` a scheme over `k`. Let `Dᵢ`, `i : σ`, be a family of divisors of `S × X`
permuted by Frobenius (`FrobeniusDivisors`), let `x_i : S ⟶ X`, `i : I`, be points, the _legs_, with
signs `μ_i ∈ {1, -1}`, and let `δ : σ →₀ ℤ`. A _twisted shtuka_ of rank `n` over `S` is a chain

```text
E₀ ⤳ E₁ ⤳ ⋯ ⤳ E_m,      (τE₀)⟦δ⟧ ≅ E_m,
```

of Iwahori bundles of rank `n` along the `Dᵢ`, in which the step at the leg `x_i` is an elementary
modification of sign `μ_i` along the graph of `x_i`. Here `τE₀` is the Frobenius twist of `E₀`, and
`⟦δ⟧` is the fractional twist by the divisor `D_∞ = ∑ᵢ (δᵢ/n) Dᵢ`. So the Frobenius isomorphism is
`E_m ≅ (τE₀)(D_∞)`, where the Frobenius twist is taken before the fractional twist.

In the applications the `Dᵢ` comprise the products `S × x` for the closed points `x` of a level
divisor, which are fixed by Frobenius, and the graphs of the conjugates of an `S`-valued point over
each closed point at infinity, which are permuted cyclically; `D_∞` is supported on the latter.
The legs may meet the `Dᵢ`.

The Frobenius twist does not commute with the fractional twists, because Frobenius permutes the
`Dᵢ`: one has `(τE)⟦v⟧ ≅ τ(E⟦ψ_* v⟧)` (`FrobeniusDivisors.frobeniusTwistShiftIso`). Therefore the
fractional twist by `ψ_* v` of all bundles of a shtuka changes `δ` by the coboundary `ψ_* v - v`.
This gives an equivalence between the categories of shtukas for `δ` and for `δ + ψ_* v - v`
(`TwistedShtuka.rotateEquivalence`), and for `ψ_* v = v` an autoequivalence of the category of
shtukas for `δ`.

The category of shtukas is the category of objects of `IwahoriHeckeChain` with an isomorphism
between the values of the functors `(E_j) ↦ (τE₀)⟦δ⟧` and `(E_j) ↦ E_m`, that is, an
`Inserter.IsoInserter`. The moduli problem uses the isomorphisms of this category.

## Main declarations

* `TwistedShtuka`: the category of twisted shtukas;
* `TwistedShtuka.chain`, `TwistedShtuka.bundle`, `TwistedShtuka.frobeniusIso`: the data of a
  twisted shtuka, and `TwistedShtuka.mk`: the shtuka with given data;
* `TwistedShtuka.homMk`, `TwistedShtuka.isoMk`: morphisms and isomorphisms of twisted shtukas from
  those of chains which commute with the Frobenius isomorphisms;
* `TwistedShtuka.ofBundle`: the constant shtuka of an Iwahori bundle on `X`, without legs;
* `TwistedShtuka.rotate`, `TwistedShtuka.rotateEquivalence`: the fractional twist of all bundles of
  a shtuka, with `TwistedShtuka.rotateCompIso` for its compatibility with sums.

The degrees of the bundles are the subject of
`TauCeti/AlgebraicGeometry/Shtuka/Twisted/Degree.lean`.

## References

* Z. Yun and W. Zhang, *Shtukas and the Taylor expansion of L-functions (II)*, Section 3.2.
-/

public section

open CategoryTheory Limits

universe w w' u

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme

noncomputable section

variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] {a : ℕ}
  {ha : Nat.card k = p ^ a} {X : Scheme.{u}} {f : X ⟶ Spec (.of k)} {S : Over (Spec (.of k))}
  {σ : Type w} {I : Type w'} [Fintype I] {m : ℕ}

section

variable (𝔇 : FrobeniusDivisors ha f S σ) (c : I → Fin m) (n : ℕ) (x : I → (S ⟶ Over.mk f))
  (μ : I → ℤˣ) (δ : σ →₀ ℤ)

/-- The chains of modifications underlying twisted shtukas: chains `E₀ ⤳ E₁ ⤳ ⋯ ⤳ E_m` of Iwahori
bundles of rank `n` on `S × X`, along a family of divisors permuted by Frobenius, in which the step
`c i` is an elementary modification of sign `μ i` along the graph of `x i`, and the step `j` is
defined on `legsCompl c x j`, away from the graphs of the `x i` with `c i = j`. -/
abbrev TwistedShtuka.Chain : Type _ :=
  IwahoriHeckeChain 𝔇.divisor n (legsCompl c x) c (fun i ↦ graphSection (x i)) μ

/-- A **twisted shtuka** of rank `n` over `S`, for a family of divisors `Dᵢ` of `S × X` permuted by
Frobenius, legs `x i : S ⟶ X` with signs `μ i`, and `δ : σ →₀ ℤ`: a chain `E₀ ⤳ E₁ ⤳ ⋯ ⤳ E_m` of
Iwahori bundles along the `Dᵢ`, in which the step `c i` is an elementary modification of sign `μ i`
along the graph of `x i`, with an isomorphism `(τE₀)⟦δ⟧ ≅ E_m`. The definition is intended for
injective `c`, that is, at most one leg in each step. -/
abbrev TwistedShtuka : Type _ :=
  Inserter.IsoInserter
    (IwahoriHeckeChain.bundleFunctor 𝔇.divisor n (legsCompl c x) c (fun i ↦ graphSection (x i)) μ 0
      ⋙ 𝔇.frobeniusTwist n ⋙ shiftFunctor (IwahoriBundle 𝔇.divisor n) δ)
    (IwahoriHeckeChain.bundleFunctor 𝔇.divisor n (legsCompl c x) c (fun i ↦ graphSection (x i)) μ
      (Fin.last m))

end

namespace TwistedShtuka

variable {𝔇 : FrobeniusDivisors ha f S σ} {c : I → Fin m} {n : ℕ} {x : I → (S ⟶ Over.mk f)}
  {μ : I → ℤˣ} {δ δ' : σ →₀ ℤ}

/-- The chain of modifications `E₀ ⤳ E₁ ⤳ ⋯ ⤳ E_m` of a twisted shtuka. -/
abbrev chain (E : TwistedShtuka 𝔇 c n x μ δ) : Chain 𝔇 c n x μ := E.obj.obj

/-- The Iwahori bundle `E_j` of a twisted shtuka. -/
abbrev bundle (E : TwistedShtuka 𝔇 c n x μ δ) (j : Fin (m + 1)) : IwahoriBundle 𝔇.divisor n :=
  (IwahoriHeckeChain.bundleFunctor _ _ _ _ _ _ j).obj E.chain

/-- The Frobenius isomorphism `(τE₀)⟦δ⟧ ≅ E_m` of a twisted shtuka. -/
def frobeniusIso (E : TwistedShtuka 𝔇 c n x μ δ) :
    ((𝔇.frobeniusTwist n).obj (E.bundle 0))⟦δ⟧ ≅ E.bundle (Fin.last m) :=
  (Inserter.IsoInserter.structureIso _ _).app E

/-- The Frobenius isomorphism is the structure morphism of the underlying object of the inserter. -/
theorem frobeniusIso_hom (E : TwistedShtuka 𝔇 c n x μ δ) : E.frobeniusIso.hom = E.obj.hom := (rfl)

/-- The twisted shtuka given by a chain of modifications and an isomorphism `(τE₀)⟦δ⟧ ≅ E_m`. -/
-- The body is exposed because the statement of `mk_frobeniusIso` typechecks only by unfolding it.
@[expose]
def mk (C : Chain 𝔇 c n x μ)
    (e : ((𝔇.frobeniusTwist n).obj ((IwahoriHeckeChain.bundleFunctor _ _ _ _ _ _ 0).obj C))⟦δ⟧ ≅
      (IwahoriHeckeChain.bundleFunctor _ _ _ _ _ _ (Fin.last m)).obj C) :
    TwistedShtuka 𝔇 c n x μ δ :=
  Inserter.IsoInserter.mk C e

/-- The chain of `mk C e` is `C`. -/
@[simp]
theorem mk_chain (C : Chain 𝔇 c n x μ) (e) : (mk (δ := δ) C e).chain = C := (rfl)

/-- The Frobenius isomorphism of `mk C e` is `e`. -/
@[simp]
theorem mk_frobeniusIso (C : Chain 𝔇 c n x μ) (e) : (mk (δ := δ) C e).frobeniusIso = e :=
  Iso.ext rfl

/-- A twisted shtuka is given by its chain and its Frobenius isomorphism. -/
@[simp]
theorem mk_chain_frobeniusIso (E : TwistedShtuka 𝔇 c n x μ δ) :
    mk E.chain E.frobeniusIso = E := (rfl)

/-- Morphisms of twisted shtukas commute with the Frobenius isomorphisms. -/
@[reassoc]
theorem frobeniusIso_hom_naturality {E F : TwistedShtuka 𝔇 c n x μ δ} (φ : E ⟶ F) :
    E.frobeniusIso.hom ≫ (IwahoriHeckeChain.bundleFunctor _ _ _ _ _ _ (Fin.last m)).map φ.hom.hom =
      ((𝔇.frobeniusTwist n).map ((IwahoriHeckeChain.bundleFunctor _ _ _ _ _ _ 0).map
        φ.hom.hom))⟦δ⟧' ≫ F.frobeniusIso.hom :=
  -- The two sides agree by evaluating the composites of functors that define the inserter.
  φ.hom.comm.symm

/-- A morphism of chains that commutes with the Frobenius isomorphisms is a morphism of twisted
shtukas. -/
def homMk {E F : TwistedShtuka 𝔇 c n x μ δ} (φ : E.chain ⟶ F.chain)
    (h : E.frobeniusIso.hom ≫ (IwahoriHeckeChain.bundleFunctor _ _ _ _ _ _ (Fin.last m)).map φ =
      ((𝔇.frobeniusTwist n).map ((IwahoriHeckeChain.bundleFunctor _ _ _ _ _ _ 0).map φ))⟦δ⟧' ≫
        F.frobeniusIso.hom) : E ⟶ F :=
  -- `frobeniusIso` is the structure morphism of the inserter (`frobeniusIso_hom`), and `h` is the
  -- condition on its morphisms by evaluating the composites of functors that define the inserter.
  ObjectProperty.homMk ⟨φ, h.symm⟩

/-- The morphism of chains underlying `homMk φ h` is `φ`. -/
@[simp]
theorem homMk_hom_hom {E F : TwistedShtuka 𝔇 c n x μ δ} (φ : E.chain ⟶ F.chain) (h) :
    (homMk φ h).hom.hom = φ := (rfl)

/-- An isomorphism of chains that commutes with the Frobenius isomorphisms is an isomorphism of
twisted shtukas. -/
def isoMk {E F : TwistedShtuka 𝔇 c n x μ δ} (e : E.chain ≅ F.chain)
    (h : E.frobeniusIso.hom ≫
        (IwahoriHeckeChain.bundleFunctor _ _ _ _ _ _ (Fin.last m)).map e.hom =
      ((𝔇.frobeniusTwist n).map ((IwahoriHeckeChain.bundleFunctor _ _ _ _ _ _ 0).map e.hom))⟦δ⟧' ≫
        F.frobeniusIso.hom) : E ≅ F :=
  -- As in `homMk`, `h` is the condition of the inserter by evaluating composites of functors.
  Inserter.IsoInserter.isoMk e h.symm

/-- The morphism of chains underlying `isoMk e h` is that of `e`. -/
@[simp]
theorem isoMk_hom_hom_hom {E F : TwistedShtuka 𝔇 c n x μ δ} (e : E.chain ≅ F.chain) (h) :
    (isoMk e h).hom.hom.hom = e.hom := (rfl)

/-- The morphism of chains underlying the inverse of `isoMk e h` is the inverse of `e`. -/
@[simp]
theorem isoMk_inv_hom_hom {E F : TwistedShtuka 𝔇 c n x μ δ} (e : E.chain ≅ F.chain) (h) :
    (isoMk e h).inv.hom.hom = e.inv := (rfl)

section Constant

variable (ha S c n x μ) in
/-- The **constant shtuka** of an Iwahori bundle `E` on `X`, without legs and with `δ = 0`: every
bundle is the pullback of `E` to `S × X`, every modification is the identity, and the Frobenius
isomorphism is the canonical one. -/
-- The body is exposed because the statement of `ofBundle_obj_frobeniusIso_hom_hom_app` typechecks
-- only by unfolding it.
@[expose]
def ofBundle [IsEmpty I] (D : σ → X.IdealSheafData) :
    IwahoriBundle D n ⥤ TwistedShtuka (.ofDivisors ha f S D) c n x μ 0 :=
  -- The first and the last isomorphism identify the bundles of the constant chain with the given
  -- Iwahori bundle.
  Inserter.IsoInserter.lift
    (FrobeniusDivisors.pullbackIwahoriBundle ha f S n D ⋙ IwahoriHeckeChain.const _ n _ c _ μ)
    (Functor.isoWhiskerLeft (FrobeniusDivisors.pullbackIwahoriBundle ha f S n D)
        (Functor.isoWhiskerRight (IwahoriHeckeChain.constCompBundleFunctorIso _ n _ c _ μ 0)
          ((FrobeniusDivisors.ofDivisors ha f S D).frobeniusTwist n ⋙ shiftFunctor _ 0)) ≪≫
      Functor.isoWhiskerLeft (FrobeniusDivisors.pullbackIwahoriBundle ha f S n D ⋙
        (FrobeniusDivisors.ofDivisors ha f S D).frobeniusTwist n) (shiftFunctorZero _ _) ≪≫
      FrobeniusDivisors.pullbackIwahoriBundleCompFrobeniusTwist ha f S n D ≪≫
      Functor.isoWhiskerLeft (FrobeniusDivisors.pullbackIwahoriBundle ha f S n D)
        (IwahoriHeckeChain.constCompBundleFunctorIso _ n _ c _ μ (Fin.last m)).symm)

variable {D : σ → X.IdealSheafData} [IsEmpty I]

/-- The chain of the constant shtuka of `E` is the constant chain of the pullback of `E`. -/
@[simp]
theorem ofBundle_obj_chain (E : IwahoriBundle D n) :
    ((ofBundle ha S c n x μ D).obj E).chain = (IwahoriHeckeChain.const _ n _ c _ μ).obj
      ((FrobeniusDivisors.pullbackIwahoriBundle ha f S n D).obj E) := (rfl)

/-- The constant shtuka of a morphism is the constant chain of its pullback. -/
@[simp]
theorem ofBundle_map_hom_hom {E F : IwahoriBundle D n} (φ : E ⟶ F) :
    ((ofBundle ha S c n x μ D).map φ).hom.hom = (IwahoriHeckeChain.const _ n _ c _ μ).map
      ((FrobeniusDivisors.pullbackIwahoriBundle ha f S n D).map φ) := (rfl)

/-- The Frobenius isomorphism of a constant shtuka: up to the identification of `d + 0` with `d`, it
is the isomorphism of the pullback of `E` with its Frobenius twist. -/
theorem ofBundle_obj_frobeniusIso_hom_hom_app (E : IwahoriBundle D n) {d : σ →₀ ℤ}
    (g : d + 0 ⟶ d) :
    ((ofBundle ha S c n x μ D).obj E).frobeniusIso.hom.hom.app d =
      (((FrobeniusDivisors.ofDivisors ha f S D).frobeniusTwist n).obj
          ((FrobeniusDivisors.pullbackIwahoriBundle ha f S n D).obj E)).obj.map g ≫
        ((FrobeniusDivisors.pullbackIwahoriBundleCompFrobeniusTwist ha f S n D).hom.app
          E).hom.app d := by
  let E' := (FrobeniusDivisors.pullbackIwahoriBundle ha f S n D).obj E
  have h₀ := (congrArg (Scheme.Modules.pullback
      (partialFrobenius (IsPullback.of_hasPullback S.hom f).flip ha)).map
    (IwahoriHeckeChain.constCompBundleFunctorIso_hom_app_hom_app (U := legsCompl c x) (c := c)
      (γ := fun i ↦ graphSection (x i)) (μ := μ) 0 E' ((d + 0).mapDomain id))).trans
    (CategoryTheory.Functor.map_id _ _)
  have h₁ := IwahoriBundle.shiftFunctorZero_hom_app_hom_app
    (((FrobeniusDivisors.ofDivisors ha f S D).frobeniusTwist n).obj E') g
  have h₂ := IwahoriHeckeChain.constCompBundleFunctorIso_inv_app_hom_app (U := legsCompl c x)
    (c := c) (γ := fun i ↦ graphSection (x i)) (μ := μ) (Fin.last m) E' d
  -- The Frobenius isomorphism is the composite of these members and of the isomorphism on the
  -- right-hand side, by definition.
  exact (congr($h₀ ≫ $h₁ ≫ _ ≫ $h₂)).trans
    ((Category.id_comp _).trans (congrArg (_ ≫ ·) (Category.comp_id _)))

end Constant

section Rotate

variable {v : σ →₀ ℤ} (h : δ' + v = δ + v.mapDomain 𝔇.index)

/-- The Frobenius isomorphism of the fractional twist by `ψ_* v` of all bundles of a twisted shtuka
`E` for `δ`. As `τ(E₀⟦ψ_* v⟧)` is `(τE₀)⟦v⟧` (`FrobeniusDivisors.frobeniusTwistShiftIso`), it is the
twist by `ψ_* v` of the Frobenius isomorphism of `E`, if `δ' + v = δ + ψ_* v`. -/
def rotateFrobeniusIso (E : TwistedShtuka 𝔇 c n x μ δ) :
    ((𝔇.frobeniusTwist n).obj ((E.bundle 0)⟦v.mapDomain 𝔇.index⟧))⟦δ'⟧ ≅
      (E.bundle (Fin.last m))⟦v.mapDomain 𝔇.index⟧ :=
  (shiftFunctor _ δ').mapIso ((𝔇.frobeniusTwistShiftIso n v).symm.app (E.bundle 0)) ≪≫
    (shiftFunctorAdd' _ v δ' _ ((add_comm v δ').trans h)).symm.app _ ≪≫
      (shiftFunctorAdd _ δ (v.mapDomain 𝔇.index)).app _ ≪≫
        (shiftFunctor _ (v.mapDomain 𝔇.index)).mapIso E.frobeniusIso

/-- The members of `rotateFrobeniusIso` are those of the Frobenius isomorphism of `E`, preceded by
the identification of the indices. -/
theorem rotateFrobeniusIso_hom_hom_app (E : TwistedShtuka 𝔇 c n x μ δ) (d : σ →₀ ℤ)
    (g : (d + δ').mapDomain 𝔇.index + v.mapDomain 𝔇.index ⟶
      (d + v.mapDomain 𝔇.index + δ).mapDomain 𝔇.index) :
    (E.rotateFrobeniusIso h).hom.hom.app d = (Scheme.Modules.pullback _).map
      ((E.bundle 0).obj.map g) ≫ E.frobeniusIso.hom.hom.app (d + v.mapDomain 𝔇.index) := by
  let F := (E.bundle 0).obj ⋙ Scheme.Modules.pullback
    (partialFrobenius (IsPullback.of_hasPullback S.hom f).flip ha)
  let τ := (𝔇.frobeniusTwist n).obj (E.bundle 0)
  let a₁ : (d + δ').mapDomain 𝔇.index + v.mapDomain 𝔇.index ⟶ (d + δ' + v).mapDomain 𝔇.index :=
    eqToHom Finsupp.mapDomain_add.symm
  let b₂ : d + δ' + v ⟶ d + (δ + v.mapDomain 𝔇.index) := eqToHom (by rw [add_assoc, h])
  let b₃ : d + (δ + v.mapDomain 𝔇.index) ⟶ d + v.mapDomain 𝔇.index + δ :=
    eqToHom (by rw [add_comm δ, add_assoc])
  have h₁ := 𝔇.frobeniusTwistShiftIso_inv_app_hom_app n (E.bundle 0) a₁
  have h₂ := IwahoriBundle.shiftFunctorAdd'_inv_app_hom_app τ ((add_comm v δ').trans h) b₂
  have h₃ := IwahoriBundle.shiftFunctorAdd_hom_app_hom_app τ b₃
  let a₂ := (Finsupp.mapDomain_mono (f := 𝔇.index) (α := ℤ)).functor.map b₂
  let a₃ := (Finsupp.mapDomain_mono (f := 𝔇.index) (α := ℤ)).functor.map b₃
  rw [𝔇.frobeniusTwist_obj_obj_map n (E.bundle 0) _ a₂] at h₂
  rw [𝔇.frobeniusTwist_obj_obj_map n (E.bundle 0) _ a₃] at h₃
  have H₁ := F.map_comp_map_eq_assoc a₁ (a₂ ≫ a₃) g (E.frobeniusIso.hom.hom.app _)
  have H₂ := F.map_comp_map_eq_assoc a₂ a₃ (a₂ ≫ a₃) (E.frobeniusIso.hom.hom.app _)
  -- By `IwahoriBundle.shiftFunctor_map_hom_app`, the members of the twist of a morphism are members
  -- of the morphism, by definition. So the left-hand side is the composite of the members in `h₁`,
  -- `h₂` and `h₃` and of a member of `E.frobeniusIso`.
  exact (congr($h₁ ≫ $h₂ ≫ $h₃ ≫ _)).trans ((congrArg (F.map a₁ ≫ ·) H₂).trans H₁)

/-- **Change of the coefficients at infinity by a Frobenius coboundary.** If `δ' + v = δ + ψ_* v`,
the fractional twist by `ψ_* v` of all bundles is a functor from the twisted shtukas for `δ` to
those for `δ'`. For `ψ_* v = v` the coefficients do not change. -/
-- The body is exposed because the statements of `rotate_obj_frobeniusIso` and `rotate_map_hom_hom`
-- typecheck only by unfolding it.
@[expose]
def rotate : TwistedShtuka 𝔇 c n x μ δ ⥤ TwistedShtuka 𝔇 c n x μ δ' :=
  Inserter.IsoInserter.lift
    (Inserter.IsoInserter.forget _ _ ⋙ shiftFunctor (Chain 𝔇 c n x μ) (v.mapDomain 𝔇.index))
    -- The bundles of a twisted chain are the twists of its bundles, by definition
    -- (`IwahoriHeckeChain.bundleFunctor_obj_shiftFunctor_obj` and, for morphisms,
    -- `IwahoriHeckeChain.bundleFunctor_map_shiftFunctor_map`), so
    -- `rotateFrobeniusIso` is an isomorphism between bundles of the twisted chain.
    (NatIso.ofComponents (fun E ↦ E.rotateFrobeniusIso h) fun {E F} φ ↦ by
      ext d : 3
      let g := eqToHom (Finsupp.mapDomain_add_add_mapDomain h d)
      have h₁ := congrArg (Scheme.Modules.pullback
          (partialFrobenius (IsPullback.of_hasPullback S.hom f).flip ha)).map
        (((IwahoriHeckeChain.bundleFunctor _ _ _ _ _ _ 0).map φ.hom.hom).hom.naturality g)
      have h₂ := congr(($(frobeniusIso_hom_naturality φ)).hom.app (d + v.mapDomain 𝔇.index))
      rw [Functor.map_comp, Functor.map_comp] at h₁
      have h₃ := reassoc_of% h₁
      -- The members of a twisted chain are members of the chain by definition.
      exact (congrArg (_ ≫ ·) (F.rotateFrobeniusIso_hom_hom_app h d g)).trans
        ((h₃ _).symm.trans ((congrArg _ h₂.symm).trans ((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ _) (E.rotateFrobeniusIso_hom_hom_app h d g).symm)))))

/-- The chain of the rotation of `E` is the fractional twist by `ψ_* v` of the chain of `E`. -/
@[simp]
theorem rotate_obj_chain (E : TwistedShtuka 𝔇 c n x μ δ) : ((rotate h).obj E).chain =
    E.chain⟦v.mapDomain 𝔇.index⟧ := (rfl)

/-- The Frobenius isomorphism of the rotation of `E` is `rotateFrobeniusIso`. -/
@[simp]
theorem rotate_obj_frobeniusIso (E : TwistedShtuka 𝔇 c n x μ δ) :
    ((rotate h).obj E).frobeniusIso = E.rotateFrobeniusIso h := Iso.ext rfl

/-- The rotation of a morphism is its fractional twist by `ψ_* v`. -/
@[simp]
theorem rotate_map_hom_hom {E F : TwistedShtuka 𝔇 c n x μ δ} (φ : E ⟶ F) :
    ((rotate h).map φ).hom.hom = φ.hom.hom⟦v.mapDomain 𝔇.index⟧' := (rfl)

/-- The members of the Frobenius isomorphism commute with the maps of the chains. -/
private theorem frobeniusIso_hom_hom_app_comp_map (E : TwistedShtuka 𝔇 c n x μ δ) {b d d' : σ →₀ ℤ}
    (g : b ⟶ (d + δ).mapDomain 𝔇.index) (t : d ⟶ d') (g' : b ⟶ (d' + δ).mapDomain 𝔇.index) :
    ((Scheme.Modules.pullback _).map ((E.bundle 0).obj.map g) ≫ E.frobeniusIso.hom.hom.app d) ≫
        (E.bundle (Fin.last m)).obj.map t =
      (Scheme.Modules.pullback _).map ((E.bundle 0).obj.map g') ≫
        E.frobeniusIso.hom.hom.app d' := by
  have h₁ := E.frobeniusIso.hom.hom.naturality t
  let t' : (d + δ).mapDomain 𝔇.index ⟶ (d' + δ).mapDomain 𝔇.index :=
    homOfLE (Finsupp.mapDomain_mono (add_le_add_left (leOfHom t) δ))
  -- `(τE₀)⟦δ⟧` sends `t` to the pullback of the image of `t'` in `E₀`, by definition.
  exact (Category.assoc _ _ _).trans ((congrArg _ h₁.symm).trans
    (((E.bundle 0).obj ⋙ Scheme.Modules.pullback _).map_comp_map_eq_assoc g t' g' _))

/-- **Rotations add up**: the rotations by `v` and `v'` compose to the rotation by `v + v'`. In
particular the autoequivalences given by the `v` with `ψ_* v = v` commute. -/
def rotateCompIso {δ'' v' v'' : σ →₀ ℤ} (h' : δ'' + v' = δ' + v'.mapDomain 𝔇.index)
    (h'' : δ'' + v'' = δ + v''.mapDomain 𝔇.index) (hv : v + v' = v'') :
    rotate (c := c) (n := n) (x := x) (μ := μ) h ⋙ rotate h' ≅ rotate h'' :=
  Inserter.IsoInserter.natIsoMk
    (Functor.isoWhiskerLeft (Inserter.IsoInserter.forget _ _)
      (shiftFunctorAdd' (Chain 𝔇 c n x μ) _ _ _ (by rw [← Finsupp.mapDomain_add, hv])).symm)
    fun E ↦ by
    ext d : 3
    have hw : v.mapDomain 𝔇.index + v'.mapDomain 𝔇.index = v''.mapDomain 𝔇.index := by
      rw [← Finsupp.mapDomain_add, hv]
    have ht (b : σ →₀ ℤ) : b + v'.mapDomain 𝔇.index + v.mapDomain 𝔇.index =
        b + v''.mapDomain 𝔇.index := by rw [← hw, add_right_comm, add_assoc]
    have key (b : σ →₀ ℤ) (j : Fin (m + 1)) := congr(($(
      IwahoriHeckeChain.shiftFunctorAdd'_inv_app_hom_app E.chain hw (eqToHom (ht b))).app j).hom)
    let F := (E.bundle 0).obj ⋙ Scheme.Modules.pullback
      (partialFrobenius (IsPullback.of_hasPullback S.hom f).flip ha)
    let g := eqToHom (Finsupp.mapDomain_add_add_mapDomain h (d + v'.mapDomain 𝔇.index))
    let g' := (Shift.translation (v.mapDomain 𝔇.index)).map
      (eqToHom (Finsupp.mapDomain_add_add_mapDomain h' d))
    let g'' := eqToHom (Finsupp.mapDomain_add_add_mapDomain h'' d)
    -- Both sides are `F(g)` for a map `g` of indices, followed by a member of `E.frobeniusIso`.
    have H₁ := F.map_comp_map_eq_assoc (eqToHom (ht _)) g'' (eqToHom (ht _) ≫ g'')
      (E.frobeniusIso.hom.hom.app _)
    have H₂ := F.map_comp_map_eq_assoc g' g (g' ≫ g) (E.frobeniusIso.hom.hom.app _)
    have H₃ := E.frobeniusIso_hom_hom_app_comp_map (g' ≫ g) (eqToHom (ht d))
      (eqToHom (ht _) ≫ g'')
    have R := (((rotate h).obj E).rotateFrobeniusIso_hom_hom_app h' d
      (eqToHom (Finsupp.mapDomain_add_add_mapDomain h' d))).trans ((congrArg (F.map g' ≫ ·)
        (E.rotateFrobeniusIso_hom_hom_app h (d + v'.mapDomain 𝔇.index) g)).trans H₂)
    -- The Frobenius isomorphism of a rotation is `rotateFrobeniusIso` (`rotate_obj_frobeniusIso`),
    -- and the members of a twisted chain are members of the chain, by definition.
    exact (congr((Scheme.Modules.pullback _).map $(key _ 0) ≫
      $(E.rotateFrobeniusIso_hom_hom_app h'' d g''))).trans
        (H₁.trans (H₃.symm.trans (congr($R.symm ≫ $((key d (Fin.last m)).symm)))))

/-- On chains, `rotateCompIso` is the comparison of the composite of two twists with a twist. -/
@[simp]
theorem rotateCompIso_hom_app_hom_hom {δ'' v' v'' : σ →₀ ℤ}
    (h' : δ'' + v' = δ' + v'.mapDomain 𝔇.index) (h'' : δ'' + v'' = δ + v''.mapDomain 𝔇.index)
    (hv : v + v' = v'') (E : TwistedShtuka 𝔇 c n x μ δ) :
    ((rotateCompIso h h' h'' hv).hom.app E).hom.hom = (shiftFunctorAdd' _ _ _ _
      (by rw [← Finsupp.mapDomain_add, hv])).inv.app E.chain := (rfl)

/-- On chains, the inverse of `rotateCompIso` is the comparison of a twist with the composite of two
twists. -/
@[simp]
theorem rotateCompIso_inv_app_hom_hom {δ'' v' v'' : σ →₀ ℤ}
    (h' : δ'' + v' = δ' + v'.mapDomain 𝔇.index) (h'' : δ'' + v'' = δ + v''.mapDomain 𝔇.index)
    (hv : v + v' = v'') (E : TwistedShtuka 𝔇 c n x μ δ) :
    ((rotateCompIso h h' h'' hv).inv.app E).hom.hom = (shiftFunctorAdd' _ _ _ _
      (by rw [← Finsupp.mapDomain_add, hv])).hom.app E.chain := (rfl)

/-- The rotation by zero is the identity. -/
def rotateZeroIso (h : δ + v = δ + v.mapDomain 𝔇.index) (hv : v = 0) :
    rotate (c := c) (n := n) (x := x) (μ := μ) h ≅ 𝟭 _ :=
  Inserter.IsoInserter.natIsoMk
    (Functor.isoWhiskerLeft (Inserter.IsoInserter.forget _ _)
      (shiftFunctorZero' (Chain 𝔇 c n x μ) _ (by rw [hv, Finsupp.mapDomain_zero]))) fun E ↦ by
    ext d : 3
    have hw : v.mapDomain 𝔇.index = 0 := by rw [hv, Finsupp.mapDomain_zero]
    have ht (b : σ →₀ ℤ) : b + v.mapDomain 𝔇.index = b := by rw [hw, add_zero]
    have key (b : σ →₀ ℤ) (j : Fin (m + 1)) := congr(($(
      IwahoriHeckeChain.shiftFunctorZero'_hom_app_hom_app E.chain hw (eqToHom (ht b))).app j).hom)
    have H := E.frobeniusIso_hom_hom_app_comp_map
      (eqToHom (Finsupp.mapDomain_add_add_mapDomain h d)) (eqToHom (ht d)) (eqToHom (ht _))
    have R := E.rotateFrobeniusIso_hom_hom_app h d
      (eqToHom (Finsupp.mapDomain_add_add_mapDomain h d))
    -- As in `rotateCompIso`, the two sides are composites of these members by definition.
    exact (congrArg (· ≫ _) (congrArg (Scheme.Modules.pullback _).map (key _ 0))).trans
      (H.symm.trans (congr($R.symm ≫ $((key d (Fin.last m)).symm))))

/-- On chains, `rotateZeroIso` is the comparison of the twist by zero with the identity. -/
@[simp]
theorem rotateZeroIso_hom_app_hom_hom (h : δ + v = δ + v.mapDomain 𝔇.index) (hv : v = 0)
    (E : TwistedShtuka 𝔇 c n x μ δ) : ((rotateZeroIso h hv).hom.app E).hom.hom =
      (shiftFunctorZero' _ _ (by rw [hv, Finsupp.mapDomain_zero])).hom.app E.chain := (rfl)

/-- On chains, the inverse of `rotateZeroIso` is the comparison of the identity with the twist by
zero. -/
@[simp]
theorem rotateZeroIso_inv_app_hom_hom (h : δ + v = δ + v.mapDomain 𝔇.index) (hv : v = 0)
    (E : TwistedShtuka 𝔇 c n x μ δ) : ((rotateZeroIso h hv).inv.app E).hom.hom =
      (shiftFunctorZero' _ _ (by rw [hv, Finsupp.mapDomain_zero])).inv.app E.chain := (rfl)

/-- If `v + w = 0`, the rotations by `v` and by `w` are inverse to each other. -/
def rotateCompIsoId {w : σ →₀ ℤ} (h' : δ + w = δ' + w.mapDomain 𝔇.index) (hw : v + w = 0) :
    rotate (c := c) (n := n) (x := x) (μ := μ) h ⋙ rotate h' ≅ 𝟭 _ :=
  rotateCompIso h h' (by simp) hw ≪≫ rotateZeroIso (by simp) rfl

/-- On chains, `rotateCompIsoId` is the comparison of the composite of two inverse twists with the
identity. -/
@[simp]
theorem rotateCompIsoId_hom_app_hom_hom {w : σ →₀ ℤ} (h' : δ + w = δ' + w.mapDomain 𝔇.index)
    (hw : v + w = 0) (E : TwistedShtuka 𝔇 c n x μ δ) :
    ((rotateCompIsoId h h' hw).hom.app E).hom.hom = (shiftFunctorCompIsoId _ _ _
      (by rw [← Finsupp.mapDomain_add, hw, Finsupp.mapDomain_zero])).hom.app E.chain := by
  have h₀ : (0 : σ →₀ ℤ).mapDomain 𝔇.index = 0 := Finsupp.mapDomain_zero
  have hvw : v.mapDomain 𝔇.index + w.mapDomain 𝔇.index = (0 : σ →₀ ℤ).mapDomain 𝔇.index := by
    rw [← Finsupp.mapDomain_add, hw]
  ext d : 3
  let g : d + w.mapDomain 𝔇.index + v.mapDomain 𝔇.index ⟶ d + (0 : σ →₀ ℤ).mapDomain 𝔇.index :=
    eqToHom (by rw [← hvw, add_right_comm, add_assoc])
  let g' : d + (0 : σ →₀ ℤ).mapDomain 𝔇.index ⟶ d := eqToHom (by rw [h₀, add_zero])
  rw [IwahoriHeckeChain.shiftFunctorCompIsoId_hom_app_hom_app E.chain _ (g ≫ g'),
    ← E.chain.obj.map_comp_map_eq g g',
    ← IwahoriHeckeChain.shiftFunctorAdd'_inv_app_hom_app E.chain hvw g,
    ← IwahoriHeckeChain.shiftFunctorZero'_hom_app_hom_app E.chain h₀ g']
  -- `rotateCompIsoId` is the composite of `rotateCompIso` and `rotateZeroIso` by definition.
  rfl

/-- On chains, the inverse of `rotateCompIsoId` is the comparison of the identity with the composite
of two inverse twists. -/
@[simp]
theorem rotateCompIsoId_inv_app_hom_hom {w : σ →₀ ℤ} (h' : δ + w = δ' + w.mapDomain 𝔇.index)
    (hw : v + w = 0) (E : TwistedShtuka 𝔇 c n x μ δ) :
    ((rotateCompIsoId h h' hw).inv.app E).hom.hom = (shiftFunctorCompIsoId _ _ _
      (by rw [← Finsupp.mapDomain_add, hw, Finsupp.mapDomain_zero])).inv.app E.chain :=
  -- The two morphisms of `(forget _ _).mapIso (e.app E)` are the morphisms of chains underlying
  -- those of `e.app E`, by definition (`Functor.mapIso_hom`, `Functor.mapIso_inv`).
  congrArg Iso.inv (Iso.ext (rotateCompIsoId_hom_app_hom_hom h h' hw E) :
    (Inserter.IsoInserter.forget _ _).mapIso ((rotateCompIsoId h h' hw).app E) =
      (shiftFunctorCompIsoId _ _ _ _).app E.chain)

/-- **Rotation is an equivalence.** The categories of twisted shtukas for coefficients `δ` and `δ'`
which differ by a Frobenius coboundary, `δ' + v = δ + ψ_* v`, are equivalent. The inverse is the
rotation by `-v`. -/
-- The body is exposed because the statements of `rotateEquivalence_unitIso` and
-- `rotateEquivalence_counitIso` typecheck only by unfolding it.
@[expose]
def rotateEquivalence : TwistedShtuka 𝔇 c n x μ δ ≌ TwistedShtuka 𝔇 c n x μ δ' where
  functor := rotate h
  inverse := rotate (Finsupp.add_neg_eq_add_mapDomain_neg h)
  unitIso := (rotateCompIsoId h _ (add_neg_cancel v)).symm
  counitIso := rotateCompIsoId _ h (neg_add_cancel v)
  functor_unitIso_comp E := by
    have hv : v.mapDomain 𝔇.index + (-v).mapDomain 𝔇.index = 0 := by
      rw [← Finsupp.mapDomain_add, add_neg_cancel, Finsupp.mapDomain_zero]
    have H : ((shiftFunctorCompIsoId _ _ _ hv).inv.app E.chain)⟦v.mapDomain 𝔇.index⟧' ≫
        (shiftFunctorCompIsoId _ _ _ ((add_comm _ _).trans hv)).hom.app
          (E.chain⟦v.mapDomain 𝔇.index⟧) = 𝟙 _ := by
      rw [shift_shiftFunctorCompIsoId_inv_app]
      exact Iso.inv_hom_id_app _ _
    ext : 1
    simp only [Iso.symm_hom, ObjectProperty.FullSubcategory.comp_hom, Inserter.comp_hom,
      rotate_map_hom_hom, rotateCompIsoId_inv_app_hom_hom, rotateCompIsoId_hom_app_hom_hom]
    -- The chain of `(rotate h).obj E` is the twist of that of `E`, by definition
    -- (`rotate_obj_chain`).
    exact H

/-- The functor of `rotateEquivalence` is `rotate`. -/
@[simp]
theorem rotateEquivalence_functor :
    (rotateEquivalence (c := c) (n := n) (x := x) (μ := μ) h).functor = rotate h := (rfl)

/-- The inverse of the rotation by `v` is the rotation by `-v`. -/
@[simp]
theorem rotateEquivalence_inverse :
    (rotateEquivalence (c := c) (n := n) (x := x) (μ := μ) h).inverse =
      rotate (Finsupp.add_neg_eq_add_mapDomain_neg h) := (rfl)

/-- The unit of `rotateEquivalence` is the inverse of the isomorphism of the composite of the
rotations by `v` and `-v` with the identity. -/
@[simp]
theorem rotateEquivalence_unitIso :
    (rotateEquivalence (c := c) (n := n) (x := x) (μ := μ) h).unitIso =
      (rotateCompIsoId h (Finsupp.add_neg_eq_add_mapDomain_neg h) (add_neg_cancel v)).symm := (rfl)

/-- The counit of `rotateEquivalence` is the isomorphism of the composite of the rotations by `-v`
and `v` with the identity. -/
@[simp]
theorem rotateEquivalence_counitIso :
    (rotateEquivalence (c := c) (n := n) (x := x) (μ := μ) h).counitIso =
      rotateCompIsoId (Finsupp.add_neg_eq_add_mapDomain_neg h) h (neg_add_cancel v) := (rfl)

end Rotate

end TwistedShtuka

end

end TauCeti.AlgebraicGeometry
