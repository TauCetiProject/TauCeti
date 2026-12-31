/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Monoidal.Cartesian.FunctorCategory
public import Mathlib.CategoryTheory.Monoidal.Types.Basic
public import TauCeti.Data.Sym.Basic

/-!
# Ordered and unordered tuples as functors on types

This file constructs the functors `α ↦ αᵈ` of ordered `d`-tuples and `α ↦ Sym α d` of unordered
`d`-tuples on the category of types, with the projection that forgets the order. Composed with a
functor `F : D ⥤ Type w` they give the functors `X ↦ F(X)ᵈ` and `X ↦ F(X)ᵈ/Σ_d`, where the
symmetric group `Σ_d` permutes the entries. The first one is the `d`-fold product of `F`, and maps
out of the second one are the natural maps out of the first one that are invariant under `Σ_d`.

## Main definitions

* `TauCeti.CategoryTheory.tupleFunctor d`: the functor `α ↦ (Fin d → α)`, with the coordinates
  `tupleFunctor.proj`.
* `TauCeti.CategoryTheory.symFunctor d`: the functor `α ↦ Sym α d`, with the projection
  `symFunctor.π` from ordered tuples.
* `TauCeti.CategoryTheory.symFunctor.homEquiv`: the universal property of `F ⋙ symFunctor d`, with
  inverse `symFunctor.desc`.
* `TauCeti.CategoryTheory.symFunctor.append`: appending of unordered tuples.

## Main results

* `TauCeti.CategoryTheory.tupleFunctor.isLimit`: `F ⋙ tupleFunctor d` is the product of `d` copies
  of `F`.
* `TauCeti.CategoryTheory.symFunctor.isTerminalZero`: `F ⋙ symFunctor 0` is terminal.
* `TauCeti.CategoryTheory.symFunctor.append_assoc`, `symFunctor.lift_snd_fst_append`,
  `symFunctor.append_zero`, `symFunctor.zero_append`: appending is associative, commutative and
  unital.

## References

* L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  Definition VI.1.1.
* The library `formal-math-library/quantum-topology`
  (Copyright 2026 Anthropic PBC, Apache 2.0 license), path
  `library/Canon/AlgebraicGeometry/FarguesFontaine/BeilinsonDrinfeld/Divisor`, whose presheaf of
  unordered tuples `X ↦ Sym (F(X)) d` is followed here.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory

namespace TauCeti.CategoryTheory

universe w v u

/-- The functor `α ↦ αᵈ` of ordered `d`-tuples.

It is exposed because statements about `tupleFunctor d` apply its values to tuples. -/
@[expose]
def tupleFunctor (d : ℕ) : Type w ⥤ Type w where
  obj α := Fin d → α
  map f := ↾fun x ↦ f ∘ x

/-- The functor `α ↦ Sym α d` of unordered `d`-tuples, with multiplicities.

It is exposed because statements about `symFunctor d` apply its values to elements of `Sym α d`. -/
@[expose]
def symFunctor (d : ℕ) : Type w ⥤ Type w where
  obj α := Sym α d
  map f := ↾Sym.map f
  map_id α := by ext s; simp
  map_comp f g := by ext s; simp [Sym.map_map]

/-- The functor of ordered tuples applies a map to each entry. -/
@[simp]
theorem tupleFunctor_map_apply {d : ℕ} {α β : Type w} (f : α ⟶ β) (x : Fin d → α) :
    (tupleFunctor d).map f x = f ∘ x :=
  (rfl)

/-- The functor of unordered tuples applies a map to each entry. -/
@[simp]
theorem symFunctor_map_apply {d : ℕ} {α β : Type w} (f : α ⟶ β) (s : Sym α d) :
    (symFunctor d).map f s = Sym.map f s :=
  (rfl)

/-- The functor of unordered tuples applies a map to each entry of an ordering.

This is not a `simp` lemma: `symFunctor_map_apply` and `Sym.map_ofFn` already simplify the left
side. -/
theorem symFunctor_map_ofFn {d : ℕ} {α β : Type w} (f : α ⟶ β) (x : Fin d → α) :
    (symFunctor d).map f (Sym.ofFn x) = Sym.ofFn (f ∘ x) := by
  rw [symFunctor_map_apply, Sym.map_ofFn]

/-- The projection from ordered to unordered tuples. -/
def symFunctor.π (d : ℕ) : tupleFunctor.{w} d ⟶ symFunctor d where
  app _ := ↾Sym.ofFn
  naturality _ _ f := by ext x; exact (symFunctor_map_ofFn f x).symm

/-- The projection from ordered to unordered tuples forgets the order. -/
@[simp]
theorem symFunctor.π_app_apply {d : ℕ} {α : Type w} (x : Fin d → α) :
    (symFunctor.π d).app α x = Sym.ofFn x :=
  (rfl)

/-- Every unordered tuple is the image of an ordered one. -/
theorem symFunctor.π_app_surjective (d : ℕ) (α : Type w) :
    Function.Surjective ((symFunctor.π d).app α) :=
  Sym.ofFn_surjective

variable {D : Type u} [Category.{v} D] {F G : D ⥤ Type w} {d : ℕ}

variable (F) in
/-- The `i`-th coordinate `F(X)ᵈ ⟶ F(X)` of an ordered tuple. -/
def tupleFunctor.proj (i : Fin d) : F ⋙ tupleFunctor d ⟶ F where
  app _ := ↾fun x ↦ x i

/-- The `i`-th coordinate takes the `i`-th entry. -/
@[simp]
theorem tupleFunctor.proj_app_apply (i : Fin d) (X : D) (x : Fin d → F.obj X) :
    dsimp% (tupleFunctor.proj F i).app X x = x i :=
  (rfl)

variable (F d) in
/-- The functor `X ↦ F(X)ᵈ` is the product of `d` copies of `F`. -/
def tupleFunctor.isLimit :
    IsLimit (Fan.mk (F ⋙ tupleFunctor d) fun i ↦ tupleFunctor.proj F i) :=
  Fan.IsLimit.mk _
    (fun s ↦
      { app X := ↾fun a i ↦ (s.proj i).app X a
        naturality X Y f := by
          ext a
          exact funext fun i ↦ NatTrans.naturality_apply (s.proj i) f a })
    (fun s i ↦ by ext; rfl)
    (fun s m hm ↦ by
      ext X a
      exact funext fun i ↦ congr($(hm i).app X a))

namespace symFunctor

variable (F) in
/-- The functor `X ↦ Sym (F(X)) d` applies `F(g)` to each entry of an ordering.

This is not a `simp` lemma: `Functor.comp_map`, `symFunctor_map_apply` and `Sym.map_ofFn` already
simplify the left side. -/
theorem comp_map_ofFn {X Y : D} (g : X ⟶ Y) (x : Fin d → F.obj X) :
    (F ⋙ symFunctor d).map g (Sym.ofFn x) = Sym.ofFn (F.map g ∘ x) := by
  rw [Functor.comp_map, symFunctor_map_ofFn]

/-- An invariant map takes the same value on each ordering of an unordered tuple. -/
private theorem app_choose {f : F ⋙ tupleFunctor d ⟶ G}
    (hf : ∀ (X : D) (x : Fin d → F.obj X) (σ : Equiv.Perm (Fin d)),
      f.app X (x ∘ σ) = f.app X x) {X : D} (x : Fin d → F.obj X) :
    f.app X (Sym.ofFn_surjective (Sym.ofFn x)).choose = f.app X x := by
  obtain ⟨σ, hσ⟩ := Sym.ofFn_eq_ofFn_iff.1 (Sym.ofFn_surjective (Sym.ofFn x)).choose_spec
  exact (hf X _ σ).symm.trans (congrArg (f.app X) hσ)

/-- A map out of `X ↦ F(X)ᵈ` that is invariant under permutations of the entries descends to
unordered tuples. -/
noncomputable def desc (f : F ⋙ tupleFunctor d ⟶ G)
    (hf : ∀ (X : D) (x : Fin d → F.obj X) (σ : Equiv.Perm (Fin d)),
      f.app X (x ∘ σ) = f.app X x) :
    F ⋙ symFunctor d ⟶ G where
  app X := ↾fun s ↦ f.app X (Sym.ofFn_surjective s).choose
  naturality X Y g := by
    ext s
    obtain ⟨x, rfl⟩ := Sym.ofFn_surjective s
    calc
      f.app Y (Sym.ofFn_surjective ((F ⋙ symFunctor d).map g (Sym.ofFn x))).choose
        = f.app Y (F.map g ∘ x) := by rw [comp_map_ofFn, app_choose hf]
      _ = G.map g (f.app X x) := NatTrans.naturality_apply f g x
      _ = G.map g (f.app X (Sym.ofFn_surjective (Sym.ofFn x)).choose) := by rw [app_choose hf]

/-- The value of the descended map on an unordered tuple is the value of the map on any
ordering. -/
@[simp]
theorem desc_app_ofFn (f : F ⋙ tupleFunctor d ⟶ G)
    (hf : ∀ (X : D) (x : Fin d → F.obj X) (σ : Equiv.Perm (Fin d)),
      f.app X (x ∘ σ) = f.app X x) (X : D) (x : Fin d → F.obj X) :
    dsimp% (desc f hf).app X (Sym.ofFn x) = f.app X x :=
  app_choose hf x

/-- The descended map restricts to the given map on ordered tuples. -/
@[reassoc (attr := simp)]
theorem π_desc (f : F ⋙ tupleFunctor d ⟶ G)
    (hf : ∀ (X : D) (x : Fin d → F.obj X) (σ : Equiv.Perm (Fin d)),
      f.app X (x ∘ σ) = f.app X x) :
    Functor.whiskerLeft F (π d) ≫ desc f hf = f := by
  ext X x
  exact desc_app_ofFn f hf X x

/-- A map out of `X ↦ Sym (F(X)) d` is determined by its restriction to ordered tuples. -/
theorem hom_ext {f g : F ⋙ symFunctor d ⟶ G}
    (h : Functor.whiskerLeft F (π d) ≫ f = Functor.whiskerLeft F (π d) ≫ g) : f = g := by
  ext X s
  obtain ⟨x, rfl⟩ := Sym.ofFn_surjective s
  exact congr($(h).app X x)

variable (F G d) in
/-- **The universal property of unordered tuples.** Maps out of `X ↦ Sym (F(X)) d` are the natural
maps out of `X ↦ F(X)ᵈ` that are invariant under permutations of the entries. -/
noncomputable def homEquiv :
    (F ⋙ symFunctor d ⟶ G) ≃
      {f : F ⋙ tupleFunctor d ⟶ G // ∀ (X : D) (x : Fin d → F.obj X) (σ : Equiv.Perm (Fin d)),
        f.app X (x ∘ σ) = f.app X x} where
  toFun g := ⟨Functor.whiskerLeft F (π d) ≫ g, fun X x σ ↦
    congrArg (g.app X) (Sym.ofFn_comp_perm σ x)⟩
  invFun f := desc f.val f.property
  left_inv _ := hom_ext (π_desc _ _)
  right_inv _ := Subtype.ext (π_desc _ _)

/-- The universal property restricts a map to ordered tuples. -/
@[simp]
theorem homEquiv_apply_coe (g : F ⋙ symFunctor d ⟶ G) :
    (homEquiv F G d g).val = Functor.whiskerLeft F (π d) ≫ g :=
  (rfl)

/-- The inverse of the universal property is the descent of invariant maps. -/
@[simp]
theorem homEquiv_symm_apply
    (f : {f : F ⋙ tupleFunctor d ⟶ G // ∀ (X : D) (x : Fin d → F.obj X)
      (σ : Equiv.Perm (Fin d)), f.app X (x ∘ σ) = f.app X x}) :
    (homEquiv F G d).symm f = desc f.val f.property :=
  (rfl)

variable (F) in
/-- Appending unordered tuples, `Sym (F(X)) d × Sym (F(X)) e → Sym (F(X)) (d + e)`, naturally in
`X`. -/
def append (d e : ℕ) : (F ⋙ symFunctor d) ⊗ (F ⋙ symFunctor e) ⟶ F ⋙ symFunctor (d + e) where
  app X := ↾fun p : Sym (F.obj X) d × Sym (F.obj X) e ↦ p.1.append p.2
  naturality _ _ g := by
    ext ⟨s, t⟩
    exact (Sym.map_append (F.map g) s t).symm

variable (F) in
/-- The value of `symFunctor.append` on a pair of unordered tuples. -/
@[simp]
theorem append_app_apply (d e : ℕ) (X : D) (s : Sym (F.obj X) d) (t : Sym (F.obj X) e) :
    dsimp% (append F d e).app X (s, t) = s.append t :=
  (rfl)

/-- Appending is natural in the functor. -/
@[reassoc]
theorem append_comp_whiskerRight (φ : F ⟶ G) (d e : ℕ) :
    append F d e ≫ Functor.whiskerRight φ (symFunctor (d + e)) =
      (Functor.whiskerRight φ (symFunctor d) ⊗ₘ Functor.whiskerRight φ (symFunctor e)) ≫
        append G d e := by
  ext X ⟨s, t⟩
  -- Both sides are values of `Sym` operations after the functors unfold on the pair `(s, t)`.
  exact Sym.map_append (φ.app X) s t

variable (F) in
/-- Transporting unordered tuples along an equality of lengths is `Sym.cast`. -/
theorem eqToHom_app_apply {m n : ℕ} (h : m = n) (X : D) (s : Sym (F.obj X) m) :
    (eqToHom (congrArg (fun n ↦ F ⋙ symFunctor n) h)).app X s = Sym.cast h s := by
  subst h
  rfl

variable (F) in
/-- Appending is associative. -/
@[reassoc]
theorem append_assoc (d e f : ℕ) :
    (α_ _ _ _).hom ≫ ((F ⋙ symFunctor d) ◁ append F e f) ≫ append F d (e + f) =
      (append F d e ▷ (F ⋙ symFunctor f)) ≫ append F (d + e) f ≫
        eqToHom (congrArg (fun n ↦ F ⋙ symFunctor n) (add_assoc d e f)) := by
  ext X ⟨⟨s, t⟩, u⟩
  -- `refine`: `rw` cannot use `eqToHom_app_apply` here, because the values of the functors are
  -- types of unordered tuples only by unfolding.
  refine Eq.trans ?_ (eqToHom_app_apply F (add_assoc d e f) X ((s.append t).append u)).symm
  exact Sym.coe_injective (add_assoc _ _ _).symm

variable (F) in
/-- Appending is commutative. -/
@[reassoc]
theorem lift_snd_fst_append (d e : ℕ) :
    lift (snd _ _) (fst _ _) ≫ append F e d =
      append F d e ≫ eqToHom (congrArg (fun n ↦ F ⋙ symFunctor n) (add_comm d e)) := by
  ext X ⟨s, t⟩
  -- `refine`: `rw` cannot use `eqToHom_app_apply` here, because the values of the functors are
  -- types of unordered tuples only by unfolding.
  refine Eq.trans ?_ (eqToHom_app_apply F (add_comm d e) X (s.append t)).symm
  exact Sym.coe_injective (add_comm _ _)

variable (F) in
/-- The empty tuple is a right unit of appending. -/
@[simp]
theorem append_zero (d : ℕ) : append F d 0 = fst (F ⋙ symFunctor d) (F ⋙ symFunctor 0) := by
  ext X ⟨s, t⟩
  obtain rfl : t = Sym.nil := Sym.eq_nil_of_card_zero t
  -- Both sides are values of `Sym` operations after the functors unfold on the pair `(s, Sym.nil)`.
  exact Sym.coe_injective (add_zero _)

variable (F) in
/-- The empty tuple is a left unit of appending. -/
@[simp]
theorem zero_append (d : ℕ) :
    append F 0 d = snd (F ⋙ symFunctor 0) (F ⋙ symFunctor d) ≫
      eqToHom (congrArg (fun n ↦ F ⋙ symFunctor n) (zero_add d).symm) := by
  ext X ⟨s, t⟩
  obtain rfl : s = Sym.nil := Sym.eq_nil_of_card_zero s
  -- `refine`: `rw` cannot use `eqToHom_app_apply` here, because the values of the functors are
  -- types of unordered tuples only by unfolding.
  refine Eq.trans ?_ (eqToHom_app_apply F (zero_add d).symm X t).symm
  exact Sym.coe_injective (zero_add _)

variable (F) in
/-- The functor `X ↦ Sym (F(X)) 0` of empty tuples is terminal. -/
def isTerminalZero : IsTerminal (F ⋙ symFunctor 0) :=
  IsTerminal.ofUniqueHom (fun _ ↦ { app X := ↾fun _ ↦ (Sym.nil : Sym (F.obj X) 0) })
    fun _ _ ↦ by
      ext X x
      exact Subsingleton.elim (α := Sym (F.obj X) 0) _ _

end symFunctor

end TauCeti.CategoryTheory
