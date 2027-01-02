/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Preadditive
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Cartier modules

Let `p` be a natural number, in the applications a prime. A (`p`-typical) *Cartier module* is an
abelian group `M` with two additive endomorphisms, the Frobenius `F` and the Verschiebung `V`, such
that `F (V x) = p • x`. The relation `V (F x) = p • x` is not required, and it fails in general.
For example, for a commutative ring `R` the Witt vectors `W(R)` are a Cartier module, and there
`V (F x) = V 1 * x`, which is `p * x` for all `x` only if `p = 0` in `R`.

Cartier modules are the algebraic form of the operators `F` and `V` on the homotopy groups of `TR`:
by a theorem of Antieau and Nikolaus, the Cartier modules which are derived `V`-complete form the
heart of a t-structure on `p`-typical cyclotomic spectra.

A Cartier module differs from a Dieudonné module (`TauCeti.DieudonneModule`) over a perfect ring `k`
in two ways: it has no action of the Witt vectors of `k`, and `V F = p` is not required.

This file defines the category of Cartier modules and its preadditive structure. That it is abelian
is shown in `TauCeti.Algebra.Category.CartierModule.Abelian`.

## Main definitions

* `TauCeti.CartierModule p`: the category of Cartier modules; morphisms
  (`TauCeti.CartierModule.Hom`) are additive maps commuting with `F` and `V`.
* `TauCeti.CartierModule.isoMk`: an isomorphism of Cartier modules from an additive equivalence
  commuting with `F` and `V`.
* `TauCeti.CartierModule.forget p`: the underlying abelian group, as a faithful additive functor.

## Implementation notes

The structure, its morphisms and `TauCeti.CartierModule.isoMk` are set up as for
`TauCeti.DieudonneModule` in `TauCeti.RingTheory.WittVector.Dieudonne.Module`.

## References

* B. Antieau and T. Nikolaus, *Cartier modules and cyclotomic spectra*, J. Amer. Math. Soc. 34
  (2021), §3.1.
-/

public section

universe v

open CategoryTheory

namespace TauCeti

/-- A **Cartier module**, for a natural number `p`: an abelian group with additive endomorphisms `F`
(the Frobenius) and `V` (the Verschiebung) such that `F (V x) = p • x`. It is not required that
`V (F x) = p • x`. -/
structure CartierModule (p : ℕ) where
  /-- The underlying type of a Cartier module. -/
  carrier : Type v
  [isAddCommGroup : AddCommGroup carrier]
  /-- The Frobenius of a Cartier module. -/
  F : carrier →+ carrier
  /-- The Verschiebung of a Cartier module. -/
  V : carrier →+ carrier
  /-- `F V = p`. -/
  F_V (x : carrier) : F (V x) = p • x

namespace CartierModule

attribute [instance] isAddCommGroup

attribute [simp] F_V

variable {p : ℕ}

instance : CoeSort (CartierModule.{v} p) (Type v) :=
  ⟨carrier⟩

/-! ### The category of Cartier modules -/

/-- A morphism of Cartier modules: an additive map commuting with `F` and `V`. -/
@[ext]
structure Hom (M N : CartierModule.{v} p) where
  /-- The underlying additive map of a morphism of Cartier modules. -/
  hom : M →+ N
  map_F' (x : M) : hom (M.F x) = N.F (hom x)
  map_V' (x : M) : hom (M.V x) = N.V (hom x)

instance : Category (CartierModule.{v} p) where
  Hom := Hom
  id M := ⟨AddMonoidHom.id M, fun _ ↦ rfl, fun _ ↦ rfl⟩
  comp f g := ⟨g.hom.comp f.hom, fun x ↦ by simp [f.map_F', g.map_F'],
    fun x ↦ by simp [f.map_V', g.map_V']⟩

variable {M N P : CartierModule.{v} p}

@[ext]
theorem hom_ext {f g : M ⟶ N} (h : f.hom = g.hom) : f = g :=
  Hom.ext h

@[simp]
theorem id_hom (M : CartierModule.{v} p) : (𝟙 M : M ⟶ M).hom = AddMonoidHom.id M :=
  rfl

@[simp]
theorem comp_hom (f : M ⟶ N) (g : N ⟶ P) : (f ≫ g).hom = g.hom.comp f.hom :=
  rfl

/-- A morphism of Cartier modules commutes with the Frobenius. -/
@[simp]
theorem Hom.map_F (f : M ⟶ N) (x : M) : f.hom (M.F x) = N.F (f.hom x) :=
  f.map_F' x

/-- A morphism of Cartier modules commutes with the Verschiebung. -/
@[simp]
theorem Hom.map_V (f : M ⟶ N) (x : M) : f.hom (M.V x) = N.V (f.hom x) :=
  f.map_V' x

/-- An isomorphism of Cartier modules from an additive equivalence commuting with `F` and `V`. -/
def isoMk (e : M ≃+ N) (hF : ∀ x, e (M.F x) = N.F (e x)) (hV : ∀ x, e (M.V x) = N.V (e x)) :
    M ≅ N where
  hom := ⟨e.toAddMonoidHom, hF, hV⟩
  inv := ⟨e.symm.toAddMonoidHom,
    fun y ↦ e.injective (by simp [hF]), fun y ↦ e.injective (by simp [hV])⟩
  hom_inv_id := by ext; simp
  inv_hom_id := by ext; simp

@[simp]
theorem isoMk_hom_hom (e : M ≃+ N) (hF : ∀ x, e (M.F x) = N.F (e x))
    (hV : ∀ x, e (M.V x) = N.V (e x)) : (isoMk e hF hV).hom.hom = e.toAddMonoidHom :=
  (rfl)

@[simp]
theorem isoMk_inv_hom (e : M ≃+ N) (hF : ∀ x, e (M.F x) = N.F (e x))
    (hV : ∀ x, e (M.V x) = N.V (e x)) : (isoMk e hF hV).inv.hom = e.symm.toAddMonoidHom :=
  (rfl)

/-! ### The preadditive structure -/

section Hom

instance : Zero (M ⟶ N) := ⟨⟨0, fun _ ↦ by simp, fun _ ↦ by simp⟩⟩

instance : Add (M ⟶ N) := ⟨fun f g ↦ ⟨f.hom + g.hom, fun _ ↦ by simp, fun _ ↦ by simp⟩⟩

instance : Neg (M ⟶ N) := ⟨fun f ↦ ⟨-f.hom, fun _ ↦ by simp, fun _ ↦ by simp⟩⟩

instance : Sub (M ⟶ N) := ⟨fun f g ↦ ⟨f.hom - g.hom, fun _ ↦ by simp, fun _ ↦ by simp⟩⟩

instance : SMul ℕ (M ⟶ N) := ⟨fun n f ↦ ⟨n • f.hom, fun _ ↦ by simp, fun _ ↦ by simp⟩⟩

instance : SMul ℤ (M ⟶ N) := ⟨fun n f ↦ ⟨n • f.hom, fun _ ↦ by simp, fun _ ↦ by simp⟩⟩

@[simp]
theorem zero_hom : (0 : M ⟶ N).hom = 0 := (rfl)

@[simp]
theorem add_hom (f g : M ⟶ N) : (f + g).hom = f.hom + g.hom := (rfl)

@[simp]
theorem neg_hom (f : M ⟶ N) : (-f).hom = -f.hom := (rfl)

@[simp]
theorem sub_hom (f g : M ⟶ N) : (f - g).hom = f.hom - g.hom := (rfl)

@[simp]
theorem nsmul_hom (n : ℕ) (f : M ⟶ N) : (n • f).hom = n • f.hom := (rfl)

@[simp]
theorem zsmul_hom (n : ℤ) (f : M ⟶ N) : (n • f).hom = n • f.hom := (rfl)

instance : AddCommGroup (M ⟶ N) :=
  Function.Injective.addCommGroup Hom.hom (fun _ _ ↦ hom_ext) zero_hom add_hom neg_hom sub_hom
    (fun f n ↦ nsmul_hom n f) (fun f n ↦ zsmul_hom n f)

end Hom

instance : Preadditive (CartierModule.{v} p) where
  add_comp _ _ _ _ _ _ := hom_ext <| AddMonoidHom.ext fun x ↦ by simp
  comp_add _ _ _ _ _ _ := hom_ext <| AddMonoidHom.ext fun x ↦ by simp

/-! ### The underlying abelian group -/

variable (p) in
/-- The forgetful functor from Cartier modules to abelian groups. -/
@[expose, simps obj]
def forget : CartierModule.{v} p ⥤ AddCommGrpCat.{v} where
  obj M := .of M
  map f := AddCommGrpCat.ofHom f.hom

@[simp]
theorem forget_map_hom (f : M ⟶ N) : ((forget p).map f).hom = f.hom :=
  rfl

instance : (forget.{v} p).Faithful where
  map_injective h := hom_ext (congrArg AddCommGrpCat.Hom.hom h)

instance : (forget.{v} p).Additive where

end CartierModule

end TauCeti
