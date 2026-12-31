/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.AbelianImages
public import TauCeti.CategoryTheory.Monoidal.Action.EquivariantObject.Limits
public import TauCeti.CategoryTheory.Monoidal.Action.EquivariantObject.Maschke
public import TauCeti.CategoryTheory.Monoidal.Action.EquivariantObject.Preadditive
public import TauCeti.CategoryTheory.Semisimple.Split

/-!
# The abelian structure and semisimplicity of equivariant objects

Let a monoid `H` act on an abelian category `C` by exact functors `T_h = h ⊙ₗ -`. Then the category
`TauCeti.EquivariantObject H C` of equivariant objects is abelian. Its additive structure is the
one computed on underlying morphisms (`TauCeti.EquivariantObject.instPreadditive`), which applies
because exact functors between abelian categories are additive, and its kernels and cokernels are
computed in `C`, because the forgetful functor creates finite limits and colimits. As the forgetful
functor preserves kernels and cokernels and reflects isomorphisms, the coimage-image comparison of
an equivariant morphism is an isomorphism because it is one in `C`. The forgetful functor is exact
(`TauCeti.EquivariantObject.preservesFiniteLimits_forget` and
`TauCeti.EquivariantObject.preservesFiniteColimits_forget`).

For the action of a group every action functor is an equivalence, so it is exact, and the
equivariant objects of any action of a group on an abelian category form an abelian category.

Now let a group `G` act on a `k`-linear category, for a semiring `k` in which the order
`Nat.card G` is invertible. Unless `k` is the zero ring, this forces `G` to be finite. By Maschke's
theorem (`TauCeti.EquivariantObject.isSplitMono_iff`), an equivariant morphism splits exactly when
its underlying morphism does. So if every monomorphism (or epimorphism) of `C` splits, then so does
every monomorphism (or epimorphism) of equivariant objects, as soon as the forgetful functor
preserves them. If `C` is abelian and finite semisimple, then so is the category of equivariant
objects. The invertibility of the order of `G` cannot be dropped: for the trivial action of the
cyclic group of order `p` on vector spaces over a field of characteristic `p`, the equivariant
objects are the representations of the group, which do not form a semisimple category.

## Main declarations

* `TauCeti.EquivariantObject.instAbelian`: equivariant objects for an action by exact functors on
  an abelian category form an abelian category.
* `TauCeti.EquivariantObject.splitMonoCategory` and
  `TauCeti.EquivariantObject.splitEpiCategory`: splitting of monomorphisms and epimorphisms passes
  to equivariant objects when the order of the group is invertible.
* `TauCeti.EquivariantObject.isFiniteSemisimpleCategory`: the equivariant objects for an action of
  a group of invertible order on a finite semisimple category form a finite semisimple category.

## References

* P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor Categories*, Mathematical Surveys and
  Monographs 205 (2015), §2.7 and §4.15.
* The abelian structure follows the Drinfeld centre in
  `TauCeti.CategoryTheory.Monoidal.Center.Abelian`, itself following Sophie Morel's abelian
  instance on `FGModuleCat` in Mathlib (`Mathlib/Algebra/Category/FGModuleCat/Abelian.lean`).
-/

public section

namespace TauCeti.EquivariantObject

open CategoryTheory Limits MonoidalCategory MonoidalLeftAction

section Abelian

variable {H C : Type*} [Monoid H] [Category* C] [MonoidalLeftAction (Discrete H) C] [Abelian C]
  [∀ c : Discrete H, PreservesFiniteLimits (actionLeft C c)]
  [∀ c : Discrete H, PreservesFiniteColimits (actionLeft C c)]

/-- If a monoid acts on an abelian category by exact functors, its equivariant objects form an
abelian category. The additive structure is computed on underlying morphisms, and kernels and
cokernels are computed in `C`. -/
noncomputable instance instAbelian : Abelian (EquivariantObject H C) :=
  -- Exact functors between abelian categories are additive.
  have (c : Discrete H) : (actionLeft C c).Additive :=
    Functor.additive_of_preserves_binary_products _
  -- The forgetful functor preserves kernels and cokernels, so it carries the coimage-image
  -- comparison of `f` to that of `f.hom`, which is an isomorphism; and it reflects isomorphisms.
  have (X Y : EquivariantObject H C) (f : X ⟶ Y) : IsIso (Abelian.coimageImageComparison f) :=
    have := IsIso.of_isIso_fac_right
      (Abelian.PreservesCoimage.hom_coimageImageComparison (forget H C) f).symm
    isIso_of_reflects_iso _ (forget H C)
  Abelian.ofCoimageImageComparisonIsIso

end Abelian

section Semisimple

variable {G C : Type*} [Group G] [Category* C] [MonoidalLeftAction (Discrete G) C]
  {k : Type*} [Semiring k]

section Preadditive

variable [Preadditive C] [∀ c : Discrete G, (actionLeft C c).Additive] [Linear k C]
  (hG : IsUnit (Nat.card G : k))

include hG

omit [∀ c : Discrete G, (actionLeft C c).Additive] in
/-- For infinite `G` the order `Nat.card G` is `0`, which is a unit only in the zero ring. Over the
zero ring every morphism space of `C`, hence of equivariant objects, is trivial. -/
private lemma subsingleton_hom_of_infinite [Infinite G] (X Y : EquivariantObject G C) :
    Subsingleton (X ⟶ Y) := by
  rw [Nat.card_eq_zero_of_infinite, Nat.cast_zero, isUnit_zero_iff] at hG
  have : Subsingleton k := subsingleton_of_zero_eq_one hG
  have := Module.subsingleton k (X.obj ⟶ Y.obj)
  exact ⟨fun f g ↦ hom_ext (Subsingleton.elim _ _)⟩

/-- If every monomorphism of `C` splits, and the order of `G` is invertible, then every
monomorphism of equivariant objects splits, as soon as the forgetful functor preserves
monomorphisms. -/
theorem splitMonoCategory [SplitMonoCategory C] [(forget G C).PreservesMonomorphisms] :
    SplitMonoCategory (EquivariantObject G C) := by
  rcases finite_or_infinite G with _ | _
  · exact ⟨fun f _ ↦ (isSplitMono_iff hG f).2 (isSplitMono_of_mono ((forget G C).map f))⟩
  · have := subsingleton_hom_of_infinite (C := C) hG
    exact ⟨fun _ _ ↦ IsSplitMono.mk' ⟨0, Subsingleton.elim _ _⟩⟩

/-- If every epimorphism of `C` splits, and the order of `G` is invertible, then every
epimorphism of equivariant objects splits, as soon as the forgetful functor preserves
epimorphisms. -/
theorem splitEpiCategory [SplitEpiCategory C] [(forget G C).PreservesEpimorphisms] :
    SplitEpiCategory (EquivariantObject G C) := by
  rcases finite_or_infinite G with _ | _
  · exact ⟨fun f _ ↦ (isSplitEpi_iff hG f).2 (isSplitEpi_of_epi ((forget G C).map f))⟩
  · have := subsingleton_hom_of_infinite (C := C) hG
    exact ⟨fun _ _ ↦ IsSplitEpi.mk' ⟨0, Subsingleton.elim _ _⟩⟩

end Preadditive

/-- **Semisimplicity of equivariant objects.** If a group `G` whose order is invertible in `k`
acts on a `k`-linear finite semisimple category `C`, then the equivariant objects form a finite
semisimple category. Only finite groups matter: the order `Nat.card G` of an infinite group is `0`,
which is invertible only when `k` is the zero ring. -/
theorem isFiniteSemisimpleCategory [Abelian C] [Linear k C] [IsFiniteSemisimpleCategory C]
    (hG : IsUnit (Nat.card G : k)) : IsFiniteSemisimpleCategory (EquivariantObject G C) :=
  -- The action functors are equivalences, hence exact, hence additive.
  have (c : Discrete G) : (actionLeft C c).Additive :=
    Functor.additive_of_preserves_binary_products _
  have := splitMonoCategory (C := C) hG
  IsFiniteSemisimpleCategory.of_faithful (forget G C)

end Semisimple

end TauCeti.EquivariantObject
