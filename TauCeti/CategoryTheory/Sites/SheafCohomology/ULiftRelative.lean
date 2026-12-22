/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Relative
public import TauCeti.CategoryTheory.Sites.SheafCohomology.ULiftFreeYoneda
import TauCeti.CategoryTheory.Abelian.DiagramLemmas.CokernelComp
import TauCeti.CategoryTheory.Yoneda

/-!
# Relative sheaf cohomology with coefficients in a larger universe

Let `i : U ⟶ V` be a morphism in a site `(C, J)` whose morphisms live in the universe `v`. The
relative cohomology `CategoryTheory.Sheaf.relativeH'` takes coefficients in abelian sheaves with
values in `AddCommGrpCat.{v}` and assumes that presheaves with these values can be sheafified. This
is not available on a large site such as the big fppf site of a scheme, whose abelian sheaves take
values in a universe `max w v` large enough for sheafification to exist.

This file develops relative cohomology for such coefficients. Write `ℤ_U` for the sheafified free
abelian sheaf on the universe lift of the representable presheaf of `U`
(`TauCeti.CategoryTheory.uliftFreeYonedaSheafFunctor`). The relative free sheaf `ℤ_{V,U}` is the
cokernel of `ℤ_U ⟶ ℤ_V`, and `Hⁿ(V, U; F) = Extⁿ(ℤ_{V,U}, F)`. The absolute cohomology of `V` is
`Hⁿ(V, F) = Extⁿ(ℤ_V, F)`, with restriction along `i` given by precomposition with `ℤ_U ⟶ ℤ_V`.

When `i` is a monomorphism there is a long exact sequence of the pair

`⋯ ⟶ Hⁿ(V, U; F) ⟶ Hⁿ(V, F) ⟶ Hⁿ(U, F) ⟶ Hⁿ⁺¹(V, U; F) ⟶ ⋯`,

and for a triple `i : U ⟶ U'`, `j : U' ⟶ V` with `j` a monomorphism a long exact sequence

`⋯ ⟶ Hⁿ(V, U'; F) ⟶ Hⁿ(V, U; F) ⟶ Hⁿ(U', U; F) ⟶ Hⁿ⁺¹(V, U'; F) ⟶ ⋯`.

All maps commute with composition with `Ext` classes between coefficient sheaves, in particular
with morphisms of coefficient sheaves, and the sequence of the pair is natural in commutative
squares.

When no universe lift is needed, the free sheaves here and those of `relativeH'` are isomorphic,
and the two relative cohomology groups agree
(`CategoryTheory.Sheaf.uliftRelativeH'.addEquivRelativeH'`).

## Main declarations

* `TauCeti.CategoryTheory.uliftFreeYonedaSheafFunctorIso J`: without a universe lift, the free
  sheaves here are those of `TauCeti.CategoryTheory.freeYonedaSheafFunctor`;
* `TauCeti.CategoryTheory.uliftRelativeFreeYonedaSheaf J i`: the relative free sheaf `ℤ_{V,U}`;
* `TauCeti.CategoryTheory.uliftRelativeFreeYonedaSheafHomEquiv`: morphisms `ℤ_{V,U} ⟶ F` are the
  sections of `F` over `V` restricting to zero along `i`;
* `TauCeti.CategoryTheory.isIso_uliftRelativeFreeYonedaSheafMap_iff`: the criterion, in terms of
  sections restricting to zero, for a commutative square to induce an isomorphism of relative free
  sheaves;
* `CategoryTheory.Sheaf.uliftRelativeH' F i n`: the relative cohomology `Hⁿ(V, U; F)`;
* `CategoryTheory.Sheaf.uliftRelativeH'.zeroEquiv`: `H⁰(V, U; F)` is the kernel of the restriction
  `F(V) ⟶ F(U)`;
* `CategoryTheory.Sheaf.uliftRelativeH'.toH'` and `uliftRelativeH'.δ`: the maps of the long exact
  sequence of the pair, whose exactness is `uliftRelativeH'.exact_toH'_restrict`,
  `uliftRelativeH'.exact_restrict_δ` and `uliftRelativeH'.exact_δ_toH'`;
* `CategoryTheory.Sheaf.uliftRelativeH'.map` and `uliftRelativeH'.mapAddEquiv`: the map induced by
  a commutative square, compatible with the sequences of the pairs by `uliftRelativeH'.toH'_map`
  and `uliftRelativeH'.map_δ`;
* `CategoryTheory.Sheaf.uliftRelativeH'.tripleδ`: the connecting map of the long exact sequence of
  a triple, whose exactness is `uliftRelativeH'.exact_map_map`,
  `uliftRelativeH'.exact_map_tripleδ` and `uliftRelativeH'.exact_tripleδ_map`;
* `CategoryTheory.Sheaf.uliftRelativeH'.addEquivRelativeH'`: the comparison with `relativeH'`.

## References

* A. Grothendieck, *Local cohomology*, Lecture Notes in Mathematics 41, §1.
-/

public section

open CategoryTheory Limits Opposite Abelian

universe w' w v u

namespace TauCeti

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)

noncomputable section

section free

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  [HasSheafify J AddCommGrpCat.{v}]

/-- Without a universe lift, the free abelian sheaf on a universe-lifted representable is the free
abelian sheaf of `freeYonedaSheafFunctor`: both corepresent the sections over `U`. -/
private def uliftFreeYonedaSheafIso (U : C) :
    (uliftFreeYonedaSheafFunctor.{v} J).obj U ≅ (freeYonedaSheafFunctor J).obj U where
  hom := (uliftFreeYonedaSheafSectionsEquiv J U _).symm (freeYonedaSheafSectionsEquiv J U _ (𝟙 _))
  inv := (freeYonedaSheafSectionsEquiv J U _).symm (uliftFreeYonedaSheafSectionsEquiv J U _ (𝟙 _))
  hom_inv_id := (uliftFreeYonedaSheafSectionsEquiv J U _).injective <| by
    rw [uliftFreeYonedaSheafSectionsEquiv_naturality_right, AddEquiv.apply_symm_apply,
      ← freeYonedaSheafSectionsEquiv_naturality_right, Category.id_comp, AddEquiv.apply_symm_apply]
  inv_hom_id := (freeYonedaSheafSectionsEquiv J U _).injective <| by
    rw [freeYonedaSheafSectionsEquiv_naturality_right, AddEquiv.apply_symm_apply,
      ← uliftFreeYonedaSheafSectionsEquiv_naturality_right, Category.id_comp,
      AddEquiv.apply_symm_apply]

/-- Without a universe lift, the free abelian sheaves on universe-lifted representables are the
free abelian sheaves of `freeYonedaSheafFunctor`, compatibly with the identification of morphisms
out of them with sections
(`uliftFreeYonedaSheafSectionsEquiv_uliftFreeYonedaSheafFunctorIso_hom_app_comp`). -/
def uliftFreeYonedaSheafFunctorIso : uliftFreeYonedaSheafFunctor.{v} J ≅ freeYonedaSheafFunctor J :=
  NatIso.ofComponents (uliftFreeYonedaSheafIso J) fun {U V} i ↦ by
    apply (uliftFreeYonedaSheafSectionsEquiv J U _).injective
    rw [uliftFreeYonedaSheafSectionsEquiv_naturality_left,
      uliftFreeYonedaSheafSectionsEquiv_naturality_right]
    simp only [uliftFreeYonedaSheafIso, AddEquiv.apply_symm_apply]
    rw [← freeYonedaSheafSectionsEquiv_naturality_left, Category.comp_id,
      ← freeYonedaSheafSectionsEquiv_naturality_right, Category.id_comp]

/-- The isomorphism `uliftFreeYonedaSheafFunctorIso` is compatible with the identifications of
morphisms out of the free sheaves with sections. -/
lemma uliftFreeYonedaSheafSectionsEquiv_uliftFreeYonedaSheafFunctorIso_hom_app_comp {U : C}
    {F : Sheaf J AddCommGrpCat.{v}} (f : (freeYonedaSheafFunctor J).obj U ⟶ F) :
    uliftFreeYonedaSheafSectionsEquiv.{v} J U F
        ((uliftFreeYonedaSheafFunctorIso J).hom.app U ≫ f) =
      freeYonedaSheafSectionsEquiv J U F f := by
  rw [uliftFreeYonedaSheafSectionsEquiv_naturality_right]
  simp only [uliftFreeYonedaSheafFunctorIso, NatIso.ofComponents_hom_app, uliftFreeYonedaSheafIso,
    AddEquiv.apply_symm_apply]
  rw [← freeYonedaSheafSectionsEquiv_naturality_right, Category.id_comp]

end free

variable [HasSheafify J AddCommGrpCat.{max w v}]

/-- The free abelian sheaf on `V` relative to `U`: the cokernel of the map `ℤ_U ⟶ ℤ_V` of free
abelian sheaves induced by `i : U ⟶ V`. -/
abbrev uliftRelativeFreeYonedaSheaf {U V : C} (i : U ⟶ V) : Sheaf J AddCommGrpCat.{max w v} :=
  cokernel ((uliftFreeYonedaSheafFunctor.{w} J).map i)

/-- Morphisms from the relative free sheaf of `i : U ⟶ V` to an abelian sheaf `F` are additively
equivalent to the sections of `F` over `V` whose restriction along `i` vanishes. -/
def uliftRelativeFreeYonedaSheafHomEquiv {U V : C} (i : U ⟶ V)
    (F : Sheaf J AddCommGrpCat.{max w v}) :
    (uliftRelativeFreeYonedaSheaf J i ⟶ F) ≃+ (F.obj.map i.op).hom.ker where
  toFun g := ⟨uliftFreeYonedaSheafSectionsEquiv J V F (cokernel.π _ ≫ g), by
    -- `AddCommGrpCat.Hom.hom` unfolds to the `ConcreteCategory.hom` coercion used by the
    -- naturality lemma
    rw [AddMonoidHom.mem_ker, AddCommGrpCat.Hom.hom,
      ← uliftFreeYonedaSheafSectionsEquiv_naturality_left, cokernel.condition_assoc, zero_comp,
      map_zero]⟩
  invFun s := cokernel.desc _ ((uliftFreeYonedaSheafSectionsEquiv J V F).symm s) <| by
    apply (uliftFreeYonedaSheafSectionsEquiv J U F).injective
    rw [uliftFreeYonedaSheafSectionsEquiv_naturality_left, AddEquiv.apply_symm_apply, map_zero]
    exact s.property
  left_inv g := by
    refine (cancel_epi (cokernel.π _)).1 ?_
    exact (cokernel.π_desc _ _ _).trans (AddEquiv.symm_apply_apply _ _)
  right_inv s := by
    apply Subtype.ext
    simp
  map_add' g h := by
    apply Subtype.ext
    simp

@[simp]
lemma coe_uliftRelativeFreeYonedaSheafHomEquiv_apply {U V : C} (i : U ⟶ V)
    (F : Sheaf J AddCommGrpCat.{max w v}) (g : uliftRelativeFreeYonedaSheaf J i ⟶ F) :
    (uliftRelativeFreeYonedaSheafHomEquiv J i F g : F.obj.obj (op V)) =
      uliftFreeYonedaSheafSectionsEquiv J V F (cokernel.π _ ≫ g) :=
  (rfl)

@[simp]
lemma cokernel_π_comp_uliftRelativeFreeYonedaSheafHomEquiv_symm_apply {U V : C} (i : U ⟶ V)
    (F : Sheaf J AddCommGrpCat.{max w v}) (s : (F.obj.map i.op).hom.ker) :
    cokernel.π _ ≫ (uliftRelativeFreeYonedaSheafHomEquiv J i F).symm s =
      (uliftFreeYonedaSheafSectionsEquiv J V F).symm s :=
  cokernel.π_desc _ _ _

/-- The equivalence `uliftRelativeFreeYonedaSheafHomEquiv` is natural in the coefficient sheaf. -/
lemma uliftRelativeFreeYonedaSheafHomEquiv_naturality_right {U V : C} (i : U ⟶ V)
    {F G : Sheaf J AddCommGrpCat.{max w v}} (g : uliftRelativeFreeYonedaSheaf J i ⟶ F) (f : F ⟶ G) :
    (uliftRelativeFreeYonedaSheafHomEquiv J i G (g ≫ f) : G.obj.obj (op V)) =
      f.hom.app (op V) (uliftRelativeFreeYonedaSheafHomEquiv J i F g) := by
  simp

/-- The sequence `ℤ_U ⟶ ℤ_V ⟶ ℤ_{V,U}` of free abelian sheaves attached to `i : U ⟶ V`. -/
abbrev uliftRelativeFreeYonedaSequence {U V : C} (i : U ⟶ V) :
    ShortComplex (Sheaf J AddCommGrpCat.{max w v}) :=
  ShortComplex.cokernelSequence ((uliftFreeYonedaSheafFunctor.{w} J).map i)

/-- For a monomorphism `i : U ⟶ V`, the sequence `0 ⟶ ℤ_U ⟶ ℤ_V ⟶ ℤ_{V,U} ⟶ 0` is short
exact. -/
lemma uliftRelativeFreeYonedaSequence_shortExact {U V : C} (i : U ⟶ V) [Mono i] :
    (uliftRelativeFreeYonedaSequence J i).ShortExact where
  exact := ShortComplex.cokernelSequence_exact _
  mono_f := inferInstanceAs (Mono ((uliftFreeYonedaSheafFunctor.{w} J).map i))

/-- If `i` is an isomorphism, the relative free sheaf of `i` is zero. -/
lemma isZero_uliftRelativeFreeYonedaSheaf {U V : C} (i : U ⟶ V) [IsIso i] :
    IsZero (uliftRelativeFreeYonedaSheaf J i) :=
  isZero_cokernel_of_epi _

section map

variable {U' V' U V : C} (i' : U' ⟶ V') (i : U ⟶ V) (a : U' ⟶ U) (b : V' ⟶ V)
  (w : i' ≫ b = a ≫ i)

/-- The map of relative free sheaves `ℤ_{V',U'} ⟶ ℤ_{V,U}` induced by a commutative square
`i' ≫ b = a ≫ i` from `i' : U' ⟶ V'` to `i : U ⟶ V`. -/
def uliftRelativeFreeYonedaSheafMap :
    uliftRelativeFreeYonedaSheaf J i' ⟶ uliftRelativeFreeYonedaSheaf J i :=
  cokernel.map _ _ ((uliftFreeYonedaSheafFunctor.{w} J).map a)
    ((uliftFreeYonedaSheafFunctor.{w} J).map b) (by rw [← Functor.map_comp, ← Functor.map_comp, w])

@[reassoc (attr := simp)]
lemma cokernel_π_uliftRelativeFreeYonedaSheafMap :
    cokernel.π _ ≫ uliftRelativeFreeYonedaSheafMap J i' i a b w =
      (uliftFreeYonedaSheafFunctor.{w} J).map b ≫ cokernel.π _ :=
  cokernel.π_desc _ _ _

@[simp]
lemma uliftRelativeFreeYonedaSheafMap_id :
    uliftRelativeFreeYonedaSheafMap J i i (𝟙 U) (𝟙 V) (by simp) = 𝟙 _ :=
  (cancel_epi (cokernel.π _)).1 (by simp)

lemma uliftRelativeFreeYonedaSheafMap_comp {U'' V'' : C} (i'' : U'' ⟶ V'') (a' : U'' ⟶ U')
    (b' : V'' ⟶ V') (w' : i'' ≫ b' = a' ≫ i') :
    uliftRelativeFreeYonedaSheafMap J i'' i' a' b' w' ≫
        uliftRelativeFreeYonedaSheafMap J i' i a b w =
      uliftRelativeFreeYonedaSheafMap J i'' i (a' ≫ a) (b' ≫ b)
        (by rw [reassoc_of% w', w, Category.assoc]) :=
  (cancel_epi (cokernel.π _)).1 (by simp)

/-- Under `uliftRelativeFreeYonedaSheafHomEquiv`, precomposition with
`uliftRelativeFreeYonedaSheafMap` is the restriction of sections along `b`. -/
lemma coe_uliftRelativeFreeYonedaSheafHomEquiv_map_comp (F : Sheaf J AddCommGrpCat.{max w v})
    (g : uliftRelativeFreeYonedaSheaf J i ⟶ F) :
    (uliftRelativeFreeYonedaSheafHomEquiv J i' F
        (uliftRelativeFreeYonedaSheafMap J i' i a b w ≫ g) :
        F.obj.obj (op V')) =
      F.obj.map b.op (uliftRelativeFreeYonedaSheafHomEquiv J i F g) := by
  rw [coe_uliftRelativeFreeYonedaSheafHomEquiv_apply,
    coe_uliftRelativeFreeYonedaSheafHomEquiv_apply,
    cokernel_π_uliftRelativeFreeYonedaSheafMap_assoc,
    uliftFreeYonedaSheafSectionsEquiv_naturality_left]

/-- The map of relative free sheaves induced by a commutative square is an isomorphism if and only
if, for every abelian sheaf `F`, restriction along `b` is a bijection from the sections over `V`
vanishing along `i` to the sections over `V'` vanishing along `i'`. -/
theorem isIso_uliftRelativeFreeYonedaSheafMap_iff :
    IsIso (uliftRelativeFreeYonedaSheafMap J i' i a b w) ↔
      ∀ (F : Sheaf J AddCommGrpCat.{max w v}) (s : F.obj.obj (op V')),
        s ∈ (F.obj.map i'.op).hom.ker →
          ∃! t : F.obj.obj (op V), t ∈ (F.obj.map i.op).hom.ker ∧ F.obj.map b.op t = s :=
  isIso_iff_existsUnique_of_homEquiv _ (fun F ↦ F.obj.map b.op)
    (fun F ↦ (uliftRelativeFreeYonedaSheafHomEquiv J i F).toEquiv)
    (fun F ↦ (uliftRelativeFreeYonedaSheafHomEquiv J i' F).toEquiv)
    (coe_uliftRelativeFreeYonedaSheafHomEquiv_map_comp J i' i a b w)

/-- A commutative square `i' ≫ b = a ≫ i` in which `a` and `b` are isomorphisms induces an
isomorphism of relative free sheaves. -/
instance isIso_uliftRelativeFreeYonedaSheafMap [IsIso a] [IsIso b] :
    IsIso (uliftRelativeFreeYonedaSheafMap J i' i a b w) :=
  -- `uliftRelativeFreeYonedaSheafMap` is a `cokernel.map`, which Mathlib inverts
  inferInstanceAs (IsIso (cokernel.map _ _ ((uliftFreeYonedaSheafFunctor.{w} J).map a) _
    (by rw [← Functor.map_comp, ← Functor.map_comp, w])))

end map

section triple

variable {U U' V : C} (i : U ⟶ U') (j : U' ⟶ V)

/-- The sequence `ℤ_{U',U} ⟶ ℤ_{V,U} ⟶ ℤ_{V,U'}` of relative free sheaves attached to a triple
`U ⟶ U' ⟶ V`, whose maps are induced by the morphisms of pairs `(U', U) ⟶ (V, U)` and
`(V, U) ⟶ (V, U')`. -/
abbrev uliftRelativeFreeYonedaTripleSequence : ShortComplex (Sheaf J AddCommGrpCat.{max w v}) where
  X₁ := uliftRelativeFreeYonedaSheaf J i
  X₂ := uliftRelativeFreeYonedaSheaf J (i ≫ j)
  X₃ := uliftRelativeFreeYonedaSheaf J j
  f := uliftRelativeFreeYonedaSheafMap J i (i ≫ j) (𝟙 U) j (by simp)
  g := uliftRelativeFreeYonedaSheafMap J (i ≫ j) j i (𝟙 V) (by simp)
  zero := (cancel_epi (cokernel.π _)).1 (by simp)

/-- For morphisms `i : U ⟶ U'` and `j : U' ⟶ V` with `j` a monomorphism, the sequence
`0 ⟶ ℤ_{U',U} ⟶ ℤ_{V,U} ⟶ ℤ_{V,U'} ⟶ 0` is short exact. -/
lemma uliftRelativeFreeYonedaTripleSequence_shortExact [Mono j] :
    (uliftRelativeFreeYonedaTripleSequence J i j).ShortExact :=
  TauCeti.shortExact_of_isColimit_cokernelCofork (Functor.map_comp _ _ _).symm inferInstance
    (cokernelIsCokernel _) (cokernelIsCokernel _) (cokernelIsCokernel _)
    (by simp [uliftRelativeFreeYonedaSheafMap]) (by simp [uliftRelativeFreeYonedaSheafMap])

end triple

section comparison

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  [HasSheafify J AddCommGrpCat.{v}]

/-- Without a universe lift, the relative free sheaves on universe-lifted representables are those
of `relativeFreeYonedaSheaf`. -/
def uliftRelativeFreeYonedaSheafIsoRelativeFreeYonedaSheaf {U V : C} (i : U ⟶ V) :
    uliftRelativeFreeYonedaSheaf.{v} J i ≅ relativeFreeYonedaSheaf J i :=
  cokernel.mapIso _ _ ((uliftFreeYonedaSheafFunctorIso J).app U)
    ((uliftFreeYonedaSheafFunctorIso J).app V) ((uliftFreeYonedaSheafFunctorIso J).hom.naturality i)

@[reassoc (attr := simp)]
lemma cokernel_π_uliftRelativeFreeYonedaSheafIsoRelativeFreeYonedaSheaf_hom {U V : C}
    (i : U ⟶ V) :
    cokernel.π _ ≫ (uliftRelativeFreeYonedaSheafIsoRelativeFreeYonedaSheaf J i).hom =
      (uliftFreeYonedaSheafFunctorIso J).hom.app V ≫ cokernel.π _ :=
  cokernel.π_desc _ _ _

end comparison

end

end CategoryTheory

end TauCeti

namespace CategoryTheory

namespace Sheaf

open TauCeti.CategoryTheory

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat.{max w v}] [HasExt.{w'} (Sheaf J AddCommGrpCat.{max w v})]

/-- The relative cohomology `Hⁿ(V, U; F)` of an abelian sheaf `F` for a morphism `i : U ⟶ V` of
the site: the `n`-th `Ext` group from the relative free sheaf `ℤ_{V,U}` to `F`. -/
abbrev uliftRelativeH' (F : Sheaf J AddCommGrpCat.{max w v}) {U V : C} (i : U ⟶ V) (n : ℕ) :
    Type w' :=
  Ext (uliftRelativeFreeYonedaSheaf J i) F n

namespace uliftRelativeH'

variable (F : Sheaf J AddCommGrpCat.{max w v}) {U V : C} (i : U ⟶ V)

/-- The map `Hⁿ(V, U; F) ⟶ Hⁿ(V, F)` of the long exact sequence of the pair: precomposition with
`ℤ_V ⟶ ℤ_{V,U}`. -/
noncomputable def toH' (n : ℕ) :
    F.uliftRelativeH' i n →+ Ext ((uliftFreeYonedaSheafFunctor.{w} J).obj V) F n :=
  (Ext.mk₀ (cokernel.π ((uliftFreeYonedaSheafFunctor.{w} J).map i))).precomp F (zero_add n)

lemma toH'_apply {n : ℕ} (x : F.uliftRelativeH' i n) :
    toH' F i n x =
      (Ext.mk₀ (cokernel.π ((uliftFreeYonedaSheafFunctor.{w} J).map i))).comp x (zero_add n) :=
  (rfl)

/-- The map `Hⁿ(V, U; F) ⟶ Hⁿ(V, F)` commutes with composition with `Ext` classes of coefficient
sheaves. -/
lemma toH'_comp {F G : Sheaf J AddCommGrpCat.{max w v}} {n p m : ℕ} (x : F.uliftRelativeH' i n)
    (β : Ext F G p) (h : n + p = m) :
    toH' G i m (x.comp β h) = (toH' F i n x).comp β h := by
  rw [toH'_apply, toH'_apply, Ext.comp_assoc _ _ _ (zero_add n) h (by lia)]

section exact

variable [Mono i]

/-- The connecting map `Hⁿ(U, F) ⟶ Hⁿ⁺¹(V, U; F)` of the long exact sequence of the pair. -/
noncomputable def δ {n₀ n₁ : ℕ} (h : 1 + n₀ = n₁) :
    Ext ((uliftFreeYonedaSheafFunctor.{w} J).obj U) F n₀ →+ F.uliftRelativeH' i n₁ :=
  (uliftRelativeFreeYonedaSequence_shortExact J i).extClass.precomp F h

lemma δ_apply {n₀ n₁ : ℕ} (h : 1 + n₀ = n₁)
    (x : Ext ((uliftFreeYonedaSheafFunctor.{w} J).obj U) F n₀) :
    δ F i h x = (uliftRelativeFreeYonedaSequence_shortExact J i).extClass.comp x h :=
  (rfl)

/-- The connecting map `Hⁿ(U, F) ⟶ Hⁿ⁺¹(V, U; F)` commutes with composition with `Ext` classes of
coefficient sheaves. -/
lemma δ_comp {F G : Sheaf J AddCommGrpCat.{max w v}} {n₀ n₁ p m₀ m₁ : ℕ} (h : 1 + n₀ = n₁)
    (x : Ext ((uliftFreeYonedaSheafFunctor.{w} J).obj U) F n₀) (β : Ext F G p)
    (h₀ : n₀ + p = m₀) (h₁ : n₁ + p = m₁) :
    δ G i (show 1 + m₀ = m₁ by lia) (x.comp β h₀) = (δ F i h x).comp β h₁ := by
  rw [δ_apply, δ_apply]
  -- `ℤ_U` is the first term of the short exact sequence of `i` only up to unfolding
  exact (Ext.comp_assoc (uliftRelativeFreeYonedaSequence_shortExact J i).extClass x β h h₀
    (by lia)).symm

/-- The long exact sequence of the pair is exact at `Hⁿ(V, F)`: a class on `V` comes from
relative cohomology exactly when its restriction to `U` vanishes. -/
theorem exact_toH'_restrict (n : ℕ) :
    Function.Exact (toH' F i n)
      ((Ext.mk₀ ((uliftFreeYonedaSheafFunctor.{w} J).map i)).precomp F (zero_add n)) :=
  TauCeti.exact_precomp (uliftRelativeFreeYonedaSequence_shortExact J i) F n

/-- The long exact sequence of the pair is exact at `Hⁿ(U, F)`: the kernel of the connecting map
consists of the restrictions of classes on `V`. -/
theorem exact_restrict_δ {n₀ n₁ : ℕ} (h : 1 + n₀ = n₁) :
    Function.Exact
      ((Ext.mk₀ ((uliftFreeYonedaSheafFunctor.{w} J).map i)).precomp F (zero_add n₀)) (δ F i h) :=
  TauCeti.exact_precomp₁ (uliftRelativeFreeYonedaSequence_shortExact J i) F n₀ n₁ h

/-- The long exact sequence of the pair is exact at `Hⁿ⁺¹(V, U; F)`. -/
theorem exact_δ_toH' {n₀ n₁ : ℕ} (h : 1 + n₀ = n₁) :
    Function.Exact (δ F i h) (toH' F i n₁) :=
  TauCeti.exact_precomp₃ (uliftRelativeFreeYonedaSequence_shortExact J i) F n₀ n₁ h

end exact

/-- Degree-zero relative cohomology is the group of sections over `V` whose restriction along `i`
vanishes. -/
noncomputable def zeroEquiv : F.uliftRelativeH' i 0 ≃+ (F.obj.map i.op).hom.ker :=
  Ext.addEquiv₀.trans (uliftRelativeFreeYonedaSheafHomEquiv J i F)

@[simp]
lemma coe_zeroEquiv_apply (x : F.uliftRelativeH' i 0) :
    (zeroEquiv F i x : F.obj.obj (op V)) =
      uliftFreeYonedaSheafSectionsEquiv J V F (cokernel.π _ ≫ Ext.addEquiv₀ x) :=
  (rfl)

/-- The equivalence `zeroEquiv` is natural in the coefficient sheaf. -/
lemma coe_zeroEquiv_naturality_right {F G : Sheaf J AddCommGrpCat.{max w v}} (f : F ⟶ G)
    (x : F.uliftRelativeH' i 0) :
    (zeroEquiv G i (x.comp (Ext.mk₀ f) (add_zero 0)) : G.obj.obj (op V)) =
      f.hom.app (op V) (zeroEquiv F i x) := by
  rw [coe_zeroEquiv_apply, coe_zeroEquiv_apply, TauCeti.ext_addEquiv₀_comp_mk₀, ← Category.assoc,
    uliftFreeYonedaSheafSectionsEquiv_naturality_right]

/-- Under `zeroEquiv` and the identification of degree-zero cohomology with sections, the map
`toH'` is the inclusion of the sections restricting to zero. -/
@[simp]
lemma extZeroUliftFreeYonedaSheafEquiv_toH' (x : F.uliftRelativeH' i 0) :
    extZeroUliftFreeYonedaSheafEquiv F V (toH' F i 0 x) = zeroEquiv F i x := by
  rw [toH'_apply, extZeroUliftFreeYonedaSheafEquiv_apply, TauCeti.ext_addEquiv₀_mk₀_comp,
    coe_zeroEquiv_apply]

/-- Relative cohomology vanishes for an isomorphism. -/
instance subsingleton_of_isIso [IsIso i] (n : ℕ) : Subsingleton (F.uliftRelativeH' i n) :=
  TauCeti.subsingleton_ext_of_isZero_left (isZero_uliftRelativeFreeYonedaSheaf J i) F n

/-- If the free abelian sheaf on `U` is zero, for instance when the empty sieve covers `U`, the
map `Hⁿ(V, U; F) ⟶ Hⁿ(V, F)` is bijective. -/
theorem bijective_toH'_of_isZero (hU : IsZero ((uliftFreeYonedaSheafFunctor.{w} J).obj U))
    (n : ℕ) : Function.Bijective (toH' F i n) := by
  have := cokernel.π_of_zero (hU.eq_of_src ((uliftFreeYonedaSheafFunctor.{w} J).map i) 0)
  convert (TauCeti.extAddEquivOfIso
    (asIso (cokernel.π ((uliftFreeYonedaSheafFunctor.{w} J).map i))).symm
      (Iso.refl F) n).bijective using 1
  ext x
  simp [toH'_apply]

/-- If the free abelian sheaf on `U` is zero, for instance when the empty sieve covers `U`,
relative cohomology `Hⁿ(V, U; F)` is the cohomology `Hⁿ(V, F)`, through `toH'`. -/
noncomputable def toH'AddEquiv (hU : IsZero ((uliftFreeYonedaSheafFunctor.{w} J).obj U)) (n : ℕ) :
    F.uliftRelativeH' i n ≃+ Ext ((uliftFreeYonedaSheafFunctor.{w} J).obj V) F n :=
  AddEquiv.ofBijective (toH' F i n) (bijective_toH'_of_isZero F i hU n)

@[simp]
lemma toH'AddEquiv_apply (hU : IsZero ((uliftFreeYonedaSheafFunctor.{w} J).obj U)) {n : ℕ}
    (x : F.uliftRelativeH' i n) : toH'AddEquiv F i hU n x = toH' F i n x :=
  (rfl)

section map

variable {U' V' : C} (i' : U' ⟶ V') (a : U' ⟶ U) (b : V' ⟶ V) (w : i' ≫ b = a ≫ i)

/-- The map `Hⁿ(V, U; F) ⟶ Hⁿ(V', U'; F)` induced by a commutative square `i' ≫ b = a ≫ i`:
precomposition with the map `ℤ_{V',U'} ⟶ ℤ_{V,U}` of relative free sheaves. -/
noncomputable def map (n : ℕ) : F.uliftRelativeH' i n →+ F.uliftRelativeH' i' n :=
  (Ext.mk₀ (uliftRelativeFreeYonedaSheafMap J i' i a b w)).precomp F (zero_add n)

lemma map_apply {n : ℕ} (x : F.uliftRelativeH' i n) :
    map F i i' a b w n x =
      (Ext.mk₀ (uliftRelativeFreeYonedaSheafMap J i' i a b w)).comp x (zero_add n) :=
  (rfl)

@[simp]
lemma map_id {n : ℕ} (x : F.uliftRelativeH' i n) : map F i i (𝟙 U) (𝟙 V) (by simp) n x = x := by
  simp [map_apply]

lemma map_map {U'' V'' : C} (i'' : U'' ⟶ V'') (a' : U'' ⟶ U') (b' : V'' ⟶ V')
    (w' : i'' ≫ b' = a' ≫ i') {n : ℕ} (x : F.uliftRelativeH' i n) :
    map F i' i'' a' b' w' n (map F i i' a b w n x) =
      map F i i'' (a' ≫ a) (b' ≫ b) (by rw [reassoc_of% w', w, Category.assoc]) n x := by
  simp [map_apply, uliftRelativeFreeYonedaSheafMap_comp]

/-- The map induced by a commutative square commutes with composition with `Ext` classes of
coefficient sheaves. -/
lemma map_comp {F G : Sheaf J AddCommGrpCat.{max w v}} {n p m : ℕ} (x : F.uliftRelativeH' i n)
    (β : Ext F G p) (h : n + p = m) :
    map G i i' a b w m (x.comp β h) = (map F i i' a b w n x).comp β h := by
  rw [map_apply, map_apply, Ext.comp_assoc _ _ _ (zero_add n) h (by lia)]

/-- The maps `Hⁿ(V, U; F) ⟶ Hⁿ(V, F)` commute with the maps induced by a commutative square: on
absolute cohomology this is restriction along `b`. -/
lemma toH'_map {n : ℕ} (x : F.uliftRelativeH' i n) :
    toH' F i' n (map F i i' a b w n x) =
      (Ext.mk₀ ((uliftFreeYonedaSheafFunctor.{w} J).map b)).comp (toH' F i n x) (zero_add n) := by
  rw [toH'_apply, map_apply, toH'_apply, Ext.mk₀_comp_mk₀_assoc, Ext.mk₀_comp_mk₀_assoc,
    cokernel_π_uliftRelativeFreeYonedaSheafMap]

/-- The connecting maps `Hⁿ(U, F) ⟶ Hⁿ⁺¹(V, U; F)` commute with the maps induced by a commutative
square: on absolute cohomology this is restriction along `a`. -/
lemma map_δ [Mono i] [Mono i'] {n₀ n₁ : ℕ} (h : 1 + n₀ = n₁)
    (x : Ext ((uliftFreeYonedaSheafFunctor.{w} J).obj U) F n₀) :
    map F i i' a b w n₁ (δ F i h x) =
      δ F i' h
        ((Ext.mk₀ ((uliftFreeYonedaSheafFunctor.{w} J).map a)).comp x (zero_add n₀)) := by
  have hS := uliftRelativeFreeYonedaSequence_shortExact.{w} J i
  have hS' := uliftRelativeFreeYonedaSequence_shortExact.{w} J i'
  let φ : uliftRelativeFreeYonedaSequence.{w} J i' ⟶ uliftRelativeFreeYonedaSequence.{w} J i :=
    { τ₁ := (uliftFreeYonedaSheafFunctor.{w} J).map a
      τ₂ := (uliftFreeYonedaSheafFunctor.{w} J).map b
      τ₃ := uliftRelativeFreeYonedaSheafMap J i' i a b w
      comm₁₂ := (Functor.map_comp _ a i).symm.trans
        ((congrArg _ w.symm).trans (Functor.map_comp _ i' b))
      comm₂₃ := (cokernel_π_uliftRelativeFreeYonedaSheafMap J i' i a b w).symm }
  rw [map_apply, δ_apply, δ_apply]
  -- `ℤ_U` is the first term of the short exact sequence of `i` only up to unfolding; restate the
  -- goal with the components of `φ` so that the `Ext` lemmas apply
  change Ext (uliftRelativeFreeYonedaSequence.{w} J i).X₁ F n₀ at x
  change (Ext.mk₀ φ.τ₃).comp (hS.extClass.comp x h) (zero_add n₁) =
    hS'.extClass.comp ((Ext.mk₀ φ.τ₁).comp x (zero_add n₀)) h
  rw [← Ext.comp_assoc _ _ _ (zero_add 1) h (by lia), ← hS'.extClass_naturality hS φ,
    Ext.comp_assoc _ _ _ (add_zero 1) (zero_add n₀) (by lia)]

/-- Under `zeroEquiv`, the induced map in degree zero is the restriction of sections along `b`. -/
lemma coe_zeroEquiv_map (x : F.uliftRelativeH' i 0) :
    (zeroEquiv F i' (map F i i' a b w 0 x) : F.obj.obj (op V')) =
      F.obj.map b.op (zeroEquiv F i x) := by
  rw [zeroEquiv, AddEquiv.trans_apply, map_apply, TauCeti.ext_addEquiv₀_mk₀_comp,
    coe_uliftRelativeFreeYonedaSheafHomEquiv_map_comp]
  rfl

/-- When the square induces an isomorphism of relative free sheaves (see
`TauCeti.CategoryTheory.isIso_uliftRelativeFreeYonedaSheafMap_iff`), the induced map on relative
cohomology is an equivalence. -/
noncomputable def mapAddEquiv [IsIso (uliftRelativeFreeYonedaSheafMap J i' i a b w)] (n : ℕ) :
    F.uliftRelativeH' i n ≃+ F.uliftRelativeH' i' n :=
  TauCeti.extAddEquivOfIso (asIso (uliftRelativeFreeYonedaSheafMap J i' i a b w)).symm
    (Iso.refl F) n

@[simp]
lemma mapAddEquiv_apply [IsIso (uliftRelativeFreeYonedaSheafMap J i' i a b w)] {n : ℕ}
    (x : F.uliftRelativeH' i n) : mapAddEquiv F i i' a b w n x = map F i i' a b w n x := by
  simp [mapAddEquiv, map_apply]

end map

section vanishing

variable [Mono i]

/-- If restriction of sections along `i` is surjective and `H¹(V, F)` vanishes, then so does
`H¹(V, U; F)`. -/
theorem subsingleton_one (hF : Function.Surjective (F.obj.map i.op))
    (hV : Subsingleton (Ext ((uliftFreeYonedaSheafFunctor.{w} J).obj V) F 1)) :
    Subsingleton (F.uliftRelativeH' i 1) := by
  refine subsingleton_of_forall_eq 0 fun x ↦ ?_
  obtain ⟨y, rfl⟩ := (exact_δ_toH' F i (add_zero 1) x).1 (Subsingleton.elim _ _)
  obtain ⟨t, ht⟩ := hF (extZeroUliftFreeYonedaSheafEquiv F U y)
  refine (exact_restrict_δ F i (add_zero 1) y).2
    ⟨(extZeroUliftFreeYonedaSheafEquiv F V).symm t, ?_⟩
  apply (extZeroUliftFreeYonedaSheafEquiv F U).injective
  exact (extZeroUliftFreeYonedaSheafEquiv_naturality_left F i _).trans
    (by rw [AddEquiv.apply_symm_apply, ht])

/-- If `Hⁿ⁺¹(U, F)` and `Hⁿ⁺²(V, F)` vanish, then so does `Hⁿ⁺²(V, U; F)`. -/
theorem subsingleton_add_two {n : ℕ}
    (hU : Subsingleton (Ext ((uliftFreeYonedaSheafFunctor.{w} J).obj U) F (n + 1)))
    (hV : Subsingleton (Ext ((uliftFreeYonedaSheafFunctor.{w} J).obj V) F (n + 2))) :
    Subsingleton (F.uliftRelativeH' i (n + 2)) := by
  refine subsingleton_of_forall_eq 0 fun x ↦ ?_
  obtain ⟨y, rfl⟩ :=
    (exact_δ_toH' F i (show 1 + (n + 1) = n + 2 by omega) x).1 (Subsingleton.elim _ _)
  rw [Subsingleton.elim y 0, map_zero]

end vanishing

section triple

variable {U' : C} (i : U ⟶ U') (j : U' ⟶ V) [Mono j]

/-- The connecting map `Hⁿ(U', U; F) ⟶ Hⁿ⁺¹(V, U'; F)` of the long exact sequence of a triple
`U ⟶ U' ⟶ V` whose second morphism is a monomorphism. -/
noncomputable def tripleδ {n₀ n₁ : ℕ} (h : 1 + n₀ = n₁) :
    F.uliftRelativeH' i n₀ →+ F.uliftRelativeH' j n₁ :=
  (uliftRelativeFreeYonedaTripleSequence_shortExact J i j).extClass.precomp F h

lemma tripleδ_apply {n₀ n₁ : ℕ} (h : 1 + n₀ = n₁) (x : F.uliftRelativeH' i n₀) :
    tripleδ F i j h x =
      (uliftRelativeFreeYonedaTripleSequence_shortExact J i j).extClass.comp x h :=
  (rfl)

/-- The connecting map of a triple commutes with composition with `Ext` classes of coefficient
sheaves. -/
lemma tripleδ_comp {F G : Sheaf J AddCommGrpCat.{max w v}} {n₀ n₁ p m₀ m₁ : ℕ} (h : 1 + n₀ = n₁)
    (x : F.uliftRelativeH' i n₀) (β : Ext F G p) (h₀ : n₀ + p = m₀) (h₁ : n₁ + p = m₁) :
    tripleδ G i j (show 1 + m₀ = m₁ by lia) (x.comp β h₀) = (tripleδ F i j h x).comp β h₁ := by
  rw [tripleδ_apply, tripleδ_apply, Ext.comp_assoc _ _ _ h h₀ (by lia)]

/-- The long exact sequence of a triple `U ⟶ U' ⟶ V` is exact at `Hⁿ(V, U; F)`: a class
restricts to zero on the pair `(U', U)` exactly when it comes from `Hⁿ(V, U'; F)`. -/
theorem exact_map_map (n : ℕ) :
    Function.Exact (map F j (i ≫ j) i (𝟙 V) (by simp) n) (map F (i ≫ j) i (𝟙 U) j (by simp) n) :=
  TauCeti.exact_precomp (uliftRelativeFreeYonedaTripleSequence_shortExact J i j) F n

/-- The long exact sequence of a triple `U ⟶ U' ⟶ V` is exact at `Hⁿ(U', U; F)`: the kernel of
the connecting map consists of the restrictions of classes on the pair `(V, U)`. -/
theorem exact_map_tripleδ {n₀ n₁ : ℕ} (h : 1 + n₀ = n₁) :
    Function.Exact (map F (i ≫ j) i (𝟙 U) j (by simp) n₀) (tripleδ F i j h) :=
  TauCeti.exact_precomp₁ (uliftRelativeFreeYonedaTripleSequence_shortExact J i j) F n₀ n₁ h

/-- The long exact sequence of a triple `U ⟶ U' ⟶ V` is exact at `Hⁿ⁺¹(V, U'; F)`. -/
theorem exact_tripleδ_map {n₀ n₁ : ℕ} (h : 1 + n₀ = n₁) :
    Function.Exact (tripleδ F i j h) (map F j (i ≫ j) i (𝟙 V) (by simp) n₁) :=
  TauCeti.exact_precomp₃ (uliftRelativeFreeYonedaTripleSequence_shortExact J i j) F n₀ n₁ h

end triple

end uliftRelativeH'

section comparison

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat.{v}] [HasExt.{w'} (Sheaf J AddCommGrpCat.{v})]

/-- Without a universe lift, relative cohomology computed from free sheaves on universe-lifted
representables is the relative cohomology `CategoryTheory.Sheaf.relativeH'`. -/
noncomputable def uliftRelativeH'.addEquivRelativeH' (F : Sheaf J AddCommGrpCat.{v}) {U V : C}
    (i : U ⟶ V) (n : ℕ) : uliftRelativeH'.{w', v} F i n ≃+ F.relativeH' i n :=
  TauCeti.extAddEquivOfIso (uliftRelativeFreeYonedaSheafIsoRelativeFreeYonedaSheaf J i)
    (Iso.refl F) n

/-- The comparison `addEquivRelativeH'` is precomposition with the isomorphism of relative free
sheaves. -/
lemma uliftRelativeH'.addEquivRelativeH'_apply (F : Sheaf J AddCommGrpCat.{v}) {U V : C}
    (i : U ⟶ V) {n : ℕ} (x : uliftRelativeH'.{w', v} F i n) :
    addEquivRelativeH' F i n x =
      (Ext.mk₀ (uliftRelativeFreeYonedaSheafIsoRelativeFreeYonedaSheaf J i).inv).comp x
        (zero_add n) := by
  simp [addEquivRelativeH']

/-- In degree zero, the comparison `addEquivRelativeH'` is the identity on sections over `V`
restricting to zero along `i`. -/
@[simp]
lemma uliftRelativeH'.zeroEquiv_addEquivRelativeH' (F : Sheaf J AddCommGrpCat.{v}) {U V : C}
    (i : U ⟶ V) (x : uliftRelativeH'.{w', v} F i 0) :
    relativeH'.zeroEquiv F i (addEquivRelativeH' F i 0 x) = zeroEquiv F i x := by
  apply Subtype.ext
  obtain ⟨y, rfl⟩ := (addEquivRelativeH' F i 0).symm.surjective x
  rw [AddEquiv.apply_symm_apply, relativeH'.coe_zeroEquiv_apply, coe_zeroEquiv_apply,
    ← uliftFreeYonedaSheafSectionsEquiv_uliftFreeYonedaSheafFunctorIso_hom_app_comp]
  congr 1
  have h : (addEquivRelativeH' F i 0).symm y =
      (Ext.mk₀ (uliftRelativeFreeYonedaSheafIsoRelativeFreeYonedaSheaf J i).hom).comp y
        (zero_add 0) := by
    rw [AddEquiv.symm_apply_eq, addEquivRelativeH'_apply]
    simp
  rw [h, TauCeti.ext_addEquiv₀_mk₀_comp,
    cokernel_π_uliftRelativeFreeYonedaSheafIsoRelativeFreeYonedaSheaf_hom_assoc]

end comparison

end Sheaf

end CategoryTheory
