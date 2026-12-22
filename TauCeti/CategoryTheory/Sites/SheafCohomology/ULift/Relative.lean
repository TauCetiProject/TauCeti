/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.SheafCohomology.Relative
public import TauCeti.CategoryTheory.Sites.SheafCohomology.ULift.FreeYoneda

/-!
# Relative sheaf cohomology with coefficients in a larger universe

Let `i : U ⟶ V` be a morphism in a site `(C, J)` whose morphisms live in the universe `v`. The
relative cohomology `CategoryTheory.Sheaf.relativeH'` takes coefficients in abelian sheaves with
values in `AddCommGrpCat.{v}` and assumes that presheaves with these values can be sheafified. This
is not available on a large site such as the big fppf site of a scheme, whose abelian sheaves take
values in a universe `max w v` large enough for sheafification to exist.

This file defines relative cohomology for such coefficients. Write `ℤ_U` for the sheafified free
abelian sheaf on the universe lift of the representable presheaf of `U`
(`TauCeti.CategoryTheory.uliftFreeYonedaSheafFunctor`). The relative free sheaf `ℤ_{V,U}` is the
cokernel of `ℤ_U ⟶ ℤ_V`, and `Hⁿ(V, U; F) = Extⁿ(ℤ_{V,U}, F)`. The absolute cohomology of `V` is
`Hⁿ(V, F) = Extⁿ(ℤ_V, F)`, with restriction along `i` given by precomposition with `ℤ_U ⟶ ℤ_V`.

The theory is the one of `TauCeti.RelativeExt` for the functor `uliftFreeYonedaSheafFunctor J`:

* `TauCeti.RelativeExt.toExt`, `TauCeti.RelativeExt.δ` and their exactness give, for a monomorphism
  `i`, the long exact sequence of the pair
  `⋯ ⟶ Hⁿ(V, U; F) ⟶ Hⁿ(V, F) ⟶ Hⁿ(U, F) ⟶ Hⁿ⁺¹(V, U; F) ⟶ ⋯`;
* `TauCeti.RelativeExt.map` and `TauCeti.RelativeExt.mapAddEquiv` are the maps induced by
  commutative squares, and `TauCeti.RelativeExt.tripleδ` is the connecting map of the long exact
  sequence of a triple.

The identification `TauCeti.CategoryTheory.uliftFreeYonedaSheafSections` of the morphisms `ℤ_U ⟶ F`
with sections makes the results of `TauCeti.CategoryTheory.FreeSheafSections` available:
`H⁰(V, U; F)` is the kernel of `F(V) ⟶ F(U)` (`FreeSheafSections.relativeExtZeroEquiv`), and a
commutative square induces an isomorphism of relative free sheaves when it induces bijections on the
sections vanishing along `i` (`FreeSheafSections.isIso_relativeCokernelMap_iff`).

When no universe lift is needed, the free sheaves here and those of `relativeH'` are isomorphic,
and the two relative cohomology groups agree
(`CategoryTheory.Sheaf.uliftRelativeH'.addEquivRelativeH'`).

## Main declarations

* `TauCeti.CategoryTheory.uliftFreeYonedaSheafSections J`: the natural identification of morphisms
  out of the free sheaves on universe-lifted representables with sections;
* `CategoryTheory.Sheaf.uliftRelativeH' F i n`: the relative cohomology `Hⁿ(V, U; F)`;
* `CategoryTheory.Sheaf.uliftRelativeH'.addEquivRelativeH'`: the comparison with `relativeH'`, which
  is the identity on sections in degree zero
  (`CategoryTheory.Sheaf.uliftRelativeH'.relativeExtZeroEquiv_addEquivRelativeH'`).

## References

* A. Grothendieck, *Local cohomology*, Lecture Notes in Mathematics 41, §1.
-/

public section

open CategoryTheory Limits Opposite Abelian

universe w' w v u

namespace TauCeti

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)

/-- Morphisms out of the free abelian sheaves on universe-lifted representable presheaves are
sections, naturally: the equivalences `uliftFreeYonedaSheafSectionsEquiv`. -/
noncomputable def uliftFreeYonedaSheafSections [HasSheafify J AddCommGrpCat.{max w v}] :
    FreeSheafSections (uliftFreeYonedaSheafFunctor.{w} J) where
  equiv := uliftFreeYonedaSheafSectionsEquiv J
  equiv_map_comp i _ f := uliftFreeYonedaSheafSectionsEquiv_naturality_left J i _ f
  equiv_comp f g := uliftFreeYonedaSheafSectionsEquiv_naturality_right J f g

@[simp]
lemma uliftFreeYonedaSheafSections_equiv [HasSheafify J AddCommGrpCat.{max w v}] (U : C)
    (F : Sheaf J AddCommGrpCat.{max w v}) :
    (uliftFreeYonedaSheafSections.{w} J).equiv U F = uliftFreeYonedaSheafSectionsEquiv J U F :=
  (rfl)

end CategoryTheory

end TauCeti

namespace CategoryTheory

namespace Sheaf

open TauCeti TauCeti.CategoryTheory

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

/-- The relative cohomology `Hⁿ(V, U; F)` of an abelian sheaf `F` for a morphism `i : U ⟶ V` of
the site: the `n`-th `Ext` group from the relative free sheaf `ℤ_{V,U}` to `F`. -/
abbrev uliftRelativeH' [HasSheafify J AddCommGrpCat.{max w v}]
    [HasExt.{w'} (Sheaf J AddCommGrpCat.{max w v})] (F : Sheaf J AddCommGrpCat.{max w v}) {U V : C}
    (i : U ⟶ V) (n : ℕ) : Type w' :=
  RelativeExt (uliftFreeYonedaSheafFunctor.{w} J) i F n

namespace uliftRelativeH'

variable [HasSheafify J AddCommGrpCat.{v}] [HasExt.{w'} (Sheaf J AddCommGrpCat.{v})]
  (F : Sheaf J AddCommGrpCat.{v}) {U V : C} (i : U ⟶ V)

/-- Without a universe lift, relative cohomology computed from free sheaves on universe-lifted
representables is the relative cohomology `CategoryTheory.Sheaf.relativeH'`: the isomorphism of
functors `uliftFreeYonedaSheafFunctorIsoFreeYonedaSheafFunctor` induces an isomorphism of relative
`Ext` groups. -/
noncomputable def addEquivRelativeH' (n : ℕ) : uliftRelativeH'.{w', v} F i n ≃+ F.relativeH' i n :=
  RelativeExt.congr F i (uliftFreeYonedaSheafFunctorIsoFreeYonedaSheafFunctor J) n

/-- The comparison `addEquivRelativeH'` is the equivalence `TauCeti.RelativeExt.congr` for the
isomorphism of free sheaves. Hence it commutes with the maps of the long exact sequences and with
the maps induced by commutative squares, by `TauCeti.RelativeExt.toExt_congr`,
`TauCeti.RelativeExt.congr_δ`, `TauCeti.RelativeExt.map_congr` and
`TauCeti.RelativeExt.congr_tripleδ`. -/
lemma addEquivRelativeH'_def (n : ℕ) :
    addEquivRelativeH'.{w', v} F i n =
      RelativeExt.congr F i (uliftFreeYonedaSheafFunctorIsoFreeYonedaSheafFunctor J) n :=
  (rfl)

/-- The comparison `addEquivRelativeH'` is precomposition with the isomorphism of relative free
sheaves. -/
lemma addEquivRelativeH'_apply {n : ℕ} (x : uliftRelativeH'.{w', v} F i n) :
    addEquivRelativeH' F i n x =
      (Ext.mk₀ (relativeCokernelIso
        (uliftFreeYonedaSheafFunctorIsoFreeYonedaSheafFunctor J) i).inv).comp x (zero_add n) := by
  rw [addEquivRelativeH'_def, RelativeExt.congr_apply]

/-- The inverse of the comparison `addEquivRelativeH'` is precomposition with the isomorphism of
relative free sheaves. -/
lemma addEquivRelativeH'_symm_apply {n : ℕ} (x : F.relativeH' i n) :
    (addEquivRelativeH'.{w', v} F i n).symm x =
      (Ext.mk₀ (relativeCokernelIso
        (uliftFreeYonedaSheafFunctorIsoFreeYonedaSheafFunctor J) i).hom).comp x (zero_add n) := by
  rw [addEquivRelativeH'_def, RelativeExt.congr_symm_apply]

/-- In degree zero, the comparison `addEquivRelativeH'` is the identity on sections over `V`
restricting to zero along `i`. -/
@[simp]
lemma relativeExtZeroEquiv_addEquivRelativeH' (x : uliftRelativeH'.{w', v} F i 0) :
    (freeYonedaSheafSections J).relativeExtZeroEquiv F i (addEquivRelativeH' F i 0 x) =
      (uliftFreeYonedaSheafSections.{v} J).relativeExtZeroEquiv F i x := by
  apply Subtype.ext
  obtain ⟨y, rfl⟩ := (addEquivRelativeH' F i 0).symm.surjective x
  rw [AddEquiv.apply_symm_apply, FreeSheafSections.coe_relativeExtZeroEquiv_apply,
    FreeSheafSections.coe_relativeExtZeroEquiv_apply, freeYonedaSheafSections_equiv,
    uliftFreeYonedaSheafSections_equiv, addEquivRelativeH'_symm_apply,
    TauCeti.ext_addEquiv₀_mk₀_comp, cokernel_π_relativeCokernelIso_hom_assoc,
    uliftFreeYonedaSheafSectionsEquiv_isoFreeYonedaSheafFunctor_hom_app_comp]

end uliftRelativeH'

end Sheaf

end CategoryTheory
