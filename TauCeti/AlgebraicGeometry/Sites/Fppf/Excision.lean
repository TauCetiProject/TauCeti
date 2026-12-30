/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Ext.Relative
public import TauCeti.AlgebraicGeometry.Sites.Fppf.Cohomology
import TauCeti.AlgebraicGeometry.Sites.Fpqc
import TauCeti.AlgebraicGeometry.Sites.Zariski.Pair
import TauCeti.CategoryTheory.Sites.SheafCohomology.Relative.Sections

/-!
# Excision for relative free abelian fppf sheaves

For a scheme `S` and an object `T` of `Over S`, write `ℤ_T` for the free abelian sheaf on `T` on the
big fppf site of `S`. Let `T` be covered by two open immersions `T₁ ⟶ T` and `T₂ ⟶ T` with
intersection `T₁₂`. This file proves that the map `ℤ_{T₁} / ℤ_{T₁₂} ⟶ ℤ_T / ℤ_{T₂}` is an
isomorphism, so that the pairs `(T₁, T₁₂)` and `(T, T₂)` have the same relative cohomology.

## Main declarations

* `AlgebraicGeometry.Scheme.isIso_relativeCokernelMap_of_opensRange_sup_eq_top`: excision for a
  commutative square with a weak factorization property;
* `AlgebraicGeometry.Scheme.isIso_relativeCokernelMap_of_isPullback`: excision for a pullback
  square.
-/

public section

universe u

open CategoryTheory Limits Opposite Abelian TauCeti TauCeti.CategoryTheory

namespace AlgebraicGeometry.Scheme

variable {S : Scheme.{u}}

/-- **Excision for a cover by two open immersions.** Consider a commutative square of `S`-schemes

```text
U' --i'--> V'
|a         |b
U  --i-->  V
```

in which `i` and `b` are open immersions covering `V`, and every pair of morphisms to `U` and `V'`
that agree in `V` factors through `U'`. Then the map `ℤ_{V'} / ℤ_{U'} ⟶ ℤ_V / ℤ_U` of quotients of
free abelian fppf sheaves is an isomorphism. -/
theorem isIso_relativeCokernelMap_of_opensRange_sup_eq_top {U' V' U V : Over S} {i' : U' ⟶ V'}
    {i : U ⟶ V} {a : U' ⟶ U} {b : V' ⟶ V} (w : i' ≫ b = a ≫ i) [IsOpenImmersion i.left]
    [IsOpenImmersion b.left] (hV : i.left.opensRange ⊔ b.left.opensRange = ⊤)
    (h : ∀ ⦃Y : Over S⦄ (k₁ : Y ⟶ U) (k₂ : Y ⟶ V'), k₁ ≫ i = k₂ ≫ b → ∃ c : Y ⟶ U', c ≫ i' = k₂) :
    IsIso (relativeCokernelMap (uliftFreeYonedaSheafFunctor.{u + 1} (fppfTopology.over S))
      i' i a b w) := by
  refine ((uliftFreeYonedaSheafSections.{u + 1}
    (fppfTopology.over S)).isIso_relativeCokernelMap_iff _ _ _ _ _).2 fun G s hs ↦ ?_
  have hG : Presieve.IsSheaf (fppfTopology.over S) (G.obj ⋙ CategoryTheory.forget _) :=
    (isSheaf_iff_isSheaf_of_type _ _).1
      ((Presheaf.isSheaf_iff_isSheaf_forget _ G.obj _).1 G.property)
  obtain ⟨t, ht, huniq⟩ := existsUnique_map_eq_of_opensRange_sup_eq_top
    zariskiTopology_le_fppfTopology hG i b hV (0 : G.obj.obj _) s fun Y k₁ k₂ hk ↦ by
      obtain ⟨c, rfl⟩ := h k₁ k₂ hk
      simp only [Functor.comp_map, TypeCat.hom_ofHom, TypeCat.Fun.coe_mk, map_zero, op_comp,
        Functor.map_comp, AddCommGrpCat.hom_comp, AddMonoidHom.coe_comp, Function.comp_apply,
        (AddMonoidHom.mem_ker).1 hs]
  simp only [Functor.comp_map, TypeCat.hom_ofHom, TypeCat.Fun.coe_mk] at ht huniq
  exact ⟨t, ⟨(AddMonoidHom.mem_ker).2 ht.1, ht.2⟩,
    fun t' ht' ↦ huniq t' ⟨(AddMonoidHom.mem_ker).1 ht'.1, ht'.2⟩⟩

/-- **Excision for a pullback square of open immersions.** If open immersions `g₁ : T₁ ⟶ T` and
`g₂ : T₂ ⟶ T` cover `T` and have intersection `T₁₂`, then the map
`ℤ_{T₁} / ℤ_{T₁₂} ⟶ ℤ_T / ℤ_{T₂}` of quotients of free abelian fppf sheaves is an isomorphism. -/
theorem isIso_relativeCokernelMap_of_isPullback {T₁₂ T₁ T₂ T : Over S} {p₁ : T₁₂ ⟶ T₁}
    {p₂ : T₁₂ ⟶ T₂} {g₁ : T₁ ⟶ T} {g₂ : T₂ ⟶ T} (sq : IsPullback p₁ p₂ g₁ g₂)
    [IsOpenImmersion g₁.left] [IsOpenImmersion g₂.left]
    (hT : g₁.left.opensRange ⊔ g₂.left.opensRange = ⊤) :
    IsIso (relativeCokernelMap (uliftFreeYonedaSheafFunctor.{u + 1} (fppfTopology.over S))
      p₁ g₂ p₂ g₁ sq.w) :=
  isIso_relativeCokernelMap_of_opensRange_sup_eq_top sq.w (sup_comm _ _ |>.trans hT)
    fun _ k₁ k₂ hk ↦ ⟨sq.lift k₂ k₁ hk.symm, sq.lift_fst _ _ _⟩

end AlgebraicGeometry.Scheme
