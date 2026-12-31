/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import TauCeti.Algebra.Homology.Ext.Relative
public import TauCeti.AlgebraicGeometry.Sites.Fppf.Cohomology
import TauCeti.AlgebraicGeometry.Sites.Etale.DistinguishedSquare
import TauCeti.AlgebraicGeometry.Sites.Fpqc
import TauCeti.AlgebraicGeometry.Sites.MorphismProperty
import TauCeti.CategoryTheory.Sites.Over.Basic
import TauCeti.CategoryTheory.Sites.SheafCohomology.Relative.Excision

/-!
# Excision for relative free abelian fppf sheaves

For a scheme `S` and an object `T` of `Over S`, write `ℤ_T` for the free abelian sheaf on `T` on the
big fppf site of `S`. Let `T` be covered by two open immersions `T₁ ⟶ T` and `T₂ ⟶ T` with
intersection `T₁₂`. This file proves that the map `ℤ_{T₁} / ℤ_{T₁₂} ⟶ ℤ_T / ℤ_{T₂}` is an
isomorphism, so that the pairs `(T₁, T₁₂)` and `(T, T₂)` have the same relative cohomology. More
generally, `T₁ ⟶ T` may be an étale morphism that is an isomorphism over the complement of `T₂`.

## Main declarations

* `AlgebraicGeometry.Scheme.isIso_relativeCokernelMap_of_etale`: excision for an étale morphism that
  is an isomorphism over the complement of an open;
* `AlgebraicGeometry.Scheme.isIso_relativeCokernelMap_of_opensRange_sup_eq_top`: excision for a
  commutative square with a weak factorization property;
* `AlgebraicGeometry.Scheme.isIso_relativeCokernelMap_of_isPullback`: excision for a pullback
  square.
-/

public section

universe u

open CategoryTheory Limits TopologicalSpace TauCeti TauCeti.CategoryTheory

namespace AlgebraicGeometry.Scheme

variable {S : Scheme.{u}}

/-- **Étale excision.** Consider a commutative square of `S`-schemes

```text
U' --i'--> V'
|a         |b
U  --i-->  V
```

in which `i` is an open immersion, `b` is étale, and every pair of morphisms to `U` and `V'` that
agree in `V` factors through `U'`. Suppose that `b` is an isomorphism over the complement of `U`, in
the sense that its base change along some `z : Z ⟶ V` whose image contains this complement is an
isomorphism. Then the map `ℤ_{V'} / ℤ_{U'} ⟶ ℤ_V / ℤ_U` of quotients of free abelian fppf sheaves is
an isomorphism. -/
theorem isIso_relativeCokernelMap_of_etale {U' V' U V : Over S} {i' : U' ⟶ V'} {i : U ⟶ V}
    {a : U' ⟶ U} {b : V' ⟶ V} (w : i' ≫ b = a ≫ i) [IsOpenImmersion i.left] [Etale b.left]
    {Z : Scheme.{u}} (z : Z ⟶ V.left) (hz : (Set.range i.left)ᶜ ⊆ Set.range z)
    [IsIso (pullback.snd b.left z)]
    (h : ∀ ⦃Y : Over S⦄ (k₁ : Y ⟶ U) (k₂ : Y ⟶ V'), k₁ ≫ i = k₂ ≫ b → ∃ c : Y ⟶ U', c ≫ i' = k₂) :
    IsIso (relativeCokernelMap (uliftFreeYonedaSheafFunctor.{u + 1} (fppfTopology.over S))
      i' i a b w) := by
  have : Mono i := Over.mono_of_mono_left i
  refine (uliftFreeYonedaSheafSections.{u + 1}
    (fppfTopology.over S)).isIso_relativeCokernelMap_of_ofTwoArrows_mem w
      ((GrothendieckTopology.ofTwoArrows_mem_over_iff _ i b).2
        (etaleTopology_le_fppfTopology _ (ofTwoArrows_mem_grothendieckTopology i.left b.left
          (inferInstanceAs (Etale i.left)) (inferInstanceAs (Etale b.left)) ?_)))
      (fun _ k₁ k₂ hk ↦ equalizer_sup_pullback_mem_over zariskiTopology_le_fppfTopology i b z hz
        k₁ k₂ hk) h
  refine Set.eq_univ_of_forall fun x ↦ or_iff_not_imp_left.2 fun hx ↦ ?_
  obtain ⟨y, rfl⟩ := hz hx
  obtain ⟨y, rfl⟩ := (pullback.snd b.left z).surjective y
  exact ⟨pullback.fst b.left z y, by
    rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply]⟩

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
  -- the base change of the monomorphism `b` along itself is an isomorphism
  refine isIso_relativeCokernelMap_of_etale w b.left (fun x hx ↦ ?_) h
  have hx' : x ∈ i.left.opensRange ⊔ b.left.opensRange := hV ▸ Opens.mem_top x
  exact (Opens.mem_sup.1 hx').resolve_left hx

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
