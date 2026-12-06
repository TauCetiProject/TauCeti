/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.FlatPresentation
public import TauCeti.CategoryTheory.ObjectProperty.Extensions
public import TauCeti.Logic.Function.BijectiveUpTo

import Mathlib.CategoryTheory.Adjunction.Whiskering
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

/-!
# Dévissage from corepresentable functors

Let `f : (N : 𝒜) → (n : ℕ) → A N n → B N n` be a graded family of maps indexed by objects of an
abelian category `𝒜` (for instance, a morphism of contravariant cohomological δ-functors).
Using `TauCeti.BijectiveUpTo (f N) r` for the first `r` alternating injectivity/surjectivity
conditions on `f N`, we prove:

* `CategoryTheory.Abelian.bijective_of_exists_shortExact`: in any abelian category `𝒜`, if `f`
  satisfies the four-lemma step on short exact sequences and every object is a quotient of an
  object where `f` is bijective in all degrees, then `f` is bijective in all degrees everywhere.
* `CategoryTheory.Abelian.exists_coproduct_free_uliftCoyoneda_shortExact`: every functor
  `M : C ⥤ AddCommGrpCat.{max u v w}` is a quotient of `ℤ[∐_i h_{c_i}]`, the free abelian functor
  on a coproduct of corepresentable functors `uliftCoyoneda`.
* `CategoryTheory.Abelian.IsDevissageFamily.bijective_of_coproduct_free_uliftCoyoneda` and
  `CategoryTheory.Abelian.IsDevissageFamily.bijective_of_coproduct_free_corepresentable`:
  dévissage on `C ⥤ AddCommGrpCat` from disjoint unions (coproducts) of corepresentable functors.

## Provenance

Adapted from `New.Variety.Devissage.allBijective_of_allBijective_sigma_reprBy`
(`src/Lib/Cohomology/LerayHirsch.lean`) and `New.Variety.exists_acyclic_cover`
(`src/Lib/General/Algebra/LongExactSequences.lean`) in `grh-lean`
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC), generalized to
an arbitrary abelian category `𝒜` and to Mathlib's `uliftCoyoneda` and `AddCommGrpCat.free`.
-/

public section

open CategoryTheory Limits TauCeti

universe w v u u₁ u₂

namespace CategoryTheory.Abelian

/-- **Abstract dévissage in an abelian category.** If `f` satisfies the four-lemma step on short
exact sequences and every object `N` is a quotient of an object `P` where `f P n` is bijective for
all `n`, then `f N n` is bijective for all `N` and `n`. -/
theorem bijective_of_exists_shortExact {𝒜 : Type u} [Category.{v} 𝒜] [Abelian 𝒜]
    {A : 𝒜 → ℕ → Type u₁} {B : 𝒜 → ℕ → Type u₂} {f : ∀ N n, A N n → B N n}
    (hstep : ∀ {S : ShortComplex 𝒜}, S.ShortExact → ∀ {r : ℕ},
      BijectiveUpTo (f S.X₂) (r + 1) → BijectiveUpTo (f S.X₁) r → BijectiveUpTo (f S.X₃) (r + 1))
    (hcov : ∀ N : 𝒜, ∃ (S : ShortComplex 𝒜), S.ShortExact ∧ S.X₃ = N ∧
      ∀ n, Function.Bijective (f S.X₂ n))
    (N : 𝒜) (n : ℕ) : Function.Bijective (f N n) := by
  refine (forall_bijective_iff_forall_bijectiveUpTo.mpr fun r ↦ ?_) n
  induction r generalizing N with
  | zero => exact bijectiveUpTo_zero (f N)
  | succ r ih =>
    obtain ⟨S, hS, rfl, hP⟩ := hcov N
    exact hstep hS (forall_bijective_iff_forall_bijectiveUpTo.mp hP (r + 1)) (ih S.X₁)

/-- The two dévissage properties for a graded family of maps `f N n : A N n → B N n` on an abelian
category `𝒜`: the four-lemma step on short exact sequences and closure of the all-degree
bijectivity locus as a closed class. -/
structure IsDevissageFamily {𝒜 : Type u} [Category.{v} 𝒜] [Abelian 𝒜]
    {A : 𝒜 → ℕ → Type u₁} {B : 𝒜 → ℕ → Type u₂} (f : ∀ N n, A N n → B N n) : Prop where
  bijectiveUpTo_X₃ {S : ShortComplex 𝒜} (hS : S.ShortExact) {r : ℕ} :
    BijectiveUpTo (f S.X₂) (r + 1) → BijectiveUpTo (f S.X₁) r → BijectiveUpTo (f S.X₃) (r + 1)
  isClosedClass : ObjectProperty.IsClosedClass (fun N : 𝒜 ↦ ∀ n, Function.Bijective (f N n))

/-- Every functor `M : C ⥤ AddCommGrpCat.{max u v w}` fits into a short exact sequence
`0 ⟶ K ⟶ ℤ[∐_i h_{c_i}] ⟶ M ⟶ 0` from the free abelian functor on a coproduct of corepresentable
functors `uliftCoyoneda`. -/
theorem exists_coproduct_free_uliftCoyoneda_shortExact {C : Type u} [Category.{v} C]
    (M : C ⥤ AddCommGrpCat.{max u v w}) :
    ∃ (ι : Type (max u v w)) (c : ι → C) (S : ShortComplex (C ⥤ AddCommGrpCat.{max u v w})),
      S.ShortExact ∧ S.X₃ = M ∧
        S.X₂ = (∐ fun i : ι ↦ uliftCoyoneda.{max u w}.obj (Opposite.op (c i))) ⋙
          AddCommGrpCat.free := by
  obtain ⟨ι, c, pCoprod, hpCoprod⟩ := exists_epi_coproduct_free_uliftCoyoneda M
  let R (i : ι) : C ⥤ Type (max u v w) := uliftCoyoneda.{max u w}.obj (Opposite.op (c i))
  let F := (Functor.whiskeringRight C (Type (max u v w)) AddCommGrpCat.{max u v w}).obj
    AddCommGrpCat.free
  have := (Adjunction.whiskerRight C AddCommGrpCat.adj).leftAdjoint_preservesColimits
  let p : (∐ R) ⋙ AddCommGrpCat.free ⟶ M := (asIso (sigmaComparison F R)).inv ≫ pCoprod
  have : Epi p := epi_comp _ _
  exact ⟨ι, c, ShortComplex.mk (kernel.ι p) p (kernel.condition p),
    ShortComplex.ShortExact.mk' (ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel p))
      inferInstance inferInstance, rfl, rfl⟩

/-- **Dévissage from disjoint unions of corepresentable functors.** If a dévissage family `f` on
`C ⥤ AddCommGrpCat` is bijective in all degrees at `ℤ[∐_i h_{c_i}]` for every family `(c_i)` of
objects of `C`, then it is bijective in all degrees at every functor `M`. -/
theorem IsDevissageFamily.bijective_of_coproduct_free_uliftCoyoneda {C : Type u} [Category.{v} C]
    {A : (C ⥤ AddCommGrpCat.{max u v w}) → ℕ → Type u₁}
    {B : (C ⥤ AddCommGrpCat.{max u v w}) → ℕ → Type u₂}
    {f : ∀ N n, A N n → B N n} (hf : IsDevissageFamily f)
    (hsum : ∀ (ι : Type (max u v w)) (c : ι → C) (n : ℕ),
      Function.Bijective (f ((∐ fun i : ι ↦ uliftCoyoneda.{max u w}.obj (Opposite.op (c i))) ⋙
        AddCommGrpCat.free) n))
    (M : C ⥤ AddCommGrpCat.{max u v w}) (n : ℕ) : Function.Bijective (f M n) :=
  bijective_of_exists_shortExact hf.bijectiveUpTo_X₃ (fun N ↦ by
    obtain ⟨ι, c, S, hS, hX₃, hX₂⟩ := exists_coproduct_free_uliftCoyoneda_shortExact N
    exact ⟨S, hS, hX₃, hX₂ ▸ hsum ι c⟩) M n

/-- **Dévissage from coproducts of free corepresentable functors.** Using the closed-class property
to transport across `∐_i ℤ[h_{c_i}] ≅ ℤ[∐_i h_{c_i}]`, bijectivity on every coproduct
`∐_i ℤ[h_{c_i}]` implies bijectivity on every functor `M : C ⥤ AddCommGrpCat`. -/
theorem IsDevissageFamily.bijective_of_coproduct_free_corepresentable {C : Type u} [Category.{v} C]
    {A : (C ⥤ AddCommGrpCat.{max u v w}) → ℕ → Type u₁}
    {B : (C ⥤ AddCommGrpCat.{max u v w}) → ℕ → Type u₂}
    {f : ∀ N n, A N n → B N n} (hf : IsDevissageFamily f)
    (hsum : ∀ (ι : Type (max u v w)) (c : ι → C) (n : ℕ),
      Function.Bijective (f (∐ fun i : ι ↦
        uliftCoyoneda.{max u w}.obj (Opposite.op (c i)) ⋙ AddCommGrpCat.free) n))
    (M : C ⥤ AddCommGrpCat.{max u v w}) (n : ℕ) : Function.Bijective (f M n) := by
  let P : ObjectProperty (C ⥤ AddCommGrpCat.{max u v w}) :=
    fun N ↦ ∀ m, Function.Bijective (f N m)
  have : P.IsClosedClass := hf.isClosedClass
  have : P.ContainsZero := open ZeroObject in
    ⟨0, isZero_zero _, ObjectProperty.IsClosedClass.prop_of_isZero (isZero_zero _)⟩
  have : P.IsClosedUnderIsomorphisms := P.isClosedUnderIsomorphisms_of_isClosedUnderExtensions
  refine hf.bijective_of_coproduct_free_uliftCoyoneda (fun ι c ↦ ?_) M n
  let F := (Functor.whiskeringRight C (Type (max u v w)) AddCommGrpCat.{max u v w}).obj
    AddCommGrpCat.free
  have := (Adjunction.whiskerRight C AddCommGrpCat.adj).leftAdjoint_preservesColimits
  let R (i : ι) : C ⥤ Type (max u v w) := uliftCoyoneda.{max u w}.obj (Opposite.op (c i))
  exact P.prop_of_iso (asIso (sigmaComparison F R)) (hsum ι c)

end CategoryTheory.Abelian
