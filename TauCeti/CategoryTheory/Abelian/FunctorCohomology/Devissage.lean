/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Basic
public import TauCeti.CategoryTheory.ObjectProperty.Extensions

import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

/-!
# Dévissage from corepresentable functors

Let `f : (N : 𝒜) → (n : ℕ) → A N n → B N n` be a graded family of maps indexed by objects of an
abelian category `𝒜` (for instance, a morphism of contravariant cohomological δ-functors).
`CategoryTheory.Abelian.BijectiveUpTo (f N) r` expresses the first `r` alternating
injectivity/surjectivity conditions on `f N`.

We prove:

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

open CategoryTheory Limits

universe w v u u₁ u₂

namespace CategoryTheory.Abelian

/-- The first `r` alternating injectivity/surjectivity conditions on a graded family of maps
`f : ∀ n : ℕ, A n → B n`: injective for `2 * n < r`, surjective for `2 * n + 1 < r`. -/
def BijectiveUpTo {A : ℕ → Type u₁} {B : ℕ → Type u₂} (f : ∀ n, A n → B n) (r : ℕ) : Prop :=
  (∀ n, 2 * n < r → Function.Injective (f n)) ∧ (∀ n, 2 * n + 1 < r → Function.Surjective (f n))

/-- `BijectiveUpTo f 0` holds vacuously. -/
@[simp]
theorem bijectiveUpTo_zero {A : ℕ → Type u₁} {B : ℕ → Type u₂} (f : ∀ n, A n → B n) :
    BijectiveUpTo f 0 :=
  ⟨fun _ h ↦ absurd h (Nat.not_lt_zero _), fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩

/-- `BijectiveUpTo f` is antitone in `r`. -/
theorem BijectiveUpTo.of_le {A : ℕ → Type u₁} {B : ℕ → Type u₂} {f : ∀ n, A n → B n} {r₁ r₂ : ℕ}
    (hle : r₁ ≤ r₂) (h : BijectiveUpTo f r₂) : BijectiveUpTo f r₁ :=
  ⟨fun n hn ↦ h.left n (lt_of_lt_of_le hn hle), fun n hn ↦ h.right n (lt_of_lt_of_le hn hle)⟩

/-- A graded family `f` is bijective in every degree iff `BijectiveUpTo f r` holds for every `r`. -/
theorem forall_bijectiveUpTo_iff {A : ℕ → Type u₁} {B : ℕ → Type u₂} (f : ∀ n, A n → B n) :
    (∀ r, BijectiveUpTo f r) ↔ ∀ n, Function.Bijective (f n) :=
  ⟨fun h n ↦ ⟨(h (2 * n + 1)).left n (Nat.lt_succ_self _),
      (h (2 * n + 2)).right n (Nat.lt_succ_self _)⟩,
    fun h _ ↦ ⟨fun n _ ↦ (h n).injective, fun n _ ↦ (h n).surjective⟩⟩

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
  refine ((forall_bijectiveUpTo_iff (f N)).mp fun r ↦ ?_) n
  induction r generalizing N with
  | zero => exact bijectiveUpTo_zero (f N)
  | succ r ih =>
    obtain ⟨S, hS, rfl, hP⟩ := hcov N
    exact hstep hS ((forall_bijectiveUpTo_iff (f S.X₂)).mpr hP (r + 1)) (ih S.X₁)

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
  let ι : Type (max u v w) := Σ A : C, M.obj A
  let R (i : ι) : C ⥤ Type (max u v w) := uliftCoyoneda.{max u w}.obj (Opposite.op i.fst)
  let e (i : ι) : (R i).CorepresentableBy i.fst :=
    Functor.corepresentableByUliftFunctorEquiv.symm
      (Functor.CorepresentableBy.coyoneda (Opposite.op i.fst))
  let F := (Functor.whiskeringRight C (Type (max u v w)) AddCommGrpCat.{max u v w}).obj
    AddCommGrpCat.free
  have := (Adjunction.whiskerRight C AddCommGrpCat.adj).leftAdjoint_preservesColimits
  let pCoprod : (∐ fun i : ι ↦ R i ⋙ AddCommGrpCat.free) ⟶ M :=
    Sigma.desc fun i ↦ ((e i).freeHomAddEquiv M).symm i.snd
  let p : (∐ R) ⋙ AddCommGrpCat.free ⟶ M := (asIso (sigmaComparison F R)).inv ≫ pCoprod
  have hpCoprod_epi (A : C) : Epi (pCoprod.app A) :=
    (AddCommGrpCat.epi_iff_surjective _).mpr fun x ↦ by
    let i : ι := ⟨A, x⟩
    refine ⟨(Sigma.ι (fun j ↦ R j ⋙ AddCommGrpCat.free) i).app A
      (FreeAddCommGroup.of ((e i).homEquiv (𝟙 A))), ?_⟩
    have happ := congrArg ((e i).freeHomAddEquiv M) (Sigma.ι_comp_desc
      (fun j ↦ ((e j).freeHomAddEquiv M).symm j.snd) i)
    rw [(e i).freeHomAddEquiv_comp, AddEquiv.apply_symm_apply, (e i).freeHomAddEquiv_apply] at happ
    exact happ
  have : Epi pCoprod := NatTrans.epi_of_epi_app pCoprod
  have : Epi p := epi_comp _ _
  exact ⟨ι, Sigma.fst, ShortComplex.mk (kernel.ι p) p (kernel.condition p),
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
