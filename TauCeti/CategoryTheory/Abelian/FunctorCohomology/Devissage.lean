/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.Devissage
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.FlatPresentation
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.WitnessCocycle

import TauCeti.Algebra.Homology.ShortComplex.ShortExact

/-!
# Dévissage from corepresentable functors on `C ⥤ AddCommGrpCat`

We specialize `CategoryTheory.Abelian.bijective_of_exists_shortExact` to functor categories
`C ⥤ AddCommGrpCat`:

* `CategoryTheory.Abelian.bijective_of_free_coproduct_uliftCoyoneda`: if a graded family of maps
  satisfies the four-lemma step on short exact sequences and is bijective in all degrees at
  `ℤ[∐_i h_{c_i}]` for every family `(c_i)` of objects of `C`, then it is bijective in all degrees
  at every functor `M`.
* `CategoryTheory.Abelian.bijective_of_coproduct_free_uliftCoyoneda`: the equivalent form with
  bijectivity assumed on coproducts `∐_i ℤ[h_{c_i}]` of free corepresentable functors.
* `CategoryTheory.Abelian.bijective_free_of_witnessed`: *Čech descent*. For a relation
  `R ⊆ V × L` of functors `C ⥤ Type w` in which every point of `V` has a witness, a graded family
  of maps with the same four-lemma step that is bijective in all degrees at the free abelian
  functors on the points of `V` with `m + 1` witnesses, for every `m`, is bijective in all
  degrees at `ℤ[V]`. For `p : E ⟶ Y`, `V` the image of `p` and `R` the graph of `E ⟶ V`, the
  points with `m + 1` witnesses are the fibre powers `E ×_Y ⋯ ×_Y E` with `m + 1` factors.

## Provenance

Adapted from `New.Variety.Devissage.allBijective_of_allBijective_sigma_reprBy`
(`src/Lib/Cohomology/LerayHirsch.lean`) and `New.Variety.exists_acyclic_cover`
(`src/Lib/General/Algebra/LongExactSequences.lean`) in `grh-lean`
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC), generalized to
Mathlib's `uliftCoyoneda` and `AddCommGrpCat.free`. `bijective_free_of_witnessed` is adapted from
`New.Variety.cech_descent_step` and `New.Variety.Devissage.allBijective_freeAb_range_of_cech`
(`src/Lib/Cohomology/Etale/BijectiveComparisons.lean`, commit
`72fead102f663d5c7a407964a13dc0cf9d977207`), stated for the witnessed chains
`CategoryTheory.Witnessed` and for any graded family with the four-lemma step.
-/

public section

open CategoryTheory Limits TauCeti

universe w v u u₁ u₂

namespace CategoryTheory.Abelian

/-- **Dévissage from free functors on disjoint unions of corepresentables.** If a graded family of
maps `f` on `C ⥤ AddCommGrpCat` satisfies the four-lemma step on short exact sequences and is
bijective in all degrees at `ℤ[∐_i h_{c_i}]` for every family `(c_i)` of objects of `C`, then it
is bijective in all degrees at every functor `M`. -/
theorem bijective_of_free_coproduct_uliftCoyoneda {C : Type u} [Category.{v} C]
    {A : (C ⥤ AddCommGrpCat.{max u v w}) → ℕ → Type u₁}
    {B : (C ⥤ AddCommGrpCat.{max u v w}) → ℕ → Type u₂}
    {f : ∀ N n, A N n → B N n}
    (hstep : ∀ {S : ShortComplex (C ⥤ AddCommGrpCat.{max u v w})}, S.ShortExact → ∀ {r : ℕ},
      BijectiveUpTo (f S.X₂) (r + 1) → BijectiveUpTo (f S.X₁) r → BijectiveUpTo (f S.X₃) (r + 1))
    (hsum : ∀ (ι : Type (max u v w)) (c : ι → C) (n : ℕ),
      Function.Bijective (f ((∐ fun i : ι ↦ uliftCoyoneda.{max u w}.obj (Opposite.op (c i))) ⋙
        AddCommGrpCat.free) n))
    (M : C ⥤ AddCommGrpCat.{max u v w}) (n : ℕ) : Function.Bijective (f M n) :=
  bijective_of_exists_shortExact hstep (fun N ↦ by
    obtain ⟨ι, c, S, hS, hX₃, hX₂⟩ := exists_free_coproduct_uliftCoyoneda_shortExact N
    exact ⟨S, hS, hX₃, hX₂ ▸ hsum ι c⟩) M n

/-- **Dévissage from coproducts of free corepresentable functors.** If a graded family of maps `f`
on `C ⥤ AddCommGrpCat` satisfies the four-lemma step on short exact sequences and is bijective in
all degrees at every coproduct `∐_i ℤ[h_{c_i}]` of free corepresentable functors, then it is
bijective in all degrees at every functor `M`. -/
theorem bijective_of_coproduct_free_uliftCoyoneda {C : Type u} [Category.{v} C]
    {A : (C ⥤ AddCommGrpCat.{max u v w}) → ℕ → Type u₁}
    {B : (C ⥤ AddCommGrpCat.{max u v w}) → ℕ → Type u₂}
    {f : ∀ N n, A N n → B N n}
    (hstep : ∀ {S : ShortComplex (C ⥤ AddCommGrpCat.{max u v w})}, S.ShortExact → ∀ {r : ℕ},
      BijectiveUpTo (f S.X₂) (r + 1) → BijectiveUpTo (f S.X₁) r → BijectiveUpTo (f S.X₃) (r + 1))
    (hsum : ∀ (ι : Type (max u v w)) (c : ι → C) (n : ℕ),
      Function.Bijective (f (∐ fun i : ι ↦
        uliftCoyoneda.{max u w}.obj (Opposite.op (c i)) ⋙ AddCommGrpCat.free) n))
    (M : C ⥤ AddCommGrpCat.{max u v w}) (n : ℕ) : Function.Bijective (f M n) :=
  bijective_of_exists_shortExact hstep (fun N ↦ by
    obtain ⟨ι, c, p, hp⟩ := exists_epi_coproduct_free_uliftCoyoneda N
    exact ⟨ShortComplex.kernelSequence p, TauCeti.kernelSequence_shortExact p, rfl, hsum ι c⟩) M n

open MonoidalCategory in
/-- **Čech descent.** Let `R ⊆ V × L` be a relation of functors `C ⥤ Type w` in which every point
of `V` has a witness. If a graded family of maps `f` on `C ⥤ AddCommGrpCat` satisfies the
four-lemma step on short exact sequences and is bijective in all degrees at the free abelian
functor on the points of `V` with `m + 1` witnesses (`CategoryTheory.Witnessed.functor R (m + 1)`)
for every `m`, then it is bijective in all degrees at `ℤ[V]`. The witnessed chains resolve `ℤ[V]`
(`CategoryTheory.Witnessed.shortExact_boundaryFromCoker`), and the four-lemma step climbs their
cokernels one degree at a time. -/
theorem bijective_free_of_witnessed {C : Type u} [Category.{v} C] {V L : C ⥤ Type w}
    (R : Subfunctor (V ⊗ L)) (hR : ∀ (A : C) (x : V.obj A), ∃ l : L.obj A, (x, l) ∈ R.obj A)
    {A : (C ⥤ AddCommGrpCat.{w}) → ℕ → Type u₁} {B : (C ⥤ AddCommGrpCat.{w}) → ℕ → Type u₂}
    {f : ∀ N n, A N n → B N n}
    (hstep : ∀ {S : ShortComplex (C ⥤ AddCommGrpCat.{w})}, S.ShortExact → ∀ {r : ℕ},
      BijectiveUpTo (f S.X₂) (r + 1) → BijectiveUpTo (f S.X₁) r → BijectiveUpTo (f S.X₃) (r + 1))
    (hW : ∀ m n, Function.Bijective (f (Witnessed.functor R (m + 1) ⋙ AddCommGrpCat.free) n))
    (n : ℕ) : Function.Bijective (f (V ⋙ AddCommGrpCat.free) n) := by
  -- `r` conditions hold on the cokernels of the boundary maps out of `m + 2` witnesses, for all `m`
  have hcok (r : ℕ) : ∀ m : ℕ, BijectiveUpTo (f (cokernel (Witnessed.boundary R (m + 1)))) r := by
    induction r with
    | zero => exact fun _ ↦ bijectiveUpTo_zero _
    | succ r ih =>
      exact fun m ↦ hstep (Witnessed.shortExact_boundaryFromCoker (R := R) (m + 1))
        (forall_bijective_iff_forall_bijectiveUpTo.mp (hW m) (r + 1)) (ih (m + 1))
  -- every point of `V` has a witness, so the cokernel of the boundary out of `1` witness is `ℤ[V]`
  have : IsIso (Witnessed.boundaryFromCoker R 0) := Witnessed.isIso_boundaryFromCoker_zero R hR
  let e : cokernel (Witnessed.boundary R 1) ≅ V ⋙ AddCommGrpCat.free :=
    asIso (Witnessed.boundaryFromCoker R 0) ≪≫
      Functor.isoWhiskerRight (Witnessed.functorZeroIso R) AddCommGrpCat.free
  let T : ShortComplex (C ⥤ AddCommGrpCat.{w}) := ShortComplex.mk (Witnessed.boundaryFromCoker R 1)
    (cokernel.π (Witnessed.boundary R 1) ≫ e.hom) (by simp)
  have hT : T.ShortExact := ShortComplex.shortExact_of_iso
    (ShortComplex.isoMk (S₁ := ShortComplex.mk (Witnessed.boundaryFromCoker R 1)
      (cokernel.π (Witnessed.boundary R 1)) (Witnessed.boundaryFromCoker_comp_cokernel_π R 1))
      (S₂ := T) (Iso.refl _) (Iso.refl _) e (by simp [T]) (by simp [T]))
    (Witnessed.shortExact_boundaryFromCoker (R := R) 1)
  refine (forall_bijective_iff_forall_bijectiveUpTo.mpr fun r ↦ ?_) n
  cases r with
  | zero => exact bijectiveUpTo_zero _
  | succ r =>
    exact hstep hT (forall_bijective_iff_forall_bijectiveUpTo.mp (hW 0) (r + 1)) (hcok r 1)

end CategoryTheory.Abelian
