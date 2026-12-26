/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import TauCeti.Logic.Function.BijectiveUpTo

/-!
# Abstract dévissage from short exact presentations

Let `f : (N : 𝒜) → (n : ℕ) → A N n → B N n` be a graded family of maps indexed by objects of a
category `𝒜` with zero morphisms (for instance, a morphism of contravariant cohomological
δ-functors on an abelian category). Using `TauCeti.BijectiveUpTo (f N) r` for the first `r`
alternating injectivity/surjectivity conditions on `f N`, we prove:

* `CategoryTheory.Abelian.bijective_of_exists_shortExact`: if `f` satisfies the four-lemma step on
  short exact sequences and every object is a quotient of an object where `f` is bijective in all
  degrees, then `f` is bijective in all degrees everywhere.
* `CategoryTheory.Abelian.bijectiveUpTo_of_iso`: in a preadditive category with a zero object, if
  `f` satisfies the four-lemma step, then `BijectiveUpTo` transports along isomorphisms.

## Provenance

Adapted from `New.Variety.Devissage.allBijective_of_allBijective_sigma_reprBy`
(`src/Lib/Cohomology/LerayHirsch.lean`) in `grh-lean`
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC), generalized to
an arbitrary category `𝒜` with zero morphisms.
-/

public section

open CategoryTheory Limits TauCeti

universe v u u₁ u₂

namespace CategoryTheory.Abelian

/-- **Abstract dévissage.** In any category `𝒜` with zero morphisms, if a graded family of maps
`f N n : A N n → B N n` satisfies the four-lemma step on short exact sequences and every object
`N` is a quotient of an object `P` where `f P n` is bijective for all `n`, then `f N n` is
bijective for all `N` and `n`. -/
theorem bijective_of_exists_shortExact {𝒜 : Type u} [Category.{v} 𝒜] [HasZeroMorphisms 𝒜]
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

open ZeroObject in
/-- In a preadditive category `𝒜` with a zero object, a graded family of maps that satisfies the
four-lemma step on short exact sequences transports `BijectiveUpTo` along isomorphisms. -/
theorem bijectiveUpTo_of_iso {𝒜 : Type u} [Category.{v} 𝒜] [Preadditive 𝒜] [HasZeroObject 𝒜]
    {A : 𝒜 → ℕ → Type u₁} {B : 𝒜 → ℕ → Type u₂} {f : ∀ N n, A N n → B N n}
    (hstep : ∀ {S : ShortComplex 𝒜}, S.ShortExact → ∀ {r : ℕ},
      BijectiveUpTo (f S.X₂) (r + 1) → BijectiveUpTo (f S.X₁) r → BijectiveUpTo (f S.X₃) (r + 1))
    {K L : 𝒜} (e : K ≅ L) : ∀ r, BijectiveUpTo (f K) r → BijectiveUpTo (f L) r
  | 0, _ => bijectiveUpTo_zero _
  | r + 1, h =>
    -- the four-lemma step on `K ⟶ K ⟶ 0` gives `BijectiveUpTo` on the zero object
    have h₀ : (ShortComplex.mk (𝟙 K) (0 : K ⟶ 0) comp_zero).ShortExact :=
      { exact := (ShortComplex.exact_iff_epi _ rfl).2 inferInstance }
    have hS : (ShortComplex.mk (0 : 0 ⟶ K) e.hom zero_comp).ShortExact :=
      { exact := (ShortComplex.exact_iff_mono _ rfl).2 inferInstance
        mono_f := (isZero_zero _).mono _ }
    -- then apply it to `0 ⟶ K ⟶ L`
    hstep hS h ((hstep h₀ h (h.mono r.le_succ)).mono r.le_succ)

end CategoryTheory.Abelian
