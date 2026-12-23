/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.BaseChange.ShortExact
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.WitnessCocycle

/-!
# Čech descent for flat base change in functor cohomology

For a relation `R : Subfunctor (V ⊗ L)` on `C ⥤ Type w` for which every point of `V` admits a
witness in `L`, the witnessed chain complex (`CategoryTheory.Witnessed`) yields short exact
sequences relating the cokernels of the boundary maps in successive degrees to the free abelian
functors on `Witnessed.functor R (m + 1)`. By induction on `TauCeti.BijectiveUpTo`
(`CategoryTheory.Witnessed.cokernel_boundary_one_induction`) using the stepwise four-lemma
`CategoryTheory.Functor.bijectiveUpTo_extBaseChange_X₃_of_shortExact`, if every
`Witnessed.functor R (m + 1) ⋙ AddCommGrpCat.free` has flat base change, then so does
`V ⋙ AddCommGrpCat.free` (`CategoryTheory.Functor.hasFlatBaseChange_free_of_witnessed`).

## Main results

* `CategoryTheory.Functor.hasFlatBaseChange_free_of_witnessed`: Čech descent for
  `HasFlatBaseChange` along a relation `R : Subfunctor (V ⊗ L)` with everywhere-existent witnesses.

## Provenance

Adapted and generalized from `New.Variety.cech_descent_step` and
`New.Variety.Devissage.allBijective_freeAb_range_of_cech` in
`src/Lib/Cohomology/Etale/BijectiveComparisons.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC), specialized to `HasFlatBaseChange` via
`CategoryTheory.Witnessed` and `TauCeti.BijectiveUpTo`.
-/

public section

open CategoryTheory Abelian Limits MonoidalCategory TauCeti

universe t w v u

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] [HasExt.{t} (C ⥤ AddCommGrpCat.{w})]

/-- **Čech descent for flat base change.** If `R : Subfunctor (V ⊗ L)` is a relation for which
every point `v : V.obj A` admits a witness `l : L.obj A` with `(v, l) ∈ R.obj A`, and the free
abelian functor on `Witnessed.functor R (m + 1)` has flat base change for every `m`, then
`V ⋙ AddCommGrpCat.free` has flat base change. -/
theorem hasFlatBaseChange_free_of_witnessed {V L : C ⥤ Type w} (R : Subfunctor (V ⊗ L))
    (hR : ∀ (A : C) (v : V.obj A), ∃ l : L.obj A, (v, l) ∈ R.obj A)
    (hW : ∀ m : ℕ, HasFlatBaseChange.{t} (Witnessed.functor R (m + 1) ⋙ AddCommGrpCat.free)) :
    HasFlatBaseChange.{t} (V ⋙ AddCommGrpCat.free) := by
  have : IsIso (Witnessed.boundaryFromCoker R 0) := Witnessed.isIso_boundaryFromCoker_zero R hR
  have e0 : cokernel (Witnessed.boundary R 1) ≅ V ⋙ AddCommGrpCat.free :=
    asIso (Witnessed.boundaryFromCoker R 0) ≪≫
      Functor.isoWhiskerRight (Witnessed.functorZeroIso R) AddCommGrpCat.free
  refine HasFlatBaseChange.of_iso.{t} e0
    ((hasFlatBaseChange_iff.{t} _).mpr fun S _ M _ _ _ Φ n ↦ ?_)
  have hW' (m r : ℕ) := forall_bijective_iff_forall_bijectiveUpTo.mp ((hW m).bijective S M Φ) r
  exact (forall_bijective_iff_forall_bijectiveUpTo.mpr fun r ↦
    Witnessed.cokernel_boundary_one_induction R
      (fun N k ↦ BijectiveUpTo (fun i ↦ (extBaseChange.{t} M N Φ i : _ → _)) k)
      (fun _ ↦ bijectiveUpTo_zero _) (fun hk h ↦ h.mono hk)
      (fun hS _ h₂ h₁ ↦ bijectiveUpTo_extBaseChange_X₃_of_shortExact.{t} M Φ hS h₂ h₁)
      (hW' 0 r) fun m ↦ hW' (m + 1) (r - 1)) n

end CategoryTheory.Functor
