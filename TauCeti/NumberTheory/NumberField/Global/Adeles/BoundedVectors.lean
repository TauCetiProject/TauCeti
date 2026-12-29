/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Adeles.Basic
import TauCeti.NumberTheory.NumberField.Global.Adeles.Discrete

/-!
# Finiteness of rational vectors by adelic components

A compact condition at the infinite places and a compact condition at the finite places restrict
rational vectors to a finite set. Such conditions occur when a definite form bounds the infinite
coordinates and a lattice or a test function restricts the finite coordinates.

## Main results

* `TauCeti.GlobalNumberFields.finite_setOf_comp_mem_of_isCompact_prod`: finiteness of rational
  vectors with their infinite and finite adelic images in given compact sets.
-/

public section

open NumberField
open scoped NumberField.AdeleRing

namespace TauCeti.GlobalNumberFields

/-- Only finitely many rational vectors have their infinite and finite adelic images in given
compact sets. -/
theorem finite_setOf_comp_mem_of_isCompact_prod {K : Type*} [Field K] [NumberField K]
    {ι : Type*} [Finite ι] {B : Set (ι → InfiniteAdeleRing K)} {C : Set (ι → 𝔸ᶠ[K])}
    (hB : IsCompact B) (hC : IsCompact C) :
    {x : ι → K | algebraMap K (InfiniteAdeleRing K) ∘ x ∈ B ∧
      algebraMap K 𝔸ᶠ[K] ∘ x ∈ C}.Finite := by
  let combine : ((ι → InfiniteAdeleRing K) × (ι → 𝔸ᶠ[K])) ≃ₜ (ι → 𝔸[K]) :=
    (Homeomorph.arrowProdHomeomorphProdArrow (fun _ : ι ↦ InfiniteAdeleRing K)
      (fun _ ↦ 𝔸ᶠ[K])).symm
  refine (finite_setOf_comp_mem_of_isCompact ((hB.prod hC).image combine.continuous)).subset
    fun x hx ↦ ⟨(algebraMap K (InfiniteAdeleRing K) ∘ x, algebraMap K 𝔸ᶠ[K] ∘ x),
      ⟨hx.1, hx.2⟩, ?_⟩
  ext i : 1
  simp only [combine, Homeomorph.arrowProdHomeomorphProdArrow_symm_apply, Function.comp_apply]
  exact Prod.ext (AdeleRing.algebraMap_fst_def (𝓞 K) K _).symm
    (AdeleRing.algebraMap_snd_def (𝓞 K) K _).symm

end TauCeti.GlobalNumberFields
