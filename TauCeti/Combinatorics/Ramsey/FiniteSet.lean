/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Ramsey.Hypergraph

/-!
# Hypergraph Ramsey theorem on finite sets

`Finset.exists_isHomogeneous_of_hypergraphRamseyNumber_le` applies
`TauCeti.HypergraphRamseyProp.exists_monochromatic_subset` at the Ramsey number
to colourings of finite subsets of an arbitrary vertex type.
-/

public section

open scoped Finset

/-- If `S` has at least `TauCeti.hypergraphRamseyNumber m f` vertices, any colouring `χ`
with finitely many colours has a subset `H ⊆ S` of size `f k` whose `m`-element
subsets all have colour `k`. -/
theorem Finset.exists_monochromatic_subset_of_hypergraphRamseyNumber_le {α K : Type*} [Finite K]
    {m : ℕ} {f : K → ℕ} (S : Finset α) (hS : TauCeti.hypergraphRamseyNumber m f ≤ #S)
    (χ : Finset α → K) :
    ∃ k, ∃ H ⊆ S, #H = f k ∧ ∀ A ⊆ H, #A = m → χ A = k := by
  have hR : TauCeti.HypergraphRamseyProp m f (TauCeti.hypergraphRamseyNumber m f) :=
    TauCeti.hypergraphRamseyProp_hypergraphRamseyNumber m f
  obtain ⟨k, H, hHS, hH, hχ⟩ := hR.exists_monochromatic_subset (fun A ↦ χ A.val) hS
  exact ⟨k, H, hHS, hH, fun A hAH hA ↦ hχ A hA hAH⟩
