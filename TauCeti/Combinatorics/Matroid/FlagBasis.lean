/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Matroid.Closure
public import TauCeti.LinearAlgebra.Basis.ChainIndicator

/-!
# Unimodularity of matroid flag generators

For the order-filter cones of Adiprasito, Huh and Katz, *Hodge theory for combinatorial
geometries*, §3, the element and flat generators are part of an integral basis modulo
the all-ones vector. Only the flats of the flag itself need to be excluded from the
possible closures of the element set, besides the ground set. This works even for the
unreduced cones, without independence of the element set.
-/

public section

open Set Module Submodule

universe v

/-- In a finite matroid, let `C` be a flag of proper flats containing `I`. If the closure
of `I` is neither a member of the flag nor the whole ground, the element and flat
indicators extend to a basis modulo constants. The basis indices of the generators
are common to all coefficient rings, in particular `ℤ` and `ℝ`. -/
theorem Matroid.exists_basis_quotient_of_isFlat_chain {α : Type*} (M : Matroid α) [M.Finite]
    {I : Set α} {C : Set (Set α)} (hC : IsChain (· ⊆ ·) C) (hIE : I ⊆ M.E)
    (hF : ∀ F ∈ C, M.IsFlat F ∧ I ⊆ F ∧ F ≠ M.E) (hcl : M.closure I ∉ insert M.E C) :
    ∃ (n : ℕ) (r : (↥I ⊕ ↥C) ↪ Fin n), ∀ (R : Type v) [CommRing R],
      ∃ b : Basis (Fin n) R ((M.E → R) ⧸ R ∙ (1 : M.E → R)),
        (∀ i : I, b (r (.inl i)) =
          Submodule.Quotient.mk (({inclusion hIE i} : Set M.E).indicator 1)) ∧
        ∀ F : C, b (r (.inr F)) = Submodule.Quotient.mk ((Subtype.val ⁻¹' F.val).indicator 1) := by
  classical
  have hIE' : I ⊂ M.E := by
    refine Set.ssubset_iff_subset_ne.mpr ⟨hIE, fun h ↦ hcl ?_⟩
    simp [h]
  have hsub (F : Set α) (h : F ∈ C) : I ⊂ F ∧ F ⊂ M.E := by
    obtain ⟨hf, hi, he⟩ := hF F h
    refine ⟨Set.ssubset_iff_subset_ne.mpr ⟨hi, fun h' ↦ hcl ?_⟩,
      Set.ssubset_iff_subset_ne.mpr ⟨hf.subset_ground, he⟩⟩
    rw [h', hf.closure]
    exact mem_insert_of_mem _ h
  obtain ⟨t, r, -, -, hb⟩ := hC.exists_basis_quotient_indicator M.ground_finite hIE' hsub
  let := M.ground_finite.fintype
  let e := Fintype.equivFin ↥({t}ᶜ : Set M.E)
  refine ⟨_, r.trans e.toEmbedding, fun R _ ↦ ?_⟩
  obtain ⟨b, hi, hF⟩ := hb R
  exact ⟨b.reindex e, by simp [Basis.reindex_apply, hi], by simp [Basis.reindex_apply, hF]⟩
