/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Module
public import TauCeti.LinearAlgebra.End.MonodromyFiltration.Basic

/-!
# Monodromy filtrations from a grading

Let `N` be an endomorphism of a finite-dimensional vector space `V`, and let
`V = ⨁ₖ Vₖ` be an internal direct sum indexed by `ℤ` such that `N` lowers the grading by two,
`N (Vₖ) ⊆ Vₖ₋₂`. If, for every `j ≥ 0`, the power `N ^ j` maps `V_{c + j}` isomorphically onto
`V_{c - j}`, then the filtration by degrees `≤ a`,

`F a = ⨆_{k ≤ a} Vₖ`,

is the monodromy filtration of `N` centred at `c`. Hence the monodromy filtration of `N`,
centred at `0`, is `a ↦ ⨆_{k ≤ c + a} Vₖ`.

This is how the monodromy filtration is computed in practice: for a Weil–Deligne representation
`(r, N)` with a geometric Frobenius `Φ`, the relation `Φ N Φ⁻¹ = q⁻¹ N` makes `N` lower the
weights of the eigenvalues of `Φ` by `2`. When `N ^ j` identifies the parts of weight `c + j` and
`c - j`, the weight decomposition of `Φ` is such a grading, and `Φ` is pure of weight `c` on the
graded pieces of the monodromy filtration of `N`; when this holds at every geometric Frobenius
lift, `(r, N)` is pure of weight `c` (Deligne, *La conjecture de Weil. II*, §1.6).

## Main results

* `Module.End.isMonodromyFiltration_biSup_le`: the filtration of a grading by degrees `≤ a` is a
  monodromy filtration centred at `c`.
* `Module.End.monodromyFiltration_eq_biSup_le`: the monodromy filtration in degree `a` is the sum
  of the graded pieces of degree at most `c + a`.

## References

* P. Deligne, *La conjecture de Weil. II*, Publ. Math. IHÉS **52** (1980), §1.6.
-/

public section

open Submodule

namespace Module.End

variable {K V : Type*} [AddCommGroup V] {c : ℤ}

section DivisionRing

variable [DivisionRing K] [Module K V] {N : Module.End K V} {G : ℤ → Submodule K V}

/-- **The monodromy filtration of a grading.** Let `V = ⨁ₖ Vₖ` be a finite internal direct sum
indexed by `ℤ`, with `N (Vₖ) ⊆ Vₖ₋₂`, such that for every `j ≥ 0` the power `N ^ j` maps
`V_{c + j}` onto `V_{c - j}` and is injective on `V_{c + j}`. Then the filtration by degrees,
`a ↦ ⨆_{k ≤ a} Vₖ`, is the monodromy filtration of `N` centred at `c`. -/
theorem isMonodromyFiltration_biSup_le [FiniteDimensional K V] (hG : DirectSum.IsInternal G)
    (hmap : ∀ k, (G k).map N ≤ G (k - 2)) (hsurj : ∀ j : ℕ, G (c - j) ≤ (G (c + j)).map (N ^ j))
    (hinj : ∀ j : ℕ, Disjoint (G (c + j)) (LinearMap.ker (N ^ j))) :
    N.IsMonodromyFiltration c fun a ↦ ⨆ k ≤ a, G k := by
  have hind := hG.submodule_iSupIndep
  have hsplit (a : ℤ) : ⨆ k ≤ a, G k = G a ⊔ ⨆ k ≤ a - 1, G k := by
    rw [biSup_le_eq_sup, sup_comm]
    simp only [← Int.le_sub_one_iff]
  -- Only finitely many pieces are nonzero, so the filtration is bounded.
  have hfin : {k | G k ≠ ⊥}.Finite := by
    have := hind.fintypeNeBotOfFiniteDimensional
    exact Set.toFinite _
  obtain ⟨m, hm⟩ := hfin.bddBelow
  obtain ⟨M, hM⟩ := hfin.bddAbove
  -- The filtration is lowered by two steps by `N`, hence by `2 j` steps by `N ^ j`.
  have hmapF : ∀ a, (⨆ k ≤ a, G k).map N ≤ ⨆ k ≤ a - 2, G k := fun a ↦ by
    rw [map_le_iff_le_comap]
    refine iSup₂_le fun k hk ↦ map_le_iff_le_comap.1 ((hmap k).trans ?_)
    exact le_iSup₂ (f := fun k (_ : k ≤ a - 2) ↦ G k) (k - 2) (by omega)
  have hmonoF : Monotone fun a ↦ ⨆ k ≤ a, G k := fun a b hab ↦
    iSup₂_mono' fun k hk ↦ ⟨k, hk.trans hab, le_rfl⟩
  refine ⟨hmonoF, ⟨m - 1, ?_⟩, ⟨M, ?_⟩, hmapF, fun r ↦ ?_, fun r ↦ ?_⟩
  · refine eq_bot_iff.2 (iSup₂_le fun k hk ↦ ?_)
    by_contra hk'
    exact absurd (hm (show G k ≠ ⊥ from fun h ↦ hk' (h ▸ le_rfl))) (by omega)
  · refine eq_top_iff.2 (hG.submodule_iSup_eq_top.symm.le.trans (iSup_le fun k ↦ ?_))
    by_cases hk : G k = ⊥
    · exact hk ▸ bot_le
    · exact le_iSup₂ (f := fun k (_ : k ≤ M) ↦ G k) k (hM hk)
  · -- Surjectivity of `N ^ r : gr_{c + r} → gr_{c - r}`.
    refine le_antisymm (sup_le ((map_pow_le_of_map_le hmapF r _).trans
      (hmonoF (by omega))) (hmonoF (by omega))) ?_
    rw [hsplit (c - r)]
    exact sup_le_sup ((hsurj r).trans (map_mono (le_iSup₂ (f := fun k (_ : k ≤ c + r) ↦ G k)
      (c + r) le_rfl))) le_rfl
  · -- Injectivity of `N ^ r : gr_{c + r} → gr_{c - r}`.
    refine le_antisymm ?_ (le_inf (hmonoF (by omega)) (map_le_iff_le_comap.1
      ((map_pow_le_of_map_le hmapF r _).trans (hmonoF (by omega)))))
    rintro x ⟨hx, hNx⟩
    rw [SetLike.mem_coe, hsplit (c + r), mem_sup] at hx
    obtain ⟨y, hy, z, hz, rfl⟩ := hx
    rw [SetLike.mem_coe, mem_comap, map_add] at hNx
    have hNz : (N ^ r) z ∈ ⨆ k ≤ c - r - 1, G k :=
      hmonoF (by omega) (map_pow_le_of_map_le hmapF r _ (mem_map_of_mem hz))
    have hNy : (N ^ r) y ∈ G (c - r) := by
      have := map_pow_le_of_map_le hmap r (c + r) (mem_map_of_mem hy)
      rwa [show c + r - 2 * (r : ℤ) = c - r by ring] at this
    have hNy' : (N ^ r) y ∈ ⨆ k ≤ c - r - 1, G k := by
      simpa using sub_mem hNx hNz
    have hy0 : (N ^ r) y = 0 := disjoint_iff_inf_le.1
      (hind.disjoint_biSup (y := Set.Iic (c - r - 1)) (by simp)) ⟨hNy, hNy'⟩
    obtain rfl : y = 0 := (disjoint_iff_inf_le.1 (hinj r)) ⟨hy, hy0⟩
    rwa [zero_add]

end DivisionRing

variable [Field K] [Module K V] {N : Module.End K V} {G : ℤ → Submodule K V}

/-- **The monodromy filtration of a grading**, in degree `a`. Under the hypotheses of
`Module.End.isMonodromyFiltration_biSup_le`, the monodromy filtration of `N`, centred at `0`, is
the sum of the pieces of degree at most `c + a`. -/
theorem monodromyFiltration_eq_biSup_le [FiniteDimensional K V] (hG : DirectSum.IsInternal G)
    (hmap : ∀ k, (G k).map N ≤ G (k - 2)) (hsurj : ∀ j : ℕ, G (c - j) ≤ (G (c + j)).map (N ^ j))
    (hinj : ∀ j : ℕ, Disjoint (G (c + j)) (LinearMap.ker (N ^ j))) (a : ℤ) :
    N.monodromyFiltration a = ⨆ k ≤ c + a, G k := by
  have hF := isMonodromyFiltration_biSup_le hG hmap hsurj hinj
  have := congrFun (hF.unique (isMonodromyFiltration_monodromyFiltration hF.isNilpotent c)) (c + a)
  rw [this, add_sub_cancel_left]

end Module.End
