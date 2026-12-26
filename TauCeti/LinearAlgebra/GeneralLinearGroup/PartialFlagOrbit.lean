/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Pointwise
public import Mathlib.GroupTheory.Index
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import TauCeti.LinearAlgebra.FiniteDimensional.Extension
import TauCeti.LinearAlgebra.GeneralLinearGroup.SubmoduleOrbit

/-!
# The action of `GL(V)` on the partial flags of `V`

A *partial flag* of a finite-dimensional vector space `V` over a division ring is a monotone family
`W : ι → Submodule K V` of subspaces, indexed by a linear order `ι`; repetitions are allowed. Its
*type* is the family of dimensions `i ↦ dim (W i)`. The automorphisms of `V` act on the families of
subspaces by taking images. This file proves that two partial flags lie in the same orbit exactly
when they have the same type. By the orbit-stabilizer theorem, the index of the stabilizer of a
partial flag is then the number of partial flags of its type.

Complete flags are the case `ι = Fin (n + 1)` and `dim (W i) = i`, where `n = dim V`, and a single
subspace is the case of a one-element `ι`, which is treated in
`TauCeti.LinearAlgebra.GeneralLinearGroup.SubmoduleOrbit`.

## Main results

* `Monotone.exists_linearEquiv_map_eq`: two partial flags of the same type, in spaces of the same
  dimension, are carried to one another by a linear isomorphism.
* `Monotone.mem_orbit_units_iff_finrank_eq`: the orbit of a partial flag under `GL(V)` is the set of
  partial flags of the same type.
* `Monotone.index_stabilizer_units_eq_natCard`: the stabilizer of a partial flag has index the
  number of partial flags of the same type.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, second edition, Cambridge University Press,
  2012, Section 1.10 (complete flags) and Section 3.13 (chains of subspaces of given dimensions).
-/

public section

open Module MulAction
open scoped Pointwise

namespace Monotone

variable {K V ι : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
  [LinearOrder ι] {W : ι → Submodule K V}

/-- In a monotone family of subspaces, a finite-dimensional member of dimension at most that of
another member is contained in it. -/
theorem le_of_finrank_le (hW : Monotone W) {i j : ι} [FiniteDimensional K (W i)]
    (h : finrank K (W i) ≤ finrank K (W j)) : W i ≤ W j := by
  obtain hij | hji := le_total i j
  · exact hW hij
  · exact (Submodule.eq_of_le_of_finrank_le (hW hji) h).ge

variable [FiniteDimensional K V]

/-- **Partial flags of the same type are isomorphic.** Let `V` and `V₂` have the same dimension, and
let `W` and `W'` be monotone families of subspaces of `V` and of `V₂` with
`dim (W i) = dim (W' i)` for every `i`. Then some isomorphism `V ≃ₗ[K] V₂` maps `W i` onto `W' i`
for every `i`. -/
theorem exists_linearEquiv_map_eq {V₂ : Type*} [AddCommGroup V₂] [Module K V₂]
    [FiniteDimensional K V₂] {W' : ι → Submodule K V₂} (hW : Monotone W) (hW' : Monotone W')
    (hV : finrank K V = finrank K V₂) (h : ∀ i, finrank K (W i) = finrank K (W' i)) :
    ∃ e : V ≃ₗ[K] V₂, ∀ i, (W i).map (e : V →ₗ[K] V₂) = W' i := by
  -- Treat the members of the flag in the order of their dimensions.
  suffices H : ∀ d : ℕ, ∃ e : V ≃ₗ[K] V₂,
      ∀ i, finrank K (W i) < d → (W i).map (e : V →ₗ[K] V₂) = W' i by
    obtain ⟨e, he⟩ := H (finrank K V + 1)
    exact ⟨e, fun i ↦ he i (Nat.lt_succ_of_le (W i).finrank_le)⟩
  intro d
  induction d with
  | zero => exact ⟨.ofFinrankEq V V₂ hV, fun i hi ↦ absurd hi (Nat.not_lt_zero _)⟩
  | succ d ih =>
    obtain ⟨e, he⟩ := ih
    by_cases hd : ∃ i₀, finrank K (W i₀) = d
    swap
    · exact ⟨e, fun i hi ↦ he i ((Nat.lt_succ_iff.1 hi).lt_of_ne fun h' ↦ hd ⟨i, h'⟩)⟩
    obtain ⟨i₀, hi₀⟩ := hd
    -- Correct `e` on `W i₀` without changing it on the smaller members.
    obtain ⟨e', heq, hmap⟩ := e.exists_eqOn_and_map_eq
      (T := ⨆ i, ⨆ _ : finrank K (W i) < d, W i) (U := W i₀) (Y := W' i₀)
      (iSup₂_le fun i hi ↦ hW.le_of_finrank_le (hi₀ ▸ hi.le))
      (by
        simp only [Submodule.map_iSup]
        exact iSup₂_le fun i hi ↦ (he i hi).le.trans
          (hW'.le_of_finrank_le (by rw [← h, ← h, hi₀]; exact hi.le)))
      (h i₀)
    refine ⟨e', fun i hi ↦ ?_⟩
    obtain hlt | hid := (Nat.lt_succ_iff.1 hi).lt_or_eq
    · rw [← he i hlt]
      refine SetLike.coe_injective ?_
      rw [Submodule.map_coe, Submodule.map_coe]
      have hle : W i ≤ ⨆ i, ⨆ _ : finrank K (W i) < d, W i := le_iSup₂_of_le i hlt le_rfl
      exact (heq.mono (SetLike.coe_subset_coe.2 hle)).image_eq
    · -- The members of dimension `d` are all equal to `W i₀`.
      have hWi : W i = W i₀ := (hW.le_of_finrank_le (hid.trans hi₀.symm).le).antisymm
        (hW.le_of_finrank_le (hi₀.trans hid.symm).le)
      have hWi' : W' i = W' i₀ :=
        (hW'.le_of_finrank_le (by rw [← h, ← h, hWi])).antisymm
          (hW'.le_of_finrank_le (by rw [← h, ← h, hWi]))
      rw [hWi, hWi', hmap]

/-- **`GL(V)` acts transitively on the partial flags of each type.** The orbit of a monotone family
`W` of subspaces consists of the monotone families `W'` with `dim (W' i) = dim (W i)` for
every `i`. -/
theorem mem_orbit_units_iff_finrank_eq (hW : Monotone W) {W' : ι → Submodule K V} :
    W' ∈ orbit (Module.End K V)ˣ W ↔
      Monotone W' ∧ ∀ i, finrank K (W' i) = finrank K (W i) := by
  refine ⟨?_, fun ⟨hW', h⟩ ↦ ?_⟩
  · rintro ⟨g, rfl⟩
    refine ⟨fun i j hij ↦ ?_, fun i ↦ Submodule.finrank_units_smul g (W i)⟩
    simp only [Pi.smul_apply, Submodule.units_smul_eq_map_toLinearEquiv]
    exact Submodule.map_mono (hW hij)
  · obtain ⟨e, he⟩ := hW.exists_linearEquiv_map_eq hW' rfl fun i ↦ (h i).symm
    refine ⟨LinearMap.GeneralLinearGroup.ofLinearEquiv e, funext fun i ↦ ?_⟩
    simp only [Pi.smul_apply, Submodule.units_smul_eq_map_toLinearEquiv, ← he i]
    congr 1

/-- **The index of the stabilizer of a partial flag** in `GL(V)` is the number of partial flags of
the same type. If these are infinitely many, both sides are `0`. -/
theorem index_stabilizer_units_eq_natCard (hW : Monotone W) :
    (stabilizer (Module.End K V)ˣ W).index =
      Nat.card {W' : ι → Submodule K V //
        Monotone W' ∧ ∀ i, finrank K (W' i) = finrank K (W i)} := by
  rw [index_stabilizer, ← Nat.card_coe_set_eq]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ hW.mem_orbit_units_iff_finrank_eq)

end Monotone
