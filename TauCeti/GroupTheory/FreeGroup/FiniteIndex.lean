/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.FreeGroup.Reduce
public import Mathlib.GroupTheory.Index
import Mathlib.SetTheory.Cardinal.Free
import TauCeti.GroupTheory.FreeGroup.Conjugacy.Basic
import TauCeti.GroupTheory.FreeGroup.CyclicallyReduced

/-!
# Reduced words in normal subgroups and subgroups of finite index

Every reduced word is an initial segment of a reduced word representing an element of a given
nontrivial normal subgroup of a free group. Indeed, the subgroup contains a nontrivial cyclically
reduced word `v`, and for a reduced word `u` one of the words `u vⁿ` and `u v⁻ⁿ` is reduced. For
large `n`, multiplying it by `u⁻¹` leaves the initial segment `u` unchanged and gives a conjugate
of a power of `v`.

The same holds for a subgroup of finite index, since it contains a normal subgroup of finite index.
In the language of Stallings graphs this says that in the coset graph of a finite index
subgroup every reduced path starting at the base vertex extends to a reduced closed path. So
this coset graph is its own core, and the subgroup graph, being isomorphic to it, has an
outgoing edge with every label at every vertex.

## References

* I. Kapovich and A. Myasnikov, *Stallings foldings and subgroups of free groups*,
  Section 8, Proposition 8.3.
-/

public section

namespace FreeGroup

variable {α : Type*}

/-- Every reduced word is an initial segment of a reduced word representing an element of a
given nontrivial normal subgroup of the free group. -/
theorem IsReduced.exists_append_mem_of_normal {N : Subgroup (FreeGroup α)} [N.Normal]
    (hN : N ≠ ⊥) {u : List (α × Bool)} (hu : IsReduced u) :
    ∃ w, IsReduced (u ++ w) ∧ mk (u ++ w) ∈ N := by
  classical
  -- `N` contains a nontrivial cyclically reduced word `v`, which can be chosen not to cancel
  -- against `u`.
  obtain ⟨v, hv, hv₀, hvN, huv⟩ : ∃ v : List (α × Bool), IsCyclicallyReduced v ∧ v ≠ [] ∧
      mk v ∈ N ∧ IsReduced (u ++ v) := by
    obtain ⟨x, hx, hx₁⟩ := N.bot_or_exists_ne_one.resolve_left hN
    have hv := reduceCyclically.isCyclicallyReduced (isReduced_toWord (x := x))
    have hv₀ := mt reduceCyclically_toWord_eq_nil_iff.1 hx₁
    have hvN : mk (reduceCyclically x.toWord) ∈ N := by
      rwa [← mk_toWord (x := x), ← mk_conjugator_mul_mk_reduceCyclically x.toWord,
        ‹N.Normal›.mem_comm_iff, inv_mul_cancel_left] at hx
    obtain h | h := hu.append_or_append_invRev hv
    · exact ⟨_, hv, hv₀, hvN, h⟩
    · exact ⟨_, isCyclicallyReduced_invRev.2 hv, invRev_eq_nil_iff.not.2 hv₀,
        inv_mk (L := reduceCyclically x.toWord) ▸ inv_mem hvN, h⟩
  -- The word of `u vᵐ` is `u` followed by `m` copies of `v`, and multiplying by `u⁻¹` cancels at
  -- most `u.length` letters.
  set m := u.length + 1
  have hum : (mk u * mk v ^ m).toWord = u ++ (List.replicate m v).flatten := by
    have := IsReduced.append_flatten_replicate_append (L₃ := []) hv (by simpa using huv)
      (Nat.succ_ne_zero u.length)
    rw [pow_mk, mul_mk, toWord_mk, IsReduced.reduce_eq (by simpa using this)]
  have hc : u.length + cancelLength (mk u * mk v ^ m) (mk u)⁻¹ ≤ norm (mk u * mk v ^ m) := by
    have h₁ := cancelLength_le_norm_right (mk u * mk v ^ m) (mk u)⁻¹
    have h₂ : m * 1 ≤ m * v.length := Nat.mul_le_mul_left m (List.length_pos_iff.2 hv₀)
    have h₃ : norm (mk u * mk v ^ m) = u.length + m * v.length := by
      rw [norm, hum]
      simp
    rw [norm_inv_eq, norm, toWord_mk, hu.reduce_eq] at h₁
    omega
  have htake := take_toWord_mul_of_add_le hc
  rw [hum, List.take_left] at htake
  obtain ⟨w, hw⟩ := htake ▸ List.take_prefix u.length (mk u * mk v ^ m * (mk u)⁻¹).toWord
  refine ⟨w, hw ▸ isReduced_toWord, ?_⟩
  rw [hw, mk_toWord]
  exact ‹N.Normal›.conj_mem _ (pow_mem hvN m) _

/-- Every reduced word is an initial segment of a reduced word representing an element of a
given finite index subgroup of the free group. -/
theorem IsReduced.exists_append_mem (H : Subgroup (FreeGroup α)) [H.FiniteIndex]
    {u : List (α × Bool)} (hu : IsReduced u) : ∃ w, IsReduced (u ++ w) ∧ mk (u ++ w) ∈ H := by
  rcases isEmpty_or_nonempty α with _ | _
  · exact ⟨[], by simpa using hu, by simp [Subsingleton.elim (mk u) 1]⟩
  · -- The normal core of `H` has finite index in an infinite group, so it is not trivial.
    have hN : H.normalCore ≠ ⊥ := fun h ↦
      Subgroup.FiniteIndex.index_ne_zero (H := H.normalCore) (by simp [h])
    obtain ⟨w, hw, hmem⟩ := hu.exists_append_mem_of_normal hN
    exact ⟨w, hw, H.normalCore_le hmem⟩

end FreeGroup
