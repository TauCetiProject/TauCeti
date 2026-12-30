/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.End
public import Mathlib.Order.Interval.Set.Defs
import Mathlib.Tactic.Push
import TauCeti.GroupTheory.Perm.Basic

/-!
# Cuts on a sparse permutation orbit

Let `σ` be a permutation, `T` a marked set and `J` a natural number. A cut is a point whose
next `J` iterates avoid `T`. If no three marked positions along an orbit have both positive gaps
at most `J`, every point has a cut from one to `2 * J + 1` steps back. From the nearest preceding
cut to a given point, a mark occurs only at offset `J + 1` or at that point. These constraints
locate the possible marked letters between successive cuts on a Frobenius orbit.

## Main definitions

* `Equiv.Perm.IsOrbitCut`: the next `J` iterates of the point avoid the marked set.

## Main results

* `Equiv.Perm.isOrbitCut_iff`: a cut excludes marks at the next `J` iterates.
* `Equiv.Perm.isOrbitCut_zpow_iff`: a cut at offset `a` excludes marks in `(a, a + J]`.
* `Equiv.Perm.exists_isOrbitCut_zpow_neg`: with no three marks separated by two positive gaps
  at most `J`, there is a cut between one and `2 * J + 1` steps back from every point.
* `Equiv.Perm.eq_add_one_or_eq_of_isOrbitCut_of_not_isOrbitCut_of_mem`: under the same
  sparsity condition, after a cut and through an endpoint with no intervening cuts, marks
  occur only at offset `J + 1` or at the endpoint.

## References

The cut selection follows the sparse-cut step of
`New.Lift.KummerChart.PairingSide.SidePairing.isScaledCupCoboundary_sparse_thick`
in `grh/src/New/Congruences/Lifting/CutExponentBounds.lean` at the cited
[ShortProof revision][source] (Apache 2.0, Copyright 2026 Anthropic, PBC). It uses integer offsets
of an arbitrary permutation in place of Frobenius iterates on letters.

[source]: https://github.com/lsernau/grh-lean/commit/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

namespace Equiv.Perm

variable {α : Type*} {σ : Perm α} {T : Set α} {J : ℕ} {x : α}

/-- A point is a cut if each of its next `J` iterates lies outside the marked set `T`. -/
def IsOrbitCut (σ : Perm α) (T : Set α) (J : ℕ) (x : α) : Prop :=
  ∀ i ∈ Set.Ioc (0 : ℤ) (J : ℤ), (σ ^ i) x ∉ T

/-- At a cut, no iterate at an offset in `(0, J]` belongs to the marked set. -/
theorem isOrbitCut_iff :
    σ.IsOrbitCut T J x ↔ ∀ i ∈ Set.Ioc (0 : ℤ) (J : ℤ), (σ ^ i) x ∉ T := Iff.rfl

/-- At offset `a`, being a cut means there are no marks at offsets in `(a, a + J]`. -/
theorem isOrbitCut_zpow_iff (a : ℤ) :
    σ.IsOrbitCut T J ((σ ^ a) x) ↔ ∀ b ∈ Set.Ioc a (a + J), (σ ^ b) x ∉ T := by
  rw [isOrbitCut_iff]
  constructor
  · intro h b hb
    obtain ⟨hba, hbJ⟩ := hb
    have hh := h (b - a) ⟨by omega, by omega⟩
    rwa [← zpow_add_apply, Int.sub_add_cancel] at hh
  · rintro h i ⟨hi0, hiJ⟩
    rw [← zpow_add_apply]
    exact h (i + a) ⟨by omega, by omega⟩

/-- A failed cut at offset `a` supplies a mark within the next `J` steps. -/
private theorem exists_mem_Ioc_of_not_isOrbitCut_zpow {a : ℤ}
    (h : ¬ σ.IsOrbitCut T J ((σ ^ a) x)) :
    ∃ b ∈ Set.Ioc a (a + J), (σ ^ b) x ∈ T := by
  rw [isOrbitCut_zpow_iff] at h
  push Not at h
  exact h

/-- If three marked positions on the orbit of `x` cannot have both positive gaps at most
`J`, a cut lies between one and `2 * J + 1` steps back from `x`. -/
theorem exists_isOrbitCut_zpow_neg (σ : Perm α) (T : Set α) (J : ℕ) (x : α)
    (h_sparse : ∀ {a b c : ℤ},
      b - a ∈ Set.Ioc (0 : ℤ) J → c - b ∈ Set.Ioc (0 : ℤ) J →
      (σ ^ a) x ∈ T → (σ ^ b) x ∈ T → (σ ^ c) x ∉ T) :
    ∃ k ∈ Set.Icc (1 : ℤ) (2 * J + 1), σ.IsOrbitCut T J ((σ ^ (-k)) x) := by
  by_contra h
  push Not at h
  have hmark (a : ℤ) (ha : -(2 * (J : ℤ) + 1) ≤ a) (ha' : a < 0) :
      ∃ b ∈ Set.Ioc a (a + J), (σ ^ b) x ∈ T := by
    apply exists_mem_Ioc_of_not_isOrbitCut_zpow
    simpa only [Int.neg_neg] using h (-a) ⟨by omega, by omega⟩
  -- A failed cut locates a mark. Testing J+1 steps before it locates an earlier mark.
  obtain ⟨a, ⟨ha0, haJ⟩, haT⟩ := hmark (-1) (by omega) (by omega)
  obtain ⟨b, ⟨hb0, hbJ⟩, hbT⟩ := hmark (a - J - 1) (by omega) (by omega)
  obtain ⟨c, ⟨hc0, hcJ⟩, hcT⟩ := hmark (b - J - 1) (by omega) (by omega)
  exact h_sparse ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ hcT hbT haT

/-- Suppose three marked positions on the orbit of `x` cannot have both positive gaps at most
`J`. After a cut at `x`, if no offset strictly between zero and `n` is a cut, any mark at
offset `0 < i ≤ n` has `i = J + 1` or `i = n`. -/
theorem eq_add_one_or_eq_of_isOrbitCut_of_not_isOrbitCut_of_mem
    (h_sparse : ∀ {a b c : ℤ},
      b - a ∈ Set.Ioc (0 : ℤ) J → c - b ∈ Set.Ioc (0 : ℤ) J →
      (σ ^ a) x ∈ T → (σ ^ b) x ∈ T → (σ ^ c) x ∉ T)
    (hx : σ.IsOrbitCut T J x) {n i : ℤ}
    (hn : ∀ a ∈ Set.Ioo (0 : ℤ) n, ¬ σ.IsOrbitCut T J ((σ ^ a) x))
    (hi : i ∈ Set.Ioc (0 : ℤ) n) (hTi : (σ ^ i) x ∈ T) : i = J + 1 ∨ i = n := by
  rcases hi.2.eq_or_lt with heq | hlt
  · exact Or.inr heq
  left
  by_contra hne
  have hJ : (J : ℤ) + 1 < i := by
    rw [isOrbitCut_iff] at hx
    have hiJ : ¬ i ≤ (J : ℤ) := fun hle ↦ hx i ⟨hi.1, hle⟩ hTi
    omega
  -- The two failed cuts show that this interior mark has a nearby mark on both sides.
  obtain ⟨b, ⟨hb0, hbJ⟩, hbT⟩ :=
    exists_mem_Ioc_of_not_isOrbitCut_zpow (hn (i - J - 1) ⟨by omega, by omega⟩)
  obtain ⟨c, ⟨hc0, hcJ⟩, hcT⟩ :=
    exists_mem_Ioc_of_not_isOrbitCut_zpow (hn i ⟨hi.1, hlt⟩)
  exact h_sparse ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ hbT hTi hcT

end Equiv.Perm
