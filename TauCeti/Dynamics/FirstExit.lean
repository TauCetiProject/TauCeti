/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Logic.Function.Iterate
import Mathlib.Dynamics.FixedPoints.Basic
import Mathlib.Order.Lattice.Nat
import TauCeti.Dynamics.ForwardOrbit

/-!
# The first exit of an orbit

For a map `φ : α → α` and a predicate `p` on `α`, the first exit `Function.firstExit φ p a` is the
first point of the forward orbit `a, φ a, φ (φ a), …` that satisfies `p`, or `a` itself if there is
none. Mathlib's `Function.hittingAfter` is the analogue for times: it returns an index of a
sequence, and here the first exit is a point. The orbit is followed from time `0`, so a point
satisfying `p` is its own first exit; the first-return map `TauCeti.inducedMap` of ergodic theory
follows it from time `1`.

The main result is the bijection behind the Garsia–Milne involution principle and Gordon's sieve
equivalence. Let `A` and `E` be subsets of a set `S`, and let `φ` map `S \ E` bijectively onto
`S \ A`. Read `φ` as a system of arrows on `S`: an arrow leaves every point outside `E` and enters
every point outside `A`. If `S \ E` is finite, a point of `A` followed along the arrows reaches `E`,
and first exit from `A` into `E` is a bijection, inverted by following the arrows backwards.
The trace `Equiv.trace` of an equivalence `A ⊕ U ≃ B ⊕ U` is the analogue for sums of types.

## Main definitions

* `Function.firstExit φ p a`: the first point of the orbit of `a` under `φ` that satisfies `p`.

## Main results

* `Function.firstExit_eq_iterate`: `firstExit φ p a` is `φ^[n] a` for the least `n` with
  `p (φ^[n] a)`.
* `Function.Semiconj.firstExit`: first exits are compatible with semiconjugacies.
* `Function.firstExit_mem_iff`: the first exit of `a` lies in an invariant set if and only if `a`
  does.
* `Set.MapsTo.exists_iterate_mem`: a point of `A` reaches `E`.
* `Set.LeftInvOn.firstExit`: first exit into `A` along a left inverse of `φ` undoes first exit
  from `A` into `E`.
* `Set.BijOn.firstExit`: first exit is a bijection from `A` onto `E`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, vol. 1, 2nd ed., Cambridge University Press, 2012,
  §2.6, equations (2.32) and (2.33).
* A. M. Garsia and S. C. Milne, *Method for constructing bijections for classical partition
  identities*, Proc. Nat. Acad. Sci. USA 78 (1981), 2026–2028.
* B. Gordon, *Sieve-equivalence and explicit bijections*, J. Combin. Theory Ser. A 34 (1983), 90–93.
* C. Defant, *EnumerativeCombinatorics* (AxiomMath, Apache-2.0), commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`,
  `EnumerativeCombinatorics/InclusionExclusion/InvolutionPrinciple.lean`. The lemmas
  `Function.firstExit_eq_iterate`, `Set.MapsTo.exists_iterate_mem`, `Set.LeftInvOn.firstExit` and
  `Set.BijOn.firstExit` generalize `EnumerativeCombinatorics.sieveEquivalenceMap_eq`,
  `EnumerativeCombinatorics.exists_iterate_sieveStep_notMem`,
  `EnumerativeCombinatorics.sieveEquivalenceMap_symm_leftInvOn` and
  `EnumerativeCombinatorics.bijOn_sieveEquivalenceMap` there.
-/

public section

open Set

variable {α β : Type*} {φ ψ : α → α} {p : α → Prop} {a : α}

namespace Function

/-- The first point of the forward orbit `a, φ a, φ (φ a), …` that satisfies `p`, and `a` itself if
there is none. -/
noncomputable def firstExit (φ : α → α) (p : α → Prop) (a : α) : α :=
  -- If no point of the orbit satisfies `p`, the infimum of the empty set is `0`.
  φ^[sInf {n | p (φ^[n] a)}] a

/-- If `n` is the least number with `p (φ^[n] a)`, the first exit of `a` is `φ^[n] a`. -/
theorem firstExit_eq_iterate {n : ℕ} (hn : p (φ^[n] a)) (h : ∀ k < n, ¬p (φ^[k] a)) :
    firstExit φ p a = φ^[n] a := by
  have hmem : p (φ^[sInf {n | p (φ^[n] a)}] a) := Nat.sInf_mem (s := {n | p (φ^[n] a)}) ⟨n, hn⟩
  rw [firstExit, (Nat.sInf_le hn).antisymm (not_lt.1 fun hlt ↦ h _ hlt hmem)]

/-- If the orbit of `a` meets `p`, the first exit of `a` is `φ^[n] a` for the least `n` with
`p (φ^[n] a)`. -/
theorem exists_firstExit_eq_iterate (h : ∃ n, p (φ^[n] a)) :
    ∃ n, firstExit φ p a = φ^[n] a ∧ p (φ^[n] a) ∧ ∀ k < n, ¬p (φ^[k] a) :=
  ⟨_, rfl, Nat.sInf_mem (s := {n | p (φ^[n] a)}) h, fun _ hk ↦ Nat.notMem_of_lt_sInf hk⟩

/-- The first exit of `a` satisfies `p` if and only if the orbit of `a` meets `p`. -/
theorem apply_firstExit_iff : p (firstExit φ p a) ↔ ∃ n, p (φ^[n] a) := by
  refine ⟨fun h ↦ ⟨_, h⟩, fun h ↦ ?_⟩
  obtain ⟨n, hn, hpn, -⟩ := exists_firstExit_eq_iterate h
  rwa [hn]

@[simp] theorem firstExit_of_apply (h : p a) : firstExit φ p a = a :=
  firstExit_eq_iterate (n := 0) h (by simp)

/-- If the orbit of `a` does not meet `p`, the first exit of `a` is `a`. -/
theorem firstExit_of_forall_not (h : ∀ n, ¬p (φ^[n] a)) : firstExit φ p a = a := by
  simp [firstExit, h]

/-- A point that does not satisfy `p`, but whose orbit meets `p`, has the same first exit as its
image. -/
theorem firstExit_apply (ha : ¬p a) (h : ∃ n, p (φ^[n] a)) :
    firstExit φ p (φ a) = firstExit φ p a := by
  obtain ⟨n, hn, hpn, hlt⟩ := exists_firstExit_eq_iterate h
  obtain _ | n := n
  · exact absurd hpn ha
  · rw [hn, iterate_succ_apply]
    refine firstExit_eq_iterate (by rwa [← iterate_succ_apply]) fun k hk ↦ ?_
    rw [← iterate_succ_apply]
    exact hlt (k + 1) (by lia)

/-- If membership in `S` is invariant under `φ`, the first exit of `a` lies in `S` if and only if
`a` does. -/
theorem firstExit_mem_iff {S : Set α} (h : ∀ x, φ x ∈ S ↔ x ∈ S) :
    firstExit φ p a ∈ S ↔ a ∈ S := by
  rw [firstExit, ← mem_preimage, (IsFixedPt.preimage_iterate (Set.ext h) _).eq]

/-- A map `f` that semiconjugates `φ` to `φ'` sends first exits under `φ`, for the predicate
`p ∘ f`, to first exits under `φ'`, for the predicate `p`. -/
theorem Semiconj.firstExit {f : α → β} {φ' : β → β} (h : Semiconj f φ φ') (p : β → Prop) :
    Semiconj f (firstExit φ fun x ↦ p (f x)) (firstExit φ' p) := fun a ↦ by
  simp only [Function.firstExit, (h.iterate_right _).eq]

end Function

open Function

namespace Set

variable {S A E : Set α}

/-- Let `φ` map `S \ E` injectively into `S \ A`, where `A ⊆ S` and `S \ E` is finite. Then the
orbit under `φ` of every point of `A` meets `E`. -/
theorem MapsTo.exists_iterate_mem (hφ : MapsTo φ (S \ E) (S \ A)) (hinj : InjOn φ (S \ E))
    (hA : A ⊆ S) (hfin : (S \ E).Finite) (ha : a ∈ A) : ∃ n, φ^[n] a ∈ E := by
  by_contra! h
  -- The orbit of `a` stays in `S \ E`, so it is finite and `φ` permutes it; but `a ∉ φ '' (S \ E)`.
  have hS (n : ℕ) : φ^[n] a ∈ S := by
    induction n with
    | zero => exact hA ha
    | succ n ih => rw [iterate_succ_apply']; exact (hφ ⟨ih, h n⟩).1
  have hsub : forwardOrbit φ a ⊆ S \ E := by
    intro b hb
    obtain ⟨n, rfl⟩ := mem_forwardOrbit.1 hb
    exact ⟨hS n, h n⟩
  obtain ⟨b, hb, rfl⟩ := (((hfin.subset hsub).injOn_iff_bijOn_of_mapsTo
    (mapsTo_forwardOrbit φ a)).1 (hinj.mono hsub)).surjOn (self_mem_forwardOrbit φ a)
  exact (hφ (hsub hb)).2 ha

/-- Let `φ` map `S \ E` into `S \ A`, where `A ⊆ S`, and let `ψ` be a left inverse of `φ` on
`S \ E`. Then first exit into `A` under `ψ` is a left inverse on `A` of first exit into `E` under
`φ`. This needs no finiteness: a point of `A` whose orbit does not meet `E` is fixed by both. -/
theorem LeftInvOn.firstExit (hψ : LeftInvOn ψ φ (S \ E)) (hφ : MapsTo φ (S \ E) (S \ A))
    (hA : A ⊆ S) :
    LeftInvOn (firstExit ψ (· ∈ A)) (firstExit φ (· ∈ E)) A := by
  intro a ha
  by_cases h : ∃ n, φ^[n] a ∈ E
  swap
  · rw [firstExit_of_forall_not (not_exists.1 h), firstExit_of_apply ha]
  obtain ⟨n, hn, -, hlt⟩ := exists_firstExit_eq_iterate h
  rw [hn]
  -- Every point of the orbit up to the exit returns to `a` under `ψ`.
  suffices ∀ k ≤ n, φ^[k] a ∈ S ∧ (∃ m, ψ^[m] (φ^[k] a) ∈ A) ∧
      Function.firstExit ψ (· ∈ A) (φ^[k] a) = a from (this n le_rfl).2.2
  intro k hk
  induction k with
  | zero => exact ⟨hA ha, ⟨0, ha⟩, firstExit_of_apply ha⟩
  | succ k ih =>
    obtain ⟨hS, ⟨m, hm⟩, hexit⟩ := ih (by lia)
    have hmem : φ^[k] a ∈ S \ E := ⟨hS, hlt k (by lia)⟩
    have hex : ∃ m, ψ^[m] (φ (φ^[k] a)) ∈ A := ⟨m + 1, by rwa [iterate_succ_apply, hψ hmem]⟩
    rw [iterate_succ_apply']
    refine ⟨(hφ hmem).1, hex, ?_⟩
    rw [← firstExit_apply (hφ hmem).2 hex, hψ hmem, hexit]

/-- Let `A` and `E` be subsets of `S` with `S \ E` finite, and let `φ` map `S \ E` bijectively onto
`S \ A`. Then first exit into `E` under `φ` is a bijection from `A` onto `E`. -/
theorem BijOn.firstExit (hφ : BijOn φ (S \ E) (S \ A)) (hA : A ⊆ S) (hE : E ⊆ S)
    (hfin : (S \ E).Finite) : BijOn (firstExit φ (· ∈ E)) A E := by
  obtain _ | _ := isEmpty_or_nonempty α
  · simp [Subsingleton.elim A E, Subsingleton.elim E ∅]
  have hinv := hφ.invOn_invFunOn
  have hψ : BijOn (invFunOn φ (S \ E)) (S \ A) (S \ E) := hφ.symm hinv.symm
  have hfin' : (S \ A).Finite := hφ.finite_iff_finite.1 hfin
  exact InvOn.bijOn ⟨hinv.1.firstExit hφ.mapsTo hA, hinv.2.firstExit hψ.mapsTo hE⟩
    (fun a ha ↦ apply_firstExit_iff.2 (hφ.mapsTo.exists_iterate_mem hφ.injOn hA hfin ha))
    fun a ha ↦ apply_firstExit_iff.2 (hψ.mapsTo.exists_iterate_mem hψ.injOn hE hfin' ha)

end Set
