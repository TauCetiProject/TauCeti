/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Data.Fintype.Pi
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.Logic.Function.DependsOn
import TauCeti.GroupTheory.Perm.FiberSubgroup

/-!
# Maps of strings acting within a set of positions

A string on a set `W` of positions with letters in `α` is a map `W → α`. A map `f` of strings
*acts within* a set `I` of positions, `TauCeti.ActsWithin I f`, if it changes no letter outside `I`
and the new letters in `I` depend only on the old letters in `I`. So `f` is a map of the strings
on `I`, applied to a longer string whose other letters it neither changes nor reads. This is the
sense in which a gate of a reversible circuit acts on a few of the wires.

The second condition is not automatic. On two positions with letters in `ZMod 2`, the map
`x ↦ x + x 1 • e₀` changes only position `0`, but it reads position `1`, so it does not act
within `{0}`.

Maps acting within `I` are closed under composition, and the permutations among them are closed
under inverses: they form the subgroup `TauCeti.actsWithinSubgroup I` of the permutations of all
strings. If the alphabet has an even number of letters, a permutation that acts within a proper
subset of finitely many positions is even: it does the same thing once for each letter at a position
it does not read.

## Main definitions

* `TauCeti.ActsWithin I f`: the map `f` of strings acts within the set `I` of positions.
* `TauCeti.actsWithinSubgroup I`: the permutations of strings acting within `I`.

## Main results

* `TauCeti.ActsWithin.mono`, `TauCeti.ActsWithin.comp`, `TauCeti.ActsWithin.inv`: enlarging the
  set, composition, and inverses of permutations.
* `TauCeti.actsWithin_empty_iff`, `TauCeti.actsWithin_univ`: only the identity acts within `∅`, and
  every map acts within the set of all positions.
* `TauCeti.ActsWithin.sign_eq_one`: over an alphabet of even size, a permutation acting within a
  proper subset of the positions is even.

## References

* V. V. Shende, A. K. Prasad, I. L. Markov and J. P. Hayes, *Synthesis of reversible logic
  circuits*, IEEE Trans. Comput.-Aided Des. Integr. Circuits Syst. 22 (2003), 710–722,
  arXiv:quant-ph/0207001, Lemma 11, for the parity of permutations of bit strings.
-/

public section

open Equiv

namespace TauCeti

variable {W α : Type*} {I J : Set W} {f g : (W → α) → W → α}

/-- A map `f` of strings *acts within* the set `I` of positions if it changes no letter outside
`I`, and the letters of `f x` in `I` depend only on the letters of `x` in `I`. -/
def ActsWithin (I : Set W) (f : (W → α) → W → α) : Prop :=
  (∀ x, ∀ u ∉ I, f x u = x u) ∧ ∀ u ∈ I, DependsOn (f · u) I

/-- The two conditions for acting within `I`, spelled out. -/
theorem actsWithin_iff :
    ActsWithin I f ↔ (∀ x, ∀ u ∉ I, f x u = x u) ∧
      ∀ x y, (∀ u ∈ I, x u = y u) → ∀ u ∈ I, f x u = f y u :=
  and_congr_right' ⟨fun h _ _ hxy u hu ↦ h u hu hxy, fun h u hu _ _ hxy ↦ h _ _ hxy u hu⟩

/-- A map acting within `I` changes no letter outside `I`. -/
theorem ActsWithin.apply_of_notMem (hf : ActsWithin I f) (x : W → α) {u : W} (hu : u ∉ I) :
    f x u = x u :=
  hf.1 x u hu

/-- Under a map acting within `I`, the new letters in `I` are determined by the old ones. -/
theorem ActsWithin.apply_eq_apply (hf : ActsWithin I f) {x y : W → α} (hxy : ∀ u ∈ I, x u = y u)
    {u : W} (hu : u ∈ I) : f x u = f y u :=
  hf.2 u hu hxy

/-- A map acting within `I` acts within every larger set of positions. -/
theorem ActsWithin.mono (hf : ActsWithin I f) (hIJ : I ⊆ J) : ActsWithin J f := by
  refine ⟨fun x u hu ↦ hf.apply_of_notMem x (mt (@hIJ u) hu), fun u hu x y hxy ↦ ?_⟩
  by_cases huI : u ∈ I
  · exact hf.apply_eq_apply (fun v hv ↦ hxy v (hIJ hv)) huI
  · simpa only [hf.apply_of_notMem _ huI] using hxy u hu

variable (I) in
/-- The identity acts within every set of positions. -/
@[simp]
theorem actsWithin_id : ActsWithin I (id : (W → α) → W → α) :=
  ⟨fun _ _ _ ↦ rfl, fun u hu _ _ hxy ↦ hxy u hu⟩

/-- A composite of maps acting within `I` acts within `I`. -/
theorem ActsWithin.comp (hf : ActsWithin I f) (hg : ActsWithin I g) : ActsWithin I (f ∘ g) :=
  ⟨fun x _ hu ↦ (hf.apply_of_notMem (g x) hu).trans (hg.apply_of_notMem x hu),
    fun _ hu _ _ hxy ↦ hf.apply_eq_apply (fun _ hv ↦ hg.apply_eq_apply hxy hv) hu⟩

/-- Every map of strings acts within the set of all positions. -/
@[simp]
theorem actsWithin_univ (f : (W → α) → W → α) : ActsWithin Set.univ f :=
  ⟨fun _ u hu ↦ (hu (Set.mem_univ u)).elim, fun _ _ ↦ dependsOn_univ _⟩

/-- Only the identity acts within the empty set of positions. -/
@[simp]
theorem actsWithin_empty_iff : ActsWithin ∅ f ↔ f = id :=
  ⟨fun hf ↦ funext fun x ↦ funext fun u ↦ hf.apply_of_notMem x (Set.notMem_empty u),
    fun h ↦ h ▸ actsWithin_id ∅⟩

/-- The inverse of a permutation acting within `I` acts within `I`. -/
theorem ActsWithin.inv {g : Perm (W → α)} (hg : ActsWithin I g) : ActsWithin I ⇑g⁻¹ := by
  classical
  have hout (x : W → α) (u : W) (hu : u ∉ I) : g⁻¹ x u = x u := by
    simpa using (hg.apply_of_notMem (g⁻¹ x) hu).symm
  refine ⟨hout, fun u hu x y hxy ↦ ?_⟩
  -- The string `z` that agrees with `g⁻¹ x` on `I` and with `y` off `I` is `g⁻¹ y`.
  let z : W → α := I.piecewise (g⁻¹ x) y
  have hz : g z = y := by
    funext v
    by_cases hv : v ∈ I
    · rw [hg.apply_eq_apply (y := g⁻¹ x) (fun w hw ↦ Set.piecewise_eq_of_mem _ _ _ hw) hv,
        Perm.eq_inv_iff_eq.1 rfl, hxy v hv]
    · rw [hg.apply_of_notMem z hv]
      exact Set.piecewise_eq_of_notMem _ _ _ hv
  have hy : g⁻¹ y = z := Perm.inv_eq_iff_eq.2 hz.symm
  exact (Set.piecewise_eq_of_mem _ _ _ hu).symm.trans (congrFun hy u).symm

variable (I) in
/-- The permutations of strings that act within the set `I` of positions, as a subgroup. -/
def actsWithinSubgroup : Subgroup (Perm (W → α)) where
  carrier := {g | ActsWithin I g}
  one_mem' := actsWithin_id I
  mul_mem' := ActsWithin.comp
  inv_mem' := ActsWithin.inv

/-- Membership in `actsWithinSubgroup I` is acting within `I`. -/
@[simp]
theorem mem_actsWithinSubgroup {g : Perm (W → α)} : g ∈ actsWithinSubgroup I ↔ ActsWithin I g :=
  Iff.rfl

/-- The subgroup of permutations acting within `I` grows with `I`. -/
@[gcongr]
theorem actsWithinSubgroup_mono (hIJ : I ⊆ J) :
    actsWithinSubgroup (α := α) I ≤ actsWithinSubgroup J :=
  fun _ hg ↦ ActsWithin.mono hg hIJ

/-- Only the identity permutation acts within the empty set of positions. -/
@[simp]
theorem actsWithinSubgroup_empty : actsWithinSubgroup (α := α) (∅ : Set W) = ⊥ := by
  ext g
  rw [mem_actsWithinSubgroup, actsWithin_empty_iff, Subgroup.mem_bot, ← Perm.coe_one,
    DFunLike.coe_injective.eq_iff]

/-- Every permutation of strings acts within the set of all positions. -/
@[simp]
theorem actsWithinSubgroup_univ : actsWithinSubgroup (α := α) (Set.univ : Set W) = ⊤ :=
  eq_top_iff.2 fun g _ ↦ actsWithin_univ g

/-- **Parity.** Over an alphabet with an even number of letters, a permutation of strings that acts
within a proper subset of the positions is even. -/
theorem ActsWithin.sign_eq_one [Fintype W] [DecidableEq W] [Fintype α] [DecidableEq α]
    (hα : Even (Fintype.card α)) (hI : I ≠ Set.univ) {g : Perm (W → α)} (hg : ActsWithin I g) :
    Perm.sign g = 1 := by
  obtain ⟨u, hu⟩ := (Set.ne_univ_iff_exists_notMem I).1 hI
  -- Split off the letter at `u`: then `g` keeps the first coordinate, and it permutes the second
  -- coordinate in the same way whatever the first is.
  let e := funSplitAt u α
  obtain ⟨τ, hτ⟩ := (e.permCongr g).exists_prodCongrRight_eq fun v ↦ by
    simpa [e, permCongr_apply] using hg.apply_of_notMem (e.symm v) hu
  have hconst (a b : α) : τ a = τ b := by
    ext z ⟨v, hv⟩
    have h (c : α) : τ c z ⟨v, hv⟩ = g (e.symm (c, z)) v := by
      simpa [e, permCongr_apply] using congr(($hτ (c, z)).2 ⟨v, hv⟩)
    rw [h, h]
    by_cases hvI : v ∈ I
    · refine hg.apply_eq_apply (fun w hw ↦ ?_) hvI
      simp [e, ne_of_mem_of_not_mem hw hu]
    · simp [hg.apply_of_notMem _ hvI, e, hv]
  rw [← Perm.sign_permCongr e, ← hτ, Perm.sign_prodCongrRight]
  obtain _ | ⟨⟨a⟩⟩ := isEmpty_or_nonempty α
  · simp
  · rw [Finset.prod_congr rfl fun b _ ↦ congrArg Perm.sign (hconst b a), Finset.prod_const,
      Finset.card_univ, Int.units_pow_eq_pow_mod_two, Nat.even_iff.1 hα, pow_zero]

end TauCeti
