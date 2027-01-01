/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Finiteness
import TauCeti.Data.Finsupp.Weight
import Mathlib.Algebra.Group.Submonoid.Finsupp
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Positive integral degrees on finitely generated additive monoids

An integral additive functional strictly positive on the nonzero elements of a finitely
generated additive submonoid has finite sublevel sets. Thus finite generation supplies the
finiteness needed to truncate a grading, without any freeness or lattice hypothesis.

We also compare two integral functionals on such a monoid: if the second is strictly
positive away from zero, then a fixed natural multiple of it bounds the first. Applied to
a functional pulled back along a homomorphism, this gives linear cutoff moduli for maps
of positive gradings.

Conversely, suppose that a submonoid is cancellative and has no additive unit except zero, as for
vectors of natural numbers. If only finitely many elements of the submonoid have degree zero and
some element has positive degree, then the degree is strictly positive away from zero.

The finite-sublevel proof uses Mathlib's finite sets of bounded-degree exponent vectors;
zero generators are removed before bounding the number of summands.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, 2nd ed., Cambridge University Press, 2012,
  §4.5, Lemma 4.5.17, for the solutions of a linear system in natural numbers.
* C. Defant, the repository `AxiomMath/EnumerativeCombinatorics`
  (<https://github.com/AxiomMath/EnumerativeCombinatorics>), commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`, Apache-2.0. The proof of
  `AddSubmonoid.pos_of_finite_degree_eq_zero` follows that of `pos_level_of_levelCount_pos` in
  `EnumerativeCombinatorics/Polyhedral/LevelSpecialization.lean`, for submonoids of `ι → ℕ`.
-/

public section

namespace AddSubmonoid

variable {M : Type*} [AddCommMonoid M] {P : AddSubmonoid M}

/-- A finitely generated additive submonoid with an integral degree strictly positive away
from zero has finite degree cutoffs. The ambient monoid need not be cancellative. -/
theorem FG.finite_degree_le (hP : P.FG) (δ : M →+ ℤ)
    (hδ : ∀ x ∈ P, x ≠ 0 → 0 < δ x) (k : ℕ) :
    {x : M | x ∈ P ∧ δ x ≤ k}.Finite := by
  classical
  obtain ⟨s, hs, hfin⟩ := (fg_iff P).mp hP
  let t := s \ {0}
  have ht : closure t = P := by
    simpa [t] using (closure_sdiff_singleton_zero s).trans hs
  have htfin : t.Finite := hfin.subset Set.sdiff_subset
  let : Finite t := htfin.to_subtype
  let a : t → M := Subtype.val
  have ha : ∀ i, 1 ≤ δ (a i) := by
    intro i
    have hi : a i ∈ P := ht ▸ subset_closure i.property
    have hne : a i ≠ 0 := i.property.2
    exact hδ _ hi hne
  have hbound (u : t →₀ ℕ) :
      (u.degree : ℤ) ≤ δ (Finsupp.linearCombination ℕ a u) := by
    refine le_of_le_of_eq ?_ ((Finsupp.weight_comp δ a u).trans
      (congrArg δ (Finsupp.weight_eq_linearCombination a u)))
    simp only [Finsupp.degree_apply, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum,
      nsmul_eq_mul, Function.comp_apply]
    exact Finset.sum_le_sum fun i _ ↦ le_mul_of_one_le_right (by positivity) (ha i)
  refine ((Finsupp.finite_of_degree_le (σ := t) k).image
    (Finsupp.linearCombination ℕ a)).subset ?_
  rintro x ⟨hx, hk⟩
  have hx' : x ∈ closure (Set.range a) := by
    simpa [a, ht] using hx
  obtain ⟨u, hu⟩ := mem_closure_range_iff.mp hx'
  have hu' : Finsupp.linearCombination ℕ a u = x := by
    simpa [Finsupp.linearCombination_apply] using hu.symm
  refine ⟨u, ?_, hu'⟩
  have hb := hbound u
  rw [hu'] at hb
  exact_mod_cast hb.trans hk

/-- A submonoid of an additive monoid without nonzero additive units has none either. This is the
additive version of `Submonoid.instSubsingletonUnits`. -/
instance instSubsingletonAddUnits {N : Type*} [AddMonoid N] [Subsingleton (AddUnits N)]
    {P : AddSubmonoid N} : Subsingleton (AddUnits P) :=
  (AddUnits.map_injective (f := P.subtype) Subtype.val_injective).subsingleton

/-- The case of the whole monoid of `AddSubmonoid.pos_of_finite_degree_eq_zero`. -/
private theorem pos_of_finite_degree_eq_zero_aux [IsCancelAdd M]
    [Subsingleton (AddUnits M)] (δ : M →+ ℤ) (h0 : {x | δ x = 0}.Finite) (hpos : ∃ x, 0 < δ x)
    {y : M} (hy0 : y ≠ 0) : 0 < δ y := by
  obtain ⟨x, hxpos⟩ := hpos
  by_contra! hle
  -- A combination of `x` and `y` with positive coefficient at `y` has degree zero, and so do its
  -- infinitely many multiples.
  set z := (-δ y).toNat • x + (δ x).toNat • y with hz
  have hz0 : z ≠ 0 := fun h => hy0 <| isAddUnit_iff_eq_zero.1 <|
    (isAddUnit_nsmul_iff (by lia)).1 (isAddUnit_iff_eq_zero.2 (add_eq_zero.1 h).2)
  have hδz : δ z = 0 := by
    have hx' := Int.toNat_of_nonneg hxpos.le
    have hy' := Int.toNat_of_nonneg (neg_nonneg.2 hle)
    simp only [hz, map_add, map_nsmul, nsmul_eq_mul, hx', hy']
    ring
  let : AddCancelCommMonoid M :=
    { ‹AddCommMonoid M› with add_left_cancel := IsLeftCancelAdd.add_left_cancel }
  exact Set.infinite_of_injective_forall_mem
    (injective_nsmul_iff_not_isOfFinAddOrder.2 fun h => hz0 (isAddUnit_iff_eq_zero.1 h.isAddUnit))
    (fun n => (by rw [map_nsmul, hδz, smul_zero] : δ (n • z) = 0)) h0

/-- Let `P` be a cancellative additive submonoid without nonzero additive units. If an integral
degree is zero at only finitely many elements of `P` and positive at some element of `P`, then it is
strictly positive away from zero on `P`. -/
theorem pos_of_finite_degree_eq_zero [IsCancelAdd P] [Subsingleton (AddUnits P)] (δ : M →+ ℤ)
    (h0 : {x : M | x ∈ P ∧ δ x = 0}.Finite) (hpos : ∃ x ∈ P, 0 < δ x) {y : M}
    (hy : y ∈ P) (hy0 : y ≠ 0) : 0 < δ y := by
  obtain ⟨x, hx, hxpos⟩ := hpos
  exact pos_of_finite_degree_eq_zero_aux (δ.comp P.subtype) (y := ⟨y, hy⟩)
    ((h0.preimage Subtype.val_injective.injOn).subset fun x hx => ⟨x.property, hx⟩)
    ⟨⟨x, hx⟩, hxpos⟩ (by simpa [← Subtype.coe_ne_coe] using hy0)

/-- An integral degree strictly positive away from zero on a finitely generated additive submonoid
has finite level sets. -/
theorem FG.finite_degree_eq (hP : P.FG) (δ : M →+ ℤ) (hδ : ∀ x ∈ P, x ≠ 0 → 0 < δ x) (r : ℤ) :
    {x : M | x ∈ P ∧ δ x = r}.Finite :=
  (hP.finite_degree_le δ hδ r.toNat).subset fun _ h => ⟨h.1, h.2.trans_le r.self_le_toNat⟩

/-- Let `P` be a finitely generated cancellative additive submonoid without nonzero additive units,
and consider an integral degree. Then `P` has finite level sets in all degrees `r ≥ 0`
and an element of positive degree if and only if `P` is nonzero and the degree is strictly positive
away from zero. Finite level sets alone do not suffice: the degree may be negative away from
zero. -/
theorem FG.finite_degree_eq_iff [IsCancelAdd P] [Subsingleton (AddUnits P)] (hP : P.FG)
    (δ : M →+ ℤ) :
    ((∀ r : ℕ, {x | x ∈ P ∧ δ x = r}.Finite) ∧
        ∃ r : ℕ, 0 < r ∧ {x | x ∈ P ∧ δ x = r}.Nonempty) ↔
      (∀ x ∈ P, x ≠ 0 → 0 < δ x) ∧ P ≠ ⊥ := by
  constructor
  · rintro ⟨hfin, r, hr, x, hx, hxr⟩
    have hx0 : 0 < δ x := by lia
    refine ⟨fun y hy hy0 => pos_of_finite_degree_eq_zero δ (by simpa using hfin 0) ⟨x, hx, hx0⟩
      hy hy0, ?_⟩
    rintro rfl
    simp [mem_bot.1 hx] at hx0
  · rintro ⟨hδ, hne⟩
    obtain ⟨x, hx, hx0⟩ := P.bot_or_exists_ne_zero.resolve_left hne
    have := hδ x hx hx0
    exact ⟨fun r => hP.finite_degree_eq δ hδ r, (δ x).toNat, by lia, x, hx, by lia⟩

/-- On a finitely generated additive submonoid, an integral functional strictly positive
away from zero dominates every integral functional up to a fixed natural factor.
No sign condition is needed on the functional being bounded. -/
theorem FG.exists_degree_le_mul (hP : P.FG) (δ ε : M →+ ℤ)
    (hε : ∀ x ∈ P, x ≠ 0 → 0 < ε x) :
    ∃ c : ℕ, ∀ x ∈ P, δ x ≤ (c : ℤ) * ε x := by
  classical
  obtain ⟨s, hs⟩ := isAddFG_iff.mp hP
  let c := s.sup fun x ↦ (δ x).toNat
  refine ⟨c, ?_⟩
  intro x hx
  have hx' : x ∈ closure (s : Set M) := hs ▸ hx
  clear hx
  induction hx' using closure_induction with
  | mem x hx =>
      by_cases hzero : x = 0
      · simp [hzero]
      have hpos : 1 ≤ ε x := hε x (hs ▸ subset_closure hx) hzero
      have hle : (δ x).toNat ≤ c := Finset.le_sup (f := fun x ↦ (δ x).toNat) hx
      calc
        δ x ≤ ((δ x).toNat : ℤ) := by omega
        _ ≤ (c : ℤ) := by exact_mod_cast hle
        _ ≤ (c : ℤ) * ε x := le_mul_of_one_le_right (by positivity) hpos
  | zero => simp
  | add x y _ _ hx hy => simpa [mul_add] using add_le_add hx hy

end AddSubmonoid
