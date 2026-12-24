/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.RootSystem.RootPositive
public import TauCeti.LinearAlgebra.RootSystem.Component.Basic
public import TauCeti.LinearAlgebra.RootSystem.Positive
import Mathlib.LinearAlgebra.RootSystem.Finite.CanonicalBilinear
import TauCeti.LinearAlgebra.RootSystem.Component.Base
import TauCeti.LinearAlgebra.RootSystem.Flip
import TauCeti.LinearAlgebra.RootSystem.IsValuedIn
import TauCeti.LinearAlgebra.RootSystem.Reduced
import TauCeti.LinearAlgebra.RootSystem.Weyl.Orbit.Basic

/-!
# The highest root of an irreducible root system

Let `b` be a base of a finite, reduced, irreducible, crystallographic root system `P`. Order the
weights by `μ ≤ λ` when `λ - μ` lies in the positive root cone `Q⁺` of nonnegative integer
combinations of the simple roots. This file proves that the roots have a greatest element `θ` for
this order, the **highest root**, and records its standard properties:

* every coefficient of `θ` in the simple roots is positive;
* `θ` is dominant: it pairs nonnegatively with every simple coroot;
* `θ` is long: no root is longer than `θ` for any root-positive form.

The highest root is the extra datum an affine root system adds to a finite one: the affine
function `1 - θ` is the last wall of the fundamental alcove and the coefficients of `θ` are the
marks of the affine Dynkin diagram.

The definition `RootPairing.Base.highestRoot` picks a root of maximal height, which makes sense
for any finite root pairing with a base; the theorems identify it as the greatest root once the
root system is reduced and irreducible, and in particular show it does not depend on the choice.

## Main definitions

* `RootPairing.Base.highestRoot`: a root of maximal height relative to `b`; for a reduced
  irreducible root system, the highest root.

## Main results

* `RootPairing.Base.root_highestRoot_sub_mem_posRootCone`: **every root lies below the highest
  root**, `θ - α ∈ Q⁺`.
* `RootPairing.Base.forall_root_sub_mem_posRootCone_iff`: the highest root is the only root
  lying above every root.
* `RootPairing.Base.highestRoot_eq_of_support_eq_singleton`: in rank one the highest root is the
  simple root.
* `RootPairing.Base.height_lt_height_highestRoot`: every other root has strictly smaller height.
* `RootPairing.Base.indexEquiv_highestRoot`: an automorphism of the root system permuting the
  simple roots fixes the highest root.
* `RootPairing.Base.neg_height_highestRoot_lt_height`: every root other than `-θ` has height
  strictly greater than `-ht(θ)`.
* `RootPairing.Base.exists_root_highestRoot_eq_sum_nat`: the coefficients of the highest root in
  the simple roots are all positive.
* `RootPairing.Base.pairingIn_highestRoot_nonneg`: the highest root is dominant.
* `RootPairing.Base.rootLength_le_rootLength_highestRoot`: the highest root is long.
* `RootPairing.Base.pairingIn_highestRoot_right_nonneg`: a positive root pairs nonnegatively with
  the coroot `θ^∨`.
* `RootPairing.Base.pairingIn_highestRoot_right_mem`: a root other than `±θ` pairs with `θ^∨` to
  `-1`, `0` or `1`.
* `RootPairing.root'_le_root'_highestRoot`: at a point of the coweight space where every simple
  root is nonnegative, the highest root takes the largest value of all roots.
* `RootPairing.Base.mul_coroot'_le_mul_coroot'_highestRoot`: for weights `d` with `d_β β^∨ = ψ(β)`
  for a linear map `ψ`, `d_θ ⟨y, θ^∨⟩` is the largest of the `d_β ⟨y, β^∨⟩` at a weight `y` where
  the simple coroots are nonnegative.
* `RootPairing.Base.coroot'_le_coroot'_highestRoot`: at such a weight, `θ^∨` dominates every simple
  coroot.

The comparison with the highest root holds on each irreducible component of a root pairing that
need not be irreducible: a root of maximal height in its component lies above every root of the
component (`RootPairing.Base.root_sub_root_mem_closure_of_forall_height_le`).

Two general facts about a positive root `α` to which no simple root can be added lie behind
these: such a root is dominant
(`RootPairing.Base.pairingIn_nonneg_of_forall_root_add_root_notMem`), and its coefficients at the
simple roots of its component are positive
(`RootPairing.Base.exists_root_eq_sum_nat_componentOf_of_pairingIn_nonneg`), so in an irreducible
system all its coefficients are positive
(`RootPairing.Base.exists_root_eq_sum_nat_of_forall_root_add_root_notMem`). Both rest on
`RootPairing.pairingIn_eq_sum_of_root_eq_sum`, which reads the Cartan integers of an integral
combination of roots off those of its summands.

## References

* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, GTM 9, §10.4:
  Lemma A (the maximal root) and the lemma there that the maximal root is long. The proof of
  length maximality below replaces Humphreys' Weyl conjugation to a dominant root by the choice of
  a longest root of greatest height.
* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4–6*, Ch. VI, §1.8.
-/

public section

open Set

namespace RootPairing.Base

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] {P : RootPairing ι R M N} [CharZero R] (b : P.Base)

/-- A root at least as high as its negative is positive. -/
theorem isPos_of_height_reflectionPerm_self_le {i : ι}
    (h : b.height (P.reflectionPerm i i) ≤ b.height i) : b.IsPos i := by
  let := P.indexNeg
  have h' := b.height_reflectionPerm_self i
  rw [indexNeg_neg] at h'
  exact b.isPos_iff'.mpr (by omega)

section HighestRoot

variable [Finite ι] [Nonempty ι]

/-- A root of maximal height relative to the base `b`. When the root system is reduced and
irreducible this is the **highest root**: the unique root `θ` with `θ - α` a nonnegative integer
combination of the simple roots for every root `α`
(`RootPairing.Base.forall_root_sub_mem_posRootCone_iff`). -/
noncomputable def highestRoot : ι :=
  (Finite.exists_max b.height).choose

/-- No root is higher than `RootPairing.Base.highestRoot`. -/
theorem height_le_height_highestRoot (j : ι) : b.height j ≤ b.height b.highestRoot :=
  (Finite.exists_max b.height).choose_spec j

/-- `RootPairing.Base.highestRoot` is a positive root. -/
theorem isPos_highestRoot : b.IsPos b.highestRoot :=
  b.isPos_of_height_reflectionPerm_self_le (b.height_le_height_highestRoot _)

/-- No root is lower than the negative of `RootPairing.Base.highestRoot`. -/
theorem neg_height_highestRoot_le_height (j : ι) : -b.height b.highestRoot ≤ b.height j := by
  let := P.indexNeg
  have h := b.height_le_height_highestRoot (-j)
  rw [height_reflectionPerm_self] at h
  omega

/-- A positive root is not the negative of the highest root. -/
private theorem root_ne_neg_root_highestRoot {j : ι} (hj : b.IsPos j) :
    P.root j ≠ -P.root b.highestRoot := fun h ↦ by
  have hj' : j = P.reflectionPerm b.highestRoot b.highestRoot :=
    P.root.injective (by rw [h, root_reflectionPerm, reflection_apply_self])
  have h := (TauCeti.isPos_reflectionPerm_self_iff_mem_negRoots P b b.highestRoot).mp (hj' ▸ hj)
  exact (TauCeti.mem_negRoots P b _).mp h b.isPos_highestRoot

/-- No simple root can be added to `RootPairing.Base.highestRoot`: the sum would be a higher
root. -/
theorem root_highestRoot_add_root_notMem {k : ι} (hk : k ∈ b.support) :
    P.root b.highestRoot + P.root k ∉ range P.root := by
  rintro ⟨m, hm⟩
  have h := b.height_le_height_highestRoot m
  rw [b.height_add hm, height_one_of_mem_support hk] at h
  omega

open TauCeti in
variable {b} in
/-- **In rank one the highest root is the simple root**: a positive root is a natural multiple of
the simple root `α`, hence `α` itself since the root system is reduced. -/
theorem highestRoot_eq_of_support_eq_singleton [P.IsReduced] {i : ι} (h : b.support = {i}) :
    b.highestRoot = i := by
  have hi : i ∈ posRoots P b :=
    (mem_posRoots P b i).mpr (b.isPos_of_mem_support (h ▸ Finset.mem_singleton_self i))
  obtain ⟨f, -, hf⟩ :=
    exists_root_eq_sum_nat_of_mem_posRoots P b ((mem_posRoots P b _).mpr b.isPos_highestRoot)
  rw [h, Finset.sum_singleton] at hf
  by_contra hne
  -- `θ ≠ -α`, since `θ` is positive and `-α` negative.
  have hneg : P.root b.highestRoot ≠ -P.root i := fun heq ↦ by
    have hθ : b.highestRoot = P.reflectionPerm i i := P.root.injective (by simp [heq])
    exact reflectionPerm_self_notMem_posRoots P b hi
      (hθ ▸ (mem_posRoots P b _).mpr b.isPos_highestRoot)
  obtain ⟨h1, -⟩ := LinearIndependent.pair_iff.mp (IsReduced.linearIndependent P hne hneg) 1
    (-(f i : R)) (by rw [hf, one_smul, neg_smul, Nat.cast_smul_eq_nsmul, add_neg_cancel])
  exact one_ne_zero h1

end HighestRoot

variable [P.IsCrystallographic] [Finite ι] [IsDomain R]

/-- **A positive root to which no simple root can be added is dominant**: it pairs nonnegatively
with every simple coroot. -/
theorem pairingIn_nonneg_of_forall_root_add_root_notMem {i : ι} (hi : b.IsPos i)
    (h : ∀ k ∈ b.support, P.root i + P.root k ∉ range P.root) {k : ι} (hk : k ∈ b.support) :
    0 ≤ P.pairingIn ℤ i k := by
  -- a negative pairing with `αₖ^∨` would make `α + αₖ` a root, unless `α = -αₖ` is negative
  by_contra! hneg
  refine h k hk (P.root_add_root_mem_of_pairingIn_neg hneg fun heq ↦ ?_)
  have hik : i = P.reflectionPerm k k := P.root.injective (by simp [heq])
  exact TauCeti.reflectionPerm_self_notMem_posRoots P b
    ((TauCeti.mem_posRoots P b k).mpr (b.isPos_of_mem_support hk))
    ((TauCeti.mem_posRoots P b _).mpr (hik ▸ hi))

omit [IsDomain R] in
/-- **A dominant root is positive**: a root pairing nonnegatively with every simple coroot is a
positive root. -/
theorem isPos_of_forall_pairingIn_nonneg {i : ι} (h : ∀ k ∈ b.support, 0 ≤ P.pairingIn ℤ i k) :
    b.IsPos i := by
  -- were `-α` positive, `⟨-α, α^∨⟩ = -2` would be a natural combination of the `⟨αₖ, α^∨⟩`, which
  -- are nonnegative since the `⟨α, αₖ^∨⟩` are
  by_contra hi
  let := P.indexNeg
  obtain ⟨g, -, hg⟩ := TauCeti.exists_root_eq_sum_nat_of_mem_posRoots P b
    ((TauCeti.mem_posRoots P b _).mpr ((IsPos.neg_iff_not b i).mpr hi))
  have hgz : P.root (-i) = ∑ k ∈ b.support, (g k : ℤ) • P.root k := by simpa using hg
  have h2 := pairingIn_eq_sum_of_root_eq_sum hgz i
  have hneg : P.pairingIn ℤ (-i) i = -2 := by
    rw [indexNeg_neg, pairingIn_reflectionPerm_self_left, pairingIn_same]
  have hnn : 0 ≤ ∑ k ∈ b.support, (g k : ℤ) * P.pairingIn ℤ k i :=
    Finset.sum_nonneg fun k hk ↦ mul_nonneg (by positivity)
      (not_lt.mp fun hlt ↦ (h k hk).not_gt ((P.pairingIn_lt_zero_iff ℤ).mp hlt))
  omega

/-- **A dominant root has a positive coefficient at every simple root of its component**: a root
pairing nonnegatively with every simple coroot is a combination of the simple roots with natural
coefficients, positive at the simple roots of its irreducible component. -/
theorem exists_root_eq_sum_nat_componentOf_of_pairingIn_nonneg [P.IsReduced] {i : ι}
    (h : ∀ k ∈ b.support, 0 ≤ P.pairingIn ℤ i k) :
    ∃ f : ι → ℕ, (∀ k ∈ b.support, P.componentOf k = P.componentOf i → 0 < f k) ∧
      P.root i = ∑ k ∈ b.support, f k • P.root k := by
  classical
  obtain ⟨f, -, hf⟩ :=
    TauCeti.exists_root_eq_sum_nat_of_mem_posRoots P b ((TauCeti.mem_posRoots P b _).mpr
      (b.isPos_of_forall_pairingIn_nonneg h))
  refine ⟨f, fun k hk hki ↦ ?_, hf⟩
  have hfz : P.root i = ∑ k ∈ b.support, (f k : ℤ) • P.root k := by simpa using hf
  -- Some `αₖ₀` with a positive coefficient is not orthogonal to `α`, since `⟨α, α^∨⟩ ≠ 0`.
  obtain ⟨k₀, hk₀, hpos⟩ : ∃ k₀ ∈ b.support, (f k₀ : ℤ) * P.pairingIn ℤ k₀ i ≠ 0 :=
    Finset.exists_ne_zero_of_sum_ne_zero (by simp [← pairingIn_eq_sum_of_root_eq_sum hfz i])
  have hk₀i : P.componentOf k₀ = P.componentOf i := componentOf_eq_of_pairing_ne_zero <| by
    rw [← P.algebraMap_pairingIn ℤ]
    simpa using right_ne_zero_of_mul hpos
  replace hpos : 0 < f k₀ := by simpa [Nat.pos_iff_ne_zero] using left_ne_zero_of_mul hpos
  -- Positivity spreads along the edges of the Dynkin diagram, which joins `αₖ₀` to `αₖ`: if the
  -- coefficient of `αₘ` vanished while that of a neighbour `αₗ` did not, the root would pair
  -- negatively with `αₘ^∨`, against dominance.
  obtain ⟨w⟩ := (b.reachable_nonorthogonalGraph_iff (i := ⟨k₀, hk₀⟩) (j := ⟨k, hk⟩)).mp
    (SimpleGraph.ConnectedComponent.exact (hk₀i.trans hki.symm))
  suffices H : ∀ l m : b.support, 0 < f l →
      (TauCeti.diagramGraph b.cartanMatrix).Adj l m → 0 < f m by
    have hw {u v : b.support} (w : (TauCeti.diagramGraph b.cartanMatrix).Walk u v)
        (hu : 0 < f u) : 0 < f v := by
      induction w with
      | nil => exact hu
      | cons hadj _ ih => exact ih (H _ _ hu hadj)
    exact hw w hpos
  rintro ⟨l, hl⟩ ⟨m, hm⟩ (hfl : 0 < f l) hlm
  obtain ⟨hlm', hlm, -⟩ := TauCeti.diagramGraph_adj.mp hlm
  replace hlm' : l ≠ m := fun h ↦ hlm' (Subtype.ext h)
  by_contra! hfm
  replace hfm : f m = 0 := by simpa using hfm
  -- `αₗ` and `αₘ` are joined in the Dynkin diagram, so their Cartan integer is negative.
  have hneg : P.pairingIn ℤ l m < 0 :=
    lt_of_le_of_ne (b.pairingIn_le_zero_of_ne hlm' hl hm)
      (by simpa [cartanMatrix, cartanMatrixIn_def] using hlm)
  have hsum : P.pairingIn ℤ i m < 0 := by
    rw [pairingIn_eq_sum_of_root_eq_sum hfz, ← Finset.add_sum_erase _ _ hl]
    refine add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg (by exact_mod_cast hfl) hneg)
      (Finset.sum_nonpos fun k hk ↦ ?_)
    obtain ⟨-, hk⟩ := Finset.mem_erase.mp hk
    rcases eq_or_ne k m with rfl | hkm
    · simp [hfm]
    · exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (b.pairingIn_le_zero_of_ne hkm hk hm)
  exact (h m hm).not_gt hsum

/-- **In an irreducible root system, a dominant root has every coefficient positive**: a root
pairing nonnegatively with every simple coroot is a combination of the simple roots with positive
natural coefficients. -/
theorem exists_root_eq_sum_nat_of_pairingIn_nonneg [P.IsReduced] [P.IsIrreducible] {i : ι}
    (h : ∀ k ∈ b.support, 0 ≤ P.pairingIn ℤ i k) :
    ∃ f : ι → ℕ, (∀ k ∈ b.support, 0 < f k) ∧ P.root i = ∑ k ∈ b.support, f k • P.root k :=
  let ⟨f, hf, h⟩ := b.exists_root_eq_sum_nat_componentOf_of_pairingIn_nonneg h
  ⟨f, fun k hk ↦ hf k hk (componentOf_eq_of_isIrreducible _ k), h⟩

/-- **In an irreducible root system, a positive root to which no simple root can be added has
every coefficient positive**: it is a combination of the simple roots with positive natural
coefficients. -/
theorem exists_root_eq_sum_nat_of_forall_root_add_root_notMem [P.IsReduced] [P.IsIrreducible]
    {i : ι} (hi : b.IsPos i) (h : ∀ k ∈ b.support, P.root i + P.root k ∉ range P.root) :
    ∃ f : ι → ℕ, (∀ k ∈ b.support, 0 < f k) ∧ P.root i = ∑ k ∈ b.support, f k • P.root k :=
  b.exists_root_eq_sum_nat_of_pairingIn_nonneg fun _ hk ↦
    b.pairingIn_nonneg_of_forall_root_add_root_notMem hi h hk

/-- **A positive root is a sum of simple roots of its component.** -/
theorem IsPos.root_mem_closure_inter_supp {i : ι} (hi : b.IsPos i) :
    P.root i ∈ AddSubmonoid.closure (P.root '' (b.support ∩ (P.componentOf i).supp)) := by
  refine hi.induction_on_add
    (p := fun i ↦ P.root i ∈ AddSubmonoid.closure (P.root '' (b.support ∩ (P.componentOf i).supp)))
    (fun k hk ↦ AddSubmonoid.subset_closure ⟨k, ⟨hk, rfl⟩, rfl⟩) fun j k m hm hj hk ↦ ?_
  rw [hm, componentOf_eq_left_of_root_eq_add hm]
  exact add_mem hj (AddSubmonoid.subset_closure
    ⟨k, ⟨hk, (componentOf_eq_of_root_eq_add hm).symm⟩, rfl⟩)

section MaximalHeight

variable [P.IsReduced] {i : ι}
  (hi : ∀ k, P.componentOf k = P.componentOf i → b.height k ≤ b.height i)
include hi

/-- The step of `RootPairing.Base.root_sub_root_mem_closure_of_forall_height_le` for a positive root
to which no simple root can be added. -/
private lemma root_sub_root_mem_closure_of_forall_root_add_root_notMem {j : ι}
    (hij : P.componentOf j = P.componentOf i) (hj : b.IsPos j)
    (h : ∀ k ∈ b.support, P.root j + P.root k ∉ range P.root) : P.root i - P.root j ∈
      AddSubmonoid.closure (P.root '' (b.support ∩ (P.componentOf i).supp)) := by
  -- The coefficients of `αⱼ` on the component are positive and `αᵢ` is dominant and not orthogonal
  -- to every simple root, so `αⱼ` and `αᵢ` pair positively, and `αᵢ - αⱼ` is a root of nonnegative
  -- height.
  classical
  rcases eq_or_ne i j with rfl | hne
  · simp
  have hipos : b.IsPos i :=
    b.isPos_of_height_reflectionPerm_self_le (hi _ (componentOf_reflectionPerm i i))
  have hidom : ∀ k ∈ b.support, 0 ≤ P.pairingIn ℤ i k := fun k hk ↦
    b.pairingIn_nonneg_of_forall_root_add_root_notMem hipos (fun l hl ⟨m, hm⟩ ↦ by
      have := hi m (componentOf_eq_left_of_root_eq_add hm)
      rw [b.height_add hm, height_one_of_mem_support hl] at this
      omega) hk
  obtain ⟨d, hd, hdj⟩ := b.exists_root_eq_sum_nat_componentOf_of_pairingIn_nonneg fun k hk ↦
    b.pairingIn_nonneg_of_forall_root_add_root_notMem hj h hk
  obtain ⟨k₀, hk₀, hpos⟩ := hipos.exists_mem_support_pos_pairingIn
  have hk₀i : P.componentOf k₀ = P.componentOf i := componentOf_eq_of_pairing_ne_zero <| by
    rw [← P.algebraMap_pairingIn ℤ]
    simpa using hpos.ne'
  -- the simple roots pair nonnegatively with `αᵢ^∨`, and `αₖ₀` strictly so
  have hnonneg : ∀ k ∈ b.support, 0 ≤ P.pairingIn ℤ k i := fun k hk ↦ by
    simpa using (P.pairingIn_lt_zero_iff ℤ (i := k) (j := i)).not.mpr (hidom k hk).not_gt
  have hji : 0 < P.pairingIn ℤ j i := by
    rw [pairingIn_eq_sum_of_root_eq_sum (f := fun k ↦ (d k : ℤ)) (by simpa using hdj),
      ← Finset.add_sum_erase _ _ hk₀]
    exact add_pos_of_pos_of_nonneg
      (mul_pos (by exact_mod_cast hd k₀ hk₀ (hk₀i.trans hij.symm)) hpos)
      (Finset.sum_nonneg fun k hk ↦
        mul_nonneg (by positivity) (hnonneg k (Finset.mem_of_mem_erase hk)))
  obtain ⟨m, hm⟩ := P.root_sub_root_mem_of_pairingIn_pos ((P.zero_lt_pairingIn_iff' ℤ).mp hji) hne
  have hmpos : b.IsPos m := b.isPos_iff'.mpr (by rw [b.height_sub hm]; linarith [hi j hij])
  have hmi := componentOf_eq_left_of_root_eq_add (sub_eq_iff_eq_add.mp hm.symm)
  rw [← hm, hmi]
  exact hmpos.root_mem_closure_inter_supp

/-- **A root of maximal height in its irreducible component lies above every root of that
component**, and the difference is a sum of simple roots of the component. -/
theorem root_sub_root_mem_closure_of_forall_height_le {j : ι}
    (hj : P.componentOf j = P.componentOf i) : P.root i - P.root j ∈
      AddSubmonoid.closure (P.root '' (b.support ∩ (P.componentOf i).supp)) := by
  rcases IsPos.or_neg b j with hjpos | hjneg
  swap
  · -- a negative root: `αᵢ - αⱼ = αᵢ + (-αⱼ)` is a sum of two positive roots
    let := P.indexNeg
    have hipos : b.IsPos i :=
      b.isPos_of_height_reflectionPerm_self_le (hi _ (componentOf_reflectionPerm i i))
    have h := hjneg.root_mem_closure_inter_supp
    rw [indexNeg_neg, componentOf_reflectionPerm, hj] at h
    rw [sub_eq_add_neg, show -P.root j = P.root (P.reflectionPerm j j) by simp]
    exact add_mem hipos.root_mem_closure_inter_supp h
  -- a positive root: climb by simple roots, by induction on the height gap to `αᵢ`
  induction hn : (b.height i - b.height j).toNat using Nat.strong_induction_on generalizing j with
  | _ n ih =>
  by_cases hadd : ∃ k ∈ b.support, P.root j + P.root k ∈ range P.root
  swap
  · exact b.root_sub_root_mem_closure_of_forall_root_add_root_notMem hi hj hjpos
      fun k hk hmem ↦ hadd ⟨k, hk, hmem⟩
  obtain ⟨k, hk, m, hm⟩ := hadd
  have hmi := (componentOf_eq_left_of_root_eq_add hm).trans hj
  have hmj : b.height m = b.height j + 1 := by
    rw [b.height_add hm, height_one_of_mem_support hk]
  have hmle := hi m hmi
  rw [show P.root i - P.root j = (P.root i - P.root m) + P.root k by rw [hm]; abel]
  exact add_mem (ih _ (by omega) hmi (hjpos.add (b.isPos_of_mem_support hk) hm) rfl)
    (AddSubmonoid.subset_closure ⟨k, ⟨hk, (componentOf_eq_of_root_eq_add hm).symm.trans hj⟩, rfl⟩)

end MaximalHeight

variable [Nonempty ι]

/-- **The highest root is dominant**: it pairs nonnegatively with every simple coroot. -/
theorem pairingIn_highestRoot_nonneg {k : ι} (hk : k ∈ b.support) :
    0 ≤ P.pairingIn ℤ b.highestRoot k :=
  b.pairingIn_nonneg_of_forall_root_add_root_notMem b.isPos_highestRoot
    (fun _ ↦ b.root_highestRoot_add_root_notMem) hk

/-- **A positive root pairs nonnegatively with the coroot of the highest root**,
`0 ≤ ⟨α, θ^∨⟩`: if the pairing were negative, `α + θ` would be a root higher than `θ`. -/
theorem pairingIn_highestRoot_right_nonneg {j : ι} (hj : b.IsPos j) :
    0 ≤ P.pairingIn ℤ j b.highestRoot := by
  by_contra! hneg
  obtain ⟨k, hk⟩ := P.root_add_root_mem_of_pairingIn_neg hneg (b.root_ne_neg_root_highestRoot hj)
  have h := b.height_le_height_highestRoot k
  rw [b.height_add hk] at h
  rw [isPos_iff] at hj
  omega

variable [P.IsReduced] [P.IsIrreducible]

/-- **The coefficients of the highest root in the simple roots are all positive.** -/
theorem exists_root_highestRoot_eq_sum_nat :
    ∃ f : ι → ℕ, (∀ k ∈ b.support, 0 < f k) ∧
      P.root b.highestRoot = ∑ k ∈ b.support, f k • P.root k :=
  b.exists_root_eq_sum_nat_of_forall_root_add_root_notMem b.isPos_highestRoot
    fun _ ↦ b.root_highestRoot_add_root_notMem

/-- **Every root lies below the highest root**: for every root `α`, `θ - α` is a nonnegative
integer combination of the simple roots. -/
theorem root_highestRoot_sub_mem_posRootCone (j : ι) :
    P.root b.highestRoot - P.root j ∈ TauCeti.posRootCone P b :=
  TauCeti.posRootCone_def P b ▸ AddSubmonoid.closure_mono (image_mono inter_subset_left)
    (b.root_sub_root_mem_closure_of_forall_height_le (fun k _ ↦ b.height_le_height_highestRoot k)
      (componentOf_eq_of_isIrreducible _ j))

/-- **The highest root is the only root lying above every root.** -/
theorem forall_root_sub_mem_posRootCone_iff {i : ι} :
    (∀ j, P.root i - P.root j ∈ TauCeti.posRootCone P b) ↔ i = b.highestRoot := by
  refine ⟨fun hi ↦ P.root.injective ?_, fun h ↦ h ▸ b.root_highestRoot_sub_mem_posRootCone⟩
  refine sub_eq_zero.mp (TauCeti.eq_zero_of_add_eq_zero_of_mem_posRootCone P b
    (hi b.highestRoot) (b.root_highestRoot_sub_mem_posRootCone i) ?_)
  abel

/-- **Every root other than the highest root has strictly smaller height.** -/
theorem height_lt_height_highestRoot {j : ι} (hj : j ≠ b.highestRoot) :
    b.height j < b.height b.highestRoot := by
  refine (b.height_le_height_highestRoot j).lt_of_ne fun h ↦ hj (P.root.injective ?_)
  refine (sub_eq_zero.mp (TauCeti.eq_zero_of_mem_posRootCone_of_heightLinearMap_eq_zero P b
    (b.root_highestRoot_sub_mem_posRootCone j) ?_)).symm
  simp [h]

/-- **An automorphism permuting the simple roots fixes the highest root**: it preserves heights,
and `θ` is the only root of maximal height. -/
theorem indexEquiv_highestRoot (u : P.Aut)
    (hu : ∀ j ∈ b.support, u.indexEquiv j ∈ b.support) :
    u.indexEquiv b.highestRoot = b.highestRoot := by
  by_contra h
  exact (b.height_lt_height_highestRoot h).ne (b.height_indexEquiv hu _)

/-- **Every root other than the negative of the highest root has height strictly greater than
`-ht(θ)`.** -/
theorem neg_height_highestRoot_lt_height {j : ι}
    (hj : j ≠ P.reflectionPerm b.highestRoot b.highestRoot) :
    -b.height b.highestRoot < b.height j := by
  let := P.indexNeg
  have h := b.height_lt_height_highestRoot (j := -j) fun h ↦ hj (neg_eq_iff_eq_neg.mp h)
  rw [height_reflectionPerm_self] at h
  omega

variable {b} in
/-- **The highest root takes the largest value of all roots** at a point where every simple root
is nonnegative, since `θ - α` is a nonnegative combination of the simple roots for every root
`α`. -/
theorem _root_.RootPairing.root'_le_root'_highestRoot [Preorder R] [IsOrderedAddMonoid R]
    {x : N} (hx : ∀ i ∈ b.support, 0 ≤ P.root' i x) (j : ι) :
    P.root' j x ≤ P.root' b.highestRoot x := by
  have h := RootPairing.toLinearMap_apply_nonneg_of_mem_posRootCone hx
    (b.root_highestRoot_sub_mem_posRootCone j)
  rwa [map_sub, LinearMap.sub_apply, sub_nonneg] at h

/-- **The symmetrized highest-root bound**: if `ψ` sends each root `β` to `d_β β^∨` and the `dᵢ`
of the simple roots are nonnegative, then at a weight `y` where every simple coroot is
nonnegative, `d_β ⟨y, β^∨⟩ ≤ d_θ ⟨y, θ^∨⟩` for every root `β`, since `θ - β` is a natural
combination of the simple roots. -/
theorem mul_coroot'_le_mul_coroot'_highestRoot [PartialOrder R] [IsOrderedRing R] {d : ι → R}
    {ψ : M →ₗ[R] N} (hψ : ∀ i, ψ (P.root i) = d i • P.coroot i)
    (hd : ∀ i ∈ b.support, 0 ≤ d i) {y : M} (hy : ∀ i ∈ b.support, 0 ≤ P.coroot' i y) (j : ι) :
    d j * P.coroot' j y ≤ d b.highestRoot * P.coroot' b.highestRoot y := by
  -- `g = ⟨y, ψ ·⟩` takes the value `d_β ⟨y, β^∨⟩` at `β` and is nonnegative on the simple roots
  let g : M →ₗ[R] R := (P.toLinearMap y).comp ψ
  have hg : ∀ i, g (P.root i) = d i * P.coroot' i y := fun i ↦ by simp [g, hψ, coroot']
  obtain ⟨f, hf⟩ := (TauCeti.mem_posRootCone P b).mp (b.root_highestRoot_sub_mem_posRootCone j)
  have hnn : 0 ≤ g (P.root b.highestRoot - P.root j) := by
    rw [hf, map_sum]
    refine Finset.sum_nonneg fun i hi ↦ ?_
    rw [map_nsmul, hg]
    exact nsmul_nonneg (mul_nonneg (hd i hi) (hy i hi)) _
  rwa [map_sub, hg, hg, sub_nonneg] at hnn

variable {b} in
/-- **The coroot of the highest root dominates the simple coroots** at a weight where every simple
coroot is nonnegative: `θ^∨` is a dominant root of the flipped pairing, so every simple coroot
occurs in it with a positive coefficient. -/
theorem coroot'_le_coroot'_highestRoot [Preorder R] [IsOrderedAddMonoid R] {y : M}
    (hy : ∀ i ∈ b.support, 0 ≤ P.coroot' i y) {k : ι} (hk : k ∈ b.support) :
    P.coroot' k y ≤ P.coroot' b.highestRoot y := by
  have := P.flip_isReduced
  obtain ⟨f, hf, hθ⟩ := b.flip.exists_root_eq_sum_nat_of_pairingIn_nonneg fun j hj ↦ by
    rw [pairingIn_flip]
    exact b.pairingIn_highestRoot_right_nonneg
      (b.isPos_of_mem_support (by rwa [flip_support] at hj))
  simp only [flip_root, flip_support] at hf hθ
  calc P.coroot' k y = 1 • P.coroot' k y := (one_nsmul _).symm
    _ ≤ f k • P.coroot' k y := nsmul_le_nsmul_left (hy k hk) (hf k hk)
    _ ≤ ∑ j ∈ b.support, f j • P.coroot' j y :=
      Finset.single_le_sum (fun j hj ↦ nsmul_nonneg (hy j hj) _) hk
    _ = P.coroot' b.highestRoot y := by
      simp only [coroot', LinearMap.flip_apply]
      rw [hθ, map_sum]
      simp only [map_nsmul]

/-- **The highest root is long**: for every root-positive form, no root is longer than the
highest root. -/
theorem rootLength_le_rootLength_highestRoot {S : Type*} [CommRing S] [LinearOrder S]
    [IsStrictOrderedRing S] [Algebra S R] [FaithfulSMul S R] [Module S M] [IsScalarTower S R M]
    [P.IsValuedIn S] (B : P.RootPositiveForm S) (j : ι) :
    B.rootLength j ≤ B.rootLength b.highestRoot := by
  -- A longest root `β` of greatest height among the longest roots is dominant, since reflecting
  -- it in a simple root it pairs negatively with would give a root of the same length and greater
  -- height. Writing `θ - β = ∑ cₖ αₖ` with `cₖ ≥ 0`, the difference `2 (|θ|² - |β|²)` is
  -- `∑ cₖ (⟨θ, αₖ^∨⟩ + ⟨β, αₖ^∨⟩) |αₖ|²`, which is nonnegative because both roots are dominant.
  set θ := b.highestRoot
  obtain ⟨i₀, hi₀⟩ := Finite.exists_max B.rootLength
  set T := {i | ∀ j, B.rootLength j ≤ B.rootLength i}
  obtain ⟨β, hβT, hβ⟩ := Set.exists_max_image T b.height T.toFinite ⟨i₀, hi₀⟩
  refine (hβT j).trans ?_
  have hdom : ∀ k ∈ b.support, 0 ≤ P.pairingIn ℤ β k := fun k hk ↦ by
    by_contra! hneg
    have := hβ (P.reflectionPerm k β) fun j ↦ by simpa using hβT j
    rw [b.height_reflectionPerm_of_mem_support hk] at this
    omega
  obtain ⟨c, hc⟩ := (TauCeti.mem_posRootCone P b).mp (b.root_highestRoot_sub_mem_posRootCone β)
  have hp (i k : ι) : ((P.pairingIn ℤ i k : ℤ) : R) = P.pairing i k := by
    rw [← P.algebraMap_pairingIn ℤ]; simp
  have key : 2 * B.rootLength θ - 2 * B.rootLength β = ∑ k ∈ b.support,
      ((c k : S) * ((P.pairingIn ℤ θ k + P.pairingIn ℤ β k : ℤ) : S)) * B.rootLength k := by
    apply FaithfulSMul.algebraMap_injective S R
    have hsymm := B.symm.eq (P.root θ) (P.root β)
    simp only [map_sub, map_mul, map_sum, map_add, map_natCast, map_intCast, map_ofNat,
      B.algebraMap_rootLength, Int.cast_add, hp]
    simp only [mul_assoc, add_mul, ← B.two_mul_apply_root_root]
    calc 2 * B.form (P.root θ) (P.root θ) - 2 * B.form (P.root β) (P.root β)
        = 2 * B.form (P.root θ) (P.root θ - P.root β)
          + 2 * B.form (P.root β) (P.root θ - P.root β) := by
          simp only [map_sub]; rw [RingHom.id_apply] at hsymm; rw [hsymm]; ring
      _ = _ := by
          rw [hc]
          simp only [map_sum, map_nsmul, nsmul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          ring
  have hnonneg : 0 ≤ 2 * B.rootLength θ - 2 * B.rootLength β := by
    rw [key]
    refine Finset.sum_nonneg fun k hk ↦ mul_nonneg (mul_nonneg (by positivity) ?_)
      (B.rootLength_pos k).le
    exact_mod_cast add_nonneg (b.pairingIn_highestRoot_nonneg hk) (hdom k hk)
  linarith

/-- **A root other than `±θ` pairs with the coroot of the highest root to `-1`, `0` or `1`**,
because the highest root is long. -/
theorem pairingIn_highestRoot_right_mem {j : ι} (h : P.root j ≠ P.root b.highestRoot)
    (h' : P.root j ≠ -P.root b.highestRoot) :
    P.pairingIn ℤ j b.highestRoot ∈ ({-1, 0, 1} : Set ℤ) := by
  have := Fintype.ofFinite ι
  by_contra hmem
  exact ((P.posRootForm ℤ).rootLength_lt_of_pairingIn_notMem h h' hmem).not_ge
    (b.rootLength_le_rootLength_highestRoot (P.posRootForm ℤ) j)

/-- **A positive root other than `θ` pairs with the coroot of the highest root to `0` or `1`.** -/
theorem pairingIn_highestRoot_right_eq_zero_or_eq_one {j : ι} (hj : b.IsPos j)
    (hne : j ≠ b.highestRoot) :
    P.pairingIn ℤ j b.highestRoot = 0 ∨ P.pairingIn ℤ j b.highestRoot = 1 := by
  have h0 := b.pairingIn_highestRoot_right_nonneg hj
  have h1 := b.pairingIn_highestRoot_right_mem (P.root.injective.ne hne)
    (b.root_ne_neg_root_highestRoot hj)
  simp only [mem_insert_iff, mem_singleton_iff] at h1
  omega

end RootPairing.Base
