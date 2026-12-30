/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Chamber
public import TauCeti.LinearAlgebra.RootSystem.CoweightLattice
public import TauCeti.LinearAlgebra.RootSystem.Coxeter.Presentation
public import TauCeti.LinearAlgebra.RootSystem.Dominance
public import TauCeti.LinearAlgebra.RootSystem.Inversions.StrongExchange
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Numerator
import TauCeti.LinearAlgebra.RootSystem.Flip
import TauCeti.LinearAlgebra.RootSystem.Indivisible

/-!
# The Weyl orbit and the Weyl numerator of a dominant integral weight

A weight `λ` of a root pairing is *dominant integral* for a base `b` when every simple coroot
takes a natural value on it. This file proves, **without any order on the coefficient ring**, the
two facts about such a weight that the Weyl character formula needs about the Weyl numerator
`N(λ) = ∑_{w ∈ W} sgn(w) e^{w ⬝ λ}`: its dot orbit lies below `λ` in the positive root cone, and
it is free, so that `N(λ)` has coefficient `1` at `λ` and coefficient `0` at every other dominant
integral weight.

Both facts are already available over a linearly ordered ring, where the dominant weights form a
chamber: `TauCeti.eq_one_of_smul_eq_self_of_mem_openDominantChamber` is the freeness and
`TauCeti.dotAction_eq_dotAction_iff_of_mem_dominantChamber` its dot form. The Weyl character
formula, however, is an identity about a Lie module over an algebraically closed field, which
carries no linear order making it a strictly ordered ring, so the chamber statements do not apply
to it. As in `TauCeti/LinearAlgebra/RootSystem/Weyl/IntegralDetermination.lean`, the fundamental
domain is therefore described arithmetically: `λ` is dominant integral when `⟨λ, αᵢ^∨⟩ ∈ ℕ` for
every simple root `αᵢ`.

## The arguments

Both go through the inversion set `TauCeti.inversions` of a Weyl-group element, whose cardinality
is its Coxeter length, rather than through chambers.

* *Freeness.* A weight `x` with `⟨x, αᵢ^∨⟩ ∈ 1 + ℕ` at every simple root takes a value in `1 + ℕ`
  at every positive coroot, because a positive coroot is a nonnegative integer combination of the
  simple ones with at least one nonzero coefficient. If `w • x = x` and `w ≠ 1`, then `w` inverts
  some simple root `αᵢ` (`TauCeti.exists_mem_support_mem_inversions_of_ne_one`), and
  `⟨x, (w αᵢ)^∨⟩ = ⟨w x, (w αᵢ)^∨⟩ = ⟨x, αᵢ^∨⟩` exhibits the same element of `R` as a member of
  `1 + ℕ` and as the negative of one, which characteristic zero forbids.
* *The orbit lies below.* Induction on the number of inversions of `w`. If `w ≠ 1`, pick a simple
  inversion `αᵢ` and set `v = w sᵢ`, which has fewer inversions, so that `x - v x` lies in the
  cone by induction. Then `x - w x = (x - v x) + ⟨x, αᵢ^∨⟩ · v αᵢ`, and `v αᵢ` is a positive root
  because `sᵢ` lengthens `v`.

The dot-action versions follow by applying these to the `ρ`-shift `x = λ + ρ`, which satisfies
`⟨x, αᵢ^∨⟩ = ⟨λ, αᵢ^∨⟩ + 1` by `TauCeti.coroot'_weylVector`.

## Main results

* `TauCeti.eq_one_of_smul_eq_self_of_forall_coroot'_eq_natCast_add_one` and
  `TauCeti.eq_one_of_forall_coroot'_smul_eq_natCast_of_forall_coroot'_eq_natCast_add_one`:
  **the Weyl group acts freely on the strictly dominant integral weights**, and no nontrivial
  Weyl-group element carries a strictly dominant integral weight even to a weakly dominant integral
  weight; `TauCeti.dotAction_injective_of_dominantIntegral` is the dot-action form at a dominant
  integral weight.
* `TauCeti.sub_weylGroup_smul_mem_posRootCone_of_dominantIntegral` and
  `TauCeti.weylGroup_smul_eq_self_of_dominantIntegral`: **the Weyl orbit of a dominant integral
  weight lies below it in the positive root cone**, so a dominant integral weight is the unique
  dominant integral weight in its Weyl orbit;
  `RootPairing.rootLE_weylGroup_smul_of_mem_dominantChamber_of_mem_coweightLattice` is the first
  statement for the dominant chamber of an ordered coefficient ring, and
  `RootPairing.rootLE_weylGroup_smul_of_mem_dominantChamber` its case for a root datum over `ℤ`,
  where every weight is integral;
  `TauCeti.sub_dotAction_mem_posRootCone_of_dominantIntegral` and
  `TauCeti.dotAction_eq_self_of_dominantIntegral` are the dot-action forms.
* `TauCeti.exists_coroot'_dotAction_add_weylVector_eq_of_dominantIntegral`: if `β` is a positive
  root that `v⁻¹` makes negative, the coroot of `β` takes a natural value on `(s_β v) ⬝ λ + ρ`, the
  natural number behind the Verma embeddings along the Bruhat order;
  `TauCeti.exists_coroot'_dotAction_add_weylVector_eq_of_bruhatStep` restates it for a step
  `u → s_β u` of the Bruhat order: the coroot of `β` takes a natural value on `u ⬝ λ + ρ`.
* `TauCeti.coeff_weylNumerator_self_of_dominantIntegral`: **`N(λ)` has coefficient `1` at `λ`**,
  and `TauCeti.coeff_weylNumerator_eq_zero_of_dominantIntegral_of_ne`: **coefficient `0` at every
  other dominant integral weight**, with
  `TauCeti.sub_mem_posRootCone_of_coeff_weylNumerator_ne_zero` placing the whole support below
  `λ`.

## References

These facts about the Weyl numerator match the corresponding facts about `ch M · Δ` and together
yield the Weyl character formula.

* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, GTM 9, §10.3 and
  §13.2 for the two arguments, and Ch. VI, §24 for their use.
-/

public section

namespace TauCeti

universe u v w x

variable {ι : Type u} {R : Type v} {M : Type w} {N : Type x}
  [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {P : _root_.RootPairing ι R M N} [Finite ι] [CharZero R] [IsDomain R]
  [P.IsCrystallographic] [P.IsReduced] {b : P.Base} {lam x : M}

/-! ### Freeness on the strictly dominant integral weights -/

section Free

variable [P.flip.IsReduced]

/-- **Strict dominance extends from the simple coroots to all the positive ones.** A weight taking
a value in `1 + ℕ` on every simple coroot takes a value in `1 + ℕ` on the coroot of every positive
root, because such a coroot is a nonnegative integer combination of the simple coroots
(`TauCeti.exists_coroot'_eq_sum_nat_of_mem_posRoots`) in which some coefficient is nonzero. -/
theorem exists_coroot'_eq_natCast_add_one_of_mem_posRoots
    (hx : ∀ i ∈ b.support, ∃ n : ℕ, P.coroot' i x = (n : R) + 1)
    {j : ι} (hj : j ∈ posRoots P b) : ∃ n : ℕ, P.coroot' j x = (n : R) + 1 := by
  classical
  obtain ⟨f, ⟨k, hk, hfk⟩, hsum⟩ := exists_coroot'_eq_sum_nat_of_mem_posRoots P b hj
  choose! g hg using hx
  set S : ℕ := ∑ i ∈ b.support, f i * (g i + 1) with hS
  have hcast : P.coroot' j x = (S : R) := by
    rw [hsum, LinearMap.sum_apply, hS]
    simp only [LinearMap.smul_apply, smul_eq_mul]
    push_cast
    exact Finset.sum_congr rfl fun i hi ↦ by rw [hg i hi]
  have hone : 1 ≤ S := by
    have hle : f k * (g k + 1) ≤ S :=
      Finset.single_le_sum (f := fun i ↦ f i * (g i + 1)) (fun _ _ ↦ Nat.zero_le _) hk
    exact le_trans (Nat.one_le_iff_ne_zero.mpr
      (Nat.mul_ne_zero hfk (Nat.succ_ne_zero (g k)))) hle
  refine ⟨S - 1, ?_⟩
  rw [hcast, Nat.cast_sub hone]
  push_cast
  ring

/-- **The Weyl group acts freely on the strictly dominant integral weights.** If every simple
coroot takes a value in `1 + ℕ` on `x`, then only the identity fixes `x`.

An element other than the identity inverts some simple root `αᵢ`
(`TauCeti.exists_mem_support_mem_inversions_of_ne_one`), and a weight fixed by it would take the
same value on `αᵢ^∨` and on the coroot of the negative root `w αᵢ`; the first value lies in
`1 + ℕ` and the second is the negative of such a value, which is impossible in characteristic
zero. -/
theorem eq_one_of_smul_eq_self_of_forall_coroot'_eq_natCast_add_one {w : P.weylGroup}
    (hx : ∀ i ∈ b.support, ∃ n : ℕ, P.coroot' i x = (n : R) + 1) (hw : w • x = x) : w = 1 := by
  by_contra hne
  obtain ⟨i, hi, hmem⟩ := exists_mem_support_mem_inversions_of_ne_one P b hne
  obtain ⟨-, hneg⟩ := (mem_inversions P b w i).mp hmem
  obtain ⟨n, hn⟩ := hx i hi
  -- the value of `x` on the image coroot is its value on `αᵢ^∨`
  have hjx : P.coroot' (P.weylGroupToPerm w i) x = (n : R) + 1 := by
    have h := _root_.RootPairing.coroot'_weylGroupToPerm_smul P w i x
    rw [hw, hn] at h
    exact h
  -- but the image is a negative root, so that value is the negative of one in `1 + ℕ`
  obtain ⟨m, hm⟩ := exists_coroot'_eq_natCast_add_one_of_mem_posRoots hx
    ((reflectionPerm_self_mem_posRoots_iff_mem_negRoots P b _).mpr
      ((mem_negRoots P b _).mpr hneg))
  rw [_root_.RootPairing.coroot'_reflectionPerm_self, LinearMap.neg_apply, hjx] at hm
  have : ((n + m + 2 : ℕ) : R) = 0 := by push_cast; linear_combination -hm
  simp only [Nat.cast_eq_zero] at this
  omega

end Free

/-! ### The Weyl orbit of a dominant integral weight -/

/-- **The Weyl orbit of a dominant integral weight lies below it in the positive root cone.**

The induction is along ascents (`RootPairing.weylGroup_induction_on_mul_ofIdx`): if the simple
reflection `sᵢ` lengthens `v`, so that `v αᵢ` is a positive root, the reflection formula gives
`x - v sᵢ x = (x - v x) + ⟨x, αᵢ^∨⟩ · v αᵢ`. -/
theorem sub_weylGroup_smul_mem_posRootCone_of_dominantIntegral
    (hx : ∀ i ∈ b.support, ∃ n : ℕ, P.coroot' i x = (n : R)) (w : P.weylGroup) :
    x - w • x ∈ posRootCone P b := by
  induction w using P.weylGroup_induction_on_mul_ofIdx b with
  | one => simp
  | mul_ofIdx v i hi hvpos ih =>
    obtain ⟨m, hm⟩ := hx i hi
    -- the reflection formula, with the coefficient read as a natural multiple
    rw [_root_.RootPairing.sub_mul_ofIdx_smul, hm, Nat.cast_smul_eq_nsmul]
    exact add_mem ih
      (nsmul_mem (root_mem_posRootCone_of_mem_posRoots P b ((mem_posRoots P b _).mpr hvpos)) m)

section Ordered

variable {R : Type v} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] [Module R M]
  [Module R N] {P : _root_.RootPairing ι R M N} [P.IsCrystallographic] [P.IsReduced]

open _root_.RootPairing in
/-- **A dominant integral weight dominates its Weyl orbit**: if `x` is dominant and every coroot
takes an integer value on it, then `w • x ≤ x` for every `w` in the Weyl group. -/
theorem _root_.RootPairing.rootLE_weylGroup_smul_of_mem_dominantChamber_of_mem_coweightLattice
    (b : P.Base) {x : M} (hx : x ∈ dominantChamber P b) (hint : x ∈ P.flip.coweightLattice)
    (w : P.weylGroup) :
    P.rootLE b (w • x) x := by
  rw [rootLE_iff_sub_mem_posRootCone]
  refine sub_weylGroup_smul_mem_posRootCone_of_dominantIntegral (fun i hi ↦ ?_) w
  obtain ⟨z, hz⟩ := P.flip.mem_coweightLattice.mp hint i
  rw [flip_root'] at hz
  have h0 := (mem_dominantChamber P b x).mp hx i hi
  rw [hz, Int.cast_nonneg_iff] at h0
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h0
  exact ⟨n, by simpa using hz⟩

end Ordered

open _root_.RootPairing in
/-- **A dominant weight of a root datum dominates its Weyl orbit**: for a finite root pairing
over `ℤ` with a base, where every coroot takes integer values on every weight, if `x` is dominant,
then `w • x ≤ x` for every `w` in the Weyl group. -/
theorem _root_.RootPairing.rootLE_weylGroup_smul_of_mem_dominantChamber
    (P : _root_.RootPairing ι ℤ M N) (b : P.Base) {x : M}
    (hx : x ∈ dominantChamber P b) (w : P.weylGroup) : P.rootLE b (w • x) x := by
  have := b.isReduced
  exact rootLE_weylGroup_smul_of_mem_dominantChamber_of_mem_coweightLattice b hx
    (P.flip.mem_coweightLattice.mpr fun _ ↦ ⟨_, rfl⟩) w

/-- **A dominant integral weight is the only dominant integral weight in its Weyl orbit**: if both
`x` and `w • x` take natural values on every simple coroot, then `w • x = x`, because each lies
below the other in the pointed positive root cone. -/
theorem weylGroup_smul_eq_self_of_dominantIntegral {w : P.weylGroup}
    (hx : ∀ i ∈ b.support, ∃ n : ℕ, P.coroot' i x = (n : R))
    (hwx : ∀ i ∈ b.support, ∃ n : ℕ, P.coroot' i (w • x) = (n : R)) :
    w • x = x := by
  have hdown : x - w • x ∈ posRootCone P b :=
    sub_weylGroup_smul_mem_posRootCone_of_dominantIntegral hx w
  have hup : w • x - x ∈ posRootCone P b := by
    simpa only [inv_smul_smul] using
      sub_weylGroup_smul_mem_posRootCone_of_dominantIntegral hwx w⁻¹
  exact sub_eq_zero.mp (eq_zero_of_add_eq_zero_of_mem_posRootCone P b hup hdown (by abel))

/-- **No nontrivial Weyl-group element carries a strictly dominant integral weight to a dominant
integral weight**: if every simple coroot takes a value in `1 + ℕ` on `x` and a value in `ℕ` on
`w • x`, then `w = 1`.

Even a weak dominance condition on the image `w • x` suffices: `x` itself is dominant integral, so
`TauCeti.weylGroup_smul_eq_self_of_dominantIntegral` forces `w • x = x`, and freeness on strictly
dominant integral weights (`TauCeti.eq_one_of_smul_eq_self_of_forall_coroot'_eq_natCast_add_one`)
then forces `w = 1`. -/
theorem eq_one_of_forall_coroot'_smul_eq_natCast_of_forall_coroot'_eq_natCast_add_one
    {w : P.weylGroup}
    (hx : ∀ i ∈ b.support, ∃ n : ℕ, P.coroot' i x = (n : R) + 1)
    (hwx : ∀ i ∈ b.support, ∃ n : ℕ, P.coroot' i (w • x) = (n : R)) :
    w = 1 := by
  have := P.flip_isReduced
  have hx' : ∀ i ∈ b.support, ∃ n : ℕ, P.coroot' i x = (n : R) := fun i hi ↦ by
    obtain ⟨n, hn⟩ := hx i hi
    exact ⟨n + 1, by rw [hn]; push_cast; ring⟩
  exact eq_one_of_smul_eq_self_of_forall_coroot'_eq_natCast_add_one hx
    (weylGroup_smul_eq_self_of_dominantIntegral hx' hwx)

/-! ### The dot action -/

section DotAction

variable [Invertible (2 : R)]

/-- The `ρ`-shift of a dominant integral weight is strictly dominant integral, since `ρ` pairs to
`1` with every simple coroot (`TauCeti.coroot'_weylVector`). -/
private theorem forall_coroot'_add_weylVector_eq_natCast_add_one
    (hlam : ∀ i ∈ b.support, ∃ n : ℕ, P.coroot' i lam = (n : R)) (i : ι) (hi : i ∈ b.support) :
    ∃ n : ℕ, P.coroot' i (lam + weylVector P b) = (n : R) + 1 := by
  obtain ⟨n, hn⟩ := hlam i hi
  exact ⟨n, by rw [coroot'_add_weylVector P b hi, hn]⟩

/-- **The dot orbit of a dominant integral weight lies below it in the positive root cone**: the
dot orbit of `λ` is the `ρ`-shift of the linear orbit of `λ + ρ`, which is dominant integral. -/
theorem sub_dotAction_mem_posRootCone_of_dominantIntegral
    (hlam : ∀ i ∈ b.support, ∃ n : ℕ, P.coroot' i lam = (n : R)) (w : P.weylGroup) :
    lam - dotAction P b w lam ∈ posRootCone P b := by
  have hshift : ∀ i ∈ b.support, ∃ n : ℕ, P.coroot' i (lam + weylVector P b) = (n : R) := by
    intro i hi
    obtain ⟨n, hn⟩ := forall_coroot'_add_weylVector_eq_natCast_add_one hlam i hi
    exact ⟨n + 1, by rw [hn]; push_cast; ring⟩
  have h := sub_weylGroup_smul_mem_posRootCone_of_dominantIntegral hshift w
  rwa [← dotAction_add_weylVector P b w lam, add_sub_add_right_eq_sub] at h

/-- **A dominant integral weight is the only dominant integral weight in its dot orbit**: if both
`λ` and `w ⬝ λ` take natural values on every simple coroot, then `w ⬝ λ = λ`, because each lies
below the other in the pointed positive root cone. -/
theorem dotAction_eq_self_of_dominantIntegral {w : P.weylGroup}
    (hlam : ∀ i ∈ b.support, ∃ n : ℕ, P.coroot' i lam = (n : R))
    (hwlam : ∀ i ∈ b.support, ∃ n : ℕ, P.coroot' i (dotAction P b w lam) = (n : R)) :
    dotAction P b w lam = lam := by
  have hdown := sub_dotAction_mem_posRootCone_of_dominantIntegral hlam w
  have hup : dotAction P b w lam - lam ∈ posRootCone P b := by
    simpa only [dotAction_inv_dotAction] using
      sub_dotAction_mem_posRootCone_of_dominantIntegral hwlam w⁻¹
  exact sub_eq_zero.mp (eq_zero_of_add_eq_zero_of_mem_posRootCone P b hup hdown (by abel))

variable [P.flip.IsReduced]

/-- **The dot action is free at a dominant integral weight**: no two Weyl-group elements carry `λ`
to the same place, because the `ρ`-shift `λ + ρ` is strictly dominant integral. -/
theorem dotAction_injective_of_dominantIntegral
    (hlam : ∀ i ∈ b.support, ∃ n : ℕ, P.coroot' i lam = (n : R)) :
    Function.Injective fun w : P.weylGroup ↦ dotAction P b w lam := by
  intro v w hvw
  -- Expose the applications hidden by the lambda in `Function.Injective` before rewriting.
  have hdot : dotAction P b v lam = dotAction P b w lam := hvw
  have hshift : v • (lam + weylVector P b) = w • (lam + weylVector P b) := by
    rw [← dotAction_add_weylVector P b v lam, ← dotAction_add_weylVector P b w lam,
      hdot]
  have hfix : (w⁻¹ * v) • (lam + weylVector P b) = lam + weylVector P b := by
    rw [mul_smul, hshift, inv_smul_smul]
  have hone := eq_one_of_smul_eq_self_of_forall_coroot'_eq_natCast_add_one
    (forall_coroot'_add_weylVector_eq_natCast_add_one hlam) hfix
  rw [inv_mul_eq_one] at hone
  exact hone.symm

/-- **The coroot of an inversion on a dot translate.** Let `λ` be dominant integral, and let `β`
be a positive root that `v⁻¹` makes negative. Then the coroot of `β` takes a natural value on
`(s_β v) ⬝ λ + ρ = s_β v (λ + ρ)`: that value is `-⟨λ + ρ, (v⁻¹ β)^∨⟩`, and the coroot of the
positive root `-v⁻¹ β` takes a value in `1 + ℕ` on the strictly dominant weight `λ + ρ`. -/
theorem exists_coroot'_dotAction_add_weylVector_eq_of_dominantIntegral
    (hlam : ∀ i ∈ b.support, ∃ n : ℕ, P.coroot' i lam = (n : R)) {β : ι} {v : P.weylGroup}
    (hv : β ∈ inversions P b v⁻¹) :
    ∃ n : ℕ, P.coroot' β (dotAction P b (_root_.RootPairing.weylGroup.ofIdx P β * v) lam +
      weylVector P b) = (n : R) := by
  let := P.indexNeg
  -- `v⁻¹ β` is a negative root, so `-v⁻¹ β` is positive.
  have hneg : -P.weylGroupToPerm v⁻¹ β ∈ posRoots P b := by
    rw [mem_posRoots, _root_.RootPairing.Base.IsPos.neg_iff_not]
    exact ((mem_inversions P b _ β).mp hv).2
  obtain ⟨n, hn⟩ := exists_coroot'_eq_natCast_add_one_of_mem_posRoots
    (forall_coroot'_add_weylVector_eq_natCast_add_one hlam) hneg
  refine ⟨n + 1, ?_⟩
  have hv' : P.coroot' β (v • (lam + weylVector P b)) =
      P.coroot' (P.weylGroupToPerm v⁻¹ β) (lam + weylVector P b) := by
    simpa using _root_.RootPairing.coroot'_weylGroupToPerm_smul P v (P.weylGroupToPerm v⁻¹ β)
      (lam + weylVector P b)
  -- The reflection `s_β` negates the pairing with the coroot of `β`.
  have hs : P.coroot' β ((_root_.RootPairing.weylGroup.ofIdx P β * v) • (lam + weylVector P b)) =
      -P.coroot' β (v • (lam + weylVector P b)) := by
    rw [mul_smul, _root_.RootPairing.weylGroup.ofIdx_smul,
      _root_.RootPairing.Equiv.reflection_smul, _root_.RootPairing.coroot'_reflection_self]
  rw [_root_.RootPairing.indexNeg_neg, _root_.RootPairing.coroot'_reflectionPerm_self,
    LinearMap.neg_apply] at hn
  rw [dotAction_add_weylVector, hs, hv', hn, Nat.cast_succ]

omit [P.flip.IsReduced] in
/-- **The coroot of a Bruhat step on a dot translate.** Let `λ` be dominant integral, and let
`u → v = s_β u` be a step of the Bruhat order with `β` a positive root. Then the coroot of `β` takes
a natural value on `u ⬝ λ + ρ`. -/
theorem exists_coroot'_dotAction_add_weylVector_eq_of_bruhatStep
    (hlam : ∀ i ∈ b.support, ∃ n : ℕ, P.coroot' i lam = (n : R)) {u v : P.weylGroup}
    (h : (weylCoxeterSystem P b).BruhatStep u v) {β : ι} (hβ : b.IsPos β)
    (hv : v = _root_.RootPairing.weylGroup.ofIdx P β * u) :
    ∃ n : ℕ, P.coroot' β (dotAction P b u lam + weylVector P b) = (n : R) := by
  have := P.flip_isReduced
  -- Reflecting back, `u = s_β v`, so `β` is an inversion of `v⁻¹`.
  have hu : u = _root_.RootPairing.weylGroup.ofIdx P β * v := by
    rw [hv, ← mul_assoc, _root_.RootPairing.weylGroup.ofIdx_mul_self, one_mul]
  rw [hu]
  exact exists_coroot'_dotAction_add_weylVector_eq_of_dominantIntegral hlam
    ((_root_.RootPairing.bruhatStep_ofIdx_mul_iff_mem_inversions P b v hβ).mp (hu ▸ h))

end DotAction

/-! ### The Weyl numerator -/

section Numerator

variable [Invertible (2 : R)] [Fintype P.weylGroup]

/-- **The Weyl numerator of a dominant integral weight is supported in `λ - Q⁺`**: it is supported
on the dot orbit of `λ`, which lies below `λ`. -/
theorem sub_mem_posRootCone_of_coeff_weylNumerator_ne_zero
    (hlam : ∀ i ∈ b.support, ∃ n : ℕ, P.coroot' i lam = (n : R))
    (hx : (weylNumerator P b lam).coeff x ≠ 0) : lam - x ∈ posRootCone P b := by
  by_contra hcone
  refine hx (coeff_weylNumerator_eq_zero P b fun w h ↦ hcone ?_)
  rw [← h]
  exact sub_dotAction_mem_posRootCone_of_dominantIntegral hlam w

/-- **The Weyl numerator of a dominant integral weight vanishes at every other dominant integral
weight.** A weight of the dot orbit of `λ` lies below `λ`, and if it is itself dominant integral
then `λ` lies below it too, so the two agree because the positive root cone is pointed. -/
theorem coeff_weylNumerator_eq_zero_of_dominantIntegral_of_ne
    (hlam : ∀ i ∈ b.support, ∃ n : ℕ, P.coroot' i lam = (n : R))
    (hx : ∀ i ∈ b.support, ∃ n : ℕ, P.coroot' i x = (n : R)) (hne : x ≠ lam) :
    (weylNumerator P b lam).coeff x = 0 := by
  refine coeff_weylNumerator_eq_zero P b fun w h ↦ hne ?_
  subst h
  exact dotAction_eq_self_of_dominantIntegral hlam hx

variable [P.flip.IsReduced]

/-- **The Weyl numerator of a dominant integral weight has coefficient `1` there**: the dot orbit
is free, so the term of the identity sits alone at `λ`. -/
theorem coeff_weylNumerator_self_of_dominantIntegral
    (hlam : ∀ i ∈ b.support, ∃ n : ℕ, P.coroot' i lam = (n : R)) :
    (weylNumerator P b lam).coeff lam = 1 := by
  have h := coeff_weylNumerator_dotAction_of_injective P b
    (dotAction_injective_of_dominantIntegral hlam) 1
  rwa [dotAction_one, map_one, Units.val_one] at h

end Numerator

end TauCeti
