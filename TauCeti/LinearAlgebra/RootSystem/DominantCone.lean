/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.LinearAlgebra.Finsupp.LinearCombination
import TauCeti.LinearAlgebra.RootSystem.Base.SpanInt
public import TauCeti.LinearAlgebra.RootSystem.Chamber
import TauCeti.LinearAlgebra.RootSystem.FiniteType.Bounded
public import TauCeti.LinearAlgebra.RootSystem.Positive
import TauCeti.LinearAlgebra.RootSystem.Weyl.Group

/-!
# The weight cone below a weight is finite once it is stable under the simple reflections

Fix a base `b` of a finite crystallographic root pairing `P` and a weight `lam`. The set of weights
lying **below** `lam`, that is those `mu` with `lam - mu` in the positive root cone `Q⁺`, is
infinite: it is a whole translated cone. This file proves that two further conditions cut it down
to a finite set.

* **Dominance.** Only finitely many `mu` below `lam` take a natural value on every simple coroot
  (`TauCeti.finite_setOf_dominant_sub_mem_posRootCone`). This is the classical statement that a
  dominant weight below `lam` is bounded, and it comes straight from positive definiteness of the
  symmetrized Cartan matrix, in the form given in
  `TauCeti/LinearAlgebra/RootSystem/FiniteType/Bounded.lean`.
* **Stability under the simple reflections.** A set of weights below `lam` which is carried into
  itself by every simple reflection is finite
  (`TauCeti.finite_of_forall_reflection_mem_of_sub_mem_posRootCone`). Stability replaces
  dominance: a non-dominant member is raised by a simple reflection to another member strictly
  closer to `lam`, so it is a Weyl translate of a dominant member, and the Weyl group is finite.

The second statement is the shape the representation theory needs. The weights of an irreducible
highest weight module of dominant integral highest weight `lam` lie in `lam - Q⁺` and are stable
under the simple reflections, neither of which presupposes that the module is finite-dimensional;
the theorem below turns those two facts into finiteness of the weight support. The two facts also
force the weights to be integral on the simple coroots: `mu` and `sᵢ mu` both lie below `lam`, so
`⟨mu, αᵢ^∨⟩ αᵢ = mu - sᵢ mu` is an integral combination of the simple roots, which are linearly
independent (`TauCeti.exists_intCast_eq_coroot'_of_sub_reflection_mem_posRootCone`).

The raising step is itself worth naming, because a Weyl translate carries more information than a
cardinality: under the same two hypotheses every member has a Weyl-group element taking it to a
dominant member of the set
(`TauCeti.exists_weylGroup_smul_dominant_of_forall_reflection_mem_of_sub_mem_posRootCone`).
Finiteness is the corollary obtained by forgetting which translate was used.

## Main definitions

* `RootPairing.dominantWeightsBelow`: the finite set of the dominant integral weights `mu` below a
  weight `lam`, that is with `lam - mu` in the positive root cone.

## Main results

* `TauCeti.exists_intCast_eq_coroot'_of_sub_reflection_mem_posRootCone`: a simple coroot takes
  an integer value on a weight `mu` if `mu` and its reflection in the simple root both lie below
  some weight.
* `TauCeti.finite_setOf_dominant_sub_mem_posRootCone`: **only finitely many dominant weights lie
  below a given weight.**
* `TauCeti.exists_weylGroup_smul_dominant_of_forall_reflection_mem_of_sub_mem_posRootCone`: **a
  member of a set of weights below `lam`, stable under the simple reflections, has a dominant Weyl
  translate in the set.**
* `TauCeti.finite_of_forall_reflection_mem_of_sub_mem_posRootCone`: **a set of weights below `lam`,
  stable under the simple reflections, is finite.**
* `RootPairing.dominantWeightsBelow_ssubset_of_mem_of_ne`: a dominant weight strictly below a
  dominant weight `lam` has strictly fewer dominant weights below it, the well-foundedness of the
  dominance order.
* `TauCeti.eq_zero_of_mem_posRootCone_of_forall_coroot'_nonpos`: **the only antidominant member of
  the positive root cone is zero**, the case `lam = 0` of the first statement applied to all the
  natural multiples of a member at once.
* `TauCeti.eq_zero_of_mem_dominantChamber_of_neg_mem_posRootCone`: a dominant weight `y` with `-y`
  in the positive root cone is `0`.

## The argument

Writing `lam - mu = ∑ j, c j • αⱼ` with natural coefficients `c j`, the value of `mu` on the simple
coroot `αᵢ^∨` is `lam (αᵢ^∨) - ∑ j, c j * ⟨αⱼ, αᵢ^∨⟩`. Dominance therefore says that the natural
vector `c` solves the Cartan inequality of the transposed Cartan matrix, whose solution set is
finite; the right-hand side of the inequality is manufactured from one member of the set, which is
why the argument begins by disposing of the empty case.

For the other two, if `mu` is a member on which `αᵢ^∨` takes a negative value, then
`sᵢ mu = mu - ⟨mu, αᵢ^∨⟩ αᵢ` is again a member and `lam - sᵢ mu` has strictly smaller height: the
simple roots are linearly independent, so the coefficient vectors of the two differences agree
except at `i`, where the coefficient drops by `-⟨mu, αᵢ^∨⟩ ≥ 1`. Induction on that height therefore
writes every member as a Weyl translate of a dominant member, which is the second statement;
finiteness follows because both the dominant members and the Weyl group are finite.

## References

* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, GTM 9, §13.2 and
  §21.2.
-/

public section

namespace TauCeti

open Set

universe u v w x

variable {ι : Type u} {R : Type v} {M : Type w} {N : Type x}
  [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {P : RootPairing ι R M N} [Finite ι] [CharZero R] [IsDomain R]
  [P.IsCrystallographic] (b : P.Base)

omit [Finite ι] [CharZero R] [IsDomain R] in
/-- The value of a simple coroot on a natural combination of the simple roots, as an integer read
off the Cartan matrix. -/
private theorem coroot'_sum_nsmul_root (f : ι → ℕ) (i : ι) :
    P.coroot' i (∑ j ∈ b.support, f j • P.root j)
      = ((∑ j : b.support, P.pairingIn ℤ j i * (f j : ℤ) : ℤ) : R) := by
  have hpair : ∀ p q : ι, ((P.pairingIn ℤ p q : ℤ) : R) = P.pairing p q := by
    intro p q
    rw [← P.algebraMap_pairingIn ℤ p q]
    simp
  rw [map_sum, ← Finset.sum_coe_sort b.support fun j ↦ P.coroot' i (f j • P.root j)]
  push_cast
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_nsmul, P.root_coroot'_eq_pairing, nsmul_eq_mul, hpair]
  ring

/-- **Only finitely many dominant weights lie below a given weight.** For a base `b` of a finite
crystallographic root pairing and a weight `lam`, only finitely many `mu` satisfy both that
`lam - mu` is a nonnegative integer combination of the simple roots and that every simple coroot
takes a natural value on `mu`.

The two hypotheses pull in opposite directions: the first writes `lam - mu` as `∑ j, c j • αⱼ` with
`c j` natural, and the second bounds the resulting Cartan expression `∑ j, c j ⟨αⱼ, αᵢ^∨⟩` above.
Positive definiteness of the symmetrized Cartan matrix
(`TauCeti.finite_setOf_forall_sum_mul_le`) leaves only finitely many such `c`. -/
theorem finite_setOf_dominant_sub_mem_posRootCone (lam : M) :
    {mu : M | lam - mu ∈ posRootCone P b ∧
      ∀ i ∈ b.support, ∃ n : ℕ, P.coroot' i mu = (n : R)}.Finite := by
  classical
  set D : Set M := {mu : M | lam - mu ∈ posRootCone P b ∧
    ∀ i ∈ b.support, ∃ n : ℕ, P.coroot' i mu = (n : R)}
  rcases D.eq_empty_or_nonempty with hempty | ⟨mu₀, hmu₀⟩
  · rw [hempty]
    exact Set.finite_empty
  -- The right-hand side of the Cartan inequality is read off a chosen member of the set.
  choose n₀ hn₀ using fun i : b.support ↦ hmu₀.2 i i.property
  obtain ⟨f₀, hf₀⟩ := (mem_posRootCone P b).mp hmu₀.1
  set y : b.support → ℤ :=
    fun i ↦ (n₀ i : ℤ) + ∑ j : b.support, P.pairingIn ℤ j i * (f₀ j : ℤ) with hydef
  have hlam : ∀ i : b.support, P.coroot' i lam = ((y i : ℤ) : R) := by
    intro i
    have h := coroot'_sum_nsmul_root b f₀ i
    rw [← hf₀, map_sub] at h
    have hsplit : P.coroot' i lam
        = P.coroot' i mu₀ + ((∑ j : b.support, P.pairingIn ℤ j i * (f₀ j : ℤ) : ℤ) : R) := by
      rw [← h]
      ring
    rw [hsplit, hn₀ i]
    simp only [hydef]
    push_cast
    ring
  obtain ⟨d, hd, hpd⟩ := b.isFiniteType_cartanMatrix.transpose.exists_symmetrizer
  refine Set.Finite.subset
    ((finite_setOf_forall_sum_mul_le d hd hpd y).image
      fun c : b.support → ℕ ↦ lam - ∑ j : b.support, c j • P.root j) ?_
  rintro mu ⟨hcone, hdom⟩
  obtain ⟨f, hf⟩ := (mem_posRootCone P b).mp hcone
  choose n hn using fun i : b.support ↦ hdom i i.property
  refine ⟨fun j : b.support ↦ f j, fun i ↦ ?_, ?_⟩
  · have h := coroot'_sum_nsmul_root b f i
    rw [← hf, map_sub, hlam i, hn i] at h
    have hcast : ((∑ j : b.support, P.pairingIn ℤ j i * (f j : ℤ) : ℤ) : R)
        = ((y i - n i : ℤ) : R) := by
      rw [← h]
      push_cast
      ring
    have heqZ := Int.cast_injective (α := R) hcast
    simp only [Matrix.transpose_apply, RootPairing.Base.cartanMatrixIn_def]
    rw [heqZ]
    omega
  · rw [← Finset.sum_coe_sort b.support fun j ↦ f j • P.root j] at hf
    dsimp only
    rw [← hf]
    abel

omit [Finite ι] [CharZero R] [IsDomain R] [P.IsCrystallographic] in
/-- If two members of the positive root cone differ by a scalar multiple `c • αᵢ` of a simple root,
then `c` is an integer. -/
theorem exists_intCast_eq_of_sub_eq_smul_root_of_mem_posRootCone {i : ι} (hi : i ∈ b.support)
    {u v : M} {c : R} (hu : u ∈ posRootCone P b) (hv : v ∈ posRootCone P b)
    (h : u - v = c • P.root i) : ∃ z : ℤ, c = (z : R) := by
  have hspan : posRootCone P b ≤ (Submodule.span ℤ (P.root '' b.support)).toAddSubmonoid := by
    rw [posRootCone_def]
    exact AddSubmonoid.closure_le.mpr Submodule.subset_span
  have hmem : c • P.root i ∈ Submodule.span ℤ (P.root '' b.support) :=
    h ▸ sub_mem (hspan hu) (hspan hv)
  rw [Set.image_eq_range] at hmem
  exact LinearIndependent.exists_algebraMap_eq_of_smul_mem_span b.linearIndepOn_root
    (i := ⟨i, hi⟩) hmem

omit [Finite ι] [CharZero R] [IsDomain R] [P.IsCrystallographic] in
/-- **A simple coroot is integral on a weight which lies below `lam` together with its reflection**:
if `lam - mu` and `lam - sᵢ mu` are in the positive root cone, then `⟨mu, αᵢ^∨⟩` is an integer. -/
theorem exists_intCast_eq_coroot'_of_sub_reflection_mem_posRootCone {i : ι}
    (hi : i ∈ b.support) {lam mu : M} (h : lam - mu ∈ posRootCone P b)
    (hrefl : lam - P.reflection i mu ∈ posRootCone P b) :
    ∃ z : ℤ, P.coroot' i mu = (z : R) :=
  exists_intCast_eq_of_sub_eq_smul_root_of_mem_posRootCone b hi hrefl h <| by
    rw [P.reflection_apply]
    abel

omit [Finite ι] [IsDomain R] [P.IsCrystallographic] in
/-- **A reflection-stable set containing the dominant members contains everything below `lam`.**
The induction is on the height `∑ j, f j` of `lam - mu`: a member on which some simple coroot is
negative is moved by that reflection strictly closer to `lam`. -/
private theorem mem_of_sub_eq_sum_nsmul_root_of_reflection_stable {lam : M} {S T : Set M}
    (hcone : ∀ mu ∈ S, lam - mu ∈ posRootCone P b)
    (hrefl : ∀ mu ∈ S, ∀ i ∈ b.support, P.reflection i mu ∈ S)
    (hTrefl : ∀ (i : ι) (x : M), x ∈ T → P.reflection i x ∈ T)
    (hdomMem : ∀ mu ∈ S, (∀ i ∈ b.support, ∃ n : ℕ, P.coroot' i mu = (n : R)) → mu ∈ T) :
    ∀ k : ℕ, ∀ mu ∈ S, ∀ f : ι → ℕ,
      lam - mu = ∑ j ∈ b.support, f j • P.root j → ∑ j ∈ b.support, f j = k → mu ∈ T := by
  classical
  -- The simple roots are linearly independent, so the coefficients of a member are determined.
  have hli : LinearIndepOn ℤ P.root (b.support : Set ι) :=
    b.linearIndepOn_root.restrict_scalars' ℤ
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro mu hmu f hf hsum
    by_cases hdom : ∀ i ∈ b.support, ∃ n : ℕ, P.coroot' i mu = (n : R)
    · exact hdomMem mu hmu hdom
    push Not at hdom
    obtain ⟨i, hi, hnotnat⟩ := hdom
    have hnu : P.reflection i mu ∈ S := hrefl mu hmu i hi
    obtain ⟨z, hz⟩ :=
      exists_intCast_eq_coroot'_of_sub_reflection_mem_posRootCone b hi (hcone mu hmu) (hcone _ hnu)
    have hzneg : z < 0 := by
      by_contra hc
      push Not at hc
      refine hnotnat z.toNat ?_
      rw [hz, ← Int.cast_natCast (R := R) z.toNat, Int.toNat_of_nonneg hc]
    -- Reflecting in `αᵢ` raises `mu`, so it lowers the height of `lam - mu`.
    obtain ⟨g, hg⟩ := (mem_posRootCone P b).mp (hcone _ hnu)
    have hrel : ∑ j ∈ b.support, (g j : ℤ) • P.root j
        = ∑ j ∈ b.support, (f j : ℤ) • P.root j + z • P.root i := by
      have h₁ : lam - P.reflection i mu = (lam - mu) + z • P.root i := by
        rw [P.reflection_apply, hz, Int.cast_smul_eq_zsmul]
        abel
      simp only [natCast_zsmul]
      rw [← hg, h₁, hf]
    have hcoeff : ∀ j ∈ b.support,
        ((g j : ℤ) - (f j : ℤ) - (if j = i then z else 0)) = 0 := by
      refine linearIndepOn_iff'.mp hli b.support _ subset_rfl ?_
      have hsingle : ∑ j ∈ b.support, (if j = i then z else 0) • P.root j = z • P.root i := by
        rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj]) fun hni ↦ absurd hi hni]
        simp
      simp only [sub_smul]
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hsingle, hrel]
      abel
    have hgsum : ((∑ j ∈ b.support, g j : ℕ) : ℤ) = ((∑ j ∈ b.support, f j : ℕ) : ℤ) + z := by
      have hsplit : ∀ j ∈ b.support, (g j : ℤ) = (f j : ℤ) + (if j = i then z else 0) := by
        intro j hj
        have := hcoeff j hj
        omega
      push_cast
      rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj]) fun hni ↦ absurd hi hni]
      simp
    have hlt : ∑ j ∈ b.support, g j < k := by omega
    have hmem := ih _ hlt _ hnu g hg rfl
    have hback : P.reflection i (P.reflection i mu) = mu := P.reflection_same i mu
    exact hback ▸ hTrefl i _ hmem

omit [Finite ι] [CharZero R] [IsDomain R] [P.IsCrystallographic] in
/-- **A member of a reflection-stable set of weights below a weight has a dominant Weyl
translate in the set.** Let `S` be a set of weights with `lam - mu` in the positive root cone for
every `mu ∈ S`, which every simple reflection carries into itself. Then every simple coroot takes
integer values on `S` (`TauCeti.exists_intCast_eq_coroot'_of_sub_reflection_mem_posRootCone`), and
every `mu ∈ S` has a Weyl-group element `w` for which `w • mu` again lies in `S` and every simple
coroot takes a natural value on it.

In positive characteristic `p` every integer cast equals the natural cast of its residue mod `p`,
so this integrality already makes `mu` itself dominant and `w = 1` works. In
characteristic zero, a member on which some simple coroot is negative is moved by the corresponding
reflection strictly closer to `lam`, so the induction on the height of `lam - mu` stops exactly at
a dominant member; the set of weights admitting such a `w` is reflection stable, which is what lets
the induction run inside it.

`RootPairing.exists_mem_dominantChamber` is the same statement for an arbitrary weight, with
dominance read as `0 ≤ ⟨mu, αᵢ^∨⟩` and no reference to `lam`. It needs a `[LinearOrder R]` on the
coefficient ring, which is exactly what the weight space of a Lie algebra over an algebraically
closed field does not carry. Here dominance is instead the order-free condition that each
`⟨mu, αᵢ^∨⟩` is a natural number, which the hypotheses on `S` make available, and the cone below
`lam` replaces the maximization argument. -/
theorem exists_weylGroup_smul_dominant_of_forall_reflection_mem_of_sub_mem_posRootCone
    {lam : M} {S : Set M}
    (hcone : ∀ mu ∈ S, lam - mu ∈ posRootCone P b)
    (hrefl : ∀ mu ∈ S, ∀ i ∈ b.support, P.reflection i mu ∈ S)
    {mu : M} (hmu : mu ∈ S) :
    ∃ w : P.weylGroup, w • mu ∈ S ∧
      ∀ i ∈ b.support, ∃ n : ℕ, P.coroot' i (w • mu) = (n : R) := by
  classical
  by_cases hc : CharZero R
  swap
  · -- In positive characteristic every integer is congruent to a natural number, so `w = 1` works.
    obtain ⟨p, hp⟩ := CharP.exists R
    have hp0 : p ≠ 0 := by
      rintro rfl
      exact hc (CharP.charP_to_charZero R)
    refine ⟨1, by rwa [one_smul], fun i hi ↦ ?_⟩
    obtain ⟨z, hz⟩ :=
      exists_intCast_eq_coroot'_of_sub_reflection_mem_posRootCone b hi (hcone mu hmu)
        (hcone _ (hrefl mu hmu i hi))
    refine ⟨(z % p).toNat, ?_⟩
    rw [one_smul, hz, ← Int.cast_natCast,
      Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hp0))]
    exact CharP.intCast_eq_intCast_mod R p
  -- Undoing a reflection by appending it to the Weyl-group element on the right.
  have hsmul : ∀ (i : ι) (x : M) (w : P.weylGroup),
      (w * RootPairing.weylGroup.ofIdx P i) • P.reflection i x = w • x := fun i x w ↦ by
    rw [mul_smul, RootPairing.weylGroup.ofIdx_smul, RootPairing.Equiv.reflection_smul,
      P.reflection_same]
  -- the weights admitting such a translate, a reflection-stable set containing the dominant ones
  set T : Set M := {y : M | ∃ w : P.weylGroup, w • y ∈ S ∧
    ∀ j ∈ b.support, ∃ n : ℕ, P.coroot' j (w • y) = (n : R)}
  have hTrefl : ∀ (i : ι) (x : M), x ∈ T → P.reflection i x ∈ T := by
    rintro i x ⟨w, hw, hdom⟩
    exact ⟨w * RootPairing.weylGroup.ofIdx P i, by rwa [hsmul], by rw [hsmul]; exact hdom⟩
  obtain ⟨f, hf⟩ := (mem_posRootCone P b).mp (hcone mu hmu)
  exact mem_of_sub_eq_sum_nsmul_root_of_reflection_stable b hcone hrefl hTrefl
    (fun nu hnu hdom ↦ ⟨1, by rwa [one_smul], by simpa only [one_smul] using hdom⟩)
    _ mu hmu f hf rfl

/-- **A reflection-stable set of weights below a weight is finite.** Let `S` be a set of weights
with `lam - mu` in the positive root cone for every `mu ∈ S`, which every simple reflection carries
into itself. Then `S` is finite.

Stability is what replaces dominance in
`TauCeti.finite_setOf_dominant_sub_mem_posRootCone`: every member is a Weyl translate of a
dominant member by
`TauCeti.exists_weylGroup_smul_dominant_of_forall_reflection_mem_of_sub_mem_posRootCone`, and both
the dominant members and the Weyl group are finite. -/
theorem finite_of_forall_reflection_mem_of_sub_mem_posRootCone {lam : M} {S : Set M}
    (hcone : ∀ mu ∈ S, lam - mu ∈ posRootCone P b)
    (hrefl : ∀ mu ∈ S, ∀ i ∈ b.support, P.reflection i mu ∈ S) :
    S.Finite := by
  classical
  have := P.finite_weylGroup_of_isCrystallographic
  refine Set.Finite.subset (Set.finite_iUnion fun w : P.weylGroup ↦
    (finite_setOf_dominant_sub_mem_posRootCone b lam).image fun x ↦ w⁻¹ • x)
    fun mu hmu ↦ Set.mem_iUnion.mpr ?_
  obtain ⟨w, hwS, hwdom⟩ :=
    exists_weylGroup_smul_dominant_of_forall_reflection_mem_of_sub_mem_posRootCone b hcone hrefl hmu
  exact ⟨w, w • mu, ⟨hcone _ hwS, hwdom⟩, inv_smul_smul w mu⟩

omit [P.IsCrystallographic] in
/-- **The only antidominant member of the positive root cone is zero.** A nonnegative integer
combination `nu` of the simple roots on which every simple coroot takes a nonpositive value is
zero.

The pairings of a member of `Q⁺` with the simple coroots are Cartan integers
(`TauCeti.exists_intCast_eq_coroot'_of_mem_posRootCone`), so nonpositivity makes every natural
multiple of `-nu` a dominant weight below `0`. There are only finitely many of those by
`TauCeti.finite_setOf_dominant_sub_mem_posRootCone`, while the multiples of a nonzero weight
are pairwise distinct because the weight space `M` is torsion-free.

This is the statement that separates the dot orbit of `0` from the rest of the negative cone: it
is what forces the Weyl denominator to be supported on that orbit alone. -/
theorem eq_zero_of_mem_posRootCone_of_forall_coroot'_nonpos [PartialOrder R]
    [IsOrderedAddMonoid R] [ZeroLEOneClass R] {nu : M} (hnu : nu ∈ posRootCone P b)
    (h : ∀ i ∈ b.support, P.coroot' i nu ≤ 0) : nu = 0 := by
  by_contra hne
  have := b.isCrystallographic
  -- Nonpositive Cartan integers: every simple coroot takes the value `-n` on `nu` for some `n : ℕ`.
  have hnat : ∀ i ∈ b.support, ∃ n : ℕ, P.coroot' i nu = -(n : R) := by
    intro i hi
    obtain ⟨m, hm⟩ := exists_intCast_eq_coroot'_of_mem_posRootCone P b hnu i
    have hm0 : m ≤ 0 := by
      have hle := h i hi
      rw [hm] at hle
      exact_mod_cast hle
    refine ⟨(-m).toNat, ?_⟩
    rw [hm, ← Int.cast_natCast (R := R) (-m).toNat, Int.toNat_of_nonneg (by omega)]
    push_cast
    ring
  -- All natural multiples of `-nu` are dominant weights below `0`.
  have hmem : ∀ j : ℕ, -(j • nu) ∈ {mu : M | (0 : M) - mu ∈ posRootCone P b ∧
      ∀ i ∈ b.support, ∃ n : ℕ, P.coroot' i mu = (n : R)} := by
    intro j
    refine ⟨by simpa using AddSubmonoid.nsmul_mem _ hnu j, fun i hi => ?_⟩
    obtain ⟨n, hn⟩ := hnat i hi
    refine ⟨j * n, ?_⟩
    rw [map_neg, map_nsmul, hn]
    push_cast
    ring
  -- They are pairwise distinct: `M` is reflexive, hence torsion-free.
  have : Module.IsReflexive R M := .of_isPerfPair P.toLinearMap
  have := HasUniqueDiv.of_isTorsionFree R M
  have hinj : Function.Injective fun j : ℕ => -(j • nu) :=
    neg_injective.comp (IsAddTorsionFree.nsmul_left_injective hne)
  exact Set.infinite_of_injective_forall_mem hinj hmem
    (finite_setOf_dominant_sub_mem_posRootCone b 0)

omit [P.IsCrystallographic] in
variable (P) in
/-- **A dominant weight in the negative of the positive root cone is zero**: if `y` is dominant and
`-y` is a nonnegative integer combination of the simple roots, then `y = 0`. This is
`TauCeti.eq_zero_of_mem_posRootCone_of_forall_coroot'_nonpos` for `-y`. -/
theorem eq_zero_of_mem_dominantChamber_of_neg_mem_posRootCone [PartialOrder R]
    [IsOrderedAddMonoid R] [ZeroLEOneClass R] {y : M} (hy : y ∈ RootPairing.dominantChamber P b)
    (hcone : -y ∈ posRootCone P b) : y = 0 :=
  neg_eq_zero.mp <| eq_zero_of_mem_posRootCone_of_forall_coroot'_nonpos b hcone fun i hi ↦ by
    rw [map_neg]
    exact neg_nonpos.mpr ((RootPairing.mem_dominantChamber P b y).mp hy i hi)

end TauCeti

namespace RootPairing

open TauCeti

variable {ι : Type*} {R : Type*} {M : Type*} {N : Type*}
  [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N) [Finite ι] [CharZero R] [IsDomain R]
  [P.IsCrystallographic] (b : P.Base)

/-- The **dominant integral weights below `lam`**: the weights `mu` with `lam - mu` in the positive
root cone of `b`, on which every simple coroot takes a natural value. There are only finitely many
of them (`TauCeti.finite_setOf_dominant_sub_mem_posRootCone`), and this is that finite set. -/
noncomputable def dominantWeightsBelow (lam : M) : Finset M :=
  (finite_setOf_dominant_sub_mem_posRootCone b lam).toFinset

variable {P b}

/-- Membership in `RootPairing.dominantWeightsBelow`: `mu` lies below `lam` and is dominant
integral. -/
@[simp]
theorem mem_dominantWeightsBelow {lam mu : M} :
    mu ∈ P.dominantWeightsBelow b lam ↔
      lam - mu ∈ posRootCone P b ∧ ∀ i ∈ b.support, ∃ n : ℕ, P.coroot' i mu = (n : R) := by
  simp [dominantWeightsBelow]

/-- A dominant integral weight is one of the dominant integral weights below itself. -/
theorem self_mem_dominantWeightsBelow {lam : M}
    (hlam : ∀ i ∈ b.support, ∃ n : ℕ, P.coroot' i lam = (n : R)) :
    lam ∈ P.dominantWeightsBelow b lam :=
  mem_dominantWeightsBelow.mpr ⟨by simp, hlam⟩

/-- The dominant integral weights below a weight `mu` that lies below `lam` also lie below `lam`:
the dominance order is transitive. -/
theorem dominantWeightsBelow_subset_of_mem {lam mu : M} (h : mu ∈ P.dominantWeightsBelow b lam) :
    P.dominantWeightsBelow b mu ⊆ P.dominantWeightsBelow b lam := fun nu hnu ↦ by
  rw [mem_dominantWeightsBelow] at h hnu ⊢
  exact ⟨by simpa using add_mem h.1 hnu.1, hnu.2⟩

/-- **Strictly fewer dominant weights lie below a strictly lower weight.** Let `lam` be dominant
integral and let `mu ≠ lam` be one of the dominant integral weights below `lam`. Then the dominant
integral weights below `mu` form a proper subset of those below `lam`, since `lam` itself is not
below `mu`. This is what makes the dominance order on dominant integral weights well-founded. -/
theorem dominantWeightsBelow_ssubset_of_mem_of_ne {lam mu : M}
    (hlam : ∀ i ∈ b.support, ∃ n : ℕ, P.coroot' i lam = (n : R))
    (h : mu ∈ P.dominantWeightsBelow b lam) (hne : mu ≠ lam) :
    P.dominantWeightsBelow b mu ⊂ P.dominantWeightsBelow b lam := by
  refine (Finset.ssubset_iff_of_subset (dominantWeightsBelow_subset_of_mem h)).mpr
    ⟨lam, self_mem_dominantWeightsBelow hlam, fun hmem ↦ hne ?_⟩
  have h0 := eq_zero_of_add_eq_zero_of_mem_posRootCone P b (mem_dominantWeightsBelow.mp h).1
    (mem_dominantWeightsBelow.mp hmem).1 (by abel)
  exact (sub_eq_zero.mp h0).symm

end RootPairing
