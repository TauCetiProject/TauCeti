/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.Primitive
public import TauCeti.GroupTheory.SpecificGroups.Sporadic.Fischer.TwentyTwo.Basic
import TauCeti.Data.Set.Card.SumRange
import TauCeti.GroupTheory.GroupAction.Primitive.Descent
import TauCeti.GroupTheory.SpecificGroups.Sporadic.Fischer.TwentyTwo.Transversal

/-!
# Primitivity of the permutation model of the Fischer group `Fi₂₂`

The permutation model `TauCeti.Sporadic.Fi22` of the Fischer group `Fi₂₂` acts primitively on its
`3510` points.

In the numbering of the model, the points other than `0` are divided into two sets: the points
`1`, …, `693` and the points `694`, …, `3509`, which are `2816` points. The stabilizer of the
point `0` joins any two points of one set. A block containing `0` and another point `x` contains
the orbit of `x` under that stabilizer, so it consists of `0` and of all the points of one of the
two sets, or of both: it has `694`, `2817` or `3510` elements. The size of a block of a transitive
action divides the degree `3510 = 2 · 3³ · 5 · 13`, which neither `694 = 2 · 347` nor
`2817 = 3² · 313` does, so the block is everything
(`MulAction.IsPreprimitive.of_forall_mem_orbit_stabilizer`). Only these inclusions in orbits are
used. The two sets are the suborbits of lengths `693` and `2816` of the action of rank three of
`Fi₂₂` on the cosets of `2·U₆(2)`, that is, on its `3510` transpositions, but that they are
different orbits of the stabilizer of `0` is not shown here.

That each set lies in one orbit of the stabilizer of `0` is shown by a descent with the two elements

```text
s = a⁻³ b a b⁻¹ a²,    t = a⁻¹ b⁻¹ a⁻¹ b a⁻¹ b a b
```

of the model, which fix `0`. A table records a depth for each point: the number of steps by `s` and
`t` from the point to the representative of its set, at most `14`. The two elements and the depths
were found by a computer search outside Lean. That the depths are numbers of steps is not checked:
what the kernel checks, on the tables of the two permutations, is that `s` and `t` fix `0` and that
each point other than `0`, `1` and `694` is moved by `s` or by `t` to a point of the same set and of
smaller depth (`Equiv.Perm.isPreprimitive_of_descentCheck_of_ncard_eq`). Neither the order of the
model nor its simplicity is asserted here.

The label for the set of a point and the count of the points with a given label follow the proof of
primitivity of the model of the Suzuki sporadic group in the module
`TauCeti.GroupTheory.SpecificGroups.Sporadic.Suzuki.Primitive`, adapted to the model of `Fi₂₂`. The
points are counted with `Fin.ncard_setOf_eq_sumRange`, and the descent is not taken from there.

Primitivity is what the action contributes to the simplicity of the model: a nontrivial normal
subgroup of a primitive group is transitive, so its order is divisible by the degree.

## Main declarations

* `TauCeti.Sporadic.Fi22.instIsPreprimitive`: the model is primitive on its `3510` points.

## References

* R. A. Wilson, R. A. Parker, J. N. Bray et al., *ATLAS of Finite Group Representations*,
  version 3, the page of `Fi₂₂`, for the maximal subgroup `2·U₆(2)` of index `3510`,
  <https://brauer.maths.qmul.ac.uk/Atlas/v3/spor/F22/>.
* C. E. Praeger and L. H. Soicher, *Low Rank Representations and Graphs for Sporadic Groups*,
  Australian Mathematical Society Lecture Series 8, Cambridge University Press, 1997, for the
  action of rank three with suborbits of lengths `1`, `693` and `2816`.
* J. D. Dixon and B. Mortimer, *Permutation Groups*, Graduate Texts in Mathematics 163,
  Springer, 1996, §1.5, for blocks and primitivity.
-/

public section

open Equiv.Perm MulAction

namespace TauCeti.Sporadic.Fi22

/-! ### The two sets of points -/

/-- The set of a point other than `0`: `true` for the points `1`, …, `693` and `false` for the
points `694`, …, `3509`. -/
private def suborbit (x : Fin 3510) : Bool := decide (x ≤ 693)

/-- The representatives `1` and `694` of the two sets. -/
private def suborbitRep (t : Bool) : Fin 3510 := if t then 1 else 694

/-! ### The descent -/

/-- The generator `a` as an element of the model. -/
private def A : Fi22 := ⟨a, a_mem⟩

/-- The generator `b` as an element of the model. -/
private def B : Fi22 := ⟨b, b_mem⟩

/-- The first of the two elements fixing the point `0`. -/
private def s : Fi22 := A⁻¹ ^ 3 * B * A * B⁻¹ * A ^ 2

/-- The second of the two elements fixing the point `0`. -/
private def t : Fi22 := A⁻¹ * B⁻¹ * A⁻¹ * B * A⁻¹ * B * A * B

private noncomputable instance : HasTable 12 54 65 a := .ofPerm a (by decide)

private noncomputable instance : HasTable 12 54 65 b := .ofPerm b (by decide)

private noncomputable instance : HasTable 12 54 65 a⁻¹ := .ofPerm _ (by decide)

private noncomputable instance : HasTable 12 54 65 b⁻¹ := .ofPerm _ (by decide)

private noncomputable instance : HasTable 12 54 65 (s : Equiv.Perm (Fin 3510)) :=
  inferInstanceAs (HasTable 12 54 65 (a⁻¹ ^ 3 * b * a * b⁻¹ * a ^ 2))

private noncomputable instance : HasTable 12 54 65 (t : Equiv.Perm (Fin 3510)) :=
  inferInstanceAs (HasTable 12 54 65 (a⁻¹ * b⁻¹ * a⁻¹ * b * a⁻¹ * b * a * b))

/-- The table of the numbers of steps: field `x` of width `4` is the number of steps from the point
`x` to the representative of its set. Each entry of the list holds `88` consecutive fields, the
first of them in its lowest digit, and is one digit in base `2 ^ 352` of the number. -/
private noncomputable def depthTable : ℕ :=
  Nat.ofDigits (2 ^ 352)
    [0xaa9969999a996aa1a8aaa9b8bb68a6aaa899ba8a9777a88aa75a569899b9b4a993989aa97a972787a7985a00,
     0x5a999789a96898a984a8899887679978aa7678a88898875a588aa878a8aa9aab7876588986a989a6993aaab9,
     0x8b78a77a8ab99aa79b7a89aa99a89bb9a69aa788ab89987885a9988a826764878987c998b849987379a859a8,
     0xa89a679a85968b89a8b98868a7a8ab883a972879a98788b979b9ac89a68659a9a8a779779c9b865979a77aa6,
     0xa9b68665a989b9978a89a8aa9679847968b7889a9696aa5957887969a74999879688879b7b9ab846b98989ba,
     0xa898979791a7a69ab79477789a5b9989ab994a87a99953ba6998a79699789987aa69899a5a9677aaaa9c6a89,
     0x9a93799777796a89a9879858897476898ab78a7a8868978868889849886aa6ba498b5888996a7988789995a9,
     0xbcbcb87aa0a779a4a59a67688498999977a788589b2985677857357a7a89a99898787789aaa99688a9866ba7,
     0xabad9aab9b94aa9bba899a78db9b69cb9ab9998bcba7aa96c7abcc8bbcaabb8aa77a9c78888b9bb89a99abcb,
     0xc9ba9bbabbaa66bbdbb9ac67cbcadbb87abc8bb7bccbacacac89bb9baa88bc99aabcabcd9ac9b7bcbacb8aad,
     0xa7a8c559bbb9a9ccb89b6b9b6aaa7c6a755ca78abbbc9d8a8ab8dbaabbcc9bb9929bdbcb8ccbca899baba9ac,
     0xa8a8bacabc9aac99b8bbcd4c8bac5cdb88cabab9b9bba99acbcc9cccb8c8bbaaac6c8cd98bba8cdbdad8c959,
     0xb5bbdba9a8cbbadcb7caad9ccabadb9b9b7a8bc71bdb9baaa8abbc957bbcc9accba99c7bbb9b9abbab8bca9b,
     0x6ac8babbac9cbdbaa79c9accbb9aba9aad969bcb8cdb9acdc97babcbbabb78bcb8a8daccaba8acabdcbba8b9,
     0xbaaca7a9dc88abbcadbcbaaab889bbaacc8c88cabcbdcbab9baaca9c999ba88bb67accdcbbb899cdccab8c98,
     0xcb5a8ccacbb79ca89acba9a9b8997b9c86cababa943bcb9998b9db9ac8ccbab9caadd98babaaadbb96b9dc9b,
     0x89aaebdc9c7ab8aad8abb7bcaa6ccbbca988bbaa9cb8b9bbb98bcbccab78baaa4abbcd6cbcabdd99cc9ca78a,
     0x7adabbccc9ccbb99bc97c86abbbcc9bb79aa9cb79bacbb8b9cbba5bb8bba889accbdbca8bcca9895acc8c758,
     0x86aa5bcb958ca8a7ccbabbbc97bab8b7cabb899a97bc99bccad9bbbb8b9caba7c9bba8cdb88cacba9aa9b7b9,
     0xa96c9b999bcbccdccaa698babb89d8cbc9ccb7baa7aaba69caca7c9b996acccaa79bd9c88abbaa9a99ba79a5,
     0x99ba999baaaabcbba7caaa9c7aa9797b8abab99caddbaa88bbbddabdccbb77aba777cc9c5dcc89cbb8cc99bb,
     0xdadcbbc7967a8aacbb9b9cbac8bbbc99a9b8b7a6b99b86bdcba988bacccccbcac9bba8ab3879b8bb8583bb7b,
     0xbcbc9bdbbad999babd8ad9adbcab7dc9cccbab7bc6aabb9b777a9cbbac94a9b8bb8bb7bcbbb998c8da6cba8a,
     0x7a99ba8bb5cbc7cb9bcccdbccdbb98cbcbc98baaac7bb8adaab88aaccb8a9bb6499a9db9ccb99b99acccbc9b,
     0xdaabbb8dacdaa6996cabbba8acdbb7caca96c99bcc8a9bb588aacb9bc8ccba5897cacabc6baaaab3cd8b7bcd,
     0x8cb9b89c9999b9c9cac9abcbcdbbdba9ab9ba5cca9cc9baa7ccc88dcccdacacabbb3a7cdeac7a6acc999dac9,
     0xbbbabc9a989dbcaadbccb87baaaba9cad9bba9adcacabbc9dba7dc5b9d5accca4ccb9aabaacca6cbac89aabb,
     0x9aaaabbbaa8b93dbacbb3b989b79b96aab9ca9a9c9bcc8abbb97cab9abbc9c9bcbdbac9abacb89dcbc8c9bcc,
     0xcb9ccabab9bbbbcbcc78cccb9ac8baab98cbca8bac8c8bca8aaa9acb88ac9a68999caca3cc9b8a6a98884bab,
     0xbaa789caacbcabbb9c7a8cbb9ab99bdaaaaa777abcb9ecbbbaadaa4aa9caaac9abc8b9bababc8cbbbab99bcb,
     0x78ab9aaab79adabcdb6bab5ccda7babbabc9ac9ccaabac9b6babcc1bbbbc87ab59acaabdacca8caa9bbcc4aa,
     0xcb9ab89aaa988bacadd9accbbac9cc8b5ac6d9b89bbbb6bb95bbaaac8cc99b9bb9bdbbcd969ccaccca8cb7bb,
     0xdaaa9c69bba89ba89abd96cddb6acacda2c9bab9cb9ab9acbc8bac9c97cbbaaaab9cb9a99badaaccadcbaa2a,
     0x99aab9bbbca7bb8abaa899cb8aa896ac8a9dcd5c7bccbbcc89abba9ba4abbdb8cccbbaacbb96badcadd9bcca,
     0xaa89aacacb9677cab9cbb8d7aab8aaab89aacb9a79c9b8b6bbcb9bcacaabbcb8acba9c89cbbacdacbaac8ccb,
     0xa795c4abda9bcda77aacabdcb6acbababa8c59abcac76a99a7a9bb9cba9b89ba9cccca8b9c8a9aba8c7caacb,
     0xdbcb9dbc9cdbca8c86abca8ca99aab8b7abb8bcc9789b97aaba9acaaacba8bcb999a84caacdcacdab7886acb,
     0xac9ac97aa7aaacabbc97a98cc9b97a9caabdb8ccb7c975b9bdb8cbb67c8cc89a696cccbb46dd9966cdcacbbb,
     0x96bdaadc9aa9b4ac7babab8aaa9ddb9bbba5dbabcbcba872c98bb97a97baaa9aab88abdcb9cdbb9b6bcb9ca6,
     0x00000000008a8c99a8aacc9caccbb8ac8a8a9dcba9ac94abcbbba9b7abbbbacbb9cc6ac9b98abc7bbb7caacb]

/-- The number of steps from a point to the representative of its set. -/
private noncomputable def depth (x : Fin 3510) : ℕ := Nat.readField 4 depthTable x

/-- The finite check: `s` and `t` fix the point `0`, and one of them moves each point other than `0`
and the two representatives to a point of the same set with a smaller number of steps. -/
private theorem descentCheck_eq_true :
    descentCheck 12 (HasTable.table (s : Equiv.Perm (Fin 3510)))
      (HasTable.table (t : Equiv.Perm (Fin 3510))) 0 suborbit suborbitRep depth = true := by
  decide +kernel

/-! ### Primitivity -/

/-- The two sets have `693` and `2816` points. -/
private theorem ncard_suborbit_eq : ∀ t : Bool,
    {x : Fin 3510 | x ≠ 0 ∧ suborbit x = t}.ncard = if t then 693 else 2816 := by
  simp only [Fin.ncard_setOf_eq_sumRange]
  decide +kernel

/-- One more than a sum of some of the sizes of the two sets divides `3510` only for the empty
sum and for the full sum. -/
private theorem eq_empty_or_eq_univ_of_dvd : ∀ u : Finset Bool,
    1 + ∑ t ∈ u, (if t then 693 else 2816) ∣ 3510 → u = ∅ ∨ u = Finset.univ := by
  decide

/-- **The permutation model of the Fischer group `Fi₂₂` is primitive** on its `3510` points. -/
instance instIsPreprimitive : IsPreprimitive Fi22 (Fin 3510) :=
  isPreprimitive_of_descentCheck_of_ncard_eq s t 0 suborbit suborbitRep depth _
    descentCheck_eq_true ncard_suborbit_eq fun u hu ↦ by
    rcases eq_empty_or_eq_univ_of_dvd u hu with rfl | rfl <;> simp

end TauCeti.Sporadic.Fi22
