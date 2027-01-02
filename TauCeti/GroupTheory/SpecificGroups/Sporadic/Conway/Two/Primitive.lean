/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.Primitive
public import TauCeti.GroupTheory.SpecificGroups.Sporadic.Conway.Two.Basic
import TauCeti.Data.Set.Card.SumRange
import TauCeti.GroupTheory.GroupAction.Primitive.Descent
import TauCeti.GroupTheory.SpecificGroups.Sporadic.Conway.Two.Transversal

/-!
# Primitivity of the permutation model of the second Conway group

The permutation model `TauCeti.Sporadic.Co2` of the second Conway group acts primitively on its
`2300` points.

In the numbering of the model, the points other than `0` are divided into two sets: the points
`1`, …, `555` and `1068`, …, `1403`, which are `891` points, and the points `556`, …, `1067` and
`1404`, …, `2299`, which are `1408` points. The stabilizer of the point `0` joins any two points of
one set. A block containing `0` and another point `x` contains the orbit of `x` under that
stabilizer, so it consists of `0` and of all the points of one of the two sets, or of both: it
has `892`, `1409` or `2300` elements. The size of a block of a transitive action divides the
degree `2300 = 2² · 5² · 23`, which neither `892 = 2² · 223` nor `1409`, a prime, does, so the
block is everything (`MulAction.IsPreprimitive.of_forall_mem_orbit_stabilizer`). Only these
inclusions in orbits are used. The two sets are the suborbits of lengths `891` and `1408` of the
action of rank three of the second Conway group on the cosets of `U₆(2):2`, but that they are
different orbits of the stabilizer of `0` is not shown here.

That each set lies in one orbit of the stabilizer of `0` is shown by a descent with the two elements

```text
s = a⁻¹ b² a⁻² b³,    t = b a⁻¹ b⁻² a⁻¹ b a⁻¹ b⁻¹
```

of the model, which fix `0`. A table records a depth for each point: the number of steps by `s` and
`t` from the point to the representative of its set, at most `13`. The two elements and the depths
were found by a computer search outside Lean. That the depths are numbers of steps is not checked:
what the kernel checks, on the tables of the two permutations, is that `s` and `t` fix `0` and that
each point other than `0`, `1` and `556` is moved by `s` or by `t` to a point of the same set and of
smaller depth (`Equiv.Perm.isPreprimitive_of_descentCheck_of_ncard_eq`). Neither the order of the
model nor its simplicity is asserted here.

The label for the set of a point and the count of the points with a given label follow the proof of
primitivity of the model of the Held group in the module
`TauCeti.GroupTheory.SpecificGroups.Sporadic.Held.Primitive`, adapted to the model of the second
Conway group. The points are counted with `Fin.ncard_setOf_eq_sumRange`, and the descent is not
taken from there.

Primitivity is what the action contributes to the simplicity of the model: a nontrivial normal
subgroup of a primitive group is transitive, so its order is divisible by the degree.

## Main declarations

* `TauCeti.Sporadic.Co2.instIsPreprimitive`: the model is primitive on its `2300` points.

## References

* R. A. Wilson, R. A. Parker, J. N. Bray et al., *ATLAS of Finite Group Representations*,
  version 3, the page of `Co₂`, for the maximal subgroup `U₆(2):2` of index `2300`,
  <https://brauer.maths.qmul.ac.uk/Atlas/v3/spor/Co2/>.
* C. E. Praeger and L. H. Soicher, *Low Rank Representations and Graphs for Sporadic Groups*,
  Australian Mathematical Society Lecture Series 8, Cambridge University Press, 1997, for the
  action of rank three with suborbits of lengths `1`, `891` and `1408`.
* J. D. Dixon and B. Mortimer, *Permutation Groups*, Graduate Texts in Mathematics 163,
  Springer, 1996, §1.5, for blocks and primitivity.
-/

public section

open Equiv.Perm MulAction

namespace TauCeti.Sporadic.Co2

/-! ### The two sets of points -/

/-- The set of a point other than `0`: `true` for the points `1`, …, `555` and `1068`, …, `1403`,
and `false` for the points `556`, …, `1067` and `1404`, …, `2299`. -/
private def suborbit (x : Fin 2300) : Bool := decide (x ≤ 555 ∨ 1068 ≤ x ∧ x ≤ 1403)

/-- The representatives `1` and `556` of the two sets. -/
private def suborbitRep (t : Bool) : Fin 2300 := if t then 1 else 556

/-! ### The descent -/

/-- The generator `a` as an element of the model. -/
private noncomputable def A : Co2 := ⟨a, a_mem⟩

/-- The generator `b` as an element of the model. -/
private noncomputable def B : Co2 := ⟨b, b_mem⟩

/-- The first of the two elements fixing the point `0`. -/
private noncomputable def s : Co2 := A⁻¹ * B ^ 2 * A⁻¹ ^ 2 * B ^ 3

/-- The second of the two elements fixing the point `0`. -/
private noncomputable def t : Co2 := B * A⁻¹ * B⁻¹ ^ 2 * A⁻¹ * B * A⁻¹ * B⁻¹

private noncomputable instance : HasTable 12 46 50 (s : Equiv.Perm (Fin 2300)) :=
  inferInstanceAs (HasTable 12 46 50 (a⁻¹ * b ^ 2 * a⁻¹ ^ 2 * b ^ 3))

private noncomputable instance : HasTable 12 46 50 (t : Equiv.Perm (Fin 2300)) :=
  inferInstanceAs (HasTable 12 46 50 (b * a⁻¹ * b⁻¹ ^ 2 * a⁻¹ * b * a⁻¹ * b⁻¹))

/-- The table of the numbers of steps: field `x` of width `4` is the number of steps from the point
`x` to the representative of its set. Each entry of the list holds `88` consecutive fields, the
first of them in its lowest digit, and is one digit in base `2 ^ 352` of the number. -/
private noncomputable def depthTable : ℕ :=
  Nat.ofDigits (2 ^ 352)
    [0x9887c3abaa78b676b76ab999aa898899ab979b9969898898aaa98a996a83799a98988b9b888388aba9978b00,
     0x68a69b7aaa98a6c966679476895589bababa98aa9ba6976ab97b9b68a78aa8b79898ab887899b69977c79a48,
     0xb79993bb9a69798a6658a5ab96bc99a9798c89a7b9b99979a78977a96aba978977999a7a7aa979799892a889,
     0x7999aa8aa599b8b98a798a99a994b59a8a3885a5a8b889a6a9aba88ab566a8a89999799bbab7ac995b989688,
     0x8959a79475a9a9c989a98ab66987ab968b76bc5678a9ac7b94477aa7a89ab5a99ab5ba98a8a5a1a89a4c8897,
     0x85a7a48a87b8a67b8ba89899267969877ab96a7caa99a756a758bb889588599b9b79897a9ab967aa886aa89a,
     0x9a99aaab9b99acb9ba9a798989989a48a8aa947ba78ac67aba676b7aa5807774aa96ba7a99899a8b989a9698,
     0xa88b99b87ab9a5dbb99bbaa79a8aa949bc957c6549ca895a94aa7ba8c6b9a7b9aba88ab997a5879ababbb8b8,
     0xd9996ab8ab9bb5a997aaabba89baabb9889b976ba8ba66a8b8977a6aa97a98ab96a99ab89b799cbbbab9a99b,
     0xabd896caaaaaab98cc99cbaa8aaab998bbc88aa9498b7b96b8acb979baab98cbb9dca9baaaab9aa9b6aabac9,
     0xc789abb9799a898a97b388b996bbbbb9aa77bb9a9968aa32bba5cbaaa9899ab9949b9a79aa5698978a869a97,
     0xaa5b7b7ca88979a8aaaaa99aa998b7a6976b8887ba28c99b89799bb97a468ab7778887a8889a89a1ab9aa99b,
     0x87b98887979a8899aabaa777a9aaa6ac7693a9aab77a49a9bb8b7aa5649a89999a98a868a8377bca95aba975,
     0x98b4799a89bbb8877b9b699bb97ab6aba8a5889a8672ba9a89aaaa795b787ba7976a76888a89aa9999aaa59c,
     0x978aa99abab887bb873a968a685a9874984997769a8aa9b9967a799ab6b7a98a99a898989ba9899b9888b899,
     0x99c8b98889a76589a989a8987a4c89ca9ca7bb8a178948799a86255a88aba9aa88c7b9b96a5aa99a7baa9986,
     0x6c687899b8a99aa7aba8b88a88895ccaa89a969a8c9ab9b6baa78baa8aa5ab9b59a7ccb889a859768c6aa9ca,
     0x879bb9978bb9989a97993b8ba9aa8acc7baa7ab7c9a8caba9a8aabac99bb8b9b9b9cbc6a7ac99aa487b2ca78,
     0xabaa886b9d9bb99a7b7a9bb99b6abb8a9b87b98aa999a8a7c9a989827bac8a959b9ba9a18bbacba889c5ab78,
     0x6abb9498987ba74a7b9aabaa999bb8ba8a9d78ba8bc99ab7ab8b3a5aab6a9aaaa857b9a969bbac97c9ba79ba,
     0x7b9669bba9679bb9b899ba6baa5a3ba9a9c9a89986b8c8966caa88aacb95aa6969ac7878a7a98b5a9bbac8a5,
     0xab8caacabca7aaabacc8ab8ab8b7ba99958a8a9ab8989b8b9888b65bb9989b88ababbc9cb8babba9aa7ba87b,
     0x99bba986aba9abaaaacb468ba6aa9bbab7b89b78b958a49b8bacb89aa9aa83aa6ba8a9aba48bab8bc9a997ca,
     0xba9b9a8a79b9ba4a8bbb9aba9979a77b93aa9a99a997bcaabab8a84a6b588cba9b9a69999699a6b9b9b88aac,
     0x9abaccb8c89ac9cbabc868abc79aaba5aabaa8a9b89abccc8a89978bb7899a5988897a6387a9997768968ab8,
     0x79978a89a99b99999a7ca7ab5a6abacabda9bab9a89cbb9869a8a7bb59a6b78aac9a9c8aa7cb78c6b9c7788c,
     0x0000000000000000000000000000000000000000000000000000000000000000000000000000cb97a7a8aab8]

/-- The number of steps from a point to the representative of its set. -/
private noncomputable def depth (x : Fin 2300) : ℕ := Nat.readField 4 depthTable x

/-- The finite check: `s` and `t` fix the point `0`, and one of them moves each point other than `0`
and the two representatives to a point of the same set with a smaller number of steps. -/
private theorem descentCheck_eq_true :
    descentCheck 12 (HasTable.table (s : Equiv.Perm (Fin 2300)))
      (HasTable.table (t : Equiv.Perm (Fin 2300))) 0 suborbit suborbitRep depth = true := by
  decide +kernel

/-! ### Primitivity -/

/-- The two sets have `891` and `1408` points. -/
private theorem ncard_suborbit_eq : ∀ t : Bool,
    {x : Fin 2300 | x ≠ 0 ∧ suborbit x = t}.ncard = if t then 891 else 1408 := by
  simp only [Fin.ncard_setOf_eq_sumRange]
  decide +kernel

/-- One more than a sum of some of the sizes of the two sets divides `2300` only for the empty
sum and for the full sum. -/
private theorem eq_empty_or_eq_univ_of_dvd : ∀ u : Finset Bool,
    1 + ∑ t ∈ u, (if t then 891 else 1408) ∣ 2300 → u = ∅ ∨ u = Finset.univ := by
  decide

/-- **The permutation model of the second Conway group is primitive** on its `2300` points. -/
instance instIsPreprimitive : IsPreprimitive Co2 (Fin 2300) :=
  isPreprimitive_of_descentCheck_of_ncard_eq s t 0 suborbit suborbitRep depth _
    descentCheck_eq_true ncard_suborbit_eq fun u hu ↦ by
    rcases eq_empty_or_eq_univ_of_dvd u hu with rfl | rfl <;> simp

end TauCeti.Sporadic.Co2
