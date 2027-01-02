/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.Primitive
public import TauCeti.GroupTheory.SpecificGroups.Sporadic.Rudvalis.Basic
import TauCeti.Data.Set.Card.SumRange
import TauCeti.GroupTheory.GroupAction.Primitive.Descent
import TauCeti.GroupTheory.SpecificGroups.Sporadic.Rudvalis.Transversal

/-!
# Primitivity of the permutation model of the Rudvalis group

The permutation model `TauCeti.Sporadic.Ru` of the Rudvalis group acts primitively on its `4060`
points.

The points other than `0` are divided into two sets, of `1755` and of `2304` points, with the
representatives `1` and `6`, and the stabilizer of the point `0` joins any two points of one set.
A block containing `0` and another point `x` contains the orbit of `x` under that stabilizer, so
it consists of `0` and of all the points of one of the two sets, or of both: it has `1756`, `2305`
or `4060` elements. The size of a block of a transitive action divides the degree
`4060 = 2² · 5 · 7 · 29`, which neither `1756 = 2² · 439` nor `2305 = 5 · 461` does, so the block
is everything (`MulAction.IsPreprimitive.of_forall_mem_orbit_stabilizer`). Only these inclusions
in orbits are used. The two sets are the suborbits of lengths `1755` and `2304` of the action of
rank three of the Rudvalis group on the cosets of `²F₄(2)`, but that they are different orbits of
the stabilizer of `0` is not shown here.

The two sets are not intervals in the numbering of the model, so the set of `1755` points is
recorded by a table with one bit for each point. The table was computed outside Lean: its points are
those to which the second level of the transversal of
`TauCeti.GroupTheory.SpecificGroups.Sporadic.Rudvalis.Transversal` sends the point `1`. That origin
is not used: that the points lie in one orbit is checked by the descent.

That each set lies in one orbit of the stabilizer of `0` is shown by a descent with the two elements

```text
s = b a b a b⁻¹,    t = b⁻¹ a b⁻² a b⁻¹ a b a b a b² a b
```

of the model, which fix `0`. A table records a depth for each point: the number of steps by `s` and
`t` from the point to the representative of its set, at most `15`. The two elements and the depths
were found by a computer search outside Lean. That the depths are numbers of steps is not checked:
what the kernel checks, on the tables of the two permutations, is that `s` and `t` fix `0` and that
each point other than `0`, `1` and `6` is moved by `s` or by `t` to a point of the same set and of
smaller depth (`Equiv.Perm.isPreprimitive_of_descentCheck_of_ncard_eq`). Neither the order of the
model nor its simplicity is asserted here.

The table of the sets of the points and the count of the points of each set follow the proof of
primitivity of the model of the Held group in the module
`TauCeti.GroupTheory.SpecificGroups.Sporadic.Held.Primitive`, adapted to the model of the Rudvalis
group. The points are counted with `Fin.ncard_setOf_eq_sumRange`, and the descent is not taken from
there.

Primitivity is what the action contributes to the simplicity of the model: a nontrivial normal
subgroup of a primitive group is transitive, so its order is divisible by the degree.

## Main declarations

* `TauCeti.Sporadic.Ru.instIsPreprimitive`: the model is primitive on its `4060` points.

## References

* R. A. Wilson, R. A. Parker, J. N. Bray et al., *ATLAS of Finite Group Representations*,
  version 3, the page of `Ru`, for the maximal subgroup `²F₄(2)` of index `4060`,
  <https://brauer.maths.qmul.ac.uk/Atlas/v3/spor/Ru/>.
* C. E. Praeger and L. H. Soicher, *Low Rank Representations and Graphs for Sporadic Groups*,
  Australian Mathematical Society Lecture Series 8, Cambridge University Press, 1997, for the
  action of rank three with suborbits of lengths `1`, `1755` and `2304`.
* J. D. Dixon and B. Mortimer, *Permutation Groups*, Graduate Texts in Mathematics 163,
  Springer, 1996, §1.5, for blocks and primitivity.
-/

public section

open Equiv.Perm MulAction

namespace TauCeti.Sporadic.Ru

/-! ### The two sets of points -/

/-- The table of the set of `1755` points: bit `x` is set exactly when the point `x` belongs to
it. Each entry of the list holds `368` consecutive bits, the first of them in its lowest bit, and
is one digit in base `2 ^ 368` of the number. -/
private noncomputable def suborbitTable : ℕ :=
  Nat.ofDigits (2 ^ 368)
    [0x10aae722981002d6861dba618c80f40d975d6c4e9eeac09d7a4360a09d4407c18a54271a3fc71a560089c8a61cbe,
     0x0f63df878a0500ed45eee12c22fa66c839801420ef26eb9e2cb34056104303025d4de391191879a9f2e0ecf14134,
     0x0a00570a0aad00d77b9c47456a93faa5ea1d0a9f06840322783ab4b960a415631a0150f0285cb44c6d15da4855de,
     0x605032f2d97b76b3104c9258da78f1900685475e4c9074e85689a0df8783a1e001db172aaa008043612181929380,
     0x5d8ed31df49c451155e0a00297a740a0343083485517c49762680d3303d6732b4bb7d531706faeeded086f406e0c,
     0xc6f01059c8e1046001439106917704dc892bab944b06154d5151936dfc5c4959050acf1282d5ec3c4fca692692c5,
     0x115000285c87113043269d09f91100d5653ce95c030464b72404aa0da7d6b37807aa4dbaf2d2b5896719a8b81e46,
     0x026d33cf1f726a48414a18955fd095ce4f313c824012114585b5bc236aa1b256c3a857419324a5b062b0826d449d,
     0xa6a97ba22455c0283a0ab5696f2162e07e476657c75cc265ba4767c5119203d76209784605314619e028224b9f45,
     0x700e8344005093392694868c93409c86a371e98b1181116964cae15d346229d026ac66d0f50c06fea82284c2c924,
     0x0df0b3a53a4912d63c47011654584caa2570418fe6a13f170247171b8802c390c5f210313ef09160de11a3e548db,
     0x00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000262]

/-- The set of a point other than `0`: `true` for the `1755` points of `suborbitTable`, and
`false` for the other `2304` points. -/
private noncomputable def suborbit (x : Fin 4060) : Bool := suborbitTable.testBit x

/-- The representatives `1` and `6` of the two sets. -/
private def suborbitRep (t : Bool) : Fin 4060 := if t then 1 else 6

/-! ### The descent -/

/-- The generator `a` as an element of the model. -/
private def A : Ru := ⟨a, a_mem⟩

/-- The generator `b` as an element of the model. -/
private def B : Ru := ⟨b, b_mem⟩

/-- The first of the two elements fixing the point `0`. -/
private def s : Ru := B * A * B * A * B⁻¹

/-- The second of the two elements fixing the point `0`. -/
private def t : Ru := B⁻¹ * A * B⁻¹ ^ 2 * A * B⁻¹ * A * B * A * B * A * B ^ 2 * A * B

private noncomputable instance : HasTable 12 70 58 (s : Equiv.Perm (Fin 4060)) :=
  inferInstanceAs (HasTable 12 70 58 (b * a * b * a * b⁻¹))

private noncomputable instance : HasTable 12 70 58 (t : Equiv.Perm (Fin 4060)) :=
  inferInstanceAs (HasTable 12 70 58
    (b⁻¹ * a * b⁻¹ ^ 2 * a * b⁻¹ * a * b * a * b * a * b ^ 2 * a * b))

/-- The table of the numbers of steps: field `x` of width `4` is the number of steps from the point
`x` to the representative of its set. Each entry of the list holds `88` consecutive fields, the
first of them in its lowest digit, and is one digit in base `2 ^ 352` of the number. -/
private noncomputable def depthTable : ℕ :=
  Nat.ofDigits (2 ^ 352)
    [0xcabad9cedb8bcddbbcdd9c98c9dbbb9c9b9bbb99aaca5cb7ba79aacadbacc59abab9ab7ba9c8a9cb909ca300,
     0xc9bace8ca8bcb88ac8cabd6cba9b9caccba46bae9cdbcaccaabcdb8c8a9dcccc99dcbccaaaa988cbdccc8dbc,
     0x6dc7959c2badbaa88cca8ccbbc9dc8abbc8bbacc89a896dccdacc9bca7adcdac6cabddbcaabc7cabbbbb9b9a,
     0xbe9dacbb9bcaba89bccc4b89dbb3ccadde9beecaa9cd7adaaac7884dcebbcabacb79aabbdbbccbb94cabaade,
     0x997ebcba9cbba9bdb6eacccccd8dcabacb7bcacaa9debd7eb9a6cccdcdbbc6cccc4cbaabd4adbc99da9cbd97,
     0xbb89cca89adbbadc9ebbc5ac7d8ad9b9baa7ab94b84baabb4999ad76babcababc89a9ad9bddcab9bbbba7c8c,
     0xca99cdb9ccccc958bbe6bd97acbd66cabddccb8accacd3ccbcb8b89dab58d8bd5bbdaabdd8acdaaabb9c9d89,
     0xa9995cbaabb9cdac5db79cdd87d8cac8987dbd76d9bb9caacc9cca7bb8abb9baca6898ca98abb7a5ab9da7aa,
     0xc4b98aaccaaca9adbc8bb8b3b79b98b8cbbb8cdbbcb87da7cacdc8dac899acced6ba8dddbacab796ab9ccabd,
     0xe9bb949ca8acdacacbcbaebaabbcc8dbbcadcba7ddc3dc7db9dbecdbbba9c6c8c9cdca779dea7bdcb6ce9cba,
     0xcccbbcbcbacc8b8bcc8cabcd5bcacb496da99ba99bacad7bbe4bccb987bbda86a8acdcbd7a9bdcdebdb9aec7,
     0xbb68cc8ddbecedbcccac7bbcdacccbebac9abdabbdb7cedace8abcab8bb8ea8dc9cbbbdcb9a588cd9c7aabde,
     0xcdbbdda9a8b9b9bc9ebaaadbabad7c8c598bd8d4cbabac5abcbcbbbb93a98b96eadc9cab5cb9aaa89bcaabcd,
     0xdb9abcabdbc1caadcb8ebeb97ecdadcbc78dac5dc876adc8dbcc98abaca9bbbadac9c87dc9caac8dba9b5c9a,
     0xbebdbb9caebdb9cd9cebbbbcbccdcccaa49abcabb6a9ba6dcbbe9bc8bbb9c99c58adc9b98cabbcabcbacbbaa,
     0x6c5aabccd9bbcdc99bbd7bed69dcbab9cbbc9dc6d7acbccbbbbdcbbc8acca86b97ccbedbc9d9cccb9b57dcb8,
     0xd99aa995a9dc8c9ba6db9ab6898dbcadccbc6bbcdacd8ababae9e9aeaa8becbbdb6cccb9a7aacdcab98996b6,
     0x9c4b8bbbbbbc8cccc8eaac9c9cc9ac9a66c81dddccaa93bc89bb8a7bda7c86c9ba9c7d49bdaacd7a4bb9a8a9,
     0x9a6cc8abb9cbbadc96ba9c7999d8c9baeaabcccc8b9accccbc9eb3ebcdacbcbbaa78b9aa6babdddbababbb9b,
     0xbccbabd7baaa8bbbbcacc99bd9dbadbad9bda99db6b9bbb7bd9adcbba9aecbdbaec9b9bb9c8d9cdab8a95bb9,
     0xcca7b8d8c9db779cba9cc97ceb9b4caca9aa9a9bbddb48bdaacabb77cbc8bd69caabb99e9aa97cbcdad9cbcc,
     0x9ccbd679daabaca9acaab77cbcc9c8aaaad8ddbc6c87daadcbed6bd85b5abb9cbd6b97eddb8abd7bcddabbaa,
     0x2ad58bdba496cac85bccb9cb8ccbbadbcbbaaa696c99aab5cdbaaa97a9adac88db8c996b9bd995bbacc7bc8b,
     0xc9bdadcddcc869cb8ac8b7e78dceb9dadad7abd99bbc7baabcaa4abd79eb9bbabcdd688ae7bca8db99a9daac,
     0xbbacdcaaccdbccb3daeabbebc7bd94adb9ccf7cdab9aca8dca9bb9bdccdc928decbcc9dadbdad8a9a77bcad9,
     0xbea8b9c3acb9aab3ba98ac7cbcdacdbb9cc9dbbd996cdd76a7cc9b769ccbddadbba99c3bb9cbcda8bdcdd81b,
     0xadad988dacacbcaaedafc8ac9c79ac8de999daad5b97db89ad5cb68acbaabaad9bcaa82dbba9cddbbc9abb8d,
     0xc88beaa88abba6b78c9ce89babddb69db9c98cc6a7a8d6cddddbcca9c79e9ca89dbdc8d8bcc7aca9d8cbd8b7,
     0xe3bac8dbcaadbadbbcacd8a2ccbba87ccb599dac8bdbacc578db68accab56baccecaccc6c99ad9aa986cd88d,
     0xccbb9ccebc9a8dbbcabeebd9aa9acacad8abbcbcb869accabbccc9bbcdada9ddbcb99dd9db7687aaabeeabfa,
     0x9b9cabababda9ac78ac9eb9ba9aba9cda99ba7abeac9bd9ba94a79d2bdbababc9bc8ddaaab4868a6ab7dc7bb,
     0xcddcca797b69bcd9aecbbcdb89b9aabdcada99bda898bb8bb887bc79ba897c7bbaabbccdc9dd8a8ccb9bacbb,
     0xd9cbacd9cac985dca5bb7babedcbab8ccabbb87dbbdccca9c89bdb7cb8d9dcbcbaeaa8aa2abcbc9987dddc8c,
     0xc97d8ba89bdacbbc94cbcab8cba9aadbccda9a9bca8abd8b9bcc7cbcabb989b5caec8d6adbdba9ab98cac5bd,
     0xbbddcbdabcd9ba6adcaaaa9cbbc79dbbbdbbdbaa8c9bcbb67ebca888b9daabada6c6d6cccdbb79789bbbcca9,
     0xbcb99a6ca99b8dc9c79a898abacc9ecdce9cca7bdcca8accab8a88becc6debbbebb57ddb8adeccb8bb9caaa7,
     0xba5cadaad9bcc6cbd896bdd9dbd9b687dcacc8cabcbacbbadbdca9bbabcd9badbaba6aac8aacaa9bb6fbdccc,
     0xcabb78ccddbad9998caca8ec8cb8d798adeccabaabccb8b9abbbabecb9dd87d8c4dcbbeb9d87acaaadbd9eba,
     0xc6cadb86c9aced8e9cdbbcca28bd8cbdccacca87bdb9cac9cda79a86aac5da7abd84edbaabdbddbbcca86bac,
     0xa98bc9c7cdacdcb8babcb8ccbdbccbac959db78a7aab6bbccbc9979accfdaacc8dbab7bbc87bbcbcc39e9aca,
     0x7ccba7eceb599b7d77dddba9cabbbcbdb5ac7bb99cddab9aceacdb7bc8ae89abbbbbc9caccd75a9bdba5ab8a,
     0x9cb7cccdecccccbacacaccbbcbec9bcbdb8db8baacca9bbc7b75ccdccd7ddcc9eb9dbda8bbcacaba7bb9c9ae,
     0xaabbdbcccedcaaf7a9e5b98acbabadbba58b999cdc8ccc7b89bb8ca9abdd8dd9ddbbba7cba7ccdc9a7c99bda,
     0xc8c9a9c8aaaedb98bccdca89bb8aa9bcdcabc5cbac9bcbdceabddb8ccb8c969dbbcb6a95bcbcbccaabbcaab9,
     0xbbdac78cdcadaaabacd8dbd9dbacebdbaecbeccacc8ebbccac7ccbce8cac9ca996b3ababcacd9c7b7cdabb88,
     0x9dabc8eddba89bdd7acbb9938cbabbbbcb7b999eadc9add8a7dbbca6dcb1dacdcdd89bd9bcddd7b99a5dccec,
     0x0000000000000000000000000000000000000000000000000000000000000000000000000000cbc8aa6bba5c]

/-- The number of steps from a point to the representative of its set. -/
private noncomputable def depth (x : Fin 4060) : ℕ := Nat.readField 4 depthTable x

/-- The finite check: `s` and `t` fix the point `0`, and one of them moves each point other than `0`
and the two representatives to a point of the same set with a smaller number of steps. -/
private theorem descentCheck_eq_true :
    descentCheck 12 (HasTable.table (s : Equiv.Perm (Fin 4060)))
      (HasTable.table (t : Equiv.Perm (Fin 4060))) 0 suborbit suborbitRep depth = true := by
  decide +kernel

/-! ### Primitivity -/

/-- The two sets have `1755` and `2304` points. -/
private theorem ncard_suborbit_eq : ∀ t : Bool,
    {x : Fin 4060 | x ≠ 0 ∧ suborbit x = t}.ncard = if t then 1755 else 2304 := by
  simp only [Fin.ncard_setOf_eq_sumRange]
  decide +kernel

/-- One more than a sum of some of the sizes of the two sets divides `4060` only for the empty
sum and for the full sum. -/
private theorem eq_empty_or_eq_univ_of_dvd : ∀ u : Finset Bool,
    1 + ∑ t ∈ u, (if t then 1755 else 2304) ∣ 4060 → u = ∅ ∨ u = Finset.univ := by
  decide

/-- **The permutation model of the Rudvalis group is primitive** on its `4060` points. -/
instance instIsPreprimitive : IsPreprimitive Ru (Fin 4060) :=
  isPreprimitive_of_descentCheck_of_ncard_eq s t 0 suborbit suborbitRep depth _
    descentCheck_eq_true ncard_suborbit_eq fun u hu ↦ by
    rcases eq_empty_or_eq_univ_of_dvd u hu with rfl | rfl <;> simp

end TauCeti.Sporadic.Ru
