/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SpecificGroups.Sporadic.Held.Basic
public import Mathlib.GroupTheory.GroupAction.Transitive
import TauCeti.GroupTheory.GroupAction.Stabilizer.Sift
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Bits

/-!
# A lower bound for the order of the Held permutation model

The permutation model `TauCeti.Sporadic.He` of the Held group on `2058` points is transitive and
has at least `4030387200 = 2¹⁰ · 3³ · 5² · 7³ · 17` elements, the order of the Held group
(`TauCeti.Sporadic.He.instIsPretransitive`, `TauCeti.Sporadic.le_natCard_He`). Through the
surjection `TauCeti.Sporadic.exists_surjective_He`, the group presented by the presentation of the
Held group has at least as many elements whenever it is finite
(`TauCeti.Sporadic.le_natCard_group_He`).

The bound is the easy half of the Schreier–Sims order computation. Along the seven points
`0, 33, 78, 91, 658, 7, 1` the stabilizer chain of the model has basic orbits of lengths at least
`2058, 136, 36, 10, 4, 5, 2`, whose product is `4030387200`: for the `i`-th point `p` and each of
the listed number of points `x`, there is an explicit word in the generators `He.a` and `He.b`
that fixes the earlier points of the sequence and sends `p` to `x`. The words at one level thus
lie in the corresponding member of the stabilizer chain and move `p` to distinct points, and
`Subgroup.prod_length_le_natCard` bounds the order below by the product of their numbers. The
first level consists of a word for every one of the `2058` points, which is the transitivity of
the model.

The words were found by a computer search in the Cayley graph of the model. They are private
computation data: only the kernel-checked evaluations of the words at the seven points enter the
proofs, so nothing depends on how the words were found.

That the model has at most `4030387200` elements, and hence exactly that many, is shown in
`TauCeti.GroupTheory.SpecificGroups.Sporadic.Held.Order`. The lower bound is the half of the
comparison with the presented group that concerns the model: a surjection from a finite group
with at most `4030387200` elements onto the model is injective, so a proof of
`Finite SporadicName.He.Group` together with a bound `Nat.card SporadicName.He.Group ≤ 4030387200`
would identify the presented group with the model and give the exact order of both. The
finiteness is needed separately, because `Nat.card` of an infinite group is `0`.

## Main declarations

* `TauCeti.Sporadic.He.instIsPretransitive`: the model is transitive on its `2058` points.
* `TauCeti.Sporadic.le_natCard_He`: the model has at least `4030387200` elements.
* `TauCeti.Sporadic.le_natCard_group_He`: the presented group, when finite, has at least
  `4030387200` elements.

## References

* R. A. Wilson, R. A. Parker, J. N. Bray et al., *ATLAS of Finite Group Representations*,
  version 3, the Held group `He`, <https://brauer.maths.qmul.ac.uk/Atlas/v3/spor/He>.
* Á. Seress, *Permutation Group Algorithms*, Cambridge Tracts in Mathematics 152,
  Cambridge University Press, 2003, §4.1.
-/

public section

open MulAction

namespace TauCeti.Sporadic

namespace He

/-! ### Words in the generators -/

/-- The element of `Equiv.Perm (Fin 2058)` given by a word in `a` and `b`. The word is encoded by
a natural number: its binary digits, least significant first, are the letters (`0` for `a`, `1`
for `b`), followed by a terminal digit `1`. The element is the product of the letters in that
order, so the last letter acts first. -/
private noncomputable def word (w : ℕ) : Equiv.Perm (Fin 2058) :=
  (w.bits.dropLast.map fun t ↦ if t then b else a).prod

private theorem word_mem (w : ℕ) : word w ∈ He := by
  apply Subgroup.list_prod_mem
  intro g hg
  obtain ⟨t, _, rfl⟩ := List.mem_map.mp hg
  cases t <;> simp [a_mem, b_mem]

/-! ### The points and the words of the seven levels -/

/-- The sequence of points `0, 33, 78, 91, 658, 7, 1` along which the stabilizer chain is taken,
continued by `0`. -/
private def basePoint (i : ℕ) : Fin 2058 :=
  Fin.ofNat 2058 ([0, 33, 78, 91, 658, 7, 1].getD i 0)

private theorem basePoint_zero : basePoint 0 = 0 :=
  rfl

/-- The words of the first level: field `x` of width `24` encodes a word sending the point `0`
to the point `x`. As for the tables of the generators, the fields are packed into one natural
number, which the kernel reads by binary arithmetic. Each entry of the list below holds fifteen
consecutive fields, the first of them in its lowest `24` bits, and is one digit in base
`2 ^ 360` of that number. -/
private noncomputable def firstWords : ℕ :=
  Nat.ofDigits (2 ^ 360)
    [0x006bf5006ada00356d006adb0036f5001b7a000dbd0000fe00001f00000f00000700000300003f00007f000001,
     0x0000d500006a00003500001a00000d000006001b5f000daf001b5e0036bd006d7a006dd500db550003fa0001fd,
     0x001ab5000d5a0006ad00035600003e00007d0000fa003ebf001f5f003ebe007d7d00fafb0006ae0003570001ab,
     0x0000fb00375d006eba01bb5b00ddad01afdb00d7ed00dbf5006dfa0036fd001b7e000dbf0006df000dbe00356a,
     0x01baea00dd7501ebd703d7af07af5f00f7ae007bd7003deb001ef5000f7a0007bd000f7b001ef70003ee0001f7,
     0x0001ef0003df0007bf000f7e01fd5500feaa007f55003faa001fd5000fea0007f5006fdb00dfb700d5b500fafa,
     0x01eedb00f76d01eeda03faaa0001f6007dbf003edf001f6f003ede001eea000f750007ba0003dd0001ee0000f7,
     0x0035bb001add000fef0006de000fbf001f7e036af706afb50357da01abed00d5f6006afb00357d006afa00ddb5,
     0x001fda000fed001fdb003fb7007f6f00fede0fb7df07dbef03edf70377bf000dde001bbd00377b006ef6006b77,
     0x007d5f003efd00001e00003d00007b007bbf003ddf001eef003dde007bbd006fb600df6d00f57d007abe003fb5,
     0x003dbf001edf000f6f001ede003dbd007b7a07ad5603d6ab01eb5503d6aa06eef601ebda01fd5600feab003eaf,
     0x01bafa00dd7d000dfa0006fd0036ea001b750036eb006dd600dbad007d6b003eb5007d6a00037e0001bf0000f6,
     0x0000df0003fb0007f601fdbf00fedf007dbe0356de01ab6f0356df06adbf001ab6000d5b000dbb001b770036ee,
     0x0006bf06dddf006f7d0037be01abd500d5ea006af500d5eb00ddda000dee0006f700037b0001bd0000de00006f,
     0x006dd7003d56001eab000f550007aa0003d50001ea0000f500007a006ad700356b006ad60035fa001afd000d7e,
     0x000fad0007d60003eb0001f50003ea00fabf01abf700d5fb006afd00d5fa006ed700ddae007aaa003d55001eaa,
     0x003dda001eed003ddb007bb6037aef006f7e00defd0037ae001bd7000deb0006f500037a000def0007f7001f5a,
     0x036aef01b57700dabb006d5d00daba00f5fa01ebf5003dee0003de00001b00003600036f00f556007aab001efd,
     0x007d55003eaa001f55000faa0007d5001ebf003d7e007afd01b57603ef6b0007be000f7d001efa003df5007bea,
     0x01f55500faaa0007df0003ef0007de000fbd001f7a03dd6d01fdb700fedb01fdb6001f56003ead007d5b00faab,
     0x003ef7001f7b03d7ef07afde07deba03ef5d01f7ae00fbd7007deb00fbd603ded701ef6b03ded607d55503eaaa,
     0x0006ef006ef700ddee006fbb0037dd001bee000df7001bef0037df006fbf00df7e01f6ee01eef500f77a007dee,
     0x000dd7001bae0356f701ab7b0356f501ab7a00d5bd006ade00356f006adf00d5bf00003700006e0006d6000ddf,
     0x00d5b701ab7d01ad6d00ddb6006edb00376d006eda0001b700036e0006dd000dba00375a001bad000dd60006eb,
     0x003edd007dba00f7de007bef003df7007bee00f75501eeaa0f755707baab03dd5501f7bf00fbdf01f7be01ab6e,
     0x00035e003ddd007bba00db7e006dbf0036df006dbe07ddaf01bbd700ddeb01bbd607ad5b00d6ee00fb77007dbb,
     0x001adf0035bf0000d6001b55000daa0000d700006b0037bf001bdf0036ab001afa000d7d0006be00035f0001af,
     0x037bee01bdf7037bef0357aa001baf00375f006ebe00dfaf0037eb006fd700d6f5006b7a0035bd001ade000d6f,
     0xdeb77d1f6fbe01f6fb03edf601ed56001f76003eed007dda00db7d07aabf06d7770376f601bb7b00ddbd01bb7a,
     0x000dab0006d5006ebf006b7b00f57b01eaf601b776036eed06dddb0dbbb60f577e1eadb61eb7753d6eea6f5bbe,
     0x01b6fa001b6f000db70006db001ab7006dfb0035fb0036da001b6d000db601b56a00dab5006d5a0036ad001b56,
     0x036eef01b777036eee0ddabe06ed5f01af7600376a006ed500ddb701bb6d006bf6003d7b007af606dbea036df5,
     0x007f5b003fad001fd6000feb001fd7003faf006daa0036d5001b6a006dab00db5600d5be006efb00ddf601bbed,
     0x00dddb006eed00377600f7d500f57a01eaf503d5db01eaed00f57607ab6b03ebb7006eb60036d6006dad00db5a,
     0x0dfbd703d5f600dab6006d5b01b5d7036bae000fba0007dd0003ed0007db000fb7001f6e00db6a01b6d501bbb6,
     0x1eedef07ad7a0f5af501eede00f76f007bb7000db50006da006bd600db5f007b6f00df76006fba0dfbd606fdeb,
     0x00377d001bf7000dfb00036a001af6006d5f00dabe007aea003d75001eba000f5d0007ae0003d70007af000f5f,
     0x006ed600376b001b6b00375b0000db0001b6006fda0037ed001bf600d6b60035ad006b5b001aba003575006aea,
     0x0000da0036bf006d7e0037ea001bf50001be01adf700d6fb006f750006b7000d6e00fb7601af7700daf7006d7b,
     0x07abbe0f55dd1eabba3d57751badda037aee01bd7700debb006f5d0037af006b7e00d6fd01adeb00036d00006d,
     0x0035be003fae007f5d00febb01fd7703faee06fadb037d6d01beb600df5b01beb7037d6f03d5ba01eadd00f56e,
     0x07d6da07f5dd0febba0f5df51ebbea376f7e01f5d6037dfa01befd0036ba001b5d000dae0006d700feba006b7d,
     0x03ebb6003dae007b5d00f6ba00d7ba01adee01bd6a00deb501bd6b00dbae006fae01f5b700fadb01f5b603eb6d,
     0x003db7001edb003db606ed5e0376af001bb5000dda00f7ed01efda006f5a00d6bd006b5e07add703d6eb07add6,
     0x001abd000d5e0006af001bb6000ddb0006ed037ad600dbba01b775036eea036bbe07d77d03ebbe01f5df007b6e,
     0x03eed7006db50ddbaa06edd5036ef601b77b00dbbd00f575007aba003d5d007abb03d5da036bbf06af5500357a,
     0x003eea001f75003eeb007dd6006eee00d5da00035b0001ad00035a00d6bf00dafd006ddd0036ef006dde036bb5,
     0x07dd750036ae001b570001b500036b0376ea01bb7500ddba006edd00376e001bb7001b7d006bdd0035ee007dd5,
     0x001eaf003d5e007abd0000dd0001ba00375e000d5d001abb003577006aee01bd6f00deb7006f5b0037ad03eeba,
     0x0d5f6e06edee0376f7006ede00376f006edf00ddbf0003760001bb0036bb006d7600df6f006fb70037db003d5f,
     0x00037d0006fb000df600daed01eb7d00f5be007adf003d6f007ade00f5bd01eb7b000f560007ab07aafb0f55f7,
     0x007def003df600fbad007dd700fbaf01f75f03eebe0f6ed707b76b03dbb5036adf06d5bf001af7000d7b0006bd,
     0x0d5fbf00357e001abf000f760007bb01eebf03dd7e036daa0035eb001af5001afb0035f6001ed5000f6a006bd7,
     0xd5d7770df7ba07b7be03dbdf01edef00f6f7007b7b00f6f601eded03dbdb001bea000df50006fa000d5f0dafdf,
     0x001ad5000d6a0006b50035f7006bee03ebaf01f5d700faeb03df7607beed0f7dda1f75ee1f76d66fb5f76aebbb,
     0x06d7ef0dafde0faafb0f6d5d001abe06d7ee0f5b7a0d5f6f06edf707b6ae03db5701edab01b75d0035ae0035aa,
     0x007b5b00f6b701ed6e00f7af0037ba01abaa00d5d5001f5700ddab006f5e00debd01bd7a06eded01abee00d5f7,
     0x003ebd007d7a03d5b5001eee0035ef006bde00d7bd01af7b00f6be007b5f003daf001ed7000f6b001ed6003dad,
     0x0f557d07aabe03d55f03daed01ed7606adeb0357d706afaf000fbe001f7d003efa007d5a000fab000faf001f5e,
     0x00f6eb01edd6036d6b01eaaf00f55701ebaa00f5d5001ebe01eb7a07adbd0f5b7b07aaea0f55d51eabaa1eaafb,
     0x01eafb03d5f707abee07ad5a07bb7e07aeee03d77707aeef0f5ddf03ddbe01eedf01badf01bb5703dbae01edd7,
     0x03d75601ebab000375003576006aed001eda003db5007b6a03d57b01eabd00f55e007aaf00f55f01eabf006eea,
     0x0faaf5007d6e003eb7001f5b0007d7007bf6003dfb01efbf00f7df000f6d0007b601beed001bdd07abef07babd,
     0x01ebbb1ebbbe377bda3dd6fb1eeb7d3dd6fa7badf53d57ae7aaf5d7d6ef73eb77b1f5bbd0fadde07d6ef07d57a,
     0x003ebb007d76006eb700dd6e375bbf1baddf375bbe0f5aae0debae006aeb00d5d701abae0f5ddb07aeed03d776,
     0x007d7b00faf603faed01fd760faf6f1ebb6d1eeaea0f757507baba03dd5d01eeae00f75701eeaf000fae001f5d,
     0x00f6bb00d7bb03d76d07aedb06fb5e0df6bd1bed7a0faf6e3ebbbd1f5dde0faeef1f5ddf06f5d600faee007d77,
     0x1b77ba0debb607ab6f03d5b707ab6e0f56dd03d6de06afb70357db03d6bf000f5a001eb5003d6b007ad6003efb,
     0x01edfa03d7ee01ebf700f5fb007bdd00f7ba00faf701f5ee01edae07b5ed03daf601ed7b03daf706ddee0dbbdd,
     0x00dd6f00dbbb01af7a035ef6037adf06f5be03d6be07ad7d007f56003fab007dfb00fbf601ef6a01edfb00f6fd,
     0x03eebd01f75e06ef7d07d75d0faebb0f6bda0dbbaa0f6bae0d5f570db5ef0dbbda1b77b500db5e006daf0036d7,
     0x00d5f503ddd701eeeb03ddd607bbad0d5d7506aeba03575d001ad600db6b00f7dd01efbb03df7707beef07dd7b,
     0x00f77500f6d706ddd501f5db01edaf003daa0376eb006b7603fabf01fd5f00feaf01fd5e0377be07b5d701abea,
     0x01badd006ef500ddea000dea01f75a01ebeb00f5f5007afa003d7d007afb01eb5b0376fd06edfb0ddbf701eeea,
     0x000d6b001ad70001ed0003da00f6bf007b5e00f6bd06f5ef06afdf00d6f701bd7b037af706f5ee07d57d0f76eb,
     0x01bbae00ddd7003775006eeb003d5700f6aa00f7bb01ef7601f7ba00ddde01bbbd03777a03dafb01ed7d0007b5,
     0x00037701bbdf00ddef01bbde0377bd06ef7b00f756007bab003dd50357ef06afde03eb7a01f5bd00fbae036aed,
     0x007d6f00fade0f5dba07aedd03d76e01ebb703d76f03fad603d7aa01ebd500f5ea01ebea001ef6006d5e0036af,
     0x00f7b5007bda007bdb003ded007dea003ef5000fbb001bbe01f76f03d7ad01ebd600f5eb007af501f5bf00fadf,
     0x07bb7500f7ef01efde03dfbd03ddd5000f5e01f7ed01eedd03ddba01fd5701ef6f03dedf00f77e01f7b503edf5,
     0x0ddef61bbded1eb5ee3d6bdd7ad7ba3d77de3d6ead1eb7560f5bab0f775b1b77570dbbab0debdd1bd7bb03eabe,
     0x03dbb707b76e1eb5af1fd5ad0fead607f56b0f6db60f5daa07dfb603efdb003ef6007ddb00fbb701f76e01eead,
     0x00d7dd07defb0f6db707b6db01b57a00dabd01f76a00fada007d6d003eb600fbb601edb500f6da03dbb601eddb,
     0x007d57003eab003d7a001ebd3eb75f07bade01f5ba03eb7503eb7e07d6fd07af5603d7ab01f56e01f75d03ebae,
     0x03775d00fbda007ded01f6fa00fb7d007f6d00feda007bbe00f76e00f5ed01f7af0faaef07d6d60fadad00faae,
     0x01bef5037dea0df75b1beeb70f5bda1eb7b50f6bf707b5fb03dafd01ed7e000f7703777b06eef70dddef00fab7,
     0x001eae00f57701ad7d006fdf0037ef00fbdd0035af006b5f00d6be03d75707aeae00f7b700df7b006fbd00df7a,
     0x006fde0faf6d07d7b606fdef0dfbde1bf7bd1edb750f6dba07b6dd03db6e01edb703db6f07b6df001bba000f57,
     0x00daeb01b5d601f55f0f6d6d07b6b603db5b01edad03db5a01befb003fb600feb5007f5a007f5700deba01bebd,
     0x1fd5ab0fead507f56a03fab501fd5a00fead00fad700df7d006fbe06fabb01eaba00f55d007aae00daea006d75,
     0x07d6eb0fadd70faeed07d7761ebbdb0f5ded1b56ef36addf6d5bbe36d7ae0db5eb1b6bd736d7af6daf5f3fab57,
     0x00faaf01f55e3d57ad1eabd60f55eb07aaf50f55ea1b6bae0db5d706daeb0db5d66daeb56aebaf3575d76aebae,
     0x007b6d007bf7036bf701b5fb0f5afa1eb5f53d6bea7ad7d76fbadd7add5a007b7500f6ea07b75503dbaa01edd5,
     0x00f7ee1f5baf3eabb51f55da7d577603d77a07aef50f5deb1ebbd61f76d70fbb6b07ddb50fbb6a01edb600f6db,
     0x06d5bd036ade01b56f07bf7b0dbbdb06dded01ebdb03d7b603eedb01fd6b00fbb500fadd00f6d5007d75003eba,
     0x06fb5d00f6ab007b5503ddbf03ddbd07bb7a0f6ed60f7ef70faef507d77a1b6baf1eabd536adee1b56f70dab7b,
     0x0df7ed06fbf6037dfb06fbf70df7ee1ebbaa0f5dd50003db0007b7000f6e03dbbf01eddf00f6ef01edde037dae,
     0x1f5d76007f6e007b7e0001eb01ebbf00f5df007aef00f5de01ebbd03d77b07aef70f5dee1eabd701b57b07bafd,
     0x01eeb601abd607aed503d76a01ebb500f5da007aed003d76001ebb0003d601eb5603d6ad007baa03daf501ed7a,
     0x0006ee000ddd0037de00f75e007baf00f75f01fdb503fb6a07d6ed03eb7603eab507d56a03dd6e01eeb700f75b,
     0x0f75fb0f6f5f07b7af01edeb03dbd701fd5b00f5ab01bed600df6b006fb500377a003dd7001eeb00dddf007b5a,
     0x03dbbe01b56e036add03db6d000d7a1eddae01f76b007bad003dd601b5dd00daee0ddbda1b6baa00f6d603dd5e,
     0x0fbaf7001efb0037da001bed3575dd1abaee0d5d7707bbab01fdba00fedd07defa03ef7d1f55dd0faaee3eb77a,
     0x03d6bd01eb5e007ad700f5af01eb5f01f5af01f76d03eeda1befdd37dfbb36eeae036eeb06ddd70dbbaf1b775e,
     0x037aed01bd7607b5da1abeaa0d5f5506afaa0357d501abef01b6b50357df06afbf01abeb00feae03d76b03eb5f,
     0x01f5de00faef037aeb06f5d70037d7001beb0037d601b5de00daef006d77007b6b006faf00df5e06f7de06f5da,
     0x003d6d001eb6000f5b0007ad0db5d506daea036d750deb7606f5bb037add06f5ba03d6f603d575037d5d06faba,
     0x07abb701eada00f56d007ab606f5db0debb70f55db07aaed03d57601eabb03d57707aaef01eb6e00f5b7007adb,
     0x001eb7003d6e0f5bbf1eb77e1eabb73d576e376fb56edf6a7dbefbf5bab507add507adb503d6da01eb6d00f5b6,
     0x07ab7603d5bb006fad00ddbb3db5aa3faef637ef761bf7bb07aafa03d57d003777001bbb0f6d6f0ddbdd01eabe,
     0x6daebd36d75e37daf51bed7b1eedea01ebb600f5db006eef0feddf07f6ef07bb7b0f76f63eedae1fd77501b5df,
     0x6d5bde36adef03d7b707aeea07b6b706edef0ddbdf1bb7bf0febbf07f5df03faef07f5de0febbd1fd77b3faef7,
     0x1abaeb0ddbf600f6b60f56db07ab6d0f56da0dbbae001bd601bd6e03daea37addf1bd6ef1beeb537dd6b6fbad7,
     0x03fb750df75a06fbad037dd601beeb00df7501b5da06d776036bbb3edf7d01ed7501bb7e1ebb5f0df5b60df75f,
     0x6b5edb35af6d1ad7b60d6bdb1ad7b70357de037aea01bd7507f6d5001ead0037d500faad01f55a0fedab07f6eb,
     0x01beae00df571beb6d0f6f7d06fbdd037dee01bef7007d561f5eda1fd77e07d7b703ebdb00dfbd01bf7a3d55f6,
     0x1ed7ae7d6d6a7badf601edda00f6ed07adba07aaee007ab7003d5b37d6db01b6ba00db5d006dae01eb6f03d6dd,
     0x1f5dd70f5db603d77501ebba00f5dd007aee003d7703d77e06fb5a037dad0df6bf0dddee00dab707b6b50f6d6a,
     0x07aed70f5dae06fdee037ef701bf7b037ef607ab77036ef701bdfa1b776e07aded0f5bdb1eb7b71efbb60f7ddb,
     0x1bd7770debbb1bd7760f576e00faed01f5da00defb0ddbd70df56b1bead71eadba1eb55e0f5aaf07ad570f5daf,
     0x07dd7d0fbafa0feb5d1bbbdd00f5aa007ad5035afb06b5f60df6ba0f6d6b07b5f606afad0d5f5a0dbbb737aeee,
     0x00f6f50dd6ed06eb7600f5ad06f5d5035af606b5ed0f5b751eb6eb007b763d6abe1eb55f0debaa003d6a0f5dda,
     0x06aebb0375bb06daf50db5ea03eb6e1eb5ef07d77703ebbb01f5dd03ebba07d7750faeeb07b7bf003dba001edd,
     0x3d77bb037d5b01bead00df56006fab03eabd07d57b003dbb03dbde07b7bd0f6f7b03d5b606f7db037bed03daef,
     0x1ebbef0f5df71ebbee3d77dd07d6bf1bb7be0fadd60f76f50f55f50f5df6007b7700f6ee0ddbed06edf61ebbdd,
     0x0f76f70dab7607aefa01eaef03d5df07abbf036d7a01b6bd0dd6ef07adb707b5eb07aefd0f5dfb7aefbf3d77df,
     0x07ad6b0f5ad71bed7d0df6be0f6dbe36ef6a7aeeba3d775d1ebbae0faaed07d57603eabb07d57703eb6b01f5b5,
     0x01bdf603fb7707d6d70f5af701fdbb03fb7607badf03dd6f37dd6e0ddbae06edd701bed706fb5f01eb5a03d6b5,
     0x1f5def0faef707d77b7aaf553d57aadab7bd36d7aa06fdea037ef50f6bd76fbdde37deef01eadb06afab0d5f56,
     0x07aaeb03d6ef01eb7703d6ee06daf6036d7b06fbaf0df75e0df56a06fab5037d5a1ebbf606edeb0376f506edea,
     0x1bd76f03ebbd01ed771bd6ed1abeab35af6e07addf007add00f5ba01ad7b1eabee03fad707f5ae3d6beb0f55d7,
     0x37dd776fbaee03d6db0ddbaf06f5dd00ddbe01ebbe06d5bb0dab7707aef607d6d503eb6a36d75a1b6bad01eb75,
     0x01f5bb0376fb1bb7da1beebd37dd7a0df7bb1bef770faaf707aeeb06fb5b01f55d00f5bb03d6ea1baddb07b5d6,
     0x1bf7ba0dfbdd06fbae0df75d1beebb01bb7d1f5b5a37ef7507ad7b03d57a1f55ef37dafb03fb6b0fadda0f75be,
     0x037dd73d6eef07aaf61beeba03daeb3eb6b50357d61bb7d70ddbeb06edf50376fa01f5ed7aefbaf5df756afaae,
     0x3eabbb1bb7d60deb770f5bbb0df6b77aaedd07addd0f5bba1b6bd51eaafa1efdef3db6fa1edb7d06daf706eb77,
     0x03d77d03eb777addddf5dd757aeebf3db5ab07aefb1ebbaf0f5dd7f5bbbb1eb7773d6eeed5f55f6afaaf357d57,
     0x0000000000000000000000000000000000000000000000000000000000000000000000003d775f037daf1edad5]

/-- The words of level `i`, each paired with the point it sends `basePoint i` to, in increasing
order of these points. Every word of level `i` fixes `basePoint j` for `j < i`. -/
private noncomputable def levelWords : ℕ → List (ℕ × ℕ)
  | 0 => (List.range 2058).map fun x ↦ (x, Nat.bitField 24 firstWords x)
  | 1 =>
    [(33, 1), (37, 89578485), (38, 507), (39, 1014), (63, 259807), (86, 1039222), (87, 519611),
     (105, 2), (131, 65754463), (136, 116113269), (139, 31316954), (144, 16625133),
     (148, 117144445), (149, 234288890), (157, 99308895), (158, 112975807), (228, 44525),
     (229, 89050), (255, 112680415), (278, 100313950), (279, 50156975), (293, 116743098),
     (294, 58371549), (302, 16636890), (303, 8318445), (317, 58177466), (322, 65754491),
     (366, 28274165), (449, 47693294), (450, 23846647), (467, 753083), (468, 1506166),
     (501, 183858679), (506, 29088733), (524, 3529389), (525, 906677), (526, 1813354),
     (540, 456637), (559, 479), (617, 753142), (618, 376571), (679, 179812277), (691, 45461343),
     (692, 90922686), (713, 453557), (714, 907114), (735, 232226538), (736, 15658477),
     (737, 96402399), (772, 47693291), (846, 489183), (892, 913274), (948, 1503094),
     (953, 384792287), (988, 880314), (989, 440157), (1002, 720333749), (1038, 519670),
     (1039, 259835), (1053, 1467), (1058, 735), (1074, 1502651), (1075, 3005302), (1092, 1470),
     (1157, 519614), (1170, 130015), (1187, 33250266), (1189, 2808506), (1190, 1404253),
     (1209, 22500842), (1210, 751355), (1211, 1502710), (1222, 64667114), (1223, 978422),
     (1241, 489211), (1254, 58111658), (1293, 260030), (1308, 1910), (1349, 250330047),
     (1350, 751550), (1351, 375775), (1352, 1404602), (1403, 2816685), (1406, 28171098),
     (1468, 131508926), (1476, 8248795), (1477, 12443099), (1482, 32333557), (1486, 7067114),
     (1487, 3533557), (1490, 520054), (1491, 978806), (1494, 16709037), (1497, 131508982),
     (1505, 192804798), (1506, 14112234), (1507, 7056117), (1512, 7204319), (1524, 30916075),
     (1530, 751547), (1541, 2840053), (1542, 5680106), (1550, 381138350), (1551, 376543),
     (1552, 179789279), (1553, 192789471), (1612, 1768109), (1661, 250260315), (1668, 8118007),
     (1669, 16236014), (1700, 190569175), (1759, 14408638), (1763, 489406), (1764, 244703),
     (1781, 45545325), (1782, 91090650), (1790, 49654463), (1809, 56282), (1810, 28141),
     (1844, 955), (1859, 1430965), (1862, 22457013), (1874, 11250421), (1875, 16236011),
     (1895, 14085549), (1899, 2934), (1912, 29055829), (1952, 718781), (1953, 1437562),
     (1990, 1759930), (1991, 879965), (1992, 44914026), (1994, 260027), (1996, 489403),
     (1998, 702301), (2041, 751327)]
  | 2 =>
    [(78, 1), (196, 131792375), (242, 3085677914), (427, 8545853309), (479, 393704821),
     (489, 383167222), (492, 393051869), (519, 1467870942), (564, 129982383), (572, 15719386),
     (613, 769519482), (615, 128806766), (802, 4149590747), (804, 57404890), (860, 399896317),
     (874, 3085784810), (951, 68446810029), (1009, 2935741878), (1011, 16096389994),
     (1041, 12314196918), (1147, 200130271), (1148, 117300927), (1301, 191583614), (1319, 1526),
     (1382, 2062249947), (1467, 14323465898), (1503, 934984445), (1532, 3082268151),
     (1678, 14694050682), (1878, 233679706), (1962, 735804127), (1980, 15927203766),
     (2001, 16900382635), (2014, 7899425773), (2020, 16570505918), (2022, 116894554)]
  | 3 =>
    [(91, 1), (542, 267116026), (658, 59524445526), (906, 58777654635), (1202, 200666877),
     (1475, 1868028894), (1964, 1526158831), (2008, 188700670846), (2052, 14998173023),
     (2057, 245471)]
  | 4 =>
    [(658, 1), (906, 822414866282), (1964, 746111875966), (2052, 269206674167)]
  | 5 =>
    [(7, 1), (43, 62993716731), (172, 7330132252149), (219, 1088754986671), (1311, 5753892789)]
  | 6 =>
    [(1, 1), (1705, 34557231060663)]
  | _ => []

/-- The elements of the model given by the words of level `i`. -/
private noncomputable def transversal (i : ℕ) : List (Equiv.Perm (Fin 2058)) :=
  (levelWords i).map fun p ↦ word p.2

/-! ### The check of a level -/

/-- The finite check of level `i`: every word of the level sends `basePoint i` to the point it is
paired with and fixes the earlier points of the sequence, and the points paired with the words
are strictly increasing. Comparing consecutive points checks their distinctness in linear time;
`TauCeti.transversalCheck` states the same conditions on the lists `transversal i`, but it
compares all pairs of images, and the kernel does not finish that on the `2058` words of the first
level. -/
private noncomputable def levelCheck (i : ℕ) : Bool :=
  ((levelWords i).all fun p ↦
    decide ((word p.2 (basePoint i) : ℕ) = p.1) &&
      (List.range i).all fun j ↦ decide (word p.2 (basePoint j) = basePoint j)) &&
    decide (((levelWords i).map Prod.fst).IsChain (· < ·))

/-- The meaning of the check, with the evaluations of the words written as the action of
`Equiv.Perm (Fin 2058)` on points, the form in which the stabilizer chain is stated. -/
private theorem levelCheck_eq_true_iff {i : ℕ} :
    levelCheck i = true ↔
      (∀ p ∈ levelWords i, ((word p.2 • basePoint i : Fin 2058) : ℕ) = p.1 ∧
        ∀ j < i, word p.2 • basePoint j = basePoint j) ∧
      ((levelWords i).map Prod.fst).IsChain (· < ·) := by
  simp [levelCheck, Equiv.Perm.smul_def]

private theorem levelCheck_eq_true : ∀ i < 7, levelCheck i = true := by
  decide +kernel

/-- The elements of a level lie in the corresponding member of the stabilizer chain of the model,
and they send the point of the level to distinct points. -/
private theorem transversal_spec {i : ℕ} (hi : i < 7) :
    (∀ r ∈ transversal i, r ∈ He.stabilizerChain basePoint i) ∧
      ((transversal i).map (· • basePoint i)).Nodup := by
  obtain ⟨hword, hchain⟩ := levelCheck_eq_true_iff.1 (levelCheck_eq_true i hi)
  refine ⟨fun r hr ↦ ?_, ?_⟩
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr
    exact (Subgroup.mem_stabilizerChain_iff _ _).2 ⟨word_mem _, (hword p hp).2⟩
  · refine List.Nodup.of_map Fin.val ?_
    have hmap : ((transversal i).map (· • basePoint i)).map Fin.val =
        (levelWords i).map Prod.fst := by
      rw [transversal, List.map_map, List.map_map]
      exact List.map_congr_left fun p hp ↦ by
        rw [Function.comp_apply, Function.comp_apply]
        exact (hword p hp).1
    rw [hmap]
    exact (List.sortedLT_iff_isChain.2 hchain).nodup

private theorem length_levelWords :
    ∀ i < 7, (levelWords i).length = [2058, 136, 36, 10, 4, 5, 2].getD i 0 := by
  decide +kernel

private theorem length_transversal {i : ℕ} (hi : i < 7) :
    (transversal i).length = [2058, 136, 36, 10, 4, 5, 2].getD i 0 := by
  rw [transversal, List.length_map, length_levelWords i hi]

/-! ### Transitivity and the lower bound -/

/-- The first level has a word for every point. -/
private theorem exists_mem_levelWords_zero (x : Fin 2058) : ∃ w, ((x : ℕ), w) ∈ levelWords 0 :=
  ⟨_, List.mem_map.2 ⟨x, List.mem_range.2 x.isLt, rfl⟩⟩

/-- The permutation model of the Held group is transitive on its `2058` points. -/
instance instIsPretransitive : IsPretransitive He (Fin 2058) :=
  (isPretransitive_iff_base (0 : Fin 2058)).mpr fun x ↦ by
    obtain ⟨w, hw⟩ := exists_mem_levelWords_zero x
    obtain ⟨hword, -⟩ := levelCheck_eq_true_iff.1 (levelCheck_eq_true 0 (by decide))
    refine ⟨⟨word w, word_mem w⟩, Fin.ext ?_⟩
    rw [Subgroup.mk_smul, ← basePoint_zero]
    exact (hword _ hw).1

end He

/-- **The permutation model of the Held group has at least `4030387200` elements**, the product
`2058 * 136 * 36 * 10 * 4 * 5 * 2` of lower bounds for its basic orbits along the points
`0, 33, 78, 91, 658, 7, 1`. -/
theorem le_natCard_He : 4030387200 ≤ Nat.card He := by
  have h := Subgroup.prod_length_le_natCard (fun _ hi ↦ (He.transversal_spec hi).1)
    fun _ hi ↦ (He.transversal_spec hi).2
  rw [Finset.prod_congr rfl fun i hi ↦ He.length_transversal (Finset.mem_range.1 hi)] at h
  simpa [Finset.prod_range_succ] using h

/-- When finite, the group presented by `SporadicName.He.presentation` has at least `4030387200`
elements. The positivity hypothesis excludes infinite groups, for which `Nat.card` takes the junk
value `0`. -/
theorem le_natCard_group_He (h : 0 < Nat.card SporadicName.He.Group) :
    4030387200 ≤ Nat.card SporadicName.He.Group := by
  have := Nat.finite_of_card_ne_zero h.ne'
  obtain ⟨f, hf⟩ := exists_surjective_He
  exact le_natCard_He.trans (Nat.card_le_card_of_surjective f hf)

end TauCeti.Sporadic
