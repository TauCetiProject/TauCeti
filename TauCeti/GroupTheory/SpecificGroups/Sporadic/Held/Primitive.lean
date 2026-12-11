/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.Primitive
public import TauCeti.GroupTheory.SpecificGroups.Sporadic.Held.Transversal
import all TauCeti.GroupTheory.SpecificGroups.Sporadic.Held.Transversal
import TauCeti.GroupTheory.GroupAction.Primitive.Basic

/-!
# Primitivity of the permutation model of the Held group

The permutation model `TauCeti.Sporadic.He` of the Held group acts primitively on its `2058`
points.

The points other than `0` are divided into four sets, of `136`, `425`, `1360` and `136` points,
with the representatives `33`, `1`, `2` and `78`, and the stabilizer of the point `0` joins any two
points of one set. A block containing `0` and another point `x` contains the orbit of `x` under
that stabilizer, so it consists of `0` and of all the points of some of the four sets: its size is
`1` plus a sum of some of the numbers `136`, `425`, `1360`, `136`. The size of a block of a
transitive action divides the degree `2058 = 2 · 3 · 7³`, and the only such sum doing so is the
full one, so the block is everything (`MulAction.IsPreprimitive.of_forall_mem_orbit_stabilizer`).
Only these inclusions in orbits are used. The four sets are the suborbits of the action of rank
five of the Held group on the cosets of `S₄(4):2`, but that they are different orbits of the
stabilizer of `0` is not shown here.

For each point `x` other than `0` there is an explicit word in the generators `He.a` and `He.b`
that fixes `0` and sends the representative of the set of `x` to `x`. For the set of `33` these
are the words of the second level of the transversal of
`TauCeti.GroupTheory.SpecificGroups.Sporadic.Held.Transversal`, with the check made there; this
file reads that private table and the evaluation of words from there. The `1921` words for the
other three sets are new, and were found by a breadth-first search on ordered pairs of points. All
of them are private computation data: only the kernel-checked evaluations of the words at two
points enter the proofs. Neither the order of the model nor its simplicity is asserted here.

The argument is that of `TauCeti.GroupTheory.SpecificGroups.CFSG.BasicProperties.Tits.Primitive`
for the model of the Tits group, with one word for each point in place of a table of depths.

Primitivity is what the action contributes to the simplicity of the model: a nontrivial normal
subgroup of a primitive group is transitive, so its order is divisible by the degree.

## Main declarations

* `TauCeti.Sporadic.He.instIsPreprimitive`: the model is primitive on its `2058` points.

## References

* R. A. Wilson, R. A. Parker, J. N. Bray et al., *ATLAS of Finite Group Representations*,
  version 3, the page of `He`, for the maximal subgroup `S₄(4):2` of index `2058`,
  <https://brauer.maths.qmul.ac.uk/Atlas/v3/spor/He/>.
* C. E. Praeger and L. H. Soicher, *Low Rank Representations and Graphs for Sporadic Groups*,
  Australian Mathematical Society Lecture Series 8, Cambridge University Press, 1997, for the
  representations of rank at most five of the sporadic groups.
* J. D. Dixon and B. Mortimer, *Permutation Groups*, Graduate Texts in Mathematics 163,
  Springer, 1996, §1.5, for blocks and primitivity.
-/

public section

open MulAction

namespace TauCeti.Sporadic.He

/-! ### The four sets of points and the words in the stabilizer of the point `0` -/

/-- The table of the sets: field `x` of width `2` is the index, from `0` to `3`, of the set of
the point `x`, and `0` for the point `0`. Each entry of the list holds `180` consecutive fields,
the first of them in its lowest two bits, and is one digit in base `2 ^ 360` of the number. -/
private noncomputable def suborbitTable : ℕ :=
  Nat.ofDigits (2 ^ 360)
    [0x55a55a5baa829aa0a89628962a96aaaaaa55a2a9aaaaa50956ba95a5aa2556a555555a02a1696955555aaa6a64,
     0x56aaaaaabaaa6aa96a8962596a96096a82aaaaa50a9aa696a6aa156aaabd56aaa0a5556aeaaaaaaa9bd55aa955,
     0x5aa6aa80abeaaa568962aabbfe9a6bd6aaa42aaa9aaa81aaafa5696befaaaaabeaaaa9aaa96aaaa96aaaaa8a95,
     0xaa82976a966aa82a5aaa2aa5aa96aaaaaa9a96a9aa6aaaaaaa82eea9a9566abeaaaaaa7a5be5af5a2aaeaaaaa8,
     0xa5a8a9a6fbfafaaa65af655aa5896f559aa9655aaaa6ad5bfaa6555a6aa6a6a8aaa955aaaa6aaa95502a5aa9a5,
     0xaa056abe968aa2aaaaaf0aaa969aa56aaafeab8baeaba0afaaaaaaaaaaaaaaa2f8a65aaa9aaaa6adaba5aaaa5a,
     0xaa89a59ba2aaaaaaaa0aaa9a02aaaa6aaa812a556a968aaaaa92a567e5aa5aaa5595aa69aaa9666a5aa4aa969a,
     0xaaaaaaaaaaaaa96a8a2aaaa9aaaabaaaaaaaaa59aa9802aa5aaaaaaa9aaaea956865af6a51a5aa9a9a955aaaaa,
     0x96a8aa5aaeaaa9aaea96aaaaaad6ea59a0099582aaab8a58a9aaa8ea02e5a28a0a0a8550aaa8eaaaaaa5aa56a9,
     0xaa5e8be682a6ebfa942a2aaaaaaaaaa56aaea7d6eaa5ad5668e9a9aaad5bfafaa0a5a2a5aaaaa6aaaaaaaaaa96,
     0xabeaaaa6babfa0aa5aaaaaaaaeaaafea58a95aa52a2aa656afba0aba9a863a9aaaa86aaa9a5e5a9afaaa82aeae,
     0x000000000000000000000000000000000000000000000000000b5a6aaea2abdaaa95bbbebaaa6bad8884056e9f]

/-- The first half of the table of words `stabilizerWords`, for the points `0`, …, `1034`. -/
private noncomputable def stabilizerWordsLow : List ℕ :=
    [0x00fb7756bb00000000020001abb5ba036bef5ef600007bdef7001ddb7dbe000000000100000000010000000000,
     0x0000d6aab50016aab7d5002d556faa000fdd6d5d001bbbd6b7003777ad6e00ddb6baaa006edb5d5500fbbafb6f,
     0x0037b6f5bb006f6deb76000eedbedf000002fbdf00056af7ab000ad5ef560035f6adf50037ebefb50001ad556a,
     0x0007adf57d00001adaba0000000000000eb7dbef000afabed700dfadddb5001adabadf000fddedbd001fbbdb7a,
     0x000035daad000ebf5faf001d7ebf5e01bf5bbb6a0000d5dadd000000000000000000000000000000000f5beafa,
     0x001d57af5700157aeeeb000bbefb6f000d6d5ddf00000005f600000002fb00000eedbe00000776df00006bb55a,
     0x0357baf6ae00016eeded0002dddbda00000001fb0006bb6dea00035db6f503deb6b6eb001bf6fad50037edf5aa,
     0x0000fdaded006b76adea0000eeeded0001dddbda07d76eeeab003556eb7700d5bdd7da006adeebed0000000000,
     0x007dadd5bf00fb5bab7e0000000001000d6f6f6a0006b7b7b500000d6d5d0075daabda003aed55ed0035eaf5df,
     0x0002afb6f500002b55f50000000000000000000001b6ad5ebf001577ed5d001efdbdd500035edbea0001af6df5,
     0x00d5dadddf001efbeade000f7df56f003ef6f5dd003775edef06dbabebad07d7baabab0007b7b5ae0003dbdad7,
     0x00d6dfaab500df5ebd7d0000000000001faeeebb07db57bbb50fb6af776a01aaedfb7b00000003f603d776db6b,
     0x0001af6df501efaaafba00f7d557dd00f7757b6e007bbabdb70002addb5a000156edad00006baaf50000d755ea,
     0x000abedaea00000def7a0001b5af7e0006d6af7a00036b57bd0036efd6f5000def7adf0007eaab5b000fd556b6,
     0x000000dbda0000006ded01b7b77dbe000000000000fdeddddb01fbdbbbb601b5af7efb0356f7d55500055f6d75,
     0x07eb5755b6000dd7bebd000fd5eefd00fb5faeef0000000000007bf5b56a003dfadab5000000000003f57d6ada,
     0x0000dadbb50001b5b76a06b76abab70000000000000000000001b5f7af7b07f7b6af6d00000001fb0000000000,
     0x03eb7aedd6001bdadfb50037b5bf6a00000000000000000000003eddefba001f6ef7dd0001ef7bd6001f576fd7,
     0x0002aef5ed01bb5baadf0376b755be0006f55bba00037aaddd00000003f60007ef7dbb00dab5d76f01f5bd76eb,
     0x0007dafdf70007bebabd001ddab75d003bb56eba01af57ab7600d7abd5bb003adf6fb6001d6fb7db00055debda,
     0x035edaddd601af6d6eeb006adef7da00376df7ed00001adaba00000d6d5d000eedbefb003af5afd70075eb5fae,
     0x00d77aab750007dafdf7000fb5fbee00000001df000bedf6df0017dbedbe0000156d5d00000002df01abb5bbbe,
     0x000f5bd6ae035b7d5575006fd7df6a0037ebefb500f7d56b7b003ed5f7d6003ebefadd007d7df5ba002b556eeb,
     0x00000eedbb035dabaad503eed6fdab01fbdf5bda00fdefaded001bdbeef6000dedf77b01aadd7ebd037bf6dd5d,
     0x000f5bd6ae00036f6b760001b7b5bb000bad6f6e000dad5b7a0006d6adbd03f6abb5ba01fb55dadd06bb57d5f5,
     0x001eed55ed0035b575bb03eb5dbefa01f5aedf7d0000000000000000000000d7aaebbb01af55d7760005d6b7b7,
     0x0007adf57d000f5beafa0007d6aaf60003eb557b00016ddddb0002dbbbb603f76deeda01fbb6f76d003ddaabda,
     0x00035debda06bdb77db5035edbebf60fbebd5bd6000377b7ba0001bbdbdd036deedbf6001af6fbd701aef556ea,
     0x0006bedaea00035f6d7500035edbea0006badbea00035d6df50000000000001bdb7bbb0037b6f7760001aef5ed,
     0x0007d7ebf700fd7daad500001b55f5000fad55760007d6aabb001adabbf60006aadbf501abdd7b5700055f6dea,
     0x0000000000000d6d5dfb000036abea0035bb56f5000056abea00f6b6bbde007b5b5def000355b5ba0001aadadd,
     0x006deaadd6035babbef601add5df7b007dbdaaeb001f756ab7003eead56e000feb6d7e0007f5b6bf0000000000,
     0x000376b6aa0001bb5b55000000000000000000000000ddadd50001bb5baa007ef6eeef00fdedddde00d576fdbf,
     0x000b6b557e001f7aaef70000000000000000000006d6abd755001bbf7dda000ddfbeed00fb7b55d60007eef7bd,
     0x00000b7df6001b76efdd0001b7b7760000dbdbbb00037eaaed0006fd55da0001b7b5bb00036f6b760005b5aabf,
     0x0036f755af00000000000007ef7dbb0007db7df7000fb6fbee00f5beeeaa000000000001f6bf5dde000005befb,
     0x01b6fbebad0006f6d5ad000fdeedbb000006f7bd0006baf56e00035d7ab7000007edbe01b5af7edf006deeab5e,
     0x000febddfa001ab6eb77006bed5bea0035f6adf5001baed5bb00375dab76000077eded000035eaf5036df7d75a,
     0x001adabbbe000d6d5ddf000036ab7500006d56ea01b6eeb5ea00db775af5001bed56fa000df6ab7d00000001df,
     0x0000b7eded000ead6f6e000756b7b701edbdbf6d01f775f56f00defdabd501bdfb57aa00036af7ae0001b57bd7,
     0x01b5f6edfb036beddbf6000000000001baeeadd600fedfb75500dbedeb6b000001fbdf000003f7be00016fdbda,
     0x006ddfadea007adf775500d7abd5f607f7aabab707d7aedeb7007bbd75bf00f77aeb7e006f75af6a0037bad7b5,
     0x07ebeedb7a03f5f76dbd035f6d75df03d75add5b006edbefda00356f7bed0001bb5b55000376b6aa00dd7756eb,
     0x00035fb6d501f6adaaee00fb56d5770006f7bddf000def7bbe003deeabdb007bdd57b600dddb57ba006eedabdd,
     0x001bdef5bb006b7df5fa006d56ebbb0007ad6f6e001d776aad06edfbb77d00daadd77601af6df5fb0007adeb57,
     0x01edf75ef50000d6aab500006dedfb0035b6db6a001adb6db5006fafdebd007ed6ab75007dad56de003ed6ab6f,
     0x0035d5ddd601bbf775f501f77baead0006adb775000d5b6eea0375edb77b06b6faaaea001eb7ad5601f775f6db,
     0x000007edf60037abedef00036dd76d0001af7ab700035ef56e037eaaeddf0000edddde000076eeef001aeaeeeb,
     0x001ddd6d5d0036b7bbba0377b55ad600056edf5a0002b76fad001756bdae07bad55b7b036b5efdf6000003f6fb,
     0x0000000000001ddaebb5001ebf5af7003d7eb5ee006ed7df5e00376befaf01f5755d5a0356ab6f7a001d6d7edd,
     0x00056deeda003777ad6b006eef5ad606bdb7d5f6003dd555d6001eeaaaeb000f776aad001eeed55a0000000000,
     0x000000000000dfaf5f6a006fd7afb506fd55dbbe00d77557750035aedfad035edbeafb006ed756dd007bd7aab7,
     0x001fb5d5b5003f6bab6a000ddfbeed01abbbaf6a00006bd5ea001adbdbbd003ddaed550002b6f76d0000000000,
     0x001baed5be000dd76adf0000efdbda0003f5eb5a0001faf5ad00035ef56b0006bdead6000356dbf50006adb7ea,
     0x0000d5dadd06f6ddbbd700006deddf0000dbdbbe0001b6ef6d00076b557b0007befb6f000f7df6de0000fbbbb6,
     0x000efd6eba00d75575df000000000001eb7daf5d03d6fb5eba03576b6f7501fdd5eebd000035f55a00001afaad,
     0x003fb5776f000016fb760000d6edad0001addb5a001f6afbeb000fdeedbe0000000000000fb57df700077eb75d,
     0x01aeabd5be00077555af000eeaab5e000003f7be000001fbdf00dbdf7dbd00fb5aaadb07eb6f6d7603f5b7b6bb,
     0x01eebd76be00f75ebb5f000003f6df01af7efd6d00000000000000000000000000000006f6db55aa00d755eadf,
     0x000005bbdf007ab7aafa00f75d5dbf001faeeebe000fd7775f01fb5bdbf600007ddddb035bad56eb00d6df6af5,
     0x0036abebf606b75bb77707deadaead0036bf555d006d7eaaba036bdd6fba01b5eeb7dd000f5aded60000000000,
     0x00035f6dea006b6b56f500d6d6adea01fabeb56d0000006ded007d5575ef00376daed5000dedf77e001b55f5fb,
     0x06aed6deea00000dd76a000006ebb50006badb75000d75b6ea00faaaebde003dbab75e0000000000001edd5baf,
     0x000015edbd00002bdb7a006bd5eafb0000efdbda000077eded03ddb5b5eb0036b5fbda001b5afded03fbabdd7a,
     0x0006f7bddf01eedadaf703ddb5b5ee003f76abea001fbb55f500000003be0001ddaded0035b575f6001adabafb,
     0x0006eeb5f7001ead7b5600ddb5aaae001bdb7bf60035befafd035f6debbe01afb6f5df03ef77db7d000def7bbe,
     0x000035f55a00001afaad01b6aeb775001df5edbd06aeab56bd0d5d56ad7a00ddf777dd01b75f7b5d000ddd6bee,
     0x000f7df6db03eb5d75af07d6baeb5e000efb7dbb0001b6f76d036b5ebedf06d6bd7dbe00055edbea00077dbedf,
     0x0006eed57a0003776abd00000000000000000000036deedbbe0003d6b7b70037bdeb7600036ddeda01b6f76ddf,
     0x001bf56b5d0007f5b6bf000feb6d7e001fb6edbe000fdb76df0355d5b75f1bb6fb6f7a007bd6bf56003deb5fab,
     0x0ddababbf70f56f7b7b7000d6ebbbe0007adeb5701b6df5bb601ebddeeba00f7d6d6b700dfaeddd5001b7b6ded,
     0x01fb6eeded000bb57aea0005dabd75037b7b57aa001fb56eba01f6bedbde00fb5f6def000f6f6b560355b5bbbe,
     0x01fb5dadd501adbadafd00d5ddd7b500fdabd5ea007adf77aa003d6fbbd50007eef7bd00dbd5eb6d007b756eb6,
     0x0002fdeb5a07abad57aa000006b75d00d76deeee006bb6f777007afdbab6003d7edd5b001fb5edbd003f6bdb7a,
     0x00ddb5aaab0006b75dfb000d6ebbf60000fbbbb600007ddddb007ed5eaf50006b75ddf00fed5dade00017ef5ad,
     0x00375ad5fa001bad6afd00dbd76eeb01b7aeddd6000000000001aeaaebbe00fed5ddb6007f6aeedb00f76b6bf5,
     0x00000000000000000000000d757777001aeaeeee007f6aeede000d7aeeeb000f5bd6ab01aefbb5ba00d77ddadd,
     0x000eef7dbe000f75557700000bedf6001ef755ef01f7edd7de00fbf6ebef001add75bb0035baeb76007f6aed6f,
     0x00056dd76d000adbaeda00000776df0007b7b5ab0356faddaa01bb5babbe01b6eeb575036ddd6aea000777bedf,
     0x0003eb555f0000dbdadf0001b7b5be006edb5daa000dedab5a00000000000000000000001f6bf7d6000fb5fbeb,
     0x0001afb6f5001b5badd5006bdbef560035edf7ab0006adb7750006f5ebd501b5dab6da0006bbb6d5000f57af57,
     0x0000000000000000000000000000000036aaddd6001b556eeb001f6afbee00035edb750006bdb6ea000f5bd6ab,
     0x00dafaed5701b5f5daae00f6b76ef707eb5577ad000000077600000003bb0000077dbe000003bedf00000005be,
     0x035d56bebd07ddeb5d5a00f7757b6b01eeeaf6d600057aaddd00d756d6fd0355b5bbf6001adfb5bd0035bf6b7a,
     0x00015bdbf600056f5eea0002b7af750002ef7bd600002adaba006ab56ef500d56addea01ab776d6a00d5bbb6b5,
     0x00dafaaaba0000000000000fdeedf600d5add7ea006ad6ebf500036ddeda01ab7d6ed50006f6fbbf00376dbdaa,
     0x006df6f5b7000006f7bd000d77eeba0006bbf75d001fb56d5d00000777bb003edd56de00006bb55a006d7d555d,
     0x00056b5ebe0002b5af5f01bdbbeebd037b77dd7a00000b7dbb01adbed5ea0003d6b7b7001bdb7adf0037b6f5be,
     0x01bb5d77da001fbadaba000fdd6d5d0000adedfb0035eed5d50007ef7df60003f7befb0000015bda000000aded,
     0x0007bebabd000757bd5a005bebdb7a002df5edbd0007bebabd0003dabdea0003f7bedf0007ef7dbe0006ebb5fb,
     0x006ab6bb5a0ddb7db7bd0006fdaada007eededdf00fddbdbbe00077dbbdf00db56bebf0006baf56e00035d7ab7,
     0x000006b75d001bd7deba001efddab5003dfbb56a00037eaaed0006fd55da01adb7deab035b6fbd56007deabbd6,
     0x000377b7ba006bddabaa006aef57ee000dd76bbe000d7aeeee0006bd777700d6fb57b500fbf55b7700000d6eba,
     0x000dedbdfb00006dedfb0000dbdbf603776abddf0007d6aaf60003eb557b000abbf75d000d55b7750001bbdbdd,
     0x000007ef76007dbbab7b00fb7756f600ddadd5df037bf6aeaa000dbf55aa0006dfaad5007b5f7d6b0000000000,
     0x01bafddeae01ef57556b0001b6f76d00036deeda0001df5bda000fdab75d000b7df7be0005befbdf0000f7bdee,
     0x01aaedfb7e000dd7bebd001baf7d7a006d56eafb00daadd5f600000dd5b503f76dd76d0000d7aaea00006bd575,
     0x03eab776f6000006b75d00000003bb0000000776001efdbdd5000fddef7a0001b57bd700036af7ae0036f556eb,
     0x0006ebb5df035beaadb5001df56eba00dd6f5aae006eb7ad57000bad6f6b001baed77600075abdea0003ad5ef5,
     0x0035756ef5006aeaddea007bd7aab700f7af556e007ddaebad0f76d6abd607bb6b55eb000000000006baad7d7a,
     0x006f6b7b6a006af77dae036b5ebefb007dd5aad6003eead56b000d7edaaa0006bf6d55000d6ebafb001add75f6,
     0x01f7776f760001ed5ef5007eed56ea037b6daad50002b5af7b00056b5ef600036b5ebe0035ded76a0037b5bdb5,
     0x0036b75baa000005f6fb07adf57dfb0003f555af0007eaab5e00037bd5ad0005f6fbdf006d56ebf60036ab75fb,
     0x0f5beafbf6006bed5b7500036deeda01bdfb575503debaf6f507bd75edea001efbeadb003df7d5b6000d77ed5d,
     0x03f6b7af750001b5b5b50001fd55af0001aef5ed01f6d5d6ad00356dd6eb006adbadd607bbdf6d6b000d5f6aab,
     0x000000000006b57b6ebf000fdd6eba0007eeb75d035d55d5f6000000000000036edf5a0001b76fad000fd7777e,
     0x001baed5f60007ef7df603ef5ab5db07deb56bb60377eeeb750036beab5d00deebd77a00dafadd6a006d7d6eb5,
     0x00d7abd5be0d76daebbb000fddd76a0007eeebb5007d5dbf56007eadb57600daed5b6d01f7eedab703efddb56e,
     0x00dbd76eee007f6f5bee003fb7adf700377deb6f01fbb6ef6d000007edbb0000d7aaea00006bd575006bd5eadf,
     0x000000000000000000001b6fd5b6d5001efbedb6000003f6fb000007edf6007bed7b7b00f7daf6f6006debb777,
     0x007bed7b7e000df6f6fa000fd7777e00d6aab5df01ad556bbe0007edbbdf0001bb5b5500daded57a006d6f6abd,
     0x00356d5ad5006adab5aa0035b56f7500000d6eba001bbf7dda0000000000001bdeef75000fefdeea003df6bdbf,
     0x037ab6b7d503deb5bdf5035d6aadbd0376fbbd5701aadaddfb003577b7ee001abbdbf700007eeded006bdf7bdb,
     0x001ab7b6dd00fefb555500f6d757af03db6dbbae00000b7dbe003f76ab750036f755af0036b7dbdd00dded56b7,
     0x0000dbdbbe007db55adb00fb6ab5b6006b5d7eb500077df7be0003befbdf0007dafdf7000fb5fbee000d6db7b5]

/-- The second half of the table of words `stabilizerWords`, for the points `1035`, …, `2057`. -/
private noncomputable def stabilizerWordsHigh : List ℕ :=
    [0x006f5aeeed03deab5b77000ead6f6b001d5aded600000000000000000000006d57d5f601b7bb6d5f00006deddf,
     0x000df57dae0006fabed7001bdb7bbe0035f55afb00fabaaead00dd7eef5703deaeaad600f75ebb7e007baf5dbf,
     0x002d7ebf5b003f6b55f500356f6dba000000000003eeb56bde0376def6fd06edbdedfa00daadd5bb0000000000,
     0x00d76ab5bb01aed56b7600037ed56d00357bbed70003bdeb5a0001def5ad00fafb5557000035daad002ddbedbb,
     0x006bed5b7500000dd76a006f55d6b700deabad6e000000000000000000000006fdaada00037ed56d0000abd575,
     0x01ab55b7bd000fdaf7bd001fd6daf60000077df600036bedda0001b5f6ed00000777be01f75ab5ef00d7dab6ea,
     0x01aeabd5f606adefaaaa00fbebb7ef01f7d76fde000d6ebafb000000000001bdbdabd50007f5eefd00dbedeb6e,
     0x0035edf7ae00000eef760007f77dbd0016db7df701fdbedbad01eb6deed701eefbaabd0007edf7be0003f6fbdf,
     0x01aadadddf00037aaddd00f6fdefab01edfbdf56007dbdaaee003eded57700355bdbf700076b557e0003b5aabf,
     0x000157aaea000debef5d0037b7dd76001bdbeebb0035ed5bb50000efaded000f6d7edd01edb6ddd7000feb6d7b,
     0x000003f7bb000007ef760002b5af7e0001fb5bda000bb7b5ae0005dbdad7000dedf75f0002af6df500000def7a,
     0x0001fd55af001f6eab6f000feefb7a00001bdb7a00000dedbd003f76ab7507aeedb6d60037b6f77607bb55db7a,
     0x00055d6df5006ebeeaed001bab7eea000003f7bb000007ef7601ebbb6db70001b6ef6d00036ddeda0003faab5e,
     0x01b5aed56d01f6bf5ddb0016edf6fb000000000001aeb5edda00d75af6ed00d6dddafd000003bbdf000abadbea,
     0x01efadad6b01ebabd75b01f75b7adb03eeb6f5b600f5f7bf6e007afbdfb706f6df55af0035f55bf601f6b5d6ad,
     0x0006dbaeda001fbddb7601b7b77df600dbdbbefb00036deeda0001b6f76d01f75b76db003edd56db0000000000,
     0x0000000000000000dbda0000006ded0036abeafb001ddeedf6000deaebeb000eef76fb0001afb6f500035f6dea,
     0x003d7bb5ed007af76bda0007ad6f6b003ef55deb0035deedbd006bbddb7a000000000000000000000000b6eeef,
     0x00000d6eba06ad5ebadd01b755ab5e00dbaad5af01beb77ad601f556ed5b000016edf6000f7d6bba0007beb5dd,
     0x000dd5bf75006d7d56ba00f7bbaaef00000000000000000000000000000001fd6dbbda006d577db500daaefb6a,
     0x0000000000000000000003576fdbed06aedfb7da0036eddfba01b7beeef600ddf7adb6006efbd6db01eed577bd,
     0x01fddb7bbd01b5ddbbad01fadd7aeb0007b57aea0003dabd750036f5bbd7006deb77ae00fd6f5bee007eb7adf7,
     0x000000000001faebeebd03f5d7dd7a0003faab5b001aaebd7a000d575ebd00035debda00dbdf777b07d6abedbd,
     0x0001b6ef6d0001f5aabf0003eb557e03ed55d6ad001eaf5eae00355b5dad0001af6df5000356dbf50006adb7ea,
     0x00036eaafd003dafbeb7001fb6edf6000fdb76fb006bbad775000000000001b6d7ed5500000b76fb007dbaadb6,
     0x001fbbdb7a03f5abaadb00fdadedfb003eaedfae00006dedfb06b6bbd76f06ddeaabd5006ad76dfa0006dd55fa,
     0x01fb6dddde0007d6aabe07daabad5a0016f5b6bf000035eaf500006bd5ea0000ddadd50001bb5baa000fddedbd,
     0x035d55d5be003edd5db6003daad5de001ed56aef000076eeef03efaedfb6006bdab76a035b5b5afb0000f7bdeb,
     0x00035f6d750006bedaea0000000000000fb6fbeb03edf7eefa01f6fbf77d000dedab5a0006f6d5ad01bd5d5ddb,
     0x0001b7b5be0036fdf6dd006dfbedba0001abb5ba00000001fb00015ad7bf003dbab75b001adabbbb0035b57776,
     0x00036b5ebe0003ad5ef500075abdea00dbdf777e006defbbbf00000000000015d76bbe001bd5557a0000dbdadf,
     0x00fbadbede006edad5570006f55bba00000003f60000d755ea07adabddae0d56bdf6ba06ab5efb5d0001b5af5f,
     0x07ed6f5eea00dadeb5f701b5bd6bee006abeafaf00d57d5f5e000003befb00dbdbbedf0fad57db7a06aeafb76f,
     0x000006ebb51b5d7af7d60daebd7beb001bdb7bbb00d76ab5be006bb55adf03daab5d5e01ed55aeaf01fdbddaef,
     0x000000000000fb75d6ad06f6f6dd5d0dededbaba0000dbdbbb0001b7b7760000d755750001aeaaea000fdefb76,
     0x07befdfb6f06b56eddde035ab76eef037b7b5755001dd7ef7506f6f6aeaa000000000000000000000000000000,
     0x00db6d5bad035d5aeeda01aead776d007db6d5770002aeaaea000157557501aedbddd6000eedf6fb06deb6baf7,
     0x0000d6edad0001addb5a003ddedb7d003577b7eb000f56bdae0007ab5ed70006ebbf75000dd77eea01b6dab75a,
     0x00feb6dded03f5abb5b601fad5dadb001babbebd01b56bab6f01fad75eeb07abeabef50f57d57dea01ab555555,
     0x03fbb6f77a000f7775ea003577abf7006beab5f603df7bbbb5036edf5bbe01b76faddf1eaf75f5fa0f57bafafd,
     0x00000000001fd7d775aa0febebbad501eebd76f601b6ad7d7e00feebeebd01fdd7dd7a007bbeeddd00f77ddbba,
     0x000776fbdf000eedf7be00000fdb760007bbbaf5035dd6d6ee01aeeb6b77000000000001fd5776f700d6dad77a,
     0x01edd7b6ba00f6ebdb5d00f57bbf5d01f6adaaeb01b5b7bebd0dedbeab5e001afaadfb0007f556b601adbeaaf5,
     0x03ebb7beb501ab57ded5036bd6f5fa001b5fab5d001baebf5501aeed756d0d6edbaad501edbd5dd600f6deaeeb,
     0x006d7dd6ea0037edbad503ddaaedbd001aef6bb503dddbed5d07bbb7daba0007ef76fb003dfbb56a001efddab5,
     0x01efdebb6b006bad5bb50001b5f6ed00036bedda03df56f7b501baefb77700fd6ebd7701fadd7aee00000efb76,
     0x06aedfabed000dd76bf60001b5af7b00036b5ef60007ef77be0003f7bbdf00fddbdbbb01fbb7b77603dfbd76d6,
     0x00001bdb7a01afabdf7e00356b56d50006f575f7000deaebee006b6d6bbd001fafdeea006aeadd7500d5d5baea,
     0x00000dedbd01b575deef0001b5af5f03d776db6e01f7d76fdb001edafdba007ed6abea0000000000000fdefb76,
     0x00deeb5b6a01efaad6f6000000000000000dd76a000006ebb50016fbef76000b7df7bb00000000000000000000,
     0x036edf5bf601b76fadfb00000000000000000000006bbad7ea0035dd6bf500000000000000000000006f75adb5,
     0x00035b5b5a0037edbad500007bdef701adbbb5fa000deaaabd0000000000007daaaede003ed5576f0000000000,
     0x0007beb5dd06d7dbb5f6036beddafb036aebbdde0000000000000000000000000000000000dad7bf00007ddddb,
     0x0007beb5dd007baadb6f06eed57bbe003debaead003d7edd5e006efbd6de0037ead55d006fd5aaba0000000000,
     0x0375df6eee00fefbabb50001def5ad0003bdeb5a001bb6ded5000000000000ddaebbed00fddadbb50001adadad,
     0x006df7bd55000dd76afb035d6aaf7a01aeb557bd01bed5dbad01fbb5b5b50075dedb7d0d6af6dd5f0000000000,
     0x001fab6d7e000177bdee0000bbdef70007df6fb7003f6adaba0000000000000000000001f5ab55da00dbef7aaa,
     0x0002bb5baa00deb5ddda00dd7dd5da000000000000000000000000000000000000000006dab6daf5000efb7dbe,
     0x000f7dfade0fbbad7b7b0001f5aabf007dd6df6f0036fbded5006df7bdaa003d5bd57d00015dadd501adb56fb5,
     0x00d57d5f5b000f56bdab01f55bbb7b01eb55aad703d6ab55ae000df6f6fa0006fb7b7d00036d56fd0007befd6f,
     0x00dbdd56b6000036ab7500006d56ea00f755b6de001ebf6eaf00deb5d6ed01bd6badda03ef5bd7d701aafabeb6,
     0x000efab75d06ddbeb776036edf5bbb00ded5adb501bdab5b6a000376b6aa003f56dabb00db6faddb006deeab5b,
     0x0000fddbda007bd75d5a00fab55f6b00fd6aed6f00fd6aeedb00d6edefad03eeb56bdb07dd6ad7b603eef5aead,
     0x03f75f6d75037aef577b03f5b56d77002fbbab6a0017ddd5b50356ed7daa003dfabdd50006bb6d75000d76daea,
     0x00036b5ebb007bf57baa003dfabdd5007deeb6b7006d6fb7ba0355babdb5036b6bbebd000000000007eebedaea,
     0x000fb6fbee0007db7df7000d75b6ea0006badb7500036b6b6a0001b5b5b50057556afd005d5bd57d01ab76bed5,
     0x01ef6eeabf03deddd57e00fbbbb7bb01bd77d77e00debbebbf0035d6fbd7006badf7ae007db5efba003edaf7dd,
     0x01b5afb75d0006d6bd76000fd77dbd01aead7eda00d756bf6d0fefabbdaa07f7d5ded5001eeaaaee0007ef76df,
     0x01eebabb7e001aef7ef6000d77bf7b00f75ebb7b01abbb5afd03d5d6abd503556d77ae01aab6bbd701ed576b6f,
     0x00002bab6a01add5aad501bb5bbeea00000000001bdaf5aeae001bd5d7d6000deaebeb0000fdaded00006deddf,
     0x001add6f75035eef55bf001f6df7d600dabaebd60000000000000000000000ded575fa001faefb7a000015d5b5,
     0x000beaab5b01f6b6eab70000fdaded003edd5db6001f6eaedb0fb6fbebdf001aab6eea0007edbefb00075abd75,
     0x01bbdaad6b006d75d6ef00daebadde000fd5b6bf01b6f76dfb000debd7aa00035debda000bab5ed7000aebbf75,
     0x00000000000001aef5ed0fd6aaef5a006f6abafd001df6fb7600fbd7555e007debaaaf00d755eafb000003f7bb,
     0x000fdaebb5000015d76a00000aebb5000d75ead60006baf56b06ef55ef5d000177bdeb00d5b6bbd701ab6d77ae,
     0x01adebbb55035bd776aa003f75eaf50036bf6eb5006d7edd6a000055f55a00002afaad006bed756e0035f6bab7,
     0x00f6deaeee007b6f577700175aded6000777bedf000eedf6fb0006bd7777000d7aeeee07f5db7ab50006daadfa,
     0x0001b7b5f60003abdead001fbafaad003f75f55a007b5f7d6e00006baaf5000fb6fbeb0006fb7b7d03d6d5eed7,
     0x0007ebbbbf06f6f56bdd0dedead7ba000dedbddf06edf77aae06ab6b6f75006badf7ab00d75bef560000dbdafb,
     0x007b55abb6000d77bf7e006f75ebbd07aadbad570f55b75aae0d56d6deea06f5deaef601eeb6adbf00fbdd6d6e,
     0x000000000000d7d5efbf0037b6ef75006f6ddeea000000000000fdb6eeef01fdf7576a0356ab576a01ab55abb5,
     0x000003f6df0003dbdad70007b7b5ae00fad5aaed0037bddeea000d55b775002dfbdb7a0016fdedbd0000000000,
     0x000000000006ed75ead50ddaebd5aa03eeadf575000005bedf07df5eadeb000007edbb001f6eaedb006d5d75eb,
     0x000000000006bad55b7a001fab6d5f001add6f75003eaedfab00015adbb5006dfb76dd00dbf6edba0000000000,
     0x00faadddbf006b5faeb500d6bf5d6a0006d6bd76003bb56d5d003d5db75700000d6d5d0006bbb6d5000d776daa,
     0x00ddafbeb6006ed7df5b0036beeb75000007edbe001bdbeebe006fb6deee0037db6f7700000777bb01f55bbb7e,
     0x01b6ef6ddf00d7bef7b60003f7befb03fbb6deba01fddb6f5d03dd7576be01eebabb5f00000000000000000000,
     0x0055f6f777036ddedbbe001add75be07eb6adaee002bad6afd06b7d55b6a036ad75db6000fddd76a0007eeebb5,
     0x01bf5ebb6a000aeed57a00377deedb006faddeb7000ed7ebf7000eedf6df000fd77dbd01ef77deaf001df5d76a,
     0x0000000000000efaebb50035bd6bbd006b7ad77a00f5eef75d00ddaddf75001bbef76f00d76deeeb00dfaf5db5,
     0x00377deede01b56baedb000f7d757a006add6dba00df5bbd6b0f5d56eb6b001eed76d500d7aaebbe006bd575df,
     0x000000000000000eedf6036bdd55bf000000000000356d5ad506ad56db7a00db6fadde006db7d6ef0007ebbbbf,
     0x0035ab77ee000001fbdf0035badeea007eebd5750ded7ad7570005776abd00fdd6edad06efbb56bb07beadbf5d,
     0x0001fdeb5a00356eb6dd000003f7be01bf7d6bb703f5db6f5d000000000000000000000037eaeeb5006fd5dd6a,
     0x000dd76afb00007eeded00000b77bb000bd7ebf7001dafd7eb001b5bdddd006b7ad5bd00d6f5ab7a0000fef5ad,
     0x007f7daad500fefb55aa03f6ad556a000000000007f6f76bb603fb7bb5db1ad5edbabe06aaafbd5500d75f7bdb,
     0x00017bbbb600abedeeee0036d5b56d00d76b55fa003f6ddb76001fb6edbb0000bddddb000aebb5df0000000000,
     0x01ef7755de00000005bb0000000b7600dfab6ab5000000000001aeaaeadf06fdbb7d550dfb76faaa0000077dbb,
     0x003daad5db00f7ded6ad01efbdad5a0db7baaafd00000776fb00000eedf600001adaba007db556de003edaab6f,
     0x036f6eedf603edbbbbdd006efbddb60d5bef577501b5eb7afd0007edbbdf00df6dbdd607b7bb6faa03dbddb7d5,
     0x0035ad6add006b5ad5ba01badeb55600dd6f5aab0356ab6dbd037efad76e036bb6fb5f00d75afdda006bad7eed,
     0x000000000001b7b776fb03dadb5f5701bd77abbf037aef577e0002ad556a000156aab507b5b6eb7e03dadb75bf,
     0x1aeedaaafb35ddb555f60febb6f56a000dd5bf7500000dd5b500001bab6a000d6ebadf01aeadadfa0000000000,
     0x000fd7ef7500fddbdadf01aebef7b6000d776d55001aeedaaa000eab5ed700fbdd6d6b07d76f7d6a00001afaad,
     0x0000d755750001aeaaea1fbadabadf000003bbdf00000777be01ed6eddee006ad6adaa0000fddbda00d5aadf5f,
     0x0002ddaded0005bb5bda006bb5aafd0001adadad0035ab77eb06ebeeeeb5000beeb75d000f56bdab00077aab5e,
     0x003dbaed6d000000000001bf56d56a000000000000000776fb0000000000000000000000000000000017eb6d7b,
     0x037ebdaf5a03ed6dd56e00037aaddd00356bb6fd01aeeadad5003577b7eb000bedf7be000fdb77bb0000000000,
     0x01b7b6b75d0006f55bba0000d6aab5001ad5bbf701abd5b77e001aef7ebe03db7b776d07b6f6eeda000dd5b5fb,
     0x001bab6bf60df57daedf0006f7ab5a01bf5ed7ad0003bd55af0006bbdfbf0003eb557e000fb7576f000d7aeeeb,
     0x03faf56ada01fd7ab56d006fb6deeb000dd76bbb000fdb77be001abbdbf7003577b7ee000fb57df7001f6afbee,
     0x00d5eadbbf0000000000000d77bf5f03faaeedee001af5ddd6000fb7576f00356eb6dd0003f7befb000ef7ef75,
     0x000f56bdab006aef57ee003577abf700feedabd5001fb6ef7601fb56aab5001bab6bbb01aeebb5aa00d775dad5,
     0x0000000000000000000000000000000d5aaedbb50007f7ef7500036b5ebb000016ef7600fb6daaeb01aeaaeafb]

/-- The words for the points of the sets of `1`, `2` and `78`: field `x` of width `40` encodes a
word, read by `word`, that fixes the point `0` and sends the representative of the set of `x` to
the point `x`. The field is `0` for the point `0` and for the points of the set of `33`, whose
words are those of the second level of the transversal. Each entry of the two lists holds nine
consecutive fields, the first of them in its lowest `40` bits, and is one digit in base `2 ^ 360`
of the number. -/
private noncomputable def stabilizerWords : ℕ :=
  Nat.ofDigits (2 ^ 360) (stabilizerWordsLow ++ stabilizerWordsHigh)

/-- The index of the set of a point other than `0`. -/
private noncomputable def suborbit (x : Fin 2058) : Fin 4 :=
  Fin.ofNat 4 (Nat.bitField 2 suborbitTable x)

/-- The representatives `33`, `1`, `2` and `78` of the four sets. -/
private def suborbitRep (i : Fin 4) : Fin 2058 := ![33, 1, 2, 78] i

/-- The representative of the first set is the second point of the sequence along which the
transversal is taken. -/
private theorem suborbitRep_zero : suborbitRep 0 = basePoint 1 :=
  rfl

/-- The finite check for the set of `33`: its points are the points of the second level of the
transversal. The points are run through as the pairs of `Fin 42 × Fin 49`, which keeps the
recursion of the kernel shallow. -/
private theorem mem_map_fst_levelWords_one : ∀ x : Fin 2058, x ≠ 0 → suborbit x = 0 →
    (x : ℕ) ∈ (levelWords 1).map Prod.fst :=
  (finProdFinEquiv (m := 42) (n := 49)).forall_congr_right.mp <|
    Prod.forall.mpr (by decide +kernel)

/-- The finite check for the other three sets: the word of a point `x` fixes the point `0` and
sends the representative of the set of `x` to `x`. -/
private theorem word_stabilizerWords_apply : ∀ x : Fin 2058, x ≠ 0 → suborbit x ≠ 0 →
    word (Nat.bitField 40 stabilizerWords x) 0 = 0 ∧
      word (Nat.bitField 40 stabilizerWords x) (suborbitRep (suborbit x)) = x :=
  (finProdFinEquiv (m := 42) (n := 49)).forall_congr_right.mp <|
    Prod.forall.mpr (by decide +kernel)

/-- The four sets have `136`, `425`, `1360` and `136` points. -/
private theorem card_filter_suborbit_eq (i : Fin 4) :
    (Finset.univ.filter fun x : Fin 2058 ↦ x ≠ 0 ∧ suborbit x = i).card =
      ![136, 425, 1360, 136] i := by
  rw [Finset.card_filter, ← (finProdFinEquiv (m := 42) (n := 49)).sum_comp,
    Fintype.sum_prod_type]
  revert i
  decide +kernel

/-- One more than a sum of some of the sizes of the four sets divides `2058` only for the empty
sum and for the full sum. -/
private theorem eq_empty_or_eq_univ_of_dvd : ∀ s : Finset (Fin 4),
    1 + ∑ i ∈ s, ![136, 425, 1360, 136] i ∣ 2058 → s = ∅ ∨ s = Finset.univ := by
  decide

/-! ### Primitivity -/

/-- Every point other than `0` is the image of the representative of its set under a word that
fixes the point `0`. -/
private theorem exists_word_apply {x : Fin 2058} (hx : x ≠ 0) :
    ∃ w, word w 0 = 0 ∧ word w (suborbitRep (suborbit x)) = x := by
  by_cases h : suborbit x = 0
  · -- The set of `33`: the word is in the second level of the transversal, checked there.
    obtain ⟨p, hp, hpx⟩ := List.mem_map.mp (mem_map_fst_levelWords_one x hx h)
    obtain ⟨hword, -⟩ := levelCheck_eq_true_iff.mp (levelCheck_eq_true 1 (by decide))
    obtain ⟨h1, h0⟩ := hword p hp
    refine ⟨p.2, ?_, ?_⟩
    · rw [← basePoint_zero, ← Equiv.Perm.smul_def]
      exact h0 0 Nat.one_pos
    · rw [h, suborbitRep_zero, ← Equiv.Perm.smul_def]
      exact Fin.ext (h1.trans hpx)
  · exact ⟨_, word_stabilizerWords_apply x hx h⟩

/-- Every point other than `0` lies in the orbit of the representative of its set under the
stabilizer of `0`. -/
private theorem mem_orbit_suborbitRep {x : Fin 2058} (hx : x ≠ 0) :
    x ∈ orbit (stabilizer He (0 : Fin 2058)) (suborbitRep (suborbit x)) := by
  obtain ⟨w, h0, hw⟩ := exists_word_apply hx
  refine mem_orbit_iff.mpr ⟨⟨⟨word w, word_mem w⟩, mem_stabilizer_iff.mpr ?_⟩, ?_⟩
  · rw [Subgroup.mk_smul, Equiv.Perm.smul_def, h0]
  · rw [Subgroup.mk_smul, Subgroup.mk_smul, Equiv.Perm.smul_def, hw]

/-- Two points other than `0` in the same set lie in one orbit of the stabilizer of `0`. -/
private theorem mem_orbit_stabilizer {x y : Fin 2058} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : suborbit x = suborbit y) : y ∈ orbit (stabilizer He (0 : Fin 2058)) x := by
  rw [orbit_eq_iff.mpr (mem_orbit_suborbitRep hx), h]
  exact mem_orbit_suborbitRep hy

/-- **The permutation model of the Held group is primitive** on its `2058` points. -/
instance instIsPreprimitive : IsPreprimitive He (Fin 2058) := by
  refine IsPreprimitive.of_forall_mem_orbit_stabilizer 0 suborbit
    (fun x y hx hy h ↦ mem_orbit_stabilizer hx hy h) fun s hs ↦ ?_
  -- The points other than `0` in the sets of `s` are counted set by set.
  have hcard : {x : Fin 2058 | x ≠ 0 ∧ suborbit x ∈ s}.ncard =
      ∑ i ∈ s, ![136, 425, 1360, 136] i := by
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred,
      Finset.card_eq_sum_card_fiberwise (f := suborbit) (t := s)
        fun x hx ↦ (Finset.mem_filter.mp hx).2.2]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [← card_filter_suborbit_eq i, Finset.filter_filter]
    exact congrArg Finset.card (Finset.filter_congr fun x _ ↦
      ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2 ▸ hi⟩, h.2⟩⟩)
  rw [hcard, Nat.card_eq_fintype_card, Fintype.card_fin] at hs
  rcases eq_empty_or_eq_univ_of_dvd s hs with rfl | rfl
  · exact Or.inl fun x _ ↦ Finset.notMem_empty _
  · exact Or.inr fun x _ ↦ Finset.mem_univ _

end TauCeti.Sporadic.He
