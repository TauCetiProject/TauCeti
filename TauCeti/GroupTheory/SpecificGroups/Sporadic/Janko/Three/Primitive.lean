/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.Primitive
public import TauCeti.GroupTheory.SpecificGroups.Sporadic.Janko.Three.Transversal
import all TauCeti.GroupTheory.SpecificGroups.Sporadic.Janko.Three.Transversal
import TauCeti.Data.Nat.Bit.Field
import TauCeti.Data.Nat.Bit.Word
import TauCeti.Data.Nat.SumRange
import TauCeti.GroupTheory.GroupAction.Orbit.Closure
import TauCeti.GroupTheory.GroupAction.Primitive.Basic

/-!
# Primitivity of the permutation model of the third Janko group

The permutation model `TauCeti.Sporadic.J3` of the third Janko group `J₃` acts primitively on its
`6156` points.

The points other than `0` are divided into seven sets, of `510`, `1360`, `1360`, `680`, `2040`,
`85` and `120` points, with the representatives `1`, `2`, `3`, `10`, `12`, `15` and `43`, and the
stabilizer of the point `0` joins any two points of one set. A block containing `0` and another
point `x` contains the orbit of `x` under that stabilizer, so it consists of `0` and of all the
points of some of the seven sets: its size is `1` plus a sum of some of the seven numbers. The
size of a block of a transitive action divides the degree `6156 = 2² · 3⁴ · 19`, and the only such
sum doing so is the full one, so the block is everything
(`MulAction.IsPreprimitive.of_forall_mem_orbit_stabilizer_of_ncard_eq`). Only these inclusions in
orbits are used. The seven sets are the suborbits of the action of rank eight of `J₃` on the
cosets of `L₂(16):2`, but that they are different orbits of the stabilizer of `0` is not shown
here.

None of the seven sets is an interval in the numbering of the model, so the set of each point is
recorded in a table. That each set lies in one orbit of the stabilizer of `0` is shown by a descent
with the two elements

```text
s = x y y x y x y y x y,    t = y y y x x y y y x x y,    where x = a b and y = a b⁻¹,
```

of the model, which fix `0`. A second table records a depth for each point: the number of steps by
`s` and `t` from the point to the representative of its set, at most `15`. The two elements and the
depths were found by a computer search outside Lean. That the depths are numbers of steps is not
checked: what the kernel checks is that `s` and `t` fix `0` and that each point other than `0` and
the seven representatives is moved by `s` or by `t` to a point of the same set and of smaller depth
(`MulAction.mem_orbit_stabilizer_of_forall_exists_smul_lt`). Neither the order of the model nor its
simplicity is asserted here.

The table of the sets of the points follows the proof of primitivity of the model of the Held group
in the module `TauCeti.GroupTheory.SpecificGroups.Sporadic.Held.Primitive`, adapted to the model of
`J₃`. The points of each set are counted on the table with `Nat.sumRange`. The step from the descent
to the orbits is the lemma of the module `TauCeti.GroupTheory.GroupAction.Orbit.Closure` that
`TauCeti.GroupTheory.GroupAction.Primitive.Descent` uses for two permutations given by tables. Here
the two elements are evaluated point by point on the numbers of the points, as lists of letters
(`Nat.wordImage`). Stating such an element and its evaluation by one list of letters follows the
module `TauCeti.GroupTheory.SpecificGroups.Sporadic.Fischer.TwentyThree.Word`.

Primitivity is what the action contributes to the simplicity of the model: a nontrivial normal
subgroup of a primitive group is transitive, so its order is divisible by the degree.

## Main declarations

* `TauCeti.Sporadic.J3.instIsPreprimitive`: the model is primitive on its `6156` points.

## References

* R. A. Wilson, R. A. Parker, J. N. Bray et al., *ATLAS of Finite Group Representations*,
  version 3, the page of `J3`, for the maximal subgroup `L₂(16):2` of index `6156`,
  <https://brauer.maths.qmul.ac.uk/Atlas/v3/spor/J3/>.
* J. D. Dixon and B. Mortimer, *Permutation Groups*, Graduate Texts in Mathematics 163,
  Springer, 1996, §1.5, for blocks and primitivity.
-/

public section

open MulAction

namespace TauCeti.Sporadic.J3

/-! ### The seven sets of points and the depths -/

/-- The table of the sets: field `x` of width `3` is the index, from `0` to `6`, of the set of
the point `x`, and `0` for the point `0`. Each entry of the list holds `120` consecutive fields,
the first of them in its lowest three bits, and is one digit in base `2 ^ 360` of the number. -/
private noncomputable def suborbitTable : ℕ :=
  Nat.ofDigits (2 ^ 360)
    [0x80a00b33191c50a2d229b8d131a49898265b85190c26170c8a4301909ce02a1aa18dc324b12110b1c4c928a440,
     0x51825a4805210a445c29b709514204852c9487225c8c30a420a84c81444170b67124384c50a8432621202a36d9,
     0x25c44169a8a070c99c31170469c3114b29199199266da910314d0b8119a24c11212a112290950c48471a8502d4,
     0x2a1d0a24a0d48c991c8a184a5084484a17245248ac2e24488c90227002a33524497a184b91c91289345502485b,
     0x90a81192210c6a260984372071130a51c3018647244c145408a4e1924291cc110e1115128112a113048a8488de,
     0x9318a86a430c859494d1386246181a21306440c88950c90e2935228d444c0d311949490a64250c853304291214,
     0x05408128b85990c8a352142430c4d92a285a44c28c5124d92942d14a18db52984491483170446425250a920d0a,
     0x53198425985111190227448c90931c10c7199a24932445038644aa8a269372c33381a90c85192289389486470c,
     0x8924a188984c69165a523516848a918022215202145246e28228c94912e05980db32466469826e4c1409324309,
     0x0422d190c08b2dc8d492b4540a186390b26230a7183229922e24648932c050b8222423246540d230c92b2608ca,
     0x38c05088c31226429266485cc238882ec09982071c24986291c66904491d66492468442124c6a4821314060862,
     0x65431a8603248928a42a944c31c51a4642e251c30a2643248a0129062913a4a9a18a270a8db48c2409107114d9,
     0x4001213248a48a1861261883c4c39290970a8914122211299284812a44458d24485236a44508a18e38c08a4b13,
     0x91c91a92144a90a31270426245a52172260c2ae08a81431c922ba201288a80c88b51184950a05290149a902899,
     0x32428c2d431aaa41145026e24b126444226291a4d12ca12490c90c45a50c30c90ca9c4622ec8cc5b06d451164b,
     0x3222024a2862324151a148e18c284929a9209142c95228548c22d45222210823234548048c952425205b3118cc,
     0x5222d42e4511254b0b5145238121a06549162618122846939121220649616599096522605244a26120a2723319,
     0xc9148c30c9244a4212ca189172c05191286190c4e230488a2635090645248c870c86385431a50a49345460b354,
     0x2e388a4b046244c90c06449110b71174bc4b8d45099126a484c89189290a8640a48dc49888b29086450c91424c,
     0xa6390c2a14939112a290c65c44591944b30c8606594918484cb46095385471a991514304512b22322881821662,
     0x50c92252251184c12290070c62a8228a925185848a4649949a24cc91446451109a32228b3088948a43244208d4,
     0x46111c8e68088e165410b24c81c9243248e46a456146086181a30c9143146d848981c3248502444229024a4212,
     0x72008311489172404452080958c8a191445c6643048ca0543a291c9096a268c4632584d428921124889088aa64,
     0x25489c0943249112914a145829bd2410388499a8f264c3944b45088622dc8511194d22d12644e4712214c54521,
     0x69129244a31289012390c30290c6a26a28a4261312422d1c5228a191e511d24c824112419016625105102648d4,
     0x4508a486105191a86410a2653262d309284c90a44c52291488a8a32e1b1c25a9198e49219208f395130d292321,
     0x12488112261445252434c91c9227249212d280c84988a3033222da2218d98848518512e186342470170c31180d,
     0x90c06344c4c12131268909224244243249228899125146a451349a80a1048e4909289b148505345212a1922288,
     0x7008e4512654312b0c6a48d4454334c8242144c820861b109144884810195116d932345d68c0482e154a842519,
     0x309484922892d1449a9114897095035215848888634093124999244c490c3212b446285125c90c4a65244e1521,
     0x0a188a3198e224c01146390132128a65430c2094d388c2a25026a22244242e020d4444a42a10d482428171284c,
     0x29930a2649210822a44cc52421a5216201026897244826520612426d44e3823d228113242e2d23522309913651,
     0x31481241488c49344228b6a162191450b3082264ca44c0d890c4a289c31a86445251492450c72332226425c8d4,
     0x81350a1249096224d43145228ca3512a24169949130a430a7218a185d28c9235218c1254461251cc430c289451,
     0x2a191030c45c48c29a52345a86146591926450a52225a99a86281189c9222d944230b2448617245136d245a6a0,
     0x0ac61b44291c25188452c7149242a066390225131152088391192406428c4848a144a8806e4503524888484923,
     0x2d342072429ca228f046452972268b30a4969149141a94cb50c91988c70c9228692918944a200965a864aa3911,
     0x491463d0c45284b52158b88c11485b64409b90049430c4516ca89c84a48a8cc91c44290b6a42a492c44c91a704,
     0x41289c4d184c91231c31024a50c50689492265281c45991125251ba9059250284b2cc84c694654294c623a640c,
     0x86470c4646a40a485c06431225932370a5a429110926051b0243a452189c31409246448c2524e1924708461263,
     0x8a425c9115099119024405993184949038d145445a262a0c9888e186291931c70c4999022535928412cb2508a4,
     0x80a92109148a8d84542ca86204c323d1c4e10e352499448909b2ce48291492092192622229c8c9860854319101,
     0x6923305228598a16c191412385394c88286c85a6e19a48a329a5248a28996428524db5218ec7144594b35206a4,
     0x6510cb2634da274254502304684d146616cc8f270832550150388c90b2596814524a465031484c8092220a4784,
     0x90e90c3224c18522544a22a14ac50990c29180a28b91381a26325489184c4a68a489390842110b5049642c8c99,
     0x86424a31384a92273468890d96451c24b3148d49894944928115204914a42e48943028a02c13227016e488c861,
     0x4492e4b0c8652819239010248d95242a150b40a862524d0845492088b2a424988a8e28113040c911e90204b324,
     0x8dc26489292152452025251050c75440c0625140629144e11402546898d818a70909b848821913253289524888,
     0x9229135138c499a8ca0245247948d48952d1611901324b0b66492349291c70b84991c9249648c224a91431268c,
     0x5026519015124c96948a384a92442182484c64831164c84a04e05c30a90b32191c88a90c31b610442900251844,
     0x04c24a72145129c8a490c8509105265246943222617a265129391c2a36948019228d871989251a31c8e4509708,
     0x0000000000000000000000000000000000000000000000000000000000000004c94d04c834c721442113c1b48c]

/-- The table of the depths: field `x` of width `4` is the number of steps by the two elements from
the point `x` to the representative of its set, and `0` for the point `0`. Each entry of the list
holds `88` consecutive fields, the first of them in its lowest digit, and is one digit in base
`2 ^ 352` of the number. -/
private noncomputable def depthTable : ℕ :=
  Nat.ofDigits (2 ^ 352)
    [0xb6998b96b7899996cabbc9db85d98baedb96ab996cb50ab9aab95abbd6b8a5a96ba53bab098090aa79ac0000,
     0x9a7a8cb9aacacb7d9ea72a69c894dc9d9babbb5ac78677a6ca98828869ac7b77a956a8ac9ebcb99abc97da9b,
     0x7accc989aaad8a8a9aaa898cab9baba7b6aacbbbc9aab9a7c7a9abb899aebaabbbbc7bcdbb7b9a89aa599bbc,
     0x9c38aa95adba978d9dba8b8b9cacc9adbc6acb6ca789add7aa78ea6bbbab57b6b7b5c5c89b8cacc8887c8dc8,
     0xb9bb8aba8bc9ca6ca9bbbbaa79ac85c97a98bad6c4a7a7b9c7b7cad9ab8d9b9adaa856a549bbd9ba6aab99a6,
     0xca76a9a977bb79a7bb99acd6ba8c9aa6ac487c78bb6897a6b9eb99cb8aab998ac89ccc8abb8bbbba9a879ab7,
     0xaba5b98bbba999cbedacb89cbddc4c9ca7ba788ad869a6884ca6b79bbcca9abcd8dc76bb989599a585cada9c,
     0x7b5b88aa5d999b9ba7aeda4988c9abbbbbbbcacb8a89c9d3bac6c9bacab8aa9b7b996b5ab88bc7db97687c8b,
     0x9b5aabba9cbdcb9cac7ab8b99c5b87a8ba4ca8aabbbd476a8ca98bc9b58b7ccabcdb5aa9ca4aa882acb9cccc,
     0x7b1bab3a8aab1d9ac9c6c7aa8cbb5cbb9abbaa9c7ac37a99bc4ccaaaba99cac8cba967bb69d959b9dba7ab8a,
     0x97cb98c8bb6aa4a4ddbb8aba7a8bce8ac67bbbac34ab9dacada49a7ba47c996a9da8aa69bb96ba7ce7ba88cc,
     0xba68ac78c89558cbbcab97babbc89bbba9a79a68c9ca9869b75c76abc39788a88acba9899c8a8768ea4aaaaa,
     0xc9b7c8bb8acbcc7999da8a5798c89bac872bb5bbbcbdb9baabbacd786cc8d7a5caccd87ac9bbcababbc85a68,
     0x468dbbcbabb6accad97abcca7d9cb9b79b4aa9b489bc7bb7ca6dc88a7d4683ac78b788c8cb798bc9bc9cbba9,
     0x789a59a9b9c9c7caba78bab8ba99ba7b6a73d9c5ba7cbc8a97c49e97d688c8dcbaaba78c57bbd9a66bb87ecd,
     0x9da997abdbbca9d9ec9c8c7dbaddacdbec8a6b6a98c9aba97a7b66ababccac9ad8b9a9ac886c7b89b9b8b8aa,
     0xdb5b8bb99aaa98a5c5ba8ac77da87bd997a8b97a9c7aa67a888932d5ba599838caa489dcccab9ad48c7cabac,
     0xdaec8999ecb9b879baacc9b7b9aba59abacc96cca28da8c8a7a987a98b579abcb8c78adca89cb93bb58a8b6c,
     0xbb9ccdb8dc949b9bcabc9dbab48daabc97cba7b9a9777aa8bb9c9a26ba7d468b768ba8bab7ccc9acada6a4bb,
     0x8c8bb9b9c8ca668dbab8b8b9b778ba898799ba8dbb9d89c96ca99ca3cb7ca6a8773947ac9db98a7bbab8bc9c,
     0x7a89698bb86aac897a9a79c8da8c882baabaa779badbbacc9c7c69bf98bbbcab8ac49d8bcc9a97a7bc5c998d,
     0x9b879cca9cb78d8bb5bcba7ba6bc99cacbb8a49d165b88dc9a7ceb79c959c579cbad59ab9bacaadab82b99ab,
     0xccda4aaa8b8abac7a88b968b6cb3b965ccbbc9c7ccadabb96a6b799aaba8b79c795c95b7778bba78c8c9bcc6,
     0x97aba79cbcac6c985b97ad8cabcbbbbdc8aa89877a9acbbabb9bcccba9aa7bbc987aa6bc8cd7c8cc39bbbca7,
     0xbbdd6abca9b9ac599b545b65aaacabacb99469ab685bba9c978b98b99bdda6b759ccc8a99a4bbbdacc7a88bb,
     0xd3bc79a8bbbb9996c88786a8bb9d79bb977da9babba79d9d999b654bb7aa6ba9a8ba58aabc9aaabcccb9aec7,
     0xda5b79bb9ba6dd8aaaba96a9dab769ab9ad9bbc8caadc6d59898abb7aca967ab9a9bbcabb94232aaaa6bb8ba,
     0xa7add5bbb2accbb6ba8aba3bca6b97aaccbb99d8a899dbad79ab9bacb2ba98567ca5cb9babba9d6bcaca79d9,
     0xb89db8c9a75aa869a8598d9bcaaac9cbc9b9aacdc789acc9c9c69cba856a89ba8827dcbb6c988aba8a96ca29,
     0xa9ba9cb5d982ca8abbcb9b7b9d58abb9c87b89caadcca8bca88ec8cc6c4798d9e698b97aaac88bc99b449aaa,
     0x77ba6cb9a39ab98dadab6a9cbba39b9bb18bcb5ed98989c88acacd99bb9975bcacb669aadbbbbab56c9b67ab,
     0x8b8d9dcab9cd9a8b6bba9677b5a9a7bac7caa8bcbb1babce7c9cccdabccba569478bcb767acc7c8cceb8874d,
     0x6bc78aabb7cacc5ba8e9d8cbbbc7ab7aa8c6ac6b9b6bcbc9a49abc8bd6bb6cbc8ca9bba7d647db6c9abda3bd,
     0x9d857babb97a8cc6ed89cc89dabc8c89a9cbca88acac6ba9badb47bb5abbd6caca898ab95cda778bab99bb88,
     0x8a5adbbbbaa939addca7aaabbd8c98dc78bb58aacabcbba8b6b8bbd8bab9aa4ac588bba29b9c9b2ba8aacd96,
     0x6bcba879d55bbc8db9dbb7c9badb775dad74ab9c9cc799c2a3c8adb9c8b96aa899688baa9cbbaaa5d6c29875,
     0x8ac589bdbbdca9b3acbb4cb8ab9b797cac48c89c85398a67cdc96babb9dc855bc98caab2c9bacab56aa9ac3a,
     0x99b6ab88b9a9cbd8a8a436d9a9b9c8dbcb68bebbc8597aac6a73bb9a89ca989bca9bbd8a99bd788abc986b9b,
     0x9cdbca98cbdb6999abac96b9a8aa9a9b79a9aab9cc861c879b7a98b8a8aab5bae977ba96c9e9a7ba9c898a5b,
     0xb998ac84bdab889abbb9683dcca7a96b4baabac98cc995bbad8dab98aa98782b9a7daa9b89a89c2c4778c378,
     0x6dcaa9ba7bb7acabaccaaa9b59ba9a898ba9b97888b8bba3a7ab79ba8859b9cab8a7bb999b98badab76bd9d9,
     0x7bc9799cbdca4bbdbc8847acb3bb7abacc8c7c98b9a95b9a1addbb3bbac19996ba9994cd4bbabba9a8abbb7b,
     0xb4a4bcbc6bc8aa4ba7b59c79c9956a84d8b569aaa98a7bb79acabdaccbb986dbbbcc7cb8adaccaaa378d7ab7,
     0x8bab1bbb8bac7aca869ab9b5abaaa9b9cbaab8cac6dbbba79c7aacde2ab7d89ba8cbcc9bbbbb8b6877aabccc,
     0xb59aa7c999dacbab6da8c69aaaab8ab957baebaea8c97ab8b5d7a9cbb9cc391acdcd8c8dbb7cb899cabc6789,
     0xb9ccc7b79dcabaa593ccb9a68ac99dbaab9bcacacb98bacc9dbbc89cca85dbcab7c7ab9b6b7c8ac9c7bca79b,
     0xa4ccd978bcb5c8bca8caa98ab996bb6abaca6a499c689acbbd7baa8bcb88bacbbaa5b9bd9bcbd469a88c7caa,
     0xabd5dca6cbbac9aaacbebe89bdb8a9c99bacb9bca9bca7bbccb9a8a9a88aaac8dda4bb9ac7bccb668b9bc39c,
     0xaaabcd8ca8ba9b6cc5accbcababc89a6abd9cc7aacbb9adbb8e9b9a4b9bb9b8c9a89baabbbaacaac8aa7cb9a,
     0xcbbac69796ab879c963baab8cd779babd9cabcccaba9c87bcb5bd996a9acab6d1b8caa5a6a99bba7bb7a99a9,
     0xcc8ac8acc9ba9d9ab8b88798bac78abdca78b9bda63cbc4799c8ab7697ad8b9c78ccdc7abcbcb868bad6a7a9,
     0xccdd69d866a4b1cba39cb9a86daacca977988adb8599ec5c7c8abb8ba57c9ba9dbbabbcc8bc9bda997bcb94b,
     0xa8b8ba9b8d98caa8bb7aa96494ad9acca99bc8a8bcbaad99d96aaa9b6da8a6864b8ab997aabd7a8b6a99ca9b,
     0xc85a9ab893878e8babbcc4e886bcbaca9a79a5bb8d68babcadb8889cbcaabb9cb7aac7976759ac7a9a9198a8,
     0x9dacab7a9bb7db9ab9db788b8bacbab99b989aaad9bbbdc7cba5ba97bbab9a8c7acab8bacb7aacb2bb9c75db,
     0x7a9c787ab7cbac648caabcc5cacbcc899ba9d8ba95bc798abd94cb9599caa95accbb366b888a9a6bc9c8bbcc,
     0xba96cdb77caea9d76d9ac8c9caaabcc8e46ca9b6969c8ba9a98999a95ed7bb8abcc89ad69989d8b98d7ab97c,
     0xa1aec9b6cb46bac9bca9ba89ab5babb3c97aabbb9b8dbcbebcaadd58c9a5a9bbb6aa9eaa7bcb89dbc788799d,
     0xdb9b9976aacaaaaaa8bcc8aa79c898cb99ab5a5baca9cdccaaa9587accc68bb77ac4c57bca97a82aba999cba,
     0x87ab96a96b93ca9ad7799cb8cbb9b39b976d7ccb99b87a87e64aa9c48997aa798aa7ccc998ba9c7b6b969bcb,
     0x6a4d97bcbd6b98caa5aba8a9eba9c85987c9586baa77eaac7a658ccbc99ac899ab8a58cbac8a9abb989a4b92,
     0xbb5cad99baca88dc9cbda57bbb9bdba88aac59bd4aac5c9bc88a7ba94ca7aa8b8caab934b7ca898daa83c97a,
     0xbc9979bab877ac6b86d798ba9ddc6aa9a9ca9d6c9bcaa96d7799c87495896bb9c99bad96bbcaa8aa9abd7a9a,
     0x6ba9eca5b97cb7eccc9ba9dc89a977ac4aa9cab7486949bbbb5c9bcabcac8ca4bbc9cac9acaac4aab8c898ad,
     0xabc7bcabdcaa8a996ce7bbbca799949baac99a96978a9ab989a69b98b98aab898b8aa9cb9aacdaaaabbc9acb,
     0xbabb9a95a9b8cbbac99a9bbcd5cbca96b8d87dbbc8598b8cc89c9ba6c6baa988caab8e6abbd99b999b6b97b9,
     0x8c4a7a86784ae8a99ca4dbcad8868738c86ad6bab88a598989ac6aaa9aa3a7c756caba5adaba3bba89bb9ebc,
     0x99b9baba9bd99aabb8bcb8a7bccbacba6c5baba3b98979b98b658acdbca7dcc6ab6bc869bc8ac995a9a899b9,
     0xbba8baadb5ccbc98da97d86b96b58d9b978bb8c7c7ac679bbb7aaca99b8a89bdc99abbc99968968cada8adab,
     0x0000968deaa4aaca98c9bbc9cb8b7a7b3a7a77bbaaaacba79aa8aab5bcada663dacb7b78b8b629a4abab8aaa]

/-- The index of the set of a point other than `0`. -/
private noncomputable def suborbit (x : Fin 6156) : Fin 7 :=
  Fin.ofNat 7 (Nat.bitField 3 suborbitTable x)

/-- The representatives of the seven sets. -/
private def suborbitRep (i : Fin 7) : Fin 6156 := ![1, 2, 3, 10, 12, 15, 43] i

/-- The depth of a point: the number of steps to the representative of its set, and `0` for the
point `0`. -/
private noncomputable def depth (x : Fin 6156) : ℕ := Nat.bitField 4 depthTable x

/-! ### The descent -/

/-- The letters, as for `letter`, of the first of the two elements fixing the point `0`. -/
private def sWord : List ℕ := [0, 1, 1, 0, 1, 0, 1, 1, 0, 1]

/-- The letters of the second of the two elements fixing the point `0`. -/
private def tWord : List ℕ := [1, 1, 1, 0, 0, 1, 1, 1, 0, 0, 1]

/-- The number of the image of a point under the product of the letters of `w` is evaluated by
`Nat.wordImage`. -/
private theorem prod_map_letter_apply_val (w : List ℕ) (x : Fin 6156) :
    ((w.map letter).prod x : ℕ) = Nat.wordImage letterImage w x := by
  rw [← Equiv.Perm.smul_def]
  exact Nat.apply_prod_map_smul (φ := Fin.val) (fun t _ y ↦ by
    rw [Equiv.Perm.smul_def, letter_apply_val]) x

/-- The check that the product of the letters of `w` moves the point of number `x` to a point of the
same set and of smaller depth. -/
private noncomputable def lowers (w : List ℕ) (x : ℕ) : Bool :=
  Nat.force (Nat.wordImage letterImage w x) fun y ↦
    Nat.beq (Nat.readField 3 suborbitTable y) (Nat.readField 3 suborbitTable x) &&
      Nat.blt (Nat.readField 4 depthTable y) (Nat.readField 4 depthTable x)

/-- Both elements fix the point `0`. -/
private theorem wordImage_zero : Nat.wordImage letterImage sWord 0 = 0 ∧
    Nat.wordImage letterImage tWord 0 = 0 := by
  decide +kernel

/-- The finite check: each point other than `0` is lowered by one of the two elements, or it is the
representative of its set. The images are evaluated on the numbers of the points, one point at a
time. Tables of the two elements, composed letter by letter, take the kernel 2 GiB more memory: it
keeps every intermediate result until the end of the check, and each letter adds a table. -/
private theorem all_lowers : ((List.range 6155).all fun x ↦ Nat.force (Nat.succ x) fun x ↦
    lowers sWord x || lowers tWord x ||
      Nat.beq x (suborbitRep (Fin.ofNat 7 (Nat.readField 3 suborbitTable x)))) = true := by
  decide +kernel

/-- A word that passes the check `lowers` at `x` moves `x` to a point of the same set and of smaller
depth. -/
private theorem suborbit_depth_of_lowers {w : List ℕ} {x : Fin 6156} (h : lowers w x = true) :
    suborbit ((w.map letter).prod x) = suborbit x ∧ depth ((w.map letter).prod x) < depth x := by
  simp only [lowers, Nat.force_eq, Nat.readField_eq_bitField, Bool.and_eq_true, Nat.beq_eq,
    Nat.blt_eq, ← prod_map_letter_apply_val] at h
  exact ⟨by rw [suborbit, h.1, suborbit], by rw [depth, depth]; exact h.2⟩

/-- Every point other than `0` lies in the orbit of the representative of its set under the
stabilizer of `0`. -/
private theorem mem_orbit_suborbitRep {x : Fin 6156} (hx : x ≠ 0) :
    x ∈ orbit (stabilizer J3 (0 : Fin 6156)) (suborbitRep (suborbit x)) := by
  refine mem_orbit_stabilizer_of_forall_exists_smul_lt depth (fun x hx hxr ↦ ?_) hx
  have hx' : (x : ℕ) ≠ 0 := Fin.val_ne_zero_iff.mpr hx
  have h := List.all_eq_true.mp all_lowers (x - 1) (List.mem_range.mpr (by omega))
  rw [Nat.force_eq, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega), Bool.or_eq_true,
    Bool.or_eq_true, Nat.beq_eq, Nat.readField_eq_bitField] at h
  simp only [Subtype.exists, mem_stabilizer_iff, Subgroup.smul_def, Equiv.Perm.smul_def]
  obtain (h | h) | h := h
  · exact ⟨(sWord.map letter).prod, prod_map_letter_mem _,
      Fin.ext ((prod_map_letter_apply_val _ 0).trans wordImage_zero.1), suborbit_depth_of_lowers h⟩
  · exact ⟨(tWord.map letter).prod, prod_map_letter_mem _,
      Fin.ext ((prod_map_letter_apply_val _ 0).trans wordImage_zero.2), suborbit_depth_of_lowers h⟩
  · exact absurd (Fin.ext (by rw [suborbit]; exact h)) hxr

/-! ### The numbers of points of the sets -/

/-- The points other than `0` with index `i`, counted on their numbers. -/
private theorem sumRange_suborbitTable : ∀ i : Fin 7,
    Nat.sumRange (fun x ↦ cond (Nat.beq (Nat.mod (Nat.readField 3 suborbitTable (Nat.succ x)) 7) i)
      1 0) 6155 = ![510, 1360, 1360, 680, 2040, 85, 120] i := by
  decide +kernel

/-- The seven sets have `510`, `1360`, `1360`, `680`, `2040`, `85` and `120` points. -/
private theorem ncard_suborbit_eq (i : Fin 7) :
    {x : Fin 6156 | x ≠ 0 ∧ suborbit x = i}.ncard = ![510, 1360, 1360, 680, 2040, 85, 120] i := by
  rw [← sumRange_suborbitTable, Nat.sumRange_eq_sum_range, ← Fin.sum_univ_eq_sum_range,
    Set.ncard_eq_toFinset_card', Set.toFinset_ofPred, Finset.card_filter, Fin.sum_univ_succ]
  simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, zero_add, Fin.succ_ne_zero,
    not_false_eq_true, true_and]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [Bool.cond_eq_ite, Nat.beq_eq, suborbit, Fin.ext_iff, Fin.val_ofNat, Fin.val_succ,
    Nat.readField_eq_bitField, Nat.succ_eq_add_one]
  -- `Nat.mod` is the function behind `%`
  rfl

/-- One more than a sum of some of the sizes of the seven sets divides `6156` only for the empty
sum and for the full sum. -/
private theorem eq_empty_or_eq_univ_of_dvd : ∀ s : Finset (Fin 7),
    1 + ∑ i ∈ s, ![510, 1360, 1360, 680, 2040, 85, 120] i ∣ 6156 → s = ∅ ∨ s = Finset.univ := by
  decide +kernel

/-! ### Primitivity -/

/-- **The permutation model of the third Janko group is primitive** on its `6156` points. -/
instance instIsPreprimitive : IsPreprimitive J3 (Fin 6156) :=
  IsPreprimitive.of_forall_mem_orbit_stabilizer_of_ncard_eq 0 suborbit suborbitRep _
    (fun _ ↦ mem_orbit_suborbitRep) ncard_suborbit_eq fun s hs ↦ by
    rw [Nat.card_fin] at hs
    rcases eq_empty_or_eq_univ_of_dvd s hs with rfl | rfl <;> simp

end TauCeti.Sporadic.J3
