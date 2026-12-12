/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.Primitive
public import TauCeti.GroupTheory.SpecificGroups.Sporadic.Rudvalis.Basic
import all TauCeti.GroupTheory.SpecificGroups.Sporadic.Rudvalis.Transversal
import TauCeti.GroupTheory.GroupAction.Primitive.Basic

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
recorded by a table with one bit for each point. Its points are the points to which the elements
of the second level of the transversal of
`TauCeti.GroupTheory.SpecificGroups.Sporadic.Rudvalis.Transversal` send the point `1`; these
elements fix the point `0` by the check made in that module, which is not repeated here. For each
of the other `2304` points `x` there is an explicit word in the elements `Ru.a * Ru.b`,
`Ru.a * Ru.b ^ 2` and `Ru.a * Ru.b⁻¹` that fixes `0` and sends `6` to `x`. These `2304` words were
found by a breadth-first search on ordered pairs of points, and are read with the private
evaluation of words of that module. They are private computation data: only their kernel-checked
evaluations at the points `0` and `6` enter the proofs. Neither the order of the model nor its
simplicity is asserted here.

The formalization follows the proof of primitivity of the model of the Held group in the module
`TauCeti.GroupTheory.SpecificGroups.Sporadic.Held.Primitive`, whose construction it adapts to the
model of the Rudvalis group: a table of the sets of the points, one word in the stabilizer of the
point `0` for each point, and the count of the points of each set.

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

open MulAction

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

/-! ### Words in the stabilizer of the point `0` -/

/-- The words for the first `1150` of the `2304` points outside `suborbitTable`, in increasing
order of the points: field `i` of width `34`, that is seventeen digits in base four, encodes a
word, read by `word`, that fixes the point `0` and sends the point `6` to the `i`-th of these
points. The fields are packed as in `secondWords`: each entry of the list holds ten consecutive
fields, the first of them in its lowest `34` bits, and is one digit in base `2 ^ 340` of the
number. -/
private noncomputable def farWordsLow : ℕ :=
  Nat.ofDigits (2 ^ 340)
    [0x075e96ba839fb65ee01f5bab742bf6599a00bbed6d8199ba5ab06bab55f8035bed6d0ff99697400000000,
     0x06e7aa7b83aaebf9d00aea7d740beefded1dbf97e7400ebe9a506675b694077eb7e70369bad7c035a6bfe,
     0x005ef6b6c069b7fbd0267a5ae82be9799907ed79ad47a99a55601669b5ec0ad5f69b02ae9dabc65599abf,
     0x0367f5bacbbe7e96f0766b6db4059a6d7f0755ea6a4059a6d77196e6be941ebea99b06a6ae5f806756ebb,
     0x039dab6547796e57b0aaaadbe40f65ed571bafe56780eaff99f03a5daeb41db9e5e70029bba5c16f5996a,
     0x3e9b7a5ac077b5abe01975e6e41ee656ed076e797bc03e7e5ee16eabea786e576bb909567daf419f96f5b,
     0x05f5afbb8016b6aed19d9a9aa40bae5aae05696f5640bbae9e707bbfd6f4995e5d571aa59b66403dafd6a,
     0x000aef5ac07ffa7f70a67bb5dc15fb6d5702d5fd5b800eed957196a6f7fc15adb599096676b9c0d7e5d7a,
     0x17fa76f9805999a6b096759be82e9d6ff5003e5997c0179efe901fd75fa46fdbb59b0b95799ac0aba76a7,
     0x01665bbf40bfa959b175fbef9465b9d97b0156af6a41af9bda50976b65bc0aebd9be01d99be5c5a9955e5,
     0x159965bdc1d5bbbd91d7e66fb41fa57d7d00fed6fd81aaf9eb601b6d57740079b95b009ed956801579fba,
     0x07ee79ebc2fd5a7eb000aef5bc0597bab61e9f5799809dbea5d0a566adacdeffaab90666eb6ac56d5e6ee,
     0x269fd69945ad76bdb00e6b7edc09d99edd067b56b543599e96e05da5bae4a6556ff50757b5d9c1bd755a9,
     0x02b669b5c02a996a6006aeaaf41edb6f5b00ea79bb439afe76d01a55fdac0da7eb5705ef7e5b4156ae5fe,
     0x025755978005fea7e0a6977a680296ed7b026e66e683ebfdbae0019e5bac0257ea7b0019e5bbc1679fdff,
     0x0a6fae6940bdbbbbd02b9bf9b45ef79bb903f97ad6802bbdf990f9f9ebb8159bebf903e9edaa41fb9e659,
     0x0767d7f981aa65e751a5fef5b4016965f616b6daf6c0975bdb90f6ff6a54037afa7b0fa7fda98002ffe6a,
     0x0f5fabee436597fa907db9ee5c025ea9ad0756eee645dbf665900afeaeb40e56ae6a01fedafac25ea9aef,
     0x00aabd6a819d6f6550159d559836e99d7e00b9579940955e7de00fd967ecab59a6bf1bbfeda5c0fa695ea,
     0x17fbb9fec0ebe9a6b0a997bba42f6d579e09d6e5ab459ed6e5f0a9e6d7b4039adfbf027ea67640a9b7a67,
     0x036765edcfbdf9ae71d6bfbfb86e7f96ff003767abcfbdf9aef027699bf803f659ff00af6a5f803d9b55a,
     0x07a6d67e8fabbe9a500fe7be741bf55997003ed997c055796f7037f97f58036fba6a057e9aba86b97aa5f,
     0x0b56bf55815eabedab996bdaf400fe95ea017e7efdc9a9956660ffeed66476aba56b0039ab9e80966b6fe,
     0x0a66af59c5bfea79701bb6a9b80975ebf62d7e6dbf415a5bd99176d9aad40afb5e6703f6bbf986b97aa5b,
     0x09ef9b65c0aad5b9d05f5adbb83e95769b1afb579b85b5bbbeb1556d65681d995595016eba7b407666f9b,
     0x01afed6580befb5fd067e6a5540ad5f697017fa9fecaebd9bfb02ae9d6641e67d5bf03bb9996c00eef95f,
     0x0376756ac566ad96e0dead5b98025d596f1eea6d6e80f66ed5b05e7bfabc027f7fae03e9f957495aa75e5,
     0x157bea6fc69efeab7000aef59c16a5bbba0af6a5ffcaa5599af0367f5bbc259f55e901fedaf9c7e5e95bd,
     0x00d6d5efc003a666f29bbaed64027ad6b701dff7abc59e69e7e006556af407f56f6705bbdeb980796edba,
     0x0159b5b54757e5656005fe5f7897bfdaab0a6fbb5ec0a7fefda055f657e42aeb95eb001e6e55c07597a5a,
     0x05b6fabd806d6da590d9aaebf42fdafe5f07eafe9d4379bdfab2e59fe5e8027ab5b5096ef6e7c1fae7b6f,
     0x29656eaa86e66bbfa099d9bb6c066d75b702ad96f9c169d5a5a01b56db581a666da901666699c1a5a9ae6,
     0x0757b5dac015dfa950355e7be81d67ee5b0666656940eabf9fb0797e9ab406bee7b9037bd5a64006e6a6e,
     0x179d95fec2e766a6901a55fd9ca5d7fd590755767740abad7fe037bd5e9c5edb9a9a0665d79b8057aee5e,
     0x01beedbdc01be7fad09fe7df5ca5bbbf9a0a6bbb5ec06dbbfda01ea6e9ac35abd97e01e57e6b4776ab7ef,
     0x176fed97402ea7fba25756b9785efb9faf176a5aaec037afa7f0ba6dba5c1d757add02e6ebbd816b5aeef,
     0x055bda7d827a9a96a0265fb95c5d7a79f60dded7b68df96e57a07afaa67c0ffda9661daae95bc02556e7e,
     0x0f5f9efe829d9aad701be6f9bc015ae7fe269f6fa7c056bd5e71d9eb9d580e6ae7bf00d97df941adad56b,
     0x0eaea6d68a7bafbd502779a6b426da6ea90b5b6aed87ebafe7b1676dbe9403f9aaf5006b6b5541bae7d6b,
     0x02eeba7bc199ba9af0e56b567c3d67d9b90a69ba67c079a665700025b5d45a67976e0295697f4056bd5ef,
     0x03b5795ac057d5fea09ef5966427bd66af01b96f6a41edbf966027ea666407a9ba6700e66e96801f656ba,
     0x55b5fb9f42599daeb05a7669a45597b69b0097565ac179597f61a76e66ec000efde601ed9679c6969bf5b,
     0x079797bdc2d595e5e03db9ff94ad999be502b5bda6c1bad7db7007bea7f87ef6b59906d79b6541badf55b,
     0x003aeae742fed9a5a055fb6eb40166eb95075e95998b5e5659d065db5f980bee659b095695f5cb65a6fe5,
     0x0d6ad75e8097b5a6e057aebbfc02e99e9f02ea5ea68069efeaa019d5badc65b9d97f05b95bf7426daba55,
     0x001ffe9f8025dbd9500a97db5401db9e5d1d5f565ac6577fe6609a6b97583d7bf57a01665eae4195a7da6,
     0x09fdfebec36d5e5793af579f98259bf5be017fbb9f807ae7d9b01d59ef5455aae6de095aea7ac296b7ab9,
     0x06bbfd6dc016997d60dbea56f401d5ed7519afbba5425d7e69515b6d7b541abaabe71b69e7bd400f96657,
     0x037fe5ef4767dbbb509eebb6b81a79e5ab066a675e4276efebf0a67ae6943d5a7d9605e7bfa9c0e7bbee7,
     0x1ee5e6ba40ebaad7a003e5996c076ea5d701a579fa41a6657bd0af55bf5403ebd5b7295797efc015adb69,
     0x03e7e6979badbef6600a7ba65c655e6adf0bb96ae5c006756ea1d66bd69879efe9a501eb9f65c055696d5,
     0x07e7e6aec00fb66572bd6ed5ac276efebb0baa76e9429babd6b05adebbac295b9e6e0e99be6ac76aba567,
     0x025eff6a40dfefed902a9566645aa7e66d7e5e7ed7415adb6af2975ff6642957fa7a05e7bf56406796759,
     0x0e6daf9780ef966de017d75af41a79e5a701ba6dfe4027e95fe09a79efe43e9659ff0e7bd5e9419d9ba9e,
     0x00d59e658d55d9b6f0177dbee82e9b6e9f0996ffa681d55f6561be6fbd642f5796af06fd7ba7406e7bfdf,
     0x009bbadf401deb9bf002ad96f476a6e999006f56a7c2e65f9da1e5e697ec76d6fba907e7fb5e40669ee95,
     0x03eb6fab80067e97a0059e7f795f5d59dd0276b95bc16df599700db567b40d5ae9aa07faedbb8029beed6,
     0x06567ef5817bb9fa506fae6d9826fbfa7e0dbbde69806bf9fa50b6eab57c01e5e5ee079bb999457fea7a7,
     0x03ad5a6f403adb96f0007ef9741f656bb71a576bd9c676e7db615fb556ec0abbbb9d00aa67fdc09f57e6e,
     0x00367f5b406f55bd505b57f9f406f9be6b555f9a5b803a6ab550ae6a755805aab97505be996d40f65ed5b,
     0x37feb6abc26b6ff5f1659dba7877f9ebed000fd96785d5f99a606bdfbedc6dbaa6fa19e59d6bc0fa6de95,
     0x0699effec057b9dae0d9d5bd7c1ea5ffed29a9d96f40ebf6d7b095957be435feaf5700ed6bfa81a95fded,
     0x1f55995e82bbdf5a70b7aa6aec55abdaaf02ae9daac06d669bd095695f7c27abfb6a003eee75c0677ebf7,
     0x0d6955ef426eb5abe01ffe9fec035fd966001e7995c9befbdbd03feda56429fefeea2aad7fb980e9a5fad,
     0x03e9d6a942a5565dd0015af5740055796e0166e76e41995ef5d0799f56dc0ebe6efd02fb6d7f42dabd7fd,
     0x065eb95d40e75bea603e56eb780eaff99b3ba9befb429aeb9a51aaae7ae80fba659d166fae7ac0775bde9,
     0x059e9a698d5a55ef60376bebd4026ade9d05ebba6f836657dd50297d5ea83f59959e00fb6d99402bd9a9d,
     0x07ffbfe6c0deea59b3db6e7bec27b59bad06ba69fa82b5af55f06a6ffd747fba5fa6057665f681fe5bb65,
     0x025b5ff640dd56df60ad5bd57c5bde666d0057a7bfc67eb9a7a0b7aa6afc0379a67d01daa5bf81ee97af7,
     0x00019dd9800e7adfd02fbb55e427e95ffb09ed956dc16bbadb5057aebbec176a66f90b9a976a8aeeb5eea,
     0x0666e96bcaafebd791b55ab5e80ed566fe0db659fb45aabef9f0037fbfe4297fe9e6026bb59e83999abbe,
     0x1757e6ef80faf699e09d5ef6d8356a7e7b00299ba5c57effd6a00eb6e59c0dfeffab2ffaf5b946edaa6fb,
     0x01debe6781ff6fdb50fe7be7bc26fb56f500976b654059fa9f903bde6fa80d9d97bf03aeae79c0e95599a,
     0x01e69997c099f976556adaf5f827e5e5ea0019dfaf83db5f6fd03bf655b41f656bbf079f6bfa8003ebd5a,
     0x017edafa41aedb669003d6fab800ee79d700069e7e43e9ba5b606a5f55e4a66ebb9901e5b96e8156b9656,
     0x02e9abb58559d9be50e6a5d7e82dff9baf06a7e6fb40006796d005bda5a8059e667e06d5e999c09edad57,
     0x099aa6be415feee7503bb56f6801fe76b503ad76b6429b6e997002bed7941b6ef59e07faefbb8069db99a,
     0x00baef59802af5be505fdf6fbc365569f90ae9fdfbc0f9ee5ba0ea5599649575afbd1b5b6969c1965ab77,
     0x0256e7fa40a9b7a6b03f55f59c0ff966da05696fabcfa69f9f601bb99b5c2a6aed9600a6eaf54066d75bb,
     0x0965a7bb405db9ed5006bbfd6827dbbbda0a967a65401a9f5fd06a676ba40e5e7f7f0de7bafbc017bdad7,
     0x02969ae54757e5e5602fa55e9c17faff9b055d67a68a67d7fe90a5e5dbe43daaaf5a03dbd999815a6e6be,
     0x03bbd6f680be957af09ef59a9c1a597bdb0ffeedabc016fe5b50efa56da8ba6599fe0bfa79adc1bf5599f,
     0x099eb79b43b65b9b5159a95b5479665e5f00166669403f659f72579d57bc03a7b9ed0b9ae95f40f65ed5f,
     0x1dea997e4655a6e5d0a6eaf59c6ed6b96d0097f796c19ad7bb90ae579ab49ed76aea0039d965417f97dfb,
     0x019fa5edc002577ff01fbdada40bbe7e950979795dc5ed6a6fd025f9d9a81dd79b9f00666eeac03ffbb69,
     0x01756f9680559e6db01ea6e9bc2d5599be003fd6a946997af5705afb9d640ffe55ef02eeba7ac1d67ee5f,
     0x019eb9be8eebd76550d97a979809fa99590bd6eff9c1faeebb5065daeddc6ab5e9bb003bb656c0d76feae,
     0x0a7a5bb7479f5e56703bf5afec95ab9e6f059d6fd6c265a99da003767664079ab9db009eb5aed75b595ef,
     0x06ea5db6407796e560000aef5475975bae27697baa40b66f5b7016bb5ad809a65efa06eb7d55c27d79f77,
     0x002a956a45b6f5afa015a97fe406a9daba03bd5ffe89fa7ea9f0767bafa81e9bbdb5027b6b57c296b9a6f,
     0x01db6bf981fee69b607fda9b74005e6d550003767a40b6f6599017fa9ffce6a7959d0b7fe69641a67bfff,
     0x0b55f6e7869aa6b6e0003ea57cadbff6ad019fa5eec02f579690efeadff4055ba6ff06eb9f5bc69f6f9e9,
     0x07a66fbb8557aabe50179d95f8009dae550196be5a825e6ee55076b7aab469bd7e6b01ed967ac005f9fbe,
     0x0176a5aa81579fbb70e6ab97f5aef565aa00e6fbf783bf97bb5003767a9c37f9e6a503ff9579c19bd67bd,
     0x2575597fc076a7ead00299ba6c3759faae16bd7fe980956fdbd005696fa416ff56bf05e7bfaac02bb9ae5,
     0x001e6657c156b9e5601d5f56542f5796a70a67e9e7465d79a9901bbd9b6c3f9b7d590197566f42659beea,
     0x0fab999bc03da96690fd6bda5c0035b99d09e66d6f41aeaebe659aa5ba5c35eb9e65001ea6e940eee6657,
     0x00fe6dfa4059d9ae61b59a6f9c05affe9e02dafbeb805757e57069679b5800fdbdbb01e5e6978166797dd,
     0x09ebeb5f81adb657e0aaba55b802599dad009f5e7d80efb6bbd06d79f65425e5ae7609699ffe40e65fb9b,
     0x075b6aee49fb9abef003f6f6dc0aed7db901dbe5ab85dbf669907667dfec596b6f5605696fa9c0027ad6a,
     0x1ded6afec1e69b6650156e9beda9eeff5b0fe59af580bea675701ed669e80ebdbbd7000756e7c6b6597f6,
     0x001e6656cd6aa5add027ffbbd83a7b9ee7003bbe56c1fe76b6b27e9faa6c6faa9a6602666f6983d67f9bd,
     0x003bbe55c0fabfde60d65569a80dd9d9a70069e7b645b57be9600156e9b825695ea5027ba9b94077eb7eb,
     0x00a5e9e742667af5d03a59fde425eee75a002ae9da439a56de700277d958a7a7aafe09f9f9fa839befdff,
     0x095b5fed80ffb699900ad59f685eb5da79015ffdbf427fbbf6e35a7eeb5c2fe76a5a0fad596f825ea69ae,
     0x0fedaefd869b56bbd0166d695c001deb9a0296675b81bbfd7da05a65f5ec0a976bf91e5bb6edc077fdea7,
     0x0a7ff7da8279a7f6503fd6a99c0d7febfe05bda5afc669ee96f002faf7b43dfaa9a606e5e795801a79faf,
     0x0766a76b41797ebfa0d5a6766c06fabafe00b9db9a46e9d7f770fa9eef542b9e66a50bf6a9fd835797e9d,
     0x0a5e9e79c1679fdfb1596ea79401fb9e790beffab5c0afb5e6f029f6bbe8def9bd9606f696f9c5e5797da,
     0x0ff669f9403fba5b63eaf9e76c2556e7f71a96959e82ef5dbdb166efdb5cbbae9759036b69fe82557e7ff,
     0x03997ee5c3a9567ab03d6daa78055efa9a2e5da7d5c0d6b9677019dfaffc55aab5e603fd6a9ac15a7eda6,
     0x0d6fb5b9c05b6b59b01ea796583db5ea79006fedae9ed5a9665059eba96826af999f06a5ff7b426a7b956,
     0x01b5b6eac07fb6bef19b6bb66c06e6a6ff003aafe781b9aa65e0956b7ef803565ae6037fbfe9c36bebd97,
     0x029ff7db40169eeb505ebed7541d95bfaa0ef6babe417f97df72ae5e7e743e9659f7003767564ddedeaa6,
     0x07dbeaee4367a9fae069a9ebbc07be6a9f3fdb955f81fb569ed009f7f99801b5f96f0d7bfdf5801a79e99]

/-- The words for the last `1154` of the `2304` points outside `suborbitTable`, packed as in
`farWordsLow`. -/
private noncomputable def farWordsHigh : ℕ :=
  Nat.ofDigits (2 ^ 340)
    [0x2e7ee99a456ba9aa50bf9fa69815f5fe5501efa56a43565ae7b07b557eec166eb96b000aa67f809aa5666,
     0x006d7e5ac5e6d5fd906aeaafbc27f7faf709956aef81bbbd7da0d57e975801ed55fa159b5b5bc01976bb6,
     0x0577d5a542bffbae909ef95ed89bf5bbd516aafbe6c002577fb05f9bff7400fa5bda03bbae76c16ed955e,
     0x01eee5668095ef5a900abf5b6c0dfeffaf00deb6fec1ed7e5fd01abf9f5816ee55fb0ba9feefc2b5a7dbb,
     0x029eaf59800077b7603f656fb82bd69fad0d59e65ec6edbf96e00367ed9800b66f5a0d659fb7400799957,
     0x039eb7fbc037adbff026faf974035d995a01eb99ed875ef999b1a5ffed5c55feaebf0aa65a9ec017da6dd,
     0x003ed996c176afbdd75eb56a58035b57bb0196a6f780da9feb909e597ff406d5a9a503fdaa578ddfafea5,
     0x159e66598d7e5d7b700359a5542bf5fa5f001be6f941dee6a95001dff7a41a6f6fad0abf6e5b4255955df,
     0x037bfa5e439ea967a3b9e7ee640997ee5f006eb9f541adad5670a9aedb682f6fef65055a79d68039d5f9f,
     0x000756e6c0299eed602ab9676c1bafe7da055965de42b5ef55b02eba69740fd6a7da02b5fda7c1aeb9a9a,
     0x055e7a6e806ef66d7036765eec9fbaf7e6003f6f6fc055796fb02a956aac76799af50d59e65fcef966dfb,
     0x002eeba7401f9f9aa036d95a780bee659f03ad76a640dd6bdae039d965ac05757e5b001669b580379bdf9,
     0x01d9dfe641beaf5ae07d9566e81b6d679a09fef7da402bbdf5905b9d66982557e7fb0ad6afdb42bbdf9ab,
     0x029e5fee865db6fb505bb957fc00fbb9db0077ae6dc5d5be5bb0376756bc576bafe936ee799a40dda9ee6,
     0x077f5be9801b6ff6a02db9f5a8abad7fff17db5a5582b9f996e003bb657c0ebf6d771da99aaa403e9659e,
     0x03697ad7c06db6b560159965b805e6d56700e59ed78005d9b96009dbbfa87d69bef500fe575f4025e5e56,
     0x00ff9eab83556ef6d0369bad5c1adad56f02fa55b6401e6fd5a003bf79dc02ba7f7d0029aba6c2dbaad5b,
     0x1569999540dab7fdd1797a9fd403aafada001e6e57c0fe95eb707fbbde746fdbb59f0966fde980199bba7,
     0x27b9659742fefbfde0e6a6d7e80b5edba5035f9a7bc57ebda9500bff9afc27bd66ab0ed597ba83769bd55,
     0x01f9a95a80fbdf9ad0027ea6a400ed5e5503ee66e9406e5a7bd00d6e67ac0bdadbdb2ffa97ab80199bad9,
     0x03757afb40a759eb601ef9aa5c7d5aea7906bdfbefc19b996ba05e955f5859daf55e01f9dbed80ffa7dae,
     0x0679d7f943fe7aaf700a5ae6945b9aae79036f7af7457e79fd50667befe83ee955fa027ea6abc01ffbdbd,
     0x02b9eff5819f9f96606abdbfd4bbee975e19f659fd4679679af02e57fe781579fbbb09a5f5d6cb5ff6db6,
     0x05e9d7ddc0bf9beb602bf5599c02aeb95d00beaf6f85e6eae6707bea7fdc1e5e5efb0019fb67407a7d7ea,
     0x0015ea9783afebe9f007eb9ed43a55dbd600eb6e5ac19fe5b6e003f55f54059b5a5b16ba7a96c79e67bd9,
     0x00a9affb42fe7bfde00979f9d806f9be670976f65bc0dff5bfe009ae57f4156bbe7602dbd9abc5999afd9,
     0x06995da740256dbe603955d5a43baf6a6615e6f96e8ad9b6db92de9ae6a427e7aba907db9ee6c5abdb9fe,
     0x0fe6abdbc003a666b0269b9da896d99af505f796ef417faff9f000666ee43eff6a66000a5bb5896abe7ab,
     0x0003ea55c5e9daa95005fdf6f42fbfeadf097fb9fd8003ffffe05795bba81a9fe9fd19e6d95e41bebbd9d,
     0x03979fddc1e59f66a09eba66d40037adbe06a55966c2daaae7d0aad7a9941ee9e7aa1dffd5be802566a6a,
     0x0f9f97bfc03d565be00bff9adc17e9af5d06e7d55540afd566b00569bb980066d75a099d965b43f6bdbb5,
     0x016dad65c05d7ffae01ba75fd81adaeae502b5bda5c035beb660bb96ae6c0bfa959705adebbbc5d55aa7d,
     0x03dbbd59406796799055aee77456fe99d505eda9ff40da5eb570019e5b9c1ffeff9f1abada6d865a7faf9,
     0x02bb6afd87be95aa701676e65816d7ef65016dad67c00ee79db3697967a40b6ea55a0769d96a4166da66f,
     0x256b5659805e6d56b1eea6f6e800a6ae9f157fabaec009bab9a0de6f796496d7f5ab06aeaafac16aaff7e,
     0x06a5d967c19bf66553fbfd65a4039d5f97019fa5efc05efb9f909ba66d58069bd7e50025b5d9c2bef697e,
     0x000debe980296ed7f07bfbb5780def56590dbff975c0be9e97902b9eafe40077eb7d06a7d7fbc0096d76b,
     0x039a969e801ad67db0029bba6c25bb6b9a0657e6abc37a6aada02d9bd6ec057aa5ff057ab6ab47d669955,
     0x17d5eda5802ff6d7e02b6b5fd8bba9957a00df6eb74bb6e957736d5ff6f806eeaa6e005adebb4a5a6b96b,
     0x06656dfa80f9a659d05e7aebd41bfb6bb70669f96d81a67bff702e55a96c0f69af551b6d99bd4379bdfaf,
     0x29e6df65c1aeff5bb2aa7fadbc09dae5670036765e81efbf5aa02aa7fad40699696607da57ab80039adfa,
     0x16b6bfa7827dba5570bf5d65a8255debee056b9da99adeaeba709e9e65a82aeb95ef077a9e654a5ebaa65,
     0x057e7d5940e6a7a7a1aefe757cabe5599b1dbe5abec00aaeb7a006f56a5cb9e6799f0265db9e81bafa7da,
     0x269969db41af7efbb0005afbb417a5aeb51b55ae7bc1be7faef1f7ef965407666f9f057edb57c06ee66db,
     0x07556b95419fad5fa0e9fbfbb85e6d5f5901eff65947eb657ba005bb95780beb5b653d7ab65f8b5baeaaa,
     0x079ed999c1f656bbb06f696fac0bad6edd09ef7a9a43ff567ad03b5a67d400a66e9f05bd7a9f40ffb6aab,
     0x0b66fa67879fdb9fa0d96d9ad85e76aa6a19aebba541f96ebdd0569fbef80dbfb9aa29feed954025e79dd,
     0x1b56a699c16a6ba6d09da97ba806fe5e6d039679fb816ff56b7002dbd9a40ad5f69f02fa6b6a81babaeae,
     0x069f5baf400dd9eab05fb5b57407d7adad0aa65a9dca6df595617ebfef5839bfea5a0095fa9dc79eebf9e,
     0x067fe9bd836fe6fb600ab9dbd835daf566056b9ffec06dbaf6d0fb6d99bc09dae56b06eb9f59c0397ba95,
     0x2b5d7a9b825a57ff53aeab5eec02a99ffb09d57dae800e7bbed15b567bd40efd6bf700666eebc5efb9fa7,
     0x59bfadbd835fbf9e557b5feef8175e579f03beeb7dc266fefee00799f5681efa9ffb037ba965c0da5eb5b,
     0x076efe6a80bae7a9e2eeb5b5b42bbdf5ab06d7e7f640da7eb5f07f9dad9c057fea79395bea9f415f559f5,
     0x16f6e9e6c025d596716fa96f7c265bbe6902ed95658379a67eb00faf56ec5597559e0d6fb5bbc0bd55f6e,
     0x05f667edc36e56eb607ef95e64397dbaee05abafd94002577f7000e9999c16fe5b67079b596786669796f,
     0x0057a7bec15b9656a00097565402fe9e6a0017e769802dea9aa01bb99b7c37aaf95a2a5f79a6c1fd979ed,
     0x2bb59ae7403a66f9903efb96e89ebd559f01baeda5c07ebafe6095df6e640defadaa0a7fbe99835d5a96e,
     0x05afef7f407b9a6b61a9d59edc1ed6b5fa0e56b565c19d99aae00f57d59807b5ba7a0e9aad5bceef5ff6d,
     0x01d56b5a800a9b7a50d9669a583ae5afa9005afbbac029ee99f0fe9b5e5c0e6ae7bb007766e6825756aee,
     0x0355766d41a5ae7e603ea5ee6439a556760abb9ee541fb9e7a709b59be5c07e695b556ba5b568d977e6f9,
     0x05d7ba6a401af7efa07ee55bf40b5656ee057e999980fe7e79e01aa9b9f4015e9ef7097feb9e8397b5695,
     0x057a7ea9816557afd03ff957ac2bbdf9a71eb5ab5acad95aa6e06ebfdf5455da67e90179bab9417bbb596,
     0x0669577f806ed66db0ba5d65587bd5bedb016ee7fb87a976a961bbd6edb80a9ba59601b7daab41ffb69b9,
     0x0efa9beb43beb59f9037bd5ebc0677ebfb17fae565417f7dbeb3a6559a6c16b7aee707557f9582e97df6d,
     0x35fe7ad9803d567a615f96eb9c665db9ea059b699ac05ee7efa01d5dfa982e67ef6e0ba6dba6c00ebf6d6,
     0x0659e9a78016beee70ba97b5d80299abd5001a55fd40ebdbbdb1955fde74567d59b91659faa5807fd57db,
     0x03fa57afc6799f6da1a6abf9ac1a79eda705795a9980002577e037fbf9640003a66502bd679ac02959ab5,
     0x195b5bf6c00a6ae971dd6adf9c0e5966e615ee565f43eae666b0f5d6bda826b6ff5b05a597dec096aa65d,
     0x002bf5594007fb6bd07eb5b6f407b5aa7a05fb957d81b57a66f006d5e994269ff9a51d96b5fb809e5b95e,
     0x1d5dfa9dc16efbbea016eae9741a597bdf01da9baa416f696b7009eb5afc3f5af69b2aee5a6946e5ab5e6,
     0x0d69afffc036d6b65039e6b7d997e6a5e500fe66fd40a5e5aaa29f99eba83967b5f725efb9b780776ab7d,
     0x00b7fe6e40035b57a07abf5a9c05fea7f705696faac1ffeff970003ea56c0ab59a6a05ad6bbac99fa6fbd,
     0x05a597dfc02fd5a7d06adf96e409bab9b705af66d940ab5bd7e0dda795f8016b5aed03bfbfed807fd57d7,
     0x0e6e55974256db6be019e59f643fae675a0a6e667f85fe5ebee00beafe98095dbbee0369fad6c5ff96f6b,
     0x035f9a79c02657a5a003979fd80ddaebf501ed967bc69b7fbeb06a7d7f9c0bdf6a9a05a999ea41fa7d9ad,
     0x0baadf66c25e5657f01b9fe5b80fd667da01aea9ff401a67bfe0f5eb65980195f9a925f9d9aec1ed55fb7,
     0x01de66d582af5be6b01ae5be7899fefd5f1e6bb96e8035b99e707ba7d9681eafd55907bfefde400eb5db9,
     0x01e7f7b74276a5a66097567f64007b659d027f99a6803efe5ee25dafafd80dd9d9af197dbaaa8196f69fe,
     0x0ad59f6fc0695daf5166e769640d66956701b6a79a41e6be5ee019f5ed5c1ee97afb0069a9eb4055feaea,
     0x059da57d40ed759dd05d6d657425dad9670059b6994f66e695b0b9ebb9a405feaea65ea55aadc077eb7ef,
     0x17fefe9d85de96afa0029bba7c1dafa76f09796a7747576dbe615656dfe469b6965700666ea641f7afadd,
     0x01b9a9bdc0da6eb5b06bf5b5a436d6b66b256ead7e405f9fbff1bbeeff7c77dfafbd075d97be8095daeda,
     0x06adbfbe81e99e76500d6d5edc0e7a69fd026e56e68025e5656196f5aa5c02b5a7da0efe56ed41dafa767,
     0x1beada954f579569d15ffe96941a6a7ae7066b9eee42e57fada0a577d66816bd657925d67db6c07b9d7f9,
     0x16766b9dc15adb6ab156dbbee41db56dbd06fd5666c2569657d26fda999400ffe55d095f99ba80aa55959,
     0x3efb96edc399ba5b701f7eafb4d5f9a997007ba5eb8026efde901b55ae74097f56651665eaa6406a966e9,
     0x0e676fba86eefb69f165d5ead80dfabba906eff9f54055ba6f700efe7ed46d6dadab07e7e6adcaae6b95b,
     0x01edaad98166b9d6e0006d7e5405b5bbbd016ef97d4027bd6690b65a5eb42ea969db0fe699d5829d9aadb,
     0x059fbeb6c055fe6660979d6d58559966d706dbfdadc0e5f6a5e015f96eb4da577fdd03bf9976806a7567a,
     0x1ad57f6d406b6efe91955da6d8039d5f9b01b5dafd80f66ed5702ee965f83d7bf99d037eba768bba597f7,
     0x001beedb8abb99a5b0d79b6ee83b65ab6a15fb556dc007f56f5005f667e82796efee055e7eefc0deea59f,
     0x1aba6dad45ba66b6f1f5eaa6b805ba66b5096ef6e5c07e5fa6a0ff566fe4001d5b970eedb99941ad5ea7e,
     0x0e6fbf7dc15a6ee7f1ee75fe9cfa695ebf0fdb55ddca6eebb991b66beae817b56f9e1a5d6fbd80fedb695,
     0x2ee97a9a816ea7fea0595bd754669ea69503b57eb940a5d7fe905eaeabe409b9db9a03997ee7c069aafe5,
     0x00bd7abd895e5b556099ef99a8359fd9b635ea9bab403569fb6027b6b56c79a5d6be00ad79f681b57a66b,
     0x02a69aa580356a7e6019f5ed6c77fe9ee61a576bdac00def5790efdffe686ee59be50bfa79aec19a9bdaa,
     0x015679b7c0eabf9f716799ba9895e9e5ad3bd759fa40ebe9a675a75696dc0ee9f9ad069e7a69c0ab65beb,
     0x039daf654155aebf901766e5ec7b5e7ef616659abf417d99fbf02bd6ed5415a57af51db6eff98069b65e6,
     0x15d6b69f42b5e7dbf19aabdb98195d979b0ad5bd56c259db6eb015e7de5806ebb69b00057a7b80d9f5ed7,
     0x196dbaeec01e7b6650dba6e9a80079e65f03667a7a803a9567906596adec01965ab63ff6adba8079ab9d7,
     0x0bba7e7942b5a7db7009d679680ad6959e001e7996c03bae5ee06f6ba6e417a956aa00de7baf4656d6fd7,
     0x017e769fc6a955faa03da69b94029aeed6002fa55e41aeff5bf1dfdbbfe401bad7da01b9eff6c3f5bf697,
     0x0fa6d6fd80eeeb9d7019b5d6fc16f9be9a0175afdb800af59e509ad67be802ffe6bb0abae579c367ba6f6,
     0x003fedaa40a5f665a059ff9fa4277a5a6e0025b5dbc55d99baa00e99bd6403fe5a9e09fe675d829bd9ab5,
     0x01fd5bdbc5d6b6be50f657f5a83e7fa6ad05febfe5c0eeae5ba15febeaec076ea5db1f9bf6d7800257ea6,
     0x1be5bdaa801dafa75377eae6b826efdeab05ae9f9940dd9d9ab03d6fabdc079b5bda0db567bbc1f57aa5d,
     0x0ea6daba40ab6e9b90d6d7e6e80ad5959e0155e5bfc2ae57ef51ab9b57f81bfebdb605e99ed68179efd99,
     0x029fd655815ebaef709b96f7a4000fdbda009676db40ab65bef016ebed941e6fd5bf05fbaed68697f997a,
     0x00deb6fdc0779665601ffeba980d6b9ebe069e7b6ac0bea675b257ab595401bd5a9b02bed79ac00d7e69d,
     0x0dfa55d54296eaa5602fea567c9e655d5d0aadabea47ffaea7719b6b5ed83adb5ae506556af9c39adb59d,
     0x0dbf656d4056bd5eb01755e9f46bbf9d570d59dbe94997dbbed005e9d7d801a79e590aa6beda4759a99da,
     0x005afbbbc0aa6b55d01beedbec6769af5b0166fae7405f9da7b0356657d466a759f602ab9675c1f6e7b9f,
     0x019e97f680be957ab01766e5dc035b99ef0975ae994a9fe59b60676bda746d5fbf9e25ed69bdc5b9a965d,
     0x03e666e9457eadfba1ab667e946ed5bb6e015fb5568065b6eba0295fd9b43eb567a6027ea6a9c0def56d9,
     0x0d695b6a45bafb66b17a5faf6c09bab9bf03fa5f9980256ba9d05e797b9800d6b966035fe66745f69579a,
     0x000000000000000000000000000000000000000000000000000003beeb785d7ffaf7003bf5af80bee6597]

/-- The words for the `2304` points other than `0` outside `suborbitTable`, in increasing order of
the points. -/
private noncomputable def farWords : List ℕ :=
  (List.range 1150).map (Nat.bitField 34 farWordsLow) ++
    (List.range 1154).map (Nat.bitField 34 farWordsHigh)

/-- The finite check for the set of `1`: the elements of the second level of the transversal send
the point `1` to the points of `suborbitTable`, in increasing order. -/
private theorem map_transversal_one_apply_one :
    (transversal 1).map (fun r ↦ (r 1).val) =
      (List.range 4060).filter fun x ↦ suborbitTable.testBit x := by
  decide +kernel

/-- The finite check for the set of `6`: the words of `farWords` fix the point `0` and send the
point `6` to the points other than `0` outside `suborbitTable`, in increasing order. -/
private theorem map_word_farWords :
    farWords.map (fun w ↦ ((word w 0).val, (word w 6).val)) =
      ((List.range 4060).filter fun x ↦ x ≠ 0 && !suborbitTable.testBit x).map fun x ↦ (0, x) := by
  decide +kernel

/-! ### Orbits of the stabilizer of the point `0` -/

/-- Each point of `suborbitTable` lies in the orbit of the point `1` under the stabilizer of the
point `0`. -/
private theorem mem_orbit_stabilizer_zero_one {x : Fin 4060} (h : suborbit x = true) :
    x ∈ orbit (stabilizer Ru (0 : Fin 4060)) 1 := by
  have hmem : x.val ∈ (transversal 1).map fun r ↦ (r 1).val := by
    rw [map_transversal_one_apply_one]
    exact List.mem_filter.2 ⟨List.mem_range.2 x.isLt, h⟩
  obtain ⟨r, hr, hrx⟩ := List.mem_map.1 hmem
  exact Fin.ext hrx ▸ apply_one_mem_orbit_stabilizer_zero hr

/-- Each point other than `0` outside `suborbitTable` lies in the orbit of the point `6` under the
stabilizer of the point `0`. -/
private theorem mem_orbit_stabilizer_zero_six {x : Fin 4060} (hx : x ≠ 0)
    (h : suborbit x = false) : x ∈ orbit (stabilizer Ru (0 : Fin 4060)) 6 := by
  have hmem : (0, x.val) ∈ farWords.map fun w ↦ ((word w 0).val, (word w 6).val) := by
    rw [map_word_farWords]
    refine List.mem_map.2 ⟨x.val, List.mem_filter.2 ⟨List.mem_range.2 x.isLt, ?_⟩, rfl⟩
    simpa [suborbit] using And.intro (Fin.val_ne_zero_iff.2 hx) h
  obtain ⟨w, -, hw⟩ := List.mem_map.1 hmem
  obtain ⟨h0, hwx⟩ := Prod.mk.inj hw
  refine mem_orbit_iff.mpr
    ⟨⟨⟨word w, word_mem w⟩, mem_stabilizer_iff.mpr ?_⟩, Fin.ext ?_⟩
  · simpa only [Subgroup.mk_smul, Equiv.Perm.smul_def] using Fin.val_eq_zero_iff.1 h0
  · simpa only [Subgroup.mk_smul, Equiv.Perm.smul_def] using hwx

/-- Every point other than `0` lies in the orbit of the representative of its set under the
stabilizer of `0`. -/
private theorem mem_orbit_suborbitRep {x : Fin 4060} (hx : x ≠ 0) :
    x ∈ orbit (stabilizer Ru (0 : Fin 4060)) (suborbitRep (suborbit x)) := by
  cases h : suborbit x
  · exact mem_orbit_stabilizer_zero_six hx h
  · exact mem_orbit_stabilizer_zero_one h

/-- Two points other than `0` in the same set lie in one orbit of the stabilizer of `0`. -/
private theorem mem_orbit_stabilizer {x y : Fin 4060} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : suborbit x = suborbit y) : y ∈ orbit (stabilizer Ru (0 : Fin 4060)) x := by
  rw [orbit_eq_iff.mpr (mem_orbit_suborbitRep hx), h]
  exact mem_orbit_suborbitRep hy

/-! ### Primitivity -/

/-- **The permutation model of the Rudvalis group is primitive** on its `4060` points. -/
instance instIsPreprimitive : IsPreprimitive Ru (Fin 4060) := by
  refine IsPreprimitive.of_forall_mem_orbit_stabilizer 0 suborbit
    (fun x y hx hy h ↦ mem_orbit_stabilizer hx hy h) fun s ↦ ?_
  -- A union of `0` and of some of the two sets has `1`, `1756`, `2305` or `4060` elements. The
  -- points are run through as the pairs of `Fin 58 × Fin 70`, which keeps the recursion of the
  -- kernel shallow.
  simp only [Nat.card_fin, Set.ncard_eq_toFinset_card', Set.toFinset_ofPred, Finset.card_filter,
    ← (finProdFinEquiv (m := 58) (n := 70)).sum_comp, Fintype.sum_prod_type,
    ← (finProdFinEquiv (m := 58) (n := 70)).forall_congr_right, Prod.forall]
  revert s
  decide +kernel

end TauCeti.Sporadic.Ru
