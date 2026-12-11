/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SpecificGroups.Sporadic.Conway.Two.Transversal
import TauCeti.Data.Nat.Bitwise
import TauCeti.GroupTheory.GroupAction.Closure
import TauCeti.GroupTheory.GroupAction.Stabilizer.Chain

/-!
# The order of the permutation model of the second Conway group

The permutation model `TauCeti.Sporadic.Co2` of the second Conway group on `2300` points has
order `42305421312000 = 2¹⁸ · 3⁶ · 5³ · 7 · 11 · 23` (`TauCeti.Sporadic.card_Co2`). That it has
at least this many elements is `TauCeti.Sporadic.le_natCard_Co2`; this file proves that it has at
most this many, which is the harder half of the Schreier–Sims order computation.

The upper bound comes from a graph on the `2300` points that the model preserves. The stabilizer
of a point has orbits of lengths `1`, `891` and `1408`, and the graph `adj` joins a point to the
`891` points of the second orbit. Only the invariance of the graph is used below, not this
description of it.

* *Invariance.* The points are relabelled so that the generator `Co2.b`, which has `100` cycles
  of length `23`, adds `1` to the residue modulo `23` of every label. The graph is given by the
  row of the labels adjacent to the first label of each cycle, and a label of residue `i` is
  adjacent to the labels of that row with `i` added to their residues. So `Co2.b` preserves the
  graph by construction. The generator `Co2.a` maps the labels adjacent to a label to labels
  adjacent to its image, which is checked row by row; since `Co2.a` has finite order, it
  preserves the graph as well.
* *Refinement.* Let `g` be an element of the `ℓ`-th member of the stabilizer chain along the base
  points `0, 556, 11, 48, 62, 82, 13, 1`. It fixes the first `ℓ` base points and preserves the
  graph, so it preserves the function `profile ℓ` that records which of these points a point is
  equal or adjacent to. If `g` preserves a function `φ` on the points, it preserves the function
  that adds to a multiple of `φ x` the sum of the values of `φ` at the points adjacent to `x`,
  because it permutes these points. Starting from `profile ℓ`, a few rounds of this refinement
  give functions preserved by `g`; this is colour refinement, as graph isomorphism programs
  use it (McKay and Piperno), with hashed colours. The functions are stored as tables, with
  values reduced modulo `4096` and sums reduced modulo `4095`; the reductions can only merge
  classes, so they do not affect the argument.
* *Basic orbits.* The element `g` maps the `ℓ`-th base point to a point with the same values in
  all tables of level `ℓ`. The points with the same values as the `ℓ`-th base point form a class
  of `1408, 567, 96, 10, 4, 3, 2` points for `ℓ = 1, …, 7`, which contains the `ℓ`-th basic
  orbit. At level `8` the tables separate all points, so only the identity fixes the eight base
  points: they form a base.

The first basic orbit has at most `2300` points, so by the order formula
`Subgroup.prod_ncard_orbit_stabilizerChain_eq_card` the model has at most
`2300 * 1408 * 567 * 96 * 10 * 4 * 3 * 2 = 42305421312000` elements.

The labelling, the base points and the numbers of rounds were found by a computer search. They
are private computation data: only the kernel-checked facts about them enter the proofs, so
nothing depends on how they were found.

## Implementation notes

A label `23 * c + i`, with `i < 23`, has the two *positions* `46 * c + i` and `46 * c + 23 + i`.
A table holds the value of a function at a label in the fields at both positions of the label,
so that the labels of a cycle of `Co2.b`, read from any residue on, are at consecutive
positions. The rows hold first positions. To add `i` to the residue of a label is then to add
`i` to its first position, and the sum over the labels adjacent to a label of residue `i` is
computed in three operations on natural numbers: the table is shifted by `i` fields, masked by
the fields of the row, and reduced modulo `2 ^ 12 - 1`, which adds up its fields of width `12`
(`Nat.mod_two_pow_sub_one_eq_sum_bitField_mod`).

Only the row of the label `0` is stored. The rows of the first labels of the other cycles are
computed from it through the generator `Co2.a`, as described by `hopTable`. No property of this
computation is proved: the checks are run on the rows it produces, whatever they are.

The loops that the kernel runs about two million times are written with the binary operations
`Nat.land`, `Nat.lor`, `Nat.shiftLeft` and `Nat.shiftRight` themselves rather than their
notation, which the kernel evaluates several times faster, and values that are used repeatedly
pass through `Nat.force`. The checks form one declaration, because the kernel computes the rows
again for each declaration that reads them.

## Main declarations

* `TauCeti.Sporadic.card_Co2`: the permutation model `Co2` has order `42305421312000`.

## References

* R. A. Wilson, R. A. Parker, J. N. Bray et al., *ATLAS of Finite Group Representations*,
  version 3, the page of `Co₂`, <https://brauer.maths.qmul.ac.uk/Atlas/v3/spor/Co2/>.
* Á. Seress, *Permutation Group Algorithms*, Cambridge Tracts in Mathematics 152,
  Cambridge University Press, 2003, §4.1.
* B. D. McKay, A. Piperno, *Practical graph isomorphism, II*, J. Symbolic Comput. 60 (2014),
  94–112.
-/

public section

open MulAction

namespace TauCeti.Sporadic

namespace Co2

/-! ### The data of the certificate -/

/-- Field `x` of width `12` is the label of the point `x`. The points are relabelled so that the
generator `b` adds `1` to the residue modulo `23` of every label. -/
private noncomputable def labelTable : ℕ :=
  Nat.ofDigits (2 ^ 368)
    [0x4f65546a3a26e81457053090456de70c28000c01730a66915083e0247c023f11370d1cb13b64a8f704b71a18c000,
     0xa5426ac6676c840c15b20b60b07103e51f76a0934945b07a18ab5b98e23a12645c35ae4051ec71b0ac06f0d58340,
     0x1a53802713bf1022682944d22252a547c5b474733375d64878700e5a44301df49e67d4193055d51860262ea2e950,
     0x7f0af69034986a7464bd45664355163838787218701f5f74bf0f879a3312e38707211fc4b968a44464103c8cc806,
     0x38822614df50d7fe17e2d93f373b4f547110c1ac0355f13de38346821e3223672097f221469762732b3d14d90d86,
     0x3f216c18966f7661b678073a42e27c4bc2cc30e0487321b748032989b0e55083307af5293040072237368022ef6f,
     0xfd38c7da52a48224e84f5488607ce21b3d33be0c78df4e32828de1344574f733c80d2a632d25c2660423b30320ae,
     0x16d079531a7925ff2064260c43107487f80e37762873e01265677b335768f16606b1cf37e5110bc09d8aa8e01d74,
     0x3e73ff6f911784d63c7ef6cf64d7ee30d73107322a4d07ba5784a87984177380e96ce6a65e455c5684187d96fc4d,
     0x7f35f62932c4c01ba5f44426d32b00762c660518a73939289d38a3131cd82e2198ca61824274546d62c50f0ef7eb,
     0x15b70a02057fb8d16f005e2d029f64220c3401dd4470898c30978490616aa51a40a5178447e63b17a87ff3a756d0,
     0x0344894ec52248f3b91c41385817575e26d74f68711594c94453320792e22293427c683a33900640282d1cc4b139,
     0xe87d66772445916c621c5d337816a5be1035d487d1497887583f03af1db42561576e8b943f2ad7420de2980b980e,
     0x44a189c49032f47842c5f019c5464556ec6ae23a2f351e0153034ef2f64a231b35172a86c6004816017f71a16c32,
     0x2da0367df7611b253087f1f47e437a6d65956da0113bc5a72937d42705a80cb2ec7e077f03f2626c55e854e78a78,
     0x205310c60914b735a8a510d2f08fb1ff4ba88342065b8b15733d77b95ee14126f39742281d1f57e57795fa5003c2,
     0x028e53c8a909b38b86b4f067b19404951867109a5e11777fa36d1e986656585a8b63f73a67513fc8d04210c541d6,
     0x3c072b6a403a5404988182a176827a77e7151795dc78b25d4155d767c2a73b53178930b836a1c58dc44b1321c87a,
     0x488986b58ef0eb4e85a06ef14c66558f46377c25e4fe1e81b45dd2b18733f112387754c220301284646663559815,
     0x86c22241bb28662e54315a34788b1404ae57265388c52f31f2f854d2b662155d77233811a6041707893994865362,
     0x84a2ae74054b6ab05f13f5077c974b32538f07e5ca5562c375f1b17702ba4523c77ec3e85e08c02ed0bd4a642b58,
     0x202286e53f556c7908876453713b463d6368b86194a904161c53941109854702b5f68261da36528a88f6837496fa,
     0xc8da0a81161580756c10aa0927db52616535b44330289123953e30662a18328d05d26b15e85c8d234114e0058b01,
     0x5b514a49b6b153a23e1bd2138782ab36445b3cc2898f32b988619a4164e42af85210b87b0200808be7976e47096b,
     0xa016371478f12d3d08b457589a2116f81ab34f0e41d023535487969608e8d985659f2b87bc13360655266101c750,
     0x535534c6033e142f58e6100747b44ed7c771f69c6ba1915210e68050f251051211159e2d62cb80f8ba5bd0b42992,
     0x7ed5371903ca0ec8990f55c978e5c15745017c33860ff6936af76f20e2d56943366cd2fb8754d70814d82ca36169,
     0x652db81e31631d5ef8a08cd3df43285f6662f92aa55f12a82b7a349951543e4ab81120a36823d69a8ac21f291247,
     0x052b17b43a36b24f8907a485111e41a3b22ce52e4c350e0844de88848726a4dc2314678206b92606e18011ef3738,
     0x2ee8122411d37536172bc62b64c5eb04039374a43b12c45f49f21d8a763279450405c69d8f507d5987c817658c20,
     0x4c6a97f50c06b88090961377ab3c12a21472e757c6624241803182071b816b8364ad4be6d82a43a95de3194ce335,
     0x77692bb15f16983c73c07229c66c39d8f279c5a337d6a26a577a2156ad1548175b16c93a55aa45339002f1c35a17,
     0x0b057b7634eb77d2500140536225578c222e76b79b4fb8086924cc5a22de5342dd6235944e74136640121a785586,
     0x8551986180b0957d18100d98006b36d54ff1143598e83d98a466d5b65938c65a649c4846892f18cb11968e8dd82f,
     0x281a44625f6d96915873444bb4f87071575b26bb5a54a35970282957e704d79f4aa2010fe17428b81f5fc3bb1ee5,
     0x4d484173401a8fa38e6f70781f770f7102735136d110e73d35c0c81c64a47175c57250d07fd3a423c46c1523c400,
     0x1d1fb06a4cb8af0885771442586e76335ad10713a0866e02c90106265038c56e36ee5921ce2f214b6026fb8b767e,
     0xc59a44d4365c78e67261a33f96ea0991bc6c73a833450949a36c3ad07b6dc05148b8e413d44953f7087934b84975,
     0x78c8ce8232d25962ac2f780c40b6b06704cd3dc5830091e34b375569f52406383f71c1f10e005070e2be23308b51,
     0x432d10f66983e94e97a22e44af4b26e25ce1d505a47a8d66304757b15990ba3263230304008e906c14272c1d18b2,
     0xb68c50251b6b640d7731fd47212133a4c481349133b2e15a97442181c283913e1fe22750c6995c87ae5bc3964607,
     0x66e62d87c5fb2a37f921254147325343749288036236e3cd7812026a776c8038d32f47546748a219786e83211c8e,
     0xba74128512f0e171858a3958963e48220680693eb4f36e97cb7235c401824a6f58f844f0676a059b65884663a562,
     0xe02d05666057e4040d77d334b8641010bb5ed2f577b4ee09c48321775b6862520227cc2fe63f31e1480271883523,
     0x2743ab1bf7240b37c526e5064c271210527632a11f4a736026717a1644145254624396887d87a76358540b700b1a,
     0x4a0ab65c58077837c7c21a62923723b005864f25a16e0f48c952802e3ac4342fd2bf0541951d808f1557856bd611,
     0xd89f54a6a841f88141c1e21290bf8e16ca5e504e4e60ca7e353343848e39c78d09009f1365144093152308483e20,
     0x07754f7b521656e75963e5890196251e11f84013128b32907e278236f33e65d13c30b26d8954063a35e65d906d72,
     0x3382734a8472d335d0c909e7641352962c75ab5691600a53ed7be2c88408636811c08ad7a50cf27285725138d4da,
     0xf2d416801e0837d07de00435e0fc6fe7b665e40760918e3d58588c130f36643163726929b7304c13694ca56061a7,
     0x10441b7d78370be4d319e00f5f52cf6c42fa87e69b85b1b91727e92c15700d24665cc0fa4fa3822a95fe78341033,
     0x4c5270290f329d6fd8e507a1a26844641280647117a660e40f7dd56a7bd6727dc3b634d5e92d78841e42546126be,
     0xf7ea0034080fb4d566a0b26088e346b6cb3e318d6506ff0d32773d67352c215346f24b2758ae4333aa6801e03d44,
     0x18b0b128383d56b7f18693703c659d32863b1d934e2d86d20e84d660f55b6072631128941b00f13fe04771318f16,
     0xd81181155ea3774a54932eb3480607370d461388925574e1ca70b45931c58d2dc3f41568cf8854e235368247061b,
     0x73e66a12c55f92344297048331301750ea1b38f47aa1108f11aa4692490628f62bd5b86546f443d4515c08250a93,
     0x1ed1468d82b570664b19942a3d242d3cb2b71d61e76400a71a46c07b28ee03d1de5df7713a02b41986dd61f8046b,
     0x8b6eb8a359048861617f1310dd1b500d3fb5d22815af4237bb80a33753b49d03327b5868bf7522882433bd8b5535,
     0x817d1783564fc7678d702327f5d182a3244b075e75688e3854f405b3fa0dc7193f68a834309472968d27907c5db5,
     0x06e3ee6517bf41264447d8745841c708d76537f45435003b4b684c81c44172214f0161f05c20df7ca66820447f3b,
     0x358f90c20135b38a677579632e29a89275a0d171d8c884b13922186d2e62975637865165e337920857a3081eb679,
     0xc02a71e3215f322d8bc4280380db34554933d83031179d1a889e5328bb0cc0e72a83071c901d3888a15d657d56f4,
     0x73e1615ac05500a2574c765910f3b76731964748d54b58243745824958451812e052c5bf72e5da2b26bf4db5e730,
     0x8f5d855341e1920b57e10a61e52787005506cc66b29e1f385e15d0c327e23739f0cd6394f100861d50b124226544,
     0x917c2c06850441f26a34857d553d21a8507206b25c646522c6f602c7a962f24586842739e3144f94586787cf1842,
     0x11b68b6e61ad48c68761e4f28290664c54612df64e45c3fd7d216d20f37b8e70f775c4ea1a018210a5457b082c64,
     0x3845d1092223c93cf65a7f43894c85558160ee84373f6f22461627b87ad5bb24c19f3db6570658280854031d4479,
     0xa1223c35767773da8198530f07ac0a31fa7743ea3e544e3754967f33c847e8f044043c6f10ed1f95612100a21c18,
     0x08a8c45f860c8073dd5206287b73ce0598318ea5cd5548426340a11510466566df1af25924d52d45e12589781444,
     0x6c69e5ec4a05384cf4dd8ed8ec5d04767017272b33ae72f2ff1e67027036757285cf83b19d20d1dc6ed5234e0384,
     0x803986f6d43000ce05757f0d65ba7c10011080871060b64502031a981b14365f76014d79155e39a88d1002322c42,
     0x32740e60d39b2e58d42564e159c3ec0a448d3631934ac60a76d34625b1738211717c432050585d3945cb47b05239,
     0x528355640e26312386767cd11d8bd4777e848a5f223b15c7fc0f94483c557103179e01b8591d218508c4b44c6376,
     0xc55874f0703ef0fd61404c45a02555a27d0da4e55fd70a1ea16708274d5793817f003723622f24067a0ad88a2656,
     0x6241f622b12e0c16db46e2fc1be1273f88c702104371686287619b35884e5667627f66b48db87a7992cd12b64728]

/-- Field `p` of width `12` is the label of the image under the generator `a` of the point with
the label `p`. -/
private noncomputable def aLabelTable : ℕ :=
  Nat.ofDigits (2 ^ 368)
    [0xe326d25624623f2282111fa1e30621cc1b509a19e18717015914212b1140fd0e60cf0b80a108a07305c04502e017,
     0x942240b0013f414d3dd3c63af39801b24838129536a32422e23b35302c09633c32530e2f72e02c909b2b229b2840,
     0x2ac2a256b50b18517b56428c0491aa54d5364c551f50834b4f11ac4da35f4c34ac4953ae47e46740e1dd45030443,
     0xc565464a03533548d63338b5a461c40f27308d2e36055ee21b5d726f4e42225c03cc3f04925a903001859205057b,
     0xd3f614f3a65f153354358a0906482cd18e68467a56c6bd14b6a652868f6703b23bf6784e14661e755359e2df6611,
     0x5c978c77517f75e67152b5e42ae0bd6265f974749d6127303c531436168b7197020316eb4f56ab5744536d40d156,
     0x736b47e87d17ba6491454862083fb1886595421230ac74a0521c260673706011b0ae7af14e1c12157a334c18f472,
     0xd61f62c0f141381660301d0882ee14466e7ff2010271a374505177a47f0816fa7f10573527d853264b3061864ce1,
     0x6a176b85b4a56b21130be52124d4094761d87382d28453034f376643b37b84448104e1344eb2b05c73be82313382,
     0x4a40060771402524380b3cf6104d969c08539084648b34d4976d647570f7e017c0488541b038004a31f8583e25b5,
     0x661e3dc27b1566e91b63b60df80e3714fa7f68720ca2aa81b39b10978e4bf01137517e3b01964bd6432860f57715,
     0x86c5bf1625c108e4741ba8023088991f35fc89e8896e62b94d05f32ff2177b36dc3f818414c5d919b31077006f57,
     0x825566556b32f10f25124d849e0da43c68c0bb36f6c20193928b77868a02078628946f44e762d6da5fd6c940d3f9,
     0x119126c44610172e0e52bf25c07841d5006fd8ce37942b4a70168331007d02542911e587658b8436524e056576e8,
     0x4f488513c1d958970c8422fc44b5342b320c4f22376f537a05a3d439107e0d816b3ba4c66e08e55df5a10b33198e,
     0xee10f3113635e619d3c088611750709286b0091f63600d65ad8125582507775857dd6426dd26140439703c2a7465,
     0xe8e96d87e70463771c05017482ec0e27fe65b88384d1b37286ef00c0db2278f945184b4f62f569a27166a88e8413,
     0x18a4361667cb8aa1c948a4b48be0b96af5b823e4dd3bb2f905343071f32263087f47a7a927d2e525a7448ab78f6a,
     0xed11f69f23c7a41c42127100658098340032570e15e31ca30765706d34725b2b13e72a81cd6445d079683a8c815d,
     0x10086bb1f05ff36504f67233a37d4296396112663ef0ed3c48a55814d15047764b72b87a643d5731654730634a31,
     0x7ed4ef36c3588af5af25566676d8b38598077eb54485a3e57c08268750674b82c532c8538eb2a45dd79512c81e0b,
     0xa76315702497b055c1496530dd1b96c08221206653025547252ce40a2658a32be2b43318bf5bb38e7d45e74a96fe,
     0x63b84968c046f5172ef41c11c1e231533d6086be1487bf2c14ff1602580774d769e5d361778306962049420a7c65,
     0x37f4a86e53826003d601f3ca3d78305498c68da0e48058310344253a052f3ec7c22256041837fa89f79e3d56955a,
     0x4246188a75c54063209e2998bd4dc7584145483c254f3f349f6cc8c772c27a0a06df08051b8a631778a8ea0408ad,
     0xc2a92168204fb6e116181184f6cb36b03674f6191111944998254b184e8045052d48388718d00598c45f572f33f7,
     0x79f2e85db1257ac88472b4ba63c59b7e58d16db20d43f0396773ab42180004c89a7bd4af35b7ee2217543fe67b57,
     0xa475d0a922911281429e82f7d67296b03bd5ef1e930c24f0aa3135095351780702ca8634777180556933b3428180,
     0x16998e42404546b61d31f728f4ab0c064d4837bc3514697518b469076f2326e74fc8a47dc2fd31286a1b17057b11,
     0x0683d34ad6803b91f45600ef12902423d1bd6f634455e32a6ce6d550219567d5a55382a57d31a711a2ea08234e74,
     0x3822b5cc8f539d2382747162020a83ea8298b679477c41b08b45671a14087a5c565c61318d69680d61460a3848ed,
     0x60b029f4372c607b00d51d8df32124b17906e0c908c8083d871b27f7551a143854c6f046c11d07971512167e7d51,
     0x1588171de8d556a39449b4035e10232f80d204d1a20dc36763d2197232700d91b771215a31c8f42891e41fe5f674,
     0xe36373a57df8bc88f0eb01c7c14263832bc02044e5874cd6d200659464c43e3fa3b706c0d73b10ad6682530b765d,
     0x521e1d562306a2673ad3a32634a07de3938ee4a65716244917b27723c861a0c487d1906ac05d3180867228cb0763,
     0x6ba17515f0954b363a1df3263eb00009c2948f853181a28368559f82183d2ab79b81f82e14113738848c5e861564,
     0x3d4fe46a20e2261fb5952d57f847d58e8971c322f33673c50357d05b7cc6350027815e28065bc7a738c7e115c8ae,
     0x374d21f7820c25838d242314650f85555f56f3b52975fb46b2a08a116960e00a72731e1890385467687ce8a778b5,
     0x62b07176419c0d005644d3a28ba00f7ae7651e807f7d24f73cb88c81085731a8d73e432d2e467c7fb7a213e37e6a,
     0xfa67345844039f5556295721818dc22c29878962169433348e6c36cf7137c432e70042c4a130075b1f51a85b1037,
     0x660c34933019963f1b272d8920f473a5974488018ec1ef50d79d2fa7f556826428a53e10b4bb4e23390756bc38a5,
     0x0c36b74336c120926b86653f54737c2bb2c850a4323625117578397ef8e65a81ea1e059d04482b66b29d2627e363,
     0x1048459126e73313a2926416a078084a2ed0214897d70a72852c376a30a34328b45e8612d61d07316e256720577e,
     0x52f400b2683a710422357e65152716d85e6093206a967435c05f68a6a74358271a02da4d63aa7b92dd4df75629c2,
     0x68629386d03f32f58487e2476644595c64e56b130f70b7110cd0fa3f57033294c732734558614a4791ee52d14327,
     0x524ee27c3fd2db5cb0ff0428cf7605f02a65d124c25d82465e6f26921e62e210812f21d7e64ed7496891301fd18b,
     0x37bb0b57b670785034f5a021338603e04168d3d175f3057085ed4db80a30b68e3a44115888b533873d2826ff7902,
     0x7e212e1826674b645c1504e60293ff0bf2b642732b87747c1d13ac7a183535479811e1642c00938735f72cc6386f,
     0x162cf73e4a467926029a2034c251a7932d149a2a388040677d6584e333e3766a43e016c8f15c381d4b00640124d4,
     0x23328a93ce4648c97e42c75183697017a56ec59a4905c24241d25158d377f17a8741b44578368b27ca7b783f0e83,
     0x6627b44705b65a38697ea80c1c772a5665f81191c85da08f11670420b7f72418e71775ab45d8e20ce1536832de5d,
     0x6d4088877974883593c389d5aa1396182e60a22f63c113271e13664f4205b01bb6f144402b1720f30d34c84d5192,
     0x305e81c7c568723069b35d7343a93743502442e71684343724167674c160d0837368137843da4a234126901479c3,
     0x7356750b207d27e3787cd30146364642e10384c2a11246255d50848285b744c4cc4316a58487c310d1cf57f1dc7f,
     0xf142d77828e2ba18c7408c28de64e0f88642874fd8673c946d41245b0e00fe16a12d2145b90c72f21515776fb099,
     0x01184828d812255d7e91be2357f28d65ac4ec3f16c85de4711d60e735563e2392d020f6b88a23bc7630af74b79a1,
     0x2ad17630938f3e18e803d3482cb4175bd4e82af5cd2336012792c452310e42a4027995451fc33749c4186506b555,
     0xcf0105245ce8cc1557430c83420c57745b46ca19f1350073fc1da73b7855820ab2200a67b513b399106656206110,
     0x98f71ec15e7243e66d928161b69762e8958db7be41035e3a839e89b52e03285140522d2fb5c43a162f42f8407504,
     0x8e37060725eb40125934600476c5301cb0a389368809d0cc71c44120423a1bf7175967ec0d545a0870a403a61d87,
     0xf27cf22a2b73641f966386016351066d87b4d36cd5ec1311d42803de53989802f5593346d00b470d3d030d45f856,
     0xf67f8b088b51e09f3ed8ac27758f6c57f007c1710f780319a6815195cf2f350c51c0ba6d76aa5378fa77b5d85e55,
     0x33b46e1076988495997620f641a7878905e05c864015b3d28888ca2bd52a0ea37362803b4f00941285e96c451473,
     0x6305875a62262a8c34aa66c25e5526342e91981ad6f913f40c57926a59c74e7c87db79285c7fc03388d8dd57854b,
     0xa5a256183738589658c4b90546476910983402d719343a4604f98c53df8706ea53c6f78e02767391025160ee4425,
     0x22478d4e92c26273682783e91af60b1db89c02d5263d94f84452d87918f68657b84476d31bc44317d81554e55b44,
     0xf256956e4c90e969d8f32511ab5ae4b232844f0c67a834a3898fb2b52d37884de83b57521c1748c16f87a0028272,
     0x201389173244975348035a4b501a52504b23671d24e57a47b1f80de50e59309729639c4873c700e0f03f75291a63,
     0x5201e16de4780610668f281810538d6ad82c08985f84752c0a546860f21a49841588185d07439555a2dc87802215,
     0xb32f07ab7615d60fb3db1ff2181151a54be8d47216a21676828b11eb8b87f483c0f94932fe7734bc80f6c6323290,
     0x415486f5f40b68b98a865a86e28858070a40701e4ea2d94c47d92456b916e63b41f3871470fc0151271570ec48f5,
     0x1d748531b39666f02a5b27ad3705988d931d2e186853b74c83213d81961639a5416020056ed75207a5dc16f3e86e,
     0x1e58d8bb3cd04767610a83e1a91c61ae0914d204324a3570cb5d43b44528524ca6ee8cd0d45ba28d7fd1b85ea5be,
     0x01ce3565903665fe7f96fc6bf8f04556606a80c17598ef2002427797692342eb72070902650665f10c5ca1976d14,
     0x1f26697aa53a82a6e34ae4cb70e7c725f87c72651336e6c741956212606b4620bc7da2315226e85517c912a5574c]

/-- Field `c` of width `12`, for `c < 99`, is a label below `23 * (c + 1)` whose image under
`aLabelTable` is the label `23 * (c + 1)`. -/
private noncomputable def hopTable : ℕ :=
  Nat.ofDigits (2 ^ 368)
    [0x2302102001f01d01c01a01901801701601401301101000f00e00d00c00b00a009008007006005004003002001000,
     0xe05c05505105004e04d04b04904704604504304203f03d03c03b03903703603503403102f02b0280270260250240,
     0x0ff0f50f00e90d40d30d20bb0b60b50b30ab0a80a30a20a009b08a08808608207b07807407106c06b06906506105,
     0x000000000000000000000000000000000000000000000000000000000000000000000001b21a017d17b162144111]

/-- The row of the label `0`: the first positions `46 * c + i` of the `891` labels `23 * c + i`
adjacent to the label `0` in the graph `adjLabel`, as fields of width `13`. -/
private noncomputable def rowZero : ℕ :=
  Nat.ofDigits (2 ^ 368)
    [0xd03601a80d006403181880c005e02e011007c03d01d80e406c03101780b802a011008003801800b004801c00c002,
     0xee07603ac1d20e6066832c1900c706303141880c305f82f417409f04e826c13209604a825012008e04682280e006,
     0x17e0be85f02e81730b905c42e01580aa054029e14d095049c24c125092048c24211d08d846422a0fc07d83e41e40,
     0x6230115884041620a10488104042000ff87f83bc1dc0ed075439e1b40d906c035e1ad0d3869834819f0c186002fe,
     0xce2c71628b0c57e2bd15a0ac852e2941490a3451628a1438a1850826c13489a04cc265131897c4ba25a11d08d446,
     0x6f43791bb8dd06e236f1b60dac6a034c1a50d1068634119f8c8c63c31c18d8c4c6223101878c385ec2ee1750ba45,
     0x07fe3fc1fc8fe07ee3f61fa8f687b03d71ea0f3c7983c61d58ea474e3a41d18e8473a39b1cd0e647303801be8dec,
     0xc095c492248923491248324091f88c846222d91488a243821b10d085e42d21610a8852428212908c80c405201900,
     0x4e8a3851828b9458a2450b28493bc9da4e9273938c9c24e026f13749b84db25f12f49784ba25c12dc96a4b325912,
     0x1740b9e5cc2e51724b905c42e19708b825a32d1166cb345992ca9648af05712b8152ca905472a11504a8053e29e1,
     0x91944ca064f327192cc6263031618a4c506253109878c386043009800bf85fb2fd17d4be85ee2eb1754ba85d32e9,
     0x6e1b60dae6d636a1ae8d6a6b33591abcd5a6aa3471a34d0e68533f19f0cf066032f9978cb265832b9958caa65432,
     0x3b11d80ebe75e3a29d10e8674039f9cf8e7873a39c9c60e2e7163899c48e1e70d3861c2ce107043751ba0dc86e23,
     0x63fa1fccfe07ed3f59f40f9e7cd3e41f18f887c13de9eecf4479d3cc9e5cf267733b89dbcedc76d3b59da4ed0764,
     0x7e43ea1ed0f087242ca1610ac852428213909084742220b1056828412208d04482040fa06102e8163ff1fe4ff07f,
     0x909483a4052008ff47f238d1c28df46e23691b28d846a234d1a28cf45922c114e8a6452a22110c88444122010fe8,
     0x89874b725b12d69694b425992ca9644b1a57d2bc95d4ada4f527893949ba4d926692f496a4b1224910487a43921a,
     0x2aa1450928454209f74fa27cd3e29ee4f4279d3cc9e44e527253909c64e1a6f537299c4cba6553289934c8263931,
     0x53ca9b53f29f14f0a7753b29d54e4a50527a925490a47522290d482a3e5132895448a23511288143ea1b50ca85d4,
     0x56b2b575ab2d49674b3959b2cb5658b2b5942c9d648b0c582abf95f8af956e2b6d5aead15662b2d592aaf554aa99,
     0xb57d2be85f2af897bebde5ee2f1177ebbb5dcaee1766bae5caae51726b8e5c42e1d70ab845c1ad9d6cab625b02d7,
     0x25d928c7b63cb1d98eac7463931bd8dac6b6343199898c496243115886c4261e3075834c1660830297e0bef5f72f,
     0x349da4cd2068fb479a08d0268033f99eecf667ab3d19e6cd866ab3499a2cd0667b329990cc46553295944c9f64cb,
     0xa36c9b60dae6d6b6adb54d906c73635b18d8b6c2b611b06d826c035e9ab8d566aa3549aa0d4d6a634cda5ed2e694,
     0x1a38cdc34e1970bb851c24e11708383dc1ce0a703b79dbccde46f13781bbcddb6ecb75db7cdbd6de36edb6edb66d,
     0x74dba61d1ee8e73b39d5ce8e7373939c5cdae6b73539a5cd0e667323989cc2e45722390dc7ee3e71eb8f1c74e357,
     0x178fbc79e30f0077fbbf5df8efa77cbbd9deaef4779bbc1ddceeb768bb31d94ec87633b11d7eea47513a7dd3ce9c,
     0xb57d8bec1f56faa7d4be9df4afa47c43e19f0af807bfbde9ee8f5c7ab3d51ea4f517a5bd29e5cf2d7963c99e48f2,
     0x05a81cc0e2067030817405202500d806402e00b002800bff9fccfe57f1bf89fc2fe07efbf69faefd67e9beddf6cf,
     0x50f1877c3ba1c90cc865c32618f0c6862c30617f0bb84f4262127091846c22a11106e83641ae0cf066830c17e0b7,
     0x491a18cfc67a3391838c0c6022f917a8b845ba2ad1528a8c53e29714a8a4c516285126892c49223f11c87ac3d21e,
     0x00000000000000000000000000000000000000000000000047823bf1dd8ee474239d1cb8d946c235d1ad8d646aa3]

/-! ### The labels and the invariant graph -/

/-- Field `i` of width `12` of the table `t`, reduced modulo `2300`: the image of the point `i`
under the permutation with table `t`, or the label at the index `i` of a table of labels. -/
private noncomputable def entry (t i : ℕ) : ℕ :=
  Nat.mod (Nat.readField 12 t i) 2300

/-- The label `q` with `i` added to its residue modulo `23`, within the residues. -/
private def addResidue (i q : ℕ) : ℕ :=
  Nat.add (Nat.mul 23 (Nat.div q 23)) (Nat.mod (Nat.add (Nat.mod q 23) i) 23)

/-- The index of the first of the two fields that hold the value at the label `q` in a table of
`table`. -/
private def firstPos (q : ℕ) : ℕ :=
  Nat.add (Nat.mul 46 (Nat.div q 23)) (Nat.mod q 23)

/-- The label whose value is held by field `k` of a table of `table`. -/
private def labelAt (k : ℕ) : ℕ :=
  Nat.add (Nat.mul 23 (Nat.div k 46)) (Nat.mod (Nat.mod k 46) 23)

/-- The table of the function `h` on the labels, with fields of width `w`: fields `46 * c + i`
and `46 * c + 23 + i` both hold `h (23 * c + i) % 2 ^ w`, for `c < 100` and `i < 23`. Each value
is stored twice so that the `23` values of a cycle of the generator `b`, read from any residue
on, are consecutive fields. -/
private noncomputable def table (w : ℕ) (h : ℕ → ℕ) : ℕ :=
  Nat.rec (motive := fun _ ↦ ℕ → ℕ) (fun M ↦ M)
    (fun n ih M ↦ Nat.force (Nat.lor M (Nat.shiftLeft
      (Nat.land (h (labelAt n)) (Nat.sub (Nat.shiftLeft 1 w) 1)) (Nat.mul w n))) ih) 4600 0

/-- The table of positions of the generator `a`: field `k` of width `13` is the first position of
the image under `aLabelTable` of the label at the position `k`. -/
private noncomputable def aPosTable : ℕ :=
  table 13 fun q ↦ firstPos (entry aLabelTable q)

/-- Field `k` of `aPosTable`: the first position of the image under `aLabelTable` of the label at
the position `k`. The index is forced first, so that the kernel meets the same term at every
read of the field `k` and shifts the table once for each `k`. -/
private noncomputable def aPos (k : ℕ) : ℕ :=
  Nat.force k (Nat.readField 13 aPosTable)

/-- The row of `891` fields of width `13` whose entries are the images under `aPos` of the
entries of the row `r` moved on by `i` positions. -/
private noncomputable def hopRow (i r : ℕ) : ℕ :=
  Nat.rec (motive := fun _ ↦ ℕ) 0
    (fun j acc ↦
      Nat.lor acc (Nat.shiftLeft (aPos (Nat.add (Nat.readField 13 r j) i)) (Nat.mul 13 j))) 891

/-- The rows of the labels `0, 23, …, 2277`, as `100` fields of width `11583`: the row of the
label `0` is `rowZero`, and the row of the label `23 * (c + 1)` is computed from the row of the
earlier label named by field `c` of `hopTable`. -/
private noncomputable def rowTable : ℕ :=
  Nat.rec (motive := fun _ ↦ ℕ) rowZero
    (fun c z ↦ Nat.force z fun z ↦ Nat.force (entry hopTable c) fun s ↦
      Nat.force (Nat.readField 11583 z (Nat.div s 23)) fun r ↦
        Nat.lor z (Nat.shiftLeft (hopRow (Nat.mod s 23) r) (Nat.mul 11583 (Nat.succ c)))) 99

/-- The row recorded for the label `23 * c`, as `891` fields of width `13`: the first positions
of the labels adjacent to it. -/
private noncomputable def row (c : ℕ) : ℕ :=
  Nat.force c (Nat.readField 11583 rowTable)

/-- The two positions of each label named by the row `r`, as a bit mask: bits `k` and `k + 23`
are set for every entry `k` of `r`. -/
private noncomputable def rowMask (r : ℕ) : ℕ :=
  Nat.force r fun r ↦ Nat.rec (motive := fun _ ↦ ℕ) 0
    (fun j acc ↦ Nat.lor acc (Nat.shiftLeft 8388609 (Nat.readField 13 r j))) 891

/-- The positions of the labels adjacent to the label `23 * c`, as a bit mask. -/
private noncomputable def adjMask (c : ℕ) : ℕ :=
  Nat.force c fun c ↦ rowMask (row c)

/-- The mask of the fields of width `12` named by the entries of the row `r`: field `k` is
`4095` for every entry `k` of `r`, and the other fields are zero. -/
private noncomputable def rowFieldMask (r : ℕ) : ℕ :=
  Nat.force r fun r ↦ Nat.rec (motive := fun _ ↦ ℕ) 0
    (fun j acc ↦ Nat.lor acc (Nat.shiftLeft 4095 (Nat.mul 12 (Nat.readField 13 r j)))) 891

/-- The mask of the fields of width `12` at the first positions of the labels adjacent to the
label `23 * c`. -/
private noncomputable def adjFieldMask (c : ℕ) : ℕ :=
  Nat.force c fun c ↦ rowFieldMask (row c)

/-- The graph on the labels: the label `p`, of residue `i` modulo `23`, is adjacent to the label
`q` when the bit `23 - i` positions after the first position of `q` is set in the mask of the
label `p - i`. -/
private noncomputable def adjLabel (p q : ℕ) : Bool :=
  !Nat.beq (Nat.land 1 (Nat.shiftRight (adjMask (Nat.div p 23))
    (Nat.add (firstPos q) (Nat.sub 23 (Nat.mod p 23))))) 0

/-! ### The refinement tables -/

/-- The value at the label `q` in the table `T`. -/
private noncomputable def value (T q : ℕ) : ℕ :=
  Nat.readField 12 T (firstPos q)

/-- The sum of the values in the table `T` at the labels adjacent to the label `q`, modulo
`4095`. The table is shifted by the residue of `q`, masked by the fields of the row of the cycle
of `q`, and the fields of the result are added up by reduction modulo `2 ^ 12 - 1`. -/
private noncomputable def neighborSum (T q : ℕ) : ℕ :=
  Nat.mod (Nat.land (Nat.shiftRight T (Nat.mul 12 (Nat.mod q 23)))
    (adjFieldMask (Nat.div q 23))) 4095

/-- One round of refinement: the table whose value at a label combines the value of `T` there
with the sum of the values of `T` at the adjacent labels. -/
private noncomputable def stepTable (T : ℕ) : ℕ :=
  table 12 fun q ↦ Nat.add (Nat.mul (value T q) 31) (neighborSum T q)

/-- The table `T` followed by the tables of `n` rounds of refinement. -/
private noncomputable def refinements : ℕ → ℕ → List ℕ
  | 0, T => [T]
  | n + 1, T => T :: Nat.force (stepTable T) (refinements n)

/-- The base points `0, 556, 11, 48, 62, 82, 13, 1`, along which the stabilizer chain is taken. -/
private def seeds : List ℕ := [0, 556, 11, 48, 62, 82, 13, 1]

/-- The sequence of the base points, continued by `0`. -/
private def base (i : ℕ) : Fin 2300 :=
  Fin.ofNat 2300 (seeds.getD i 0)

/-- The label of the base point `base j`. -/
private noncomputable def baseLabel (j : ℕ) : ℕ :=
  entry labelTable (base j)

/-- The relations of the label `q` to the first `ℓ` base points: bit `j` tells whether the label
of `base j` is adjacent to `q`, and `256 * (j + 1)` is added when `q` is that label. -/
private noncomputable def profile (ℓ q : ℕ) : ℕ :=
  Nat.rec (motive := fun _ ↦ ℕ) 0
    (fun j acc ↦ Nat.add acc (Nat.add (cond (adjLabel (baseLabel j) q) (Nat.shiftLeft 1 j) 0)
      (cond (Nat.beq q (baseLabel j)) (Nat.mul 256 (Nat.succ j)) 0))) ℓ

/-- The number of rounds of refinement used at level `ℓ`. -/
private def rounds (ℓ : ℕ) : ℕ :=
  [0, 0, 0, 3, 4, 3, 3, 3, 4].getD ℓ 0

/-- The tables of level `ℓ`: the table of `profile ℓ` and its refinements. -/
private noncomputable def tables (ℓ : ℕ) : List ℕ :=
  Nat.force ℓ fun ℓ ↦ Nat.force (table 12 (profile ℓ)) (refinements (rounds ℓ))

/-! ### The certificate -/

/-- The check that the generators `a` and `b` act on the label of the point `x` as `aLabelTable`
and as the addition of `1` to the residue. -/
private noncomputable def labelCheck (x : ℕ) : Bool :=
  Nat.beq (entry labelTable (entry aTable x)) (entry aLabelTable (entry labelTable x)) &&
    Nat.beq (entry labelTable (entry bTable x)) (addResidue 1 (entry labelTable x))

/-- The first positions of the labels, as a bit mask: the bits `46 * c + i` with `c < 100` and
`i < 23`. -/
private noncomputable def firstMask : ℕ :=
  Nat.rec (motive := fun _ ↦ ℕ) 0
    (fun c acc ↦ Nat.lor acc (Nat.shiftLeft 8388607 (Nat.mul 46 c))) 100

/-- The check that the entries of the row of the label `23 * c` are first positions of labels:
bit `0` of the conjunction of `firstMask` shifted down by each of the entries is set. -/
private noncomputable def canonCheck (c : ℕ) : Bool :=
  Nat.force (row c) fun r ↦ Nat.force firstMask fun m ↦
    !Nat.beq (Nat.land 1 (Nat.shiftRight (Nat.rec (motive := fun _ ↦ ℕ) 1
      (fun j acc ↦ Nat.land acc (Nat.shiftRight m (Nat.readField 13 r j))) 891) 0)) 0

/-- The check that `aLabelTable` maps the labels adjacent to the label `p` to labels adjacent to
the image of `p`: for every entry `k` of the row of the cycle of `p`, the image under `aPos` of
the position `k + p % 23` names a bit of the mask of the cycle of the image of `p`, once it is
moved on by the residue of that image. The bit is read as bit `0` of the shifted mask, and the
conjunction of the shifted masks is accumulated. -/
private noncomputable def rowCheck (p : ℕ) : Bool :=
  Nat.force (row (Nat.div p 23)) fun r ↦ Nat.force (Nat.mod p 23) fun i ↦
    Nat.force (entry aLabelTable p) fun p' ↦ Nat.force (adjMask (Nat.div p' 23)) fun d ↦
      Nat.force (Nat.sub 23 (Nat.mod p' 23)) fun u ↦
        !Nat.beq (Nat.land 1 (Nat.shiftRight (Nat.rec (motive := fun _ ↦ ℕ) 1
          (fun j acc ↦ Nat.land acc
            (Nat.shiftRight d (Nat.add (aPos (Nat.add (Nat.readField 13 r j) i)) u))) 891) 0)) 0

/-- Whether the label `q` has the same value as the label of `base ℓ` in every table of level
`ℓ`. -/
private noncomputable def sameClass (ℓ q : ℕ) : Bool :=
  (tables ℓ).all fun T ↦ Nat.beq (value T q) (value T (baseLabel ℓ))

/-- The bound for the `ℓ`-th basic orbit. -/
private def classSize (ℓ : ℕ) : ℕ :=
  [2300, 1408, 567, 96, 10, 4, 3, 2].getD ℓ 0

/-- A number below `2 ^ 19` computed from the values at the label `q` in the tables of level
`8`. -/
private noncomputable def key (q : ℕ) : ℕ :=
  Nat.mod ((tables 8).foldl (fun acc T ↦ Nat.add (Nat.mul acc 74) (value T q)) 0) 524288

/-- The kernel-checked facts: the checks of the labels and of the rows hold at every point and
the rows consist of first positions, the class of the label of `base ℓ` at level `ℓ` has
`classSize ℓ` labels for `1 ≤ ℓ ≤ 7`, the points have distinct labels, and the labels have
distinct keys. They are one declaration because they read the same computed rows. -/
private theorem certificate :
    ((List.range 2300).all fun x ↦ labelCheck x && rowCheck x) = true ∧
      ((List.range 100).all canonCheck) = true ∧
      ((List.range 7).all fun i ↦
        Nat.beq ((List.range 2300).countP (sameClass (i + 1))) (classSize (i + 1))) = true ∧
      (Nat.setBits? 0 ((List.range 2300).map (entry labelTable))).isSome = true ∧
      (Nat.setBits? 0 ((List.range 2300).map key)).isSome = true := by
  decide +kernel

/-! ### Labels and positions -/

private theorem entry_lt (t i : ℕ) : entry t i < 2300 :=
  Nat.mod_lt _ (by norm_num)

private theorem entry_eq (t i : ℕ) : entry t i = Nat.bitField 12 t i % 2300 := by
  rw [entry, Nat.readField_eq_bitField]
  -- the two sides differ only in that `entry` calls `Nat.mod`, the function behind `%` on `ℕ`
  with_reducible_and_instances rfl

private theorem coe_a_apply (x : Fin 2300) : (a x : ℕ) = entry aTable x := by
  simp only [a, Equiv.coe_fn_mk, Fin.val_ofNat, entry_eq]

private theorem coe_b_apply (x : Fin 2300) : (b x : ℕ) = entry bTable x := by
  simp only [b, Equiv.coe_fn_mk, Fin.val_ofNat, entry_eq]

private theorem addResidue_eq (i q : ℕ) : addResidue i q = 23 * (q / 23) + (q % 23 + i) % 23 :=
  rfl

private theorem firstPos_eq (q : ℕ) : firstPos q = 46 * (q / 23) + q % 23 :=
  rfl

private theorem labelAt_eq (k : ℕ) : labelAt k = 23 * (k / 46) + k % 46 % 23 :=
  rfl

/-- The label of the point `x`. -/
private noncomputable def label (x : Fin 2300) : ℕ :=
  entry labelTable x

private theorem label_lt (x : Fin 2300) : label x < 2300 :=
  entry_lt _ _

private theorem labelCheck_eq_true (x : Fin 2300) : labelCheck x = true :=
  (Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp certificate.1 x (List.mem_range.mpr x.isLt))).1

/-- The generator `a` acts on the labels as `aLabelTable`. -/
private theorem label_a (x : Fin 2300) : label (a x) = entry aLabelTable (label x) := by
  have h := labelCheck_eq_true x
  simp only [labelCheck, Bool.and_eq_true, Nat.beq_eq] at h
  rw [label, coe_a_apply]
  exact h.1

/-- The generator `b` adds `1` to the residue modulo `23` of every label. -/
private theorem label_b (x : Fin 2300) : label (b x) = addResidue 1 (label x) := by
  have h := labelCheck_eq_true x
  simp only [labelCheck, Bool.and_eq_true, Nat.beq_eq] at h
  rw [label, coe_b_apply]
  exact h.2

private theorem label_injective : Function.Injective label := by
  obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp certificate.2.2.2.1
  have hnodup := (Nat.setBits?_eq_some_iff.mp hm).1
  intro x y h
  exact Fin.ext (List.inj_on_of_nodup_map hnodup (List.mem_range.mpr x.isLt)
    (List.mem_range.mpr y.isLt) h)

/-- The labelling, as a permutation of `Fin 2300`: an injective map of a finite type to itself
is bijective. -/
private noncomputable def labelEquiv : Fin 2300 ≃ Fin 2300 :=
  Equiv.ofBijective (fun x ↦ ⟨label x, label_lt x⟩)
    (Finite.injective_iff_bijective.mp fun _ _ h ↦ label_injective (congrArg Fin.val h))

/-- A sum over the labels is a sum over the points. -/
private theorem sum_range_eq_sum_label (F : ℕ → ℕ) :
    ∑ q ∈ Finset.range 2300, F q = ∑ y : Fin 2300, F (label y) := by
  rw [← Fin.sum_univ_eq_sum_range F 2300]
  exact (Equiv.sum_comp labelEquiv fun q : Fin 2300 ↦ F q).symm

/-! ### The rows and the graph on the labels -/

/-- The bits of `firstMask` are first positions of labels. -/
private theorem lt_of_testBit_firstMask {m : ℕ} (h : firstMask.testBit m = true) :
    m < 4600 ∧ m % 46 < 23 := by
  rw [firstMask, Nat.testBit_rec_lor] at h
  obtain h | ⟨c, hc, h⟩ := h
  · simp at h
  · rw [Nat.shiftLeft_eq', Nat.mul_eq, Nat.testBit_shiftLeft,
      show (8388607 : ℕ) = 2 ^ 23 - 1 from rfl, Nat.testBit_two_pow_sub_one] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    omega

/-- The entries of the rows are first positions of labels. -/
private theorem readField_row_lt {c j : ℕ} (hc : c < 100) (hj : j < 891) :
    Nat.readField 13 (row c) j < 4600 ∧ Nat.readField 13 (row c) j % 46 < 23 := by
  have h := List.all_eq_true.mp certificate.2.1 c (List.mem_range.mpr hc)
  rw [canonCheck, Nat.force_eq, Nat.force_eq, Nat.beq_land_one_shiftRight_zero, Bool.not_not,
    Nat.testBit_rec_land] at h
  have hbit := h.2 j hj
  rw [Nat.shiftRight_eq', Nat.testBit_shiftRight, Nat.add_zero] at hbit
  exact lt_of_testBit_firstMask hbit

/-- The bits of the mask of the label `23 * c` are the two positions of each entry of its row. -/
private theorem testBit_adjMask (c m : ℕ) :
    (adjMask c).testBit m = true ↔
      ∃ j < 891, Nat.readField 13 (row c) j = m ∨ Nat.readField 13 (row c) j + 23 = m := by
  rw [adjMask, Nat.force_eq, rowMask, Nat.force_eq, Nat.testBit_rec_lor]
  simp only [Nat.zero_testBit, Bool.false_eq_true, false_or]
  refine exists_congr fun j ↦ and_congr_right fun _ ↦ ?_
  rw [Nat.shiftLeft_eq', Nat.testBit_shiftLeft, show (8388609 : ℕ) = 2 ^ 0 ||| 2 ^ 23 from rfl,
    Nat.testBit_or, Nat.testBit_two_pow, Nat.testBit_two_pow]
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  omega

private theorem adjLabel_eq (p q : ℕ) :
    adjLabel p q = (adjMask (p / 23)).testBit (firstPos q + (23 - p % 23)) := by
  rw [adjLabel, Nat.beq_land_one_shiftRight_zero, Bool.not_not]
  -- the two sides differ only in that `adjLabel` calls the functions behind `/`, `%`, `+`, `-`
  rfl

/-- The labels adjacent to the label `p` are the labels at the positions named by the entries of
the row of the cycle of `p`, moved on by the residue of `p`. -/
private theorem adjLabel_iff (p q : ℕ) :
    adjLabel p q = true ↔ ∃ j < 891, Nat.readField 13 (row (p / 23)) j + p % 23 = firstPos q ∨
      Nat.readField 13 (row (p / 23)) j + p % 23 = firstPos q + 23 := by
  rw [adjLabel_eq, testBit_adjMask]
  refine exists_congr fun j ↦ and_congr_right fun _ ↦ ?_
  omega

/-- The same, in terms of the labels at the positions. -/
private theorem adjLabel_iff_labelAt {p : ℕ} (hp : p < 2300) (q : ℕ) :
    adjLabel p q = true ↔ ∃ j < 891, labelAt (Nat.readField 13 (row (p / 23)) j + p % 23) = q := by
  rw [adjLabel_iff]
  refine exists_congr fun j ↦ and_congr_right fun hj ↦ ?_
  have := readField_row_lt (c := p / 23) (by omega) hj
  rw [labelAt_eq, firstPos_eq]
  omega

/-- The fields of `table w h`. -/
private theorem bitField_table (w : ℕ) (h : ℕ → ℕ) (k : ℕ) :
    Nat.bitField w (table w h) k = if k < 4600 then h (labelAt k) % 2 ^ w else 0 := by
  have key : ∀ n M, Nat.bitField w (Nat.rec (motive := fun _ ↦ ℕ → ℕ) (fun M ↦ M)
      (fun n ih M ↦ Nat.force (Nat.lor M (Nat.shiftLeft
        (Nat.land (h (labelAt n)) (Nat.sub (Nat.shiftLeft 1 w) 1)) (Nat.mul w n))) ih) n M) k =
      Nat.bitField w M k ||| if k < n then h (labelAt k) % 2 ^ w else 0 := by
    intro n
    induction n with
    | zero => intro M; simp
    | succ n ih =>
      intro M
      -- unfold one step of the recursion
      change Nat.bitField w (Nat.force _ _) k = _
      -- the field written at this step, as a write into the zero table
      have hw : Nat.shiftLeft (Nat.land (h (labelAt n)) (Nat.sub (Nat.shiftLeft 1 w) 1))
          (Nat.mul w n) = Nat.setBitField w 0 n (h (labelAt n) % 2 ^ w) := by
        rw [Nat.land_eq, Nat.sub_eq, Nat.shiftLeft_eq', Nat.shiftLeft_eq', Nat.one_shiftLeft,
          Nat.and_two_pow_sub_one_eq_mod, Nat.mul_eq, Nat.shiftLeft_eq, Nat.setBitField,
          ite_eq_left (Nat.mod_lt _ (Nat.two_pow_pos w))]
        simp
      rw [Nat.force_eq, ih, Nat.lor_eq, Nat.bitField_or, hw, Nat.bitField_setBitField,
        Nat.bitField_zero]
      have hlt := Nat.mod_lt (h (labelAt n)) (Nat.two_pow_pos w)
      rcases Nat.lt_trichotomy k n with hk | rfl | hk
      · rw [ite_eq_right (by omega), ite_eq_left hk, ite_eq_left (by omega), Nat.or_zero]
      · rw [ite_eq_left ⟨rfl, hlt⟩, ite_eq_right (lt_irrefl _), ite_eq_left (Nat.lt_succ_self _),
          Nat.or_zero]
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), Nat.or_zero]
  simpa [table] using key 4600 0

/-- The image under `aPos` of a position is the first position of the image under `aLabelTable`
of its label. -/
private theorem aPos_eq {k : ℕ} (hk : k < 4600) :
    aPos k = firstPos (entry aLabelTable (labelAt k)) := by
  rw [aPos, Nat.force_eq, Nat.readField_eq_bitField, aPosTable, bitField_table, ite_eq_left hk]
  have := entry_lt aLabelTable (labelAt k)
  exact Nat.mod_eq_of_lt (by rw [firstPos_eq]; omega)

/-- The fact checked by `rowCheck` at the label `p` and the entry `j` of its row. -/
private theorem testBit_adjMask_aPos {p : ℕ} (hp : p < 2300) {j : ℕ} (hj : j < 891) :
    (adjMask (entry aLabelTable p / 23)).testBit
      (aPos (Nat.readField 13 (row (p / 23)) j + p % 23) +
        (23 - entry aLabelTable p % 23)) = true := by
  have h := (Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp certificate.1 p (List.mem_range.mpr hp))).2
  simp only [rowCheck, Nat.force_eq] at h
  rw [Nat.beq_land_one_shiftRight_zero, Bool.not_not, Nat.testBit_rec_land] at h
  have hbit := h.2 j hj
  rw [Nat.shiftRight_eq', Nat.testBit_shiftRight, Nat.add_zero] at hbit
  -- `rowCheck` calls the functions behind `/`, `%`, `+`, `-`, which is all that differs
  exact hbit

/-- The table `aLabelTable` maps adjacent labels to adjacent labels. -/
private theorem adjLabel_aLabel {p q : ℕ} (hp : p < 2300) (hq : q < 2300)
    (h : adjLabel p q = true) :
    adjLabel (entry aLabelTable p) (entry aLabelTable q) = true := by
  obtain ⟨j, hj, hjq⟩ := (adjLabel_iff p q).mp h
  have hs := testBit_adjMask_aPos hp hj
  have hlt : Nat.readField 13 (row (p / 23)) j + p % 23 < 4600 := by rw [firstPos_eq] at hjq; omega
  have hq' : labelAt (Nat.readField 13 (row (p / 23)) j + p % 23) = q := by
    rw [labelAt_eq]; rw [firstPos_eq] at hjq; omega
  rw [aPos_eq hlt, hq'] at hs
  rw [adjLabel_eq]
  exact hs

/-! ### The invariant graph -/

/-- The graph on the `2300` points that the model preserves: two points are adjacent when their
labels are. -/
private noncomputable def adj (x y : Fin 2300) : Bool :=
  adjLabel (label x) (label y)

private theorem adj_b (x y : Fin 2300) : adj (b x) (b y) = adj x y := by
  have hx := label_lt x
  have h1 : addResidue 1 (label x) / 23 = label x / 23 := by rw [addResidue_eq]; omega
  have h2 : addResidue 1 (label x) % 23 = (label x % 23 + 1) % 23 := by rw [addResidue_eq]; omega
  rw [adj, adj, label_b, label_b, Bool.eq_iff_iff,
    adjLabel_iff_labelAt (p := addResidue 1 (label x)) (by rw [addResidue_eq]; omega),
    adjLabel_iff_labelAt hx, h1, h2]
  refine exists_congr fun j ↦ and_congr_right fun hj ↦ ?_
  have := readField_row_lt (c := label x / 23) (by omega) hj
  rw [labelAt_eq, labelAt_eq, addResidue_eq]
  omega

private theorem adj_a_of_adj {x y : Fin 2300} (h : adj x y = true) : adj (a x) (a y) = true := by
  rw [adj, label_a, label_a]
  exact adjLabel_aLabel (label_lt x) (label_lt y) h

/-- The generator `a` has finite order, so it preserves a graph that it maps into itself. -/
private theorem adj_a (x y : Fin 2300) : adj (a x) (a y) = adj x y := by
  have hpow : ∀ (n : ℕ) (x y : Fin 2300), adj x y = true →
      adj ((a ^ n) x) ((a ^ n) y) = true := by
    intro n
    induction n with
    | zero => intro x y h; simpa using h
    | succ n ih =>
      intro x y h
      rw [pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
      exact adj_a_of_adj (ih x y h)
  have h23 : a ^ 22 * a = 1 := by
    have h : a ^ 23 = 1 := by rw [← orderOf_a]; exact pow_orderOf_eq_one a
    rw [← pow_succ]
    exact h
  have hinv (z : Fin 2300) : (a ^ 22) (a z) = z := by
    rw [← Equiv.Perm.mul_apply, h23, Equiv.Perm.one_apply]
  rw [Bool.eq_iff_iff]
  refine ⟨fun h ↦ ?_, adj_a_of_adj⟩
  have h22 := hpow 22 (a x) (a y) h
  rwa [hinv, hinv] at h22

/-- The model preserves the graph. -/
private theorem adj_apply {g : Equiv.Perm (Fin 2300)} (hg : g ∈ Co2) (x y : Fin 2300) :
    adj (g x) (g y) = adj x y := by
  rw [Co2_def] at hg
  simpa only [Prod.smul_mk, Equiv.Perm.smul_def] using
    TauCeti.apply_eq_of_mem_closure (f := fun p : Fin 2300 × Fin 2300 ↦ adj p.1 p.2)
      (by rintro _ (rfl | rfl) ⟨x, y⟩ <;>
        simp only [Prod.smul_mk, Equiv.Perm.smul_def, adj_a, adj_b]) hg (x, y)

/-- An element of the model permutes the points adjacent to a point, so a sum over the labels
adjacent to the label of a point, of a function that the element preserves, is the same at the
image of the point. -/
private theorem sum_adjLabel_apply {g : Equiv.Perm (Fin 2300)} (hg : g ∈ Co2) {φ : ℕ → ℕ}
    (hφ : ∀ y, φ (label (g y)) = φ (label y)) (x : Fin 2300) :
    ∑ q ∈ Finset.range 2300, (if adjLabel (label (g x)) q then φ q else 0) =
      ∑ q ∈ Finset.range 2300, if adjLabel (label x) q then φ q else 0 := by
  rw [sum_range_eq_sum_label, sum_range_eq_sum_label, ← Equiv.sum_comp g]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have h := adj_apply hg x y
  rw [adj, adj] at h
  rw [hφ, h]

/-! ### The refinement tables -/

private theorem value_table (h : ℕ → ℕ) {q : ℕ} (hq : q < 2300) :
    value (table 12 h) q = h q % 4096 := by
  have h1 : firstPos q < 4600 := by rw [firstPos_eq]; omega
  have h2 : labelAt (firstPos q) = q := by rw [labelAt_eq, firstPos_eq]; omega
  rw [value, Nat.readField_eq_bitField, bitField_table, ite_eq_left h1, h2]
  -- `2 ^ 12` is the numeral `4096`
  rfl

/-- Whether `k` is an entry of the row of the label `23 * c`, read from the mask
`adjFieldMask c`. -/
private noncomputable def isEntry (c k : ℕ) : Bool :=
  (adjFieldMask c).testBit (12 * k)

private theorem testBit_adjFieldMask (c m : ℕ) :
    (adjFieldMask c).testBit m = true ↔ ∃ j < 891, Nat.readField 13 (row c) j = m / 12 := by
  rw [adjFieldMask, Nat.force_eq, rowFieldMask, Nat.force_eq, Nat.testBit_rec_lor]
  simp only [Nat.zero_testBit, Bool.false_eq_true, false_or]
  refine exists_congr fun j ↦ and_congr_right fun _ ↦ ?_
  rw [Nat.shiftLeft_eq', Nat.mul_eq, Nat.testBit_shiftLeft,
    show (4095 : ℕ) = 2 ^ 12 - 1 from rfl, Nat.testBit_two_pow_sub_one]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  omega

private theorem isEntry_iff (c k : ℕ) :
    isEntry c k = true ↔ ∃ j < 891, Nat.readField 13 (row c) j = k := by
  rw [isEntry, testBit_adjFieldMask, Nat.mul_div_cancel_left k (by norm_num)]

/-- The fields of the mask of the label `23 * c`. -/
private theorem bitField_adjFieldMask (c k : ℕ) :
    Nat.bitField 12 (adjFieldMask c) k = if isEntry c k then 4095 else 0 := by
  apply Nat.eq_of_testBit_eq
  intro t
  have h4095 : (4095 : ℕ).testBit t = decide (t < 12) := Nat.testBit_two_pow_sub_one 12 t
  rw [Nat.testBit_bitField]
  by_cases ht : t < 12
  · have hbit : (adjFieldMask c).testBit (12 * k + t) = isEntry c k := by
      rw [Bool.eq_iff_iff, testBit_adjFieldMask, isEntry, testBit_adjFieldMask,
        show (12 * k + t) / 12 = 12 * k / 12 by omega]
    rw [hbit]
    cases isEntry c k <;> simp [ht, h4095]
  · cases isEntry c k <;> simp [ht, h4095]

/-- An entry of a row is the first position of a label. -/
private theorem lt_of_isEntry {c k : ℕ} (hc : c < 100) (h : isEntry c k = true) :
    k < 4600 ∧ k % 46 < 23 := by
  obtain ⟨j, hj, rfl⟩ := (isEntry_iff c k).mp h
  exact readField_row_lt hc hj

/-- The fields of the table of a function on the labels, shifted by `i` fields and masked by the
fields of the row of the label `23 * c`: at an entry `k` of the row, the value of the function
at the label at the position `i + k`. -/
private theorem bitField_table_div_and_adjFieldMask (h : ℕ → ℕ) {c i : ℕ} (hc : c < 100)
    (hi : i < 23) (k : ℕ) :
    Nat.bitField 12 (table 12 h / 2 ^ (12 * i) &&& adjFieldMask c) k =
      if isEntry c k then h (labelAt (i + k)) % 4096 else 0 := by
  rw [Nat.bitField_and, Nat.bitField_div_two_pow_mul, bitField_table, bitField_adjFieldMask]
  by_cases h1 : isEntry c k = true
  · have := lt_of_isEntry hc h1
    rw [ite_eq_left h1, ite_eq_left h1, ite_eq_left (by omega),
      show (4095 : ℕ) = 2 ^ 12 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_mod _ _
  · rw [ite_eq_right h1, ite_eq_right h1, Nat.and_zero]

/-- A sum over the entries of the row of the cycle of the label `p`, of a function of the label
at the position of the entry moved on by the residue of `p`, is the sum of the function over the
labels adjacent to `p`. -/
private theorem sum_isEntry_eq_sum_adjLabel (F : ℕ → ℕ) {p : ℕ} (hp : p < 2300) :
    ∑ k ∈ Finset.range 4600, (if isEntry (p / 23) k then F (labelAt (p % 23 + k)) else 0) =
      ∑ q ∈ Finset.range 2300, if adjLabel p q then F q else 0 := by
  have hc : p / 23 < 100 := by omega
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  -- the entry `k` corresponds to the label at the position `p % 23 + k`, and the label `q` to
  -- the one of its two positions, moved back by `p % 23`, that is a first position
  refine Finset.sum_nbij' (fun k ↦ labelAt (p % 23 + k))
    (fun q ↦ firstPos q + 23 - p % 23 - 23 * ((q % 23 + 23 - p % 23) / 23)) ?_ ?_ ?_ ?_
    fun _ _ ↦ rfl
  · intro k hk
    obtain ⟨-, hk'⟩ := Finset.mem_filter.mp hk
    have := lt_of_isEntry hc hk'
    obtain ⟨j, hj, rfl⟩ := (isEntry_iff _ _).mp hk'
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by rw [labelAt_eq]; omega), ?_⟩
    exact (adjLabel_iff_labelAt hp _).mpr ⟨j, hj, by rw [Nat.add_comm]⟩
  · intro q hq
    obtain ⟨hq2300, hadj⟩ := Finset.mem_filter.mp hq
    rw [Finset.mem_range] at hq2300
    obtain ⟨j, hj, hjq⟩ := (adjLabel_iff p q).mp hadj
    have := readField_row_lt hc hj
    rw [firstPos_eq] at hjq ⊢
    have hjeq : Nat.readField 13 (row (p / 23)) j =
        46 * (q / 23) + q % 23 + 23 - p % 23 - 23 * ((q % 23 + 23 - p % 23) / 23) := by omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
      (isEntry_iff _ _).mpr ⟨j, hj, hjeq⟩⟩
  · intro k hk
    have := lt_of_isEntry hc (Finset.mem_filter.mp hk).2
    simp only [labelAt_eq, firstPos_eq]
    omega
  · intro q hq
    have := Finset.mem_range.mp (Finset.mem_filter.mp hq).1
    simp only [labelAt_eq, firstPos_eq]
    omega

/-- The sum computed by `neighborSum` in the table of a function on the labels is the sum of the
values of the function at the labels adjacent to the given one. -/
private theorem neighborSum_table (h : ℕ → ℕ) {p : ℕ} (hp : p < 2300) :
    neighborSum (table 12 h) p =
      (∑ q ∈ Finset.range 2300, if adjLabel p q then h q % 4096 else 0) % 4095 := by
  have hi : p % 23 < 23 := Nat.mod_lt _ (by norm_num)
  have hc : p / 23 < 100 := by omega
  have hfield := bitField_table_div_and_adjFieldMask h hc hi
  -- the shifted and masked table has no field beyond those of the table
  have hlt : table 12 h / 2 ^ (12 * (p % 23)) &&& adjFieldMask (p / 23) < 2 ^ (12 * 4600) := by
    refine Nat.lt_two_pow_mul_of_forall_bitField_eq_zero (by norm_num) fun k hk ↦ ?_
    rw [hfield]
    exact ite_eq_right fun h1 ↦ by have := lt_of_isEntry hc h1; omega
  have hdef : neighborSum (table 12 h) p =
      (table 12 h / 2 ^ (12 * (p % 23)) &&& adjFieldMask (p / 23)) % (2 ^ 12 - 1) := by
    rw [neighborSum, Nat.land_eq, Nat.shiftRight_eq', Nat.mul_eq, Nat.shiftRight_eq_div_pow]
    -- the two sides differ only in that `neighborSum` calls the functions behind `%` and `/`
    rfl
  rw [hdef, Nat.mod_two_pow_sub_one_eq_sum_bitField_mod hlt]
  simp only [hfield]
  rw [sum_isEntry_eq_sum_adjLabel (fun q ↦ h q % 4096) hp]
  -- `2 ^ 12 - 1` is the numeral `4095`
  rfl

/-- A table is invariant at level `ℓ` when it is the table of a function on the labels that the
`ℓ`-th member of the stabilizer chain along the base points preserves. -/
private def IsInvariant (ℓ T : ℕ) : Prop :=
  ∃ h : ℕ → ℕ, T = table 12 h ∧
    ∀ g ∈ Co2.stabilizerChain base ℓ, ∀ x : Fin 2300, h (label (g x)) = h (label x)

/-- An element of the `ℓ`-th member of the stabilizer chain preserves the values in a table that
is invariant at level `ℓ`. -/
private theorem IsInvariant.value_apply {ℓ T : ℕ} (hT : IsInvariant ℓ T)
    {g : Equiv.Perm (Fin 2300)} (hg : g ∈ Co2.stabilizerChain base ℓ) (x : Fin 2300) :
    value T (label (g x)) = value T (label x) := by
  obtain ⟨h, rfl, hh⟩ := hT
  rw [value_table h (label_lt _), value_table h (label_lt _), hh g hg x]

/-- A round of refinement of an invariant table is invariant. -/
private theorem IsInvariant.stepTable {ℓ T : ℕ} (hT : IsInvariant ℓ T) :
    IsInvariant ℓ (stepTable T) := by
  refine ⟨_, rfl, fun g hg x ↦ ?_⟩
  have hvalue := hT.value_apply hg x
  obtain ⟨h, rfl, hh⟩ := hT
  have hsum := sum_adjLabel_apply (Co2.stabilizerChain_le base ℓ hg)
    (φ := fun q ↦ h q % 4096) (fun y ↦ by rw [hh g hg y]) x
  simp only [hvalue, neighborSum_table h (label_lt _), hsum]

private theorem isInvariant_of_mem_refinements {ℓ : ℕ} (n : ℕ) {T : ℕ} (hT : IsInvariant ℓ T) :
    ∀ T' ∈ refinements n T, IsInvariant ℓ T' := by
  induction n generalizing T with
  | zero => simpa [refinements] using hT
  | succ n ih =>
    intro T' hT'
    rw [refinements, Nat.force_eq, List.mem_cons] at hT'
    obtain rfl | hT' := hT'
    · exact hT
    · exact ih hT.stepTable T' hT'

private theorem baseLabel_eq (j : ℕ) : baseLabel j = label (base j) :=
  rfl

/-- The profile of level `ℓ` is preserved by the `ℓ`-th member of the stabilizer chain, whose
elements fix the first `ℓ` base points. -/
private theorem profile_apply {ℓ : ℕ} {g : Equiv.Perm (Fin 2300)}
    (hg : g ∈ Co2.stabilizerChain base ℓ) (x : Fin 2300) :
    profile ℓ (label (g x)) = profile ℓ (label x) := by
  obtain ⟨hgCo2, hfix⟩ := (Subgroup.mem_stabilizerChain_iff Co2 base).mp hg
  have key : ∀ m ≤ ℓ, profile m (label (g x)) = profile m (label x) := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm
      have hfixm : g (base m) = base m := hfix m (by omega)
      have hadj : adjLabel (baseLabel m) (label (g x)) = adjLabel (baseLabel m) (label x) := by
        have h := adj_apply hgCo2 (base m) x
        rw [hfixm] at h
        exact h
      have hbeq : Nat.beq (label (g x)) (baseLabel m) = Nat.beq (label x) (baseLabel m) := by
        rw [Bool.eq_iff_iff, Nat.beq_eq, Nat.beq_eq, baseLabel_eq,
          label_injective.eq_iff, label_injective.eq_iff]
        nth_rewrite 1 [← hfixm]
        rw [g.injective.eq_iff]
      -- unfold one step of the recursion
      change Nat.add (profile m (label (g x))) _ = Nat.add (profile m (label x)) _
      rw [ih (by omega), hadj, hbeq]
  exact key ℓ le_rfl

/-- Every table of level `ℓ` is invariant at level `ℓ`. -/
private theorem isInvariant_of_mem_tables {ℓ T : ℕ} (hT : T ∈ tables ℓ) : IsInvariant ℓ T := by
  rw [tables, Nat.force_eq, Nat.force_eq] at hT
  exact isInvariant_of_mem_refinements _ ⟨profile ℓ, rfl, fun g hg x ↦ profile_apply hg x⟩ T hT

/-! ### The basic orbits -/

/-- The `ℓ`-th basic orbit is mapped by the labelling into the class of the label of `base ℓ`,
so it has at most `classSize ℓ` points. -/
private theorem ncard_orbit_le {ℓ : ℕ} (h1 : 1 ≤ ℓ) (h8 : ℓ < 8) :
    (orbit (Co2.stabilizerChain base ℓ) (base ℓ)).ncard ≤ classSize ℓ := by
  have hc := List.all_eq_true.mp certificate.2.2.1 (ℓ - 1) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel h1, Nat.beq_eq, List.countP_eq_length_filter] at hc
  rw [← hc]
  refine (Set.ncard_le_ncard_of_injOn
    (t := (((List.range 2300).filter (sameClass ℓ)).toFinset : Set ℕ)) label ?_
    label_injective.injOn).trans ((Set.ncard_coe_finset _).trans_le (List.toFinset_card_le _))
  rintro _ ⟨⟨g, hg⟩, rfl⟩
  rw [Finset.mem_coe, List.mem_toFinset, List.mem_filter, List.mem_range]
  refine ⟨label_lt _, ?_⟩
  rw [sameClass, List.all_eq_true]
  intro T hT
  rw [Nat.beq_eq, baseLabel_eq]
  exact (isInvariant_of_mem_tables hT).value_apply hg (base ℓ)

/-- The eight points form a base: an element of the model that fixes all of them preserves the
keys of the labels, which are distinct, so it is the identity. -/
private theorem stabilizerChain_eight_eq_bot : Co2.stabilizerChain base 8 = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).mpr fun g hg ↦ Equiv.ext fun x ↦ ?_
  rw [Equiv.Perm.one_apply]
  obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp certificate.2.2.2.2
  have hnodup := (Nat.setBits?_eq_some_iff.mp hm).1
  refine label_injective (List.inj_on_of_nodup_map hnodup (List.mem_range.mpr (label_lt _))
    (List.mem_range.mpr (label_lt _)) ?_)
  rw [key, key, List.foldl_ext (fun acc T ↦ Nat.add (Nat.mul acc 74) (value T (label (g x))))
    (fun acc T ↦ Nat.add (Nat.mul acc 74) (value T (label x))) 0
    fun acc T hT ↦ by rw [(isInvariant_of_mem_tables hT).value_apply hg x]]

end Co2

/-- The permutation model of the second Conway group on `2300` points has order
`42305421312000 = 2300 * 1408 * 567 * 96 * 10 * 4 * 3 * 2`. -/
theorem card_Co2 : Nat.card Co2 = 42305421312000 := by
  refine le_antisymm ?_ le_natCard_Co2
  rw [← Co2.prod_ncard_orbit_stabilizerChain_eq_card Co2.base Co2.stabilizerChain_eight_eq_bot]
  calc ∏ i ∈ Finset.range 8, (orbit (Co2.stabilizerChain Co2.base i) (Co2.base i)).ncard
      ≤ ∏ i ∈ Finset.range 8, Co2.classSize i := Finset.prod_le_prod fun i hi ↦ ?_
    _ = 42305421312000 := by decide
  obtain rfl | h1 := Nat.eq_zero_or_pos i
  · exact (Set.ncard_le_card _).trans_eq (Nat.card_fin 2300)
  · exact Co2.ncard_orbit_le h1 (Finset.mem_range.mp hi)

end TauCeti.Sporadic
