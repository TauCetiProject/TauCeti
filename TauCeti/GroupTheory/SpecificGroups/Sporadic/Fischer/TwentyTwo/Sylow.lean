/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Sylow
public import TauCeti.GroupTheory.SpecificGroups.Sporadic.Fischer.TwentyTwo.Basic
import TauCeti.Data.Nat.BitField
import TauCeti.Data.Nat.Bitwise
import TauCeti.Data.Set.Card
import TauCeti.GroupTheory.GroupAction.Closure
import TauCeti.GroupTheory.GroupAction.CommutePrimeOrder
import TauCeti.GroupTheory.Perm.InvariantRelation
import TauCeti.GroupTheory.Sylow.Basic

/-!
# The Sylow `13`-subgroups of the permutation model of the Fischer group `Fi₂₂`

The square of `13` does not divide the order of the permutation model `TauCeti.Sporadic.Fi22` of
the Fischer group `Fi₂₂` on `3510` points (`TauCeti.Sporadic.not_thirteen_sq_dvd_natCard_Fi22`).
Since the generator `Fi22.a` has order `13`, the Sylow `13`-subgroups of the model have order `13`
(`TauCeti.Sporadic.natCard_eq_thirteen_of_sylow_Fi22`). The order of the model is not used, and is
not determined here. Instead, an element of the model whose order is a power of `13` and that
commutes with `Fi22.a` is a power of `Fi22.a` (`TauCeti.Sporadic.Fi22.mem_zpowers_a_of_commute`),
and a subgroup of order `13 ^ 2` that contains `Fi22.a` would be commutative
(`TauCeti.not_sq_dvd_natCard_of_forall_commute_mem_zpowers`).

That the square of a prime `p` dividing the degree does not divide the order is the condition on
the order of a group in the simplicity criterion
`TauCeti.isSimpleGroup_of_normalClosure_eq_top_of_prime_dvd_card`; here `3510 = 13 * 270`.

## The proof

Write `c` for `Fi22.a`, which fixes no point: its orbits are `270` cycles of `13` points. Let `h`
be an element of the model whose order is a power of `13` and that commutes with `c`. The model
preserves a graph on the `3510` points, in which the neighbours of a point are listed in a row of
`693` entries.

* For a point `y` and a list `S` of five numbers, whether the images of `y` under the powers
  `c ^ s` with `s` in `S` have a common neighbour does not change when `h` or `c` is applied to
  `y`. Eight lists are used. Fewer than `13` cycles of `c` share the eight truth values of a given
  cycle, hence fewer than `13 ^ 2` points do, so `h` maps every orbit of `c` to itself
  (`Commute.exists_smul_eq_pow_smul_of_ncard_lt`).
* If the orbit of a point `z` under `c` contains a neighbour of a point `y` and a point that is
  not a neighbour of `y`, then `h` moves `y` and `z` along their orbits by the same power of `c`
  (`Commute.smul_eq_pow_smul_of_rel`). The point `1` is such a `z` for `y` the point `0`, and
  every point is such a `z` for `y` the point `0` or the point `1`, so `h` acts as a single power
  of `c`, and is that power (`Commute.mem_zpowers_of_reflTransGen`).

## The certificate

The points are renumbered by *positions*: the position `13 * k + i` is that of the image under
`c ^ i` of the point at the position `13 * k`, so that `c` moves each of the positions of the
cycle `k` one step along that cycle. A set of positions is a mask in which the position
`13 * k + i` is the bit `26 * k + i`, and the neighbours of the first position of each cycle are
stored with every bit repeated `13` places higher: the neighbours of the other positions of the
cycle are then shifts of one mask, which is what makes the graph invariant under `c`.

The graph is recorded by the `693` neighbours of the position `0` and by a tree on the `270`
cycles, whose edges lead from a position to its image under `Fi22.b`, the first position of
another cycle: the neighbours of the first position of a cycle are the images under `Fi22.b` of
the neighbours of the position before it in the tree. The kernel computes them for every cycle
and checks, by `decide +kernel`, that the two tables of positions are inverse to each
other, that `c` moves every position one step along its cycle, that the two copies of the bits of
every mask agree, that `Fi22.b` maps neighbours of a position to neighbours of its image, that
fewer than `13` cycles share eight truth values, and the statement on the points `0` and `1`
above.

The numbering by positions, the neighbours of the position `0`, the tree and the eight lists were
found by a computer search. They are private computation data: only the kernel-checked facts
enter the proofs, so nothing depends on how they were found.

## Implementation notes

The formalization follows the proof of the same statement for the permutation model of the third
Janko group `J₃` in the module `TauCeti.GroupTheory.SpecificGroups.Sporadic.Janko.Three.Sylow`
(`TauCeti.Sporadic.J3.mem_zpowers_a_mul_b_of_commute`). The plan of the proof is taken from that
file: a graph that the model preserves, recorded by the neighbours of one point and a tree; an
invariant built from common neighbours of the images of a point under powers of `c`, which few
points share; orbits of `c` joined when one contains a neighbour and a non-neighbour of a point of
the other; and the general lemmas named above, which both files call.

The invariant and the certificate are adapted to the model of `Fi₂₂`. There the points keep their
numbers, the kernel checks on every point that both generators map neighbours to neighbours, the
invariant compares a point with one image under a power of `c` and is counted over the points, and
the chains are found in three rounds of a search. Here the points are renumbered along the cycles
of `c`, so that the invariance of the graph under `c` is the agreement of the two copies of the
bits of the masks and only `Fi22.b` is checked on every position, the invariant uses lists of five
powers of `c` and is counted over the `270` cycles, and every chain passes through the points `0`
and `1` only.

## Main declarations

* `TauCeti.Sporadic.Fi22.mem_zpowers_a_of_commute`: an element of the model of `13`-power order
  that commutes with `Fi22.a` is a power of `Fi22.a`.
* `TauCeti.Sporadic.not_thirteen_sq_dvd_natCard_Fi22`: the square of `13` does not divide the
  order of the model.
* `TauCeti.Sporadic.natCard_eq_thirteen_of_sylow_Fi22`: the Sylow `13`-subgroups of the model have
  order `13`.
-/

public section

namespace TauCeti.Sporadic

namespace Fi22

/-! ### The data -/

/-- The positions of the points: field `x` of width `12` is the position of the point `x`. -/
private noncomputable def labTable : ℕ :=
  Nat.ofDigits (2 ^ 368)
    [0xa99997822f001835d3ff0305873193555f0914885d18444246920a7e07caddc9eda969e8a5583be8c8e0ca011000,
     0x875fd8b6cd682cc2d84b7d99f7113bf9224b6c731e0ae18ad323c6ca5286a5d7a1ececa39088253561a490df892b,
     0x20dd7f7306f01927bf92862ebc706c3b871f8a14a8376d4bdac69706bd16147b9da910fc412554527cdba6dc23d0,
     0x251c7b6a794d616ec9dd5d3ac1279be9c8a1b5132d34cc9d4e11eac6a93609041b8e1f24fa7d7ae87281c2cc701e,
     0xd403c4558241956b0ed6e7d85394154d68177a85a6852371a5d66393ec2c31a6bd4aa8b849f5aee13cb7f7789686,
     0x938d1c5c9a9019f8497a5b48599cb726b9f1764c2a166c0b7c2c97247cfbb11d561ca967aa54b0bb5c85848c4330,
     0x9f44aabccce3abd54b317bed939fbd282d9006d416243b40c48eb2d5b6d6de82b881225aa391375258408b59a0c9,
     0xe53489bac320c068675544429c95af069482d36929b25cd4252d1839ca92ec2b7713be19c99b79a5eb766daf3525,
     0x9665b5ce003938209ed918263f11fe73e8b992bc547601e302e3117f14308371796c937d16186163b186219ae010,
     0xb2bf11a9d0a3a09c4b7c223343b1f46280dc4b3eed77a740878c382fbdc704d7348ddb335965b8786c72fcae9d32,
     0x2beeafe520c29a8f436b04158a804503f655aa9896c3a64918acd78b38371b96310a92a7592a8b197e78eca90ba3,
     0x36b8586fe81e87d8d68e8d40238a7a61749bbc3b5ed1b440414050663965b25ce25756b8b292b1a995e41d907507,
     0x9fc5f8cd1d3c208d9066d49a20228901b2343d5921ec4859b33292758fa7d9b5409088a83244f54e2db407bb84e2,
     0x0af86424aa8bbcefd10365ac84bfd5154fbed45b29d3fd69da4c400452be1d35705521cdc4b2572c984dd50c65d0,
     0xa96be274e31339b860a79cb4c3745847951a673c15b4b85a5aa17a2e88ae6b2a3db50bd27e09d7ca84ee28d460c8,
     0x897e51fa306c313b7c49d9b024d9ac4d3d6b4ec581f878a6dc688d94243ace15a6f756fba23f4d5320401ac90690,
     0xac5c5e3adc97f9be7d432a1cf52f4c1d136e3756d2f86d2956f161b6bc5065e554749ec094ad3b9879da072658fa,
     0xc7a75a6854a2607374392c0459713d5666a58125f84e72dd05814e16b6190af3a3748a6509d04b5f72b2b46a34b8,
     0x4569aa480218dea4a2a4b32234646b971b0d158c79a2677718a04174b332e092314b987689995196aca06d5e81e8,
     0x6a2b1c860031f3ed82c7b88a654d71348b2c91e157d4b303f0387c4bcf32fad5d5a9ea02990c317cf27b173ccbbd,
     0x21c7c06546bf2a6d36c7c90ab3e3d012685d80a81fc2566ac3ad4a3a269195a9b091c5fd2a17e6c949d08242b860,
     0x2f7831524a6d9f9f9007d0204a6cf5769711035936f404c76bbf523dc9ca3ac47cd5784a71345a321daae453c4d5,
     0x925dc86c3e3e50696e5ce64b93c0bceb9ebca991510d95a3ed143b34f017d7acc3b60adb0b16bc98ce35b905c0a1,
     0xc3387e4acad609148fa0799dd041f95553dbd0940eb7b982d74b1437b78b38ec871acd7dced9182ea9322896a680,
     0xd199caf5b5858d44554cd1a4775c0175d1e12e13e2d3cbe90ea2e9611ab8f6b85ae62f67f8d810f7d277d563a851,
     0xe4164edccba2c5f2a8a9c6c500491efcd68390011a3b88bfd486613d655cfbd5b5907e8b7c30d521192a71d5974a,
     0x4ef5c62ec6cacda635d00281ab012d3cc65f8d8714daeb80d24d20c4283345c8eab41cb84b1cd876768e34a1bc43,
     0x985f1d4458614ccf1cf06d549f79790bbb3b34707804c82c0050e10618f3a99b489fb55d9e141baa36e507801504,
     0xe7513f572a5f53c63e97ceb08268819ac4596b405abbeb31e41f47a60e9756aed6a6c82c003a3c7a2919e1a74433,
     0xc748573aacfdb6b100a645ba2e464e03c23378f8f9bb13b10b9cd30eccaa945517a3371d366952386a7005d24ecd,
     0x8bb396432c28c0027ad0a2a23609229915720ec663aecb30f07c111a82a34e3676c03222860b06f66568d1d0cbfa,
     0xc42db79cc5931721736b86808435aa483bba030564fba7c91ad770b073ba59fdbab0dc4555ec1c93fa15b29425ec,
     0x42b21a7a8bbbb62703a8caff37277d2f84d80b1ab795164534b3255a6c1fb4d698a84886b6c4c71d83d1005d7001,
     0xcca1651cbdb331893b27c0147e68a44d57ca37330c11259b763d29bf769896c725624cac644184b8a386f82ce866,
     0x2af68d7c8d62c6a1b653cb701b611d25c580f473891a000e172d996612d58873035105c264279d2b68273712aec7,
     0xb0e3ef91b8df409b5a167cba2aca4e1512e913599738986855388b0f8888b302be6677355d41c6b64d4cd8f88414,
     0x3387b082bbe7921dda69bd058c22a722b127dcadb9103617b22c567873fa51acdcb075da885327f38cbb093142ef,
     0x335e9ad3367559e8afc821a315e9949bdf14d75356c725d7527ec9d3b516dc406033ac45d1b17e40aa8be0035b31,
     0x3de2b487f265a5fd3dd8371c21b7f5c52d7972c0bd1a45562852215af55e47c5df3c52fa6df6adab394fc5ba728f,
     0x92a474c465570e3512bc8637b7b8192963fbc84597db05463c73280e7b3495b74a252275b216804093c5e694bb98,
     0x84569d516a51bb194af051ccf56d37845eaac695bda68b41e64a4e03884f25573686da46f780ad4373681632a8e4,
     0xacfda7d878030a7da1235844163939a02c4c28f5139111e2b7806747fd2e3182562540c796bd227916ff14a499b2,
     0xc779358bcff33d7a1660cbc30429c7a33072c850f5ce2667f92058342ff22b9731ed8da6ef7d6bb63164ba2d0508,
     0xe77793616c2bfb2498fc2c4f8aa639e66bb37c7ea13700542ceb6867d007fd8d38f0d133894d9f0215524b9f26e7,
     0x11537f34020b1eb17b0ab727bc23034de0e9618396a8322261c30856a019cc82a3687b135943d399a20928bbb9a0,
     0xe60639de33ec079c81c3bf04c24975606232e66fc1139ffda5ce39b89d9d889921942eb19b5857a46224d738c6bd,
     0x9ca427ad9005f2e304f6597eb65c85603e1f60bc9210ea86cd69240c24d3a3ad614cd1342915125788244144a506,
     0xaba30c979401129bb402b117b567d865abdd0787ae76315001425241a17c42e0b606453fcc38b80803e049330e50,
     0x1e8648e5825a40a7643f6ccc024b74809f485e81c43c1f32b762d60d5649b99637e3cfa86b4c9a1c1b4cb91b8626,
     0x60db9bc176131b8fcd0c187ea1857ca8893eb2a277052b0ef9558eedb58d51e6c83349c1e0c2044548c70a9b5feb,
     0x2417e78f52cb12805993d5a28a7d487c990fc7876106e747a1f3416fa187ac007a3240d81279162dad5b6849b1a0,
     0xb49408ba2974b42b6880c340458fb85c0792903ce22d97a25745769b3bc5d5890679b3645ab0bbccc1d75bbba9bb,
     0x180b5261d0ce198e5ae43327f4c6536c9f7448f73e3a56899b2e91dabb6dd0a68c93e1173d63aef260483a941720,
     0x28a01079e3fc7ed0d59a05a12f5be66eb6648ef1846c2806649a62aed7fbc5368dbac51842060bb9521014689e87,
     0x475a5af3a61b498ca0cc8e6b997f61aa7768ec9703950526b9a9d55b101a0c2ad4e19c29da3e88a367aa9fc0db89,
     0x51a82f34cdcf376fca09b6170494cf716919848a21fa7fc1c08a358a8bae2b83a0f089c3c0ac9cd0e35950cf36ad,
     0x814094551197d895b0387c552515f43503a8d6f4670719072024ab8dcbcb14854392f8bd1227af91771e937d9d78,
     0x702f2773449da61084877895bdb0ca3c41c2c16367c31a147b5c336459bd5c9d403b4e5356062402b9170cb22aa9,
     0x1ac98d361fbfcc448c60e89ba8ff87c7244a71dcb0686576e0d43fb8cf67f1ee4e674b35a2835dc04768f0f655d2,
     0x9a3b709e50cea1baf29dc9cc6b391e1f7668bb71622eda5acabc604fd4f98db344d2da5560c81b79f3206961ae21,
     0xbc67c92567bbf7d23012321ab49f8bc5d437df9434384e48698072149cf569c656a01f153d1b3ba4d4fb57cbdbc0,
     0x84786d17e11eac8f01fb010f171b46303d19902a39c0a402fa582ca23b46d31283ca3b2126f2ce9d8c5199b774d4,
     0x09c5b6546c2e7bd670123c6f5ddd3c4d984b015545a731e985f5705ac4fed55978cdf74996a8fed7c43211fa77b1,
     0x02abea4d93062b8dd4f72dfbae3a7501acb948bd9410d6b0089ed5771309e9b4507493b73d9272ee6d7b1bc1a750,
     0x52934d194cb2d79b6ead7e64c6a940ccd20d24c82fd57ac678f16b71d715e7293b632b0faad225005e964c172d60,
     0x5799869a50a344236c768ab1bc69c56ce415399a6bb0f13827b4a335306f99009b22e4a1d129eb40a5a4a5475719,
     0xd61e58b437cd6c46c6082e50a23c36e8d395295b8a7b56e476980ca233ba1d10c6d38c800a66189a787634c19cd9,
     0x26c46f94c01a236fa536bb63e72302638b28c0a89e717e84e2e186f083b638591d19d148e12acf898c0041045b91,
     0x20fd6253ec4ea215bed170f4070a102299e30329586e270a7fd42837548223e20039acae4eba6770fd605c7d3730,
     0xd378c6d4559d3ea23bd3605c083a19772927959b25734f3c5681119d2b99aa5ea5a076224ace783e640b7e699cfc,
     0x795999405a7fe2de6b4093b207aad0f1430e4b07b3c0cdbc1bd68f46049c026c4fb6414cb11059da26cb24d22fe9,
     0x9e13792bb34d500be7cfe2f17cdbf97543d7d4681d7654c550b84557e88cce5339b002a04344da3cd95f2018a089,
     0xa87cfc892a9658bb02c6d2bd0175c1240e567daa770d6c6b4c719a0a8527065ff9a9326cea45177e18e82942aae3,
     0x471773837005332e8b25ee261c0c21825ab9c6e47e89db6d8380cc1b260d0734da2900c067ec0430174bbc5955c6,
     0x18dd9851ea172aa363b52c3d8fc276421702b0d4614ce4259ae207023b92156676b9bcee854c7f7ff5c126f2cd45,
     0x351ad7f4469025332408a1443bcd4b5108fd337a0cac061ab9ab2c718a47a273a6fb6b1a8d3ea10276a7d2d0e818,
     0xac99a6a24c54a87726a9338c59f653b32cd2694eb82c965dbb605120b5ba88bc2e7c213c4ad8d303ca042cc4c2f5,
     0x5fb055d0592c4e32aea1ad9207b7dab9350d2d71c0a09c399a8b35934db4c6b36015fb9089c5fa24f51da4169f49,
     0xaa5035a860134c8c2b4279da6c2d235cc5ebcd31c64d1e781063d96246edb152edad8280b8541549b71385c765ef,
     0x17395d8d724a967168c1201dec1693ac289891e48160f9b4acf54472b30cba59249c275a731a12136dc62afd3098,
     0xa01574cc68af4b53c9a35c6a0d340b93f06a1fd4680eb5220814748f0ca53d48414eaa1813ad38c0f84f2743a4af,
     0x9446a1babec83a4f5d504bda5c3f223c384c057a92429418a277c0c38176e03da2fb815adabad94a0224fccbf9f2,
     0x930f149a281377efa1266c9d87400163e65c89c73f9a979ac7f2284c8175e44bbd71fb01daf464797d08e7b9511b,
     0x6c59af6cb3e2ab8a637102c42984175ed0ae6573af28e8871b9217a30b3d25500f5bc6c30c825f7ba0a92bd155a1,
     0x920bf5e2b5f00d525b5d25826d822b6761ac13b5bc35b6e665bf44cf895d6db2a1f4d575bb9060e780cc41590629,
     0x13c1dab1935886481651d4caf96eb1a5f355f8050e6759ad96aa9bd4ae6274ff10fc694ecc6d3bdd035ad743800c,
     0xaeaa24aaf615a445d0b054d063301b9ce26345fa5ba421ce13447072f84d855b1719a6d269c8823dcb2f93ec2d19,
     0xae5d18e7446c7bda341d6a2a15b3f4c38316c142f60257bcc02786f50f5d1dc682d81115dad9940d89da2f28844e,
     0xb0774d41f00fdbbd2208207cb56795348459c424b9a5b1a088b698b0997375781393578e3935bbc9c399ed8276da,
     0x5d28c4c8c38131d61eb87985da40b279c0be9c911ccb69e27b0a60a823c865013f0c509abef59e2a89fe3b00b324,
     0xdf0d79047581bb91a160a275895cd9818980e0d0d8d4a6f12ca5dab6bd89037adc22178bde946d9c465ce45524be,
     0x6bf34962b5be57c697c3d51123909269e08357f7ac2883620ade46b3fead3d5e18b39fbf6cb11075cc745c93976a,
     0x8138a90d68bf08dac76bab8d97bd2a02053a3010e28e0d29d8e7091c5354b7a5cb2874044db742aad42c43a0469e,
     0x46ce89a1c9b9ab53766605c57f7466742828428e242695c5ca18abc4733da8aa0277db237a30b7e28d081aca764b,
     0x62cc17f6fd88f874d060d927d9693004377de9cbbf284088e72e2c74a5cf690288d9424138a849c1be65282e983c,
     0x3df5167a674a44c9fa2623cfaf9984a36cf45718e98ed7e9b66644539a0dbf80485980f3d3f08c3d811400b2d420,
     0x233833a5aa21b74054112b01ff0b70a1a056b0ca1be018ca6e5b72240de7317f06afa4f4534d3b8b912a3f774098,
     0xbbe34e94a01fc034c6195036227c280be432dd869c18e1085ba371683d9d6d117c8337ba10c60576ee0dd2036308,
     0xd1f37e4313358cc118540264802b8c1af6834f66ed23f3281cbaeba86d64bbfb5c59165129ec9a66f14f33321da0,
     0x1348cb1d23a29a6be08466d0fe230c7d98d245d974d6bfb77bd5927268086e6a3a2d55040f5f63f838d00e7fc296,
     0x06b6b726161dbc148948fd7b5327028af7cca846a5e1ccb0a0562cf5de3f7498662abd7ab96fc106a43155308722,
     0xb1524820884791f22f2f931baaa56887a397065aabb037967d11f5d76956d4da577418539605809e41452679df06,
     0xa6b4f34f04dccc00910d8f85a91c4c1b8abb1c8505817c577a83079062f5c4b2c3f377fcb51360974238b350aa81,
     0x1c3f720a4658eb6fae70a59573931bd92db21ac583f5e74dc39db73d195b45bf0f2086b3b10a27184c7a7b108d2c,
     0xa6616f78d4dfc772dcd67a9c5630eeb4322690da4322c24d231d6ebfeca302d34666e73b10b269b029a60da29f18,
     0x1f4f174cacc8e42d103766995b54b2a5693c3277911d7983ba908c3833c8271b2d5f490481471a87d71c485656ac,
     0xe6f352a35fbb215904e07d11bcdda9e4486d0237637a4b033472475031bea65305b3e78b56e121674f1b6c753c25,
     0x1cd8677ee4ccd5d98a5a3439531d7b14049d67ec841714a4291c4a84a502924d3bd25095189c3618096d9ef48816,
     0xd76104f4b470c00ad909a03d9630a1163d9013182947b449191df7bb7992afd072bad0b15c8b0d809f7a118c19fc,
     0x93f0464954ccd6927b48763910ffc63528d7a190a9a0c1533b771a5c5a1a02ab3dd6a762a1bf2396d985bc03505c,
     0x41b7723bb38a466096d313e49939a7b699f3944708d6633aab5489a7cba6611bd1843a958f2a7d6319885d90bbcf,
     0x5b00c83834765eaa1422c7916478676c9ec6db6d62e20fb775232998b53870b3a3489a42f7538c88d216ab441406,
     0xb21e628836a45d8ac5115386267295e5e058a1882f4b75c6e5587fac4fbaf5141c133fbffafb715c5d5fc02cae52,
     0x7ddb2b6e95c2cad5e110947d72b15d0a020a7b69b55f96387d3daa875515334c5797252c377d2cc12a78036afa13,
     0x000000000000000000000000000000000000000000000000007bc076abf60f4e8c0e61d6b5a2278195d9ee12b621]

/-- The points at the positions: field `p` of width `12` is the point at the position `p`. -/
private noncomputable def pointTable : ℕ :=
  Nat.ofDigits (2 ^ 368)
    [0x5c9d93d5a621ce55001a8c29e777f5afd027480016769fabdea2ad69b637eec5179a29c0ca3d78094707aa310000,
     0x238d6dc360110254cacd8b41bbb8cc1837cbe01775d103c7fd6c5b976024dc0f3b181b9161e28e99b7243b197670,
     0xcbb87e616217ba3c089564bb8d96874e215e59bccbc5329320e29a314b6a6f6b066325e38c391d0654b025559676,
     0x0662f5b3aa8db41527943c21516c583b7d460d22a0520499a82bc0f04f6188c2b5a95816d990bc1959d7ae37bb3b,
     0x6b80c3cd46cd86d287a3ad2db17890f9d5b1fb660ba6a469e024122c5ebadbf481246c9a35a5531306cca00b94f6,
     0xb955aa92663aaaaabe3e739d213a04d0969c55d4729f4818503644c6e75e7e47feb94d9d18e10e20f78b7d2ab0a9,
     0x216727009ab7bd52e8c969872c8726909810020b89f74f0ba4ab10c69c05e4d1ed0aa2dabc49e594d2e13338795e,
     0x783cb68c5f7653a65edc8a0933859a559255870aa14a3f8b387569ab16421ada020b8bba13be5fcc77b5a604ae5b,
     0x574afda73868a370f5c507f1c7bc5cda16edaeb34841a808296900683392d24bf2aa5044d5b7b198643d2e46f4a7,
     0x6d5f97972a22f2332ad6da980c5bb6176032795878b47856bb97b98e76f069ca4abacc93a4302bd65b8d04563b64,
     0x55b0bc02164813562304eb9ef6bf04765bc1c584876431341ce5ab22f121e07ed8999ba937d89edc3d443a5b46e0,
     0xc92cd14795422154e66aa4b14490a9a47d624ff7220fbae09417b5d9ecf63b91d5ccc1493ab8e79f208fd822a044,
     0xa38fbb8faefb31cd7d7c6080f85f466a0e3d01c75cd5b5f8162ad5ac55e1ba0feacf08d5fa2f423464163bce16ad,
     0x92c92eb68c1306b435c084d1b49d30f8216e3d190b335d8500dd56aa557616a96d022c7c956ca4a057a4dd203478,
     0xbcb0a13bb263079436b11c4d57c05ed7394ad14b46c6b31eae29d09ff5c1b9acb506e5c3735c9d47423bbd171291,
     0x6977c2289675e88059881044f825802fcfd98d469704c152871533d97b6806300a4618b42780f656201a5ccefc0a,
     0x8c358eab615151cfba06c388382eb9610a9a7bb99da1e82d61dc725595c26a185cf063737aa63136fc51018055f7,
     0x4b3c880bfb8c12b55449aaa36a7d88bbe2834a33f20f78d39fecb752a73cbfa75571165c8433aa05b0f1560d9c54,
     0x0ebee5851d79c461b58fbcd82f2909c875abf7d13167cc43ae50123e38cd59c83bf1c327d162cc85512465839185,
     0x8bd4a60b798d563e9f63b72c00e6d6a8d2403a2762a4f29fb4f10235ae6cb7af93d37ac84936aa984a97fc360a50,
     0x6f8b37334bb365147cb59bb47d759f071a79b2c8f217c997415be8c5b6f28df527a2686c0ad933c7a370c1b5174a,
     0xf026b888c76bc319f51d0e7bf63aca07637bdc1f93b87c8857cdf62e4fba011af8195476772c3a6db0d39e49b9df,
     0x636154143a9f34c489dcf884f2665ce635b024aa98220c156b97cfa952681447d188f78bbaad30127fca824054e5,
     0x7a387c218c8e1736010cba7494b7ab0c4b622f096dcad509c073f58deb6061875b25951ab4f8b845da080853b36e,
     0x637bb1169bc494c313e9d522e766fd7b6b36f189801b45079072133956b2c54441b99235767ff38f59cd5c814232,
     0x3969c3097c0154f324b50bbfd4511c875810213b9f05a20995beb29d0597755251b1e73c851e55a825b17b575138,
     0x7f3d3c88a52dba648abd8d93bbf91540e4052518d8bb192e7b220217dbccc108a73e260502c39f747714261369ac,
     0xf911a6a3a926da014b107d50d74c56c9c543a289c9723e331f5e6d54d67c7e28971a12a58960a561d7257f522c9f,
     0xe4dfd8f04d8312224ce3eb13d8da82033f97a7e216f6970e84d33a137f1a66e08f6bb545f942cce48c01996c2a56,
     0xc2c556688090c6c221d25afc52f2cbbdf56581ad484414d66cd37d95a9c7b9d10fac48cc562bda0fc8032cdb2a89,
     0xb347a0c72af132388aaba023a858c4760d23953466c87a1142b9c99621227185912eaee53bc6475f1c782d7db35a,
     0xe99f54a4013d827ab7862d88533142a91e9aeab435f3744959217fdcb3a4c2b80330dea33627d49ca21ef0511e57,
     0xc409c910bd2c44e1252600865f190137367dcba9e62bdd4464ba0c6425a4b7f4abd17a512d49bdd03b658941dfaf,
     0x43b9879cbe22d2a707bf9aa7cd44b914172d4cb99b0c0986d85bc19b018af219e6746ff3ba9e3be0c051463771d1,
     0x9100a7d5ab3d4b083f38a10ed832418b348eca9cc3bd648f165f3684d9a846e7d4b5ad0953f9a0631c7dc15fb490,
     0x175a6c408b7b9dc0d56efcc6983a872f900f35b7e3d4d1605d831d1825d0912b07ce8740b5614b3cc887652770bd,
     0x63759801af39d19179a66c6d47acbd2b7631288ee1aea5f4de4753271a06224bd1c26294e83bd8ddb8619a8a5147,
     0xcbf925a6a8d3acd26ec30c17fa9e63d830c9a5d44f540ada04976e23671c176c2f67f6cbf9a2424cc0c99a5a4d19,
     0x6c21aa99104e70529fb4ece07d62247d0bba3521f2ce4b471649394eac04579b034b66ac5a34ca141c9b2da80d11,
     0xfb5c57bc3da6508904c8a8057a1ff8221a4ac89cb74e8c150a2b93f85d50319af63625619432309e4e3a3a1f02dd,
     0xbdb12196fb6db73f9531706804d7c90559191c65b0b8867813e8566bec284aa7b858647c7a64a1c8ed6b2cec8693,
     0x33e1f5d0f33c975cdc7a089ba3877871d9b686b06271c53d7a4bcf9cdd0c8534d5cb12ae33b1b031ba3582b99dbb,
     0x57a2952908a9a419614ecb28f993c4104e51c0751660382b7ed94d744fa9279d32b351934994c19088fc395a1508,
     0xe0ee6be53595dbd55a884173628592fb18b6dd51b3d64f91a0f4d1d455ce7bfc2009610e4d905eeccf7fad220416,
     0xc8b3fc022578a414986f38bf68414585fd784d449c2d504243fac96d1be31a217425c2f8ca993595c5e21f378977,
     0x96c48c1eb3a88d257407a7b7ba7e7a947982981599b2854193b7377a1d37f74e047f09455173ac2eaa021dc955cb,
     0x084c0d6aae867a9d6df0b90afb6921f36d69954b295181bc5a111ebc712fa466524d7dadea490163575690bb0050,
     0xc6083e6ea9f9a163908077f9b8d78a112c6146f4b2a9a6ce499653a3177936b1bbc4e97497d3e16957ccce961467,
     0x067836f7929a72d2f993028088626437073ac7a89a66309518addaeab0eb320b59e582733a426c426e1da48e02f5,
     0xcd6d95793ed9921a20dbe13756caa423183590139588d6a053bc0da84d484229c664ae1f4154207a2cda2d7e496c,
     0x1f7a23214557165c16a6858b30b41ed37d0ddb23665cc71765e2aa06680022326585b86e477a7c9732628a95df26,
     0xe1087d98cc36e53367eaa634ccd31b9fc430545cd42d7a6d15a10d87a395c007a0c8577567da8af570eac2daf553,
     0xa8baa0339b4c7281cbcb45bc4ab33c738e9687c1b244d8667a489d723d3e4b6e3b41ab86a8474bf81d9654ba0f92,
     0x2378e60efb381bfd80990786bc1c7dbf39ea53a274cab724439b3ca1e66c15dc037ed520330d6618f5981195b559,
     0x134dc0eaca7d282701cc6f532066298f4da40922e1d954d5332255ffbd00394cdbe76fdce38b274d74b67b62445c,
     0xe87b7271b7903b92b88364492c94d4ea3c7c08bed162c221cbfebe5a8342c73893a00719da536282458453de04a7,
     0x7f0a5476bcc52997dd03a5d7a0d3380fd3621178afa0f8249f8669a7e3a0280bf55641f681eb1d6861587b7c18da,
     0x541f805850eba2bce07566d7c3da57fc0925822bb8d01fd835cb89be4930c26451dad5e4d2d128cd78fd5d353860,
     0x4a098294c68b06d63c3834b12d3e34d8aa19711e3ee8f04295364ec16db5e5759046098233f61d439ca78294cd07,
     0xa59b5042049fd9f3767b405f55c1ec47e70681c4643d0c730506b83804a47640898ad2368dcbabd6f32e25b41403,
     0xc974fcb06fab7c77421160cb39ae964da30b0ac219e845b109792248c7c9059948dba953cf4388c8b2f4b9b8a059,
     0xbd602928ff3ff7e13210d98910ab5b184b60e10503c9dd4578b561e226a3eae37ca1fc4898954800bc37878ccb61,
     0x2cc1db6eb5867ebd616b528b2a101cdac4d0c3f8a43ea9c1beac46ca507c54468bd5ab816f0d4a0df5ef6b0701a8,
     0x789c53f1c59b7d0b156851c90652190d71567596fabd7c40dbcfbca3351c2885607752546a4edc4438b135c91861,
     0x1ba7526b00c472536e40a73a52820560cf787db5cfc9f59d425e4c2d9bc11d274b745e249ab76ba5b2ad12acc018,
     0x61a26a1e94735c8b2876a1b3742b55da74624bc94e17a5b606150d2e2203d978fec275328bd372897412aa15f361,
     0x68a4034c504bd333da2f8e187d833bdd664d775162e6af868d4a29184549e0101b899ecced6738c45995f5b708cf,
     0xb267b9ea25486aa227616c8925d1716b2636f8fc9bf9879bb6d3b2321b8519664254b8127a136582772c13cd73d6,
     0xd35b3699eb52c67848baa7573ca9ce311d680ffd86af9514328176a7fc45120b440e925f0c13a38a295fc9e10c5d,
     0x810fa1c677b5d2278630d111bc81016e396597a578e3c208ab2e0c49998815a58c5a780cdd0b209bc34c0c88e500,
     0x06344a92de16b70746dc2d1ee118934d26d95b5c41cbfb659d56813be61fa5915c602973e440cee3f47025dd4c3d,
     0x34465aa6f93f0f37ec649adb8813fea1bc1340d01f423625b5db51b4b88c43e1775f243ca003dc011432af6a520c,
     0x716bc9241a96381085a6305a98cb9804c3a8d7137cf59b01b802d140c4b976b22b4861325d00690767c9c204f882,
     0x56c171b50f18932f42f16a5e9ad870fc5739ab276fe2a618cbd74536916437ef23970b931ac6121971cf13b2b204,
     0x63117b38ac4f64c2ea61986f48dd337b89a166b5ebb7168a0c5326b72169a8868f5dccaea91b35baeb1544c2427a,
     0xe1cfe2c66b96025880120bdb834f94606102eec8724c35027cd08ca16c4a152a4ae4ad2b4c1848c6708772c128f3,
     0xe0b76b7543a909459322c43d17a76bd0e1c6a9541071384c0055791afb74ccdb23103259300dc3372664726d44da,
     0xc6dc245ecd2aa9f37e3e5bb649092c52c7c64ad9b848379ed00acd383d3f741b4a9c36399a9a4f6154af79398b4f,
     0xe73652ff511d91297689c00a44cd41434ef773b5807b0a011315c7ad5c99642ecc1f884d7fdabb33caa26f880836,
     0xd87fd4356d2b47d353f654bef80aa97cea989d3022f7e6ac0b76b432d0adc7f52051369d6affb1b62b5bd776858a,
     0x17e8555fe26ea0e8eb48b9e1b3e84e8a8947d42c787e5d5372f238b40671035a8d2d82fd0dc54901dd5844241f22,
     0x1780e26873ba6169b728b540e2abb57d9e43167de12da8e67fbaf86d400204a3b5fb61c7095ca5707506aed9a345,
     0xc52bcd3daa799d5f7ce24e796488817b0572dc1d838ab889fafac1a5800747298ce67e56f9e91b2ba94e76dd8624,
     0x69f545b6c682bbd8ac949a992d95fdb93235d074fd9b3422573aac3c0cf00cdb7a29d745cf39300805d3d409b40a,
     0xedbe43192643af35e9eeadf8664b4a6a85ddad83f18660b0277f25c472b9519f199c8f8411a829135379ebcf283a,
     0x819ccc22410212444c9c72d85a67c86a5d93b5dab822b11b66e875628e0253f7406b759ad20a3812884859fda6e2,
     0x7da93746808b82ac93210391a0a666693ab64a7c0bad59caa5e72098075cc2264a7187cb81f02a45a583b874467a,
     0x171ea456c98bc908c3dd555ab5c381486a600cd32d397f81661c5d8c76e5d913912377d48e28a37cad7b8e03f96e,
     0x40828b153c09f3cb0beb9bd65b2d67acc7685c8c5e0d1f1551449e21cbd3463c06713a0450b414c4cb9023ed6a23,
     0xb1e068c6836e0f2af7072607db37a9c020d46465bf90aa0b3e6ad4d3b7464919097e0333a69a8ab094ddc2ac2f6d,
     0xe8d6b2868a06a102e0f6ae6af400a2064619baa3d9203c42dc2504cfaf17b02fe3b05071d6459caf79f22b7101a5,
     0x514ac29c797668893ec14f978487d70d8ab771acc0e4302fc9d869472a9950eb63f07f665413bcaa6b115060c6f2,
     0x1836d5c698791295debf8c4a78ea434e476da562a8c372ce54c4630a3c587d944f8ef6e9621c09452371874703a6,
     0x7032536ca8127b9fc873c5dd553b513e53962394634e23323f0d043ba506487c5c41da6a191574e940c8ca15b540,
     0x8928a2b162a28bc6a2144a3072fb7325b7343179d578f59101b5c551de3df8ae1bd9856920b0d0b20b795cffc899,
     0x07d84603612c2d1b0f3d34f7d1c402d7a4b5c63c1795b72ec70a1f0c33db393078d41416a24b6f42b4358113ef42,
     0xb60468d18e5a9b68e4ac23c13c65d9d294d8e86d79405f8064b1cbd2b8420967830eac13ce2e90816a092b4c132c,
     0x4a8f3f061d54617172350c09d5ba34fccd3898b9d757a29b96613bf34001e9253c6d383c1734bac1d2ba53c95282,
     0x40f4db79dad39db87030808385c1b4d364672522b796a6206c02b52a74be0537df744b3016355b871730bc746baa,
     0x98896b6b74aaed291a1db04b5313157baaf1501a19cf36acbd07000489a66eb01bb2bbc1ca199b90482ace5b411f,
     0x95f67ac98c1bec14a22d8d404bff999db06798d40a82a31f185a57e8c59c6220d105d640b34ad71c8130d70dbeb3,
     0x1c3cd6a206332dfca61e630491b788a4e53e0e00aa14d98a97e41927558e03ead092218a3e05e561f6a5c4c78d7e,
     0x526cc1066634a1d83315d768401e04fc126cde1e4c9628db4209770c09a329a12478c742be8f469d2ab273948ca0,
     0x43970303fd9085e1784d79a3402b9439aca36a757b93a97393fad23979bb771e18d96bd6e20848fd1a8c01ddd928,
     0xae8a2e3c51cd76800342eac53b606f8bcd502ca2bf09cce25e734b9de1ad8e2538bf027da86227d6360fc8f959cb,
     0x65aec458a4582cda390c71f3841341b1b25c569a05a0c807f4b916af64e00947b28fb3fbc29381920a692a0ec269,
     0xa5f74e10d3d29c5231ac0d06b54f05d9b13d291c5a70388cba7a9b52ef73151f2474485c23240aeab9c3e1c43a78,
     0x1a88e42c70265348a6753b418492ba88baca57115a655111775379cc81950403377e8322d0e31228c9113867be58,
     0xfdad9399cf712f2d303dcf9b5b9552d7a3229b8b63355238993948440a45c7d2d80b6abb4d984b746b124a355354,
     0x9d8e8b7b1ab140cc2e392dcd932b7494eed4f32abdb2f3a760b61612f7c6201083d04823a2b01fe7cfba81a78778,
     0x04c2721876126968932463587430e50c9168b6785e4a6782cda58d7fb99a82627e19806c90e114d4591f1fb4f471,
     0x6359008ec8dd3d30abc8640842076828c9caf0ceb6de60024fbe941da170a27770d11d03031a39cc73306ac23434,
     0xf56e505bb00910374a5a8c2e5cf405a7c22c8771ce6d214a013f124c2547d2cf11d992c973d66c7c82a1a80279b3,
     0x5066ee572abfa858c75021ed29e3426b6acc1e31e1a718fabedd062b21d80ce95010d59e433b1353075203bd846c,
     0x000000000000000000000000000000000000000000000000005ea94411bb2b9622a90d832d96004ba4bd96008b2e]

/-- The row of the cycle `0`: the indices `sp q` of the `693` positions `q` adjacent to the
position `0`, as fields of width `13`. -/
private noncomputable def rowZero : ℕ :=
  Nat.ofDigits (2 ^ 368)
    [0x277c975404a6b73fa815d6066323512f5243d100d12a220905237a7a03c6b5d936da934e228eaffbe5646431a01e,
     0x02cc0ec1adef3387101dd2472962c720ed2b7f14f31e63429430cb5d750e73a546e085127156d48b0de446ae9533,
     0x24c629de081a876d71dc4d928e6ead466d55a480d3d118a32e635210f9a089538a48cda535b08da0875e6c35b1cd,
     0x04e9be5e4206c425dd34662353823cac5548d80e082b8a8f813e8fa9ae339106f998601c10575e8e596ec0c61eef,
     0xa02e3a845311488e295d031acfaa5811a35e72a8b6fe9f4d7644e96f9777cb3589438eb653c97578dd49dbae76af,
     0x09a2c5c0a3deb244483cf7585b54839196655092b9763c81c23f10061940362095fc829566875db85b073910a9b5,
     0x030f1ce2d05b69b7304b87e111ea8121d7512c0021ab300c649a746cb86a900cca120f43b472cbf2d24ce9ec3b07,
     0xf2715252c273b6cee632f99a3cad79eec3dac1a7d66a88eab9e668ea7aa2b2ebddb6453efd2796c400da8261e1d7,
     0x1905e4d8a3788b02184c6d18610bab7c21253144c2af441406833a14fe846c90576da4305a36814c8965a835270b,
     0x6d70d4ccb48733620bdd5c7d2ccb2d6cb9b90369c0c275b208231f687f2e748b4493f13cebd1e20154c3afdd42d4,
     0x745825e0f12ca705c0eb57e01a4e828e77384b7b1114d0763e460404f12a7d7d76537421317f82e5ec5c0dadb489,
     0xe40eb41d40dabe857d946984ca892182bf82aaa7b2250fd8aafa944b44e829168a76bb6cc86d8b951872a454de92,
     0x4e11b4a158df3818c3e23591cbd3a119e9e0c22496ddfad63a3543ba09013ccbc9655913376ae46b65920ac55295,
     0x68cb0e6b06d1af060ea2a87644a8ff59090e8b1b1e6a42a6cc64f272c7a9f576a708fc44a0be89354b16cd015766,
     0x6aceae874d7f58c4bc6a7d52f7cf45614d0fe6d37a471fd91477b6d34b81d4859b54af2b872609b0509b2d82778b,
     0x4efcb3619d1528f1517339b03d6918572d345e65cd8a835668e5696bcd3efe74994d4ed945d17d8feaf832052931,
     0xdb29c4b9e96d298af1f33c39b6ed08d9191feb242ac6f62b7ae867ddd508ffc06991b68ed49af88e9130f9cda169,
     0x40dbe753695a19c51f6ecb0cdae0a005e4aa092618124ac9dba1cfb3c7212c62a18fc41f418170c276cc436ca807,
     0x7d29c72da82985262ca6188560e7ce8ba6084e4118be82b1da328b9711c59aeeab5b2fe9b8be98ca039652ea5eb4,
     0x9c4f405170597cb7123a1484c19a13321194d6381aabcc1e4e3add54d054a0b014dd0720c002cb44eaac869fc061,
     0xf2f2e655ad36aa27a205090b188f3b0f5c73965b750cd34a4500ee36948c2a459788c6c85b958d7744518399db3a,
     0xaca6ad2335f714e1f8b91f9cec110ad2c04a298e3d7fc6383eb4131ee114854ab8892205871e12be52be0730363d,
     0xbc229b4685a2d0ebab84a774d410c5ef0ca06b9952b4d58ed90a59dcf3e244858c04206584866861ab51673d68f4,
     0x45e4632e6b5901604c4b4efa15225176773ed003e808116d9d572cb583f4b1c6ee0235dab7e423ce4d28df884cd0,
     0x00000000000000000000000000000000000000000000000179298ea85f649473d109d6d3ba2f67abe1ad811b59b1]

/-- A tree on the `270` cycles, rooted at the cycle `0`. Field `k` of width `16` is
`4096 * (n + 1) + u`, where `n` is the number of edges from the cycle `0` to the cycle `k` and,
when `k ≠ 0`, the last of them leads from the position `u` to its image under the generator
`b`, the first position `13 * k` of the cycle `k`. -/
private noncomputable def hopTable : ℕ :=
  Nat.ofDigits (2 ^ 368)
    [0x301730163015301230113010300f300e300d200c200b200a20092008200720062005200420032002200120001000,
     0x30323031302f302e302d302c302b302a3029302830273026302530243022301f301e301d301c301b301a30193018,
     0x304c304b304a30493048304730463045304430413040303f303e303d303c303a3039303830373036303530343033,
     0x30683067306630653064306330623061305f305e305d305a30593057305630553054305330523051304f304e304d,
     0x3086308530843083308230813080307e307d307c307b3079307830763075307430723070306e306d306b306a3069,
     0x30b330b130ae30ad30ab30a930a730a430a330a1309f309e309c309a3098309630943093308d308b308a30883087,
     0x40e740e440e340e240e140df40dd40d940d840d240d040ce40cb40ca40c640c540c240c040bf40bc40bb40ba30b4,
     0x41344133412e4120411e411a41184111410c41094107410440fb40fa40f840f740f240f140ee40ed40ea40e940e8,
     0x418741834180417d417b4179417841764175416d41644163415b415841554154414b414941424140413f413a4138,
     0x41fe41f741f041e641e441de41dd41c741bb41ba41b141af41ad41aa41a341a0419f419c41984192418b41894188,
     0x42b142a24296428242684267425b424c42494248424042344233422f4220421742124211420e4209420642024200,
     0x00000000000000000000000043fe43b843954390438d43864381436c4332431142f442f342eb42d342cf42c542c3]

/-! ### Positions -/

/-- The position of the point `x`, read from `labTable`. -/
private noncomputable def lab (x : ℕ) : ℕ :=
  Nat.force x (Nat.readField 12 labTable)

/-- The point at the position `p`, read from `pointTable`. -/
private noncomputable def pt (p : ℕ) : ℕ :=
  Nat.force p (Nat.readField 12 pointTable)

/-- The image of the point `x` under the generator `a`, read from its table. The index is forced
first, so that the kernel shifts the table once for each point. -/
private noncomputable def aAt (x : ℕ) : ℕ :=
  Nat.force x fun x ↦ Nat.readField 12 aTable x % 3510

/-- The image of the point `x` under the generator `b`, read from its table. -/
private noncomputable def bAt (x : ℕ) : ℕ :=
  Nat.force x fun x ↦ Nat.readField 12 bTable x % 3510

/-- The position `13 * k + (i + s) % 13` that follows the position `p = 13 * k + i` after `s`
steps along its cycle. -/
private def rotN (s p : ℕ) : ℕ :=
  13 * (p / 13) + (p % 13 + s) % 13

/-- The index `26 * k + i` of the bit that stands for the position `p = 13 * k + i` in a mask of
positions. -/
private def sp (p : ℕ) : ℕ :=
  p + 13 * (p / 13)

/-- The table of the generator `b` on positions: for `m = 26 * k + t` with `t < 26`, field `m` of
width `13` is the index `sp q` of the position `q` of the image under `b` of the point at the
position `13 * k + t % 13`. Each position is listed twice, so that a step along a cycle is the
addition of its length to the index. -/
private noncomputable def stepTable : ℕ :=
  Nat.packBitFields 13 (fun m ↦
    sp (lab (bAt (pt (13 * (m / 26) + m % 26 % 13))))) 7020 0

/-- Field `m` of `stepTable`. -/
private noncomputable def step (m : ℕ) : ℕ :=
  Nat.force m (Nat.readField 13 stepTable)

/-- The mask of the indices `sp p` of the `3510` positions `p`. -/
private noncomputable def posMask : ℕ :=
  Nat.packBitFields 26 (fun _ ↦ 2 ^ 13 - 1) 270 0

/-! ### The graph -/

/-- Field `k` of `hopTable`. -/
private noncomputable def info (k : ℕ) : ℕ :=
  Nat.force k (Nat.readField 16 hopTable)

/-- The row of `693` fields of width `13` whose entries are the images under `b` of the entries
of the row `r`, each moved `i` steps along its cycle first. -/
private noncomputable def mapRow (i r : ℕ) : ℕ :=
  Nat.rec (motive := fun _ ↦ ℕ) 0
    (fun n acc ↦ Nat.lor acc
      (Nat.shiftLeft (step (Nat.add (Nat.readField 13 r n) i)) (Nat.mul 13 n))) 693

/-- The rows of the cycles, by recursion on the number of steps from the cycle `0` in the tree of
`hopTable`: with `n` steps left, the row of a cycle `k < 270` is the image under `b` of the row of
the cycle of the position `u` named by field `k` of `hopTable`, moved along that cycle to `u`. An
argument `k + 270` stands for the cycle `k` with one step fewer left. It is there so that the
kernel meets the row of a cycle as the same term, whether the row is wanted for itself or for the
rows of the cycles after it in the tree, and so computes it once. -/
private noncomputable def rowRec : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ ↦ ℕ → ℕ) (fun _ ↦ rowZero) fun _ ih y ↦
    Nat.rec (motive := fun _ ↦ ℕ)
      (Nat.force (Nat.mod (info y) 4096) fun u ↦ Nat.force (Nat.mod u 13) fun i ↦
        Nat.force (Nat.div u 13) fun k ↦ Nat.force (ih k) (mapRow i))
      (fun m _ ↦ Nat.force m fun k ↦ Nat.force (ih k) fun r ↦ r) (Nat.sub y 269)

/-- The row of the cycle `k`, as `693` fields of width `13`: the indices `sp q` of the positions
`q` adjacent to the first position `13 * k` of the cycle. -/
private noncomputable def row (k : ℕ) : ℕ :=
  Nat.force (Nat.div (info k) 4096) fun n ↦ rowRec n (Nat.add k 270)

/-- The mask of the cycle `k`: for every entry `e` of its row, the bits `e` and `e + 13`. Bit
`sp q + 13 - i` is set when the position `q` is adjacent to the position `13 * k + i`. -/
private noncomputable def dbl (k : ℕ) : ℕ :=
  Nat.force (row k) fun r ↦ Nat.rec (motive := fun _ ↦ ℕ) 0
    (fun n acc ↦ Nat.lor acc (Nat.lor (Nat.shiftLeft 1 (Nat.readField 13 r n))
      (Nat.shiftLeft 1 (Nat.add (Nat.readField 13 r n) 13)))) 693

/-- The mask of the positions adjacent to the position `p`: bit `sp q` is set when the position
`q` is adjacent to `p`. -/
private noncomputable def nbr (p : ℕ) : ℕ :=
  Nat.force (p / 13) fun k ↦ Nat.force (13 - p % 13) fun s ↦
    Nat.force (dbl k) fun D ↦ Nat.shiftRight D s

/-- The check that the positions `p = lab x` and `pt p = x` name each other, that `p` is one of
the `3510` positions, and that the generator `a` moves the point `x` one step along its cycle. -/
private noncomputable def labCheck (x : ℕ) : Bool :=
  Nat.force x fun x ↦ Nat.force (lab x) fun p ↦
    Nat.beq (pt p) x && Nat.blt p 3510 && Nat.beq (lab (aAt x)) (rotN 1 p)

/-- The check that the point `x = pt p` is one of the `3510` points and has the position `p`. -/
private noncomputable def ptCheck (p : ℕ) : Bool :=
  Nat.force p fun p ↦ Nat.force (pt p) fun x ↦ Nat.beq (lab x) p && Nat.blt x 3510

/-- The check that the two halves of the fields of the mask of the cycle `k` agree: bit `sp q`
is set exactly when bit `sp q + 13` is. -/
private noncomputable def dblCheck (k : ℕ) : Bool :=
  Nat.force k fun k ↦ Nat.force (dbl k) fun D ↦
    Nat.beq (Nat.land (Nat.xor D (Nat.shiftRight D 13)) posMask) 0

/-- The check that the generator `b` maps the positions adjacent to the position `p` to positions
adjacent to the image of `p`: for every entry `e` of the row of the cycle of `p = 13 * k + i`, the
bit `step (e + i)` of the mask of the image of `p` is set. Each bit is read as bit `0` of the
shifted mask, and the conjunction of the shifted masks is accumulated. -/
private noncomputable def rowCheck (p : ℕ) : Bool :=
  Nat.force p fun p ↦ Nat.force (p / 13) fun k ↦ Nat.force (p % 13) fun i ↦
    Nat.force (row k) fun r ↦ Nat.force (lab (bAt (pt p))) fun p' ↦ Nat.force (nbr p') fun W ↦
      !Nat.beq (Nat.land 1 (Nat.shiftRight (Nat.rec (motive := fun _ ↦ ℕ) 1
        (fun n acc ↦ Nat.land acc
          (Nat.shiftRight W (step (Nat.add (Nat.readField 13 r n) i)))) 693) 0)) 0

/-! ### The invariant of the cycles and the chains -/

/-- Whether one of the `3510` positions is adjacent to the position that follows `p` after `s`
steps along its cycle, for every `s` in the list `S`. -/
private noncomputable def joined (p : ℕ) (S : List ℕ) : Bool :=
  !Nat.beq (S.foldr (fun s acc ↦ Nat.land (nbr (rotN s p)) acc) posMask) 0

/-- The lists of numbers of steps that define the invariant of the cycles. -/
private def family : List (List ℕ) :=
  [[0, 1, 2, 3, 4], [0, 2, 5, 7, 10], [0, 1, 4, 7, 8], [0, 1, 5, 7, 9], [0, 1, 3, 5, 7],
    [0, 1, 3, 6, 8], [0, 1, 4, 8, 9], [0, 1, 3, 4, 10]]

/-- The invariant of the cycle `k`: for each list `S` of `family`, whether some position is
adjacent to the positions that follow the first position `13 * k` of the cycle after the numbers
of steps in `S`, as a number below `256`. -/
private noncomputable def key (k : ℕ) : ℕ :=
  Nat.force (13 * k) fun p ↦
    (family.map (joined p)).foldl (fun n t ↦ Nat.add (Nat.mul 2 n) t.toNat) 0

/-- Whether the positions adjacent to the position `p` include some, and not all, of the `13`
positions of the cycle `l`: field `2 * l` of width `13` is not zero in the mask of `p`, nor in
that mask with the bits of all positions flipped. -/
private noncomputable def mixed (p l : ℕ) : Bool :=
  Nat.force (nbr p) fun W ↦ !Nat.beq (Nat.readField 13 W (2 * l)) 0 &&
    !Nat.beq (Nat.readField 13 (Nat.xor W posMask) (2 * l)) 0

/-- The kernel-checked facts: the tables of positions are inverse to each other and `a` moves
every point one step along its cycle, the generator `b` maps adjacent positions to adjacent
positions, the neighbours of every point include some, and not all, of the points of the cycle of
the point `0` or of the cycle of the point `1`, with the first case for the point `1`, the two
halves of the masks agree, and the invariant of a cycle is below `256` and fewer than `13` cycles
have a given invariant. They are one declaration because they read the same computed rows. -/
private theorem certificate :
    ((List.range 3510).all fun x ↦ labCheck x && ptCheck x && rowCheck x &&
        (mixed (lab x) (lab 0 / 13) || mixed (lab x) (lab 1 / 13))) = true ∧
      ((List.range 270).all fun k ↦ dblCheck k && Nat.blt (key k) 256) = true ∧
      ((List.range 256).all fun v ↦ Nat.blt (Nat.count (fun k ↦ key k = v) 270) 13) = true ∧
      mixed (lab 1) (lab 0 / 13) = true := by
  decide +kernel


/-- The kernel-checked facts about the point `x` and the position `x`. -/
private theorem certificate_apply (x : Fin 3510) :
    labCheck x = true ∧ ptCheck x = true ∧ rowCheck x = true ∧
      (mixed (lab x) (lab 0 / 13) = true ∨ mixed (lab x) (lab 1 / 13) = true) := by
  have h := List.all_eq_true.mp certificate.1 x (List.mem_range.mpr x.isLt)
  simpa only [Bool.and_eq_true, Bool.or_eq_true, and_assoc] using h

/-! ### The positions of the points -/

/-- The definition of `rotN`, as an equation for rewriting. -/
private theorem rotN_eq (s p : ℕ) : rotN s p = 13 * (p / 13) + (p % 13 + s) % 13 := by
  rw [rotN]

/-- The definition of `sp`, as an equation for rewriting. -/
private theorem sp_eq (p : ℕ) : sp p = p + 13 * (p / 13) := by
  rw [sp]

/-- A step along the cycles keeps a position on its cycle. -/
private theorem rotN_div (s p : ℕ) : rotN s p / 13 = p / 13 := by
  rw [rotN_eq]
  omega

/-- The position `13 * k + i` with `i < 13` is recovered from the index `m = 26 * k + i` of its
bit. -/
private theorem sp_mul_div_add_mod {m : ℕ} (hm : m % 26 < 13) :
    sp (13 * (m / 26) + m % 26) = m := by
  rw [sp_eq]
  omega

/-- The image of a point under the generator `a` is the entry `aAt` of its table. -/
private theorem coe_a_apply (x : Fin 3510) : (a x : ℕ) = aAt x := by
  rw [aAt, Nat.force_eq, Nat.readField_eq_bitField]
  simp only [a, Equiv.coe_fn_mk, Fin.val_ofNat]

/-- The image of a point under the generator `b` is the entry `bAt` of its table. -/
private theorem coe_b_apply (x : Fin 3510) : (b x : ℕ) = bAt x := by
  rw [bAt, Nat.force_eq, Nat.readField_eq_bitField]
  simp only [b, Equiv.coe_fn_mk, Fin.val_ofNat]

/-- The point at the position of the point `x` is `x`, its position is one of the `3510`
positions, and the generator `a` moves `x` one step along its cycle. -/
private theorem labCheck_apply (x : Fin 3510) :
    pt (lab x) = x ∧ lab x < 3510 ∧ lab (a x) = rotN 1 (lab x) := by
  have h := (certificate_apply x).1
  rw [labCheck] at h
  simpa only [Nat.force_eq, Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq, and_assoc,
    ← coe_a_apply] using h

/-- The position of the point at the position `p` is `p`, and that point is one of the `3510`
points. -/
private theorem ptCheck_apply {p : ℕ} (hp : p < 3510) : lab (pt p) = p ∧ pt p < 3510 := by
  have h := (certificate_apply ⟨p, hp⟩).2.1
  rw [ptCheck] at h
  simpa only [Nat.force_eq, Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] using h

/-- The position of the image of the point `x` under the generator `b`, in terms of the position
of `x`. -/
private theorem lab_b (x : Fin 3510) : lab (b x) = lab (bAt (pt (lab x))) := by
  rw [(labCheck_apply x).1, coe_b_apply]

/-- The power `a ^ s` moves a point `s` steps along its cycle. -/
private theorem lab_pow (s : ℕ) (x : Fin 3510) : lab ((a ^ s) x) = rotN s (lab x) := by
  induction s with
  | zero =>
    rw [pow_zero, Equiv.Perm.one_apply, rotN_eq]
    omega
  | succ s ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, (labCheck_apply _).2.2, ih]
    simp only [rotN_eq]
    omega

/-- The generator `a` fixes no point. -/
private theorem a_apply_ne (x : Fin 3510) : a x ≠ x := by
  intro h
  have h1 := (labCheck_apply x).2.2
  rw [h, rotN_eq] at h1
  omega

/-- The fields `sp q` and `sp q + 13` of `stepTable` are the index of the position of the image
under `b` of the point at the position `q`. -/
private theorem step_sp {q : ℕ} (hq : q < 3510) :
    step (sp q) = sp (lab (bAt (pt q))) ∧ step (sp q + 13) = sp (lab (bAt (pt q))) := by
  have hstep {m : ℕ} (hm : m < 7020) :
      step m = sp (lab (bAt (pt (13 * (m / 26) + m % 26 % 13)))) := by
    have hlt (y : ℕ) : sp (lab y) < 2 ^ 13 := by
      have h : lab y < 2 ^ 12 := by
        rw [lab, Nat.force_eq, Nat.readField_eq_bitField]
        exact Nat.bitField_lt 12 _ _
      rw [sp_eq]
      omega
    rw [step, Nat.force_eq, Nat.readField_eq_bitField, stepTable, Nat.bitField_packBitFields,
      ite_eq_left ⟨hm, hlt _⟩]
  rw [sp_eq]
  constructor
  · rw [hstep (by omega)]
    congr 4
    omega
  · rw [hstep (by omega)]
    congr 4
    omega

/-- The bits of `posMask` are the indices of the `3510` positions. -/
private theorem testBit_posMask (m : ℕ) :
    posMask.testBit m = true ↔ m < 7020 ∧ m % 26 < 13 := by
  have h : posMask.testBit m = (Nat.bitField 26 posMask (m / 26)).testBit (m % 26) := by
    rw [Nat.testBit_bitField, Nat.div_add_mod, decide_eq_true (Nat.mod_lt m (by norm_num)),
      Bool.true_and]
  rw [h, posMask, Nat.bitField_packBitFields]
  by_cases hm : m / 26 < 270
  · rw [ite_eq_left ⟨hm, by norm_num⟩, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
    omega
  · rw [ite_eq_right fun h ↦ hm h.1, Nat.bitField_zero, Nat.zero_testBit]
    simp only [Bool.false_eq_true, false_iff]
    omega

/-! ### The graph -/

/-- The bits of the mask of a cycle are the entries of its row and the entries moved by `13`. -/
private theorem testBit_dbl (k m : ℕ) :
    (dbl k).testBit m = true ↔
      ∃ n < 693, Nat.readField 13 (row k) n = m ∨ Nat.readField 13 (row k) n + 13 = m := by
  rw [dbl, Nat.force_eq, Nat.testBit_rec_lor]
  simp only [Nat.zero_testBit, Bool.false_eq_true, false_or]
  refine exists_congr fun n ↦ and_congr_right fun _ ↦ ?_
  rw [Nat.lor_eq, Nat.testBit_or, Bool.or_eq_true, Nat.shiftLeft_eq', Nat.shiftLeft_eq',
    Nat.one_shiftLeft, Nat.one_shiftLeft, Nat.testBit_two_pow, Nat.testBit_two_pow,
    decide_eq_true_eq, decide_eq_true_eq, Nat.add_eq]

/-- The two halves of the fields of the mask of a cycle agree. -/
private theorem testBit_dbl_add {k m : ℕ} (hk : k < 270) (hm : m < 7020) (hm' : m % 26 < 13) :
    (dbl k).testBit (m + 13) = (dbl k).testBit m := by
  have h := (Bool.and_eq_true _ _ ▸ List.all_eq_true.mp certificate.2.1 k (List.mem_range.mpr hk)).1
  rw [dblCheck, Nat.force_eq, Nat.force_eq, Nat.beq_eq] at h
  have hbit := congrArg (fun n ↦ n.testBit m) h
  simp only [Nat.land_eq, Nat.xor_eq, Nat.shiftRight_eq', Nat.testBit_and, Nat.testBit_xor,
    Nat.testBit_shiftRight, Nat.zero_testBit, (testBit_posMask m).mpr ⟨hm, hm'⟩,
    Bool.and_true, bne_eq_false_iff_eq] at hbit
  rw [Nat.add_comm, hbit]

/-- The bits of the mask of the positions adjacent to a position are bits of the mask of its
cycle. -/
private theorem testBit_nbr (p m : ℕ) :
    (nbr p).testBit m = (dbl (p / 13)).testBit (13 - p % 13 + m) := by
  rw [nbr, Nat.force_eq, Nat.force_eq, Nat.force_eq, Nat.shiftRight_eq', Nat.testBit_shiftRight]

/-- A step along the cycles preserves adjacency of positions. -/
private theorem testBit_nbr_rotN_one {p q : ℕ} (hp : p < 3510) (hq : q < 3510) :
    (nbr (rotN 1 p)).testBit (sp (rotN 1 q)) = (nbr p).testBit (sp q) := by
  rw [testBit_nbr, testBit_nbr, rotN_div 1 p]
  simp only [rotN_eq, sp_eq]
  generalize hA : 13 - (13 * (p / 13) + (p % 13 + 1) % 13) % 13 +
    (13 * (q / 13) + (q % 13 + 1) % 13 + 13 * ((13 * (q / 13) + (q % 13 + 1) % 13) / 13)) = A
  generalize hB : 13 - p % 13 + (q + 13 * (q / 13)) = B
  -- the two indices are equal, or they are the two bits that stand for one position
  obtain rfl | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ :
      A = B ∨ (A = B + 13 ∧ B < 7020 ∧ B % 26 < 13) ∨ (B = A + 13 ∧ A < 7020 ∧ A % 26 < 13) := by
    omega
  · rfl
  · exact testBit_dbl_add (by omega) h1 h2
  · exact (testBit_dbl_add (by omega) h1 h2).symm

/-- The graph on the `3510` points that the model preserves: the point `x` is adjacent to the
points whose positions are named by the mask of the position of `x`. -/
private noncomputable def adj (x y : Fin 3510) : Bool :=
  (nbr (lab x)).testBit (sp (lab y))

/-- The generator `a` preserves the graph. -/
private theorem adj_a (x y : Fin 3510) : adj (a x) (a y) = adj x y := by
  rw [adj, adj, (labCheck_apply x).2.2, (labCheck_apply y).2.2]
  exact testBit_nbr_rotN_one (labCheck_apply x).2.1 (labCheck_apply y).2.1

/-- The generator `b` maps adjacent points to adjacent points. -/
private theorem adj_b_of_adj {x y : Fin 3510} (h : adj x y = true) : adj (b x) (b y) = true := by
  rw [adj, testBit_nbr, testBit_dbl] at h
  obtain ⟨n, hn, he⟩ := h
  have hc := (certificate_apply ⟨lab x, (labCheck_apply x).2.1⟩).2.2.1
  rw [rowCheck] at hc
  simp only [Nat.force_eq] at hc
  rw [Nat.beq_land_one_shiftRight_zero, Bool.not_not, Nat.testBit_rec_land] at hc
  have hbit := hc.2 n hn
  rw [Nat.shiftRight_eq', Nat.testBit_shiftRight, Nat.add_zero, Nat.add_eq] at hbit
  have hs := step_sp (labCheck_apply y).2.1
  rw [adj, lab_b, lab_b, ← hs.1]
  rcases he with he | he
  · -- the entry `n` of the row, moved by the place of `x` on its cycle, is the index of the
    -- copy thirteen places higher of the bit of the position of `y`
    have hidx : Nat.readField 13 (row (lab x / 13)) n + lab x % 13 = sp (lab y) + 13 := by omega
    rw [hidx, hs.2, ← hs.1] at hbit
    exact hbit
  · -- the entry `n` of the row, moved by the place of `x` on its cycle, is the index of the bit
    -- of the position of `y`
    have hidx : Nat.readField 13 (row (lab x / 13)) n + lab x % 13 = sp (lab y) := by omega
    rw [hidx] at hbit
    exact hbit

/-- The generator `b` permutes finitely many points, so it preserves a graph that it maps into
itself. -/
private theorem adj_b (x y : Fin 3510) : adj (b x) (b y) = adj x y :=
  Bool.eq_iff_iff.mpr (b.rel_apply_iff_of_imp (R := fun x y ↦ adj x y = true)
    (fun _ _ h ↦ adj_b_of_adj h) x y)

/-- The model preserves the graph. -/
private theorem adj_apply {g : Equiv.Perm (Fin 3510)} (hg : g ∈ Fi22) (x y : Fin 3510) :
    adj (g x) (g y) = adj x y := by
  rw [Fi22_def] at hg
  simpa only [Prod.smul_mk, Equiv.Perm.smul_def] using
    TauCeti.apply_eq_of_mem_closure (f := fun p : Fin 3510 × Fin 3510 ↦ adj p.1 p.2)
      (by rintro _ (rfl | rfl) ⟨x, y⟩ <;>
        simp only [Prod.smul_mk, Equiv.Perm.smul_def, adj_a, adj_b]) hg (x, y)

/-! ### The invariant of the cycles -/

/-- The bits of the conjunction of `posMask` and the masks of the positions that follow `p` after
the numbers of steps in `S`. -/
private theorem testBit_foldr_nbr (p : ℕ) (S : List ℕ) (m : ℕ) :
    (S.foldr (fun s acc ↦ Nat.land (nbr (rotN s p)) acc) posMask).testBit m = true ↔
      posMask.testBit m = true ∧ ∀ s ∈ S, (nbr (rotN s p)).testBit m = true := by
  induction S with
  | nil => simp
  | cons s S ih =>
    rw [List.foldr_cons, Nat.land_eq, Nat.testBit_and, Bool.and_eq_true, ih, List.forall_mem_cons]
    exact and_left_comm

/-- The check `joined` holds for the position of the point `x` and the list `S` exactly when the
images of `x` under the powers `a ^ s` with `s` in `S` have a common neighbour. -/
private theorem joined_iff (x : Fin 3510) (S : List ℕ) :
    joined (lab x) S = true ↔ ∃ w : Fin 3510, ∀ s ∈ S, adj ((a ^ s) x) w = true := by
  rw [joined, Bool.not_eq_true', ← Bool.not_eq_true, Nat.beq_eq, ← ne_eq,
    Nat.ne_zero_iff_exists_testBit]
  simp only [testBit_foldr_nbr, testBit_posMask]
  constructor
  · rintro ⟨m, ⟨hm, hm'⟩, h⟩
    have hq : 13 * (m / 26) + m % 26 < 3510 := by omega
    refine ⟨⟨pt _, (ptCheck_apply hq).2⟩, fun s hs ↦ ?_⟩
    rw [adj, lab_pow, (ptCheck_apply hq).1, sp_mul_div_add_mod hm']
    exact h s hs
  · rintro ⟨w, h⟩
    have hw := (labCheck_apply w).2.1
    refine ⟨sp (lab w), ⟨by rw [sp_eq]; omega, by rw [sp_eq]; omega⟩, fun s hs ↦ ?_⟩
    rw [← lab_pow]
    exact h s hs

/-- An element of the model that commutes with `a` preserves the truth values that make up the
invariant of the cycles. -/
private theorem joined_apply {g : Equiv.Perm (Fin 3510)} (hg : g ∈ Fi22) (hc : Commute g a)
    (x : Fin 3510) (S : List ℕ) : joined (lab (g x)) S = joined (lab x) S := by
  have hgc (s : ℕ) (w : Fin 3510) : (a ^ s) (g w) = g ((a ^ s) w) := by
    rw [← Equiv.Perm.mul_apply, ← (hc.pow_right s).eq, Equiv.Perm.mul_apply]
  rw [Bool.eq_iff_iff, joined_iff, joined_iff]
  refine ⟨fun ⟨w, h⟩ ↦ ⟨g.symm w, fun s hs ↦ ?_⟩, fun ⟨w, h⟩ ↦ ⟨g w, fun s hs ↦ ?_⟩⟩
  · rw [← adj_apply hg, Equiv.apply_symm_apply, ← hgc]
    exact h s hs
  · rw [hgc, adj_apply hg]
    exact h s hs

/-- The truth values that make up the invariant are the same for the points of a cycle. -/
private theorem joined_mul_div (x : Fin 3510) (S : List ℕ) :
    joined (13 * (lab x / 13)) S = joined (lab x) S := by
  rw [← joined_apply (pow_mem a_mem (13 - lab x % 13)) (Commute.pow_left (Commute.refl a) _) x S,
    lab_pow, rotN_eq]
  congr 2
  omega

/-- An element of the model that commutes with `a` preserves the invariant of the cycles of the
points. -/
private theorem key_apply {g : Equiv.Perm (Fin 3510)} (hg : g ∈ Fi22) (hc : Commute g a)
    (y : Fin 3510) : key (lab (g y) / 13) = key (lab y / 13) := by
  rw [key, key, Nat.force_eq, Nat.force_eq, funext (joined_mul_div (g y)),
    funext (joined_mul_div y), funext (joined_apply hg hc y)]

/-- Fewer than `13 ^ 2` points lie on cycles with the same invariant as the cycle of a given
point: a point is determined by its position, and fewer than `13` cycles have that invariant. -/
private theorem ncard_setOf_key_eq_lt (z : Fin 3510) :
    {x : Fin 3510 | key (lab x / 13) = key (lab z / 13)}.ncard < 13 ^ 2 := by
  have hz := (labCheck_apply z).2.1
  have hk := (Bool.and_eq_true _ _ ▸ List.all_eq_true.mp certificate.2.1 (lab z / 13)
    (List.mem_range.mpr (by omega))).2
  have hc := List.all_eq_true.mp certificate.2.2.1 (key (lab z / 13))
    (List.mem_range.mpr (Nat.blt_eq.mp hk))
  rw [Nat.blt_eq, Nat.count_eq_card_filter_range] at hc
  have hle := Set.ncard_le_ncard_of_injOn (fun x : Fin 3510 ↦ (lab x / 13, lab x % 13))
    (s := {x : Fin 3510 | key (lab x / 13) = key (lab z / 13)})
    (t := ↑(((Finset.range 270).filter fun k ↦ key k = key (lab z / 13)) ×ˢ Finset.range 13))
    (fun x hx ↦ by
      have hx' := (labCheck_apply x).2.1
      simp only [Finset.coe_product, Finset.coe_filter, Finset.mem_range, Finset.coe_range,
        Set.mem_prod, Set.mem_ofPred_eq, Set.mem_Iio]
      exact ⟨⟨by omega, hx⟩, by omega⟩)
    (fun x _ y _ h ↦ by
      simp only [Prod.mk.injEq] at h
      have hl : lab x = lab y := by omega
      exact Fin.ext (by rw [← (labCheck_apply x).1, hl, (labCheck_apply y).1]))
    (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset, Finset.card_product, Finset.card_range] at hle
  omega

/-! ### The chains -/

/-- The relation that joins two orbits of `a`: the orbit of `z` contains a point adjacent to `y`
and a point not adjacent to `y`. -/
private def Linked (y z : Fin 3510) : Prop :=
  (∃ i : ℕ, adj (a ^ i • z) y = true) ∧ ∃ i : ℕ, ¬ adj (a ^ i • z) y = true

/-- The bits of the mask of the position of `z` at the cycle of `y` are the adjacencies of the
points of the orbit of `z` under `a` with `y`. -/
private theorem exists_adj_pow_smul_eq (y z : Fin 3510) {j : ℕ} (hj : j < 13) :
    ∃ i : ℕ, adj (a ^ i • z) y = (nbr (lab z)).testBit (13 * (2 * (lab y / 13)) + j) := by
  obtain ⟨t, ht, hjt⟩ : ∃ t ≤ 13, (lab y % 13 + t) % 13 = j :=
    ⟨(j + 13 - lab y % 13) % 13, by omega, by omega⟩
  have h13 : a ^ t * a ^ (13 - t) = 1 := by
    rw [← pow_add, Nat.add_sub_cancel' ht, ← orderOf_a, pow_orderOf_eq_one]
  refine ⟨13 - t, ?_⟩
  rw [Equiv.Perm.smul_def, ← adj_apply (pow_mem a_mem t) ((a ^ (13 - t)) z) y,
    ← Equiv.Perm.mul_apply, h13, Equiv.Perm.one_apply, adj, lab_pow]
  congr 1
  rw [sp_eq, rotN_eq]
  omega

/-- If the neighbours of `z` include some, and not all, of the points of the orbit of `y`, then
the orbit of `z` contains a point adjacent to `y` and a point not adjacent to `y`. -/
private theorem linked_of_mixed {y z : Fin 3510} {m n : ℕ} (hm : (y : ℕ) = m) (hn : (z : ℕ) = n)
    (h : mixed (lab n) (lab m / 13) = true) : Linked y z := by
  subst hm hn
  rw [mixed, Nat.force_eq, Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true',
    ← Bool.not_eq_true, ← Bool.not_eq_true, Nat.beq_eq, Nat.beq_eq, Nat.readField_eq_bitField,
    Nat.readField_eq_bitField, ← ne_eq, ← ne_eq, Nat.ne_zero_iff_exists_testBit,
    Nat.ne_zero_iff_exists_testBit] at h
  obtain ⟨⟨j, hj⟩, j', hj'⟩ := h
  rw [Nat.testBit_bitField, Bool.and_eq_true, decide_eq_true_eq] at hj hj'
  constructor
  · obtain ⟨i, hi⟩ := exists_adj_pow_smul_eq y z hj.1
    exact ⟨i, hi.trans hj.2⟩
  · obtain ⟨i, hi⟩ := exists_adj_pow_smul_eq y z hj'.1
    have hy := (labCheck_apply y).2.1
    have hpos := (testBit_posMask (13 * (2 * (lab y / 13)) + j')).mpr ⟨by omega, by omega⟩
    have hbit := hj'.2
    rw [Nat.xor_eq, Nat.testBit_xor, hpos, Bool.xor_true, Bool.not_eq_true'] at hbit
    exact ⟨i, by rw [hi, hbit]; exact Bool.false_ne_true⟩

/-- Every point is joined to the point `0` by a chain of at most two linked points. -/
private theorem reflTransGen_linked (z : Fin 3510) : Relation.ReflTransGen Linked 0 z := by
  have h1 : ((1 : Fin 3510) : ℕ) = 1 := by simp
  rcases (certificate_apply z).2.2.2 with h | h
  · exact Relation.ReflTransGen.single (linked_of_mixed (Fin.val_zero 3510) rfl h)
  · exact (Relation.ReflTransGen.single
      (linked_of_mixed (Fin.val_zero 3510) h1 certificate.2.2.2)).tail (linked_of_mixed h1 rfl h)

/-! ### The subgroup of order thirteen -/

/-- An element of the model of `Fi₂₂` whose order is a power of `13` and that commutes with the
generator `a`, an element of order `13`, is a power of `a`. -/
theorem mem_zpowers_a_of_commute {g : Equiv.Perm (Fin 3510)} (hg : g ∈ Fi22)
    (hc : Commute g a) {n : ℕ} (hn : g ^ 13 ^ n = 1) : g ∈ Subgroup.zpowers a := by
  have hp : Nat.Prime 13 := by decide
  have ha : a ^ 13 = 1 := orderOf_a ▸ pow_orderOf_eq_one a
  refine hc.mem_zpowers_of_reflTransGen hp ha (R := fun x y ↦ adj x y = true)
    (fun x y ↦ by rw [Equiv.Perm.smul_def, Equiv.Perm.smul_def, adj_apply hg])
    (fun x y ↦ by rw [Equiv.Perm.smul_def, Equiv.Perm.smul_def, adj_apply a_mem])
    (fun z ↦ ?_) reflTransGen_linked
  exact hc.exists_smul_eq_pow_smul_of_ncard_lt hp hn ha
    (T := {x : Fin 3510 | key (lab x / 13) = key (lab z / 13)})
    (Set.toFinite _) (fun x hx ↦ (key_apply hg hc x).trans hx)
    (fun x hx ↦ (key_apply a_mem (Commute.refl _) x).trans hx)
    (ncard_setOf_key_eq_lt z) rfl (a_apply_ne z)

end Fi22

/-- The square of `13` does not divide the order of the permutation model of the Fischer group
`Fi₂₂`. -/
theorem not_thirteen_sq_dvd_natCard_Fi22 : ¬ 13 ^ 2 ∣ Nat.card Fi22 := by
  have : Fact (Nat.Prime 13) := ⟨by decide⟩
  have hc : orderOf (⟨Fi22.a, Fi22.a_mem⟩ : Fi22) = 13 := by
    rw [Subgroup.orderOf_mk, Fi22.orderOf_a]
  refine not_sq_dvd_natCard_of_forall_commute_mem_zpowers hc fun g hg hg2 ↦ ?_
  have hg2' : (g : Equiv.Perm (Fin 3510)) ^ 13 ^ 2 = 1 := by
    rw [← Subgroup.coe_pow, hg2, Subgroup.coe_one]
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp
    (Fi22.mem_zpowers_a_of_commute g.property (hg.map Fi22.subtype) hg2')
  exact Subgroup.mem_zpowers_iff.mpr ⟨k, Subtype.ext (by rw [Subgroup.coe_zpow]; exact hk)⟩

/-- The Sylow `13`-subgroups of the permutation model of the Fischer group `Fi₂₂` have order
`13`. -/
theorem natCard_eq_thirteen_of_sylow_Fi22 (P : Sylow 13 Fi22) : Nat.card P = 13 :=
  have : Fact (Nat.Prime 13) := ⟨by decide⟩
  P.card_eq_of_dvd_of_not_sq_dvd
    (Fi22.orderOf_a ▸ Subgroup.orderOf_dvd_natCard Fi22 Fi22.a_mem)
    not_thirteen_sq_dvd_natCard_Fi22

end TauCeti.Sporadic
