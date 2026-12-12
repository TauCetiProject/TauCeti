/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SpecificGroups.Sporadic.Janko.Three.Basic
import TauCeti.Data.Nat.BitField
import TauCeti.Data.Nat.Bitwise
import TauCeti.Data.Set.Card
import TauCeti.GroupTheory.GroupAction.Closure
import TauCeti.GroupTheory.GroupAction.CommutePrimeOrder
import TauCeti.GroupTheory.Sylow.Basic

/-!
# The Sylow `19`-subgroups of the permutation model of the third Janko group

The square of `19` does not divide the order of the permutation model `TauCeti.Sporadic.J3` of
the third Janko group `J₃` on `6156` points (`TauCeti.Sporadic.not_nineteen_sq_dvd_natCard_J3`).
Since `J3.a * J3.b` has order `19`, the Sylow `19`-subgroups of the model have order `19`
(`TauCeti.Sporadic.card_sylow_J3`). The order of the model is not used, and is not determined
here. Instead, an element of the model whose order is a power of `19` and that commutes with
`J3.a * J3.b` is a power of `J3.a * J3.b`
(`TauCeti.Sporadic.J3.mem_zpowers_a_mul_b_of_commute`), and a subgroup of order `19 ^ 2` that
contains `J3.a * J3.b` would be commutative
(`TauCeti.not_sq_dvd_natCard_of_forall_commute_mem_zpowers`).

That the square of a prime `p` dividing the degree does not divide the order is the condition on
the order of a group in the simplicity criterion
`TauCeti.isSimpleGroup_of_normalClosure_eq_top_of_prime_dvd_card`; here `6156 = 19 * 324`.

## The proof

Write `c` for `J3.a * J3.b`, which fixes no point, and let `h` be an element of the model whose
order is a power of `19` and that commutes with `c`. The model preserves a graph on the `6156`
points, in which the neighbours of a point are listed in a row of `85` entries.

* For a point `y` and `i = 1, 2, 3, 4, 6, 7`, whether `y` and its image under `c ^ i` have a
  common neighbour does not change when `h` or `c` is applied to `y`. Fewer than `19 ^ 2` points
  share the six truth values of a given point, so `h` maps every orbit of `c` to itself
  (`Commute.exists_smul_eq_pow_smul_of_ncard_lt`).
* If the orbit of a point `z` under `c` contains a neighbour of a point `y` and a point that is
  not a neighbour of `y`, then `h` moves `y` and `z` along their orbits by the same power of `c`
  (`Commute.smul_eq_pow_smul_of_rel`). Chains of such pairs join the point `0` to every point, so
  `h` acts as a single power of `c`, and is that power
  (`Commute.mem_zpowers_of_reflTransGen`).

## The certificate

The graph is recorded by the `85` neighbours of the point `0` and by a tree on the points whose
edges lead from a point to its image under `J3.a` or `J3.b`: the neighbours of a point are the
images of the neighbours of the point `0` along the path of the tree. The kernel computes them
for every point and checks, by `decide +kernel`, that `J3.a` and `J3.b` map neighbours of a point
to neighbours of its image, that `c` fixes no point, that fewer than `19 ^ 2` points share six
truth values, and that the pairs above with `z` itself adjacent to `y` and the image of `z` under
`c` not adjacent to `y` reach every point from the point `0` in three rounds.

The neighbours of the point `0` and the tree were found by a computer search. They are private
computation data: only the kernel-checked facts enter the proofs, so nothing depends on how they
were found.

## Main declarations

* `TauCeti.Sporadic.J3.mem_zpowers_a_mul_b_of_commute`: an element of the model of `19`-power
  order that commutes with `J3.a * J3.b` is a power of `J3.a * J3.b`.
* `TauCeti.Sporadic.not_nineteen_sq_dvd_natCard_J3`: the square of `19` does not divide the order
  of the model.
* `TauCeti.Sporadic.card_sylow_J3`: the Sylow `19`-subgroups of the model have order `19`.
-/

public section

namespace TauCeti.Sporadic

namespace J3

/-! ### The data -/

/-- The row of the point `0`: the `85` points adjacent to it, as fields of width `13`. -/
private noncomputable def rowZero : ℕ :=
  Nat.ofDigits (2 ^ 368)
    [0x73579a94cba64b2ec9754b905a32c29564a9e4fd270936092a4412098f446f236d17a8b2435218e0b8008c02e00f,
     0xa4718360dab6d38695330d91cc306082f8d78cbc0529a86936a9ad4afa4f122c8fb45f2134ff47e33d51da8ece6f,
     0x7feb665aeed2d65ab1f57febf1570ab753d6955464a014fe678b2fb8ffc59628f13988ec4061cf0dd862c101f94f,
     0x00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001]

/-- A tree on the points, rooted at the point `0`, each of whose edges leads from a point to its
image under the generator `a` or `b`. Field `x` of width `7` is `2 * (n + 1) + t`, where `n` is
the number of edges from the point `0` to the point `x` and the last of them, when `x ≠ 0`, is an
edge of the generator `a` if `t = 0` and of the generator `b` if `t = 1`. -/
private noncomputable def treeTable : ℕ :=
  Nat.ofDigits (2 ^ 368)
    [0x272b9b3974bd9c260a992a5e81aba48bda366aad8a868c19b07091bc076b9cb562ddd345ced7b57ad16b660e9c82,
     0xb76eb5b9d5cc91b56a698be76a1daf662d83d78ddbad50dddb866d1a2b70d54b56ecdbb074d9b321ab543b6aa91b,
     0x93a3cbdc367ae56b566f542572b9caf7e7542754bdc856acd63160bd41f4ca942868f4f1f70fdc163e8954160ede,
     0xd0b86ad5aab56bdb2c48edaa368c9cbd7f0d8ae44f5d2556e5eb5581dac078edab280d9bb26eedd1982bdaa274e5,
     0x05eb26098d3356f5bb76f057b556d9e3d5cb96ba5edd6a6643d6bd7abcfa43d15abb4ce4d3f7aa60b77c4de2a44c,
     0xabddba6a9d51f74f4e3a5ced835626972c7ec1da348bdaa956add304ebd6324c8daae44cdc27808df2e5ec15ab65,
     0x56915a668ed43f6abda314e51c3270bd8a95af1ab948bd5bb6ef5c385495d37729dc9e628daa54ad5c2642e58394,
     0x576b992c66f992f62d9f3366c1d255aa61b56ec57b072cde3656b9b3d64f5e2a86c5ab380b9e3586dcda862adbb5,
     0x3828e9d346aecbb57eb992b70cd9358065b295c29cb356bdb3862c193a5ac5b2e729dda972b12974acd93a54b1c2,
     0xe337aa9ab654a9bb9769c9b170dd72f60d1abf7ac1d3d3ae0ec684c5a2964d16ab7cd9d396eb9db65d05eab7cb9e,
     0x163f2afd43276914b23af583c68d992770c59316ec57b65cfd63b7af993b6aedaae670613d54adbb974e98b55ac1,
     0xed4355d0172c5699ea332cdab37ec98b96cdd8373685a8e4ee19bd58ad2b87295cbb7ec1a4268a59b05cb5f3546b,
     0x89d8b366cd6335ce5dad6295e9b78c15b766aa1b368dd89970a14c24b04cb644854b166b9aaf74ad82d76b15154e,
     0x7cad9b45ced3345295a367ea5ab46a79d3f54c9fbb64ad9b960d9fbb5e9e03286d17b152e5faf4d019b27899a2f5,
     0xd288cd9c62d9db156c99b5689d6334ee1c2030e1c2754b1e4054d9a37728542e66f8d323edd9305addc3f74859b3,
     0xa16ab1ab770e8e2a64b5a9e60e483b5ea9bb07ccdbbb6ca57965a9172b78f5cbd525d3b576ddab166396b772dd9a,
     0xaa474add2944b5bb056e16bf6ed15315cc5e2e3cb5a2e7a7df3a5ab5ead58d5b325ac1ba958c5f3b6ce97b47ae59,
     0xd8b546d58b77adde3a74cddb938ddc2f6aad4af42dd8c178d59b56cccc895cd99234c6d2bb60c9920529991f5aad,
     0xc5dad62c54af6095ebc66b1da84ef09315ec5cb06addebe4ccdb9a6e9d7b96ab5aba56d9b3a54761276cddb2e66d,
     0xac9b2b6ed59ad5e9ce2f54bdd3f6cdde2d687d8356b05c316edd82a76adf2d4e94db14ea9e3146821bd7275d2d64,
     0x66857ba68cd9aa76b1ab266d9b2a427d6b860c609576ddb1e44c5dbe78f173d7ae98b962f53376aedab15ccda2c5,
     0x93cf9dad58d15336eedcb80cd9cba52c583b5e9dab17ee18af58ad7ba62e15bf50d98ad7cf14266cf18327ee1c2f,
     0xb06eb922a54e22ba6abce1850ecd3170b15a66cddda16ef59276ec91b070c192e5c80f3b5cada1d5ca983d74b47b,
     0x4b562dde2466dd4af66d993b68a51bd72b973254e1f287cb95b462a1fbb56bda2574d1cb76ee55ad62a20ad5ee55,
     0xd6aa66c10b34cc493662a19b760cd52878cddb682edab95a918b776d5c376ea55bb6cbddb672a1bb65acc8ad6ee9,
     0xd17b05cf11b36c8df2662c55b766d97b458f183a6ab5e355acd62f6505ea864d97b45cdd52778e5d3684fd3b46ea,
     0xead8ba56dd8b26cd50256aedaa52299eb74ed18b24ec5baa6eddbaf649dab45f059b068c203376b9ab842b5b3e46,
     0x4c998bf70a19af62bdbbc72dd8b664ee1b152ddfb072bd8376cc193750e913863055a35ac5ab27ee9a2f58edaa65,
     0x35eb19375af993c30c9c3c726dbaa7d0909e0e95d2b6ec14346b0d8324ab8eb980d20b968ad82d78f96396a8d9bc,
     0xb666f0f3c5cada2d68f4db4770d9a752b1bb96cd8bbc76e882064b97b964dddb572c993858b1fbb6ed9ab73cd92b,
     0xc3176e9a3c509562c50ee1ae5a9d9ba3ce59317a517346c8d83942b52b362d1eb360cd63782419314addd1766d99,
     0x983e68a1aa966e99b348c99323eb60234eaceaf50b583952ad5b94c95caf74c5bb47091e3564557b66a6d4392aa9,
     0x61bc142a56ba44c503476c98ae68e14ba66d5dba4cdd7b35ea5a2b6a6dbb554d19355ac91ad30bdab360d592080a,
     0xec1e3c68a56b660e1b3966a9fb554f57bd645db2b76f9db976f1b3770a5a2f58edb3540d99bc7ad4eaa3891fb976,
     0x685103958f9db35ae982e6ae9c3e6c798b85ab1b2d68d573c7ad5ca8487de2e7cc4ca27ebd43376e0f2a66d1cbb7,
     0x56ad5cad72958397ab1eb65ea1b997cad6ba6ad1e2e72dd83178d599c6c9603c80a4f3976d1b336cedba170c88a1,
     0x2e76eddba66d9dbc58b8f2b80b54b45ce123170add3b7ecdd3354a98a97d05a3d66b55bb7aad83424b4a9c72cdab,
     0x6a35c9d12f5ae5a2d72b582e5a6daaf72c97b466c95b762c5f3972e58ac52ed430668180b40bdc2c68e953662dde,
     0x9ab162e8ab864e5a32628cab564e482a58bdf2e82bd3ab6ea912d42ed62c5ed95ba5abdc2962b19b746e1eb55ebd,
     0xcd3b242adfb356c9d3b70b1f2f5ee4c2f6cb56b762d16115add7af3ec4f3866c21bc74eddbd73057bb58ddc3368b,
     0x6ad5bb54c572d7acda1656ddeb85c9dbc356e5e316cc4c985499db874a183e66d5ab478f1a2e6cfdeaf3ed53b97c,
     0x5add8356acdcbd5c4dc2686d9abf3acdfbd62f56b75ee54b462994bd64c91b56cb51316ed1f2c5ad10af7c795348,
     0x736b1c9d52cd3313ec0eae84ce03a72cddb372ad7bf668d6b532a9bb670d21aa790dd1768c5fb774d972d71091b5,
     0xae4ccdcb362e59b47ebd9b174cd8b262e15355ae18356eb9fab589d59f5cda0bc7a59aaf68b1bbd76c9bb152adb3,
     0x73d53061b54af19af42cd9bb6eed83d5a7dc3814adcb86ee4c3c68e5ec064ed8b76efdca370a192f60c9aae54c12,
     0x98247295637710db2970cde3660e97ba56ed8a4470164222bdcb45a95c3d76eda2e5aed79742fd7b06cdd2ab76b9,
     0xf614386d512e6ac10bb54ad2af6f05e3764fde307aa89ad770163376a5cb052c9ca576a573176a5d9c6cf4e385cd,
     0x2e5d193ec14b266e16315908ea16a75ca572e16b252e1fb03eb9eb666bdf3d6ed5cba76d58385cedaae68e8fa44c,
     0x50d5c3750da12f58a1b3810fda3076e5cb87b0d5b664d18a768719264cd59bb58d15b760cd1b064e9bac5cd58257,
     0x450bd5b874f513b6ef583774d173a6abdbb218a21b764c56ad6289c29730562a78fd13970cda2e52bd6b362f58b2,
     0xad6abdab85ee9c3b6c8d7b25ae18b76af17b134bdbb662edcb476b59b73add8b06ace0365ecd33360bd73166d15b,
     0x69e60e98bf67052be5c597c072b1ea766dd5b572c952170c15b966a9b346ed57b476d59ba48e1a1e4ab12303aa5b,
     0x1bb970e1b2058ccfbb76e1db15ed5eb374e9ab45ce92b44ee4d2452e5b2b7aadd1d7cd96a174ed7b06af943b6add,
     0xcd9207edda285ce55b87f0e1bb82cd8ac76f5c2f60eddaf1acdc976ee54b3748ddbf62ed32283059be62d9fa25c1,
     0x8fd8ae88addb76cb9dad46fdebd72ddb9c56d9db350bd62f52959bd6cbd72956f59314cb99ad609543c6aacdb25a,
     0x4ad1a3052c982d66e56a97eb15c14cc0b296f1dcbe569903942d1fa66ae5c3e66c553e46d9d3d6ac5ebd54ad2aa6,
     0x94eb1b2c76e98b66cf1fba50d963a60c9b2f72cd72d66f5c3258b57ac62b5c1672b5fb17e7d9b66b05bbc6eaddb8,
     0xb940b19b45ed57b382e5abe3ce9baf7ef1f3f6ca59b5529d03d74e99b83cc5ea756c5a9d66b152e5ead7bd60f4f3,
     0xeb26b05e3d7ea19423add9bc56a583b6e89bb97e95bb76ed993d5e95eb54ecd72e68d1c19569d0b672c58aa7aedc,
     0x53a880b5eb06ce592956bd6b062e60af6255c276ec5ea950c9da736f9a36487d33962e54a560d16b35855c3c6898,
     0xc9a296b0d6b246918365abd92e6e65c2866e53ae48c5eae3ad60b170e5c2f56ddd315ee162d66cd1264cb1634562,
     0xad9bbb729dc2854e551b4afd53b6ec58b87addeb56af17b86cf103c5abdc2172c983278f5cb736ad8c348c1daa48,
     0x5eb9ab372b192474de03d88bd6bc52e9c937aad13d6ad16b964d923176d9e2a54b192876e109d6ec8f305acd6a46,
     0xf70c19b166c59c1769dbb964e953f60e53af46e5aa77691ea862ad9397251cb45ab1d3772d18b74261c1f7a55b37,
     0xad6ae9c3a70b56a354bd83348f58396ceddc06ca902a5aa5b3a7ac1d2652a59b482fd7af74edd3250817b360f90a,
     0xb9e76e4ba464e9b2862c5ca33eede3042c5bc35ec5a375ae5b3d76d8d33507d7bb64d5bbc4699b3d6ac9d3264951,
     0x9a3648c60334acdebe44c99ac34a5fb07acd4bb38cd2336ce1eb76aad84054f15b978e5a3460d5bb57cbda335261,
     0xed6316ad1ea776dd8a652d9b9f70a51bd5cb15ab83115b17aed23c7269d91649d8b166e163f5ee59c17ab57366ed,
     0xa859a06ae16296eee02a72da04152b9d8d78bde2e4689abe50e1bab64ad5317cc1cba56bdf9b6b0d93b3ac5c2876,
     0x70c1eae5ad19354cf98b14ad1d4062d5b3752f9d2d7edcfaf5cbdabc56a9db95ec57c07f05abf6cfdc2e58e10ad4,
     0x55ee5ab16eddfb25ec1aa662bd6b3468153256f5b2d52c16c56ec993b76e10aa78d97b86d1573170e1e3764b53aa,
     0xb17ceddb866d1f2866bd6bf52859b95ef93b24905baa6cb5caf80fdabc6ebdbb560cdbbf72b57b95ed9a3556e5cb,
     0x8b5730563b6cc1b3a66e1b3c46dd62c56ddebf6cc96af3cbd8b06e819325addcaf6ae58bf52e9eb07ae5a2c6cb92,
     0x9c2b7aa54a86059ab57889c3446dd43d3ee95ba6ed9d31709d7a9643563970d5eae48fd7347add8bf62dd8365cbd,
     0xf1b3b4ea9ea5670583370f99315ae992866d61b87af5f346cddbb86cd13b7749169b72f1ba570c5c2d3eb1ac066d,
     0x0f90b550d58a84edde395e7d6be5871caf7aed3bb5ea5bb568ba2ae6cadc2e72d9c3b3cc57272cd9e3352d9dac68,
     0x42c1b225271fb16ce5bbc7ed90b458c1e2f7aad82540e991852c19af68bd7a7489d3316ee17397a956b55d15d355,
     0xb64c9cae50bddbd5cd58a868ed7ad76e5d2f54ad9b362b492a58c91af6cc57ba72c593150a5cbe50a98bb6ce9dab,
     0x3f4eddbbb5eccfb376819b562d15b466ed6ba5ee14b46a7d8197eb1c325efd02d6ac5c3966d5a3b70e503b6cd1d3,
     0x13266c5eb272bda3370b58b860b59b56e51db76ef9c1c6ae18aa6ab533c74bc8be80bdb3b78c1a275ec57b27afd6,
     0x9a3e68fd8c34a51eaa76d14af4ee1eb1628d22968a1a3a76f53295671b336ca5c375eaddb468edca282ddfb858e1,
     0xd523a54c5cb74e497bf6cb963556e599068b999b7acd6b464b603356d99b274b1daa74c5a3388b1e2b5a7583966a,
     0xd056b050b18bd76b1c374f018b566dccc044cd63557058416cd19b848c5d3374819ae82c1ab662dd6297ca97c350,
     0x48b9f345ce98b76aa1b8c7289b34729ce335cfe0b234e98b95709e364cb5cb05ab18af78b95c162c60b26cadcb37,
     0x66aecbbe66fd8315a816356ab8db184f5c3956c1da770ad83378d5ab176b1cbe5c95ebe691152964bd3ae6e98fbb,
     0xb45ae56aa3ad143174b1cbb66dd9bd7ad8e3468c5ab17edd7387addeb9710592a52bd8b656c9ab95499bc180ee13,
     0xaa262c10ae64b57367ab5e9c52c1bb06109fbe6af983d70b59bb7685e9a4e9dca37efdbba6d094b368c5ba3609dd,
     0x9b3d60a55bd5efdcb66ee1d3846b5c367eb18365e6d6b680b9d2f58edbaa1eb1a3d78e9d32744dbbd72bd3b64af5,
     0xed33060c19b464a5cb170dd53b74a5d3760c563c64b5abd60dd03c6af16b448dd6b66aa1cb87ad56bf5cc5d2f4ad,
     0x4d59b15cd97af6ed51334cd58af66e562276d5d433ccd8ba7aca0a35ec5bb170c1ab772899b56ef56b56711cb170,
     0x3eaddb33ac15456271b2c7ab5ca970f5db062f9ba264fd9b172ada332f014b36ed563548b56b26aad4b172e5eb36,
     0x762cdbb53ec53b64904f3d52cd9bb70bdc3164c5d246ad523a76d13356d053b35ac519a26b16b542d994054d1cbf,
     0xb67ccde2854d1fb470b5f355cbcc3672b1b3570b1bb05aa98b068dd9b96ad973b64d602e7eb5ab550b14a458c5b3,
     0x5c174ce1a754e9f355f0ddb562b183e3ea4db372912b576e93bb5ed5fb168b9daf78bd8b15ad53a27ef14b756e4e,
     0x9fb47685cb76ad9f374ccdbc0406dbab66c9db642e562952c9ab666f5ab464d16ac62b9ba676d1c296ef1d3a86e5,
     0xdd43f70eda3966e57b573057be66c0fa35c8de2368ed7306ad59427cd5aaf56c9ea470d562d64e1b2568a552d6ad,
     0x0d97af62b5bbd4ac912d78ed8b45add93c62bd81d4ed51356ec93ae569dcb07061aa566d56a36ac1bc06ebdcb958,
     0x3ce57a75ed5e8b5edd5b662c95b08095c346ed5eb15501aac4e8da3318ad8a93eadd1850d592858d5a397e959a68,
     0xe6301b9c70b92bc6ed14a06aa0b3e66d99b076b8eb868991b98a8553332c972e68cd43d6e61ab456997326cd993f,
     0x3256cd02582b55af72a99b278bdda76ed9b395cfdab752bdead7291db35c816b76aadea22ebcd3a5ee5cb470f582,
     0xa3064dd2a970997366ecd4a55cdde4162f9d3260c963b3ca5a3946f58ba4c8602f48b59b462ed4b466a9bbf72b9d,
     0xd72378bdcb742c5bb768919292ecd9396edd5275cdd89d68b1c3860897b9766da4366e5bc364d4b3460d593476a5,
     0xc61257ed4db240a1c2d34dda3762b1e33544952b34b973964c1c246ad4db76cc58ac76d5eb1771513348e19b344c,
     0x6b8bab6ce542e54c4cb954b0eba26d953984f20bd64a1aab24f63b640d1c3874dd9b96addcb1650603b32c9bb76e,
     0x529d1af79159b1509de3c74b98aa7acd93b5cad7be7085d265e4ddae549a0a26acd4b67acd6424cc17355eeca3c6,
     0xb66c9a2264f1db870e1a2f4ee553a68b152e5cf4ea17ec12b27e8992d68c1a2f7eadf3b68f54b858e5fbb62f1aaa,
     0xc05efdeb060b10b34c95e394eedc3478a98b070bd1af6689c393cd9e4132e19b6830071a5aa5f3c42d4f3362c9a3,
     0xf2d6afde2d52fde2d70d13aa5a957377ae9d3c649ddb766f5ba8708d79e7ebdb3562e9aa740cd8b366c5ab172a5b,
     0xdb3c6cb1bb364b59bb4ad1b2866e1cac6e755ad4ae4d2d4cadfb768f0dad6ab9e3366d16b75c899376cddbb27a99,
     0xa5bc262d13b15ec551f50715b46ef9cb876c22a7509cb2772e973c4cf532d5cd983672b9ba466a973d7cbdc0f610,
     0x4998a476e133554fde2760c5fb77cfd4336cbdbbd3ec5a227665bb746d57c0608d0417089db664a183d6ad132d74,
     0x64d4e3f6ac9fbb8494eaa64d9eb176b19b8749d94070c19a25cd572f62ddaac66cdab55addf2c62bd2b25ed59396,
     0xb7acd5255eddd1f7af963164ee02864b143a648d81d46f1abe5af993964a1f3060d91c172d5cad62b62b954bddc3,
     0x334e9602964b1c3b7c9da304899b295cadaab7acdd3270fd6b7683d3b264f59ab60e94be6ab1ebb66fcabc70ac73,
     0x6b76cb44395ab95a96ab583980fd32e66e11b958adeb958d96375ecdabd6ec5ba760c553856cd1b474d5e3767112,
     0x12b97ce5a316a8123554e56b96501baf70b92bf52998205ec599b6d0d2a572c53b974899b458d952b78c8bb974d5,
     0x853b978ed3b46eb1ebf78d5c3574e9718808132a80dd23554dd83662e5dae86b1db3606981c60c96266a6592552c,
     0x000000000000000000000000000000000000000000000000000000000000000000000000000000000007aedcb774]

/-! ### The graph -/

/-- The image of the point `k` under the generator `a`, read from its table. The index is forced
first, so that the kernel shifts the table once for each point. -/
private noncomputable def aAt (k : ℕ) : ℕ :=
  Nat.force k fun k ↦ Nat.mod (Nat.readField 16 aTable k) 6156

/-- The image of the point `k` under the generator `b`, read from its table. -/
private noncomputable def bAt (k : ℕ) : ℕ :=
  Nat.force k fun k ↦ Nat.mod (Nat.readField 16 bTable k) 6156

/-- The image of the point `k` under the product `a * b`. -/
private noncomputable def cAt (k : ℕ) : ℕ :=
  aAt (bAt k)

/-- Field `x` of `treeTable`. -/
private noncomputable def info (x : ℕ) : ℕ :=
  Nat.force x (Nat.readField 7 treeTable)

/-- The row of `85` fields of width `13` whose entries are the images under `g` of the entries of
the row `r`. -/
private noncomputable def mapRow (g : ℕ → ℕ) (r : ℕ) : ℕ :=
  Nat.rec (motive := fun _ ↦ ℕ) 0
    (fun j acc ↦ Nat.lor acc (Nat.shiftLeft (g (Nat.readField 13 r j)) (Nat.mul 13 j))) 85

/-- The rows of the points, by recursion on the number of steps from the point `0` in the tree of
`treeTable`: with `n` steps left, the row of a point `y < 6156` is the image, under the generator
on the edge of the tree that ends at `y`, of the row of the point where that edge begins. An
argument `x + 6156` stands for the point `x` with one step fewer left. It is there so that the
kernel meets the row of a point as the same term, whether the row is wanted for itself or for
the rows of the points after it in the tree, and so computes it once. -/
private noncomputable def rowRec : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ ↦ ℕ → ℕ) (fun _ ↦ rowZero) fun _ ih y ↦
    Nat.rec (motive := fun _ ↦ ℕ)
      (Nat.rec (motive := fun _ ↦ ℕ)
        (Nat.force (aAt y) fun p ↦ Nat.force (ih p) (mapRow aAt))
        (fun _ _ ↦ Nat.force (bAt (bAt y)) fun p ↦ Nat.force (ih p) (mapRow bAt))
        (Nat.mod (info y) 2))
      (fun m _ ↦ Nat.force m fun x ↦ Nat.force (ih x) fun r ↦ r) (Nat.sub y 6155)

/-- The row of the point `x`, as `85` fields of width `13`: the points adjacent to `x`. -/
private noncomputable def row (x : ℕ) : ℕ :=
  Nat.force (Nat.div (info x) 2) fun n ↦ rowRec n (Nat.add x 6156)

/-- The points adjacent to the point `x`, as a bit mask. -/
private noncomputable def mask (x : ℕ) : ℕ :=
  Nat.force (row x) fun r ↦ Nat.rec (motive := fun _ ↦ ℕ) 0
    (fun j acc ↦ Nat.lor acc (Nat.shiftLeft 1 (Nat.readField 13 r j))) 85

/-- The check that the generators `a` and `b` map the points adjacent to the point `x` to points
adjacent to the image of `x`: for every entry `e` of the row of `x`, the bit `aAt e` of the mask
of `aAt x` and the bit `bAt e` of the mask of `bAt x` are set. Each bit is read as bit `0` of the
shifted mask, and the conjunction of the shifted masks is accumulated. -/
private noncomputable def rowCheck (x : ℕ) : Bool :=
  Nat.force x fun x ↦ Nat.force (row x) fun r ↦ Nat.force (aAt x) fun ax ↦
    Nat.force (bAt x) fun bx ↦ Nat.force (mask ax) fun ma ↦ Nat.force (mask bx) fun mb ↦
      !Nat.beq (Nat.land 1 (Nat.shiftRight (Nat.rec (motive := fun _ ↦ ℕ) 1
        (fun j acc ↦ Nat.land acc (Nat.land (Nat.shiftRight ma (aAt (Nat.readField 13 r j)))
          (Nat.shiftRight mb (bAt (Nat.readField 13 r j))))) 85) 0)) 0

/-! ### The invariant of the points and the chains -/

/-- Whether one of the `6156` points is adjacent to both of the points `y` and `z`. -/
private noncomputable def joined (y z : ℕ) : Bool :=
  !Nat.beq (Nat.readField 6156 (Nat.land (mask y) (mask z)) 0) 0

/-- The number below `64` whose binary digits are the six truth values of `l`. -/
private def keyOf (l : List Bool) : ℕ :=
  l.foldl (fun n t ↦ Nat.add (Nat.mul 2 n) t.toNat) 0

/-- The invariant of the point `y`: whether `y` has a common neighbour with its image under the
`i`-th power of `a * b`, for `i = 1, 2, 3, 4, 6, 7`, as a number below `64`. -/
private noncomputable def key (y : ℕ) : ℕ :=
  Nat.force y fun y ↦ Nat.force (cAt y) fun c₁ ↦ Nat.force (cAt c₁) fun c₂ ↦
    Nat.force (cAt c₂) fun c₃ ↦ Nat.force (cAt c₃) fun c₄ ↦ Nat.force (cAt (cAt c₄)) fun c₆ ↦
      Nat.force (cAt c₆) fun c₇ ↦
        keyOf [joined y c₁, joined y c₂, joined y c₃, joined y c₄, joined y c₆, joined y c₇]

/-- Whether the point `z` is in the set with bit mask `D`, or some point of that set is adjacent
to `z` and not to the image of `z` under `a * b`. -/
private noncomputable def linkTest (D z : ℕ) : Bool :=
  Nat.force z fun z ↦ Nat.force (cAt z) fun cz ↦
    !Nat.beq (Nat.land 1 (Nat.shiftRight D z)) 0 ||
      !Nat.beq (Nat.land (mask z) (Nat.xor D (Nat.land D (mask cz)))) 0

/-- The bit mask of the points that pass `linkTest` for the set with bit mask `D`. -/
private noncomputable def next (D : ℕ) : ℕ :=
  Nat.force D fun D ↦ Nat.packBitFields 1 (fun z ↦ (linkTest D z).toNat) 6156 0

/-- The bit masks of the sets obtained from the point `0` by `k` applications of `next`. -/
private noncomputable def stages : ℕ → ℕ :=
  Nat.rec 1 fun _ D ↦ next D

/-- The kernel-checked facts: the generators map adjacent points to adjacent points, the product
`a * b` fixes no point, the invariant of a point is below `64` and fewer than `19 ^ 2` points
have a given invariant, and three applications of `next` reach every point from the point `0`.
They are one declaration because they read the same computed rows. -/
private theorem certificate :
    ((List.range 6156).all fun x ↦
        rowCheck x && !Nat.beq (cAt x) x && Nat.blt (key x) 64) = true ∧
      ((List.range 64).all fun v ↦
        Nat.blt ((List.range 6156).countP fun y ↦ Nat.beq (key y) v) 361) = true ∧
      ((List.range 6156).all fun z ↦
        !Nat.beq (Nat.land 1 (Nat.shiftRight (stages 3) z)) 0) = true := by
  decide +kernel

/-! ### The generators and the graph -/

private theorem coe_a_apply (x : Fin 6156) : (a x : ℕ) = aAt x := by
  rw [aAt, Nat.force_eq, Nat.readField_eq_bitField]
  simp only [a, Function.Involutive.coe_toPerm, Fin.val_ofNat, Nat.bitField,
    Nat.shiftRight_eq_div_pow]
  -- the two sides differ only in that `aAt` calls `Nat.mod`, the function behind `%` on `ℕ`
  with_reducible_and_instances rfl

private theorem coe_b_apply (x : Fin 6156) : (b x : ℕ) = bAt x := by
  rw [bAt, Nat.force_eq, Nat.readField_eq_bitField]
  simp only [b, Equiv.coe_fn_mk, Fin.val_ofNat, Nat.bitField, Nat.shiftRight_eq_div_pow]
  -- the two sides differ only in that `bAt` calls `Nat.mod`, the function behind `%` on `ℕ`
  with_reducible_and_instances rfl

private theorem coe_a_mul_b_apply (x : Fin 6156) : ((a * b) x : ℕ) = cAt x := by
  rw [cAt, ← coe_b_apply, ← coe_a_apply, Equiv.Perm.mul_apply]

/-- The bits of the mask of a point are the entries of its row. -/
private theorem testBit_mask (x m : ℕ) :
    (mask x).testBit m = true ↔ ∃ j < 85, Nat.readField 13 (row x) j = m := by
  rw [mask, Nat.force_eq, Nat.testBit_rec_lor]
  simp only [Nat.zero_testBit, Bool.false_eq_true, false_or]
  refine exists_congr fun j ↦ and_congr_right fun _ ↦ ?_
  rw [Nat.shiftLeft_eq', Nat.one_shiftLeft, Nat.testBit_two_pow, decide_eq_true_eq]

/-- The graph on the `6156` points that the model preserves: the point `x` is adjacent to the
points named by its row. -/
private noncomputable def adj (x y : Fin 6156) : Bool :=
  (mask x).testBit y

private theorem rowCheck_eq_true (x : Fin 6156) : rowCheck x = true := by
  have h := List.all_eq_true.mp certificate.1 x (List.mem_range.mpr x.isLt)
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  exact h.1.1

private theorem adj_a_and_adj_b_of_adj {x y : Fin 6156} (h : adj x y = true) :
    adj (a x) (a y) = true ∧ adj (b x) (b y) = true := by
  obtain ⟨j, hj, hy⟩ := (testBit_mask x y).mp h
  have hx := rowCheck_eq_true x
  rw [rowCheck] at hx
  simp only [Nat.force_eq] at hx
  rw [Nat.beq_land_one_shiftRight_zero, Bool.not_not, Nat.testBit_rec_land] at hx
  have hbit := hx.2 j hj
  simp only [Nat.land_eq, Nat.testBit_and, Nat.shiftRight_eq', Nat.testBit_shiftRight,
    Nat.add_zero, Bool.and_eq_true, hy] at hbit
  rw [adj, adj, coe_a_apply, coe_a_apply, coe_b_apply, coe_b_apply]
  exact hbit

/-- The generator `a` is an involution, so it preserves a graph that it maps into itself. -/
private theorem adj_a (x y : Fin 6156) : adj (a x) (a y) = adj x y := by
  have h2 (z : Fin 6156) : a (a z) = z := by
    rw [← Equiv.Perm.mul_apply, ← pow_two, ← orderOf_a, pow_orderOf_eq_one, Equiv.Perm.one_apply]
  rw [Bool.eq_iff_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ (adj_a_and_adj_b_of_adj h).1⟩
  simpa only [h2] using (adj_a_and_adj_b_of_adj h).1

/-- The generator `b` has order three, so it preserves a graph that it maps into itself. -/
private theorem adj_b (x y : Fin 6156) : adj (b x) (b y) = adj x y := by
  have h3 (z : Fin 6156) : b (b (b z)) = z := by
    rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← pow_two, ← pow_succ]
    exact DFunLike.congr_fun (orderOf_b ▸ pow_orderOf_eq_one b) z
  rw [Bool.eq_iff_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ (adj_a_and_adj_b_of_adj h).2⟩
  simpa only [h3] using (adj_a_and_adj_b_of_adj (adj_a_and_adj_b_of_adj h).2).2

/-- The model preserves the graph. -/
private theorem adj_apply {g : Equiv.Perm (Fin 6156)} (hg : g ∈ J3) (x y : Fin 6156) :
    adj (g x) (g y) = adj x y := by
  rw [J3_def] at hg
  simpa only [Prod.smul_mk, Equiv.Perm.smul_def] using
    TauCeti.apply_eq_of_mem_closure (f := fun p : Fin 6156 × Fin 6156 ↦ adj p.1 p.2)
      (by rintro _ (rfl | rfl) ⟨x, y⟩ <;>
        simp only [Prod.smul_mk, Equiv.Perm.smul_def, adj_a, adj_b]) hg (x, y)

/-! ### The invariant of the points -/

private theorem joined_iff (y z : Fin 6156) :
    joined y z = true ↔ ∃ w : Fin 6156, adj y w = true ∧ adj z w = true := by
  have hbit (w : ℕ) : (Nat.bitField 6156 (Nat.land (mask y) (mask z)) 0).testBit w = true ↔
      w < 6156 ∧ (mask y).testBit w = true ∧ (mask z).testBit w = true := by
    rw [Nat.testBit_bitField, Nat.mul_zero, Nat.zero_add, Nat.land_eq, Nat.testBit_and,
      Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  rw [joined, Bool.not_eq_true', ← Bool.not_eq_true, Nat.beq_eq, Nat.readField_eq_bitField]
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨w, hw⟩ := Nat.exists_testBit_of_ne_zero h
    exact ⟨⟨w, ((hbit w).mp hw).1⟩, ((hbit w).mp hw).2⟩
  · rintro ⟨w, hw⟩ h
    have hw' := (hbit w).mpr ⟨w.isLt, hw⟩
    rw [h, Nat.zero_testBit] at hw'
    exact Bool.false_ne_true hw'

/-- An element of the model permutes the points adjacent to two given points. -/
private theorem joined_apply {g : Equiv.Perm (Fin 6156)} (hg : g ∈ J3) (y z : Fin 6156) :
    joined (g y) (g z) = joined y z := by
  rw [Bool.eq_iff_iff, joined_iff, joined_iff]
  refine ⟨fun ⟨w, h1, h2⟩ ↦ ⟨g.symm w, ?_, ?_⟩, fun ⟨w, h1, h2⟩ ↦ ⟨g w, ?_, ?_⟩⟩
  · rw [← adj_apply hg, Equiv.apply_symm_apply]
    exact h1
  · rw [← adj_apply hg, Equiv.apply_symm_apply]
    exact h2
  · rw [adj_apply hg]
    exact h1
  · rw [adj_apply hg]
    exact h2

/-- An element of the model that commutes with `a * b` preserves the invariant of the points. -/
private theorem key_apply {g : Equiv.Perm (Fin 6156)} (hg : g ∈ J3) (hc : Commute g (a * b))
    (y : Fin 6156) : key (g y) = key y := by
  have hgc (w : Fin 6156) : (a * b) (g w) = g ((a * b) w) := by
    rw [← Equiv.Perm.mul_apply, ← hc.eq, Equiv.Perm.mul_apply]
  simp only [key, Nat.force_eq, ← coe_a_mul_b_apply, hgc, joined_apply hg]

/-- Fewer than `19 ^ 2` points have the same invariant as a given point. -/
private theorem ncard_setOf_key_eq_lt (z : Fin 6156) :
    {x : Fin 6156 | key x = key z}.ncard < 19 ^ 2 := by
  have hz := List.all_eq_true.mp certificate.1 z (List.mem_range.mpr z.isLt)
  rw [Bool.and_eq_true, Nat.blt_eq] at hz
  have hc := List.all_eq_true.mp certificate.2.1 (key z) (List.mem_range.mpr hz.2)
  rw [Nat.blt_eq] at hc
  rw [Fin.ncard_setOf_val 6156 fun n ↦ key n = key z, Finset.card_def, Finset.filter_val,
    Finset.range_val, ← Multiset.countP_eq_card_filter, Multiset.range, Multiset.coe_countP,
    List.countP_congr (q := fun y ↦ Nat.beq (key y) (key z)) fun y _ ↦ by
      rw [decide_eq_true_eq, Nat.beq_eq]]
  exact hc

/-- The product `a * b` fixes no point. -/
private theorem a_mul_b_apply_ne (x : Fin 6156) : (a * b) x ≠ x := by
  have hx := List.all_eq_true.mp certificate.1 x (List.mem_range.mpr x.isLt)
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, Nat.beq_eq,
    ← coe_a_mul_b_apply] at hx
  exact fun h ↦ hx.1.2 (congrArg Fin.val h)

/-! ### The chains -/

/-- The relation that joins two orbits of `a * b`: the orbit of `z` contains a point adjacent to
`y` and a point not adjacent to `y`. -/
private def Linked (y z : Fin 6156) : Prop :=
  (∃ i : ℕ, adj ((a * b) ^ i • z) y = true) ∧ ∃ i : ℕ, ¬ adj ((a * b) ^ i • z) y = true

private theorem linkTest_iff (D z : ℕ) :
    linkTest D z = true ↔ D.testBit z = true ∨
      ∃ w, D.testBit w = true ∧ (mask z).testBit w = true ∧ (mask (cAt z)).testBit w = false := by
  have hbool : ∀ m d c : Bool, (m && (d ^^ (d && c))) = true ↔ d = true ∧ m = true ∧ c = false := by
    decide
  have hbit (w : ℕ) : (Nat.land (mask z) (Nat.xor D (Nat.land D (mask (cAt z))))).testBit w = true ↔
      D.testBit w = true ∧ (mask z).testBit w = true ∧ (mask (cAt z)).testBit w = false := by
    rw [Nat.land_eq, Nat.xor_eq, Nat.land_eq, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_and]
    exact hbool _ _ _
  rw [linkTest, Nat.force_eq, Nat.force_eq, Bool.or_eq_true, Nat.beq_land_one_shiftRight_zero,
    Bool.not_not, Bool.not_eq_true', ← Bool.not_eq_true, Nat.beq_eq]
  refine or_congr Iff.rfl ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨w, hw⟩ := Nat.exists_testBit_of_ne_zero h
    exact ⟨w, (hbit w).mp hw⟩
  · rintro ⟨w, hw⟩ h
    have hw' := (hbit w).mpr hw
    rw [h, Nat.zero_testBit] at hw'
    exact Bool.false_ne_true hw'

/-- The bits of `next D` are the points that pass `linkTest`. -/
private theorem testBit_next (D m : ℕ) :
    (next D).testBit m = true ↔ m < 6156 ∧ linkTest D m = true := by
  have h : (next D).testBit m = (Nat.bitField 1 (next D) m).testBit 0 := by
    rw [Nat.testBit_bitField, Nat.one_mul, Nat.add_zero, decide_eq_true Nat.one_pos,
      Bool.true_and]
  rw [h, next, Nat.force_eq, Nat.bitField_packBitFields]
  by_cases hm : m < 6156
  · cases linkTest D m <;> simp [hm]
  · simp [hm]

/-- Every point of a set of `stages` is joined to the point `0` by a chain of linked points. -/
private theorem reflTransGen_of_testBit_stages (k : ℕ) {m : ℕ}
    (h : (stages k).testBit m = true) :
    ∃ hm : m < 6156, Relation.ReflTransGen Linked 0 ⟨m, hm⟩ := by
  induction k generalizing m with
  | zero =>
    simp only [stages, Nat.rec_zero] at h
    obtain rfl := Nat.testBit_one_eq_true_iff_self_eq_zero.mp h
    exact ⟨by norm_num, Relation.ReflTransGen.refl⟩
  | succ k ih =>
    rw [show stages (k + 1) = next (stages k) from rfl, testBit_next, linkTest_iff] at h
    obtain ⟨hm, h | ⟨w, hw, h1, h2⟩⟩ := h
    · exact ih h
    · obtain ⟨hw', hchain⟩ := ih hw
      refine ⟨hm, hchain.tail ⟨⟨0, ?_⟩, ⟨1, ?_⟩⟩⟩
      · rw [pow_zero, one_smul]
        exact h1
      · rw [pow_one, Equiv.Perm.smul_def, adj, coe_a_mul_b_apply, h2]
        exact Bool.false_ne_true

/-- Every point is joined to the point `0` by a chain of linked points. -/
private theorem reflTransGen_linked (z : Fin 6156) : Relation.ReflTransGen Linked 0 z := by
  have h := List.all_eq_true.mp certificate.2.2 z (List.mem_range.mpr z.isLt)
  rw [Nat.beq_land_one_shiftRight_zero, Bool.not_not] at h
  exact (reflTransGen_of_testBit_stages 3 h).2

/-! ### The subgroup of order nineteen -/

/-- An element of the model of `J₃` whose order is a power of `19` and that commutes with
`a * b`, an element of order `19`, is a power of `a * b`. -/
theorem mem_zpowers_a_mul_b_of_commute {g : Equiv.Perm (Fin 6156)} (hg : g ∈ J3)
    (hc : Commute g (a * b)) {n : ℕ} (hn : g ^ 19 ^ n = 1) : g ∈ Subgroup.zpowers (a * b) := by
  have hp : Nat.Prime 19 := by decide
  have hab : (a * b) ^ 19 = 1 := orderOf_a_mul_b ▸ pow_orderOf_eq_one (a * b)
  have hmem : a * b ∈ J3 := mul_mem a_mem b_mem
  refine hc.mem_zpowers_of_reflTransGen hp hab (R := fun x y ↦ adj x y = true)
    (fun x y ↦ by rw [Equiv.Perm.smul_def, Equiv.Perm.smul_def, adj_apply hg])
    (fun x y ↦ by rw [Equiv.Perm.smul_def, Equiv.Perm.smul_def, adj_apply hmem])
    (fun z ↦ ?_) reflTransGen_linked
  exact hc.exists_smul_eq_pow_smul_of_ncard_lt hp hn hab (T := {x : Fin 6156 | key x = key z})
    (Set.toFinite _) (fun x hx ↦ (key_apply hg hc x).trans hx)
    (fun x hx ↦ (key_apply hmem (Commute.refl _) x).trans hx)
    (ncard_setOf_key_eq_lt z) rfl (a_mul_b_apply_ne z)

end J3

/-- The square of `19` does not divide the order of the permutation model of the third Janko
group. -/
theorem not_nineteen_sq_dvd_natCard_J3 : ¬ 19 ^ 2 ∣ Nat.card J3 := by
  have : Fact (Nat.Prime 19) := ⟨by decide⟩
  have hc : orderOf (⟨J3.a * J3.b, mul_mem J3.a_mem J3.b_mem⟩ : J3) = 19 := by
    rw [Subgroup.orderOf_mk, J3.orderOf_a_mul_b]
  refine not_sq_dvd_natCard_of_forall_commute_mem_zpowers hc fun g hg hg2 ↦ ?_
  have hg2' : (g : Equiv.Perm (Fin 6156)) ^ 19 ^ 2 = 1 := by
    rw [← Subgroup.coe_pow, hg2, Subgroup.coe_one]
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp
    (J3.mem_zpowers_a_mul_b_of_commute g.property (hg.map J3.subtype) hg2')
  exact Subgroup.mem_zpowers_iff.mpr ⟨k, Subtype.ext (by rw [Subgroup.coe_zpow]; exact hk)⟩

/-- The Sylow `19`-subgroups of the permutation model of the third Janko group have order `19`. -/
theorem card_sylow_J3 (P : Sylow 19 J3) : Nat.card P = 19 :=
  have : Fact (Nat.Prime 19) := ⟨by decide⟩
  P.card_eq_of_dvd_of_not_sq_dvd
    (J3.orderOf_a_mul_b ▸ Subgroup.orderOf_dvd_natCard J3 (mul_mem J3.a_mem J3.b_mem))
    not_nineteen_sq_dvd_natCard_J3

end TauCeti.Sporadic
