/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SpecificGroups.Sporadic.Janko.Three.Basic
import TauCeti.Data.Nat.Bit.Field
import TauCeti.GroupTheory.GroupAction.Closure
import TauCeti.GroupTheory.GroupAction.PrimePowerOrder
import TauCeti.GroupTheory.Perm.InvariantRelation
import TauCeti.GroupTheory.SpecificGroups.Sporadic.Janko.Three.Transversal
import TauCeti.GroupTheory.Sylow.Basic

/-!
# The Sylow `19`-subgroups of the permutation model of the third Janko group

The square of `19` does not divide the order of the permutation model `TauCeti.Sporadic.J3` of
the third Janko group `J₃` on `6156` points (`TauCeti.Sporadic.not_nineteen_sq_dvd_natCard_J3`).
Since `J3.a * J3.b` has order `19`, the Sylow `19`-subgroups of the model have order `19`
(`TauCeti.Sporadic.natCard_eq_nineteen_of_sylow_J3`), and an element of the model whose order is a
power of `19` and that commutes with `J3.a * J3.b` is a power of `J3.a * J3.b`
(`TauCeti.Sporadic.J3.mem_zpowers_a_mul_b_of_commute`). The order of the model is not used, and is
not determined here.

That the square of a prime `p` dividing the degree does not divide the order is the condition on
the order of a group in the simplicity criterion
`TauCeti.isSimpleGroup_of_normalClosure_eq_top_of_prime_dvd_card`; here `6156 = 19 * 324`.

## The proof

An element of the model whose order is a power of `19` and that fixes a point is trivial. So a
subgroup of order `19 ^ 2` would act freely, and `19 ^ 2` would divide the number `6156` of points
(`MulAction.dvd_natCard_of_forall_eq_one_of_smul_eq`), which it does not.

Let `h` be such an element. The model preserves a graph on the `6156` points in which every point
has `85` neighbours. The neighbours of a point form `17` cliques of `5` points, and neighbours in
different cliques are not adjacent. If `h` fixes a point, then it permutes the `17` cliques of
neighbours of that point. As `17 < 19`, it maps each of them to itself, and as `5 < 19`, it fixes
their points (`MulAction.smul_eq_of_rel_of_ncard_lt`). So `h` fixes the neighbours of every point
that it fixes. The graph is connected, because the model is transitive and the point `0` is joined
to its images under `J3.a` and `J3.b`; so `h` fixes all points.

## The certificate

The graph is recorded by the neighbours of the point `0` and by a tree on the orbits of `J3.b`,
whose edges lead from an orbit to another one by `J3.a`. The neighbours of a point are the images
of the neighbours of the point `0` along the path of the tree. For the edges of the tree, and for
the orbits of `J3.b` with three points, the generators then map neighbours to neighbours by
definition. The kernel checks this, by `decide +kernel`, for the other edges: these are about a
sixth of the points for `J3.a`, and the fixed points of `J3.b`. It also checks that the neighbours
of the point `0` form the `17` cliques, and that paths of two edges lead from the point `0` to its
images under `J3.a` and `J3.b`.

As in the proof of `TauCeti.Sporadic.card_He`, in
`TauCeti.GroupTheory.SpecificGroups.Sporadic.Held.Order`, the rows of neighbours are not stored but
computed from the row of the point `0` by applying the generators, and the kernel checks the
invariance on the computed rows.

The neighbours of the point `0` and the tree were found by a computer search. They are private
computation data: only the kernel-checked facts enter the proofs, so nothing depends on how they
were found.

## Main declarations

* `TauCeti.Sporadic.not_nineteen_sq_dvd_natCard_J3`: the square of `19` does not divide the order
  of the model.
* `TauCeti.Sporadic.J3.mem_zpowers_a_mul_b_of_commute`: an element of the model of `19`-power
  order that commutes with `J3.a * J3.b` is a power of `J3.a * J3.b`.
* `TauCeti.Sporadic.natCard_eq_nineteen_of_sylow_J3`: the Sylow `19`-subgroups of the model have
  order `19`.
-/

public section

namespace TauCeti.Sporadic

namespace J3

/-! ### The data -/

/-- The neighbours of the point `0`, in `17` cliques of `5` points: two of them are adjacent exactly
when they lie in the same clique. -/
private def cliques : List (List ℕ) :=
    [[15, 1359, 2299, 2326, 5694], [23, 1249, 1413, 1480, 2399], [35, 713, 877, 2125, 6142],
     [368, 1443, 1783, 4160, 5122], [398, 4042, 4317, 5486, 5782], [425, 757, 977, 1962, 3214],
     [889, 1493, 3120, 3419, 4353], [1043, 1089, 2019, 3008, 4423], [1173, 1277, 1895, 2364, 5220],
     [1240, 2586, 3043, 3459, 5836], [1369, 1611, 1711, 3370, 4607],
     [1497, 3632, 4293, 4859, 5290], [1629, 2042, 3088, 4381, 4409],
     [1701, 3267, 4004, 5365, 5819], [1898, 3384, 4453, 5061, 5113],
     [2238, 2477, 2485, 2643, 3014], [4327, 5488, 5624, 5631, 5722]]

/-- A tree on the orbits of `b`, rooted at the orbit of the point `0`. Field `x` of width `6` is
`4 * n + i`, where `n` is the depth of the orbit of the point `x` and `x` is the image under
`b ^ i` of the first point of that orbit. The image under `a` of the first point of an orbit of
depth `n + 1` lies in an orbit of depth `n`. -/
private noncomputable def treeTable : ℕ :=
  Nat.ofDigits (2 ^ 368)
    [0x2a26292ea246a8aa0b2db22a74920a20858a74726a2caa2960aa8a68b60a70c68ba98aabb092d9aeba886ca30c80,
     0x0824b7061ac35b1056083292dc69ba1a559286a5b948b1b20ba2986a32c25a6272abac86ca1eb2e769ba8b64c6eb,
     0x86eba5902a75cada6cc68a68a6dc12d2695cc69b2d621b30bae86696e91ab64a62c59821822b41aaa82692581682,
     0xad92496c8aa8a0a8a972c6155c5b1ab172d530ba1cadc0dca46296adb66a9e8a6c6482e999a2ac6ec759a8731a1d,
     0x263086eb2a994828d28b9a825a608a1b28765925819aa872ab5dd5ac6896895e932ca292062a871a66ab28a9970c,
     0x85c85c9b2932b629a2750b28b2195e9b0a6d8217b2a6ec3081ddada9aa9895eb5a766b1c76aa31762bacb9e916c7,
     0x526a6a2c920c9aba4a289b1a2596cc2aaa8b1e95dca9aa68a6b2db2c7a8a6ea32c60da6aa6c24b6ebaa4a0aa5c69,
     0x8862c2ab32a64c2e932ca5d24c28431b2cb6d465ca4a1eb26a2dd52b22908a65966b2ca609b0865b24aa1ba5a647,
     0x9b1a32bb5a2aaaca60975db0921b6ab329669a8ca6c60a6c820a6ea9d3a2c2d926928b6ecacb2e5b05b6c29a21a2,
     0xa9b2da2c496a8c8699ae826770a5aab2ca4a76aa5a68926cad664831372828c5c8a85b18acb2da61c2aa25aa586a,
     0xdba699dc95c24869a64daab29a96c248747ad56c8168a6aa4a29c21926b6090e86e72a9b07a48a0c5a469a6ac65a,
     0xda1a6c93172c89da29ca2b6a998b31a28cb1aa29ae928cb295ad2cda89a6769d668329a6c1caa691e9668a592992,
     0xa594c9adaa996241a5548b0ba6964a6ec5d9267a8b9c42eb9e924d3482cb2eb99824a7242876aa64869caeb19a66,
     0x6c2c8a6a618a6c2dbb296dbae996b649a9b30524a25a98a2a431a64ba8d29ab0a2289485c922c35ab284e86aba9a,
     0xbad9a5c25385928a998126ad968a9875ca19862a9cb1eb21726b6876da70ba8926a2ab24725b24d56db08a2b6182,
     0x268a9b64b6ebb0829b54ba29aea61a6d8acb32816d21baac2996e86966a8a6cadc2eba9caa52eb259a6866669a6e,
     0xe5a5822c36c2db21a19aa6a729a5baab24aa1c2675a5617a0c25698ca9b59c26a6dba59697a699acb0a64b5c8703,
     0x89d971b22964ba89689a8c20659970929c4eb69b98725b74c2e92da6c8aa9ad82ea6da65929a20868a25b65a6189,
     0x99a2092dc252ad536b9e9288a5baeb6d125a6c8a5b3195eaa5c6c9a28258aca699718319a6c2e91ca34aa8daeb22,
     0x2a1db2eb6abad761960ca68ad8a8b6482492cd6eaa2514829529b647a4b29a999b1b22ba8668b289a8a1c5b2926b,
     0x79c9aaba6b29a5e7aab25ba9ca4a2e869361a6c6a9a69c5c9ae7699aaa2aa1e76eba892c86dc1dca886c8a0bae86,
     0x6a930930b65c69966a24935ca4b2c9aca29819badc2cd3286ca9d860a645a682642c8609aaa6d820c62baecaeb71,
     0xd61daaa99d29ccad76c9a4766a64a6d9a6a1eb6c9b5a68a28da5c68a70665b7166a864a2d769a5dc9c8a5869a6c8,
     0x81ca70a24a5e9a6b6ca6ea28a31d65969c64b21a2da28a2e8328308ad8999a6aacc74b2692a95d9619ac8ae9a4a2,
     0x6db70aa962d666964b6a970ab0526c32b55aa0c35594161b1eb68828a719297a95a9d28da6aa1a22cb482aa1e96c,
     0xcc2aaa682ed4ca296aea4da2c96897473089db21b2d564b76a61864aadb304b0c6c318928969aaeaa9baca2c924c,
     0x8a27a9719b62ba5a6ca1cd2aa0e8acb5582d3a4ba5aaeb3091d824829d2085d9b062d922b4ca2ea1ea2a7a176896,
     0xa8a69c6c8298a989da22995b6d826a299686a0526969a2d99cd26b34b20c6196cb68828928662c5a79e56591ea2d,
     0xdaadba0d6982ea72b11c25c70baab32b2eb21a2592aa2972ea70b6546461ccaab94ab575e9725a9628b68968b2c7,
     0xa1462a830c667b0a24aacc36a18a687a4ca2a2e972ca9b60715ca6c6655cca692abac6249a8baec6ccb0b5e8b0a2,
     0x28325458b6aba9a29aa5b99931b29c709a0c51ba69aaa64c28c66b26baaa98c21db0c6662dba8a25b2ea9ab68399,
     0xd828a98b85725b26b30a2caaec28baebb6b6cb71924621d6676892d825c26c2ec66b2a920962c75b6eaa27ada5ea,
     0xb646226ad92486d96d865ca19609aa66ebad96a85aa1d7228b1b21aa1b24851b61b68a699b0868969cadbae86486,
     0x26a258a996890d86a9625a262da64dacb6dc2dbb29ae8aeb2ca28aa6a7136d92da29a5e469a3131c92ab64da56a5,
     0xaa507adcac91eaae86ab66a2a494920b70b20a2e9aaaaab30b249b1b6a6aa86aba9764562c6d86cc2db24d2596d4,
     0x7aaa29b65b6da0ec24db0a76569b6e8ad96996e8ac8a47b2a296aeb25626aa8aa086c666d98824d5d7b1925921ca,
     0x6ab6caa6765a29465b557a2825568664d26c2cb65aa9ba596e9599a94a0aacb29ca0b76c12a61c29baaa21c3476a,
     0xea69b75b96aa2b25a24a688247a8826b6d9aa964ca5a69c2996896c829968969ba8d1e9a1856a2ecb4c509a2a24c,
     0x2aaaaa89ec2ebaeb2486d95166d964c26765b6092e7b0c6d774a696689a9b6d92d959b28222c68b7142ea32cb5b2,
     0x26b2dca4b64462b748a6ba1aa686cc5da61a25b9da98a32630a2cb1cb1a82cbb5a1daaac6ea329708aea5c6b6934,
     0xc9a993255a996b5dc2c86686ccac564c72aa2c32b69bb0ba9b2c92d9a5a3049c731cbad6972ca685ad921765b72c,
     0x92dcad829ca5920a2d132aa4c6dab0c718a8a2ca5ab96b247299b28a88a9aa85a896da6492991daa9b92568864b6,
     0x26926921a68768722870cae731baea2ab2c930aa5a6931cc6d9298a299cb5db7299ec3172dbaaa208a99698b29a8,
     0x6924c6aab182ca1c7a8829562a65aa59709b1b31c198a88b086a9b4869522a2d9acab0c62a6e5aa9a8aa5cac9668,
     0x76a61e76aa21ba5b15dac855bb1868ab08a996a898a2c9ae9b56ad9148b2aa4c9e969869bac91ab248a99a4c6cb6,
     0xa0c75b21a6db622a9b51bad865d19b6e9a981cc32ab6aacd5c904a6ea30a989295b1aa8b699aac6ac2aaa8970765,
     0x0aa276ec6e9ada548b1b6692582575d972a2599d8b2b2a7249a1a1d82e9656688a599ccaa92082d96ccb2d32c6a8,
     0x76ca297a8925a6c79ec648728a8421bb6bb179c72d6acb20a2cb329a582d6acb2e9aaa6e81d7a0a2eaa4ca1caab2,
     0x6496187296e52e864b20b6caacb2dbac82c930928aa1c699269aecac821864865b90b65ba5d5a96ca71a72ba2b72,
     0x6829a28b5589d6b0a66960cacbad62596c8ad9a9c6db7162dba6c70c32b1e9aa79a72eaae8ac725b9d865a9aa658,
     0x928c5d5b0a2d81972a9aa79a92c9aa911b31a6056cb71c32ca0b3156997185ea6e998aadc9aa69a6aa2e89ab2d76,
     0x20b6e768829c644adca5b2eb2696ac258b0925aa572072492d946760c24b24aaab1e8a69688aeca5a4db5ab69b9d,
     0x281667282eb6686dc6ac69a708b2b3172c7a6c19aa8aaadaea6d561876828b60726b22a768a669c928966a24951b,
     0x9a4a69b64920b2dd2dd2196a7b1a8db6572eaaa971b25729b68ba0822a24c6c755b6e7248aa85cb6eaada9cb2483,
     0x627188a6a32665b2a8a59a5ab5b5ea70a3492eb2c7a676eba1b5cba4961b2db50b6c8a4ba9ca8aaa554b1ac52b2a,
     0x996da29bb175cb2ea64b2491a6a6a6cab1b2589d826a22931931a2dbb1a2062075eb2aba4c2075d968d31965badb,
     0xa2db6da61ab493086dc2d96c929c66ca6a25854a98aad39cb30b20965b9d56eca46a2a718a29ad8ada6dc6e62671,
     0x6d92485edb58a9c6962cb94b09a1da629ac8b296a972ba5a2aab0b2c826ba9769b70728a6251dca8ca9868626626,
     0xec24ba9d31769b86b66b24658a7082db62a22928c24ab0865b92ab19724a2b20baea22968b5ebaaa647aca99b1e7,
     0xc28b688a8b2a82aaa5765bb4966ba97b4c61c6a5a9a2a9b1860aa89a9974c329b1baeb6492c6a575a95c9aca21ba,
     0x6a968a297adb6a86ab62a69ba4966b5c9a6a6565c92a86eaa16a47b29a8a31b6c664b6896cab5969badb699a57a4,
     0xaba2a699727b0c62ba6a24a246aad2eb6e96cc609a98b185d9ad87576c82eaa8c22ba2d719b0aa2aa6a299aeb21a,
     0xc2279ea09a2eaa9b6473292dc6d972a6aa288a996dab2a2eb28b2e9adb306aa82086dbb1b28965621968a98b2876,
     0x20a66cacbadc6ebaaaaab2c7aac60952c70b59b26b29660974b6cb26c61760a10a66d60baa66a8315ac8adbacb29,
     0x9c2a8598b0998aa6b7276e961a2aa24da8b25b24b6caad66a91e42cca986cb68a31b2d79cc59a76a66a7092586ca,
     0x568a18798ca5b29baebb066ca28ba6b61a9962c9146a4aa6a6199a725926bb096ec5a86aa31ca583066a82da6086,
     0xb1b6a62eb28c2da28ba2721bae92a960a2a962c72c25822aa5a6141c82c6a1b2a96dba6a2981ebae828ab2b2cc22,
     0x6374c21b2dc24a1e9a69acc7683176daad9666a9c58aaa96d8aaa6d86d8707a8a99912ca4ca8871721aa5c29b65a,
     0xbb281d898c25c1eb268a2b6abb1a9cc69baa92c728966b6cba2a29c22970a22965b90baab70b14b709a0b6572ec2,
     0x8ca2a996ba59a8a25c6a7aa9a4ba0b60ba9ba9d64c21896b2e964a32b31975790c26c6c8a576cba699a721a20a30,
     0x4ba66b2968b6947662a9297b1936ba8a70726ca9b9caa4cac9a89ad921b24a7572a8318a5b6a7908aebaa92a86ea,
     0x7a1d24a3096db60a48b58b2dba252a92dca85309697b4cb0826aa88649a6c60871aa8ba8a21baacb28ac824970ba,
     0x6d820ab5db2d2ca724ac9b1a25960a29a605a5daeba97a8b9db1e92aca99a5ca1a6ca1dc6dbb5921b21864a9c5ad,
     0xdb99caebb0b36766a26b9da1db689aa9a44a8926b20ab29ae972ba8528b26a66ba9930b69caeb319607a6a6a8aca,
     0xda4b26a2aa64264b2ed2dc68b0ea71b667ad86ea9ca666619a1a2cb62c988a6ca4b34b7497692dc25a6db5ac9479,
     0x2992a830b26ab29aa731ab086c82e8aab9eba9d6e9b0825b2666caad9217b18b1aa9b69b706a1b2eba492689596c,
     0x97268299a4a6a81caa5bb662a96eb6cd59866a22aa6ba9a98aa6a6a966b74a62b2d724a24a6c99da61c2692db22b,
     0x5a1b69668a36a9caa4ba5a9ebadaa496cb9cab09a5aa2b653b27a99a99297228699a1965b6eba9a2a969a2ca65aa,
     0xaa924858822baaa66aaa6656ac73163186aaaab65c26a29d20aa9731c68729bb286a9656542a486966eab592cc72,
     0x8b25ca59a2a6675ccb26a98b1670b2db648a8ca9b22caaa2652cb64b28c649a48a0964a29a69b68a6eb2ec68b699,
     0x86c968ab2a6da2c968964a9cbacb9dbadcaccae871c26d5a8adc2a8b6c69960a315a1466b9c76abac7ae965c62b2,
     0x5d91dc19a2e928a6da32c29b65968b5cb6c925a2caa1a1d865ab0c6cb96aa9aaac2d826a72612b61a64c6d66e91d,
     0x4625c2eaa88a9b30865a5576d826aa876485eaa8c14a9eaa995da69a72a62aae92d831aaea2aa6e96eab18b2a646,
     0x62e99d96ac898aa86e96c768d5eb2aaa5ca5836ba8756a2621d99e561b10929a5c92aa29c9e960d288a699eab26a,
     0x3096cc6cb32a249b6b58b247b0ba8858a60532a68aa8ba8569a20666d5982a468a24b2982db94a6e9a09aaa2ca32,
     0x9c297269acab17a89a0baea28ca476671dc9d8a1a609a4c25b59aa8b71a2db6a8aad61b5cb6591886ab61b9c4696,
     0xaa6b2cb1c96db51a369ad9b292e528a2a92ac61b24a2d69eb9ca2caa595e929d759b5caaaa6930521b3176da6a71,
     0x2d80c925522a29a24c20aad569aa59a8b6aca6bb57aa72ca66725916c21b6a6aab69b20a5e566a2dca5a1d82a892,
     0x64699245ac36c92ddaed72a20a9e431da9728b2cca69ae96aaa9b32c314a9bada65d1dc695ac624b6162aa2aa68c,
     0x95e665db6b6691ebb4b66aa4ba9b3181d970b1aca0a4dc64920d5c9a986dc66930926a2a96a43096845ea2d92492,
     0x2c566625968a6da64a20a32bb2b2ca2966a92cb2082493155ada88a4c1ca21b26a65ba2d71b6e87092ebada719a4,
     0x2ba68aeb5e5259aa965b69aa1a70975ba8a205a681eaad76dbacb20aa6b26765a5caac62eb7156c9acc7131489ed,
     0x825c6dc2e562aa4c65968966a9cbac9ad9a8b60e219b1c22976c22b2c7a489ea69c2ea30919c69ab0a60b9d954ca,
     0x6cc28c1e81d51ecb192e831725a2da2dba4b9c96492ec69b89a32cb2b24a66a62b6e66ab2096cc64b5682186d51d,
     0x5b21926c6dc71869aa1bb15a6a9cb5596d569874a21736a5ccaca9c9329a4821ba2b78a68866a659158148acb2ea,
     0xb2a532a65d71d1e560b28b69ba5aaab22ab2c24a9892a7a996aaa49aaaaa86aca0a6666996d9aea2099ca7072d93,
     0xaeab2472a21232caa91d9aac1acb4925a2ada09a683091da167729708b4a29a1cca492c6aec6eba99a5d6c825c72,
     0x5b62a2682e8667aeca9aaaa7272a85aca1a24caeb9ec28820a229219a1c6ac28bb28aea0d86cb31b6192c770a60c,
     0x8a5a52b76761baa7a9b1c8ac828822b6846ebaa86db222268688a2a6596ad328249ad6a9a1dbaa92d82aa659adba,
     0x18d18824e6e62a82da328a9c64da8b6aa18918a28a20a91a1a8a87acc6ab2595c72a72e8aa934a6ac247b275ca1c,
     0x0000000000000000000000000000000000000000000000000000000000aaec69b99769baa769a24cb0ba6ba9a30a]

/-! ### The graph -/

/-- The depth of the orbit of the point `x` under `b` in the tree of `treeTable`. -/
private noncomputable def depth (x : ℕ) : ℕ :=
  Nat.force x fun x ↦ Nat.div (Nat.readField 6 treeTable x) 4

/-- The number `i < 3` for which the point `x` is the image under `b ^ i` of the first point of
its orbit under `b`. -/
private noncomputable def turn (x : ℕ) : ℕ :=
  Nat.force x fun x ↦ Nat.mod (Nat.readField 6 treeTable x) 4

/-- The first point of the orbit of the point `x` under `b`. -/
private noncomputable def first (x : ℕ) : ℕ :=
  bImage^[3 - turn x] x

/-- The list of the images under `g` of the entries of `l`. Each image is forced, so that the kernel
keeps lists of numerals. -/
private noncomputable def image (g : ℕ → ℕ) (l : List ℕ) : List ℕ :=
  List.rec [] (fun y _ ih ↦ Nat.force (g y) fun z ↦ z :: ih) l

/-- The bit mask of the images under `g` of the entries of `l`. -/
private noncomputable def mask (g : ℕ → ℕ) (l : List ℕ) : ℕ :=
  List.rec 0 (fun y _ ih ↦ Nat.lor ih (Nat.shiftLeft 1 (g y))) l

/-- The neighbours of a first point `x` of an orbit under `b`, by recursion on the depth of the
orbit: the point `p = a x` lies in the orbit before it in the tree, and the neighbours of `x` are
the images under `a * b ^ turn p` of the neighbours of the first point of that orbit. -/
private noncomputable def rowRec (n : ℕ) : ℕ → List ℕ :=
  Nat.rec (fun _ ↦ cliques.flatten) (fun _ ih x ↦ Nat.force (aImage x) fun p ↦
    Nat.force (turn p) fun i ↦ Nat.force (first p) fun r ↦
      image (fun y ↦ aImage (bImage^[i] y)) (ih r)) n

/-- The neighbours of the first point of the orbit of the point `x` under `b`. -/
private noncomputable def row (x : ℕ) : List ℕ :=
  Nat.force (depth x) fun n ↦ Nat.force (first x) fun r ↦ rowRec n r

/-- The bit mask of the images under `g` of the neighbours of the point `x`. -/
private noncomputable def nbrMask (g : ℕ → ℕ) (x : ℕ) : ℕ :=
  Nat.force (turn x) fun i ↦ mask (fun y ↦ g (bImage^[i] y)) (row x)

/-- Whether the point `y = a x` is the first point of an orbit that follows the orbit of the point
`x` in the tree. The neighbours of `y` are then the images under `a` of the neighbours of `x` by
the definition of `rowRec`. -/
private noncomputable def isStep (x y : ℕ) : Bool :=
  Nat.beq (turn y) 0 && Nat.beq (depth y) (Nat.succ (depth x))

/-- The check at the point `x` that `a` maps the neighbours of `x` to the neighbours of `a x`. It
compares two masks, unless one of the two points comes from the other in the tree, or the check is
done at the point `a x`. -/
private noncomputable def aCheck (x : ℕ) : Bool :=
  Nat.force x fun x ↦ Nat.force (aImage x) fun y ↦
    isStep x y || isStep y x || Nat.blt y x || Nat.beq (nbrMask aImage x) (nbrMask (fun z ↦ z) y)

/-- The check at the point `x` that `b` maps the neighbours of `x` to the neighbours of `b x`. This
holds by the definition of `nbrMask` if `b x` follows `x` in an orbit of three points, which shows
in the values of `turn` and `depth`; for a fixed point of `b` two masks are compared. -/
private noncomputable def bCheck (x : ℕ) : Bool :=
  Nat.force x fun x ↦ Nat.force (bImage x) fun y ↦
    Nat.beq (turn y) (Nat.mod (Nat.succ (turn x)) 3) && Nat.beq (depth y) (depth x) ||
      Nat.beq (nbrMask bImage x) (nbrMask (fun z ↦ z) y)

/-- The kernel-checked facts: `a` and `b` map neighbours to neighbours, and for a point `y` of a
clique `C` of `cliques`, the neighbours of the point `0` that are equal or adjacent to `y` are the
points of `C`. They are one declaration because the kernel computes the rows again for each
declaration that reads them. -/
private theorem certificate :
    ((List.range 6156).all fun x ↦ aCheck x && bCheck x) = true ∧
      (cliques.all fun C ↦ C.all fun y ↦ Nat.beq
        (Nat.land (Nat.lor (Nat.shiftLeft 1 y) (nbrMask (fun z ↦ z) y)) (nbrMask (fun z ↦ z) 0))
        (mask (fun z ↦ z) C)) = true := by
  decide +kernel

/-! ### Images of the numbers of the points -/

/-- The checks call `Nat.mod`, the function behind `%` on `ℕ`. -/
private theorem natMod_eq (m n : ℕ) : Nat.mod m n = m % n := rfl

private theorem aImage_lt (k : ℕ) : aImage k < 6156 := by
  rw [aImage, Nat.force_eq, natMod_eq]
  exact Nat.mod_lt _ (by norm_num)

private theorem bImage_lt (k : ℕ) : bImage k < 6156 := by
  rw [bImage, Nat.force_eq, natMod_eq]
  exact Nat.mod_lt _ (by norm_num)

private theorem aImage_aImage {k : ℕ} (hk : k < 6156) : aImage (aImage k) = k := by
  have h := congrArg (fun σ : Equiv.Perm (Fin 6156) ↦ (σ ⟨k, hk⟩ : ℕ)) (pow_orderOf_eq_one a)
  simpa only [orderOf_a, pow_two, Equiv.Perm.mul_apply, Equiv.Perm.one_apply, a_apply_val] using h

private theorem iterate_three_bImage {k : ℕ} (hk : k < 6156) : bImage^[3] k = k := by
  have h := congrArg (fun σ : Equiv.Perm (Fin 6156) ↦ (σ ⟨k, hk⟩ : ℕ)) (pow_orderOf_eq_one b)
  simpa only [orderOf_b, pow_succ, pow_zero, one_mul, Equiv.Perm.mul_apply, Equiv.Perm.one_apply,
    b_apply_val, Function.iterate_succ_apply, Function.iterate_zero_apply] using h

/-- An exponent of `b` matters only modulo `3`. -/
private theorem iterate_mod_three_bImage (i : ℕ) {k : ℕ} (hk : k < 6156) :
    bImage^[i % 3] k = bImage^[i] k :=
  Function.IsPeriodicPt.iterate_mod_apply (iterate_three_bImage hk) i

/-! ### The neighbours of a point -/

private theorem image_eq_map (g : ℕ → ℕ) (l : List ℕ) : image g l = l.map g := by
  induction l with
  | nil => rw [image, List.map_nil]
  | cons y l ih =>
    -- one step of the recursion that defines `image`
    have h : image g (y :: l) = Nat.force (g y) fun z ↦ z :: image g l := by simp only [image]
    rw [h, Nat.force_eq, ih, List.map_cons]

private theorem testBit_mask (g : ℕ → ℕ) (l : List ℕ) (m : ℕ) :
    (mask g l).testBit m = true ↔ ∃ y ∈ l, g y = m := by
  induction l with
  | nil => simp [mask]
  | cons y l ih =>
    -- one step of the recursion that defines `mask`
    have h : mask g (y :: l) = mask g l ||| 1 <<< g y := by
      simp only [mask, Nat.lor_eq, Nat.shiftLeft_eq']
    rw [h, Nat.testBit_or, Bool.or_eq_true, ih, Nat.one_shiftLeft, Nat.testBit_two_pow,
      decide_eq_true_eq, List.exists_mem_cons_iff, or_comm]

/-- The numbers of the neighbours of the point `x`. -/
private noncomputable def nbr (x : ℕ) : List ℕ :=
  (row x).map bImage^[turn x]

private theorem mem_nbr {x m : ℕ} : m ∈ nbr x ↔ ∃ y ∈ row x, bImage^[turn x] y = m := by
  rw [nbr, List.mem_map]

private theorem testBit_nbrMask (g : ℕ → ℕ) (x m : ℕ) :
    (nbrMask g x).testBit m = true ↔ ∃ y ∈ nbr x, g y = m := by
  simp only [nbrMask, Nat.force_eq, testBit_mask, nbr, List.mem_map, exists_exists_and_eq_and]

private theorem testBit_nbrMask_id (x m : ℕ) :
    (nbrMask (fun z ↦ z) x).testBit m = true ↔ m ∈ nbr x := by
  rw [testBit_nbrMask, exists_eq_right]

private theorem row_eq (x : ℕ) : row x = rowRec (depth x) (first x) := by
  rw [row, Nat.force_eq, Nat.force_eq]

private theorem rowRec_zero (x : ℕ) : rowRec 0 x = cliques.flatten := by
  rw [rowRec, Nat.rec_zero]

private theorem rowRec_succ (n x : ℕ) : rowRec (n + 1) x =
    (rowRec n (first (aImage x))).map fun y ↦ aImage (bImage^[turn (aImage x)] y) := by
  rw [← image_eq_map]
  simp only [rowRec, Nat.force_eq]

private theorem lt_of_mem_rowRec {n x y : ℕ} (h : y ∈ rowRec n x) : y < 6156 := by
  cases n with
  | zero =>
    have hlt : ∀ y ∈ cliques.flatten, y < 6156 := by decide +kernel
    exact hlt y (rowRec_zero x ▸ h)
  | succ n =>
    rw [rowRec_succ] at h
    obtain ⟨z, -, rfl⟩ := List.mem_map.mp h
    exact aImage_lt _

private theorem lt_of_mem_nbr {x y : ℕ} (h : y ∈ nbr x) : y < 6156 := by
  obtain ⟨z, hz, rfl⟩ := mem_nbr.mp h
  rw [row_eq] at hz
  generalize turn x = i
  cases i with
  | zero => exact lt_of_mem_rowRec hz
  | succ i => rw [Function.iterate_succ_apply']; exact bImage_lt _

/-! ### The generators and the graph -/

/-- If `a x` follows `x` in the tree, then `a` maps the neighbours of `x` to those of `a x`. -/
private theorem nbr_aImage {x : Fin 6156} (h : isStep x (aImage x) = true) :
    nbr (aImage x) = (nbr x).map aImage := by
  rw [isStep, Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq] at h
  have hfirst : first (aImage x) = aImage x := by
    rw [first, h.1, Nat.sub_zero, iterate_three_bImage (aImage_lt x)]
  rw [nbr, row_eq, h.1, h.2, hfirst, rowRec_succ, aImage_aImage x.isLt, Function.iterate_zero,
    List.map_id, nbr, row_eq, List.map_map, Function.comp_def]

/-- Since `a` is an involution, it is enough to compare the neighbours of `x` and of `a x` at one of
the two points. -/
private theorem mem_nbr_iff_of_mem_nbr_aImage_iff {x : ℕ}
    (h : ∀ m, m ∈ nbr (aImage x) ↔ ∃ y ∈ nbr x, aImage y = m) (m : ℕ) :
    m ∈ nbr x ↔ ∃ y ∈ nbr (aImage x), aImage y = m := by
  simp only [h]
  constructor
  · exact fun hm ↦ ⟨aImage m, ⟨m, hm, rfl⟩, aImage_aImage (lt_of_mem_nbr hm)⟩
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    rwa [aImage_aImage (lt_of_mem_nbr hz)]

/-- The neighbours of `a x` are the images under `a` of the neighbours of `x`. -/
private theorem mem_nbr_aImage_iff {x : ℕ} (hx : x < 6156) (m : ℕ) :
    m ∈ nbr (aImage x) ↔ ∃ y ∈ nbr x, aImage y = m := by
  wlog hle : x ≤ aImage x generalizing x m
  · have h := mem_nbr_iff_of_mem_nbr_aImage_iff
      (this (aImage_lt x) · (by rw [aImage_aImage hx]; omega)) m
    rwa [aImage_aImage hx] at h
  have h := (Bool.and_eq_true _ _ ▸
    List.all_eq_true.mp certificate.1 x (List.mem_range.mpr hx)).1
  simp only [aCheck, Nat.force_eq, Bool.or_eq_true, Nat.blt_eq, hle.not_gt, or_false] at h
  obtain (h | h) | h := h
  · rw [nbr_aImage (x := ⟨x, hx⟩) h, List.mem_map]
  · have h1 := nbr_aImage (x := ⟨aImage x, aImage_lt x⟩) (by rwa [aImage_aImage hx])
    have h2 := mem_nbr_iff_of_mem_nbr_aImage_iff (x := aImage x)
      (fun m ↦ by rw [h1, List.mem_map]) m
    rwa [aImage_aImage hx] at h2
  · rw [← testBit_nbrMask_id, ← Nat.eq_of_beq_eq_true h, testBit_nbrMask]

/-- The generator `b` maps the neighbours of a point `x` to the neighbours of `b x`. -/
private theorem bImage_mem_nbr {x y : ℕ} (hx : x < 6156) (hy : y ∈ nbr x) :
    bImage y ∈ nbr (bImage x) := by
  have h := (Bool.and_eq_true _ _ ▸
    List.all_eq_true.mp certificate.1 x (List.mem_range.mpr hx)).2
  simp only [bCheck, Nat.force_eq, Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq] at h
  obtain ⟨hturn, hdepth⟩ | h := h
  · obtain ⟨z, hz, rfl⟩ := mem_nbr.mp hy
    have hlt : z < 6156 := lt_of_mem_rowRec (row_eq x ▸ hz)
    rw [natMod_eq, Nat.succ_eq_add_one] at hturn
    have h4 : turn x < 4 := by
      rw [turn, Nat.force_eq, natMod_eq]
      exact Nat.mod_lt _ (by norm_num)
    -- both points lie in one orbit under `b`
    have hfirst : first (bImage x) = first x := by
      rw [first, first, hturn, ← Function.iterate_succ_apply, ← iterate_mod_three_bImage _ hx,
        ← iterate_mod_three_bImage (3 - turn x) hx]
      congr 1
      omega
    have hrow : row (bImage x) = row x := by rw [row_eq, hdepth, hfirst, ← row_eq]
    rw [mem_nbr, hrow, hturn]
    exact ⟨z, hz, by rw [iterate_mod_three_bImage _ hlt, Function.iterate_succ_apply']⟩
  · rw [← testBit_nbrMask_id, ← h, testBit_nbrMask]
    exact ⟨y, hy, rfl⟩

/-- The graph on the `6156` points that the model preserves: `adj x y` says that `y` is a neighbour
of `x`. -/
private def adj (x y : Fin 6156) : Prop :=
  (y : ℕ) ∈ nbr x

/-- The model preserves the graph. -/
private theorem adj_apply {g : Equiv.Perm (Fin 6156)} (hg : g ∈ J3) (x y : Fin 6156) :
    adj (g x) (g y) ↔ adj x y := by
  have ha : ∀ x y, adj (a x) (a y) ↔ adj x y := fun x y ↦
    a.rel_apply_iff_of_imp (R := adj) (fun x y h ↦ by
      rw [adj] at h
      rw [adj, a_apply_val, a_apply_val]
      exact (mem_nbr_aImage_iff x.isLt _).mpr ⟨y, h, rfl⟩) x y
  have hb : ∀ x y, adj (b x) (b y) ↔ adj x y := fun x y ↦
    b.rel_apply_iff_of_imp (R := adj) (fun x y h ↦ by
      rw [adj] at h
      rw [adj, b_apply_val, b_apply_val]
      exact bImage_mem_nbr x.isLt h) x y
  rw [J3_def] at hg
  simpa only [Prod.smul_mk, Equiv.Perm.smul_def, eq_iff_iff] using
    TauCeti.apply_eq_of_mem_closure (f := fun p : Fin 6156 × Fin 6156 ↦ adj p.1 p.2)
      (by rintro _ (rfl | rfl) ⟨x, y⟩ <;>
        simp only [Prod.smul_mk, Equiv.Perm.smul_def, ha, hb]) hg (x, y)

/-! ### Elements of `19`-power order that fix a point -/

/-- The neighbours of the point `0` that are equal or adjacent to a given one of them form one of
the cliques of `cliques`. -/
private theorem exists_clique {y : Fin 6156} (hy : adj 0 y) :
    ∃ C ∈ cliques, ∀ z : Fin 6156, adj 0 z ∧ (z = y ∨ adj y z) ↔ (z : ℕ) ∈ C := by
  have hrow : nbr 0 = cliques.flatten := by
    have h : turn 0 = 0 ∧ depth 0 = 0 := by decide +kernel
    rw [nbr, row_eq, h.1, h.2, Function.iterate_zero, List.map_id, rowRec_zero]
  rw [adj, Fin.val_zero, hrow] at hy
  obtain ⟨C, hC, hyC⟩ := List.mem_flatten.mp hy
  refine ⟨C, hC, fun z ↦ ?_⟩
  have h := Nat.eq_of_beq_eq_true
    (List.all_eq_true.mp (List.all_eq_true.mp certificate.2 C hC) y hyC)
  have hz : (z : ℕ) ∈ C ↔ (mask (fun z ↦ z) C).testBit z = true := by
    rw [testBit_mask, exists_eq_right]
  rw [adj, adj, Fin.val_zero, hz, ← h, Nat.land_eq, Nat.lor_eq, Nat.shiftLeft_eq', Nat.testBit_and,
    Nat.testBit_or, Bool.and_eq_true, Bool.or_eq_true, testBit_nbrMask_id, testBit_nbrMask_id,
    Nat.one_shiftLeft, Nat.testBit_two_pow, decide_eq_true_eq, and_comm, Fin.ext_iff, eq_comm]

/-- The neighbours of the point `0` form fewer than `19` cliques, and each has fewer than `19`
points. -/
private theorem ncard_clique_lt :
    ((fun y ↦ {z | adj 0 z ∧ (z = y ∨ adj y z)}) '' {y | adj 0 y}).ncard < 19 ∧
      ∀ y, adj 0 y → {z | adj 0 z ∧ (z = y ∨ adj y z)}.ncard < 19 := by
  constructor
  · have hsub : (fun y ↦ {z | adj 0 z ∧ (z = y ∨ adj y z)}) '' {y | adj 0 y} ⊆
        (fun C : List ℕ ↦ {z : Fin 6156 | (z : ℕ) ∈ C}) '' (cliques.toFinset : Set (List ℕ)) := by
      rintro _ ⟨y, hy : adj 0 y, rfl⟩
      obtain ⟨C, hC, hCy⟩ := exists_clique hy
      exact ⟨C, Finset.mem_coe.mpr (List.mem_toFinset.mpr hC), Set.ext fun z ↦ (hCy z).symm⟩
    calc _ ≤ _ := Set.ncard_le_ncard hsub (Set.toFinite _)
      _ ≤ (cliques.toFinset : Set (List ℕ)).ncard := Set.ncard_image_le (Finset.finite_toSet _)
      _ < 19 := by
        rw [Set.ncard_coe_finset]
        exact (List.toFinset_card_le _).trans_lt (by decide)
  · intro y hy
    obtain ⟨C, hC, hCy⟩ := exists_clique hy
    have hlen : ∀ C ∈ cliques, C.length < 19 := by decide
    calc _ ≤ (C.toFinset : Set ℕ).ncard :=
          Set.ncard_le_ncard_of_injOn Fin.val (fun z hz ↦ by simpa using (hCy z).mp hz)
            Fin.val_injective.injOn (Finset.finite_toSet _)
      _ < 19 := by
        rw [Set.ncard_coe_finset]
        exact (List.toFinset_card_le _).trans_lt (hlen C hC)

/-- Two edges lead from the point `0` to its image under `a`, and two to its image under `b`. -/
private theorem adj_zero_and_adj :
    (adj 0 5122 ∧ adj 5122 (a 0)) ∧ adj 0 713 ∧ adj 713 (b 0) := by
  simp only [adj]
  decide +kernel

/-- The model is transitive: every point is the image of the point `0` under an element of it. -/
private theorem exists_apply_zero_eq (x : Fin 6156) : ∃ g ∈ J3, g 0 = x := by
  obtain ⟨⟨g, hg⟩, h⟩ := MulAction.exists_smul_eq J3 (0 : Fin 6156) x
  exact ⟨g, hg, by rwa [Subgroup.mk_smul, Equiv.Perm.smul_def] at h⟩

/-- The graph is connected: paths lead from the point `0` to its images under `a` and `b`, hence to
its images under all products of them, and the model is transitive. -/
private theorem reflTransGen_adj (x y : Fin 6156) : Relation.ReflTransGen adj x y := by
  have hlift {g : Equiv.Perm (Fin 6156)} (hg : g ∈ J3) {x y : Fin 6156}
      (h : Relation.ReflTransGen adj x y) : Relation.ReflTransGen adj (g x) (g y) :=
    h.lift g fun x y ↦ (adj_apply hg x y).mpr
  have hJ3 : J3.toSubmonoid = Submonoid.closure {a, b} := by
    rw [J3_def, Subgroup.closure_toSubmonoid_of_finite]
  have h0 {g : Equiv.Perm (Fin 6156)} (hg : g ∈ J3) : Relation.ReflTransGen adj 0 (g 0) := by
    rw [← Subgroup.mem_toSubmonoid, hJ3] at hg
    induction hg using Submonoid.closure_induction with
    | mem g hg =>
      obtain rfl | rfl := hg
      · exact .tail (.single adj_zero_and_adj.1.1) adj_zero_and_adj.1.2
      · exact .tail (.single adj_zero_and_adj.2.1) adj_zero_and_adj.2.2
    | one => rw [Equiv.Perm.one_apply]
    | mul g g' hg _ ih ih' =>
      rw [← hJ3, Subgroup.mem_toSubmonoid] at hg
      rw [Equiv.Perm.mul_apply]
      exact ih.trans (hlift hg ih')
  obtain ⟨g, hg, rfl⟩ := exists_apply_zero_eq x
  obtain ⟨g', hg', h⟩ := exists_apply_zero_eq (g⁻¹ y)
  obtain rfl : g (g' 0) = y := Equiv.Perm.eq_inv_iff_eq.mp h
  exact hlift hg (h0 hg')

/-- An element of the model of `19`-power order that fixes a point is trivial: it fixes the
neighbours of every point that it fixes, and the graph is connected. -/
private theorem eq_one_of_apply_eq {h : Equiv.Perm (Fin 6156)} (hh : h ∈ J3) {n : ℕ}
    (hn : h ^ 19 ^ n = 1) {x : Fin 6156} (hx : h x = x) : h = 1 := by
  refine Equiv.ext fun y ↦ ?_
  rw [Equiv.Perm.one_apply]
  induction reflTransGen_adj x y with
  | refl => exact hx
  | @tail y z _ hyz hy =>
    obtain ⟨g, hg, rfl⟩ := exists_apply_zero_eq y
    obtain ⟨z, rfl⟩ := g.surjective z
    have h1 : (g⁻¹ * h * g⁻¹⁻¹) • z = z :=
      MulAction.smul_eq_of_rel_of_ncard_lt (n := n) (by decide : Nat.Prime 19)
        (by rw [conj_pow, hn, mul_one, mul_inv_cancel])
        (by simpa only [Equiv.Perm.smul_def] using
          adj_apply (mul_mem (mul_mem (inv_mem hg) hh) (inv_mem (inv_mem hg))))
        (by simpa only [Equiv.Perm.smul_def, inv_inv, Equiv.Perm.mul_apply,
          Equiv.Perm.inv_eq_iff_eq] using hy)
        (Set.toFinite _) ncard_clique_lt.1 ((adj_apply hg 0 z).mp hyz)
        (ncard_clique_lt.2 z ((adj_apply hg 0 z).mp hyz))
    simpa only [Equiv.Perm.smul_def, inv_inv, Equiv.Perm.mul_apply,
      Equiv.Perm.inv_eq_iff_eq] using h1

end J3

/-- The square of `19` does not divide the order of the permutation model of the third Janko
group: otherwise it would divide the number `6156 = 19 * 324` of points. -/
theorem not_nineteen_sq_dvd_natCard_J3 : ¬ 19 ^ 2 ∣ Nat.card J3 := by
  intro h
  have h1 := MulAction.dvd_natCard_of_forall_eq_one_of_smul_eq (X := Fin 6156)
    (fun g x hg hgx ↦ Subtype.ext (J3.eq_one_of_apply_eq g.property (n := 2)
      (by rw [← Subgroup.coe_pow, hg, Subgroup.coe_one])
      (by rwa [Subgroup.smul_def, Equiv.Perm.smul_def] at hgx))) h
  rw [Nat.card_fin] at h1
  norm_num at h1

/-- An element of the model of `J₃` whose order is a power of `19` and that commutes with
`a * b`, an element of order `19`, is a power of `a * b`. -/
theorem J3.mem_zpowers_a_mul_b_of_commute {g : Equiv.Perm (Fin 6156)} (hg : g ∈ J3)
    (hc : Commute g (a * b)) {n : ℕ} (hn : g ^ 19 ^ n = 1) : g ∈ Subgroup.zpowers (a * b) := by
  have : Fact (Nat.Prime 19) := ⟨by decide⟩
  -- Apply the lemma to `g` and `a * b` as elements of the group `J3`.
  have h := Commute.mem_zpowers_of_not_sq_dvd_natCard (g := (⟨g, hg⟩ : J3))
    (c := ⟨a * b, mul_mem a_mem b_mem⟩)
    (Subtype.ext (by simpa only [Subgroup.coe_mul] using hc.eq))
    (Subtype.ext (by rw [Subgroup.coe_pow, hn, Subgroup.coe_one]))
    ((Subgroup.orderOf_mk _ _).trans orderOf_a_mul_b).symm.dvd
    not_nineteen_sq_dvd_natCard_J3
  simpa only [Subgroup.mem_zpowers_iff, Subtype.ext_iff, Subgroup.coe_zpow] using h

/-- The Sylow `19`-subgroups of the permutation model of the third Janko group have order `19`. -/
theorem natCard_eq_nineteen_of_sylow_J3 (P : Sylow 19 J3) : Nat.card P = 19 :=
  have : Fact (Nat.Prime 19) := ⟨by decide⟩
  P.card_eq_of_dvd_of_not_sq_dvd
    (J3.orderOf_a_mul_b ▸ Subgroup.orderOf_dvd_natCard J3 (mul_mem J3.a_mem J3.b_mem))
    not_nineteen_sq_dvd_natCard_J3

end TauCeti.Sporadic
