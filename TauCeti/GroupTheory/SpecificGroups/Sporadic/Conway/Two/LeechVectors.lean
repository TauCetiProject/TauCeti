/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SpecificGroups.Sporadic.Conway.Sextet
public import TauCeti.GroupTheory.SpecificGroups.Sporadic.Conway.Two.Basic
import TauCeti.Data.Int.Digits
import TauCeti.Data.Nat.Bit.Pack
import TauCeti.GroupTheory.GroupAction.Primitive.Basic
import TauCeti.GroupTheory.SpecificGroups.Sporadic.Conway.Two.Primitive

/-!
# The permutation model of `Co₂` acting on the Leech lattice

Let `v = (2, 2, 0, …, 0)`, a minimal vector of the Leech lattice `Λ`. Conway's second group is,
by its original definition, the stabilizer of `v` in the isometry group `Co₀` of `Λ`, and it
permutes the `2300` pairs `{w, v - w}` of minimal vectors of `Λ` with sum `v`. This file connects
the permutation model `TauCeti.Sporadic.Co2` on `2300` points with the lattice along these lines.
It gives

* two isometries `Co2.leechIsometryA` and `Co2.leechIsometryB` of `Λ` that fix `v`, and
* a family `Co2.leechVector` of `2300` vectors of the ambient space, indexed by the points of the
  model,

such that the two isometries permute the vectors up to sign in the way the generators `Co2.a`
and `Co2.b` of the model permute the points: `leechIsometryA (leechVector k)` is
`leechVector (a k)` or its negative, and likewise for `b`. Vectors of distinct points are neither
equal nor opposite, so the pairs `±leechVector k` are `2300` objects permuted by the two
isometries as the points are permuted by the generators.

## The data

Each isometry is the product `ξ ξ' ε π` of two of Conway's sextet isometries
(`TauCeti.Sporadic.Co0.sextetIsometry`), the sign change on a Golay codeword and a coordinate
permutation by an automorphism of the Golay code. The vectors were computed as the differences
`w - (v - w)` of the two members of the pairs above, in one of the two orders, numbered by an
isomorphism between an orbital graph of the model and the corresponding graph on the pairs; the
isometries were found from the permutations they have to induce on these pairs. None of this is
needed for the proofs, which only use the properties stated above.

## The verification

Four times each isometry has an integer matrix with small entries, which the kernel compares
with the images of the coordinate vectors under the product of the four factors. The vectors have
integer coordinates between `-4` and `3`, stored in a table. That the image of the vector of the
point `k` is, up to sign, the vector of the image of `k` is then a statement about integer
vectors, and the kernel checks it for all `k` after packing each vector `c` into the single
integer `∑ i, c i * 4096 ^ i`; signed digits of absolute value below `4096` determine the integer
(`Int.sum_mul_eq_mul_of_sum_mul_sum_range_mul_pow_eq`). The tables store every coordinate plus `4`,
and the kernel compares the packed vectors with this offset: it then only computes with natural
numbers, which it multiplies and adds in one step.

That vectors of distinct points are neither equal nor opposite needs no computation beyond one
coordinate: being equal or opposite is an equivalence relation on the points that the generators
of the model preserve, the model is primitive, and the vectors of the points `0` and `1` are
neither equal nor opposite.

## Main declarations

* `TauCeti.Sporadic.Co2.fixedVector`: the minimal vector `(2, 2, 0, …, 0)` of the Leech lattice.
* `TauCeti.Sporadic.Co2.leechLattice_form_fixedVector_fixedVector`,
  `TauCeti.Sporadic.Co2.coe_fixedVector_ne_zero`: it has inner product `4` with itself and is
  not zero.
* `TauCeti.Sporadic.Co2.leechIsometryA`, `TauCeti.Sporadic.Co2.leechIsometryB`: the two
  isometries.
* `TauCeti.Sporadic.Co2.leechVector`: the `2300` vectors.
* `TauCeti.Sporadic.Co2.matrixA`, `TauCeti.Sporadic.Co2.matrixB`: four times the matrices of the
  two isometries, with `TauCeti.Sporadic.Co2.leechIsometryA_apply_single` and
  `TauCeti.Sporadic.Co2.leechIsometryB_apply_single` the evaluation of the isometries on the
  coordinate vectors.
* `TauCeti.Sporadic.Co2.leechIsometryA_apply_fixedVector`,
  `TauCeti.Sporadic.Co2.leechIsometryB_apply_fixedVector`: the isometries fix `(2, 2, 0, …, 0)`.
* `TauCeti.Sporadic.Co2.leechIsometryA_apply_leechVector`,
  `TauCeti.Sporadic.Co2.leechIsometryB_apply_leechVector`: they permute the vectors up to sign as
  the generators of the model permute the points.
* `TauCeti.Sporadic.Co2.leechVector_eq_or_eq_neg_iff`: vectors of distinct points are neither
  equal nor opposite.

## References

* J. H. Conway, *A group of order 8,315,553,613,086,720,000*, Bull. London Math. Soc. **1**
  (1969), 79–88.
* J. H. Conway and N. J. A. Sloane, *Sphere Packings, Lattices and Groups*, Chapter 10, §3.3.
* R. A. Wilson, *The Finite Simple Groups*, §5.4.
-/

public section

namespace TauCeti.Sporadic.Co2

open BinaryGolay IntegralLattice Co0

noncomputable section

/-! ### The fixed vector -/

/-- **The fixed vector** `(2, 2, 0, …, 0)`, a minimal vector of the Leech lattice. The two
isometries `Co2.leechIsometryA` and `Co2.leechIsometryB` fix it. -/
def fixedVector : leechLattice :=
  ⟨fun k ↦ (leechPairVector 0 1 1 1 k : ℚ) / 2, (leechPairVector_mem (by decide) 1 1).1⟩

/-- The fixed vector is `2 e₀ + 2 e₁`. -/
theorem coe_fixedVector :
    (fixedVector : Fin 24 → ℚ) = (2 : ℚ) • (Pi.single 0 1 + Pi.single 1 1) := by
  funext k
  rw [fixedVector]
  by_cases hk : k = 0 <;> by_cases hk' : k = 1 <;> norm_num [leechPairVector_apply, hk, hk']

/-- The inner product of the fixed vector `(2, 2, 0, …, 0)` with a vector `y` is the sum of the
first two coordinates of `y`. -/
theorem leechLattice_form_fixedVector (y : Fin 24 → ℚ) :
    leechLattice.form (fixedVector : Fin 24 → ℚ) y = y 0 + y 1 := by
  rw [fixedVector, leechLattice_form_leechPairVector_div_two (by decide)]
  simp

/-- The fixed vector has norm `4`: it is a minimal vector of the Leech lattice. -/
theorem fixedVector_mem_vectorsOfNorm : fixedVector ∈ leechLattice.vectorsOfNorm 4 := by
  have h01 : (0 : Fin 24) ≠ 1 := by decide
  obtain ⟨v, hv, hve⟩ := leechPairVector_mem_image_vectorsOfNorm h01 1 1
  have hfv : fixedVector = v := by
    rw [fixedVector]
    exact Subtype.ext hve.symm
  rwa [hfv]

/-- The fixed vector `(2, 2, 0, …, 0)` has inner product `4` with itself. -/
theorem leechLattice_form_fixedVector_fixedVector :
    leechLattice.form (fixedVector : Fin 24 → ℚ) fixedVector = 4 :=
  (leechLattice.norm_apply _).symm.trans (mem_vectorsOfNorm.mp fixedVector_mem_vectorsOfNorm)

/-- The fixed vector `(2, 2, 0, …, 0)` is not zero. -/
theorem coe_fixedVector_ne_zero : (fixedVector : Fin 24 → ℚ) ≠ 0 := fun h ↦ by
  simpa [h] using leechLattice_form_fixedVector_fixedVector

/-! ### Integer vectors as signed digits -/

/-- The integer with the signed digits `x 0, …, x 23` in base `4096`. -/
private def pack (x : ℕ → ℤ) : ℤ :=
  ∑ i ∈ Finset.range 24, x i * 4096 ^ i

/-- An isometry `g` of the Leech lattice for which `4 g` has the integer matrix `m` maps an
integer vector `x` to `s / 4` times an integer vector `y` as soon as the packed product of `m`
and `x` is `s` times the packed vector `y`. -/
private theorem apply_intCast_eq_of_sum_mul_pack_eq {g : Co0} {m : ℕ → ℕ → ℤ} {x y : ℕ → ℤ}
    {s : ℤ} (hg : ∀ j i : Fin 24, g (Pi.single j 1) i = (m j i : ℚ) / 4)
    (hm : ∀ j i, |m j i| ≤ 4) (hx : ∀ j, |x j| ≤ 4) (hy : ∀ i, |y i| ≤ 4) (hs : |s| ≤ 4)
    (h : ∑ j ∈ Finset.range 24, x j * pack (m j) = s * pack y) :
    g (fun i : Fin 24 ↦ (x i : ℚ)) = fun i : Fin 24 ↦ (s : ℚ) / 4 * (y i : ℚ) := by
  funext i
  -- The coordinates are signed digits in base `4096` of the packed vectors.
  simp only [pack] at h
  have hi := congrArg (Int.cast (R := ℚ))
    (Int.sum_mul_eq_mul_of_sum_mul_sum_range_mul_pow_eq (B := 4) (fun j _ i _ ↦ hm j i)
      (fun j _ ↦ hx j) (fun i _ ↦ hy i) hs (by norm_num) h i.isLt)
  rw [← Fin.sum_univ_eq_sum_range (fun j ↦ x j * m j i) 24] at hi
  push_cast at hi
  -- By linearity, `g x` is the combination of the images of the coordinate vectors.
  conv_lhs => rw [pi_eq_sum_univ' fun i : Fin 24 ↦ (x i : ℚ)]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hg,
    mul_div_assoc', ← Finset.sum_div, hi]
  ring

/-- A vector whose coordinates are stored as the natural numbers `f i`, with the offset `4`, is
packed into the difference of the packed `f` and four times the packed all-ones vector. -/
private theorem pack_sub_four (f : ℕ → ℕ) :
    pack (fun i ↦ (f i : ℤ) - 4) = Nat.packRow 12 f 24 - 4 * Nat.packRow 12 (fun _ ↦ 1) 24 := by
  simp only [pack, Nat.packRow_eq_sum, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum,
    one_mul]
  push_cast
  norm_num

/-! ### The two isometries -/

/-- The first sextet of the first isometry, as the labelling of the coordinates by its six
tetrads. -/
private def sextetA₁ : Fin 24 → Fin 6 :=
  ![0, 0, 1, 2, 3, 2, 3, 2, 1, 3, 1, 4, 5, 2, 4, 5, 3, 4, 4, 5, 0, 0, 1, 5]

/-- The labelling `sextetA₁` is a sextet of the Golay code. -/
private theorem isSextet_sextetA₁ : IsSextet sextetA₁ := by
  decide +kernel

/-- The second sextet of the first isometry. -/
private def sextetA₂ : Fin 24 → Fin 6 :=
  ![0, 1, 2, 0, 2, 1, 0, 3, 4, 2, 3, 4, 2, 3, 4, 3, 1, 1, 0, 4, 5, 5, 5, 5]

/-- The labelling `sextetA₂` is a sextet of the Golay code. -/
private theorem isSextet_sextetA₂ : IsSextet sextetA₂ := by
  decide +kernel

/-- The Golay codeword on which the first isometry changes signs. -/
private def signsA : Fin 24 → ZMod 2 :=
  ![1, 0, 1, 1, 0, 0, 0, 1, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1]

/-- The word `signsA` is a Golay codeword: it satisfies the parity checks of the code. -/
private theorem signsA_mem : signsA ∈ BinaryGolay.code := by
  rw [← checkedBy_generator, Matrix.mem_checkedBy_iff, generator_def, funext₂ block_apply]
  decide +kernel

/-- The coordinate permutation of the first isometry. -/
private def permA : Equiv.Perm (Fin 24) where
  toFun := ![23, 22, 8, 10, 4, 12, 14, 11, 15, 13, 6, 5, 2, 18, 16, 7, 0, 17, 21, 19, 1, 20, 9, 3]
  invFun := ![16, 20, 12, 23, 4, 11, 10, 15, 2, 22, 3, 7, 5, 9, 6, 8, 14, 17, 13, 19, 21, 18, 1, 0]
  left_inv := by decide
  right_inv := by decide

/-- The permutation `permA` preserves the Golay code. -/
private theorem permA_mem :
    permA ∈ AdditiveCode.permutationAut BinaryGolay.code.toAddSubgroup := by
  decide +kernel

/-- **The isometry of the Leech lattice realizing `Co2.a`**: the product of two of Conway's
sextet isometries, the sign change on a Golay codeword and a coordinate permutation. It fixes
`Co2.fixedVector` (`Co2.leechIsometryA_apply_fixedVector`) and permutes the vectors
`Co2.leechVector k` up to sign as `Co2.a` permutes the points `k`
(`Co2.leechIsometryA_apply_leechVector`). -/
def leechIsometryA : Co0 :=
  sextetIsometry isSextet_sextetA₁ 0 * sextetIsometry isSextet_sextetA₂ 0 *
    signChangeHom (Multiplicative.ofAdd ⟨signsA, signsA_mem⟩) *
    coordPermHom ⟨permA, permA_mem⟩

/-- The matrix of `4 • leechIsometryA`, packed: field `24 * j + i` of width `3` is the
coordinate `i` of the image of `4 eⱼ`, plus `4`. The body is exposed because the exposed body of
`Co2.matrixA` reads it. -/
@[expose] def matrixATable : ℕ :=
  Nat.ofDigits (2 ^ 368)
    [0x64b64b24b239559268e4764724b238e5914564ae47b4b258e59248e4ae4724723965924976764b24b258e39248f6,
     0xdb2b6e4724b13963d248e4ae4b247259639144e46e4b247a34e59248e46e4b246a3ce59248e4ae4b22b238e38a49,
     0x5248e492d8eb8dc72c76d71d92d8eb95cb1c75bb2b7647227259658a48e491b95b95cb2c76d72b92d95d8dc72c6d,
     0x2cb5db1d764bb4723963924964b727247238e39248e492d95d95cb1c6eb71d92d8ed96cb2caed72b6e4724b33963,
     0x000000000000000000000000000091b8ed95cb2c6ddb1db64b24b239759228e4b567247238e39248e492d95b96cb]

/-- **Four times the matrix of `Co2.leechIsometryA`**: `matrixA j i` is the coordinate `i` of the
image of `4 eⱼ` (`Co2.leechIsometryA_apply_single`), an integer read from `Co2.matrixATable`.
The body is exposed so that importing modules can compute with the matrix. -/
@[expose] def matrixA (j i : ℕ) : ℤ :=
  (Nat.readField 3 matrixATable (24 * j + i) : ℤ) - 4

/-- **The matrix of `Co2.leechIsometryA`**: the coordinate `i` of the image of the coordinate
vector `eⱼ` is `matrixA j i / 4`. The three factors of the isometry that act first map `eⱼ` to
an explicit vector (`Co0.sextetIsometry_single`), and the kernel evaluates the fourth on it. -/
theorem leechIsometryA_apply_single (j i : Fin 24) :
    leechIsometryA (Pi.single j 1) i = (matrixA j i : ℚ) / 4 := by
  revert j i
  simp only [leechIsometryA, Isometry.mul_apply, coordPermHom_single, signChangeHom_single,
    sextetIsometry_single isSextet_sextetA₂, sextetIsometry_apply isSextet_sextetA₁]
  decide +kernel

/-- The isometry `Co2.leechIsometryA` fixes the minimal vector `(2, 2, 0, …, 0)`. -/
@[simp]
theorem leechIsometryA_apply_fixedVector :
    leechIsometryA (fixedVector : Fin 24 → ℚ) = fixedVector := by
  rw [coe_fixedVector]
  funext i
  revert i
  simp only [leechIsometryA, Isometry.mul_apply, sextetIsometry_apply, signChangeHom_apply,
    coordPermHom_apply]
  decide +kernel

/-- The first sextet of the second isometry, as the labelling of the coordinates by its six
tetrads. -/
private def sextetB₁ : Fin 24 → Fin 6 :=
  ![0, 0, 1, 2, 3, 0, 4, 2, 4, 5, 5, 1, 3, 2, 4, 1, 1, 5, 3, 5, 2, 0, 3, 4]

/-- The labelling `sextetB₁` is a sextet of the Golay code. -/
private theorem isSextet_sextetB₁ : IsSextet sextetB₁ := by
  decide +kernel

/-- The second sextet of the second isometry. -/
private def sextetB₂ : Fin 24 → Fin 6 :=
  ![0, 1, 2, 3, 4, 4, 1, 1, 5, 3, 2, 1, 5, 0, 0, 2, 0, 4, 3, 5, 3, 4, 2, 5]

/-- The labelling `sextetB₂` is a sextet of the Golay code. -/
private theorem isSextet_sextetB₂ : IsSextet sextetB₂ := by
  decide +kernel

/-- The Golay codeword on which the second isometry changes signs. -/
private def signsB : Fin 24 → ZMod 2 :=
  ![1, 1, 1, 0, 1, 0, 1, 1, 0, 1, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0]

/-- The word `signsB` is a Golay codeword: it satisfies the parity checks of the code. -/
private theorem signsB_mem : signsB ∈ BinaryGolay.code := by
  rw [← checkedBy_generator, Matrix.mem_checkedBy_iff, generator_def, funext₂ block_apply]
  decide +kernel

/-- The coordinate permutation of the second isometry. -/
private def permB : Equiv.Perm (Fin 24) where
  toFun := ![17, 4, 10, 16, 20, 18, 11, 21, 2, 23, 7, 12, 13, 15, 0, 22, 9, 6, 14, 3, 1, 19, 8, 5]
  invFun := ![14, 20, 8, 19, 1, 23, 17, 10, 22, 16, 2, 6, 11, 12, 18, 13, 3, 0, 5, 21, 4, 7, 15, 9]
  left_inv := by decide
  right_inv := by decide

/-- The permutation `permB` preserves the Golay code. -/
private theorem permB_mem :
    permB ∈ AdditiveCode.permutationAut BinaryGolay.code.toAddSubgroup := by
  decide +kernel

/-- **The isometry of the Leech lattice realizing `Co2.b`**: the product of two of Conway's
sextet isometries, the sign change on a Golay codeword and a coordinate permutation. It fixes
`Co2.fixedVector` (`Co2.leechIsometryB_apply_fixedVector`) and permutes the vectors
`Co2.leechVector k` up to sign as `Co2.b` permutes the points `k`
(`Co2.leechIsometryB_apply_leechVector`). -/
def leechIsometryB : Co0 :=
  sextetIsometry isSextet_sextetB₁ 0 * sextetIsometry isSextet_sextetB₂ 0 *
    signChangeHom (Multiplicative.ofAdd ⟨signsB, signsB_mem⟩) *
    coordPermHom ⟨permB, permB_mem⟩

/-- The matrix of `4 • leechIsometryB`, packed: field `24 * j + i` of width `3` is the
coordinate `i` of the image of `4 eⱼ`, plus `4`. The body is exposed because the exposed body of
`Co2.matrixB` reads it. -/
@[expose] def matrixBTable : ℕ :=
  Nat.ofDigits (2 ^ 368)
    [0x24966aec92595c92552472b923b6cb236ec76b964aea9234ec92392496476c9258dc9239368e4adc92396c925936,
     0xcaddd6476c92396a9259249646dcd2395c9238a48f46ec9238dc915924b1d92376cb256dcaeb8e4b6c93395cd239,
     0x925924b2d923adcb25b6cb6b8e4b6cd258ec9258a472d92575c723aecaeb964b5c8a38dc8a592472d9236ecb2376,
     0x23b5c6eb962aec92595c925d24b2b9256ec72576c6ebb2b92375cb25aec6dd8e4b6c91395c5239248e475a92555c,
     0x0000000000000000000000000000974b5c92596c91392456476c92396e925924964b5c9a38dc9a592471b9236dcb]

/-- **Four times the matrix of `Co2.leechIsometryB`**: `matrixB j i` is the coordinate `i` of the
image of `4 eⱼ` (`Co2.leechIsometryB_apply_single`), an integer read from `Co2.matrixBTable`.
The body is exposed so that importing modules can compute with the matrix. -/
@[expose] def matrixB (j i : ℕ) : ℤ :=
  (Nat.readField 3 matrixBTable (24 * j + i) : ℤ) - 4

/-- **The matrix of `Co2.leechIsometryB`**: the coordinate `i` of the image of the coordinate
vector `eⱼ` is `matrixB j i / 4`. The three factors of the isometry that act first map `eⱼ` to
an explicit vector (`Co0.sextetIsometry_single`), and the kernel evaluates the fourth on it. -/
theorem leechIsometryB_apply_single (j i : Fin 24) :
    leechIsometryB (Pi.single j 1) i = (matrixB j i : ℚ) / 4 := by
  revert j i
  simp only [leechIsometryB, Isometry.mul_apply, coordPermHom_single, signChangeHom_single,
    sextetIsometry_single isSextet_sextetB₂, sextetIsometry_apply isSextet_sextetB₁]
  decide +kernel

/-- The isometry `Co2.leechIsometryB` fixes the minimal vector `(2, 2, 0, …, 0)`. -/
@[simp]
theorem leechIsometryB_apply_fixedVector :
    leechIsometryB (fixedVector : Fin 24 → ℚ) = fixedVector := by
  rw [coe_fixedVector]
  funext i
  revert i
  simp only [leechIsometryB, Isometry.mul_apply, sextetIsometry_apply, signChangeHom_apply,
    coordPermHom_apply]
  decide +kernel

/-! ### The vectors -/

/-- The digits `0, …, 149` in base `2 ^ 368` of the table of the vectors. -/
private def vectorDigits₀ : List ℕ :=
  [0xa4926924ca49249a4ca4926924ca49248a44a4d24924d149225248a49a45245249349269a4924924924924924832,
   0x4ca49249b45229a49249a4924994d269a49248a4934922d24d249348a4934922d245249148a4934926d24d249148,
   0x9349a4d24924514926d249a49269245a49249a45a4924994d228a49248a4924924924924924816926924da49248a,
   0x265248a49a4d24d249149268a49a4524d249149228a49249b4d268a49248a49a4d24d249349228a4934926524524,
   0x49149229a49a4d245249149269a4d249245349265249a4d24924534922d249a4d24924d34922d248a4d24924d349,
   0xda49249a44a4d24924d14926d248a4934926d245249348a49a4d245249349229a49249b45268a49249a49a452452,
   0x945269a49249a49249b4d229a49248a49269245a49248a4da49249241249249249169249945228a49249a4926924,
   0x69244a49248a45a49269244a49249a4da4934926524d249149a49349225245249149a4934922524d249349a49249,
   0xaed76baedb5b75b6eb9349248969149248a49249241249249249329a4524d249349268a4d249245149225249a492,
   0x5dd268a49249149148a475b6eb76daed6ebb5d9a49349a4924d349a4aedb6badbadd6ddaeb9929249249a69249a4,
   0xb6eb926924922d245228a4b6daddadbadbaebaebd24d248a4da49248a46edaddaddb6b76b6ebb5bb5b76daedb6d7,
   0xb5d75d926d129149249248a4926d369149249248a4addaedaedaeb6dbaeb9249a68a49229228a4b5db5daddadd75,
   0xa49248a46eb6dd76baed76d75d9269249265245228a46db75d76daebaddb5d9249a69a49269269a475b6ed75dadd,
   0x4924d149a4addaebaddadbb6d6ebd269a49249149348a46dd75baddadb6ebaebb6b6dd76db5daedb5dd24d248a44,
   0x9249249224a49349249b69349249a476bb6b75db6daddb5d9b29249248a69249a476b76b76baebb5b75d9a49149a,
   0xdb76badbb6db5d924d249269229144a4aedaebb5bb6badb6eb934ca49249244a48a476bb5badbb5b6db6ebd34914,
   0xd6edb5dadd6eb6eb9a48a4934524924da4aebb5daedadb6ed6eb6db6db6ddb6db6db5d9249249349a49b69a475d6,
   0xca49269229248a48a46ddaddb5badb6dd6eb9249269249945244a4adb6ddaddb5badb6eb924934924d128a48a4ae,
   0x5d924934924d369a49a475dadd76db6d75db5d9249269249b4d24da4b5b6dd6ebaedb5bb5dca49229269248a48a4,
   0xb6eb9249249348a49969a4b5dadbb6db5b6eb6eb76d75d75daedb6bb5d9a49a4934d24924da476baed6edaebb6db,
   0x9224a4aed75b76bb6db5db5d9344a4924924da49a476b6eb6ebb5d75db5d924d249229229344a4adbadbadbaed6e,
   0xedaed75dd34934924924922ca476daebb5dadb75baeb934da49249245a48a4aebb5baddaebb5baebd14934924924,
   0xbb5d76baeb9249349245368a49a4924d24922922914ca475b76b6edb5baed75d9249249348a48b69a46dd76b75ba,
   0x924894524ca46dbb6daddb5b75daebca49269269249a48a4aedaedb6bb5b76daeb9a49a49345249245a4aeb75dad,
   0x229229249a48a4b5d76d76db6dadb75d9249269248b4d245a475bb6d6ebaed6dd75dadd76db5badbb5baeb924926,
   0x4d24926922934ca49249349245129a48a476db5d76bb6baed75d9a48a4934d249245a476b6ed6dbb6daeb75dca49,
   0xaeb6eb6edaedadd75dd14914924924922ca4b5bb6baebadb76baeb9249249349a48969a4addb6bb5db6d76baeb92,
   0xa4aeb6dbb6badb6dbaeb9969249248a69249a4aebadbb5db5d75d6eb76d75b76dadd6dd75d9345a4924924ca49a4,
   0x69a49a49148a4924d349a475d75b6ebb6d76b75dd229a49249149148a4b5daeb6ebb6daedb5d9349249929149248,
   0x75b6eb9265329349249249a46ebb6db5baeb6ebaebd24d249a4ca49248a4b6bb6db5db5bb6b6eb926924922524d2,
   0x5daddb5d9249a29a49229228a46dd6ed6ebb6bb5d75db5baedb5bb5d6dbaeb9249a28a49269269a4adbb5db6bb6b,
   0x6d24d269a46ed76d6edb6d6edb5dd24d249a45a49248a4b6d76d6ebaddb6d75d9265169349249249a475d75d6dbb,
   0x8b29349249a46db6ebb5bb5b76b6ebd228a49249149348a4adbb5bb5bb5baedaeb9a49348a4924d149a492692492,
   0x249248a29249a46edadbaedb5baddaeb76d6db6edb6badbb5d9b69249249a69249a476dadb6dbaedb5d75d934924,
   0xb75b75bb6baebb5dd228a49249349349a475baeb75bb6b76d75d9349248b29149248a46ed6dbadbaddb5b6eb9929,
   0xaedb6daebaedb6b6ebd245249a45a49249a476db6daedb5d6ebaeb926924926d24d228a49a49149a49245349a4b5,
   0xa4adb6ed75bb6d6ddb5d75daedaebb5bb5b6eb9249a29a49229269a46ddb5dadbb6dadbaeb926d169349249248a4,
   0xd75dd245249a4ca49249a476b76d75badb6edb5d926d329349249248a4b5b75d76bb5b75d75d9249a28a49269228,
   0xaebaebd229a49249349149a46ddb5baebb5d76d6eb9a49349a49245149a4926924922524d228a4aeb76d75db6bb6,
   0xed6db6ebb6b6db75db6d75b75d9b29249249a29249a4b6badb76baeb6ddb5d9349249929349249a4add6ebaebb5d,
   0x49a48928a4adb76b6ebaeb76db5dd14914924924926da4b6baebaedaddadb6eb934da4924924ca48a46edb5bb6da,
   0x914524924da46ed75db6bb5baeb6eb9249349245329a49a4924d249229269144a4b5d76b75db5d76db5d92492493,
   0x6daebadd6db6eb924926924894d244a4addb6db6db5dadd6ebda49229229249a49a46ebaedadbb5daed6eb9a49a4,
   0xd6ed76bb6b76bb5dda49269269249a49a475b76d6ddb6b75bb5d9249269248b4524da4b5db6d75baebb5db5d6db7,
   0x6dbb6baedb6baeb6eb924d249269269344a49249349245168a48a4b6bb5d6dbb6d76db5d9a48a4914d24924da4b6,
   0x5d9345a49249245a49a46ed6eb75daeb75db5dd34934924924926da475db6bb5baddaeb6eb9249249348a48b28a4,
   0x4ca46ebaebaebb6d75baeb934ca4924924da48a4b6db5bb6bb5db5baebd149349249249265a4b6b75b6ddadbb5db,
   0x9245a46edb5db5daddb6daebadd6db76db6b6ed75d9249249348a49928a4b5b6db6dbadd6ed75d924d2492692691,
   0xddb5daeb924926924994d24ca46dd6ddb6db5d75baeb924934924d169a48a46eb6edaedadbb6baeb9a48a4914524,
   0xdb6badd75d9249269249b45245a475d6dd75baeb6db75dda49269229248a49a4da49229269248a49a4adbaddaeba,
   0xaddb5db6baebb6b75d6edaeb6eb75d9a49a4914d249245a4b6daed75daed6ed75d924934924d328a49a4b5badd6d,
   0xa49249244a49a4b6d6eb75bb5badd75d924d24922926934ca46ddadbb6baebb6baeb9249249349a49b28a475badb,
   0x69249249a29249a46eb76bb5db5dadbaeb9349249b69149248a4d349149249249265a46eb75b6dbb6b6dd75d9344,
   0x75db5b6ddaeb6edb5dd269a49249349349a4b5d6eb6ddaebb6b75d9a49348a49245349a46ebb6bb6badbb5d6eb99,
   0xa475bb5db6dadbadbaeb9269249265245269a476baddb6badd76b6ebd245248a44a49249a4aebaddb6db6daebaeb,
   0x69a4b5d6ed6edadb6ddb5d9265369149249249a49265129149249249a46dbaedb5daedb5b6eb9249a69a49269228,
   0x76d75dd245248a4da49249a4aed6dd6dbaebaedb5d926924922d245269a4add75d6ddaed75d75d9249a68a492292,
   0xed6dbb5d9a49148a49245149a46dbaebb6dadd6edaebd268a49249349149a4adb75bb6daddb6b6eb76d6dd6ddb5b,
   0x49a29248a4b6d6dbaddb6d6dbaeb9349248969349249a4b6db6b6edb6b75d75d9b69249248a29249a4b6d76b6dba,
   0x76bb5d6edb5dd269a49249349148a4adb6eb76bb5db6b75d9349248929349248a4b6dadbaebaeb75d6eb9b692492,
   0x6dadbadb76d6ebd245248a4ca49248a4aed76daddb6baedaeb926924926d245268a49a49348a49245148a46dbb5b,
   0xbaed76bb5badbb5dadd6edadbb6d75d6eb9249a29a49269229a4b5d75daebb5b6ddaeb9265169149249248a476d7,
   0xd245248a45a49248a4aebb6d76baedaebb5d9265329149249248a46dbb5d75bb6db5b75d9249a28a49229268a475,
   0xebd268a49249349348a4b5d75badbb6bb6b6eb9a49148a49245348a49269249225245268a476bb6d76db5d76b75d,
   0xd6eb6ebadb76db5bb5d75d9969249248a29248a46eb6db75baddadbb5d9349249b29149249a475daebadbb6b6eda,
   0x9b29a475bb6b6dbaddb6bb5dd349349249249264a46eb6ebaddaeb6dd6eb9345a49249244a48a4b6d75bb5dadbad,
   0x249244a4b6db5db5bb6d6ed6eb9249349245169a49a4924d24926926934da46ddb6b76db6bb6bb5d9249249348a4,
   0xbaebadd6eb9249269248b45244a475d76db5db6b6db6ebda49269269248a48a4b6b6edaebb6b6eb6eb9a48a4914d,
   0x75bb5db6db5dda49229229248a48a4adbb6d6edb5db5db5d924926924894d24da46dd76d76badd75bb5db5bb6dad,
   0x6baddb5d6ed6eb924d24922926914da49249349245328a48a46eb75d6ebb5bb6bb5d9a49a49145249244a46edaed,
   0x4da4924924da49a4b6daeb76daddb5bb5dd149149249249264a4add76bb6baeb6ed6eb9249249349a49929a4b5b7,
   0xb6b6ebadbb5bb5daeb9344a49249245a48a46ed75bb5bb6b75daebd34914924924926ca46ebb5b6edaed75bb5d93,
   0xa4b6d75db6daeb76baeb75dadb75db5daeb75d9249249349a48b29a46dbadb6ebaebaeb75d924d249229269345a4,
   0xbaeb9249269249b4524ca4b5daddb5db6bb5daeb924934924d329a48a4b6baedaddaed76daeb9a49a4914d24924c,
   0x6db75d924926924994d245a4addadd76baddadd75dda49229269249a48a4da49269229249a48a475b6ddadbaeb75,
   0x6b76daeb6ebb5d6ddaddaed75d9a48a4914524924ca46ed6ed76dadbaeb75d924934924d168a49a46db6dd6edb5d,
   0x4924ca49a46edaeb76bb6d6db75d924d249269269145a4b5d6dbb5badd76daeb9249249348a48929a4adb6dbaedb,
   0x9248a29248a4b6bb6bb6db6b6ddaeb9349249969349248a4d14934924924926ca4b6bb5b6ebb5dadb75d934ca492,
   0x5b6edaddaebb5dd228a49249349148a46ddaeb6edadd76d75d9a49149a49245148a4b6b76bb5baed75b6eb9b2924,
   0xb75db5daed6ddaeb926924926524d229a4aeb6ddb5baebb6d6ebd245249a4da49248a476b6ddb5db5b6edaebadd7,
   0x6ddaed6ddaedadbb5d926d369349249249a4926d129349249249a4b5b6edb6dadb75d6eb9249a69a49229268a4ad,
   0x5dd245249a44a49248a476dadd6ebadd6ebb5d926924922d24d229a475db5d6edadbb5b75d9249a68a49269229a4,
   0xdb5d9a49349a49245348a4b5b6ebb5daebaebaebd229a49249349348a475bb5bb5daeb76d6ebaedadd6edb6db6b7,
   0xb5d6eb9349248b69349248a49349248b69149249a46ed76b6ddb5db5b75d9929249249a29248a46edb6b6ebadbad,
   0x149349a4adbaeb75dadbaedb5d9a49148a4924d148a476d76baebaebadbaeb9b69249248a69248a476db6baddb6d,
   0x2d24d268a46ed6ddaebaed6edaebd24d249a44a49249a4b6d6ddaedb5db6d6eb6db75b75dadb76b75dd229a49249,
   0x9349249248a49265369349249248a475d6edaddaddaddaeb9249a68a49269268a46dd75daedaebb5d6eb92692492,
   0xdd75badbb6b75d926924926524d268a4b5bb5d75dadd6dbb5d9249a69a49229229a4adbaed76daeb75b75d926512,
   0xd6ebaedaed76b6ebd228a49249149149a4b5db5baedaedaedaeb6ebadd75db6b6ebb5dd24d249a4da49249a4b6ba,
   0x9349249969149249a4aeb76b76db5b6dbb5d9969249249a69248a4aebb6b75badd75d75d9a49348a4924d348a475,
   0x5d924d24922922934da476d6ebb6bb5d6dd6eb9344a4924924ca48a4aeb75baebb6dadd6ebd14934924924922da4,
   0xd6eb9a49a4934d249244a476b75daddaedaeb6ebb5badb6edb5b76bb5d9249249348a48968a4addadb75baed76bb,
   0x9a49a4b5d6ddb6baedadb6eb9249269249b4d244a475baddaedb6d6dd6eb924934924d368a48a476daedb6daebae,
   0x129a49a4add6dd75db5bb5bb5d924926924994524da46dbadd6dbadb75db5dca49269229249a49a4ca4922926924,
   0x49a48b68a46dd6dbb5db6daed6ebaedb5d76dadb76db5d9a48a49345249244a4aeb6ed6ddadd76bb5d924934924d,
   0x75bb5b75bb5d934ca49249245a49a4aebaeb6dbb6bb5bb5d924d24926922914da475b6dbaebadbaed6eb92492493,
   0x149249249225a4aed6ebb6daedb5daeb9345a4924924da48a476b75baedadd75daebd34914924924922da476db5b,
   0x49349245128a49a4924d249269229345a4adbb6b6ddb6d6eb75d9249249349a49968a4b5db6b76badb6eb75dd149,
   0xb5b76daedb6db5baebca49229229248a49a476d6edb5bb6db6baeb9a48a4934d24924ca476bb5daebb6bb6daeb92,
   0xa46ddb6d75db5b6dd75d9249269248945245a4adb76d6dbadbadb75d75db6db6baed75daeb9249269248b4d24ca4,
   0x45a49249349245369a48a4aed75d75bb5d6eb75d9a49a4934524924ca4aebaed6ebb5b6ed75dca49269269248a49,
   0x6db75dd349349249249225a46db76badbaedb6daeb9249249348a49b68a475d76bb6db5bb6daeb924d2492292291,
   0xedaddaeb9b29249249a69248a476b6dbb6db6bb5b6ebaedb5b75daebadb75d934da49249244a49a476baeb6ddadb,
   0x4924d148a4addb5b6dbb5bb6d75dd268a49249149349a46dd6eb6dbb5b6ebb5d9349249b29349248a476badbb5ba,
   0x9149249249a4b6b76db6baddaedaebd24d248a45a49249a46eb76db6db6d76d6eb9269249225245229a49a49349a,
   0xa29a49269268a4b5daed6dbb5d75b75d6db6edb6bb6baddaeb9249a28a49229229a475b75db5bb5db5d6eb926d32,
   0xdb6d6ddb5baebb5dd24d248a4ca49249a46edb6d6dbaeb76b75d926d169149249249a4addb5d6ebb6b6dbb5d9249,
   0xb5baebb6bb6db6d6ebd269a49249149149a475b75bb6bb6d6ebaeb9a49149a4924d348a4926924926d245229a4b6,
   0xddd36d24d26924924924aedadb6ddb5d6ddb5d9929249248a69248a4aed6db6ebadb75b75d9349248929149249a4,
   0x49246db6eb76daebb6d76b926914d24922912924b6db6badbadbb5b6dd934924ca48a45229246edb6baddb6b6dba,
   0x924924aedaddadbadd76d6dd926924d14d94924924aed6ddaedb5b6ebadd75b75b75daddaedb6b924ca4c9492491,
   0x14924924d24936ca49149249246dd6edaddadb75b6dd9a28a2524924d24924addb5daddadbaddadd9a49245a6526,
   0xbaebaebb6b9a49245a2d2692492475b75d76daed75b76b9a29a6524924d24924b5baed76daedaddb6bd24912ca49,
   0xaddadd6ebadd924da4c94924934924addb5baedaeb76b6dd76badd75db6db6d76b926924d1449492492476b6dd76,
   0x24d22924924924b6b76b76db5db5d76b9349245a48a4d269246eb76b76baed6ddb6b926934d24922932924b5daeb,
   0x4924d26914494924aeb6ebadbb5d6db6dd9348a4d24912924524aedb5bb6bb5b6dd6dd9949345349249a4924d16d,
   0xd249a4d24d248a292476db5db5dadb6eb6ddb5d6db76db6db6bb6bca4924d248a491452475badb6ebaed76db6b92,
   0x24b5baddaebadb6db6dd924d26d249a28a4924addaddb5db6d6db6dd924d34d24d24524524aebaedaddaebaeb6dd,
   0x452475b6dd6edb5bb5db6b924d22d248a28a49246dd6dd75baedb5db6b924926532924926d24924926d129249225,
   0x9345246dbadbaddb5b6ed6ddaeb75d6edaedb6db6bd248a4d245248a292476d6ed76dadd76db6b924d14d2452452,
   0x6db5bb6b9348a4524936924d2476daeb76bb6bb5db6b924924d229144b4924add6dbb5badbaeb6ddca4924d249a4,
   0x49248a4924aebaebaedadb75dadd9349a4d24912924d24aed75bb5dadd75badd9b49145349249a492476b75b6dbb,
   0xd24d24524d24924924d2291459492475db6b76db6d6ed76bca4924d249a4914d24b5b76b6ebaedaeb76b99491453,
   0x6db6db5b75badd924926d16924922d2476baedadbb5b76baddd248a4d24d249a2924aedb5db5bb6bb6badd924d14,
   0xb76d6ddb6dadd76b924d22d249a29a492475d76d76badbadd76badbb6dadbaed75badd924d26d248a29a4924b5db,
   0x924d34d24524524d2476b75d6ebb5d6ed76bd249a4d245249a2924aed6ed76bb6daed76b9249265369249265246d,
   0x6b9b49345349248a49246ddb6bb5badb76daddca4924d248a4934d24adb76baddb5bb6badd924924d269145b4924,
   0xb6dd934924da49a4522924b6badbb5db5badbadd76bb5b6edaebadd76b9349a452493692452476d6eb75daedadb7,
   0x9369246dd75b6ebb6baedb6b924da4d9492491492475d6eb6dbb5db6d76bd32d24d229249249246ebadbb5baeb75,
   0x14924924aeb76db6badb76b6dd9269245345b4924924aebb6db5db5d6edadd9a49244a2526924924926914524926,
   0x4924d2492475d6ed6ebb6d6dbb6badbaedb5bb5bb5d6dd9a69a2524924d249246db75db5bb5b6dbaddd24916da49,
   0x6edb6bb6b76b926924534cb492492476db6d6dbaedaedb6bd24932da4914924924b5db5d6ebb6db5d76b9a68a652,
   0xebb6bb6b6ebadd924ca4d94924934924b5bb5bb5bb5d76b6dd9269345249269169249a49244a6d2692492476d76d,
   0xdadbaedb5d75b6dd6ed6db6edb6d75d76b9349244a49a4d26924b6d6db6ebaddaddb6bd12d24d26924924924adba,
   0x924da4cb4924914924b5b6eb76bb5b6edb6bd12524526924924924aedadbaebaedadbadd934924ca49a4d2292476,
   0xdd926924d34c949249246edb6daedb5bb6d6dd9a49245a2522924924926934d24926912924adb75b75bb6d76d76b,
   0xb76b6ddaedaebb5d6ddadd9a29a2524924524924add75daebb5db5b6ddd249325a49349249246ed76dadbaddaeba,
   0x924924b6bb6d76baeb76d76bd249165a493492492475bb5d75bb6b6ddb6b9a28a6524924524924b5b6ed75bb6bb5,
   0x2493492475db5baebb5baebadd926914d249269329249a49245a6d22924924b6b76d75db6d6ebb6b926924d34594,
   0xdb6baddb6b9349245a49a452692476b6db75badb75d76bd325245229249249246ddaebadbb6db6b6dd924ca4cb49,
   0x75baeb76bb6b9949145149249a49246edaebb5daddadd6dd9349a4d249169245246eb75baedadbadb6ddaeb6db75,
   0x5daebb6d6eb6dd924d14d24d24d24524924924d22914c94924b5bb6b6ddb6bb6db6bda49245248a4934d2475d76b,
   0x4d26d248a68a492475bb6daddb5dadb6dd924926d36924922524b6daedb6bb5daeb6ddd249a45245249a69246ebb,
   0x924926516924926d24add76d76db6b75db6b924d22d249a68a4924b5b76d6dbadd75db6b6ddb6db6baebadb6dd92,
   0xdd924924d26914cb4924924d34d24524d24524b6d75d75bb5bb6db6bd248a4524d249a69246eb6ed6dbb6b76db6b,
   0x4d24b6b6eb6edaeb75bb6b9b49345149249a4924adbb6baebaddaed6ddda49245249a4914d246dd76bb6db5d6eb6,
   0xb5badd9348a4d24916924d246ebb5badbb5db5dadd9949345149248a4924b6db5b75daed75db6b9349a452493292,
   0xddb6badd75b6db6ddb6b6eb76bda49245249a4934524b5dadb75baebaed76b924924d26914d949246ed6ebb6bb5b,
   0x49a69a49246dbaddaedb6bb5badd924d34d24d24d24d246edaedb6daed76baddd248a45245248a6924b6bb5daeda,
   0xd248a69a4924adb6dd6ebaeb6dd76b924926512924926524924926d32924922d2475daddb5baddb5badd924d26d2]

/-- The digits `150, …, 299` in base `2 ^ 368` of the table of the vectors. -/
private def vectorDigits₁ : List ℕ :=
  [0x5d75daeb6ed76bd249a4524d248a6924b6b6ed6ddadbaed76b924d14d24524d24d24b5d6dd75db5d6dd76b924d22,
   0xbaeb6dbb6d6dd76b924924d22914db49246db6dbaebadd76baddda49245248a4914524addadbb6db5db6dadd6ed7,
   0xaebb6bb6db6db5b6ddd165245229249249249b49145149248a4924b6d75b76bb6b6db76b9348a4524932924524b6,
   0x6b924ca4db4924914924add6eb6ddaed6edb6b92693452492293692476bb6bb6badd6dbadd934924da48a4d22924,
   0xd6dd9a49244a65229249246ebaddb6badbaedadd9269245144b49249246eb6ddb5db5db6b6ddb5d75b6edadb76d7,
   0x75d76bd249364a4934924924d249124a4934924924adb6edb6daddadbadd9a68a25249245249246dbb5db6dadd75,
   0xb4924924b6d6dd6dbaed76b76b9a49244a2d22924924b5d75d6ddaebadbb6b9a69a652492452492475daed6ddaeb,
   0x492291692475baebb6dadbb6b6dd924da4db49249349246dbb5bb5daedaebaddb6dadd6edb6b6edb6b926924514d,
   0xaddb6bb5d6ddd3652452692492492476d76b6ddb5b6ddb6b9349244a48a4526924aed76b6dbaebb5d76b92691452,
   0xa45b49249349246dbaeb75bb6daebb6bd36524d2292492492476d6dbadbadb6ddadd934924ca49a4526924aed6db,
   0x6924d14cb4924924b6d76daddb6d76b6dd9a4924ca6d22924924926934d2492291692475bb5b76bb5bb6b76b924c,
   0xb5d6edadbb6badbadd9a68a6d2492452492475db5dadbb6b75d6ddd24916ca4934924924b6db6daebaeb6edadd92,
   0x246eb76d75baddb6b76bd24932ca4934924924adb75d76bb5dadbb6b9a69a2d249245249246dbaed76bb5d75d76b,
   0x4924add75badbb6d6edadd926914d249229369249a4924ca25229249246ebb6d76db5baedb6b926924d145b49249,
   0x6dbb6b9349245a49a4d22924aebadb76baedb5b76bd16524d26924924924b5d6ebaebb5b76d6dd924da45b492491,
   0xddb6db6b9b4934d149248a4924b6d6ebb6daeb6db6dd9349a4d24932924524b6bb5baddaed6dd6dd76badb76db5d,
   0xbb5baed6dd924d34524524d24d24924924d229344949246db76b6edb5d76bb6bda4924d249a4914524addb6b76ba,
   0x5249a69a4924adb76daedb6b6dd6dd924926d169249265246ed6edb5bb6b6ed6ddd248a4d24d248a6924b6b75dad,
   0x26536924922d2475db6d75db5db5bb6b924d265248a69a49246dbb6d6ebaebb5bb6bb5d76db5badd6dd6dd924d22,
   0x4924d269344b4924924d14524d24d24d246edb5d76bb6d76bb6bd249a4d245248a6924b6baed6ebb5db6bb6b9249,
   0x6ebaeb6ddaddb5db6b994914d149248a492475b76badbaeb6eb6ddda4924d248a4934524b5db6bb5db6baed6dd92,
   0xdd9348a4d24932924d24b6b75baebb6b75badd9b4914d149249a49246ed75b76dadbb5bb6b9349a4524916924d24,
   0xdaddadbadb6edb5daed76bda4924d248a4914d246dd6db76badd6eb76b924924d26934594924b6daebb5bb6d75da,
   0x8a4924b5b6ddaddb5d75dadd924d14524524d24524b6d6edb5dadbb6daddd249a4d24d249a69246eb75daddaeb76,
   0xa68a492475badd6dbaddadb76b924926532924922524924926d12924926d24add6ddb6baeb75dadd924d225248a6,
   0xdaddaeb76bd248a4d245249a69246ebaed6edaed6eb76b924d34524d24d245246ddadd76db6badb76b924d265249,
   0x6ebb5badb76b924924d229345b4924b5badbadbaebb6daddda4924d249a4934d2475d6dbb5db6b76baddb6db5d76,
   0x6bb5db5b75d6ddd32524d26924924924994934d149249a49246edb5b75bb5dadd76b9348a45249169245246eb6eb,
   0x4da44b492493492475daeb6edadbaebb6b926934524926932924aeb76bb5baebaddadd934924da48a452692476b7,
   0x9a4924da2d22924924b6b6ddb5baed6ebadd926924534494924924b6baddb6db6b76d6dd6ddb5b6ddaedb6b76b92,
   0x6bd24912da4934924924d24936da493492492475baedb5daeb6ddadd9a29a6d24924524924b5b75db5daebb5b6dd,
   0x49246edadd6ebadbb6d76b9a4924da65229249246ddb5d6edadd6ddb6b9a28a2d24924524924add6ed6edaddb5b7,
   0x912924adb6ebb5daed76d6dd924ca44b4924914924b5b75bb6dadb6edadd6ed6dd6ddb5daebb6b926924534d9492,
   0x24924924d12524d22924924924aedb6b6edb6dadbb6b9349244a48a4d2292476db6b6ebadd75b76b926914524926,
   0xdadd76b76b926914d249269169246ed76baebaed75d6dd934924ca48a4d26924b6d76baedb5daddaddd12d245229,
   0xaebaebb6b6dd926924d34db492492476daddaddb6daedaddadbb5b76daeb6ebb6b924da4594924934924b5baeb75,
   0x125a4914924924b5daedaedaedb5d6dd9a69a6d24924d2492475d75daedaed6dbadd9a4924ca2d2692492476d6dd,
   0x4924ca6526924924adbb5d75dadbb5d76b9a68a2d24924d249246db6ed75dadb6dbb6bd249365a4914924924d249,
   0x924ca459492491492475d75baddaddb6d6ddaeb6dd76db5b76b76b926924d344b4924924aebadd75badd6edb6b9a,
   0x246ebb6b75db6b75b76b9349245a48a4522924b6bb6b75badbadbb6b926934d249269369246dd6ebaedaebaedadd,
   0x492476baebaebb6badd6dd9348a4d2493692452476d75bb5bb6dadb6dd9b4914d349248a4924d32d245269249249,
   0x9a2924aed75db6daedaed6dd6ddadb75db5b76db6bca49245249a4934d24adb6db6dbadbb6bb6b924924d26934c9,
   0xedadd6dd924d225248a29a492475d6ddb6db5badd6dd924d14524524524d2476b6edaedadd6ed6ddd248a4524524,
   0xdb6d75bb6b924d265249a29a4924b5dadd76badb75bb6b924926512924922d24924926d329249265246db6ddadba,
   0xaedb6daeb6dd76bb5d6ddadb76bb6bd249a4524d249a2924aedaed75daebb6bb6b924d34524d24524d24adbadd6d,
   0xa4524912924d24aed6eb75bb5d75bb6b924924d22934cb492475dadbb6baed6ed6ddca49245248a4914d24b5b6db,
   0xb6ebaddaedb5badd9349a4d24936924d2476db5bb6daebb5dadd994934d349248a4924aebb5b6ebb5b75db6b9348,
   0x924924d22934d94924add76b75db5baeb76bca49245248a49345246dbb6b6dbadb6ed76b9b4934d349249a492476,
   0xdd924926d36924926d24aeb6edaebb6db6daddd249a45245248a292476d75db6bb5d76dadd924d34524524524524,
   0xb76b924d265248a28a4924addb6d75baed6db76b75b76daebadbb5dadd924d225249a28a49246dd76db5db6db5da,
   0x524524aebb5d6dbb6baeb76bd248a4524d248a292476daed75bb5b6eb76b924926516924922524b5bb6d6edb5b6d,
   0x249a4924b5d76bb6baedb6baddca49245249a491452475bb6baedb6d76dadd924924d26934db4924924d14524d24,
   0x49a4d269246eb6dbb6db6d6ddaddaeb75b6ddadd6db76b9349a4524912924524aedaeb76dadb6dd76b994914d349,
   0x6dbb5d6ebb6b924ca4494924934924addaeb6ebb6b76b76bd16d24526924924924b6b6dbb6baddb5d6dd934924da,
   0x6db5baedb6d6dd92692451459492492476b76db6db6baebadd9a4924da6d26924924926914524922932924b5db5b,
   0xdaed6dbb5baddb6b75b6edb6bb6d75b6dd9a28a6d24924d24924b5bb5db6bb6daddaddd249324a491492492476bb,
   0x926924514c94924924aed76d6ebadb6ebb6bd249164a49149249246dd75d6dbb5b75b76b9a29a2d24924d24924ad,
   0xdd924da44949249149246db75bb6bb6bb6d6dd9269345249229129249a4924da2526924924aedb6d6ddb5d76d76b,
   0xbaebb6dadb6ddb5bb5b76b9349244a49a45229246edadb6dbaeb6dbb6bd36d2452292492492475b6ebb5bb5daeda,
   0xb5db5daddb5b6ebadbadb6eb76b75daedb6db5d75d76d6edb6baedaddb5daebaed6dbadb75b6ebaedb5d75db5b6d,
   0x6d6ed75d6edb6b6dbb5bb6baebaedadb6edadd76baeb75b75bb5baed75db5d6ddaeb6ddb5d6db6ebb5b6ebb6db6b,
   0xbb6b6edb5db5b76daddaedaedb5d75d76db6daeb76d75db5d6ddb5bb6db6d75d76b6dbb5daebaed75db6b76bb6bb,
   0x9249249209329a4524d249349229a49a4d24d249349269a49a4524d249149269a49a4d245249149228a475b6ddae,
   0x6d6ddaddaebaeb6dbadd6ebb5b6ebaeb824924924924924932924924924904924932924124924924924916924924,
   0xd76badbb6bb6db5daebb6b76bb5d6eb6eb6ebadb75dadbaeb6ebaddadd75bb5db6b6eb6ddb6d76dadb76b6ebadbb,
   0xb5d75baebaebadd75dadbaeb76db5bb5baeb75d6ebaddb6d6dd75d6dbb5b75badd75baebb6d6dbaedaed76db5d76,
   0xebb6db6b6ddaeb6eb6ebb6d75db5db6b6ddb5db6b6edadbaeb75d75d6edaed76baddadbaeb6ebb5d6edb5db5b6eb,
   0xdaeb75b75db6baddaeb75d6dbaedb6db6daed75d76badbb6bb6db6bb5d6eb76bb6daddb6db5daed6db6dbb5b6ed6,
   0xadbb5dadd6db75daeb75b6eb75db6bb6bb5db5d75db5badb6ddadb6ddaebb5d6ed6ddb5b76baebaddb5d6dbaeb76,
   0x24124932d24924514922d248a4d249245149265248a4d24924d34926d249a4d249245349225248a46db76baebb6d,
   0xdaedb5b75dadb76b6dbb6b6dbaeb9249249049249249321249249249249249169249249249209249329249249249,
   0x75badb6eb6eb6ddb5daebaedb6db5d75d6edaedb5db6bb5d75badbaedaddaddb5db5db6b75bb5b75d6eb6dd6dbb6,
   0x6baedaedaeb75d6ed6dbaebb5daed75daeb76b75dadb76daebb6badb75bb6b76baebadbaed75db6b6ed6ebb5b75d,
   0xd6dd6edadb6db6eb9249248249249249329269244a49249a44a49209249249249249169269244a49248a4ca476db,
   0xb5baedb6badd76db5d6db6edb5baebb6bb5db6d76d6dbb5dadb6eb6edb6d6ebb6b6dd6ebaedadd6ddaedadd6eb76,
   0xebb5daed6ebadd6ed6ebadd75d6edb6d6eb6eb75db5d6ddb5baed6eb75bb5db5db5bb6db5dadb75db6db6d76bb5d,
   0x44a476b6ddb6dadb75bb5daebaddb5daedb5db5d6ebb6db6bb6b75db5db6b76db5bb5db5bb5d6dd6ed6dbaebaeb6,
   0x75baebb6db6d6edadbb5daeb924924924924924132926924da49249a4da49249249249248249329269245a49248a,
   0x5db5daebb5baebb5baedadb75d75db5b6edb6b75baebaed6dd6ebb6bb5baeb76dadd6dbb5d75daeb6ed76d6ddaed,
   0xdb6b6db75db5daeb6dbaedb5baebadb75bb5db5dadd75d6dd6eb6ebadb75daeb6db6ebb6badb6dd75dadd75b6ddb,
   0x524d249148a4b6bb6db6dadbadd75d6eb76db5daed6db75d76baddb5bb5d6dd75daeb6ddb6bb6badb75d75bb5bb6,
   0x5d6dbadbaddaebb6bb5d6ebaed6dbaeb9249249249249049329349265245249148a4904924924924924916934922,
   0xdaed76db6d75b6ebaeb6ed6edb5d6ddaeb76baed6ddb6badbaebaed75d76badd75d6eb76db5d75baebb5b6eb6eb7,
   0x924920924924924916934922d245249349a4924924924124924916934926524d249348a46ed6ed75db5bb5d6ebb6,
   0x5dadb6ddaedadbb6d75d75db6db5bb6d6ebb5dadd76db6bb5baedb5db5bb6daebb6bb6b75d6db76dadbb5d76d75d,
   0xb6eb6ebb5b6ddb6d6edaebb6b75b6edb5baebaebb5daddb6daebaebb5d6dd6ddb5dadd6edb5d75baddaddaed76b7,
   0xaedaeb6ed6eb76db6b6ebaebaed75b75baedaebaeb76db5b76badb6edaebaedb5b76db6bb6d6eb76d75b75db5d76,
   0xdd6ebaebaeb6eb6ddb6db6b6eb76baeb6edb5b76d6ebb6bb5b6dbaddb6d6eb6eb75b6ebaeb76b6ebb6daeb75db5d,
   0x28a49249a49249945268a49248a46edaeb75baed76d6ebb6d6eb76badbb6b6ebaebaeb6ebaebaedaeb76b6eb6dba,
   0x9249249249169249b45269a49248a49249945229a49248a49249249209249249169249049249249249329249b4d2,
   0xdb76bb6d6ddaeb75d6db75bb5badbaeb6ddb6b75daebaddaebb5d76b76dadd6dbaeb924924924824924916924824,
   0xb76b6ddadbb5b6ebb5b76baedadd75b75d6dbb6baddaebb5d75d75b6dbadbb5bb5b75dadbadbaebb6d75d75dadda,
   0xb5d6dbb6bb5d6dbb5d6ddadbb5bb6baddb5d6dbadb6dbb6bb5d6ebb5b6db6ebb5d75b6ebadbb6b6edaed75d6eb75,
   0x32924924924824924932924994d229a49249a49249b4d269a49249a475d76bb5dadbadbb5daddb6bb6daed6ddb5d,
   0xd75d924904924924924916924924920924924932924994d268a49249a49249b45228a49248a49248249249249249,
   0x76b75db6baebaddb5db6d75db6b6ebaebadbaebb5d6ebaebadbaed6edb5d76d6ebb5badd76b75daedaebb6baebb6,
   0xddaedb5d76daebb6db5b6edb5daed6ebb5db6daebb5d76bb5baebadb76d75daeb75badbaedb6b75d6eb6ebaedb6b,
   0xdb5d6ebb5daebb5baedb6baedb5db6d75bb6db5bb6b75d6edb5bb5db6d76d75d6ed75bb6baeb6ebb5db6db5bb5ba,
   0x76bb6baebaeb6db6dd6ddadd76d6ebb5badd6edaebb6b6ebadd6dd76dadbaedaeb75dadd75daed6ebaeb76b75bad,
   0x209249249249329349225245249348a4adb76d6ebb5bb6d6eb75bb6d6dbb6d76b6eb6dd76d75bb5d6edaebb5db6d,
   0xb6edaddb5baddb5d76daedb5db6bb5b75daed6edb6db5d75d75d924924924124924932934926d24d249349a49249,
   0x76bb5dadbaebadbb5daeb75daebadd6ddb5db6db5db6baed75b75d6ed75db5badbb5d75db6baedaedb6d6dbb5d6e,
   0xeb76bb6d75dadd6dd6eb904924924924924932934922d24d249149a4924924924924904916934926d245249149a4,
   0xb6ebadd6ebadbaddb5db5d6db75b76db5b6dd6eb6eb6dd75bb6d6db6ebb6badd76bb5badd6ebaeb76d76daebadb6,
   0x75db5dadb6eb75baddadd6ebb5db5baddb6db5bb5d75baeb76baeb6db6eb75daebaebaeb75bb5db5bb5b75db6dad,
   0x249a4ca476db6daddadd75db5daed76daedaebb5bb5db6daddaebb5bb5db5d6ed6ddadbb6d75bb5d6dd75baedb5b,
   0xdaddb5baeb6ebadd76daeb75daeb924924924924824916926924da49248a45a49249249249249241169269245a49,
   0xaddb6baeb75d75daedadbadbaed75dadd6edaebaed6eb75daebb6d75bb6db5daeb76b76d76bb5b75baebb6b6dd75,
   0xed76baed76baeb75baed75badbb6daeb6db75d75db6bb6baebb5bb5d76db5d76daebb5db5daedb5d6ed75d6dd75d,
   0x6924ca49249a45a46edaddaedaeb6dd75db6d6ddaddaddadb75d76d76daebb5b6db75daedb6dadbb6dadd75dadb6,
   0x6ed76b6edaddaed6eb76dadb6ebb6daeb6eb920924924924924932926924ca49248a4da492492482492492491692,
   0xeb75d75d6ebaddb6baebadbb5db5baeb6ed75db5b6edb5db5b6eb75db6bb6bb5daeb76bb5daeb6dbb5bb5b76db5d,
   0x49a4b5bb6badbb5b6ddb5d75dadb76daddb5d6ebadd76bb5bb6b75b75d6db6db6edaedadbaeb6ddaed6edb6db6da,
   0x924932924924904924924916d24924d349225249a4d24924534926d248a4d24924d149265249a4d24924d14922d2,
   0x6db5b6ebb5dadbb5dadb75d75d75bb6b6ebb5daddaeb924924924924124916924924924920924916124924924924,
   0xdb5daeb6eb6dbb5d76baedaed6ebb5d75dadbadb76bb5daddaedaddb6b76db5dadb6dbaddaeb6dbb5d6dd76b76bb,
   0x6ddb6b75d6ebb6dadbadbb6b6eb75daed76baddadb6ed75d6eb6db76bb5db6daeb76bb6b76daedb6baeb75b6ed76,
   0xebb5db5d75bb5d75d75b6dbaed6dd6eb6edb5db6db5dadbb5d6ebaedaebaddb5b75db6d6ed75baeb6ddaebb6b75d,
   0xbb6bb5bb5baeb75db6d76b6ebb6d76daeb76d6db6ddaebb6daebadbb5bb6badbb5bb5db5d6eb6edb6badd6eb6dba,
   0x6dbb6daedadb6ebb5dadbaddadbb5daebb5d6ddaddb6bb5b76b75daddb6db5daddb6b75daebadbb6dadd6eb75d6e,
   0x168249249249249249169a4d24d249149229a49a45245249149268a49a4d245249349268a49a45245249349228a4,
   0xd6ebb5b6dd6dbb6daedaeb75b76d6edaeb6edaeb9249249249249209169241249249249249329249249249049249,
   0xb6bb5daedb6baebb5d76bb5d76b76b75bb6baed6ebb6b6db76daed6ed6ebb5d76d75daedb6d6eb75d6dd76bb6b76,
   0x6daddaeb6ddb5badbadd6db75d75b6eb75db6d75daebaddaebaedb5badb75db5b75b76baebb5daeb6edadbaddadb,
   0x4924922924926d248a4912524924aebb5daddb5b75b75daedaedb5badb6dbb5d76b6ed6ebaedb5d6eb76d75d76db,
   0x9145229229249a4926934936934924d24d22924924512924d24d249149148a45249a4924924926da6d24ca692489,
   0xebaddb5b6ebb6baedb5bb5badb76b76baedaeb75db5b76b6ddaebb5b6dbadb6ebaddcb4924924514524924934d24,
   0x49b4914914522924ca4c949249229249249249b4934934d269249a45249329a4d24924d24924926892922924aeba,
   0x76d75bb6baedb6d76b76b6ebaedb6daedb6b9a45249368a4d24924d24924922992922924ca4db492492292492492,
   0x24d24d26924924532924c94924924d1452492493452493452692692476b75b6ebaedaedadd76d6eb76db6db6d6dd,
   0xb6ddca29249949249229249265248a4936d24924d24d249149149a4d249a4924924926ca65249a49229349369149,
   0x924d249369229249148a2924aedaddaebb5d6db76b6edb6daddadbadb76b6edadd6dbb5badb6ddaedb6d6edadd6d,
   0xb49a49249a2934922934924d24924d148a69248a29249249249a4d34936d249a2524924d249b49249945269a4924,
   0x6934924d24924d348a29248a2924926ca49248a49225249a49a49a49b49a4924926da49249a49225249a48a49a48,
   0xb6bb6d75db6b9b45229a4924924d249329229249349a69249249249a4534916d249a25249245249949249a291492,
   0x229a49249245249249249a4534936524b6b76d76daed75dadd76b6dd75bb6bb5dadd76b76db5daebb5db6bb6b6dd,
   0xb75db6db6baed76bb5b6ed76baebaed6dd75b6edb5baed6ed76b9369269249149a29249a25249245248b49249945,
   0x9a2914922934924524926ca49249a4922d249a2934926934924524926da49248a4922d2475b75d75db6d6ed6ddb5,
   0x6b6ddb5d6ddb5d76badd9a49a49a48b48a4924924d348a69249a29249a48a49a49b48a4924924d148a29249a2924,
   0x69249249249a4d349165249b45269a49249245246ddaedadbadd76bb6baddaed6ebadbb6baddaddb5daedb5bb6bb,
   0x9149249948a49269249369249949a4922924936924934d149248949149249a2524924d248949249329269249348a,
   0x24d36924cb4924924d14d24924934d24914d26922924d94924924534d24924934d24934d22922924934d34924994,
   0x6d149249249a49329245a49269249a4922934932934924d24d26924924d129249a4922914936934924d245229249,
   0x9229249169249a49369244a4926924924da2926d149249249a49129244a4926924924da6922d14924924924ca692,
   0xa4926924916924934d34924894934924924ca2922d149249249a49169245a4926924934d149249949349249948a4,
   0x49249228b6926924ca4d94924926924924924994914914d22924da44b49249269249249249949349145229249949,
   0x75b76baebb6b75d76b6ddadb76dadb6dbadd9a45249328a4524924d249249269969229249a45249128a4d24924d2,
   0xdd6dbadbaedadb75b76badbadb6ddaddb5b6ddb5d76bb5bb6daddb6baddadbb5daddadbb6bb5b76b6dbb6db5d6dd,
   0x49249a49249249265a65249a4924924922da6524d245249349349a4524d24d249349148a4d2475d76b76bb6b6dda,
   0x5249249265249a4932d24924da29248b4924926924ca69249b4924922924926d249a4912d24924926d249a491652]

/-- The digits `300, …, 449` in base `2 ^ 368` of the table of the vectors. -/
private def vectorDigits₂ : List ℕ :=
  [0x22ca6d24d245249349348a4d24d24d249349149a4524da69249b4924926924ca29248b49249229249265249a4936,
   0xdaeb75d6dd6ddb6bb6bb5b6dbb6baddb6b75bb5dadbaddb5b6dbaddaedb5d76b9a49249249264a6d249a49249249,
   0x9269b6926924adbb6badbb5db5b76bb5d6db75daedaddadd75d6dbb6daeb6ddb6b6dbb6b6ebb5b75b6dd75b6db6e,
   0x94924926924924924994914934d269249a45249369a4524924d249249228969229249a45249169a4d24924d24924,
   0x4da69265149249249345349248b49349249b48a4922924936924ca4cb4924926924924924994934934526924da45,
   0x924ca69225149249249a4912924da49269249b49a49269249369249345149249b49349249a4932924ca492692492,
   0x24d24526924924d169249a4916924ca4926924924da2922514924924924ca29265149249249a4936924da4926924,
   0x6924db4924924d34d24924934524914d269269249a4926934932914924d24d22924924d329249a49269149369149,
   0x9149249b48a49269249169249b49a49229249169249345349249b4914924c94924924514d24924934524934d2292,
   0xebb6db6b9945228a4924924d249249249a4d149125249329269249148a29249a65249245249b49249345149248b4,
   0x49b49a4924924d149a29248a2924b5d75d6edb6bb6dadd75d75daddb6d76db6b75d6ed6dbaed76daddb5d6edaeba,
   0x9248a4926d249a6934926934924d249264a49249a4926d249a49a48a48b49a4924924d349a69248a29249a48a48a,
   0xedb6badbaeb76b6dbaed75badd6eb6dd6dbb5db5db5d6eb76badbb5d76db5baeb6dd9a6914922934924d249265a4,
   0xbb6d75dadbb5badd9249249a45149325249b45268a4924924d249a6524924d249949249369269249349a6924adba,
   0x9329229249149a29249945268a49249245246ebaddb5bb5bb5bb6baebb6db6dadd75bb6baebadd76bb5d75badd6e,
   0x249264a49248a4926524924d149a69249a29249a69349229349245249a6524924d248b49249249249a4514912d24,
   0x2d24924d349a29249a29249a69149269349245249a49a48a49b48a49249265a49249a49265249a48a48a48b48a49,
   0x6dd76b76d6ddadbb6badd76b9369229249348a69249b45228a49249245249a65249245248949249249249a4d1493,
   0x349a4d24926d248a4916d24924da292499492492692476d76d6ddaebadd6ddb6d6dd6ebb6d6dd6ddb6d76daedaed,
   0x4d34524924934d249345269229249a4926914932934924d245269249245369249a49249249225a6d24d245249149,
   0x9229b29269246edaebb6db5db6b76b6ebb5baebaddaebb6b6ebaeb6edb5daebadd6edb5b76baddb6b6ddd9492492,
   0x949249229249249249b4934914d22924da45b49249229249249249b49149345269249a45249129a4524924d24924,
   0xb6eb6ddb6b6edaddb6b75badbaeb6edb6bb6d6ebb5db6b76d76b9a45249168a4524924d249249268b2926924da44,
   0x9a4922914932914924d24522924924516924db4924924534524924934524914522926924b6d75b75baeb76d6ddb6,
   0x24d349248a49228949249265248a4932524924da69248949249269249a49249249224a6524d245249149348a4524,
   0xd76b75b6ebb6baddb5bb6bb5d75b6ddb5b6db6ddd26926924d22924524924926894d244a49249369249149245145,
   0x5245249249349b49a6924d249268a49169228a4924d269149248a44a49246dbaeb76baedb5daddaddb5baddb6b6d,
   0xeb6dd6dd9249348949a2924524d249a48a2924524524d269349249a44a49249269a49129228a4924d248a48a6924,
   0x45229245249249269b4d24da492475b75b76db5db5baddb5d6ebadbadb6db76b6dbb5bb6db6db5db6baddaeb6dba,
   0x6dbb5b75daddaed6ddaddadb75db6bb6dadd6ddaeb75badd932924934924d14d24d149248a49228b4924d2692292,
   0x248a49229b49249249269b4524ca4924936924914924534d24d26922924d22924d24b6db6dadbb6b75bb6baed76d,
   0x49348948a2924d24d269149249a45a49249269a49169229a49249249349b48a6924524d249a48a6924524d24d349,
   0xd26926924522924d24932924934924d345249268a49129229a4924d269349248a45a4924d248a48a2924524d2492,
   0xdd6eb6ddb6daddadd76b6eb76d76bb5dadd6dd76bb6db6bb6dadb76b9249268945245a4924d149248a4922994924,
   0x4924cb4924924d34524924934d24914d22926924934524914d22922924db4924924d1452492476badd76daedadb6,
   0x5249249249a49244a6d34924d349a69148a4924924d24914912d249149249349169229225249249249a4924ca251,
   0x24516924d245269249245129249a4926914912914924d348a69149a4924924d24934916d24914924934936926922,
   0x2922524924d348a29148a4924924d349a29149a49249249349129269225249249a4922934916934924d24d269249,
   0xb6bb5daedb6b6db76d6edaedb6b6dd75badd6ebb5db6d6dd75bb6daedaddb6d76b6db6ddaebb6db6b76b93493292,
   0xa49245a2514924d2491491652491492475db6d76daddaedadd6dd6dd76bb6daebadd6dd76db6daedaebb6b75dadd,
   0x4994914914526924924994914934522924da4d94924922924924d249349125249149249249a4924da6d349249249,
   0x9a4d249328a4d24924d24924926992926924d249249269b29229249a4d249169a4524924ca459492492292492492,
   0x24926d249a4932524924d245249149148a4d24d24d249149348a4d249a4924924926da25249a49249249224a2d24,
   0x2924926d249a4936d249249265249a4916d24924ca6924994924926924da69249949249229249265249a49125249,
   0x9a4524d24d249149349a45249a4924924926ca2d249a49249249225a2524ca2924894924926924da292489492492,
   0x229249249a4d249369a4d24924d24924922892926924d249249228b29229249a4d249128a4524924d24524914914,
   0x4da2534924d24914916d24934924ca44b4924922924924924994934934d22924924994934914d26924da4cb49249,
   0xb5dadb6edb6bb5dadd75bb5b6edaddadd76d75daeb6ebaddd24934912d249349249249a49245a6d149249249a492,
   0xddadbb5b76d76badb76daddaeb76b76badb6dd6dbb6b76b6ddb5bb6d6ddadb76d6ddadd6ddb5bb6b6ebb6bb5db6d,
   0x4922914912934924934912926926d24924d148a69148a4924924d149a69149a4924924934932922926d24924b5ba,
   0x9249a49244a2534924934936926926d249249a4926934916914924d24d22924924536924d245229249245329249a,
   0x24d148a29149a49249249249a4924ca6d14924934916922926d24924d24914912524934924d149a29148a4924924,
   0xd6ddc94924924534524924934524934d26922924934d24934d26926924d94924924514524924d249349165249349,
   0x8b49249249268b4524da4924aeb76db5bb5b6dd76bb6bb6d75bb6b6db6ddb6baddb5daeb6db76baeb6dd75dadb6d,
   0x24524524d229149249a44a49249268a49329269a4924932924914924534524d22922924d22924524d349249a4922,
   0x29245245249249349948a29245249269a49369269a4924d229349248a44a49249249348b48a6924d24d249a49a69,
   0xaebb5db5db6bd22926924522924524936924934924d34d249249269945244a4924d149249a4922894924d248a49a,
   0x249a4922994924932924914924514d246ed6dd6edaddb5dadd76daddaedaedb5bb6b76db6d6ebb6db5badd6ed76d,
   0xb75bb5db5b75bb6b6ddaebaebaedadd76badbb5b75db6b75dadd924926994d245a4924d22926924d22924d24d349,
   0x9269a49329268a4924d229149248a45a4924d248a49a6924524d249249348b49a692452475d6eb6ebaddadb6ddb5,
   0x6bb5b6eb75badb75baddd229349249a45a49249268a49369268a49249249349949a2924d24d249a49a2924524d24,
   0x45249249268b4d24ca4924d22922924522924d246ddb5b6edb6dadd6ddadbaebb5baeb75db6b75d75baedb5dadb7,
   0x9149249269268a69a49149249368b48a4d249249249369948a4d24924924d149249a49229b4924936924934924d1,
   0x249229249369b48a45249249249269228a29a49149249368948a45249249249269228a68a49149249269268a28a4,
   0x4912d249249265248a4916524924926d248a4932d24924926d248a4936524924ca29249b4924926924da69248b49,
   0x9a45249249249269268a68a49349249329b49a4524924924da29249b4924922924ca69248b49249269249265248a,
   0x949a4d249249249328b49a4d249249249269228a28a49349249269228a69a49349249269268a29a4934924932894,
   0x49249a4514936d249369269249148a69249369269249348a29249a2d249245249b49249a6d24924d248949249329,
   0x75baedb6db6b76bb6badb6edb5db5db6db6b994d229a4924924d249b4d268a49249245249249249a4534932d2492,
   0xddadb75d75baddb6dadd6db6ed76db5b76daddb5baed75db6db6badd6db75db6badb76db6bb5bb5db5baedb6bb6b,
   0x4924aed6dbaedaebaeb76b76dadbaddadd6ed76b6ed6db6ddaed6eb6ddb6dadb6edadbaed6dd75bb5d76baeb76ba,
   0x534524d22926924526924d24d349248a49268b49249249269b45245a4924d149249a4926994924924926994524da,
   0x5baed76baed76b6ebb6baeb6dd76db6b6dbb5d6ed6dd936924914924d34524d26922924d26924524936924934924,
   0x49a4ca49249269a49169268a4924d229349248a4da49249269a49369228a49246ed76badbb6d6eb76bb6db6baebb,
   0x8a48948a49249249349b48a2924d24d249a48a6924d245249249349948a6924d24d248a49a2924d24d24d2691492,
   0xa49248a49265249265a49248a4922524924d148a29248a6924924d349a69249a69249a48a49a49949a49249a49a4,
   0x48a48a49948a4924924d348a69248a6924924d149a29249a69249a2934926914924d249a6914922914924524926d,
   0x926ca49249a49265249264a49249a49225249a2914922914924d249a69349269149245249a49a49a48949a49249a,
   0x249249348b48a29245249268a49129268a4924d269349248a4ca49249268a49329228a4924d229149249a4da4924,
   0xbadd76bb6bb5bb5d76db6baeb76bb6bb6bb6bb6bd248a48a2924d245249249348948a6924524d249a49a6924d24d,
   0xca4924d149248a49268949249249268b45244a4924d349249a49269b4924b6bb6b76bb5bb6dadd6eb76b75bb6d76,
   0xed76bb6bd26926924526924524932924934924534d24d22922924d26924d24932924914924d34d24924926894524,
   0xbaedaeb6dd6dd75d6ebadb6ed6dd76badb75dadd76daddaeb6db76daebb6baddb6badbb6dadbb6db6b6eb6dbb5da,
   0xaedb5b6ed76badd75dadbaddaed76b75db5daebaeb6eb76badd6ed6ddb5daed6dd75daed6edb6b6eb6ddb5db5d6d,
   0x24924d249949249a6d249245248b49249329269249349a29249329269249149a6924b5daedaddb6daeb76b6dd6ed,
   0x4924926da48a45249249249a4d34912d249249249a4d14916d249b4d269a4924924d24994d228a49249245249a2d,
   0x9349249264a48a45249249b69249249b4d249249929249249b4d24924996924924894524934924922ca48a452493,
   0x24d24d249349348a45249a4924924922ca25249a49249249264a25249349249225a48a45249249b2924924894524,
   0x4d249a49249249265a2d249a4924924922da2d24d24d249349349a4d24d245249349148a4524d245249349149a4d,
   0x994d249249929249248b45249249b69249248b45249349249264a49a4d249249b2924924994d249349249225a49a,
   0x268b4924936924914924d14d24936924934924514d24934924926da49a4d24934924922ca49a4d24924996924924,
   0x4d24da49249249268b4d245a4924d26926924d26924d24d22922924526924524d349248a4926994924d149249a49,
   0x9a4d149365249369229249149a69249369229249349a2924994d269a49249245249b4d228a4924924d2492492689,
   0xdb6ebb6b76dadd76d76b6edadb76badd9a2d24924d248b49249a6d249245249949249249249a4d34932524924924,
   0xd76baddaddb6bb6b76d6dbaebb5b76bb6b6edb6baedaeb76db6bb6d6db6dbb5db6baddaedb6b6ddaedb6dadd6eda,
   0x924d148a69249a6924924d349a29248a69249a29349229149245249a6914926914924d24aedadbadbb6db6db6bb6,
   0x249249349949a69245249a48a49a48948a49249a49a48a49949a4924926da49249a4926d249265a49249a4922d24,
   0x4924d248a48a6924d24d24d249a49a2924d24524d269149248a4da4924d229349249a4ca49249249349b49a29245,
   0xadd76badb6ebb6db6d6db76b6dd75b6dbaebb5baddb5db5b6ebadd75dadd9268a49169269a49249268a49369229a,
   0xdbb5db6bb5bb5bb6badd6dd76b6db75bb5baebadb76badd6eb6edb6d75badd75daeb6ddb5bb5dadd75baebb5db5b,
   0xdb6bb5bb6bb5daebaedb5d75db6bb5baeb76db5d6dd6dd6db6eb75db6badb6ddadd75baebaed75bb6b75db5badba,
   0x9329229a4924d249a48a2924d24d24d248a49a6924d2452475bb5b75badbadd6ddadb75b76baed6db6dd6dd6ebad,
   0x349249a4da4924d229149248a4ca49249249348949a6924d249249348b49a2924d249269a49129269a49249269a4,
   0x6934922914924d249a49a49a49948a49249a48a48a48949a4924926ca49248a4926d249264a49248a4922d24d269,
   0xaebb6bb5daedaed76bb6b6dbb5bb5daeb76b924d348a29249a6924924d149a69248a69249a29149269149245249a,
   0xdd76b6db76bb5b6eb6ddb6b76b75daddaeb6ddaebadb75bb6daed6dd76b76bb6dadb6eb76b6ebadbb6bb6b6ed76b,
   0x4d249a2d249245248949249a6d24924d249b49249249249a45349125249249249a45149165246ebb6b76daeb6ed6,
   0x924d24d22926924d269245249329229249348a29249329229249148a69249b4d229a4924924524994d268a492492,
   0x26894924932924934924514524932924914924d145249249269b4d244a4924924926994d24ca4924d26922924526,
   0x49949149249948a4922924932924934d149249b49149249b49a4926924912924d149248a49269b4924d349249a49,
   0x926ca48a4d249949a49269249329249345349248949149249b48a4922924912924934d349248b491492493451492,
   0xb49a4d24924924934924922da48a4d24934924926ca49a45249328948a4d249249249368949a4d24924924934924,
   0x4916926926524924d24934932524934924d24914936d24914924934924922da49a45249329b48a4d249249249369,
   0xb6db5d75db5db5d6dd6ed75d76db6b75b6ddaeb75d6ddb6dadbadd76bb5d6edb5b6ddadd934916926922d2492493,
   0x249249a4924da6514924aed75db5db6db5b76b76db5db6db5b75d76bb6bb5daddb5daddb6b6eb75daedb6b6dbb6b,
   0xbadd6edb5d75baed6ddaddb6d75d76badbadbaddd148a29348a4924924d349a69349a49249249249a4924da2d149,
   0x6ddb6bb6d6edb6db5badbb6baedb5db6baebaddb6b76d75db5badd6dbb6baedaed76db6baddadd76d6ed75db5d6d,
   0xdbb5b76b6ebaed6ddb6d75d6ddb6b6ed6edb5bb5b6ddaebb5d6ebaebb5d6dd76b75d6dbadd75b6dd6edaedb5db6d,
   0x45a65349249249a49245a2d34924aebaedaedb6bb5d76b76b6edaddb5d75b76b6ebb5dadbaed75d76bb6b75daeba,
   0x76badb75d6ddb6baed6dbaddaddadd6eb6ed6ebaeb6dbaddd149a29349a4924924d348a69348a49249249249a492,
   0xedb5baddb5d76b6ed6edb6baeb75b76baeb6edadbaedadbb6b76baedaebadb6ddb6baed6ed75baedb5b6dd76daed,
   0x49b29249249b4524934936922922d24924934936922926524924d24914936524934924d24934932d24914924b6da,
   0x9269269a29a49149249249b6924924894d249249b29249248b4d249269229a29a49349249269269a68a491492492,
   0x24924ca29225349249249a4916924da4922924924da6926d349249249249b69249249945249269229a68a4934924,
   0x4924924da29265349249249a49129245a4922924924ca6922d349249249a4936924ca49229249a49329244a49229,
   0xd24924934932926926524924934912922922d24924934912922926524924d148a69349a4924924d349a29348a492,
   0xa48a4d249369949a4524924924924992924924894d24d149a69348a4924924d348a29349a4924924934932926922,
   0x65a49a45249269269a28a49349249249929249249945249329948a45249249249269229a69a49149249349249265,
   0x76bb6d76d6dd75b76dadbb5baebb6badbb6daebb6d6edb6bb5d76db6bb5d76b76b6ddb6db5bb6bb6d76b93492492,
   0x26924924d369249a4922934912914924b5b76d6ebb5d6ebadd6dbb6d6dbb6baedadd75d76d75bb5bb6b6ddaddb6d,
   0x4d24934522926924934524934522922924c94924924d34d249249a4926914916934924d24526924924d32924d24d,
   0x9a4926934912934924d24d22924924d16924d24522924924d129249a4922914916914924d94924924d14d2492493,
   0x6baddaddb6daed76d76bcb4924924534d24924934d24914526926924934524914526922924db4924924514d24924,
   0xdaddb5d6dd76dadd76b6dd6ddadd75daebb6d6ddb5b6ddaedadd6ebb6b6dbaddaddaebaedb6b75d6ddb5dadbb6b7,
   0x9249249249969249249b45249269229a28a49149249349249224a48a4d2475b6dd6ddadbaebaddadbadd6edaed6e,
   0xa65149249249969249248b4d249328b48a45249249249349249224a49a45249269269a69a49349249368b49a4524,
   0x2d24934924d24934936524914924d24934936d24934924d249149325249149249249a49244a2d149249249a49244,
   0xb5db6baebb6b6ed75b75db5baedaddb6db5b76db6d6ebadd9249a4924ca65349249249a4924ca2d34924d2491493,
   0x5baddb5bb6d76bb6bb5baedb6d76b76baeb75b6edb5d76d6dd76bb5b6ddb6bb6b6ddaed75bb6db5d6edb6b76db5b,
   0x4ca2926d34924924934514924894934924934d149248b49349249a49369245a49229249a4912924ca49229246eb7,
   0x924ca6926534924924924da2922d349249249949a49229249129249b48a4926924932924924da692253492492492,
   0x24934d349249b49349249a49169244a49229249a4932924da49229249948a49269249129249b49a4922924932924,
   0xb6dd6ed6ebb5badbaedb6bb6daebb6baed6ebb6baed6eb76badd6edadd76daeb75baebaebadd9345349249949349,
   0x9269249a4d249368a4524924aeb6ebaebadd76d76b76baebadbaebb6b76b6eb6eb6dbadbb6d6ddb6baeb6ebaed76,
   0x34d229249a4d249129a4d24924d249249229b69229249249b4914914d26924ca45b4924926924924d24924922996,
   0x4914526924da4c94924926924924d249249268b69229249a4d249168a4d24924da4db49249269249249249b49149,
   0x6edaebadbaddca44949249269249249249b49349345229249a4d249329a4524924d249249268969269249249b493,
   0x6bb5dadd75d76badd6dbb6bb5bb5d76badb6db6ebb5baddadd6db76b6ddadd6ddadd75badb6dbb6d6dbaddb5bb6b,
   0xd76b76dadbb5d6ddb5dadb76bb6bb5b6dd75db6b75daed75b6ddb5db6bb6daebb5b76b75dadbb5bb6d75b76b6dd7,
   0x75bb6baddaed6dbb6bb5badbaebb6badbb6badb76baedadbaddb6b6db6dbadbb5d6ddb6b6dd6db75bb5d75d6ddad]

/-- The table of the `2300` vectors: field `24 * k + i` of width `3` is the coordinate `i` of the
vector of the point `k`, plus `4`. Its digits in base `2 ^ 368` are listed in three parts. -/
private def vectorTable : ℕ :=
  Nat.ofDigits (2 ^ 368) (vectorDigits₀ ++ vectorDigits₁ ++ vectorDigits₂)

/-- The coordinates of the vectors, read from `vectorTable`: `entry k i` is the coordinate `i`
of the vector of the point `k`. The row of the point is read first, so that the kernel shifts the
whole table once for each point. -/
private def entry (k i : ℕ) : ℤ :=
  (Nat.readField 3 (Nat.readField 72 vectorTable k) i : ℤ) - 4

/-- The coordinates of the vectors have absolute value at most `4`. -/
private theorem abs_entry_le (k i : ℕ) : |entry k i| ≤ 4 := by
  rw [entry, Nat.readField_eq_bitField]
  exact Nat.abs_bitField_sub_le (by norm_num) _ _

/-- **The vectors permuted by the model of `Co₂`**: a family of `2300` integer vectors of the
ambient space of the Leech lattice, indexed by the points of the model `Co2`. The isometries
`Co2.leechIsometryA` and `Co2.leechIsometryB` permute them up to sign as `Co2.a` and `Co2.b`
permute the points (`Co2.leechIsometryA_apply_leechVector`,
`Co2.leechIsometryB_apply_leechVector`), and the vectors of distinct points are neither equal nor
opposite (`Co2.leechVector_eq_or_eq_neg_iff`). -/
def leechVector (k : Fin 2300) : Fin 24 → ℚ :=
  fun i ↦ (entry k i : ℚ)

/-- The coordinates of `leechVector k` are the integers `entry k i`. -/
private theorem leechVector_eq (k : Fin 2300) :
    leechVector k = fun i : Fin 24 ↦ (entry k i : ℚ) :=
  rfl

/-- An isometry `g` for which `4 g` has the integer matrix `m` maps the vector of the point `k`
to plus or minus the vector of the point `l` as soon as the packed product of `m` and the first
vector is plus or minus four times the packed second vector. -/
private theorem apply_leechVector_of_sum_mul_pack_eq {g : Co0} {m : ℕ → ℕ → ℤ}
    (hg : ∀ j i : Fin 24, g (Pi.single j 1) i = (m j i : ℚ) / 4) (hm : ∀ j i, |m j i| ≤ 4)
    {k l : Fin 2300}
    (h : ∑ j ∈ Finset.range 24, entry k j * pack (m j) = 4 * pack (entry l) ∨
      ∑ j ∈ Finset.range 24, entry k j * pack (m j) = -4 * pack (entry l)) :
    g (leechVector k) = leechVector l ∨ g (leechVector k) = -leechVector l := by
  refine h.imp (fun h ↦ ?_) fun h ↦ ?_
  · rw [leechVector_eq, leechVector_eq, apply_intCast_eq_of_sum_mul_pack_eq hg hm
      (abs_entry_le k) (abs_entry_le l) (by norm_num) h]
    funext i
    norm_num
  · rw [leechVector_eq, leechVector_eq, apply_intCast_eq_of_sum_mul_pack_eq hg hm
      (abs_entry_le k) (abs_entry_le l) (by norm_num) h]
    funext i
    norm_num

/-- The check that four times an isometry, given by the table `T` of its matrix, maps the vector of
the point `k` to plus or minus four times the vector of the point `l`. For the stored coordinates
`x j` of the first vector, the stored rows `r j` of the matrix, the stored second vector `y` and the
all-ones vector `e`, the last three packed in base `4096 = 2 ^ 12`, this is the equation
`∑ j, (x j - 4) * (r j - 4 * e) = ± 4 * (y - 4 * e)`. It is multiplied out, and every term stands on
the side where its sign is positive; `384 * e` is the sum of the products `4 * (4 * e)` over the
`24` rows. -/
private def checkImage (T k l : ℕ) : Bool :=
  Nat.force (Nat.readField 72 vectorTable k) fun u ↦
  Nat.force (Nat.readField 72 vectorTable l) fun v ↦
    let x := Nat.readField 3 u
    let r j := Nat.packRow 12 (fun i ↦ Nat.readField 3 T (24 * j + i)) 24
    let y := Nat.packRow 12 (Nat.readField 3 v) 24
    let e := Nat.packRow 12 (fun _ ↦ 1) 24
    let p := Nat.sumRange (fun j ↦ x j * r j) 24 + 384 * e
    let n := 4 * (Nat.sumRange x 24 * e + Nat.sumRange r 24)
    p + 16 * e == n + 4 * y || p + 4 * y == n + 16 * e

/-- Let `g` be an isometry for which the table `T` stores the integer matrix of `4 g`: field
`24 * j + i` of width `3` is the coordinate `i` of the image of `4 eⱼ`, plus `4`. If
`checkImage T k l` is true, then `g` maps the vector of the point `k` to plus or minus the vector of
the point `l`. -/
private theorem apply_leechVector_of_checkImage {g : Co0} {T : ℕ}
    (hg : ∀ j i : Fin 24, g (Pi.single j 1) i =
      (((Nat.readField 3 T (24 * j + i) : ℤ) - 4 : ℤ) : ℚ) / 4)
    {k l : Fin 2300} (h : checkImage T k l) :
    g (leechVector k) = leechVector l ∨ g (leechVector k) = -leechVector l := by
  have he k i : entry k i = (Nat.readField 3 (Nat.readField 72 vectorTable k) i : ℤ) - 4 := by
    rw [entry]
  -- the packed product with the offsets multiplied out
  have hp (x r : ℕ → ℕ) (e : ℕ) : ∑ j ∈ Finset.range 24, ((x j : ℤ) - 4) * (r j - 4 * e) =
      (∑ j ∈ Finset.range 24, x j * r j + 384 * e : ℕ) -
        (4 * ((∑ j ∈ Finset.range 24, x j) * e + ∑ j ∈ Finset.range 24, r j) : ℕ) := by
    simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
      Finset.sum_const, Finset.card_range]
    push_cast
    ring
  refine apply_leechVector_of_sum_mul_pack_eq
    (m := fun j i ↦ (Nat.readField 3 T (24 * j + i) : ℤ) - 4) hg (fun j i ↦ ?_) ?_
  · rw [Nat.readField_eq_bitField]
    exact Nat.abs_bitField_sub_le (by norm_num) _ _
  simp only [checkImage, Nat.force_eq, Nat.sumRange_eq_sum_range, Bool.or_eq_true, beq_iff_eq] at h
  simp only [funext (he l), pack_sub_four, he k]
  rw [hp _ fun j ↦ Nat.packRow 12 (fun i ↦ Nat.readField 3 T (24 * j + i)) 24]
  omega

/-- The check `checkImage` succeeds for the table of `matrixA`, every point `k` and its image under
`Co2.a`. By `apply_leechVector_of_checkImage` this gives the action of `leechIsometryA` on the
vectors, `leechIsometryA_apply_leechVector`. -/
private theorem checkImage_a :
    ∀ k ∈ List.range 2300, checkImage matrixATable k (a (Fin.ofNat 2300 k)) := by
  decide +kernel

/-- The check `checkImage` succeeds for the table of `matrixB`, every point `k` and its image under
`Co2.b`. By `apply_leechVector_of_checkImage` this gives the action of `leechIsometryB` on the
vectors, `leechIsometryB_apply_leechVector`. -/
private theorem checkImage_b :
    ∀ k ∈ List.range 2300, checkImage matrixBTable k (b (Fin.ofNat 2300 k)) := by
  decide +kernel

/-- **The first isometry acts on the vectors as `Co2.a` acts on the points**, up to sign. -/
theorem leechIsometryA_apply_leechVector (k : Fin 2300) :
    leechIsometryA (leechVector k) = leechVector (a k) ∨
      leechIsometryA (leechVector k) = -leechVector (a k) := by
  have h := checkImage_a k (List.mem_range.mpr k.isLt)
  rw [Fin.ofNat_eq_cast, Fin.cast_val_eq_self] at h
  exact apply_leechVector_of_checkImage
    (fun j i ↦ by rw [leechIsometryA_apply_single, matrixA]) h

/-- **The second isometry acts on the vectors as `Co2.b` acts on the points**, up to sign. -/
theorem leechIsometryB_apply_leechVector (k : Fin 2300) :
    leechIsometryB (leechVector k) = leechVector (b k) ∨
      leechIsometryB (leechVector k) = -leechVector (b k) := by
  have h := checkImage_b k (List.mem_range.mpr k.isLt)
  rw [Fin.ofNat_eq_cast, Fin.cast_val_eq_self] at h
  exact apply_leechVector_of_checkImage
    (fun j i ↦ by rw [leechIsometryB_apply_single, matrixB]) h

/-! ### Vectors of distinct points are neither equal nor opposite -/

/-- The pair formed by the vector of a point and its negative. -/
private def pairSet (k : Fin 2300) : Set (Fin 24 → ℚ) :=
  {leechVector k, -leechVector k}

/-- Two points have the same pair exactly when their vectors are equal or opposite. -/
private theorem pairSet_eq_iff {k l : Fin 2300} :
    pairSet k = pairSet l ↔ leechVector k = leechVector l ∨ leechVector k = -leechVector l := by
  rw [pairSet, pairSet, Set.pair_eq_pair_iff]
  constructor
  · rintro (⟨h, -⟩ | ⟨h, -⟩)
    exacts [Or.inl h, Or.inr h]
  · rintro (h | h)
    · exact Or.inl ⟨h, congrArg Neg.neg h⟩
    · exact Or.inr ⟨h, by rw [h, neg_neg]⟩

/-- An isometry mapping the vector of `k` to plus or minus the vector of `l` maps the pair of `k`
onto the pair of `l`. -/
private theorem image_pairSet {g : Co0} {k l : Fin 2300}
    (h : g (leechVector k) = leechVector l ∨ g (leechVector k) = -leechVector l) :
    g '' pairSet k = pairSet l := by
  rw [pairSet, Set.image_pair, map_neg, pairSet]
  rcases h with h | h
  · rw [h]
  · rw [h, neg_neg, Set.pair_comm]

/-- Having equal or opposite vectors is a relation on the points that the model preserves: its
generators act on the pairs `±leechVector k` as two injective maps of the ambient space do. -/
private theorem pairSet_apply_eq_iff {ρ : Equiv.Perm (Fin 2300)} (hρ : ρ ∈ Co2)
    (k l : Fin 2300) : pairSet (ρ k) = pairSet (ρ l) ↔ pairSet k = pairSet l := by
  rw [Co2_def] at hρ
  induction hρ using Subgroup.closure_induction generalizing k l with
  | mem ρ hρ =>
    rcases hρ with rfl | rfl
    · rw [← image_pairSet (leechIsometryA_apply_leechVector k),
        ← image_pairSet (leechIsometryA_apply_leechVector l),
        Set.image_eq_image (EquivLike.injective leechIsometryA)]
    · rw [← image_pairSet (leechIsometryB_apply_leechVector k),
        ← image_pairSet (leechIsometryB_apply_leechVector l),
        Set.image_eq_image (EquivLike.injective leechIsometryB)]
  | one => rfl
  | mul ρ σ _ _ hρ hσ => rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hρ, hσ]
  | inv ρ _ hρ => rw [← hρ, Equiv.Perm.inv_def, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- The relation of having equal or opposite vectors, in terms of the action of the model. -/
private theorem pairSet_smul_eq_iff (ρ : Co2) (k l : Fin 2300) :
    pairSet (ρ • k) = pairSet (ρ • l) ↔ pairSet k = pairSet l :=
  pairSet_apply_eq_iff ρ.property k l

/-- The vectors of the points `0` and `1` differ, up to sign, in the coordinate `0`. -/
private theorem leechVector_one_apply_zero_ne :
    leechVector 1 0 ≠ leechVector 0 0 ∧ leechVector 1 0 ≠ -leechVector 0 0 := by
  decide +kernel

/-- **Vectors of distinct points are neither equal nor opposite.** Having equal or opposite
vectors is an equivalence relation on the points preserved by the model `Co2`; the model is
primitive and the relation does not hold between the points `0` and `1`, so it is equality. -/
theorem leechVector_eq_or_eq_neg_iff {k l : Fin 2300} :
    leechVector k = leechVector l ∨ leechVector k = -leechVector l ↔ k = l := by
  refine ⟨fun h ↦ ?_, fun h ↦ Or.inl (h ▸ rfl)⟩
  rw [← pairSet_eq_iff] at h
  -- The points whose pair is that of the point `0` form a block: a fibre of an invariant map.
  have hB : MulAction.IsBlock Co2 (pairSet ⁻¹' {pairSet 0}) :=
    MulAction.isBlock_preimage_singleton
      (fun ρ x z hxz ↦ (pairSet_smul_eq_iff ρ x z).mpr hxz) (pairSet 0)
  rcases MulAction.IsPreprimitive.isTrivialBlock_of_isBlock hB with hsub | huniv
  · obtain ⟨ρ, rfl⟩ := MulAction.exists_smul_eq Co2 (0 : Fin 2300) k
    have hl : ρ⁻¹ • l ∈ pairSet ⁻¹' {pairSet 0} := by
      rw [Set.mem_preimage, Set.mem_singleton_iff, ← pairSet_smul_eq_iff ρ, smul_inv_smul, ← h]
    exact eq_inv_smul_iff.mp (hsub (Set.mem_singleton (pairSet 0)) hl)
  · have h1 : pairSet 1 = pairSet 0 := Set.mem_singleton_iff.mp (huniv.ge (Set.mem_univ 1))
    rcases pairSet_eq_iff.mp h1 with h1 | h1
    · exact absurd (congrFun h1 0) leechVector_one_apply_zero_ne.1
    · exact absurd (congrFun h1 0) leechVector_one_apply_zero_ne.2

end

end TauCeti.Sporadic.Co2
