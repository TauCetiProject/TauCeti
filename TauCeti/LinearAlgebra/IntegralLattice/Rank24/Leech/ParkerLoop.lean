/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.Coding.Binary.Golay.ParkerLoop
public import TauCeti.InformationTheory.Coding.DotProductDual
public import TauCeti.LinearAlgebra.IntegralLattice.Rank24.Leech.Arf
public import TauCeti.LinearAlgebra.IntegralLattice.Rank24.Leech.Frame
public import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalGroup.Basic
public import Mathlib.GroupTheory.GroupExtension.Defs
import TauCeti.GroupTheory.SpecificGroups.Heisenberg.CentralExtension

/-!
# Conway's group `Q_x` and the Leech lattice modulo two

Conway's construction of the Monster starts from the extraspecial group `Q_x` of order `2 ^ 25`,
the diagonal extension `TauCeti.BinaryCode.CodeLoop.DiagonalExtension` of the Parker loop, whose
elements are the products `x_d * x_δ` for `d` in the Parker loop and `δ` a linear form on the
extended binary Golay code. This file identifies the quotient of `Q_x` by its centre `{1, x_{-1}}`
with the Leech lattice modulo two, `Λ / 2Λ`, compatibly with squares and commutators.

In the coordinates of `TauCeti.leechLattice`, where the form is half the dot product, put

* `λ_i = (-3/2 at i, 1/2 elsewhere)` for a coordinate `i`, and
* `λ_d = (1 on d, 0 elsewhere) + (|d| / 4) (1, …, 1)` for a Golay codeword `d`.

The classes of the `λ_i` in `Λ / 2Λ` are additive in `i` modulo the Golay code, so they define a
linear map `TauCeti.leechCocodeMap` from the dual of the Golay code, the Golay cocode, to
`Λ / 2Λ`. The classes of the `λ_d` are additive up to this map: `λ_d + λ_e` is congruent to
`λ_{d + e}` plus the image of the linear form `f ↦ |d ∩ e ∩ f| mod 2`
(`TauCeti.mk_leechGolayVector_add`). This is exactly the defect of multiplicativity of
`d ↦ x_d`, so `x_d * x_δ ↦ λ_d + λ_δ` is a group homomorphism
`TauCeti.BinaryGolay.leechModTwoHom` from `Q_x` to `Λ / 2Λ`. It is surjective with kernel the
centre, and it carries the squaring map and the commutator of `Q_x` to the quadratic form
`x ↦ ⟨x, x⟩ / 2 mod 2` of `Λ / 2Λ` and to its polar form. So `Q_x` is an extension of `Λ / 2Λ` by
a group of order two with squaring form this quadratic form, and the linear automorphisms of
`Λ / 2Λ` induced by automorphisms of `Q_x` are exactly its isometries.

This is the isomorphism of Seysen, Theorem 6.1: in his coordinates, which are twice the ones used
here, `λ_d` is congruent modulo `2Λ` to the vector `(2 on d, 0 elsewhere)` or
`(0 on d, 2 elsewhere)` according as `|d|` is `0` or `4` modulo `8`. It differs from the
homomorphism of Conway, Theorem 2, which uses `(2 on d, 0 elsewhere)` for every `d`.

## Main definitions

* `TauCeti.leechCoordinateVector`: the minimal vector `λ_i` of the Leech lattice.
* `TauCeti.leechGolayVector`: the vector `λ_d` of the Leech lattice.
* `TauCeti.leechCocodeMap`: the linear map from the dual of the Golay code to `Λ / 2Λ` sending
  the form `c ↦ w ⬝ᵥ c` to the class of `∑ i, w i • λ_i`.
* `TauCeti.BinaryGolay.leechModTwoHom`: the homomorphism from `Q_x` to `Λ / 2Λ`.
* `TauCeti.BinaryGolay.centerQuotientEquivLeechModTwo`: the induced isomorphism from `Q_x`
  modulo its centre onto `Λ / 2Λ`.
* `TauCeti.BinaryGolay.leechModTwoAutHom`: the automorphism of `Λ / 2Λ` induced by an
  automorphism of `Q_x`.
* `TauCeti.BinaryGolay.leechModTwoExtension`: the group `Q_x` as an extension of `Λ / 2Λ` by a
  group of order two.

## Main results

* `TauCeti.isTotallyIsotropic_range_leechCocodeMap` and `TauCeti.leechCocodeMap_injective`: the
  Golay cocode embeds in `Λ / 2Λ` as a totally singular subspace.
* `TauCeti.mk_leechGolayVector_add`: the classes of the `λ_d` are additive up to the image of the
  associator form of the Golay code.
* `TauCeti.mk_leechGolayVector_eq_leechFrameClass`,
  `TauCeti.BinaryGolay.leechModTwoHom_ofLoop_eq_leechFrameClass`: the class of `λ_Ω`, for the
  all-ones codeword `Ω`, is the frame class of `Λ / 2Λ`, so the elements `x_{±Ω}` of `Q_x` map to
  the frame class.
* `TauCeti.mk_eq_mk_leechGolayVector_add_of_forall_apply_eq_ite`,
  `TauCeti.mk_eq_mk_leechCoordinateVector_add_of_forall_apply_eq_ite`: the classes of the vectors
  obtained from `λ_e` and `λ_i` by negating the coordinates in a Golay codeword `d`.
* `TauCeti.BinaryGolay.ker_leechModTwoHom` and `TauCeti.BinaryGolay.leechModTwoHom_surjective`:
  the homomorphism is onto, and its kernel is the centre `{1, x_{-1}}`.
* `TauCeti.BinaryGolay.ker_leechModTwoAutHom`: the automorphisms of `Q_x` acting trivially on
  `Λ / 2Λ` are the inner automorphisms.
* `TauCeti.BinaryGolay.mul_self_eq_ofLoop_ofSign_reduceModTwo`: the square of `x` is
  `x_{-1} ^ q(v)` for the quadratic form `q` of `Λ / 2Λ` and the image `v` of `x`.
* `TauCeti.BinaryGolay.mul_eq_ofLoop_ofSign_polar_mul_swap`: the commutator of `x` and `y` is
  `x_{-1} ^ b(v, w)` for the polar form `b` of `q` and the images `v`, `w` of `x`, `y`.
* `TauCeti.BinaryGolay.commute_iff_polar_reduceModTwo_leechModTwoHom_eq_zero`: so `x` and `y`
  commute exactly when `b(v, w) = 0`.
* `TauCeti.BinaryGolay.exists_mulAut_leechModTwoHom_eq_iff_mem_orthogonalGroup`: a linear
  automorphism of `Λ / 2Λ` is induced by an automorphism of `Q_x` exactly when it preserves `q`.

## References

* J. H. Conway, *A simple construction for the Fischer–Griess monster group*, Invent. Math.
  **79** (1985), 513–540, Theorem 2.
* M. Seysen, *A computer-friendly construction of the monster*, arXiv:2002.10921, Theorem 6.1.
* G. Höhn and M. Seysen, *The order of the Monster finite simple group*, arXiv:2508.01037,
  §2.1.
-/

public section

namespace TauCeti

open IntegralLattice BinaryGolay BinaryCode Matrix

/-! ### The vectors `λ_i` -/

/-- The vector with coordinate `-3/2` at `i` and `1/2` elsewhere lies in the Leech lattice: it is
the minimal vector of shape `(-3, 1²³)` of the zero codeword. -/
private theorem coordinateVector_mem (i : Fin 24) :
    (fun k ↦ if k = i then -(3 / 2) else 1 / 2 : Fin 24 → ℚ) ∈ leechLattice.carrier := by
  have h : (fun k ↦ if k = i then -(3 / 2) else 1 / 2 : Fin 24 → ℚ) =
      fun k ↦ (leechOddVector 0 i k : ℚ) / 2 := by
    funext k
    by_cases hk : k = i <;> simp [hk]
    norm_num
  exact h ▸ (leechOddVector_mem BinaryGolay.code.zero_mem i).1

/-- **The vector `λ_i`.** The minimal vector of the Leech lattice with coordinate `-3/2` at `i`
and `1/2` elsewhere. The elements `x_i` of Conway's group `Q_x` map to its class modulo `2Λ`. -/
noncomputable def leechCoordinateVector (i : Fin 24) : leechLattice :=
  ⟨fun k ↦ if k = i then -(3 / 2) else 1 / 2, coordinateVector_mem i⟩

/-- The coordinates of `λ_i`. -/
@[simp]
theorem leechCoordinateVector_apply (i k : Fin 24) :
    (leechCoordinateVector i : Fin 24 → ℚ) k = if k = i then -(3 / 2) else 1 / 2 :=
  (rfl)

/-- The vector `λ_0` is the odd shift generating the Leech lattice over the Golay
Construction B lattice. -/
theorem coe_leechCoordinateVector_zero :
    (leechCoordinateVector 0 : Fin 24 → ℚ) = leechShift :=
  funext fun k ↦ (leechCoordinateVector_apply 0 k).trans (leechShift_apply k).symm

/-- The dot product with `λ_i` is half the coordinate sum minus twice the coordinate `i`. -/
theorem dotProduct_leechCoordinateVector (x : Fin 24 → ℚ) (i : Fin 24) :
    x ⬝ᵥ (leechCoordinateVector i : Fin 24 → ℚ) = (∑ k, x k) / 2 - 2 * x i := by
  have h (k : Fin 24) : (leechCoordinateVector i : Fin 24 → ℚ) k =
      1 / 2 - 2 * if k = i then 1 else 0 := by
    rw [leechCoordinateVector_apply]
    split_ifs <;> norm_num
  simp only [dotProduct, h, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

/-- The coordinate sum of `λ_i` is `10`. -/
private theorem sum_leechCoordinateVector (i : Fin 24) :
    ∑ k, (leechCoordinateVector i : Fin 24 → ℚ) k = 10 := by
  have h := dotProduct_leechCoordinateVector 1 i
  rw [one_dotProduct] at h
  rw [h]
  norm_num

/-- The vectors `λ_i` have norm `4`: they are minimal vectors of the Leech lattice. -/
@[simp]
theorem norm_leechCoordinateVector (i : Fin 24) :
    leechLattice.norm (leechCoordinateVector i : Fin 24 → ℚ) = 4 := by
  rw [norm_apply, leechLattice_form, ConstructionA.form_apply, dotProduct_leechCoordinateVector,
    sum_leechCoordinateVector, leechCoordinateVector_apply]
  norm_num

/-! ### The vectors `λ_d` -/

/-- An integer vector that reduces modulo two to a Golay codeword plus a constant reduces to a
Golay codeword, because the all-ones word is a codeword. -/
private theorem intCast_mem_code_of_eq_add {c : Fin 24 → ZMod 2} (hc : c ∈ BinaryGolay.code)
    (a : ZMod 2) (b : Fin 24 → ℤ) (h : ∀ k, (b k : ZMod 2) = c k + a) :
    (fun k ↦ (b k : ZMod 2)) ∈ BinaryGolay.code := by
  have hb : (fun k ↦ (b k : ZMod 2)) = c + a • 1 := by
    funext k
    simp [h]
  rw [hb]
  exact BinaryGolay.code.add_mem hc
    (BinaryGolay.code.smul_mem _ (one_mem_of_isSelfDual BinaryGolay.isSelfDual_code))

/-- The weight of a Golay codeword `d` is `4 n` for the quotient `n = |d| / 4` that occurs in the
vector `λ_d`. -/
private theorem exists_hammingNorm_eq_four_mul (d : BinaryGolay.code) :
    ∃ n, hammingNorm (d : Fin 24 → ZMod 2) = 4 * n ∧
      hammingNorm (d : Fin 24 → ZMod 2) / 4 = n :=
  ⟨_, (Nat.mul_div_cancel'
    (isDoublyEven_iff.mp BinaryGolay.isDoublyEven_code d d.property)).symm, rfl⟩

/-- The vector with coordinates `1` on a Golay codeword `d` and `0` elsewhere, shifted by
`|d| / 4` times the all-ones vector, lies in the Leech lattice. -/
private theorem golayVector_mem (d : BinaryGolay.code) :
    (fun k ↦ (((d : Fin 24 → ZMod 2) k).val : ℚ) +
      (hammingNorm (d : Fin 24 → ZMod 2) / 4 : ℕ)) ∈ leechLattice.carrier := by
  obtain ⟨n, hn, hdiv⟩ := exists_hammingNorm_eq_four_mul d
  rw [hdiv]
  -- The integer vector `d + n (1, …, 1)` reduces to a codeword and has coordinate sum `28 n`.
  have hmem := (ConstructionB.intCast_mem_lattice BinaryGolay.code
    fun k ↦ (((d : Fin 24 → ZMod 2) k).val : ℤ) + n).mpr ⟨?_, ?_⟩
  · refine constructionBLattice_carrier_le_leechLattice_carrier (constructionBLattice_carrier ▸ ?_)
    simpa using hmem
  · exact intCast_mem_code_of_eq_add d.property n _ fun k ↦ by simp
  · simp only [Finset.sum_add_distrib, ← Nat.cast_sum, sum_val_eq_hammingNorm, hn,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    omega

/-- **The vector `λ_d`.** For a codeword `d` of the extended binary Golay code, the vector of the
Leech lattice with coordinates `1` on `d` and `0` elsewhere, shifted by `|d| / 4` times the
all-ones vector. The elements `x_d` of Conway's group `Q_x` map to its class modulo `2Λ`. -/
noncomputable def leechGolayVector (d : BinaryGolay.code) : leechLattice :=
  ⟨fun k ↦ (((d : Fin 24 → ZMod 2) k).val : ℚ) + (hammingNorm (d : Fin 24 → ZMod 2) / 4 : ℕ),
    golayVector_mem d⟩

/-- The coordinates of `λ_d`. -/
@[simp]
theorem leechGolayVector_apply (d : BinaryGolay.code) (k : Fin 24) :
    (leechGolayVector d : Fin 24 → ℚ) k =
      (((d : Fin 24 → ZMod 2) k).val : ℚ) + (hammingNorm (d : Fin 24 → ZMod 2) / 4 : ℕ) :=
  (rfl)

/-! ### Congruences modulo `2Λ` and pairings in coordinates -/

/-- Two vectors of the Leech lattice whose difference is twice an integer vector reducing to a
Golay codeword and of coordinate sum divisible by four are congruent modulo `2Λ`. -/
private theorem mk_eq_mk_of_sub_eq {x y : leechLattice} (b : Fin 24 → ℤ)
    (hb : (fun i ↦ (b i : ZMod 2)) ∈ BinaryGolay.code) (hsum : 4 ∣ ∑ i, b i)
    (h : ∀ k, (x : Fin 24 → ℚ) k - (y : Fin 24 → ℚ) k = 2 * b k) :
    (Submodule.Quotient.mk x : QuotSMulTop (2 : ℤ) leechLattice) = Submodule.Quotient.mk y := by
  rw [Submodule.Quotient.eq, Submodule.mem_smul_pointwise_iff_exists]
  refine ⟨⟨fun i ↦ (b i : ℚ), constructionBLattice_carrier_le_leechLattice_carrier
    (constructionBLattice_carrier ▸ (ConstructionB.intCast_mem_lattice _ b).mpr ⟨hb, hsum⟩)⟩,
    Submodule.mem_top, Subtype.ext (funext fun k ↦ ?_)⟩
  simp only [Submodule.coe_smul, Pi.smul_apply, Submodule.coe_sub, Pi.sub_apply, zsmul_eq_mul,
    Int.cast_ofNat]
  exact (h k).symm

/-- The integral form of the Leech lattice is half the dot product of coordinates. -/
private theorem integralForm_eq_of_dotProduct_eq {x y : leechLattice} {N : ℤ}
    (h : (x : Fin 24 → ℚ) ⬝ᵥ (y : Fin 24 → ℚ) = 2 * N) : leechLattice.integralForm x y = N := by
  refine Int.cast_injective (α := ℚ) ?_
  rw [integralForm_cast, leechLattice_form, ConstructionA.form_apply, h]
  exact mul_div_cancel_left₀ _ two_ne_zero

/-- The quadratic form of `Λ / 2Λ` at the class of a vector whose dot product with itself is
`4 N` is `N` modulo two. -/
private theorem reduceModTwo_mk_of_dotProduct_eq {x : leechLattice} {N : ℤ}
    (h : (x : Fin 24 → ℚ) ⬝ᵥ (x : Fin 24 → ℚ) = 4 * N) :
    (leechLattice.quadraticForm isEven_leechLattice).reduceModTwo (Submodule.Quotient.mk x) =
      (N : ZMod 2) := by
  rw [QuadraticForm.reduceModTwo_mk, quadraticForm_apply, integralNorm_apply,
    integralForm_eq_of_dotProduct_eq (N := 2 * N) (by rw [h]; push_cast; ring),
    Int.mul_ediv_cancel_left _ two_ne_zero]

/-- The polar form of `Λ / 2Λ` at the classes of two vectors whose dot product is `2 N` is `N`
modulo two. -/
private theorem polar_reduceModTwo_mk_of_dotProduct_eq {x y : leechLattice} {N : ℤ}
    (h : (x : Fin 24 → ℚ) ⬝ᵥ (y : Fin 24 → ℚ) = 2 * N) :
    QuadraticMap.polar (leechLattice.quadraticForm isEven_leechLattice).reduceModTwo
      (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) = (N : ZMod 2) := by
  rw [QuadraticForm.polar_reduceModTwo_mk, polar_quadraticForm,
    integralForm_eq_of_dotProduct_eq h]

/-- The vectors `λ_i` are singular modulo two: they have norm `4`. -/
private theorem reduceModTwo_mk_leechCoordinateVector (i : Fin 24) :
    (leechLattice.quadraticForm isEven_leechLattice).reduceModTwo
      (Submodule.Quotient.mk (leechCoordinateVector i)) = 0 := by
  rw [reduceModTwo_mk_of_dotProduct_eq (N := 2)]
  · decide
  · rw [dotProduct_leechCoordinateVector, sum_leechCoordinateVector, leechCoordinateVector_apply]
    norm_num

/-- The vectors `λ_i` are pairwise orthogonal modulo two: their inner products are `4` and
`2`. -/
private theorem polar_reduceModTwo_mk_leechCoordinateVector (i j : Fin 24) :
    QuadraticMap.polar (leechLattice.quadraticForm isEven_leechLattice).reduceModTwo
      (Submodule.Quotient.mk (leechCoordinateVector i))
      (Submodule.Quotient.mk (leechCoordinateVector j)) = 0 := by
  rw [polar_reduceModTwo_mk_of_dotProduct_eq (N := if j = i then 4 else 2)]
  · split_ifs <;> decide
  · rw [dotProduct_leechCoordinateVector, sum_leechCoordinateVector, leechCoordinateVector_apply]
    split_ifs <;> norm_num

/-- The vector `λ_d` of the zero codeword is zero. -/
@[simp]
theorem leechGolayVector_zero : leechGolayVector 0 = 0 :=
  Subtype.ext (funext fun k ↦ by simp)

/-- **The quadratic form at `λ_d`**: the class of `λ_d` in `Λ / 2Λ` is singular or not according
as `|d| / 4` is even or odd, as for the squares of the elements of the Parker loop. -/
theorem reduceModTwo_mk_leechGolayVector (d : BinaryGolay.code) :
    (leechLattice.quadraticForm isEven_leechLattice).reduceModTwo
      (Submodule.Quotient.mk (leechGolayVector d)) =
        ((hammingNorm (d : Fin 24 → ZMod 2) / 4 : ℕ) : ZMod 2) := by
  obtain ⟨n, hn, hdiv⟩ := exists_hammingNorm_eq_four_mul d
  rw [reduceModTwo_mk_of_dotProduct_eq (N := n + 8 * n ^ 2), hdiv]
  · have h8 : (8 : ZMod 2) = 0 := by decide
    simp [h8]
  · -- The coordinates are `0` or `1` shifted by `n`, and `4 n` of them are shifted ones.
    have hsq (k : Fin 24) :
        (leechGolayVector d : Fin 24 → ℚ) k * (leechGolayVector d : Fin 24 → ℚ) k =
          (((d : Fin 24 → ZMod 2) k).val : ℚ) + 2 * n * (((d : Fin 24 → ZMod 2) k).val : ℚ) +
            (n : ℚ) ^ 2 := by
      have h : ((((d : Fin 24 → ZMod 2) k).val : ℚ)) * (((d : Fin 24 → ZMod 2) k).val : ℚ) =
          (((d : Fin 24 → ZMod 2) k).val : ℚ) :=
        mod_cast (by decide : ∀ a : ZMod 2, a.val * a.val = a.val) _
      rw [leechGolayVector_apply, hdiv]
      linear_combination h
    simp only [dotProduct, hsq, Finset.sum_add_distrib, ← Finset.mul_sum, ← Nat.cast_sum,
      sum_val_eq_hammingNorm, hn, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    ring

/-- The inner product of `λ_d` and `λ_i` is the coordinate `i` of `d` modulo two. -/
private theorem polar_reduceModTwo_mk_leechGolayVector_mk_leechCoordinateVector
    (d : BinaryGolay.code) (i : Fin 24) :
    QuadraticMap.polar (leechLattice.quadraticForm isEven_leechLattice).reduceModTwo
      (Submodule.Quotient.mk (leechGolayVector d))
      (Submodule.Quotient.mk (leechCoordinateVector i)) = (d : Fin 24 → ZMod 2) i := by
  obtain ⟨n, hn, hdiv⟩ := exists_hammingNorm_eq_four_mul d
  rw [polar_reduceModTwo_mk_of_dotProduct_eq (N := 6 * n - ((d : Fin 24 → ZMod 2) i).val)]
  · have h6 : (6 : ZMod 2) = 0 := by decide
    simp [h6]
  · rw [dotProduct_leechCoordinateVector]
    simp only [leechGolayVector_apply, hdiv, Finset.sum_add_distrib, ← Nat.cast_sum,
      sum_val_eq_hammingNorm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hn]
    push_cast
    ring

/-! ### The Golay cocode in `Λ / 2Λ` -/

/-- The linear map from binary words to `Λ / 2Λ` sending the coordinate word `eᵢ` to the class
of `λ_i`. -/
private noncomputable def coordinateMap :
    (Fin 24 → ZMod 2) →ₗ[ZMod 2] QuotSMulTop (2 : ℤ) leechLattice :=
  Fintype.linearCombination (ZMod 2) fun i ↦ Submodule.Quotient.mk (leechCoordinateVector i)

/-- The image of a binary word is the sum of the classes of the `λ_i` over its support. -/
private theorem coordinateMap_apply (w : Fin 24 → ZMod 2) :
    coordinateMap w = ∑ i, w i •
      (Submodule.Quotient.mk (leechCoordinateVector i) : QuotSMulTop (2 : ℤ) leechLattice) :=
  Fintype.linearCombination_apply _ _ _

/-- The image of a binary word is the class of the sum of the `λ_i` over its support. -/
private theorem coordinateMap_eq_mk (w : Fin 24 → ZMod 2) :
    coordinateMap w = Submodule.Quotient.mk (∑ i, (w i).val • leechCoordinateVector i) := by
  rw [coordinateMap_apply, ← Submodule.mkQ_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_smul, ← Nat.cast_smul_eq_nsmul (ZMod 2),
    ZMod.natCast_zmod_val]

/-- The sum of the `λ_i` over the support of a binary word `w` has coordinates `|w| / 2` off the
support and `|w| / 2 - 2` on it. -/
private theorem sum_val_smul_leechCoordinateVector_apply (w : Fin 24 → ZMod 2) (k : Fin 24) :
    ((∑ i, (w i).val • leechCoordinateVector i : leechLattice) : Fin 24 → ℚ) k =
      (hammingNorm w : ℚ) / 2 - 2 * (w k).val := by
  have h := dotProduct_leechCoordinateVector (fun i ↦ ((w i).val : ℚ)) k
  rw [← Nat.cast_sum, sum_val_eq_hammingNorm] at h
  rw [← h, Submodule.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Submodule.coe_smul_of_tower, Pi.smul_apply, nsmul_eq_mul,
    leechCoordinateVector_apply, eq_comm]

/-- The sum of the `λ_i` over the support of a Golay codeword lies in `2Λ`. -/
private theorem coordinateMap_eq_zero_of_mem {c : Fin 24 → ZMod 2} (hc : c ∈ BinaryGolay.code) :
    coordinateMap c = 0 := by
  obtain ⟨n, hn⟩ := isDoublyEven_iff.mp isDoublyEven_code c hc
  rw [coordinateMap_eq_mk, ← Submodule.Quotient.mk_zero]
  -- Half the sum is the integer vector `n (1, …, 1) - c`, of coordinate sum `20 n`.
  refine mk_eq_mk_of_sub_eq (fun k ↦ (n : ℤ) - (c k).val) ?_ ?_ fun k ↦ ?_
  · exact intCast_mem_code_of_eq_add hc n _ fun k ↦ by simp [CharTwo.sub_eq_add, add_comm]
  · simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_sum, sum_val_eq_hammingNorm, hn, nsmul_eq_mul]
    omega
  · rw [sum_val_smul_leechCoordinateVector_apply, hn]
    simp only [Submodule.coe_zero, Pi.zero_apply]
    push_cast
    ring

/-- **The Golay cocode in the Leech lattice modulo two.** The linear map from the dual of the
extended binary Golay code to `Λ / 2Λ` sending the linear form `c ↦ w ⬝ᵥ c` of a binary word `w`
to the class of the sum of the vectors `λ_i` over the support of `w`. The elements `x_δ` of
Conway's group `Q_x` map to its values. -/
noncomputable def leechCocodeMap :
    Module.Dual (ZMod 2) BinaryGolay.code →ₗ[ZMod 2] QuotSMulTop (2 : ℤ) leechLattice :=
  (LinearMap.ker (Submodule.dotProductDual BinaryGolay.code)).liftQ coordinateMap
      (by
        rw [Submodule.ker_dotProductDual, euclideanDual_code]
        exact fun c hc ↦ LinearMap.mem_ker.mpr (coordinateMap_eq_zero_of_mem hc)) ∘ₗ
    ((Submodule.dotProductDual BinaryGolay.code).quotKerEquivOfSurjective
      (Submodule.dotProductDual_surjective BinaryGolay.code)).symm.toLinearMap

/-- The map from the Golay cocode to `Λ / 2Λ` lifts the map on binary words. -/
private theorem leechCocodeMap_dotProductDual_eq_coordinateMap (w : Fin 24 → ZMod 2) :
    leechCocodeMap (Submodule.dotProductDual BinaryGolay.code w) = coordinateMap w := by
  simp [leechCocodeMap]

/-- The image of the linear form `c ↦ w ⬝ᵥ c` on the Golay code is the sum of the classes of the
vectors `λ_i` over the support of `w`. -/
theorem leechCocodeMap_dotProductDual (w : Fin 24 → ZMod 2) :
    leechCocodeMap (Submodule.dotProductDual BinaryGolay.code w) = ∑ i, w i •
      (Submodule.Quotient.mk (leechCoordinateVector i) : QuotSMulTop (2 : ℤ) leechLattice) := by
  rw [leechCocodeMap_dotProductDual_eq_coordinateMap, coordinateMap_apply]

/-- **The image of `x_i`**: the linear form `c ↦ c i` on the Golay code maps to the class of
`λ_i`. -/
@[simp]
theorem leechCocodeMap_dotProductDual_single (i : Fin 24) :
    leechCocodeMap (Submodule.dotProductDual BinaryGolay.code (Pi.single i 1)) =
      Submodule.Quotient.mk (leechCoordinateVector i) := by
  simp [leechCocodeMap_dotProductDual, Pi.single_apply]

/-- **The image of the Golay cocode is totally singular**: the quadratic form of `Λ / 2Λ` vanishes
on it, because the vectors `λ_i` have norm `4` and inner products `2`. -/
theorem isTotallyIsotropic_range_leechCocodeMap :
    (leechLattice.quadraticForm isEven_leechLattice).reduceModTwo.IsTotallyIsotropic
      (LinearMap.range leechCocodeMap) := by
  have hcomp : leechCocodeMap ∘ₗ Submodule.dotProductDual BinaryGolay.code = coordinateMap :=
    LinearMap.ext leechCocodeMap_dotProductDual_eq_coordinateMap
  rw [← LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr
    (Submodule.dotProductDual_surjective BinaryGolay.code)), hcomp, coordinateMap,
    Fintype.range_linearCombination, QuadraticMap.isTotallyIsotropic_span_iff]
  refine ⟨?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact reduceModTwo_mk_leechCoordinateVector i
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    exact polar_reduceModTwo_mk_leechCoordinateVector i j

/-- **The pairing of `λ_d` with the Golay cocode**: the inner product modulo two of `λ_d` with
the image of a linear form `χ` on the Golay code is `χ d`. -/
theorem polar_reduceModTwo_mk_leechGolayVector_leechCocodeMap (d : BinaryGolay.code)
    (χ : Module.Dual (ZMod 2) BinaryGolay.code) :
    QuadraticMap.polar (leechLattice.quadraticForm isEven_leechLattice).reduceModTwo
      (Submodule.Quotient.mk (leechGolayVector d)) (leechCocodeMap χ) = χ d := by
  obtain ⟨w, rfl⟩ := Submodule.dotProductDual_surjective BinaryGolay.code χ
  rw [leechCocodeMap_dotProductDual, ← QuadraticMap.polarBilin_apply_apply, map_sum]
  simp only [map_smul, QuadraticMap.polarBilin_apply_apply,
    polar_reduceModTwo_mk_leechGolayVector_mk_leechCoordinateVector, smul_eq_mul,
    Submodule.dotProductDual_apply, dotProduct]

/-- **The quadratic form at `λ_d + λ_δ`**: the quadratic form of `Λ / 2Λ` at the sum of the class
of `λ_d` and of the image of a linear form `χ` on the Golay code is `|d| / 4 + χ d` modulo two. -/
theorem reduceModTwo_mk_leechGolayVector_add_leechCocodeMap (d : BinaryGolay.code)
    (χ : Module.Dual (ZMod 2) BinaryGolay.code) :
    (leechLattice.quadraticForm isEven_leechLattice).reduceModTwo
      (Submodule.Quotient.mk (leechGolayVector d) + leechCocodeMap χ) =
        ((hammingNorm (d : Fin 24 → ZMod 2) / 4 : ℕ) : ZMod 2) + χ d :=
  (QuadraticMap.map_add _ _ _).trans <| by
    rw [reduceModTwo_mk_leechGolayVector, polar_reduceModTwo_mk_leechGolayVector_leechCocodeMap,
      isTotallyIsotropic_range_leechCocodeMap.apply_eq_zero (LinearMap.mem_range_self _ _),
      add_zero]

/-- The map from the Golay cocode to `Λ / 2Λ` is injective: a linear form on the Golay code is
recovered from the pairings of its image with the vectors `λ_d`. -/
theorem leechCocodeMap_injective : Function.Injective leechCocodeMap := by
  refine (injective_iff_map_eq_zero leechCocodeMap).mpr fun χ hχ ↦ LinearMap.ext fun d ↦ ?_
  rw [← polar_reduceModTwo_mk_leechGolayVector_leechCocodeMap, hχ, LinearMap.zero_apply]
  exact QuadraticMap.polar_zero_right _ _

/-- The image of the associator form of two Golay codewords, the linear form
`f ↦ |d ∩ e ∩ f| mod 2`, is the class of the sum of the vectors `λ_i` over the intersection of
their supports. -/
private theorem leechCocodeMap_associatorForm_eq_mk (d e : BinaryGolay.code) :
    leechCocodeMap (associatorForm BinaryGolay.code d e) = Submodule.Quotient.mk
      (∑ i, (((d : Fin 24 → ZMod 2) * (e : Fin 24 → ZMod 2)) i).val • leechCoordinateVector i) := by
  have hform : associatorForm BinaryGolay.code d e = Submodule.dotProductDual BinaryGolay.code
      ((d : Fin 24 → ZMod 2) * (e : Fin 24 → ZMod 2)) :=
    LinearMap.ext fun f ↦ by rw [associatorForm_apply, Submodule.dotProductDual_apply]
  rw [hform, leechCocodeMap_dotProductDual_eq_coordinateMap, coordinateMap_eq_mk]

/-- **The classes of the vectors `λ_d` are additive up to the Golay cocode**: the class of
`λ_{d + e}` in `Λ / 2Λ` is the sum of the classes of `λ_d` and `λ_e` and of the image of the
linear form `f ↦ |d ∩ e ∩ f| mod 2`, the associator form of the Golay code. -/
theorem mk_leechGolayVector_add (d e : BinaryGolay.code) :
    (Submodule.Quotient.mk (leechGolayVector (d + e)) : QuotSMulTop (2 : ℤ) leechLattice) =
      Submodule.Quotient.mk (leechGolayVector d) + Submodule.Quotient.mk (leechGolayVector e) +
        leechCocodeMap (associatorForm BinaryGolay.code d e) := by
  obtain ⟨a, ha, ha'⟩ := exists_hammingNorm_eq_four_mul d
  obtain ⟨b, hb, hb'⟩ := exists_hammingNorm_eq_four_mul e
  obtain ⟨c, hc, hc'⟩ := exists_hammingNorm_eq_four_mul (d + e)
  rw [Submodule.coe_add] at hc hc'
  have hval : ∀ s t : ZMod 2, (s + t).val + 2 * (s * t).val = s.val + t.val := by decide
  -- The supports of `d` and `e` meet in `2 m` coordinates, with `a + b = c + m`.
  have hw : hammingNorm ((d : Fin 24 → ZMod 2) + (e : Fin 24 → ZMod 2)) +
      2 * hammingNorm ((d : Fin 24 → ZMod 2) * (e : Fin 24 → ZMod 2)) =
        hammingNorm (d : Fin 24 → ZMod 2) + hammingNorm (e : Fin 24 → ZMod 2) := by
    simp only [← sum_val_eq_hammingNorm, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ hval _ _
  obtain ⟨m, hm, habc⟩ : ∃ m,
      hammingNorm ((d : Fin 24 → ZMod 2) * (e : Fin 24 → ZMod 2)) = 2 * m ∧ a + b = c + m :=
    ⟨a + b - c, by omega, by omega⟩
  have habc' : (a : ℚ) + b = c + m := mod_cast habc
  rw [leechCocodeMap_associatorForm_eq_mk, ← Submodule.Quotient.mk_add,
    ← Submodule.Quotient.mk_add]
  -- The two sides differ by twice the constant vector `-m (1, …, 1)`.
  refine mk_eq_mk_of_sub_eq (fun _ ↦ -(m : ℤ)) ?_ ?_ fun k ↦ ?_
  · exact intCast_mem_code_of_eq_add BinaryGolay.code.zero_mem (-(m : ZMod 2)) _ fun k ↦ by simp
  · exact ⟨-(6 * m), by simp; ring⟩
  · have hadd : ((((d : Fin 24 → ZMod 2) k + (e : Fin 24 → ZMod 2) k).val : ℕ) : ℚ) +
        2 * (((d : Fin 24 → ZMod 2) k * (e : Fin 24 → ZMod 2) k).val : ℕ) =
          ((d : Fin 24 → ZMod 2) k).val + ((e : Fin 24 → ZMod 2) k).val :=
      mod_cast hval _ _
    simp only [Submodule.coe_add, Pi.add_apply, leechGolayVector_apply,
      sum_val_smul_leechCoordinateVector_apply, ha', hb', hc', hm]
    rw [Pi.mul_apply]
    push_cast
    linear_combination hadd - habc'

open Finset in
/-- **The inner product of `λ_d` and `λ_e`** modulo two is half the size of the intersection of
the supports of `d` and `e`, as for the commutators of the elements of the Parker loop. -/
theorem polar_reduceModTwo_mk_leechGolayVector (d e : BinaryGolay.code) :
    QuadraticMap.polar (leechLattice.quadraticForm isEven_leechLattice).reduceModTwo
      (Submodule.Quotient.mk (leechGolayVector d)) (Submodule.Quotient.mk (leechGolayVector e)) =
        ((#{i | (d : Fin 24 → ZMod 2) i ≠ 0 ∧ (e : Fin 24 → ZMod 2) i ≠ 0} / 2 : ℕ) : ZMod 2) := by
  have hadd : (Submodule.Quotient.mk (leechGolayVector d) : QuotSMulTop (2 : ℤ) leechLattice) +
      Submodule.Quotient.mk (leechGolayVector e) =
        Submodule.Quotient.mk (leechGolayVector (d + e)) +
          leechCocodeMap (associatorForm BinaryGolay.code d e) := by
    simp [mk_leechGolayVector_add, add_assoc, ZModModule.add_self]
  rw [QuadraticMap.polar, hadd, reduceModTwo_mk_leechGolayVector_add_leechCocodeMap,
    associatorForm_apply, Submodule.coe_add, dotProduct_add, mul_dotProduct_left,
    mul_dotProduct_right]
  simp only [reduceModTwo_mk_leechGolayVector,
    isDoublyEven_code.natCast_hammingNorm_add_div_four d.property e.property]
  linear_combination CharTwo.add_self_eq_zero ((d : Fin 24 → ZMod 2) ⬝ᵥ (e : Fin 24 → ZMod 2))

/-! ### The frame class and sign changes on Golay codewords -/

/-- The all-ones vector `4 e₀ + 2 λ₀` lies in the Leech lattice, and its class in `Λ / 2Λ` is the
frame class. -/
private theorem exists_forall_apply_eq_one_and_mk_eq_leechFrameClass :
    ∃ u : leechLattice, (∀ k, (u : Fin 24 → ℚ) k = 1) ∧
      (Submodule.Quotient.mk u : QuotSMulTop (2 : ℤ) leechLattice) = leechFrameClass := by
  refine ⟨leechFrameVector 0 + (leechCoordinateVector 0 + leechCoordinateVector 0),
    fun k ↦ ?_, ?_⟩
  · simp only [Submodule.coe_add, Pi.add_apply, coe_leechFrameVector, Pi.single_apply,
      leechCoordinateVector_apply]
    split_ifs <;> norm_num
  · simp [ZModModule.add_self]

/-- **The class of `λ_Ω` is the frame class**: for the all-ones codeword `Ω` of the extended
binary Golay code, the vector `λ_Ω = (7, …, 7)` is congruent modulo `2Λ` to the frame vector
`4 e₀`, because it differs from the all-ones vector `4 e₀ + 2 λ₀` by twice the constant vector
`(3, …, 3)` of the Leech lattice. -/
theorem mk_leechGolayVector_eq_leechFrameClass {d : BinaryGolay.code}
    (hd : (d : Fin 24 → ZMod 2) = 1) :
    (Submodule.Quotient.mk (leechGolayVector d) : QuotSMulTop (2 : ℤ) leechLattice) =
      leechFrameClass := by
  obtain ⟨u, hu, hmk⟩ := exists_forall_apply_eq_one_and_mk_eq_leechFrameClass
  rw [← hmk]
  refine mk_eq_mk_of_sub_eq (fun _ ↦ 3) ?_ (by decide) fun k ↦ ?_
  · convert one_mem_of_isSelfDual BinaryGolay.isSelfDual_code using 1
    exact funext fun _ ↦ (by decide : ((3 : ℤ) : ZMod 2) = 1)
  · have hn : hammingNorm (1 : Fin 24 → ZMod 2) = 24 := by simp [hammingNorm]
    rw [leechGolayVector_apply, hd, hn, hu]
    norm_num [ZMod.val_one]

open Finset in
/-- **The sign change of `λ_e` on a Golay codeword `d`, modulo `2Λ`**: a vector of the Leech
lattice whose coordinates are those of `λ_e`, negated on the support of `d`, is congruent modulo
`2Λ` to `λ_e` plus the image of the linear form `f ↦ |d ∩ e ∩ f| mod 2` plus `|d ∩ e| / 2` times
the frame class. -/
theorem mk_eq_mk_leechGolayVector_add_of_forall_apply_eq_ite (d e : BinaryGolay.code)
    {y : leechLattice}
    (hy : ∀ k, (y : Fin 24 → ℚ) k = if (d : Fin 24 → ZMod 2) k = 0 then
      (leechGolayVector e : Fin 24 → ℚ) k else -(leechGolayVector e : Fin 24 → ℚ) k) :
    (Submodule.Quotient.mk y : QuotSMulTop (2 : ℤ) leechLattice) =
      Submodule.Quotient.mk (leechGolayVector e) +
        leechCocodeMap (associatorForm BinaryGolay.code d e) +
        ((#{i | (d : Fin 24 → ZMod 2) i ≠ 0 ∧ (e : Fin 24 → ZMod 2) i ≠ 0} / 2 : ℕ) : ZMod 2) •
          leechFrameClass := by
  obtain ⟨u, hu, hmk⟩ := exists_forall_apply_eq_one_and_mk_eq_leechFrameClass
  obtain ⟨a, ha, -⟩ := exists_hammingNorm_eq_four_mul d
  obtain ⟨n, -, hn'⟩ := exists_hammingNorm_eq_four_mul e
  -- The supports of `d` and `e` meet in `2 m` coordinates, because the Golay code is
  -- self-orthogonal.
  obtain ⟨m, hm⟩ : 2 ∣ #{i | (d : Fin 24 → ZMod 2) i ≠ 0 ∧ (e : Fin 24 → ZMod 2) i ≠ 0} := by
    rw [← ZMod.natCast_eq_zero_iff, ← dotProduct_eq_card_support_inter]
    exact Submodule.isSelfOrthogonal_iff.mp isDoublyEven_code.isSelfOrthogonal d d.property
      e e.property
  have hmul : hammingNorm ((d : Fin 24 → ZMod 2) * (e : Fin 24 → ZMod 2)) = 2 * m := by
    rw [← hm]
    simp [hammingNorm]
  -- The right-hand side is the class of `λ_e`, plus the sum of the `λ_i` over the intersection
  -- of the supports, plus `m (1, …, 1)`.
  suffices h : (Submodule.Quotient.mk y : QuotSMulTop (2 : ℤ) leechLattice) =
      Submodule.Quotient.mk (leechGolayVector e + ∑ i, (((d : Fin 24 → ZMod 2) *
        (e : Fin 24 → ZMod 2)) i).val • leechCoordinateVector i + m • u) by
    simp [h, leechCocodeMap_associatorForm_eq_mk, hm, ← hmk, Nat.cast_smul_eq_nsmul]
  -- The two vectors differ by twice the integer vector `-(m (1, …, 1) + (|e| / 4) d)`.
  refine mk_eq_mk_of_sub_eq (fun k ↦ -((m : ℤ) + n * ((d : Fin 24 → ZMod 2) k).val)) ?_ ?_
    fun k ↦ ?_
  · exact intCast_mem_code_of_eq_add (BinaryGolay.code.smul_mem (n : ZMod 2) d.property) m _
      fun k ↦ by simp [CharTwo.neg_eq, add_comm]
  · simp only [Finset.sum_neg_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, ← Finset.mul_sum, ← Nat.cast_sum, sum_val_eq_hammingNorm, ha,
      nsmul_eq_mul]
    exact ⟨-(6 * (m : ℤ) + n * a), by push_cast; ring⟩
  · rw [hy]
    simp only [Submodule.coe_add, Pi.add_apply, leechGolayVector_apply, hn',
      sum_val_smul_leechCoordinateVector_apply, hmul, Submodule.coe_smul_of_tower, Pi.smul_apply,
      hu]
    rcases ((d : Fin 24 → ZMod 2) k).eq_zero_or_eq_one with h | h <;>
      rcases ((e : Fin 24 → ZMod 2) k).eq_zero_or_eq_one with h' | h' <;>
      simp [h, h', ZMod.val_one] <;> ring

/-- **The sign change of `λ_i` on a Golay codeword `d`, modulo `2Λ`**: a vector of the Leech
lattice whose coordinates are those of `λ_i`, negated on the support of `d`, is congruent modulo
`2Λ` to `λ_i + λ_d`, plus the frame class if exactly one of the conditions `i ∈ d` and
`|d| / 4` odd holds. -/
theorem mk_eq_mk_leechCoordinateVector_add_of_forall_apply_eq_ite (d : BinaryGolay.code)
    (i : Fin 24) {y : leechLattice}
    (hy : ∀ k, (y : Fin 24 → ℚ) k = if (d : Fin 24 → ZMod 2) k = 0 then
      (leechCoordinateVector i : Fin 24 → ℚ) k else -(leechCoordinateVector i : Fin 24 → ℚ) k) :
    (Submodule.Quotient.mk y : QuotSMulTop (2 : ℤ) leechLattice) =
      Submodule.Quotient.mk (leechCoordinateVector i) +
        Submodule.Quotient.mk (leechGolayVector d) +
        ((d : Fin 24 → ZMod 2) i + ((hammingNorm (d : Fin 24 → ZMod 2) / 4 : ℕ) : ZMod 2)) •
          leechFrameClass := by
  obtain ⟨u, hu, hmk⟩ := exists_forall_apply_eq_one_and_mk_eq_leechFrameClass
  -- The vector is `λ_i - λ_d + (|d| / 4) (1, …, 1)`, plus `4 eᵢ` if `i` is in `d`.
  have hyeq : y = leechCoordinateVector i - leechGolayVector d +
      (hammingNorm (d : Fin 24 → ZMod 2) / 4) • u +
        ((d : Fin 24 → ZMod 2) i).val • leechFrameVector i := by
    refine Subtype.ext (funext fun k ↦ ?_)
    rw [hy]
    simp only [Submodule.coe_add, Submodule.coe_sub, Pi.add_apply, Pi.sub_apply,
      leechGolayVector_apply, leechCoordinateVector_apply, Submodule.coe_smul_of_tower,
      Pi.smul_apply, hu, coe_leechFrameVector, Pi.single_apply]
    obtain rfl | hk := eq_or_ne k i
    · rcases ((d : Fin 24 → ZMod 2) k).eq_zero_or_eq_one with h | h
      · simp [h]
      · simp [h, ZMod.val_one]
        ring
    · rcases ((d : Fin 24 → ZMod 2) k).eq_zero_or_eq_one with h | h
      · simp [h, hk]
      · simp [h, hk, ZMod.val_one]
        ring
  have hval : ((d : Fin 24 → ZMod 2) i).val • leechFrameClass =
      (d : Fin 24 → ZMod 2) i • leechFrameClass := by
    rw [← Nat.cast_smul_eq_nsmul (ZMod 2), ZMod.natCast_zmod_val]
  simp only [hyeq, Submodule.Quotient.mk_add, Submodule.Quotient.mk_sub,
    Submodule.Quotient.mk_smul, hmk, mk_leechFrameVector, hval, ZModModule.sub_eq_add, add_smul,
    Nat.cast_smul_eq_nsmul]
  abel

namespace BinaryGolay

open CodeLoop

variable (θ : LoopFactorSet code)

/-! ### The homomorphism from `Q_x` onto `Λ / 2Λ` -/

/-- The class of `λ_d` plus the image of `δ` is additive in the element `x_d * x_δ` of the
diagonal extension: the defect of additivity of `d ↦ λ_d` cancels the associator form in the
product of the diagonal extension. -/
private theorem mk_leechGolayVector_add_leechCocodeMap_mul (x y : DiagonalExtension θ) :
    (Submodule.Quotient.mk (leechGolayVector (x * y).loop.word) :
        QuotSMulTop (2 : ℤ) leechLattice) + leechCocodeMap (x * y).form =
      Submodule.Quotient.mk (leechGolayVector x.loop.word) + leechCocodeMap x.form +
        (Submodule.Quotient.mk (leechGolayVector y.loop.word) + leechCocodeMap y.form) := by
  have hw : (x * y).loop.word = x.loop.word + y.loop.word := by
    rw [DiagonalExtension.mul_loop, mul_word, diagonalAut_apply]
  rw [hw, DiagonalExtension.mul_form, mk_leechGolayVector_add, map_add, map_add]
  -- The image of the associator form occurs twice, and `Λ / 2Λ` has exponent two.
  linear_combination (norm := abel)
    ZModModule.add_self (leechCocodeMap (associatorForm code x.loop.word y.loop.word))

/-- **The homomorphism from Conway's group `Q_x` to the Leech lattice modulo two**, sending the
element `x_d * x_δ` of the diagonal extension of a code loop of the extended binary Golay code,
in particular of the Parker loop, to the class of `λ_d` plus the image of `δ` under
`TauCeti.leechCocodeMap`. -/
noncomputable def leechModTwoHom :
    DiagonalExtension θ →* Multiplicative (QuotSMulTop (2 : ℤ) leechLattice) :=
  MonoidHom.mk'
    (fun x ↦ .ofAdd (Submodule.Quotient.mk (leechGolayVector x.loop.word) + leechCocodeMap x.form))
    fun x y ↦ (congrArg Multiplicative.ofAdd
      (mk_leechGolayVector_add_leechCocodeMap_mul θ x y)).trans (ofAdd_add _ _)

/-- The image of `x_d * x_δ` in `Λ / 2Λ` is the class of `λ_d` plus the image of `δ`. -/
theorem leechModTwoHom_apply (x : DiagonalExtension θ) :
    leechModTwoHom θ x = .ofAdd
      (Submodule.Quotient.mk (leechGolayVector x.loop.word) + leechCocodeMap x.form) :=
  (rfl)

/-- The image of `x_d` in `Λ / 2Λ` is the class of `λ_d`. -/
@[simp]
theorem leechModTwoHom_ofLoop (x : CodeLoop θ) :
    leechModTwoHom θ (DiagonalExtension.ofLoop x) =
      .ofAdd (Submodule.Quotient.mk (leechGolayVector x.word)) := by
  simp [leechModTwoHom_apply]

/-- **The image of `x_Ω` in `Λ / 2Λ` is the frame class**: an element `x_d` of `Q_x` above the
all-ones codeword `Ω` maps to the class of the frame vectors `±4 eᵢ`. -/
theorem leechModTwoHom_ofLoop_eq_leechFrameClass {x : CodeLoop θ}
    (hx : (x.word : Fin 24 → ZMod 2) = 1) :
    leechModTwoHom θ (DiagonalExtension.ofLoop x) = .ofAdd leechFrameClass := by
  rw [leechModTwoHom_ofLoop, mk_leechGolayVector_eq_leechFrameClass hx]

/-- The image of `x_δ` in `Λ / 2Λ` is the image of `δ` under `TauCeti.leechCocodeMap`. -/
@[simp]
theorem leechModTwoHom_ofForm (χ : Multiplicative (Module.Dual (ZMod 2) code)) :
    leechModTwoHom θ (DiagonalExtension.ofForm θ χ) = .ofAdd (leechCocodeMap χ.toAdd) := by
  simp [leechModTwoHom_apply]

/-- **The kernel of the homomorphism from `Q_x` to `Λ / 2Λ` is the centre** `{1, x_{-1}}`. -/
theorem ker_leechModTwoHom :
    (leechModTwoHom θ).ker = Subgroup.center (DiagonalExtension θ) := by
  ext x
  rw [MonoidHom.mem_ker, DiagonalExtension.mem_center_iff, leechModTwoHom_apply, ofAdd_eq_one]
  refine ⟨fun h ↦ ?_, fun ⟨hw, hf⟩ ↦ by simp [hw, hf]⟩
  -- Pairing with the images of the linear forms shows that the codeword below `x` vanishes.
  have hw : x.loop.word = 0 := by
    refine (Module.forall_dual_apply_eq_zero_iff (ZMod 2) _).mp fun ψ ↦ ?_
    have hψ := congrArg (fun v ↦ QuadraticMap.polar
      (leechLattice.quadraticForm isEven_leechLattice).reduceModTwo v (leechCocodeMap ψ)) h
    simp only [QuadraticMap.polar_add_left, QuadraticMap.polar_zero_left,
      polar_reduceModTwo_mk_leechGolayVector_leechCocodeMap] at hψ
    rwa [isTotallyIsotropic_range_leechCocodeMap.polar_eq_zero (LinearMap.mem_range_self _ _)
      (LinearMap.mem_range_self _ _), add_zero] at hψ
  refine ⟨hw, leechCocodeMap_injective ?_⟩
  simpa [hw] using h

/-- **The fibres of the homomorphism from `Q_x` to `Λ / 2Λ` are the pairs `{x, x_{-1} * x}`**:
two elements have the same image exactly when they are equal or differ by the central element
`x_{-1}`. -/
theorem leechModTwoHom_eq_iff {x y : DiagonalExtension θ} :
    leechModTwoHom θ x = leechModTwoHom θ y ↔ x = y ∨ x = DiagonalExtension.ofLoop (-1) * y := by
  rw [MonoidHom.eq_iff, ker_leechModTwoHom, DiagonalExtension.mem_center_iff_eq_one_or,
    inv_mul_eq_one, inv_mul_eq_iff_eq_mul,
    Subgroup.mem_center_iff.mp (DiagonalExtension.ofLoop_neg_one_mem_center (θ := θ)) y, eq_comm]

/-- **The homomorphism from `Q_x` to `Λ / 2Λ` is onto**: its kernel has order two, and `Q_x` has
twice as many elements as `Λ / 2Λ`. -/
theorem leechModTwoHom_surjective : Function.Surjective (leechModTwoHom θ) := by
  rw [← MonoidHom.range_eq_top]
  refine Subgroup.eq_top_of_card_eq _ ?_
  have h := Subgroup.card_mul_index (leechModTwoHom θ).ker
  rw [Subgroup.index_ker, ker_leechModTwoHom, DiagonalExtension.natCard_center,
    natCard_diagonalExtension_codeLoop] at h
  rw [Nat.card_congr Multiplicative.toAdd, natCard_quotSMulTop_two_leechLattice]
  omega

/-- **The quotient of Conway's group `Q_x` by its centre is the Leech lattice modulo two**: the
isomorphism induced by `TauCeti.BinaryGolay.leechModTwoHom`. -/
noncomputable def centerQuotientEquivLeechModTwo :
    DiagonalExtension θ ⧸ Subgroup.center (DiagonalExtension θ) ≃*
      Multiplicative (QuotSMulTop (2 : ℤ) leechLattice) :=
  (QuotientGroup.quotientMulEquivOfEq (ker_leechModTwoHom θ).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ (leechModTwoHom_surjective θ))

/-- The isomorphism from `Q_x` modulo its centre onto `Λ / 2Λ` sends the class of `x` to the
image of `x`. -/
@[simp]
theorem centerQuotientEquivLeechModTwo_mk (x : DiagonalExtension θ) :
    centerQuotientEquivLeechModTwo θ (x : DiagonalExtension θ ⧸ Subgroup.center _) =
      leechModTwoHom θ x :=
  (rfl)

/-- **The automorphism of the Leech lattice modulo two induced by an automorphism of `Q_x`**: an
automorphism of Conway's group `Q_x` preserves the centre, the kernel of
`TauCeti.BinaryGolay.leechModTwoHom`, so it induces an automorphism of the quotient `Λ / 2Λ`. -/
noncomputable def leechModTwoAutHom : MulAut (DiagonalExtension θ) →*
    MulAut (Multiplicative (QuotSMulTop (2 : ℤ) leechLattice)) :=
  (MulAut.congr (centerQuotientEquivLeechModTwo θ)).toMonoidHom.comp
    (MulAut.mapQuotient (Subgroup.center (DiagonalExtension θ)))

/-- The automorphism of `Λ / 2Λ` induced by an automorphism `α` of `Q_x` sends the image of `x`
to the image of `α x`. -/
@[simp]
theorem leechModTwoAutHom_apply_leechModTwoHom (α : MulAut (DiagonalExtension θ))
    (x : DiagonalExtension θ) :
    leechModTwoAutHom θ α (leechModTwoHom θ x) = leechModTwoHom θ (α x) := by
  simp [leechModTwoAutHom, ← centerQuotientEquivLeechModTwo_mk]

/-- **The automorphisms of `Q_x` acting trivially on the Leech lattice modulo two are the inner
automorphisms**, because `Q_x` is a finite extraspecial group. -/
theorem ker_leechModTwoAutHom :
    (leechModTwoAutHom θ).ker = (MulAut.conj : DiagonalExtension θ →* _).range := by
  rw [leechModTwoAutHom, MonoidHom.ker_comp_of_injective _ _ (MulAut.congr _).injective,
    (isExtraspecial_diagonalExtension_codeLoop θ).ker_mapQuotient_center]

/-! ### Squares and commutators -/

/-- The quadratic form of `Λ / 2Λ` at the image of `x_d * x_δ` is `|d| / 4 + δ(d)`. -/
theorem reduceModTwo_leechModTwoHom (x : DiagonalExtension θ) :
    (leechLattice.quadraticForm isEven_leechLattice).reduceModTwo (leechModTwoHom θ x).toAdd =
      ((hammingNorm (x.loop.word : Fin 24 → ZMod 2) / 4 : ℕ) : ZMod 2) + x.form x.loop.word := by
  rw [leechModTwoHom_apply, toAdd_ofAdd, reduceModTwo_mk_leechGolayVector_add_leechCocodeMap]

open Finset in
/-- The polar form of `Λ / 2Λ` at the images of `x_d * x_δ` and `x_e * x_ε` is
`δ(e) + ε(d) + |d ∩ e| / 2`. -/
theorem polar_reduceModTwo_leechModTwoHom (x y : DiagonalExtension θ) :
    QuadraticMap.polar (leechLattice.quadraticForm isEven_leechLattice).reduceModTwo
      (leechModTwoHom θ x).toAdd (leechModTwoHom θ y).toAdd =
        x.form y.loop.word + y.form x.loop.word +
          ((#{i | (x.loop.word : Fin 24 → ZMod 2) i ≠ 0 ∧
            (y.loop.word : Fin 24 → ZMod 2) i ≠ 0} / 2 : ℕ) : ZMod 2) := by
  simp only [leechModTwoHom_apply, toAdd_ofAdd, QuadraticMap.polar_add_left,
    QuadraticMap.polar_add_right, polar_reduceModTwo_mk_leechGolayVector,
    polar_reduceModTwo_mk_leechGolayVector_leechCocodeMap]
  rw [QuadraticMap.polar_comm _ (leechCocodeMap x.form),
    polar_reduceModTwo_mk_leechGolayVector_leechCocodeMap,
    isTotallyIsotropic_range_leechCocodeMap.polar_eq_zero (LinearMap.mem_range_self _ _)
      (LinearMap.mem_range_self _ _)]
  ring

/-- **Squares in `Q_x` are the quadratic form of `Λ / 2Λ`**: the square of `x` is the sign
`x_{-1} ^ q(v)`, for `q` the quadratic form `v ↦ ⟨v, v⟩ / 2` modulo two and `v` the image of `x`
in `Λ / 2Λ`. -/
theorem mul_self_eq_ofLoop_ofSign_reduceModTwo (x : DiagonalExtension θ) :
    x * x = DiagonalExtension.ofLoop (ofSign
      ((leechLattice.quadraticForm isEven_leechLattice).reduceModTwo
        (leechModTwoHom θ x).toAdd)) := by
  rw [reduceModTwo_leechModTwoHom, DiagonalExtension.mul_self]

/-- **Commutators in `Q_x` are the inner product of `Λ / 2Λ`**: the elements `x` and `y` commute
up to the sign `x_{-1} ^ ⟨v, w⟩`, for the inner product modulo two of their images `v` and `w` in
`Λ / 2Λ`. -/
theorem mul_eq_ofLoop_ofSign_polar_mul_swap (x y : DiagonalExtension θ) :
    x * y = DiagonalExtension.ofLoop (ofSign
      (QuadraticMap.polar (leechLattice.quadraticForm isEven_leechLattice).reduceModTwo
        (leechModTwoHom θ x).toAdd (leechModTwoHom θ y).toAdd)) * (y * x) := by
  rw [polar_reduceModTwo_leechModTwoHom, ← DiagonalExtension.mul_eq_ofLoop_ofSign_mul_swap]

/-- **Two elements of `Q_x` commute exactly when their images in `Λ / 2Λ` are orthogonal** for
the inner product modulo two. -/
theorem commute_iff_polar_reduceModTwo_leechModTwoHom_eq_zero (x y : DiagonalExtension θ) :
    Commute x y ↔
      QuadraticMap.polar (leechLattice.quadraticForm isEven_leechLattice).reduceModTwo
        (leechModTwoHom θ x).toAdd (leechModTwoHom θ y).toAdd = 0 := by
  rw [commute_iff_eq, mul_eq_ofLoop_ofSign_polar_mul_swap θ x y, mul_eq_right]
  exact (DiagonalExtension.ofLoop_injective.eq_iff' DiagonalExtension.ofLoop_one).trans
    (ofSign_injective.eq_iff' ofSign_zero)

/-! ### `Q_x` as an extension of `Λ / 2Λ`, and its automorphisms -/

/-- **Conway's group `Q_x` as an extension of the Leech lattice modulo two** by a group of order
two: the kernel is embedded by the signs, `a ↦ x_{-1} ^ a`, and the projection is
`TauCeti.BinaryGolay.leechModTwoHom`. -/
noncomputable def leechModTwoExtension :
    GroupExtension (Multiplicative (ZMod 2)) (DiagonalExtension θ)
      (Multiplicative (QuotSMulTop (2 : ℤ) leechLattice)) where
  inl := MonoidHom.mk' (fun a ↦ DiagonalExtension.ofLoop (ofSign a.toAdd)) fun a b ↦ by
    rw [toAdd_mul, ofSign_add, DiagonalExtension.ofLoop_ofSign_mul]
  rightHom := leechModTwoHom θ
  inl_injective a b h :=
    Multiplicative.toAdd.injective (ofSign_injective (DiagonalExtension.ofLoop_injective h))
  range_inl_eq_ker_rightHom := by
    ext x
    rw [ker_leechModTwoHom, MonoidHom.mem_range]
    refine ⟨?_, fun hx ↦ ?_⟩
    · rintro ⟨a, rfl⟩
      exact DiagonalExtension.ofLoop_ofSign_mem_center a.toAdd
    · obtain ⟨hw, hf⟩ := DiagonalExtension.mem_center_iff.mp hx
      refine ⟨.ofAdd x.loop.sign, ?_⟩
      ext : 1
      · ext : 1 <;> simp [hw]
      · simp [hf]
  rightHom_surjective := leechModTwoHom_surjective θ

/-- The kernel of the extension `Q_x` of `Λ / 2Λ` is embedded by the signs. -/
@[simp]
theorem leechModTwoExtension_inl_apply (a : Multiplicative (ZMod 2)) :
    (leechModTwoExtension θ).inl a = DiagonalExtension.ofLoop (ofSign a.toAdd) :=
  (rfl)

/-- The projection of the extension `Q_x` of `Λ / 2Λ` is
`TauCeti.BinaryGolay.leechModTwoHom`. -/
@[simp]
theorem leechModTwoExtension_rightHom :
    (leechModTwoExtension θ).rightHom = leechModTwoHom θ :=
  (rfl)

/-- **The automorphisms of `Q_x` induce the orthogonal group of `Λ / 2Λ`**: a linear
automorphism `γ` of the Leech lattice modulo two is induced by an automorphism of Conway's group
`Q_x` exactly when `γ` preserves the quadratic form `v ↦ ⟨v, v⟩ / 2` modulo two. The extension
`Q_x` of `Λ / 2Λ` is a Heisenberg group of that form, whose isometries lift. -/
theorem exists_mulAut_leechModTwoHom_eq_iff_mem_orthogonalGroup
    (γ : QuotSMulTop (2 : ℤ) leechLattice ≃ₗ[ZMod 2] QuotSMulTop (2 : ℤ) leechLattice) :
    (∃ α : MulAut (DiagonalExtension θ),
        ∀ x, leechModTwoHom θ (α x) = .ofAdd (γ (leechModTwoHom θ x).toAdd)) ↔
      γ ∈ QuadraticMap.orthogonalGroup
        (leechLattice.quadraticForm isEven_leechLattice).reduceModTwo :=
  have : Module.Finite (ZMod 2) (QuotSMulTop (2 : ℤ) leechLattice) := Module.Finite.of_finite
  (leechModTwoExtension θ).exists_mulAut_rightHom_eq_iff_mem_orthogonalGroup
    (mul_self_eq_ofLoop_ofSign_reduceModTwo θ) γ

end BinaryGolay

end TauCeti
