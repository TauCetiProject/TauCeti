/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import TauCeti.LinearAlgebra.Matrix.Hermitian.RepresentationCount
import TauCeti.FieldTheory.Finite.NormOne
import TauCeti.FieldTheory.Finite.PowAddSelf
import TauCeti.LinearAlgebra.Matrix.Hermitian.IsotropicComplement
import TauCeti.LinearAlgebra.Matrix.Hermitian.LocalRing
import TauCeti.LinearAlgebra.Matrix.Hermitian.OrthogonalComplement
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.LinearAlgebra.Matrix.Rank.Block
import TauCeti.LinearAlgebra.Matrix.Submatrix.Basic
import TauCeti.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Hermitian forms over a finite field and the vectors of each norm

Let `F` be a field with `q²` elements whose involution is `star x = x ^ q`, the setting of finite
unitary groups. Every nonzero self-adjoint element of `F` is a norm `star x * x` of exactly `q + 1`
elements, and some element has trace `t + star t = 1`. By Gram–Schmidt over a local ring
(`Matrix.IsHermitian.exists_conjTranspose_mul_mul_eq_one`) every nonsingular hermitian matrix
over `F` is therefore congruent to the identity
(`Matrix.IsHermitian.exists_conjTranspose_mul_mul_eq_one_of_star_eq_pow`).

For a nonsingular hermitian `G` of size `k + 1` and a self-adjoint `c`, the number of vectors `v`
with `star v ⬝ᵥ G *ᵥ v = c` is `q ^ (2k + 1) + (-q) ^ k` if `c ≠ 0`, and
`q ^ (2k + 1) + (-q) ^ k + (-q) ^ (k + 1)` if `c = 0`, where the zero vector is counted
(`Matrix.natCard_star_dotProduct_mulVec_eq_of_star_eq_pow`). For `G = 1` this follows by
induction on the dimension from the norm counts: adding a coordinate `x` adds `star x * x` to the
form. For a source of rank one these are the representation and embedding counts
(`Matrix.hermitianRepresentationCount_of_unique_of_star_eq_pow`,
`Matrix.hermitianEmbeddingCount_of_unique_of_star_eq_pow`).
In particular the unit hermitian space of dimension `k + 1` has
`q ^ k * (q ^ (k + 1) - (-1) ^ (k + 1))` vectors of norm one, the factor by which the order of the
finite unitary group grows with its rank, and `q ^ (2k + 1) - (q - 1) * (-q) ^ k - 1` nonzero
isotropic vectors.

Splitting off a vector of norm `1` together with its orthogonal complement
(`Matrix.exists_injective_mulVec_and_mulVec_eq_zero_iff_and_det_ne_zero`), induction on `N` counts
the orthonormal frames: for `N ≤ M` and a nonsingular hermitian `G` of size `M`, the number of
`M × N` matrices `X` with `Xᴴ * G * X = 1` is `∏_{M - N ≤ j < M} (q ^ (2j + 1) + (-q) ^ j)`
(`Matrix.hermitianRepresentationCount_one_of_star_eq_pow`); for `N = M` this is the order of the
unitary group of `G`. Since every nonsingular hermitian `B` is congruent to the identity, a
nonsingular hermitian `B` of any size `N` has
`q ^ (N(2M - N)) * ∏_{i < N} (1 - (-q) ^ (i - M))` embeddings into `G`
(`Matrix.hermitianEmbeddingCount_of_det_ne_zero_of_star_eq_pow`).

For a hermitian `B` whose radical has dimension `a`, the number of embeddings into `G` is
`q ^ (N(2M - N)) * ∏_{i < N + a} (1 - (-q) ^ (i - M))`
(`Matrix.hermitianEmbeddingCount_of_star_eq_pow`). This is the finite hermitian isometry formula in
the proof of Theorem 3.5.1 of Li and Zhang. A line of the radical is sent to the line of a nonzero
isotropic vector `v`, and the rest of the source to the space `v^⊥`, whose quotient by `v` is
nonsingular of dimension `M - 2` (`Matrix/Hermitian/IsotropicComplement.lean`); induction on `N`
reduces to a nonsingular source.

## References

* Z.-X. Wan, *Geometry of Classical Groups over Finite Fields*, Science Press, 2002,
  the chapter on unitary geometry.
* Chao Li and Wei Zhang, *Kudla–Rapoport cycles and derivatives of local densities*,
  arXiv:1908.01701v3, proof of Theorem 3.5.1.
-/

public section

open TauCeti

namespace Matrix

variable {F : Type*} [Field F] [StarRing F] {q : ℕ}

/-- Adding a first coordinate `x` adds its norm `star x * x` to the standard form. -/
private def starDotProductSelfConsEquiv (r : ℕ) (c : F) :
    {v : Fin (r + 1) → F // star v ⬝ᵥ v = c} ≃
      Σ x : F, {w : Fin r → F // star w ⬝ᵥ w = c - star x * x} :=
  ((Fin.consEquiv fun _ ↦ F).symm.subtypeEquiv fun v ↦ by
      simp [dotProduct, Fin.sum_univ_succ, eq_sub_iff_add_eq, add_comm, Fin.tail]).trans
    (Equiv.subtypeProdEquivSigmaSubtype fun x w ↦ star w ⬝ᵥ w = c - star x * x)

/-- The vector count for the standard form, multiplied by `q` so that it holds uniformly in the
dimension `r`, including `r = 0`. -/
private theorem natCast_mul_natCard_star_dotProduct_self_eq [DecidableEq F]
    (hF : Nat.card F = q ^ 2) (hstar : ∀ x : F, star x = x ^ q) (r : ℕ) {c : F} (hc : star c = c) :
    (q : ℤ) * Nat.card {v : Fin r → F // star v ⬝ᵥ v = c} =
      (q : ℤ) ^ (2 * r) - (-(q : ℤ)) ^ r + if c = 0 then (q : ℤ) * (-(q : ℤ)) ^ r else 0 := by
  have := finite_of_natCard_eq_pow (by rintro rfl; simpa using hstar 0) hF
  have := Fintype.ofFinite F
  induction r generalizing c with
  | zero =>
    rw [Nat.card_subtype_of_forall_eq (a := 0) fun _ ↦ Subsingleton.elim _ _]
    by_cases h : c = 0 <;> simp [h, eq_comm]
  | succ r ih =>
    -- Sum over the first coordinate `x`; the remaining form takes the value `c - star x * x`.
    rw [Nat.card_congr (starDotProductSelfConsEquiv r c), Nat.card_sigma, Nat.cast_sum,
      Finset.mul_sum]
    have hc' (x : F) : star (c - star x * x) = c - star x * x := by
      rw [star_sub, hc, star_mul, star_star, mul_comm]
    -- The correction term counts the elements `x` of norm `c`.
    have hfib : (Finset.univ.filter fun x : F ↦ c - star x * x = 0).card =
        Nat.card {x : F // star x * x = c} := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      simp_rw [sub_eq_zero, eq_comm]
    simp only [Finset.sum_congr rfl fun x _ ↦ ih (hc' x), Finset.sum_add_distrib, Finset.sum_ite,
      Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, hF, hfib,
      FiniteField.natCard_star_mul_self_eq hF hstar hc, nsmul_eq_mul]
    split_ifs <;> push_cast <;> ring

/-- **Nonsingular hermitian forms over a finite field are standard.** Over a field `F` with `q²`
elements and involution `star x = x ^ q`, every hermitian matrix `G` with nonzero determinant is
congruent to the identity: `kᴴ * G * k = 1` for some invertible `k`. -/
theorem IsHermitian.exists_conjTranspose_mul_mul_eq_one_of_star_eq_pow {m : Type*} [Fintype m]
    [DecidableEq m] (hF : Nat.card F = q ^ 2) (hstar : ∀ x : F, star x = x ^ q)
    {G : Matrix m m F} (hG : G.IsHermitian) (hdet : G.det ≠ 0) :
    ∃ k : Matrix m m F, IsUnit k ∧ kᴴ * G * k = 1 := by
  classical
  have := finite_of_natCard_eq_pow (by rintro rfl; simpa using hstar 0) hF
  -- an element of trace one, and every nonzero self-adjoint element is a norm
  obtain ⟨t, ht⟩ := FiniteField.exists_pow_add_self_eq hF (one_pow q)
  refine hG.exists_conjTranspose_mul_mul_eq_one (isUnit_iff_ne_zero.2 hdet) (s := t)
    (by rw [hstar, add_comm, ht]; exact isUnit_one) fun u hu hus ↦ ?_
  have hpos : 0 < Nat.card {x : F // star x * x = u} := by
    simp [FiniteField.natCard_star_mul_self_eq hF hstar hus, hu.ne_zero]
  obtain ⟨⟨y, hy⟩⟩ := Nat.card_pos_iff.1 hpos |>.1
  exact ⟨y, hy⟩

/-- **The vectors of each norm in a hermitian space over a finite field.** Let `F` be a field
with `q²` elements and involution `star x = x ^ q`, and `G` a nonsingular hermitian matrix of
size `k + 1`. For self-adjoint `c`, the number of vectors `v` with `star v ⬝ᵥ G *ᵥ v = c` is
`q ^ (2k + 1) + (-q) ^ k` if `c ≠ 0`, and `q ^ (2k + 1) + (-q) ^ k + (-q) ^ (k + 1)` if `c = 0`,
counting the zero vector. -/
theorem natCard_star_dotProduct_mulVec_eq_of_star_eq_pow [DecidableEq F] {m : Type*} [Fintype m]
    [DecidableEq m] {k : ℕ}
    (hF : Nat.card F = q ^ 2) (hstar : ∀ x : F, star x = x ^ q) {G : Matrix m m F}
    (hG : G.IsHermitian) (hdet : G.det ≠ 0) (hm : Fintype.card m = k + 1) {c : F}
    (hc : star c = c) :
    (Nat.card {v : m → F // star v ⬝ᵥ G *ᵥ v = c} : ℤ) =
      (q : ℤ) ^ (2 * k + 1) + (-(q : ℤ)) ^ k + if c = 0 then (-(q : ℤ)) ^ (k + 1) else 0 := by
  obtain ⟨P, hP, hPG⟩ := hG.exists_conjTranspose_mul_mul_eq_one_of_star_eq_pow hF hstar hdet
  -- As representation counts of the `1 × 1` form `c`, the counts for `G` and `Pᴴ * G * P = 1`
  -- agree.
  have hGc :=
    hermitianRepresentationCount_conjTranspose_mul_mul_left G (of fun _ _ ↦ c : Matrix Unit Unit F)
      hP.unit
  rw [hP.unit_spec, hPG, hermitianRepresentationCount_eq_natCard_star_dotProduct_mulVec,
    hermitianRepresentationCount_eq_natCard_star_dotProduct_mulVec] at hGc
  simp only [one_mulVec, of_apply] at hGc
  -- Reindex the coordinates by `Fin (k + 1)`.
  let em : m ≃ Fin (k + 1) := Fintype.equivFinOfCardEq hm
  have e₂ : {u : m → F // star u ⬝ᵥ u = c} ≃ {w : Fin (k + 1) → F // star w ⬝ᵥ w = c} :=
    (em.arrowCongr (Equiv.refl F)).subtypeEquiv fun u ↦ by
      have he : em.arrowCongr (Equiv.refl F) u = u ∘ em.symm := funext fun _ ↦ by
        rw [Equiv.arrowCongr_apply, Equiv.coe_refl, Function.id_comp]
      have hu : star (u ∘ em.symm) = star u ∘ em.symm := funext fun _ ↦ Pi.star_apply _ _
      rw [he, hu, comp_equiv_dotProduct_comp_equiv]
  rw [← hGc, Nat.card_congr e₂]
  have hq0 : (q : ℤ) ≠ 0 := by
    norm_cast; rintro rfl; simpa using hstar 0
  refine mul_left_cancel₀ hq0 ?_
  rw [natCast_mul_natCard_star_dotProduct_self_eq hF hstar (k + 1) hc]
  split_ifs <;> ring

section RankOne

variable [DecidableEq F] {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [Unique n] {k : ℕ}

/-- **Representations of a rank-one hermitian space over a finite field.** Let `F` have `q²`
elements and involution `star x = x ^ q`, and let `G` be a nonsingular hermitian matrix of size
`k + 1`. A hermitian `1 × 1` matrix `B` has `q ^ (2k + 1) + (-q) ^ k` representations if `B ≠ 0`,
and `q ^ (2k + 1) + (-q) ^ k + (-q) ^ (k + 1)` if `B = 0`. -/
theorem hermitianRepresentationCount_of_unique_of_star_eq_pow (hF : Nat.card F = q ^ 2)
    (hstar : ∀ x : F, star x = x ^ q) {G : Matrix m m F} (hG : G.IsHermitian) (hdet : G.det ≠ 0)
    (hm : Fintype.card m = k + 1) {B : Matrix n n F} (hB : B.IsHermitian) :
    (hermitianRepresentationCount G B : ℤ) =
      (q : ℤ) ^ (2 * k + 1) + (-(q : ℤ)) ^ k + if B = 0 then (-(q : ℤ)) ^ (k + 1) else 0 := by
  have hB0 : B = 0 ↔ B default default = 0 := by simp [← Matrix.ext_iff, Unique.forall_iff]
  rw [hermitianRepresentationCount_eq_natCard_star_dotProduct_mulVec,
    natCard_star_dotProduct_mulVec_eq_of_star_eq_pow hF hstar hG hdet hm
      (hB.apply default default)]
  simp only [hB0]

/-- **Embeddings of a rank-one hermitian space over a finite field.** Let `F` have `q²` elements
and involution `star x = x ^ q`, and let `G` be a nonsingular hermitian matrix of size `k + 1`. A
hermitian `1 × 1` matrix `B` has `q ^ (2k + 1) + (-q) ^ k` embeddings if `B ≠ 0`; the zero form has
the `q ^ (2k + 1) + (-q) ^ k + (-q) ^ (k + 1) - 1` nonzero isotropic vectors. -/
theorem hermitianEmbeddingCount_of_unique_of_star_eq_pow (hF : Nat.card F = q ^ 2)
    (hstar : ∀ x : F, star x = x ^ q) {G : Matrix m m F} (hG : G.IsHermitian) (hdet : G.det ≠ 0)
    (hm : Fintype.card m = k + 1) {B : Matrix n n F} (hB : B.IsHermitian) :
    (hermitianEmbeddingCount G B : ℤ) =
      (q : ℤ) ^ (2 * k + 1) + (-(q : ℤ)) ^ k +
        if B = 0 then (-(q : ℤ)) ^ (k + 1) - 1 else 0 := by
  have := finite_of_natCard_eq_pow (by rintro rfl; simpa using hstar 0) hF
  have hB0 : B = 0 ↔ B default default = 0 := by simp [← Matrix.ext_iff, Unique.forall_iff]
  have hrep := hermitianRepresentationCount_of_unique_of_star_eq_pow hF hstar hG hdet hm hB
  split_ifs at hrep ⊢ with h
  · -- the embeddings of the zero form are the isotropic vectors other than `0`
    have hsdiff (p : (m → F) → Prop) (hp : p 0) :
        Nat.card {v // p v ∧ v ≠ 0} + 1 = Nat.card {v // p v} := by
      have hs := Set.ncard_sdiff_singleton_add_one (s := {v | p v}) hp
      rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq] at hs
      rwa [Nat.card_congr (Equiv.subtypeEquivRight fun v ↦ by
          rw [Set.mem_sdiff, Set.mem_ofPred, Set.mem_singleton_iff] :
            {v // p v ∧ v ≠ 0} ≃ ↥({v | p v} \ {0})),
        Nat.card_congr (Equiv.subtypeEquivRight fun v ↦ Set.mem_ofPred.symm :
          {v // p v} ≃ ↥{v | p v})]
    have h0 := hsdiff (fun v ↦ star v ⬝ᵥ G *ᵥ v = B default default) (by simp [hB0.1 h])
    rw [hermitianRepresentationCount_eq_natCard_star_dotProduct_mulVec, ← h0] at hrep
    rw [hermitianEmbeddingCount_eq_natCard_star_dotProduct_mulVec]
    push_cast at hrep
    linarith
  · -- a nonzero `1 × 1` matrix is invertible, so every representation is an embedding
    rwa [hermitianEmbeddingCount_eq_hermitianRepresentationCount]
    rw [coe_mulVecLin]
    refine mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det B).2 ?_)
    rw [det_unique]
    exact isUnit_iff_ne_zero.2 (mt hB0.2 h)

end RankOne

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- An orthonormal frame is a first vector of norm `1` together with an orthonormal frame
orthogonal to it. -/
private def conjTransposeMulMulEqOneEquiv {G : Matrix m m F} (hG : G.IsHermitian) (i₀ : n) :
    {X : Matrix m n F // Xᴴ * G * X = 1} ≃
      Σ P : {P : Matrix m {j // j = i₀} F // Pᴴ * G * P = 1},
        {Y : Matrix m {j // j ≠ i₀} F // Yᴴ * G * Y = 1 ∧ (P.valᴴ * G) * Y = 0} :=
  have gram (P : Matrix m {j // j = i₀} F) (Y : Matrix m {j // j ≠ i₀} F) :
      (fromCols P Y)ᴴ * G * fromCols P Y = 1 ↔
        Pᴴ * G * P = 1 ∧ Yᴴ * G * Y = 1 ∧ (Pᴴ * G) * Y = 0 := by
    rw [← fromBlocks_one, hG.conjTranspose_fromCols_mul_mul_fromCols_eq_fromBlocks_zero_iff]
  ((reindex (Equiv.refl m) (Equiv.sumCompl (· = i₀)).symm).subtypeEquiv
      (q := fun X ↦ Xᴴ * G * X = 1) fun X ↦ by
    simp only [reindex_apply, conjTranspose_submatrix, Equiv.refl_symm, Equiv.coe_refl,
      submatrix_mul_mul_submatrix, Equiv.symm_symm]
    rw [← submatrix_one_equiv (Equiv.sumCompl (· = i₀))]
    exact (submatrix_injective (Equiv.sumCompl (· = i₀)).surjective
      (Equiv.sumCompl (· = i₀)).surjective).eq_iff.symm).trans
  { toFun X := ⟨⟨X.val.toCols₁, ((gram _ _).1 (by rw [fromCols_toCols, X.property])).1⟩,
      ⟨X.val.toCols₂, ((gram _ _).1 (by rw [fromCols_toCols, X.property])).2⟩⟩
    invFun s := ⟨fromCols s.fst.val s.snd.val, (gram _ _).2 ⟨s.fst.property, s.snd.property⟩⟩
    left_inv X := Subtype.ext (fromCols_toCols X.val)
    right_inv _ :=
      Sigma.subtype_ext (Subtype.ext (toCols₁_fromCols _ _)) (toCols₂_fromCols _ _) }

/-- **Orthonormal frames in a hermitian space over a finite field.** Let `F` be a field with
`q²` elements and involution `star x = x ^ q`, and `G` a nonsingular hermitian matrix of size `M`.
For `N ≤ M`, the number of `M × N` matrices `X` with `Xᴴ * G * X = 1` is
`∏_{M - N ≤ j < M} (q ^ (2j + 1) + (-q) ^ j)`. Its factor `q ^ (2j + 1) + (-q) ^ j` is the number
of vectors of norm `1` in a nonsingular hermitian space of dimension `j + 1`, so for `N = M` this is
the order of the unitary group of `G`. -/
theorem hermitianRepresentationCount_one_of_star_eq_pow (hF : Nat.card F = q ^ 2)
    (hstar : ∀ x : F, star x = x ^ q) {G : Matrix m m F} (hG : G.IsHermitian) (hdet : G.det ≠ 0)
    (hnm : Fintype.card n ≤ Fintype.card m) :
    (hermitianRepresentationCount G (1 : Matrix n n F) : ℤ) =
      ∏ j ∈ Finset.Ico (Fintype.card m - Fintype.card n) (Fintype.card m),
        ((q : ℤ) ^ (2 * j + 1) + (-(q : ℤ)) ^ j) := by
  classical
  have := finite_of_natCard_eq_pow (by rintro rfl; simpa using hstar 0) hF
  have := Fintype.ofFinite F
  induction hN : Fintype.card n generalizing n m with
  | zero =>
    have : IsEmpty n := Fintype.card_eq_zero_iff.1 hN
    simp
  | succ N ih =>
    obtain ⟨i₀⟩ : Nonempty n := Fintype.card_pos_iff.1 (by omega)
    obtain ⟨a₀⟩ : Nonempty m := Fintype.card_pos_iff.1 (by omega)
    have hM : Fintype.card m = Fintype.card m - 1 + 1 := by omega
    -- the fibre over a first column `P` of norm `1` is the set of orthonormal frames in the
    -- orthogonal complement of `P`, of dimension `M - 1`, indexed by the `a ≠ a₀`
    have hfib (P : {P : Matrix m {j // j = i₀} F // Pᴴ * G * P = 1}) :
        Nat.card {Y : Matrix m {j // j ≠ i₀} F // Yᴴ * G * Y = 1 ∧ (P.valᴴ * G) * Y = 0} =
          ∏ j ∈ Finset.Ico (Fintype.card m - (N + 1)) (Fintype.card m - 1),
            ((q : ℤ) ^ (2 * j + 1) + (-(q : ℤ)) ^ j) := by
      obtain ⟨K, hK, hKP, hKdet⟩ :=
        exists_injective_mulVec_and_mulVec_eq_zero_iff_and_det_ne_zero (c := {a // a ≠ a₀})
          (by simp [Fintype.card_subtype_compl]) hdet (P := P.val)
          (by rw [P.property]; exact isUnit_one)
      rw [natCard_conjTranspose_mul_mul_eq_and_mul_eq_zero hK hKP,
        ih (isHermitian_conjTranspose_mul_mul K hG) hKdet
          (by simp [Fintype.card_subtype_compl]; omega) (by simp [Fintype.card_subtype_compl, hN])]
      simp only [Fintype.card_subtype_compl, Fintype.card_unique]
      congr 2
      omega
    -- the first columns are the vectors of norm `1`
    have hbase := hermitianRepresentationCount_of_unique_of_star_eq_pow (n := {j // j = i₀})
      hF hstar hG hdet hM isHermitian_one
    rw [hermitianRepresentationCount_def, Nat.card_eq_fintype_card] at hbase
    rw [hermitianRepresentationCount_def, Nat.card_congr (conjTransposeMulMulEqOneEquiv hG i₀)]
    simp only [Nat.card_sigma, Nat.cast_sum, hfib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, hbase]
    simp only [one_ne_zero, ↓reduceIte, add_zero]
    rw [mul_comm,
      ← Finset.prod_Ico_succ_top (by omega) (fun j ↦ (q : ℤ) ^ (2 * j + 1) + (-(q : ℤ)) ^ j),
      ← hM]

/-- The product of the counts of vectors of norm `1` in dimensions `a + 1, …, a + N`, in the
form `q ^ (N(2a + N)) * ∏_{i < N} (1 - (-q) ^ (i - (a + N)))`. -/
private theorem prod_Ico_add_pow_add_neg_pow_eq {q : ℚ} (hq : q ≠ 0) (a N : ℕ) :
    ∏ j ∈ Finset.Ico a (a + N), (q ^ (2 * j + 1) + (-q) ^ j) =
      q ^ (N * (2 * a + N)) * ∏ i ∈ Finset.range N, (1 - (-q) ^ ((i : ℤ) - (a + N : ℕ))) := by
  induction N with
  | zero => simp
  | succ N ih =>
    -- the new factor is `q ^ (2j + 1) * (1 - (-q) ^ (-(j + 1)))` at `j = a + N`
    have key : q ^ (2 * (a + N) + 1) + (-q) ^ (a + N) =
        q ^ (2 * (a + N) + 1) * (1 - (-q) ^ (-((a + N + 1 : ℕ) : ℤ))) := by
      have hqa : (-q) ^ (a + N + 1) ≠ 0 := pow_ne_zero _ (neg_ne_zero.2 hq)
      have hodd : (-q) ^ (a + N) * (-q) ^ (a + N + 1) = -q ^ (2 * (a + N) + 1) := by
        rw [← pow_add, show a + N + (a + N + 1) = 2 * (a + N) + 1 by ring,
          Odd.neg_pow ⟨a + N, rfl⟩]
      rw [_root_.zpow_neg, _root_.zpow_natCast]
      field_simp
      linear_combination hodd
    rw [← add_assoc, Finset.prod_Ico_succ_top (by omega), ih, Finset.prod_range_succ', key]
    have hexp (i : ℕ) : ((i + 1 : ℕ) : ℤ) - (a + N + 1 : ℕ) = (i : ℤ) - (a + N : ℕ) := by
      push_cast; ring
    simp only [hexp, Nat.cast_zero, zero_sub]
    ring

/-- The product of the counts of vectors of norm `1` in the form
`q ^ (N(2M - N)) * ∏_{i < N} (1 - (-q) ^ (i - M))`. -/
private theorem prod_Ico_pow_add_neg_pow_eq {q : ℚ} (hq : q ≠ 0) {N M : ℕ} (hNM : N ≤ M) :
    ∏ j ∈ Finset.Ico (M - N) M, (q ^ (2 * j + 1) + (-q) ^ j) =
      q ^ (N * (2 * M - N)) * ∏ i ∈ Finset.range N, (1 - (-q) ^ ((i : ℤ) - M)) := by
  obtain ⟨a, rfl⟩ : ∃ a, M = a + N := ⟨M - N, by omega⟩
  rw [Nat.add_sub_cancel, show 2 * (a + N) - N = 2 * a + N by omega]
  exact prod_Ico_add_pow_add_neg_pow_eq hq a N

/-- **Embeddings of a nonsingular hermitian space over a finite field.** Let `F` be a field with
`q²` elements and involution `star x = x ^ q`, `G` a nonsingular hermitian matrix of size `M`, and
`B` a nonsingular hermitian matrix of size `N`. The number of injective isometries from `B` into
`G` is `q ^ (N(2M - N)) * ∏_{i < N} (1 - (-q) ^ (i - M))`; for `N > M` both sides vanish. This is
the finite hermitian isometry formula of Li and Zhang for a source with zero radical. -/
theorem hermitianEmbeddingCount_of_det_ne_zero_of_star_eq_pow (hF : Nat.card F = q ^ 2)
    (hstar : ∀ x : F, star x = x ^ q) {G : Matrix m m F} (hG : G.IsHermitian) (hdet : G.det ≠ 0)
    {B : Matrix n n F} (hB : B.IsHermitian) (hBdet : B.det ≠ 0) :
    (hermitianEmbeddingCount G B : ℚ) =
      (q : ℚ) ^ (Fintype.card n * (2 * Fintype.card m - Fintype.card n)) *
        ∏ i ∈ Finset.range (Fintype.card n), (1 - (-(q : ℚ)) ^ ((i : ℤ) - Fintype.card m)) := by
  rcases lt_or_ge (Fintype.card m) (Fintype.card n) with hmn | hnm
  · -- there are no embeddings, and the factor at `i = M` vanishes
    rw [hermitianEmbeddingCount_eq_zero_of_card_lt G B hmn, Nat.cast_zero,
      Finset.prod_eq_zero (Finset.mem_range.2 hmn) (by simp), mul_zero]
  obtain ⟨k, hk, hkB⟩ := hB.exists_conjTranspose_mul_mul_eq_one_of_star_eq_pow hF hstar hBdet
  have hq : (q : ℚ) ≠ 0 := by
    norm_cast; rintro rfl; simpa using hstar 0
  have h := hermitianRepresentationCount_one_of_star_eq_pow (n := n) hF hstar hG hdet hnm
  rw [← hermitianEmbeddingCount_conjTranspose_mul_mul_right G B hk.unit, hk.unit_spec, hkB,
    hermitianEmbeddingCount_eq_hermitianRepresentationCount _ _
      (by simpa using Function.injective_id), ← prod_Ico_pow_add_neg_pow_eq hq hnm]
  exact_mod_cast h

omit [DecidableEq n] in
/-- **Splitting off an isotropic line of the radical.** Let `F` be a field with `q²` elements and
involution `star x = x ^ q`, `G` a nonsingular hermitian matrix of size `M + 1`, and `D` a matrix of
size `N`. If `D` has `d` embeddings into every nonsingular hermitian space of dimension `M - 1`,
then the orthogonal sum of a zero line and `D` has `(q ^ 2) ^ N * d` embeddings into `G` for each of
the `q ^ (2M + 1) + (-q) ^ M + (-q) ^ (M + 1) - 1` nonzero isotropic vectors. -/
private theorem hermitianEmbeddingCount_fromBlocks_zero_eq_mul {k c : Type*} [Fintype k]
    [Unique k] [Fintype c] [DecidableEq c] (hF : Nat.card F = q ^ 2)
    (hstar : ∀ x : F, star x = x ^ q) {G : Matrix m m F} (hG : G.IsHermitian) (hdet : G.det ≠ 0)
    {M : ℕ} (hm : Fintype.card m = M + 1) (hc : Fintype.card c = M - 1) (D : Matrix n n F)
    {d : ℕ}
    (hd : ∀ H : Matrix c c F, H.IsHermitian → H.det ≠ 0 → hermitianEmbeddingCount H D = d) :
    (hermitianEmbeddingCount G (fromBlocks (0 : Matrix k k F) 0 0 D) : ℤ) =
      ((q : ℤ) ^ 2) ^ Fintype.card n * d *
        ((q : ℤ) ^ (2 * M + 1) + (-(q : ℤ)) ^ M + ((-(q : ℤ)) ^ (M + 1) - 1)) := by
  classical
  have hline := hermitianEmbeddingCount_of_unique_of_star_eq_pow (n := k) hF hstar hG hdet hm
    isHermitian_zero
  rw [ite_eq_left rfl, hermitianEmbeddingCount_def] at hline
  rw [← hline, hermitianEmbeddingCount_def,
    Nat.card_congr (hG.hermitianEmbeddingEquivFromBlocks 0 D),
    Nat.card_sigma_of_forall_card_eq (d := (q ^ 2) ^ Fintype.card n * d) fun P ↦ ?_]
  · push_cast; ring
  · obtain ⟨K, hK, hker, hKdet⟩ :=
      hG.exists_injective_fromCols_mulVec_and_mulVec_eq_zero_iff_and_det_ne_zero
        (c := c) (by simp [hc, hm]) hdet P.property.2 P.property.1
    rw [hG.natCard_conjTranspose_mul_mul_eq_and_mul_eq_zero_and_injective_fromCols hK hker,
      hd _ (isHermitian_conjTranspose_mul_mul K hG) hKdet, hF, Fintype.card_unique, one_mul]

/-- The recursion satisfied by the finite hermitian isometry formula when an isotropic line is
split off the radical of the source and the dimension of the target drops from `M + 1` to
`M - 1`. -/
private theorem pow_mul_prod_range_eq_of_radical {q : ℚ} (hq : q ≠ 0) (M N a : ℕ) :
    q ^ ((N + 1) * (2 * (M + 1) - (N + 1))) *
        ∏ i ∈ Finset.range (N + 1 + (a + 1)), (1 - (-q) ^ ((i : ℤ) - (M + 1 : ℕ))) =
      (q ^ 2) ^ N * (q ^ (N * (2 * (M - 1) - N)) *
        ∏ i ∈ Finset.range (N + a), (1 - (-q) ^ ((i : ℤ) - (M - 1 : ℕ)))) *
          (q ^ (2 * M + 1) + (-q) ^ M + ((-q) ^ (M + 1) - 1)) := by
  rcases lt_or_ge M (N + a + 1) with hM | hM
  · -- the factor at `i = M + 1` vanishes, and so does the one at `i = M - 1`, unless `M = 0`
    rw [Finset.prod_eq_zero (Finset.mem_range.2 (show M + 1 < N + 1 + (a + 1) by omega)) (by simp),
      mul_zero]
    obtain rfl | hM0 := Nat.eq_zero_or_pos M
    · simp
    · rw [Finset.prod_eq_zero (Finset.mem_range.2 (show M - 1 < N + a by omega)) (by simp)]
      simp
  -- the two factors split off are the density of the nonzero isotropic vectors
  have hq' : -q ≠ 0 := neg_ne_zero.2 hq
  have key : q ^ (2 * M + 1) * ((1 - (-q) ^ (-(M : ℤ))) * (1 - (-q) ^ (-((M + 1 : ℕ) : ℤ)))) =
      q ^ (2 * M + 1) + (-q) ^ M + ((-q) ^ (M + 1) - 1) := by
    have hodd : (-q) ^ M * (-q) ^ (M + 1) = -q ^ (2 * M + 1) := by
      rw [← pow_add, show M + (M + 1) = 2 * M + 1 by ring, Odd.neg_pow ⟨M, rfl⟩]
    have h₁ : (-q) ^ M ≠ 0 := pow_ne_zero _ hq'
    have h₂ : (-q) ^ (M + 1) ≠ 0 := pow_ne_zero _ hq'
    rw [_root_.zpow_neg, _root_.zpow_neg, _root_.zpow_natCast, _root_.zpow_natCast,
      show q ^ (2 * M + 1) = -((-q) ^ M * (-q) ^ (M + 1)) by rw [hodd, neg_neg]]
    field_simp
    ring
  have hexp : (N + 1) * (2 * (M + 1) - (N + 1)) = 2 * N + N * (2 * (M - 1) - N) + (2 * M + 1) := by
    obtain ⟨e, rfl⟩ : ∃ e, M = N + a + 1 + e := ⟨M - (N + a + 1), by omega⟩
    rw [show 2 * (N + a + 1 + e + 1) - (N + 1) = N + 2 * a + 2 * e + 3 by omega,
      show 2 * (N + a + 1 + e - 1) - N = N + 2 * a + 2 * e by omega]
    ring
  have hshift (i : ℕ) : ((i + 1 + 1 : ℕ) : ℤ) - (M + 1 : ℕ) = (i : ℤ) - (M - 1 : ℕ) := by omega
  rw [← key, hexp, show N + 1 + (a + 1) = N + a + 1 + 1 by ring, Finset.prod_range_succ',
    Finset.prod_range_succ']
  simp only [hshift]
  rw [show ((0 + 1 : ℕ) : ℤ) - (M + 1 : ℕ) = -(M : ℤ) by omega,
    show ((0 : ℕ) : ℤ) - (M + 1 : ℕ) = -((M + 1 : ℕ) : ℤ) by omega]
  ring

omit [DecidableEq m] in
/-- A singular hermitian matrix `B` is the orthogonal sum of a zero line and of a principal
submatrix `D` that omits one index: `B` and `0 ⊕ D` have the same number of embeddings into every
form, and the radical of `D` has one dimension less than that of `B`. -/
private theorem IsHermitian.exists_hermitianEmbeddingCount_eq_and_finrank_ker_eq {B : Matrix n n F}
    (hB : B.IsHermitian) (hBdet : B.det = 0) :
    ∃ i₀ : n,
      (∀ G : Matrix m m F, hermitianEmbeddingCount G B = hermitianEmbeddingCount G
        (Matrix.fromBlocks (0 : Matrix {j // j = i₀} {j // j = i₀} F) 0 0
          (B.submatrix Subtype.val Subtype.val : Matrix {j // j ≠ i₀} {j // j ≠ i₀} F))) ∧
      Module.finrank F (LinearMap.ker B.mulVecLin) = Module.finrank F (LinearMap.ker
        (B.submatrix Subtype.val Subtype.val : Matrix {j // j ≠ i₀} {j // j ≠ i₀} F).mulVecLin)
          + 1 := by
  obtain ⟨w, hw0, hw⟩ := exists_mulVec_eq_zero_iff.2 hBdet
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 hw0
  obtain ⟨Q, hQ, hQB⟩ :=
    hB.exists_conjTranspose_mul_mul_submatrix_sumCompl_eq_fromBlocks_zero hw hi₀
  refine ⟨i₀, fun G ↦ ?_, ?_⟩
  · rw [← hQB, ← hermitianEmbeddingCount_conjTranspose_mul_mul_right G B hQ.unit, hQ.unit_spec]
    simpa using (hermitianEmbeddingCount_submatrix_equiv G (Qᴴ * B * Q) (Equiv.refl m)
      (Equiv.sumCompl (· = i₀))).symm
  · have hQdet := (isUnit_iff_isUnit_det Q).1 hQ
    -- congruence by `Q` preserves the rank
    have hrank := congrArg rank hQB
    rw [rank_submatrix, rank_mul_eq_left_of_isUnit_det _ _ hQdet,
      rank_mul_eq_right_of_isUnit_det _ _ (by rw [det_conjTranspose]; exact hQdet.star),
      rank_fromBlocks_zero₁₂_zero₂₁, rank_zero, zero_add] at hrank
    have hle := (B.submatrix Subtype.val Subtype.val :
      Matrix {j // j ≠ i₀} {j // j ≠ i₀} F).rank_le_card_width
    have hpos : 0 < Fintype.card n := Fintype.card_pos_iff.2 ⟨i₀⟩
    rw [finrank_ker_mulVecLin, finrank_ker_mulVecLin, hrank]
    simp only [Fintype.card_subtype_compl, Fintype.card_unique] at hle ⊢
    omega

omit [DecidableEq n] in
/-- **The finite hermitian isometry formula.** Let `F` be a field with `q²` elements and involution
`star x = x ^ q`, `G` a nonsingular hermitian matrix of size `M`, and `B` a hermitian matrix of
size `N` whose radical has dimension `a`. The number of injective isometries from `B` into `G` is
`q ^ (N(2M - N)) * ∏_{i < N + a} (1 - (-q) ^ (i - M))`. Both sides vanish for `N + a > M`: the
radical of an embedded source is isotropic, so the source and a dual of its radical need `N + a`
dimensions in `G`. -/
theorem hermitianEmbeddingCount_of_star_eq_pow (hF : Nat.card F = q ^ 2)
    (hstar : ∀ x : F, star x = x ^ q) {G : Matrix m m F} (hG : G.IsHermitian) (hdet : G.det ≠ 0)
    {B : Matrix n n F} (hB : B.IsHermitian) :
    (hermitianEmbeddingCount G B : ℚ) =
      (q : ℚ) ^ (Fintype.card n * (2 * Fintype.card m - Fintype.card n)) *
        ∏ i ∈ Finset.range (Fintype.card n + Module.finrank F (LinearMap.ker B.mulVecLin)),
          (1 - (-(q : ℚ)) ^ ((i : ℤ) - Fintype.card m)) := by
  classical
  induction hN : Fintype.card n generalizing n m with
  | zero =>
    have : IsEmpty n := Fintype.card_eq_zero_iff.1 hN
    simp [finrank_ker_mulVecLin]
  | succ N ih =>
  by_cases hBdet : B.det = 0
  swap
  · -- a nonsingular source
    have hker : Module.finrank F (LinearMap.ker B.mulVecLin) = 0 := by
      rw [finrank_ker_mulVecLin, rank_of_isUnit B ((isUnit_iff_isUnit_det B).2
        (isUnit_iff_ne_zero.2 hBdet)), Nat.sub_self]
    rw [hermitianEmbeddingCount_of_det_ne_zero_of_star_eq_pow hF hstar hG hdet hB hBdet, hker, hN,
      add_zero]
  -- split off a line of the radical
  obtain ⟨i₀, hcount, hker⟩ :=
    hB.exists_hermitianEmbeddingCount_eq_and_finrank_ker_eq (m := m) hBdet
  set D : Matrix {j // j ≠ i₀} {j // j ≠ i₀} F := B.submatrix Subtype.val Subtype.val
  have hcardD : Fintype.card {j // j ≠ i₀} = N := by simp [Fintype.card_subtype_compl, hN]
  have hq : (q : ℚ) ≠ 0 := by
    norm_cast; rintro rfl; simpa using hstar 0
  obtain hm | ⟨M, hm⟩ : Fintype.card m = 0 ∨ ∃ M, Fintype.card m = M + 1 := by
    cases Fintype.card m <;> simp
  · -- there is no nonzero vector in the target
    rw [hermitianEmbeddingCount_eq_zero_of_card_lt G B (by omega), hm,
      Finset.prod_eq_zero (Finset.mem_range.2 (show 0 < _ by omega)) (by simp)]
    simp
  -- by induction, the number of embeddings of `D` depends only on the dimension of the target
  obtain ⟨c, -, hc⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset m)) (n := M - 1)
    (by rw [Finset.card_univ]; omega)
  have hd (H : Matrix c c F) (hH : H.IsHermitian) (hHdet : H.det ≠ 0) :=
    ih hH hHdet (hB.submatrix Subtype.val) hcardD
  rw [Fintype.card_coe, hc] at hd
  have h := hermitianEmbeddingCount_fromBlocks_zero_eq_mul (k := {j // j = i₀}) (c := c)
    hF hstar hG hdet hm (by rw [Fintype.card_coe, hc]) D
    (d := hermitianEmbeddingCount (1 : Matrix c c F) D) fun H hH hHdet ↦ by
      exact_mod_cast (hd H hH hHdet).trans (hd 1 isHermitian_one (by simp)).symm
  rw [hcount, hker, hm, pow_mul_prod_range_eq_of_radical hq,
    ← hd 1 isHermitian_one (by simp), ← hcardD]
  exact_mod_cast h

end Matrix
