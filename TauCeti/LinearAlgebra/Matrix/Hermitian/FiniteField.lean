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
import TauCeti.LinearAlgebra.Matrix.Hermitian.LocalRing
import TauCeti.LinearAlgebra.Matrix.Hermitian.OrthogonalComplement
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
unitary group of `G`. Since every nonsingular hermitian `B` is congruent to the identity, `B` has
`q ^ (N(2M - N)) * ∏_{i < N} (1 - (-q) ^ (i - M))` embeddings into `G`
(`Matrix.hermitianEmbeddingCount_of_det_ne_zero_of_star_eq_pow`). This is the finite hermitian
isometry formula in the proof of Theorem 3.5.1 of Li and Zhang, for a source with zero radical.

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

/-- A hermitian matrix is the identity exactly when its entry at `i₀`, its principal block on the
other indices, and its row at `i₀` off the diagonal are those of the identity. -/
private theorem IsHermitian.eq_one_iff_submatrix {n : Type*} [DecidableEq n] {M : Matrix n n F}
    (hM : M.IsHermitian) (i₀ : n) :
    M = 1 ↔ M.submatrix (fun _ : Unit ↦ i₀) (fun _ : Unit ↦ i₀) = 1 ∧
      M.submatrix (Subtype.val : {j // j ≠ i₀} → n) (Subtype.val : {j // j ≠ i₀} → n) = 1 ∧
        M.submatrix (fun _ : Unit ↦ i₀) (Subtype.val : {j // j ≠ i₀} → n) = 0 := by
  constructor
  · rintro rfl
    refine ⟨by ext; simp, submatrix_one _ Subtype.val_injective, ?_⟩
    ext _ j
    simpa using one_apply_ne (Ne.symm j.property)
  · rintro ⟨h₁, h₂, h₃⟩
    refine Matrix.ext fun i j ↦ ?_
    by_cases hi : i = i₀ <;> by_cases hj : j = i₀
    · subst hi hj
      simpa using congrFun (congrFun h₁ ()) ()
    · subst hi
      simpa [one_apply_ne (Ne.symm hj)] using congrFun (congrFun h₃ ()) ⟨j, hj⟩
    · subst hj
      rw [← hM.apply, one_apply_ne hi]
      simpa using congrArg star (congrFun (congrFun h₃ ()) ⟨i, hi⟩)
    · rw [← submatrix_one _ Subtype.val_injective] at h₂
      simpa using congrFun (congrFun h₂ ⟨i, hi⟩) ⟨j, hj⟩

/-- The Gram matrix of two families of columns of `X` is a submatrix of the Gram matrix of `X`. -/
private theorem conjTranspose_submatrix_mul_mul_submatrix {m n l o : Type*} [Fintype m]
    (X : Matrix m n F) (G : Matrix m m F) (f : l → n) (g : o → n) :
    (X.submatrix id f)ᴴ * G * X.submatrix id g = (Xᴴ * G * X).submatrix f g := by
  ext i j
  simp [Matrix.mul_apply]

/-- Splitting off the column at `i₀` of an `m × n` matrix. -/
private def splitColumnEquiv {m n : Type*} [DecidableEq n] (i₀ : n) :
    Matrix m n F ≃ Matrix m Unit F × Matrix m {j // j ≠ i₀} F where
  toFun X := (X.submatrix id fun _ ↦ i₀, X.submatrix id Subtype.val)
  invFun Y := of fun a j ↦ if h : j = i₀ then Y.fst a () else Y.snd a ⟨j, h⟩
  left_inv X := by
    ext a j
    by_cases h : j = i₀
    · subst h
      simp
    · simp [h]
  right_inv Y := by
    ext a j
    · simp
    · simp [j.property]

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- An orthonormal frame is a first vector of norm `1` together with an orthonormal frame
orthogonal to it. -/
private def conjTransposeMulMulEqOneEquiv {G : Matrix m m F} (hG : G.IsHermitian) (i₀ : n) :
    {X : Matrix m n F // Xᴴ * G * X = 1} ≃
      Σ P : {P : Matrix m Unit F // Pᴴ * G * P = 1},
        {Y : Matrix m {j // j ≠ i₀} F // Yᴴ * G * Y = 1 ∧ (P.valᴴ * G) * Y = 0} :=
  ((splitColumnEquiv i₀).subtypeEquiv (q := fun Y ↦ Y.fstᴴ * G * Y.fst = 1 ∧
      (Y.sndᴴ * G * Y.snd = 1 ∧ Y.fstᴴ * G * Y.snd = 0)) fun X ↦ by
    rw [IsHermitian.eq_one_iff_submatrix (isHermitian_conjTranspose_mul_mul X hG) i₀]
    simp only [splitColumnEquiv, Equiv.coe_fn_mk, conjTranspose_submatrix_mul_mul_submatrix]).trans
  { toFun c := ⟨⟨c.val.fst, c.property.1⟩, ⟨c.val.snd, c.property.2⟩⟩
    invFun s := ⟨(s.fst.val, s.snd.val), s.fst.property, s.snd.property⟩
    left_inv _ := rfl
    right_inv _ := rfl }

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
    have hfib (P : {P : Matrix m Unit F // Pᴴ * G * P = 1}) :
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
      simp [Fintype.card_subtype_compl, Nat.sub_sub, add_comm]
    rw [hermitianRepresentationCount_def, Nat.card_congr (conjTransposeMulMulEqOneEquiv hG i₀),
      Nat.card_sigma, Nat.cast_sum, Finset.sum_congr rfl fun P _ ↦ hfib P, Finset.sum_const,
      Finset.card_univ, ← Nat.card_eq_fintype_card, ← hermitianRepresentationCount_def,
      nsmul_eq_mul]
    -- the first columns are the vectors of norm `1`
    rw [hermitianRepresentationCount_of_unique_of_star_eq_pow hF hstar hG hdet hM isHermitian_one]
    simp only [one_ne_zero, ↓reduceIte, add_zero]
    rw [mul_comm,
      ← Finset.prod_Ico_succ_top (by omega) (fun j ↦ (q : ℤ) ^ (2 * j + 1) + (-(q : ℤ)) ^ j),
      ← hM]

/-- The product of the counts of vectors of norm `1` in the form
`q ^ (N(2M - N)) * ∏_{i < N} (1 - (-q) ^ (i - M))`. -/
private theorem prod_Ico_pow_add_neg_pow_eq {q : ℚ} (hq : q ≠ 0) {N M : ℕ} (hNM : N ≤ M) :
    ∏ j ∈ Finset.Ico (M - N) M, (q ^ (2 * j + 1) + (-q) ^ j) =
      q ^ (N * (2 * M - N)) * ∏ i ∈ Finset.range N, (1 - (-q) ^ ((i : ℤ) - M)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    obtain ⟨a, rfl⟩ : ∃ a, M = a + N + 1 := ⟨M - N - 1, by omega⟩
    rw [Finset.prod_eq_prod_Ico_succ_bot (by omega), show a + N + 1 - (N + 1) + 1 = a + N + 1 - N
      by omega, ih (by omega), Finset.prod_range_succ,
      show (N : ℤ) - ((a + N + 1 : ℕ) : ℤ) = -((a + 1 : ℕ) : ℤ) by push_cast; ring,
      show a + N + 1 - (N + 1) = a by omega,
      show (N + 1) * (2 * (a + N + 1) - (N + 1)) = N * (2 * (a + N + 1) - N) + (2 * a + 1) by
        rw [show 2 * (a + N + 1) - (N + 1) = 2 * a + N + 1 by omega,
          show 2 * (a + N + 1) - N = 2 * a + N + 2 by omega]
        ring, _root_.zpow_neg, _root_.zpow_natCast]
    -- the new factor is `q ^ (2a + 1) * (1 - (-q) ^ (-(a + 1)))`
    have hodd : (-q) ^ a * (-q) ^ (a + 1) = -q ^ (2 * a + 1) := by
      rw [← pow_add, show a + (a + 1) = 2 * a + 1 by ring, Odd.neg_pow ⟨a, rfl⟩]
    have key : q ^ (2 * a + 1) + (-q) ^ a = q ^ (2 * a + 1) * (1 - ((-q) ^ (a + 1))⁻¹) := by
      have hqa : (-q) ^ (a + 1) ≠ 0 := pow_ne_zero _ (neg_ne_zero.2 hq)
      field_simp
      linear_combination hodd
    rw [key]
    ring

/-- **Embeddings of a nonsingular hermitian space over a finite field.** Let `F` be a field with
`q²` elements and involution `star x = x ^ q`, `G` a nonsingular hermitian matrix of size `M`, and
`B` a nonsingular hermitian matrix of size `N ≤ M`. The number of injective isometries from `B`
into `G` is `q ^ (N(2M - N)) * ∏_{i < N} (1 - (-q) ^ (i - M))`. This is the finite hermitian
isometry formula of Li and Zhang for a source with zero radical. -/
theorem hermitianEmbeddingCount_of_det_ne_zero_of_star_eq_pow (hF : Nat.card F = q ^ 2)
    (hstar : ∀ x : F, star x = x ^ q) {G : Matrix m m F} (hG : G.IsHermitian) (hdet : G.det ≠ 0)
    {B : Matrix n n F} (hB : B.IsHermitian) (hBdet : B.det ≠ 0)
    (hnm : Fintype.card n ≤ Fintype.card m) :
    (hermitianEmbeddingCount G B : ℚ) =
      (q : ℚ) ^ (Fintype.card n * (2 * Fintype.card m - Fintype.card n)) *
        ∏ i ∈ Finset.range (Fintype.card n), (1 - (-(q : ℚ)) ^ ((i : ℤ) - Fintype.card m)) := by
  obtain ⟨k, hk, hkB⟩ := hB.exists_conjTranspose_mul_mul_eq_one_of_star_eq_pow hF hstar hBdet
  have hq : (q : ℚ) ≠ 0 := by
    norm_cast; rintro rfl; simpa using hstar 0
  have h := hermitianRepresentationCount_one_of_star_eq_pow (n := n) hF hstar hG hdet hnm
  rw [← hermitianEmbeddingCount_conjTranspose_mul_mul_right G B hk.unit, hk.unit_spec, hkB,
    hermitianEmbeddingCount_eq_hermitianRepresentationCount _ _
      (by simpa using Function.injective_id), ← prod_Ico_pow_add_neg_pow_eq hq hnm]
  exact_mod_cast h

end Matrix
