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
import TauCeti.LinearAlgebra.Matrix.DotProduct
import TauCeti.LinearAlgebra.Matrix.Hermitian.LocalRing
import TauCeti.SetTheory.Cardinal.Finite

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
(`Matrix.natCard_star_dotProduct_mulVec_eq`). For `G = 1` this follows by induction on the
dimension from the norm counts: adding a coordinate `x` adds `star x * x` to the form. For a
source of rank one these are the representation and embedding counts
(`Matrix.hermitianRepresentationCount_of_unique`, `Matrix.hermitianEmbeddingCount_of_unique`).
In particular the unit hermitian space of dimension `k + 1` has
`q ^ k * (q ^ (k + 1) - (-1) ^ (k + 1))` vectors of norm one, the factor by which the order of the
finite unitary group grows with its rank, and `q ^ (2k + 1) - (q - 1) * (-q) ^ k - 1` nonzero
isotropic vectors.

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
    split_ifs with h
    · subst h
      have : Unique {v : Fin 0 → F // star v ⬝ᵥ v = 0} :=
        ⟨⟨⟨0, by simp⟩⟩, fun _ ↦ Subsingleton.elim _ _⟩
      simp
    · have : IsEmpty {v : Fin 0 → F // star v ⬝ᵥ v = c} :=
        ⟨fun v ↦ h (by simpa using v.property.symm)⟩
      rw [Nat.card_of_isEmpty]
      simp
  | succ r ih =>
    -- Sum over the first coordinate `x`; the remaining form takes the value `c - star x * x`.
    rw [Nat.card_congr (starDotProductSelfConsEquiv r c), Nat.card_sigma, Nat.cast_sum,
      Finset.mul_sum]
    have hc' (x : F) : star (c - star x * x) = c - star x * x := by
      rw [star_sub, hc, star_mul, star_star, mul_comm]
    rw [Finset.sum_congr rfl fun x _ ↦ ih (hc' x), Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, ← Nat.card_eq_fintype_card, hF, Finset.sum_ite, Finset.sum_const_zero,
      Finset.sum_const, add_zero]
    -- The correction term counts the elements `x` of norm `c`.
    have hfib : (Finset.univ.filter fun x : F ↦ c - star x * x = 0).card =
        Nat.card {x : F // star x * x = c} := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      simp_rw [sub_eq_zero, eq_comm]
    rw [hfib, FiniteField.natCard_star_mul_self_eq hF hstar hc]
    split_ifs
    · ring
    · ring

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
theorem natCard_star_dotProduct_mulVec_eq [DecidableEq F] {m : Type*} [Fintype m] [DecidableEq m]
    {k : ℕ}
    (hF : Nat.card F = q ^ 2) (hstar : ∀ x : F, star x = x ^ q) {G : Matrix m m F}
    (hG : G.IsHermitian) (hdet : G.det ≠ 0) (hm : Fintype.card m = k + 1) {c : F}
    (hc : star c = c) :
    (Nat.card {v : m → F // star v ⬝ᵥ G *ᵥ v = c} : ℤ) =
      (q : ℤ) ^ (2 * k + 1) + (-(q : ℤ)) ^ k + if c = 0 then (-(q : ℤ)) ^ (k + 1) else 0 := by
  obtain ⟨P, hP, hPG⟩ := hG.exists_conjTranspose_mul_mul_eq_one_of_star_eq_pow hF hstar hdet
  have hPd : IsUnit P.det := (isUnit_iff_isUnit_det P).1 hP
  -- `v = P *ᵥ u` carries the standard form to the form of `G`.
  let eP : (m → F) ≃ (m → F) :=
    { toFun u := P *ᵥ u
      invFun v := P⁻¹ *ᵥ v
      left_inv u := by simp [mulVec_mulVec, nonsing_inv_mul _ hPd]
      right_inv v := by simp [mulVec_mulVec, mul_nonsing_inv _ hPd] }
  have e₁ : {u : m → F // star u ⬝ᵥ u = c} ≃ {v : m → F // star v ⬝ᵥ G *ᵥ v = c} :=
    eP.subtypeEquiv fun u ↦ by
      simp only [eP, Equiv.coe_fn_mk, ← star_dotProduct_conjTranspose_mul_mul_mulVec, hPG,
        one_mulVec]
  -- Reindex the coordinates by `Fin (k + 1)`.
  let em : m ≃ Fin (k + 1) := Fintype.equivFinOfCardEq hm
  have e₂ : {u : m → F // star u ⬝ᵥ u = c} ≃ {w : Fin (k + 1) → F // star w ⬝ᵥ w = c} :=
    (em.arrowCongr (Equiv.refl F)).subtypeEquiv fun u ↦ by
      simp only [Equiv.arrowCongr_apply, Equiv.coe_refl, id_eq, dotProduct,
        Pi.star_apply, Function.comp_apply]
      rw [← em.symm.sum_comp]
  rw [← Nat.card_congr e₁, Nat.card_congr e₂]
  have hq0 : (q : ℤ) ≠ 0 := by
    norm_cast; rintro rfl; simpa using hstar 0
  refine mul_left_cancel₀ hq0 ?_
  rw [natCast_mul_natCard_star_dotProduct_self_eq hF hstar (k + 1) hc]
  split_ifs <;> ring

variable [DecidableEq F] {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [Unique n] {k : ℕ}

/-- **Representations of a rank-one hermitian space over a finite field.** Let `F` have `q²`
elements and involution `star x = x ^ q`, and let `G` be a nonsingular hermitian matrix of size
`k + 1`. A hermitian `1 × 1` matrix `B` has `q ^ (2k + 1) + (-q) ^ k` representations if `B ≠ 0`,
and `q ^ (2k + 1) + (-q) ^ k + (-q) ^ (k + 1)` if `B = 0`. -/
theorem hermitianRepresentationCount_of_unique (hF : Nat.card F = q ^ 2)
    (hstar : ∀ x : F, star x = x ^ q) {G : Matrix m m F} (hG : G.IsHermitian) (hdet : G.det ≠ 0)
    (hm : Fintype.card m = k + 1) {B : Matrix n n F} (hB : B.IsHermitian) :
    (hermitianRepresentationCount G B : ℤ) =
      (q : ℤ) ^ (2 * k + 1) + (-(q : ℤ)) ^ k + if B = 0 then (-(q : ℤ)) ^ (k + 1) else 0 := by
  have hB0 : B = 0 ↔ B default default = 0 := by simp [← Matrix.ext_iff, Unique.forall_iff]
  rw [hermitianRepresentationCount_eq_natCard_star_dotProduct_mulVec,
    natCard_star_dotProduct_mulVec_eq hF hstar hG hdet hm (hB.apply default default)]
  simp only [hB0]

/-- **Embeddings of a rank-one hermitian space over a finite field.** Let `F` have `q²` elements
and involution `star x = x ^ q`, and let `G` be a nonsingular hermitian matrix of size `k + 1`. A
hermitian `1 × 1` matrix `B` has `q ^ (2k + 1) + (-q) ^ k` embeddings if `B ≠ 0`; the zero form has
the `q ^ (2k + 1) + (-q) ^ k + (-q) ^ (k + 1) - 1` nonzero isotropic vectors. -/
theorem hermitianEmbeddingCount_of_unique (hF : Nat.card F = q ^ 2)
    (hstar : ∀ x : F, star x = x ^ q) {G : Matrix m m F} (hG : G.IsHermitian) (hdet : G.det ≠ 0)
    (hm : Fintype.card m = k + 1) {B : Matrix n n F} (hB : B.IsHermitian) :
    (hermitianEmbeddingCount G B : ℤ) =
      (q : ℤ) ^ (2 * k + 1) + (-(q : ℤ)) ^ k +
        if B = 0 then (-(q : ℤ)) ^ (k + 1) - 1 else 0 := by
  have := finite_of_natCard_eq_pow (by rintro rfl; simpa using hstar 0) hF
  have := Fintype.ofFinite F
  have hB0 : B = 0 ↔ B default default = 0 := by simp [← Matrix.ext_iff, Unique.forall_iff]
  have hrep := hermitianRepresentationCount_of_unique hF hstar hG hdet hm hB
  split_ifs at hrep ⊢ with h
  · -- the embeddings of the zero form are the isotropic vectors other than `0`
    rw [hermitianRepresentationCount_eq_natCard_star_dotProduct_mulVec] at hrep
    rw [hermitianEmbeddingCount_eq_natCard_star_dotProduct_mulVec, ← add_sub_assoc, ← hrep,
      Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype,
      Fintype.card_subtype, eq_sub_iff_add_eq, ← Nat.cast_one, ← Nat.cast_add, Nat.cast_inj]
    have h0 : (0 : m → F) ∈
        Finset.univ.filter fun v : m → F ↦ star v ⬝ᵥ G *ᵥ v = B default default := by
      simp [hB0.1 h]
    rw [← Finset.card_erase_add_one h0, Finset.filter_and, Finset.filter_ne', Finset.inter_erase,
      Finset.inter_univ]
  · -- a nonzero `1 × 1` matrix is invertible, so every representation is an embedding
    rwa [hermitianEmbeddingCount_eq_hermitianRepresentationCount]
    rw [coe_mulVecLin]
    refine mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det B).2 ?_)
    rw [det_unique]
    exact isUnit_iff_ne_zero.2 (mt hB0.2 h)

end Matrix
