/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.SesquilinearForm.SignedHermitianSpace.Isometry
import TauCeti.Data.Nat.Cast.Basic
import TauCeti.FieldTheory.Finite.Card
import TauCeti.FieldTheory.Finite.Frobenius
import TauCeti.LinearAlgebra.LinearIndependent.Card
import TauCeti.LinearAlgebra.Matrix.Hermitian.FiniteField
import TauCeti.LinearAlgebra.SesquilinearForm.Orthogonal
import TauCeti.LinearAlgebra.SesquilinearForm.Rank
import TauCeti.LinearAlgebra.SesquilinearForm.SignedHermitianSpace.FiniteField
import TauCeti.LinearAlgebra.Submodule.CardFinrank
import TauCeti.SetTheory.Cardinal.Finite

/-!
# Counting isotropic subspaces of a hermitian space over a finite field

Let `E` be a field with `q²` elements and involution `σ x = x ^ q`, and let `H` be a nondegenerate
hermitian form on an `E`-vector space `V` of dimension `n`. A subspace `W` is *isotropic* when
`W ≤ Wᗮ`, where `Wᗮ` is `W.orthogonalBilin H.form`. This file counts the isotropic subspaces of
each dimension `k`: their number `N` satisfies

`N · ∏_{i=1}^{k} (q ^ (2 i) - 1) = ∏_{i=0}^{2 k - 1} (q ^ (n - i) - (-1) ^ (n - i))`.

The product on the right has the factor `1 - 1` when `2 k > n`. For the largest possible dimension
`k = ⌊n / 2⌋` the quotient simplifies: there are `∏_{i < k} (q ^ (2 i + 1) + 1)` maximal isotropic
subspaces if `n = 2 k`, and `∏_{i < k} (q ^ (2 i + 3) + 1)` if `n = 2 k + 1`.

The isotropic subspaces through a given isotropic subspace `U` of dimension `d` are the isotropic
subspaces of the residual space `Uᗮ / U`, of dimension `n - 2 d`. Here `Uᗮ / U` is represented by a
complement `C` of `U` in `Uᗮ`, on which the form stays nondegenerate. This holds for a signed
hermitian space over any field. So the maximal isotropic subspaces through `U` are counted by the
formula above for `n - 2 d` in place of `n`.

The count starts from the number of isotropic frames, that is of injective matrices `X` with
`Xᴴ * X = 0` (`Matrix.hermitianEmbeddingCount_of_star_eq_pow`), and divides by the number of bases
of a `k`-dimensional space (`TauCeti.natCard_linearIndependent_and_span`).

## Main definitions

* `TauCeti.SignedHermitianSpace.isotropicEquivOfSupEq`: isotropic subspaces through `U` correspond
  to isotropic subspaces of a complement of `U` in `Uᗮ`.

## Main results

* `TauCeti.SignedHermitianSpace.natCard_isotropic_mul_prod_eq`: the isotropic subspaces of each
  dimension.
* `TauCeti.SignedHermitianSpace.natCard_isotropic_finrank_div_two`: the isotropic subspaces of
  dimension `⌊n / 2⌋`, with the even and odd cases in
  `TauCeti.SignedHermitianSpace.natCard_isotropic_of_finrank_eq_two_mul` and
  `TauCeti.SignedHermitianSpace.natCard_isotropic_of_finrank_eq_two_mul_add_one`.
* `TauCeti.SignedHermitianSpace.natCard_le_isotropic_finrank_div_two`: those containing a given
  isotropic subspace.
* `TauCeti.SignedHermitianSpace.two_mul_finrank_le_of_le_orthogonalBilin`: over any field, an
  isotropic subspace has at most half the dimension.

## References

* Z.-X. Wan, *Geometry of Classical Groups over Finite Fields*, Science Press, 2002,
  the chapter on unitary geometry.
* Y. Liu, Y. Tian, L. Xiao, W. Zhang and X. Zhu, *On the Beilinson–Bloch–Kato conjecture for
  Rankin–Selberg motives*, Invent. Math. 228 (2022), Lemma B.2.4 and its proof, for the count of
  maximal isotropic subspaces of residual hermitian spaces.
-/

public section

open Finset Module Submodule

namespace TauCeti.SignedHermitianSpace

section Reduction

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {σ : K →+* K}
  {ε : ℤˣ} [FiniteDimensional K V] (H : SignedHermitianSpace K V σ ε)
  {U C : Submodule K V}

omit [FiniteDimensional K V] in
include H in
/-- On a nonzero signed hermitian space over a field, the involution is a ring automorphism. -/
private theorem ringHomInvPair [Nontrivial V] : RingHomInvPair σ σ :=
  ⟨RingHom.ext H.map_map_eq_of_nontrivial, RingHom.ext H.map_map_eq_of_nontrivial⟩

/-- In a finite-dimensional signed hermitian space the dimensions of a subspace and of its
orthogonal add up to the dimension of the space. -/
theorem finrank_add_finrank_orthogonalBilin (U : Submodule K V) :
    finrank K U + finrank K (U.orthogonalBilin H.form) = finrank K V := by
  rcases subsingleton_or_nontrivial V with _ | _
  · simp [finrank_zero_of_subsingleton]
  have := H.ringHomInvPair
  exact U.finrank_add_finrank_orthogonalBilin
    (σ := RingEquiv.ofRingHom σ σ RingHomInvPair.comp_eq RingHomInvPair.comp_eq) H.separatingLeft

/-- In a finite-dimensional signed hermitian space a subspace is its own double orthogonal. -/
theorem orthogonalBilin_orthogonalBilin (U : Submodule K V) :
    (U.orthogonalBilin H.form).orthogonalBilin H.form = U := by
  rcases subsingleton_or_nontrivial V with _ | _
  · exact Subsingleton.elim _ _
  have := H.ringHomInvPair
  exact U.orthogonalBilin_orthogonalBilin_eq
    (σ := RingEquiv.ofRingHom σ σ RingHomInvPair.comp_eq RingHomInvPair.comp_eq)
    H.isRefl H.separatingLeft

/-- If `Uᗮ = U ⊕ C`, the form stays nondegenerate on `C`, which represents the residual space
`Uᗮ / U`. -/
theorem separatingLeft_domRestrict_of_sup_eq (hUC : Disjoint U C)
    (h : U ⊔ C = U.orthogonalBilin H.form) : (H.form.domRestrict₁₂ C C).SeparatingLeft := by
  rw [separatingLeft_domRestrict_iff, Submodule.disjoint_def]
  intro x hx hx'
  have hxU : x ∈ U.orthogonalBilin H.form := h ▸ mem_sup_right hx
  refine (Submodule.disjoint_def.1 hUC) x ?_ hx
  rw [← H.orthogonalBilin_orthogonalBilin U, ← h, Submodule.orthogonalBilin_sup]
  exact ⟨hxU, hx'⟩

/-- If `Uᗮ = U ⊕ C`, then `dim C = dim V - 2 dim U`. -/
theorem finrank_add_two_mul_finrank_of_sup_eq (hUC : Disjoint U C)
    (h : U ⊔ C = U.orthogonalBilin H.form) :
    finrank K C + 2 * finrank K U = finrank K V := by
  have h₁ := H.finrank_add_finrank_orthogonalBilin U
  have h₂ := finrank_sup_add_finrank_inf_eq U C
  rw [h, hUC.eq_bot, finrank_bot] at h₂
  omega

/-- **Isotropic subspaces through a given one.** Let `U` be an isotropic subspace with
`Uᗮ = U ⊕ C`. The isotropic subspaces `W ⊇ U` of dimension `dim U + j` correspond to the isotropic
subspaces of `C` of dimension `j`, by `W ↦ W ∩ C` and `W' ↦ U ⊕ W'`. -/
def isotropicEquivOfSupEq (hUC : Disjoint U C) (h : U ⊔ C = U.orthogonalBilin H.form)
    (j : ℕ) :
    {W : Submodule K V // U ≤ W ∧ finrank K W = finrank K U + j ∧ W ≤ W.orthogonalBilin H.form} ≃
      {W : Submodule K C // finrank K W = j ∧ W ≤ W.orthogonalBilin
        (H.restrict C (H.separatingLeft_domRestrict_of_sup_eq hUC h)).form} where
  toFun W := ⟨W.val.comap C.subtype, by
    have hW := W.property.2.2.trans (orthogonalBilin_le W.property.1)
    have h₁ : U ⊔ W.val ⊓ C = W.val := by
      rw [inf_comm, ← sup_inf_assoc_of_le C W.property.1, h, inf_eq_right.2 hW]
    have h₂ := finrank_sup_add_finrank_inf_eq U (W.val ⊓ C)
    have h₃ := finrank_map_subtype_eq C (W.val.comap C.subtype)
    rw [map_comap_subtype, inf_comm] at h₃
    rw [h₁, (hUC.mono_right inf_le_right).eq_bot, finrank_bot, W.property.2.1] at h₂
    omega, fun x hx ↦ mem_orthogonalBilin.2 fun y hy ↦ (H.restrict_form_apply C _ y x).trans
      (mem_orthogonalBilin.1 (W.property.2.2 hx) y hy)⟩
  invFun W := ⟨U ⊔ W.val.map C.subtype, le_sup_left, by
    have h₂ := finrank_sup_add_finrank_inf_eq U (W.val.map C.subtype)
    rw [(hUC.mono_right (map_subtype_le C W.val)).eq_bot, finrank_bot, finrank_map_subtype_eq,
      W.property.1] at h₂
    omega, by
    have hW : W.val.map C.subtype ≤ U.orthogonalBilin H.form :=
      (map_subtype_le C W.val).trans (le_sup_right.trans h.le)
    rw [orthogonalBilin_sup]
    refine sup_le (le_inf (le_sup_left.trans h.le) ?_) (le_inf hW ?_)
    · exact fun u hu w hw ↦ H.isRefl _ _ (hW hw u hu)
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      exact (H.restrict_form_apply C _ y x).symm.trans
        (mem_orthogonalBilin.1 (W.property.2 hx) y hy)⟩
  left_inv W := Subtype.ext <| by
    have hW := W.property.2.2.trans (orthogonalBilin_le W.property.1)
    simp only [map_comap_subtype]
    rw [← sup_inf_assoc_of_le C W.property.1, h, inf_eq_right.2 hW]
  right_inv W := Subtype.ext <| by
    refine map_injective_of_injective C.subtype_injective ?_
    simp only [map_comap_subtype]
    rw [inf_comm, sup_comm, sup_inf_assoc_of_le U (map_subtype_le C W.val), hUC.eq_bot, sup_bot_eq]

/-- The correspondence sends `W ⊇ U` to `W ∩ C`. -/
@[simp]
theorem coe_isotropicEquivOfSupEq_apply (hUC : Disjoint U C)
    (h : U ⊔ C = U.orthogonalBilin H.form) (j : ℕ)
    (W : {W : Submodule K V // U ≤ W ∧ finrank K W = finrank K U + j ∧
      W ≤ W.orthogonalBilin H.form}) :
    (H.isotropicEquivOfSupEq hUC h j W).val = W.val.comap C.subtype :=
  (rfl)

/-- The inverse correspondence sends a subspace `W` of `C` to `U ⊕ W`. -/
@[simp]
theorem coe_isotropicEquivOfSupEq_symm_apply (hUC : Disjoint U C)
    (h : U ⊔ C = U.orthogonalBilin H.form) (j : ℕ)
    (W : {W : Submodule K C // finrank K W = j ∧ W ≤ W.orthogonalBilin
      (H.restrict C (H.separatingLeft_domRestrict_of_sup_eq hUC h)).form}) :
    ((H.isotropicEquivOfSupEq hUC h j).symm W).val = U ⊔ W.val.map C.subtype :=
  (rfl)

/-- An isotropic subspace of a finite-dimensional signed hermitian space has at most half the
dimension. -/
theorem two_mul_finrank_le_of_le_orthogonalBilin (hU : U ≤ U.orthogonalBilin H.form) :
    2 * finrank K U ≤ finrank K V := by
  have h₁ := H.finrank_add_finrank_orthogonalBilin U
  have h₂ := finrank_mono hU
  omega

end Reduction

section FiniteField

/-- The powers of `q` in the count of isotropic frames: for `2 k ≤ n`,
`k (2 n - k) = ∑_{i < k} 2 i + ∑_{i < 2 k} (n - i)`. -/
private theorem mul_sub_eq_sum_add_sum {n k : ℕ} (h : 2 * k ≤ n) :
    k * (2 * n - k) = ∑ i ∈ range k, 2 * i + ∑ i ∈ range (2 * k), (n - i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le h
    have ih := ih (by omega)
    rw [sum_range_succ, show 2 * (k + 1) = 2 * k + 1 + 1 by ring, sum_range_succ, sum_range_succ]
    rw [show 2 * (2 * k + 1 + 1 + e) - (k + 1) = 3 * k + 3 + 2 * e by omega,
      show 2 * k + 1 + 1 + e - 2 * k = 2 + e by omega,
      show 2 * k + 1 + 1 + e - (2 * k + 1) = 1 + e by omega]
    rw [show 2 * (2 * (k + 1) + e) - k = 3 * k + 4 + 2 * e by omega] at ih
    simp only [show 2 * (k + 1) + e = 2 * k + 1 + 1 + e by ring] at ih
    linarith

/-- Dividing the count of isotropic frames by the order of `GL_k(𝔽_{q²})`. -/
private theorem mul_prod_eq_of_mul_prod_eq {q : ℕ} (hq : q ≠ 0) {n k N : ℕ}
    (h : (N : ℚ) * ∏ i ∈ range k, (((q : ℚ) ^ 2) ^ k - ((q : ℚ) ^ 2) ^ i) =
      (q : ℚ) ^ (k * (2 * n - k)) * ∏ i ∈ range (2 * k), (1 - (-(q : ℚ)) ^ ((i : ℤ) - n))) :
    (N : ℤ) * ∏ i ∈ range k, ((q : ℤ) ^ (2 * (i + 1)) - 1) =
      ∏ i ∈ range (2 * k), ((q : ℤ) ^ (n - i) - (-1) ^ (n - i)) := by
  have hq' : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hq
  -- the order of `GL_k(𝔽_{q²})`, up to a power of `q`
  have hGL : ∏ i ∈ range k, (((q : ℚ) ^ 2) ^ k - ((q : ℚ) ^ 2) ^ i) =
      (∏ i ∈ range k, (q : ℚ) ^ (2 * i)) * ∏ i ∈ range k, ((q : ℚ) ^ (2 * (i + 1)) - 1) := by
    rw [← prod_range_reflect (fun i ↦ (q : ℚ) ^ (2 * (i + 1)) - 1), ← prod_mul_distrib]
    refine prod_congr rfl fun i hi ↦ ?_
    have := mem_range.1 hi
    rw [mul_sub, ← pow_add, mul_one, ← pow_mul, ← pow_mul]
    congr 2
    omega
  have hne : ∏ i ∈ range k, (q : ℚ) ^ (2 * i) ≠ 0 := prod_ne_zero_iff.2 fun _ _ ↦ pow_ne_zero _ hq'
  rw [hGL] at h
  suffices h' : (N : ℚ) * ∏ i ∈ range k, ((q : ℚ) ^ (2 * (i + 1)) - 1) =
      ∏ i ∈ range (2 * k), ((q : ℚ) ^ (n - i) - (-1) ^ (n - i)) by exact_mod_cast h'
  refine mul_left_cancel₀ hne (((by ring : _ = _).trans h).trans ?_)
  rcases lt_or_ge n (2 * k) with hn | hn
  · -- the factor at `i = n` vanishes on both sides
    rw [prod_eq_zero (mem_range.2 hn) (by simp), prod_eq_zero (mem_range.2 hn) (by simp), mul_zero,
      mul_zero]
  · rw [mul_sub_eq_sum_add_sum hn, pow_add, ← prod_pow_eq_pow_sum, ← prod_pow_eq_pow_sum, mul_assoc,
      ← prod_mul_distrib]
    refine congrArg _ (prod_congr rfl fun i hi ↦ ?_)
    have hin : i ≤ n := (mem_range.1 hi).le.trans hn
    rw [show (i : ℤ) - n = -((n - i : ℕ) : ℤ) by omega, _root_.zpow_neg, _root_.zpow_natCast,
      neg_pow (q : ℚ), mul_inv, mul_sub, mul_one, mul_left_comm,
      mul_inv_cancel₀ (pow_ne_zero _ hq'), mul_one, ← inv_pow, inv_neg_one]

/-- The hypotheses of the count force `q` to be at least two. -/
private theorem one_lt_of_natCard_eq_sq {E : Type*} [Field E] {σ : E →+* E} {q : ℕ}
    (hE : Nat.card E = q ^ 2) (hσ : ∀ x, σ x = x ^ q) : 1 < q := by
  have : Finite E := finite_of_natCard_eq_pow (by rintro rfl; simpa using hσ 0) hE
  exact (Nat.one_lt_pow_iff two_ne_zero).1 (hE ▸ Finite.one_lt_card)

variable {E V : Type*} [Field E] [AddCommGroup V] [Module E V] [FiniteDimensional E V]
  {σ : E →+* E} {q : ℕ} (H : SignedHermitianSpace E V σ 1)

/-- The number of isotropic `k`-frames: linearly independent `k`-tuples with isotropic span. In an
orthonormal basis they are the injective matrices `X` with `Xᴴ * X = 0`. -/
private theorem natCard_isotropicFrame (hE : Nat.card E = q ^ 2) (hσ : ∀ x, σ x = x ^ q) (k : ℕ) :
    (Nat.card {s : Fin k → V // LinearIndependent E s ∧
        span E (Set.range s) ≤ (span E (Set.range s)).orthogonalBilin H.form} : ℚ) =
      (q : ℚ) ^ (k * (2 * finrank E V - k)) *
        ∏ i ∈ range (2 * k), (1 - (-(q : ℚ)) ^ ((i : ℤ) - finrank E V)) := by
  have hinv : Function.Involutive σ := FiniteField.involutive_of_natCard_eq_sq_of_eq_pow hE hσ
  have : RingHomInvPair σ σ := ⟨RingHom.ext hinv, RingHom.ext hinv⟩
  have hq := one_lt_of_natCard_eq_sq hE hσ
  have : Finite E := finite_of_natCard_eq_pow (by omega) hE
  have hne : ∃ z, σ z ≠ z := by
    by_contra! h
    exact absurd ((FiniteField.forall_pow_pow_eq_self_iff_dvd (m := 1) hq hE).1 fun x ↦ by
      rw [pow_one, ← hσ, h]) (by decide)
  obtain ⟨e⟩ := (H.equivalent_standard_of_finite hne).nonempty
  let : StarRing E :=
    { star := σ
      star_involutive := hinv
      star_mul x y := by rw [mul_comm, map_mul]
      star_add := map_add σ }
  have h := Matrix.hermitianEmbeddingCount_of_star_eq_pow (m := Fin (finrank E V)) (n := Fin k)
    (G := 1) (B := 0) hE hσ Matrix.isHermitian_one (by simp) Matrix.isHermitian_zero
  rw [Matrix.mulVecLin_zero, LinearMap.ker_zero, finrank_top, finrank_fintype_fun_eq_card,
    Fintype.card_fin, Fintype.card_fin, ← two_mul] at h
  rw [← h, Matrix.hermitianEmbeddingCount_def]
  -- `φ s` is the matrix whose columns are the coordinates of the vectors `s i`.
  let φ : (Fin k → V) ≃ Matrix (Fin (finrank E V)) (Fin k) E :=
    ((Equiv.piCongrRight fun _ ↦ e.toLinearEquiv.toEquiv).trans (Equiv.piComm _)).trans Matrix.of
  have hX (s : Fin k → V) (i j : Fin k) :
      ((φ s).conjTranspose * (1 : Matrix (Fin (finrank E V)) (Fin (finrank E V)) E) * φ s) i j =
        H.form (s i) (s j) := by
    -- By definition `star` is `σ`, so both sides are `∑ l, σ (e (s i) l) * e (s j) l`.
    rw [← e.map_app, Matrix.mul_one, standard_form_apply, Matrix.mul_apply]
    rfl
  refine congrArg _ (Nat.card_congr (φ.subtypeEquiv fun s ↦ ?_))
  have hcol : (φ s).col = e.toLinearEquiv.toLinearMap ∘ s := rfl
  rw [and_comm, Matrix.coe_mulVecLin, Matrix.mulVec_injective_iff, hcol,
    LinearMap.linearIndependent_iff _ e.toLinearEquiv.ker, ← Matrix.ext_iff]
  refine and_congr_left' ?_
  simp only [hX, Matrix.zero_apply, span_le, Set.range_subset_iff, SetLike.mem_coe,
    mem_orthogonalBilin_span, Set.forall_mem_range]
  exact forall_comm

/-- **Isotropic subspaces of a hermitian space over a finite field.** Over a field with `q²`
elements and involution `x ↦ x ^ q`, the number `N` of isotropic subspaces of dimension `k` of a
nondegenerate hermitian space of dimension `n` satisfies
`N · ∏_{i=1}^{k} (q ^ (2 i) - 1) = ∏_{i < 2 k} (q ^ (n - i) - (-1) ^ (n - i))`. If `n < 2 k`, the
factor at `i = n` is `0`, and `N = 0`. -/
theorem natCard_isotropic_mul_prod_eq (hE : Nat.card E = q ^ 2) (hσ : ∀ x, σ x = x ^ q) (k : ℕ) :
    (Nat.card {W : Submodule E V // finrank E W = k ∧ W ≤ W.orthogonalBilin H.form} : ℤ) *
        ∏ i ∈ range k, ((q : ℤ) ^ (2 * (i + 1)) - 1) =
      ∏ i ∈ range (2 * k), ((q : ℤ) ^ (finrank E V - i) - (-1) ^ (finrank E V - i)) := by
  have hq := (one_lt_of_natCard_eq_sq hE hσ).ne_bot
  have : Finite E := finite_of_natCard_eq_pow hq hE
  have : Finite V := Module.finite_of_finite E
  refine mul_prod_eq_of_mul_prod_eq hq ?_
  rw [← H.natCard_isotropicFrame hE hσ k,
    natCard_linearIndependent_and_span k fun W ↦ W ≤ W.orthogonalBilin H.form, hE, Nat.cast_mul,
    Nat.cast_prod_pow_sub_pow (Nat.one_le_pow _ _ (Nat.pos_of_ne_zero hq)),
    ← Fin.prod_univ_eq_prod_range]
  push_cast
  rfl

/-- The factors of the count of isotropic subspaces of half the dimension, paired off. -/
private theorem prod_range_two_mul_sub_neg_one_pow (q : ℤ) (k : ℕ) {r : ℕ} (hr : r < 2) :
    ∏ i ∈ range (2 * k), (q ^ (2 * k + r - i) - (-1) ^ (2 * k + r - i)) =
      (∏ i ∈ range k, (q ^ (2 * i + 1 + 2 * r) + 1)) * ∏ i ∈ range k, (q ^ (2 * (i + 1)) - 1) := by
  have h : ∏ i ∈ range (2 * k), (q ^ (2 * k + r - i) - (-1) ^ (2 * k + r - i)) =
      ∏ i ∈ range (2 * k), (q ^ (i + 1 + r) - (-1) ^ (i + 1 + r)) := by
    rw [← prod_range_reflect]
    refine prod_congr rfl fun i hi ↦ ?_
    have := mem_range.1 hi
    rw [show 2 * k + r - (2 * k - 1 - i) = i + 1 + r by omega]
  rw [h, ← prod_mul_distrib]
  clear h
  induction k with
  | zero => simp
  | succ k ih =>
    rw [mul_add_one, prod_range_succ, prod_range_succ, ih, prod_range_succ]
    obtain rfl | rfl : r = 0 ∨ r = 1 := by omega
    · rw [Odd.neg_one_pow ⟨k, by ring⟩, Even.neg_one_pow ⟨k + 1, by ring⟩]
      ring
    · rw [Even.neg_one_pow ⟨k + 1, by ring⟩, Odd.neg_one_pow ⟨k + 1, by ring⟩]
      ring

/-- **Maximal isotropic subspaces of a hermitian space over a finite field.** Over a field with
`q²` elements and involution `x ↦ x ^ q`, a nondegenerate hermitian space of dimension `n` has
`∏_{i < ⌊n / 2⌋} (q ^ (2 i + 1 + 2 ε) + 1)` isotropic subspaces of dimension `⌊n / 2⌋`, where
`ε ∈ {0, 1}` is the parity of `n`. -/
theorem natCard_isotropic_finrank_div_two (hE : Nat.card E = q ^ 2) (hσ : ∀ x, σ x = x ^ q) :
    Nat.card {W : Submodule E V // finrank E W = finrank E V / 2 ∧
        W ≤ W.orthogonalBilin H.form} =
      ∏ i ∈ range (finrank E V / 2), (q ^ (2 * i + 1 + 2 * (finrank E V % 2)) + 1) := by
  have hq := one_lt_of_natCard_eq_sq hE hσ
  have h := H.natCard_isotropic_mul_prod_eq hE hσ (finrank E V / 2)
  have h' := prod_range_two_mul_sub_neg_one_pow q (finrank E V / 2)
    (Nat.mod_lt (finrank E V) two_pos)
  rw [Nat.div_add_mod] at h'
  refine Nat.cast_injective (R := ℤ) (mul_right_cancel₀ (prod_ne_zero_iff.2 fun i _ ↦ ?_)
    ((h.trans h').trans (by push_cast; rfl)))
  exact (sub_pos.2 (one_lt_pow₀ (by exact_mod_cast hq) (by omega))).ne'

/-- A hermitian space of dimension `2 k` over a field with `q²` elements has
`∏_{i=1}^{k} (q ^ (2 i - 1) + 1)` isotropic subspaces of dimension `k`. -/
theorem natCard_isotropic_of_finrank_eq_two_mul (hE : Nat.card E = q ^ 2)
    (hσ : ∀ x, σ x = x ^ q) {k : ℕ} (hV : finrank E V = 2 * k) :
    Nat.card {W : Submodule E V // finrank E W = k ∧ W ≤ W.orthogonalBilin H.form} =
      ∏ i ∈ range k, (q ^ (2 * i + 1) + 1) := by
  simpa [hV] using H.natCard_isotropic_finrank_div_two hE hσ

omit [FiniteDimensional E V] in
/-- A hermitian space of dimension `2 k + 1` over a field with `q²` elements has
`∏_{i=1}^{k} (q ^ (2 i + 1) + 1)` isotropic subspaces of dimension `k`. -/
theorem natCard_isotropic_of_finrank_eq_two_mul_add_one (hE : Nat.card E = q ^ 2)
    (hσ : ∀ x, σ x = x ^ q) {k : ℕ} (hV : finrank E V = 2 * k + 1) :
    Nat.card {W : Submodule E V // finrank E W = k ∧ W ≤ W.orthogonalBilin H.form} =
      ∏ i ∈ range k, (q ^ (2 * i + 3) + 1) := by
  have : FiniteDimensional E V := .of_finrank_pos (by omega)
  have h := H.natCard_isotropic_finrank_div_two hE hσ
  rw [hV, show (2 * k + 1) / 2 = k by omega, show (2 * k + 1) % 2 = 1 by omega] at h
  exact h

/-- **Maximal isotropic subspaces through a given isotropic subspace.** Let `V` be a nondegenerate
hermitian space of dimension `n` over a field with `q²` elements and involution `x ↦ x ^ q`, and `U`
an isotropic subspace of dimension `d`. The number of isotropic subspaces of dimension `⌊n / 2⌋`
containing `U` is that of the residual space `Uᗮ / U` of dimension `n - 2 d`, which is
`∏_{i < ⌊n / 2⌋ - d} (q ^ (2 i + 1 + 2 ε) + 1)` with `ε ∈ {0, 1}` the parity of `n`. -/
theorem natCard_le_isotropic_finrank_div_two (hE : Nat.card E = q ^ 2) (hσ : ∀ x, σ x = x ^ q)
    {U : Submodule E V} (hU : U ≤ U.orthogonalBilin H.form) :
    Nat.card {W : Submodule E V // U ≤ W ∧ finrank E W = finrank E V / 2 ∧
        W ≤ W.orthogonalBilin H.form} =
      ∏ i ∈ range (finrank E V / 2 - finrank E U),
        (q ^ (2 * i + 1 + 2 * (finrank E V % 2)) + 1) := by
  obtain ⟨C, hUC, hC⟩ := IsModularLattice.exists_disjoint_and_sup_eq hU
  have hdim := H.finrank_add_two_mul_finrank_of_sup_eq hUC hC
  have h := (H.restrict C (H.separatingLeft_domRestrict_of_sup_eq hUC hC)
    ).natCard_isotropic_finrank_div_two hE hσ
  rw [show finrank E C / 2 = finrank E V / 2 - finrank E U by omega,
    show finrank E C % 2 = finrank E V % 2 by omega] at h
  rw [← h, ← Nat.card_congr (H.isotropicEquivOfSupEq hUC hC _),
    Nat.add_sub_cancel' (by omega)]

end FiniteField

end TauCeti.SignedHermitianSpace
