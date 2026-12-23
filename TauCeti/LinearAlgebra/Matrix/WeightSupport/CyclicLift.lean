/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LocalRing.Basic
public import TauCeti.LinearAlgebra.Matrix.WeightSupport.Submodule
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.RingTheory.LocalRing.RingHom.Basic
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Localization.FractionRing
import TauCeti.Algebra.Ring.SquareZero
import TauCeti.Data.Matrix.DotProduct
import TauCeti.Data.ZMod.FinEquiv
import TauCeti.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.LinearAlgebra.Matrix.Rank.Idempotent
import TauCeti.LinearAlgebra.Matrix.WeightedShift

/-!
# Lifting cyclic matrices to local domains

Let `r ≥ 1` and let `J` be a finite index set with a degree `d : J → ℤ/r`. A square matrix `T` of
weight one for `d` (`Matrix.weightSubmodule`) is a cyclic family of linear maps
`V_0 → V_1 → ⋯ → V_{r-1} → V_0`, where `V_i` has the basis `d⁻¹(i)`; the condition `T ^ r = π`
says that every composite once around the cycle is multiplication by `π`.

Let `A` be a commutative ring, `π ∈ A`, and `k` a field over `A`. Suppose that the fibres of `d`
have the same cardinality and that `T` is a matrix of weight one over `k` with `T ^ r = π`. This
file proves that for every prime `𝔮` of `A` contained in the kernel of `A → k` there are a local
domain `R` over `A`, in which the kernel of `A → R` is `𝔮`, a surjection `R → k` and a matrix of
weight one over `R` that lifts `T` and whose `r`th power is still `π`
(`Matrix.exists_isLocalRing_map_eq_of_pow_eq_smul_one`). In other words, the scheme of such
matrices is generalizing over `Spec A`.

## The proof

If `T ^ (r - 1) ≠ 0`, then `T` is conjugate, by a matrix of weight zero, to the direct sum of a
weighted cyclic shift of size `r` and of a matrix `S` of weight one for a degree with smaller
fibres. The shift lifts, since its only entries are `0`, `1` and `π`, and `S` lifts by induction.
A matrix of weight zero that is invertible over `k` lifts to an invertible matrix of weight zero
over the local ring `R`, so `T` lifts.

If `T ^ (r - 1) = 0`, then `π = 0` in `k`. Let `l + 1 < r` be the exponent of nilpotency of `T`.
We construct a rank-one matrix `E` of weight one with `(T + x E) ^ r = 0` and
`(T + x E) ^ (l + 1) ≠ 0` over the polynomial ring `k[x]`. By induction on `r - l`, the matrix
`T + x E` over `k(x)` lifts to a domain over `A`, and the elements of this domain whose image in
`k(x)` lies in `k[x]` form a domain over which `T` lifts.

The matrix `E` is `v φ` for a vector `v` of degree `j + 1` and a linear form `φ` on the vectors of
degree `j`. It joins the end of a chain of nonzero vectors `w, T w, …` to the beginning of a chain
`v, T v, …`. The powers of `T + x E` are computed by
`TauCeti.add_pow_eq_pow_add_sum_of_mul_pow_mul_eq_zero`, because `E T ^ s E = 0` for `s + 1 < r`
for reasons of degree. The equality of the cardinalities of the fibres enters here: it gives, from
a vector of degree `j` that is killed by `T`, a linear form of degree `j + 1` that vanishes on the
image of `T`.

## Main results

* `Matrix.exists_isLocalRing_map_eq_of_pow_eq_smul_one`: the lifting theorem.
-/

public section

open Polynomial

universe u v

namespace Matrix

/-- If the `n`th power of `T` is a scalar, then a conjugate of `T` has the same `n`th power. -/
private theorem conj_pow_eq_smul_one {R J : Type*} [CommRing R] [Fintype J] [DecidableEq J]
    {P T : Matrix J J R} (hP : IsUnit P.det) {n : ℕ} {c : R} (h : T ^ n = c • 1) :
    (P * T * P⁻¹) ^ n = c • 1 := by
  obtain ⟨u, rfl⟩ := (isUnit_iff_isUnit_det P).2 hP
  rw [← coe_units_inv, Units.conj_pow, h, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
    Units.mul_inv]

/-! ### Splitting off a full cycle -/

section Split

variable {k : Type*} [Field k] {J : Type v} [Fintype J] [DecidableEq J] {r : ℕ} {d : J → ZMod r}
  {T : Matrix J J k}

private theorem pow_mem_weightSubmodule (hT : T ∈ weightSubmodule k d 1) (n : ℕ) :
    T ^ n ∈ weightSubmodule k d n := by
  simpa using SetLike.pow_mem_graded n hT

/-- If `T ^ r = c`, then `T` acts on the vectors `x, T x, …, T ^ (r - 1) x`, where `x` is a basis
vector, as the weighted shift. -/
private theorem mul_of_pow_apply [NeZero r] {c : k} (hTr : T ^ r = c • 1) (x : J) :
    (T * of fun z (s : Fin r) ↦ (T ^ (s : ℕ)) z x) =
      (of fun z (s : Fin r) ↦ (T ^ (s : ℕ)) z x) * weightedShift r c := by
  ext z s
  have h1 : (T * of fun z (s : Fin r) ↦ (T ^ (s : ℕ)) z x) z s = (T ^ (s + 1 : ℕ)) z x := by
    simp only [pow_succ', Matrix.mul_apply, of_apply]
  simp only [h1, Matrix.mul_apply (M := of _) (N := weightedShift r c), of_apply,
    weightedShift_apply]
  rcases Nat.lt_or_eq_of_le (show (s : ℕ) + 1 ≤ r from s.isLt) with hs | hs
  · rw [Finset.sum_eq_single ⟨s + 1, hs⟩ (fun t _ ht ↦ ?_) (by simp)]
    · simp
    · simp [show (t : ℕ) ≠ s + 1 from fun h ↦ ht (Fin.ext h), hs.ne]
  · rw [Finset.sum_eq_single 0 (fun t _ ht ↦ ?_) (by simp)]
    · rw [hs, hTr]
      simp [mul_comm, (NeZero.ne r).symm]
    · simp [show (t : ℕ) ≠ s + 1 by lia, ht]

/-- If `T ^ r = c`, then `T` acts on the linear forms `y T ^ (r - 1), …, y T, y`, where `y` is a
coordinate form, as the weighted shift. -/
private theorem of_pow_apply_mul [NeZero r] {c : k} (hTr : T ^ r = c • 1) (y : J) :
    (of fun (s : Fin r) z ↦ (T ^ (r - 1 - s : ℕ)) y z) * T =
      weightedShift r c * of fun (s : Fin r) z ↦ (T ^ (r - 1 - s : ℕ)) y z := by
  ext s z
  have h1 : ((of fun (s : Fin r) z ↦ (T ^ (r - 1 - s : ℕ)) y z) * T) s z =
      (T ^ (r - s : ℕ)) y z := by
    rw [show r - (s : ℕ) = r - 1 - s + 1 by lia, pow_succ]
    simp only [Matrix.mul_apply, of_apply]
  simp only [h1, Matrix.mul_apply (M := weightedShift r c), of_apply, weightedShift_apply]
  rcases Nat.eq_zero_or_pos (s : ℕ) with hs | hs
  · rw [Finset.sum_eq_single ⟨r - 1, by lia⟩ (fun t _ ht ↦ ?_) (by simp)]
    · simp [hs, hTr, Nat.sub_add_cancel (NeZero.one_le : 1 ≤ r), (NeZero.ne r).symm]
    · have : (t : ℕ) + 1 ≠ r := fun h ↦ ht (Fin.ext (by simp; lia))
      simp [hs, this]
  · rw [Finset.sum_eq_single ⟨s - 1, by lia⟩ (fun t _ ht ↦ ?_) (by simp)]
    · simp [Nat.sub_add_cancel hs, show r - 1 - (s - 1 : ℕ) = r - s by lia]
    · simp [show (s : ℕ) ≠ t + 1 from fun h ↦ ht (Fin.ext (by simp [h])), hs.ne']

/-- If `T ^ r = c` and `T ^ (r - 1) ≠ 0`, there are homogeneous vectors `V` and linear forms `Ψ`,
dual to each other, on which `T` acts as the weighted shift. -/
private theorem exists_cycle [NeZero r] (hT : T ∈ weightSubmodule k d 1) {c : k}
    (hTr : T ^ r = c • 1) (h : T ^ (r - 1) ≠ 0) :
    ∃ (j : ZMod r) (V : Matrix J (Fin r) k) (Ψ : Matrix (Fin r) J k),
      (∀ z (s : Fin r), d z ≠ j + (s : ℕ) → V z s = 0) ∧
      (∀ (s : Fin r) z, d z ≠ j + (s : ℕ) → Ψ s z = 0) ∧
      Ψ * V = 1 ∧ T * V = V * weightedShift r c ∧ Ψ * T = weightedShift r c * Ψ := by
  obtain ⟨y, x, hyx⟩ : ∃ y x, (T ^ (r - 1)) y x ≠ 0 := by
    by_contra! h'
    exact h (Matrix.ext h')
  have hTn := pow_mem_weightSubmodule hT
  have hdxy : d y - d x = ((r - 1 : ℕ) : ZMod r) :=
    not_imp_comm.1 (mem_weightSubmodule.1 (hTn _) y x) hyx
  refine ⟨d x, of fun z s ↦ (T ^ (s : ℕ)) z x,
    ((T ^ (r - 1)) y x)⁻¹ • of fun (s : Fin r) z ↦ (T ^ (r - 1 - s : ℕ)) y z, fun z s hz ↦ ?_,
    fun s z hz ↦ ?_, ?_, mul_of_pow_apply hTr x, ?_⟩
  · exact mem_weightSubmodule.1 (hTn _) z x fun h ↦ hz (by rw [← h, add_sub_cancel])
  · refine mul_eq_zero_of_right _ (mem_weightSubmodule.1 (hTn _) y z fun h ↦ hz ?_)
    have h5 : ((r - 1 - s : ℕ) : ZMod r) + (s : ℕ) = ((r - 1 : ℕ) : ZMod r) := by
      rw [← Nat.cast_add, Nat.sub_add_cancel (by lia)]
    linear_combination hdxy - h - h5
  · ext s t
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, of_apply, mul_assoc,
      ← Finset.mul_sum]
    simp only [← Matrix.mul_apply, ← pow_add, Matrix.one_apply]
    split_ifs with hst
    · rw [hst, Nat.sub_add_cancel (by lia), inv_mul_cancel₀ hyx]
    · refine mul_eq_zero_of_right _ (mem_weightSubmodule.1 (hTn _) y x fun h' ↦ hst ?_)
      rw [hdxy, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by lia)] at h'
      rw [Fin.ext_iff]
      rcases lt_or_ge (r - 1 - s + t : ℕ) r with hlt | hge
      · rw [Nat.mod_eq_of_lt hlt] at h'
        lia
      · rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by lia)] at h'
        lia
  · rw [Matrix.smul_mul, Matrix.mul_smul, of_pow_apply_mul hTr]

/-- Homogeneous vectors `V` with dual linear forms `Ψ` can be completed by homogeneous vectors `U`
and linear forms `Φ` to a basis and its dual basis. -/
private theorem exists_complement {ι : Type*} [Fintype ι] [DecidableEq ι] {d₀ : ι → ZMod r}
    {V : Matrix J ι k} {Ψ : Matrix ι J k} (hV : ∀ z s, d z ≠ d₀ s → V z s = 0)
    (hΨ : ∀ s z, d z ≠ d₀ s → Ψ s z = 0) (hΨV : Ψ * V = 1) :
    ∃ (κ : Type v) (_ : Fintype κ) (_ : DecidableEq κ) (d₁ : κ → ZMod r) (U : Matrix J κ k)
      (Φ : Matrix κ J k), (∀ z w, d z ≠ d₁ w → U z w = 0) ∧ Ψ * U = 0 ∧ Φ * V = 0 ∧ Φ * U = 1 ∧
        V * Ψ + U * Φ = 1 := by
  -- the projection `Q = 1 - V Ψ` along the span of `V` is homogeneous
  let Q : Matrix J J k := 1 - V * Ψ
  have hQ : Q ∈ weightSubmodule k d 0 := by
    refine sub_mem (SetLike.one_mem_graded _) (mem_weightSubmodule.2 fun a b hab ↦ ?_)
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    by_cases ha : d a = d₀ s
    · rw [hΨ s b fun hb ↦ hab (by rw [ha, hb, sub_self]), mul_zero]
    · rw [hV a s ha, zero_mul]
  have hΨQ : Ψ * Q = 0 := by
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, hΨV, Matrix.mul_one, Matrix.one_mul, sub_self]
  have hQV : Q * V = 0 := by
    rw [Matrix.sub_mul, Matrix.mul_assoc, hΨV, Matrix.mul_one, Matrix.one_mul, sub_self]
  have hQQ : IsIdempotentElem Q := by
    rw [IsIdempotentElem]
    nth_rw 1 [show Q = 1 - V * Ψ from rfl]
    rw [Matrix.sub_mul, Matrix.mul_assoc, hΨQ, Matrix.mul_zero, Matrix.one_mul, sub_zero]
  obtain ⟨κ, _, _, a, Φ, hUΦ, hΦU⟩ := exists_submatrix_mul_eq_of_isIdempotentElem hQQ
  have hUQ : Q.submatrix id a = Q * Q.submatrix id a := by
    rw [← congrArg (· * Q.submatrix id a) hUΦ, Matrix.mul_assoc, hΦU, Matrix.mul_one]
  have hΦQ : Φ = Φ * Q := by rw [← hUΦ, ← Matrix.mul_assoc, hΦU, Matrix.one_mul]
  refine ⟨κ, inferInstance, inferInstance, d ∘ a, Q.submatrix id a, Φ, fun z w hz ↦
    mem_weightSubmodule.1 hQ z (a w) fun h ↦ hz (sub_eq_zero.1 h), ?_, ?_, hΦU, ?_⟩
  · rw [hUQ, ← Matrix.mul_assoc, hΨQ, Matrix.zero_mul]
  · rw [hΦQ, Matrix.mul_assoc, hQV, Matrix.mul_zero]
  · rw [hUΦ, add_sub_cancel]

omit [DecidableEq J] in
/-- If `T` acts on the vectors `V` and on the dual linear forms `Ψ` by the matrix `W`, then in the
coordinates given by the vectors `V`, `U` and the linear forms `Ψ`, `Φ` it is block diagonal. -/
private theorem fromRows_mul_mul_fromCols {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    {V : Matrix J ι k} {U : Matrix J κ k} {Ψ : Matrix ι J k} {Φ : Matrix κ J k} {W : Matrix ι ι k}
    (hΨV : Ψ * V = 1) (hΨU : Ψ * U = 0) (hΦV : Φ * V = 0) (hTV : T * V = V * W)
    (hΨT : Ψ * T = W * Ψ) : fromRows Ψ Φ * T * fromCols V U = fromBlocks W 0 0 (Φ * T * U) := by
  have h1 : Ψ * T * U = 0 := by rw [hΨT, Matrix.mul_assoc, hΨU, Matrix.mul_zero]
  have h2 : Φ * T * V = 0 := by
    rw [Matrix.mul_assoc, hTV, ← Matrix.mul_assoc, hΦV, Matrix.zero_mul]
  rw [fromRows_mul, fromRows_mul_fromCols, h1, h2, Matrix.mul_assoc Ψ, hTV, ← Matrix.mul_assoc,
    hΨV, Matrix.one_mul]

/-- If `T ^ r = c` and `T ^ (r - 1) ≠ 0`, then `T` is conjugate, by a matrix of weight zero, to the
direct sum of the weighted shift of size `r` and of a matrix `S` of weight one. -/
private theorem exists_split [NeZero r] (hT : T ∈ weightSubmodule k d 1) {c : k}
    (hTr : T ^ r = c • 1) (h : T ^ (r - 1) ≠ 0) :
    ∃ (κ : Type v) (_ : Fintype κ) (_ : DecidableEq κ) (j : ZMod r) (d' : κ → ZMod r)
      (S : Matrix κ κ k) (e : Fin r ⊕ κ ≃ J) (P : Matrix J J k),
      (∀ z, d (e z) = Sum.elim (fun s : Fin r ↦ j + (s : ℕ)) d' z) ∧
      S ∈ weightSubmodule k d' 1 ∧ S ^ r = c • 1 ∧ IsUnit P.det ∧ P ∈ weightSubmodule k d 0 ∧
      T = P * (fromBlocks (weightedShift r c) 0 0 S).reindex e e * P⁻¹ := by
  obtain ⟨j, V, Ψ, hV, hΨ, hΨV, hTV, hΨT⟩ := exists_cycle hT hTr h
  obtain ⟨κ, _, _, d', U, Φ, hU, hΨU, hΦV, hΦU, hVU⟩ := exists_complement hV hΨ hΨV
  -- the change of coordinates
  let B : Matrix J (Fin r ⊕ κ) k := fromCols V U
  let C : Matrix (Fin r ⊕ κ) J k := fromRows Ψ Φ
  have hCB : C * B = 1 := by
    rw [fromRows_mul_fromCols, hΨV, hΨU, hΦV, hΦU, fromBlocks_one]
  have hBC : B * C = 1 := by rw [fromCols_mul_fromRows, hVU]
  have hB (z i) (hz : d z ≠ Sum.elim (fun s : Fin r ↦ j + (s : ℕ)) d' i) : B z i = 0 := by
    rcases i with s | w
    · exact hV z s hz
    · exact hU z w hz
  obtain ⟨e, he⟩ := exists_equiv_forall_ne_zero_of_mul_eq_one hBC hCB
  replace he (i) : d (e i) = Sum.elim (fun s : Fin r ↦ j + (s : ℕ)) d' i :=
    not_imp_comm.1 (hB _ i) (he i)
  let P : Matrix J J k := B.submatrix id e.symm
  have hPi : P * C.submatrix e.symm id = 1 := by
    rw [submatrix_mul_equiv, hBC, submatrix_id_id]
  have hPu : IsUnit P.det := isUnit_det_of_right_inverse hPi
  have hPd : P ∈ weightSubmodule k d 0 := mem_weightSubmodule.2 fun z w hzw ↦
    hB _ _ fun h ↦ hzw (by rw [← sub_eq_zero.2 h, ← he, e.apply_symm_apply, id])
  -- the matrix of `T` in the new coordinates
  let S : Matrix κ κ k := Φ * T * U
  have hblock : C * T * B = fromBlocks (weightedShift r c) 0 0 S :=
    fromRows_mul_mul_fromCols hΨV hΨU hΦV hTV hΨT
  have hS : (fromBlocks (weightedShift r c) 0 0 S).reindex e e = P⁻¹ * T * P := by
    rw [inv_eq_right_inv hPi, ← hblock]
    simp only [P, reindex_apply]
    ext
    simp [Matrix.mul_apply]
  refine ⟨κ, inferInstance, inferInstance, j, d', S, e, P, he, ?_, ?_, hPu, hPd, ?_⟩
  · have hSd : P⁻¹ * T * P ∈ weightSubmodule k d 1 := by
      simpa using SetLike.mul_mem_graded
        (SetLike.mul_mem_graded (inv_mem_weightSubmodule_zero hPd) hT) hPd
    refine mem_weightSubmodule.2 fun z w hzw ↦ ?_
    have h1 := mem_weightSubmodule.1 hSd (e (.inr z)) (e (.inr w))
      (by simpa only [he, Sum.elim_inr] using hzw)
    rw [← hS] at h1
    simpa only [reindex_apply, submatrix_apply, e.symm_apply_apply, fromBlocks_apply₂₂] using h1
  · have h1 : fromBlocks (weightedShift r c) 0 0 S ^ r = c • 1 :=
      (reindexAlgEquiv k k e).injective <| by
        rw [map_smul, map_one, map_pow, coe_reindexAlgEquiv, hS]
        simpa only [nonsing_inv_nonsing_inv P hPu] using
          conj_pow_eq_smul_one (isUnit_nonsing_inv_det P hPu) hTr
    rw [fromBlocks_diagonal_pow] at h1
    simpa [← fromBlocks_one, fromBlocks_smul] using congrArg toBlocks₂₂ h1
  · rw [hS, Matrix.mul_assoc P⁻¹, mul_nonsing_inv_cancel_left _ _ hPu,
      mul_nonsing_inv_cancel_right _ _ hPu]

end Split

/-! ### Deforming a nilpotent matrix -/

section Deform

variable {k : Type*} [Field k] {r : ℕ} {J : Type*} [Fintype J] [DecidableEq J] {d : J → ZMod r}
  {T : Matrix J J k}

omit [Fintype J] in
private theorem indicator_single (x : J) (a : k) :
    (d ⁻¹' {d x}).indicator (Pi.single x a) = Pi.single x a :=
  Set.indicator_eq_self.2 (Pi.support_single_subset.trans (by simp))

/-- If `T` has weight one, then `φ T ^ s z = 0` for a linear form `φ` of degree `i` and a vector `z`
of degree `j`, unless `i = s + j`. -/
private theorem dotProduct_pow_mulVec_eq_zero (hT : T ∈ weightSubmodule k d 1) {i j : ZMod r}
    {φ z : J → k} (hφ : (d ⁻¹' {i}).indicator φ = φ) (hz : (d ⁻¹' {j}).indicator z = z) {s : ℕ}
    (h : i ≠ s + j) : φ ⬝ᵥ (T ^ s *ᵥ z) = 0 := by
  rw [← hz, mulVec_indicator_of_mem_weightSubmodule (pow_mem_weightSubmodule hT s), ← hφ]
  rw [indicator_dotProduct, Set.indicator_indicator, ← Set.preimage_inter,
    Set.singleton_inter_eq_empty.2 h, Set.preimage_empty, Set.indicator_empty', dotProduct_zero]

/-- The powers of the deformation `T + x E` of `T`, when `E T ^ s E = 0` for `s + 1 < r`. -/
private theorem deformation_pow {E : Matrix J J k} (hE : ∀ s, s + 1 < r → E * T ^ s * E = 0)
    {n : ℕ} (hn : n ≤ r) :
    (C.mapMatrix T + (X : k[X]) • C.mapMatrix E) ^ n = C.mapMatrix (T ^ n) +
      (X : k[X]) • C.mapMatrix (∑ s ∈ Finset.range n, T ^ (n - 1 - s) * E * T ^ s) := by
  have h (s : ℕ) (hs : s + 1 < n) :
      (X : k[X]) • C.mapMatrix E * C.mapMatrix T ^ s * (X : k[X]) • C.mapMatrix E = 0 := by
    rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, ← map_pow, ← map_mul, ← map_mul,
      hE s (by lia), map_zero, smul_zero, smul_zero]
  rw [TauCeti.add_pow_eq_pow_add_sum_of_mul_pow_mul_eq_zero h, map_pow, map_sum, Finset.smul_sum]
  simp only [Matrix.mul_smul, Matrix.smul_mul, map_mul, map_pow]

/-- The deformation of `T` by the rank-one matrix `z φ` of weight one, where `z` has degree `j + 1`
and `φ` is a linear form of degree `j`. Its `r`th power vanishes if `T ^ a z = 0` and
`φ T ^ b = 0` with `a + b ≤ r`, and its power `t + m + 1` does not vanish if `T ^ m z ≠ 0` and
`φ T ^ t w ≠ 0` for some homogeneous `w`. -/
private theorem exists_deformation (hT : T ∈ weightSubmodule k d 1) (hTr : T ^ r = 0)
    {j : ZMod r} {z φ w : J → k} (hz : (d ⁻¹' {j + 1}).indicator z = z)
    (hφ : (d ⁻¹' {j}).indicator φ = φ) {a b t m : ℕ} (ha : T ^ a *ᵥ z = 0) (hb : φ ᵥ* T ^ b = 0)
    (hab : a + b ≤ r) (hw : (d ⁻¹' {j - t}).indicator w = w) (ht : φ ⬝ᵥ (T ^ t *ᵥ w) ≠ 0)
    (hm : T ^ m *ᵥ z ≠ 0) (hn : t + m + 1 < r) (hTn : T ^ (t + m + 1) = 0) :
    ∃ M : Matrix J J k[X], M ∈ weightSubmodule k[X] d 1 ∧ M ^ r = 0 ∧ M.map (eval 0) = T ∧
      M ^ (t + m + 1) ≠ 0 := by
  let E : Matrix J J k := vecMulVec z φ
  have hE : E ∈ weightSubmodule k d 1 := mem_weightSubmodule.2 fun x y hxy ↦ by
    refine (vecMulVec_apply z φ x y).trans ?_
    rw [← hz, ← hφ]
    by_cases hx : d x = j + 1
    · rw [Set.indicator_of_notMem (s := d ⁻¹' {j}) fun hy ↦ hxy ?_, mul_zero]
      rw [hx, show d y = j from hy, add_sub_cancel_left]
    · rw [Set.indicator_of_notMem (s := d ⁻¹' {j + 1}) hx, zero_mul]
  -- composites through `E` twice vanish for reasons of degree
  have hEE (s : ℕ) (hs : s + 1 < r) : E * T ^ s * E = 0 := by
    have h0 : φ ⬝ᵥ (T ^ s *ᵥ z) = 0 := by
      refine dotProduct_pow_mulVec_eq_zero hT hφ hz fun h ↦ ?_
      have h1 : ((s + 1 : ℕ) : ZMod r) = 0 := by push_cast; linear_combination -h
      exact absurd (Nat.le_of_dvd s.succ_pos ((ZMod.natCast_eq_zero_iff _ _).1 h1)) (by lia)
    rw [Matrix.mul_assoc, mul_vecMulVec, vecMulVec_mul_vecMulVec, h0, zero_smul, vecMulVec_zero]
  refine ⟨C.mapMatrix T + (X : k[X]) • C.mapMatrix E,
    add_mem (map_mem_weightSubmodule hT _)
      (Submodule.smul_mem _ _ (map_mem_weightSubmodule hE _)), ?_, ?_, fun h ↦ ?_⟩
  · rw [deformation_pow hEE le_rfl, hTr, Finset.sum_eq_zero fun s hs ↦ ?_]
    · simp
    · simp only [E, mul_vecMulVec, vecMulVec_mul]
      rcases le_or_gt a (r - 1 - s) with h | h
      · rw [← Nat.sub_add_cancel h, pow_add, ← mulVec_mulVec, ha, mulVec_zero, zero_vecMulVec]
      · rw [← Nat.add_sub_cancel' (show b ≤ s by grind), pow_add, ← vecMul_vecMul, hb,
          zero_vecMul, vecMulVec_zero]
  · ext x y
    simp
  · -- apply the coefficient of `x` in the power `t + m + 1` to `w`
    rw [deformation_pow hEE hn.le, hTn, map_zero, zero_add] at h
    have h0 : ∑ s ∈ Finset.range (t + m + 1), T ^ (t + m + 1 - 1 - s) * E * T ^ s = 0 :=
      Matrix.map_injective (C_injective (R := k)) <|
        ((smul_eq_zero.1 h).resolve_left X_ne_zero).trans (map_zero C.mapMatrix).symm
    have h1 := congrArg (· *ᵥ w) h0
    simp only [sum_mulVec, zero_mulVec] at h1
    rw [Finset.sum_eq_single_of_mem t (by simp)] at h1
    · rw [show t + m + 1 - 1 - t = m by lia, ← mulVec_mulVec, ← mulVec_mulVec,
        vecMulVec_mulVec] at h1
      simp only [op_smul_eq_smul, mulVec_smul] at h1
      exact smul_ne_zero ht hm h1
    · intro s hs hst
      have h2 : φ ⬝ᵥ (T ^ s *ᵥ w) = 0 := by
        refine dotProduct_pow_mulVec_eq_zero hT hφ hw fun h ↦ hst ?_
        have h1 : ((s : ℕ) : ZMod r) = (t : ℕ) := by linear_combination -h
        rw [ZMod.natCast_eq_natCast_iff'] at h1
        rwa [Nat.mod_eq_of_lt (by grind), Nat.mod_eq_of_lt (by lia)] at h1
      rw [← mulVec_mulVec, ← mulVec_mulVec, vecMulVec_mulVec, h2]
      simp

omit [DecidableEq J] in
/-- A sum of terms supported in degree `i` is the sum over the indices of degree `i`. -/
private theorem sum_degree {i : ZMod r} {f : J → k} (hf : ∀ x, d x ≠ i → f x = 0) :
    ∑ x : {x // d x = i}, f x = ∑ x, f x :=
  (Finset.sum_subtype (Finset.univ.filter (d · = i)) (by simp) f).symm.trans
    (Finset.sum_filter_of_ne fun x _ hx ↦ not_imp_comm.1 (hf x) hx)

omit [DecidableEq J] in
/-- If the degrees `i` and `i + 1` have the same dimension and `T` kills a nonzero vector of degree
`i`, then some nonzero linear form of degree `i + 1` vanishes on the image of `T`. -/
private theorem exists_vecMul_eq_zero (hT : T ∈ weightSubmodule k d 1) {i : ZMod r}
    (hd : Fintype.card {x // d x = i} = Fintype.card {x // d x = i + 1}) {u : J → k}
    (hu : (d ⁻¹' {i}).indicator u = u) (hu0 : u ≠ 0) (hTu : T *ᵥ u = 0) :
    ∃ φ : J → k, φ ≠ 0 ∧ (d ⁻¹' {i + 1}).indicator φ = φ ∧ φ ᵥ* T = 0 := by
  classical
  replace hu (x) (hx : d x ≠ i) : u x = 0 := by rw [← hu, Set.indicator_of_notMem hx]
  let e := Fintype.equivOfCardEq hd.symm
  let N : Matrix {x // d x = i + 1} {x // d x = i + 1} k := T.submatrix (↑) fun x ↦ (e x : J)
  have hN : N.det = 0 := by
    refine exists_mulVec_eq_zero_iff.1 ⟨fun x ↦ u (e x), fun h ↦ hu0 ?_, ?_⟩
    · ext x
      by_cases hx : d x = i
      · simpa using congr_fun h (e.symm ⟨x, hx⟩)
      · exact hu x hx
    · ext x
      refine Eq.trans ?_ (congr_fun hTu x)
      simp only [mulVec, dotProduct, N, submatrix_apply]
      rw [e.sum_comp fun y : {x // d x = i} ↦ T x y * u y]
      refine (sum_degree (f := fun y ↦ T x y * u y) fun y hy ↦ by rw [hu y hy, mul_zero])
  obtain ⟨φ, hφ, hφN⟩ := exists_vecMul_eq_zero_iff.2 hN
  refine ⟨fun x ↦ if h : d x = i + 1 then φ ⟨x, h⟩ else 0, fun h ↦ hφ ?_,
    Set.indicator_eq_self.2 fun x hx ↦ ?_, ?_⟩
  · ext x
    simpa [x.property] using congr_fun h x
  · by_contra h
    exact hx (dite_eq_right h)
  · ext y
    rw [Pi.zero_apply]
    by_cases hy : d y = i
    · refine Eq.trans ?_ (congr_fun hφN (e.symm ⟨y, hy⟩))
      simp only [vecMul, dotProduct, N, submatrix_apply, e.apply_symm_apply]
      rw [← sum_degree (d := d) (i := i + 1) fun x hx ↦ by rw [dite_eq_right hx, zero_mul]]
      exact Finset.sum_congr rfl fun x _ ↦ by rw [dite_eq_left x.property]
    · refine Finset.sum_eq_zero fun x _ ↦ ?_
      beta_reduce
      split_ifs with hx
      · rw [mem_weightSubmodule.1 hT x y fun h ↦ hy ?_, mul_zero]
        rw [hx, sub_eq_iff_eq_add'] at h
        exact (add_right_cancel h).symm
      · rw [zero_mul]

/-- First case of the deformation: some vector `w` outside the kernel of `φ₁` is killed by
`T ^ (r - (l + 1))`. Its chain is attached to the end of the longest chain of `T`. -/
private theorem exists_deformation_of_mulVec_eq_zero (hT : T ∈ weightSubmodule k d 1) {l : ℕ}
    (hl : l + 1 < r) (hTl : T ^ (l + 1) = 0) {x y : J} (hyx : (T ^ l) y x ≠ 0) {φ₁ w : J → k}
    (hφ₁ : (d ⁻¹' {d y + 1}).indicator φ₁ = φ₁) (hw : φ₁ ⬝ᵥ w ≠ 0)
    (hTw : T ^ (r - (l + 1)) *ᵥ w = 0) :
    ∃ M : Matrix J J k[X], M ∈ weightSubmodule k[X] d 1 ∧ M ^ r = 0 ∧ M.map (eval 0) = T ∧
      M ^ (l + 1) ≠ 0 := by
  have hTn := pow_mem_weightSubmodule hT
  have hdx : d y - l = d x := by
    rw [← not_imp_comm.1 (mem_weightSubmodule.1 (hTn l) y x) hyx, sub_sub_cancel]
  refine exists_deformation hT (pow_eq_zero_of_le hl.le hTl) (j := d y)
    (z := (d ⁻¹' {d y + 1}).indicator w) (φ := Pi.single y 1) (w := Pi.single x 1)
    (a := r - (l + 1)) (b := l + 1) (t := l) (m := 0) ?_ (indicator_single y 1) ?_
    (by rw [hTl, vecMul_zero]) (by lia) (by rw [hdx, indicator_single]) (by simpa using hyx)
    (fun h ↦ hw ?_) hl hTl
  · rw [Set.indicator_indicator, Set.inter_self]
  · rw [mulVec_indicator_of_mem_weightSubmodule (hTn _), hTw, Set.indicator_zero']
  · rw [pow_zero, one_mulVec] at h
    rw [← hφ₁, indicator_dotProduct, h, dotProduct_zero]

/-- Second case of the deformation: no vector outside the kernel of `φ₁` is killed by
`T ^ (r - (l + 1))`. The chain of such a vector `z` is attached to the beginning of the longest
chain of `T`. -/
private theorem exists_deformation_of_mulVec_ne_zero (hT : T ∈ weightSubmodule k d 1) {l : ℕ}
    (hl : l + 1 < r) (hTl : T ^ (l + 1) = 0) {x y : J} (hyx : (T ^ l) y x ≠ 0) {φ₁ : J → k}
    (hφ₁0 : φ₁ ≠ 0) (hφ₁ : (d ⁻¹' {d y + 1}).indicator φ₁ = φ₁) (hφ₁T : φ₁ ᵥ* T = 0)
    (hw : ∀ w, φ₁ ⬝ᵥ w ≠ 0 → T ^ (r - (l + 1)) *ᵥ w ≠ 0) :
    ∃ M : Matrix J J k[X], M ∈ weightSubmodule k[X] d 1 ∧ M ^ r = 0 ∧ M.map (eval 0) = T ∧
      M ^ (l + 1) ≠ 0 := by
  have hTn := pow_mem_weightSubmodule hT
  obtain ⟨z, hz⟩ := Function.ne_iff.1 hφ₁0
  -- the last vector `T ^ t z` that is not in the image of `T ^ (t + 1)`
  obtain ⟨t, hrt⟩ : ∃ t, r - (l + 1) = t + 1 := ⟨r - (l + 1) - 1, by lia⟩
  have hmem : T ^ t *ᵥ Pi.single z 1 ∉ LinearMap.range (T ^ (t + 1)).mulVecLin := by
    rintro ⟨w', hw'⟩
    refine hw (Pi.single z 1 - T *ᵥ w') ?_ ?_
    · rw [dotProduct_sub, dotProduct_mulVec, hφ₁T, zero_dotProduct, sub_zero]
      simpa using hz
    · rw [mulVecLin_apply] at hw'
      rw [hrt, pow_succ', ← mulVec_mulVec, mulVec_sub, ← hw', mulVec_mulVec, ← pow_succ, sub_self,
        mulVec_zero]
  obtain ⟨f, hf, hfr⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hmem inferInstance
  obtain ⟨φ, rfl⟩ := (dotProductEquiv k J).surjective f
  have hφT : φ ᵥ* T ^ (t + 1) = 0 := dotProduct_eq_zero _ fun w ↦ by
    rw [← dotProduct_mulVec]
    exact (Submodule.eq_bot_iff _).1 hfr _ ⟨_, ⟨w, rfl⟩, rfl⟩
  have hdt : d z + t + 1 = d x := by
    have h1 : ((l + 1 + t + 1 : ℕ) : ZMod r) = 0 := by
      rw [show l + 1 + t + 1 = r by lia, ZMod.natCast_self]
    have h2 : d z = d y + 1 := by
      by_contra h
      exact hz (by rw [← hφ₁, Set.indicator_of_notMem h, Pi.zero_apply])
    push_cast at h1
    linear_combination h2 + not_imp_comm.1 (mem_weightSubmodule.1 (hTn l) y x) hyx + h1
  obtain ⟨M, hM, hMr, hM0, hMn⟩ := exists_deformation hT (pow_eq_zero_of_le hl.le hTl)
    (j := d z + t) (z := Pi.single x 1) (φ := (d ⁻¹' {d z + t}).indicator φ) (w := Pi.single z 1)
    (a := l + 1) (b := t + 1) (t := t) (m := l) (by rw [hdt, indicator_single])
    (by rw [Set.indicator_indicator, Set.inter_self]) (by rw [hTl, zero_mulVec])
    (by rw [indicator_vecMul_of_mem_weightSubmodule (hTn _), hφT, Set.indicator_zero']) (by lia)
    (by rw [add_sub_cancel_right, indicator_single])
    (by rwa [indicator_dotProduct, add_comm (d z),
      ← mulVec_indicator_of_mem_weightSubmodule (hTn t), indicator_single])
    (fun h ↦ hyx (by simpa using congr_fun h y)) (by lia) (pow_eq_zero_of_le (by lia) hTl)
  exact ⟨M, hM, hMr, hM0, fun h ↦ hMn (pow_eq_zero_of_le (by lia) h)⟩

/-- A nilpotent matrix of weight one with `T ^ (l + 1) = 0`, `l + 1 < r`, has a deformation over
`k[x]` of weight one whose `r`th power is zero, but whose power `l + 1` is not. -/
private theorem exists_deformation_of_pow_eq_zero
    (hd : ∀ i j, Fintype.card {x // d x = i} = Fintype.card {x // d x = j})
    (hT : T ∈ weightSubmodule k d 1) {l : ℕ} (hl : l + 1 < r) (hTl : T ^ (l + 1) = 0)
    (hTl' : T ^ l ≠ 0) :
    ∃ M : Matrix J J k[X], M ∈ weightSubmodule k[X] d 1 ∧ M ^ r = 0 ∧ M.map (eval 0) = T ∧
      M ^ (l + 1) ≠ 0 := by
  obtain ⟨y, x, hyx⟩ : ∃ y x, (T ^ l) y x ≠ 0 := by
    by_contra! h'
    exact hTl' (Matrix.ext h')
  have hTn := pow_mem_weightSubmodule hT l
  have hdx : l + d x = d y := by
    rw [← not_imp_comm.1 (mem_weightSubmodule.1 hTn y x) hyx, sub_add_cancel]
  -- a linear form `φ₁` in the degree after that of `T ^ l x` that vanishes on the image of `T`
  obtain ⟨φ₁, hφ₁0, hφ₁, hφ₁T⟩ := exists_vecMul_eq_zero hT (hd (d y) _)
    (u := T ^ l *ᵥ Pi.single x 1)
    (by rw [← hdx, ← mulVec_indicator_of_mem_weightSubmodule hTn, indicator_single])
    (fun h ↦ hyx (by simpa using congr_fun h y))
    (by rw [mulVec_mulVec, ← pow_succ', hTl, zero_mulVec])
  by_cases! hw : ∃ w, φ₁ ⬝ᵥ w ≠ 0 ∧ T ^ (r - (l + 1)) *ᵥ w = 0
  · obtain ⟨w, hw, hTw⟩ := hw
    exact exists_deformation_of_mulVec_eq_zero hT hl hTl hyx hφ₁ hw hTw
  · exact exists_deformation_of_mulVec_ne_zero hT hl hTl hyx hφ₁0 hφ₁ hφ₁T hw

end Deform

/-! ### Lifts to domains -/

section Lift

variable {A k : Type u} [CommRing A] [Field k] [Algebra A k] {J : Type*} [Fintype J] [DecidableEq J]

/-- The matrix `T` over `k`, of weight `β`, lifts to a matrix `T'` of weight `β` with `T' ^ n = π`
over a domain that is an `A`-algebra with kernel `𝔮` and surjects onto `k`. -/
private def HasLift {X : Type*} [AddGroup X] (π : A) (𝔮 : Ideal A) (d : J → X) (β : X) (n : ℕ)
    (T : Matrix J J k) : Prop :=
  ∃ (R : Type u) (_ : CommRing R) (_ : IsDomain R) (_ : Algebra A R) (f : R →ₐ[A] k)
    (T' : Matrix J J R), Function.Surjective f ∧ RingHom.ker (algebraMap A R) = 𝔮 ∧
      T' ∈ weightSubmodule R d β ∧ T' ^ n = algebraMap A R π • 1 ∧ T'.map f = T

variable {X : Type*} [AddGroup X] {π : A} {𝔮 : Ideal A} {d : J → X} {β : X} {n : ℕ}
  {T : Matrix J J k}

/-- The domain can be replaced by its localization at the kernel of the map to `k`. -/
private theorem HasLift.exists_isLocalRing (h : HasLift π 𝔮 d β n T) :
    ∃ (R : Type u) (_ : CommRing R) (_ : IsDomain R) (_ : IsLocalRing R) (_ : Algebra A R)
      (f : R →ₐ[A] k) (T' : Matrix J J R), Function.Surjective f ∧
      RingHom.ker (algebraMap A R) = 𝔮 ∧ T' ∈ weightSubmodule R d β ∧
      T' ^ n = algebraMap A R π • 1 ∧ T'.map f = T := by
  obtain ⟨R, _, _, _, f, T', hf, hker, hT', hpow, rfl⟩ := h
  let P : Ideal R := RingHom.ker (f : R →+* k)
  have hP : P.IsPrime := RingHom.ker_isPrime _
  let L := Localization.AtPrime P
  have hinj : Function.Injective (algebraMap R L) :=
    IsLocalization.injective L P.primeCompl_le_nonZeroDivisors
  let g : L →ₐ[A] k := IsLocalization.liftAlgHom (M := P.primeCompl) (f := f) fun y ↦
    isUnit_iff_ne_zero.2 fun h ↦ y.property (RingHom.mem_ker.2 h)
  have hg (x : R) : g (algebraMap R L x) = f x := by simp [g]
  refine ⟨L, _, IsLocalization.isDomain_localization P.primeCompl_le_nonZeroDivisors, inferInstance,
    inferInstance, g, T'.map (algebraMap R L), fun y ↦ ?_, ?_, map_mem_weightSubmodule hT' _, ?_,
    ?_⟩
  · obtain ⟨x, rfl⟩ := hf y
    exact ⟨_, hg x⟩
  · rw [← hker, IsScalarTower.algebraMap_eq A R L]
    exact RingHom.ker_comp_of_injective _ hinj
  · rw [← RingHom.mapMatrix_apply, ← map_pow, hpow, RingHom.mapMatrix_apply,
      Matrix.map_smul' _ _ _ (map_mul _), Matrix.map_one _ (map_zero _) (map_one _),
      ← IsScalarTower.algebraMap_apply A R L]
  · ext i j
    simp [hg]

/-- Lifts can be conjugated by invertible matrices of weight zero. -/
private theorem HasLift.conj (h : HasLift π 𝔮 d β n T) {P : Matrix J J k} (hP : IsUnit P.det)
    (hPd : P ∈ weightSubmodule k d 0) : HasLift π 𝔮 d β n (P * T * P⁻¹) := by
  obtain ⟨R, _, _, _, _, f, T', hf, hker, hT', hpow, rfl⟩ := h.exists_isLocalRing
  classical
  -- lift the entries of `P`, keeping its zero entries
  choose s hs using hf
  let Q : Matrix J J R := of fun i j ↦ if P i j = 0 then 0 else s (P i j)
  have hQ : Q.map f = P := by
    ext i j
    by_cases h : P i j = 0 <;> simp [Q, h, hs]
  have hQd : Q ∈ weightSubmodule R d 0 := mem_weightSubmodule.2 fun a b hab ↦ by
    simp [Q, mem_weightSubmodule.1 hPd a b hab]
  have hloc : IsLocalHom (f : R →+* k) :=
    .of_surjective _ fun x ↦ ⟨s x, hs x⟩
  have hQu : IsUnit Q.det := by
    refine isUnit_of_map_unit (f : R →+* k) _ ?_
    rw [RingHom.map_det, RingHom.mapMatrix_apply]
    exact hQ.symm ▸ hP
  have hQi : Q⁻¹.map f = P⁻¹ := by
    refine (inv_eq_right_inv ?_).symm
    rw [← hQ, ← Matrix.map_mul, mul_nonsing_inv _ hQu, Matrix.map_one _ (map_zero _) (map_one _)]
  refine ⟨R, _, inferInstance, _, f, Q * T' * Q⁻¹, fun x ↦ ⟨s x, hs x⟩, hker, ?_, ?_, ?_⟩
  · simpa using SetLike.mul_mem_graded (SetLike.mul_mem_graded hQd hT')
      (inv_mem_weightSubmodule_zero hQd)
  · exact conj_pow_eq_smul_one hQu hpow
  · rw [Matrix.map_mul, Matrix.map_mul, hQ, hQi]

/-- **Specialization.** If a matrix over `k[x]` lifts over `k(x)`, then its value at `x = 0` lifts
over `k`: restrict the lift to the elements whose image in `k(x)` lies in `k[x]`. -/
private theorem HasLift.of_eval {M : Matrix J J k[X]}
    (h : HasLift π 𝔮 d β n (M.map (algebraMap k[X] (FractionRing k[X])))) :
    HasLift π 𝔮 d β n (M.map (eval 0)) := by
  obtain ⟨R, _, _, _, f, T', hf, hker, hT', hpow, hfT⟩ := h
  let K := FractionRing k[X]
  let i : k[X] →ₐ[A] K := IsScalarTower.toAlgHom A k[X] K
  have hi : Function.Injective i := IsFractionRing.injective k[X] K
  let S : Subalgebra A R := i.range.comap f
  let e : i.range →ₐ[A] k := ((aeval (0 : k)).restrictScalars A).comp
    (AlgEquiv.ofInjective i hi).symm.toAlgHom
  let g : S →ₐ[A] k := e.comp ((f.comp S.val).codRestrict i.range fun x ↦ x.property)
  have hg (x : S) (p : k[X]) (hx : f x = i p) : g x = p.eval 0 := by
    have : (AlgEquiv.ofInjective i hi).symm ⟨f x, x.property⟩ = p := by
      rw [AlgEquiv.symm_apply_eq]
      exact Subtype.ext hx
    change aeval (0 : k) ((AlgEquiv.ofInjective i hi).symm ⟨f x, x.property⟩) = _
    rw [this, coe_aeval_eq_eval]
  have hmem (a b : J) : T' a b ∈ S := ⟨M a b, congr_fun₂ hfT.symm a b⟩
  let T₀ : Matrix J J S := of fun a b ↦ ⟨T' a b, hmem a b⟩
  have hS : Function.Injective S.val := Subtype.val_injective
  refine ⟨S, inferInstance, inferInstance, inferInstance, g, T₀, fun c ↦ ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨x, hx⟩ := hf (i (C c))
    exact ⟨⟨x, C c, hx.symm⟩, by rw [hg _ (C c) hx, eval_C]⟩
  · rw [← hker, ← S.val.comp_algebraMap]
    exact (RingHom.ker_comp_of_injective _ hS).symm
  · exact mem_weightSubmodule.2 fun a b hab ↦ Subtype.ext (mem_weightSubmodule.1 hT' a b hab)
  · refine Matrix.map_injective hS ?_
    change S.val.mapMatrix (T₀ ^ n) = S.val.mapMatrix (algebraMap A S π • 1)
    rw [map_pow, algebraMap_smul, map_smul, map_one, ← algebraMap_smul R π (1 : Matrix J J R)]
    exact hpow
  · ext a b
    exact hg _ _ (congr_fun₂ hfT a b)

/-- The empty matrix lifts to a polynomial ring over `A ⧸ 𝔮`. -/
private theorem HasLift.of_isEmpty [IsEmpty J] [𝔮.IsPrime] (h𝔮 : 𝔮 ≤ RingHom.ker (algebraMap A k)) :
    HasLift π 𝔮 d β n T := by
  let f₀ : A ⧸ 𝔮 →ₐ[A] k := Ideal.Quotient.liftₐ 𝔮 (Algebra.ofId A k) h𝔮
  let f : MvPolynomial k (A ⧸ 𝔮) →ₐ[A] k := MvPolynomial.aevalTower f₀ id
  refine ⟨MvPolynomial k (A ⧸ 𝔮), inferInstance, inferInstance, inferInstance, f, 0,
    fun x ↦ ⟨.X x, by simp [f]⟩, ?_, zero_mem _, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  rw [IsScalarTower.algebraMap_eq A (A ⧸ 𝔮)]
  exact (RingHom.ker_comp_of_injective _ (MvPolynomial.C_injective _ _)).trans 𝔮.mk_ker

/-- Lifts are compatible with bijections of the index sets that preserve the degree. -/
private theorem HasLift.reindex {J' : Type*} [Fintype J'] [DecidableEq J'] {d' : J' → X}
    (e : J ≃ J') (he : ∀ x, d' (e x) = d x) (h : HasLift π 𝔮 d β n T) :
    HasLift π 𝔮 d' β n (T.reindex e e) := by
  obtain ⟨R, _, _, _, f, T', hf, hker, hT', hpow, rfl⟩ := h
  refine ⟨R, _, inferInstance, _, f, T'.reindex e e, hf, hker, ?_, ?_, rfl⟩
  · refine mem_weightSubmodule.2 fun a b hab ↦ mem_weightSubmodule.1 hT' _ _ ?_
    rwa [← he, ← he, e.apply_symm_apply, e.apply_symm_apply]
  · rw [← coe_reindexAlgEquiv R R, ← map_pow, hpow, map_smul, map_one]

/-- The direct sum of the weighted shift with wrap entry `π` and a matrix that lifts has a lift. -/
private theorem HasLift.fromBlocks_weightedShift {π : A} {𝔮 : Ideal A} {r : ℕ} {d : J → ZMod r}
    {T : Matrix J J k} (j : ZMod r) (h : HasLift π 𝔮 d 1 r T) :
    HasLift π 𝔮 (Sum.elim (fun s : Fin r ↦ j + (s : ℕ)) d) 1 r
      (fromBlocks (weightedShift r (algebraMap A k π)) 0 0 T) := by
  obtain ⟨R, _, _, _, f, T', hf, hker, hT', hpow, rfl⟩ := h
  refine ⟨R, _, inferInstance, _, f, fromBlocks (weightedShift r (algebraMap A R π)) 0 0 T', hf,
    hker, mem_weightSubmodule.2 ?_, ?_, ?_⟩
  · rintro (a | a) (b | b) hab
    · exact mem_weightSubmodule.1 (weightedShift_mem_weightSubmodule _ j) a b hab
    · rfl
    · rfl
    · exact mem_weightSubmodule.1 hT' a b hab
  · rw [fromBlocks_diagonal_pow, weightedShift_pow_card, hpow, ← fromBlocks_one, fromBlocks_smul,
      smul_zero, smul_zero, scalar_apply, ← smul_one_eq_diagonal]
  · rw [fromBlocks_map, Matrix.map_zero _ (map_zero f), Matrix.map_zero _ (map_zero f)]
    congr 1
    ext a b
    simp only [map_apply, weightedShift_apply, apply_ite f, map_one, map_zero, f.commutes]

omit [DecidableEq J] in
/-- The fibres of the degree on the complement of a full cycle have one element less. -/
private theorem card_fiber_of_sum_equiv {κ : Type*} [Fintype κ] {r q : ℕ} [NeZero r]
    {d : J → ZMod r} (hd : ∀ i, Fintype.card {x // d x = i} = q + 1) {j : ZMod r}
    {d' : κ → ZMod r} (e : Fin r ⊕ κ ≃ J)
    (he : ∀ z, d (e z) = Sum.elim (fun s : Fin r ↦ j + (s : ℕ)) d' z) (i : ZMod r) :
    Fintype.card {x // d' x = i} = q := by
  have h1 : Fintype.card {s : Fin r // j + ((s : ℕ) : ZMod r) = i} = 1 := by
    rw [Fintype.card_congr (((ZMod.finEquiv r).toEquiv.trans (.addLeft j)).subtypeEquiv
      (q := (· = i)) fun s ↦ by simp [ZMod.finEquiv_apply]), Fintype.card_subtype_eq]
  have h2 := hd i
  rw [← Fintype.card_congr (e.subtypeEquiv (p := fun z ↦ d (e z) = i) fun _ ↦ Iff.rfl),
    Fintype.card_congr Equiv.subtypeSum, Fintype.card_sum] at h2
  simp only [he, Sum.elim_inl, Sum.elim_inr, h1] at h2
  lia

/-- Every matrix of degree one with `T ^ r = π` and fibres of cardinality `q` lifts. -/
private def LiftsAll (π : A) (𝔮 : Ideal A) (r q : ℕ) : Prop :=
  ∀ ⦃k : Type u⦄ [Field k] [Algebra A k], 𝔮 ≤ RingHom.ker (algebraMap A k) →
    ∀ ⦃J : Type v⦄ [Fintype J] [DecidableEq J] ⦃d : J → ZMod r⦄,
      (∀ i, Fintype.card {x // d x = i} = q) → ∀ ⦃T : Matrix J J k⦄, T ∈ weightSubmodule k d 1 →
        T ^ r = algebraMap A k π • 1 → HasLift π 𝔮 d 1 r T

/-- The inductive step: the claim for fibres of cardinality `q` implies the claim for fibres of
cardinality `q + 1`, by induction on `m` for the matrices with `T ^ (r - 1 - m) ≠ 0`. -/
private theorem hasLift_of_pow_ne_zero {k : Type u} [Field k] [Algebra A k] {J : Type v} [Fintype J]
    [DecidableEq J] {π : A} {𝔮 : Ideal A} {r q : ℕ} [NeZero r] (ih : LiftsAll.{u, v} π 𝔮 r q)
    (h𝔮 : 𝔮 ≤ RingHom.ker (algebraMap A k)) {d : J → ZMod r}
    (hd : ∀ i, Fintype.card {x // d x = i} = q + 1) {T : Matrix J J k}
    (hT : T ∈ weightSubmodule k d 1) (hTr : T ^ r = algebraMap A k π • 1) (m : ℕ)
    (h : T ^ (r - 1 - m) ≠ 0) : HasLift π 𝔮 d 1 r T := by
  induction m generalizing k with
  | zero =>
    obtain ⟨κ, _, _, j, d', S, e, P, he, hS, hSr, hPu, hPd, rfl⟩ := exists_split hT hTr h
    exact (((ih h𝔮 (card_fiber_of_sum_equiv hd e he) hS hSr).fromBlocks_weightedShift j).reindex e
      he).conj hPu hPd
  | succ m ihm =>
    by_cases h' : T ^ (r - 1 - m) = 0
    · -- deform `T` to a matrix whose power `r - 1 - m` does not vanish
      have hm : r - 1 - m = r - 1 - (m + 1) + 1 := by
        by_contra hm
        exact h (by rwa [show r - 1 - (m + 1) = r - 1 - m by lia])
      have : Nonempty J := by
        by_contra hJ
        rw [not_nonempty_iff] at hJ
        exact h (Subsingleton.elim _ _)
      have hπ : algebraMap A k π = 0 := by
        rw [pow_eq_zero_of_le (by lia) h'] at hTr
        exact (smul_eq_zero.1 hTr.symm).resolve_right one_ne_zero
      obtain ⟨M, hM, hMr, rfl, hMn⟩ := exists_deformation_of_pow_eq_zero
        (fun i j ↦ (hd i).trans (hd j).symm) hT (by lia) (hm ▸ h') h
      let K := FractionRing k[X]
      have hinj : Function.Injective ((algebraMap k[X] K).mapMatrix (m := J)) :=
        Matrix.map_injective (IsFractionRing.injective k[X] K)
      refine .of_eval (ihm (h𝔮.trans fun x hx ↦ ?_) (map_mem_weightSubmodule hM _) ?_ ?_)
      · rw [RingHom.mem_ker] at hx ⊢
        rw [IsScalarTower.algebraMap_apply A k K, hx, map_zero]
      · rw [IsScalarTower.algebraMap_apply A k K, hπ, map_zero, zero_smul,
          ← RingHom.mapMatrix_apply, ← map_pow, hMr, map_zero]
      · rw [← RingHom.mapMatrix_apply, ← map_pow, map_ne_zero_iff _ hinj, hm]
        exact hMn
    · exact ihm h𝔮 hT hTr h'

private theorem liftsAll (π : A) (𝔮 : Ideal A) [𝔮.IsPrime] (r : ℕ) [NeZero r] (q : ℕ) :
    LiftsAll.{u, v} π 𝔮 r q := by
  induction q with
  | zero =>
    intro k _ _ h𝔮 J _ _ d hd T _ _
    have : IsEmpty J := ⟨fun x ↦ (Fintype.card_eq_zero_iff.1 (hd (d x))).false ⟨x, rfl⟩⟩
    exact .of_isEmpty h𝔮
  | succ q ih =>
    intro k _ _ h𝔮 J _ _ d hd T hT hTr
    obtain ⟨x, -⟩ := Fintype.card_pos_iff.1 (q.succ_pos.trans_eq (hd 0).symm)
    have : Nonempty J := ⟨x⟩
    exact hasLift_of_pow_ne_zero ih h𝔮 hd hT hTr (r - 1) (by simp)

/-- **Lifting cyclic matrices.** Let `k` be a field over the commutative ring `A`, let `J` be a
finite index set with a degree `d : J → ℤ/r` all of whose fibres have the same cardinality, and let
`T` be a matrix over `k` of weight one with `T ^ r = π`. For every prime `𝔮` of `A` below the kernel
of `A → k` there are a local domain `R` over `A` such that the kernel of `A → R` is `𝔮`, a
surjection of `A`-algebras `f : R → k`, and a matrix `T'` over `R` of weight one with `T' ^ r = π`
that `f` maps to `T`.

The fibres need the same cardinality. For `r = 2` and one basis vector `e` in degree `0`, the matrix
`T = 0` has weight one and `T ^ 2 = 0`, but it is the only matrix of weight one, so it does not lift
to a domain in which `π ≠ 0`. -/
theorem exists_isLocalRing_map_eq_of_pow_eq_smul_one {A k : Type u} [CommRing A] [Field k]
    [Algebra A k] {π : A} {𝔮 : Ideal A} [𝔮.IsPrime] (h𝔮 : 𝔮 ≤ RingHom.ker (algebraMap A k)) {r : ℕ}
    {J : Type v} [Fintype J] [DecidableEq J] {d : J → ZMod r} {q : ℕ}
    (hd : ∀ i, Fintype.card {x // d x = i} = q) {T : Matrix J J k} (hT : T ∈ weightSubmodule k d 1)
    (hTr : T ^ r = algebraMap A k π • 1) :
    ∃ (R : Type u) (_ : CommRing R) (_ : IsDomain R) (_ : IsLocalRing R) (_ : Algebra A R)
      (f : R →ₐ[A] k) (T' : Matrix J J R), Function.Surjective f ∧
      RingHom.ker (algebraMap A R) = 𝔮 ∧ T' ∈ weightSubmodule R d 1 ∧
      T' ^ r = algebraMap A R π • 1 ∧ T'.map f = T := by
  rcases eq_or_ne r 0 with rfl | hr
  · -- the finite set `J` misses some degree in `ℤ/0 = ℤ`, so all fibres are empty
    obtain ⟨i, hi⟩ := Infinite.exists_notMem_finset (α := ZMod 0) (Finset.univ.image d)
    have hq : q = 0 := (hd i).symm.trans <| Fintype.card_eq_zero_iff.2
      ⟨fun x ↦ hi (Finset.mem_image.2 ⟨x, Finset.mem_univ _, x.property⟩)⟩
    have : IsEmpty J :=
      ⟨fun x ↦ (Fintype.card_eq_zero_iff.1 ((hd (d x)).trans hq)).false ⟨x, rfl⟩⟩
    exact (HasLift.of_isEmpty h𝔮).exists_isLocalRing
  · have : NeZero r := ⟨hr⟩
    exact (liftsAll π 𝔮 r q h𝔮 hd hT hTr).exists_isLocalRing

end Lift

end Matrix
