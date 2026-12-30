/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.LinearAlgebra.Matrix.Triangular
import TauCeti.Analysis.Matrix.GramFactorization.Uniqueness
import TauCeti.LinearAlgebra.Matrix.Antitranspose
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Iwasawa
import TauCeti.NumberTheory.GeometryOfNumbers.PosDefForm.LLL

/-!
# Standard Siegel domains in `GLₙ(ℝ)`

Every `g` in `GLₙ(ℝ)` has a unique Iwasawa decomposition `g = v * a * k`, with `v` upper
unitriangular, `a` positive diagonal and `k` orthogonal. The standard Siegel domain `Σₙ(u, t)`
consists of the `g` for which the entries of `v` above the diagonal are at most `u` in absolute
value and the ratios `aᵢ / aᵢ₊₁` are at least `t`. For `n = 2` and determinant one these are the
matrices taking `i` to the points `x + iy` of the upper half plane with `|x| ≤ u` and `y ≥ t`.

**Reduction theory for `GLₙ(ℝ)`** says that `GLₙ(ℝ) = GLₙ(ℤ) · Σₙ(u, t)` as soon as `u ≥ 1 / 2` and
`t ≤ 1 / √2`: a Siegel domain meets every orbit of `GLₙ(ℤ)`. It is the reduction of positive
definite forms read in the group. The antitranspose, the reflection of a matrix in its
antidiagonal, reverses products and preserves upper unitriangular, positive diagonal and orthogonal
matrices. Applied to an integral change of variables that reduces the form of the antitranspose of
`g`, it moves `g` itself into the Siegel domain by a matrix in `GLₙ(ℤ)` acting on the left.

## Main declarations

* `TauCeti.RealSiegel.standardDomain`: the standard Siegel domain `Σₙ(u, t)`.
* `TauCeti.RealSiegel.mem_standardDomain_iff_of_eq`: membership is read off from any Iwasawa
  decomposition.
* `TauCeti.RealSiegel.mul_mem_standardDomain_iff`: invariance under right translation by orthogonal
  matrices.
* `TauCeti.RealSiegel.exists_map_mul_mem_standardDomain`: every orbit of `GLₙ(ℤ)` meets
  `Σₙ(1 / 2, 1 / √2)`.
* `TauCeti.RealSiegel.range_map_mul_standardDomain`: `GLₙ(ℝ) = GLₙ(ℤ) · Σₙ(u, t)`.

## References

* V. Platonov, A. Rapinchuk, I. Rapinchuk, *Algebraic Groups and Number Theory*, volume 1, second
  edition, Cambridge University Press, 2023, Section 4.2 (reduction in `GLₙ(ℝ)`).
* A. Borel, *Introduction aux groupes arithmétiques*, Hermann, 1969, Section 1.
-/

public section

open Matrix
open scoped Pointwise

namespace TauCeti.RealSiegel

variable {n : ℕ} {u u' t t' : ℝ} {g : GL (Fin n) ℝ}

/-- The **standard Siegel domain** `Σₙ(u, t)` in `GLₙ(ℝ)`: the matrices `v * diagonal a * k` with
`v` upper unitriangular, `a` positive and `k` orthogonal, such that `|vᵢⱼ| ≤ u` for `i < j` and
`t ≤ aᵢ / aᵢ₊₁`. -/
def standardDomain (n : ℕ) (u t : ℝ) : Set (GL (Fin n) ℝ) :=
  {g | ∃ (v : Matrix (Fin n) (Fin n) ℝ) (a : Fin n → ℝ) (k : Matrix (Fin n) (Fin n) ℝ),
    v.IsUpperUnitriangular ∧ (∀ i, 0 < a i) ∧ k ∈ orthogonalGroup (Fin n) ℝ ∧
      (∀ i j, i < j → |v i j| ≤ u) ∧ (∀ i j, i ⋖ j → t ≤ a i / a j) ∧
        (g : Matrix (Fin n) (Fin n) ℝ) = v * diagonal a * k}

theorem mem_standardDomain_iff : g ∈ standardDomain n u t ↔
    ∃ (v : Matrix (Fin n) (Fin n) ℝ) (a : Fin n → ℝ) (k : Matrix (Fin n) (Fin n) ℝ),
      v.IsUpperUnitriangular ∧ (∀ i, 0 < a i) ∧ k ∈ orthogonalGroup (Fin n) ℝ ∧
        (∀ i j, i < j → |v i j| ≤ u) ∧ (∀ i j, i ⋖ j → t ≤ a i / a j) ∧
          (g : Matrix (Fin n) (Fin n) ℝ) = v * diagonal a * k :=
  Iff.rfl

/-- Siegel domains grow with the bound `u` and shrink with the bound `t`. -/
theorem standardDomain_subset_standardDomain (hu : u ≤ u') (ht : t' ≤ t) :
    standardDomain n u t ⊆ standardDomain n u' t' := by
  rintro g ⟨v, a, k, hv, ha, hk, hvu, hat, hg⟩
  exact ⟨v, a, k, hv, ha, hk, fun i j hij ↦ (hvu i j hij).trans hu,
    fun i j hij ↦ ht.trans (hat i j hij), hg⟩

/-- The identity lies in the Siegel domain `Σₙ(u, t)` for `0 ≤ u` and `t ≤ 1`. -/
theorem one_mem_standardDomain (hu : 0 ≤ u) (ht : t ≤ 1) : 1 ∈ standardDomain n u t :=
  ⟨1, 1, 1, isUpperUnitriangular_one, fun _ ↦ one_pos, one_mem _,
    fun i j hij ↦ by simpa [one_apply_ne hij.ne] using hu, fun _ _ _ ↦ by simpa using ht, by simp⟩

/-- Membership in a Siegel domain can be read off from any Iwasawa decomposition. -/
theorem mem_standardDomain_iff_of_eq {v k : Matrix (Fin n) (Fin n) ℝ} {a : Fin n → ℝ}
    (hv : v.IsUpperUnitriangular) (ha : ∀ i, 0 < a i) (hk : k ∈ orthogonalGroup (Fin n) ℝ)
    (hg : (g : Matrix (Fin n) (Fin n) ℝ) = v * diagonal a * k) :
    g ∈ standardDomain n u t ↔
      (∀ i j, i < j → |v i j| ≤ u) ∧ ∀ i j, i ⋖ j → t ≤ a i / a j := by
  refine ⟨fun ⟨v', a', k', hv', ha', hk', hvu, hat, hg'⟩ ↦ ?_,
    fun h ↦ ⟨v, a, k, hv, ha, hk, h.1, h.2, hg⟩⟩
  obtain ⟨rfl, rfl, -⟩ := GeneralLinearGroup.eq_and_eq_and_eq_of_mul_diagonal_mul_eq
    hv hv' ha ha' hk hk' (by simpa only [RCLike.ofReal_real_eq_id, id] using hg.symm.trans hg')
  exact ⟨hvu, hat⟩

/-- A Siegel domain is invariant under right translation by orthogonal matrices. -/
theorem mul_mem_standardDomain_iff {k : GL (Fin n) ℝ}
    (hk : (k : Matrix (Fin n) (Fin n) ℝ) ∈ orthogonalGroup (Fin n) ℝ) :
    g * k ∈ standardDomain n u t ↔ g ∈ standardDomain n u t := by
  obtain ⟨v, a, l, hv, ha, hl, hg⟩ := g.exists_eq_mul_diagonal_mul
  simp only [RCLike.ofReal_real_eq_id, id] at hg
  rw [mem_standardDomain_iff_of_eq hv ha hl hg, mem_standardDomain_iff_of_eq hv ha (mul_mem hl hk)
    (by rw [Units.val_mul, hg, Matrix.mul_assoc])]

/-- For `n ≤ 1` every standard Siegel domain is the whole group, whatever the bounds. In rank one
this includes the negative scalars, through the orthogonal factor `-1`. -/
theorem standardDomain_eq_univ [Subsingleton (Fin n)] (u t : ℝ) :
    standardDomain n u t = Set.univ := by
  refine Set.eq_univ_of_forall fun g ↦ ?_
  obtain ⟨v, a, k, hv, ha, hk, hg⟩ := g.exists_eq_mul_diagonal_mul
  simp only [RCLike.ofReal_real_eq_id, id] at hg
  exact ⟨v, a, k, hv, ha, hk, fun i j hij ↦ (hij.ne (Subsingleton.elim i j)).elim,
    fun i j hij ↦ (hij.lt.ne (Subsingleton.elim i j)).elim, hg⟩

/-- **Every orbit of `GLₙ(ℤ)` on `GLₙ(ℝ)` meets the Siegel domain `Σₙ(1 / 2, 1 / √2)`.** The bound
`1 / √2` is the one given by Lenstra–Lenstra–Lovász reduction; it is not the best possible. -/
theorem exists_map_mul_mem_standardDomain (g : GL (Fin n) ℝ) :
    ∃ γ : GL (Fin n) ℤ,
      GeneralLinearGroup.map (Int.castRingHom ℝ) γ * g ∈ standardDomain n (1 / 2) (√2)⁻¹ := by
  set G : Matrix (Fin n) (Fin n) ℝ := (g : Matrix (Fin n) (Fin n) ℝ).antitranspose with hG
  have hGu : IsUnit G := by
    rw [isUnit_iff_isUnit_det, hG, det_antitranspose]
    exact (isUnit_iff_isUnit_det _).1 g.isUnit
  -- Reduce the form `Gᵀ * G` by an integral change of variables.
  obtain ⟨U, N, d, hN, hd, hNb, hdb, hU⟩ :=
    PosDefForm.exists_actGL_eq_transpose_mul_diagonal_mul
      ⟨Gᴴ * G, .conjTranspose_mul_self G (mulVec_injective_of_isUnit hGu)⟩
  set V : Matrix (Fin n) (Fin n) ℝ := (U : Matrix (Fin n) (Fin n) ℤ).map (↑) with hV
  have hsqrt : diagonal (fun i ↦ √(d i)) * diagonal (fun i ↦ √(d i)) = diagonal d := by
    simp [diagonal_mul_diagonal, Real.mul_self_sqrt (hd _).le]
  have hgram : (G * V)ᴴ * (G * V) =
      (diagonal (fun i ↦ √(d i)) * N)ᴴ * (diagonal (fun i ↦ √(d i)) * N) := by
    rw [PosDefForm.coe_actGL] at hU
    simp only [conjTranspose_eq_transpose_of_trivial, transpose_mul, diagonal_transpose] at hU ⊢
    rw [← hsqrt] at hU
    simpa only [Matrix.mul_assoc] using hU
  obtain ⟨k, hk⟩ := conjTranspose_mul_self_eq_iff_exists_unitary_mul.1 hgram.symm
  -- Reflect `G * V = k * diagonal √d * N` in the antidiagonal.
  have hdet : IsUnit (U : Matrix (Fin n) (Fin n) ℤ).antitranspose.det := by
    rw [det_antitranspose]
    exact (isUnit_iff_isUnit_det _).1 U.isUnit
  refine ⟨GeneralLinearGroup.mk'' _ hdet, N.antitranspose, fun i ↦ √(d i.rev),
    (k : Matrix (Fin n) (Fin n) ℝ).antitranspose, hN.antitranspose,
    fun i ↦ Real.sqrt_pos.2 (hd _), ?_, fun i j hij ↦ by
      simpa only [antitranspose_apply] using hNb _ _ (Fin.rev_lt_rev.2 hij),
    fun i j hij ↦ ?_, ?_⟩
  · rw [mem_orthogonalGroup_iff, ← antitranspose_transpose, ← antitranspose_mul,
      (mem_orthogonalGroup_iff' _ _).1 k.property, antitranspose_one]
  · have hrev : j.rev ⋖ i.rev := by
      simpa only [Fin.revOrderIso_apply, OrderDual.ofDual_toDual] using
        (apply_covBy_apply_iff Fin.revOrderIso).2 hij.toDual
    rw [← Real.sqrt_div (hd _).le, ← Real.sqrt_inv]
    refine Real.sqrt_le_sqrt ((le_div_iff₀ (hd _)).2 ?_)
    linarith [hdb _ _ hrev]
  · have hγ : (GeneralLinearGroup.map (Int.castRingHom ℝ) (GeneralLinearGroup.mk'' _ hdet) :
        Matrix (Fin n) (Fin n) ℝ) = V.antitranspose := by
      rw [GeneralLinearGroup.val_map_apply, GeneralLinearGroup.val_mk'',
        Int.coe_castRingHom, hV, antitranspose_map]
    have hGV : (G * V).antitranspose = V.antitranspose * g := by
      rw [antitranspose_mul, hG, antitranspose_antitranspose]
    rw [Units.val_mul, hγ, ← hGV, hk, antitranspose_mul, antitranspose_mul,
      antitranspose_diagonal]

/-- **Reduction theory for `GLₙ(ℝ)`**: `GLₙ(ℝ) = GLₙ(ℤ) · Σₙ(u, t)` for `1 / 2 ≤ u` and
`t ≤ 1 / √2`. -/
theorem range_map_mul_standardDomain (hu : 1 / 2 ≤ u) (ht : t ≤ (√2)⁻¹) :
    Set.range (GeneralLinearGroup.map (n := Fin n) (Int.castRingHom ℝ)) * standardDomain n u t =
      Set.univ := by
  refine Set.eq_univ_of_forall fun g ↦ ?_
  obtain ⟨γ, hγ⟩ := exists_map_mul_mem_standardDomain g
  exact Set.mem_mul.2 ⟨_, ⟨γ⁻¹, rfl⟩, _, standardDomain_subset_standardDomain hu ht hγ,
    by rw [map_inv, inv_mul_cancel_left]⟩

end TauCeti.RealSiegel
