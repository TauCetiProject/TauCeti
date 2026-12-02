/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.IsotropicSplitting

/-!
# Existence of isotropic splittings from orthogonal complements

An isotropic splitting `D : TauCeti.IsotropicSplitting A A₀ p` of a hermitian Gram matrix
`A : Matrix n n R` over an invertible core `A₀ : Matrix n₀ n₀ R` along `p` is a Witt decomposition
`R^n = l R^p ⊕ ι R^{n₀} ⊕ k R^p`. This file provides algebraic criteria for building such
splittings from a left-invertible isotropic frame `k` and an isometric core embedding `ι` whose
span equals the orthogonal complement `(kᴴ A)⊥`.

## Main results

* `TauCeti.IsotropicSplitting.projector_eq_one_of_perp_subset`: if dual isotropic frames `k, l` and
  an orthogonal core embedding `ι` generate `(kᴴ A)⊥` via `k` and `ι`, then the three associated
  projectors sum to the identity `1`.
* `TauCeti.IsotropicSplitting.card_eq_of_perp_subset`: under the same hypotheses over a nontrivial
  commutative ring, `Fintype.card n = Fintype.card n₀ + 2 * Fintype.card p`.
* `TauCeti.IsotropicSplitting.exists_dual_isotropic`: over a commutative ring with `2` invertible,
  for an invertible hermitian Gram matrix `A`, a left-invertible isotropic frame `k` and a core
  embedding `ι` with invertible Gram matrix orthogonal to `k` admit a dual isotropic frame `l`
  with `lᴴ A l = 0`, `lᴴ A k = 1` and `ιᴴ A l = 0`.
* `TauCeti.IsotropicSplitting.exists_of_perp_eq`: over a nontrivial commutative ring with `2`
  invertible, for an invertible hermitian Gram matrix `A`, any left-invertible isotropic frame `k`
  and isometric core embedding `ι` with `(kᴴ A)⊥ = k R^p + ι R^{n₀}` extend to an
  `IsotropicSplitting A A₀ p`.

## Provenance

Adapted from `New.Space.card_eq_of_perp_subset` and `New.Space.exists_splitting_of_perp_eq` in
`src/Lib/Adelic/Witt/IwasawaDecomposition.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC).

## References

* M.-A. Knus, *Quadratic and Hermitian forms over rings* (1991), the Witt decomposition of a
  hermitian space.
-/

public section

noncomputable section

open Matrix

namespace TauCeti.IsotropicSplitting

variable {R : Type*} [CommRing R] [StarRing R]
  {n n₀ p : Type*} [Fintype n] [Fintype n₀] [Fintype p]
  [DecidableEq n₀] [DecidableEq p]
  {A : Matrix n n R} {A₀ : Matrix n₀ n₀ R}

omit [Fintype p] in
private theorem perp_gram_relations {k l : Matrix n p R} {ι : Matrix n n₀ R}
    (hA : A.IsHermitian) (hA₀ : IsUnit A₀) (hlk : lᴴ * A * k = 1) (hιk : ιᴴ * A * k = 0)
    (hιl : ιᴴ * A * l = 0) :
    kᴴ * A * l = 1 ∧ kᴴ * A * ι = 0 ∧ lᴴ * A * ι = 0 ∧ A₀⁻¹ * A₀ = 1 :=
  ⟨hA.conjTranspose_mul_mul_eq_one_of_eq_one hlk,
    hA.conjTranspose_mul_mul_eq_zero_of_eq_zero hιk,
    hA.conjTranspose_mul_mul_eq_zero_of_eq_zero hιl,
    nonsing_inv_mul _ ((isUnit_iff_isUnit_det A₀).mp hA₀)⟩

/-- If `k, l` are dual isotropic frames for a hermitian Gram matrix `A` and `ι` embeds an
invertible core `A₀` orthogonally to both, and every vector orthogonal to `k` lies in the span of
`k` and `ι`, then the three projectors `k (lᴴ A)`, `ι (A₀⁻¹ ιᴴ A)`, and `l (kᴴ A)` sum to `1`. -/
theorem projector_eq_one_of_perp_subset [DecidableEq n] {k l : Matrix n p R} {ι : Matrix n n₀ R}
    (hA : A.IsHermitian) (hA₀ : IsUnit A₀) (hkk : kᴴ * A * k = 0) (hll : lᴴ * A * l = 0)
    (hlk : lᴴ * A * k = 1) (hιι : ιᴴ * A * ι = A₀) (hιk : ιᴴ * A * k = 0) (hιl : ιᴴ * A * l = 0)
    (hperp : ∀ y : n → R,
      (kᴴ * A) *ᵥ y = 0 → ∃ (a : p → R) (b : n₀ → R), y = k *ᵥ a + ι *ᵥ b) :
    k * (lᴴ * A) + ι * (A₀⁻¹ * (ιᴴ * A)) + l * (kᴴ * A) = 1 := by
  obtain ⟨hkl, hkι, hlι, hinv⟩ := perp_gram_relations hA hA₀ hlk hιk hιl
  set P : Matrix n n R := k * (lᴴ * A) + ι * (A₀⁻¹ * (ιᴴ * A)) + l * (kᴴ * A)
  have hPk : P * k = k := by
    simp [P, Matrix.add_mul, Matrix.mul_assoc k, Matrix.mul_assoc ι, Matrix.mul_assoc l,
      Matrix.mul_assoc A₀⁻¹, hkk, hιk, hlk]
  have hPι : P * ι = ι := by
    simp [P, Matrix.add_mul, Matrix.mul_assoc k, Matrix.mul_assoc ι, Matrix.mul_assoc l,
      Matrix.mul_assoc A₀⁻¹, hkι, hιι, hlι, hinv]
  have hPl : P * l = l := by
    simp [P, Matrix.add_mul, Matrix.mul_assoc k, Matrix.mul_assoc ι, Matrix.mul_assoc l,
      Matrix.mul_assoc A₀⁻¹, hkl, hιl, hll]
  refine Matrix.ext_iff_mulVec.mpr fun y ↦ ?_
  have hperp' : (kᴴ * A) *ᵥ (y - l *ᵥ ((kᴴ * A) *ᵥ y)) = 0 := by
    rw [mulVec_sub, mulVec_mulVec, hkl, one_mulVec, sub_self]
  obtain ⟨a, b, hab⟩ := hperp _ hperp'
  generalize (kᴴ * A) *ᵥ y = c at hab
  have hy : y = k *ᵥ a + ι *ᵥ b + l *ᵥ c := eq_add_of_sub_eq hab
  rw [one_mulVec]
  conv_lhs => rw [hy]
  simp only [mulVec_add, mulVec_mulVec, hPk, hPι, hPl]
  exact hy.symm

/-- Under the hypotheses of `projector_eq_one_of_perp_subset` over a nontrivial commutative ring,
except that `l` need not be isotropic, the ambient rank equals the core rank plus twice the frame
size. -/
theorem card_eq_of_perp_subset [Nontrivial R] {k l : Matrix n p R} {ι : Matrix n n₀ R}
    (hA : A.IsHermitian) (hA₀ : IsUnit A₀) (hkk : kᴴ * A * k = 0)
    (hlk : lᴴ * A * k = 1) (hιι : ιᴴ * A * ι = A₀) (hιk : ιᴴ * A * k = 0) (hιl : ιᴴ * A * l = 0)
    (hperp : ∀ y : n → R,
      (kᴴ * A) *ᵥ y = 0 → ∃ (a : p → R) (b : n₀ → R), y = k *ᵥ a + ι *ᵥ b) :
    Fintype.card n = Fintype.card n₀ + 2 * Fintype.card p := by
  classical
  obtain ⟨hkl, hkι, hlι, hinv⟩ := perp_gram_relations hA hA₀ hlk hιk hιl
  let l' : Matrix p n R := lᴴ * A - lᴴ * A * l * (kᴴ * A)
  let M : Matrix n ((p ⊕ p) ⊕ n₀) R := (l.fromCols k).fromCols ι
  let N : Matrix ((p ⊕ p) ⊕ n₀) n R := (fromRows (kᴴ * A) l').fromRows (A₀⁻¹ * (ιᴴ * A))
  have hNM : N * M = 1 := by
    have hιl' : A₀⁻¹ * (ιᴴ * A) * l = 0 := by rw [Matrix.mul_assoc, hιl, Matrix.mul_zero]
    have hιk' : A₀⁻¹ * (ιᴴ * A) * k = 0 := by rw [Matrix.mul_assoc, hιk, Matrix.mul_zero]
    have hιι' : A₀⁻¹ * (ιᴴ * A) * ι = 1 := by rw [Matrix.mul_assoc, hιι, hinv]
    have hl'l : l' * l = 0 := by
      rw [Matrix.sub_mul, Matrix.mul_assoc (lᴴ * A * l), hkl, Matrix.mul_one, sub_self]
    have hl'k : l' * k = 1 := by
      rw [Matrix.sub_mul, Matrix.mul_assoc (lᴴ * A * l), hkk, Matrix.mul_zero, sub_zero, hlk]
    have hl'ι : l' * ι = 0 := by
      rw [Matrix.sub_mul, Matrix.mul_assoc (lᴴ * A * l), hkι, Matrix.mul_zero, sub_zero, hlι]
    ext ((i | i) | i) ((j | j) | j) <;>
      simp [M, N, fromRows_mul, mul_fromCols, Matrix.one_apply, hkl, hkk, hkι, hl'l, hl'k, hl'ι,
        hιl', hιk', hιι']
  have hMN : M * N = 1 := by
    refine Matrix.ext_iff_mulVec.mpr fun y ↦ ?_
    have hperp' : (kᴴ * A) *ᵥ (y - l *ᵥ ((kᴴ * A) *ᵥ y)) = 0 := by
      rw [mulVec_sub, mulVec_mulVec, hkl, one_mulVec, sub_self]
    obtain ⟨a, b, hab⟩ := hperp _ hperp'
    have hy : y = M *ᵥ Sum.elim (Sum.elim ((kᴴ * A) *ᵥ y) a) b := by
      rw [fromCols_mulVec_sumElim, fromCols_mulVec_sumElim, add_assoc, ← hab, add_sub_cancel]
    rw [one_mulVec]
    conv_lhs => rw [hy]
    rw [← mulVec_mulVec, mulVec_mulVec _ N, hNM, one_mulVec]
    exact hy.symm
  let e : ((p ⊕ p) ⊕ n₀ → R) ≃ₗ[R] (n → R) :=
    LinearEquiv.ofLinearMap M.mulVecLin N.mulVecLin
      (by ext x; simp [← mulVecLin_mul, hMN]) (by ext x; simp [← mulVecLin_mul, hNM])
  have hcard : Fintype.card ((p ⊕ p) ⊕ n₀) = Fintype.card n := by
    simpa [Module.finrank_pi] using e.finrank_eq
  simp only [Fintype.card_sum] at hcard
  omega

omit [Fintype p] in
/-- Over a commutative ring with `2` invertible, for an invertible hermitian Gram matrix `A`, a
left-invertible isotropic frame `k` and a core embedding `ι` with invertible Gram matrix
`ιᴴ A ι = A₀` orthogonal to `k` admit a dual isotropic frame `l`: `lᴴ A l = 0`, `lᴴ A k = 1`
and `ιᴴ A l = 0`. -/
theorem exists_dual_isotropic [DecidableEq n] [Finite p] [Invertible (2 : R)]
    {k : Matrix n p R} {ι : Matrix n n₀ R} (hA : A.IsHermitian) (huA : IsUnit A) (huA₀ : IsUnit A₀)
    (hk : ∃ L : Matrix p n R, L * k = 1) (hkk : kᴴ * A * k = 0) (hιι : ιᴴ * A * ι = A₀)
    (hkι : kᴴ * A * ι = 0) :
    ∃ l : Matrix n p R, lᴴ * A * l = 0 ∧ lᴴ * A * k = 1 ∧ ιᴴ * A * l = 0 := by
  have := Fintype.ofFinite p
  obtain ⟨L, hL⟩ := hk
  have hιk : ιᴴ * A * k = 0 := hA.conjTranspose_mul_mul_eq_zero_of_eq_zero hkι
  have hdetA : IsUnit A.det := (isUnit_iff_isUnit_det A).mp huA
  have hdetA₀ : IsUnit A₀.det := (isUnit_iff_isUnit_det A₀).mp huA₀
  let e : Matrix n p R := A⁻¹ * Lᴴ - ι * (A₀⁻¹ * (ιᴴ * Lᴴ))
  have hιe : ιᴴ * A * e = 0 := by
    simp [e, Matrix.mul_sub, ← Matrix.mul_assoc, mul_nonsing_inv_cancel_right _ _ hdetA,
      mul_nonsing_inv _ hdetA₀, hιι]
  have hke : kᴴ * A * e = 1 := by
    simp [e, Matrix.mul_sub, ← Matrix.mul_assoc, mul_nonsing_inv_cancel_right _ _ hdetA, hkι,
      ← conjTranspose_mul, hL]
  have hek : eᴴ * A * k = 1 := hA.conjTranspose_mul_mul_eq_one_of_eq_one hke
  let M : Matrix p p R := (⅟(2 : R)) • (eᴴ * A * e)
  have hstar2 : star (⅟(2 : R)) = ⅟(2 : R) := by
    refine (invOf_eq_right_inv ?_).symm
    simpa only [star_mul, star_ofNat, star_one] using congrArg star (invOf_mul_self (2 : R))
  have hM : Mᴴ = M := by
    simp [M, conjTranspose_smul, hstar2, hA.conjTranspose_mul_mul]
  let l : Matrix n p R := e - k * M
  have hkl : kᴴ * A * l = 1 := by simp [l, Matrix.mul_sub, ← Matrix.mul_assoc, hke, hkk]
  refine ⟨l, ?_, hA.conjTranspose_mul_mul_eq_one_of_eq_one hkl,
    by simp [l, Matrix.mul_sub, ← Matrix.mul_assoc, hιe, hιk]⟩
  have hstep : lᴴ * A * l = eᴴ * A * e - M - M := by
    calc lᴴ * A * l
        = eᴴ * A * l - Mᴴ * (kᴴ * A * l) := by simp [l, Matrix.sub_mul, Matrix.mul_assoc]
      _ = eᴴ * A * e - M - M := by
          simp [l, hkl, hM, Matrix.mul_sub, ← Matrix.mul_assoc, hek]
  rw [hstep, sub_sub, ← two_smul R M]
  simp [M, smul_smul]

/-- Over a nontrivial commutative ring with `2` invertible, for an invertible hermitian Gram
matrix `A`, a left-invertible isotropic frame `k` and an isometric embedding `ι` of an invertible
core `A₀` such that `(kᴴ A)⊥ = k R^p + ι R^{n₀}` extend to an isotropic splitting
`D : IsotropicSplitting A A₀ p` with `D.k = k` and `D.ι = ι`. -/
theorem exists_of_perp_eq [DecidableEq n] [Nontrivial R] [Invertible (2 : R)] {k : Matrix n p R}
    {ι : Matrix n n₀ R} (hA : A.IsHermitian) (huA : IsUnit A) (huA₀ : IsUnit A₀)
    (hk : ∃ L : Matrix p n R, L * k = 1) (hkk : kᴴ * A * k = 0) (hιι : ιᴴ * A * ι = A₀)
    (hperp : ∀ y : n → R,
      (kᴴ * A) *ᵥ y = 0 ↔ ∃ (a : p → R) (b : n₀ → R), y = k *ᵥ a + ι *ᵥ b) :
    ∃ D : IsotropicSplitting A A₀ p, D.k = k ∧ D.ι = ι := by
  have hkι : kᴴ * A * ι = 0 := Matrix.ext_iff_mulVec.mpr fun b ↦ by
    simpa [mulVec_mulVec] using (hperp (ι *ᵥ b)).mpr ⟨0, b, by simp⟩
  have hιk : ιᴴ * A * k = 0 := hA.conjTranspose_mul_mul_eq_zero_of_eq_zero hkι
  obtain ⟨l, hll, hlk, hιl⟩ := exists_dual_isotropic hA huA huA₀ hk hkk hιι hkι
  have hcard : Fintype.card n = Fintype.card n₀ + 2 * Fintype.card p :=
    card_eq_of_perp_subset hA huA₀ hkk hlk hιι hιk hιl fun y ↦ (hperp y).mp
  exact ⟨⟨k, l, ι, hA, huA₀, hkk, hll, hlk, hιι, hιk, hιl, hcard⟩, rfl, rfl⟩

end TauCeti.IsotropicSplitting
