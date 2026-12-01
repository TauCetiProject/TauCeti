/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Order
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.IsotropicSplitting
import Mathlib.LinearAlgebra.Matrix.SemiringInverse
import Mathlib.Tactic.Module

/-!
# Existence of isotropic splittings, Witt-to-Iwasawa factorization, and signature bounds

An isotropic splitting `D : TauCeti.IsotropicSplitting A A₀ p` of a hermitian Gram matrix
`A : Matrix n n R` over an invertible core `A₀ : Matrix n₀ n₀ R` along `p` is a Witt decomposition
`R^n = l R^p ⊕ ι R^{n₀} ⊕ k R^p`. This file provides algebraic criteria for building such
splittings, a general Witt-to-Iwasawa factorization for the unitary group, and signature bounds on
isotropic frames.

## Main results

* `TauCeti.IsotropicSplitting.projector_eq_one_of_perp_subset`: if dual isotropic frames `k, l` and
  an orthogonal core embedding `ι` generate `(kᴴ A)⊥` via `k` and `ι`, then the three associated
  projectors sum to the identity `1`.
* `TauCeti.IsotropicSplitting.card_eq_of_perp_subset`: under the same hypotheses over a nontrivial
  commutative ring, `Fintype.card n = Fintype.card n₀ + 2 * Fintype.card p`.
* `TauCeti.IsotropicSplitting.exists_of_perp_eq`: over a nontrivial commutative ring with `2`
  invertible, for an invertible hermitian Gram matrix `A`, any left-invertible isotropic frame `k`
  and isometric core embedding `ι` with `(kᴴ A)⊥ = k R^p + ι R^{n₀}` extend to an
  `IsotropicSplitting A A₀ p`.
* `TauCeti.IsotropicSplitting.exists_mul_parabolic_of_witt` and
  `TauCeti.IsotropicSplitting.exists_mul_mem_parabolic_of_witt`: abstract Witt-to-Iwasawa
  factorization for `Matrix.unitaryGroupOf A` along an isotropic splitting.
* `TauCeti.rank_le_card_preimage_of_isotropic`: over `𝕜 = ℝ` or `ℂ`, the rank of a matrix isotropic
  for a diagonal sign matrix `diag(s)` is at most the multiplicity of each sign `ε : ℤˣ`.
* `TauCeti.exists_equiv_hyperbolicSigns` and `TauCeti.exists_reindex_diagonal_sign`: when each sign
  occurs at least `Fintype.card p` times in `s : n → ℤˣ`, `s` reindexes to hyperbolic signs plus a
  remainder `s₀`, and `diag(s)` reindexes to `diag(1_p, -1_p) ⊕ diag(s₀)`.

## Provenance

Adapted from `New.rank_le_card_preimage_of_isotropic`, `New.exists_equiv_hyperbolicSigns`,
`New.Space.card_eq_of_perp_subset`, `New.Space.exists_splitting_of_perp_eq`, and
`New.Space.Splitting.iwasawa_of_witt` in `src/Lib/Adelic/Witt/IwasawaDecomposition.lean` of
`grh-lean` (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC).

## References

* M.-A. Knus, *Quadratic and Hermitian forms over rings* (1991), the Witt decomposition of a
  hermitian space.
* J. Tits, *Reductive groups over local fields*, Proc. Sympos. Pure Math. 33 (1979), part 1,
  §§3.3.2, 3.8.1.
-/

public section

noncomputable section

open Matrix

namespace TauCeti

/-! ### Existence of isotropic splittings from orthogonal complements -/

namespace IsotropicSplitting

section Perp

variable {R : Type*} [CommRing R] [StarRing R]
  {n n₀ p : Type*} [Fintype n] [Fintype n₀] [Fintype p]
  [DecidableEq n₀] [DecidableEq p]
  {A : Matrix n n R} {A₀ : Matrix n₀ n₀ R}

private theorem conjTranspose_mul_hermitian_mul {m₁ m₂ : Type*}
    (hA : A.IsHermitian) (X : Matrix n m₁ R) (Y : Matrix n m₂ R) :
    (Xᴴ * A * Y)ᴴ = Yᴴ * A * X := by
  simp [Matrix.mul_assoc, hA.eq]

private theorem conjTranspose_mul_hermitian_mul_eq_one {m : Type*} [DecidableEq m]
    (hA : A.IsHermitian) {X Y : Matrix n m R} (h : Xᴴ * A * Y = 1) : Yᴴ * A * X = 1 := by
  rw [← conjTranspose_one, ← h, conjTranspose_mul_hermitian_mul hA]

private theorem conjTranspose_mul_hermitian_mul_eq_zero {m₁ m₂ : Type*}
    (hA : A.IsHermitian) {X : Matrix n m₁ R} {Y : Matrix n m₂ R} (h : Xᴴ * A * Y = 0) :
    Yᴴ * A * X = 0 := by
  rw [← conjTranspose_zero, ← h, conjTranspose_mul_hermitian_mul hA]

/-- If `k, l` are dual isotropic frames for a hermitian Gram matrix `A` and `ι` embeds an
invertible core `A₀` orthogonally to both, and every vector orthogonal to `k` lies in the span of
`k` and `ι`, then the three projectors `k (lᴴ A)`, `ι (A₀⁻¹ ιᴴ A)`, and `l (kᴴ A)` sum to `1`. -/
theorem projector_eq_one_of_perp_subset [DecidableEq n] {k l : Matrix n p R} {ι : Matrix n n₀ R}
    (hA : A.IsHermitian) (hA₀ : IsUnit A₀) (hkk : kᴴ * A * k = 0) (hll : lᴴ * A * l = 0)
    (hlk : lᴴ * A * k = 1) (hιι : ιᴴ * A * ι = A₀) (hιk : ιᴴ * A * k = 0) (hιl : ιᴴ * A * l = 0)
    (hperp : ∀ y : n → R,
      (kᴴ * A) *ᵥ y = 0 → ∃ (a : p → R) (b : n₀ → R), y = k *ᵥ a + ι *ᵥ b) :
    k * (lᴴ * A) + ι * (A₀⁻¹ * (ιᴴ * A)) + l * (kᴴ * A) = 1 := by
  have hkl : kᴴ * A * l = 1 := conjTranspose_mul_hermitian_mul_eq_one hA hlk
  have hkι : kᴴ * A * ι = 0 := conjTranspose_mul_hermitian_mul_eq_zero hA hιk
  have hlι : lᴴ * A * ι = 0 := conjTranspose_mul_hermitian_mul_eq_zero hA hιl
  have hinv : A₀⁻¹ * A₀ = 1 := nonsing_inv_mul _ ((isUnit_iff_isUnit_det A₀).mp hA₀)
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
the ambient rank equals the core rank plus twice the frame size. -/
theorem card_eq_of_perp_subset [Nontrivial R] {k l : Matrix n p R} {ι : Matrix n n₀ R}
    (hA : A.IsHermitian) (hA₀ : IsUnit A₀) (hkk : kᴴ * A * k = 0) (hll : lᴴ * A * l = 0)
    (hlk : lᴴ * A * k = 1) (hιι : ιᴴ * A * ι = A₀) (hιk : ιᴴ * A * k = 0) (hιl : ιᴴ * A * l = 0)
    (hperp : ∀ y : n → R,
      (kᴴ * A) *ᵥ y = 0 → ∃ (a : p → R) (b : n₀ → R), y = k *ᵥ a + ι *ᵥ b) :
    Fintype.card n = Fintype.card n₀ + 2 * Fintype.card p := by
  classical
  have hkl : kᴴ * A * l = 1 := conjTranspose_mul_hermitian_mul_eq_one hA hlk
  have hkι : kᴴ * A * ι = 0 := conjTranspose_mul_hermitian_mul_eq_zero hA hιk
  have hlι : lᴴ * A * ι = 0 := conjTranspose_mul_hermitian_mul_eq_zero hA hιl
  have hinv : A₀⁻¹ * A₀ = 1 := nonsing_inv_mul _ ((isUnit_iff_isUnit_det A₀).mp hA₀)
  let M : Matrix n ((p ⊕ p) ⊕ n₀) R := (l.fromCols k).fromCols ι
  let N : Matrix ((p ⊕ p) ⊕ n₀) n R := (fromRows (kᴴ * A) (lᴴ * A)).fromRows (A₀⁻¹ * (ιᴴ * A))
  have hNM : N * M = 1 := by
    have hιl' : A₀⁻¹ * (ιᴴ * A) * l = 0 := by rw [Matrix.mul_assoc, hιl, Matrix.mul_zero]
    have hιk' : A₀⁻¹ * (ιᴴ * A) * k = 0 := by rw [Matrix.mul_assoc, hιk, Matrix.mul_zero]
    have hιι' : A₀⁻¹ * (ιᴴ * A) * ι = 1 := by rw [Matrix.mul_assoc, hιι, hinv]
    ext ((i | i) | i) ((j | j) | j) <;>
      simp [M, N, fromRows_mul, mul_fromCols, Matrix.one_apply, hkl, hkk, hll, hlk, hkι, hlι,
        hιl', hιk', hιι']
  have hMN : M * N = 1 := by
    have hP := projector_eq_one_of_perp_subset hA hA₀ hkk hll hlk hιι hιk hιl hperp
    simpa [M, N, fromCols_mul_fromRows, add_comm, add_left_comm] using hP
  let e : ((p ⊕ p) ⊕ n₀ → R) ≃ₗ[R] (n → R) :=
    LinearEquiv.ofLinearMap M.mulVecLin N.mulVecLin
      (by ext x; simp [← mulVecLin_mul, hMN]) (by ext x; simp [← mulVecLin_mul, hNM])
  have hcard : Fintype.card ((p ⊕ p) ⊕ n₀) = Fintype.card n := by
    simpa [Module.finrank_pi] using e.finrank_eq
  simp only [Fintype.card_sum] at hcard
  omega

omit [Fintype p] in
private theorem exists_dual_isotropic [DecidableEq n] [Finite p] [Invertible (2 : R)]
    {k : Matrix n p R} {ι : Matrix n n₀ R} (hA : A.IsHermitian) (huA : IsUnit A) (huA₀ : IsUnit A₀)
    (hk : ∃ L : Matrix p n R, L * k = 1) (hkk : kᴴ * A * k = 0) (hιι : ιᴴ * A * ι = A₀)
    (hkι : kᴴ * A * ι = 0) :
    ∃ l : Matrix n p R, lᴴ * A * l = 0 ∧ lᴴ * A * k = 1 ∧ ιᴴ * A * l = 0 := by
  have := Fintype.ofFinite p
  obtain ⟨L, hL⟩ := hk
  have hιk : ιᴴ * A * k = 0 := conjTranspose_mul_hermitian_mul_eq_zero hA hkι
  have hdetA : IsUnit A.det := (isUnit_iff_isUnit_det A).mp huA
  have hdetA₀ : IsUnit A₀.det := (isUnit_iff_isUnit_det A₀).mp huA₀
  let e : Matrix n p R := A⁻¹ * Lᴴ - ι * (A₀⁻¹ * (ιᴴ * Lᴴ))
  have hιe : ιᴴ * A * e = 0 := by
    simp [e, Matrix.mul_sub, ← Matrix.mul_assoc, mul_nonsing_inv_cancel_right _ _ hdetA,
      mul_nonsing_inv _ hdetA₀, hιι]
  have hke : kᴴ * A * e = 1 := by
    simp [e, Matrix.mul_sub, ← Matrix.mul_assoc, mul_nonsing_inv_cancel_right _ _ hdetA, hkι,
      ← conjTranspose_mul, hL]
  have hek : eᴴ * A * k = 1 := conjTranspose_mul_hermitian_mul_eq_one hA hke
  let M : Matrix p p R := (⅟(2 : R)) • (eᴴ * A * e)
  have hstar2 : star (⅟(2 : R)) = ⅟(2 : R) := by
    refine (invOf_eq_right_inv ?_).symm
    simpa only [star_mul, star_ofNat, star_one] using congrArg star (invOf_mul_self (2 : R))
  have hM : Mᴴ = M := by
    simp [M, conjTranspose_smul, hstar2, conjTranspose_mul_hermitian_mul hA]
  let l : Matrix n p R := e - k * M
  have hkl : kᴴ * A * l = 1 := by simp [l, Matrix.mul_sub, ← Matrix.mul_assoc, hke, hkk]
  refine ⟨l, ?_, conjTranspose_mul_hermitian_mul_eq_one hA hkl,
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
  have hιk : ιᴴ * A * k = 0 := conjTranspose_mul_hermitian_mul_eq_zero hA hkι
  obtain ⟨l, hll, hlk, hιl⟩ := exists_dual_isotropic hA huA huA₀ hk hkk hιι hkι
  have hcard : Fintype.card n = Fintype.card n₀ + 2 * Fintype.card p :=
    card_eq_of_perp_subset hA huA₀ hkk hll hlk hιι hιk hιl fun y ↦ (hperp y).mp
  exact ⟨⟨k, l, ι, hA, huA₀, hkk, hll, hlk, hιι, hιk, hιl, hcard⟩, rfl, rfl⟩

end Perp

/-! ### Witt-to-Iwasawa factorization -/

section Iwasawa

variable {R : Type*} [CommRing R] [StarRing R]
  {n n₀ p : Type*} [Fintype n] [Fintype n₀] [Fintype p]
  [DecidableEq n] [DecidableEq n₀] [DecidableEq p]
  {A : Matrix n n R} {A₀ : Matrix n₀ n₀ R} (D : IsotropicSplitting A A₀ p)

/-- **Abstract Witt-to-Iwasawa factorization**: let `P` be a class of frames such that every
left-invertible frame can be right-multiplied into `P` by an element of a subgroup `B ≤ GL p R`,
and any two isotropic frames in `P` differ on the left by an element of `C ⊆ unitaryGroupOf A`.
Then for every `u ∈ unitaryGroupOf A`, there exist `κ ∈ C` and `b ∈ B` such that
`(u * κ) * D.k = D.k * b`. -/
theorem exists_mul_parabolic_of_witt {P : Matrix n p R → Prop} {C : Set (unitaryGroupOf A)}
    {B : Subgroup (GL p R)} (u : unitaryGroupOf A)
    (hB : ∀ {X : Matrix n p R}, (∃ L : Matrix p n R, L * X = 1) →
      ∃ b ∈ B, P (X * (b : Matrix p p R)))
    (hWitt : ∀ {X Y : Matrix n p R}, P X → P Y → Xᴴ * A * X = 0 → Yᴴ * A * Y = 0 →
      ∃ κ ∈ C, ((κ : GL n R) : Matrix n n R) * X = Y) :
    ∃ κ ∈ C, ∃ b ∈ B,
      (((u * κ : unitaryGroupOf A) : GL n R) : Matrix n n R) * D.k = D.k * (b : Matrix p p R) := by
  have hleft (g : unitaryGroupOf A) :
      ∃ L : Matrix p n R, L * ((((g⁻¹ : unitaryGroupOf A) : GL n R) : Matrix n n R) * D.k) = 1 :=
    ⟨D.kCoord * ((g : GL n R) : Matrix n n R), by simp [Matrix.mul_assoc]⟩
  obtain ⟨b₁, hb₁, hP₁⟩ := hB (hleft 1)
  obtain ⟨b₂, hb₂, hP₂⟩ := hB (hleft u)
  have hiso (g : unitaryGroupOf A) (b : GL p R) :
      ((((g⁻¹ : unitaryGroupOf A) : GL n R) : Matrix n n R) * D.k * (b : Matrix p p R))ᴴ * A *
        ((((g⁻¹ : unitaryGroupOf A) : GL n R) : Matrix n n R) * D.k * (b : Matrix p p R)) = 0 := by
    have hpres := conjTranspose_mul_mul_mul_of_star_mul_mul_eq (R := R)
      (mem_unitaryGroupOf_iff.mp (inv_mem g.property)) (D.k * (b : Matrix p p R))
      (D.k * (b : Matrix p p R))
    rw [Matrix.mul_assoc ((((g⁻¹ : unitaryGroupOf A) : GL n R) : Matrix n n R)),
      Subgroup.coe_inv, hpres]
    simp only [conjTranspose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc A, ← Matrix.mul_assoc D.kᴴ, ← Matrix.mul_assoc D.kᴴ, D.gram_kk]
    simp
  obtain ⟨κ, hκ, hκeq⟩ := hWitt hP₁ hP₂ (hiso 1 b₁) (hiso u b₂)
  refine ⟨κ, hκ, b₂ * b₁⁻¹, mul_mem hb₂ (inv_mem hb₁), ?_⟩
  have hκeq' : ((κ : GL n R) : Matrix n n R) * D.k * (b₁ : Matrix p p R) =
      (((u⁻¹ : unitaryGroupOf A) : GL n R) : Matrix n n R) * D.k * (b₂ : Matrix p p R) := by
    simpa [Matrix.mul_assoc] using hκeq
  calc (((u * κ : unitaryGroupOf A) : GL n R) : Matrix n n R) * D.k
      = ((u : GL n R) : Matrix n n R) * (((κ : GL n R) : Matrix n n R) * D.k *
          (b₁ : Matrix p p R)) * ((b₁⁻¹ : GL p R) : Matrix p p R) := by
        simp [Matrix.mul_assoc]
    _ = ((u : GL n R) : Matrix n n R) * ((((u⁻¹ : unitaryGroupOf A) : GL n R) : Matrix n n R) *
          D.k * (b₂ : Matrix p p R)) * ((b₁⁻¹ : GL p R) : Matrix p p R) := by
        rw [hκeq']
    _ = D.k * ((b₂ * b₁⁻¹ : GL p R) : Matrix p p R) := by
        simp [Matrix.mul_assoc]

/-- Under the hypotheses of `exists_mul_parabolic_of_witt` with `B = ⊤`, every element
`u ∈ unitaryGroupOf A` can be right-multiplied by some `κ ∈ C` into the parabolic subgroup
`D.parabolic`. -/
theorem exists_mul_mem_parabolic_of_witt {P : Matrix n p R → Prop} {C : Set (unitaryGroupOf A)}
    (u : unitaryGroupOf A)
    (hB : ∀ {X : Matrix n p R}, (∃ L : Matrix p n R, L * X = 1) →
      ∃ b : GL p R, P (X * (b : Matrix p p R)))
    (hWitt : ∀ {X Y : Matrix n p R}, P X → P Y → Xᴴ * A * X = 0 → Yᴴ * A * Y = 0 →
      ∃ κ ∈ C, ((κ : GL n R) : Matrix n n R) * X = Y) :
    ∃ κ ∈ C, u * κ ∈ D.parabolic := by
  obtain ⟨κ, hκ, b, -, hb⟩ := D.exists_mul_parabolic_of_witt (B := ⊤) u
    (fun hX ↦ let ⟨b, hb⟩ := hB hX; ⟨b, Subgroup.mem_top b, hb⟩) hWitt
  exact ⟨κ, hκ, D.mem_parabolic_iff.mpr ⟨b, hb⟩⟩

end Iwasawa

end IsotropicSplitting

/-! ### Signature bounds for isotropic frames -/

section SignatureBounds

open Fintype
open scoped ComplexOrder

open scoped Classical in
/-- Over `𝕜 = ℝ` or `ℂ`, if a matrix `X` is isotropic for the diagonal sign matrix `diag(s)`,
then its rank is at most the number of coordinates with sign `ε`, for either sign `ε : ℤˣ`. -/
theorem rank_le_card_preimage_of_isotropic {𝕜 : Type*} [RCLike 𝕜] {n p : Type*} [Fintype n]
    [DecidableEq n] [Finite p] {s : n → ℤˣ} {X : Matrix n p 𝕜}
    (hiso : Xᴴ * diagonal (fun i ↦ (s i : 𝕜)) * X = 0) (ε : ℤˣ) :
    X.rank ≤ card (s ⁻¹' {ε}) := by
  have := Fintype.ofFinite p
  let d : n → 𝕜 := fun i ↦ (s i : 𝕜) + (ε : 𝕜)
  have hd : diagonal d = diagonal (fun i ↦ (s i : 𝕜)) + (ε : 𝕜) • (1 : Matrix n n 𝕜) := by
    ext i j
    by_cases h : i = j <;> simp [d, h]
  have hgram : Xᴴ * X = ((ε : 𝕜) • Xᴴ) * diagonal d * X := by
    rw [hd]
    rcases Int.units_eq_one_or ε with rfl | rfl <;>
      simp [Matrix.mul_add, Matrix.add_mul, hiso]
  have hsupp (i : n) (hi : d i ≠ 0) : i ∈ s ⁻¹' {ε} := by
    rw [Set.mem_preimage, Set.mem_singleton_iff]
    by_contra hne
    exact hi (by simp [d, Int.units_ne_iff_eq_neg.mp hne])
  calc X.rank
      = (Xᴴ * X).rank := (Matrix.rank_conjTranspose_mul_self X).symm
    _ = (((ε : 𝕜) • Xᴴ) * diagonal d * X).rank := by rw [hgram]
    _ ≤ (diagonal d).rank := (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
    _ = card {i : n // d i ≠ 0} := Matrix.rank_diagonal d
    _ ≤ card (s ⁻¹' {ε}) := card_subtype_mono _ _ hsupp

open scoped Classical in
/-- Over `𝕜 = ℝ` or `ℂ`, if a left-invertible `n × p` matrix `X` is isotropic for `diag(s)`, then
each sign `ε : ℤˣ` occurs at least `Fintype.card p` times in `s`. -/
theorem card_le_card_preimage_of_leftInv_of_isotropic {𝕜 : Type*} [RCLike 𝕜] {n p : Type*}
    [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p] {s : n → ℤˣ} {X : Matrix n p 𝕜}
    (hX : ∃ L : Matrix p n 𝕜, L * X = 1) (hiso : Xᴴ * diagonal (fun i ↦ (s i : 𝕜)) * X = 0)
    (ε : ℤˣ) :
    card p ≤ card (s ⁻¹' {ε}) := by
  obtain ⟨L, hL⟩ := hX
  have hrank : card p ≤ X.rank := by
    simpa [hL, Matrix.rank_one] using L.rank_mul_le_right X
  exact hrank.trans (rank_le_card_preimage_of_isotropic hiso ε)

open scoped Classical in
/-- If each sign `ε : ℤˣ` occurs at least `Fintype.card p` times in `s : n → ℤˣ`, then `n` can be
reindexed by `(p ⊕ p) ⊕ Fin m` so that `s` takes the value `1` on the first copy of `p`, `-1` on
the second copy, and some sign function `s₀` on `Fin m`. -/
theorem exists_equiv_hyperbolicSigns {n p : Type*} [Fintype n] [Fintype p] {s : n → ℤˣ}
    (hcard : ∀ ε : ℤˣ, card p ≤ card (s ⁻¹' {ε})) :
    ∃ (m : ℕ) (s₀ : Fin m → ℤˣ) (e : (p ⊕ p) ⊕ Fin m ≃ n),
      s ∘ e = Sum.elim (Sum.elim (fun _ ↦ 1) (fun _ ↦ -1)) s₀ := by
  obtain ⟨f⟩ : Nonempty (p ↪ s ⁻¹' {1}) := Function.Embedding.nonempty_of_card_le (hcard 1)
  obtain ⟨f'⟩ : Nonempty (p ↪ s ⁻¹' {-1}) := Function.Embedding.nonempty_of_card_le (hcard (-1))
  have hf (i : p) : s (f i) = 1 ∧ s (f' i) = -1 := ⟨(f i).prop, (f' i).prop⟩
  let φ : p ⊕ p → n := Sum.elim (fun i ↦ f i) (fun i ↦ f' i)
  have hφ : φ.Injective :=
    (Subtype.val_injective.comp f.injective).sumElim (Subtype.val_injective.comp f'.injective)
      fun i j heq ↦ by simpa [hf] using congrArg s heq
  let e : (p ⊕ p) ⊕ Fin (card {a : n // a ∉ Set.range φ}) ≃ n :=
    ((Equiv.ofInjective φ hφ).sumCongr (equivFin {a : n // a ∉ Set.range φ}).symm).trans
      (Equiv.sumCompl (· ∈ Set.range φ))
  refine ⟨_, fun i ↦ s (e (.inr i)), e, funext fun x ↦ ?_⟩
  rcases x with (i | i) | i <;> simp [e, φ, hf]

open scoped Classical in
/-- If each sign `ε : ℤˣ` occurs at least `Fintype.card p` times in `s : n → ℤˣ`, then the
diagonal sign matrix `diag(s)` reindexes to the block-diagonal form `diag(1_p, -1_p) ⊕ diag(s₀)`. -/
theorem exists_reindex_diagonal_sign {R : Type*} [Ring R] {n p : Type*} [Fintype n] [Fintype p]
    [DecidableEq n] [DecidableEq p] {s : n → ℤˣ}
    (hcard : ∀ ε : ℤˣ, card p ≤ card (s ⁻¹' {ε})) :
    ∃ (m : ℕ) (s₀ : Fin m → ℤˣ) (e : (p ⊕ p) ⊕ Fin m ≃ n),
      (diagonal (fun i ↦ (s i : R))).submatrix e e =
        fromBlocks (fromBlocks 1 0 0 (-1)) 0 0 (diagonal (fun i ↦ (s₀ i : R))) := by
  obtain ⟨m, s₀, e, hs⟩ := exists_equiv_hyperbolicSigns hcard
  refine ⟨m, s₀, e, ?_⟩
  rw [← Matrix.diagonal_one (n := p), Matrix.diagonal_neg, Matrix.fromBlocks_diagonal,
    Matrix.fromBlocks_diagonal]
  ext x y
  by_cases hxy : x = y
  · subst hxy
    have hx := congrArg (fun u : ℤˣ ↦ ((u : ℤ) : R)) (congrFun hs x)
    rcases x with (i | i) | i <;> simpa using hx
  · simp [hxy, e.injective.eq_iff]

end SignatureBounds

end TauCeti
