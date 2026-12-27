/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.RowPad
public import TauCeti.NumberTheory.NumberField.Global.Adeles.GeneralizedIndex
public import TauCeti.NumberTheory.SecondMoment.Filling
import TauCeti.NumberTheory.NumberField.CMField.AbsNorm
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Basic
import TauCeti.NumberTheory.NumberField.RingOfIntegers.BoundedConjugates

/-!
# Frame moduli, discriminant bounds, and counting budgets for filling data

Fix filling data `S` over a CM field `E`, with `ϱ` hyperbolic planes, index set `κ`, level
`M = p₀ p₁`, size parameter `b`, frame length `n = ϱ + 1`, and `f` infinite places.

When counting frames of near terms whose term lattice contains a fixed lattice `L ⊆ Λ_c ∩ X₀` of
rank `r` and corank `l = k - r`, one assumes that the discriminant of `L` is at most
`S.discriminantBound = b ^ (n³ f)`. After fixing the cell rank `j : Fin (ϱ + 2)` and the integral
matrix `Z` of frame products, the frames are sorted in three rounds modulo lattices whose indices
are controlled by `disc(L)²`, by `M · δ` where `δ` is the `j`-th leading minor of `Z`, and by the
**frame modulus** `S.frameModulus j Z = M · det(Y Yᴴ)`, where `Y` consists of the first `j` rows
of `Z` completed by rows of `1`.

This file defines `discriminantBound` and `frameModulus` on `TauCeti.SecondMoment.Filling`, proves
the algebraic and integrality properties of `frameModulus`, bounds the generalised indices of
`M · δ` and `S.frameModulus j Z` by `S.discriminantBound ^ 2` under the archimedean minor bound of
near terms, and proves the integral-matrix counting bounds and the combined exponent budget
`b ^ (2000 n⁶ (l + 1) f)` for the three rounds.

## Main definitions

* `TauCeti.SecondMoment.Filling.discriminantBound`: the threshold `b ^ ((ϱ + 1) ^ 3 * f)` for
  lattice discriminants.
* `TauCeti.SecondMoment.Filling.frameModulus`: the modulus `M · det(Y Yᴴ) ∈ E` associated to a
  cell rank `j : Fin (ϱ + 2)` and a matrix `Z` of frame products, where `Y` is `Z` row-padded to
  `1` from row `j` onward.

## Main results

* `TauCeti.SecondMoment.Filling.frameModulus_eq_mul_mul_star`:
  `S.frameModulus j Z = M · δ · conj δ`, where `δ` is the `j`-th leading minor of `Z`.
* `TauCeti.SecondMoment.Filling.frameModulus_ne_zero`: `S.frameModulus j Z ≠ 0` when the `j`-th
  leading minor of `Z` is nonzero.
* `TauCeti.SecondMoment.Filling.isIntegral_frameModulus`, `frameModulus_mem_integralAdeles`:
  `S.frameModulus j Z` is an algebraic integer (hence an integral finite adele) when `Z` has
  integral entries.
* `TauCeti.SecondMoment.Filling.genIndex_algebraMap_le_discriminantBound_sq`,
  `genIndex_algebraMap_M_mul_le_discriminantBound_sq`,
  `genIndex_algebraMap_frameModulus_le_discriminantBound_sq`: under the archimedean bound
  `v δ ^ 2 ≤ b ^ (270 n²)` at every infinite place `v`, both `M · δ` and `S.frameModulus j Z` have
  generalised index at most `S.discriminantBound ^ 2 = b ^ (2 n³ f)`.
* `TauCeti.SecondMoment.Filling.encard_integral_vectors_le`, `encard_frameProducts_le`,
  `encard_sharedVectors_le`: counting bounds for integral vectors, frame-product matrices, and
  shared-vector matrices with bounded conjugates.
* `TauCeti.SecondMoment.Filling.card_cellRank_le`, `frameCount_rounds_le`: the cell-rank bound
  `ϱ + 2 ≤ b ^ (2 f)` and the combined three-round budget `≤ b ^ (2000 n⁶ (l + 1) f)`.

## References

* Adapted from `New.Filling.discriminantBound` (`New/Spanning/RemainingTerms/Data.lean`),
  `New.Filling.frameModulus` and `New.Filling.frameModulus_ne_zero`
  (`New/Spanning/RemainingTerms/FrameCount.lean`),
  `New.Filling.frameModulus_mem_integralAdeles_of_isIntegral`,
  `New.Filling.IsNear.genIndex_M_mul_leadingMinor_le`, and
  `New.Filling.IsNear.genIndex_frameModulus_le` (`New/Spanning/RemainingTerms/FrameParts.lean`),
  and `New.Filling.IsFrameSet.encard_range_frameProducts_le`,
  `New.Filling.IsFrameSet.encard_range_sharedVectors_le`,
  `New.Filling.varrho_add_two_le_b_pow`, and the exponent combination in
  `New.Filling.IsFrameSet.encard_le` (`New/Spanning/RemainingTerms/FramesOverLattice.lean`) in
  [lsernau/grh-lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207),
  Apache 2.0, Copyright 2026 Anthropic PBC.
-/

public section

open IsDedekindDomain Matrix NumberField NumberField.IsCMField NumberField.FiniteAdeleRing
open scoped NumberField.AdeleRing

namespace TauCeti.SecondMoment.Filling

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ϱ : ℕ}
  {κ : Type*} [Fintype κ] [DecidableEq κ]
  [MeasurableSpace (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))]
  {μ μq : MeasureTheory.Measure (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))}
  (S : Filling E ϱ κ μ μq)

/-! ### Discriminant bound -/

/-- The discriminant threshold `b ^ ((ϱ + 1) ^ 3 * f)` for lattices of small discriminant, where
`b = S.b`, `ϱ + 1` is the frame length, and `f` is the number of infinite places of `E`. -/
noncomputable def discriminantBound : ℝ :=
  S.b ^ ((ϱ + 1) ^ 3 * Fintype.card (InfinitePlace E))

/-- The defining formula of `TauCeti.SecondMoment.Filling.discriminantBound`. -/
theorem discriminantBound_def :
    S.discriminantBound = S.b ^ ((ϱ + 1) ^ 3 * Fintype.card (InfinitePlace E)) :=
  (rfl)

/-- `1 ≤ S.discriminantBound`. -/
theorem one_le_discriminantBound : 1 ≤ S.discriminantBound :=
  one_le_pow₀ (by linarith [S.thousand_le_b])

/-- `0 < S.discriminantBound`. -/
theorem discriminantBound_pos : 0 < S.discriminantBound :=
  lt_of_lt_of_le zero_lt_one S.one_le_discriminantBound

/-- `S.discriminantBound ^ 2 = b ^ (2 * (ϱ + 1) ^ 3 * f)`. -/
theorem discriminantBound_sq :
    S.discriminantBound ^ 2 = S.b ^ (2 * (ϱ + 1) ^ 3 * Fintype.card (InfinitePlace E)) := by
  rw [discriminantBound_def, ← pow_mul]
  congr 1
  ring

/-! ### Frame modulus -/

/-- The **frame modulus** `M · det(Y Yᴴ) ∈ E` for a cell rank `j : Fin (ϱ + 2)` and a matrix
`Z : Matrix (Fin (ϱ + 1)) (Fin (ϱ + 1)) E`, where `Y` keeps the first `j` rows of `Z` and
replaces all remaining rows by the corresponding rows of `1`. -/
noncomputable def frameModulus (j : Fin (ϱ + 2))
    (Z : Matrix (Fin (ϱ + 1)) (Fin (ϱ + 1)) E) : E :=
  let Y := Matrix.rowPad (fun a : Fin (ϱ + 1) ↦ (a : ℕ) < j) Z
  (S.M : E) * (Y * Yᴴ).det

/-- The defining formula of `TauCeti.SecondMoment.Filling.frameModulus`. -/
theorem frameModulus_def (j : Fin (ϱ + 2)) (Z : Matrix (Fin (ϱ + 1)) (Fin (ϱ + 1)) E) :
    S.frameModulus j Z =
      (S.M : E) *
        (Matrix.rowPad (fun a : Fin (ϱ + 1) ↦ (a : ℕ) < j) Z *
          (Matrix.rowPad (fun a : Fin (ϱ + 1) ↦ (a : ℕ) < j) Z)ᴴ).det :=
  (rfl)

/-- The frame modulus equals `M · δ · star δ`, where `δ` is the `j`-th leading principal minor
of `Z`. -/
theorem frameModulus_eq_mul_mul_star (j : Fin (ϱ + 2))
    (Z : Matrix (Fin (ϱ + 1)) (Fin (ϱ + 1)) E) :
    S.frameModulus j Z =
      (S.M : E) *
        ((Z.submatrix (Fin.castLE (Nat.lt_succ_iff.mp j.isLt))
            (Fin.castLE (Nat.lt_succ_iff.mp j.isLt))).det *
          star (Z.submatrix (Fin.castLE (Nat.lt_succ_iff.mp j.isLt))
            (Fin.castLE (Nat.lt_succ_iff.mp j.isLt))).det) := by
  rw [frameModulus_def, Matrix.det_mul, Matrix.det_conjTranspose,
    Matrix.det_rowPad_lt (Nat.lt_succ_iff.mp j.isLt)]

/-- The frame modulus is nonzero whenever the `j`-th leading principal minor of `Z` is nonzero. -/
theorem frameModulus_ne_zero {j : Fin (ϱ + 2)} {Z : Matrix (Fin (ϱ + 1)) (Fin (ϱ + 1)) E}
    (hminor : (Z.submatrix (Fin.castLE (Nat.lt_succ_iff.mp j.isLt))
      (Fin.castLE (Nat.lt_succ_iff.mp j.isLt))).det ≠ 0) :
    S.frameModulus j Z ≠ 0 := by
  rw [frameModulus_eq_mul_mul_star]
  have hM : (S.M : E) ≠ 0 := by
    simp only [Filling.M, Nat.cast_mul, ne_eq, mul_eq_zero, Nat.cast_eq_zero, not_or]
    exact ⟨(S.prime_p 0).ne_zero, (S.prime_p 1).ne_zero⟩
  exact mul_ne_zero hM (mul_ne_zero hminor (star_ne_zero.mpr hminor))

/-- If `Z` has integral entries, then `S.frameModulus j Z` is an algebraic integer. -/
theorem isIntegral_frameModulus {j : Fin (ϱ + 2)} {Z : Matrix (Fin (ϱ + 1)) (Fin (ϱ + 1)) E}
    (hZ : ∀ a b, IsIntegral ℤ (Z a b)) : IsIntegral ℤ (S.frameModulus j Z) := by
  rw [frameModulus_eq_mul_mul_star]
  have hdet : IsIntegral ℤ (Z.submatrix (Fin.castLE (Nat.lt_succ_iff.mp j.isLt))
      (Fin.castLE (Nat.lt_succ_iff.mp j.isLt))).det := by
    rw [Matrix.det_apply]
    exact IsIntegral.sum _ fun σ _ ↦
      IsIntegral.zsmul (IsIntegral.prod _ fun i _ ↦ hZ _ _) _
  have hstar : IsIntegral ℤ (star (Z.submatrix (Fin.castLE (Nat.lt_succ_iff.mp j.isLt))
      (Fin.castLE (Nat.lt_succ_iff.mp j.isLt))).det) :=
    hdet.map (starRingEnd E).toIntAlgHom
  exact (isIntegral_natCast _).mul (hdet.mul hstar)

/-- If `Z` has integral entries, then `S.frameModulus j Z` lies in the integral finite adeles. -/
theorem frameModulus_mem_integralAdeles {j : Fin (ϱ + 2)}
    {Z : Matrix (Fin (ϱ + 1)) (Fin (ϱ + 1)) E} (hZ : ∀ a b, IsIntegral ℤ (Z a b)) :
    algebraMap E 𝔸ᶠ[E] (S.frameModulus j Z) ∈
      IsDedekindDomain.FiniteAdeleRing.integralAdeles (𝓞 E) E :=
  (IsDedekindDomain.FiniteAdeleRing.algebraMap_mem_integralAdeles_iff _).2
    ⟨⟨S.frameModulus j Z, S.isIntegral_frameModulus hZ⟩, rfl⟩

/-! ### Generalised-index bounds for the moduli -/

/-- If `x ∈ E` satisfies `v x ^ 2 ≤ b ^ (2 (ϱ + 1) ^ 3)` at every infinite place `v`, then its
generalised index is at most `S.discriminantBound ^ 2 = b ^ (2 (ϱ + 1) ^ 3 f)`. -/
theorem genIndex_algebraMap_le_discriminantBound_sq {x : E}
    (hx : ∀ v : InfinitePlace E, v x ^ 2 ≤ S.b ^ (2 * (ϱ + 1) ^ 3)) :
    (genIndex E (algebraMap E 𝔸ᶠ[E] x) : ℝ) ≤ S.discriminantBound ^ 2 := by
  have hnorm : (genIndex E (algebraMap E 𝔸ᶠ[E] x) : ℝ) = ∏ v : InfinitePlace E, v x ^ 2 := by
    rw [genIndex_algebraMap, ← InfinitePlace.prod_eq_abs_norm]
    exact Finset.prod_congr rfl fun v _ ↦ by rw [IsTotallyComplex.mult_eq]
  rw [hnorm, discriminantBound_sq, pow_mul]
  calc ∏ v : InfinitePlace E, v x ^ 2
      ≤ ∏ _v : InfinitePlace E, S.b ^ (2 * (ϱ + 1) ^ 3) := by
        gcongr with v _
        exact hx v
    _ = (S.b ^ (2 * (ϱ + 1) ^ 3)) ^ Fintype.card (InfinitePlace E) := by
        rw [Finset.prod_const, Finset.card_univ]

/-- If `δ ∈ E` satisfies `v δ ^ 2 ≤ b ^ (270 (ϱ + 1) ^ 2)` at every infinite place `v`, then the
generalised index of `M · δ` is at most `S.discriminantBound ^ 2 = b ^ (2 (ϱ + 1) ^ 3 f)`. -/
theorem genIndex_algebraMap_M_mul_le_discriminantBound_sq {δ : E}
    (hδ : ∀ v : InfinitePlace E, v δ ^ 2 ≤ S.b ^ (270 * (ϱ + 1) ^ 2)) :
    (genIndex E (algebraMap E 𝔸ᶠ[E] ((S.M : E) * δ)) : ℝ) ≤ S.discriminantBound ^ 2 := by
  have hb : 1 ≤ S.b := by linarith [S.thousand_le_b]
  have hexp : 23 * 2 + 270 * (ϱ + 1) ^ 2 ≤ 2 * (ϱ + 1) ^ 3 := by
    have hϱ := S.ten_pow_five_le
    nlinarith [pow_pos (Nat.succ_pos ϱ) 2]
  refine S.genIndex_algebraMap_le_discriminantBound_sq fun v ↦ ?_
  calc v ((S.M : E) * δ) ^ 2
      = (S.M : ℝ) ^ 2 * v δ ^ 2 := by simp [map_mul, mul_pow]
    _ ≤ (S.b ^ 23) ^ 2 * S.b ^ (270 * (ϱ + 1) ^ 2) :=
        mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) S.M_mem_Icc.2 2) (hδ v)
          (sq_nonneg _) (by positivity)
    _ ≤ S.b ^ (2 * (ϱ + 1) ^ 3) := by
        rw [← pow_mul, ← pow_add]
        exact pow_le_pow_right₀ hb hexp

/-- If the `j`-th leading principal minor `δ` of `Z` satisfies `v δ ^ 2 ≤ b ^ (270 (ϱ + 1) ^ 2)`
at every infinite place `v`, then the generalised index of `S.frameModulus j Z` is at most
`S.discriminantBound ^ 2 = b ^ (2 (ϱ + 1) ^ 3 f)`. -/
theorem genIndex_algebraMap_frameModulus_le_discriminantBound_sq {j : Fin (ϱ + 2)}
    {Z : Matrix (Fin (ϱ + 1)) (Fin (ϱ + 1)) E}
    (hminor : ∀ v : InfinitePlace E,
      v (Z.submatrix (Fin.castLE (Nat.lt_succ_iff.mp j.isLt))
        (Fin.castLE (Nat.lt_succ_iff.mp j.isLt))).det ^ 2 ≤ S.b ^ (270 * (ϱ + 1) ^ 2)) :
    (genIndex E (algebraMap E 𝔸ᶠ[E] (S.frameModulus j Z)) : ℝ) ≤ S.discriminantBound ^ 2 := by
  have hb : 1 ≤ S.b := by linarith [S.thousand_le_b]
  have hexp : 23 * 2 + 270 * (ϱ + 1) ^ 2 * 2 ≤ 2 * (ϱ + 1) ^ 3 := by
    have hϱ := S.ten_pow_five_le
    nlinarith [pow_pos (Nat.succ_pos ϱ) 2]
  refine S.genIndex_algebraMap_le_discriminantBound_sq fun v ↦ ?_
  rw [frameModulus_eq_mul_mul_star]
  set δ := (Z.submatrix (Fin.castLE (Nat.lt_succ_iff.mp j.isLt))
    (Fin.castLE (Nat.lt_succ_iff.mp j.isLt))).det
  have hv : v ((S.M : E) * (δ * star δ)) = (S.M : ℝ) * v δ ^ 2 := by
    simp [map_mul, sq, IsCMField.infinitePlace_complexConj, IsCMField.star_eq_complexConj]
  calc v ((S.M : E) * (δ * star δ)) ^ 2
      = ((S.M : ℝ) * v δ ^ 2) ^ 2 := by rw [hv]
    _ ≤ (S.b ^ 23 * S.b ^ (270 * (ϱ + 1) ^ 2)) ^ 2 :=
        pow_le_pow_left₀ (by positivity)
          (mul_le_mul S.M_mem_Icc.2 (hminor v) (sq_nonneg _) (by positivity)) 2
    _ ≤ S.b ^ (2 * (ϱ + 1) ^ 3) := by
        rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_add]
        exact pow_le_pow_right₀ hb hexp

/-! ### Counting bounds for integral matrices and the three-round budget -/

/-- Any set of integral vectors in `(𝓞 E) ^ ι` whose coordinates have absolute value at most
`S.b ^ m` at every infinite place has at most `b ^ ((m + 1) · 2 · #ι · f)` elements. -/
theorem encard_integral_vectors_le {ι : Type*} [Finite ι] {m : ℕ} {A : Set (ι → 𝓞 E)}
    (hA : ∀ x ∈ A, ∀ i (v : InfinitePlace E), v (x i) ≤ S.b ^ m) :
    A.encard ≤
      ENNReal.ofReal (S.b ^ ((m + 1) * (2 * Nat.card ι * Fintype.card (InfinitePlace E)))) := by
  have hb : 1 ≤ S.b := by linarith [S.thousand_le_b]
  have hfin : A.Finite := RingOfIntegers.finite_of_forall_infinitePlace_le hA
  have hrad : 1 + 2 * S.b ^ m ≤ S.b ^ (m + 1) := by
    nlinarith [pow_succ S.b m, one_le_pow₀ hb (n := m), S.thousand_le_b]
  rw [← hfin.cast_ncard_eq, ENat.toENNReal_coe, ← ENNReal.ofReal_natCast]
  refine ENNReal.ofReal_le_ofReal ?_
  calc (A.ncard : ℝ)
      ≤ (1 + 2 * S.b ^ m) ^ (2 * Nat.card ι * Fintype.card (InfinitePlace E)) :=
        RingOfIntegers.ncard_le_one_add_two_mul_pow hA
    _ ≤ (S.b ^ (m + 1)) ^ (2 * Nat.card ι * Fintype.card (InfinitePlace E)) :=
        pow_le_pow_left₀ (by positivity) hrad _
    _ = S.b ^ ((m + 1) * (2 * Nat.card ι * Fintype.card (InfinitePlace E))) := by
        rw [← pow_mul]

/-- Any set of `(ϱ + 1) × (ϱ + 1)` integral matrices over `𝓞 E` whose entries have absolute value
at most `S.b ^ (134 (ϱ + 1))` at every infinite place has at most `b ^ (270 (ϱ + 1) ^ 3 f)`
elements. -/
theorem encard_frameProducts_le {A : Set (Matrix (Fin (ϱ + 1)) (Fin (ϱ + 1)) (𝓞 E))}
    (hA : ∀ Z ∈ A, ∀ a b (v : InfinitePlace E), v (Z a b) ≤ S.b ^ (134 * (ϱ + 1))) :
    A.encard ≤ ENNReal.ofReal (S.b ^ (270 * (ϱ + 1) ^ 3 * Fintype.card (InfinitePlace E))) := by
  have hb : 1 ≤ S.b := by linarith [S.thousand_le_b]
  let e : Matrix (Fin (ϱ + 1)) (Fin (ϱ + 1)) (𝓞 E) ≃ (Fin (ϱ + 1) × Fin (ϱ + 1) → 𝓞 E) :=
    (Equiv.curry _ _ _).symm
  have hcount := S.encard_integral_vectors_le (A := e '' A) (m := 134 * (ϱ + 1)) fun _ hZ p v ↦ by
    obtain ⟨Z, hZA, rfl⟩ := hZ
    exact hA Z hZA p.1 p.2 v
  rw [e.injective.encard_image] at hcount
  refine hcount.trans (ENNReal.ofReal_le_ofReal (pow_le_pow_right₀ hb ?_))
  rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin]
  have hbase : (134 * (ϱ + 1) + 1) * (2 * ((ϱ + 1) * (ϱ + 1))) ≤ 270 * (ϱ + 1) ^ 3 := by
    have h1 : 134 * (ϱ + 1) + 1 ≤ 135 * (ϱ + 1) := by omega
    calc (134 * (ϱ + 1) + 1) * (2 * ((ϱ + 1) * (ϱ + 1)))
        ≤ 135 * (ϱ + 1) * (2 * ((ϱ + 1) * (ϱ + 1))) := Nat.mul_le_mul_right _ h1
      _ = 270 * (ϱ + 1) ^ 3 := by ring
  calc (134 * (ϱ + 1) + 1) * (2 * ((ϱ + 1) * (ϱ + 1)) * Fintype.card (InfinitePlace E))
      = (134 * (ϱ + 1) + 1) * (2 * ((ϱ + 1) * (ϱ + 1))) * Fintype.card (InfinitePlace E) :=
          (mul_assoc _ _ _).symm
    _ ≤ 270 * (ϱ + 1) ^ 3 * Fintype.card (InfinitePlace E) := Nat.mul_le_mul_right _ hbase

/-- Any set of `ϱ × (ϱ + 1)` integral matrices over `𝓞 E` whose entries have absolute value at most
`S.b ^ (182 (ϱ + 1) ^ 2)` at every infinite place has at most `b ^ (366 (ϱ + 1) ^ 4 f)`
elements. -/
theorem encard_sharedVectors_le {A : Set (Matrix (Fin ϱ) (Fin (ϱ + 1)) (𝓞 E))}
    (hA : ∀ M ∈ A, ∀ a k (v : InfinitePlace E), v (M a k) ≤ S.b ^ (182 * (ϱ + 1) ^ 2)) :
    A.encard ≤ ENNReal.ofReal (S.b ^ (366 * (ϱ + 1) ^ 4 * Fintype.card (InfinitePlace E))) := by
  have hb : 1 ≤ S.b := by linarith [S.thousand_le_b]
  let e : Matrix (Fin ϱ) (Fin (ϱ + 1)) (𝓞 E) ≃ (Fin ϱ × Fin (ϱ + 1) → 𝓞 E) :=
    (Equiv.curry _ _ _).symm
  have hcount := S.encard_integral_vectors_le (A := e '' A) (m := 182 * (ϱ + 1) ^ 2)
    fun _ hM p v ↦ by
      obtain ⟨M, hMA, rfl⟩ := hM
      exact hA M hMA p.1 p.2 v
  rw [e.injective.encard_image] at hcount
  refine hcount.trans (ENNReal.ofReal_le_ofReal (pow_le_pow_right₀ hb ?_))
  rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have hbase : (182 * (ϱ + 1) ^ 2 + 1) * (2 * (ϱ * (ϱ + 1))) ≤ 366 * (ϱ + 1) ^ 4 := by
    have h1 : 182 * (ϱ + 1) ^ 2 + 1 ≤ 183 * (ϱ + 1) ^ 2 := by
      linarith [Nat.one_le_pow 2 (ϱ + 1) (Nat.succ_pos ϱ)]
    have h2 : ϱ * (ϱ + 1) ≤ (ϱ + 1) ^ 2 := by
      rw [sq]
      exact Nat.mul_le_mul_right _ (Nat.le_succ ϱ)
    calc (182 * (ϱ + 1) ^ 2 + 1) * (2 * (ϱ * (ϱ + 1)))
        ≤ 183 * (ϱ + 1) ^ 2 * (2 * (ϱ + 1) ^ 2) :=
          Nat.mul_le_mul h1 (Nat.mul_le_mul_left 2 h2)
      _ = 366 * (ϱ + 1) ^ 4 := by ring
  calc (182 * (ϱ + 1) ^ 2 + 1) * (2 * (ϱ * (ϱ + 1)) * Fintype.card (InfinitePlace E))
      = (182 * (ϱ + 1) ^ 2 + 1) * (2 * (ϱ * (ϱ + 1))) * Fintype.card (InfinitePlace E) :=
          (mul_assoc _ _ _).symm
    _ ≤ 366 * (ϱ + 1) ^ 4 * Fintype.card (InfinitePlace E) := Nat.mul_le_mul_right _ hbase

/-- The number `ϱ + 2` of possible cell ranks is at most `b ^ (2 f)`. -/
theorem card_cellRank_le : ((ϱ + 2 : ℕ) : ℝ) ≤ S.b ^ (2 * Fintype.card (InfinitePlace E)) := by
  have hb : 1 ≤ S.b := by linarith [S.thousand_le_b]
  calc ((ϱ + 2 : ℕ) : ℝ) ≤ S.b ^ 2 := by
        have hsucc := S.succ_le_b
        push_cast at hsucc ⊢
        nlinarith [S.thousand_le_b]
    _ ≤ S.b ^ (2 * Fintype.card (InfinitePlace E)) :=
        pow_le_pow_right₀ hb (Nat.le_mul_of_pos_right 2 Fintype.card_pos)

/-- The combined exponent budget of the three rounds counting frames over a lattice of corank `l`
and discriminant at most `S.discriminantBound`: the product of the cell-rank, frame-product,
shared-vector, and three-round index factors is at most `b ^ (2000 (ϱ + 1) ^ 6 (l + 1) f)`. -/
theorem frameCount_rounds_le (l : ℕ) :
    S.b ^ (2 * Fintype.card (InfinitePlace E)) *
        S.b ^ (270 * (ϱ + 1) ^ 3 * Fintype.card (InfinitePlace E)) *
        S.b ^ (366 * (ϱ + 1) ^ 4 * Fintype.card (InfinitePlace E)) *
        (S.discriminantBound ^ 2) ^ (ϱ + l * (ϱ + 1) + (ϱ + 1) * ϱ) ≤
      S.b ^ (2000 * (ϱ + 1) ^ 6 * (l + 1) * Fintype.card (InfinitePlace E)) := by
  have hb : 1 ≤ S.b := by linarith [S.thousand_le_b]
  rw [discriminantBound_sq, ← pow_mul, ← pow_add, ← pow_add, ← pow_add]
  refine pow_le_pow_right₀ hb ?_
  have hexp :
      2 + 270 * (ϱ + 1) ^ 3 + 366 * (ϱ + 1) ^ 4 +
          2 * (ϱ + 1) ^ 3 * (ϱ + l * (ϱ + 1) + (ϱ + 1) * ϱ) ≤
        2000 * (ϱ + 1) ^ 6 * (l + 1) := by
    have h1 : 1 ≤ (ϱ + 1) ^ 3 := Nat.one_le_pow 3 (ϱ + 1) (Nat.succ_pos ϱ)
    have h2 : (ϱ + 1) ^ 3 ≤ (ϱ + 1) ^ 4 := Nat.pow_le_pow_right (Nat.succ_pos ϱ) (by omega)
    have h3 : (ϱ + 1) ^ 4 ≤ (ϱ + 1) ^ 6 := Nat.pow_le_pow_right (Nat.succ_pos ϱ) (by omega)
    have h4 : (ϱ + 1) ^ 5 ≤ (ϱ + 1) ^ 6 := Nat.pow_le_pow_right (Nat.succ_pos ϱ) (by omega)
    have h5 : 2 * (ϱ + 1) ^ 3 * (ϱ + l * (ϱ + 1) + (ϱ + 1) * ϱ) ≤
        4 * (ϱ + 1) ^ 6 * (l + 1) := by
      have hsub : ϱ + l * (ϱ + 1) + (ϱ + 1) * ϱ ≤ (ϱ + 1) ^ 2 * (2 * (l + 1)) := by nlinarith
      calc 2 * (ϱ + 1) ^ 3 * (ϱ + l * (ϱ + 1) + (ϱ + 1) * ϱ)
          ≤ 2 * (ϱ + 1) ^ 3 * ((ϱ + 1) ^ 2 * (2 * (l + 1))) := Nat.mul_le_mul_left _ hsub
        _ = 4 * (ϱ + 1) ^ 5 * (l + 1) := by ring
        _ ≤ 4 * (ϱ + 1) ^ 6 * (l + 1) := by gcongr
    have h6 : (ϱ + 1) ^ 6 ≤ (ϱ + 1) ^ 6 * (l + 1) :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos l)
    linarith [h1, h2, h3, h5, h6]
  calc 2 * Fintype.card (InfinitePlace E) +
          270 * (ϱ + 1) ^ 3 * Fintype.card (InfinitePlace E) +
          366 * (ϱ + 1) ^ 4 * Fintype.card (InfinitePlace E) +
          2 * (ϱ + 1) ^ 3 * Fintype.card (InfinitePlace E) * (ϱ + l * (ϱ + 1) + (ϱ + 1) * ϱ)
      = (2 + 270 * (ϱ + 1) ^ 3 + 366 * (ϱ + 1) ^ 4 +
          2 * (ϱ + 1) ^ 3 * (ϱ + l * (ϱ + 1) + (ϱ + 1) * ϱ)) *
          Fintype.card (InfinitePlace E) := by ring
    _ ≤ 2000 * (ϱ + 1) ^ 6 * (l + 1) * Fintype.card (InfinitePlace E) :=
        Nat.mul_le_mul_right _ hexp

end TauCeti.SecondMoment.Filling
