/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.CentralPhase
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.CuspFrame
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Unipotent.Covering
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.FirstMinimum

import Mathlib.Data.Fin.Tuple.Sort
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ShortBasis.Minkowski

/-!
# Short cusp frames with covered unipotent radical

Below a bound for the lengths of a short `E`-basis of `E^n` contained in its lattice, a framed
Hermitian space has a cusp: a nonzero matrix `X` of lattice vectors with `X* J X = 0`, with a
complementary matrix `Y` of lattice vectors, such that every point `u` of the adelic unipotent
radical of `x⁻¹ X` is moved by a rational point `γ` of that radical into the set of points within
`δ` of `1` at the infinite places with finite part in the principal level `K(M)`: `γ * u` lies in
that set.

## Main results

* `FramedHermitianSpace.exists_forall_mem_adelicUnipotentRadical_exists_mul_mem_levelBox`: the
  statement above, from `FramedHermitianSpace.exists_short_isotropic_matrix` and
  `FramedHermitianSpace.exists_mem_rationalPoints_mul_mem_levelBox`.
* `FramedHermitianSpace.cuspConst`, `FramedHermitianSpace.exists_covered_cusp_of_firstMinimum_lt`:
  the explicit threshold `λ(V) < (δ / (M · κ(N)²)) ^ n` with `κ(N) = 8 f n · rd_E + 48 n⁶ f² N + 1`
  for a positive integer `N` in the different of `E` and `0 ≤ δ ≤ 1`, giving a covered cusp of size
  `δ` and level `K(M)`.
* `FramedHermitianSpace.exists_covered_cusp_of_mul_firstMinimum_lt_one`: for a natural number
  `M ≠ 0` there is `κ ≥ 1` such that every space with `κ λ(V) < 1` has such a cusp with
  `δ ^ n = κ λ(V)`, where the columns of `X` and `Y` have lengths at most `r` and `R` with
  `r R ≤ δ`, derived from `exists_covered_cusp_of_firstMinimum_lt`.
* `FramedHermitianSpace.exists_level_covered_cusp`: below every open subgroup `K` of `G_f` there
  are a compact open level `J` and `κ ≥ 1` with a cusp covered up to `levelBox s δ J` at every
  space where `κ λ < 1`.

## Attribution

Adapted from `New.cuspConst` (the constant `cuspConst`) and `New.Space.exists_cuspFrame` in
`src/Lib/Adelic/AutomorphicForms/Cuspidality.lean` of leanprover-community/riemann-hypothesis at
`bc0e48a9c6` (Apache 2.0, descended from https://github.com/lsernau/grh-lean), where the bound is
stated for the first minimum and the cusp is packaged as a `New.Space.CuspFrame`; the bound by the
first minimum is adapted from `New.Space.exists_cuspFrame_of_height` in the same file, where it is
stated for the height.
-/

public section

open IsDedekindDomain Matrix Module NumberField
open scoped NumberField.AdeleRing

namespace TauCeti.FramedHermitianSpace

variable {E ι : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype ι] [DecidableEq ι]
  {s : ι → ℤˣ} (V : FramedHermitianSpace E s)

omit [IsCMField E] [DecidableEq ι] in
/-- The covering coefficient `6 n³ [E : ℚ] N M` is at least `1` for `n`, `N`, `M` nonzero. -/
private theorem one_le_covering_coeff [Nonempty ι] {N M : ℕ} (hN : N ≠ 0) (hM : M ≠ 0) :
    (1 : ℝ) ≤ 6 * Fintype.card ι ^ 3 * finrank ℚ E * N * M := by
  have : 6 * Fintype.card ι ^ 3 * finrank ℚ E * N * M ≠ 0 := by
    simp [Module.finrank_pos.ne', hN, hM]
  exact_mod_cast Nat.one_le_iff_ne_zero.2 this

/-- **Cusps with covered radical.** Let `b` be an `E`-basis of `ι → E` contained in the lattice of
`V`, of size `n + 2 = |ι|` and in any order, with lengths `ℓ`, `N` a natural number in the
different of `E`, `M` a natural number and `0 ≤ δ ≤ 1`, and let `c = 6 (n + 2)³ [E : ℚ] N M`. If
`(ℓ (b 0) * ∏ j, ℓ (b j)) ^ 2 < (δ / c) ^ (n + 3)`, which forces `N ≠ 0` and `M ≠ 0`, there are
a nonzero matrix `X` of lattice vectors with `X* J X = 0` and a matrix `Y` of lattice vectors with
`X* J Y = 0` and `Y e + f X* J = 1` for some `e`, `f`, whose columns have lengths at most `r ≤ R`
with `c r R ≤ δ`, such that every `u` in the adelic unipotent radical of `x⁻¹ X` is moved by a
rational point `γ` of that radical into the box: `γ * u` is within `δ` of `1` at every infinite
place, with finite part in `K(M)`. -/
theorem exists_forall_mem_adelicUnipotentRadical_exists_mul_mem_levelBox {n : ℕ}
    (b : Basis (Fin (n + 2)) E (ι → E)) (hb : ∀ i, b i ∈ V.lattice)
    {N : ℕ} (hNd : (N : 𝓞 E) ∈ differentIdeal ℤ (𝓞 E)) {M : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (hsmall : (V.vectorLength (b 0) * ∏ j, V.vectorLength (b j)) ^ 2 <
      (δ / (6 * Fintype.card ι ^ 3 * finrank ℚ E * N * M)) ^ (n + 3)) :
    ∃ (X Y : Matrix ι ι E) (r R : ℝ), X ≠ 0 ∧ Xᴴ * V.gram * X = 0 ∧ Xᴴ * V.gram * Y = 0 ∧
      (∃ e f : Matrix ι ι E, Y * e + f * (Xᴴ * V.gram) = 1) ∧
      (∀ j, X.col j ∈ V.lattice) ∧ (∀ j, Y.col j ∈ V.lattice) ∧
      (∀ j, V.vectorLength (X.col j) ≤ r) ∧ (∀ j, V.vectorLength (Y.col j) ≤ R) ∧ r ≤ R ∧
      6 * Fintype.card ι ^ 3 * finrank ℚ E * N * M * (r * R) ≤ δ ∧
      ∀ u ∈ adelicUnipotentRadical s (V.adelicFrameInvMul X),
        ∃ γ ∈ V.rationalPoints ⊓ adelicUnipotentRadical s (V.adelicFrameInvMul X),
          γ * u ∈ adelicUnitaryGroup.levelBox s δ
            (principalUnitaryLevel E ι (Ideal.span {(M : 𝓞 E)})) := by
  -- `N ≠ 0` and `M ≠ 0`: otherwise the right side of `hsmall` is `0`.
  have hNM : N ≠ 0 ∧ M ≠ 0 := by
    by_contra h
    have h0 : (6 * Fintype.card ι ^ 3 * finrank ℚ E * N * M : ℝ) = 0 := by
      rcases not_and_or.1 h with h | h <;> simp [not_not.1 h]
    rw [h0, div_zero, zero_pow (by omega)] at hsmall
    exact (sq_nonneg _).not_gt hsmall
  obtain ⟨hN, hM⟩ := hNM
  -- Sorting `b` by length keeps `hsmall`: the shortest vector replaces `b 0`.
  set σ := Tuple.sort (V.vectorLength ∘ b)
  set b' := b.reindex σ.symm
  have hb'i (i : Fin (n + 2)) : b' i = b (σ i) := by simp [b', Basis.reindex_apply]
  have hb' (i : Fin (n + 2)) : b' i ∈ V.lattice := hb'i i ▸ hb (σ i)
  have hs' : Monotone (V.vectorLength ∘ b') := fun i j hij ↦ by
    simpa only [Function.comp_apply, hb'i] using Tuple.monotone_sort (V.vectorLength ∘ b) hij
  have hP : 0 ≤ ∏ j, V.vectorLength (b j) := Finset.prod_nonneg fun j _ ↦ V.vectorLength_nonneg _
  have hsmall' : (V.vectorLength (b' 0) * ∏ j, V.vectorLength (b' j)) ^ 2 <
      (δ / (6 * Fintype.card ι ^ 3 * finrank ℚ E * N * M)) ^ (n + 3) := by
    refine lt_of_le_of_lt ?_ hsmall
    have hprod : ∏ j, V.vectorLength (b' j) = ∏ j, V.vectorLength (b j) := by
      simp only [hb'i]
      exact Equiv.prod_comp σ fun j ↦ V.vectorLength (b j)
    have h0 : V.vectorLength (b' 0) ≤ V.vectorLength (b 0) := by
      simpa [hb'i] using hs' (Fin.zero_le (σ.symm 0))
    rw [hprod]
    exact pow_le_pow_left₀ (mul_nonneg (V.vectorLength_nonneg _) hP)
      (mul_le_mul_of_nonneg_right h0 hP) 2
  set c : ℝ := 6 * Fintype.card ι ^ 3 * finrank ℚ E * N * M
  obtain ⟨i₀, -⟩ := Function.ne_iff.1 (b.ne_zero 0)
  have : Nonempty ι := ⟨i₀⟩
  have hc : 1 ≤ c := one_le_covering_coeff hN hM
  have hc0 : 0 < c := zero_lt_one.trans_le hc
  obtain ⟨X, Y, e, f, r, R, hX0, hX, hXY, h_split, hXL, hYL, hXr, hYR, hrR, hrRδ⟩ :=
    V.exists_short_isotropic_matrix b' hb' hs' (div_nonneg hδ hc0.le)
      ((div_le_self hδ hc).trans hδ₁) hsmall'
  have hcrR : c * (r * R) ≤ δ := ((lt_div_iff₀' hc0).1 hrRδ).le
  refine ⟨X, Y, r, R, hX0, hX, hXY, ⟨e, f, h_split⟩, hXL, hYL, hXr, hYR, hrR, hcrR,
    fun u hu ↦ ?_⟩
  rw [Matrix.mul_assoc] at hX hXY
  exact V.exists_mem_rationalPoints_mul_mem_levelBox hN hNd hM hX hXY h_split hXL hYL hrR hXr hYR
    hδ₁ hcrR (V.map_fst_adelicFrameInvMul X) (V.map_snd_adelicFrameInvMul X) hu

/-- A bound `λ(V) < (a / (M * b)) ^ |ι|` forces `M ≠ 0`. -/
theorem ne_zero_of_firstMinimum_lt_div_mul_pow {M : ℕ} {a b : ℝ}
    (h : V.firstMinimum < (a / (M * b)) ^ Fintype.card ι) : M ≠ 0 := by
  rintro rfl
  rcases eq_or_ne (Fintype.card ι) 0 with h0 | h0
  · exact absurd (V.two_le_card_of_firstMinimum_lt_one (by simpa [h0] using h)) (by omega)
  · exact V.firstMinimum_pos.not_gt (by simpa [h0] using h)

end TauCeti.FramedHermitianSpace

namespace TauCeti.FramedHermitianSpace

variable {E : Type} {ι : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype ι]
  [DecidableEq ι]

/-- The explicit constant `κ(N) = 8 f n · rd_E + 48 n⁶ f² N + 1` entering the cusp threshold
`(δ / (M · κ(N)²)) ^ n`, where `f` is the number of infinite places of `E`, `n = |ι|`, and `rd_E`
is the root discriminant of `E`. -/
noncomputable def cuspConst (E ι : Type*) [Field E] [NumberField E] [Fintype ι] (N : ℕ) : ℝ :=
  8 * (Fintype.card (InfinitePlace E) * Fintype.card ι) * rootDiscr E +
    (48 * Fintype.card ι ^ 6 * Fintype.card (InfinitePlace E) ^ 2 * N + 1)

/-- The defining formula `κ(N) = 8 f n · rd_E + 48 n⁶ f² N + 1` of the cusp constant. -/
theorem cuspConst_def (E ι : Type*) [Field E] [NumberField E] [Fintype ι] (N : ℕ) :
    cuspConst E ι N = 8 * (Fintype.card (InfinitePlace E) * Fintype.card ι) * rootDiscr E +
      (48 * Fintype.card ι ^ 6 * Fintype.card (InfinitePlace E) ^ 2 * N + 1) :=
  (rfl)

/-- The cusp constant is at least `1`. -/
theorem one_le_cuspConst (E ι : Type*) [Field E] [NumberField E] [Fintype ι] (N : ℕ) :
    1 ≤ cuspConst E ι N := by
  have hrd : 0 ≤ rootDiscr E := by rw [rootDiscr_def]; positivity
  rw [cuspConst]
  have h1 : 0 ≤ 8 * (Fintype.card (InfinitePlace E) * Fintype.card ι : ℝ) * rootDiscr E := by
    positivity
  have h2 : 0 ≤ 48 * (Fintype.card ι : ℝ) ^ 6 * (Fintype.card (InfinitePlace E) : ℝ) ^ 2 * N := by
    positivity
  linarith

/-- Auxiliary bounds comparing the two summands of `cuspConst` with `f · n · rd_E` and the covering
constant `6 n³ [E : ℚ] N M`. They hold for every number field `E`, as `[E : ℚ] ≤ 2 f`. -/
private theorem cuspConst_bounds {E ι : Type*} [Field E] [NumberField E] [Fintype ι] {N M : ℕ} :
    (Fintype.card (InfinitePlace E) * Fintype.card ι : ℝ) * rootDiscr E ≤ cuspConst E ι N ∧
      6 * (Fintype.card ι : ℝ) ^ 3 * (finrank ℚ E : ℝ) * N * M ≤ M * cuspConst E ι N := by
  have hrd : 0 ≤ rootDiscr E := by rw [rootDiscr_def]; positivity
  have hfin : (finrank ℚ E : ℝ) ≤ 2 * Fintype.card (InfinitePlace E) := by
    have h₁ := InfinitePlace.card_add_two_mul_card_eq_rank E
    have h₂ := InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces E
    exact_mod_cast (by omega : finrank ℚ E ≤ 2 * Fintype.card (InfinitePlace E))
  have hn36 : (Fintype.card ι : ℝ) ^ 3 ≤ (Fintype.card ι : ℝ) ^ 6 := by
    rw [show (Fintype.card ι : ℝ) ^ 6 = ((Fintype.card ι : ℝ) ^ 3) ^ 2 by rw [← pow_mul]]
    exact_mod_cast Nat.le_self_pow two_ne_zero _
  have h1 : 0 ≤ (Fintype.card (InfinitePlace E) * Fintype.card ι : ℝ) * rootDiscr E := by
    positivity
  have h2 : 0 ≤ 48 * (Fintype.card ι : ℝ) ^ 6 * (Fintype.card (InfinitePlace E) : ℝ) ^ 2 * N := by
    positivity
  refine ⟨by rw [cuspConst]; linarith, ?_⟩
  have hf : (Fintype.card (InfinitePlace E) : ℝ) ≤ Fintype.card (InfinitePlace E) ^ 2 := by
    exact_mod_cast Nat.le_self_pow two_ne_zero _
  calc 6 * (Fintype.card ι : ℝ) ^ 3 * (finrank ℚ E : ℝ) * N * M
      ≤ 6 * (Fintype.card ι : ℝ) ^ 6 * (2 * (Fintype.card (InfinitePlace E) : ℝ) ^ 2) * N * M := by
        gcongr
        exact hfin.trans (by gcongr)
    _ = M * (12 * (Fintype.card ι : ℝ) ^ 6 * (Fintype.card (InfinitePlace E) : ℝ) ^ 2 * N) := by
        ring
    _ ≤ M * cuspConst E ι N := by
        rw [cuspConst]
        gcongr
        linarith

/-- **Explicit covered cusps below the cusp threshold.** Let `N ≠ 0` lie in the different of `E`,
let `M : ℕ`, and let `0 ≤ δ ≤ 1`. If `λ(V) < (δ / (M · κ(N)²)) ^ n` with `κ(N) = cuspConst E ι N`
(which forces `M ≠ 0` and `0 < δ`), there are a nonzero matrix `X` of lattice vectors with
`Xᴴ J X = 0` and a matrix `Y` of lattice vectors with `Xᴴ J Y = 0` and `Y e + f Xᴴ J = 1`, whose
columns have lengths at most `r ≤ R` with `r R ≤ δ`, such that every `u` in the adelic unipotent
radical of `x⁻¹ X` is moved by a rational point `γ` of that radical into `levelBox s δ K(M)`. -/
theorem exists_covered_cusp_of_firstMinimum_lt {s : ι → ℤˣ} (V : FramedHermitianSpace E s)
    {N : ℕ} (hN : N ≠ 0) (hNd : (N : 𝓞 E) ∈ differentIdeal ℤ (𝓞 E))
    {M : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (hshort : V.firstMinimum < (δ / (M * cuspConst E ι N ^ 2)) ^ Fintype.card ι) :
    ∃ (X Y : Matrix ι ι E) (r R : ℝ), X ≠ 0 ∧ Xᴴ * V.gram * X = 0 ∧
      Xᴴ * V.gram * Y = 0 ∧ (∃ e f : Matrix ι ι E, Y * e + f * (Xᴴ * V.gram) = 1) ∧
      (∀ j, X.col j ∈ V.lattice) ∧ (∀ j, Y.col j ∈ V.lattice) ∧
      (∀ j, V.vectorLength (X.col j) ≤ r) ∧ (∀ j, V.vectorLength (Y.col j) ≤ R) ∧
      r ≤ R ∧ r * R ≤ δ ∧
      ∀ u ∈ adelicUnipotentRadical s (V.adelicFrameInvMul X),
        ∃ γ ∈ V.rationalPoints ⊓ adelicUnipotentRadical s (V.adelicFrameInvMul X),
          γ * u ∈ adelicUnitaryGroup.levelBox s δ
            (principalUnitaryLevel E ι (Ideal.span {(M : 𝓞 E)})) := by
  set κ : ℝ := cuspConst E ι N
  have hκ : 1 ≤ κ := one_le_cuspConst E ι N
  have hmin := V.firstMinimum_pos
  have hM : M ≠ 0 := V.ne_zero_of_firstMinimum_lt_div_mul_pow hshort
  have hM1 : (1 : ℝ) ≤ M := Nat.one_le_cast.2 (Nat.pos_of_ne_zero hM)
  have hlt1 : V.firstMinimum < 1 := hshort.trans_le (pow_le_one₀ (by positivity)
    ((div_le_one (by positivity)).2 (hδ₁.trans (one_le_mul_of_one_le_of_one_le hM1
      (one_le_pow₀ hκ)))))
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' (V.two_le_card_of_firstMinimum_lt_one hlt1)
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨b, hb, -, hb₀, hprod⟩ := V.exists_basis_mem_lattice_prod_vectorLength_sq_le hm
  obtain ⟨hfn_le, hc_le⟩ := cuspConst_bounds (E := E) (ι := ι) (N := N) (M := M)
  set c : ℝ := 6 * Fintype.card ι ^ 3 * finrank ℚ E * N * M
  have hc1 : 1 ≤ c := one_le_covering_coeff hN hM
  have hrd : 0 ≤ rootDiscr E := by rw [rootDiscr_def]; positivity
  have hsmall : (V.vectorLength (b 0) * ∏ j, V.vectorLength (b j)) ^ 2 < (δ / c) ^ (m + 3) :=
    calc (V.vectorLength (b 0) * ∏ j, V.vectorLength (b j)) ^ 2
        = V.firstMinimum ^ 2 * (∏ j, V.vectorLength (b j)) ^ 2 := by rw [hb₀ hlt1, mul_pow]
      _ < ((δ / (M * κ ^ 2)) ^ Fintype.card ι) ^ 2 * κ ^ Fintype.card ι :=
          lt_of_le_of_lt (mul_le_mul_of_nonneg_left
              (hprod.trans (pow_le_pow_left₀ (by positivity) hfn_le _)) (sq_nonneg _))
            (mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hshort hmin.le two_ne_zero)
              (pow_pos (zero_lt_one.trans_le hκ) _))
      _ = ((δ / (M * κ ^ 2)) ^ 2 * κ) ^ Fintype.card ι := by
          rw [← pow_mul, mul_comm (Fintype.card ι) 2, pow_mul, ← mul_pow]
      _ ≤ ((δ / (M * κ)) ^ 2) ^ Fintype.card ι := pow_le_pow_left₀ (by positivity) (by
          rw [show (δ / (M * κ ^ 2)) ^ 2 * κ = (δ / (M * κ)) ^ 2 / κ by field_simp]
          exact div_le_self (by positivity) hκ) _
      _ = (δ / (M * κ)) ^ (2 * Fintype.card ι) := by rw [← pow_mul]
      _ ≤ (δ / (M * κ)) ^ (m + 3) := pow_le_pow_of_le_one (by positivity)
          ((div_le_one (by positivity)).2 (hδ₁.trans (one_le_mul_of_one_le_of_one_le hM1 hκ)))
          (by omega)
      _ ≤ (δ / c) ^ (m + 3) :=
          pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left hδ (by positivity) hc_le) _
  obtain ⟨X, Y, r, R, hX, hXX, hXY, hsplit, hXL, hYL, hXr, hYR, hrR, hc, hcover⟩ :=
    V.exists_forall_mem_adelicUnipotentRadical_exists_mul_mem_levelBox b hb hNd hδ hδ₁ hsmall
  exact ⟨X, Y, r, R, hX, hXX, hXY, hsplit, hXL, hYL, hXr, hYR, hrR,
    le_of_mul_le_of_one_le (by rwa [mul_comm] at hc) hδ hc1, hcover⟩

variable (E ι) in
/-- **Covered cusps at the points of large height.** For a natural number `M ≠ 0` there is `κ ≥ 1`
with the following property. If `κ λ(V) < 1`, there are `0 < δ ≤ 1` with `δ ^ n = κ λ(V)`, a
nonzero matrix `X` of lattice vectors with `X* J X = 0` and a matrix `Y` of lattice vectors with
`X* J Y = 0` and `Y e + f X* J = 1` for some `e`, `f`, whose columns have lengths at most `r` and
`R` with `r R ≤ δ`, such that the adelic unipotent radical of `x⁻¹ X` is covered, up to
`levelBox s δ K(M)`, by its rational points. -/
theorem exists_covered_cusp_of_mul_firstMinimum_lt_one {M : ℕ} (hM : M ≠ 0) :
    ∃ κ : ℝ, 1 ≤ κ ∧ ∀ {s : ι → ℤˣ} (V : FramedHermitianSpace E s), κ * V.firstMinimum < 1 →
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ δ ^ Fintype.card ι = κ * V.firstMinimum ∧
        ∃ (X Y : Matrix ι ι E) (r R : ℝ), X ≠ 0 ∧ Xᴴ * V.gram * X = 0 ∧
          Xᴴ * V.gram * Y = 0 ∧ (∃ e f : Matrix ι ι E, Y * e + f * (Xᴴ * V.gram) = 1) ∧
          (∀ j, X.col j ∈ V.lattice) ∧ (∀ j, Y.col j ∈ V.lattice) ∧
          (∀ j, V.vectorLength (X.col j) ≤ r) ∧ (∀ j, V.vectorLength (Y.col j) ≤ R) ∧
          r * R ≤ δ ∧
          ∀ u ∈ adelicUnipotentRadical s (V.adelicFrameInvMul X),
            ∃ γ ∈ V.rationalPoints ⊓ adelicUnipotentRadical s (V.adelicFrameInvMul X),
              γ * u ∈ adelicUnitaryGroup.levelBox s δ
                (principalUnitaryLevel E ι (Ideal.span {(M : 𝓞 E)})) := by
  -- `N` is the norm of the different of `E`.
  obtain ⟨N, hN, hNd⟩ : ∃ N : ℕ, N ≠ 0 ∧ (N : 𝓞 E) ∈ differentIdeal ℤ (𝓞 E) :=
    ⟨_, by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact differentIdeal_ne_bot, Ideal.absNorm_mem _⟩
  set c : ℝ := M * cuspConst E ι N ^ 2
  have hc : 1 ≤ c :=
    one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 (Nat.pos_of_ne_zero hM))
      (one_le_pow₀ (one_le_cuspConst E ι N))
  set κ : ℝ := 2 * c ^ Fintype.card ι
  have hκ : 1 ≤ κ := by nlinarith [one_le_pow₀ hc (n := Fintype.card ι)]
  refine ⟨κ, hκ, fun {s} V hV ↦ ?_⟩
  have hmin := V.firstMinimum_pos
  have hlt1 : V.firstMinimum < 1 := (le_mul_of_one_le_left hmin.le hκ).trans_lt hV
  have hn₀ : Fintype.card ι ≠ 0 := by have := V.two_le_card_of_firstMinimum_lt_one hlt1; omega
  set δ : ℝ := (κ * V.firstMinimum) ^ (Fintype.card ι : ℝ)⁻¹
  have hδ : 0 < δ := Real.rpow_pos_of_pos (mul_pos (zero_lt_one.trans_le hκ) hmin) _
  have hδ₁ : δ ≤ 1 := Real.rpow_le_one (by positivity) hV.le (by positivity)
  have hδ_pow : δ ^ Fintype.card ι = κ * V.firstMinimum :=
    Real.rpow_inv_natCast_pow (by positivity) hn₀
  have hshort : V.firstMinimum < (δ / c) ^ Fintype.card ι := by
    rw [div_pow, hδ_pow, lt_div_iff₀ (pow_pos (zero_lt_one.trans_le hc) _)]
    nlinarith [pow_pos (zero_lt_one.trans_le hc) (Fintype.card ι)]
  obtain ⟨X, Y, r, R, hX, hXX, hXY, hsplit, hXL, hYL, hXr, hYR, -, hrR, hcover⟩ :=
    V.exists_covered_cusp_of_firstMinimum_lt hN hNd hδ.le hδ₁ hshort
  exact ⟨δ, hδ, hδ₁, hδ_pow, X, Y, r, R, hX, hXX, hXY, hsplit, hXL, hYL, hXr, hYR, hrR, hcover⟩

variable (E ι) in
/-- **A level with covered cusps.** For an open subgroup `K` of `G_f` there are a compact open
subgroup `J ≤ K` and `κ ≥ 1` such that every space `V` with `κ λ(V) < 1` has a cusp `X`,
`0 < δ ≤ 1` with `δ ^ n = κ λ(V)` and the data of `exists_covered_cusp_of_mul_firstMinimum_lt_one`,
whose adelic unipotent radical is covered by its rational points up to `levelBox s δ J`. -/
theorem exists_level_covered_cusp (K : OpenSubgroup (finiteAdelicUnitaryGroup E ι)) :
    ∃ J : Subgroup (finiteAdelicUnitaryGroup E ι), IsOpen (J : Set (finiteAdelicUnitaryGroup E ι)) ∧
      IsCompact (J : Set (finiteAdelicUnitaryGroup E ι)) ∧ J ≤ K.toSubgroup ∧
      ∃ κ : ℝ, 1 ≤ κ ∧ ∀ {s : ι → ℤˣ} (V : FramedHermitianSpace E s), κ * V.firstMinimum < 1 →
        ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ δ ^ Fintype.card ι = κ * V.firstMinimum ∧
          ∃ (X Y : Matrix ι ι E) (r R : ℝ), X ≠ 0 ∧ Xᴴ * V.gram * X = 0 ∧
            Xᴴ * V.gram * Y = 0 ∧ (∃ e f : Matrix ι ι E, Y * e + f * (Xᴴ * V.gram) = 1) ∧
            (∀ j, X.col j ∈ V.lattice) ∧ (∀ j, Y.col j ∈ V.lattice) ∧
            (∀ j, V.vectorLength (X.col j) ≤ r) ∧ (∀ j, V.vectorLength (Y.col j) ≤ R) ∧
            r * R ≤ δ ∧
            ∀ u ∈ adelicUnipotentRadical s (V.adelicFrameInvMul X),
              ∃ γ ∈ V.rationalPoints ⊓ adelicUnipotentRadical s (V.adelicFrameInvMul X),
                γ * u ∈ adelicUnitaryGroup.levelBox s δ J := by
  obtain ⟨M, hM, hMK⟩ :=
    (hasBasis_nhds_one_principalUnitaryLevel_natCast (E := E) (ι := ι)).mem_iff.1 K.mem_nhds_one
  have hJ := isUnitaryLevel_principalUnitaryLevel (E := E) (ι := ι)
    (N := Ideal.span {(M : 𝓞 E)}) (by simpa using hM)
  exact ⟨_, hJ.isOpen, hJ.isCompact, fun _ hk ↦ hMK hk,
    exists_covered_cusp_of_mul_firstMinimum_lt_one E ι hM⟩

end TauCeti.FramedHermitianSpace
