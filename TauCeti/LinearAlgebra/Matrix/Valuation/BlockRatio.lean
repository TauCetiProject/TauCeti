/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.RingTheory.Valuation.Basic

import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.LinearAlgebra.Matrix.Submatrix.Inverse

/-!
# Integral block ratios and annihilating rows

Let `v` be a valuation on a field `K`, let `ι : r ↪ n` be an embedding of finite index types, and
let `x` be an `n × r` matrix over `K`. Write `x' = x.submatrix ι id` for the square block of the
rows `ι` of `x` and `x''` for the block of the other rows. When `x'` is invertible, the rows `ι` of
`x * x'⁻¹` form the identity matrix and its other rows form `x'' x'⁻¹`.

* `x` has an *integral block ratio* (`Matrix.HasIntegralBlockRatio`) if `x'` is invertible and
  every entry of `x * x'⁻¹` has valuation at most `1`;
* `x` has a *small block ratio* (`Matrix.HasSmallBlockRatio`) if `x'` is invertible and every
  entry of `x'' x'⁻¹` has valuation less than `1`.

An *annihilating row* of `x` along `ι` (`Matrix.IsAnnihilatingRow`) is a row `l` with `l x = 0`,
all of whose entries have valuation at most `1`, and with some entry `l (ι b)` of valuation `1`.
When `v` is the valuation of a local field, this says that `l` is integral and that its block
`l ∘ ι` is nonzero modulo the maximal ideal.

An annihilating row exists exactly when `x` has no small block ratio, and an annihilating row
whose entries outside `ι` have valuation less than `1` exists exactly when `x` has no integral
block ratio. The proof normalises a row of the left kernel of `x` by an entry of largest
valuation: the row `(λ, 0)` with `λ x' = 0` if `x'` is singular, and otherwise a row
`(x'' x'⁻¹)_a - e_a` of the matrix `(x'' x'⁻¹, -1)`. Annihilating rows produce elements
`1 + u l` that fix `x` (`Matrix.one_add_vecMulVec_mul_eq_self` in
`TauCeti.LinearAlgebra.Matrix.OneSubVecMulVec`).

Conversely, a square matrix `N` such that `1 + M N` is invertible for every matrix `M` with entries
of valuation at most `1` has all its entries of valuation less than `1`
(`Matrix.valuation_lt_one_of_forall_isUnit_det`): an entry `N a b` of valuation at least `1` gives
the rank one matrix `M = -(N a b)⁻¹ E_{b a}` with `det (1 + M N) = 0`.

## Main definitions

* `Matrix.HasIntegralBlockRatio`, `Matrix.HasSmallBlockRatio`: the two block ratio conditions,
  unfolded by `Matrix.hasIntegralBlockRatio_iff` and `Matrix.hasSmallBlockRatio_iff`.
* `Matrix.IsAnnihilatingRow`: an integral row annihilating `x` whose block `l ∘ ι` has an entry
  of valuation `1`.

## Main statements

* `Matrix.exists_isAnnihilatingRow_iff_not_hasSmallBlockRatio`: `x` has an annihilating row if
  and only if it has no small block ratio.
* `Matrix.exists_isAnnihilatingRow_iff_not_hasIntegralBlockRatio`: `x` has an annihilating row
  whose entries outside `ι` have valuation less than `1` if and only if it has no integral block
  ratio.
* `Matrix.valuation_lt_one_of_forall_isUnit_det`: if `1 + M N` is invertible for every `M` with
  entries of valuation at most `1`, then every entry of `N` has valuation less than `1`.

## References

The annihilating rows are the local step of the bottom of the tower in the community Lean proof of
the Riemann hypothesis for Dirichlet L-functions: leanprover-community/riemann-hypothesis at
bc0e48a9c6, `src/New/OneLift/FalseLifts/BottomOfTower.lean` (`New.HasIntegralBlockRatio`,
`New.IsAnnihilatingRow`, `New.exists_isAnnihilatingRow_of_not_hasIntegralBlockRatio`,
`New.rowShear`), Apache-2.0, descending from lsernau/grh-lean. There the field is the completion
of a number field at a finite place and a proposition selects one of the two block ratio
conditions; here `v` is any valuation on a field, the two conditions are separate, and both
statements are equivalences.
-/

public section

open Finset

namespace Matrix

variable {K Γ₀ r n : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀] [Fintype r]
  [DecidableEq r] [Fintype n] (v : Valuation K Γ₀) (ι : r ↪ n)

/-- An `n × r` matrix `x` has an integral block ratio along `ι : r ↪ n` for the valuation `v` if
the block `x' = x.submatrix ι id` of its rows `ι` is invertible and every entry of `x * x'⁻¹` has
valuation at most `1`. -/
def HasIntegralBlockRatio (x : Matrix n r K) : Prop :=
  IsUnit (x.submatrix ι id).det ∧ ∀ a b, v ((x * (x.submatrix ι id)⁻¹) a b) ≤ 1

/-- An `n × r` matrix `x` has a small block ratio along `ι : r ↪ n` for the valuation `v` if the
block `x' = x.submatrix ι id` of its rows `ι` is invertible and every entry of `x * x'⁻¹` in a row
outside `ι` has valuation less than `1`. -/
def HasSmallBlockRatio (x : Matrix n r K) : Prop :=
  IsUnit (x.submatrix ι id).det ∧
    ∀ a ∉ Set.range ι, ∀ b, v ((x * (x.submatrix ι id)⁻¹) a b) < 1

/-- A row `l` is an annihilating row of the `n × r` matrix `x` along `ι : r ↪ n` for the valuation
`v` if `l x = 0`, every entry of `l` has valuation at most `1`, and some entry `l (ι b)` has
valuation `1`. -/
structure IsAnnihilatingRow (x : Matrix n r K) (l : n → K) : Prop where
  /-- The row annihilates `x`. -/
  vecMul_eq_zero : l ᵥ* x = 0
  /-- The row is integral. -/
  valuation_le_one : ∀ a, v (l a) ≤ 1
  /-- The block `l ∘ ι` of the row has an entry of valuation `1`. -/
  exists_valuation_eq_one : ∃ b, v (l (ι b)) = 1

variable {v ι} {x : Matrix n r K}

omit [Fintype n] in
/-- Unfolds `Matrix.HasIntegralBlockRatio`. -/
theorem hasIntegralBlockRatio_iff :
    HasIntegralBlockRatio v ι x ↔
      IsUnit (x.submatrix ι id).det ∧ ∀ a b, v ((x * (x.submatrix ι id)⁻¹) a b) ≤ 1 :=
  .rfl

omit [Fintype n] in
/-- Unfolds `Matrix.HasSmallBlockRatio`. -/
theorem hasSmallBlockRatio_iff :
    HasSmallBlockRatio v ι x ↔ IsUnit (x.submatrix ι id).det ∧
      ∀ a ∉ Set.range ι, ∀ b, v ((x * (x.submatrix ι id)⁻¹) a b) < 1 :=
  .rfl

omit [Fintype n] in
/-- A matrix with an integral block ratio has an invertible block `x.submatrix ι id`. -/
theorem HasIntegralBlockRatio.isUnit_det (h : HasIntegralBlockRatio v ι x) :
    IsUnit (x.submatrix ι id).det :=
  h.1

omit [Fintype n] in
/-- A matrix with a small block ratio has an invertible block `x.submatrix ι id`. -/
theorem HasSmallBlockRatio.isUnit_det (h : HasSmallBlockRatio v ι x) :
    IsUnit (x.submatrix ι id).det :=
  h.1

omit [Fintype r] [DecidableEq r] in
/-- **Normalising a row of the left kernel.** Let `μ x = 0`, and let `μ (ι b)` be a nonzero entry
of largest valuation. Then `x` has an annihilating row `l` along `ι` with `v (l a) < 1` at every
index `a` with `v (μ a) < v (μ (ι b))`. -/
theorem exists_isAnnihilatingRow_of_le {μ : n → K} (hμ : μ ᵥ* x = 0) {b : r} (hb : μ (ι b) ≠ 0)
    (hmax : ∀ a, v (μ a) ≤ v (μ (ι b))) :
    ∃ l, IsAnnihilatingRow v ι x l ∧ ∀ a, v (μ a) < v (μ (ι b)) → v (l a) < 1 := by
  have hpos : 0 < v (μ (ι b)) := (Valuation.pos_iff _).2 hb
  have hval (a : n) : v (((μ (ι b))⁻¹ • μ) a) = (v (μ (ι b)))⁻¹ * v (μ a) := by
    simp
  refine ⟨(μ (ι b))⁻¹ • μ, ⟨by rw [smul_vecMul, hμ, smul_zero], fun a ↦ ?_, b, ?_⟩, fun a ha ↦ ?_⟩
  · rw [hval, inv_mul_le_one₀ hpos]
    exact hmax a
  · rw [hval, inv_mul_cancel₀ hpos.ne']
  · rw [hval, inv_mul_lt_one₀ hpos]
    exact ha

/-- If the block `x' = x.submatrix ι id` is singular, `x` has an annihilating row along `ι` whose
entries outside `ι` have valuation less than `1`. -/
theorem exists_isAnnihilatingRow_of_det_eq_zero (h : (x.submatrix ι id).det = 0) :
    ∃ l, IsAnnihilatingRow v ι x l ∧ ∀ a ∉ Set.range ι, v (l a) < 1 := by
  classical
  obtain ⟨lam, hne, hlam⟩ : ∃ lam : r → K, lam ≠ 0 ∧ lam ᵥ* x.submatrix ι id = 0 :=
    exists_vecMul_eq_zero_iff.2 h
  obtain ⟨b₀, hb₀⟩ := Function.ne_iff.1 hne
  have : Nonempty r := ⟨b₀⟩
  obtain ⟨b, hb⟩ : ∃ b, ∀ c, v (lam c) ≤ v (lam b) := Finite.exists_max _
  have hpos : 0 < v (lam b) := ((Valuation.pos_iff _).2 hb₀).trans_le (hb b₀)
  -- The row `μ = (λ, 0)`, extended by zero outside `ι`.
  let μ : n → K := Function.extend ι lam 0
  have μ_apply (c : r) : μ (ι c) = lam c := ι.injective.extend_apply _ _ _
  have μ_zero (a : n) (ha : a ∉ Set.range ι) : μ a = 0 := by
    simp [μ, Function.extend_apply' _ _ _ fun ⟨c, hc⟩ ↦ ha ⟨c, hc⟩]
  have hμ : μ ᵥ* x = 0 := by rw [extend_zero_vecMul ι.injective, hlam]
  obtain ⟨l, hl, hlt⟩ := exists_isAnnihilatingRow_of_le (ι := ι) (μ := μ) hμ (b := b)
    (by simpa [μ_apply] using hpos.ne') fun a ↦ by
      by_cases ha : a ∈ Set.range ι
      · obtain ⟨c, rfl⟩ := ha
        simpa [μ_apply] using hb c
      · simp [μ_zero a ha]
  exact ⟨l, hl, fun a ha ↦ hlt a (by simpa [μ_zero a ha, μ_apply] using hpos)⟩

/-- Let `x' = x.submatrix ι id`, and let the entry of `x * x'⁻¹` at a row `a` outside `ι` and a
column `b₀` have valuation at least `1`. Then `x` has an annihilating row along `ι`, whose entries
outside `ι` have valuation less than `1` if that entry has valuation greater than `1`. -/
theorem exists_isAnnihilatingRow_of_one_le {a : n}
    (ha : a ∉ Set.range ι) {b₀ : r} (hge : 1 ≤ v ((x * (x.submatrix ι id)⁻¹) a b₀)) :
    ∃ l, IsAnnihilatingRow v ι x l ∧
      (1 < v ((x * (x.submatrix ι id)⁻¹) a b₀) → ∀ c ∉ Set.range ι, v (l c) < 1) := by
  classical
  -- The entry is nonzero, so `x'⁻¹ ≠ 0` and `x'` is invertible.
  have h : IsUnit (x.submatrix ι id).det := by
    by_contra h
    simp [nonsing_inv_apply_not_isUnit _ h] at hge
  set y := x * (x.submatrix ι id)⁻¹
  have : Nonempty r := ⟨b₀⟩
  obtain ⟨b, hb⟩ : ∃ b, ∀ c, v (y a c) ≤ v (y a b) := Finite.exists_max _
  -- The row `a` of the matrix `(x'' x'⁻¹, -1)` annihilates `x`.
  let μ : n → K := Function.extend ι (y a) 0 - Pi.single a 1
  have μ_apply (c : r) : μ (ι c) = y a c := by
    have hca : ι c ≠ a := fun h ↦ ha ⟨c, h⟩
    simp [μ, ι.injective.extend_apply, hca]
  have μ_le (c : n) (hc : c ∉ Set.range ι) : v (μ c) ≤ 1 := by
    have hμc : μ c = -(Pi.single a 1 : n → K) c := by
      simp [μ, Function.extend_apply' _ _ _ fun ⟨d, hd⟩ ↦ hc ⟨d, hd⟩]
    rw [hμc, Valuation.map_neg]
    by_cases hca : c = a <;> simp [hca]
  have hyx : y * x.submatrix ι id = x := nonsing_inv_mul_cancel_right _ _ h
  have hμ : μ ᵥ* x = 0 := by
    simp [μ, sub_vecMul, extend_zero_vecMul ι.injective, ← mul_apply_eq_vecMul, hyx, row_apply']
  obtain ⟨l, hl, hlt⟩ := exists_isAnnihilatingRow_of_le (ι := ι) hμ (b := b)
    (by simpa [μ_apply] using ((zero_lt_one.trans_le (hge.trans (hb b₀)))).ne') fun c ↦ by
      by_cases hc : c ∈ Set.range ι
      · obtain ⟨d, rfl⟩ := hc
        simpa [μ_apply] using hb d
      · simpa [μ_apply] using (μ_le c hc).trans (hge.trans (hb b₀))
  exact ⟨l, hl, fun hgt c hc ↦ hlt c (by
    simpa [μ_apply] using (μ_le c hc).trans_lt (hgt.trans_le (hb b₀)))⟩

/-- Let `l x = 0` and let `x' = x.submatrix ι id` be invertible. If every product `l a * y a b`
with `a` outside `ι` has valuation less than `1`, where `y = x * x'⁻¹`, then so does every
entry `l (ι b)`. -/
theorem valuation_lt_one_of_vecMul_eq_zero {l : n → K} (hl : l ᵥ* x = 0)
    (h : IsUnit (x.submatrix ι id).det)
    (hlt : ∀ a ∉ Set.range ι, ∀ b, v (l a * (x * (x.submatrix ι id)⁻¹) a b) < 1) (b : r) :
    v (l (ι b)) < 1 := by
  classical
  set y := x * (x.submatrix ι id)⁻¹ with hy
  -- The entry `b` of `l y = 0` is `l (ι b)` plus the sum over the rows outside `ι`.
  have hsum : l (ι b) + ∑ a ∈ (univ.map ι)ᶜ, l a * y a b = 0 := by
    have hb : (l ᵥ* y) b = 0 := by rw [hy, ← vecMul_vecMul, hl, zero_vecMul, Pi.zero_apply]
    rw [vecMul, dotProduct, ← sum_add_sum_compl (univ.map ι), sum_map] at hb
    simpa [hy, mul_nonsing_inv_submatrix_apply h, Matrix.one_apply] using hb
  rw [eq_neg_of_add_eq_zero_left hsum, Valuation.map_neg]
  exact v.map_sum_lt one_ne_zero fun a ha ↦ hlt a (by simpa using ha) b

/-- **Annihilating rows and small block ratios.** The matrix `x` has an annihilating row along `ι`
if and only if it has no small block ratio. -/
theorem exists_isAnnihilatingRow_iff_not_hasSmallBlockRatio :
    (∃ l, IsAnnihilatingRow v ι x l) ↔ ¬HasSmallBlockRatio v ι x := by
  constructor
  · rintro ⟨l, hl⟩ ⟨h, hsmall⟩
    obtain ⟨b, hb⟩ := hl.exists_valuation_eq_one
    refine (valuation_lt_one_of_vecMul_eq_zero hl.vecMul_eq_zero h ?_ b).ne hb
    intro a ha c
    rw [map_mul]
    exact mul_lt_of_le_one_of_lt (hl.valuation_le_one a) (hsmall a ha c)
  · intro hx
    by_cases hdet : (x.submatrix ι id).det = 0
    · obtain ⟨l, hl, -⟩ := exists_isAnnihilatingRow_of_det_eq_zero (v := v) hdet
      exact ⟨l, hl⟩
    obtain ⟨a, ha, b, hge⟩ :
        ∃ a ∉ Set.range ι, ∃ b, 1 ≤ v ((x * (x.submatrix ι id)⁻¹) a b) := by
      by_contra! hlt
      exact hx ⟨Ne.isUnit hdet, hlt⟩
    obtain ⟨l, hl, -⟩ := exists_isAnnihilatingRow_of_one_le ha hge
    exact ⟨l, hl⟩

/-- **Annihilating rows and integral block ratios.** The matrix `x` has an annihilating row along
`ι` whose entries outside `ι` have valuation less than `1` if and only if it has no integral block
ratio. -/
theorem exists_isAnnihilatingRow_iff_not_hasIntegralBlockRatio :
    (∃ l, IsAnnihilatingRow v ι x l ∧ ∀ a ∉ Set.range ι, v (l a) < 1) ↔
      ¬HasIntegralBlockRatio v ι x := by
  constructor
  · rintro ⟨l, hl, hlt⟩ ⟨h, hint⟩
    obtain ⟨b, hb⟩ := hl.exists_valuation_eq_one
    refine (valuation_lt_one_of_vecMul_eq_zero hl.vecMul_eq_zero h ?_ b).ne hb
    intro a ha c
    rw [map_mul]
    exact mul_lt_one_of_lt_of_le (hlt a ha) (hint a c)
  · intro hx
    by_cases hdet : (x.submatrix ι id).det = 0
    · exact exists_isAnnihilatingRow_of_det_eq_zero hdet
    obtain ⟨a, b, hgt⟩ : ∃ a b, 1 < v ((x * (x.submatrix ι id)⁻¹) a b) := by
      by_contra! hle
      exact hx ⟨Ne.isUnit hdet, hle⟩
    -- The rows `ι` of `x * x'⁻¹` form the identity matrix, so `a` lies outside `ι`.
    have ha : a ∉ Set.range ι := by
      rintro ⟨c, rfl⟩
      rw [mul_nonsing_inv_submatrix_apply (Ne.isUnit hdet), Matrix.one_apply] at hgt
      split_ifs at hgt <;> simp at hgt
    obtain ⟨l, hl, hlt⟩ := exists_isAnnihilatingRow_of_one_le ha hgt.le
    exact ⟨l, hl, hlt hgt⟩

/-- If `1 + M N` is invertible for every square matrix `M` with entries of valuation at most `1`,
then every entry of `N` has valuation less than `1`: an entry `N a b` of valuation at least `1`
gives the rank one matrix `M = -(N a b)⁻¹ E_{b a}` with `det (1 + M N) = 0`. -/
theorem valuation_lt_one_of_forall_isUnit_det {N : Matrix r r K}
    (h : ∀ M : Matrix r r K, (∀ a b, v (M a b) ≤ 1) → IsUnit (1 + M * N).det) (a b : r) :
    v (N a b) < 1 := by
  by_contra! hge
  have hne : N a b ≠ 0 := by
    rintro h0
    rw [h0, map_zero] at hge
    exact not_le.2 zero_lt_one hge
  let M : Matrix r r K :=
    replicateCol Unit (Pi.single b (-(N a b)⁻¹)) * replicateRow Unit (Pi.single a (1 : K))
  have hM : ∀ i j, v (M i j) ≤ 1 := by
    intro i j
    by_cases hi : i = b <;> by_cases hj : j = a <;>
      simp [M, Matrix.mul_apply, hi, hj, inv_le_one_of_one_le₀ hge]
  have hdet : (1 + M * N).det = 0 := by
    rw [Matrix.mul_assoc, det_one_add_mul_comm, det_unique]
    simp [Matrix.mul_apply, replicateRow, replicateCol, Pi.single_apply, hne]
  exact (h M hM).ne_zero hdet

end Matrix
