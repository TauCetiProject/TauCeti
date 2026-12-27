/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Data.ZMod.Basic
import TauCeti.Algebra.BigOperators.Field
import TauCeti.Analysis.Matrix.Eigenvalues.Order
import TauCeti.GroupTheory.PropertyT.Permutation
import TauCeti.GroupTheory.PropertyT.SpecialLinear
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Action
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.ModularGroup

/-!
# The Margulis expanders

The Margulis multigraph on `ℤ/m × ℤ/m` joins every point to its images and preimages under the
four bijections

  `(a, b) ↦ (a + 1, b)`, `(a, b) ↦ (a, b + 1)`, `(a, b) ↦ (a, a + b)`, `(a, b) ↦ (-b, a)`

(`TauCeti.margulisMap`). It is `8`-regular, with loops and multiple edges allowed, and we record
it through its adjacency matrix `TauCeti.margulisMatrix m`, a symmetric matrix of natural numbers
whose rows sum to `8`. Margulis's theorem says that these graphs form an expander family: the
second-largest eigenvalue of `margulisMatrix m` is at most `8 - ε` for one `ε > 0` and every `m`
(`TauCeti.exists_pos_eigenvalues₀_margulis_le`).

The four maps are the actions of generators of `ℤ² ⋊ SL₂(ℤ)` acting on `ℤ/m × ℤ/m` by affine
maps `w ↦ g w + v` (`TauCeti.slTwoAffinePerm`): the two translations by the unit vectors, the lower
shear `!![1, 0; 1, 1]` and the rotation `ModularGroup.S = !![0, -1; 1, 0]`, which together generate
the group (`TauCeti.Matrix.SpecialLinearGroup.closure_S_transvection`). The pair
`(ℤ² ⋊ SL₂(ℤ), ℤ²)` has relative property (T) (`TauCeti.relativePropertyT_inl_slTwo`), so these
four elements form a Kazhdan pair with some `δ > 0`. Since the translations act transitively,
the Poincaré inequality of a Kazhdan pair (`Subgroup.IsKazhdanPair.sq_mul_sum_sq_sub_mean_le`)
gives `δ² ∑ (f - a)² ≤ ∑ᵢ ∑ₓ (f (Tᵢ x) - f x)²` for every real `f` on `ℤ/m × ℤ/m` with mean `a`,
uniformly in `m`. The quadratic form of the adjacency matrix is
`f ⬝ᵥ M f = 8 ∑ f² - ∑ᵢ ∑ₓ (f (Tᵢ x) - f x)²` (`TauCeti.dotProduct_margulisMatrix_mulVec`), so
`M - (8 / m²) J`, with `J` the all-ones matrix, has quadratic form at most `8 - min (δ², 8)` on
unit vectors. As `J` has rank one, the second eigenvalue of `M` is at most the largest one of
`M - (8 / m²) J`.

## Main definitions

* `TauCeti.margulisMap m`: the four bijections of `ℤ/m × ℤ/m`.
* `TauCeti.margulisMatrix m`: the adjacency matrix of the Margulis multigraph.

## Main results

* `TauCeti.margulisMap_zero`, `TauCeti.margulisMap_one`, `TauCeti.margulisMap_two`,
  `TauCeti.margulisMap_three`: the four maps.
* `TauCeti.isHermitian_margulisMatrix`: the real adjacency matrix is symmetric.
* `TauCeti.sum_margulisMatrix_apply`: every row sums to `8`.
* `TauCeti.dotProduct_margulisMatrix_mulVec`: the quadratic form of the adjacency matrix.
* `TauCeti.exists_pos_eigenvalues₀_margulis_le`: **Margulis's theorem**, a uniform spectral gap.

## References

* G. A. Margulis, *Explicit constructions of concentrators*, Problemy Peredači Informacii 9
  (1973), 71–80.
* A. Lubotzky, *Discrete Groups, Expanding Graphs and Invariant Measures*, Progress in
  Mathematics 125, Birkhäuser (1994), Proposition 3.3.5, p. 32.
-/

public section

open Finset Matrix

namespace TauCeti

/-- The four bijections of `ℤ/m × ℤ/m` defining the Margulis graphs:
`(a, b) ↦ (a + 1, b)`, `(a, b + 1)`, `(a, a + b)` and `(-b, a)`. -/
def margulisMap (m : ℕ) : Fin 4 → ZMod m × ZMod m → ZMod m × ZMod m :=
  ![fun w ↦ (w.1 + 1, w.2), fun w ↦ (w.1, w.2 + 1), fun w ↦ (w.1, w.1 + w.2),
    fun w ↦ (-w.2, w.1)]

/-- The first Margulis map translates the first coordinate. -/
@[simp]
theorem margulisMap_zero (m : ℕ) (w : ZMod m × ZMod m) : margulisMap m 0 w = (w.1 + 1, w.2) :=
  (rfl)

/-- The second Margulis map translates the second coordinate. -/
@[simp]
theorem margulisMap_one (m : ℕ) (w : ZMod m × ZMod m) : margulisMap m 1 w = (w.1, w.2 + 1) :=
  (rfl)

/-- The third Margulis map is the lower shear. -/
@[simp]
theorem margulisMap_two (m : ℕ) (w : ZMod m × ZMod m) : margulisMap m 2 w = (w.1, w.1 + w.2) :=
  (rfl)

/-- The fourth Margulis map is the rotation by a quarter turn. -/
@[simp]
theorem margulisMap_three (m : ℕ) (w : ZMod m × ZMod m) : margulisMap m 3 w = (-w.2, w.1) :=
  (rfl)

/-- The Margulis multigraph on `ℤ/m × ℤ/m`, as its adjacency matrix: the entry at `(u, v)` counts
the maps `margulisMap m i` sending `u` to `v` plus those sending `v` to `u`, so that every point
is joined to its images and its preimages under the four maps. -/
def margulisMatrix (m : ℕ) : Matrix (ZMod m × ZMod m) (ZMod m × ZMod m) ℕ :=
  fun u v ↦ ∑ i, ((if v = margulisMap m i u then 1 else 0) +
    (if u = margulisMap m i v then 1 else 0))

/-- The entries of the Margulis matrix. -/
theorem margulisMatrix_apply (m : ℕ) (u v : ZMod m × ZMod m) :
    margulisMatrix m u v = ∑ i, ((if v = margulisMap m i u then 1 else 0) +
      (if u = margulisMap m i v then 1 else 0)) :=
  (rfl)

/-- The Margulis matrix is symmetric, so its real form is Hermitian, which names its
eigenvalues. -/
theorem isHermitian_margulisMatrix (m : ℕ) :
    ((margulisMatrix m).map ((↑) : ℕ → ℝ)).IsHermitian := by
  ext u v
  simp only [conjTranspose_apply, map_apply, star_trivial, margulisMatrix_apply]
  exact congrArg _ (sum_congr rfl fun _ _ ↦ add_comm _ _)

/-! ### The Margulis maps as an affine action of `ℤ² ⋊ SL₂(ℤ)` -/

/-- The group `ℤ² ⋊ SL₂(ℤ)` acting on the plane by affine maps. -/
private abbrev AffineGroup : Type :=
  Multiplicative (Fin 2 → ℤ) ⋊[slTwoAction] Matrix.SpecialLinearGroup (Fin 2) ℤ

/-- The lower shear `!![1, 0; 1, 1]`, acting by `(a, b) ↦ (a, a + b)`. -/
private abbrev lowerShear : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  Matrix.SpecialLinearGroup.transvection (by decide : (1 : Fin 2) ≠ 0) 1

/-- Generators of `ℤ² ⋊ SL₂(ℤ)` acting by the four Margulis maps: the translations by the unit
vectors, the lower shear and the rotation `ModularGroup.S`. -/
private def margulisGen : Fin 4 → AffineGroup :=
  ![.inl (.ofAdd ![1, 0]), .inl (.ofAdd ![0, 1]), .inr lowerShear, .inr ModularGroup.S]

private theorem slTwoAffinePerm_margulisGen (m : ℕ) (i : Fin 4) :
    ⇑(slTwoAffinePerm (ZMod m) (margulisGen i)) = margulisMap m i := by
  funext w
  fin_cases i <;> ext <;>
    simp [margulisGen, Matrix.SpecialLinearGroup.transvection_coe, ModularGroup.coe_S]

private theorem closure_range_margulisGen : Subgroup.closure (Set.range margulisGen) = ⊤ := by
  set H := Subgroup.closure (Set.range margulisGen)
  have hgen (i : Fin 4) : margulisGen i ∈ H := Subgroup.subset_closure ⟨i, rfl⟩
  -- The translations by the unit vectors generate the translations.
  have hinl (v : Multiplicative (Fin 2 → ℤ)) : SemidirectProduct.inl v ∈ H := by
    have hv : v = Multiplicative.ofAdd ![1, 0] ^ v.toAdd 0 *
        Multiplicative.ofAdd ![0, 1] ^ v.toAdd 1 := by
      apply Multiplicative.toAdd.injective
      ext i
      fin_cases i <;> simp
    rw [hv, map_mul, map_zpow, map_zpow]
    exact mul_mem (zpow_mem (hgen 0) _) (zpow_mem (hgen 1) _)
  -- `S` and the lower shear generate `SL₂(ℤ)`.
  have hinr (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) : SemidirectProduct.inr g ∈ H := by
    have hle : Subgroup.closure {ModularGroup.S, lowerShear} ≤ H.comap SemidirectProduct.inr := by
      rw [Subgroup.closure_le]
      rintro x (rfl | rfl)
      · exact hgen 3
      · exact hgen 2
    exact hle (Matrix.SpecialLinearGroup.closure_S_transvection ▸ Subgroup.mem_top g)
  refine eq_top_iff.2 fun x _ ↦ ?_
  rw [← SemidirectProduct.inl_left_mul_inr_right x]
  exact mul_mem (hinl _) (hinr _)

/-- Each Margulis map is a bijection. -/
theorem bijective_margulisMap (m : ℕ) (i : Fin 4) : Function.Bijective (margulisMap m i) := by
  rw [← slTwoAffinePerm_margulisGen]
  exact (slTwoAffinePerm (ZMod m) (margulisGen i)).bijective

/-! ### Row sums and the quadratic form -/

variable (m : ℕ) [NeZero m]

/-- Every row of the Margulis matrix sums to `8`: the Margulis multigraph is `8`-regular. -/
theorem sum_margulisMatrix_apply (u : ZMod m × ZMod m) : ∑ v, margulisMatrix m u v = 8 := by
  simp only [margulisMatrix_apply]
  rw [sum_comm]
  simp_rw [sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
  simp_rw [fun i ↦ (bijective_margulisMap m i).sum_comp (fun v ↦ if u = v then 1 else 0),
    sum_ite_eq, mem_univ, ite_true]
  simp

/-- The quadratic form of the Margulis matrix: for a real function `x` on `ℤ/m × ℤ/m`,
`x ⬝ᵥ M x = 8 ∑ x² - ∑ᵢ ∑ᵤ (x (Tᵢ u) - x u)²`, where `Tᵢ = margulisMap m i`. -/
theorem dotProduct_margulisMatrix_mulVec (x : ZMod m × ZMod m → ℝ) :
    x ⬝ᵥ (margulisMatrix m).map ((↑) : ℕ → ℝ) *ᵥ x =
      8 * ∑ u, x u ^ 2 - ∑ i, ∑ u, (x (margulisMap m i u) - x u) ^ 2 := by
  -- Both sides are `2 ∑ᵢ ∑ᵤ x u x (Tᵢ u)`.
  have hsq (i : Fin 4) : ∑ u, (x (margulisMap m i u) - x u) ^ 2 =
      2 * ∑ u, x u ^ 2 - 2 * ∑ u, x u * x (margulisMap m i u) := by
    have h : ∑ u, x (margulisMap m i u) ^ 2 = ∑ u, x u ^ 2 :=
      (bijective_margulisMap m i).sum_comp (fun u ↦ x u ^ 2)
    calc ∑ u, (x (margulisMap m i u) - x u) ^ 2 =
          ∑ u, (x (margulisMap m i u) ^ 2 + x u ^ 2 - 2 * (x u * x (margulisMap m i u))) :=
          sum_congr rfl fun _ _ ↦ by ring
      _ = _ := by rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, h]; ring
  have hform : x ⬝ᵥ (margulisMatrix m).map ((↑) : ℕ → ℝ) *ᵥ x =
      ∑ i, 2 * ∑ u, x u * x (margulisMap m i u) := by
    -- Each row of `M x` collects the images and the preimages under the four maps.
    have hrow (u : ZMod m × ZMod m) : ((margulisMatrix m).map ((↑) : ℕ → ℝ) *ᵥ x) u =
        ∑ i, (x (margulisMap m i u) + ∑ v, if u = margulisMap m i v then x v else 0) := by
      simp only [mulVec, dotProduct, map_apply, margulisMatrix_apply, Nat.cast_sum, Nat.cast_add,
        Nat.cast_ite, Nat.cast_one, Nat.cast_zero, sum_mul, add_mul, ite_mul, one_mul, zero_mul]
      rw [sum_comm]
      simp [sum_add_distrib]
    have hterm (u : ZMod m × ZMod m) : x u * ((margulisMatrix m).map ((↑) : ℕ → ℝ) *ᵥ x) u =
        ∑ i, (x u * x (margulisMap m i u) +
          x u * ∑ v, if u = margulisMap m i v then x v else 0) := by
      rw [hrow, mul_sum]
      exact sum_congr rfl fun _ _ ↦ mul_add _ _ _
    -- Pairing `x` with the preimage terms of a map `T` gives `∑ᵥ x v x (T v)` again.
    have hpre (T : ZMod m × ZMod m → ZMod m × ZMod m) :
        ∑ u, x u * ∑ v, (if u = T v then x v else 0) = ∑ v, x v * x (T v) := by
      simp_rw [mul_sum, mul_ite, mul_zero]
      rw [sum_comm]
      simp [mul_comm]
    simp only [dotProduct, hterm]
    rw [sum_comm]
    simp only [sum_add_distrib, hpre, two_mul]
  rw [hform]
  simp only [hsq, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin]
  ring

/-! ### The spectral gap -/

omit [NeZero m] in
/-- The translations act transitively on `ℤ/m × ℤ/m`. -/
private theorem exists_mem_range_inl_slTwoAffinePerm_apply_eq (x y : ZMod m × ZMod m) :
    ∃ g ∈ (SemidirectProduct.inl : _ →* AffineGroup).range, slTwoAffinePerm (ZMod m) g x = y := by
  refine ⟨SemidirectProduct.inl (.ofAdd ![((y - x).1).cast, ((y - x).2).cast]), ⟨_, rfl⟩, ?_⟩
  ext <;> simp

/-- **Uniform Poincaré inequality for the Margulis maps.** There is `ε > 0` such that for every
`m` and every real function `x` on `ℤ/m × ℤ/m` with mean `a`,
`ε ∑ᵤ (x u - a)² ≤ ∑ᵢ ∑ᵤ (x (Tᵢ u) - x u)²`. -/
private theorem exists_pos_mul_sum_sq_sub_mean_le :
    ∃ ε > 0, ∀ (m : ℕ) [NeZero m] (x : ZMod m × ZMod m → ℝ),
      ε * ∑ u, (x u - (∑ v, x v) / Fintype.card (ZMod m × ZMod m)) ^ 2 ≤
        ∑ i, ∑ u, (x (margulisMap m i u) - x u) ^ 2 := by
  have : (SemidirectProduct.inl : _ →* AffineGroup).range.Normal := by
    rw [SemidirectProduct.range_inl_eq_ker_rightHom]
    infer_instance
  obtain ⟨F, δ, hδ, hK⟩ :=
    (Subgroup.relativePropertyT_iff_exists_isKazhdanPair.{0, 0} _).1 relativePropertyT_inl_slTwo
  obtain ⟨δ', hδ', hK'⟩ := hK.exists_isKazhdanPair_of_subset_closure hδ (univ.image margulisGen)
    fun g _ ↦ by simp [coe_image, closure_range_margulisGen]
  refine ⟨δ' ^ 2, by positivity, fun m _ x ↦ ?_⟩
  calc _ ≤ ∑ s ∈ univ.image margulisGen, ∑ u, (x (slTwoAffinePerm (ZMod m) s u) - x u) ^ 2 :=
        hK'.sq_mul_sum_sq_sub_mean_le hδ'.le (slTwoAffinePerm (ZMod m))
          (exists_mem_range_inl_slTwoAffinePerm_apply_eq m) x
    _ ≤ ∑ i, ∑ u, (x (slTwoAffinePerm (ZMod m) (margulisGen i) u) - x u) ^ 2 :=
        sum_image_le_of_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _
    _ = _ := by simp_rw [slTwoAffinePerm_margulisGen]

/-- **Margulis's theorem** (Margulis; Lubotzky, Proposition 3.3.5). The Margulis multigraphs
form an expander family: there is `ε > 0` such that for every `m` with `m² ≥ 2`, the
second-largest eigenvalue of `margulisMatrix m` is at most `8 - ε`. -/
theorem exists_pos_eigenvalues₀_margulis_le :
    ∃ ε > 0, ∀ (m : ℕ) [NeZero m] (h : 2 ≤ Fintype.card (ZMod m × ZMod m)),
      (isHermitian_margulisMatrix m).eigenvalues₀ ⟨1, h⟩ ≤ 8 - ε := by
  obtain ⟨ε, hε, hP⟩ := exists_pos_mul_sum_sq_sub_mean_le
  refine ⟨min ε 8, by positivity, fun m _ h ↦ ?_⟩
  set n : ℝ := (Fintype.card (ZMod m × ZMod m) : ℝ)
  -- Subtracting the rank-one matrix `(8 / n) J` lowers the second eigenvalue to at most the
  -- largest eigenvalue of `B = M - (8 / n) J`, whose quadratic form is at most `8 - ε` on unit
  -- vectors.
  set M := (margulisMatrix m).map ((↑) : ℕ → ℝ)
  set J : Matrix (ZMod m × ZMod m) (ZMod m × ZMod m) ℝ := vecMulVec (fun _ ↦ 8 / n) (fun _ ↦ 1)
  have hJ : J.IsHermitian := by
    ext u v
    simp [J, vecMulVec_apply]
  have hB : (M - J).IsHermitian := (isHermitian_margulisMatrix m).sub hJ
  have hrank : (M - (M - J)).rank ≤ 1 := by
    rw [sub_sub_cancel]
    exact rank_vecMulVec_le _ _
  refine ((isHermitian_margulisMatrix m).eigenvalues₀_le_of_rank_sub_le hB hrank
    (i := ⟨0, by omega⟩) le_rfl).trans (hB.eigenvalues₀_le_of_forall_re_le (fun x ↦ ?_) _)
  simp only [star_trivial, RCLike.re_to_real]
  rw [sub_mulVec, dotProduct_sub, dotProduct_margulisMatrix_mulVec]
  have hmean : ∑ u, x u ^ 2 - (∑ v, x v) ^ 2 / n = ∑ u, (x u - (∑ v, x v) / n) ^ 2 := by
    simpa [n] using sum_sq_div_sub_sq_sum_div univ (a := x) (b := fun _ ↦ 1) (by simp)
  have hJx : x ⬝ᵥ J *ᵥ x = 8 / n * (∑ v, x v) ^ 2 := by
    simp only [J, dotProduct, mulVec, vecMulVec_apply, ← mul_sum, ← sum_mul]
    ring
  have hxx : x ⬝ᵥ x = ∑ u, x u ^ 2 := by simp [dotProduct, sq]
  have hD : 0 ≤ ∑ u, x u ^ 2 - (∑ v, x v) ^ 2 / n :=
    hmean ▸ sum_nonneg fun _ _ ↦ sq_nonneg _
  have hQ : ε * (∑ u, x u ^ 2 - (∑ v, x v) ^ 2 / n) ≤
      ∑ i, ∑ u, (x (margulisMap m i u) - x u) ^ 2 := hmean ▸ hP m x
  rw [hJx, hxx, show 8 / n * (∑ v, x v) ^ 2 = 8 * ((∑ v, x v) ^ 2 / n) by ring]
  have hS : 0 ≤ (∑ v, x v) ^ 2 / n := by positivity
  nlinarith [mul_le_mul_of_nonneg_right (min_le_left ε 8) hD,
    mul_nonneg (sub_nonneg.2 (min_le_right ε 8)) hS]

end TauCeti
