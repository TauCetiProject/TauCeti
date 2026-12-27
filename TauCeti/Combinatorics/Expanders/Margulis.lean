/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices
import TauCeti.Algebra.BigOperators.Field
import TauCeti.Analysis.Matrix.Eigenvalues.Order
import TauCeti.GroupTheory.PropertyT.Permutation
import TauCeti.GroupTheory.PropertyT.SpecialLinear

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
maps `w ↦ g w + v`: the two translations by the unit vectors, the lower shear `!![1, 0; 1, 1]`
and the rotation `ModularGroup.S = !![0, -1; 1, 0]`, which together generate the group. The pair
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

/-! ### The affine action of `ℤ² ⋊ SL₂(ℤ)` on `ℤ/m × ℤ/m` -/

/-- The group `ℤ² ⋊ SL₂(ℤ)` acting on the plane by affine maps. -/
private abbrev AffineGroup : Type :=
  Multiplicative (Fin 2 → ℤ) ⋊[slTwoAction] Matrix.SpecialLinearGroup (Fin 2) ℤ

/-- Reduction modulo `m` of a vector of `ℤ²`. -/
private def reduce (m : ℕ) (v : Fin 2 → ℤ) : ZMod m × ZMod m :=
  ((v 0 : ZMod m), (v 1 : ZMod m))

/-- Translation by the reduction of a vector of `ℤ²`. -/
private def translate (m : ℕ) : Multiplicative (Fin 2 → ℤ) →* Equiv.Perm (ZMod m × ZMod m) where
  toFun v := Equiv.addRight (reduce m v.toAdd)
  map_one' := by ext w <;> simp [reduce]
  map_mul' v v' := by
    ext w <;> simp only [reduce, toAdd_mul, Pi.add_apply, Int.cast_add, Equiv.coe_addRight,
      Prod.fst_add, Prod.snd_add, Equiv.Perm.coe_mul, Function.comp_apply] <;> ring

/-- The linear map of `ℤ/m × ℤ/m` given by the reduction of a matrix of `SL₂(ℤ)`. -/
private def linMap (m : ℕ) (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) (w : ZMod m × ZMod m) :
    ZMod m × ZMod m :=
  ((g 0 0 : ZMod m) * w.1 + (g 0 1 : ZMod m) * w.2,
    (g 1 0 : ZMod m) * w.1 + (g 1 1 : ZMod m) * w.2)

private theorem linMap_one (m : ℕ) (w : ZMod m × ZMod m) : linMap m 1 w = w := by
  ext <;> simp [linMap]

private theorem linMap_mul (m : ℕ) (g h : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (w : ZMod m × ZMod m) : linMap m (g * h) w = linMap m g (linMap m h w) := by
  ext <;> simp only [linMap, SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two] <;>
    push_cast <;> ring

/-- The linear action of `SL₂(ℤ)` on `ℤ/m × ℤ/m`. -/
private def linear (m : ℕ) :
    Matrix.SpecialLinearGroup (Fin 2) ℤ →* Equiv.Perm (ZMod m × ZMod m) where
  toFun g :=
    { toFun := linMap m g
      invFun := linMap m g⁻¹
      left_inv w := by rw [← linMap_mul, inv_mul_cancel, linMap_one]
      right_inv w := by rw [← linMap_mul, mul_inv_cancel, linMap_one] }
  map_one' := Equiv.ext (linMap_one m)
  map_mul' g h := Equiv.ext (linMap_mul m g h)

@[simp]
private theorem linear_apply (m : ℕ) (g : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (w : ZMod m × ZMod m) : linear m g w = linMap m g w :=
  (rfl)

/-- The affine action of `ℤ² ⋊ SL₂(ℤ)` on `ℤ/m × ℤ/m`: `(v, g)` acts by `w ↦ g w + v`. -/
private def affine (m : ℕ) : AffineGroup →* Equiv.Perm (ZMod m × ZMod m) :=
  SemidirectProduct.lift (translate m) (linear m) fun g ↦ by
    refine MonoidHom.ext fun v ↦ Equiv.ext fun w ↦ ?_
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
      Equiv.Perm.coe_mul, Function.comp_apply]
    obtain ⟨w, rfl⟩ := (linear m g).surjective w
    rw [Equiv.Perm.inv_def, Equiv.symm_apply_apply]
    ext <;> simp [translate, linMap, reduce, SpecialLinearGroup.smul_def, mulVec, dotProduct,
      Fin.sum_univ_two] <;> ring

/-- The lower shear `!![1, 0; 1, 1]`, acting by `(a, b) ↦ (a, a + b)`. -/
private def lowerShear : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  .mk !![1, 0; 1, 1] (by simp [det_fin_two_of])

/-- Generators of `ℤ² ⋊ SL₂(ℤ)` acting by the four Margulis maps: the translations by the unit
vectors, the lower shear and the rotation `ModularGroup.S`. -/
private def margulisGen : Fin 4 → AffineGroup :=
  ![.inl (.ofAdd ![1, 0]), .inl (.ofAdd ![0, 1]), .inr lowerShear, .inr ModularGroup.S]

private theorem affine_margulisGen (m : ℕ) (i : Fin 4) :
    ⇑(affine m (margulisGen i)) = margulisMap m i := by
  funext w
  fin_cases i <;> ext <;>
    simp [margulisGen, margulisMap, affine, translate, linMap, reduce, lowerShear]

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
  -- `S` and the lower shear generate `SL₂(ℤ)`, since `T = S L⁻¹ S⁻¹`.
  have hinr (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) : SemidirectProduct.inr g ∈ H := by
    have hS : SemidirectProduct.inr ModularGroup.S ∈ H := hgen 3
    have hL : SemidirectProduct.inr lowerShear ∈ H := hgen 2
    have hT : ModularGroup.T = ModularGroup.S * lowerShear⁻¹ * ModularGroup.S⁻¹ := by decide
    have hle : Subgroup.closure {ModularGroup.S, ModularGroup.T} ≤
        H.comap SemidirectProduct.inr := by
      rw [Subgroup.closure_le]
      rintro x (rfl | rfl)
      · exact hS
      · rw [SetLike.mem_coe, Subgroup.mem_comap, hT, map_mul, map_mul, map_inv, map_inv]
        exact mul_mem (mul_mem hS (inv_mem hL)) (inv_mem hS)
    exact hle (SpecialLinearGroup.SL2Z_generators ▸ Subgroup.mem_top g)
  refine eq_top_iff.2 fun x _ ↦ ?_
  rw [← SemidirectProduct.inl_left_mul_inr_right x]
  exact mul_mem (hinl _) (hinr _)

/-- Each Margulis map is a bijection. -/
theorem bijective_margulisMap (m : ℕ) (i : Fin 4) : Function.Bijective (margulisMap m i) := by
  rw [← affine_margulisGen]
  exact (affine m (margulisGen i)).bijective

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
    simp only [dotProduct, mulVec, map_apply, margulisMatrix_apply, Nat.cast_sum, Nat.cast_add,
      Nat.cast_ite, Nat.cast_one, Nat.cast_zero, sum_mul, add_mul, ite_mul, one_mul, zero_mul,
      sum_add_distrib]
    have h1 (u : ZMod m × ZMod m) :
        ∑ v, ∑ i, (if v = margulisMap m i u then x v else 0) = ∑ i, x (margulisMap m i u) := by
      rw [sum_comm]
      simp
    have h2 : ∑ u, x u * ∑ v, ∑ i, (if u = margulisMap m i v then x v else 0) =
        ∑ i, ∑ v, x v * x (margulisMap m i v) := by
      simp_rw [mul_sum, mul_ite, mul_zero]
      rw [sum_comm, sum_congr rfl fun v _ ↦ sum_comm, sum_comm]
      simp [mul_comm]
    simp_rw [mul_add, sum_add_distrib, h1, h2, mul_sum, two_mul, sum_add_distrib]
    rw [sum_comm]
  rw [hform]
  simp only [hsq, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin]
  ring

/-! ### The spectral gap -/

omit [NeZero m] in
/-- The translations act transitively on `ℤ/m × ℤ/m`. -/
private theorem exists_mem_range_inl_affine_apply_eq (x y : ZMod m × ZMod m) :
    ∃ g ∈ (SemidirectProduct.inl : _ →* AffineGroup).range, affine m g x = y := by
  refine ⟨SemidirectProduct.inl (.ofAdd ![((y - x).1).cast, ((y - x).2).cast]), ⟨_, rfl⟩, ?_⟩
  ext <;> simp [affine, translate, reduce]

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
  calc _ ≤ ∑ s ∈ univ.image margulisGen, ∑ u, (x (affine m s u) - x u) ^ 2 :=
        hK'.sq_mul_sum_sq_sub_mean_le hδ'.le (affine m) (exists_mem_range_inl_affine_apply_eq m) x
    _ ≤ ∑ i, ∑ u, (x (affine m (margulisGen i) u) - x u) ^ 2 :=
        sum_image_le_of_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _
    _ = _ := by simp_rw [affine_margulisGen]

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
  rw [sub_mulVec, dotProduct_sub, dotProduct_margulisMatrix_mulVec, vecMulVec_mulVec]
  have hmean : ∑ u, x u ^ 2 - (∑ v, x v) ^ 2 / n = ∑ u, (x u - (∑ v, x v) / n) ^ 2 := by
    simpa [n] using sum_sq_div_sub_sq_sum_div univ (a := x) (b := fun _ ↦ 1) (by simp)
  have hJx : x ⬝ᵥ (MulOpposite.op ((fun _ ↦ 1) ⬝ᵥ x) • fun _ ↦ 8 / n) =
      8 / n * (∑ v, x v) ^ 2 := by
    simp [dotProduct, ← sum_mul, sq]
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
