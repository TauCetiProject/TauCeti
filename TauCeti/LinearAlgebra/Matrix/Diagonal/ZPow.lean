/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Pi.Units
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Invertibility and lattice transport for diagonal-power period matrices

For a commutative semiring `R`, an `R`-algebra `K` (such as `B_dR⁺ ⊆ B_dR`), an invertible matrix
`W : (Matrix ι ι R)ˣ`, a unit `t : Kˣ`, and integers `k : ι → ℤ`, the product
`H = W.map (algebraMap R K) * diag (t ^ k i)` is a unit in `Matrix ι ι K`
(`Matrix.mapMulDiagonalZPowUnit`). Left multiplication by its inverse defines a canonical
`K`-linear automorphism `Matrix.mapMulDiagonalZPowEquiv W t k : (ι → K) ≃ₗ[K] (ι → K)` that
maps `R^ι` onto `∏ i, t ^ (-k i) · R` (`Matrix.exists_mapMulDiagonalZPowEquiv_comp_iff`) and
intertwines any twisted coordinate action preserving `H` with the corresponding entrywise action
(`Matrix.mapMulDiagonalZPowEquiv_mulVec_comp`).

## Main definitions and results

* `Matrix.mapMulDiagonalZPowUnit`: the product `W.map (algebraMap R K) * diag (t ^ k i)` as a unit
  of `Matrix ι ι K`, with `Matrix.mapMulDiagonalZPowUnit_val` and
  `Matrix.mapMulDiagonalZPowUnit_inv_val`.
* `Matrix.mapMulDiagonalZPowEquiv`: the `K`-linear automorphism of `ι → K` given by left
  multiplication by `(mapMulDiagonalZPowUnit W t k)⁻¹`, with
  `Matrix.mapMulDiagonalZPowEquiv_apply` and `Matrix.mapMulDiagonalZPowEquiv_symm_apply`.
* `Matrix.mul_diagonal_zpow_mulVec_mul_zpow_neg`: left multiplication by
  `W.map (algebraMap R K) * diag (t ^ k i)` sends `i ↦ algebraMap R K (f i) * t ^ (-k i)` to
  `algebraMap R K ∘ (W *ᵥ f)`.
* `Matrix.exists_comp_eq_mul_diagonal_zpow_mulVec_iff`: a vector `b : ι → K` has `H *ᵥ b` in the
  image of `ι → R` if and only if each coordinate `b i` lies in `t ^ (-k i) · R`.
* `Matrix.mapMulDiagonalZPowEquiv_mulVec_comp`: if `M * H.map φ = H`, then
  `mapMulDiagonalZPowEquiv W t k` intertwines `y ↦ M *ᵥ (φ ∘ y)` with `y ↦ φ ∘ y`.
* `Matrix.exists_mapMulDiagonalZPowEquiv_comp_iff`: `mapMulDiagonalZPowEquiv W t k` maps the image
  of `ι → R` onto `∏ i, t ^ (-k i) · R`.

## Provenance

Adapted and generalized from `New.Period.hodgeMatrix_mulVec_mul_zpow_inv`,
`New.Period.exists_comp_eq_hodgeMatrix_mulVec_iff`, and the algebraic basis-change steps of
`New.Period.IsPotentiallyCrystalline.exists_hodge_basis` in `src/Lib/PadicHodge/BlochKato.lean` of
grh-lean (https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

namespace Matrix

variable {ι R K : Type*} [Fintype ι] [DecidableEq ι]
  [CommSemiring R] [CommSemiring K] [Algebra R K]

/-- The matrix `W.map (algebraMap R K) * diag (t ^ k i)` as a unit of `Matrix ι ι K`. -/
def mapMulDiagonalZPowUnit (W : (Matrix ι ι R)ˣ) (t : Kˣ) (k : ι → ℤ) : (Matrix ι ι K)ˣ :=
  Units.map (algebraMap R K).mapMatrix.toMonoidHom W *
    Units.map (Matrix.diagonalRingHom ι K).toMonoidHom (MulEquiv.piUnits.symm fun i ↦ t ^ k i)

@[simp]
theorem mapMulDiagonalZPowUnit_val (W : (Matrix ι ι R)ˣ) (t : Kˣ) (k : ι → ℤ) :
    (mapMulDiagonalZPowUnit W t k : Matrix ι ι K) =
      W.val.map (algebraMap R K) * Matrix.diagonal fun i ↦ ((t ^ k i : Kˣ) : K) := by
  simp only [mapMulDiagonalZPowUnit, Units.val_mul, Units.coe_map]
  rfl

@[simp]
theorem mapMulDiagonalZPowUnit_inv_val (W : (Matrix ι ι R)ˣ) (t : Kˣ) (k : ι → ℤ) :
    (↑(mapMulDiagonalZPowUnit W t k)⁻¹ : Matrix ι ι K) =
      (Matrix.diagonal fun i ↦ ((t ^ (-k i) : Kˣ) : K)) *
        (↑W⁻¹ : Matrix ι ι R).map (algebraMap R K) := by
  simp only [mapMulDiagonalZPowUnit, mul_inv_rev, Units.val_mul, Units.coe_map_inv]
  congr 1
  funext i
  simp [MulEquiv.piUnits, zpow_neg]

/-- The `K`-linear automorphism of `ι → K` given by left multiplication by the inverse of
`W.map (algebraMap R K) * diag (t ^ k i)`. -/
def mapMulDiagonalZPowEquiv (W : (Matrix ι ι R)ˣ) (t : Kˣ) (k : ι → ℤ) :
    (ι → K) ≃ₗ[K] (ι → K) :=
  LinearEquiv.ofLinearMap
    (↑(mapMulDiagonalZPowUnit W t k)⁻¹ : Matrix ι ι K).mulVecLin
    (mapMulDiagonalZPowUnit W t k : Matrix ι ι K).mulVecLin
    (LinearMap.ext fun v ↦ by
      simp only [LinearMap.comp_apply, mulVecLin_apply, LinearMap.id_apply,
        Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec])
    (LinearMap.ext fun v ↦ by
      simp only [LinearMap.comp_apply, mulVecLin_apply, LinearMap.id_apply,
        Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec])

@[simp]
theorem mapMulDiagonalZPowEquiv_apply (W : (Matrix ι ι R)ˣ) (t : Kˣ) (k : ι → ℤ) (v : ι → K) :
    mapMulDiagonalZPowEquiv W t k v =
      (↑(mapMulDiagonalZPowUnit W t k)⁻¹ : Matrix ι ι K) *ᵥ v := by
  simp [mapMulDiagonalZPowEquiv]

@[simp]
theorem mapMulDiagonalZPowEquiv_symm_apply (W : (Matrix ι ι R)ˣ) (t : Kˣ) (k : ι → ℤ)
    (v : ι → K) :
    (mapMulDiagonalZPowEquiv W t k).symm v =
      (W.val.map (algebraMap R K) * Matrix.diagonal fun i ↦ ((t ^ k i : Kˣ) : K)) *ᵥ v := by
  simp [mapMulDiagonalZPowEquiv, LinearEquiv.symm_ofLinearMap]

/-- Left multiplication by `W.map (algebraMap R K) * diag (t ^ k i)` sends the vector with
coordinates `algebraMap R K (f i) * t ^ (-k i)` to `algebraMap R K ∘ (W *ᵥ f)`. -/
theorem mul_diagonal_zpow_mulVec_mul_zpow_neg (W : Matrix ι ι R) (t : Kˣ) (k : ι → ℤ)
    (f : ι → R) :
    (W.map (algebraMap R K) * Matrix.diagonal fun i ↦ ((t ^ k i : Kˣ) : K)) *ᵥ
        (fun i ↦ algebraMap R K (f i) * ((t ^ (-k i) : Kˣ) : K)) =
      algebraMap R K ∘ (W *ᵥ f) := by
  have hdiag : (Matrix.diagonal fun i ↦ ((t ^ k i : Kˣ) : K)) *ᵥ
      (fun i ↦ algebraMap R K (f i) * ((t ^ (-k i) : Kˣ) : K)) = algebraMap R K ∘ f :=
    funext fun i ↦ by
      rw [Matrix.mulVec_diagonal, Function.comp_apply, mul_left_comm, ← Units.val_mul,
        ← _root_.zpow_add, add_neg_cancel, zpow_zero, Units.val_one, mul_one]
  rw [← Matrix.mulVec_mulVec, hdiag]
  exact (funext ((algebraMap R K).map_mulVec W f)).symm

/-- For an invertible matrix `W : (Matrix ι ι R)ˣ`, a vector `b : ι → K` has
`(W.map (algebraMap R K) * diag (t ^ k i)) *ᵥ b` in the image of `ι → R` if and only if each
coordinate `b i` lies in `t ^ (-k i) · R`. -/
theorem exists_comp_eq_mul_diagonal_zpow_mulVec_iff (W : (Matrix ι ι R)ˣ) (t : Kˣ) (k : ι → ℤ)
    (b : ι → K) :
    (∃ x : ι → R, algebraMap R K ∘ x =
        (W.val.map (algebraMap R K) * Matrix.diagonal fun i ↦ ((t ^ k i : Kˣ) : K)) *ᵥ b) ↔
      ∀ i : ι, ∃ r : R, b i = algebraMap R K r * ((t ^ (-k i) : Kˣ) : K) := by
  constructor
  · rintro ⟨x, hx⟩
    let f : ι → R := (↑W⁻¹ : Matrix ι ι R) *ᵥ x
    have hWf : algebraMap R K ∘ (W.val *ᵥ f) =
        (mapMulDiagonalZPowUnit W t k : Matrix ι ι K) *ᵥ b := by
      simp [f, Matrix.mulVec_mulVec, hx]
    have heq := congrArg (mapMulDiagonalZPowEquiv W t k)
      ((mul_diagonal_zpow_mulVec_mul_zpow_neg W.val t k f).trans hWf)
    exact fun i ↦ ⟨f i, by
      simpa only [mapMulDiagonalZPowEquiv_apply, ← mapMulDiagonalZPowUnit_val,
        Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec] using (congrFun heq i).symm⟩
  · intro hb; choose f hf using hb
    exact ⟨W.val *ᵥ f, by
      rw [← mul_diagonal_zpow_mulVec_mul_zpow_neg W.val t k f]
      exact congrArg _ (funext fun i ↦ (hf i).symm)⟩

/-- If `M * H.map φ = H` for `H = W.map (algebraMap R K) * diag (t ^ k i)`, then
`mapMulDiagonalZPowEquiv W t k` intertwines `y ↦ M *ᵥ (φ ∘ y)` with `y ↦ φ ∘ y`. -/
theorem mapMulDiagonalZPowEquiv_mulVec_comp (W : (Matrix ι ι R)ˣ) (t : Kˣ) (k : ι → ℤ)
    {M : Matrix ι ι K} {φ : K →+* K}
    (hinv : M * (W.val.map (algebraMap R K) * Matrix.diagonal fun i ↦ ((t ^ k i : Kˣ) : K)).map φ =
      W.val.map (algebraMap R K) * Matrix.diagonal fun i ↦ ((t ^ k i : Kˣ) : K))
    (y : ι → K) :
    mapMulDiagonalZPowEquiv W t k (M *ᵥ (φ ∘ y)) = φ ∘ mapMulDiagonalZPowEquiv W t k y := by
  let H : Matrix ι ι K := W.val.map (algebraMap R K) * Matrix.diagonal fun i ↦ ((t ^ k i : Kˣ) : K)
  obtain ⟨b, rfl⟩ := (mapMulDiagonalZPowEquiv W t k).symm.surjective y
  have hmap : φ ∘ (H *ᵥ b) = H.map φ *ᵥ (φ ∘ b) := funext (φ.map_mulVec H b)
  rw [(mapMulDiagonalZPowEquiv W t k).apply_symm_apply,
    ← (mapMulDiagonalZPowEquiv W t k).eq_symm_apply]
  simp only [mapMulDiagonalZPowEquiv_symm_apply]
  rw [hmap, Matrix.mulVec_mulVec, hinv]

/-- `mapMulDiagonalZPowEquiv W t k` maps the image of `ι → R` onto `∏ i, t ^ (-k i) · R`. -/
theorem exists_mapMulDiagonalZPowEquiv_comp_iff (W : (Matrix ι ι R)ˣ) (t : Kˣ) (k : ι → ℤ)
    (b : ι → K) :
    (∃ x : ι → R, mapMulDiagonalZPowEquiv W t k (algebraMap R K ∘ x) = b) ↔
      ∀ i : ι, ∃ r : R, b i = algebraMap R K r * ((t ^ (-k i) : Kˣ) : K) := by
  simpa only [← (mapMulDiagonalZPowEquiv W t k).eq_symm_apply,
    mapMulDiagonalZPowEquiv_symm_apply] using
    exists_comp_eq_mul_diagonal_zpow_mulVec_iff W t k b

end Matrix
