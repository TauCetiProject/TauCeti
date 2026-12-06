/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Pi.Units
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Invertibility and lattice transport for unit-diagonal period matrices

For a commutative semiring `R`, an `R`-algebra `K` (such as `B_dR⁺ ⊆ B_dR`), an invertible matrix
`W : (Matrix ι ι R)ˣ`, and a family of units `d : ι → Kˣ`, the product
`H = W.map (algebraMap R K) * diag (d i)` is a unit in `Matrix ι ι K`
(`Matrix.mapMulDiagonalUnit`). Left multiplication by its inverse defines a canonical
`K`-linear automorphism `Matrix.mapMulDiagonalEquiv W d : (ι → K) ≃ₗ[K] (ι → K)` that maps `R^ι`
onto `∏ i, (d i)⁻¹ · R` (`Matrix.exists_mapMulDiagonalEquiv_comp_iff`) and intertwines any twisted
coordinate action preserving `H` with the corresponding entrywise action
(`Matrix.mapMulDiagonalEquiv_mulVec_comp`).

## Main definitions and results

* `Matrix.mapMulDiagonalUnit`: the product `W.map (algebraMap R K) * diag (d i)` as a unit of
  `Matrix ι ι K`, with `Matrix.mapMulDiagonalUnit_val` and `Matrix.mapMulDiagonalUnit_inv_val`.
* `Matrix.mapMulDiagonalEquiv`: the `K`-linear automorphism of `ι → K` given by left multiplication
  by `(mapMulDiagonalUnit W d)⁻¹`, with `Matrix.mapMulDiagonalEquiv_apply` and
  `Matrix.mapMulDiagonalEquiv_symm_apply`.
* `Matrix.mul_diagonal_mulVec_mul_inv`: left multiplication by
  `W.map (algebraMap R K) * diag (d i)` sends `i ↦ algebraMap R K (f i) * (d i)⁻¹` to
  `algebraMap R K ∘ (W *ᵥ f)`.
* `Matrix.exists_comp_eq_mul_diagonal_mulVec_iff`: a vector `b : ι → K` has `H *ᵥ b` in the image
  of `ι → R` if and only if each coordinate `b i` lies in `(d i)⁻¹ · R`.
* `Matrix.mapMulDiagonalEquiv_mulVec_comp`: if `M * H.map φ = H`, then `mapMulDiagonalEquiv W d`
  intertwines `y ↦ M *ᵥ (φ ∘ y)` with `y ↦ φ ∘ y`.
* `Matrix.exists_mapMulDiagonalEquiv_comp_iff`: `mapMulDiagonalEquiv W d` maps the image of `ι → R`
  onto `∏ i, (d i)⁻¹ · R`.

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

/-- The matrix `W.map (algebraMap R K) * diag (d i)` as a unit of `Matrix ι ι K`. -/
def mapMulDiagonalUnit (W : (Matrix ι ι R)ˣ) (d : ι → Kˣ) : (Matrix ι ι K)ˣ :=
  Units.map (algebraMap R K).mapMatrix.toMonoidHom W *
    Units.map (Matrix.diagonalRingHom ι K).toMonoidHom (MulEquiv.piUnits.symm d)

@[simp]
theorem mapMulDiagonalUnit_val (W : (Matrix ι ι R)ˣ) (d : ι → Kˣ) :
    (mapMulDiagonalUnit W d : Matrix ι ι K) =
      W.val.map (algebraMap R K) * Matrix.diagonal fun i ↦ (d i : K) := by
  rw [mapMulDiagonalUnit, Units.val_mul, Units.coe_map, Units.coe_map,
    RingHom.toMonoidHom_eq_coe, RingHom.toMonoidHom_eq_coe,
    MonoidHom.coe_ofClass, MonoidHom.coe_ofClass, RingHom.mapMatrix_apply,
    Matrix.diagonalRingHom_apply]
  exact congrArg (W.val.map (algebraMap R K) * Matrix.diagonal ·)
    (funext fun i ↦ MulEquiv.val_piUnits_symm_apply d i)

@[simp]
theorem mapMulDiagonalUnit_inv_val (W : (Matrix ι ι R)ˣ) (d : ι → Kˣ) :
    (↑(mapMulDiagonalUnit W d)⁻¹ : Matrix ι ι K) =
      (Matrix.diagonal fun i ↦ (↑(d i)⁻¹ : K)) * (↑W⁻¹ : Matrix ι ι R).map (algebraMap R K) := by
  rw [mapMulDiagonalUnit, _root_.mul_inv_rev, Units.val_mul, Units.coe_map_inv,
    Units.coe_map_inv, RingHom.toMonoidHom_eq_coe, RingHom.toMonoidHom_eq_coe,
    MonoidHom.coe_ofClass, MonoidHom.coe_ofClass, RingHom.mapMatrix_apply,
    Matrix.diagonalRingHom_apply, ← map_inv]
  exact congrArg (Matrix.diagonal · * (↑W⁻¹ : Matrix ι ι R).map (algebraMap R K))
    (funext fun i ↦
      (MulEquiv.val_piUnits_symm_apply d⁻¹ i).trans (congrArg Units.val (Pi.inv_apply d i)))

/-- The `K`-linear automorphism of `ι → K` given by left multiplication by the inverse of
`W.map (algebraMap R K) * diag (d i)`. -/
def mapMulDiagonalEquiv (W : (Matrix ι ι R)ˣ) (d : ι → Kˣ) : (ι → K) ≃ₗ[K] (ι → K) :=
  LinearMap.GeneralLinearGroup.generalLinearEquiv K (ι → K)
    (Units.map Matrix.mulVecModuleEnd (mapMulDiagonalUnit W d)⁻¹)

@[simp]
theorem mapMulDiagonalEquiv_apply (W : (Matrix ι ι R)ˣ) (d : ι → Kˣ) (v : ι → K) :
    mapMulDiagonalEquiv W d v = (↑(mapMulDiagonalUnit W d)⁻¹ : Matrix ι ι K) *ᵥ v := by
  rw [mapMulDiagonalEquiv, LinearMap.GeneralLinearGroup.coeFn_generalLinearEquiv]
  simp [Matrix.mulVecModuleEnd_apply]

@[simp]
theorem mapMulDiagonalEquiv_symm_apply (W : (Matrix ι ι R)ˣ) (d : ι → Kˣ) (v : ι → K) :
    (mapMulDiagonalEquiv W d).symm v =
      (W.val.map (algebraMap R K) * Matrix.diagonal fun i ↦ (d i : K)) *ᵥ v := by
  apply (mapMulDiagonalEquiv W d).injective
  simp only [LinearEquiv.apply_symm_apply, mapMulDiagonalEquiv_apply, Matrix.mulVec_mulVec,
    ← mapMulDiagonalUnit_val, Units.inv_mul, Matrix.one_mulVec]

/-- Left multiplication by `W.map (algebraMap R K) * diag (d i)` sends the vector with coordinates
`algebraMap R K (f i) * (d i)⁻¹` to `algebraMap R K ∘ (W *ᵥ f)`. -/
theorem mul_diagonal_mulVec_mul_inv (W : Matrix ι ι R) (d : ι → Kˣ) (f : ι → R) :
    (W.map (algebraMap R K) * Matrix.diagonal fun i ↦ (d i : K)) *ᵥ
        (fun i ↦ algebraMap R K (f i) * (↑(d i)⁻¹ : K)) =
      algebraMap R K ∘ (W *ᵥ f) := by
  have hdiag : (Matrix.diagonal fun i ↦ (d i : K)) *ᵥ
      (fun i ↦ algebraMap R K (f i) * (↑(d i)⁻¹ : K)) = algebraMap R K ∘ f :=
    funext fun i ↦ by rw [Matrix.mulVec_diagonal, Function.comp_apply,
      mul_comm (algebraMap R K (f i)), Units.mul_inv_cancel_left]
  rw [← Matrix.mulVec_mulVec, hdiag]
  exact (funext ((algebraMap R K).map_mulVec W f)).symm

/-- For an invertible matrix `W : (Matrix ι ι R)ˣ`, a vector `b : ι → K` has
`(W.map (algebraMap R K) * diag (d i)) *ᵥ b` in the image of `ι → R` if and only if each coordinate
`b i` lies in `(d i)⁻¹ · R`. -/
theorem exists_comp_eq_mul_diagonal_mulVec_iff (W : (Matrix ι ι R)ˣ) (d : ι → Kˣ) (b : ι → K) :
    (∃ x : ι → R, algebraMap R K ∘ x =
        (W.val.map (algebraMap R K) * Matrix.diagonal fun i ↦ (d i : K)) *ᵥ b) ↔
      ∀ i : ι, ∃ r : R, b i = algebraMap R K r * (↑(d i)⁻¹ : K) := by
  constructor
  · rintro ⟨x, hx⟩
    let f : ι → R := (↑W⁻¹ : Matrix ι ι R) *ᵥ x
    have hWf : algebraMap R K ∘ (W.val *ᵥ f) = (mapMulDiagonalUnit W d : Matrix ι ι K) *ᵥ b := by
      simp [f, Matrix.mulVec_mulVec, hx]
    have heq := congrArg (mapMulDiagonalEquiv W d)
      ((mul_diagonal_mulVec_mul_inv W.val d f).trans hWf)
    exact fun i ↦ ⟨f i, by
      simpa only [mapMulDiagonalEquiv_apply, ← mapMulDiagonalUnit_val,
        Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec] using (congrFun heq i).symm⟩
  · intro hb; choose f hf using hb
    exact ⟨W.val *ᵥ f, by
      rw [← mul_diagonal_mulVec_mul_inv W.val d f]
      exact congrArg _ (funext fun i ↦ (hf i).symm)⟩

/-- If `M * H.map φ = H` for `H = W.map (algebraMap R K) * diag (d i)`, then
`mapMulDiagonalEquiv W d` intertwines `y ↦ M *ᵥ (φ ∘ y)` with `y ↦ φ ∘ y`. -/
theorem mapMulDiagonalEquiv_mulVec_comp (W : (Matrix ι ι R)ˣ) (d : ι → Kˣ)
    {M : Matrix ι ι K} {φ : K →+* K}
    (hinv : M * (W.val.map (algebraMap R K) * Matrix.diagonal fun i ↦ (d i : K)).map φ =
      W.val.map (algebraMap R K) * Matrix.diagonal fun i ↦ (d i : K))
    (y : ι → K) :
    mapMulDiagonalEquiv W d (M *ᵥ (φ ∘ y)) = φ ∘ mapMulDiagonalEquiv W d y := by
  let H : Matrix ι ι K := W.val.map (algebraMap R K) * Matrix.diagonal fun i ↦ (d i : K)
  obtain ⟨b, rfl⟩ := (mapMulDiagonalEquiv W d).symm.surjective y
  have hmap : φ ∘ (H *ᵥ b) = H.map φ *ᵥ (φ ∘ b) := funext (φ.map_mulVec H b)
  rw [(mapMulDiagonalEquiv W d).apply_symm_apply, ← (mapMulDiagonalEquiv W d).eq_symm_apply]
  simp only [mapMulDiagonalEquiv_symm_apply]
  rw [hmap, Matrix.mulVec_mulVec, hinv]

/-- `mapMulDiagonalEquiv W d` maps the image of `ι → R` onto `∏ i, (d i)⁻¹ · R`. -/
theorem exists_mapMulDiagonalEquiv_comp_iff (W : (Matrix ι ι R)ˣ) (d : ι → Kˣ) (b : ι → K) :
    (∃ x : ι → R, mapMulDiagonalEquiv W d (algebraMap R K ∘ x) = b) ↔
      ∀ i : ι, ∃ r : R, b i = algebraMap R K r * (↑(d i)⁻¹ : K) := by
  simpa only [← (mapMulDiagonalEquiv W d).eq_symm_apply, mapMulDiagonalEquiv_symm_apply] using
    exists_comp_eq_mul_diagonal_mulVec_iff W d b

end Matrix
