/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.IsotropicSplitting

/-!
# Line shifts in a unitary unipotent radical

An isotropic column of the core of a splitting gives an additive family of unipotent
translations indexed by rows. For two isotropic columns spanning a hyperbolic plane, exchanging
their translations introduces a central shear whose parameter is a skew outer product of the
rows. The sign of this shear determines the character factor when exchanging the translations
in a Fourier coefficient along the center.

Columns `u` of the core that form the frame `ι u` of a second splitting can be added to the frame
`k`. A shear along the frame `(ι u, k)` is then the product of a shear along `k`, the unipotent
translation with core displacement `u b` and a shear along `ι u`
(`TauCeti.IsotropicSplitting.shear_fromBlocks`).

The application to partial means follows the exchange of line shifts in
`New.Space.Splitting.centreCoeff_eq_mul_of_shiftedMean_eq_smul` in
[grh-lean, `Lib/SiegelWeil/SingularForms/CentreCoefficients.lean` at `72fead1`][centre].

The factorization of shears along the frame `(ι u, k)` follows
`New.Space.Splitting.radicalCentre_comp_fromBlocks` in
`src/Lib/SiegelWeil/SingularForms/CentreCoefficients.lean` of
leanprover-community/riemann-hypothesis at revision `bc0e48a9c6` (Apache 2.0), which descends from
grh-lean.

[centre]: https://github.com/lsernau/grh-lean/blob/72fead1/grh/src/Lib/SiegelWeil/SingularForms/CentreCoefficients.lean
-/

public section

open Matrix
open scoped MatrixGroups commutatorElement

namespace TauCeti.IsotropicSplitting

variable {R n n₀ p : Type*} [CommRing R] [StarRing R]
  [Fintype n] [Fintype n₀] [Fintype p] [DecidableEq n] [DecidableEq n₀] [DecidableEq p]
  {A : Matrix n n R} {A₀ : Matrix n₀ n₀ R} (D : IsotropicSplitting A A₀ p)
  [Invertible (2 : R)] {j : Rˣ} (hj : star (j : R) = -j)

/-- For an isotropic core column `u`, the translations with displacement `u * a` and
zero corner form a homomorphism from the additive group of rows to the unitary group. -/
noncomputable def lineShift {u : Matrix n₀ Unit R} (hu : uᴴ * A₀ * u = 0) :
    Multiplicative (Matrix Unit p R) →* unitaryGroupOf A where
  toFun a := D.unipotent hj (u * a.toAdd) 0
  map_one' := by simp
  map_mul' a b := by
    have hcross : (u * a.toAdd)ᴴ * A₀ * (u * b.toAdd) = 0 := calc
      _ = a.toAddᴴ * (uᴴ * A₀ * u) * b.toAdd := by
        simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = _ := by simp [hu]
    rw [unipotent_mul_unipotent]
    simp only [hcross, smul_zero, add_zero, toAdd_mul, Matrix.mul_add]

/-- Read a shift as the unipotent with core displacement `u * a` and zero corner. -/
@[simp] theorem lineShift_apply {u : Matrix n₀ Unit R} (hu : uᴴ * A₀ * u = 0)
    (a : Matrix Unit p R) :
    D.lineShift hj hu (Multiplicative.ofAdd a) = D.unipotent hj (u * a) 0 := (rfl)

/-- Exchanging the shifts by rows `a` on `u` and `b` on `v`, in the order `v, u` to `u, v`,
introduces the shear by `M - Mᴴ` for `M = -(bᴴ * a)`. The columns are normalized by
`uᴴ * A₀ * v = 1`, so no scale factor accompanies the row pairing. -/
theorem lineShift_mul_lineShift_eq_shear_mul {u v : Matrix n₀ Unit R}
    (hu : uᴴ * A₀ * u = 0) (hv : vᴴ * A₀ * v = 0) (huv : uᴴ * A₀ * v = 1)
    (a b : Matrix Unit p R) :
    D.lineShift hj hv (Multiplicative.ofAdd b) * D.lineShift hj hu (Multiplicative.ofAdd a) =
      D.shear (aᴴ * b - bᴴ * a) (by simp [conjTranspose_mul, neg_sub]) *
        (D.lineShift hj hu (Multiplicative.ofAdd a) *
          D.lineShift hj hv (Multiplicative.ofAdd b)) := by
  have hvu : vᴴ * A₀ * u = 1 := by
    simpa [conjTranspose_mul, Matrix.mul_assoc, D.isHermitian_core.eq] using
      congrArg (fun M ↦ Mᴴ) huv
  have hpair (x y : Matrix n₀ Unit R) (hxy : xᴴ * A₀ * y = 1) (r s : Matrix Unit p R) :
      (x * r)ᴴ * A₀ * (y * s) = rᴴ * s := calc
    _ = rᴴ * (xᴴ * A₀ * y) * s := by simp only [conjTranspose_mul, Matrix.mul_assoc]
    _ = _ := by simp [hxy]
  simp only [lineShift_apply]
  calc
    _ = ⁅D.unipotent hj (v * b) 0, D.unipotent hj (u * a) 0⁆ *
        (D.unipotent hj (u * a) 0 * D.unipotent hj (v * b) 0) := by
      simp [commutatorElement_def, mul_assoc]
    _ = _ := by
      simp only [D.commutatorElement_unipotent hj, hpair u v huv, hpair v u hvu]

/-- If `f` transforms by `χ` under central shears and is invariant under the shift by `r`,
then adding `r` to the inner line shift multiplies the value by `χ (-(bᴴ * r))`. In a partial
mean over `b`, this is the Fourier multiplier when `χ` is the central character. -/
theorem apply_lineShift_mul_lineShift_add {u v : Matrix n₀ Unit R}
    (hu : uᴴ * A₀ * u = 0) (hv : vᴴ * A₀ * v = 0) (huv : uᴴ * A₀ * v = 1)
    {𝕜 : Type*} [Mul 𝕜] (f : unitaryGroupOf A → 𝕜) (χ : Matrix p p R → 𝕜)
    (hχ : ∀ M g, f (D.shear (M - Mᴴ) (by simp [neg_sub]) * g) = χ M * f g)
    (a b r : Matrix Unit p R) (g : unitaryGroupOf A)
    (hr : ∀ z, f (D.lineShift hj hu (Multiplicative.ofAdd r) * z) = f z) :
    f (D.lineShift hj hv (Multiplicative.ofAdd b) *
        (D.lineShift hj hu (Multiplicative.ofAdd (a + r)) * g)) =
      χ (-(bᴴ * r)) * f (D.lineShift hj hv (Multiplicative.ofAdd b) *
        (D.lineShift hj hu (Multiplicative.ofAdd a) * g)) := by
  have hswap := D.lineShift_mul_lineShift_eq_shear_mul hj hu hv huv r b
  have hskew : -(bᴴ * r) - (-(bᴴ * r))ᴴ = rᴴ * b - bᴴ * r := by
    simp [conjTranspose_mul, sub_eq_add_neg, add_comm]
  rw [add_comm a r, ofAdd_add, map_mul, ← mul_assoc _ _ g, ← mul_assoc, hswap]
  simp only [mul_assoc, ← hskew, hχ, hr]

/-! ### Shears along a frame with two blocks -/

section Blocks

variable {q n₁ n₂ : Type*} [Fintype q] [DecidableEq q] [Fintype n₁] [DecidableEq n₁]
  [Fintype n₂] [DecidableEq n₂] {A₁ : Matrix n₁ n₁ R} {A₂ : Matrix n₂ n₂ R}

/-- **Shears along a frame with two blocks.** Let `u` be columns of the core of `D`, and let `D₁`
and `C` be splittings with frames `ι u` and `(ι u, k)`. The shear of `C` by the skew-hermitian
matrix with blocks `x`, `-b`, `b*`, `y` is the product of the shear of `D` by `y`, the unipotent
element `n(u b, 0)` of `D` and the shear of `D₁` by `x`. -/
theorem shear_fromBlocks {u : Matrix n₀ q R} {D₁ : IsotropicSplitting A A₁ q}
    {C : IsotropicSplitting A A₂ (q ⊕ p)} (h₁ : D₁.k = D.ι * u)
    (hC : C.k = fromCols (D.ι * u) D.k) {x : Matrix q q R} (hx : xᴴ = -x) (b : Matrix q p R)
    {y : Matrix p p R} (hy : yᴴ = -y) :
    C.shear (fromBlocks x (-b) bᴴ y) (by simp [fromBlocks_conjTranspose, fromBlocks_neg, hx, hy]) =
      D.shear y hy * D.unipotent hj (u * b) 0 * D₁.shear x hx := by
  have hu : uᴴ * (A₀ * u) = 0 := by
    have h := D₁.gram_kk
    rw [h₁] at h
    simpa [conjTranspose_mul, Matrix.mul_assoc] using h
  have hu' (Y : Matrix q n R) : uᴴ * (A₀ * (u * Y)) = 0 := by
    simpa [Matrix.mul_assoc] using congrArg (· * Y) hu
  have hub : uᴴ * (A₀ * (u * b)) = 0 := by
    simpa [Matrix.mul_assoc] using congrArg (· * b) hu
  have hl₁ : D₁.lCoord = uᴴ * (A₀ * D.ιCoord) := by
    rw [lCoord_def, h₁, conjTranspose_mul, Matrix.mul_assoc, conjTranspose_ι_mul]
  have hlC : C.lCoord = fromRows (uᴴ * (A₀ * D.ιCoord)) D.lCoord := by
    rw [lCoord_def, hC, conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul,
      conjTranspose_mul, Matrix.mul_assoc, conjTranspose_ι_mul, conjTranspose_k_mul]
  refine unitaryGroupOf.ext ?_
  simp only [Subgroup.coe_mul, Units.val_mul, val_shear, val_unipotent, h₁, hC, hl₁, hlC,
    fromCols_mul_fromBlocks, fromCols_mul_fromRows, conjTranspose_mul, conjTranspose_zero, add_zero,
    smul_zero, Matrix.zero_mul, Matrix.mul_assoc, hu', hub, Matrix.mul_zero, sub_zero,
    Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
    lCoord_mul_k_mul, lCoord_mul_ι_mul, ιCoord_mul_ι_mul, Matrix.mul_neg,
    Matrix.neg_mul]
  abel

end Blocks

end TauCeti.IsotropicSplitting
