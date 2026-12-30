/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.IsotropicSplitting.Transfer
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Form

/-!
# The unitary group acts on isotropic splittings

Let `D = (k, l, ι)` be an isotropic splitting of a hermitian Gram matrix `A` over `A₀` along `p`
(`TauCeti.IsotropicSplitting`). An element `g` of the unitary group of `A` moves `D` to the
splitting `g • D` with frames `g k`, `g l` and core embedding `g ι`: this is the pullback of `D` by
the frames `g⁻¹` and `1` (`TauCeti.IsotropicSplitting.pullback`). The coordinates of `g • D` are
those of `D` composed with `g⁻¹`.

## Main definitions

* a `MulAction` instance: the unitary group of `A` acts on the splittings of `A` over `A₀`, by
  `g • D = D.pullback` at the frames `g⁻¹` and `1`.

## Main results

* `TauCeti.IsotropicSplitting.smul_def`: `g • D` is the pullback of `D` by `g⁻¹` and `1`.
* `TauCeti.IsotropicSplitting.smul_k`, `smul_l`, `smul_ι`: the frames of `g • D`.
* `TauCeti.IsotropicSplitting.smul_kCoord`, `smul_lCoord`, `smul_ιCoord`: the coordinates of
  `g • D`.
-/

public section

noncomputable section

open Matrix

namespace TauCeti.IsotropicSplitting

variable {R : Type*} [CommRing R] [StarRing R] {n n₀ p : Type*} [Fintype n] [DecidableEq n]
  [Fintype n₀] [DecidableEq n₀] [Fintype p] [DecidableEq p] {A : Matrix n n R}
  {A₀ : Matrix n₀ n₀ R}

/-- An element `g` of the unitary group of `A` moves a splitting of `A` over `A₀`: `g • D` is the
pullback of `D` by the frames `g⁻¹` and `1`, with frames `g k`, `g l` and core embedding `g ι`. -/
instance : SMul (unitaryGroupOf A) (IsotropicSplitting A A₀ p) where
  smul g D := D.pullback (x := ((g⁻¹ : unitaryGroupOf A) : GL n R)) (x₀ := 1)
    (mem_unitaryGroupOf_iff.1 (g⁻¹).property) (by simp)

variable (D : IsotropicSplitting A A₀ p) (g : unitaryGroupOf A)

/-- The action is the pullback by the frames `g⁻¹` and `1`. -/
theorem smul_def : g • D = D.pullback (x := ((g⁻¹ : unitaryGroupOf A) : GL n R)) (x₀ := 1)
    (mem_unitaryGroupOf_iff.1 (g⁻¹).property) (by simp) :=
  (rfl)

@[simp]
theorem smul_k : (g • D).k = ((g : GL n R) : Matrix n n R) * D.k := by
  simp [smul_def, Matrix.coe_units_inv]

@[simp]
theorem smul_l : (g • D).l = ((g : GL n R) : Matrix n n R) * D.l := by
  simp [smul_def, Matrix.coe_units_inv]

@[simp]
theorem smul_ι : (g • D).ι = ((g : GL n R) : Matrix n n R) * D.ι := by
  simp [smul_def, Matrix.coe_units_inv]

/-- The coordinate along `k` of the moved splitting is `kCoord g⁻¹`. -/
@[simp]
theorem smul_kCoord :
    (g • D).kCoord = D.kCoord * (((g⁻¹ : unitaryGroupOf A) : GL n R) : Matrix n n R) := by
  rw [smul_def, pullback_kCoord]

/-- The coordinate along `l` of the moved splitting is `lCoord g⁻¹`. -/
@[simp]
theorem smul_lCoord :
    (g • D).lCoord = D.lCoord * (((g⁻¹ : unitaryGroupOf A) : GL n R) : Matrix n n R) := by
  rw [smul_def, pullback_lCoord]

/-- The coordinate along the core of the moved splitting is `ιCoord g⁻¹`. -/
@[simp]
theorem smul_ιCoord :
    (g • D).ιCoord = D.ιCoord * (((g⁻¹ : unitaryGroupOf A) : GL n R) : Matrix n n R) := by
  rw [smul_def, pullback_ιCoord]
  simp

/-- The unitary group of `A` acts on the splittings of `A` over `A₀`. -/
instance : MulAction (unitaryGroupOf A) (IsotropicSplitting A A₀ p) where
  one_smul D := IsotropicSplitting.ext (by simp) (by simp) (by simp)
  mul_smul g h D :=
    IsotropicSplitting.ext (by simp [Matrix.mul_assoc]) (by simp [Matrix.mul_assoc])
      (by simp [Matrix.mul_assoc])

end TauCeti.IsotropicSplitting
