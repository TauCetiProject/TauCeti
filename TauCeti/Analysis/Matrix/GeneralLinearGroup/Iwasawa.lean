/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Exponential.Triangular.Log
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Iwasawa
import TauCeti.Analysis.Matrix.Exponential.Diagonal
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Logarithms of the Iwasawa factors of a matrix

Let `𝕜` be `ℝ` or `ℂ`, or more generally any `RCLike` field. Every `g : GL n 𝕜` is uniquely `k a u`
with `k` unitary, `a` real diagonal with positive entries and `u` upper unitriangular
(`TauCeti.iwasawaHomeomorph`). This file defines the matrix logarithms `log a` and `log u` of the
two triangular factors. They are characterized by `g = k * exp X * exp Y` with `X` real diagonal and
`Y` strictly upper triangular. Their smoothness is proved in
`TauCeti/Geometry/Lie/Iwasawa/Logarithm.lean`.

## Main definitions

* `Matrix.GeneralLinearGroup.iwasawaDiagonalLog`: the logarithm of the positive diagonal factor, a
  real matrix.
* `Matrix.GeneralLinearGroup.iwasawaUnitriangularLog`: the logarithm of the unitriangular factor.

## Main results

In the namespace `Matrix.GeneralLinearGroup`:

* `iwasawaDiagonalLog_eq_triangularLog` and `iwasawaUnitriangularLog_eq_triangularLog`: the
  logarithms are the triangular logarithms of the two factors.
* `exp_iwasawaDiagonalLog` and `exp_iwasawaUnitriangularLog`: the exponentials of the logarithms are
  the two factors.
* `isDiag_iwasawaDiagonalLog`, `strictBlockTriangular_iwasawaUnitriangularLog` and
  `exists_eq_mul_exp_iwasawaDiagonalLog_mul_exp_iwasawaUnitriangularLog`: the first logarithm is
  diagonal, the second is strictly upper triangular, and `g = k * exp X * exp Y` for them and some
  unitary `k`.
* `iwasawaDiagonalLog_eq` and `iwasawaUnitriangularLog_eq`: if `g = k * exp X * exp Y` with `k`
  unitary, `X` real diagonal and `Y` strictly upper triangular, the logarithms are `X` and `Y`.

## References

* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Chapter VI, §4.
-/

public noncomputable section

open NormedSpace TauCeti

namespace Matrix.GeneralLinearGroup

variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}

/-- The logarithm of the positive diagonal factor `a` of the Iwasawa decomposition `g = k a u` of an
invertible matrix. It is a real matrix. -/
def iwasawaDiagonalLog (g : GL (Fin n) 𝕜) : Matrix (Fin n) (Fin n) ℝ :=
  triangularLog n (((iwasawaHomeomorph 𝕜 n).symm g).2.1 : GL (Fin n) ℝ)

/-- The logarithm of the unitriangular factor `u` of the Iwasawa decomposition `g = k a u` of an
invertible matrix. -/
def iwasawaUnitriangularLog (g : GL (Fin n) 𝕜) : Matrix (Fin n) (Fin n) 𝕜 :=
  triangularLog n (((iwasawaHomeomorph 𝕜 n).symm g).2.2 : GL (Fin n) 𝕜)

/-- The logarithm of the diagonal Iwasawa factor is its triangular logarithm. -/
theorem iwasawaDiagonalLog_eq_triangularLog (g : GL (Fin n) 𝕜) : iwasawaDiagonalLog g =
    triangularLog n (((iwasawaHomeomorph 𝕜 n).symm g).2.1 : GL (Fin n) ℝ) :=
  (rfl)

/-- The logarithm of the unitriangular Iwasawa factor is its triangular logarithm. -/
theorem iwasawaUnitriangularLog_eq_triangularLog (g : GL (Fin n) 𝕜) : iwasawaUnitriangularLog g =
    triangularLog n (((iwasawaHomeomorph 𝕜 n).symm g).2.2 : GL (Fin n) 𝕜) :=
  (rfl)

/-- The logarithm of the diagonal Iwasawa factor is diagonal. -/
theorem isDiag_iwasawaDiagonalLog (g : GL (Fin n) 𝕜) : (iwasawaDiagonalLog g).IsDiag := by
  obtain ⟨d, hd, hgd⟩ :=
    mem_posDiagonalSubgroup_iff.1 (((iwasawaHomeomorph 𝕜 n).symm g).2.1).property
  have h : diagonal d = exp (diagonal fun i ↦ Real.log (d i)) := by
    rw [(isDiag_diagonal _).exp_eq_diagonal]
    simp [Real.exp_log (hd _)]
  rw [iwasawaDiagonalLog, hgd, h,
    triangularLog_exp (blockTriangular_diagonal _) fun _ ↦ RCLike.im_to_real]
  exact isDiag_diagonal _

/-- The logarithm of the unitriangular Iwasawa factor is strictly upper triangular. -/
theorem strictBlockTriangular_iwasawaUnitriangularLog (g : GL (Fin n) 𝕜) :
    (iwasawaUnitriangularLog g).StrictBlockTriangular id := fun i j hij ↦ by
  rcases (show j ≤ i from hij).lt_or_eq with h | rfl
  · exact isUpperTriangular_triangularLog n _ h
  · rw [iwasawaUnitriangularLog, triangularLog_apply_diag, UpperUnitriangularGroup.apply_diag]
    simp

/-- The exponential of the logarithm of the diagonal Iwasawa factor is that factor. -/
theorem exp_iwasawaDiagonalLog (g : GL (Fin n) 𝕜) : exp (iwasawaDiagonalLog g) =
    (((iwasawaHomeomorph 𝕜 n).symm g).2.1 : GL (Fin n) ℝ).val := by
  obtain ⟨d, hd, hgd⟩ :=
    mem_posDiagonalSubgroup_iff.1 (((iwasawaHomeomorph 𝕜 n).symm g).2.1).property
  refine exp_triangularLog (hgd ▸ blockTriangular_diagonal d) (fun _ ↦ RCLike.im_to_real)
    fun i ↦ ?_
  simpa [hgd] using hd i

/-- The exponential of the logarithm of the unitriangular Iwasawa factor is that factor. -/
theorem exp_iwasawaUnitriangularLog (g : GL (Fin n) 𝕜) : exp (iwasawaUnitriangularLog g) =
    (((iwasawaHomeomorph 𝕜 n).symm g).2.2 : GL (Fin n) 𝕜).val :=
  exp_triangularLog (UpperUnitriangularGroup.isUpperTriangular _) (fun i ↦ by simp)
    fun i ↦ by simp

/-- **The Iwasawa decomposition in logarithmic form**: every invertible matrix `g` is
`k * exp X * exp Y` with `k` unitary, for its logarithms `X = iwasawaDiagonalLog g` and
`Y = iwasawaUnitriangularLog g`. -/
theorem exists_eq_mul_exp_iwasawaDiagonalLog_mul_exp_iwasawaUnitriangularLog (g : GL (Fin n) 𝕜) :
    ∃ k ∈ unitarySubgroup (GL (Fin n) 𝕜), (g : Matrix (Fin n) (Fin n) 𝕜) =
      k * (exp (iwasawaDiagonalLog g)).map (algebraMap ℝ 𝕜) * exp (iwasawaUnitriangularLog g) := by
  refine ⟨((iwasawaHomeomorph 𝕜 n).symm g).1, ((iwasawaHomeomorph 𝕜 n).symm g).1.property, ?_⟩
  rw [exp_iwasawaDiagonalLog, exp_iwasawaUnitriangularLog, ← GeneralLinearGroup.val_map_apply,
    ← Units.val_mul, ← Units.val_mul, ← iwasawaHomeomorph_apply, Homeomorph.apply_symm_apply]

variable {g k : GL (Fin n) 𝕜} {X : Matrix (Fin n) (Fin n) ℝ} {Y : Matrix (Fin n) (Fin n) 𝕜}

/-- The factors of `k * exp X * exp Y`, for `k` unitary, `X` real diagonal and `Y` strictly upper
triangular, are `k`, `exp X` and `exp Y`. -/
private theorem iwasawaHomeomorph_symm_eq (hk : k ∈ unitarySubgroup (GL (Fin n) 𝕜))
    (hX : X.IsDiag) (hY : Y.StrictBlockTriangular id)
    (hg : (g : Matrix (Fin n) (Fin n) 𝕜) = k * (exp X).map (algebraMap ℝ 𝕜) * exp Y) :
    ((((iwasawaHomeomorph 𝕜 n).symm g).2.1 : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) = exp X ∧
      ((((iwasawaHomeomorph 𝕜 n).symm g).2.2 : GL (Fin n) 𝕜) : Matrix (Fin n) (Fin n) 𝕜) =
        exp Y := by
  let a : GL (Fin n) ℝ := (Matrix.isUnit_exp X).unit
  let u : GL (Fin n) 𝕜 := (Matrix.isUnit_exp Y).unit
  have ha : a ∈ posDiagonalSubgroup (Fin n) ℝ :=
    mem_posDiagonalSubgroup_iff.2 ⟨_, fun i ↦ Real.exp_pos _, hX.exp_eq_diagonal⟩
  have hu : u ∈ upperUnitriangularGroup (Fin n) 𝕜 :=
    UpperUnitriangularGroup.mem_iff.2 hY.isUpperUnitriangular_normedSpace_exp
  have h : g = iwasawaHomeomorph 𝕜 n (⟨k, hk⟩, ⟨a, ha⟩, ⟨u, hu⟩) := by
    refine Units.ext ?_
    rw [iwasawaHomeomorph_apply, hg, Units.val_mul, Units.val_mul, GeneralLinearGroup.val_map_apply]
    simp [a, u]
  rw [h, Homeomorph.symm_apply_apply]
  exact ⟨rfl, rfl⟩

/-- If `g = k * exp X * exp Y` with `k` unitary, `X` real diagonal and `Y` strictly upper
triangular, the logarithm of the diagonal Iwasawa factor of `g` is `X`. -/
theorem iwasawaDiagonalLog_eq (hk : k ∈ unitarySubgroup (GL (Fin n) 𝕜))
    (hX : X.IsDiag) (hY : Y.StrictBlockTriangular id)
    (hg : (g : Matrix (Fin n) (Fin n) 𝕜) = k * (exp X).map (algebraMap ℝ 𝕜) * exp Y) :
    iwasawaDiagonalLog g = X := by
  rw [iwasawaDiagonalLog, (iwasawaHomeomorph_symm_eq hk hX hY hg).1]
  exact triangularLog_exp (fun i j hij ↦ hX hij.ne') fun _ ↦ RCLike.im_to_real

/-- If `g = k * exp X * exp Y` with `k` unitary, `X` real diagonal and `Y` strictly upper
triangular, the logarithm of the unitriangular Iwasawa factor of `g` is `Y`. -/
theorem iwasawaUnitriangularLog_eq (hk : k ∈ unitarySubgroup (GL (Fin n) 𝕜))
    (hX : X.IsDiag) (hY : Y.StrictBlockTriangular id)
    (hg : (g : Matrix (Fin n) (Fin n) 𝕜) = k * (exp X).map (algebraMap ℝ 𝕜) * exp Y) :
    iwasawaUnitriangularLog g = Y := by
  rw [iwasawaUnitriangularLog, (iwasawaHomeomorph_symm_eq hk hX hY hg).2]
  exact triangularLog_exp hY.blockTriangular fun i ↦ by rw [hY (le_refl i), map_zero]

end Matrix.GeneralLinearGroup
