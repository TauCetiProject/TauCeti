/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import TauCeti.Algebra.Group.Submonoid.Units
public import TauCeti.Analysis.Matrix.FunctionalCalculus
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import TauCeti.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Projection
import TauCeti.Algebra.Ring.Idempotent.Basic
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Normed.Algebra.Basic
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The spectral character of the centralizer of a Hermitian matrix

Let `Z` be a Hermitian matrix over `𝕜 = ℝ` or `ℂ`, with spectral projections
`P_c = cfc ({c}.indicator 1) Z` for its eigenvalues `c`. A matrix `g` commuting with `Z` preserves
each eigenspace of `Z`, and `det (P_c * g + 1 - P_c)` is the determinant of `g` on the eigenspace
of `c`. The function

`Λ g = ∑ c, c * log ‖det (P_c * g + 1 - P_c)‖`

(`Matrix.IsHermitian.spectralLogDet`) is therefore a continuous homomorphism from the invertible
matrices commuting with `Z` to the additive group of `ℝ`
(`Matrix.IsHermitian.spectralCharacter`), and on exponentials it is the trace pairing with `Z`:
`Λ (exp M) = re (trace (Z * M))` for `M` commuting with `Z`
(`Matrix.IsHermitian.spectralLogDet_exp`). In particular `Λ (exp Z)` is the squared Frobenius norm
of `Z`, so the line `t ↦ exp (t Z)` is detected by a continuous real character of every group of
invertible matrices commuting with `Z`.

For `Z = 1` this is `log ‖det g‖`, and for `Z = diag (1, 0)` it is `log |g₁₁|` on the invertible
diagonal matrices.

## Main definitions

* `Matrix.IsHermitian.spectralLogDet`: the function `Λ`.
* `Matrix.IsHermitian.spectralCharacter`: `Λ` as a continuous homomorphism from the units of the
  centralizer of `Z` to `Multiplicative ℝ`.

## Main results

* `Matrix.IsHermitian.spectralLogDet_mul`: `Λ` is additive on invertible matrices commuting
  with `Z`.
* `Matrix.IsHermitian.spectralLogDet_exp`: `Λ (exp M) = re (trace (Z * M))` for `M` commuting
  with `Z`.
-/

public section

noncomputable section

open NormedSpace

namespace Matrix.IsHermitian

variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

open scoped Matrix.Norms.L2Operator

attribute [local instance] Matrix.l2OpNormedAlgebraReal TauCeti.normedAlgebraRatOfReal

variable {Z : Matrix n n 𝕜} (hZ : Z.IsHermitian)

/-- A matrix commuting with `Z` commutes with its spectral projections. -/
private theorem commute_cfc_indicator {g : Matrix n n 𝕜} (hg : Commute g Z) (c : ℝ) :
    Commute g (cfc (Set.indicator {c} (1 : ℝ → ℝ)) Z) :=
  (Commute.cfc_real hg.symm _).symm

omit hZ in
private theorem isIdempotentElem_cfc_indicator (c : ℝ) :
    IsIdempotentElem (cfc (Set.indicator {c} (1 : ℝ → ℝ)) Z) :=
  (TauCeti.isStarProjection_cfc_indicator Z {c}).isIdempotentElem

/-- The **spectral log-determinant** `Λ g = ∑ c, c * log ‖det (P_c * g + 1 - P_c)‖` of a matrix
`g`, where `P_c = cfc ({c}.indicator 1) Z` are the spectral projections of the Hermitian matrix
`Z`. On invertible matrices commuting with `Z` it is a homomorphism to `ℝ`. -/
def spectralLogDet (g : Matrix n n 𝕜) : ℝ :=
  ∑ c ∈ Finset.univ.image hZ.eigenvalues,
    c * Real.log ‖(cfc (Set.indicator {c} (1 : ℝ → ℝ)) Z * g + 1 -
      cfc (Set.indicator {c} (1 : ℝ → ℝ)) Z).det‖

theorem spectralLogDet_def (g : Matrix n n 𝕜) :
    hZ.spectralLogDet g = ∑ c ∈ Finset.univ.image hZ.eigenvalues,
      c * Real.log ‖(cfc (Set.indicator {c} (1 : ℝ → ℝ)) Z * g + 1 -
        cfc (Set.indicator {c} (1 : ℝ → ℝ)) Z).det‖ :=
  (rfl)

omit hZ in
private theorem det_cfc_indicator_mul_ne_zero {g : GL n 𝕜} (hg : Commute (g : Matrix n n 𝕜) Z)
    (c : ℝ) :
    (cfc (Set.indicator {c} (1 : ℝ → ℝ)) Z * g + 1 -
      cfc (Set.indicator {c} (1 : ℝ → ℝ)) Z).det ≠ 0 :=
  (isUnit_det_mul_add_one_sub (isIdempotentElem_cfc_indicator (Z := Z) c) g.isUnit
    (commute_cfc_indicator hg c).symm).ne_zero

/-- The spectral log-determinant vanishes at the identity. -/
@[simp]
theorem spectralLogDet_one : hZ.spectralLogDet 1 = 0 := by
  simp only [spectralLogDet, Matrix.mul_one, add_sub_cancel_left, det_one, norm_one, Real.log_one,
    mul_zero, Finset.sum_const_zero]

/-- The spectral log-determinant is additive on invertible matrices commuting with `Z`. -/
theorem spectralLogDet_mul {g h : GL n 𝕜} (hg : Commute (g : Matrix n n 𝕜) Z)
    (hh : Commute (h : Matrix n n 𝕜) Z) :
    hZ.spectralLogDet ((g : Matrix n n 𝕜) * h) = hZ.spectralLogDet g + hZ.spectralLogDet h := by
  simp only [spectralLogDet, ← Finset.sum_add_distrib, ← mul_add]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [← (isIdempotentElem_cfc_indicator c).mul_add_one_sub_mul_mul_add_one_sub
      (commute_cfc_indicator hg c).symm, det_mul, norm_mul,
    Real.log_mul (norm_ne_zero_iff.2 (det_cfc_indicator_mul_ne_zero hg c))
      (norm_ne_zero_iff.2 (det_cfc_indicator_mul_ne_zero hh c))]

/-- On the exponential of a matrix `M` commuting with `Z`, the spectral log-determinant is the
trace pairing `re (trace (Z * M))`. -/
theorem spectralLogDet_exp {M : Matrix n n 𝕜} (hM : Commute M Z) :
    hZ.spectralLogDet (NormedSpace.exp M) = RCLike.re (Z * M).trace := by
  have h (c : ℝ) : cfc (Set.indicator {c} (1 : ℝ → ℝ)) Z * NormedSpace.exp M + 1 -
      cfc (Set.indicator {c} (1 : ℝ → ℝ)) Z =
      NormedSpace.exp (cfc (Set.indicator {c} (1 : ℝ → ℝ)) Z * M) :=
    ((isIdempotentElem_cfc_indicator c).exp_mul (commute_cfc_indicator hM c).symm).symm
  simp only [spectralLogDet, h, det_exp, RCLike.norm_exp, Real.log_exp]
  conv_rhs => rw [← hZ.sum_smul_cfc_indicator]
  simp only [Finset.sum_mul, trace_sum, map_sum, smul_mul_assoc, trace_smul, RCLike.smul_re]

/-- The spectral log-determinant is continuous on the invertible matrices commuting with `Z`. -/
theorem continuous_spectralLogDet_units_centralizer :
    Continuous fun g : (Submonoid.centralizer {Z}).units ↦
      hZ.spectralLogDet ((g : GL n 𝕜) : Matrix n n 𝕜) := by
  refine continuous_finsetSum _ fun c _ ↦ continuous_const.mul (Continuous.log ?_ fun g ↦ ?_)
  · exact (((continuous_const.mul (Units.continuous_val.comp continuous_subtypeVal)).add
      continuous_const).sub continuous_const).matrix_det.norm
  · exact norm_ne_zero_iff.2 (det_cfc_indicator_mul_ne_zero
      (Submonoid.mem_units_centralizer_singleton_iff.1 g.property) c)

/-- The **spectral character** of the invertible matrices commuting with the Hermitian matrix `Z`:
the spectral log-determinant `Matrix.IsHermitian.spectralLogDet`, as a continuous homomorphism to
the additive group of `ℝ`. -/
def spectralCharacter : (Submonoid.centralizer {Z}).units →ₜ* Multiplicative ℝ where
  toFun g := Multiplicative.ofAdd (hZ.spectralLogDet (g : GL n 𝕜))
  map_one' := by rw [OneMemClass.coe_one, Units.val_one, spectralLogDet_one, ofAdd_zero]
  map_mul' g h := by
    rw [← ofAdd_add, ← spectralLogDet_mul hZ
      (Submonoid.mem_units_centralizer_singleton_iff.1 g.property)
      (Submonoid.mem_units_centralizer_singleton_iff.1 h.property), Subgroup.coe_mul,
      Units.val_mul]
  continuous_toFun := continuous_ofAdd.comp hZ.continuous_spectralLogDet_units_centralizer

@[simp]
theorem toAdd_spectralCharacter_apply (g : (Submonoid.centralizer {Z}).units) :
    Multiplicative.toAdd (hZ.spectralCharacter g) =
      hZ.spectralLogDet ((g : GL n 𝕜) : Matrix n n 𝕜) :=
  (rfl)

end Matrix.IsHermitian
