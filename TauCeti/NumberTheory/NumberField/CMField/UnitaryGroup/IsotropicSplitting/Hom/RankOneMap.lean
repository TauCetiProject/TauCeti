/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.RankOneMap
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IsotropicSplitting.Hom.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.SpanningColumns

/-!
# The frame `k` of the induced splitting of `Hom(V, T)` through rank-one maps

Let `D` be an isotropic splitting of a framed hermitian space `V` over `V₀` along `p`, with
isotropic frame `k`, and let `T` be a framed hermitian space on `n′`. The induced splitting of
`Hom(V, T)` over `Hom(V₀, T)` (`TauCeti.IsotropicSplitting.homSource`) has the frame
`J_T⁻¹ ⊗ lCoordᵀ`. This file describes it through the rank-one maps `u ⟨v, ·⟩_V`
(`TauCeti.FramedHermitianSpace.rankOneMap`): its columns are the maps `(J_T⁻¹)_i ⟨k_j, ·⟩_V`, it
spans the span of the maps `u_i ⟨k_j, ·⟩_V` for any spanning family `u` of `E^{n′}`, and it carries
the rational vector of `J_T z` to the rational map `z lCoord = z k* J_V`.

## Main results

* `TauCeti.IsotropicSplitting.rationalVectors_hom_mul_lCoord`: the rational vector of `Hom(V, T)`
  of the map `z lCoord` is the vector `x⁻¹ k (J_T z)` of the induced splitting.
* `TauCeti.IsotropicSplitting.sum_rankOneMap_k_col`: `∑_j z_j ⟨k_j, ·⟩_V = Z lCoord`.
* `TauCeti.IsotropicSplitting.homSource_k_col`: the columns of the frame of the induced splitting
  are the rank-one maps `(J_T⁻¹)_i ⟨k_j, ·⟩_V`.
* `TauCeti.IsotropicSplitting.range_homSource_k_mulVecLin`: the span of these columns is the span
  of the rank-one maps `u_i ⟨k_j, ·⟩_V`, for any spanning family `u` of `E^{n′}`.

## Attribution

Adapted from `New.SiegelWeil.theta_sub_zeroTerm_rho_ratMap` and the private lemma
`New.SiegelWeil.mem_span_homSource_k_iff` in `src/New/OneLift/FalseLifts/HyperbolicPlaneStep.lean`
of https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean). There the splitting is along one plane and
`T` has signs `1`; here `p` and `T` are arbitrary.
-/

public section
noncomputable section

open Matrix NumberField
open scoped Kronecker

namespace TauCeti

namespace IsotropicSplitting

section RankOneSum

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {n n₀ n' p : Type*} [Fintype n]
  [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype p] [DecidableEq p] {s : n → ℤˣ}
  {V : FramedHermitianSpace E s} {A₀ : Matrix n₀ n₀ E} (D : IsotropicSplitting V.gram A₀ p)

/-- The sum of the rank-one maps `z_j ⟨k_j, ·⟩_V` of the columns `k_j` of the frame `k` is the
map `Z lCoord`, with `Z` the matrix of columns `z_j`. -/
theorem sum_rankOneMap_k_col (z : p → n' → E) :
    ∑ j, V.rankOneMap (z j) (D.k.col j) = vec ((of fun i j ↦ z j i) * D.lCoord)ᵀ := by
  rw [V.sum_rankOneMap_col, lCoord_def]

end RankOneSum

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n n₀ n' p : Type*} [Fintype n]
  [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype n'] [DecidableEq n'] [Fintype p]
  [DecidableEq p] {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {s' : n' → ℤˣ} {V : FramedHermitianSpace E s}
  {V₀ : FramedHermitianSpace E s₀} (D : IsotropicSplitting V.gram V₀.gram p)
  (T : FramedHermitianSpace E s')

/-- **Rational `k`-vectors of `Hom(V, T)`**: the rational vector of `Hom(V, T)` of the rational map
`z lCoord = z k* J_V`, for `z ∈ M_{n′ × p}(E)`, is the vector `x⁻¹ k (J_T z)` of the induced
splitting at the rational vector `J_T z` of `E^{n′ × p}`. -/
theorem rationalVectors_hom_mul_lCoord (z : Matrix n' p E) :
    (V.hom T).rationalVectors (vec (z * D.lCoord)ᵀ) =
      (D.homSource T).kVec ((FramedHermitianSpace.standard E (n' × p)).rationalVectors
        (vec (T.gram * z)ᵀ)) := by
  -- `(J_T⁻¹ ⊗ lCoordᵀ) vec((J_T z)ᵀ) = vec((J_T⁻¹ J_T z lCoord)ᵀ)`.
  rw [kVec_rationalVectors, homSource_k, kronecker_mulVec_vec, ← transpose_mul, ← transpose_mul,
    Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _
      ((isUnit_iff_isUnit_det _).1 T.isUnit_gram)]

/-- **The columns of the induced frame are rank-one maps**: the column `(i, j)` of the frame
`J_T⁻¹ ⊗ lCoordᵀ` of the induced splitting of `Hom(V, T)` is the map `(J_T⁻¹)_i ⟨k_j, ·⟩_V`. -/
theorem homSource_k_col :
    (D.homSource T).k.col = fun ij : n' × p ↦ V.rankOneMap (T.gram⁻¹.col ij.1) (D.k.col ij.2) := by
  funext ⟨i, j⟩ ⟨r₁, r₂⟩
  simp only [col_apply, homSource_k, kronecker_apply, transpose_apply,
    FramedHermitianSpace.rankOneMap_apply, lCoord_def, Matrix.mul_apply, vecMul, dotProduct,
    conjTranspose_apply, Pi.star_apply]

/-- The span of the columns of the frame `k` of the induced splitting of `Hom(V, T)` is the span of
the rank-one maps `u_i ⟨k_j, ·⟩_V`, for every spanning family `u` of `E^{n′}`. -/
theorem range_homSource_k_mulVecLin {ι : Type*} {u : ι → n' → E}
    (hu : Submodule.span E (Set.range u) = ⊤) :
    LinearMap.range (D.homSource T).k.mulVecLin =
      Submodule.span E (Set.range fun ij : ι × p ↦ V.rankOneMap (u ij.1) (D.k.col ij.2)) := by
  have h_cols : Submodule.span E (Set.range T.gram⁻¹.col) = ⊤ := by
    simpa only [coe_units_inv, IsUnit.unit_spec] using
      GeneralLinearGroup.span_range_col_eq_top T.isUnit_gram.unit⁻¹
  rw [Matrix.range_mulVecLin, V.span_rankOneMap_eq_of_span_eq_top hu,
    ← V.span_rankOneMap_eq_of_span_eq_top h_cols, homSource_k_col]

end IsotropicSplitting

end TauCeti
