/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import TauCeti.Algebra.Module.Primitive.Basic
import Mathlib.LinearAlgebra.Matrix.Dual
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Elementary.EuclideanDomain
import TauCeti.LinearAlgebra.Unimodular
import TauCeti.LinearAlgebra.Unimodular.Gcd

/-!
# Primitive vectors in `ℤⁿ` and columns of unimodular matrices

A vector of an integer module is primitive (`TauCeti.IsPrimitive`) exactly when it is unimodular
over `ℤ` (`TauCeti.isPrimitive_iff_isUnimodular`). For a finite coordinate vector this means that
its entries have greatest common divisor one. Invertible integer matrices preserve primitivity, so
their columns are primitive; conversely, as soon as there are two coordinates, every primitive
vector is a prescribed column of an integer matrix of determinant one.

## Main results

* `TauCeti.isPrimitive_pi_iff_gcd_eq_one`: a finite integer vector is primitive exactly when the
  gcd of its entries is one.
* `Matrix.GeneralLinearGroup.isPrimitive_mulVec_iff`: invertible integer matrices preserve and
  reflect primitivity.
* `TauCeti.IsPrimitive.exists_specialLinearGroup_mulVec_single_eq`: a primitive vector with at
  least two coordinates is any prescribed column of a matrix in `SL(n, ℤ)`.
* `TauCeti.exists_isPrimitive_forall_dotProduct_eq_zero`: integer vectors that do not span `kⁿ`
  over a field `k` of characteristic zero are orthogonal to a common primitive vector.
-/

public section

open Matrix Module

namespace TauCeti

variable {n : Type*} [Fintype n]

/-- A finite integer vector is primitive exactly when its entries have greatest common divisor
one. -/
theorem isPrimitive_pi_iff_gcd_eq_one {v : n → ℤ} : IsPrimitive v ↔ Finset.univ.gcd v = 1 :=
  isPrimitive_iff_isUnimodular.trans Module.isUnimodular_pi_iff_gcd_eq_one

/-- **Integer normals.** If a set of integer vectors does not span `kⁿ` over a field `k` of
characteristic zero, such as `ℝ`, then some primitive integer vector is orthogonal to all of
them. -/
theorem exists_isPrimitive_forall_dotProduct_eq_zero (k : Type*) [Field k] [CharZero k]
    {T : Set (n → ℤ)}
    (hT : finrank k (Submodule.span k ((fun v i ↦ (v i : k)) '' T)) < Fintype.card n) :
    ∃ ν : n → ℤ, IsPrimitive ν ∧ ∀ v ∈ T, ν ⬝ᵥ v = 0 := by
  classical
  -- Finitely many vectors `t j` of `T`, fewer than the coordinates, have the same span as `T`.
  obtain ⟨b, hb, hspan, -⟩ :=
    Submodule.exists_fun_fin_finrank_span_eq k ((fun v i ↦ (v i : k)) '' T)
  choose t htb using fun j ↦ (hb j).imp fun _ h ↦ h.2
  -- So the integer matrix with rows `t j` kills a nonzero integer vector.
  have hker : ¬Function.Injective (Matrix.of t).mulVecLin := fun h ↦ by
    have := LinearMap.finrank_le_finrank_of_injective h
    simp only [finrank_fintype_fun_eq_card, Fintype.card_fin] at this
    omega
  obtain ⟨w, hw, hw0⟩ : ∃ w, (Matrix.of t).mulVecLin w = 0 ∧ w ≠ 0 := by
    simpa [injective_iff_map_eq_zero] using hker
  obtain ⟨d, ν, hd, hν, rfl⟩ := exists_eq_zsmul_isPrimitive hw0
  refine ⟨ν, hν, fun v hv ↦ ?_⟩
  have hνt (j) : ν ⬝ᵥ t j = 0 := by
    have h := congrFun hw j
    rw [map_smul, Pi.smul_apply, Pi.zero_apply, smul_eq_zero_iff_right hd.ne'] at h
    rw [dotProduct_comm]
    simpa only [Matrix.mulVecLin_apply, Matrix.mulVec_apply, Matrix.row_of] using h
  -- A vector orthogonal to the `t j` is orthogonal to their span over `k`.
  have hle : Submodule.span k ((fun v i ↦ (v i : k)) '' T) ≤
      LinearMap.ker (dotProductEquiv k n fun i ↦ (ν i : k)) := by
    rw [← hspan, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    have h := congrArg (Int.cast : ℤ → k) (hνt j)
    simpa [← htb, dotProduct] using h
  have h := LinearMap.mem_ker.1 (hle (Submodule.subset_span ⟨v, hv, rfl⟩))
  have h' : ((ν ⬝ᵥ v : ℤ) : k) = 0 := by simpa [dotProduct] using h
  exact_mod_cast h'

variable [DecidableEq n]

/-- An invertible integer matrix preserves and reflects primitivity of coordinate vectors. -/
@[simp]
theorem _root_.Matrix.GeneralLinearGroup.isPrimitive_mulVec_iff (A : GL n ℤ) {v : n → ℤ} :
    IsPrimitive ((A : Matrix n n ℤ) *ᵥ v) ↔ IsPrimitive v := by
  simp_rw [isPrimitive_iff_isUnimodular, GeneralLinearGroup.isUnimodular_mulVec_iff]

/-- **Completion of primitive vectors.** As soon as there are two coordinates, a primitive integer
vector is the `p`-th column of an integer matrix of determinant one, for each index `p`. -/
theorem IsPrimitive.exists_specialLinearGroup_mulVec_single_eq [Nontrivial n] {v : n → ℤ}
    (hv : IsPrimitive v) (p : n) :
    ∃ A : SpecialLinearGroup n ℤ, (A : Matrix n n ℤ) *ᵥ Pi.single p 1 = v := by
  obtain ⟨e, he, h⟩ :=
    exists_mem_elementarySubgroup_mulVec_single_eq (isPrimitive_iff_isUnimodular.mp hv) p
  have hdet : (e : Matrix n n ℤ).det = 1 := by
    rw [← GeneralLinearGroup.val_det_apply, MonoidHom.mem_ker.mp (elementarySubgroup_le_ker_det he),
      Units.val_one]
  exact ⟨.mk e hdet, by rwa [SpecialLinearGroup.coe_mk]⟩

end TauCeti
