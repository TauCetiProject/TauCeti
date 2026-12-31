/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FreeModule.Basic
public import TauCeti.LinearAlgebra.GeneralLinearGroup.Semisimple

import Mathlib.LinearAlgebra.Center
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import TauCeti.LinearAlgebra.Basis.Diagonal
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Basis

/-!
# The centre of the group of linear automorphisms

Let `V` be a free module over a commutative ring `R`. The central elements of the group
`V ≃ₗ[R] V` are the multiplications by units of `R`. For rank at least two we use
`LinearMap.commute_transvections_iff_of_basis`. In lower rank we use the matrix group
`Matrix.GeneralLinearGroup.center_eq_range_scalar` criterion.

## Main results

* `LinearEquiv.mem_center_iff_exists_units_smul`: an automorphism of `V` is central if and only if
  it is the multiplication by a unit.
* `LinearMap.GeneralLinearGroup.mem_center_iff_exists_eq_smul_one`: a unit of the endomorphism
  algebra of `V` is central if and only if it is a scalar multiple of the identity.
* `LinearMap.GeneralLinearGroup.isSemisimple_of_orderOf_mk_center_ne_zero`: over a field, an
  automorphism whose order modulo the centre is nonzero in the field is semisimple.
-/

public section

namespace LinearEquiv

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] [Module.Free R V]

/-- **The centre of the general linear group of a free module**: a linear automorphism is
central if and only if it is the multiplication by a unit of the ring. -/
theorem mem_center_iff_exists_units_smul {e : V ≃ₗ[R] V} :
    e ∈ Subgroup.center (V ≃ₗ[R] V) ↔ ∃ u : Rˣ, ∀ v, e v = u • v := by
  classical
  constructor
  · intro he
    let b := Module.Free.chooseBasis R V
    rcases subsingleton_or_nontrivial (Module.Free.ChooseBasisIndex R V) with h | h
    · let := Fintype.ofFinite (Module.Free.ChooseBasisIndex R V)
      have hφ : b.toGL e ∈ Subgroup.center _ := MulEquivClass.apply_mem_center b.toGL he
      rw [Matrix.GeneralLinearGroup.center_eq_range_scalar] at hφ
      obtain ⟨u, hu⟩ := hφ
      rw [← b.toGL_smulOfUnit] at hu
      exact ⟨u, fun v ↦ by rw [← b.toGL.injective hu, smulOfUnit_apply, Units.smul_def]⟩
    obtain ⟨a, ha⟩ := LinearMap.commute_transvections_iff_of_basis b
      (f := e.toLinearMap) fun i j r hij ↦ by
        have hz : b.coord i (r • b j) = 0 := by simp [hij]
        have hc := Subgroup.mem_center_iff.1 he (LinearEquiv.transvection hz)
        apply LinearMap.ext
        intro v
        simpa only [LinearEquiv.transvection.apply,
          LinearMap.transvection.apply, LinearEquiv.coe_toLinearMap, mul_apply_eq_comp] using
          (DFunLike.congr_fun hc v).symm
    have hscalar (v : V) : e v = a.val • v := by
      simpa [Subring.smul_def] using LinearMap.congr_fun ha v
    have hu : IsUnit a.val :=
      (b.surjective_iff_forall_isUnit_of_apply_eq_smul b (g := e.toLinearMap)
        (w := fun _ ↦ a.val) fun i ↦ hscalar (b i)).1 e.surjective (Classical.arbitrary _)
    exact ⟨hu.unit, fun v ↦ by rw [hscalar, Units.smul_def, IsUnit.unit_spec]⟩
  · rintro ⟨u, hu⟩
    exact Subgroup.mem_center_iff.2 fun g ↦ LinearEquiv.ext fun v ↦ by
      simp [hu, Units.smul_def]

end LinearEquiv

namespace LinearMap.GeneralLinearGroup

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] [Module.Free R V]

/-- **The centre of `GL(V)`** for a free module `V`: a unit of the endomorphism algebra is central
if and only if it is a scalar multiple of the identity. The scalar is not required to be a unit,
which it is automatically when `V` is nonzero. -/
theorem mem_center_iff_exists_eq_smul_one {g : GeneralLinearGroup R V} :
    g ∈ Subgroup.center (GeneralLinearGroup R V) ↔ ∃ a : R, (g : Module.End R V) = a • 1 := by
  constructor
  · intro hg
    obtain ⟨u, hu⟩ := LinearEquiv.mem_center_iff_exists_units_smul.mp
      (MulEquivClass.apply_mem_center (generalLinearEquiv R V) hg)
    exact ⟨u, LinearMap.ext hu⟩
  · rintro ⟨a, ha⟩
    exact Subgroup.mem_center_iff.mpr fun h ↦ Units.ext (by simp [ha])

/-- An automorphism `g` of a vector space over `K`, of any dimension, whose order modulo the centre
is nonzero in `K` (so it is finite and prime to the characteristic) is semisimple: for `n` this
order, `g ^ n` is a scalar `a`, so `g` is a root of the separable polynomial `X ^ n - a`. -/
theorem isSemisimple_of_orderOf_mk_center_ne_zero {K W : Type*} [Field K] [AddCommGroup W]
    [Module K W] {g : GeneralLinearGroup K W}
    (hg : (orderOf (QuotientGroup.mk' (Subgroup.center (GeneralLinearGroup K W)) g) : K) ≠ 0) :
    IsSemisimple g := by
  have hmem := pow_orderOf_eq_one (QuotientGroup.mk' (Subgroup.center (GeneralLinearGroup K W)) g)
  rw [← map_pow, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at hmem
  obtain ⟨a, ha⟩ := mem_center_iff_exists_eq_smul_one.mp hmem
  rw [isSemisimple_def]
  cases subsingleton_or_nontrivial W
  · rw [Subsingleton.elim (g : Module.End K W) 0]
    exact Module.End.isSemisimple_zero
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact (g ^ _).ne_zero (ha.trans (zero_smul K _))
  refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero
    (Polynomial.separable_X_pow_sub_C a hg ha0).squarefree ?_
  rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, ← Units.val_pow_eq_pow_val, ha,
    Algebra.algebraMap_eq_smul_one, sub_self]

end LinearMap.GeneralLinearGroup
