/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Centralizer.Basic
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.FunctorOfPoints
public import Mathlib.RingTheory.SimpleModule.InjectiveProjective
public import Mathlib.RingTheory.Smooth.Basic
import TauCeti.RingTheory.Smooth.QuotientLift

/-!
# Centralizers in the general linear group

Let `L = Spec C` be an affine group over a commutative ring `k`, with `C` projective over `k`, and
let `L → GL_n` be a homomorphism with coordinate map `π`. The centralizer of `L` in `GL_n` is cut
out by linear equations on the matrix of a point. Over a semisimple ring these equations lift along
each quotient by an ideal of square zero, so the centralizer is formally smooth.

## Main results

* `BialgHom.centralizerHopfIdeal_le_ker_iff_sum_tmul`: a point with matrix `M` lies in
  the centralizer exactly when `M` commutes with the matrix of `π`.
* `BialgHom.formallySmooth_quotient_centralizerHopfIdeal_generalLinear`: over a semisimple
  commutative ring, for example a field, the centralizer of each homomorphism `L → GL_n` is formally
  smooth.
-/

public section

open TensorProduct WithConv

universe u v w

namespace BialgHom

open TauCeti TauCeti.GeneralLinear

variable {k : Type u} [CommRing k] {n : ℕ} {C : Type w} [CommRing C] [Bialgebra k C]
  [Module.Projective k C]

/-- The linear equations of the centralizer in `GL_n`: a point with matrix `M` centralizes `L`
exactly when `M` commutes with the matrix of `π`, in matrices over `A ⊗[k] C`. -/
theorem centralizerHopfIdeal_le_ker_iff_sum_tmul (π : coordinateHopfAlgebra k n →ₐc[k] C)
    {A : Type v} [CommRing A] [Algebra k A] (a : WithConv (coordinateHopfAlgebra k n →ₐ[k] A)) :
    (centralizerHopfIdeal π).toIdeal ≤
        RingHom.ker (a.ofConv : coordinateHopfAlgebra k n →+* A) ↔
      ∀ i j,
        ∑ l, (pointsMulEquiv n a).val i l ⊗ₜ[k] (pointsMulEquiv n (toConv π.toAlgHom)).val l j =
        ∑ l, (pointsMulEquiv n a).val l j ⊗ₜ[k] (pointsMulEquiv n (toConv π.toAlgHom)).val i l := by
  have hπ (f : C →ₐ[k] A ⊗[k] C) :
      mapDomain π (toConv f) = AlgHom.mapValue f (toConv π.toAlgHom) := by
    rw [mapDomain_apply, AlgHom.mapValue_apply, ofConv_toConv, ofConv_toConv]
  rw [centralizerHopfIdeal_le_ker_iff_commute_of_injective π a (AlgHom.id k _)
    Function.injective_id, commute_iff_eq, ← (pointsMulEquiv n).injective.eq_iff, map_mul,
    map_mul, hπ, pointsMulEquiv_mapValue, pointsMulEquiv_mapValue, Units.ext_iff,
    ← Matrix.ext_iff]
  simp [Matrix.mul_apply]

-- Each module over a semisimple ring is projective, so the centralizer of each `L → G` is defined.
attribute [local instance] Module.projective_of_isSemisimpleRing

variable {K : Type u} [CommRing K] [IsSemisimpleRing K] {D : Type w} [CommRing D] [Bialgebra K D]

/-- **Centralizers in `GL_n` are formally smooth.** Over a semisimple commutative ring, for example
a field, the scheme-theoretic centralizer of each homomorphism from an affine group to `GL_n`, for
example of each closed subgroup, is formally smooth. -/
theorem formallySmooth_quotient_centralizerHopfIdeal_generalLinear
    (π : coordinateHopfAlgebra K n →ₐc[K] D) :
    Algebra.FormallySmooth K
      (coordinateHopfAlgebra K n ⧸ (centralizerHopfIdeal π).toIdeal) := by
  refine .quotient_of_forall_exists_le_ker_comp_eq fun B _ _ I hI g₀ hg₀ ↦ ?_
  -- A `K`-linear section of `B → B ⧸ I` lifts the matrix of the point entry by entry.
  obtain ⟨σ, hσ⟩ := (Ideal.Quotient.mkₐ K I).toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (Ideal.Quotient.mkₐ_surjective K I))
  set M₀ : Matrix (Fin n) (Fin n) (B ⧸ I) := (pointsMulEquiv n (toConv g₀)).val with hM₀
  have hM : (Ideal.Quotient.mk I).mapMatrix (M₀.map σ) = M₀ := by
    ext i j
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.map_apply]
    simpa only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, Ideal.Quotient.mkₐ_eq_mk,
      LinearMap.id_apply] using LinearMap.congr_fun hσ (M₀ i j)
  have hunit : IsUnit (M₀.map σ) := by
    rw [Matrix.isUnit_iff_isUnit_det, ← IsNilpotent.isUnit_quotient_mk_iff (I := I) ⟨2, hI⟩,
      RingHom.map_det, hM]
    exact (Matrix.isUnit_iff_isUnit_det _).mp (pointsMulEquiv n (toConv g₀)).isUnit
  obtain ⟨m, hm⟩ := hunit
  refine ⟨((pointsMulEquiv n).symm m).ofConv, ?_, ?_⟩
  · -- The section keeps the linear equations of the centralizer.
    refine (centralizerHopfIdeal_le_ker_iff_sum_tmul π ((pointsMulEquiv n).symm m)).mpr
      fun i j ↦ ?_
    have h := congrArg (σ.rTensor D)
      ((centralizerHopfIdeal_le_ker_iff_sum_tmul π (toConv g₀)).mp hg₀ i j)
    simp only [map_sum, LinearMap.rTensor_tmul] at h
    simpa only [MulEquiv.apply_symm_apply, hm, Matrix.map_apply, hM₀] using h
  · refine toConv_injective ((pointsMulEquiv n).injective ?_)
    rw [← AlgHom.mapValue_apply, pointsMulEquiv_mapValue, MulEquiv.apply_symm_apply]
    refine Units.ext ?_
    rw [← hM₀, ← hM, ← hm]
    ext i j
    rw [Matrix.GeneralLinearGroup.map_apply, RingHom.coe_coe, Ideal.Quotient.mkₐ_eq_mk,
      RingHom.mapMatrix_apply, Matrix.map_apply]

end BialgHom
