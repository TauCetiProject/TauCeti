/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Basic
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.PointSeparation
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Lift

/-!
# Rational points of `SLₙ` separate coordinate functions

Over an infinite field `k` an element of the coordinate Hopf algebra `O(SLₙ)` is determined by its
values at the points of `SLₙ(k)`. This is the Zariski density of `SLₙ(k)` in `SLₙ`. It follows from
the same statement for `GLₙ`, because `SLₙ` is a retract of `GLₙ` as a scheme: divide the first
column of an invertible matrix by the determinant.

## Main results

* `TauCeti.SpecialLinear.exists_coordinateMap_comp_eq_id`: `SLₙ` is a retract of `GLₙ` as a scheme,
  over every commutative ring.
* `TauCeti.SpecialLinear.eq_of_forall_algHom_apply_eq`: over an infinite field, the rational points
  of `SLₙ` separate coordinate functions.
-/

public section

open WithConv

namespace TauCeti.SpecialLinear

/-- **`SLₙ` is a retract of `GLₙ` as a scheme**, over every commutative ring: the restriction of
functions from `GLₙ` to `SLₙ` has a section which is a homomorphism of algebras. The section is
given by the rescaling `TauCeti.detOneRescale` of the generic matrix. It need not respect the group
structure. -/
theorem exists_coordinateMap_comp_eq_id (R : Type*) [CommRing R] (n : ℕ) :
    ∃ ρ : coordinateHopfAlgebra R n →ₐ[R] GeneralLinear.coordinateHopfAlgebra R n,
      (coordinateMap R n).hom.toAlgHom.comp ρ = AlgHom.id R (coordinateHopfAlgebra R n) := by
  let g := GeneralLinear.pointsMulEquiv (R := R) (A := GeneralLinear.coordinateHopfAlgebra R n) n
    (toConv (AlgHom.id R (GeneralLinear.coordinateHopfAlgebra R n)))
  let s := Matrix.SpecialLinearGroup.toGLKerEquiv.symm
    ⟨detOneRescale g, MonoidHom.mem_ker.mpr (det_detOneRescale g)⟩
  have hs : Matrix.SpecialLinearGroup.toGL s = detOneRescale g := by
    rw [← Matrix.SpecialLinearGroup.toGLKerEquiv_apply_coe, MulEquiv.apply_symm_apply]
  refine ⟨((pointsMulEquiv (R := R)
      (A := GeneralLinear.coordinateHopfAlgebra R n) n).symm s).ofConv, toConv_injective <|
    (pointsMulEquiv (R := R) (A := coordinateHopfAlgebra R n) n).injective <|
      Matrix.SpecialLinearGroup.toGL_injective ?_⟩
  -- The generic matrix of `GLₙ` restricts to that of `SLₙ`, which has determinant one.
  have hg : Matrix.GeneralLinearGroup.map (coordinateMap R n).hom.toAlgHom.toRingHom g =
      Matrix.SpecialLinearGroup.toGL (pointsMulEquiv (R := R) (A := coordinateHopfAlgebra R n) n
        (toConv (AlgHom.id R (coordinateHopfAlgebra R n)))) := by
    rw [toGL_pointsMulEquiv, AlgHom.toRingHom_eq_coe, ← GeneralLinear.pointsMulEquiv_mapValue,
      AlgHom.mapValue_apply, ofConv_toConv, ofConv_toConv, AlgHom.id_comp, AlgHom.comp_id]
  rw [← AlgHom.mapValue_apply, pointsMulEquiv_mapValue, MulEquiv.apply_symm_apply,
    Matrix.SpecialLinearGroup.toGL_map, hs, map_detOneRescale, hg,
    detOneRescale_of_det_eq_one (Matrix.SpecialLinearGroup.coeToGL_det _)]

/-- **Rational points of `SLₙ` separate coordinate functions** over an infinite field: two elements
of `O(SLₙ)` with the same value at every point of `SLₙ(k)` are equal. -/
theorem eq_of_forall_algHom_apply_eq {k : Type*} [Field k] [Infinite k] {n : ℕ}
    {x y : coordinateHopfAlgebra k n}
    (h : ∀ p : coordinateHopfAlgebra k n →ₐ[k] k, p x = p y) : x = y := by
  obtain ⟨ρ, hρ⟩ := exists_coordinateMap_comp_eq_id k n
  have hρ' (z) : (coordinateMap k n).hom (ρ z) = z := by simpa using DFunLike.congr_fun hρ z
  have hxy : ρ x = ρ y := GeneralLinear.eq_of_forall_generalLinearToPoint_apply_eq fun g ↦ by
    simpa using h ((GeneralLinear.generalLinearToPoint n g).ofConv.comp ρ)
  rw [← hρ' x, hxy, hρ' y]

end TauCeti.SpecialLinear
