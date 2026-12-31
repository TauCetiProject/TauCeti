/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.LoopGroup.Basic
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.CongruenceSubgroup
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Congruence.LaurentSeries
import TauCeti.Algebra.Group.Subgroup.Ker
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic

/-!
# Congruence subgroups of the loop group of `SLₙ` as Laurent matrices

For the special linear group `SLₙ` over a commutative ring `k`, with coordinate Hopf algebra
`TauCeti.SpecialLinear.coordinateHopfAlgebra k n`, the identification
`TauCeti.SpecialLinear.pointsMulEquiv` of points with determinant-one matrices gives
`LG(R) = SLₙ(R⸨t⸩)` and `L⁺G(R) = SLₙ(R⟦t⟧)` for a commutative `k`-algebra `R`. This file
transports the positive loops and their congruence subgroups `K_N(R)` into the group of Laurent
matrices `SLₙ(R⸨t⸩)`. There they form a decreasing family `ℕ → Subgroup SLₙ(R⸨t⸩)` of subgroups of
the group itself, the shape of family for which objectwise congruence invariance
(`TauCeti.IsObjectwiseCongruenceInvariant`) of a categorical action of `SLₙ(R⸨t⸩)` is stated.

The positive loop `g` goes to the matrix `TauCeti.SpecialLinear.positiveLoopMatrixHom k R n g`
of `SLₙ(R⸨t⸩)`, the coefficient inclusion `R⟦t⟧ → R⸨t⸩` applied to the entries of the matrix of
`g`. This is the composite of the inclusion `L⁺G → LG` of positive loops into loops with the
identification of loops with matrices
(`TauCeti.SpecialLinear.pointsMulEquiv_positiveLoopToLoop_app`), and it is injective
(`TauCeti.SpecialLinear.positiveLoopMatrixHom_injective`).

The congruence subgroup `TauCeti.SpecialLinearGroup.congruenceLoopSubgroup R ι N` of
`SL_ι(R⸨t⸩)`, for any finite index type `ι`, is the image under the coefficient inclusion of the
matrices of `SL_ι(R⟦t⟧)` congruent to `1` modulo `t ^ N`; its matrix-level API is in
`TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Congruence.LaurentSeries`. For `ι = Fin n` it is
the image of `K_N(R)`, for any base ring `k` over which `R` is an algebra
(`TauCeti.SpecialLinear.map_positiveLoopMatrixHom_congruenceSubgroup`), and a positive loop lies
in `K_N(R)` exactly when its matrix lies in it
(`TauCeti.SpecialLinear.positiveLoopMatrixHom_mem_congruenceLoopSubgroup_iff`).

## Main definitions

* `TauCeti.SpecialLinear.positiveLoopMatrixHom k R n`: the injective homomorphism
  `L⁺SLₙ(R) → SLₙ(R⸨t⸩)`.
* `TauCeti.SpecialLinear.congruenceLoopEquiv k R n N`: the isomorphism of `K_N(R)` with
  `TauCeti.SpecialLinearGroup.congruenceLoopSubgroup R (Fin n) N`.

## References

* E. Frenkel, *Langlands correspondence for loop groups*, Cambridge Stud. Adv. Math. 103 (2007),
  §1.3.1, (1.3-1), p. 19, and §1.3.4, pp. 26–27.
-/

public section

open PowerSeries LaurentSeries WithConv

universe u w

-- The coefficientwise `k`-algebra structure on Laurent series, as in `CommAlgCat.laurentSeries`.
attribute [local instance 1100] HahnSeries.instAlgebra

namespace TauCeti

namespace SpecialLinear

section PositiveLoops

variable (k : Type u) [CommRing k] (R : Type w) [CommRing R] [Algebra k R] (n : ℕ)

/-- The **matrix of a positive loop** of `SLₙ`: the positive loop `g ∈ SLₙ(R⟦t⟧)` as a matrix of
`SLₙ(R⸨t⸩)`, by the coefficient inclusion `R⟦t⟧ → R⸨t⸩` applied to the entries of its matrix
`pointsMulEquiv g`. It is also the image of `g` in the loop group, read as a matrix
(`pointsMulEquiv_positiveLoopToLoop_app`). -/
noncomputable def positiveLoopMatrixHom :
    WithConv (coordinateHopfAlgebra k n →ₐ[k] R⟦X⟧) →*
      Matrix.SpecialLinearGroup (Fin n) R⸨X⸩ :=
  (Matrix.SpecialLinearGroup.map (HahnSeries.ofPowerSeries ℤ R)).comp
    (pointsMulEquiv (R := k) (A := R⟦X⟧) n).toMonoidHom

variable {k R n}

/-- The matrix of a positive loop is the image of its matrix over `R⟦t⟧` under the coefficient
inclusion. -/
theorem positiveLoopMatrixHom_apply (g : WithConv (coordinateHopfAlgebra k n →ₐ[k] R⟦X⟧)) :
    positiveLoopMatrixHom k R n g =
      Matrix.SpecialLinearGroup.map (HahnSeries.ofPowerSeries ℤ R)
        (pointsMulEquiv (R := k) (A := R⟦X⟧) n g) :=
  (rfl)

/-- The entries of the matrix of a positive loop are the power series entries of its matrix over
`R⟦t⟧`. -/
@[simp]
theorem coe_positiveLoopMatrixHom_apply (g : WithConv (coordinateHopfAlgebra k n →ₐ[k] R⟦X⟧))
    (i j : Fin n) :
    (positiveLoopMatrixHom k R n g : Matrix (Fin n) (Fin n) R⸨X⸩) i j =
      HahnSeries.ofPowerSeries ℤ R
        ((pointsMulEquiv (R := k) (A := R⟦X⟧) n g : Matrix (Fin n) (Fin n) R⟦X⟧) i j) :=
  (rfl)

/-- The matrix of a positive loop is the matrix of the point over `R⸨t⸩` obtained from it by the
coefficient inclusion `R⟦t⟧ → R⸨t⸩`. -/
theorem pointsMulEquiv_mapValue_ofPowerSeriesAlg
    (g : WithConv (coordinateHopfAlgebra k n →ₐ[k] R⟦X⟧)) :
    pointsMulEquiv (R := k) (A := R⸨X⸩) n
        (AlgHom.mapValue (HahnSeries.ofPowerSeriesAlg ℤ k : R⟦X⟧ →ₐ[k] R⸨X⸩) g) =
      positiveLoopMatrixHom k R n g := by
  have h : (HahnSeries.ofPowerSeriesAlg ℤ k : R⟦X⟧ →ₐ[k] R⸨X⸩).toRingHom =
      HahnSeries.ofPowerSeries ℤ R :=
    RingHom.ext fun p ↦ congrFun (HahnSeries.coe_ofPowerSeriesAlg ℤ k) p
  rw [pointsMulEquiv_mapValue, h, positiveLoopMatrixHom_apply]

/-- The matrix of a positive loop is the matrix of the loop it defines: `positiveLoopMatrixHom`
is the inclusion `TauCeti.HopfAlgebra.positiveLoopToLoop` of positive loops into loops, followed
by the identification `pointsMulEquiv` of loops of `SLₙ` with matrices over `R⸨t⸩`. -/
theorem pointsMulEquiv_positiveLoopToLoop_app (R : CommAlgCat.{w} k)
    (g : (HopfAlgebra.positiveLoopGroup k (coordinateHopfAlgebra k n)).obj R) :
    pointsMulEquiv (R := k) (A := R⸨X⸩) n
        ((HopfAlgebra.positiveLoopToLoop k (coordinateHopfAlgebra k n)).app R g) =
      positiveLoopMatrixHom k R n g := by
  rw [HopfAlgebra.positiveLoopToLoop_app_apply]
  -- A positive loop at `R` is by definition a point of `coordinateHopfAlgebra k n` in `R⟦t⟧`.
  exact pointsMulEquiv_mapValue_ofPowerSeriesAlg g

variable (k R n) in
/-- A positive loop of `SLₙ` is determined by its matrix over `R⸨t⸩`. -/
theorem positiveLoopMatrixHom_injective : Function.Injective (positiveLoopMatrixHom k R n) :=
  (Matrix.SpecialLinearGroup.map_injective (HahnSeries.ofPowerSeries_injective (Γ := ℤ))).comp
    (pointsMulEquiv (R := k) (A := R⟦X⟧) n).injective

variable (k) in
/-- The matrices of the positive loops of `SLₙ` are the matrices of `SLₙ(R⸨t⸩)` with power series
entries, the image of `SLₙ(R⟦t⟧)`. -/
theorem range_positiveLoopMatrixHom :
    (positiveLoopMatrixHom k R n).range =
      (Matrix.SpecialLinearGroup.map (n := Fin n) (HahnSeries.ofPowerSeries ℤ R)).range :=
  MonoidHom.range_comp_of_surjective _ _ (pointsMulEquiv (R := k) (A := R⟦X⟧) n).surjective

end PositiveLoops

section Comparison

variable (k : Type u) [CommRing k] (R : Type w) [CommRing R] [Algebra k R] (n : ℕ)

/-- **The congruence subgroups of the positive loop group as Laurent matrices.** The image of the
congruence subgroup `K_N(R)` of `L⁺SLₙ(R)` under `positiveLoopMatrixHom` is
`TauCeti.SpecialLinearGroup.congruenceLoopSubgroup R (Fin n) N`, whatever the base ring `k`. -/
theorem map_positiveLoopMatrixHom_congruenceSubgroup (N : ℕ) :
    (HopfAlgebra.congruenceSubgroup k (coordinateHopfAlgebra k n)
        (Ideal.span {(X : R⟦X⟧) ^ N})).map (positiveLoopMatrixHom k R n) =
      TauCeti.SpecialLinearGroup.congruenceLoopSubgroup R (Fin n) N := by
  rw [positiveLoopMatrixHom, ← Subgroup.map_map, map_congruenceSubgroup,
    TauCeti.SpecialLinearGroup.congruenceLoopSubgroup_def]

variable {k R n} in
/-- A positive loop of `SLₙ` lies in the congruence subgroup `K_N(R)` exactly when its matrix lies
in the congruence subgroup of `SLₙ(R⸨t⸩)`. -/
@[simp]
theorem positiveLoopMatrixHom_mem_congruenceLoopSubgroup_iff {N : ℕ}
    {g : WithConv (coordinateHopfAlgebra k n →ₐ[k] R⟦X⟧)} :
    positiveLoopMatrixHom k R n g ∈ TauCeti.SpecialLinearGroup.congruenceLoopSubgroup R (Fin n) N ↔
      g ∈ HopfAlgebra.congruenceSubgroup k (coordinateHopfAlgebra k n)
        (Ideal.span {(X : R⟦X⟧) ^ N}) := by
  rw [← map_positiveLoopMatrixHom_congruenceSubgroup k R n N,
    Subgroup.mem_map_iff_mem (positiveLoopMatrixHom_injective k R n)]

/-- The congruence subgroup `K_N(R)` of the positive loop group of `SLₙ` is isomorphic to its
image `TauCeti.SpecialLinearGroup.congruenceLoopSubgroup R (Fin n) N` in `SLₙ(R⸨t⸩)`, by
`positiveLoopMatrixHom`. -/
noncomputable def congruenceLoopEquiv (N : ℕ) :
    HopfAlgebra.congruenceSubgroup k (coordinateHopfAlgebra k n) (Ideal.span {(X : R⟦X⟧) ^ N}) ≃*
      TauCeti.SpecialLinearGroup.congruenceLoopSubgroup R (Fin n) N :=
  (Subgroup.equivMapOfInjective _ _ (positiveLoopMatrixHom_injective k R n)).trans
    (MulEquiv.subgroupCongr (map_positiveLoopMatrixHom_congruenceSubgroup k R n N))

variable {k R n} in
/-- The isomorphism `congruenceLoopEquiv` sends a positive loop to its matrix. -/
@[simp]
theorem coe_congruenceLoopEquiv_apply {N : ℕ}
    (g : HopfAlgebra.congruenceSubgroup k (coordinateHopfAlgebra k n)
      (Ideal.span {(X : R⟦X⟧) ^ N})) :
    (congruenceLoopEquiv k R n N g : Matrix.SpecialLinearGroup (Fin n) R⸨X⸩) =
      positiveLoopMatrixHom k R n g :=
  (rfl)

end Comparison

end SpecialLinear

end TauCeti
