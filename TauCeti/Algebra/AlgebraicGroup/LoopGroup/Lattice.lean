/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.FunctorOfPoints
public import TauCeti.Algebra.AlgebraicGroup.LoopGroup.Basic
public import TauCeti.Algebra.AlgebraicGroup.LoopGroup.Negative
public import TauCeti.CategoryTheory.CosetPresheaf
public import TauCeti.RingTheory.AffineGrassmannian.Lattice.BigCell
public import TauCeti.RingTheory.AffineGrassmannian.Lattice.Orbit

/-!
# The lattices of the loops of `GL_n`

Let `R` be a commutative ring, `H` the coordinate Hopf algebra of `GL_n` over `R`
(`TauCeti.GeneralLinear.coordinateHopfAlgebra`), and `A` a commutative `R`-algebra. Through
`TauCeti.GeneralLinear.pointsMulEquiv`, a loop `g ∈ LG(A) = GL_n(A⸨X⸩)`
(`TauCeti.HopfAlgebra.loopGroup`) is an invertible matrix over `A⸨X⸩`, and it sends the standard
lattice `A⟦X⟧ⁿ` to the lattice `g • A⟦X⟧ⁿ` (`TauCeti.ProjectiveLattice`). This file proves, at
each algebra `A`, that this is the map from the cosets `g L⁺G(A)` of the positive loops
(`TauCeti.CategoryTheory.cosetPresheaf` of `TauCeti.HopfAlgebra.positiveLoopToLoop`) to the
lattices that the loop Grassmannian of `GL_n` is built from:

* a positive loop has the matrix of its image in `GL_n(A⟦X⟧)`
  (`TauCeti.GeneralLinear.pointsMulEquiv_positiveLoopToLoop_app`), and a loop is positive exactly
  when its matrix comes from `GL_n(A⟦X⟧)`
  (`TauCeti.GeneralLinear.pointsMulEquiv_mem_range_map_iff`);
* a loop is strictly negative exactly when its matrix lies in the negative loop group of matrices
  (`TauCeti.GeneralLinear.pointsMulEquiv_mem_negativeLoopSubgroup_iff`);
* the lattice of `g` does not change when `g` is multiplied on the right by a positive loop
  (`TauCeti.GeneralLinear.pointsMulEquiv_mul_smul_standard_of_mem_range`), and two loops
  have the same lattice exactly when they have the same coset
  (`TauCeti.GeneralLinear.pointsMulEquiv_smul_standard_eq_iff`,
  `TauCeti.GeneralLinear.cosetPresheaf_mk_eq_mk_iff_smul_standard_eq`);
* every lattice is the lattice of a loop locally on `Spec A`: there are `f₁, …, f_r` generating
  the unit ideal of `A` and loops `g_i` over `A_{f_i}` such that the base change of `Λ` to
  `A_{f_i}` is the lattice of `g_i`
  (`TauCeti.GeneralLinear.exists_finset_span_eq_top_pointsMulEquiv_smul_standard_eq_baseChange`).

The coefficient algebra `A` is arbitrary, nonreduced algebras included. The lattices of loops
over `A` itself are exactly the lattices that are free over `A⟦X⟧`
(`TauCeti.ProjectiveLattice.quotientEquivFree`).

As in `TauCeti.Algebra.AlgebraicGroup.LoopGroup.Basic`, the `R`-algebra structure of `A⸨X⸩` is the
coefficientwise one. The lattices use Mathlib's `A⟦X⟧`-algebra structure on `A⸨X⸩`, which makes
it the localization of `A⟦X⟧` at the powers of `X`, and between coefficient rings the
coefficientwise maps of `TauCeti.RingTheory.AffineGrassmannian.Lattice.Bounded.BaseChange`.

## References

* X. Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*, §1.1.
-/

public section

open scoped LaurentSeries PowerSeries

universe u w w'

-- The coefficientwise `k`-algebra structure on Laurent series, as in `CommAlgCat.laurentSeries`.
attribute [local instance 1100] HahnSeries.instAlgebra

attribute [local instance] TauCeti.ProjectiveLattice.instAlgebraPowerSeries
  TauCeti.ProjectiveLattice.instAlgebraLaurentSeries
  TauCeti.ProjectiveLattice.instIsScalarTowerPowerSeriesLaurentSeries
  TauCeti.ProjectiveLattice.instIsLocalizationPowerSeriesAlgebraMapSubmonoidPowersXLaurentSeries

namespace TauCeti.GeneralLinear

open TauCeti.HopfAlgebra TauCeti.ProjectiveLattice

variable {R : Type u} [CommRing R] {n : ℕ} (A : CommAlgCat.{w} R)

/-- The matrix of a positive loop, viewed as a loop, is the image of its matrix over `A⟦X⟧`. -/
theorem pointsMulEquiv_positiveLoopToLoop_app
    (p : WithConv (coordinateHopfAlgebra R n →ₐ[R] PowerSeries A)) :
    pointsMulEquiv n (((positiveLoopToLoop R (coordinateHopfAlgebra R n)).app A).hom p) =
      Matrix.GeneralLinearGroup.map (algebraMap A⟦X⟧ A⸨X⸩) (pointsMulEquiv n p) := by
  rw [positiveLoopToLoop_app_hom]
  exact pointsMulEquiv_mapValue n _ p

/-- A loop of `GL_n` is a positive loop exactly when its matrix comes from `GL_n(A⟦X⟧)`. -/
theorem pointsMulEquiv_mem_range_map_iff
    (g : WithConv (coordinateHopfAlgebra R n →ₐ[R] LaurentSeries A)) :
    pointsMulEquiv n g ∈ (Matrix.GeneralLinearGroup.map (algebraMap A⟦X⟧ A⸨X⸩)).range ↔
      g ∈ ((positiveLoopToLoop R (coordinateHopfAlgebra R n)).app A).hom.range := by
  refine ⟨fun ⟨M, hM⟩ ↦ ⟨(pointsMulEquiv n).symm M, (pointsMulEquiv n).injective ?_⟩, ?_⟩
  · rw [pointsMulEquiv_positiveLoopToLoop_app, MulEquiv.apply_symm_apply, hM]
  · rintro ⟨p, rfl⟩
    exact ⟨pointsMulEquiv n p, (pointsMulEquiv_positiveLoopToLoop_app A p).symm⟩

/-- A loop of `GL_n` is strictly negative (`TauCeti.HopfAlgebra.negativeLoopSubgroup`) exactly when
its matrix lies in the negative loop group `TauCeti.LaurentSeries.negativeLoopSubgroup` of
matrices. -/
theorem pointsMulEquiv_mem_negativeLoopSubgroup_iff
    (g : WithConv (coordinateHopfAlgebra R n →ₐ[R] LaurentSeries A)) :
    pointsMulEquiv n g ∈ LaurentSeries.negativeLoopSubgroup A (Fin n) ↔
      g ∈ HopfAlgebra.negativeLoopSubgroup R (coordinateHopfAlgebra R n) A := by
  rw [mem_negativeLoopSubgroup_iff_of_adjoin_eq_top
    (adjoin_coordinateHopfAlgebra_X_union_antipode_X R n),
    LaurentSeries.mem_negativeLoopSubgroup_iff]
  have hcounit (i j : Fin n) : algebraMap R (LaurentSeries A) (Coalgebra.counit
      (coordinateHopfAlgebraAlgEquiv R n (coordinateRingMap R n (MvPolynomial.X (i, j))))) =
      (1 : Matrix (Fin n) (Fin n) (LaurentSeries A)) i j := by
    rw [← Units.val_one, ← map_one (pointsMulEquiv (R := R) (A := LaurentSeries A) n),
      pointsMulEquiv_apply, pointToGeneralLinear_apply, AlgHom.convOne_apply]
  simp only [Set.mem_union, or_imp, forall_and, Set.forall_mem_range, Prod.forall, Matrix.sub_apply,
    HopfAlgebra.counit_antipode, hcounit, ← coe_inv_pointsMulEquiv_apply]
  simp only [pointsMulEquiv_apply, pointToGeneralLinear_apply,
    LaurentSeries.mem_principalPartSubmodule_iff]

/-- The lattice of a loop does not change when the loop is multiplied on the right by a positive
loop. -/
theorem pointsMulEquiv_mul_smul_standard_of_mem_range
    {g h : WithConv (coordinateHopfAlgebra R n →ₐ[R] LaurentSeries A)}
    (hh : h ∈ ((positiveLoopToLoop R (coordinateHopfAlgebra R n)).app A).hom.range) :
    pointsMulEquiv n (g * h) • standard A⟦X⟧ A⸨X⸩ (Fin n) =
      pointsMulEquiv n g • standard A⟦X⟧ A⸨X⸩ (Fin n) := by
  obtain ⟨M, hM⟩ := (pointsMulEquiv_mem_range_map_iff A h).mpr hh
  rw [map_mul, ← hM, mul_map_smul_standard]

/-- Two loops of `GL_n` have the same lattice exactly when they differ on the right by a positive
loop. -/
theorem pointsMulEquiv_smul_standard_eq_iff
    {g g' : WithConv (coordinateHopfAlgebra R n →ₐ[R] LaurentSeries A)} :
    pointsMulEquiv n g • standard A⟦X⟧ A⸨X⸩ (Fin n) =
        pointsMulEquiv n g' • standard A⟦X⟧ A⸨X⸩ (Fin n) ↔
      g⁻¹ * g' ∈ ((positiveLoopToLoop R (coordinateHopfAlgebra R n)).app A).hom.range := by
  rw [smul_standard_eq_smul_standard_iff, ← map_inv, ← map_mul, pointsMulEquiv_mem_range_map_iff]

/-- Two loops of `GL_n` have the same coset modulo the positive loops exactly when they have the
same lattice. -/
theorem cosetPresheaf_mk_eq_mk_iff_smul_standard_eq
    {g g' : WithConv (coordinateHopfAlgebra R n →ₐ[R] LaurentSeries A)} :
    CategoryTheory.cosetPresheaf.mk.{w'} (positiveLoopToLoop R (coordinateHopfAlgebra R n)) A g =
        CategoryTheory.cosetPresheaf.mk (positiveLoopToLoop R (coordinateHopfAlgebra R n)) A g' ↔
      pointsMulEquiv n g • standard A⟦X⟧ A⸨X⸩ (Fin n) =
        pointsMulEquiv n g' • standard A⟦X⟧ A⸨X⸩ (Fin n) :=
  (CategoryTheory.cosetPresheaf.mk_eq_mk_iff _ A g g').trans
    (pointsMulEquiv_smul_standard_eq_iff A).symm

/-- **Every lattice is the lattice of a loop locally on `Spec A`.** For every lattice `Λ` in
`A⸨X⸩ⁿ` there are finitely many `f_i ∈ A` generating the unit ideal and loops `g_i` of `GL_n` over
`A_{f_i}` such that the base change of `Λ` to `A_{f_i}` is the lattice of `g_i`. -/
theorem exists_finset_span_eq_top_pointsMulEquiv_smul_standard_eq_baseChange
    (Λ : ProjectiveLattice A⟦X⟧ A⸨X⸩ (Fin n → A⸨X⸩)) :
    ∃ s : Finset A, Ideal.span (s : Set A) = ⊤ ∧ ∀ f ∈ s,
      ∃ g : WithConv (coordinateHopfAlgebra R n →ₐ[R] LaurentSeries (Localization.Away f)),
        pointsMulEquiv n g • standard (Localization.Away f)⟦X⟧ (Localization.Away f)⸨X⸩ (Fin n) =
          Λ.baseChange (Localization.Away f)⟦X⟧ (Submonoid.powers (PowerSeries.X : A⟦X⟧))
            (.finitePow (Fin n) (.linearMap A⸨X⸩ (Localization.Away f)⸨X⸩)) := by
  obtain ⟨s, hs, h⟩ := exists_finset_span_eq_top_GL_smul_standard_eq_baseChange Λ
  refine ⟨s, hs, fun f hf ↦ ?_⟩
  obtain ⟨M, hM⟩ := h f hf
  exact ⟨(pointsMulEquiv n).symm M, by rw [MulEquiv.apply_symm_apply, hM]⟩

/-- For `GL_0` there is exactly one coset of positive loops. -/
example : Subsingleton
    ((CategoryTheory.cosetPresheaf.{w'}
      (positiveLoopToLoop R (coordinateHopfAlgebra R 0))).obj A) :=
  have : Subsingleton ((loopGroup R (coordinateHopfAlgebra R 0)).obj A) :=
    (pointsMulEquiv (R := R) (A := LaurentSeries A) 0).injective.subsingleton
  (CategoryTheory.cosetPresheaf.mk_surjective _ A).subsingleton

end TauCeti.GeneralLinear
