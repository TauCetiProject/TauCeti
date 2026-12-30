/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Basic
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.BigCell
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Quotient.BigCell.Basic
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Quotient.GeneralLinear
import TauCeti.Algebra.AlgebraicGroup.LoopGroup.Lattice
import TauCeti.AlgebraicGeometry.AffineGrassmannian.Quotient.BigCell.ClosedSubgroup

/-!
# The big cells for `GL_n` and `SL_n` are open

Over a commutative ring `R`, the loop Grassmannian of `GL_n` classifies the lattices in `R⸨t⸩ⁿ`,
and the class of a loop is a strictly negative loop applied to the standard lattice exactly when
the lattice is complementary to `(t⁻¹R[t⁻¹])ⁿ`. This condition is open on the base, so the big cell
of the loop Grassmannian of `GL_n` is an open subfunctor. The subgroup `SL_n` is cut out by the
function `det - 1`, which is invariant under translation by `SL_n` and vanishes at the identity, so
its big cell is open too.

By `TauCeti.HopfAlgebra.isOpenImmersion_loopGrassmannianBigCellMapAt` the orbit maps
`x L⁻⁻G x⁻¹ ⟶ Gr_G` are then open charts for both groups, around the point `[x]` of every loop `x`
over `R`, in particular around the points `t^λ` of cocharacters.

## Main results

* `TauCeti.AffineGrassmannian.mem_loopGrassmannianBigCell_generalLinear_iff`: the big cell in terms
  of lattices.
* `TauCeti.AffineGrassmannian.isOpenSubfunctor_loopGrassmannianBigCell_generalLinear`: the big cell
  for `GL_n` is open.
* `TauCeti.AffineGrassmannian.isOpenSubfunctor_loopGrassmannianBigCell_specialLinear`: the big cell
  for `SL_n` is open.

## References

* X. Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*, §2.3,
  Lemma 2.3.5.
-/

public section

open CategoryTheory Opposite TauCeti.HopfAlgebra TauCeti.GeneralLinear TauCeti.FunctorOfPoints
open scoped LaurentSeries PowerSeries

universe u

namespace TauCeti.AffineGrassmannian

-- The coefficientwise `R`-algebra structure on Laurent series, as in `loopGroup`.
attribute [local instance 1100] HahnSeries.instAlgebra

variable (R : Type u) [CommRing R] (n : ℕ)

/-- A point of the loop Grassmannian of `GL_n` over `A` lies in the big cell exactly when the
corresponding lattice lies in the big cell of lattices, that is, when it is complementary to
`(t⁻¹A[t⁻¹])ⁿ`. -/
theorem mem_loopGrassmannianBigCell_generalLinear_iff (A : CommAlgCat.{u} R)
    (z : (loopGrassmannian R (coordinateHopfAlgebra R n)).obj.obj (op (op A))) :
    z ∈ (loopGrassmannianBigCell R (coordinateHopfAlgebra R n)).obj (op (op A)) ↔
      ((loopGrassmannianIsoLatticeFunctor R n).hom.app (op (op A)) z).down ∈
        ProjectiveLattice.bigCell A (Fin n) := by
  rw [mem_loopGrassmannianBigCell_iff, ProjectiveLattice.mem_bigCell_iff_exists]
  constructor
  · rintro ⟨g, hg, rfl⟩
    refine ⟨pointsMulEquiv n g, (pointsMulEquiv_mem_negativeLoopSubgroup_iff A g).2 hg, ?_⟩
    rw [loopGrassmannianIsoLatticeFunctor_hom_app_projection]
  · rintro ⟨M, hM, h⟩
    obtain ⟨g, rfl⟩ := (pointsMulEquiv (R := R) (A := A⸨X⸩) n).surjective M
    refine ⟨g, (pointsMulEquiv_mem_negativeLoopSubgroup_iff A g).1 hM, ?_⟩
    refine ((loopGrassmannianIsoLatticeFunctor R n).app (op (op A))).toEquiv.injective ?_
    refine (loopGrassmannianIsoLatticeFunctor_hom_app_projection R n A g).trans ?_
    exact congrArg ULift.up h

/-- **The big cell of the loop Grassmannian of `GL_n` is open**, over every commutative ring `R`. -/
theorem isOpenSubfunctor_loopGrassmannianBigCell_generalLinear :
    IsOpenSubfunctor (loopGrassmannianBigCell R (coordinateHopfAlgebra R n)) := by
  refine (isOpenSubfunctor_iff _).2 fun A z ↦ ?_
  obtain ⟨I, hI⟩ := exists_ideal_forall_latticeMap_mem_bigCell_iff n
    ((loopGrassmannianIsoLatticeFunctor R n).hom.app (op (op A)) z).down
  refine ⟨I, fun B φ ↦ ?_⟩
  rw [mem_loopGrassmannianBigCell_generalLinear_iff, ← hI, NatTrans.naturality_apply]
  exact iff_of_eq (congrArg (· ∈ _) (latticeFunctor_map_apply n φ _).symm)

/-- **The big cell of the loop Grassmannian of `SL_n` is open**, over every commutative ring `R`. -/
theorem isOpenSubfunctor_loopGrassmannianBigCell_specialLinear :
    IsOpenSubfunctor (loopGrassmannianBigCell R (SpecialLinear.coordinateHopfAlgebra R n)) := by
  rw [(SpecialLinear.coordinateMap R n).loopGrassmannianBigCell_eq_preimage
    (CommHopfAlgCat.mkQuotient_surjective _ _) fun f hf ↦ ?_]
  · exact (isOpenSubfunctor_loopGrassmannianBigCell_generalLinear R n).preimage _
  have h := HopfIdeal.mem_toIdeal.2 ((CommHopfAlgCat.mkQuotient_eq_zero_iff _ _ _).1 hf)
  rw [SpecialLinear.definingHopfIdeal_toIdeal] at h
  -- The determinant is a group-like function with value `1` on `SL_n`, so it is invariant.
  refine Ideal.span_mono ?_ h
  rintro _ rfl
  refine ⟨sub_mem ?_ (one_mem _), ?_⟩
  · rw [AlgHom.mem_rightInvariants, (GroupLike.isGroupLikeElem_val _).comul_eq_tmul_self,
      LinearMap.lTensor_tmul]
    exact congrArg _ (SpecialLinear.coordinateMap_determinantGroupLike R n)
  · simp

end TauCeti.AffineGrassmannian
