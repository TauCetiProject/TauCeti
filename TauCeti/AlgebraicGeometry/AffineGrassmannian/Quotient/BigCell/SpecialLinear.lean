/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Basic
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Quotient.BigCell.Basic
import TauCeti.AlgebraicGeometry.AffineGrassmannian.Quotient.BigCell.ClosedSubgroup
import TauCeti.AlgebraicGeometry.AffineGrassmannian.Quotient.BigCell.GeneralLinear

/-!
# The big cell for `SL_n` is open

Over a commutative ring `R`, the subgroup `SL_n` of `GL_n` is cut out by the function `det - 1`,
which is invariant under translation by `SL_n` and vanishes at the identity. So the big cell of the
loop Grassmannian of `SL_n` is the preimage of the big cell for `GL_n`, which is open.

By `TauCeti.HopfAlgebra.isOpenImmersion_loopGrassmannianBigCellMapAt` the orbit maps
`x L⁻⁻G x⁻¹ ⟶ Gr_G` for `G = SL_n` are then open charts, around the point `[x]` of every loop `x`
over `R`, in particular around the points `t^λ` of cocharacters.

## Main results

* `TauCeti.AffineGrassmannian.loopGrassmannianBigCell_specialLinear_eq_preimage`: the big cell for
  `SL_n` is the preimage of the big cell for `GL_n`.
* `TauCeti.AffineGrassmannian.isOpenSubfunctor_loopGrassmannianBigCell_specialLinear`: the big cell
  for `SL_n` is open.

## References

* X. Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*, §2.3,
  Lemma 2.3.5.
-/

public section

open TauCeti.HopfAlgebra TauCeti.FunctorOfPoints

universe u

namespace TauCeti.AffineGrassmannian

variable (R : Type u) [CommRing R] (n : ℕ)

/-- The big cell of the loop Grassmannian of `SL_n` is the preimage of the big cell for `GL_n`. -/
theorem loopGrassmannianBigCell_specialLinear_eq_preimage :
    loopGrassmannianBigCell R (SpecialLinear.coordinateHopfAlgebra R n) =
      (loopGrassmannianBigCell R (GeneralLinear.coordinateHopfAlgebra R n)).preimage
        (SpecialLinear.coordinateMap R n).loopGrassmannianMap.hom := by
  refine (SpecialLinear.coordinateMap R n).loopGrassmannianBigCell_eq_preimage
    (CommHopfAlgCat.mkQuotient_surjective _ _) fun f hf ↦ ?_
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

/-- **The big cell of the loop Grassmannian of `SL_n` is open**, over every commutative ring `R`. -/
theorem isOpenSubfunctor_loopGrassmannianBigCell_specialLinear :
    IsOpenSubfunctor (loopGrassmannianBigCell R (SpecialLinear.coordinateHopfAlgebra R n)) := by
  rw [loopGrassmannianBigCell_specialLinear_eq_preimage]
  exact (isOpenSubfunctor_loopGrassmannianBigCell_generalLinear R n).preimage _

end TauCeti.AffineGrassmannian
