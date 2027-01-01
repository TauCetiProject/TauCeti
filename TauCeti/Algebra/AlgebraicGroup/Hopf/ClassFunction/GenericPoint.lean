/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Hopf.ClassFunction.Basic
public import Mathlib.FieldTheory.Separable
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Disc
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant

/-!
# Class functions at the generic point

Let `G` be an affine group scheme whose coordinate ring `H` embeds in a field `L`, for example an
algebraic closure of the fraction field of `H` when `H` is an integral domain. A function on `G` is
determined by its value at the generic point, the point `H → L`, and a class function takes the same
value at conjugate points. This gives a criterion for a class function to vanish. Let `M` be a
matrix over `H` with nonzero discriminant, for example the generic matrix of a matrix group. Then
the characteristic polynomial of `M` is separable at the generic point, so a class function vanishes
if every point of `G` over `L` with that property is conjugate to a point where the function
vanishes. For the conjugates of the points of a maximal torus, this is the injectivity of Chevalley
restriction.

## Main declarations

* `TauCeti.HopfAlgebra.eq_zero_of_mem_classFunctions_of_discr_ne_zero`: the criterion.

## References

* R. Steinberg, *Regular elements of semisimple algebraic groups*, Publ. Math. IHÉS **25** (1965),
  §6.
-/

public section

open WithConv

namespace TauCeti.HopfAlgebra

variable {R H ι : Type*} [CommSemiring R] [CommRing H] [HopfAlgebra R H] [Fintype ι] [DecidableEq ι]

/-- **A class function vanishes if it vanishes on conjugates of the points where a matrix has
separable characteristic polynomial.** Let `G` be an affine group scheme whose coordinate ring `H`
embeds in a field `L`, and let `M` be a matrix over `H` with nonzero discriminant. Suppose that
every point `x` of `G` over `L` at which the characteristic polynomial of `M` is separable is
conjugate over `L` to a point where the class function `f` vanishes. Then `f = 0`, because the
generic point `H → L` is such a point `x`. -/
theorem eq_zero_of_mem_classFunctions_of_discr_ne_zero (L : Type*) [Field L] [Algebra H L]
    [Algebra R L] [IsScalarTower R H L] [FaithfulSMul H L] {M : Matrix ι ι H} (hM : M.discr ≠ 0)
    {f : H} (hf : f ∈ classFunctions R H)
    (h : ∀ x : WithConv (H →ₐ[R] L),
      (M.map x.ofConv).charpoly.Separable → ∃ g y, x = g * y * g⁻¹ ∧ y.ofConv f = 0) : f = 0 := by
  obtain ⟨g, y, hconj, hy⟩ := h (toConv (IsScalarTower.toAlgHom R H L)) <| by
    rw [ofConv_toConv, IsScalarTower.coe_toAlgHom', Matrix.charpoly_map]
    exact (M.charpoly_monic.discr_ne_zero_iff_separable_map L).1 hM
  refine FaithfulSMul.algebraMap_injective H L ?_
  rw [map_zero, ← hy, ← apply_mul_mul_inv_of_mem_classFunctions hf g y, ← hconj, ofConv_toConv,
    IsScalarTower.toAlgHom_apply]

end TauCeti.HopfAlgebra
