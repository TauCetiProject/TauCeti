/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Basic

/-!
# Pairs of points and the tensor ideal of a closed subgroup

Let `H` be a commutative Hopf algebra, the coordinate ring of an affine group `G`, and let `I`
be a Hopf ideal, cutting out the closed subgroup `V(I)`. The ideal `H ⊗ I` of `H ⊗ H` is the
ideal of the closed subscheme `G × V(I)` of `G × G`. This file records that statement on
points: a function on `G × G` lies in `H ⊗ I` exactly when it vanishes at every pair of points
`(g, h)` with `h` in `V(I)`, over every commutative value algebra.

A pair of points `g, h : H →ₐ[R] A` is the single point `Algebra.TensorProduct.productMap g h` of
`H ⊗ H`, so vanishing at the pair is vanishing under the product map. The value algebra
`H ⊗ (H ⧸ I)`, with its two universal points, already detects membership.

This is the tool for translating a coordinate condition of the form `c♯(J) ⊆ H ⊗ I`, for a
coordinate morphism `c♯ : H → H ⊗ H` such as conjugation or the commutator, into the statement
that the corresponding operation maps `G × V(I)` into `V(J)` on points.

## Main declarations

* `TauCeti.CommHopfAlgCat.productMap_apply_eq_zero_of_mem_rightTensorIdeal`: a function in
  `H ⊗ I` vanishes at every pair of points whose second member lies in `V(I)`.
* `TauCeti.CommHopfAlgCat.mem_rightTensorIdeal_iff_forall_productMap_apply_eq_zero`: the
  converse, tested over the value algebras in the universe of `H`.
-/

public section

open WithConv

namespace TauCeti

universe u v w

namespace CommHopfAlgCat

variable {R : Type u} [CommRing R]

/-- A function in the ideal `H ⊗ I` of `G × V(I)` vanishes at every pair of points whose second
member lies in the closed subgroup `V(I)`. -/
theorem productMap_apply_eq_zero_of_mem_rightTensorIdeal (H : _root_.CommHopfAlgCat.{v} R)
    (I : HopfIdeal R H) (A : CommAlgCat.{w} R)
    (g : HopfAlgebra.points (R := R) (H := H) A)
    {h : HopfAlgebra.points (R := R) (H := H) A} (hh : h ∈ quotientPointsSubgroup H I A)
    {t : TensorProduct R H H}
    (ht : t ∈ Ideal.rightTensorIdeal (R := R) (A := H) I.toIdeal) :
    Algebra.TensorProduct.productMap g.ofConv h.ofConv t = 0 := by
  have hker : Ideal.rightTensorIdeal (R := R) (A := H) I.toIdeal ≤
      RingHom.ker (Algebra.TensorProduct.productMap g.ofConv h.ofConv).toRingHom := by
    rw [Ideal.rightTensorIdeal_le_iff]
    intro y hy
    rw [Ideal.mem_comap, RingHom.mem_ker]
    simpa using (mem_quotientPointsSubgroup_iff H I A h).mp hh y (HopfIdeal.mem_toIdeal.mp hy)
  exact RingHom.mem_ker.mp (hker ht)

/-- The ideal `H ⊗ I` of `G × V(I)` consists exactly of the functions that vanish at every pair
of points whose second member lies in the closed subgroup `V(I)`. The single value algebra
`H ⊗ (H ⧸ I)`, with its two universal points, already detects membership. -/
theorem mem_rightTensorIdeal_iff_forall_productMap_apply_eq_zero
    (H : _root_.CommHopfAlgCat.{v} R) (I : HopfIdeal R H) (t : TensorProduct R H H) :
    t ∈ Ideal.rightTensorIdeal (R := R) (A := H) I.toIdeal ↔
      ∀ (A : CommAlgCat.{v} R) (g h : HopfAlgebra.points (R := R) (H := H) A),
        h ∈ quotientPointsSubgroup H I A →
          Algebra.TensorProduct.productMap g.ofConv h.ofConv t = 0 := by
  refine ⟨fun ht A g h hh ↦ productMap_apply_eq_zero_of_mem_rightTensorIdeal H I A g hh ht,
    fun ht ↦ ?_⟩
  let Q := H ⧸ I.toIdeal
  let A : CommAlgCat R := CommAlgCat.of R (TensorProduct R H Q)
  let g : HopfAlgebra.points (R := R) (H := H) A := toConv Algebra.TensorProduct.includeLeft
  let h : HopfAlgebra.points (R := R) (H := H) A :=
    quotientPointsHom H I A (toConv Algebra.TensorProduct.includeRight)
  have hgof : g.ofConv = (Algebra.TensorProduct.includeLeft : H →ₐ[R] TensorProduct R H Q) :=
    ofConv_toConv _
  have hhof : h.ofConv =
      (Algebra.TensorProduct.includeRight : Q →ₐ[R] TensorProduct R H Q).comp
        (Ideal.Quotient.mkₐ R I.toIdeal) :=
    AlgHom.ext fun x ↦ quotientPointsHom_apply_apply H I A _ x
  have hproduct : Algebra.TensorProduct.productMap g.ofConv h.ofConv =
      Algebra.TensorProduct.map (AlgHom.id R H) (Ideal.Quotient.mkₐ R I.toIdeal) := by
    rw [hgof, hhof]
    refine Algebra.TensorProduct.ext ?_ ?_
    · rw [Algebra.TensorProduct.productMap_left, Algebra.TensorProduct.map_comp_includeLeft,
        AlgHom.comp_id]
    · exact (Algebra.TensorProduct.productMap_right _ _).trans
        (Algebra.TensorProduct.map_comp_includeRight _ _).symm
  have hzero := ht A g h (quotientPointsHom_mem_quotientPointsSubgroup H I A _)
  rw [hproduct] at hzero
  rw [← Ideal.ker_tensorProduct_map_id_quotient I.toIdeal]
  exact RingHom.mem_ker.mpr hzero

end CommHopfAlgCat

end TauCeti
