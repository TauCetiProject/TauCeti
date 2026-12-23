/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.SpecialFiber.Blowup.IntersectionMatrix
import TauCeti.AlgebraicGeometry.Blowup.Flat
import TauCeti.AlgebraicGeometry.SpecialFiber.Blowup
import TauCeti.AlgebraicGeometry.SpecialFiber.Blowup.Weight

/-!
# Blowing up rational points of the special fibre of a regular model

Let `X` be a regular Noetherian integral scheme, proper over a local ring `R` of dimension at most
one with residue field `k`, all of whose points have codimension at most two, such as a proper
regular model of a curve over a discrete valuation ring. Let `x` be a closed point of the special
fibre whose local ring has dimension two and whose residue field is `k`. The intersection matrix
`A′` of the blowup `Bl_x X` is computed from that of `X` by
`AlgebraicGeometry.Scheme.Hom.specialFiberIntersectionMatrix_pointBlowup_some_some` and its
companions, with the weight of the exceptional curve `E` equal to `[κ(x) : k] = 1`. This file
specializes them to two situations.

* **A component of order one.** If a component `C` of the special fibre has order one at `x`,
  then its strict transform `C′` and `E` have `(C′ · C′) = (C · C) - 1`, `(C′ · E) = 1` and
  `(E · E) = -1`; in particular `C′` and `E` meet in exactly one point.
* **A transverse crossing.** If two distinct components `C₁` and `C₂` have `(C₁ · C₂) = 1` and
  `x` is their common point, then `x` is rational and both components have order one there
  (`AlgebraicGeometry.Scheme.Hom.residueDegree_eq_one_of_specialFiberIntersectionMatrix_eq_one`
  and `stalkOrder_vanishingIdeal_closure_eq_one_of_specialFiberIntersectionMatrix_eq_one`), so
  the strict transforms are separated, `(C₁′ · C₂′) = 0`, each loses one from its
  self-intersection, and each meets `E` once: on `(C₁′, C₂′, E)` the matrix is
  `!![(C₁ · C₁) - 1, 0, 1; 0, (C₂ · C₂) - 1, 1; 1, 1, -1]`.

Together they compute the classical example of two successive blowups for every regular model
whose special fibre is irreducible, such as `ℙ¹` over a discrete valuation ring. Blow up `X` at a
rational point `x` at which the unique component `C` has order one, then blow up `Bl_x X` at the
point `q` where the strict transform `C′` meets the exceptional curve `E`.
The special fibre of the result consists of the strict transforms `C′′` and `E′` and the new
exceptional curve `F`, with multiplicities `m`, `m` and `2m` where `m` is the multiplicity of `C`,
and its intersection matrix on `(C′′, E′, F)` is

`!![-2, 0, 1; 0, -2, 1; 1, 1, -1]`,

so that the special fibre is `m (C′′ + E′ + 2F)`. The intersection form of this matrix is negative
semidefinite and vanishes exactly on the multiples of `(1, 1, 2)`, as for every regular model with
connected special fibre
(`AlgebraicGeometry.Scheme.Hom.dotProduct_mulVec_specialFiberIntersectionMatrix_nonpos` and
`AlgebraicGeometry.Scheme.Hom.dotProduct_mulVec_specialFiberIntersectionMatrix_eq_zero_iff`).

The statements take as hypotheses the closedness of the centre, the dimension of its local ring,
its lying over the closed point of `Spec R`, and the integrality, noetherianity and regularity of
the blowups, because they are needed to index the components of the special fibre of the blowup
and to define its intersection matrix. They follow from the other hypotheses: for a common point
of two components by `CodimensionOnePoint.isClosed_singleton_of_mem_closure_inter_closure` and
`CodimensionOnePoint.ringKrullDim_stalk_eq_two_of_mem_closure_inter_closure` (in the namespace
`TauCeti.AlgebraicGeometry`), and for the blowups by
`AlgebraicGeometry.Scheme.IdealSheafData.isIntegral_blowup`,
`TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType` and
`AlgebraicGeometry.Scheme.isRegular_blowup_ker_fromSpecResidueField`.

## Main results

* `submatrix_specialFiberIntersectionMatrix_pointBlowup_of_stalkOrder_eq_one`, in the namespace
  `AlgebraicGeometry.Scheme.Hom`: the intersection matrix of `Bl_x X` on `(C′, E)` for a
  component `C` of order one at a rational point `x`.
* `AlgebraicGeometry.Scheme.Hom.exists_closure_inter_closure_pointBlowup_eq_singleton`: `C′` and
  `E` then meet in exactly one point.
* `submatrix_specialFiberIntersectionMatrix_pointBlowup_of_specialFiberIntersectionMatrix_eq_one`,
  in the namespace `AlgebraicGeometry.Scheme.Hom`: the intersection matrix of `Bl_x X` on
  `(C₁′, C₂′, E)` at the common point `x` of components with `(C₁ · C₂) = 1`.
* `AlgebraicGeometry.Scheme.Hom.submatrix_specialFiberIntersectionMatrix_pointBlowup_pointBlowup`:
  blowing up a rational point `x` at which a component `C` has order one, and then the common
  point of `C′` and `E`, gives the intersection matrix `!![(C · C) - 2, 0, 1; 0, -2, 1; 1, 1, -1]`
  on `(C′′, E′, F)`.
* `submatrix_specialFiberIntersectionMatrix_pointBlowup_pointBlowup_of_subsingleton`,
  `AlgebraicGeometry.Scheme.Hom.specialFiberMultiplicity_pointBlowup_pointBlowup` and
  `bijective_vecCons_pointBlowupSpecialFiberComponentEquiv_pointBlowup_pointBlowup` (in the same
  namespace): for an irreducible special fibre, blowing up twice as above gives the special fibre
  `m (C′′ + E′ + 2F)` with intersection matrix `!![-2, 0, 1; 0, -2, 1; 1, 1, -1]`.

## References

* Q. Liu, *Algebraic Geometry and Arithmetic Curves*, Section 9.2, for the intersection numbers
  of the exceptional divisor and of strict transforms.
* [The Stacks Project, Section 55.9](https://stacks.math.columbia.edu/tag/0C5Y), for the
  intersection matrix of the special fibre of a regular model.
-/

public section

noncomputable section

open CategoryTheory IsLocalRing Order TauCeti TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.IdealSheafData (vanishingIdeal)

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {R : Type u} [CommRing R] [IsLocalRing R] [Ring.DimensionLEOne R]
  {X : Scheme.{u}} (toBase : X ⟶ Spec (.of R)) [IsIntegral X] [IsNoetherian X] [IsRegular X]
  [IsProper toBase] (hX : ∀ x : X, coheight x ≤ 2) (hη : toBase (genericPoint X) ≠ closedPoint R)
  {x : X} [IsIntegral (X.fromSpecResidueField x).ker.blowup]
  [IsNoetherian (X.fromSpecResidueField x).ker.blowup]
  [IsRegular (X.fromSpecResidueField x).ker.blowup]
  (hx : IsClosed ({x} : Set X)) (hdim : ringKrullDim (X.presheaf.stalk x) = 2)
  (hxc : toBase x = closedPoint R)

section OrderOne

variable (hres : toBase.residueDegree x = 1)
  {j : (toBase.finite_setOf_base_eq_closedPoint
    (toBase.maximalIdeal_ne_bot_of_base_ne_closedPoint hη) hη).toFinset}
  (hμ : (vanishingIdeal ⟨closure {((j : CodimensionOnePoint X) : X)},
    isClosed_closure⟩).stalkOrder x = 1)

include hX hres hμ in
/-- **Blowing up a rational point of a component of order one.** Let `x` be a closed point of the
special fibre of a regular model `X`, with two-dimensional local ring and residue field that of
`R`, at which a component `C` of the special fibre has order one. In the blowup `Bl_x X`, the
strict transform `C′` of `C` and the exceptional curve `E` have intersection matrix
`!![(C · C) - 1, 1; 1, -1]`: the exceptional curve has weight `[κ(x) : k] = 1`. -/
theorem submatrix_specialFiberIntersectionMatrix_pointBlowup_of_stalkOrder_eq_one :
    (((X.fromSpecResidueField x).ker.blowupToBase ≫ toBase).specialFiberIntersectionMatrix
        (toBase.blowupToBase_comp_apply_genericPoint_ne_closedPoint hη hxc)).submatrix
      ![toBase.pointBlowupSpecialFiberComponentEquiv hη hx hdim hxc (some j),
        toBase.pointBlowupSpecialFiberComponentEquiv hη hx hdim hxc none]
      ![toBase.pointBlowupSpecialFiberComponentEquiv hη hx hdim hxc (some j),
        toBase.pointBlowupSpecialFiberComponentEquiv hη hx hdim hxc none] =
      !![toBase.specialFiberIntersectionMatrix hη j j - 1, 1; 1, -1] := by
  have hw := toBase.specialFiberWeight_pointBlowup_none hx hdim hxc
  rw [hres] at hw
  have ss := specialFiberIntersectionMatrix_pointBlowup_some_some toBase hη hx hdim hxc hX j j
  have sn := specialFiberIntersectionMatrix_pointBlowup_some_none toBase hη hx hdim hxc hX j
  have ns := specialFiberIntersectionMatrix_pointBlowup_none_some toBase hη hx hdim hxc j
  have nn := specialFiberIntersectionMatrix_pointBlowup_none_none toBase hη hx hdim hxc
  ext a b
  fin_cases a <;> fin_cases b
  · exact ss.trans (by simp [hμ, hw])
  · exact sn.trans (by simp [hμ, hw])
  · exact ns.trans (by simp [hμ, hw])
  · exact nn.trans (by simp [hw])

include hX hres hμ in
/-- The strict transform `C′` of a component of order one at a rational point `x` meets the
exceptional curve `E` of `Bl_x X` with `(C′ · E) = 1`. -/
private theorem specialFiberIntersectionMatrix_pointBlowup_some_none_eq_one :
    ((X.fromSpecResidueField x).ker.blowupToBase ≫ toBase).specialFiberIntersectionMatrix
        (toBase.blowupToBase_comp_apply_genericPoint_ne_closedPoint hη hxc)
        (toBase.pointBlowupSpecialFiberComponentEquiv hη hx hdim hxc (some j))
        (toBase.pointBlowupSpecialFiberComponentEquiv hη hx hdim hxc none) = 1 :=
  congrFun (congrFun
    (toBase.submatrix_specialFiberIntersectionMatrix_pointBlowup_of_stalkOrder_eq_one hX hη hx hdim
      hxc hres hμ) 0) 1

include hX hres hμ in
/-- **The strict transform meets the exceptional curve in one point.** Let `x` be a closed point
of the special fibre of a regular model `X`, with two-dimensional local ring and residue field
that of `R`, at which a component `C` of the special fibre has order one. In the blowup `Bl_x X`,
the strict transform `C′` of `C` and the exceptional curve `E` have exactly one common point:
`(C′ · E) = 1`, so they meet
(`AlgebraicGeometry.Scheme.Hom.specialFiberIntersectionMatrix_pos_iff`), and in at most one
point. By `residueDegree_eq_one_of_specialFiberIntersectionMatrix_eq_one` and
`stalkOrder_vanishingIdeal_closure_eq_one_of_specialFiberIntersectionMatrix_eq_one` (in the
namespace `AlgebraicGeometry.Scheme.Hom`) this point is rational and `C′` and `E` have order one
there. -/
theorem exists_closure_inter_closure_pointBlowup_eq_singleton :
    ∃ q, closure {(((toBase.pointBlowupSpecialFiberComponentEquiv hη hx hdim hxc (some j) :
          _) : CodimensionOnePoint (X.fromSpecResidueField x).ker.blowup) :
          (X.fromSpecResidueField x).ker.blowup)} ∩
        closure {(((toBase.pointBlowupSpecialFiberComponentEquiv hη hx hdim hxc none :
          _) : CodimensionOnePoint (X.fromSpecResidueField x).ker.blowup) :
          (X.fromSpecResidueField x).ker.blowup)} = {q} := by
  have hX' := IdealSheafData.coheight_blowup_ker_fromSpecResidueField_le_two hx hdim hX
  have hηY := toBase.blowupToBase_comp_apply_genericPoint_ne_closedPoint hη hxc
  have h := toBase.specialFiberIntersectionMatrix_pointBlowup_some_none_eq_one hX hη hx hdim hxc
    hres hμ
  have hne : toBase.pointBlowupSpecialFiberComponentEquiv hη hx hdim hxc (some j) ≠
      toBase.pointBlowupSpecialFiberComponentEquiv hη hx hdim hxc none :=
    fun h ↦ Option.some_ne_none _ (Equiv.injective _ h)
  obtain ⟨q, hq⟩ := (((X.fromSpecResidueField x).ker.blowupToBase ≫
    toBase).specialFiberIntersectionMatrix_pos_iff hX' hηY
      (((X.fromSpecResidueField x).ker.blowupToBase ≫
        toBase).finiteDimensional_cohomology_one_subscheme_closure_singleton hX') hne).mp
    (by rw [h]; exact one_pos)
  exact ⟨q, ((X.fromSpecResidueField x).ker.blowupToBase ≫
    toBase).closure_inter_closure_eq_singleton_of_specialFiberIntersectionMatrix_eq_one hX' hηY
      hne h hq⟩

include hX hres hμ in
/-- At a common point `q` of the strict transform `C′` of a component of order one at a rational
point `x` and of the exceptional curve `E` of `Bl_x X`, both `C′` and `E` have order one, since
`(C′ · E) = 1`. -/
private theorem stalkOrder_pointBlowup_eq_one {q : (X.fromSpecResidueField x).ker.blowup}
    (hqmem : q ∈ closure {(((toBase.pointBlowupSpecialFiberComponentEquiv hη hx hdim hxc (some j) :
      _) : CodimensionOnePoint (X.fromSpecResidueField x).ker.blowup) :
      (X.fromSpecResidueField x).ker.blowup)} ∩
    closure {(((toBase.pointBlowupSpecialFiberComponentEquiv hη hx hdim hxc none :
      _) : CodimensionOnePoint (X.fromSpecResidueField x).ker.blowup) :
      (X.fromSpecResidueField x).ker.blowup)}) :
    (vanishingIdeal ⟨closure {(((toBase.pointBlowupSpecialFiberComponentEquiv hη hx hdim hxc
        (some j) : _) : CodimensionOnePoint (X.fromSpecResidueField x).ker.blowup) :
        (X.fromSpecResidueField x).ker.blowup)}, isClosed_closure⟩).stalkOrder q = 1 ∧
      (vanishingIdeal ⟨closure {(((toBase.pointBlowupSpecialFiberComponentEquiv hη hx hdim hxc
        none : _) : CodimensionOnePoint (X.fromSpecResidueField x).ker.blowup) :
        (X.fromSpecResidueField x).ker.blowup)}, isClosed_closure⟩).stalkOrder q = 1 := by
  have hX' := IdealSheafData.coheight_blowup_ker_fromSpecResidueField_le_two hx hdim hX
  have hηY := toBase.blowupToBase_comp_apply_genericPoint_ne_closedPoint hη hxc
  have h := toBase.specialFiberIntersectionMatrix_pointBlowup_some_none_eq_one hX hη hx hdim hxc
    hres hμ
  have hne : toBase.pointBlowupSpecialFiberComponentEquiv hη hx hdim hxc (some j) ≠
      toBase.pointBlowupSpecialFiberComponentEquiv hη hx hdim hxc none :=
    fun h ↦ Option.some_ne_none _ (Equiv.injective _ h)
  exact ⟨((X.fromSpecResidueField x).ker.blowupToBase ≫
    toBase).stalkOrder_vanishingIdeal_closure_eq_one_of_specialFiberIntersectionMatrix_eq_one hX'
      hηY hne h hqmem, ((X.fromSpecResidueField x).ker.blowupToBase ≫
    toBase).stalkOrder_vanishingIdeal_closure_eq_one_of_specialFiberIntersectionMatrix_eq_one' hX'
      hηY hne h hqmem⟩

end OrderOne

section Crossing

variable {i j : (toBase.finite_setOf_base_eq_closedPoint
  (toBase.maximalIdeal_ne_bot_of_base_ne_closedPoint hη) hη).toFinset}

include hX in
/-- **Blowing up a transverse crossing.** Let `C₁ = Cᵢ` and `C₂ = Cⱼ` be distinct components of
the special fibre of a regular model `X` with `(C₁ · C₂) = 1`, and let `x` be their common point.
In the blowup `Bl_x X`, the strict transforms `C₁′`, `C₂′` and the exceptional curve `E` have
intersection matrix `!![(C₁ · C₁) - 1, 0, 1; 0, (C₂ · C₂) - 1, 1; 1, 1, -1]`: the point `x` is
rational and both components have order one at `x`, so the blowup separates them. The point `x`
is closed with two-dimensional local ring, by
`CodimensionOnePoint.isClosed_singleton_of_mem_closure_inter_closure` and
`CodimensionOnePoint.ringKrullDim_stalk_eq_two_of_mem_closure_inter_closure` (in the namespace
`TauCeti.AlgebraicGeometry`), and it lies over the closed point of `Spec R` as the components do;
these facts are hypotheses because the components of the special fibre of the blowup are indexed
using them. -/
theorem
    submatrix_specialFiberIntersectionMatrix_pointBlowup_of_specialFiberIntersectionMatrix_eq_one
    (hij : i ≠ j) (h : toBase.specialFiberIntersectionMatrix hη i j = 1)
    (hmem : x ∈ closure {((i : CodimensionOnePoint X) : X)} ∩
      closure {((j : CodimensionOnePoint X) : X)}) :
    (((X.fromSpecResidueField x).ker.blowupToBase ≫ toBase).specialFiberIntersectionMatrix
        (toBase.blowupToBase_comp_apply_genericPoint_ne_closedPoint hη hxc)).submatrix
      ![toBase.pointBlowupSpecialFiberComponentEquiv hη hx hdim hxc (some i),
        toBase.pointBlowupSpecialFiberComponentEquiv hη hx hdim hxc (some j),
        toBase.pointBlowupSpecialFiberComponentEquiv hη hx hdim hxc none]
      ![toBase.pointBlowupSpecialFiberComponentEquiv hη hx hdim hxc (some i),
        toBase.pointBlowupSpecialFiberComponentEquiv hη hx hdim hxc (some j),
        toBase.pointBlowupSpecialFiberComponentEquiv hη hx hdim hxc none] =
      !![toBase.specialFiberIntersectionMatrix hη i i - 1, 0, 1;
        0, toBase.specialFiberIntersectionMatrix hη j j - 1, 1;
        1, 1, -1] := by
  have hw := toBase.specialFiberWeight_pointBlowup_none hx hdim hxc
  rw [toBase.residueDegree_eq_one_of_specialFiberIntersectionMatrix_eq_one hX hη hij h hmem] at hw
  have hi :=
    toBase.stalkOrder_vanishingIdeal_closure_eq_one_of_specialFiberIntersectionMatrix_eq_one hX hη
      hij h hmem
  have hj :=
    toBase.stalkOrder_vanishingIdeal_closure_eq_one_of_specialFiberIntersectionMatrix_eq_one' hX hη
      hij h hmem
  have hji : toBase.specialFiberIntersectionMatrix hη j i = 1 :=
    ((toBase.specialFiberIntersectionMatrix_isSymm hX hη
      (toBase.finiteDimensional_cohomology_one_subscheme_closure_singleton hX)).apply i j).trans h
  have ss := specialFiberIntersectionMatrix_pointBlowup_some_some toBase hη hx hdim hxc hX
  have sn := specialFiberIntersectionMatrix_pointBlowup_some_none toBase hη hx hdim hxc hX
  have ns := specialFiberIntersectionMatrix_pointBlowup_none_some toBase hη hx hdim hxc
  have nn := specialFiberIntersectionMatrix_pointBlowup_none_none toBase hη hx hdim hxc
  ext a b
  fin_cases a <;> fin_cases b
  · exact (ss i i).trans (by simp [hi, hw])
  · exact (ss i j).trans (by simp [-specialFiberIntersectionMatrix_apply, hi, hj, hw, h])
  · exact (sn i).trans (by simp [hi, hw])
  · exact (ss j i).trans (by simp [-specialFiberIntersectionMatrix_apply, hi, hj, hw, hji])
  · exact (ss j j).trans (by simp [hj, hw])
  · exact (sn j).trans (by simp [hj, hw])
  · exact (ns i).trans (by simp [hi, hw])
  · exact (ns j).trans (by simp [hj, hw])
  · exact nn.trans (by simp [hw])

end Crossing

section TwoBlowups

/-! ### Two blowups at a component of order one -/

variable (j : (toBase.finite_setOf_base_eq_closedPoint
    (toBase.maximalIdeal_ne_bot_of_base_ne_closedPoint hη) hη).toFinset)
  (hres : toBase.residueDegree x = 1)
  (hμ : (vanishingIdeal ⟨closure {((j : CodimensionOnePoint X) : X)},
    isClosed_closure⟩).stalkOrder x = 1)
  {q : (X.fromSpecResidueField x).ker.blowup}
  [IsIntegral (((X.fromSpecResidueField x).ker.blowup).fromSpecResidueField q).ker.blowup]
  [IsNoetherian (((X.fromSpecResidueField x).ker.blowup).fromSpecResidueField q).ker.blowup]
  [IsRegular (((X.fromSpecResidueField x).ker.blowup).fromSpecResidueField q).ker.blowup]
  (hq : IsClosed ({q} : Set (X.fromSpecResidueField x).ker.blowup))
  (hqdim : ringKrullDim (((X.fromSpecResidueField x).ker.blowup).presheaf.stalk q) = 2)
  (hqc : ((X.fromSpecResidueField x).ker.blowupToBase ≫ toBase) q = closedPoint R)
  (hqmem : q ∈ closure {(((toBase.pointBlowupSpecialFiberComponentEquiv hη hx hdim hxc (some j) :
      _) : CodimensionOnePoint (X.fromSpecResidueField x).ker.blowup) :
      (X.fromSpecResidueField x).ker.blowup)} ∩
    closure {(((toBase.pointBlowupSpecialFiberComponentEquiv hη hx hdim hxc none :
      _) : CodimensionOnePoint (X.fromSpecResidueField x).ker.blowup) :
      (X.fromSpecResidueField x).ker.blowup)})

include hX hres hμ hqmem in
/-- **The intersection matrix after two blowups at a component of order one.** Let `X` be a
regular model, and let `x` be a closed point of the special fibre with two-dimensional local ring
and residue field that of `R`, at which a component `C` has order one. Blow up `x`, and then the
common point `q` of the strict transform `C′` and the exceptional curve `E`
(`AlgebraicGeometry.Scheme.Hom.exists_closure_inter_closure_pointBlowup_eq_singleton`). The
strict transforms `C′′`, `E′` and the new exceptional curve `F` have intersection matrix
`!![(C · C) - 2, 0, 1; 0, -2, 1; 1, 1, -1]`. -/
theorem submatrix_specialFiberIntersectionMatrix_pointBlowup_pointBlowup :
    (((((X.fromSpecResidueField x).ker.blowup).fromSpecResidueField q).ker.blowupToBase ≫
        (X.fromSpecResidueField x).ker.blowupToBase ≫ toBase).specialFiberIntersectionMatrix
        (((X.fromSpecResidueField x).ker.blowupToBase ≫
          toBase).blowupToBase_comp_apply_genericPoint_ne_closedPoint
            (toBase.blowupToBase_comp_apply_genericPoint_ne_closedPoint hη hxc) hqc)).submatrix
      ![((X.fromSpecResidueField x).ker.blowupToBase ≫ toBase).pointBlowupSpecialFiberComponentEquiv
          (toBase.blowupToBase_comp_apply_genericPoint_ne_closedPoint hη hxc) hq hqdim hqc
          (some (toBase.pointBlowupSpecialFiberComponentEquiv hη hx hdim hxc (some j))),
        ((X.fromSpecResidueField x).ker.blowupToBase ≫ toBase).pointBlowupSpecialFiberComponentEquiv
          (toBase.blowupToBase_comp_apply_genericPoint_ne_closedPoint hη hxc) hq hqdim hqc
          (some (toBase.pointBlowupSpecialFiberComponentEquiv hη hx hdim hxc none)),
        ((X.fromSpecResidueField x).ker.blowupToBase ≫ toBase).pointBlowupSpecialFiberComponentEquiv
          (toBase.blowupToBase_comp_apply_genericPoint_ne_closedPoint hη hxc) hq hqdim hqc none]
      ![((X.fromSpecResidueField x).ker.blowupToBase ≫ toBase).pointBlowupSpecialFiberComponentEquiv
          (toBase.blowupToBase_comp_apply_genericPoint_ne_closedPoint hη hxc) hq hqdim hqc
          (some (toBase.pointBlowupSpecialFiberComponentEquiv hη hx hdim hxc (some j))),
        ((X.fromSpecResidueField x).ker.blowupToBase ≫ toBase).pointBlowupSpecialFiberComponentEquiv
          (toBase.blowupToBase_comp_apply_genericPoint_ne_closedPoint hη hxc) hq hqdim hqc
          (some (toBase.pointBlowupSpecialFiberComponentEquiv hη hx hdim hxc none)),
        ((X.fromSpecResidueField x).ker.blowupToBase ≫ toBase).pointBlowupSpecialFiberComponentEquiv
          (toBase.blowupToBase_comp_apply_genericPoint_ne_closedPoint hη hxc) hq hqdim hqc none] =
      !![toBase.specialFiberIntersectionMatrix hη j j - 2, 0, 1; 0, -2, 1; 1, 1, -1] := by
  have hX' := IdealSheafData.coheight_blowup_ker_fromSpecResidueField_le_two hx hdim hX
  have hηY := toBase.blowupToBase_comp_apply_genericPoint_ne_closedPoint hη hxc
  have hY := toBase.submatrix_specialFiberIntersectionMatrix_pointBlowup_of_stalkOrder_eq_one hX hη
    hx hdim hxc hres hμ
  have h00 : ((X.fromSpecResidueField x).ker.blowupToBase ≫ toBase).specialFiberIntersectionMatrix
      hηY (toBase.pointBlowupSpecialFiberComponentEquiv hη hx hdim hxc (some j))
        (toBase.pointBlowupSpecialFiberComponentEquiv hη hx hdim hxc (some j)) =
      toBase.specialFiberIntersectionMatrix hη j j - 1 :=
    congrFun (congrFun hY 0) 0
  have h11 : ((X.fromSpecResidueField x).ker.blowupToBase ≫ toBase).specialFiberIntersectionMatrix
      hηY (toBase.pointBlowupSpecialFiberComponentEquiv hη hx hdim hxc none)
        (toBase.pointBlowupSpecialFiberComponentEquiv hη hx hdim hxc none) = -1 :=
    congrFun (congrFun hY 1) 1
  have hne : toBase.pointBlowupSpecialFiberComponentEquiv hη hx hdim hxc (some j) ≠
      toBase.pointBlowupSpecialFiberComponentEquiv hη hx hdim hxc none :=
    fun h ↦ Option.some_ne_none _ (Equiv.injective _ h)
  -- The second blowup is that of the transverse crossing of `C′` and `E`.
  rw [submatrix_specialFiberIntersectionMatrix_pointBlowup_of_specialFiberIntersectionMatrix_eq_one
      ((X.fromSpecResidueField x).ker.blowupToBase ≫ toBase) hX' hηY hq hqdim hqc hne
      (toBase.specialFiberIntersectionMatrix_pointBlowup_some_none_eq_one hX hη hx hdim hxc hres hμ)
      hqmem, h00, h11]
  norm_num [sub_sub]

/-! ### Two blowups of a regular model with irreducible special fibre -/

variable [Subsingleton (toBase.finite_setOf_base_eq_closedPoint
    (toBase.maximalIdeal_ne_bot_of_base_ne_closedPoint hη) hη).toFinset]

include hX hres hμ hqmem in
/-- **The intersection matrix after two blowups of an irreducible special fibre.** In the situation
of `AlgebraicGeometry.Scheme.Hom.submatrix_specialFiberIntersectionMatrix_pointBlowup_pointBlowup`,
let `X` moreover be flat over `R` with maximal ideal generated by `ϖ`, and let its special fibre
have the single component `C`, so that `(C · C) = 0`. The strict transforms `C′′`, `E′` and the
new exceptional curve `F` have intersection matrix `!![-2, 0, 1; 0, -2, 1; 1, 1, -1]`. They are all
the components of the special fibre
(`bijective_vecCons_pointBlowupSpecialFiberComponentEquiv_pointBlowup_pointBlowup` in the same
namespace). -/
theorem submatrix_specialFiberIntersectionMatrix_pointBlowup_pointBlowup_of_subsingleton
    [Flat toBase] {ϖ : R} (hϖ : maximalIdeal R = Ideal.span {ϖ}) :
    (((((X.fromSpecResidueField x).ker.blowup).fromSpecResidueField q).ker.blowupToBase ≫
        (X.fromSpecResidueField x).ker.blowupToBase ≫ toBase).specialFiberIntersectionMatrix
        (((X.fromSpecResidueField x).ker.blowupToBase ≫
          toBase).blowupToBase_comp_apply_genericPoint_ne_closedPoint
            (toBase.blowupToBase_comp_apply_genericPoint_ne_closedPoint hη hxc) hqc)).submatrix
      ![((X.fromSpecResidueField x).ker.blowupToBase ≫ toBase).pointBlowupSpecialFiberComponentEquiv
          (toBase.blowupToBase_comp_apply_genericPoint_ne_closedPoint hη hxc) hq hqdim hqc
          (some (toBase.pointBlowupSpecialFiberComponentEquiv hη hx hdim hxc (some j))),
        ((X.fromSpecResidueField x).ker.blowupToBase ≫ toBase).pointBlowupSpecialFiberComponentEquiv
          (toBase.blowupToBase_comp_apply_genericPoint_ne_closedPoint hη hxc) hq hqdim hqc
          (some (toBase.pointBlowupSpecialFiberComponentEquiv hη hx hdim hxc none)),
        ((X.fromSpecResidueField x).ker.blowupToBase ≫ toBase).pointBlowupSpecialFiberComponentEquiv
          (toBase.blowupToBase_comp_apply_genericPoint_ne_closedPoint hη hxc) hq hqdim hqc none]
      ![((X.fromSpecResidueField x).ker.blowupToBase ≫ toBase).pointBlowupSpecialFiberComponentEquiv
          (toBase.blowupToBase_comp_apply_genericPoint_ne_closedPoint hη hxc) hq hqdim hqc
          (some (toBase.pointBlowupSpecialFiberComponentEquiv hη hx hdim hxc (some j))),
        ((X.fromSpecResidueField x).ker.blowupToBase ≫ toBase).pointBlowupSpecialFiberComponentEquiv
          (toBase.blowupToBase_comp_apply_genericPoint_ne_closedPoint hη hxc) hq hqdim hqc
          (some (toBase.pointBlowupSpecialFiberComponentEquiv hη hx hdim hxc none)),
        ((X.fromSpecResidueField x).ker.blowupToBase ≫ toBase).pointBlowupSpecialFiberComponentEquiv
          (toBase.blowupToBase_comp_apply_genericPoint_ne_closedPoint hη hxc) hq hqdim hqc none] =
      !![-2, 0, 1; 0, -2, 1; 1, 1, -1] := by
  rw [toBase.submatrix_specialFiberIntersectionMatrix_pointBlowup_pointBlowup hX hη hx hdim hxc j
      hres hμ hq hqdim hqc hqmem,
    toBase.specialFiberIntersectionMatrix_eq_zero_of_subsingleton hX hη hϖ, Matrix.zero_apply,
    zero_sub]

include hX hxc hres hμ hqmem in
/-- **The multiplicities after two blowups of an irreducible special fibre.** In the situation of
`submatrix_specialFiberIntersectionMatrix_pointBlowup_pointBlowup_of_subsingleton` (in the
namespace `AlgebraicGeometry.Scheme.Hom`), over a Bezout domain such as a discrete valuation
ring, the components `C′′`, `E′` and `F` of the special fibre of the second blowup have
multiplicities `m`, `m` and `2m`, where `m` is the multiplicity of `C`: the special fibre is
`m (C′′ + E′ + 2F)`. -/
theorem specialFiberMultiplicity_pointBlowup_pointBlowup [IsDomain R] [IsBezout R] [Flat toBase]
    {ϖ : R} (hϖ : maximalIdeal R = Ideal.span {ϖ}) :
    ((((X.fromSpecResidueField x).ker.blowup).fromSpecResidueField q).ker.blowupToBase ≫
        (X.fromSpecResidueField x).ker.blowupToBase ≫ toBase).specialFiberMultiplicity ϖ ∘
      ![(((X.fromSpecResidueField x).ker.blowup).pointBlowupCodimensionOnePointEquiv hq hqdim).symm
          (some ((X.pointBlowupCodimensionOnePointEquiv hx hdim).symm (some j))),
        (((X.fromSpecResidueField x).ker.blowup).pointBlowupCodimensionOnePointEquiv hq hqdim).symm
          (some ((X.pointBlowupCodimensionOnePointEquiv hx hdim).symm none)),
        (((X.fromSpecResidueField x).ker.blowup).pointBlowupCodimensionOnePointEquiv hq hqdim).symm
          none] =
      toBase.specialFiberMultiplicity ϖ j • ![1, 1, 2] := by
  have hX' := IdealSheafData.coheight_blowup_ker_fromSpecResidueField_le_two hx hdim hX
  have hηY := toBase.blowupToBase_comp_apply_genericPoint_ne_closedPoint hη hxc
  -- `q` lies on `E`, which lies over the closed point of `Spec R`.
  have hEc : ((X.fromSpecResidueField x).ker.blowupToBase ≫ toBase)
      ((toBase.pointBlowupSpecialFiberComponentEquiv hη hx hdim hxc none :
        CodimensionOnePoint (X.fromSpecResidueField x).ker.blowup) :
          (X.fromSpecResidueField x).ker.blowup) = closedPoint R :=
    (Set.Finite.mem_toFinset _).mp (toBase.pointBlowupSpecialFiberComponentEquiv hη hx hdim hxc
      none).property
  have hqc : ((X.fromSpecResidueField x).ker.blowupToBase ≫ toBase) q = closedPoint R :=
    closure_minimal (Set.singleton_subset_iff.mpr hEc) ((isClosed_singleton_closedPoint R).preimage
      ((X.fromSpecResidueField x).ker.blowupToBase ≫ toBase).continuous) hqmem.2
  have : Flat ((X.fromSpecResidueField x).ker.blowupToBase ≫ toBase) :=
    IdealSheafData.flat_blowupToBase_comp _ toBase
  have : Flat ((((X.fromSpecResidueField x).ker.blowup).fromSpecResidueField q).ker.blowupToBase ≫
      (X.fromSpecResidueField x).ker.blowupToBase ≫ toBase) :=
    IdealSheafData.flat_blowupToBase_comp _ _
  -- `C′` and `E` have order one at `q`.
  obtain ⟨hC, hE⟩ := toBase.stalkOrder_pointBlowup_eq_one hX hη hx hdim hxc hres hμ hqmem
  -- The multiplicity of `E` is that of the only component `C`.
  have hmE :=
    toBase.specialFiberMultiplicity_comp_pointBlowupCodimensionOnePointEquiv_symm_none_eq_sum hη hx
      hdim hxc hX hϖ
  rw [Fintype.sum_subsingleton _ j, hμ, ENat.toNat_one, one_mul] at hmE
  -- The multiplicity of `F` is the sum of those of `C′` and `E`.
  have hmF := ((X.fromSpecResidueField x).ker.blowupToBase ≫
    toBase).specialFiberMultiplicity_comp_pointBlowupCodimensionOnePointEquiv_symm_none_eq_sum
      hηY hq hqdim hqc hX' hϖ
  rw [← (toBase.pointBlowupSpecialFiberComponentEquiv hη hx hdim hxc).sum_comp,
    Fintype.sum_option, Fintype.sum_subsingleton _ j, hC, hE, ENat.toNat_one, one_mul,
    one_mul] at hmF
  simp only [coe_pointBlowupSpecialFiberComponentEquiv, Option.map_some, Option.map_none,
    specialFiberMultiplicity_comp_pointBlowupCodimensionOnePointEquiv_symm_some, hmE] at hmF
  ext a
  fin_cases a
  · simp [specialFiberMultiplicity_comp_pointBlowupCodimensionOnePointEquiv_symm_some]
  · simp [specialFiberMultiplicity_comp_pointBlowupCodimensionOnePointEquiv_symm_some, hmE]
  · simp [hmF, mul_two]

omit [IsProper toBase]
  [IsRegular (((X.fromSpecResidueField x).ker.blowup).fromSpecResidueField q).ker.blowup] in
/-- **The components after two blowups of an irreducible special fibre.** In the situation of
`AlgebraicGeometry.Scheme.Hom.submatrix_specialFiberIntersectionMatrix_pointBlowup_pointBlowup`,
if the special fibre of `X` has the single component `C`, then the strict transforms `C′′` and
`E′` of `C` and of the first exceptional curve, and the second exceptional curve `F`, are all the
components of the special fibre of the second blowup, each listed once. -/
theorem bijective_vecCons_pointBlowupSpecialFiberComponentEquiv_pointBlowup_pointBlowup :
    Function.Bijective
      ![((X.fromSpecResidueField x).ker.blowupToBase ≫ toBase).pointBlowupSpecialFiberComponentEquiv
          (toBase.blowupToBase_comp_apply_genericPoint_ne_closedPoint hη hxc) hq hqdim hqc
          (some (toBase.pointBlowupSpecialFiberComponentEquiv hη hx hdim hxc (some j))),
        ((X.fromSpecResidueField x).ker.blowupToBase ≫ toBase).pointBlowupSpecialFiberComponentEquiv
          (toBase.blowupToBase_comp_apply_genericPoint_ne_closedPoint hη hxc) hq hqdim hqc
          (some (toBase.pointBlowupSpecialFiberComponentEquiv hη hx hdim hxc none)),
        ((X.fromSpecResidueField x).ker.blowupToBase ≫ toBase).pointBlowupSpecialFiberComponentEquiv
          (toBase.blowupToBase_comp_apply_genericPoint_ne_closedPoint hη hxc) hq hqdim hqc
          none] := by
  have hY : toBase.pointBlowupSpecialFiberComponentEquiv hη hx hdim hxc (some j) ≠
      toBase.pointBlowupSpecialFiberComponentEquiv hη hx hdim hxc none :=
    fun h ↦ Option.some_ne_none _ (Equiv.injective _ h)
  have h₁ : ((X.fromSpecResidueField x).ker.blowupToBase ≫
      toBase).pointBlowupSpecialFiberComponentEquiv
        (toBase.blowupToBase_comp_apply_genericPoint_ne_closedPoint hη hxc) hq hqdim hqc
        (some (toBase.pointBlowupSpecialFiberComponentEquiv hη hx hdim hxc (some j))) ≠
      ((X.fromSpecResidueField x).ker.blowupToBase ≫
        toBase).pointBlowupSpecialFiberComponentEquiv
          (toBase.blowupToBase_comp_apply_genericPoint_ne_closedPoint hη hxc) hq hqdim hqc
          (some (toBase.pointBlowupSpecialFiberComponentEquiv hη hx hdim hxc none)) :=
    fun h ↦ hY (Option.some_injective _ (Equiv.injective _ h))
  have h₂ (y) : ((X.fromSpecResidueField x).ker.blowupToBase ≫
      toBase).pointBlowupSpecialFiberComponentEquiv
        (toBase.blowupToBase_comp_apply_genericPoint_ne_closedPoint hη hxc) hq hqdim hqc (some y) ≠
      ((X.fromSpecResidueField x).ker.blowupToBase ≫
        toBase).pointBlowupSpecialFiberComponentEquiv
          (toBase.blowupToBase_comp_apply_genericPoint_ne_closedPoint hη hxc) hq hqdim hqc none :=
    fun h ↦ Option.some_ne_none _ (Equiv.injective _ h)
  refine ⟨fun a b hab ↦ ?_, fun z ↦ ?_⟩
  · fin_cases a <;> fin_cases b <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val] at hab ⊢
    all_goals first
      | exact (h₁ hab).elim
      | exact (h₁ hab.symm).elim
      | exact (h₂ _ hab).elim
      | exact (h₂ _ hab.symm).elim
  · obtain ⟨o, rfl⟩ := (((X.fromSpecResidueField x).ker.blowupToBase ≫
      toBase).pointBlowupSpecialFiberComponentEquiv
        (toBase.blowupToBase_comp_apply_genericPoint_ne_closedPoint hη hxc) hq hqdim
          hqc).surjective z
    rcases o with _ | y
    · exact ⟨2, rfl⟩
    obtain ⟨o, rfl⟩ := (toBase.pointBlowupSpecialFiberComponentEquiv hη hx hdim hxc).surjective y
    rcases o with _ | k
    · exact ⟨1, rfl⟩
    · obtain rfl := Subsingleton.elim k j
      exact ⟨0, rfl⟩

end TwoBlowups

end AlgebraicGeometry.Scheme.Hom
