/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cellular.LocalCoefficients.Edge.Transport
public import TauCeti.Topology.CWComplex.Classical.WedgeSum.Circles

/-!
# The cellular complex of a wedge of circles with local coefficients

The wedge of circles `⋁_S S¹ = WedgeSum fun _ : S ↦ (1 : Circle)` is a CW complex with one
`0`-cell, the wedge point `b`, and one `1`-cell for each `s : S`, which wraps once around the
`s`-th circle (`TauCeti.WedgeSum.circleCWComplex`). Both end points of each `1`-cell are `b`, so the
path of the cell is a loop `gₛ` at `b` (`TauCeti.WedgeSum.circleLoop`), the loop going once
counterclockwise around the `s`-th circle.

For a local coefficient system `L` on the wedge, write `Tₛ = L(gₛ)` for its monodromy around the
`s`-th circle. This file computes the cellular differential `H₁(X¹, X⁰; L) ⟶ H₀(X⁰, X⁻¹; L)` of the
cellular chain complex with coefficients in `L` (`TauCeti.twistedCellularChainComplex`). A
coefficient `a` over `b`, read as a cellular `1`-chain on the `s`-th circle
(`TauCeti.WedgeSum.circleOneChain`), has boundary the class over `b` of `a - Tₛ a`
(`TauCeti.WedgeSum.circleOneChain_comp_twistedCellularDifferential_zero`). Reading the
coefficient at the other end of the cell instead, through `T⁻¹`, the boundary is `T⁻¹ a - a`
(`TauCeti.WedgeSum.map_inv_circleLoop_comp_circleOneChain_comp_twistedCellularDifferential_zero`).
When `T = T⁻¹`, as for monodromy `±1`, reversing the end at which the coefficients of the edge are
read changes the sign of the boundary.

For a single circle the chain groups in degrees `1` and `0` are both the fibre `L(b)`, through
isomorphisms (`TauCeti.WedgeSum.isIso_circleOneChain`,
`TauCeti.WedgeSum.isIso_circleZeroChain`), so the cellular complex is `L(b) --(𝟙 - T)--> L(b)`,
the classical cellular complex of the circle with local coefficients. In particular its homology
in degree zero is the cokernel of `𝟙 - T` (`TauCeti.WedgeSum.circleCellularHomologyZeroIso`).
For a local system of monodromy `-1` around the `s`-th circle, such as the orientation local
system of the Möbius line, the differential on that circle is multiplication by `2` read at the
tail of the edge
(`TauCeti.WedgeSum.circleOneChain_comp_twistedCellularDifferential_zero_of_map_eq_neg`) and by `-2`
read at its head (in the namespace `TauCeti.WedgeSum`,
`map_inv_circleLoop_comp_circleOneChain_comp_twistedCellularDifferential_zero_of_map_eq_neg`).
For the rank-one integral system on a single circle, the known values `H₀ = ℤ / 2` and `H₁ = 0`
follow from this differential `±2` on `ℤ`; they are not computed in this file.

## Main definitions

* `TauCeti.WedgeSum.circleOneChain L s`, `TauCeti.WedgeSum.circleZeroChain L`: coefficients over
  the wedge point, read as cellular `1`-chains on the `s`-th circle and as cellular `0`-chains.
* `TauCeti.WedgeSum.circleCellularHomologyZeroIso`: for a single circle, the cellular homology in
  degree zero is the cokernel of `𝟙 - T`.

## Main results

* `TauCeti.WedgeSum.circleOneChain_comp_twistedCellularDifferential_zero`: the cellular
  differential on the `s`-th circle is `𝟙 - Tₛ`.
* `TauCeti.WedgeSum.circleOneChain_comp_twistedCellularDifferential_zero_of_map_eq_neg` and
  `map_inv_circleLoop_comp_circleOneChain_comp_twistedCellularDifferential_zero_of_map_eq_neg`:
  for monodromy `-1` the differential is `2` at the tail of the edge and `-2` at its head.
* `TauCeti.WedgeSum.isIso_circleOneChain`, `TauCeti.WedgeSum.isIso_circleZeroChain`: for a single
  circle both chain groups are the fibre over the wedge point.
* `TauCeti.WedgeSum.circle_twistedCellularDifferential_zero_eq`: for a single circle the cellular
  differential is `𝟙 - T` through these identifications.
* `TauCeti.WedgeSum.homologyπ_comp_circleCellularHomologyZeroIso_hom`: the identification of the
  cellular homology in degree zero with the cokernel of `𝟙 - T` on cycles.

## References

* A. Hatcher, *Algebraic Topology*, Section 3.H (homology with local coefficients, the circle).
* G. W. Whitehead, *Elements of Homotopy Theory*, GTM 61, Springer, 1978, Chapter VI.
-/

public section

noncomputable section

open CategoryTheory Limits Set Topology Topology.RelCWComplex

universe u v w

namespace TauCeti

namespace WedgeSum

variable {S : Type u}

variable {R : Type v} [Ring R]
  (L : LocalCoefficientSystem.{v, u, max u w} R
    (TopCat.of (univ : Set (WedgeSum fun _ : S ↦ (1 : Circle)))))

/-- A coefficient over the wedge point, read as a cellular `0`-chain. -/
def circleZeroChain :
    L.obj (FundamentalGroupoid.mk circleBase) ⟶ twistedCellularChainGroup _ L 0 :=
  twistedZeroCellChain _ L ⟨_, circleBase_mem_skeletonLT⟩

/-- Unfold `TauCeti.WedgeSum.circleZeroChain` to the cellular `0`-chain at the wedge point. -/
lemma circleZeroChain_def :
    circleZeroChain L = twistedZeroCellChain _ L ⟨_, circleBase_mem_skeletonLT⟩ :=
  (rfl)

/-- A coefficient over the wedge point, read as a cellular `1`-chain on the `s`-th circle, through
the tail `χₛ(-1)` of its `1`-cell. -/
def circleOneChain (s : S) :
    L.obj (FundamentalGroupoid.mk circleBase) ⟶ twistedCellularChainGroup _ L 1 :=
  eqToHom (congrArg (fun z ↦ L.obj (FundamentalGroupoid.mk z))
      (Subtype.ext (map_one_circleCWComplex_eq_circleBase s (by norm_num))).symm) ≫
    twistedOneCellChain _ L (circleCellOneEquiv.symm s)

/-- Unfold `TauCeti.WedgeSum.circleOneChain` to the cellular `1`-chain of the `s`-th `1`-cell, read
at the tail `χₛ(-1)` of the cell. -/
lemma circleOneChain_def (s : S) :
    circleOneChain L s =
      eqToHom (congrArg (fun z ↦ L.obj (FundamentalGroupoid.mk z))
          (Subtype.ext (map_one_circleCWComplex_eq_circleBase s (by norm_num))).symm) ≫
        twistedOneCellChain _ L (circleCellOneEquiv.symm s) :=
  (rfl)

/-- **The cellular differential of a wedge of circles with local coefficients.** A coefficient `a`
over the wedge point, read as a cellular `1`-chain on the `s`-th circle, has boundary the class of
`a - Tₛ a`, where `Tₛ` is the monodromy of `L` around the `s`-th circle. -/
theorem circleOneChain_comp_twistedCellularDifferential_zero (s : S) :
    circleOneChain L s ≫ twistedCellularDifferential _ L 0 =
      (𝟙 _ - L.map (circleLoop s)) ≫ circleZeroChain L := by
  rw [circleOneChain_def, Category.assoc, circleLoop_def, circleZeroChain_def]
  exact eqToHom_comp_twistedOneCellChain_comp_twistedCellularDifferential_zero _ L _
    ⟨_, circleBase_mem_skeletonLT⟩
    (map_one_circleCWComplex_eq_circleBase s (by norm_num))
    (map_one_circleCWComplex_eq_circleBase s (by norm_num))

/-- **Reading the edge at its head.** A coefficient `a` over the wedge point, read as a cellular
`1`-chain on the `s`-th circle through the head `χₛ(1)` of its `1`-cell, that is, after transport
backwards around the loop, has boundary the class of `T⁻¹ a - a`. -/
@[reassoc]
theorem map_inv_circleLoop_comp_circleOneChain_comp_twistedCellularDifferential_zero (s : S) :
    L.map (inv (circleLoop s)) ≫ circleOneChain L s ≫ twistedCellularDifferential _ L 0 =
      (L.map (inv (circleLoop s)) - 𝟙 _) ≫ circleZeroChain L := by
  rw [circleOneChain_comp_twistedCellularDifferential_zero, ← Category.assoc,
    Preadditive.comp_sub, Category.comp_id, ← Functor.map_comp, IsIso.inv_hom_id,
    CategoryTheory.Functor.map_id]

/-- If `L` has monodromy `-1` around the `s`-th circle, so does the loop traversed backwards. -/
private lemma map_inv_circleLoop_of_map_eq_neg (s : S) (h : L.map (circleLoop s) = -𝟙 _) :
    L.map (inv (circleLoop s)) = -𝟙 _ := by
  rw [Functor.map_inv]
  exact IsIso.inv_eq_of_hom_inv_id (by rw [h]; simp)

/-- **Monodromy `-1`, read at the tail.** If `L` has monodromy `-1` around the `s`-th circle, as
the orientation local system of the Möbius line does, the boundary of a cellular `1`-chain on that
circle is twice its coefficient read at the tail of the edge. -/
theorem circleOneChain_comp_twistedCellularDifferential_zero_of_map_eq_neg (s : S)
    (h : L.map (circleLoop s) = -𝟙 _) :
    circleOneChain L s ≫ twistedCellularDifferential _ L 0 = (2 : ℤ) • circleZeroChain L := by
  rw [circleOneChain_comp_twistedCellularDifferential_zero, h, sub_neg_eq_add,
    Preadditive.add_comp, Category.id_comp, ← two_smul ℤ]

/-- **Monodromy `-1`, read at the head.** If `L` has monodromy `-1` around the `s`-th circle, the
boundary of a cellular `1`-chain on that circle is `-2` times its coefficient read at the head of
the edge. -/
theorem map_inv_circleLoop_comp_circleOneChain_comp_twistedCellularDifferential_zero_of_map_eq_neg
    (s : S) (h : L.map (circleLoop s) = -𝟙 _) :
    L.map (inv (circleLoop s)) ≫ circleOneChain L s ≫ twistedCellularDifferential _ L 0 =
      (-2 : ℤ) • circleZeroChain L := by
  rw [map_inv_circleLoop_comp_circleOneChain_comp_twistedCellularDifferential_zero,
    map_inv_circleLoop_of_map_eq_neg L s h, Preadditive.sub_comp, Preadditive.neg_comp,
    Category.id_comp, ← neg_add', ← two_smul ℤ, ← neg_smul]

/-- The wedge point is the centre of the `0`-cell. -/
private lemma circleBase_eq_zeroCellCenter :
    (⟨_, circleBase_mem_skeletonLT⟩ :
        skeletonObj (univ : Set (WedgeSum fun _ : S ↦ (1 : Circle))) 1) =
      zeroCellCenter _ default :=
  Subtype.ext (coe_circleBase.trans (map_zero_circleCWComplex default 0).symm)

/-! ### A single circle -/

section Unique

variable [Unique S]

/-- A wedge of a single circle has a single `1`-cell. -/
instance : Unique (cell (univ : Set (WedgeSum fun _ : S ↦ (1 : Circle))) 1) :=
  circleCellOneEquiv.unique

/-- For a single circle, coefficients over the wedge point are the cellular `1`-chains. -/
instance isIso_circleOneChain (s : S) : IsIso (circleOneChain L s) := by
  rw [circleOneChain_def]
  infer_instance

/-- For a single circle, coefficients over the wedge point are the cellular `0`-chains. -/
instance isIso_circleZeroChain : IsIso (circleZeroChain L) := by
  rw [circleZeroChain_def, ← eqToHom_comp_twistedZeroCellChain _ L circleBase_eq_zeroCellCenter]
  infer_instance

/-- For a single circle, the cellular differential `H₁(X¹, X⁰; L) ⟶ H₀(X⁰, X⁻¹; L)` is `𝟙 - T`
through the identifications of both chain groups with the fibre over the wedge point. -/
theorem circle_twistedCellularDifferential_zero_eq (s : S) :
    twistedCellularDifferential _ L 0 =
      inv (circleOneChain L s) ≫ (𝟙 _ - L.map (circleLoop s)) ≫ circleZeroChain L := by
  rw [← circleOneChain_comp_twistedCellularDifferential_zero, IsIso.inv_hom_id_assoc]

/-- **The cellular homology of the circle in degree zero is the cokernel of `𝟙 - T`**, for the
monodromy `T` of `L` around the circle. -/
def circleCellularHomologyZeroIso (s : S) :
    (twistedCellularChainComplex _ L).homology 0 ≅ cokernel (𝟙 _ - L.map (circleLoop s)) :=
  twistedCellularChainComplexHomologyZeroIso _ L ≪≫
    cokernelIsoOfEq (circle_twistedCellularDifferential_zero_eq L s) ≪≫ cokernelEpiComp _ _ ≪≫
      cokernelCompIsIso _ _

/-- Under `TauCeti.WedgeSum.circleCellularHomologyZeroIso`, the projection of the cycles onto the
cellular homology in degree zero is the projection of the fibre over the wedge point onto the
cokernel of `𝟙 - T`, read through the identification `TauCeti.WedgeSum.circleZeroChain` of the
cellular `0`-chains with that fibre. -/
@[reassoc (attr := simp)]
lemma homologyπ_comp_circleCellularHomologyZeroIso_hom (s : S) :
    (twistedCellularChainComplex _ L).homologyπ 0 ≫ (circleCellularHomologyZeroIso L s).hom =
      (twistedCellularChainComplex _ L).iCycles 0 ≫
        eqToHom (twistedCellularChainComplex_X _ L 0) ≫ inv (circleZeroChain L) ≫
          cokernel.π (𝟙 _ - L.map (circleLoop s)) := by
  simp [circleCellularHomologyZeroIso]

end Unique

end WedgeSum

end TauCeti
