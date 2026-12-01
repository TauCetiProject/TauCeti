/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cellular.LocalCoefficients.EdgeTransport
public import TauCeti.Topology.CWComplex.Classical.WedgeSum.Circles
import TauCeti.Topology.MetricSpace.Pseudo.Pi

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
For the rank-one integral system of monodromy `-1`, the orientation local system of the Möbius
line, the differential is multiplication by `2` read at the tail of the edge and by `-2` read at
its head (`TauCeti.WedgeSum.circleOneChain_comp_twistedCellularDifferential_zero_of_map_eq_neg`):
this is the cellular check behind `H₀ = ℤ / 2` and `H₁ = 0` for that system.

## Main definitions

* `TauCeti.WedgeSum.circleLoop s`: the class of the loop of the `s`-th `1`-cell at the wedge point.
* `TauCeti.WedgeSum.circleOneChain L s`, `TauCeti.WedgeSum.circleZeroChain L`: coefficients over
  the wedge point, read as cellular `1`-chains on the `s`-th circle and as cellular `0`-chains.
* `TauCeti.WedgeSum.circleCellularHomologyZeroIso`: for a single circle, the cellular homology in
  degree zero is the cokernel of `𝟙 - T`.

## Main results

* `TauCeti.WedgeSum.circleOneChain_comp_twistedCellularDifferential_zero`: the cellular
  differential on the `s`-th circle is `𝟙 - Tₛ`.
* `TauCeti.WedgeSum.isIso_circleOneChain`, `TauCeti.WedgeSum.isIso_circleZeroChain`: for a single
  circle both chain groups are the fibre over the wedge point.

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

/-- The wedge point, as a point of the wedge of circles regarded as the complex `univ`. -/
def circleBase : (univ : Set (WedgeSum fun _ : S ↦ (1 : Circle))) :=
  ⟨base (fun _ : S ↦ (1 : Circle)), mem_univ _⟩

/-- The wedge point lies in the `0`-skeleton. -/
lemma circleBase_mem_skeletonLT :
    (circleBase : (univ : Set (WedgeSum fun _ : S ↦ (1 : Circle)))).val ∈
      (skeletonLT (univ : Set (WedgeSum fun _ : S ↦ (1 : Circle))) ((1 : ℕ) : ℕ∞) :
        Set (WedgeSum fun _ : S ↦ (1 : Circle))) := by
  rw [Nat.cast_one, skeletonLT_one_circleCWComplex]
  exact Set.mem_singleton _

/-- Both end points of the `1`-cell of the `s`-th circle are the wedge point. -/
lemma map_one_circleCWComplex_of_abs_eq_one (s : S) {c : ℝ} (hc : |c| = 1) :
    map (C := (univ : Set (WedgeSum fun _ : S ↦ (1 : Circle)))) 1
        (circleCellOneEquiv.symm s) (fun _ ↦ c) = base (fun _ : S ↦ (1 : Circle)) := by
  rw [map_one_circleCWComplex, Equiv.apply_symm_apply]
  exact circleCellMap_of_mem_sphere s (Pi.mem_sphere_unique.2 (by simpa [Real.dist_eq] using hc))

/-- **The loop of the `s`-th circle**: the class at the wedge point of the path of the `1`-cell of
the `s`-th circle, which goes once counterclockwise around it. -/
def circleLoop (s : S) :
    FundamentalGroupoid.mk (circleBase : (univ : Set (WedgeSum fun _ : S ↦ (1 : Circle)))) ⟶
      FundamentalGroupoid.mk circleBase :=
  Path.Homotopic.Quotient.mk ((cellPathIn _ (circleCellOneEquiv.symm s)).cast
    (Subtype.ext (map_one_circleCWComplex_of_abs_eq_one s (by norm_num))).symm
    (Subtype.ext (map_one_circleCWComplex_of_abs_eq_one s (by norm_num))).symm)

variable {R : Type v} [Ring R]
  (L : LocalCoefficientSystem.{v, u, max u w} R
    (TopCat.of (univ : Set (WedgeSum fun _ : S ↦ (1 : Circle)))))

/-- A coefficient over the wedge point, read as a cellular `0`-chain. -/
def circleZeroChain :
    L.obj (FundamentalGroupoid.mk circleBase) ⟶ twistedCellularChainGroup _ L 0 :=
  twistedZeroCellChain _ L circleBase circleBase_mem_skeletonLT

/-- A coefficient over the wedge point, read as a cellular `1`-chain on the `s`-th circle, through
the tail `χₛ(-1)` of its `1`-cell. -/
def circleOneChain (s : S) :
    L.obj (FundamentalGroupoid.mk circleBase) ⟶ twistedCellularChainGroup _ L 1 :=
  eqToHom (congrArg (fun z ↦ L.obj (FundamentalGroupoid.mk z))
      (Subtype.ext (map_one_circleCWComplex_of_abs_eq_one s (by norm_num))).symm) ≫
    twistedOneCellChain _ L (circleCellOneEquiv.symm s)

/-- **The cellular differential of a wedge of circles with local coefficients.** A coefficient `a`
over the wedge point, read as a cellular `1`-chain on the `s`-th circle, has boundary the class of
`a - Tₛ a`, where `Tₛ` is the monodromy of `L` around the `s`-th circle. -/
theorem circleOneChain_comp_twistedCellularDifferential_zero (s : S) :
    circleOneChain L s ≫ twistedCellularDifferential _ L 0 =
      (𝟙 _ - L.map (circleLoop s)) ≫ circleZeroChain L := by
  rw [circleOneChain, Category.assoc]
  exact eqToHom_comp_twistedOneCellChain_comp_twistedCellularDifferential_zero _ L _ _ _
    (map_one_circleCWComplex_of_abs_eq_one s (by norm_num))
    (map_one_circleCWComplex_of_abs_eq_one s (by norm_num))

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

/-- **Monodromy `-1`.** If `L` has monodromy `-1` around the `s`-th circle, as the orientation
local system of the Möbius line does, the boundary of a cellular `1`-chain on that circle is twice
its coefficient read at the tail of the edge, and `-2` times it read at the head. -/
theorem circleOneChain_comp_twistedCellularDifferential_zero_of_map_eq_neg (s : S)
    (h : L.map (circleLoop s) = -𝟙 _) :
    circleOneChain L s ≫ twistedCellularDifferential _ L 0 = (2 : ℤ) • circleZeroChain L ∧
      L.map (inv (circleLoop s)) ≫ circleOneChain L s ≫ twistedCellularDifferential _ L 0 =
        (-2 : ℤ) • circleZeroChain L := by
  have hinv : L.map (inv (circleLoop s)) = -𝟙 _ := by
    rw [Functor.map_inv]
    exact IsIso.inv_eq_of_hom_inv_id (by rw [h]; simp)
  refine ⟨?_, ?_⟩
  · rw [circleOneChain_comp_twistedCellularDifferential_zero, h, sub_neg_eq_add,
      Preadditive.add_comp, Category.id_comp, ← two_smul ℤ]
  · rw [map_inv_circleLoop_comp_circleOneChain_comp_twistedCellularDifferential_zero, hinv,
      Preadditive.sub_comp, Preadditive.neg_comp, Category.id_comp, ← neg_add', ← two_smul ℤ,
      ← neg_smul]

/-- The wedge point is the centre of the `0`-cell. -/
private lemma circleBase_eq_zeroCellCenter :
    (circleBase : (univ : Set (WedgeSum fun _ : S ↦ (1 : Circle)))) =
      ContinuousMap.inclusion (skeletonLT (univ : Set (WedgeSum fun _ : S ↦ (1 : Circle)))
        ((1 : ℕ) : ℕ∞)).subset_complex (zeroCellCenter _ default) :=
  Subtype.ext (map_zero_circleCWComplex default 0).symm

/-! ### A single circle -/

section Unique

variable [Unique S]

/-- A wedge of a single circle has a single `1`-cell. -/
instance : Unique (cell (univ : Set (WedgeSum fun _ : S ↦ (1 : Circle))) 1) :=
  circleCellOneEquiv.unique

/-- For a single circle, coefficients over the wedge point are the cellular `1`-chains. -/
instance isIso_circleOneChain (s : S) : IsIso (circleOneChain L s) := by
  rw [circleOneChain]
  infer_instance

/-- For a single circle, coefficients over the wedge point are the cellular `0`-chains. -/
instance isIso_circleZeroChain : IsIso (circleZeroChain L) := by
  rw [circleZeroChain, ← eqToHom_comp_twistedZeroCellChain _ L circleBase_eq_zeroCellCenter _
    (zeroCellCenter _ default).property]
  infer_instance

/-- For a single circle, the cellular differential `H₁(X¹, X⁰; L) ⟶ H₀(X⁰, X⁻¹; L)` is `𝟙 - T`
through the identifications of both chain groups with the fibre over the wedge point. -/
theorem twistedCellularDifferential_zero_eq (s : S) :
    twistedCellularDifferential _ L 0 =
      inv (circleOneChain L s) ≫ (𝟙 _ - L.map (circleLoop s)) ≫ circleZeroChain L := by
  rw [← circleOneChain_comp_twistedCellularDifferential_zero, IsIso.inv_hom_id_assoc]

/-- **The cellular homology of the circle in degree zero is the cokernel of `𝟙 - T`**, for the
monodromy `T` of `L` around the circle. -/
def circleCellularHomologyZeroIso (s : S) :
    (twistedCellularChainComplex _ L).homology 0 ≅ cokernel (𝟙 _ - L.map (circleLoop s)) :=
  twistedCellularChainComplexHomologyZeroIso _ L ≪≫
    cokernelIsoOfEq (twistedCellularDifferential_zero_eq L s) ≪≫ cokernelEpiComp _ _ ≪≫
      cokernelCompIsIso _ _

end Unique

end WedgeSum

end TauCeti
