/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
public import TauCeti.AlgebraicGeometry.Scheme.CodimensionOnePoint
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Dominant
import TauCeti.AlgebraicGeometry.StructureSheaf.Stalk.Basic
import TauCeti.Topology.NoetherianSpace.ClosedPoints

/-!
# Horizontal prime divisors are finite and flat over the base

Let `R` be a discrete valuation ring and `X` a scheme over `R`. A prime divisor `H = closure {η}`
of `X`, with `η` a codimension-one point, is **horizontal** when `η` does not lie over the closed
point of `Spec R`. On a model of a curve it is the closure of a closed point of the generic fibre.

This file shows that a horizontal prime divisor is flat over `R`, because it is integral and
dominates the spectrum of a discrete valuation ring, and that it is finite over `R` when `X` is
proper over `R` with all points of codimension at most two, as on an arithmetic surface. Every
point of `H` other than `η` is then a closed point of `X`, so the fibre of `H` over the generic
point of `Spec R` is `{η}` and its fibre over the closed point is a closed set of closed points
of a Noetherian space; a proper morphism with finite fibres is finite. A horizontal prime divisor
which is an effective Cartier divisor is thus a finite flat relative effective Cartier divisor
over `R`, whose degree is the same on every fibre
(`TauCeti.AlgebraicGeometry.IntersectionNumber.Horizontal`).

## Main results

* `AlgebraicGeometry.Scheme.Hom.flat_subschemeι_vanishingIdeal_closure_singleton_comp`: the
  closure of a point outside the special fibre is flat over a discrete valuation ring.
* `AlgebraicGeometry.Scheme.Hom.isFinite_subschemeι_vanishingIdeal_closure_singleton_comp`: a
  horizontal prime divisor of a proper scheme over a Noetherian local ring, all of whose points
  have codimension at most two, is finite over the base.

## References

* Q. Liu, *Algebraic Geometry and Arithmetic Curves*, Section 8.3, on horizontal and vertical
  prime divisors of arithmetic surfaces.
* [The Stacks Project, Tag 02LS](https://stacks.math.columbia.edu/tag/02LS): proper locally
  quasi-finite morphisms are finite.
-/

public section

open CategoryTheory AlgebraicGeometry IsLocalRing Order
open TauCeti TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.IdealSheafData (vanishingIdeal)

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {R : Type u} [CommRing R] {X : Scheme.{u}} (toBase : X ⟶ Spec (.of R))

/-- **Horizontal prime divisors are finite over the base.** Let `X` be proper over a Noetherian
local ring `R`, such as a discrete valuation ring, with all points of codimension at most two, and
let `η` be a codimension-one point of `X` not lying over the closed point. Then the prime divisor
`closure {η}`, with its reduced structure, is finite over `R`. Its points other than `η` are closed
points of `X`, so they lie over the closed point: the fibres over the other points of `Spec R` are
contained in `{η}`, and the fibre over the closed point is a closed set of closed points of a
Noetherian space, hence finite. A proper morphism with finite fibres is finite. -/
theorem isFinite_subschemeι_vanishingIdeal_closure_singleton_comp [IsLocalRing R]
    [IsNoetherianRing R] [IsProper toBase]
    (hX : ∀ x : X, coheight x ≤ 2) (η : CodimensionOnePoint X) (hη : toBase η ≠ closedPoint R) :
    IsFinite ((vanishingIdeal ⟨closure {(η : X)}, isClosed_closure⟩).subschemeι ≫ toBase) := by
  set H := vanishingIdeal ⟨closure {(η : X)}, isClosed_closure⟩
  set f := H.subschemeι ≫ toBase
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian toBase
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace toBase
  have : IsNoetherian X := {}
  have : TopologicalSpace.NoetherianSpace H.subscheme :=
    H.subschemeι.isClosedEmbedding.isInducing.noetherianSpace
  have hclosed : ∀ w, H.subschemeι w ≠ η → w ∈ closedPoints H.subscheme := by
    intro w hw
    have hmem : H.subschemeι w ∈ closure {(η : X)} := by
      have := Set.mem_range_self (f := H.subschemeι) w
      rwa [Scheme.IdealSheafData.range_subschemeι] at this
    rw [← H.subschemeι.isClosedEmbedding.preimage_closedPoints]
    exact CodimensionOnePoint.isClosed_singleton_of_mem_closure_of_ne hX hmem hw
  have : LocallyQuasiFinite f := by
    rw [locallyQuasiFinite_iff_isDiscrete_preimage_singleton]
    intro y
    by_cases hy : y = closedPoint R
    · subst hy
      have hsub : f ⁻¹' {closedPoint R} ⊆ closedPoints H.subscheme :=
        fun w hw ↦ hclosed w fun h ↦ hη (by rw [← h]; exact hw)
      have hfin := ((isClosed_singleton_closedPoint R).preimage
        f.continuous).finite_of_subset_closedPoints hsub
      exact hfin.isDiscrete_of_subset_closedPoints hsub
    · -- A point of the fibre other than the generic point of `H` would be closed, and so would
      -- its image, which would then be the closed point.
      have key : ∀ w, f w = y → H.subschemeι w = η := by
        intro w hw
        by_contra h
        have hc : IsClosed ({f w} : Set (Spec (.of R))) := by
          rw [← Set.image_singleton]
          exact f.isClosedMap _ (hclosed w h)
        exact hy (hw ▸ ((specializes_closedPoint (f w)).mem_closed hc rfl).symm)
      exact Set.Subsingleton.isDiscrete fun w hw w' hw' ↦
        H.subschemeι.isClosedEmbedding.injective ((key w hw).trans (key w' hw').symm)
  exact IsFinite.of_isProper_of_locallyQuasiFinite f

variable [IsDomain R] [IsDiscreteValuationRing R]

/-- **The closure of a point outside the special fibre is flat over a discrete valuation ring.**
For a point `x` of a scheme over a discrete valuation ring `R` not lying over the closed point,
the reduced closure of `x` is integral and dominates `Spec R`, so it is torsion-free, hence flat,
over `R`. -/
theorem flat_subschemeι_vanishingIdeal_closure_singleton_comp {x : X}
    (hx : toBase x ≠ closedPoint R) :
    Flat ((vanishingIdeal ⟨closure {x}, isClosed_closure⟩).subschemeι ≫ toBase) := by
  have : IsDominant ((vanishingIdeal ⟨closure {x}, isClosed_closure⟩).subschemeι ≫ toBase) := by
    refine ⟨fun q ↦ ?_⟩
    have hmem : toBase x ∈ Set.range
        ((vanishingIdeal ⟨closure {x}, isClosed_closure⟩).subschemeι ≫ toBase) :=
      ⟨genericPoint _, by rw [Scheme.Hom.comp_apply,
        Scheme.IdealSheafData.subschemeι_genericPoint_vanishingIdeal_closure_singleton]⟩
    -- Over a discrete valuation ring, a point other than the closed point is the generic point.
    have hbot := (IsLocalRing.Ring.KrullDimLE.eq_bot_or_eq_top (toBase x)).resolve_right hx
    exact closure_mono (Set.singleton_subset_iff.mpr hmem) (specializes_iff_mem_closure.mp
      ((PrimeSpectrum.le_iff_specializes _ q).mp (hbot ▸ bot_le)))
  exact Scheme.Hom.flat_of_isDominant_of_valuationRing _

end AlgebraicGeometry.Scheme.Hom
