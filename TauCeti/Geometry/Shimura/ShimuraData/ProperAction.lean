/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.ProperAction.Basic
public import TauCeti.Geometry.Shimura.ShimuraData.CenterQuotient
public import TauCeti.Geometry.Shimura.ShimuraData.PointTopology
import TauCeti.Topology.Algebra.ProperAction.Coset

/-!
# The real points of the adjoint group act properly

Let `(G, X)` be a pure Shimura datum. The stabilizer of `x ∈ X` in `G(ℝ)` contains the real points
of the center of `G`, which need not be compact: for `G = GL₂` it is `ℝˣ · SO(2)`. When `G` has
trivial center, axiom SV2 says that conjugation by `x(i)` is a Cartan involution of `G_ℝ` itself.
The stabilizer of `x` is then compact, being closed and contained in the group of fixed points of
this involution, and `G(ℝ)` acts properly on `X`. In particular, for every datum, `G^ad(ℝ)` acts
properly on the conjugacy class `X^ad` of the adjoint datum.

The condition that the center be trivial is stated as `IsIso D.toAdjoint`, which is found by
instance search for an adjoint datum.

## Main results

* `TauCeti.Shimura.PureDatum.isCartanInvolutionAtI`: for a group with trivial center, conjugation
  by `x(i)` is a Cartan involution of the group itself.
* `TauCeti.Shimura.PureDatum.isCompact_stabilizer`: the stabilizers in `G(ℝ)` are then compact.
* `TauCeti.Shimura.PureDatum.instProperSMulPoint`: the real points then act properly on `X`.

## References

* J. S. Milne, *Introduction to Shimura varieties*, revision of 16 September 2017, Definition 5.5
  and Proposition 5.9, pp. 54–56.
-/

public section

open CategoryTheory

open scoped TauCeti.PointTopology

namespace TauCeti.Shimura.PureDatum

variable {D : PureDatum}

/-- **Axiom SV2 for a group with trivial center.** If `G` has trivial center, then conjugation by
`x(i)` is a Cartan involution of `G_ℝ`, for every `x ∈ X`. -/
theorem isCartanInvolutionAtI [IsIso D.toAdjoint] (x : D.Point) :
    DeligneTorus.IsCartanInvolutionAtI x.val := by
  have : IsIso D.G.obj.centerQuotientι :=
    FiniteTypeCommHopfAlgCat.isIso_centerQuotientι_iff.mpr (D.isIso_toAdjoint_iff.mp ‹_›)
  exact (DeligneTorus.IsCartanInvolutionAtI.iso_hom_comp_iff
    (e := (CommHopfAlgCat.baseChangeFunctor (k := ℚ) (K := ℝ)).mapIso
      (asIso D.G.obj.centerQuotientι))).mp (D.sv2 x)

/-- If `G` has trivial center, then the stabilizer in `G(ℝ)` of a point of `X` is compact. -/
theorem isCompact_stabilizer [IsIso D.toAdjoint] (x : D.Point) :
    IsCompact (MulAction.stabilizer
      (WithConv (CommHopfAlgCat.baseChange (K := ℝ) D.G.obj.obj →ₐ[ℝ] ℝ)) x :
        Set (WithConv (CommHopfAlgCat.baseChange (K := ℝ) D.G.obj.obj →ₐ[ℝ] ℝ))) := by
  rw [ShimuraData.ConjugacyClass.stabilizer_orbit_coe]
  exact (isCartanInvolutionAtI x).isCompact_stabilizer

/-- **The real points of a group with trivial center act properly on `X`.** This applies to every
adjoint datum. -/
instance instProperSMulPoint [IsIso D.toAdjoint] : ProperSMul
    (WithConv (CommHopfAlgCat.baseChange (K := ℝ) D.G.obj.obj →ₐ[ℝ] ℝ)) D.Point := by
  obtain ⟨x⟩ := (inferInstance : Nonempty D.Point)
  exact (isOpenQuotientMap_smul x).isQuotientMap.properSMul_of_isCompact_stabilizer
    (isCompact_stabilizer x)

end TauCeti.Shimura.PureDatum
