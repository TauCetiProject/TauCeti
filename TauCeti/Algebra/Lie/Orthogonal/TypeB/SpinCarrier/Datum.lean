/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Datum
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Torus.Basic
public import TauCeti.Algebra.Lie.Orthogonal.TypeB.SpinCarrier.Pinned
import TauCeti.RepresentationTheory.Spin.Polarization.Faithful

/-!
# The full spin Chevalley datum of type `Bₙ₊₁`

For a valid type `Bₙ₊₁`, the pinned rational Lie algebra acts on the spin module
`ExteriorAlgebra ℚ W` of the split odd polarization through
`TauCeti.TypeBSpinCarrier.pinnedRep`. The exterior coordinate lattice
`TauCeti.TypeBSpinCarrier.lattice n` is stable under its Kostant form, its basis
`TauCeti.TypeBSpinCarrier.latticeBasis n` consists of weight vectors, and their weights
`TauCeti.TypeBSpinCarrier.basisWeight n`, the vectors `(±1/2, …, ±1/2)` written in
fundamental-weight coordinates, span the whole lattice `Fin (n + 1) → ℤ`.

This file proves that the action is faithful and assembles these data into a Chevalley datum
`TauCeti.TypeBSpinCarrier.chevalleyDatum n ht` of type `Bₙ₊₁`. The spin weights span every
fundamental weight, so the weight lattice of the datum is the full weight lattice, and the chosen
basis of that lattice is the basis of fundamental weights. Hence the torus parameters, the
coordinate weights and the coordinate roots of the datum are the fundamental-weight coordinates
used by `TauCeti.TypeBSpinCarrier.weightTorus` and by
`TauCeti.DynkinType.simplyConnectedRootDatum`, with no change of basis.

Nothing here compares the group scheme of this datum with that of another datum of the same
type; the file only records the datum and the rewriting equations for its fields.

## Main definitions

* `TauCeti.TypeBSpinCarrier.chevalleyDatum`: the Chevalley datum of type `Bₙ₊₁` on the spin
  module, with the exterior coordinate lattice and fundamental-weight coordinates.

## Main results

* `TauCeti.TypeBSpinCarrier.pinnedRep_ι_injective`: the pinned spin action is faithful on the
  rational Lie algebra of type `Bₙ₊₁`.
* `TauCeti.TypeBSpinCarrier.chevalleyDatum_weightLattice`: the datum has the full weight lattice.
* `TauCeti.TypeBSpinCarrier.chevalleyDatum_coordinateWeight`,
  `TauCeti.TypeBSpinCarrier.chevalleyDatum_fullWeightTorusRestriction` and
  `TauCeti.TypeBSpinCarrier.chevalleyDatum_coordinateRoot`: weights, torus parameters and roots
  are read in fundamental-weight coordinates.

## References

* C. Chevalley, *The Algebraic Theory of Spinors*, Chapter II.
* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4–6*, Plate II.
* R. Steinberg, *Lectures on Chevalley Groups*, Chapters 2 and 3.
* J. C. Jantzen, *Representations of Algebraic Groups*, II.1.

The datum assembly follows `TauCeti.Algebra.Lie.Orthogonal.TypeD.SpinCarrier.Datum`.
-/

public section

namespace TauCeti.TypeBSpinCarrier

open TauCeti.UniversalEnvelopingAlgebra

universe v

noncomputable section

variable (n : ℕ) (ht : (DynkinType.B (n + 1)).Valid)

/-! ## Faithfulness of the pinned spin action -/

/-- **The pinned spin action of type `Bₙ₊₁` is faithful on the rational Lie algebra**: it is the
faithful spin representation of the split odd orthogonal Lie algebra, read through the
isomorphism `TauCeti.typeBPinnedLieEquiv`. -/
theorem pinnedRep_ι_injective :
    Function.Injective fun x : (DynkinType.B (n + 1)).lieAlgebra ht =>
      pinnedRep n ht (_root_.UniversalEnvelopingAlgebra.ι ℚ x) := by
  intro x y hxy
  apply (typeBPinnedLieEquiv n ht).injective
  apply (polarization n).typeBSpinLieRep_injective (polarizationBasis n) (remainderOne n)
    (TauCeti.splitOddForm_remainderOne ℚ (n + 1))
  simpa only [_root_.UniversalEnvelopingAlgebra.ι_apply, pinnedRep_ι',
    SpinPolarizationData.typeBSpinRep_ι,
    SpinPolarizationData.typeBSpinLieRep_apply, LieEquiv.coe_toLieHom] using hxy

/-! ## The full-weight Chevalley datum -/

/-- **The full spin Chevalley datum of type `Bₙ₊₁`**: the pinned spin action on the exterior
algebra of the split odd polarization, the exterior coordinate lattice with its basis
`TauCeti.TypeBSpinCarrier.latticeBasis n`, the spin weights
`TauCeti.TypeBSpinCarrier.basisWeight n`, and the fundamental weights as the basis of its weight
lattice. -/
-- The carrier, lattice and dimension are exposed so that dependent equations on representations,
-- basis vectors and matrix-valued points match `TauCeti.TypeBSpinCarrier` directly.
@[expose] def chevalleyDatum : (DynkinType.B (n + 1)).ChevalleyDatum ht where
  carrier := ExteriorAlgebra ℚ (polarization n).W
  representation := pinnedRep n ht
  injective_representation_ι := pinnedRep_ι_injective n ht
  lattice := (lattice n).toAddSubgroup
  representation_mem_lattice := pinnedRep_kostantForm_mem_lattice n ht
  span_lattice_eq_top := by
    simpa only [Submodule.coe_toAddSubgroup] using
      TauCeti.ExteriorAlgebra.span_integralLattice_eq_top (polarizationBasis n)
  dim := dimension n
  basis := latticeBasis n
  weight := basisWeight n
  isCartanWeightVector_basis := isCartanWeightVector_pinnedRep_latticeBasis n ht
  weightLatticeBasis := (Pi.basisFun ℤ (Fin (DynkinType.B (n + 1)).rank)).map
    (LinearEquiv.ofTop _ (span_range_basisWeight_eq_top n)).symm

/-- The full spin datum of type `Bₙ₊₁` has dimension `TauCeti.TypeBSpinCarrier.dimension n`, the
number of sign sets. -/
theorem chevalleyDatum_dim : (chevalleyDatum n ht).dim = dimension n :=
  (rfl)

/-- The representation of the datum is `TauCeti.TypeBSpinCarrier.pinnedRep`. -/
@[simp]
theorem chevalleyDatum_representation :
    (chevalleyDatum n ht).representation = pinnedRep n ht :=
  (rfl)

/-- The datum acts through `TauCeti.TypeBSpinCarrier.pinnedRep` on enveloping algebra elements. -/
-- Rewrite before simplifying the argument, since the generator equations are keyed on `ι`.
@[simp↓]
theorem chevalleyDatum_representation_apply
    (u : _root_.UniversalEnvelopingAlgebra ℚ ((DynkinType.B (n + 1)).lieAlgebra ht)) :
    (chevalleyDatum n ht).representation u = pinnedRep n ht u :=
  DFunLike.congr_fun (chevalleyDatum_representation n ht) u

/-- The admissible lattice of the datum is the exterior coordinate lattice. -/
@[simp]
theorem chevalleyDatum_lattice : (chevalleyDatum n ht).lattice = (lattice n).toAddSubgroup :=
  (rfl)

/-- The weight basis of the datum is `TauCeti.TypeBSpinCarrier.latticeBasis n`. -/
@[simp]
theorem chevalleyDatum_basis : (chevalleyDatum n ht).basis = latticeBasis n :=
  (rfl)

/-- Each basis vector of the datum is the exterior basis vector of its sign set. -/
@[simp↓]
theorem coe_chevalleyDatum_basis (a : Fin (dimension n)) :
    ((chevalleyDatum n ht).basis a : (chevalleyDatum n ht).carrier) =
      (polarizationBasis n).ExteriorAlgebra (signSet n a) :=
  coe_latticeBasis n a

/-- The basis weights of the datum are the spin weights `TauCeti.TypeBSpinCarrier.basisWeight n`. -/
@[simp]
theorem chevalleyDatum_weight : (chevalleyDatum n ht).weight = basisWeight n :=
  (rfl)

/-- **The full spin datum of type `Bₙ₊₁` has the full weight lattice**: the spin weights span
every fundamental weight. -/
@[simp]
theorem chevalleyDatum_weightLattice : (chevalleyDatum n ht).weightLattice = ⊤ :=
  (chevalleyDatum n ht).weightLattice_def.trans (span_range_basisWeight_eq_top n)

/-- The chosen weight-lattice basis of the datum is transported from `Pi.basisFun`. -/
theorem chevalleyDatum_weightLatticeBasis :
    (chevalleyDatum n ht).weightLatticeBasis =
      (Pi.basisFun ℤ (Fin (DynkinType.B (n + 1)).rank)).map
        (LinearEquiv.ofTop _ (chevalleyDatum_weightLattice n ht)).symm :=
  (rfl)

/-- The chosen weight-lattice basis of the datum is the standard basis of fundamental weights. -/
@[simp↓]
theorem coe_chevalleyDatum_weightLatticeBasis (i : Fin (DynkinType.B (n + 1)).rank) :
    ((chevalleyDatum n ht).weightLatticeBasis i : Fin (DynkinType.B (n + 1)).rank → ℤ) =
      Pi.single i 1 := by
  simp only [chevalleyDatum_weightLatticeBasis, Module.Basis.map_apply,
    LinearEquiv.coe_ofTop_symm_apply, Pi.basisFun_apply]

/-- The coordinate weights of the datum are the spin weights, without a change of basis. -/
@[simp]
theorem chevalleyDatum_coordinateWeight :
    (chevalleyDatum n ht).coordinateWeight = basisWeight n :=
  (chevalleyDatum n ht).coordinateWeight_eq_of_coe_weightLatticeBasis
    (coe_chevalleyDatum_weightLatticeBasis n ht)

/-- Restriction from the full weight lattice is the identity on torus parameters of the
datum. -/
@[simp↓]
theorem chevalleyDatum_fullWeightTorusRestriction {A : Type v} [CommRing A]
    (s : Fin (DynkinType.B (n + 1)).rank → Aˣ) :
    (chevalleyDatum n ht).fullWeightTorusRestriction A s = s :=
  (chevalleyDatum n ht).fullWeightTorusRestriction_eq_of_coe_weightLatticeBasis A
    (coe_chevalleyDatum_weightLatticeBasis n ht) s

/-- The coordinate roots of the datum are the roots of the simply connected root datum of type
`Bₙ₊₁` in fundamental-weight coordinates. -/
@[simp]
theorem chevalleyDatum_coordinateRoot (γ : Fin (DynkinType.B (n + 1)).numRoots) :
    (chevalleyDatum n ht).coordinateRoot γ =
      ((DynkinType.B (n + 1)).simplyConnectedRootDatum ht).root γ :=
  (chevalleyDatum n ht).coordinateRoot_eq_of_coe_weightLatticeBasis
    (coe_chevalleyDatum_weightLatticeBasis n ht) γ

end

end TauCeti.TypeBSpinCarrier
