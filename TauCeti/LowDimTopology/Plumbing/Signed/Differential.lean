/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.LinearAlgebra.Finsupp.LSum
public import TauCeti.LowDimTopology.Plumbing.Cube.Face.Exponent
public import TauCeti.LowDimTopology.Plumbing.Cube.Orientation
public import TauCeti.LowDimTopology.Plumbing.Signed.Weighted

/-!
# The oriented lattice-homology differential over `R[U]`

This file constructs Némethi's oriented cubical differential of a plumbing lattice with
coefficients in `R[U]`, for an arbitrary commutative ring `R`; the case `R = ℤ` is lattice
homology over `ℤ[U]`. Order the vertices of the plumbing graph linearly. For a cube `(x, S)` and a
direction `v ∈ S` in position `i` of `S` listed in increasing order (counting from one), the
differential has the term

`(-1) ^ i (U ^ a_v (x, S \ v) - U ^ b_v (x + E_v, S \ v))`,

where `a_v` and `b_v` are the drops from the characteristic weight of the cube to the weights of
its lower and upper faces in direction `v`.

It is the oriented cubical boundary of
`TauCeti.LowDimTopology.Plumbing.Signed.Weighted` for the characteristic cube weight
(`PlumbingGraph.signedLatticeDifferential_eq_signedWeightedBoundary`). That weight is face
monotone, since the vertices of a face are vertices of the cube
(`PlumbingGraph.isFaceMonotone_plumbingCube_characteristicWeight`), so the differential squares to
zero over every coefficient ring (`PlumbingGraph.signedLatticeDifferential_comp_self`).

The construction is natural in the coefficient ring: a ring homomorphism `R →+* S`, applied to
all coefficients, intertwines the two differentials
(`PlumbingGraph.signedLatticeDifferential_mapRange`). In characteristic two the signs disappear,
and the differential over `𝔽₂[U]` is the unsigned one of
`TauCeti.LowDimTopology.Plumbing.Differential`.

The positions of directions and their sign rule are in
`TauCeti.LowDimTopology.Plumbing.Cube.Orientation`.

## Main definitions

* `TauCeti.PlumbingGraph.signedLatticeDifferentialOnGenerator`: the oriented weighted boundary of
  one cube.
* `TauCeti.PlumbingGraph.signedLatticeDifferential`: the `R[U]`-linear oriented lattice
  differential.

## Main results

* `TauCeti.PlumbingGraph.signedLatticeDifferential_single`: the differential on a basis cube.
* `TauCeti.PlumbingGraph.signedLatticeDifferential_eq_signedWeightedBoundary`: the differential is
  the oriented cubical boundary weighted by the characteristic cube weight.
* `TauCeti.PlumbingGraph.signedLatticeDifferential_comp_self`: the oriented lattice differential
  squares to zero.
* `TauCeti.PlumbingGraph.signedLatticeDifferential_mapRange`: naturality in the coefficient ring.

## References

The oriented cubical differential is that of A. Némethi,
[arXiv:0709.0841](https://arxiv.org/abs/0709.0841), Section 3, in its homological form over
`ℤ[U]`.
-/

public section

open Polynomial

namespace TauCeti

namespace PlumbingGraph

variable {V : Type*} [LinearOrder V] [Fintype V] (R : Type*) [CommRing R]

/-- The oriented lattice differential of one plumbing-cube generator over `R[U]`.

For every direction `v` of the cube, in position `i`, this is `(-1) ^ i` times the lower face
minus the upper face, each weighted by the drop in characteristic cube weight. -/
noncomputable def signedLatticeDifferentialOnGenerator
    (P : PlumbingGraph V) (k : P.characteristicVectors) (C : PlumbingCube V) :
    PlumbingCube V →₀ R[X] :=
  C.directions.attach.sum fun v =>
    (-1 : R[X]) ^ C.directionIndex v •
      (Finsupp.single (C.lowerFace v v.property)
          (X ^ PlumbingCube.characteristicLowerFaceExponent P k C v) -
        Finsupp.single (C.upperFace v v.property)
          (X ^ PlumbingCube.characteristicUpperFaceExponent P k C v.property))

/-- The defining oriented face-sum formula for the generator differential. -/
theorem signedLatticeDifferentialOnGenerator_def
    (P : PlumbingGraph V) (k : P.characteristicVectors) (C : PlumbingCube V) :
    P.signedLatticeDifferentialOnGenerator R k C =
      C.directions.attach.sum fun v =>
        (-1 : R[X]) ^ C.directionIndex v •
          (Finsupp.single (C.lowerFace v v.property)
              (X ^ PlumbingCube.characteristicLowerFaceExponent P k C v) -
            Finsupp.single (C.upperFace v v.property)
              (X ^ PlumbingCube.characteristicUpperFaceExponent P k C v.property)) :=
  by rw [signedLatticeDifferentialOnGenerator]

/-- The `R[U]`-linear oriented lattice differential on plumbing chains with coefficients in
`R[U]`. -/
noncomputable def signedLatticeDifferential
    (P : PlumbingGraph V) (k : P.characteristicVectors) :
    (PlumbingCube V →₀ R[X]) →ₗ[R[X]] PlumbingCube V →₀ R[X] :=
  Finsupp.linearCombination R[X] (P.signedLatticeDifferentialOnGenerator R k)

/-- The oriented lattice differential sends a single cube with coefficient `a` to `a` times its
oriented weighted sum of codimension-one faces. -/
@[simp]
theorem signedLatticeDifferential_single
    (P : PlumbingGraph V) (k : P.characteristicVectors) (C : PlumbingCube V) (a : R[X]) :
    P.signedLatticeDifferential R k (Finsupp.single C a) =
      a • P.signedLatticeDifferentialOnGenerator R k C := by
  rw [signedLatticeDifferential, Finsupp.linearCombination_single]

/-- The oriented lattice differential is the finite linear combination of its values on the
generators in the support of a chain. -/
theorem signedLatticeDifferential_apply
    (P : PlumbingGraph V) (k : P.characteristicVectors) (c : PlumbingCube V →₀ R[X]) :
    P.signedLatticeDifferential R k c =
      c.sum fun C a => a • P.signedLatticeDifferentialOnGenerator R k C := by
  rw [signedLatticeDifferential, Finsupp.linearCombination_apply]

/-! ### The characteristic cube weight -/

/-- The characteristic cube weight is face monotone: a face has at most the weight of the cube,
since its vertices are vertices of the cube. -/
theorem isFaceMonotone_plumbingCube_characteristicWeight (P : PlumbingGraph V)
    (k : P.characteristicVectors) :
    PlumbingCube.IsFaceMonotone (PlumbingCube.characteristicWeight P k) :=
  (PlumbingCube.isFaceMonotone_iff _).2 fun C _ hv =>
    ⟨PlumbingCube.characteristicWeight_lowerFace_le P k C hv,
      PlumbingCube.characteristicWeight_upperFace_le P k C hv⟩

/-- The oriented lattice boundary of a cube is its oriented cubical boundary weighted by the
characteristic cube weight. -/
theorem signedLatticeDifferentialOnGenerator_eq_signedWeightedBoundaryOnGenerator
    (P : PlumbingGraph V) (k : P.characteristicVectors) (C : PlumbingCube V) :
    P.signedLatticeDifferentialOnGenerator R k C =
      PlumbingCube.signedWeightedBoundaryOnGenerator R
        (PlumbingCube.characteristicWeight P k) C := by
  rw [signedLatticeDifferentialOnGenerator_def,
    PlumbingCube.signedWeightedBoundaryOnGenerator_def]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← PlumbingCube.characteristicLowerFaceExponent_natCast_lowerFace P k C v.property,
    ← PlumbingCube.characteristicUpperFaceExponent_natCast P k C v.property,
    Int.toNat_natCast, Int.toNat_natCast]

/-- The oriented lattice differential is the oriented cubical boundary weighted by the
characteristic cube weight. -/
theorem signedLatticeDifferential_eq_signedWeightedBoundary
    (P : PlumbingGraph V) (k : P.characteristicVectors) :
    P.signedLatticeDifferential R k =
      PlumbingCube.signedWeightedBoundary R (PlumbingCube.characteristicWeight P k) := by
  refine Finsupp.lhom_ext' fun C => LinearMap.ext_ring ?_
  simp [signedLatticeDifferentialOnGenerator_eq_signedWeightedBoundaryOnGenerator]

/-- The oriented differential of the weighted boundary of a single plumbing cube vanishes. -/
@[simp]
theorem signedLatticeDifferential_signedLatticeDifferentialOnGenerator_eq_zero
    (P : PlumbingGraph V) (k : P.characteristicVectors) (C : PlumbingCube V) :
    P.signedLatticeDifferential R k (P.signedLatticeDifferentialOnGenerator R k C) = 0 := by
  rw [signedLatticeDifferential_eq_signedWeightedBoundary,
    signedLatticeDifferentialOnGenerator_eq_signedWeightedBoundaryOnGenerator,
    PlumbingCube.signedWeightedBoundary_signedWeightedBoundaryOnGenerator_eq_zero
      (P.isFaceMonotone_plumbingCube_characteristicWeight k)]

/-- The oriented lattice differential squares to zero. -/
theorem signedLatticeDifferential_comp_self
    (P : PlumbingGraph V) (k : P.characteristicVectors) :
    (P.signedLatticeDifferential R k).comp (P.signedLatticeDifferential R k) = 0 := by
  rw [signedLatticeDifferential_eq_signedWeightedBoundary]
  exact PlumbingCube.signedWeightedBoundary_comp_self
    (P.isFaceMonotone_plumbingCube_characteristicWeight k)

/-! ### Change of coefficients -/

section ChangeOfCoefficients

variable {R} {S : Type*} [CommRing S] (f : R →+* S)

/-- Applying a ring homomorphism to the coefficients of the oriented boundary of a cube gives its
oriented boundary over the target ring. -/
@[simp]
theorem mapRange_signedLatticeDifferentialOnGenerator
    (P : PlumbingGraph V) (k : P.characteristicVectors) (C : PlumbingCube V) :
    Finsupp.mapRange (Polynomial.map f) (Polynomial.map_zero f)
        (P.signedLatticeDifferentialOnGenerator R k C) =
      P.signedLatticeDifferentialOnGenerator S k C := by
  classical
  refine Finsupp.ext fun D => ?_
  simp only [Finsupp.mapRange_apply, signedLatticeDifferentialOnGenerator_def,
    Finsupp.finsetSum_apply, Polynomial.map_sum, Finsupp.smul_apply, Finsupp.sub_apply,
    smul_eq_mul, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_neg,
    Polynomial.map_one, Finsupp.single_apply, apply_ite (Polynomial.map f), Polynomial.map_X,
    Polynomial.map_zero]

/-- Applying a ring homomorphism to all coefficients intertwines the oriented lattice
differentials over the two coefficient rings. In particular the oriented complex over `ℤ[U]`
reduces modulo two to the oriented complex over `𝔽₂[U]`. -/
@[simp]
theorem signedLatticeDifferential_mapRange
    (P : PlumbingGraph V) (k : P.characteristicVectors) (c : PlumbingCube V →₀ R[X]) :
    P.signedLatticeDifferential S k
        (Finsupp.mapRange (Polynomial.map f) (Polynomial.map_zero f) c) =
      Finsupp.mapRange (Polynomial.map f) (Polynomial.map_zero f)
        (P.signedLatticeDifferential R k c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd =>
    rw [Finsupp.mapRange_add (fun _ _ => Polynomial.map_add f), map_add, hc, hd, map_add,
      Finsupp.mapRange_add (fun _ _ => Polynomial.map_add f)]
  | single C a =>
    rw [Finsupp.mapRange_single, signedLatticeDifferential_single,
      signedLatticeDifferential_single, Finsupp.mapRange_smul' a (Polynomial.map f a) _
        (fun x => Polynomial.map_mul f), mapRange_signedLatticeDifferentialOnGenerator]

end ChangeOfCoefficients

end PlumbingGraph

end TauCeti
