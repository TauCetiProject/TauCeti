/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.LinearAlgebra.Finsupp.LSum
public import TauCeti.LowDimTopology.Plumbing.Cube.Orientation

/-!
# The oriented cubical boundary weighted by a cube weight

Every lattice-homology model of a plumbing graph has the same shape: the free `R[U]`-module on the
cubes `(x, S)` of the lattice `V → ℤ`, with the oriented cubical boundary in which the face of a
cube `C` in a direction `v`, in position `i` of the directions of `C` listed in increasing order,
has the coefficient

`(-1) ^ i (U ^ (w C - w (x, S \ v)) (x, S \ v) - U ^ (w C - w (x + E_v, S \ v)) (x + E_v, S \ v))`.

The models differ only in the cube weight `w`. This file constructs the boundary for an arbitrary
weight `w : PlumbingCube V → ℤ` (`TauCeti.PlumbingCube.signedWeightedBoundary`), over an arbitrary
commutative ring `R`, and shows that it squares to zero as soon as `w` is *face monotone*: the
weight of a face is at most the weight of the cube (`TauCeti.PlumbingCube.IsFaceMonotone`), so that
all exponents are natural numbers.

The proof is the usual one. Applying the boundary twice produces, for every ordered pair `(v, w)`
of distinct directions, the four codimension-two faces of the square they span. Along either path
to a corner `G` the exponents add up to `w C - w G`, because the weight drops telescope, so the
pairs `(v, w)` and `(w, v)` reach the same four faces with the same powers of `U`; they do so with
opposite signs, since removing the smaller of two directions first lowers the position of the
larger one by one (`PlumbingCube.neg_one_pow_directionIndex_add_eraseDirection_eq_neg`). So the
terms cancel in pairs.

The boundary changes sign under the involution multiplying a cube of dimension `q` by `(-1) ^ q`
(`TauCeti.PlumbingCube.dimensionSign`), since every face of a cube has one dimension less. So the
sign convention `(-1) ^ i`, with `i` counted from one, and the convention `(-1) ^ (i - 1)` give
isomorphic complexes (`TauCeti.PlumbingCube.signedWeightedBoundary_comp_dimensionSign`).

## Main definitions

* `TauCeti.PlumbingCube.IsFaceMonotone`: the weight of every codimension-one face is at most the
  weight of the cube.
* `TauCeti.PlumbingCube.signedWeightedBoundaryOnGenerator`: the oriented weighted boundary of one
  cube.
* `TauCeti.PlumbingCube.signedWeightedBoundary`: the `R[U]`-linear oriented weighted boundary.
* `TauCeti.PlumbingCube.dimensionSign`: multiplication of the cubes of dimension `q` by `(-1) ^ q`.

## Main results

* `TauCeti.PlumbingCube.signedWeightedBoundary_comp_self`: for a face-monotone weight the boundary
  squares to zero.
* `TauCeti.PlumbingCube.signedWeightedBoundary_comp_dimensionSign`: the boundary anticommutes with
  `dimensionSign`.
* `TauCeti.PlumbingCube.finite_setOf_signedWeightedBoundaryOnGenerator_apply_ne_zero`: for finitely
  many directions a cube is a face of finitely many cubes.
* `TauCeti.PlumbingCube.signedWeightedBoundaryOnGenerator_apply_eq_sum`: the coefficient of a cube
  in the boundary of another, as a sum over the directions, from the two cofaces in each direction.
* `TauCeti.PlumbingCube.IsFaceMonotone.le_of_coface`: a cube weighs at most each of its cofaces,
  for a face-monotone weight.
* `TauCeti.PlumbingCube.exists_of_coeff_signedWeightedBoundaryOnGenerator_ne_zero` and
  `TauCeti.PlumbingCube.isUnit_coeff_signedWeightedBoundaryOnGenerator`: only the cofaces of a cube
  have it in their boundary, each with a single power of `U`, and with a unit as constant
  coefficient when the coface has the same weight.
* `TauCeti.PlumbingCube.signedWeightedBoundary_mapRange`: naturality in the coefficient ring.

## References

The oriented cubical boundary is that of A. Némethi,
[arXiv:0709.0841](https://arxiv.org/abs/0709.0841), Section 3, in its homological form.
-/

public section

open Polynomial

namespace TauCeti

namespace PlumbingCube

section FaceMonotone

variable {V : Type*} [DecidableEq V]

/-- A cube weight is face monotone when the weight of each codimension-one face of a cube, lower
or upper, is at most the weight of the cube. The drops in weight are then natural numbers, the
exponents of `U` in the weighted cubical boundary. -/
def IsFaceMonotone (w : PlumbingCube V → ℤ) : Prop :=
  ∀ (C : PlumbingCube V) (v : V) (hv : v ∈ C.directions),
    w (C.lowerFace v hv) ≤ w C ∧ w (C.upperFace v hv) ≤ w C

/-- A weight is face monotone when both codimension-one faces of every cube weigh at most the
cube. -/
theorem isFaceMonotone_iff (w : PlumbingCube V → ℤ) :
    IsFaceMonotone w ↔ ∀ (C : PlumbingCube V) (v : V) (hv : v ∈ C.directions),
      w (C.lowerFace v hv) ≤ w C ∧ w (C.upperFace v hv) ≤ w C :=
  Iff.rfl

/-- For a face-monotone weight, a cube `D = (y, T)` weighs at most each of its two cofaces
`(y, T ∪ {u})` and `(y - E_u, T ∪ {u})` in a direction `u ∉ T`. -/
theorem IsFaceMonotone.le_of_coface {w : PlumbingCube V → ℤ} (hw : IsFaceMonotone w)
    {C D : PlumbingCube V} {u : V} (hu : u ∉ D.directions)
    (h : C = ⟨D.base, insert u D.directions⟩ ∨
      C = ⟨D.base - Pi.single u 1, insert u D.directions⟩) :
    w D ≤ w C := by
  rcases h with rfl | rfl
  · have h := (hw ⟨D.base, _⟩ u (Finset.mem_insert_self u D.directions)).1
    rwa [lowerFace_mk, Finset.erase_insert hu] at h
  · have h := (hw ⟨D.base - Pi.single u 1, _⟩ u (Finset.mem_insert_self u D.directions)).2
    rwa [upperFace_mk, Finset.erase_insert hu, sub_add_cancel] at h

end FaceMonotone

variable {V : Type*} [LinearOrder V] (R : Type*) [CommRing R]

/-- The oriented weighted boundary of one plumbing cube over `R[U]`: for every direction `v` of the
cube, in position `i`, the term `(-1) ^ i` times the lower face minus the upper face, each with the
power of `U` given by the drop in weight. -/
noncomputable def signedWeightedBoundaryOnGenerator (w : PlumbingCube V → ℤ)
    (C : PlumbingCube V) : PlumbingCube V →₀ R[X] :=
  C.directions.attach.sum fun v =>
    (-1 : R[X]) ^ C.directionIndex v •
      (Finsupp.single (C.lowerFace v v.property)
          (X ^ (w C - w (C.lowerFace v v.property)).toNat) -
        Finsupp.single (C.upperFace v v.property)
          (X ^ (w C - w (C.upperFace v v.property)).toNat))

/-- The defining oriented face-sum formula for the weighted boundary of a cube. -/
theorem signedWeightedBoundaryOnGenerator_def (w : PlumbingCube V → ℤ) (C : PlumbingCube V) :
    signedWeightedBoundaryOnGenerator R w C =
      C.directions.attach.sum fun v =>
        (-1 : R[X]) ^ C.directionIndex v •
          (Finsupp.single (C.lowerFace v v.property)
              (X ^ (w C - w (C.lowerFace v v.property)).toNat) -
            Finsupp.single (C.upperFace v v.property)
              (X ^ (w C - w (C.upperFace v v.property)).toNat)) :=
  (rfl)

/-- The oriented weighted boundary of a cube as a sum over its directions, with the lower face
`(x, S \ v)` and the upper face `(x + E_v, S \ v)` in each direction `v` written out. -/
theorem signedWeightedBoundaryOnGenerator_eq_sum (w : PlumbingCube V → ℤ) (C : PlumbingCube V) :
    signedWeightedBoundaryOnGenerator R w C =
      ∑ v ∈ C.directions, (-1 : R[X]) ^ C.directionIndex v •
        (Finsupp.single ⟨C.base, C.directions.erase v⟩
            (X ^ (w C - w ⟨C.base, C.directions.erase v⟩).toNat) -
          Finsupp.single ⟨C.base + Pi.single v 1, C.directions.erase v⟩
            (X ^ (w C - w ⟨C.base + Pi.single v 1, C.directions.erase v⟩).toNat)) := by
  rw [signedWeightedBoundaryOnGenerator_def]
  refine Eq.trans ?_ (Finset.sum_attach C.directions _)
  refine Finset.sum_congr rfl fun ⟨v, hv⟩ _ => ?_
  have hl : C.lowerFace v hv = ⟨C.base, C.directions.erase v⟩ := by ext1 <;> simp
  have hu : C.upperFace v hv = ⟨C.base + Pi.single v 1, C.directions.erase v⟩ := by
    ext1 <;> simp
  rw [hl, hu]

/-- The `R[U]`-linear oriented weighted boundary on the plumbing chains with coefficients in
`R[U]`. -/
noncomputable def signedWeightedBoundary (w : PlumbingCube V → ℤ) :
    (PlumbingCube V →₀ R[X]) →ₗ[R[X]] PlumbingCube V →₀ R[X] :=
  Finsupp.linearCombination R[X] (signedWeightedBoundaryOnGenerator R w)

/-- The weighted boundary sends a single cube with coefficient `a` to `a` times its oriented
weighted sum of codimension-one faces. -/
@[simp]
theorem signedWeightedBoundary_single (w : PlumbingCube V → ℤ) (C : PlumbingCube V) (a : R[X]) :
    signedWeightedBoundary R w (Finsupp.single C a) =
      a • signedWeightedBoundaryOnGenerator R w C := by
  rw [signedWeightedBoundary, Finsupp.linearCombination_single]

/-- The oriented weighted boundary is the linear combination of the boundaries of the cubes. -/
theorem signedWeightedBoundary_eq_linearCombination (w : PlumbingCube V → ℤ) :
    signedWeightedBoundary R w =
      Finsupp.linearCombination R[X] (signedWeightedBoundaryOnGenerator R w) := by
  rw [signedWeightedBoundary]

/-! ### Cancellation around codimension-two faces -/

/-- Reindex the directions of a lower face by the ambient directions other than the removed
one. -/
private def lowerFaceDirectionEquiv (C : PlumbingCube V) (v : V)
    (hv : v ∈ C.directions) :
    (C.lowerFace v hv).directions ≃ C.directions.erase v where
  toFun w := ⟨w, by simpa using w.property⟩
  invFun w := ⟨w, by simp⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Reindex the directions of an upper face by the ambient directions other than the removed
one. -/
private def upperFaceDirectionEquiv (C : PlumbingCube V) (v : V)
    (hv : v ∈ C.directions) :
    (C.upperFace v hv).directions ≃ C.directions.erase v where
  toFun w := ⟨w, by simpa using w.property⟩
  invFun w := ⟨w, by simp⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Identify a direction followed by a remaining direction with an ordered pair of distinct
ambient directions. -/
private def directionPairEquiv (C : PlumbingCube V) :
    (Σ v : C.directions, C.directions.erase v) ≃ C.directions.offDiag where
  toFun p :=
    ⟨(p.1, p.2), Finset.mem_offDiag.mpr
      ⟨p.1.property, Finset.mem_of_mem_erase p.2.property,
        (Finset.ne_of_mem_erase p.2.property).symm⟩⟩
  invFun p :=
    ⟨⟨p.val.1, (Finset.mem_offDiag.mp p.property).1⟩,
      ⟨p.val.2, Finset.mem_erase_of_ne_of_mem
        (Finset.mem_offDiag.mp p.property).2.2.symm
        (Finset.mem_offDiag.mp p.property).2.1⟩⟩
  left_inv p := by
    obtain ⟨⟨v, hv⟩, ⟨w, hw⟩⟩ := p
    rfl
  right_inv p := by
    obtain ⟨⟨v, w⟩, hp⟩ := p
    rfl

/-- The four terms obtained by taking two faces in the ordered pair of distinct directions
recorded by `p`, before the sign of the pair: lower-lower and upper-upper with sign `+`, the two
mixed corners with sign `-`. Each corner carries the sum of the two drops in weight along the
path. -/
private noncomputable def twoDirectionFaces (w : PlumbingCube V → ℤ) (C : PlumbingCube V)
    (p : {p // p ∈ C.directions.offDiag}) : PlumbingCube V →₀ R[X] :=
  let hp := Finset.mem_offDiag.mp p.property
  let L := C.lowerFace p.val.1 hp.1
  let U := C.upperFace p.val.1 hp.1
  let hL := mem_lowerFace_directions hp.1 hp.2.1 hp.2.2
  let hU := mem_upperFace_directions hp.1 hp.2.1 hp.2.2
  Finsupp.single (L.lowerFace p.val.2 hL)
      (X ^ ((w C - w L).toNat + (w L - w (L.lowerFace p.val.2 hL)).toNat)) -
    Finsupp.single (L.upperFace p.val.2 hL)
      (X ^ ((w C - w L).toNat + (w L - w (L.upperFace p.val.2 hL)).toNat)) -
    Finsupp.single (U.lowerFace p.val.2 hU)
      (X ^ ((w C - w U).toNat + (w U - w (U.lowerFace p.val.2 hU)).toNat)) +
    Finsupp.single (U.upperFace p.val.2 hU)
      (X ^ ((w C - w U).toNat + (w U - w (U.upperFace p.val.2 hU)).toNat))

/-- For a face-monotone weight, each corner of `twoDirectionFaces` carries the total drop in
weight from the cube. -/
private theorem twoDirectionFaces_eq {w : PlumbingCube V → ℤ} (hw : IsFaceMonotone w)
    (C : PlumbingCube V) (p : {p // p ∈ C.directions.offDiag}) :
    twoDirectionFaces R w C p =
      let hp := Finset.mem_offDiag.mp p.property
      let L := C.lowerFace p.val.1 hp.1
      let U := C.upperFace p.val.1 hp.1
      let hL := mem_lowerFace_directions hp.1 hp.2.1 hp.2.2
      let hU := mem_upperFace_directions hp.1 hp.2.1 hp.2.2
      Finsupp.single (L.lowerFace p.val.2 hL) (X ^ (w C - w (L.lowerFace p.val.2 hL)).toNat) -
        Finsupp.single (L.upperFace p.val.2 hL) (X ^ (w C - w (L.upperFace p.val.2 hL)).toNat) -
        Finsupp.single (U.lowerFace p.val.2 hU) (X ^ (w C - w (U.lowerFace p.val.2 hU)).toNat) +
        Finsupp.single (U.upperFace p.val.2 hU) (X ^ (w C - w (U.upperFace p.val.2 hU)).toNat) := by
  have hp := Finset.mem_offDiag.mp p.property
  have hL := mem_lowerFace_directions hp.1 hp.2.1 hp.2.2
  have hU := mem_upperFace_directions hp.1 hp.2.1 hp.2.2
  -- Along a path of two face steps the drops in a monotone weight add up to the total drop.
  have toNat_sub_add_toNat_sub {a b c : ℤ} (hab : b ≤ a) (hbc : c ≤ b) :
      (a - b).toNat + (b - c).toNat = (a - c).toNat := by
    omega
  simp only [twoDirectionFaces,
    toNat_sub_add_toNat_sub (hw C _ hp.1).1 (hw _ _ hL).1,
    toNat_sub_add_toNat_sub (hw C _ hp.1).1 (hw _ _ hL).2,
    toNat_sub_add_toNat_sub (hw C _ hp.1).2 (hw _ _ hU).1,
    toNat_sub_add_toNat_sub (hw C _ hp.1).2 (hw _ _ hU).2]

/-- The sign of an ordered pair of distinct directions: the product of the position signs of
the first direction in the cube and of the second one in the face. -/
private def directionPairSign (C : PlumbingCube V) (p : {p // p ∈ C.directions.offDiag}) :
    ℕ :=
  C.directionIndex p.val.1 + (C.eraseDirection p.val.1).directionIndex p.val.2

/-- Reversing an ordered off-diagonal pair of cube directions. -/
private def swapOffDiag (C : PlumbingCube V)
    (p : {p // p ∈ C.directions.offDiag}) :
    {p // p ∈ C.directions.offDiag} :=
  ⟨p.val.swap, by
    have hp := Finset.mem_offDiag.mp p.property
    exact Finset.mem_offDiag.mpr ⟨hp.2.1, hp.1, hp.2.2.symm⟩⟩

/-- Reversing the two directions leaves the four corners and their `U`-exponents unchanged. The
lower-lower and upper-upper terms match their counterparts, while the two mixed terms are
exchanged. -/
private theorem twoDirectionFaces_swap {w : PlumbingCube V → ℤ} (hw : IsFaceMonotone w)
    (C : PlumbingCube V) (p : {p // p ∈ C.directions.offDiag}) :
    twoDirectionFaces R w C (swapOffDiag C p) = twoDirectionFaces R w C p := by
  rw [twoDirectionFaces_eq R hw, twoDirectionFaces_eq R hw]
  obtain ⟨⟨v, u⟩, hp⟩ := p
  rw [Finset.mem_offDiag] at hp
  obtain ⟨hv, hu, hvu⟩ := hp
  simp only [swapOffDiag, Prod.swap_prod_mk]
  rw [C.lowerFace_lowerFace_comm hu hv hvu.symm, C.upperFace_upperFace_comm hu hv hvu.symm,
    C.lowerFace_upperFace_comm hu hv hvu.symm, ← C.lowerFace_upperFace_comm hv hu hvu]
  abel

omit [CommRing R] in
/-- Reversing the two directions reverses the sign of the pair. -/
private theorem neg_one_pow_directionPairSign_swap [CommRing R] (C : PlumbingCube V)
    (p : {p // p ∈ C.directions.offDiag}) :
    (-1 : R[X]) ^ directionPairSign C (swapOffDiag C p) =
      -(-1 : R[X]) ^ directionPairSign C p := by
  obtain ⟨⟨v, u⟩, hp⟩ := p
  rw [Finset.mem_offDiag] at hp
  obtain ⟨hv, hu, hvu⟩ := hp
  simp only [directionPairSign, swapOffDiag, Prod.swap_prod_mk]
  exact C.neg_one_pow_directionIndex_add_eraseDirection_eq_neg R[X] hu hv hvu.symm

/-- The signed contributions over ordered pairs of distinct directions cancel: pair `(v, u)`
with `(u, v)`. -/
private theorem sum_twoDirectionFaces_eq_zero {w : PlumbingCube V → ℤ} (hw : IsFaceMonotone w)
    (C : PlumbingCube V) :
    C.directions.offDiag.attach.sum
        (fun p => (-1 : R[X]) ^ directionPairSign C p • twoDirectionFaces R w C p) = 0 := by
  apply Finset.sum_involution (fun p _ => swapOffDiag C p)
  · intro p _
    rw [twoDirectionFaces_swap R hw, neg_one_pow_directionPairSign_swap, neg_smul, add_neg_cancel]
  · intro p _ _
    have hp := Finset.mem_offDiag.mp p.property
    intro h
    have hval := congrArg Subtype.val h
    exact hp.2.2 (congrArg Prod.fst hval).symm
  · intro p _
    simp [swapOffDiag]
  · intro p _
    apply Subtype.ext
    exact Prod.swap_swap p.val

variable {R} in
/-- Expanding the boundary twice on a cube gives the signed sum of the four-corner contributions
over ordered pairs of distinct directions. -/
private theorem signedWeightedBoundary_signedWeightedBoundaryOnGenerator_eq_sum
    (w : PlumbingCube V → ℤ) (C : PlumbingCube V) :
    signedWeightedBoundary R w (signedWeightedBoundaryOnGenerator R w C) =
      C.directions.offDiag.attach.sum
        (fun p => (-1 : R[X]) ^ directionPairSign C p • twoDirectionFaces R w C p) := by
  rw [signedWeightedBoundaryOnGenerator, map_sum]
  simp_rw [map_smul, map_sub, signedWeightedBoundary_single]
  simp_rw [signedWeightedBoundaryOnGenerator]
  trans C.directions.attach.sum fun v =>
    (C.directions.erase v).attach.sum fun u =>
      (-1 : R[X]) ^ directionPairSign C
          ⟨(v, u), Finset.mem_offDiag.mpr
            ⟨v.property, Finset.mem_of_mem_erase u.property,
              (Finset.ne_of_mem_erase u.property).symm⟩⟩ •
        twoDirectionFaces R w C
          ⟨(v, u), Finset.mem_offDiag.mpr
            ⟨v.property, Finset.mem_of_mem_erase u.property,
              (Finset.ne_of_mem_erase u.property).symm⟩⟩
  · apply Finset.sum_congr rfl
    intro v _
    simp only [Finset.attach_eq_univ]
    let lowerEquiv := lowerFaceDirectionEquiv C v v.property
    let upperEquiv := upperFaceDirectionEquiv C v v.property
    rw [← lowerEquiv.symm.sum_comp, ← upperEquiv.symm.sum_comp]
    simp only [Finset.smul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro u _
    simp only [twoDirectionFaces, directionPairSign, lowerEquiv, upperEquiv,
      lowerFaceDirectionEquiv, upperFaceDirectionEquiv, Equiv.coe_fn_symm_mk,
      PlumbingCube.directionIndex_lowerFace, PlumbingCube.directionIndex_upperFace,
      smul_add, smul_sub, Finsupp.smul_single, smul_eq_mul, pow_add, mul_assoc,
      mul_left_comm (X ^ _ : R[X])]
    abel
  · simp only [Finset.attach_eq_univ]
    rw [← Fintype.sum_sigma']
    exact (directionPairEquiv C).sum_comp
      (fun p => (-1 : R[X]) ^ directionPairSign C p • twoDirectionFaces R w C p)

variable {R} in
/-- For a face-monotone weight, the boundary of the weighted boundary of a single cube
vanishes. -/
@[simp]
theorem signedWeightedBoundary_signedWeightedBoundaryOnGenerator_eq_zero
    {w : PlumbingCube V → ℤ} (hw : IsFaceMonotone w) (C : PlumbingCube V) :
    signedWeightedBoundary R w (signedWeightedBoundaryOnGenerator R w C) = 0 := by
  rw [signedWeightedBoundary_signedWeightedBoundaryOnGenerator_eq_sum,
    sum_twoDirectionFaces_eq_zero R hw]

variable {R} in
/-- For a face-monotone weight, the oriented weighted boundary squares to zero. -/
theorem signedWeightedBoundary_comp_self {w : PlumbingCube V → ℤ} (hw : IsFaceMonotone w) :
    (signedWeightedBoundary R w).comp (signedWeightedBoundary R w) = 0 := by
  refine Finsupp.lhom_ext' fun C => LinearMap.ext_ring ?_
  simp [LinearMap.comp_apply, hw]

/-! ### The dimension sign -/

/-- The involution multiplying each cube of dimension `q` by `(-1) ^ q`. It identifies the complex
with boundary `∂` and the complex with boundary `-∂`. -/
noncomputable def dimensionSign : (PlumbingCube V →₀ R[X]) →ₗ[R[X]] PlumbingCube V →₀ R[X] :=
  Finsupp.linearCombination R[X] fun C => Finsupp.single C ((-1 : R[X]) ^ C.dimension)

omit [LinearOrder V] in
/-- The dimension sign on a single cube. -/
@[simp]
theorem dimensionSign_single (C : PlumbingCube V) (a : R[X]) :
    dimensionSign R (Finsupp.single C a) = Finsupp.single C ((-1 : R[X]) ^ C.dimension * a) := by
  rw [dimensionSign, Finsupp.linearCombination_single, Finsupp.smul_single, smul_eq_mul,
    mul_comm]

omit [LinearOrder V] in
/-- The dimension sign is an involution. -/
@[simp]
theorem dimensionSign_comp_self : (dimensionSign R).comp (dimensionSign R : _ →ₗ[R[X]] _) =
    (LinearMap.id : (PlumbingCube V →₀ R[X]) →ₗ[R[X]] PlumbingCube V →₀ R[X]) := by
  refine Finsupp.lhom_ext' fun C => LinearMap.ext_ring ?_
  simp [← pow_add, ← two_mul, pow_mul]

/-- The weighted boundary anticommutes with the dimension sign, because every face of a cube has
one dimension less. So the boundaries `∂` and `-∂`, that is, the sign conventions `(-1) ^ i` and
`(-1) ^ (i - 1)` for a direction in position `i`, give isomorphic complexes. -/
theorem signedWeightedBoundary_comp_dimensionSign (w : PlumbingCube V → ℤ) :
    (signedWeightedBoundary R w).comp (dimensionSign R) =
      -(dimensionSign R).comp (signedWeightedBoundary R w) := by
  refine Finsupp.lhom_ext' fun C => LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, dimensionSign_single, mul_one,
    signedWeightedBoundary_single, LinearMap.neg_apply, signedWeightedBoundaryOnGenerator_def,
    map_sum, map_smul, map_sub, Finset.smul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hdim : C.dimension = (C.lowerFace v v.property).dimension + 1 := by
    rw [dimension_lowerFace_of_mem]
    have : 0 < C.dimension := Finset.card_pos.mpr ⟨v, v.property⟩
    omega
  have hdim' : (C.upperFace v v.property).dimension = (C.lowerFace v v.property).dimension := by
    rw [dimension_lowerFace_of_mem, dimension_upperFace_of_mem]
  rw [hdim', hdim]
  classical
  refine Finsupp.ext fun D => ?_
  simp only [smul_apply, sub_apply, neg_apply, Finsupp.single_apply,
    smul_eq_mul]
  split_ifs <;> ring

/-! ### Cofaces of a cube -/

/-- The cube `(x, S \ {v})`, for `v ∈ S`, is `D` exactly when `D = (y, T)` with `v ∉ T` and
`(x, S)` is the coface `(y, T ∪ {v})` of `D`, of which `D` is the lower face in the direction
`v`. -/
private theorem mem_directions_and_eq_mk_erase_iff {C D : PlumbingCube V} {v : V} :
    (v ∈ C.directions ∧ D = ⟨C.base, C.directions.erase v⟩) ↔
      v ∉ D.directions ∧ C = ⟨D.base, insert v D.directions⟩ := by
  constructor
  · rintro ⟨hv, rfl⟩
    simp [Finset.insert_erase hv]
  · rintro ⟨hv, rfl⟩
    simp [Finset.erase_insert hv]

/-- The cube `(x + E_v, S \ {v})`, for `v ∈ S`, is `D` exactly when `D = (y, T)` with `v ∉ T` and
`(x, S)` is the coface `(y - E_v, T ∪ {v})` of `D`, of which `D` is the upper face in the direction
`v`. -/
private theorem mem_directions_and_eq_mk_add_erase_iff {C D : PlumbingCube V} {v : V} :
    (v ∈ C.directions ∧ D = ⟨C.base + Pi.single v 1, C.directions.erase v⟩) ↔
      v ∉ D.directions ∧ C = ⟨D.base - Pi.single v 1, insert v D.directions⟩ := by
  constructor
  · rintro ⟨hv, rfl⟩
    simp [Finset.insert_erase hv]
  · rintro ⟨hv, rfl⟩
    simp [Finset.erase_insert hv]

section Cofaces

variable [Finite V]

/-- The cubes of which `D = (y, T)` can be a codimension-one face: `(y, T ∪ {v})` and
`(y - E_v, T ∪ {v})` for `v ∉ T`. -/
private noncomputable def cofaces (D : PlumbingCube V) : Finset (PlumbingCube V) := by
  classical
  have := Fintype.ofFinite V
  exact (Finset.univ.filter (· ∉ D.directions)).biUnion fun v =>
    {⟨D.base, insert v D.directions⟩, ⟨D.base - Pi.single v 1, insert v D.directions⟩}

variable {R} in
/-- A cube whose weighted boundary involves `D` is a coface of `D`. -/
private theorem mem_cofaces_of_apply_ne_zero {w : PlumbingCube V → ℤ} {C D : PlumbingCube V}
    (h : signedWeightedBoundaryOnGenerator R w C D ≠ 0) : C ∈ cofaces D := by
  classical
  have := Fintype.ofFinite V
  rw [signedWeightedBoundaryOnGenerator_eq_sum, _root_.sum_apply] at h
  obtain ⟨v, hv, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  simp only [cofaces, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton]
  by_cases h₁ : D = ⟨C.base, C.directions.erase v⟩
  · obtain ⟨hvD, hC⟩ := mem_directions_and_eq_mk_erase_iff.1 ⟨hv, h₁⟩
    exact ⟨v, hvD, Or.inl hC⟩
  by_cases h₂ : D = ⟨C.base + Pi.single v 1, C.directions.erase v⟩
  · obtain ⟨hvD, hC⟩ := mem_directions_and_eq_mk_add_erase_iff.1 ⟨hv, h₂⟩
    exact ⟨v, hvD, Or.inr hC⟩
  simp [h₁, h₂] at hne

/-- **Every cube is a face of only finitely many cubes.** The cubes `C` whose oriented weighted
boundary involves a given cube `D` form a finite set. This is what lets the boundary extend to
the completed chains, which have arbitrary support. -/
theorem finite_setOf_signedWeightedBoundaryOnGenerator_apply_ne_zero (w : PlumbingCube V → ℤ)
    (D : PlumbingCube V) : {C | signedWeightedBoundaryOnGenerator R w C D ≠ 0}.Finite :=
  (cofaces D).finite_toSet.subset fun _ hC => mem_cofaces_of_apply_ne_zero hC

end Cofaces

section Components

variable [Fintype V]

/-- **The coefficients of the oriented weighted boundary, from the cofaces.** The coefficient of a
cube `D` in the oriented weighted boundary of a cube `C`, as a sum over all directions `v`: only the
directions `v` not in `D` for which `C` is one of the two cofaces `(y, T ∪ {v})` and
`(y - E_v, T ∪ {v})` of `D = (y, T)` in the direction `v` contribute. -/
theorem signedWeightedBoundaryOnGenerator_apply_eq_sum (w : PlumbingCube V → ℤ)
    (C D : PlumbingCube V) [DecidableEq (PlumbingCube V)] :
    signedWeightedBoundaryOnGenerator R w C D =
      ∑ v ∈ D.directionsᶜ, (-1) ^ C.directionIndex v *
        ((if C = ⟨D.base, insert v D.directions⟩ then X ^ (w C - w D).toNat else 0) -
          if C = ⟨D.base - Pi.single v 1, insert v D.directions⟩ then
            X ^ (w C - w D).toNat else 0) := by
  rw [signedWeightedBoundaryOnGenerator_eq_sum, _root_.sum_apply, ← Fintype.sum_ite_mem,
    ← Fintype.sum_ite_mem D.directionsᶜ]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  simp only [smul_apply, sub_apply, Finsupp.single_apply, smul_eq_mul, Finset.mem_compl]
  -- The nested conditions on the two sides agree by the description of the cofaces.
  have key {p q r t : Prop} [Decidable p] [Decidable q] [Decidable r] [Decidable t]
      {a b : R[X]} (h : p ∧ q ↔ r ∧ t) (hab : q → a = b) :
      (if p then (if q then a else 0) else 0) = if r then (if t then b else 0) else 0 := by
    grind
  have h₁ := key (a := X ^ (w C - w ⟨C.base, C.directions.erase v⟩).toNat)
    (b := X ^ (w C - w D).toNat)
    (mem_directions_and_eq_mk_erase_iff (C := C) (D := D) (v := v)) fun h ↦ by rw [h]
  have h₂ := key (a := X ^ (w C - w ⟨C.base + Pi.single v 1, C.directions.erase v⟩).toNat)
    (b := X ^ (w C - w D).toNat)
    (mem_directions_and_eq_mk_add_erase_iff (C := C) (D := D) (v := v)) fun h ↦ by rw [h]
  have key' {p r : Prop} [Decidable p] [Decidable r] {a b a' b' s : R[X]}
      (h₁ : (if p then a else 0) = if r then a' else 0)
      (h₂ : (if p then b else 0) = if r then b' else 0) :
      (if p then s * (a - b) else 0) = if r then s * (a' - b') else 0 := by
    rw [← mul_ite_zero, ← mul_ite_zero]
    congr 1
    split_ifs at * <;> grind
  exact key' h₁ h₂

end Components

section CofaceCoefficients

variable {R} {w : PlumbingCube V → ℤ} {C D : PlumbingCube V}

/-- **Only the cofaces of a cube have it in their boundary.** If the coefficient of `X ^ i` at `D`
in the oriented weighted boundary of `C` is nonzero, then `C` is one of the two cofaces of `D` in a
direction `u ∉ D`, and `i = w C - w D`. -/
theorem exists_of_coeff_signedWeightedBoundaryOnGenerator_ne_zero {i : ℕ}
    (h : (signedWeightedBoundaryOnGenerator R w C D).coeff i ≠ 0) :
    ∃ u ∉ D.directions, (C = ⟨D.base, insert u D.directions⟩ ∨
      C = ⟨D.base - Pi.single u 1, insert u D.directions⟩) ∧ i = (w C - w D).toNat := by
  classical
  rw [signedWeightedBoundaryOnGenerator_eq_sum, _root_.sum_apply, finsetSum_coeff] at h
  obtain ⟨v, hv, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  simp only [smul_apply, sub_apply, Finsupp.single_apply, smul_eq_mul] at h
  -- The coefficient of `X ^ i` in `± X ^ n` vanishes unless `i = n`.
  have hcoeff {n : ℕ} (hi : i ≠ n) : ((-1 : R[X]) ^ C.directionIndex v * X ^ n).coeff i = 0 := by
    rcases neg_one_pow_eq_or R[X] (C.directionIndex v) with hs | hs <;>
      simp [hs, coeff_X_pow, hi]
  -- Only the directions `v` in which `D` is the lower or the upper face of `C` contribute.
  by_cases h₁ : D = ⟨C.base, C.directions.erase v⟩
  · obtain ⟨hvD, hC⟩ := mem_directions_and_eq_mk_erase_iff.1 ⟨hv, h₁⟩
    refine ⟨v, hvD, .inl hC, by_contra fun hi ↦ h ?_⟩
    have h₂ : D ≠ ⟨C.base + Pi.single v 1, C.directions.erase v⟩ :=
      fun h₂ ↦ by simpa using congrFun (congrArg PlumbingCube.base (h₁.symm.trans h₂)) v
    rw [ite_eq_left h₁, ite_eq_right h₂, sub_zero, ← h₁, hcoeff hi]
  by_cases h₂ : D = ⟨C.base + Pi.single v 1, C.directions.erase v⟩
  · obtain ⟨hvD, hC⟩ := mem_directions_and_eq_mk_add_erase_iff.1 ⟨hv, h₂⟩
    refine ⟨v, hvD, .inr hC, by_contra fun hi ↦ h ?_⟩
    rw [ite_eq_right h₁, ite_eq_left h₂, zero_sub, mul_neg, coeff_neg, ← h₂, hcoeff hi, neg_zero]
  rw [ite_eq_right h₁, ite_eq_right h₂, sub_zero, mul_zero, coeff_zero] at h
  exact (h rfl).elim

/-- The constant coefficient at `D` of the oriented weighted boundary of a coface `C` of the same
weight is a unit. -/
theorem isUnit_coeff_signedWeightedBoundaryOnGenerator {u : V} (hu : u ∉ D.directions)
    (hC : C = ⟨D.base, insert u D.directions⟩ ∨
      C = ⟨D.base - Pi.single u 1, insert u D.directions⟩) (hw : w C = w D) :
    IsUnit ((signedWeightedBoundaryOnGenerator R w C D).coeff 0) := by
  classical
  have hdir : C.directions = insert u D.directions := by rcases hC with rfl | rfl <;> rfl
  have hu' : u ∈ C.directions := hdir ▸ Finset.mem_insert_self u D.directions
  rw [signedWeightedBoundaryOnGenerator_eq_sum, _root_.sum_apply, finsetSum_coeff,
    Finset.sum_eq_single_of_mem u hu' fun v _ hvu ↦ ?_]
  · -- In the direction `u`, the cube `D` is exactly one of the two faces of `C`.
    have he : C.directions.erase u = D.directions := by rw [hdir, Finset.erase_insert hu]
    have hne (b : V → ℤ) :
        (⟨b, D.directions⟩ : PlumbingCube V) ≠ ⟨b + Pi.single u 1, D.directions⟩ :=
      fun h ↦ by simpa using congrFun (congrArg PlumbingCube.base h) u
    simp only [smul_apply, sub_apply, Finsupp.single_apply, smul_eq_mul, he]
    have hs : IsUnit (((-1 : R[X]) ^ C.directionIndex u).coeff 0) := by
      rcases neg_one_pow_eq_or R[X] (C.directionIndex u) with hs | hs <;> simp [hs]
    rcases hC with hC | hC <;> rw [hC] at hw hs ⊢
    · rw [ite_eq_left rfl, ite_eq_right (hne D.base), sub_zero, hw, sub_self, Int.toNat_zero,
        pow_zero, mul_one]
      exact hs
    · have hne' : D ≠ ⟨D.base - Pi.single u 1, D.directions⟩ := fun h ↦ by
        have := congrFun (congrArg PlumbingCube.base h) u
        simp only [Pi.sub_apply, Pi.single_eq_same] at this
        lia
      rw [ite_eq_right hne', ite_eq_left (by simp),
        zero_sub, sub_add_cancel, hw, sub_self, Int.toNat_zero, pow_zero, mul_neg, mul_one,
        coeff_neg]
      exact hs.neg
  · -- In any other direction, the faces of `C` still contain the direction `u`.
    have hne (b : V → ℤ) : D ≠ ⟨b, C.directions.erase v⟩ := fun h ↦
      hu (congrArg PlumbingCube.directions h ▸ Finset.mem_erase.2 ⟨Ne.symm hvu, hu'⟩)
    simp [hne]

end CofaceCoefficients

/-! ### Change of coefficients -/

section ChangeOfCoefficients

variable {R} {S : Type*} [CommRing S] (f : R →+* S)

/-- Applying a ring homomorphism to the coefficients of the weighted boundary of a cube gives its
weighted boundary over the target ring. -/
@[simp]
theorem mapRange_signedWeightedBoundaryOnGenerator (w : PlumbingCube V → ℤ) (C : PlumbingCube V) :
    Finsupp.mapRange (Polynomial.map f) (Polynomial.map_zero f)
        (signedWeightedBoundaryOnGenerator R w C) =
      signedWeightedBoundaryOnGenerator S w C := by
  classical
  refine Finsupp.ext fun D => ?_
  simp only [Finsupp.mapRange_apply, signedWeightedBoundaryOnGenerator_def,
    sum_apply, Polynomial.map_sum, smul_apply, sub_apply,
    smul_eq_mul, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_neg,
    Polynomial.map_one, Finsupp.single_apply, apply_ite (Polynomial.map f), Polynomial.map_X,
    Polynomial.map_zero]

/-- Applying a ring homomorphism to all coefficients intertwines the weighted boundaries over the
two coefficient rings. -/
@[simp]
theorem signedWeightedBoundary_mapRange (w : PlumbingCube V → ℤ) (c : PlumbingCube V →₀ R[X]) :
    signedWeightedBoundary S w (Finsupp.mapRange (Polynomial.map f) (Polynomial.map_zero f) c) =
      Finsupp.mapRange (Polynomial.map f) (Polynomial.map_zero f)
        (signedWeightedBoundary R w c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd =>
    rw [Finsupp.mapRange_add (fun _ _ => Polynomial.map_add f), map_add, hc, hd, map_add,
      Finsupp.mapRange_add (fun _ _ => Polynomial.map_add f)]
  | single C a =>
    rw [Finsupp.mapRange_single, signedWeightedBoundary_single, signedWeightedBoundary_single,
      Finsupp.mapRange_smul' a (Polynomial.map f a) _ (fun x => Polynomial.map_mul f),
      mapRange_signedWeightedBoundaryOnGenerator]

end ChangeOfCoefficients

end PlumbingCube

end TauCeti
