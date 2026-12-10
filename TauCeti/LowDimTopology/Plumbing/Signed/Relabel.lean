/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Finset.Inversions
public import TauCeti.LowDimTopology.Plumbing.Cube.Map
public import TauCeti.LowDimTopology.Plumbing.Signed.Weighted

/-!
# The orientation isomorphism of a relabelling of the vertices

The oriented weighted boundary `TauCeti.PlumbingCube.signedWeightedBoundary` of the lattice cubes
depends on a linear order of the vertices: a cube `(x, S)` carries the orientation of `S` listed in
increasing order, and its face in a direction `v` the sign `(-1) ^ i` of the position `i` of `v`.
This file shows that a different order, or more generally a relabelling of the vertices along an
equivalence `e : V ≃ W` of linearly ordered vertex sets, gives an isomorphic complex, through the
orientation isomorphism: the cube `(x, S)` goes to the relabelled cube `(x ∘ e.symm, e(S))`
(`TauCeti.PlumbingCube.map`), multiplied by the sign `(-1) ^ inv` of the permutation comparing the
increasing listing of `S` with that of `e(S)`. Here `inv` is the number of pairs of directions
whose order `e` reverses (`Finset.inversions`).

The sign is what makes this a chain map. Erasing a direction `v` from `S` changes the number of
reversed pairs by the number of directions on whose side of `v` the two orders disagree, which has
the parity of the sum of the positions of `v` in `S` and of `e v` in `e(S)`
(`Finset.neg_one_pow_card_inversions_insert`). So the position sign of the face in `S`, times the
orientation sign of `S`, is the position sign of the relabelled face in `e(S)`, times the
orientation sign of `S \ v` (`TauCeti.PlumbingCube.neg_one_pow_card_inversions_mul_directionIndex`).

The weights only have to correspond under the relabelling. The cube weights of a plumbing graph do
not depend on the order of its vertices, so a change of the vertex order induces the orientation
isomorphism of its oriented lattice complexes; this is carried out for the genus-corrected weight
in `TauCeti.LowDimTopology.Plumbing.Signed.Genus.Relabel`.

## Main definitions

* `TauCeti.PlumbingCube.orientationEquiv`: the orientation isomorphism of the chains of cubes
  along an equivalence of linearly ordered vertex sets.

## Main results

* `TauCeti.PlumbingCube.orientationEquiv_single`: it sends a cube to its relabelling, with the sign
  of the reversed pairs of directions.
* `TauCeti.PlumbingCube.orientationEquiv_symm`, `TauCeti.PlumbingCube.orientationEquiv_trans`: its
  inverse is the orientation isomorphism of the inverse equivalence, and it is compatible with
  composition.
* `TauCeti.PlumbingCube.signedWeightedBoundary_comp_orientationEquiv`: **the orientation
  isomorphism is a chain map** between the weighted boundaries for corresponding weights.

## References

The oriented cubical boundary is that of A. Némethi,
[arXiv:0709.0841](https://arxiv.org/abs/0709.0841), Section 3, in its homological form.
-/

public section

open Finset Polynomial

namespace TauCeti

namespace PlumbingCube

variable {V W : Type*} [LinearOrder V] [LinearOrder W]

/-- **The sign rule of the orientation isomorphism.** For a direction `v` of a cube `C`, the
orientation sign of the directions of `C` times the position sign of `e v` in the relabelled cube
is the orientation sign of the directions other than `v` times the position sign of `v` in `C`. -/
theorem neg_one_pow_card_inversions_mul_directionIndex {M : Type*} [Monoid M] [HasDistribNeg M]
    (e : V ≃ W) (C : PlumbingCube V) {v : V} (hv : v ∈ C.directions) :
    (-1 : M) ^ #(C.directions.inversions e) * (-1) ^ (C.map e).directionIndex (e v) =
      (-1) ^ #((C.directions.erase v).inversions e) * (-1) ^ C.directionIndex v := by
  have h := card_inversions_insert_add_card_filter_lt e.injective (notMem_erase v C.directions)
  rw [insert_erase hv] at h
  have hW : (C.map e).directionIndex (e v) =
      #((C.directions.erase v).filter fun b => e b < e v) + 1 := by
    rw [directionIndex_eq_card_filter_lt_add_one _ ((C.apply_mem_map_directions e).2 hv),
      map_directions, ← Equiv.coe_toEmbedding, ← map_erase, filter_map, card_map]
    simp
  -- The two exponents differ by an even number.
  have h₂ : ∀ n m : ℕ, (-1 : M) ^ (n + 2 * m) = (-1) ^ n := fun n m => by
    rw [pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
  rw [C.directionIndex_eq_card_filter_lt_add_one hv, hW, ← pow_add, ← pow_add,
    ← h₂ (_ + (_ + 1)) #((C.directions.erase v).filter fun b => b < v),
    ← h₂ (_ + (_ + 1)) (#((C.directions.erase v).filter fun b => e b < e v) +
      #((C.directions.erase v).filter fun b => b < v ∧ e v < e b))]
  congr 1
  omega

variable (A : Type*) [CommRing A]

-- The relabelling of chains of cubes along `e`, with the orientation signs.
private noncomputable def relabelChain (e : V ≃ W) :
    (PlumbingCube V →₀ A) →ₗ[A] PlumbingCube W →₀ A :=
  Finsupp.linearCombination A fun C =>
    Finsupp.single (C.map e) ((-1 : A) ^ #(C.directions.inversions e))

private theorem relabelChain_single (e : V ≃ W) (C : PlumbingCube V) (a : A) :
    relabelChain A e (Finsupp.single C a) =
      Finsupp.single (C.map e) ((-1 : A) ^ #(C.directions.inversions e) * a) := by
  rw [relabelChain, Finsupp.linearCombination_single, Finsupp.smul_single, smul_eq_mul, mul_comm]

private theorem relabelChain_comp_relabelChain_symm (e : V ≃ W) :
    relabelChain A e ∘ₗ relabelChain A e.symm = LinearMap.id := by
  refine Finsupp.lhom_ext' fun D => LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.id_apply, relabelChain_single,
    map_map_symm, map_directions, mul_one]
  have h := card_inversions_map_symm e.symm D.directions
  rw [Equiv.symm_symm] at h
  rw [h, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]

/-- The **orientation isomorphism** of the chains of cubes along an equivalence `e : V ≃ W` of
linearly ordered vertex sets: a cube `(x, S)` goes to the relabelled cube `(x ∘ e.symm, e(S))`,
times `(-1)` to the number of pairs of directions in `S` whose order `e` reverses. -/
noncomputable def orientationEquiv (e : V ≃ W) :
    (PlumbingCube V →₀ A) ≃ₗ[A] PlumbingCube W →₀ A :=
  LinearEquiv.ofLinearMap (relabelChain A e) (relabelChain A e.symm)
    (relabelChain_comp_relabelChain_symm A e) (by
      simpa using relabelChain_comp_relabelChain_symm A e.symm)

/-- The orientation isomorphism on a single cube. -/
@[simp]
theorem orientationEquiv_single (e : V ≃ W) (C : PlumbingCube V) (a : A) :
    orientationEquiv A e (Finsupp.single C a) =
      Finsupp.single (C.map e) ((-1 : A) ^ #(C.directions.inversions e) * a) :=
  relabelChain_single A e C a

/-- The inverse of the orientation isomorphism along `e` is the orientation isomorphism along
`e.symm`. -/
@[simp]
theorem orientationEquiv_symm (e : V ≃ W) :
    (orientationEquiv A e).symm = orientationEquiv A e.symm :=
  LinearEquiv.ext fun c => (orientationEquiv A e).symm_apply_eq.2
    (LinearMap.congr_fun (relabelChain_comp_relabelChain_symm A e) c).symm

/-- The orientation isomorphism along the identity is the identity. -/
@[simp]
theorem orientationEquiv_refl :
    orientationEquiv A (Equiv.refl V) = LinearEquiv.refl A (PlumbingCube V →₀ A) := by
  refine LinearEquiv.toLinearMap_injective (Finsupp.lhom_ext' fun C => LinearMap.ext_ring ?_)
  simp [inversions_eq_empty_of_monotone monotone_id]

/-- **The orientation isomorphisms compose**: the orientation isomorphism along `e` followed by
the one along `f` is the one along `e.trans f`, since inversion signs are multiplicative. -/
theorem orientationEquiv_trans {X : Type*} [LinearOrder X] (e : V ≃ W) (f : W ≃ X) :
    (orientationEquiv A e).trans (orientationEquiv A f) = orientationEquiv A (e.trans f) := by
  refine LinearEquiv.toLinearMap_injective (Finsupp.lhom_ext' fun C => LinearMap.ext_ring ?_)
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.trans_apply, orientationEquiv_single, map_map, map_directions, mul_one]
  have h := neg_one_pow_card_inversions_comp (R := A) e.toEmbedding f.injective C.directions
  rw [Equiv.coe_toEmbedding] at h
  rw [Equiv.coe_trans, h, mul_comm]

/-- **A relabelling of the vertices induces the orientation isomorphism.** For an equivalence
`e : V ≃ W` of linearly ordered vertex sets and cube weights `w` and `w'` that agree under the
relabelling, the orientation isomorphism intertwines the oriented weighted boundaries. In
particular a change of the order of the vertices gives isomorphic oriented complexes. -/
theorem signedWeightedBoundary_comp_orientationEquiv (R : Type*) [CommRing R] (e : V ≃ W)
    {w : PlumbingCube V → ℤ} {w' : PlumbingCube W → ℤ} (hw : ∀ C, w' (C.map e) = w C) :
    signedWeightedBoundary R w' ∘ₗ (orientationEquiv R[X] e).toLinearMap =
      (orientationEquiv R[X] e).toLinearMap ∘ₗ signedWeightedBoundary R w := by
  refine Finsupp.lhom_ext' fun C => LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearEquiv.coe_toLinearMap,
    orientationEquiv_single, mul_one, signedWeightedBoundary_single, one_smul,
    signedWeightedBoundaryOnGenerator_eq_sum, map_sum, map_smul, map_sub]
  rw [map_directions, sum_map, smul_sum]
  refine sum_congr rfl fun v hv => ?_
  have hl : (⟨(C.map e).base, (C.directions.map e.toEmbedding).erase (e v)⟩ : PlumbingCube W) =
      (⟨C.base, C.directions.erase v⟩ : PlumbingCube V).map e := by
    ext1 <;> simp [map_erase]
  have hu : (⟨(C.map e).base + Pi.single (e v) 1, (C.directions.map e.toEmbedding).erase (e v)⟩ :
      PlumbingCube W) =
        (⟨C.base + Pi.single v 1, C.directions.erase v⟩ : PlumbingCube V).map e := by
    ext1
    · funext a
      simp [Pi.single_apply, e.symm_apply_eq]
    · simp [map_erase]
  simp only [Equiv.coe_toEmbedding] at hl hu ⊢
  rw [hl, hu, hw, hw, hw, smul_smul, neg_one_pow_card_inversions_mul_directionIndex e C hv]
  simp only [smul_sub, Finsupp.smul_single, smul_eq_mul, mul_assoc, mul_left_comm]

end PlumbingCube

end TauCeti
