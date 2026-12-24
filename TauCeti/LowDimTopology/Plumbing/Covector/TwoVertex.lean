/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Plumbing.Covector.Cube
import TauCeti.LowDimTopology.Plumbing.Cube.Weight.Recursion

/-!
# The lattice complex of the two-vertex plumbing

The two-vertex plumbing with framings `n₀` and `n₁` (`TauCeti.twoVertexPlumbing n`) consists of two
spheres of self-intersections `n₀` and `n₁` meeting once, with intersection matrix
`!![n₀, 1; 1, n₁]`. Its boundary is the surgery on the Hopf link with these framings. This file
computes the faces of its lattice complex on characteristic covectors
(`TauCeti.PlumbingGraph.covectorDifferential`).

The characteristic covectors are `K_t = 2 t - n` for `t ∈ ℤ²` (`TauCeti.twoVertexCovector`,
`TauCeti.twoVertexCovector_bijective`), and the shift by `2 v*` that relates the two faces in the
direction `v` adds the framing `n_v` to `t_v` and `1` to the other coordinate
(`TauCeti.addTwoMulVec_twoVertexCovector_single`). The weights of the vertices of the unit square
based at the origin are `0`, `-t₀`, `-t₁` and `-(t₀ + t₁ + 1)`, the last because the two spheres
meet once. Hence, with `w` the vertex other than `v`,

* the edge `[K_t, {v}]` has lower face exponent `max(0, -t_v)` and upper face exponent
  `max(0, t_v)`, as for a single vertex;
* the square `[K_t, {v, w}]` has weight `M = max(0, -t₀, -t₁, -(t₀ + t₁ + 1))`, lower face exponent
  `M - max(0, -t_w)` and upper face exponent `M - max(-t_v, -(t₀ + t₁ + 1))` in the direction `v`.

## Main definitions

* `TauCeti.twoVertexPlumbing n`: two spheres of self-intersections `n₀` and `n₁` meeting once.
* `TauCeti.twoVertexCovector n t`: its characteristic covector `2 t - n`.

## Main results

* `TauCeti.characteristicCubeWeight_twoVertexCovector_univ`: the weight of the square.
* `TauCeti.characteristicLowerFaceExponent_twoVertexCovector_singleton` and
  `TauCeti.characteristicUpperFaceExponent_twoVertexCovector_singleton`: the exponents of an edge.
* `TauCeti.natCast_characteristicLowerFaceExponent_twoVertexCovector_univ` and
  `TauCeti.natCast_characteristicUpperFaceExponent_twoVertexCovector_univ`: those of the square.

## References

* P. Ozsváth, A. Stipsicz and Z. Szabó, *Knots in lattice homology*,
  [arXiv:1208.2617](https://arxiv.org/abs/1208.2617) (the complex on the generators `[K, E]`).
* I. Zemke, *The equivalence of lattice and Heegaard Floer homology*,
  [arXiv:2111.14962](https://arxiv.org/abs/2111.14962), §2.3.
-/

public section

namespace TauCeti

open PlumbingGraph

/-- The **two-vertex plumbing** with framings `n₀` and `n₁`: two spheres of self-intersections `n₀`
and `n₁` meeting once. Its boundary three-manifold is the surgery on the Hopf link with these
framings. For `n₀ = n₁ = -2` it is the `A₂` plumbing `TauCeti.a2Plumbing`. -/
def twoVertexPlumbing (n : Fin 2 → ℤ) : PlumbingGraph (Fin 2) where
  toSimpleGraph := ⊤
  decidableAdj := inferInstance
  weight := n

variable {n : Fin 2 → ℤ}

@[simp]
theorem twoVertexPlumbing_weight (n : Fin 2 → ℤ) : (twoVertexPlumbing n).weight = n :=
  (rfl)

@[simp]
theorem twoVertexPlumbing_toSimpleGraph (n : Fin 2 → ℤ) :
    (twoVertexPlumbing n).toSimpleGraph = ⊤ :=
  (rfl)

/-- The intersection matrix of the two-vertex plumbing. -/
@[simp]
theorem twoVertexPlumbing_intersectionMatrix (n : Fin 2 → ℤ) :
    (twoVertexPlumbing n).intersectionMatrix = !![n 0, 1; 1, n 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [intersectionMatrix_apply]

/-- The characteristic covector `K_t = 2 t - n` of the two-vertex plumbing. Every characteristic
covector is one of these for a unique `t` (`TauCeti.twoVertexCovector_bijective`). -/
def twoVertexCovector (n t : Fin 2 → ℤ) : (twoVertexPlumbing n).characteristicVectors :=
  ⟨fun i => 2 * t i - n i, ((twoVertexPlumbing n).isCharacteristicVector_iff _).2 fun i => by
    rw [twoVertexPlumbing_weight, Int.ModEq]
    omega⟩

@[simp]
theorem twoVertexCovector_val (n t : Fin 2 → ℤ) (i : Fin 2) :
    (twoVertexCovector n t).val i = 2 * t i - n i :=
  (rfl)

/-- Every characteristic covector of the two-vertex plumbing is `K_t` for exactly one `t`, given by
`t_i = (K_i + n_i) / 2`. -/
theorem twoVertexCovector_bijective (n : Fin 2 → ℤ) : Function.Bijective (twoVertexCovector n) := by
  refine ⟨fun t t' h => funext fun i => ?_, fun K => ⟨fun i => (K.val i + n i) / 2, ?_⟩⟩
  · have := congrArg (fun K : (twoVertexPlumbing n).characteristicVectors => K.val i) h
    simp only [twoVertexCovector_val] at this
    omega
  · refine Subtype.ext (funext fun i => ?_)
    have hK := ((twoVertexPlumbing n).isCharacteristicVector_iff K.val).1 K.property i
    rw [twoVertexPlumbing_weight, Int.ModEq] at hK
    rw [twoVertexCovector_val]
    omega

/-- Shifting `K_t` by `2 v*` adds the framing `n_v` to `t_v` and `1` to the other coordinate. -/
@[simp]
theorem addTwoMulVec_twoVertexCovector_single (n t : Fin 2 → ℤ) (v : Fin 2) :
    (twoVertexPlumbing n).addTwoMulVec (twoVertexCovector n t) (Pi.single v 1) =
      twoVertexCovector n (t + Function.update (fun _ => 1) v (n v)) := by
  refine Subtype.ext (funext fun i => ?_)
  fin_cases v <;> fin_cases i <;> simp <;> ring

/-- The weights of the vertices of the unit square: `0` at the origin, `-t_v` at the basis vector
of `v`, and `-(t₀ + t₁ + 1)` at the opposite corner. -/
private theorem characteristicWeight_twoVertexCovector (n t : Fin 2 → ℤ) :
    (twoVertexPlumbing n).characteristicWeight (twoVertexCovector n t) 0 = 0 ∧
    (twoVertexPlumbing n).characteristicWeight (twoVertexCovector n t) (Pi.single 0 1) = -t 0 ∧
    (twoVertexPlumbing n).characteristicWeight (twoVertexCovector n t) (Pi.single 1 1) = -t 1 ∧
    (twoVertexPlumbing n).characteristicWeight (twoVertexCovector n t)
      (Pi.single 0 1 + Pi.single 1 1) = -(t 0 + t 1 + 1) ∧
    (twoVertexPlumbing n).characteristicWeight (twoVertexCovector n t)
      (Pi.single 1 1 + Pi.single 0 1) = -(t 0 + t 1 + 1) := by
  have key (x : Fin 2 → ℤ) {a : ℤ}
      (h : -((twoVertexPlumbing n).characteristicWeightNumerator (twoVertexCovector n t).val x) =
        2 * a) : (twoVertexPlumbing n).characteristicWeight (twoVertexCovector n t) x = a :=
    mul_left_cancel₀ (two_ne_zero (α := ℤ)) ((two_mul_characteristicWeight _ _ _).trans h)
  simp only [characteristicWeightNumerator_def, intersectionForm_apply] at key
  refine ⟨key _ ?_, key _ ?_, key _ ?_, key _ ?_, key _ ?_⟩
  · simp
  · simp
  · simp
  · simp [Fin.sum_univ_two]
    ring
  · simp [Fin.sum_univ_two]
    ring

/-- The weight of the basis vector of `v` is `-t_v`. -/
@[simp]
theorem characteristicWeight_twoVertexCovector_single (n t : Fin 2 → ℤ) (v : Fin 2) :
    (twoVertexPlumbing n).characteristicWeight (twoVertexCovector n t) (Pi.single v 1) =
      -t v := by
  obtain ⟨-, h0, h1, -⟩ := characteristicWeight_twoVertexCovector n t
  fin_cases v
  · exact h0
  · exact h1

/-- The weight of the edge of `K_t` in the direction `v` based at the origin is `max(0, -t_v)`. -/
theorem characteristicCubeWeight_twoVertexCovector_singleton (n t : Fin 2 → ℤ) (v : Fin 2) :
    (twoVertexPlumbing n).characteristicCubeWeight (twoVertexCovector n t) 0 {v} =
      max 0 (-t v) := by
  rw [← insert_empty_eq, characteristicCubeWeight_insert_eq_max _ _ _ (Finset.notMem_empty v),
    characteristicCubeWeight_empty, characteristicCubeWeight_empty, zero_add,
    characteristicWeight_zero, characteristicWeight_twoVertexCovector_single]

/-- The weight of the edge of `K_t` in the direction other than `v` based at the basis vector of
`v` is `max(-t_v, -(t₀ + t₁ + 1))`. -/
private theorem characteristicCubeWeight_twoVertexCovector_single_singleton (n t : Fin 2 → ℤ)
    (v : Fin 2) :
    (twoVertexPlumbing n).characteristicCubeWeight (twoVertexCovector n t) (Pi.single v 1)
      {1 - v} = max (-t v) (-(t 0 + t 1 + 1)) := by
  obtain ⟨-, h0, h1, h01, h10⟩ := characteristicWeight_twoVertexCovector n t
  rw [← insert_empty_eq, characteristicCubeWeight_insert_eq_max _ _ _ (Finset.notMem_empty _),
    characteristicCubeWeight_empty, characteristicCubeWeight_empty]
  fin_cases v
  · exact congrArg₂ _ h0 h01
  · exact congrArg₂ _ h1 h10

/-- The weight of the unit square of `K_t` based at the origin is
`max(0, -t₀, -t₁, -(t₀ + t₁ + 1))`. -/
theorem characteristicCubeWeight_twoVertexCovector_univ (n t : Fin 2 → ℤ) :
    (twoVertexPlumbing n).characteristicCubeWeight (twoVertexCovector n t) 0 Finset.univ =
      max (max 0 (-t 1)) (max (-t 0) (-(t 0 + t 1 + 1))) := by
  rw [show (Finset.univ : Finset (Fin 2)) = insert 0 {1 - 0} by decide,
    characteristicCubeWeight_insert_eq_max _ _ _ (by decide), zero_add,
    characteristicCubeWeight_twoVertexCovector_single_singleton,
    characteristicCubeWeight_twoVertexCovector_singleton]
  rfl

/-- The lower face of the edge `[K_t, {v}]` has exponent `max(0, -t_v)`. -/
theorem characteristicLowerFaceExponent_twoVertexCovector_singleton (n t : Fin 2 → ℤ)
    (v : Fin 2) :
    (twoVertexPlumbing n).characteristicLowerFaceExponent (twoVertexCovector n t) 0 {v} v =
      (-t v).toNat := by
  simp
  omega

/-- The upper face of the edge `[K_t, {v}]` has exponent `max(0, t_v)`. -/
theorem characteristicUpperFaceExponent_twoVertexCovector_singleton (n t : Fin 2 → ℤ)
    {v : Fin 2} (hv : v ∈ ({v} : Finset (Fin 2))) :
    (twoVertexPlumbing n).characteristicUpperFaceExponent (twoVertexCovector n t) 0 {v} hv =
      (t v).toNat := by
  simp
  omega

/-- The lower face of the square `[K_t, {v₀, v₁}]` in the direction `v` has exponent
`max(0, -t₀, -t₁, -(t₀ + t₁ + 1)) - max(0, -t_w)`, where `w` is the other vertex. -/
theorem natCast_characteristicLowerFaceExponent_twoVertexCovector_univ (n t : Fin 2 → ℤ)
    (v : Fin 2) :
    ((twoVertexPlumbing n).characteristicLowerFaceExponent (twoVertexCovector n t) 0
        Finset.univ v : ℤ) =
      max (max 0 (-t 1)) (max (-t 0) (-(t 0 + t 1 + 1))) - max 0 (-t (1 - v)) := by
  rw [characteristicLowerFaceExponent_natCast, characteristicCubeWeight_twoVertexCovector_univ,
    show Finset.univ.erase v = {1 - v} by revert v; decide,
    characteristicCubeWeight_twoVertexCovector_singleton]

/-- The upper face of the square `[K_t, {v₀, v₁}]` in the direction `v` has exponent
`max(0, -t₀, -t₁, -(t₀ + t₁ + 1)) - max(-t_v, -(t₀ + t₁ + 1))`. -/
theorem natCast_characteristicUpperFaceExponent_twoVertexCovector_univ (n t : Fin 2 → ℤ)
    {v : Fin 2} (hv : v ∈ Finset.univ) :
    ((twoVertexPlumbing n).characteristicUpperFaceExponent (twoVertexCovector n t) 0
        Finset.univ hv : ℤ) =
      max (max 0 (-t 1)) (max (-t 0) (-(t 0 + t 1 + 1))) -
        max (-t v) (-(t 0 + t 1 + 1)) := by
  rw [characteristicUpperFaceExponent_natCast, characteristicCubeWeight_twoVertexCovector_univ,
    show Finset.univ.erase v = {1 - v} by revert v; decide, zero_add,
    characteristicCubeWeight_twoVertexCovector_single_singleton]

end TauCeti
