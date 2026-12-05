/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Toric.Delzant.TangentCone
public import TauCeti.Geometry.Toric.Delzant.WeightedSimplex.Basic

import TauCeti.Algebra.Group.Pi.Lemmas

/-!
# The standard simplex as a Delzant polytope

The moment polytope of complex projective space `ℂPⁿ`, for the action of the torus `Tⁿ` rotating
the last `n` homogeneous coordinates, is a standard simplex. On `ℝ^κ` with its integral lattice
`ℤ^κ` (`(Int.castAddHom ℝ).compLeft κ`), the inward normals

* `e k` for each `k : κ`, with support constant `0`, and
* `-∑ k, e k = -1`, with support constant `-a`,

(`TauCeti.Toric.simplexNormal κ` and `TauCeti.Toric.simplexSupport a`, indexed by `Option κ`)
cut out the simplex

`{x ∈ (ℝ^κ)* | 0 ≤ x (e k) for every k, and ∑ k, x (e k) ≤ a}`

(`TauCeti.Toric.mem_facetPolyhedron_simplex_iff`). It is the weighted simplex of
`TauCeti.Geometry.Toric.Delzant.WeightedSimplex.Basic` with all weights one
(`TauCeti.Toric.weightedSimplexNormal_one`), and its facets, boundedness, vertices and Delzant
property are the case `w = 1` of the results there. It is bounded, since its points have norm at
most `|a|` (`TauCeti.Toric.isBounded_facetPolyhedron_simplex`). For `a > 0` and `κ` nonempty
this is a Delzant polytope (`TauCeti.Toric.isDelzant_simplex`), and its vertices are `0` and the
points `a e k*` (`TauCeti.Toric.mem_extremePoints_facetPolyhedron_simplex_iff`). Each of its
`#κ + 1` facets is cut out by one of the normals. At the vertex `0` the edge vectors are the
coordinate functionals `e k*`; at the vertex `a e p*` they are `-e p*`, the edge leaving the
slanted facet towards `0`, and, for `k ≠ p`, `e k* - e p*`, the edge in the slanted facet towards
`a e k*`. The edge vector indexed by a facet is the edge leaving it.

## Main definitions

* `TauCeti.Toric.simplexNormal κ`: the normals `e k` and `-1` of the standard simplex.

## Main results

* `TauCeti.Toric.weightedSimplexNormal_one`: the standard simplex is the weighted simplex with all
  weights one.
* `TauCeti.Toric.mem_facetPolyhedron_simplex_iff`: the polyhedron is the simplex of size `a`.
* `TauCeti.Toric.none_mem_activeSet_simplex_iff`, `TauCeti.Toric.some_mem_activeSet_simplex_iff`:
  the facets of the simplex.
* `TauCeti.Toric.activeSet_simplex_ne_univ`: for `a ≠ 0` no point lies on all the facets.
* `TauCeti.Toric.mem_facetPolyhedron_simplex_of_sum_le`: the simplex of size `ε ≤ a` at the
  corner `0` lies in it.
* `TauCeti.Toric.isBounded_facetPolyhedron_simplex`: the simplex is bounded.
* `TauCeti.Toric.mem_extremePoints_facetPolyhedron_simplex_iff`: for `a > 0` its vertices are `0`
  and the points `a e k*`.
* `TauCeti.Toric.ncard_extremePoints_facetPolyhedron_simplex`: for `a > 0` it has `#κ + 1`
  vertices.
* `TauCeti.Toric.exists_activeSet_simplex_eq_none`,
  `TauCeti.Toric.exists_activeSet_simplex_eq_some`: points lying on only one facet.
* `TauCeti.Toric.isDelzant_simplex`: for `a > 0` and `κ` nonempty it is a Delzant polytope.
* `TauCeti.Toric.none_notMem_activeSet_simplex_zero`,
  `TauCeti.Toric.coe_map_some_eq_activeSet_simplex_zero`,
  `TauCeti.Toric.mem_activeSet_simplex_smul_proj_iff`: the facets active at the vertices.
* `TauCeti.Toric.edgeBasis_simplex_zero`, `TauCeti.Toric.edgeBasis_simplex_smul_proj_none`,
  `TauCeti.Toric.edgeBasis_simplex_smul_proj_some`: the edge vectors at the vertices: `e k*` at
  `0`, and `-e p*` and `e k* - e p*` at `a e p*`.
* `TauCeti.Toric.linearCombination_simplexNormal`: the combinations of the real normals.
* `TauCeti.Toric.surjective_linearCombination_simplexNormal`: the real normals span `ℝ^κ`.

## References

* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Sections 27 and 28.
* V. Guillemin, *Moment Maps and Combinatorial Invariants of Hamiltonian `T^n`-spaces*,
  Birkhäuser, 1994, Chapter 1.
-/

public section

noncomputable section

open Set

namespace TauCeti.Toric

variable {κ : Type*} [DecidableEq κ]

variable (κ) in
/-- The inward facet normals of the standard simplex in `ℝ^κ`: the coordinate vectors `e k` of
`ℤ^κ`, indexed by `some k`, and `-∑ k, e k = -1`, indexed by `none`. -/
def simplexNormal : Option κ → κ → ℤ
  | none => -1
  | some k => Pi.single k 1

@[simp]
theorem simplexNormal_none : simplexNormal κ none = -1 :=
  (rfl)

@[simp]
theorem simplexNormal_some (k : κ) : simplexNormal κ (some k) = Pi.single k 1 :=
  (rfl)

/-- With all weights one, the normals of the weighted simplex are those of the standard simplex. -/
@[simp]
theorem weightedSimplexNormal_one : weightedSimplexNormal (1 : κ → ℕ) = simplexNormal κ := by
  funext o
  cases o with
  | none => ext; simp
  | some k => simp

variable [Fintype κ]

-- The two characterisations below have `high` priority so that `simp` reaches the coordinate
-- forms before the general `mem_facetPolyhedron` and `mem_activeSet` unfold their left-hand sides.

/-- **The standard simplex.** The polyhedron cut out by the normals `e k` and `-1` with support
constants `0` and `-a` is the simplex `{x | 0 ≤ x (e k) for every k, and ∑ k, x (e k) ≤ a}`. -/
@[simp high]
theorem mem_facetPolyhedron_simplex_iff {a : ℝ} {x : StrongDual ℝ (κ → ℝ)} :
    x ∈ facetPolyhedron ((Int.castAddHom ℝ).compLeft κ) (simplexNormal κ) (simplexSupport a) ↔
      (∀ k, 0 ≤ x (Pi.single k 1)) ∧ ∑ k, x (Pi.single k 1) ≤ a := by
  rw [← weightedSimplexNormal_one, mem_facetPolyhedron_weightedSimplex_iff]
  simp

/-- The slanted facet `∑ k, x (e k) = a` of the simplex. -/
@[simp high]
theorem none_mem_activeSet_simplex_iff {a : ℝ} {x : StrongDual ℝ (κ → ℝ)} :
    none ∈ activeSet (facetPairing ((Int.castAddHom ℝ).compLeft κ) (simplexNormal κ))
      (simplexSupport a) x ↔ ∑ k, x (Pi.single k 1) = a := by
  rw [← weightedSimplexNormal_one, none_mem_activeSet_weightedSimplex_iff]
  simp

/-- The coordinate facet `x (e k) = 0` of the simplex. -/
theorem some_mem_activeSet_simplex_iff {a : ℝ} {x : StrongDual ℝ (κ → ℝ)} {k : κ} :
    some k ∈ activeSet (facetPairing ((Int.castAddHom ℝ).compLeft κ) (simplexNormal κ))
      (simplexSupport a) x ↔ x (Pi.single k 1) = 0 := by
  rw [← weightedSimplexNormal_one, some_mem_activeSet_weightedSimplex_iff]

/-- No point lies on all the facets of the standard simplex of nonzero size. -/
theorem activeSet_simplex_ne_univ {a : ℝ} (ha : a ≠ 0) (x : StrongDual ℝ (κ → ℝ)) :
    activeSet (facetPairing ((Int.castAddHom ℝ).compLeft κ) (simplexNormal κ))
      (simplexSupport a) x ≠ univ := by
  intro h
  have hsum := none_mem_activeSet_simplex_iff.1 (h ▸ mem_univ none)
  have hk (k : κ) : x (Pi.single k 1) = 0 := some_mem_activeSet_simplex_iff.1 (h ▸ mem_univ _)
  simp only [hk, Finset.sum_const_zero] at hsum
  exact ha hsum.symm

/-- Up to the depth `a`, the simplex `{0 ≤ x(eₖ), ∑ k, x(eₖ) ≤ ε}` at the corner `0` of the
simplex of size `a` lies in it. -/
theorem mem_facetPolyhedron_simplex_of_sum_le {a ε : ℝ} (hεa : ε ≤ a) {x : StrongDual ℝ (κ → ℝ)}
    (hxs : ∀ j ∈ (Finset.univ.map .some : Finset (Option κ)),
      simplexSupport a j ≤ x ((Int.castAddHom ℝ).compLeft κ (simplexNormal κ j)))
    (hxε : ∑ j ∈ (Finset.univ.map .some : Finset (Option κ)),
      (x ((Int.castAddHom ℝ).compLeft κ (simplexNormal κ j)) - simplexSupport a j) ≤ ε) :
    x ∈ facetPolyhedron ((Int.castAddHom ℝ).compLeft κ) (simplexNormal κ) (simplexSupport a) := by
  have hu (k : κ) :
      (Int.castAddHom ℝ).compLeft κ (simplexNormal κ (some k)) = Pi.single k 1 := by
    simp
  simp only [Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.some_apply,
    forall_exists_index, forall_apply_eq_imp_iff, hu, simplexSupport_some] at hxs
  simp only [Finset.sum_map, Function.Embedding.some_apply, hu, simplexSupport_some,
    sub_zero] at hxε
  exact mem_facetPolyhedron_simplex_iff.2 ⟨hxs, hxε.trans hεa⟩

/-- **The simplex is bounded.** Its points have norm at most `|a|`. -/
theorem isBounded_facetPolyhedron_simplex (a : ℝ) :
    Bornology.IsBounded
      (facetPolyhedron ((Int.castAddHom ℝ).compLeft κ) (simplexNormal κ) (simplexSupport a)) := by
  rw [← weightedSimplexNormal_one]
  exact isBounded_facetPolyhedron_weightedSimplex (fun _ ↦ one_ne_zero) a

/-- **The vertices of the standard simplex.** For `a > 0`, the vertices are `0` and the points
`a e k*`, where `e k*` is the `k`-th coordinate functional. -/
theorem mem_extremePoints_facetPolyhedron_simplex_iff {a : ℝ} (ha : 0 < a)
    {x : StrongDual ℝ (κ → ℝ)} :
    x ∈ (facetPolyhedron ((Int.castAddHom ℝ).compLeft κ) (simplexNormal κ)
        (simplexSupport a)).extremePoints ℝ ↔
      x = 0 ∨ ∃ k, x = a • ContinuousLinearMap.proj k := by
  rw [← weightedSimplexNormal_one,
    mem_extremePoints_facetPolyhedron_weightedSimplex_iff (w := 1) (fun _ ↦ one_ne_zero) ha]
  simp

/-- **The standard simplex has `#κ + 1` vertices**: for `a > 0`, the vertex `0` and the `#κ`
distinct points `a e k*`. -/
theorem ncard_extremePoints_facetPolyhedron_simplex {a : ℝ} (ha : 0 < a) :
    ((facetPolyhedron ((Int.castAddHom ℝ).compLeft κ) (simplexNormal κ)
        (simplexSupport a)).extremePoints ℝ).ncard = Fintype.card κ + 1 := by
  let f : κ → StrongDual ℝ (κ → ℝ) := fun k ↦ a • ContinuousLinearMap.proj k
  have hf (k m : κ) : f k (Pi.single m 1) = if k = m then a else 0 := by
    simp [f, Pi.single_apply]
  have hinj : Function.Injective f := fun k m h ↦
    (by simpa [hf, ha.ne'] using congrArg (· (Pi.single k 1)) h : m = k).symm
  have hS : (facetPolyhedron ((Int.castAddHom ℝ).compLeft κ) (simplexNormal κ)
      (simplexSupport a)).extremePoints ℝ = insert 0 (range f) := by
    ext x
    rw [mem_extremePoints_facetPolyhedron_simplex_iff ha, mem_insert_iff, mem_range]
    simp only [f, eq_comm (b := x)]
  rw [hS, ncard_insert_of_notMem, ncard_range_of_injective hinj, Nat.card_eq_fintype_card]
  rintro ⟨k, hk⟩
  simpa [hf, ha.ne'] using congrArg (· (Pi.single k 1)) hk

/-- **A point only on the slanted facet.** For `a > 0` and `κ` nonempty, the barycentre of the
facet `∑ k, x (e k) = a` of the simplex lies on no other facet. -/
theorem exists_activeSet_simplex_eq_none [Nonempty κ] {a : ℝ} (ha : 0 < a) :
    ∃ x ∈ facetPolyhedron ((Int.castAddHom ℝ).compLeft κ) (simplexNormal κ) (simplexSupport a),
      activeSet (facetPairing ((Int.castAddHom ℝ).compLeft κ) (simplexNormal κ))
        (simplexSupport a) x = {none} := by
  rw [← weightedSimplexNormal_one]
  exact exists_activeSet_weightedSimplex_eq_none ha fun _ ↦ one_ne_zero

/-- **A point only on a coordinate facet.** For `b > 0` with `(#κ - 1) b < a`, the point of the
simplex of size `a` with the coordinate `x (e k) = 0` and all other coordinates equal to `b` lies on
the facet `x (e k) = 0` and on no other facet. Its coordinates sum to `(#κ - 1) b`. -/
theorem exists_activeSet_simplex_eq_some {a b : ℝ} (hb : 0 < b) (k : κ)
    (hba : (Fintype.card κ - 1) * b < a) :
    ∃ x ∈ facetPolyhedron ((Int.castAddHom ℝ).compLeft κ) (simplexNormal κ) (simplexSupport a),
      activeSet (facetPairing ((Int.castAddHom ℝ).compLeft κ) (simplexNormal κ))
          (simplexSupport a) x = {some k} ∧
        ∑ m, x (Pi.single m 1) = (Fintype.card κ - 1) * b := by
  rw [← weightedSimplexNormal_one]
  obtain ⟨x, hxP, hx, hsum⟩ :=
    exists_activeSet_weightedSimplex_eq_some (w := 1) hb k (by simpa using hba)
  exact ⟨x, hxP, hx, by simpa using hsum⟩

/-- **The standard simplex is a Delzant polytope.** For `a > 0` and `κ` nonempty, the simplex
`{x | 0 ≤ x (e k), ∑ k, x (e k) ≤ a}` cut out by the normals `e k` and `-1` of `ℤ^κ` is a Delzant
polytope: the moment polytope of `ℂPⁿ` for `n = #κ`. -/
theorem isDelzant_simplex [Nonempty κ] {a : ℝ} (ha : 0 < a) :
    IsDelzant ((Int.castAddHom ℝ).compLeft κ) (simplexNormal κ) (simplexSupport a) := by
  rw [← weightedSimplexNormal_one]
  exact (isDelzant_weightedSimplex_iff ha fun _ ↦ one_ne_zero).2 fun _ ↦ rfl

/-! ### The edge vectors -/

/-- At the vertex `0` of the simplex, the slanted facet `∑ k, x (e k) = a` is not active. -/
theorem none_notMem_activeSet_simplex_zero {a : ℝ} (ha : a ≠ 0) :
    none ∉ activeSet (facetPairing ((Int.castAddHom ℝ).compLeft κ) (simplexNormal κ))
      (simplexSupport a) 0 := by
  rw [← weightedSimplexNormal_one, activeSet_weightedSimplex_zero ha]
  simp

/-- The corner `0` of the simplex is where its coordinate facets meet. -/
theorem coe_map_some_eq_activeSet_simplex_zero {a : ℝ} (ha : a ≠ 0) :
    ((Finset.univ.map .some : Finset (Option κ)) : Set (Option κ)) =
      activeSet (facetPairing ((Int.castAddHom ℝ).compLeft κ) (simplexNormal κ))
        (simplexSupport a) 0 := by
  ext o
  cases o with
  | none => exact iff_of_false (by simp) (none_notMem_activeSet_simplex_zero ha)
  | some k => exact iff_of_true (by simp) (some_mem_activeSet_simplex_iff.2 (by simp))

/-- The facets of the simplex active at the vertex `a e p*`: all of them except the coordinate
facet `x (e p) = 0`. -/
theorem mem_activeSet_simplex_smul_proj_iff {a : ℝ} (ha : a ≠ 0) {p : κ} {o : Option κ} :
    o ∈ activeSet (facetPairing ((Int.castAddHom ℝ).compLeft κ) (simplexNormal κ))
      (simplexSupport a) (a • ContinuousLinearMap.proj p) ↔ o ≠ some p := by
  simpa using
    congrArg (o ∈ ·) (activeSet_weightedSimplex_smul_proj (w := 1) ha (p := p) one_ne_zero)

/-- At the vertex `0` of the standard simplex, the edge vector indexed by (leaving) the facet
`x (e k) ≥ 0` is the coordinate functional `e k*`, the edge towards `a e k*`. -/
theorem edgeBasis_simplex_zero {a : ℝ} (ha : a ≠ 0)
    (hi : IsIntegralLattice ((Int.castAddHom ℝ).compLeft κ))
    (hv : IsSmoothVertex ((Int.castAddHom ℝ).compLeft κ) (simplexNormal κ) (simplexSupport a) 0)
    (e : activeSet (facetPairing ((Int.castAddHom ℝ).compLeft κ) (simplexNormal κ))
      (simplexSupport a) 0) {k : κ} (he : e.val = some k) :
    hv.edgeBasis hi e = ContinuousLinearMap.proj k := by
  classical
  refine ((hv.eq_edgeBasis_iff _ e _).2 fun ⟨j, hj⟩ ↦ ?_).symm
  cases j with
  | none => exact absurd hj (none_notMem_activeSet_simplex_zero ha)
  | some l => simp [Subtype.ext_iff, he, simplexNormal_some, Pi.single_apply]

/-- At the vertex `a e p*` of the standard simplex, the edge vector indexed by (leaving) the
slanted facet is `-e p*`, the edge towards `0`. -/
theorem edgeBasis_simplex_smul_proj_none {a : ℝ} (ha : a ≠ 0) {p : κ}
    (hi : IsIntegralLattice ((Int.castAddHom ℝ).compLeft κ))
    (hv : IsSmoothVertex ((Int.castAddHom ℝ).compLeft κ) (simplexNormal κ) (simplexSupport a)
      (a • ContinuousLinearMap.proj p))
    (e : activeSet (facetPairing ((Int.castAddHom ℝ).compLeft κ) (simplexNormal κ))
      (simplexSupport a) (a • ContinuousLinearMap.proj p)) (he : e.val = none) :
    hv.edgeBasis hi e = -ContinuousLinearMap.proj p := by
  classical
  refine ((hv.eq_edgeBasis_iff _ e _).2 fun ⟨j, hj⟩ ↦ ?_).symm
  cases j with
  | none => simp [Subtype.ext_iff, he, simplexNormal_none]
  | some l =>
    have hlp : l ≠ p := fun h ↦ (mem_activeSet_simplex_smul_proj_iff ha).1 hj (h ▸ rfl)
    simp [Subtype.ext_iff, he, simplexNormal_some, hlp.symm]

/-- At the vertex `a e p*` of the standard simplex, the edge vector indexed by (leaving) the facet
`x (e k) ≥ 0`, `k ≠ p`, is `e k* - e p*`, the edge in the slanted facet towards `a e k*`. -/
theorem edgeBasis_simplex_smul_proj_some {a : ℝ} (ha : a ≠ 0) {p : κ}
    (hi : IsIntegralLattice ((Int.castAddHom ℝ).compLeft κ))
    (hv : IsSmoothVertex ((Int.castAddHom ℝ).compLeft κ) (simplexNormal κ) (simplexSupport a)
      (a • ContinuousLinearMap.proj p))
    (e : activeSet (facetPairing ((Int.castAddHom ℝ).compLeft κ) (simplexNormal κ))
      (simplexSupport a) (a • ContinuousLinearMap.proj p)) {k : κ} (he : e.val = some k) :
    hv.edgeBasis hi e =
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ ↦ ℝ) k -
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ ↦ ℝ) p := by
  classical
  refine ((hv.eq_edgeBasis_iff _ e _).2 fun ⟨j, hj⟩ ↦ ?_).symm
  cases j with
  | none => simp [Subtype.ext_iff, he, simplexNormal_none]
  | some l =>
    have hlp : l ≠ p := fun h ↦ (mem_activeSet_simplex_smul_proj_iff ha).1 hj (h ▸ rfl)
    simp [Subtype.ext_iff, he, simplexNormal_some, hlp.symm, Pi.single_apply]

/-! ### The real normals -/

/-- The combination `∑ o, t_o u_o` of the real normals of the standard simplex is the vector
`(t_(some k) - t_none)_k`. -/
theorem linearCombination_simplexNormal (t : Option κ → ℝ) :
    Fintype.linearCombination ℝ (fun o ↦ (Int.castAddHom ℝ).compLeft κ (simplexNormal κ o)) t =
      fun k ↦ t (some k) - t none := by
  rw [← weightedSimplexNormal_one, linearCombination_weightedSimplexNormal]
  simp only [Pi.one_apply, Nat.cast_one, one_mul]

/-- The combination `∑ o, t_o u_o` of the real normals of the standard simplex has coordinates
`t_(some k) - t_none`. -/
theorem linearCombination_simplexNormal_apply (t : Option κ → ℝ) (k : κ) :
    Fintype.linearCombination ℝ (fun o ↦ (Int.castAddHom ℝ).compLeft κ (simplexNormal κ o)) t k =
      t (some k) - t none := by
  rw [linearCombination_simplexNormal]

/-- **The real normals of the standard simplex span `ℝ^κ`**, since the coordinate vectors are among
them. This is the hypothesis under which the Delzant quotient carries its reduced moment map. -/
theorem surjective_linearCombination_simplexNormal :
    Function.Surjective (Fintype.linearCombination ℝ
      fun o ↦ (Int.castAddHom ℝ).compLeft κ (simplexNormal κ o)) := fun v ↦
  ⟨fun o ↦ o.elim 0 v, funext fun k ↦ by
    rw [linearCombination_simplexNormal_apply, Option.elim_some, Option.elim_none, sub_zero]⟩

end TauCeti.Toric
