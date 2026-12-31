/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Toric.Algebraic.Fan.Divisor.NonvanishingLocus
public import TauCeti.Geometry.Toric.Delzant.NormalFan.Basic

/-!
# The divisor of a lattice Delzant polytope

Let `P = {x ∈ V* | k j ≤ ⟨x, u j⟩ for every j}` be a Delzant polytope whose support constants
`k j` are integers, a *lattice* Delzant polytope. Its normal fan `Σ_P`
(`TauCeti.Toric.IsDelzant.normalFan`) is complete and regular, and its rays are the facets of `P`
(`TauCeti.Toric.IsDelzant.facetRayEquiv`). The *divisor of the polytope* is the invariant divisor
`D_P = ∑_j -k j D_j` on `Σ_P`, the sum running over the facets, that is, over the rays of `Σ_P`
(`TauCeti.Toric.IsDelzant.polytopeDivisor`). Since `k j` is the minimum of `⟨·, u j⟩` over `P`,
the coefficient of `D_P` at a ray `ρ` is `-h_P(v_ρ)`, where `h_P(v) = min_{x ∈ P} ⟨x, v⟩` is the
support function of `P` and `v_ρ` the primitive generator of `ρ`
(`TauCeti.Toric.IsDelzant.isLeast_neg_polytopeDivisor`).

This is the divisor whose line bundle embeds the toric variety of `Σ_P` into projective space by
the lattice points of `P`. This file proves the combinatorial input of that embedding:

* **Weights.** The character weights `W(D_P)` are exactly the lattice points of `P`
  (`TauCeti.Toric.IsDelzant.mem_divisorWeights_polytopeDivisor_iff_mem_facetPolyhedron`), so the
  global sections of `O(D_P)` are spanned by the characters `χ^m` for `m ∈ P ∩ M`.
* **Lattice vertices.** Every vertex of `P` is a lattice point
  (`TauCeti.Toric.IsSmoothVertex.exists_realCharacter_eq`): the facets through it have normals
  forming a lattice basis and integral support constants.
* **Local Cartier characters.** A lattice point `m` of `P` satisfies the Cartier equations
  `⟨m, v_ρ⟩ = -(D_P)_ρ` on the rays of the normal cone at `m`
  (`TauCeti.Toric.IsDelzant.apply_primitiveGenerator_eq_neg_polytopeDivisor`). Taking for `m` a
  vertex `w`, the character `χ^w` generates `O(D_P)` on the affine chart of the maximal cone `σ_w`
  (`TauCeti.Toric.IsDelzant.opensRange_affineChartι_le_nonvanishingLocus_polytopeDivisor`).
* **Generation.** Over every commutative ring `R`, the character sections `χ^m`, `m ∈ P ∩ M`,
  generate the line bundle `O(D_P)` on the toric scheme `X_{Σ_P,R}`
  (`TauCeti.Toric.IsDelzant.iSup_nonvanishingLocus_polytopeDivisor_eq_top`).

## Main definitions

* `TauCeti.Toric.IsDelzant.polytopeDivisor`: the divisor `D_P` of a lattice Delzant polytope on
  its normal fan.

## References

* W. Fulton, *Introduction to Toric Varieties*, Annals of Mathematics Studies 131, Princeton
  University Press, 1993, §§1.5 and 3.4.
* D. Cox, J. Little and H. Schenck, *Toric Varieties*, Graduate Studies in Mathematics 124,
  American Mathematical Society, 2011, §4.2 (the divisor of a polytope), Proposition 4.3.3 and
  Theorem 6.1.7.
-/

public section

noncomputable section

open Set AlgebraicGeometry

namespace TauCeti.Toric

/-! ### Lattice vertices -/

/-- **Smooth vertices with integral support constants are lattice points.** At a smooth vertex
`v` of a facet presentation with integer support constants `k j`, the normals of the facets
through `v` form a basis of the lattice `N` and `v` takes the integer value `k j` on each of them,
so `v` is the real extension of an integral character. -/
theorem IsSmoothVertex.exists_realCharacter_eq {ι N V : Type*} [AddCommGroup N]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {i : N →+ V} {u : ι → N} {k : ι → ℤ}
    {v : StrongDual ℝ V} (hv : IsSmoothVertex i u (fun j ↦ (k j : ℝ)) v)
    (hi : IsIntegralLattice i) : ∃ m : N →+ ℤ, hi.realCharacter m = v := by
  classical
  have := hi.finite
  have := Module.Finite.finite_basis hv.basis
  have := Fintype.ofFinite (activeSet (facetPairing i u) (fun j ↦ (k j : ℝ)) v)
  refine hi.exists_realCharacter_eq_iff.2 fun n ↦ ⟨∑ j, hv.basis.repr n j * k j, ?_⟩
  conv_lhs => rw [← hv.basis.sum_repr n]
  simp only [ContinuousLinearMap.coe_coe, map_sum, map_zsmul, hv.basis_apply, zsmul_eq_mul,
    Int.cast_sum, Int.cast_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mem_activeSet_facetPairing.1 j.property]

namespace IsDelzant

/-! ### The divisor and its character weights -/

section Weights

variable {ι N V : Type*} [Finite ι] [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {i : N →+ V} {u : ι → N} {k : ι → ℤ} (hΔ : IsDelzant i u fun j ↦ (k j : ℝ))
  (hi : IsIntegralLattice i)

include hΔ

/-- The *divisor of a lattice Delzant polytope* `P = {x | k j ≤ ⟨x, u j⟩ for every j}` on its
normal fan: the invariant divisor `D_P` whose coefficient at the ray of the facet `j` is `-k j`.
This is `-h_P(v_ρ)` at each ray `ρ`, for the support function `h_P` of `P`
(`TauCeti.Toric.IsDelzant.isLeast_neg_polytopeDivisor`). -/
def polytopeDivisor : (hΔ.normalFan hi).Ray → ℤ :=
  fun ρ ↦ -k ((hΔ.facetRayEquiv hi).symm ρ)

/-- The coefficient of the divisor of the polytope at a ray is minus the support constant of the
facet of the ray. -/
theorem polytopeDivisor_apply (ρ : (hΔ.normalFan hi).Ray) :
    hΔ.polytopeDivisor hi ρ = -k ((hΔ.facetRayEquiv hi).symm ρ) :=
  (rfl)

/-- The coefficient of the divisor of the polytope at the ray of a facet is minus the support
constant of the facet. -/
@[simp]
theorem polytopeDivisor_facetRay (j : ι) : hΔ.polytopeDivisor hi (hΔ.facetRay hi j) = -k j := by
  rw [polytopeDivisor_apply, ← facetRayEquiv_apply, Equiv.symm_apply_apply]

/-- **The coefficients of the divisor of the polytope are the support function.** The minimum of
the pairing with the primitive generator `v_ρ` of a ray of the normal fan over the polytope is
minus the coefficient of `D_P` at `ρ`: the coefficient is `-h_P(v_ρ)`. -/
theorem isLeast_neg_polytopeDivisor (ρ : (hΔ.normalFan hi).Ray) :
    IsLeast ((fun x : StrongDual ℝ V ↦ x (i ρ.primitiveGenerator)) ''
      facetPolyhedron i u fun j ↦ (k j : ℝ)) (-hΔ.polytopeDivisor hi ρ : ℤ) := by
  obtain ⟨j, rfl⟩ := (hΔ.facetRayEquiv hi).surjective ρ
  rw [facetRayEquiv_apply, polytopeDivisor_facetRay, neg_neg, primitiveGenerator_facetRay]
  obtain ⟨x, hx, hxj⟩ := hΔ.irredundant j
  refine ⟨⟨x, hx, mem_activeSet_facetPairing.1 (hxj ▸ mem_singleton j)⟩, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact mem_facetPolyhedron.1 hy j

/-- The character weights of the divisor of the polytope are the characters `m` with
`k j ≤ ⟨m, u j⟩` for every facet `j`. -/
theorem mem_divisorWeights_polytopeDivisor_iff {m : N →+ ℤ} :
    m ∈ (hΔ.normalFan hi).divisorWeights (hΔ.polytopeDivisor hi) ↔ ∀ j, k j ≤ m (u j) := by
  rw [Fan.mem_divisorWeights, ← (hΔ.facetRayEquiv hi).forall_congr_right]
  simp

/-- **The character weights of the divisor of a polytope are its lattice points.** A character
`m` is a weight of `D_P` exactly when its real extension lies in `P`. -/
theorem mem_divisorWeights_polytopeDivisor_iff_mem_facetPolyhedron {m : N →+ ℤ}
    {x : StrongDual ℝ V} (hx : hi.realCharacter m = x) :
    m ∈ (hΔ.normalFan hi).divisorWeights (hΔ.polytopeDivisor hi) ↔
      x ∈ facetPolyhedron i u fun j ↦ (k j : ℝ) := by
  rw [hΔ.mem_divisorWeights_polytopeDivisor_iff, mem_facetPolyhedron]
  refine forall_congr' fun j ↦ ?_
  rw [← ContinuousLinearMap.coe_coe x, ← hx, IsIntegralLattice.realCharacter_apply, Int.cast_le]

/-! ### Local Cartier characters -/

/-- **Lattice points are local Cartier characters.** A lattice point `m` of the polytope satisfies
the Cartier equations `⟨m, v_ρ⟩ = -(D_P)_ρ` on the rays `ρ` of the normal fan contained in the
normal cone at `m`: such a ray is the ray of a facet through `m`. -/
theorem apply_primitiveGenerator_eq_neg_polytopeDivisor {m : N →+ ℤ} {x : StrongDual ℝ V}
    (hx : hi.realCharacter m = x) (hxP : x ∈ facetPolyhedron i u fun j ↦ (k j : ℝ))
    {ρ : (hΔ.normalFan hi).Ray}
    (hρ : ρ.toCone.val ≤ normalCone i u (fun j ↦ (k j : ℝ)) x) :
    m ρ.primitiveGenerator = -hΔ.polytopeDivisor hi ρ := by
  obtain ⟨j, rfl⟩ := (hΔ.facetRayEquiv hi).surjective ρ
  rw [facetRayEquiv_apply] at hρ ⊢
  rw [polytopeDivisor_facetRay, neg_neg, primitiveGenerator_facetRay, ← Int.cast_inj (α := ℝ),
    ← IsIntegralLattice.realCharacter_apply hi, hx, ContinuousLinearMap.coe_coe]
  exact mem_activeSet_facetPairing.1 ((hΔ.toCone_facetRay_le_normalCone_iff hi hxP).1 hρ)

/-- **Every cone of the normal fan has a local Cartier character among the weights.** For each
cone `σ` of the normal fan there is a lattice point `m` of the polytope, namely a vertex whose
normal cone contains `σ`, satisfying the Cartier equations `⟨m, v_ρ⟩ = -(D_P)_ρ` on the rays of
`σ`. -/
theorem exists_mem_divisorWeights_polytopeDivisor_forall_ray_le_eq_neg
    (σ : (hΔ.normalFan hi).cones) :
    ∃ m ∈ (hΔ.normalFan hi).divisorWeights (hΔ.polytopeDivisor hi),
      ∀ ρ : (hΔ.normalFan hi).Ray, ρ.toCone ≤ σ →
        m ρ.primitiveGenerator = -hΔ.polytopeDivisor hi ρ := by
  have := hi.finiteDimensional
  obtain ⟨y, hy, hyσ⟩ := (hΔ.mem_normalFan_cones_iff hi).1 σ.property
  obtain ⟨v, hv, hyv⟩ := exists_mem_extremePoints_activeSet_subset hΔ.isCompact hy
  obtain ⟨m, hm⟩ := (hΔ.isSmoothVertex v hv).exists_realCharacter_eq hi
  refine ⟨m, (hΔ.mem_divisorWeights_polytopeDivisor_iff_mem_facetPolyhedron hi hm).2
    (extremePoints_subset hv), fun ρ hρ ↦ ?_⟩
  refine hΔ.apply_primitiveGenerator_eq_neg_polytopeDivisor hi hm (extremePoints_subset hv) ?_
  exact (Subtype.coe_le_coe.2 hρ).trans (hyσ ▸ normalCone_mono hyv)

end Weights

/-! ### The line bundle of the polytope -/

section LineBundle

universe u

variable (R : Type u) [CommRing R] {ι : Type*} [Finite ι] {N V : Type u} [AddCommGroup N]
  [NormedAddCommGroup V] [NormedSpace ℝ V] {i : N →+ V} {u : ι → N}

/-- Every invariant divisor on the normal fan of a Delzant polytope gives an invertible sheaf,
since the normal fan is regular. -/
instance isInvertible_divisorSheaf_normalFan {c : ι → ℝ} {hΔ : IsDelzant i u c}
    {hi : IsIntegralLattice i} (a : (hΔ.normalFan hi).Ray → ℤ) :
    TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible
      ((hΔ.normalFan hi).finiteFanScheme R) ((hΔ.normalFan hi).divisorSheaf R a) :=
  Fan.isInvertible_divisorSheaf_of_isRegular R _ (hΔ.isRegular_normalFan hi) a

variable {k : ι → ℤ} (hΔ : IsDelzant i u fun j ↦ (k j : ℝ)) (hi : IsIntegralLattice i)

/-- **A lattice point generates `O(D_P)` on the chart of its normal cone.** The character section
`χ^m` of a lattice point `m` of a lattice Delzant polytope generates `O(D_P)` on the whole affine
chart of the normal cone at `m`. For a vertex `w` this is the chart of the maximal cone `σ_w`. -/
theorem opensRange_affineChartι_le_nonvanishingLocus_polytopeDivisor {m : N →+ ℤ}
    {x : StrongDual ℝ V} (hm : hi.realCharacter m = x)
    (hx : x ∈ facetPolyhedron i u fun j ↦ (k j : ℝ)) :
    ((hΔ.normalFan hi).affineChartι R
        ⟨normalCone i u _ x, hΔ.normalCone_mem_normalFan_cones hi hx⟩).opensRange ≤
      ((hΔ.normalFan hi).divisorSheaf R (hΔ.polytopeDivisor hi)).nonvanishingLocus
        ((hΔ.normalFan hi).divisorSheafCharacterSection R
          ((hΔ.mem_divisorWeights_polytopeDivisor_iff_mem_facetPolyhedron hi hm).2 hx)) :=
  Fan.opensRange_affineChartι_le_nonvanishingLocus_divisorSheafCharacterSection R
    (fun _ hρ ↦ hΔ.apply_primitiveGenerator_eq_neg_polytopeDivisor hi hm hx
      (Subtype.coe_le_coe.2 hρ)) _

/-- **The lattice points of a polytope generate its line bundle.** Over every commutative ring
`R`, the character sections `χ^m` of the lattice points `m` of a lattice Delzant polytope `P`
(the weights of `D_P`, by
`TauCeti.Toric.IsDelzant.mem_divisorWeights_polytopeDivisor_iff_mem_facetPolyhedron`) generate the
line bundle `O(D_P)` on the toric scheme of the normal fan: their nonvanishing loci cover it. -/
theorem iSup_nonvanishingLocus_polytopeDivisor_eq_top :
    ⨆ m : (hΔ.normalFan hi).divisorWeights (hΔ.polytopeDivisor hi),
      ((hΔ.normalFan hi).divisorSheaf R (hΔ.polytopeDivisor hi)).nonvanishingLocus
        ((hΔ.normalFan hi).divisorSheafCharacterSection R m.property) = ⊤ :=
  Fan.iSup_nonvanishingLocus_divisorSheafCharacterSection_eq_top R
    (hΔ.exists_mem_divisorWeights_polytopeDivisor_forall_ray_le_eq_neg hi)

end LineBundle

end IsDelzant

end TauCeti.Toric
