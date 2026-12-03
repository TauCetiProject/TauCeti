/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Toric.Algebraic.Fan.Hirzebruch
public import TauCeti.Geometry.Toric.Delzant.Hirzebruch
public import TauCeti.Geometry.Toric.Delzant.NormalFan.Basic

/-!
# The normal fan of a Hirzebruch trapezoid

For an integer `k` and reals `0 < b`, `0 < a` with `k b < a`, the Hirzebruch trapezoid

`Δ = {x ∈ (ℝ²)* | 0 ≤ x(e₁), 0 ≤ x(e₂) ≤ b, x(e₁) + k x(e₂) ≤ a}`

in the standard lattice `ℤ² ⊂ ℝ²` is a Delzant polytope (`TauCeti.Toric.isDelzant_hirzebruch`),
the moment polytope of the Hirzebruch surface `H_k`. This file proves that its normal fan
(`TauCeti.Toric.IsDelzant.normalFan`) is the fan `TauCeti.Toric.Fan.hirzebruch` of the Hirzebruch
surface `H_k` for the standard basis of `ℤ²` (`TauCeti.Toric.normalFan_hirzebruch`). This is the
combinatorial side of the comparison between the symplectic toric manifold that Delzant's
construction attaches to `Δ` and the toric variety of that fan.

The ray generators `e₁`, `e₂`, `-e₂`, `-e₁ - k e₂` of the fan are the inward facet normals of `Δ`
(`TauCeti.Toric.hirzebruchGenerator_basisFun`), so the normal cone at a point of `Δ` is the cone of
the fan indexed by the facets through that point (`TauCeti.Toric.normalCone_hirzebruch`). The
opposite edges `{x(e₂) = 0}` and `{x(e₂) = b}` of `Δ` never meet, and neither do `{x(e₁) = 0}` and
`{x(e₁) + k x(e₂) = a}`, so these index sets contain no pair of nonadjacent rays. Conversely every
such index set lies in the set of facets through one of the four vertices, whose normal cone has
the corresponding cone as a face.

## Main results

* `TauCeti.Toric.normalCone_hirzebruch`: the normal cone at a point is the cone of the fan indexed
  by the facets through it.
* `TauCeti.Toric.normalFan_hirzebruch`: the normal fan of the Hirzebruch trapezoid is the fan of
  the Hirzebruch surface.

## References

* W. Fulton, *Introduction to Toric Varieties*, Annals of Mathematics Studies 131, Princeton
  University Press, 1993, Sections 1.1 and 1.5.
* D. Cox, J. Little and H. Schenck, *Toric Varieties*, Graduate Studies in Mathematics 124,
  American Mathematical Society, 2011, Example 3.1.16 and Section 2.3.
-/

public section

open Set

namespace TauCeti.Toric

variable {k : ℤ} {a b : ℝ}

/-- For the standard basis of `ℤ²`, the ray generators of the fan of a Hirzebruch surface are the
inward facet normals `(1, 0)`, `(0, 1)`, `(0, -1)`, `(-1, -k)` of the Hirzebruch trapezoid. -/
@[simp]
theorem hirzebruchGenerator_basisFun (k : ℤ) :
    hirzebruchGenerator (Pi.basisFun ℤ (Fin 2)) k = hirzebruchNormal k := by
  ext j l
  fin_cases j <;> fin_cases l <;> simp [hirzebruchNormal_def]

/-- The normal cone of the Hirzebruch trapezoid at a point is the cone of the fan of the Hirzebruch
surface indexed by the facets through that point. -/
theorem normalCone_hirzebruch (x : StrongDual ℝ (Fin 2 → ℝ)) :
    normalCone ((Int.castAddHom ℝ).compLeft (Fin 2)) (hirzebruchNormal k)
        (hirzebruchSupport a b) x =
      hirzebruchCone (Pi.basisFun ℤ (Fin 2)) k ((Int.castAddHom ℝ).compLeft (Fin 2))
        (activeSet (facetPairing ((Int.castAddHom ℝ).compLeft (Fin 2)) (hirzebruchNormal k))
          (hirzebruchSupport a b) x) := by
  rw [normalCone_def, hirzebruchCone_def, hirzebruchGenerator_basisFun, image_image]

/-- The facets through a point of the Hirzebruch trapezoid contain neither of the pairs `{1, 2}`
and `{0, 3}` of opposite edges. -/
private theorem activeSet_hirzebruch_nonadjacent (hb : 0 < b) (ha : 0 < a) (hab : k * b < a)
    {x : StrongDual ℝ (Fin 2 → ℝ)}
    (hx : x ∈ facetPolyhedron ((Int.castAddHom ℝ).compLeft (Fin 2)) (hirzebruchNormal k)
      (hirzebruchSupport a b)) :
    let A := activeSet (facetPairing ((Int.castAddHom ℝ).compLeft (Fin 2)) (hirzebruchNormal k))
      (hirzebruchSupport a b) x
    (1 ∉ A ∨ 2 ∉ A) ∧ (0 ∉ A ∨ 3 ∉ A) := by
  refine ⟨not_and_or.1 fun ⟨h₁, h₂⟩ ↦ ?_, not_and_or.1 fun ⟨h₀, h₃⟩ ↦ ?_⟩
  · rw [one_mem_activeSet_hirzebruch_iff] at h₁
    rw [two_mem_activeSet_hirzebruch_iff] at h₂
    exact hb.ne' (h₂.symm.trans h₁)
  · rw [zero_mem_activeSet_hirzebruch_iff] at h₀
    rw [three_mem_activeSet_hirzebruch_iff, h₀, zero_add] at h₃
    exact (intCast_mul_lt_of_mem_facetPolyhedron_hirzebruch ha hab hx).ne h₃

/-- A set of facets of the Hirzebruch trapezoid containing neither of the pairs `{1, 2}` and
`{0, 3}` of opposite edges passes through one of the four vertices. -/
private theorem exists_subset_activeSet_hirzebruch (hb : 0 < b) (ha : 0 < a) (hab : k * b < a)
    {S : Set (Fin 4)} (hS : (1 ∉ S ∨ 2 ∉ S) ∧ (0 ∉ S ∨ 3 ∉ S)) :
    ∃ x ∈ facetPolyhedron ((Int.castAddHom ℝ).compLeft (Fin 2)) (hirzebruchNormal k)
        (hirzebruchSupport a b),
      S ⊆ activeSet (facetPairing ((Int.castAddHom ℝ).compLeft (Fin 2)) (hirzebruchNormal k))
        (hirzebruchSupport a b) x := by
  obtain ⟨h₁₂, h₀₃⟩ := hS
  rcases h₁₂ with h₁ | h₂ <;> rcases h₀₃ with h₀ | h₃
  · -- `S ⊆ {2, 3}`: the vertex `(a - k b, b)`.
    refine ⟨(a - k * b) • ContinuousLinearMap.proj 0 + b • ContinuousLinearMap.proj 1,
      mem_facetPolyhedron_hirzebruch_iff.2 ?_, fun j hj ↦ ?_⟩
    · refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> linarith
    · fin_cases j
      · exact absurd hj h₀
      · exact absurd hj h₁
      · exact two_mem_activeSet_hirzebruch_iff.2 (by simp)
      · exact three_mem_activeSet_hirzebruch_iff.2 (by simp)
  · -- `S ⊆ {0, 2}`: the vertex `(0, b)`.
    refine ⟨b • ContinuousLinearMap.proj 1, mem_facetPolyhedron_hirzebruch_iff.2
      (by simp [hb.le, hab.le]), fun j hj ↦ ?_⟩
    fin_cases j
    · exact zero_mem_activeSet_hirzebruch_iff.2 (by simp)
    · exact absurd hj h₁
    · exact two_mem_activeSet_hirzebruch_iff.2 (by simp)
    · exact absurd hj h₃
  · -- `S ⊆ {1, 3}`: the vertex `(a, 0)`.
    refine ⟨a • ContinuousLinearMap.proj 0, mem_facetPolyhedron_hirzebruch_iff.2
      (by simp [hb.le, ha.le]), fun j hj ↦ ?_⟩
    fin_cases j
    · exact absurd hj h₀
    · exact one_mem_activeSet_hirzebruch_iff.2 (by simp)
    · exact absurd hj h₂
    · exact three_mem_activeSet_hirzebruch_iff.2 (by simp)
  · -- `S ⊆ {0, 1}`: the vertex `(0, 0)`.
    refine ⟨0, mem_facetPolyhedron_hirzebruch_iff.2 (by simp [hb.le, ha.le]), fun j hj ↦ ?_⟩
    fin_cases j
    · exact zero_mem_activeSet_hirzebruch_iff.2 (by simp)
    · exact one_mem_activeSet_hirzebruch_iff.2 (by simp)
    · exact absurd hj h₂
    · exact absurd hj h₃

/-- **The normal fan of a Hirzebruch trapezoid.** For `0 < b`, `0 < a` and `k b < a`, the normal
fan of the trapezoid `{0 ≤ x(e₁), 0 ≤ x(e₂) ≤ b, x(e₁) + k x(e₂) ≤ a}` in the lattice `ℤ²` is the
fan of the Hirzebruch surface `H_k`, with rays `e₁`, `e₂`, `-e₂`, `-e₁ - k e₂`. -/
theorem normalFan_hirzebruch (hb : 0 < b) (ha : 0 < a) (hab : k * b < a) :
    (isDelzant_hirzebruch hb ha hab).normalFan (isIntegralLattice_intCast 2) =
      Fan.hirzebruch (Pi.basisFun ℤ (Fin 2)) k (isIntegralLattice_intCast 2) := by
  refine Fan.ext (Set.ext fun σ ↦ ?_)
  rw [IsDelzant.mem_normalFan_cones_iff, Fan.mem_hirzebruch_cones]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, activeSet_hirzebruch_nonadjacent hb ha hab hx, (normalCone_hirzebruch x).symm⟩
  · rintro ⟨S, hS, rfl⟩
    -- The cone indexed by `S` is a face of the normal cone at a vertex, a cone of the normal fan.
    obtain ⟨x, hx, hSx⟩ := exists_subset_activeSet_hirzebruch hb ha hab hS
    have hface := isFaceOf_hirzebruchCone (Pi.basisFun ℤ (Fin 2)) k
      ((isIntegralLattice_intCast 2).linearIndependent_basis _)
      (activeSet_hirzebruch_nonadjacent hb ha hab hx) hSx
    rw [← normalCone_hirzebruch] at hface
    have hΔ := isDelzant_hirzebruch hb ha hab
    exact (hΔ.mem_normalFan_cones_iff _).1 (Fan.mem_of_isFaceOf _
      (hΔ.normalCone_mem_normalFan_cones (isIntegralLattice_intCast 2) hx) hface)

end TauCeti.Toric
