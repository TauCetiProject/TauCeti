/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Toric.Delzant.Interior
public import TauCeti.Geometry.Toric.Delzant.Interval

/-!
# Examples: facet presentations of intervals, points and half-lines

A facet presentation in an integral lattice `i : N →+ V` lists inward normals `u j ∈ N` and
support constants `c j`, and cuts out `Δ = {x ∈ V* | c j ≤ ⟨x, u j⟩}`
(`TauCeti.Toric.facetPolyhedron`). It is Delzant (`TauCeti.Toric.IsDelzant`) when `Δ` is bounded,
the active normals at every vertex form a basis of `N`, and each facet is the only one active at
some point of `Δ`. This file works out, on the line `ℝ` with its lattice `ℤ` and in rank zero,
which of these conditions separate genuine Delzant presentations from presentations of the same
region that are not.

* **Translation.** The normals `1, -1` with supports `0, -1` give `[0, 1]`
  (`TauCeti.Toric.mem_facetPolyhedron_interval_iff`), a Delzant polytope
  (`TauCeti.Toric.isDelzant_interval`) whose interior is `(0, 1)`
  (`TauCeti.Examples.FacetPresentation.interior_unitInterval`); at each endpoint the one active
  normal is a basis of `ℤ` (`TauCeti.Examples.FacetPresentation.isSmoothVertex_unitInterval_zero`,
  `TauCeti.Examples.FacetPresentation.isSmoothVertex_unitInterval_one`). Translating by `2`
  changes the supports to `2, -3` and gives `[2, 3]`, again Delzant
  (`TauCeti.Examples.FacetPresentation.isDelzant_translatedInterval`). Changing only the second
  support to `-2` gives `[0, 2]`, which is no translate of `[0, 1]`
  (`TauCeti.Examples.FacetPresentation.facetPolyhedron_ne_vadd_unitInterval`).
* **Rank zero and the empty list.** In rank zero, in the integral lattice `ℤ⁰ ⊆ ℝ⁰`
  (`TauCeti.Toric.isIntegralLattice_intCast 0`), the empty presentation cuts out the single point
  of `(ℝ⁰)*` and is Delzant, with the empty active list and the empty basis of `ℤ⁰`, and its
  interior is that point (`TauCeti.Examples.FacetPresentation.isDelzant_rankZero`,
  `TauCeti.Examples.FacetPresentation.interior_rankZero`). On the line the empty list cuts out all
  of `ℝ*`, which is unbounded, so a finite presentation need not describe a polytope
  (`TauCeti.Examples.FacetPresentation.not_isDelzant_empty`).
* **Doubled normals.** The normals `2, -2` with supports `0, -2` cut out the same interval
  `[0, 1]`, but the active normal `2` at the endpoint `0` is not a basis of `ℤ`
  (`TauCeti.Examples.FacetPresentation.not_isSmoothVertex_doubled`), so this presentation is not
  Delzant (`TauCeti.Examples.FacetPresentation.not_isDelzant_doubled`).
* **A duplicated facet.** The normals `1, 1, -1` with supports `0, 0, -1` cut out `[0, 1]` too,
  but two constraints are active at `0`, one more than the rank of `ℤ`, so `0` is not a smooth
  vertex, and the first facet is active at no point without the second
  (`TauCeti.Examples.FacetPresentation.not_isSmoothVertex_duplicated`,
  `TauCeti.Examples.FacetPresentation.not_isDelzant_duplicated`).
* **No interior.** The normals `1, -1` with both supports `0` cut out the point `{0}`, which has
  empty interior in `ℝ*`; since a Delzant polytope has nonempty interior
  (`TauCeti.Toric.IsDelzant.interior_nonempty`), it is not Delzant
  (`TauCeti.Examples.FacetPresentation.not_isDelzant_point`).
* **No compactness.** The single inequality `0 ≤ x` cuts out the half-line `[0, ∞)`, which is
  unbounded, so it is not Delzant
  (`TauCeti.Examples.FacetPresentation.not_isDelzant_halfLine`).

Points of `ℝ* = StrongDual ℝ ℝ` are read through their value `x 1` at `1`; a functional on `ℝ`
is determined by it (`ContinuousLinearMap.ext_ring_iff`).

## References

* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Definition 28.1 and Section 28.
-/

public section

open Set Pointwise

namespace TauCeti.Examples.FacetPresentation

open TauCeti.Toric

/-- The standard lattice `ℤ ⊆ ℝ`. -/
local notation "ι₁" => Int.castAddHom ℝ

/-- The lattice `ℤ⁰ ⊆ ℝ⁰`. -/
local notation "ι₀" => AddMonoidHom.compLeft (Int.castAddHom ℝ) (Fin 0)

/-! ### The interval and its translates -/

/-- At the endpoint `0` of `[0, 1]` the active normal `1` is a basis of `ℤ`. -/
theorem isSmoothVertex_unitInterval_zero : IsSmoothVertex ι₁ ![1, -1] ![0, -1] 0 := by
  rw [isSmoothVertex_iff_span_eq_top, activeSet_interval_of_eq_zero one_ne_zero (by simp)]
  refine ⟨?_, by simp⟩
  rw [image_singleton]
  exact (Submodule.span_singleton_eq_top_iff ℤ _).2 fun n ↦ ⟨n, by simp⟩

/-- At the endpoint `1` of `[0, 1]` the active normal `-1` is a basis of `ℤ`. -/
theorem isSmoothVertex_unitInterval_one :
    IsSmoothVertex ι₁ ![1, -1] ![0, -1] (ContinuousLinearMap.id ℝ ℝ) := by
  rw [isSmoothVertex_iff_span_eq_top, activeSet_interval_of_eq one_ne_zero (by simp)]
  refine ⟨?_, by simp⟩
  rw [image_singleton]
  exact (Submodule.span_singleton_eq_top_iff ℤ _).2 fun n ↦ ⟨-n, by simp⟩

/-- The interior of `[0, 1]` in `ℝ*` is `(0, 1)`. -/
theorem interior_unitInterval :
    interior (facetPolyhedron ι₁ ![1, -1] ![0, -1]) = {x | x 1 ∈ Ioo 0 1} := by
  rw [interior_facetPolyhedron
    ((isDelzant_interval one_pos).facetPairing_ne_zero Int.cast_injective)]
  ext x
  simp [Fin.forall_fin_two, neg_lt_neg_iff]

/-- Translating `[0, 1]` by `2` changes the supports `0, -1` to `2, -3`. -/
theorem facetPolyhedron_translatedInterval :
    facetPolyhedron ι₁ ![1, -1] ![2, -3] =
      (2 • ContinuousLinearMap.id ℝ ℝ) +ᵥ facetPolyhedron ι₁ ![1, -1] ![0, -1] := by
  rw [← facetPolyhedron_add]
  congr 1
  ext j
  fin_cases j <;> norm_num

/-- The translated presentation cuts out `[2, 3]`. -/
theorem mem_translatedInterval_iff {x : StrongDual ℝ ℝ} :
    x ∈ facetPolyhedron ι₁ ![1, -1] ![2, -3] ↔ x 1 ∈ Icc 2 3 := by
  simp [Fin.forall_fin_two]

/-- The translate `[2, 3]` is again a Delzant polytope. -/
theorem isDelzant_translatedInterval : IsDelzant ι₁ ![1, -1] ![2, -3] := by
  have h := (isDelzant_add_iff (i := ι₁) (u := ![1, -1]) (c := ![0, -1])
    (2 • ContinuousLinearMap.id ℝ ℝ)).2 (isDelzant_interval one_pos)
  convert h using 1
  ext j
  fin_cases j <;> norm_num

/-- **Changing one support constant is not a translation.** The normals `1, -1` with supports
`0, -2` cut out `[0, 2]`, which is no translate of `[0, 1]`: it contains two points at distance
`2`. -/
theorem facetPolyhedron_ne_vadd_unitInterval (y : StrongDual ℝ ℝ) :
    facetPolyhedron ι₁ ![1, -1] ![0, -2] ≠
      y +ᵥ facetPolyhedron ι₁ ![1, -1] ![0, -1] := by
  intro h
  have h₀ : (0 : StrongDual ℝ ℝ) ∈ facetPolyhedron ι₁ ![1, -1] ![0, -2] := by
    simp [Fin.forall_fin_two]
  have h₂ : (2 • ContinuousLinearMap.id ℝ ℝ) ∈ facetPolyhedron ι₁ ![1, -1] ![0, -2] := by
    simp [Fin.forall_fin_two]
  rw [h, mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, mem_facetPolyhedron_interval_iff] at h₀ h₂
  simp only [add_apply, neg_apply, add_zero, mem_Icc] at h₀ h₂
  have : (2 • ContinuousLinearMap.id ℝ ℝ) 1 = 2 := by norm_num
  linarith [h₀.1, h₂.2]

/-! ### Rank zero and the empty presentation -/

/-- In rank zero the empty presentation cuts out the unique point of `(ℝ⁰)*`. -/
theorem facetPolyhedron_rankZero :
    facetPolyhedron ι₀ (![] : Fin 0 → Fin 0 → ℤ) ![] = {0} := by
  ext x
  simp [Subsingleton.elim x 0]

/-- **The rank-zero empty presentation is Delzant.** Its polyhedron is a point, compact, its only
vertex has no active constraint, and the empty family is a basis of `ℤ⁰`; irredundancy is vacuous
since there are no facets. -/
theorem isDelzant_rankZero : IsDelzant ι₀ (![] : Fin 0 → Fin 0 → ℤ) ![] := by
  refine ⟨?_, fun x _ ↦ isSmoothVertex_def.2 ⟨Module.Basis.empty _, fun j ↦ j.val.elim0⟩,
    fun j ↦ j.elim0⟩
  rw [facetPolyhedron_rankZero]
  exact Bornology.isBounded_singleton

/-- In rank zero the active list at the unique point is empty. -/
theorem activeSet_rankZero (x : StrongDual ℝ (Fin 0 → ℝ)) :
    activeSet (facetPairing ι₀ (![] : Fin 0 → Fin 0 → ℤ)) ![] x = ∅ :=
  eq_empty_of_isEmpty _

/-- In rank zero the interior of the empty presentation is the whole point: it is
full-dimensional. -/
theorem interior_rankZero :
    interior (facetPolyhedron ι₀ (![] : Fin 0 → Fin 0 → ℤ) ![]) = {0} := by
  rw [interior_facetPolyhedron fun j ↦ j.elim0]
  ext x
  simp [Subsingleton.elim x 0]

/-- On the line the empty presentation cuts out all of `ℝ*`. -/
theorem facetPolyhedron_empty :
    facetPolyhedron ι₁ (![] : Fin 0 → ℤ) ![] = univ := by
  ext x
  simp

/-- **A finite presentation need not be bounded.** On the line the empty presentation cuts out all
of `ℝ*`, which is unbounded, so it is not Delzant. -/
theorem not_isDelzant_empty : ¬IsDelzant ι₁ (![] : Fin 0 → ℤ) ![] := fun h ↦ by
  have : Nontrivial (StrongDual ℝ ℝ) :=
    ⟨⟨ContinuousLinearMap.id ℝ ℝ, 0, fun h ↦ by simpa using congrArg (· 1) h⟩⟩
  exact NormedSpace.unbounded_univ ℝ (StrongDual ℝ ℝ) (facetPolyhedron_empty ▸ h.isBounded)

/-! ### Doubled normals -/

/-- The normals `2, -2` with supports `0, -2` are the normals `1, -1` with supports `0, -1`, both
labelled `2`. -/
private theorem doubled_eq :
    (![2, -2] : Fin 2 → ℤ) = (fun j ↦ (fun _ ↦ 2 : Fin 2 → ℕ) j • ![1, -1] j) ∧
      (![0, -2] : Fin 2 → ℝ) = (fun j ↦ ((fun _ ↦ 2 : Fin 2 → ℕ) j : ℝ) * ![0, -1] j) := by
  constructor <;> ext j <;> fin_cases j <;> norm_num

/-- The normals `2, -2` with supports `0, -2` cut out the same interval `[0, 1]`. -/
theorem facetPolyhedron_doubled :
    facetPolyhedron ι₁ ![2, -2] ![0, -2] =
      facetPolyhedron ι₁ ![1, -1] ![0, -1] := by
  rw [doubled_eq.1, doubled_eq.2]
  exact facetPolyhedron_nsmul fun _ ↦ two_ne_zero

/-- **Doubled normals fail the integral basis test.** At the endpoint `0` of `[0, 1]` the active
normal `2` of the doubled presentation is not a basis of `ℤ`. -/
theorem not_isSmoothVertex_doubled : ¬IsSmoothVertex ι₁ ![2, -2] ![0, -2] 0 := by
  rw [doubled_eq.1, doubled_eq.2, isSmoothVertex_nsmul_iff fun _ ↦ two_ne_zero]
  rintro ⟨h, -⟩
  exact absurd (h 0 (by simp)) (by norm_num)

/-- The doubled presentation of `[0, 1]` is not Delzant. -/
theorem not_isDelzant_doubled : ¬IsDelzant ι₁ ![2, -2] ![0, -2] := by
  rw [doubled_eq.1, doubled_eq.2, isDelzant_nsmul_iff fun _ ↦ two_ne_zero]
  rintro ⟨h, -⟩
  exact absurd (h 0) (by norm_num)

/-! ### A duplicated facet -/

/-- The normals `1, 1, -1` with supports `0, 0, -1` cut out the interval `[0, 1]`. -/
theorem mem_duplicated_iff {x : StrongDual ℝ ℝ} :
    x ∈ facetPolyhedron ι₁ ![1, 1, -1] ![0, 0, -1] ↔ x 1 ∈ Icc 0 1 := by
  simp [Fin.forall_fin_succ]

/-- At `0`, both copies of the facet `x = 0` are active. -/
theorem activeSet_duplicated_zero :
    activeSet (facetPairing ι₁ ![1, 1, -1]) ![0, 0, -1] 0 = {0, 1} := by
  ext j
  fin_cases j <;> simp

/-- **A duplicated facet fails the exact active-facet count.** Two constraints are active at the
endpoint `0`, one more than the rank of `ℤ`, so `0` is not a smooth vertex. -/
theorem not_isSmoothVertex_duplicated : ¬IsSmoothVertex ι₁ ![1, 1, -1] ![0, 0, -1] 0 := by
  intro h
  have := h.ncard_activeSet
  rw [activeSet_duplicated_zero, ncard_pair (by decide), Module.finrank_self] at this
  exact absurd this (by norm_num)

/-- The presentation with a duplicated facet is not Delzant: the first copy of the facet `x = 0`
is never the only active constraint. -/
theorem not_isDelzant_duplicated : ¬IsDelzant ι₁ ![1, 1, -1] ![0, 0, -1] := by
  rintro ⟨-, -, hirr⟩
  obtain ⟨x, -, hx⟩ := hirr 0
  have h₀ : (0 : Fin 3) ∈ activeSet (facetPairing ι₁ ![1, 1, -1]) ![0, 0, -1] x := by
    rw [hx]; exact mem_singleton 0
  have h₁ : (1 : Fin 3) ∈ activeSet (facetPairing ι₁ ![1, 1, -1]) ![0, 0, -1] x := by
    simpa using h₀
  rw [hx] at h₁
  exact absurd h₁ (by simp)

/-! ### No interior and no compactness -/

/-- The normals `1, -1` with both supports `0` cut out the point `{0}`. -/
theorem facetPolyhedron_point : facetPolyhedron ι₁ ![1, -1] ![0, 0] = {0} := by
  ext x
  rw [mem_singleton_iff, ContinuousLinearMap.ext_ring_iff]
  simp only [mem_facetPolyhedron, Fin.forall_fin_two]
  simpa using ⟨fun h ↦ le_antisymm h.2 h.1, fun h ↦ ⟨h.ge, h.le⟩⟩

/-- The point `{0}` has empty interior in `ℝ*`. -/
theorem interior_point : interior (facetPolyhedron ι₁ ![1, -1] ![0, 0]) = ∅ := by
  rw [facetPolyhedron_point, interior_singleton]

/-- **A presentation without interior is not Delzant.** The point `{0}` cut out by the normals
`1, -1` with supports `0, 0` is compact, but it has empty interior, whereas a Delzant polytope has
nonempty interior. -/
theorem not_isDelzant_point : ¬IsDelzant ι₁ ![1, -1] ![0, 0] := fun h ↦ by
  simpa [interior_point] using h.interior_nonempty Int.cast_injective

/-- The single inequality `0 ≤ x` cuts out the half-line `[0, ∞)`. -/
theorem mem_halfLine_iff {x : StrongDual ℝ ℝ} :
    x ∈ facetPolyhedron ι₁ ![1] ![0] ↔ 0 ≤ x 1 := by
  simp

/-- **A presentation without compactness is not Delzant.** The half-line `[0, ∞)` cut out by the
single inequality `0 ≤ x` is unbounded. -/
theorem not_isDelzant_halfLine : ¬IsDelzant ι₁ ![1] ![0] := by
  rintro ⟨hb, -, -⟩
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).1 hb
  have hmem :
      (|R| + 1) • ContinuousLinearMap.id ℝ ℝ ∈ facetPolyhedron ι₁ ![1] ![0] :=
    mem_halfLine_iff.2 (by simpa using by positivity)
  have := hR hmem
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, ContinuousLinearMap.norm_id, mul_one,
    Real.norm_of_nonneg (by positivity)] at this
  linarith [le_abs_self R]

end TauCeti.Examples.FacetPresentation
