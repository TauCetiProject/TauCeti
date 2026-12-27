/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.AlgebraicTopology.SimplicialComplex.ProjectivePlane.Basic
public import TauCeti.Algebra.Homology.ModuleCat.Basic

/-!
# Integral homology of the six-vertex projective plane in degrees 1 and 2

For the six-vertex projective plane `K` of `TauCeti.ProjectivePlane`, this file computes the
integral homology in
degrees one and two: `H₁ = ℤ/2` and `H₂ = 0`. It then transfers both results to
singular homology.

* Boundaries of edges and triangles are computed by the general named-vertex formulas in
  `OrderedSimplicialChain`.
* Coning `0`-chains from the vertex `0` reduces every `1`-cycle to a boundary plus a multiple of
  the loop `z = [12] + [23] - [13]` (`exists_eq_boundary_add_zsmul_z`).
* An explicit `2`-chain bounds `2 z`; the mod-`2` cocycle `cocycleEval` vanishes on boundaries and
  is `1` on `z`. Thus `n z` is a boundary
  exactly when `n` is even (`exists_boundary_eq_zsmul_z_iff`): odd multiples, in particular `z`
  and the reversed loop `-z`, are not boundaries, while `z` and `-z` are homologous; and a cycle is
  a boundary exactly when `cocycleEval` vanishes on it (`exists_boundary_eq_iff`).
* `cycleChain` sends a cycle of the degree-one differential to its concrete ordered chain through
  `orderedSimplicialChainComplexXLinearEquiv` (`cycleChain_apply`); that chain has zero boundary
  (`boundary_cycleChain`), and the cycle `zCycle` has underlying chain `z` (`cycleChain_zCycle`).
* The existing presentation-of-cycles homology API identifies the first ordered simplicial
  homology with `ℤ/2` (`orderedSimplicialHomologyOneEquiv`), taking the class of `z` to `1`; the
  ordered-simplicial/singular comparison gives `singularHomologyOneEquiv`.
* The ten triangles are all the `2`-cells (`cell_two_cases`, `eq_sum_tri`), and the boundary map on
  `2`-chains is injective (`eq_zero_of_boundary_eq_zero`): reading `∂ y = 0` on the fifteen
  edges forces every triangle coefficient to vanish. With no `3`-cells, the second ordered
  simplicial homology vanishes (`isZero_orderedSimplicialHomology_two`), and so does the second
  singular homology of the realization (`isZero_singularHomology_two`).

## References

* D. Kozlov, *Combinatorial Algebraic Topology*, Springer (2008), §3.5.4, p. 54
  (simplicial chain complexes and their homology).
-/

public section

open PreAbstractSimplicialComplex Finsupp TauCeti CategoryTheory CategoryTheory.Limits
  _root_.AbstractSimplicialComplex OrderedSimplicialChain

namespace TauCeti.ProjectivePlane


/-- The spoke from the vertex `0` to the vertex `b`, and `0` for `b = 0`. -/
private noncomputable def spoke (b : Fin 6) : OrderedSimplicialChain K ℤ 1 :=
  if h : b = 0 then 0 else single (edge 0 b (Ne.symm h)) 1

/-- Coning `0`-chains from the vertex `0` along the spokes. -/
private noncomputable def spokes :
    OrderedSimplicialChain K ℤ 0 →ₗ[ℤ] OrderedSimplicialChain K ℤ 1 :=
  linearCombination ℤ fun v => spoke (v.vertexEmbedding 0)

private theorem spokes_vertex (b : Fin 6) :
    spokes (single (RealizationCell.vertex K b) 1) = spoke b := by
  simp [spokes, RealizationCell.vertexEmbedding_vertex]


/-- Every edge of `K` is `edge a b` for some `a < b`. -/
private theorem exists_eq_edge (e : RealizationCell K 1) :
    ∃ a b, ∃ h : a < b, e = edge a b h.ne := by
  obtain ⟨x, y, hxy, he⟩ := Finset.card_eq_two.mp e.property
  rcases lt_or_gt_of_ne hxy with h | h
  · exact ⟨x, y, h, RealizationCell.ext (by rw [he, edge_val])⟩
  · exact ⟨y, x, h, RealizationCell.ext (by rw [he, edge_val, Finset.pair_comm])⟩

/-- The `2`-chains bounding the loops `[0a] + [ab] - [0b]` up to multiples of `z`. -/
private noncomputable def loopFillTable (a b : Fin 6) : OrderedSimplicialChain K ℤ 2 :=
  if a = 1 ∧ b = 2 then
        single (tri 0 1 2) (1)
  else if a = 1 ∧ b = 3 then
        single (tri 0 3 4) (-1) +
        single (tri 0 4 5) (-1) +
        single (tri 0 1 5) (1) +
        single (tri 1 2 4) (-1) +
        single (tri 2 3 5) (-1) +
        single (tri 1 3 4) (1) +
        single (tri 2 4 5) (1) +
        single (tri 1 3 5) (1)
  else if a = 1 ∧ b = 4 then
        single (tri 0 4 5) (-1) +
        single (tri 0 1 5) (1) +
        single (tri 1 2 4) (-1) +
        single (tri 2 3 5) (-1) +
        single (tri 2 4 5) (1) +
        single (tri 1 3 5) (1)
  else if a = 1 ∧ b = 5 then
        single (tri 0 1 5) (1)
  else if a = 2 ∧ b = 3 then
        single (tri 0 2 3) (1)
  else if a = 2 ∧ b = 4 then
        single (tri 0 1 2) (-1) +
        single (tri 0 4 5) (-1) +
        single (tri 0 1 5) (1) +
        single (tri 2 3 5) (-1) +
        single (tri 2 4 5) (1) +
        single (tri 1 3 5) (1)
  else if a = 2 ∧ b = 5 then
        single (tri 0 1 2) (-1) +
        single (tri 0 1 5) (1) +
        single (tri 2 3 5) (-1) +
        single (tri 1 3 5) (1)
  else if a = 3 ∧ b = 4 then
        single (tri 0 3 4) (1)
  else if a = 3 ∧ b = 5 then
        single (tri 0 1 2) (-1) +
        single (tri 0 2 3) (-1) +
        single (tri 0 1 5) (1) +
        single (tri 1 3 5) (1)
  else if a = 4 ∧ b = 5 then
        single (tri 0 4 5) (1)
  else 0

/-- The multiple of `z` in the loop `[0a] + [ab] - [0b]`. -/
private def loopMultipleTable (a b : Fin 6) : ℤ :=
  if a = 1 ∧ b = 3 then 1
  else if a = 1 ∧ b = 4 then 1
  else if a = 2 ∧ b = 4 then 1
  else if a = 2 ∧ b = 5 then 1
  else if a = 3 ∧ b = 5 then 1
  else 0

/-- The `2`-chain with boundary `2 z`. -/
private noncomputable abbrev y₂ : OrderedSimplicialChain K ℤ 2 :=
  single (tri 0 1 2) (1) +
        single (tri 0 2 3) (1) +
        single (tri 0 3 4) (1) +
        single (tri 0 4 5) (1) +
        single (tri 0 1 5) (-1) +
        single (tri 1 2 4) (1) +
        single (tri 2 3 5) (1) +
        single (tri 1 3 4) (-1) +
        single (tri 2 4 5) (-1) +
        single (tri 1 3 5) (-1)

private theorem boundary_single_tri_012 (r : ℤ) :
    boundary ℤ 1 (single (tri 0 1 2) r) =
      single (edge 1 2) r - single (edge 0 2) r + single (edge 0 1) r :=
  OrderedSimplicialChain.boundary_single_of_val_eq_triple ℤ
    (tri 0 1 2) (edge 0 1) (edge 0 2) (edge 1 2) (by decide) (by decide)
      rfl rfl rfl rfl r

private theorem boundary_single_tri_023 (r : ℤ) :
    boundary ℤ 1 (single (tri 0 2 3) r) =
      single (edge 2 3) r - single (edge 0 3) r + single (edge 0 2) r :=
  OrderedSimplicialChain.boundary_single_of_val_eq_triple ℤ
    (tri 0 2 3) (edge 0 2) (edge 0 3) (edge 2 3) (by decide) (by decide)
      rfl rfl rfl rfl r

private theorem boundary_single_tri_034 (r : ℤ) :
    boundary ℤ 1 (single (tri 0 3 4) r) =
      single (edge 3 4) r - single (edge 0 4) r + single (edge 0 3) r :=
  OrderedSimplicialChain.boundary_single_of_val_eq_triple ℤ
    (tri 0 3 4) (edge 0 3) (edge 0 4) (edge 3 4) (by decide) (by decide)
      rfl rfl rfl rfl r

private theorem boundary_single_tri_045 (r : ℤ) :
    boundary ℤ 1 (single (tri 0 4 5) r) =
      single (edge 4 5) r - single (edge 0 5) r + single (edge 0 4) r :=
  OrderedSimplicialChain.boundary_single_of_val_eq_triple ℤ
    (tri 0 4 5) (edge 0 4) (edge 0 5) (edge 4 5) (by decide) (by decide)
      rfl rfl rfl rfl r

private theorem boundary_single_tri_015 (r : ℤ) :
    boundary ℤ 1 (single (tri 0 1 5) r) =
      single (edge 1 5) r - single (edge 0 5) r + single (edge 0 1) r :=
  OrderedSimplicialChain.boundary_single_of_val_eq_triple ℤ
    (tri 0 1 5) (edge 0 1) (edge 0 5) (edge 1 5) (by decide) (by decide)
      rfl rfl rfl rfl r

private theorem boundary_single_tri_124 (r : ℤ) :
    boundary ℤ 1 (single (tri 1 2 4) r) =
      single (edge 2 4) r - single (edge 1 4) r + single (edge 1 2) r :=
  OrderedSimplicialChain.boundary_single_of_val_eq_triple ℤ
    (tri 1 2 4) (edge 1 2) (edge 1 4) (edge 2 4) (by decide) (by decide)
      rfl rfl rfl rfl r

private theorem boundary_single_tri_235 (r : ℤ) :
    boundary ℤ 1 (single (tri 2 3 5) r) =
      single (edge 3 5) r - single (edge 2 5) r + single (edge 2 3) r :=
  OrderedSimplicialChain.boundary_single_of_val_eq_triple ℤ
    (tri 2 3 5) (edge 2 3) (edge 2 5) (edge 3 5) (by decide) (by decide)
      rfl rfl rfl rfl r

private theorem boundary_single_tri_134 (r : ℤ) :
    boundary ℤ 1 (single (tri 1 3 4) r) =
      single (edge 3 4) r - single (edge 1 4) r + single (edge 1 3) r :=
  OrderedSimplicialChain.boundary_single_of_val_eq_triple ℤ
    (tri 1 3 4) (edge 1 3) (edge 1 4) (edge 3 4) (by decide) (by decide)
      rfl rfl rfl rfl r

private theorem boundary_single_tri_245 (r : ℤ) :
    boundary ℤ 1 (single (tri 2 4 5) r) =
      single (edge 4 5) r - single (edge 2 5) r + single (edge 2 4) r :=
  OrderedSimplicialChain.boundary_single_of_val_eq_triple ℤ
    (tri 2 4 5) (edge 2 4) (edge 2 5) (edge 4 5) (by decide) (by decide)
      rfl rfl rfl rfl r

private theorem boundary_single_tri_135 (r : ℤ) :
    boundary ℤ 1 (single (tri 1 3 5) r) =
      single (edge 3 5) r - single (edge 1 5) r + single (edge 1 3) r :=
  OrderedSimplicialChain.boundary_single_of_val_eq_triple ℤ
    (tri 1 3 5) (edge 1 3) (edge 1 5) (edge 3 5) (by decide) (by decide)
      rfl rfl rfl rfl r

/-- **The loop `[0a] + [ab] - [0b]` is a boundary plus `loopMultipleTable a b` times `z`.** -/
private theorem edge_reduction {a b : Fin 6} (hab : a < b) :
    single (edge a b hab.ne) 1 - spokes (boundary ℤ 0 (single (edge a b hab.ne) 1)) =
      boundary ℤ 1 (loopFillTable a b) + loopMultipleTable a b • z := by
  rw [OrderedSimplicialChain.boundary_single_of_val_eq_pair ℤ
      (edge a b hab.ne) hab (edge_val a b hab.ne) 1,
    map_sub, spokes_vertex, spokes_vertex, z_def]
  fin_cases a <;> fin_cases b <;> (try exact absurd hab (by decide)) <;>
  simp [spoke, loopFillTable, loopMultipleTable, boundary_single_tri_012,
    boundary_single_tri_023, boundary_single_tri_034, boundary_single_tri_045,
    boundary_single_tri_015, boundary_single_tri_124, boundary_single_tri_235,
    boundary_single_tri_134, boundary_single_tri_245, boundary_single_tri_135,
    -boundary_single] <;> abel

/-- The boundary of `y₂` is `2 z`. -/
private theorem boundary_y₂ : boundary ℤ 1 y₂ = (2 : ℤ) • z := by
  rw [z_def]
  simp only [map_add, map_neg, boundary_single_tri_012, boundary_single_tri_023,
    boundary_single_tri_034, boundary_single_tri_045,
    boundary_single_tri_015, boundary_single_tri_124, boundary_single_tri_235,
    boundary_single_tri_134, boundary_single_tri_245, boundary_single_tri_135,
    Finsupp.single_neg]
  abel

/-- The `2`-chain assigned to each `1`-chain, edge by edge. -/
private noncomputable def loopFilling :
    OrderedSimplicialChain K ℤ 1 →ₗ[ℤ] OrderedSimplicialChain K ℤ 2 :=
  linearCombination ℤ fun e => loopFillTable (e.vertexEmbedding 0) (e.vertexEmbedding 1)

/-- The multiple of `z` assigned to each `1`-chain, edge by edge. -/
private noncomputable def loopMultiple : OrderedSimplicialChain K ℤ 1 →ₗ[ℤ] ℤ :=
  linearCombination ℤ fun e => loopMultipleTable (e.vertexEmbedding 0) (e.vertexEmbedding 1)

/-- **Reduction of `1`-chains.** Coning the boundary from the vertex `0` and subtracting reduces
every `1`-chain to a boundary plus a multiple of `z`. -/
private theorem id_sub_spokes_comp_boundary :
    LinearMap.id - spokes ∘ₗ boundary ℤ 0 =
      boundary ℤ 1 ∘ₗ loopFilling + loopMultiple.smulRight z := by
  refine lhom_ext' fun e => LinearMap.ext_ring ?_
  obtain ⟨a, b, hab, rfl⟩ := exists_eq_edge e
  obtain ⟨h0, h1⟩ :=
    (edge a b hab.ne).vertexEmbedding_of_val_eq_pair hab (edge_val a b hab.ne)
  simpa [loopFilling, loopMultiple, h0, h1] using edge_reduction hab

private theorem eq_boundary_add_zsmul_z_aux {c : OrderedSimplicialChain K ℤ 1}
    (hc : boundary ℤ 0 c = 0) :
    c = boundary ℤ 1 (loopFilling c) + loopMultiple c • z := by
  have := LinearMap.congr_fun id_sub_spokes_comp_boundary c
  simpa [hc] using this

/-- Every integral `1`-cycle is a boundary plus an integral multiple of `z`. -/
theorem exists_eq_boundary_add_zsmul_z {c : OrderedSimplicialChain K ℤ 1}
    (hc : boundary ℤ 0 c = 0) :
    ∃ (y : OrderedSimplicialChain K ℤ 2) (n : ℤ), c = boundary ℤ 1 y + n • z :=
  ⟨loopFilling c, loopMultiple c, eq_boundary_add_zsmul_z_aux hc⟩

private theorem cocycleEval_zsmul_z (n : ℤ) : cocycleEval (n • z) = n := by
  rw [map_zsmul, cocycleEval_z, zsmul_eq_mul, mul_one]

/-- **A multiple `n z` is a boundary exactly when `n` is even.** -/
theorem exists_boundary_eq_zsmul_z_iff (n : ℤ) :
    (∃ y, boundary ℤ 1 y = n • z) ↔ Even n := by
  constructor
  · rintro ⟨y, hy⟩
    have h := cocycleEval_boundary y
    rw [hy, cocycleEval_zsmul_z, ZMod.intCast_zmod_eq_zero_iff_dvd] at h
    exact even_iff_two_dvd.mpr (by exact_mod_cast h)
  · rintro ⟨m, rfl⟩
    refine ⟨m • y₂, ?_⟩
    rw [map_zsmul, boundary_y₂, smul_smul, ← two_mul, mul_comm]

/-- Odd multiples of `z` are not boundaries. -/
theorem not_exists_boundary_eq_odd_zsmul_z (m : ℤ) :
    ¬ ∃ y, boundary ℤ 1 y = (2 * m + 1) • z := by
  rw [exists_boundary_eq_zsmul_z_iff]
  exact Int.not_even_iff_odd.mpr (odd_two_mul_add_one m)

/-- **The two orientations of the generator are homologous**: `z - (-z) = 2 z` is a boundary. -/
theorem exists_boundary_eq_z_sub_neg_z : ∃ y, boundary ℤ 1 y = z - -z :=
  ⟨y₂, by rw [boundary_y₂, sub_neg_eq_add, two_zsmul]⟩

/-- The reversed generator `-z` is a cycle which is not a boundary. -/
theorem not_exists_boundary_eq_neg_z : ¬ ∃ y, boundary ℤ 1 y = -z := by
  have := not_exists_boundary_eq_odd_zsmul_z (-1)
  simpa using this

/-- **A `1`-cycle is a boundary exactly when the mod-`2` cocycle vanishes on it.** -/
theorem exists_boundary_eq_iff {c : OrderedSimplicialChain K ℤ 1} (hc : boundary ℤ 0 c = 0) :
    (∃ y, boundary ℤ 1 y = c) ↔ cocycleEval c = 0 := by
  refine ⟨fun ⟨y, hy⟩ => hy ▸ cocycleEval_boundary y, fun h => ?_⟩
  obtain ⟨y, n, hc'⟩ := exists_eq_boundary_add_zsmul_z hc
  rw [hc', map_add, cocycleEval_boundary, zero_add, cocycleEval_zsmul_z,
    ZMod.intCast_zmod_eq_zero_iff_dvd] at h
  obtain ⟨m, hm⟩ := (exists_boundary_eq_zsmul_z_iff n).mpr
    (even_iff_two_dvd.mpr (by exact_mod_cast h))
  exact ⟨y + m, by rw [map_add, hm, ← hc']⟩

/-! ### The native homology objects -/

/-- The integral `1`-cycles of `K`. -/
noncomputable abbrev cycles₁ :=
  LinearMap.ker ((orderedSimplicialChainComplex K ℤ).d 1 0).hom

/-- The kernel of the degree-one differential is a `ℤ`-module. -/
noncomputable local instance cycles₁Module : Module ℤ cycles₁ :=
  (LinearMap.ker ((orderedSimplicialChainComplex K ℤ).d 1 0).hom).module

/-- Local shorthand for the canonical identification `orderedSimplicialChainComplexXLinearEquiv`
of chain-complex objects with concrete ordered chains. Proofs in this file convert between the
two representations only by rewriting with this definition,
`orderedSimplicialChainComplexXLinearEquiv_d_apply` and the inverse laws. Public statements use
`orderedSimplicialChainComplexXLinearEquiv` itself. -/
private noncomputable def chainEquiv (n : ℕ) :
    (orderedSimplicialChainComplex K ℤ).X n ≃ₗ[ℤ] OrderedSimplicialChain K ℤ n :=
  orderedSimplicialChainComplexXLinearEquiv ℤ n

/-- The ordered chain underlying a cycle in degree one. -/
noncomputable def cycleChain :
    LinearMap.ker ((orderedSimplicialChainComplex K ℤ).d 1 0).hom →ₗ[ℤ]
      OrderedSimplicialChain K ℤ 1 :=
  { toFun := fun c ↦ chainEquiv 1 c.val
    map_add' := by simp
    map_smul' := by simp }

/-- `cycleChain` sends a cycle to the image of its underlying chain-complex element under the
canonical identification `orderedSimplicialChainComplexXLinearEquiv` with concrete chains. -/
theorem cycleChain_apply (c : cycles₁) :
    cycleChain c = orderedSimplicialChainComplexXLinearEquiv ℤ 1 c.val :=
  (rfl)

/-- The concrete chain underlying a degree-one cycle has zero boundary. -/
@[simp] theorem boundary_cycleChain (c : cycles₁) : boundary ℤ 0 (cycleChain c) = 0 := by
  have hc := c.property
  rw [LinearMap.mem_ker] at hc
  rw [cycleChain_apply, ← orderedSimplicialChainComplexXLinearEquiv_d_apply, hc, map_zero]

/-- The mod-`2` cocycle on cycles. -/
noncomputable def cocycleEvalCycles :
    LinearMap.ker ((orderedSimplicialChainComplex K ℤ).d 1 0).hom →ₗ[ℤ] ZMod 2 :=
  { toFun := fun c ↦ cocycleEval (cycleChain c)
    map_add' := by simp
    map_smul' := by simp }

/-- The generator `z` as a cycle. -/
noncomputable def zCycle :
    LinearMap.ker ((orderedSimplicialChainComplex K ℤ).d 1 0).hom :=
  ⟨(chainEquiv 1).symm z, by
    rw [LinearMap.mem_ker]
    apply (chainEquiv 0).injective
    rw [map_zero, chainEquiv, orderedSimplicialChainComplexXLinearEquiv_d_apply,
      chainEquiv, LinearEquiv.apply_symm_apply, boundary_z]⟩

/-- The chain-complex element underlying `zCycle` is the preimage of `z` under the canonical
identification `orderedSimplicialChainComplexXLinearEquiv` with concrete chains. -/
theorem zCycle_val :
    (zCycle : (orderedSimplicialChainComplex K ℤ).X 1) =
      (orderedSimplicialChainComplexXLinearEquiv ℤ 1).symm z :=
  (rfl)

/-- The concrete chain underlying `zCycle` is `z`. -/
@[simp] theorem cycleChain_zCycle : cycleChain zCycle = z := by
  rw [cycleChain_apply, zCycle_val, LinearEquiv.apply_symm_apply]

/-- The cocycle on cycles is evaluation of the underlying concrete chain. -/
@[simp] theorem cocycleEvalCycles_apply (c : cycles₁) :
    cocycleEvalCycles c = cocycleEval (cycleChain c) := by
  simp [cocycleEvalCycles]

/-- The mod-`2` cocycle on cycles is surjective. -/
theorem cocycleEvalCycles_surjective : Function.Surjective cocycleEvalCycles := fun x =>
  ⟨((x.val : ℤ) • zCycle), by
    rw [map_zsmul, cocycleEvalCycles_apply, cycleChain_zCycle, cocycleEval_z,
      zsmul_eq_mul, mul_one, Int.cast_natCast, ZMod.natCast_zmod_val]⟩

private theorem cocycleEvalCycles_eq_zero_iff (c : cycles₁) :
    cocycleEvalCycles c = 0 ↔
      (c : (orderedSimplicialChainComplex K ℤ).X 1) ∈
        LinearMap.range ((orderedSimplicialChainComplex K ℤ).d 2 1).hom := by
  rw [LinearMap.mem_range]
  have hc := boundary_cycleChain c
  constructor
  · intro h
    obtain ⟨y, hy⟩ := (exists_boundary_eq_iff hc).2 h
    refine ⟨(chainEquiv 2).symm y, ?_⟩
    apply (chainEquiv 1).injective
    rw [chainEquiv, orderedSimplicialChainComplexXLinearEquiv_d_apply,
      chainEquiv, LinearEquiv.apply_symm_apply]
    exact hy
  · rintro ⟨y, hy⟩
    apply (exists_boundary_eq_iff hc).1
    refine ⟨chainEquiv 2 y, ?_⟩
    have h := congrArg (chainEquiv 1) hy
    rw [chainEquiv, orderedSimplicialChainComplexXLinearEquiv_d_apply] at h
    exact h

/-- **The first ordered simplicial homology of the projective plane is `ℤ/2`.** -/
noncomputable def orderedSimplicialHomologyOneEquiv :
    (orderedSimplicialChainComplex K ℤ).homology 1 ≃ₗ[ℤ] ZMod 2 :=
  (orderedSimplicialChainComplex K ℤ).homologyLinearEquivOfSurjective
    (n := 1) (m := 0) (p := 2) (by simp) (by simp) cocycleEvalCycles
      cocycleEvalCycles_surjective cocycleEvalCycles_eq_zero_iff

/-- The computed ordered homology equivalence evaluates every represented cycle with the
mod-`2` cocycle. -/
@[simp] theorem orderedSimplicialHomologyOneEquiv_homologyClass (c : cycles₁) :
    orderedSimplicialHomologyOneEquiv
        ((orderedSimplicialChainComplex K ℤ).moduleCatKerHomologyClass (m := 0) (by simp) c) =
      cocycleEval (cycleChain c) := by
  rw [orderedSimplicialHomologyOneEquiv,
    HomologicalComplex.homologyLinearEquivOfSurjective_moduleCatKerHomologyClass,
    cocycleEvalCycles_apply]

/-- The homology class represented by `z` is the generator `1` under the computed equivalence. -/
theorem orderedSimplicialHomologyOneEquiv_homologyClass_z :
    orderedSimplicialHomologyOneEquiv
        ((orderedSimplicialChainComplex K ℤ).moduleCatKerHomologyClass (m := 0) (by simp) zCycle) =
      1 := by
  simp

/-- **The first singular homology of the realization of the projective plane is `ℤ/2`**, through
the comparison of ordered simplicial with singular homology. -/
noncomputable def singularHomologyOneEquiv :
    ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of (_root_.AbstractSimplicialComplex.Realization K)) ≃ₗ[ℤ]
        ZMod 2 :=
  (orderedSimplicialHomologyIsoSingularHomology K ℤ 1).symm.toLinearEquiv.trans
    orderedSimplicialHomologyOneEquiv

/-- The singular homology equivalence agrees with the ordered equivalence under the comparison
isomorphism. -/
@[simp] theorem singularHomologyOneEquiv_comparison
    (c : (orderedSimplicialChainComplex K ℤ).homology 1) :
    singularHomologyOneEquiv ((orderedSimplicialHomologyIsoSingularHomology K ℤ 1).hom c) =
      orderedSimplicialHomologyOneEquiv c := by
  simp [singularHomologyOneEquiv]

/-- The singular homology class corresponding to the ordered cycle `z`. -/
noncomputable def singularHomologyOneGenerator :
    ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of (_root_.AbstractSimplicialComplex.Realization K)) :=
  (orderedSimplicialHomologyIsoSingularHomology K ℤ 1).hom
    ((orderedSimplicialChainComplex K ℤ).moduleCatKerHomologyClass (m := 0) (by simp) zCycle)

/-- The singular class corresponding to `z` is the generator `1` of `ℤ/2`. -/
@[simp] theorem singularHomologyOneEquiv_generator :
    singularHomologyOneEquiv singularHomologyOneGenerator = 1 := by
  simp [singularHomologyOneEquiv, singularHomologyOneGenerator]

/-! ### The second homology vanishes -/

/-- The `2`-cells of `K` are its ten triangles. -/
theorem cell_two_cases (t : RealizationCell K 2) :
    t = tri 0 1 2 ∨
      t = tri 0 2 3 ∨
      t = tri 0 3 4 ∨
      t = tri 0 4 5 ∨
      t = tri 0 1 5 ∨
      t = tri 1 2 4 ∨
      t = tri 2 3 5 ∨
      t = tri 1 3 4 ∨
      t = tri 2 4 5 ∨
      t = tri 1 3 5 := by
  have hT := val_mem_triangles t
  simp only [Finset.mem_insert, Finset.mem_singleton] at hT
  rcases hT with h | h | h | h | h | h | h | h | h | h <;>
    simp only [RealizationCell.ext_iff, h, true_or, or_true]

/-- A `2`-chain is the sum of its ten triangle terms. -/
theorem eq_sum_tri (y : OrderedSimplicialChain K ℤ 2) :
    y = single (tri 0 1 2) (y (tri 0 1 2)) +
      single (tri 0 2 3) (y (tri 0 2 3)) +
      single (tri 0 3 4) (y (tri 0 3 4)) +
      single (tri 0 4 5) (y (tri 0 4 5)) +
      single (tri 0 1 5) (y (tri 0 1 5)) +
      single (tri 1 2 4) (y (tri 1 2 4)) +
      single (tri 2 3 5) (y (tri 2 3 5)) +
      single (tri 1 3 4) (y (tri 1 3 4)) +
      single (tri 2 4 5) (y (tri 2 4 5)) +
      single (tri 1 3 5) (y (tri 1 3 5)) := by
  ext d
  rcases cell_two_cases d with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp (config := { decide := true })

/-- **The boundary map `C₂ → C₁` is injective**: there is no nonzero integral `2`-cycle. -/
theorem eq_zero_of_boundary_eq_zero {y : OrderedSimplicialChain K ℤ 2}
    (h : boundary ℤ 1 y = 0) : y = 0 := by
  rw [eq_sum_tri y] at h
  simp only [map_add, boundary_single_tri_012, boundary_single_tri_023,
    boundary_single_tri_034, boundary_single_tri_045, boundary_single_tri_015,
    boundary_single_tri_124, boundary_single_tri_235, boundary_single_tri_134,
    boundary_single_tri_245, boundary_single_tri_135] at h
  have e01 := congrArg (fun chain : OrderedSimplicialChain K ℤ 1 => chain (edge 0 1)) h
  have e02 := congrArg (fun chain : OrderedSimplicialChain K ℤ 1 => chain (edge 0 2)) h
  have e03 := congrArg (fun chain : OrderedSimplicialChain K ℤ 1 => chain (edge 0 3)) h
  have e04 := congrArg (fun chain : OrderedSimplicialChain K ℤ 1 => chain (edge 0 4)) h
  have e05 := congrArg (fun chain : OrderedSimplicialChain K ℤ 1 => chain (edge 0 5)) h
  have e12 := congrArg (fun chain : OrderedSimplicialChain K ℤ 1 => chain (edge 1 2)) h
  have e13 := congrArg (fun chain : OrderedSimplicialChain K ℤ 1 => chain (edge 1 3)) h
  have e14 := congrArg (fun chain : OrderedSimplicialChain K ℤ 1 => chain (edge 1 4)) h
  have e15 := congrArg (fun chain : OrderedSimplicialChain K ℤ 1 => chain (edge 1 5)) h
  have e23 := congrArg (fun chain : OrderedSimplicialChain K ℤ 1 => chain (edge 2 3)) h
  have e24 := congrArg (fun chain : OrderedSimplicialChain K ℤ 1 => chain (edge 2 4)) h
  have e25 := congrArg (fun chain : OrderedSimplicialChain K ℤ 1 => chain (edge 2 5)) h
  have e34 := congrArg (fun chain : OrderedSimplicialChain K ℤ 1 => chain (edge 3 4)) h
  have e35 := congrArg (fun chain : OrderedSimplicialChain K ℤ 1 => chain (edge 3 5)) h
  have e45 := congrArg (fun chain : OrderedSimplicialChain K ℤ 1 => chain (edge 4 5)) h
  simp (config := { decide := true }) at e01 e02 e03 e04 e05 e12 e13 e14 e15
  simp (config := { decide := true }) at e23 e24 e25 e34 e35 e45
  have h012 : y (tri 0 1 2) = 0 := by omega
  have h023 : y (tri 0 2 3) = 0 := by omega
  have h034 : y (tri 0 3 4) = 0 := by omega
  have h045 : y (tri 0 4 5) = 0 := by omega
  have h015 : y (tri 0 1 5) = 0 := by omega
  have h124 : y (tri 1 2 4) = 0 := by omega
  have h235 : y (tri 2 3 5) = 0 := by omega
  have h134 : y (tri 1 3 4) = 0 := by omega
  have h245 : y (tri 2 4 5) = 0 := by omega
  have h135 : y (tri 1 3 5) = 0 := by omega
  rw [eq_sum_tri y]
  simp [h012, h023, h034, h045, h015, h124, h235, h134, h245, h135]

/-- `K` has no `3`-cells. -/
instance : IsEmpty (RealizationCell K 3) :=
  ⟨fun c => by
    obtain ⟨-, T, hT, hcT⟩ := mem_K.mp c.val.property
    have hcard := Finset.card_le_card hcT
    rw [c.property] at hcard
    clear hcT
    revert hcard
    revert hT
    revert T
    decide⟩

/-- **The second ordered simplicial homology of the projective plane with `ℤ` coefficients
vanishes.** -/
theorem isZero_orderedSimplicialHomology_two :
    IsZero ((orderedSimplicialChainComplex K ℤ).homology 2) := by
  apply (orderedSimplicialChainComplex K ℤ).isZero_homology_of_injective_d
    (n := 2) (m := 1) (by simp)
  intro a b h
  apply (chainEquiv 2).injective
  apply sub_eq_zero.mp
  apply eq_zero_of_boundary_eq_zero
  rw [map_sub, sub_eq_zero]
  have h' := congrArg (chainEquiv 1) h
  rw [chainEquiv, orderedSimplicialChainComplexXLinearEquiv_d_apply,
    orderedSimplicialChainComplexXLinearEquiv_d_apply] at h'
  exact h'

/-- **The second singular homology of the realization of the projective plane with `ℤ`
coefficients vanishes.** -/
theorem isZero_singularHomology_two :
    IsZero (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of (_root_.AbstractSimplicialComplex.Realization K))) :=
  isZero_orderedSimplicialHomology_two.of_iso
    (orderedSimplicialHomologyIsoSingularHomology K ℤ 2).symm

end TauCeti.ProjectivePlane
