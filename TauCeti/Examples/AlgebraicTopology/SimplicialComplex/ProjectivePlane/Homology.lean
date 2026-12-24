/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.AlgebraicTopology.SimplicialComplex.ProjectivePlane.Basic

/-!
# The first homology of the six-vertex projective plane is `ℤ/2`

For the six-vertex projective plane `K` of `TauCeti.ProjectivePlane`, this file computes the first
ordered simplicial homology over `ℤ` from the native differential, and transfers it to singular
homology.

* Boundaries of edges and triangles are written out (`boundary_edge`, `boundary_tri`).
* Coning `0`-chains from the vertex `0` along the spokes (`spokes`) reduces every `1`-chain to a
  boundary plus a multiple of the loop `z = [12] + [23] - [13]`
  (`id_sub_spokes_comp_boundary`), edge by edge from explicit `2`-chains (`nTab`, `kTab`,
  `loop_eq`). Hence every `1`-cycle is a boundary plus a multiple of `z`
  (`eq_boundary_add_zsmul_z`).
* `2 z` bounds the `2`-chain `y₂` (`boundary_y₂`); the mod-`2` cocycle `φ` of
  `TauCeti.ProjectivePlane` vanishes on boundaries and is `1` on `z`. So `n z` is a boundary
  exactly when `n` is even (`exists_boundary_eq_zsmul_z_iff`): odd multiples, in particular `z`
  and the reversed loop `-z`, are not boundaries, while `z` and `-z` are homologous; and a cycle is
  a boundary exactly when `φ` vanishes on it (`exists_boundary_eq_iff`).
* Cycles modulo boundaries are `ℤ/2`, with `z` going to `1` (`cyclesQuotientEquiv`,
  `cyclesQuotientEquiv_mk_zCycle`); so is the homology of the ordered simplicial chain complex
  (`orderedSimplicialHomologyOneEquiv`), and the first singular homology of the realization
  (`singularHomologyOneEquiv`), through `orderedSimplicialHomologyIsoSingularHomology`.
* The ten triangles are all the `2`-cells (`cell_two_eq`, `eq_sum_tri`), and the boundary map on
  `2`-chains is injective (`eq_zero_of_boundary_eq_zero`): reading `∂ y = 0` on the fifteen
  edges forces every triangle coefficient to vanish. In particular the signed sum `y₂` of all
  triangles is not a cycle (`boundary_y₂_ne_zero`). With no `3`-cells, the second ordered
  simplicial homology vanishes (`isZero_orderedSimplicialHomology_two`), and so does the second
  singular homology of the realization (`isZero_singularHomology_two`).
-/

public section

open PreAbstractSimplicialComplex Finsupp TauCeti CategoryTheory CategoryTheory.Limits
  _root_.AbstractSimplicialComplex OrderedSimplicialChain

namespace TauCeti.ProjectivePlane

theorem pair_mem {a b : Fin 6} (h : a ≠ b) :
    ({a, b} : Finset (Fin 6)) ∈ K.toPreAbstractSimplicialComplex :=
  mem_K.mpr (by revert h; revert b; revert a; decide)

/-- The edge `{a, b}` of `K`: every pair of distinct vertices spans an edge. -/
@[expose] def edge (a b : Fin 6) (h : a ≠ b := by decide) : RealizationCell K 1 :=
  ⟨⟨{a, b}, pair_mem h⟩, Finset.card_pair h⟩

@[simp]
theorem edge_val (a b : Fin 6) (h : a ≠ b) : (edge a b h).val.val = {a, b} := rfl

/-- The triangle `{a, b, c}` of `K`. -/
@[expose] def tri (a b c : Fin 6) (h : ({a, b, c} : Finset (Fin 6)) ∈ triangles := by decide)
    (hc : ({a, b, c} : Finset (Fin 6)).card = 3 := by decide) : RealizationCell K 2 :=
  ⟨⟨{a, b, c}, mem_K.mpr ⟨Finset.insert_nonempty _ _, _, h, subset_rfl⟩⟩, hc⟩

@[simp]
theorem tri_val (a b c : Fin 6) (h hc) : (tri a b c h hc).val.val = {a, b, c} := rfl

/-- The boundary of an edge `{a, b}` with `a < b` is `[b] - [a]`. -/
theorem boundary_edge {a b : Fin 6} (hab : a < b) (r : ℤ) :
    boundary ℤ 0 (single (edge a b hab.ne) r) =
      single (RealizationCell.vertex K b) r - single (RealizationCell.vertex K a) r :=
  boundary_single_edge _ hab rfl r

/-- The boundary of a triangle `{a, b, c}` with `a < b < c` is `[bc] - [ac] + [ab]`. -/
theorem boundary_tri {a b c : Fin 6} (hab : a < b) (hbc : b < c) (h hc) (r : ℤ) :
    boundary ℤ 1 (single (tri a b c h hc) r) =
      single (edge b c hbc.ne) r - single (edge a c (hab.trans hbc).ne) r +
        single (edge a b hab.ne) r := by
  set t := tri a b c h hc
  have key : ∀ a b c x y w : Fin 6, a < b → b < c → x ∈ ({a, b, c} : Finset (Fin 6)) →
      y ∈ ({a, b, c} : Finset (Fin 6)) → w ∈ ({a, b, c} : Finset (Fin 6)) → x < y → y < w →
      x = a ∧ y = b ∧ w = c := by decide
  obtain ⟨e0, e1, e2⟩ := key a b c _ _ _ hab hbc (t.vertexEmbedding_mem 0)
    (t.vertexEmbedding_mem 1) (t.vertexEmbedding_mem 2)
    (t.strictMono_vertexEmbedding (show (0 : Fin 3) < 1 by decide))
    (t.strictMono_vertexEmbedding (show (1 : Fin 3) < 2 by decide))
  have erase : ∀ a b c : Fin 6, a < b → b < c →
      ({a, b, c} : Finset (Fin 6)).erase a = {b, c} ∧
        ({a, b, c} : Finset (Fin 6)).erase b = {a, c} ∧
          ({a, b, c} : Finset (Fin 6)).erase c = {a, b} := by decide
  obtain ⟨h0, h1, h2⟩ := erase a b c hab hbc
  have hf0 : t.face 0 = edge b c hbc.ne := RealizationCell.ext (by
    rw [RealizationCell.face_val, e0, edge_val, tri_val, h0])
  have hf1 : t.face 1 = edge a c (hab.trans hbc).ne := RealizationCell.ext (by
    rw [RealizationCell.face_val, e1, edge_val, tri_val, h1])
  have hf2 : t.face 2 = edge a b hab.ne := RealizationCell.ext (by
    rw [RealizationCell.face_val, e2, edge_val, tri_val, h2])
  rw [boundary_single, Fin.sum_univ_three, hf0, hf1, hf2]
  simp [sub_eq_add_neg]


/-- The spoke from the vertex `0` to the vertex `b`, and `0` for `b = 0`. -/
noncomputable def spoke (b : Fin 6) : OrderedSimplicialChain K ℤ 1 :=
  if h : b = 0 then 0 else single (edge 0 b (Ne.symm h)) 1

/-- Coning `0`-chains from the vertex `0` along the spokes. -/
noncomputable def spokes : OrderedSimplicialChain K ℤ 0 →ₗ[ℤ] OrderedSimplicialChain K ℤ 1 :=
  linearCombination ℤ fun v => spoke (v.vertexEmbedding 0)

theorem spokes_vertex (b : Fin 6) : spokes (single (RealizationCell.vertex K b) 1) = spoke b := by
  simp [spokes, RealizationCell.vertexEmbedding_vertex]

theorem edge_vertexEmbedding {a b : Fin 6} (hab : a < b) :
    (edge a b hab.ne).vertexEmbedding 0 = a ∧ (edge a b hab.ne).vertexEmbedding 1 = b := by
  have key : ∀ a b x y : Fin 6, a < b → (x = a ∨ x = b) → (y = a ∨ y = b) → x < y →
      x = a ∧ y = b := by decide
  have m0 := (edge a b hab.ne).vertexEmbedding_mem 0
  have m1 := (edge a b hab.ne).vertexEmbedding_mem 1
  rw [edge_val, Finset.mem_insert, Finset.mem_singleton] at m0 m1
  exact key a b _ _ hab m0 m1
    ((edge a b hab.ne).strictMono_vertexEmbedding (show (0 : Fin 2) < 1 by decide))

/-- Every edge of `K` is `edge a b` for some `a < b`. -/
theorem exists_eq_edge (e : RealizationCell K 1) : ∃ a b, ∃ h : a < b, e = edge a b h.ne := by
  obtain ⟨x, y, hxy, he⟩ := Finset.card_eq_two.mp e.property
  rcases lt_or_gt_of_ne hxy with h | h
  · exact ⟨x, y, h, RealizationCell.ext (by rw [he, edge_val])⟩
  · exact ⟨y, x, h, RealizationCell.ext (by rw [he, edge_val, Finset.pair_comm])⟩

/-- The `2`-chains bounding the loops `[0a] + [ab] - [0b]` up to multiples of `z`. -/
noncomputable def nTab (a b : Fin 6) : OrderedSimplicialChain K ℤ 2 :=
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
def kTab (a b : Fin 6) : ℤ :=
  if a = 1 ∧ b = 3 then 1
  else if a = 1 ∧ b = 4 then 1
  else if a = 2 ∧ b = 4 then 1
  else if a = 2 ∧ b = 5 then 1
  else if a = 3 ∧ b = 5 then 1
  else 0

/-- The `2`-chain with boundary `2 z`. -/
noncomputable abbrev y₂ : OrderedSimplicialChain K ℤ 2 :=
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

theorem boundary_t012 (r : ℤ) :
    boundary ℤ 1 (single (tri 0 1 2) r) =
      single (edge 1 2) r - single (edge 0 2) r + single (edge 0 1) r :=
  boundary_tri (by decide) (by decide) _ _ r

theorem boundary_t023 (r : ℤ) :
    boundary ℤ 1 (single (tri 0 2 3) r) =
      single (edge 2 3) r - single (edge 0 3) r + single (edge 0 2) r :=
  boundary_tri (by decide) (by decide) _ _ r

theorem boundary_t034 (r : ℤ) :
    boundary ℤ 1 (single (tri 0 3 4) r) =
      single (edge 3 4) r - single (edge 0 4) r + single (edge 0 3) r :=
  boundary_tri (by decide) (by decide) _ _ r

theorem boundary_t045 (r : ℤ) :
    boundary ℤ 1 (single (tri 0 4 5) r) =
      single (edge 4 5) r - single (edge 0 5) r + single (edge 0 4) r :=
  boundary_tri (by decide) (by decide) _ _ r

theorem boundary_t015 (r : ℤ) :
    boundary ℤ 1 (single (tri 0 1 5) r) =
      single (edge 1 5) r - single (edge 0 5) r + single (edge 0 1) r :=
  boundary_tri (by decide) (by decide) _ _ r

theorem boundary_t124 (r : ℤ) :
    boundary ℤ 1 (single (tri 1 2 4) r) =
      single (edge 2 4) r - single (edge 1 4) r + single (edge 1 2) r :=
  boundary_tri (by decide) (by decide) _ _ r

theorem boundary_t235 (r : ℤ) :
    boundary ℤ 1 (single (tri 2 3 5) r) =
      single (edge 3 5) r - single (edge 2 5) r + single (edge 2 3) r :=
  boundary_tri (by decide) (by decide) _ _ r

theorem boundary_t134 (r : ℤ) :
    boundary ℤ 1 (single (tri 1 3 4) r) =
      single (edge 3 4) r - single (edge 1 4) r + single (edge 1 3) r :=
  boundary_tri (by decide) (by decide) _ _ r

theorem boundary_t245 (r : ℤ) :
    boundary ℤ 1 (single (tri 2 4 5) r) =
      single (edge 4 5) r - single (edge 2 5) r + single (edge 2 4) r :=
  boundary_tri (by decide) (by decide) _ _ r

theorem boundary_t135 (r : ℤ) :
    boundary ℤ 1 (single (tri 1 3 5) r) =
      single (edge 3 5) r - single (edge 1 5) r + single (edge 1 3) r :=
  boundary_tri (by decide) (by decide) _ _ r

theorem z_eq : z = single (edge 1 2) 1 + single (edge 2 3) 1 - single (edge 1 3) 1 := rfl

/-- **The loop `[0a] + [ab] - [0b]` is a boundary plus `kTab a b` times `z`.** -/
theorem loop_eq {a b : Fin 6} (hab : a < b) :
    single (edge a b hab.ne) 1 - spokes (boundary ℤ 0 (single (edge a b hab.ne) 1)) =
      boundary ℤ 1 (nTab a b) + kTab a b • z := by
  rw [boundary_edge hab, map_sub, spokes_vertex, spokes_vertex, z_eq]
  fin_cases a <;> fin_cases b <;> (try exact absurd hab (by decide)) <;>
  simp [spoke, nTab, kTab, -boundary_single] <;>
  simp only [boundary_t012, boundary_t023, boundary_t034, boundary_t045,
    boundary_t015, boundary_t124, boundary_t235, boundary_t134, boundary_t245,
    boundary_t135] <;> abel

/-- The boundary of `y₂` is `2 z`. -/
theorem boundary_y₂ : boundary ℤ 1 y₂ = (2 : ℤ) • z := by
  rw [z_eq]
  simp only [map_add, map_neg, boundary_t012, boundary_t023, boundary_t034, boundary_t045,
    boundary_t015, boundary_t124, boundary_t235, boundary_t134, boundary_t245, boundary_t135,
    Finsupp.single_neg]
  abel

/-- The `2`-chain assigned to each `1`-chain, edge by edge. -/
noncomputable def loopFilling : OrderedSimplicialChain K ℤ 1 →ₗ[ℤ] OrderedSimplicialChain K ℤ 2 :=
  linearCombination ℤ fun e => nTab (e.vertexEmbedding 0) (e.vertexEmbedding 1)

/-- The multiple of `z` assigned to each `1`-chain, edge by edge. -/
noncomputable def loopMultiple : OrderedSimplicialChain K ℤ 1 →ₗ[ℤ] ℤ :=
  linearCombination ℤ fun e => kTab (e.vertexEmbedding 0) (e.vertexEmbedding 1)

/-- **Reduction of `1`-chains.** Coning the boundary from the vertex `0` and subtracting reduces
every `1`-chain to a boundary plus a multiple of `z`. -/
theorem id_sub_spokes_comp_boundary :
    LinearMap.id - spokes ∘ₗ boundary ℤ 0 =
      boundary ℤ 1 ∘ₗ loopFilling + loopMultiple.smulRight z := by
  refine lhom_ext' fun e => LinearMap.ext_ring ?_
  obtain ⟨a, b, hab, rfl⟩ := exists_eq_edge e
  obtain ⟨h0, h1⟩ := edge_vertexEmbedding hab
  simpa [loopFilling, loopMultiple, h0, h1] using loop_eq hab

/-- **Every `1`-cycle is a boundary plus a multiple of `z`.** -/
theorem eq_boundary_add_zsmul_z {c : OrderedSimplicialChain K ℤ 1} (hc : boundary ℤ 0 c = 0) :
    c = boundary ℤ 1 (loopFilling c) + loopMultiple c • z := by
  have := LinearMap.congr_fun id_sub_spokes_comp_boundary c
  simpa [hc] using this

theorem φ_zsmul_z (n : ℤ) : φ (n • z) = n := by
  rw [map_zsmul, φ_z, zsmul_eq_mul, mul_one]

/-- **A multiple `n z` is a boundary exactly when `n` is even.** -/
theorem exists_boundary_eq_zsmul_z_iff (n : ℤ) :
    (∃ y, boundary ℤ 1 y = n • z) ↔ Even n := by
  constructor
  · rintro ⟨y, hy⟩
    have h := φ_boundary y
    rw [hy, φ_zsmul_z, ZMod.intCast_zmod_eq_zero_iff_dvd] at h
    exact even_iff_two_dvd.mpr (by exact_mod_cast h)
  · rintro ⟨m, rfl⟩
    refine ⟨m • y₂, ?_⟩
    rw [map_zsmul, boundary_y₂, smul_smul, ← two_mul, mul_comm]

/-- `2 z` is a boundary. -/
theorem exists_boundary_eq_two_zsmul_z : ∃ y, boundary ℤ 1 y = (2 : ℤ) • z :=
  ⟨y₂, boundary_y₂⟩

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
    (∃ y, boundary ℤ 1 y = c) ↔ φ c = 0 := by
  refine ⟨fun ⟨y, hy⟩ => hy ▸ φ_boundary y, fun h => ?_⟩
  have hc' := eq_boundary_add_zsmul_z hc
  rw [hc', map_add, φ_boundary, zero_add, φ_zsmul_z, ZMod.intCast_zmod_eq_zero_iff_dvd] at h
  obtain ⟨m, hm⟩ := (exists_boundary_eq_zsmul_z_iff (loopMultiple c)).mpr
    (even_iff_two_dvd.mpr (by exact_mod_cast h))
  exact ⟨loopFilling c + m, by rw [map_add, hm, ← hc']⟩

/-! ### Cycles modulo boundaries -/

/-- The integral `1`-cycles of `K`. -/
noncomputable abbrev cycles₁ : Submodule ℤ (OrderedSimplicialChain K ℤ 1) :=
  LinearMap.ker (boundary ℤ 0)

/-- The integral `1`-boundaries of `K`, as a submodule of the cycles. -/
noncomputable abbrev boundaries₁ : Submodule ℤ cycles₁ :=
  (LinearMap.range (boundary ℤ 1)).comap cycles₁.subtype

/-- The mod-`2` cocycle on cycles. -/
@[expose] noncomputable def φCycles : cycles₁ →ₗ[ℤ] ZMod 2 := φ.toIntLinearMap ∘ₗ cycles₁.subtype

/-- The generator `z` as a cycle. -/
noncomputable abbrev zCycle : cycles₁ := ⟨z, boundary_z⟩

theorem φCycles_apply (c : cycles₁) : φCycles c = φ c.val := rfl

theorem ker_φCycles : LinearMap.ker φCycles = boundaries₁ := by
  ext c
  simp only [LinearMap.mem_ker, Submodule.mem_comap, LinearMap.mem_range, φCycles_apply]
  exact (exists_boundary_eq_iff c.property).symm

theorem φCycles_surjective : Function.Surjective φCycles := fun x =>
  ⟨((x.val : ℤ) • zCycle), by
    rw [map_zsmul, φCycles_apply, φ_z, zsmul_eq_mul, mul_one, Int.cast_natCast,
      ZMod.natCast_zmod_val]⟩

/-- **`H₁(K; ℤ) ≅ ℤ/2` as cycles modulo boundaries**, through the mod-`2` cocycle. -/
noncomputable def cyclesQuotientEquiv : (cycles₁ ⧸ boundaries₁) ≃ₗ[ℤ] ZMod 2 :=
  (Submodule.quotEquivOfEq _ _ ker_φCycles.symm).trans
    (φCycles.quotKerEquivOfSurjective φCycles_surjective)

/-- The class of `z` is the generator `1` of `ℤ/2`. -/
theorem cyclesQuotientEquiv_mk_zCycle :
    cyclesQuotientEquiv (Submodule.Quotient.mk zCycle) = 1 := by
  rw [cyclesQuotientEquiv, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk, φCycles_apply, φ_z]

/-! ### The native homology objects -/

/-- The short complex `C₂ → C₁ → C₀` of ordered chains of `K`, with the chain modules as
objects. -/
noncomputable abbrev S₀ : ShortComplex (ModuleCat.{0} ℤ) :=
  ShortComplex.mk (ModuleCat.ofHom (boundary (K := K) ℤ 1)) (ModuleCat.ofHom (boundary ℤ 0)) (by
    rw [← ModuleCat.ofHom_comp, boundary_boundary]
    rfl)

/-- The short complex of the ordered chain complex in degree `1` is `S₀`. -/
noncomputable def scIso : (orderedSimplicialChainComplex K ℤ).sc' 2 1 0 ≅ S₀ :=
  ShortComplex.isoMk (eqToIso (orderedSimplicialChainComplex_X ℤ 2))
    (eqToIso (orderedSimplicialChainComplex_X ℤ 1)) (eqToIso (orderedSimplicialChainComplex_X ℤ 0))
    (by simp [S₀]) (by simp [S₀])

theorem range_moduleCatToCycles : LinearMap.range S₀.moduleCatToCycles = boundaries₁ := by
  ext c
  simp only [LinearMap.mem_range, Submodule.mem_comap, Submodule.coe_subtype]
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨y, rfl⟩
  · rintro ⟨y, hy⟩
    exact ⟨y, Subtype.ext hy⟩

/-- **The first ordered simplicial homology of the projective plane is `ℤ/2`.** -/
noncomputable def orderedSimplicialHomologyOneEquiv :
    (orderedSimplicialChainComplex K ℤ).homology 1 ≃ₗ[ℤ] ZMod 2 :=
  (((orderedSimplicialChainComplex K ℤ).homologyIsoSc' 2 1 0 (by simp) (by simp) ≪≫
    ShortComplex.homologyMapIso scIso ≪≫ S₀.moduleCatHomologyIso).toLinearEquiv.trans
      (Submodule.quotEquivOfEq _ _ range_moduleCatToCycles)).trans cyclesQuotientEquiv

/-- **The first singular homology of the realization of the projective plane is `ℤ/2`**, through
the comparison of ordered simplicial with singular homology. -/
noncomputable def singularHomologyOneEquiv :
    ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of (_root_.AbstractSimplicialComplex.Realization K)) ≃ₗ[ℤ]
        ZMod 2 :=
  (orderedSimplicialHomologyIsoSingularHomology K ℤ 1).symm.toLinearEquiv.trans
    orderedSimplicialHomologyOneEquiv

/-! ### The second homology vanishes -/

/-- Cells of `K` are determined by their vertex sets. -/
theorem cell_eq_iff {n : ℕ} {c d : RealizationCell K n} : c = d ↔ c.val.val = d.val.val :=
  ⟨fun h => h ▸ rfl, RealizationCell.ext⟩

/-- Every `2`-cell spans one of the ten triangles. -/
theorem mem_triangles_of_cell (t : RealizationCell K 2) : t.val.val ∈ triangles := by
  obtain ⟨-, T, hT, htT⟩ := mem_K.mp t.val.property
  have htT' : t.val.val = T := Finset.eq_of_subset_of_card_le htT (by
    rw [t.property]
    clear htT
    revert hT
    revert T
    decide)
  exact htT' ▸ hT

/-- The `2`-cells of `K` are its ten triangles. -/
theorem cell_two_eq (t : RealizationCell K 2) :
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
  have hT := mem_triangles_of_cell t
  simp only [Finset.mem_insert, Finset.mem_singleton] at hT
  rcases hT with h | h | h | h | h | h | h | h | h | h <;>
  simp [cell_eq_iff, h]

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
  rcases cell_two_eq d with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp (config := { decide := true })

/-- **The boundary map `C₂ → C₁` is injective**: there is no nonzero integral `2`-cycle. -/
theorem eq_zero_of_boundary_eq_zero {y : OrderedSimplicialChain K ℤ 2}
    (h : boundary ℤ 1 y = 0) : y = 0 := by
  rw [eq_sum_tri y] at h
  simp only [map_add, boundary_t012, boundary_t023, boundary_t034, boundary_t045, boundary_t015,
    boundary_t124, boundary_t235, boundary_t134, boundary_t245, boundary_t135] at h
  have e01 := congrArg (fun w : OrderedSimplicialChain K ℤ 1 => w (edge 0 1)) h
  have e02 := congrArg (fun w : OrderedSimplicialChain K ℤ 1 => w (edge 0 2)) h
  have e03 := congrArg (fun w : OrderedSimplicialChain K ℤ 1 => w (edge 0 3)) h
  have e04 := congrArg (fun w : OrderedSimplicialChain K ℤ 1 => w (edge 0 4)) h
  have e05 := congrArg (fun w : OrderedSimplicialChain K ℤ 1 => w (edge 0 5)) h
  have e12 := congrArg (fun w : OrderedSimplicialChain K ℤ 1 => w (edge 1 2)) h
  have e13 := congrArg (fun w : OrderedSimplicialChain K ℤ 1 => w (edge 1 3)) h
  have e14 := congrArg (fun w : OrderedSimplicialChain K ℤ 1 => w (edge 1 4)) h
  have e15 := congrArg (fun w : OrderedSimplicialChain K ℤ 1 => w (edge 1 5)) h
  have e23 := congrArg (fun w : OrderedSimplicialChain K ℤ 1 => w (edge 2 3)) h
  have e24 := congrArg (fun w : OrderedSimplicialChain K ℤ 1 => w (edge 2 4)) h
  have e25 := congrArg (fun w : OrderedSimplicialChain K ℤ 1 => w (edge 2 5)) h
  have e34 := congrArg (fun w : OrderedSimplicialChain K ℤ 1 => w (edge 3 4)) h
  have e35 := congrArg (fun w : OrderedSimplicialChain K ℤ 1 => w (edge 3 5)) h
  have e45 := congrArg (fun w : OrderedSimplicialChain K ℤ 1 => w (edge 4 5)) h
  simp (config := { decide := true }) at e01 e02 e03 e04 e05 e12 e13 e14 e15 e23 e24 e25 e34 e35 e45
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

/-- The signed sum `y₂` of all ten triangles is not a cycle: its boundary is `2 z ≠ 0`. So `K`
carries no integral fundamental class. -/
theorem boundary_y₂_ne_zero : boundary ℤ 1 y₂ ≠ 0 := fun h => by
  have := congrArg (fun w : OrderedSimplicialChain K ℤ 1 => w (edge 1 2))
    (boundary_y₂.symm.trans h)
  rw [z_eq] at this
  simp (config := { decide := true }) at this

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

/-- **The second ordered simplicial homology of the projective plane vanishes**: there are no
`3`-cells, and the boundary map on `2`-chains is injective. -/
theorem isZero_orderedSimplicialHomology_two :
    IsZero ((orderedSimplicialChainComplex K ℤ).homology 2) := by
  refine (HomologicalComplex.exactAt_iff_isZero_homology _ 2).mp ?_
  rw [HomologicalComplex.exactAt_iff' _ 3 2 1 (by simp) (by simp)]
  refine (exact_orderedSimplicialChainComplex_d_iff ℤ (n := 2)
    (g := (orderedSimplicialChainComplex K ℤ).d 2 1)
    (HomologicalComplex.d_comp_d _ _ _ _) (eqToIso (orderedSimplicialChainComplex_X ℤ 1))
    (g' := boundary ℤ 1) (by simp)).mpr fun y hy => ⟨0, ?_⟩
  rw [map_zero, eq_zero_of_boundary_eq_zero hy]

/-- **The second singular homology of the realization of the projective plane vanishes**, through
the comparison of ordered simplicial with singular homology. -/
theorem isZero_singularHomology_two :
    IsZero (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of (_root_.AbstractSimplicialComplex.Realization K))) :=
  isZero_orderedSimplicialHomology_two.of_iso
    (orderedSimplicialHomologyIsoSingularHomology K ℤ 2).symm

end TauCeti.ProjectivePlane
