/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Option
public import TauCeti.Algebra.BigOperators.Intervals.ZModTwo
public import TauCeti.LowDimTopology.Plumbing.Cube.Boundary
public import TauCeti.LowDimTopology.Plumbing.Cube.Option
import Mathlib.Tactic.Abel
import TauCeti.Algebra.Module.ZMod.Sign
import TauCeti.Data.Finset.Option
import TauCeti.LinearAlgebra.Finsupp.Supported

/-!
# Forgetting an extra coordinate: cubical sections through prescribed levels

Adjoin a coordinate `none` to a lattice `V → ℤ`, so that the cubes of `Option V → ℤ` lie over the
cubes of `V → ℤ` under the projection `TauCeti.PlumbingCube.dropNoneChain` forgetting `none`. This
file builds, for an arbitrary choice of a height `ℓ D` over every cube `D` of `V → ℤ`, a cubical
section of the projection through these heights and a homotopy contracting the fibres of the
projection onto it. All maps are on cubical chains over `𝔽₂`, and nothing about weights is used;
the point of allowing an arbitrary height function is that a weight filtration may force the height
over a cube to depend on the cube. This is the case for the blow-up of a plumbing graph along an
edge (`TauCeti.LowDimTopology.Plumbing.EdgeBlowUp.Invariance`), where no section through a fixed
affine function of the base point respects the weights. The blow-up of a vertex is the instance
`ℓ D = D.base v + c` (`TauCeti.LowDimTopology.Plumbing.Cube.BlowUp`).

**The projection** (`TauCeti.PlumbingCube.dropNoneChain`) sends a cube without the direction `none`
to its projection `TauCeti.PlumbingCube.dropNone`, and kills the cubes spanning the direction
`none`, which project to lower-dimensional cubes. It is a cubical chain map
(`TauCeti.PlumbingCube.dropNoneChain_comp_cubicalBoundary`): the two faces of a cube in the
direction `none` have the same projection, and cancel over `𝔽₂`.

**Constant heights.** A cube `D` lifts to the cube `D.liftAt j` at the height `j` in the coordinate
`none`, and spans the prism `D.prismAt j` from the height `j` to `j + 1`. Lifting to a constant
height is a cubical chain map (`TauCeti.PlumbingCube.cubicalBoundary_comp_levelLift`), and the
strips of prisms between the heights `a` and `b` (`TauCeti.PlumbingCube.levelStrip`) are homotopies
between the lifts to `a` and to `b`: `∂ S + S ∂ = L_a + L_b` over `𝔽₂`
(`TauCeti.PlumbingCube.cubicalBoundary_comp_levelStrip_add`). Strips add along heights,
`S(a, b) + S(b, c) = S(a, c)` (`TauCeti.PlumbingCube.levelStrip_add_levelStrip`).

**Varying heights.** For a height function `ℓ`, the section (`TauCeti.PlumbingCube.levelSection`)
sends a cube `D` to its lift at the height `ℓ D` plus, for every face `F` of `D`, the strip over `F`
from `ℓ F` to `ℓ D`:

`σ(D) = L_{ℓ D}(D) + ∑_F S(ℓ F, ℓ D)(F)`.

The strips over the faces correct the boundary of the lift, whose faces sit at the height `ℓ D`
rather than at their own heights; their own boundaries cancel in pairs over the codimension-two
faces of `D`, by additivity of strips. So `σ` is a cubical chain map
(`TauCeti.PlumbingCube.cubicalBoundary_comp_levelSection`) and a right inverse of the projection
(`TauCeti.PlumbingCube.dropNoneChain_comp_levelSection`). The homotopy
(`TauCeti.PlumbingCube.levelHomotopy`) sends a cube `C` without the direction `none`, at the height
`c` over the cube `D`, to the strip over `D` from `c` to `ℓ D`, and the other cubes to zero. It
satisfies `∂ H + H ∂ = id + σ π`
(`TauCeti.PlumbingCube.cubicalBoundary_comp_levelHomotopy_add`).

## Main definitions

* `TauCeti.PlumbingCube.dropNoneChain`: the cubical projection forgetting the coordinate `none`.
* `TauCeti.PlumbingCube.liftAt`, `TauCeti.PlumbingCube.prismAt`: a cube lifted to a height, and
  the prism over a cube from a height to the next one.
* `TauCeti.PlumbingCube.levelLift`, `TauCeti.PlumbingCube.levelStrip`: lifting to a constant height
  and the strips between two heights, on chains.
* `TauCeti.PlumbingCube.levelSection`: the section through the heights of a height function.
* `TauCeti.PlumbingCube.levelHomotopy`: the homotopy between the identity and the section after
  the projection.

## Main results

* `TauCeti.PlumbingCube.dropNoneChain_comp_cubicalBoundary`: the projection is a cubical chain map.
* `TauCeti.PlumbingCube.cubicalBoundary_comp_levelSection`,
  `TauCeti.PlumbingCube.dropNoneChain_comp_levelSection`: the section is a cubical chain map and a
  right inverse of the projection.
* `TauCeti.PlumbingCube.cubicalBoundary_comp_levelHomotopy_add`: `∂ H + H ∂ = id + σ π`.

## References

* A. Némethi, *Lattice cohomology of normal surface singularities*,
  [arXiv:0709.0841](https://arxiv.org/abs/0709.0841), Proposition 3.4.2 (blow-up invariance, by
  projection in the direction of the exceptional class).
-/

public section

namespace TauCeti

namespace PlumbingCube

variable {V : Type*}

/-! ### Cubes at a height -/

/-- The cube `D` lifted to the height `j` in the coordinate `none`: its base point is that of `D`
with the value `j` at `none`, and its directions are those of `D`. -/
def liftAt (D : PlumbingCube V) (j : ℤ) : PlumbingCube (Option V) :=
  ⟨fun a => a.elim j D.base, D.directions.map Function.Embedding.some⟩

/-- The prism over the cube `D` from the height `j` to `j + 1` in the coordinate `none`: its base
point is that of `D` with the value `j` at `none`, and it spans the directions of `D` and `none`. -/
def prismAt (D : PlumbingCube V) (j : ℤ) : PlumbingCube (Option V) :=
  ⟨fun a => a.elim j D.base, D.directions.insertNone⟩

@[simp]
theorem liftAt_base_none (D : PlumbingCube V) (j : ℤ) : (D.liftAt j).base none = j :=
  (rfl)

@[simp]
theorem liftAt_base_some (D : PlumbingCube V) (j : ℤ) (w : V) :
    (D.liftAt j).base (some w) = D.base w :=
  (rfl)

@[simp]
theorem liftAt_directions (D : PlumbingCube V) (j : ℤ) :
    (D.liftAt j).directions = D.directions.map Function.Embedding.some :=
  (rfl)

@[simp]
theorem prismAt_base_none (D : PlumbingCube V) (j : ℤ) : (D.prismAt j).base none = j :=
  (rfl)

@[simp]
theorem prismAt_base_some (D : PlumbingCube V) (j : ℤ) (w : V) :
    (D.prismAt j).base (some w) = D.base w :=
  (rfl)

@[simp]
theorem prismAt_directions (D : PlumbingCube V) (j : ℤ) :
    (D.prismAt j).directions = D.directions.insertNone :=
  (rfl)

/-- A lifted cube does not span the direction `none`. -/
theorem none_notMem_liftAt_directions (D : PlumbingCube V) (j : ℤ) :
    none ∉ (D.liftAt j).directions := by
  rw [liftAt_directions]
  simp

/-- A prism spans the direction `none`. -/
theorem none_mem_prismAt_directions (D : PlumbingCube V) (j : ℤ) :
    none ∈ (D.prismAt j).directions := by
  rw [prismAt_directions]
  simp

/-- A lifted cube projects to the cube it lifts. -/
@[simp]
theorem dropNone_liftAt (D : PlumbingCube V) (j : ℤ) : (D.liftAt j).dropNone = D := by
  ext1
  · funext w
    rw [dropNone_base, liftAt_base_some]
  · rw [dropNone_directions, liftAt_directions, Finset.eraseNone_map_some]

/-- A prism projects to the cube it lies over. -/
@[simp]
theorem dropNone_prismAt (D : PlumbingCube V) (j : ℤ) : (D.prismAt j).dropNone = D := by
  ext1
  · funext w
    rw [dropNone_base, prismAt_base_some]
  · rw [dropNone_directions, prismAt_directions]
    ext w
    simp

/-- A cube without the direction `none` is the lift of its projection to its height. -/
theorem liftAt_dropNone_of_none_notMem {C : PlumbingCube (Option V)} (h : none ∉ C.directions) :
    C.dropNone.liftAt (C.base none) = C := by
  classical
  ext1
  · funext a
    cases a <;> simp
  · rw [liftAt_directions, dropNone_directions, Finset.map_some_eraseNone,
      Finset.erase_eq_of_notMem h]

/-- A cube spanning the direction `none` is the prism over its projection from its height. -/
theorem prismAt_dropNone_of_none_mem {C : PlumbingCube (Option V)} (h : none ∈ C.directions) :
    C.dropNone.prismAt (C.base none) = C := by
  classical
  ext1
  · funext a
    cases a <;> simp
  · rw [prismAt_directions, dropNone_directions, Finset.insertNone_eraseNone,
      Finset.insert_eq_of_mem h]

@[simp]
theorem dimension_liftAt (D : PlumbingCube V) (j : ℤ) :
    (D.liftAt j).dimension = D.dimension :=
  Finset.card_map _

@[simp]
theorem dimension_prismAt (D : PlumbingCube V) (j : ℤ) :
    (D.prismAt j).dimension = D.dimension + 1 :=
  Finset.card_insertNone _

section Vertices

variable [DecidableEq V] [DecidableEq (V → ℤ)] [DecidableEq (Option V → ℤ)]

/-- The vertices of a cube lifted to the height `j` are the lifts of its vertices to that height. -/
theorem mem_vertices_liftAt {D : PlumbingCube V} {j : ℤ} {Y : Option V → ℤ} :
    Y ∈ (D.liftAt j).vertices ↔ ∃ y ∈ D.vertices, (fun a => a.elim j y) = Y := by
  simp only [vertices_def, PlumbingGraph.mem_cubeVertices_iff_forall]
  constructor
  · intro hY
    refine ⟨fun w => Y (some w), fun w => ?_, funext fun a => ?_⟩
    · simpa using hY (some w)
    · cases a with
      | none => exact (by simpa using hY none : Y none = j).symm
      | some w => rfl
  · rintro ⟨y, hy, rfl⟩ a
    cases a with
    | none => exact Or.inl rfl
    | some w => simpa using hy w

/-- The vertices of the prism over a cube from the height `j` are the points at the height `j` or
`j + 1` over the vertices of the cube. -/
theorem mem_vertices_prismAt {D : PlumbingCube V} {j : ℤ} {Y : Option V → ℤ} :
    Y ∈ (D.prismAt j).vertices ↔
      (Y none = j ∨ Y none = j + 1) ∧ (fun w => Y (some w)) ∈ D.vertices := by
  simp only [vertices_def, PlumbingGraph.mem_cubeVertices_iff_forall]
  constructor
  · intro hY
    refine ⟨?_, fun w => by simpa using hY (some w)⟩
    rcases hY none with h | ⟨_, h⟩
    · exact Or.inl h
    · exact Or.inr h
  · rintro ⟨hnone, hsome⟩ a
    cases a with
    | none => simpa using hnone
    | some w => simpa using hsome w

end Vertices

/-! ### The projection -/

section Projection

variable [DecidableEq V]

-- The projection of a single cube: zero if it spans the direction `none`, its projection
-- otherwise.
private noncomputable def dropNoneCube (C : PlumbingCube (Option V)) : PlumbingCube V →₀ ZMod 2 :=
  if none ∈ C.directions then 0 else Finsupp.single C.dropNone 1

variable (V) in
/-- The **cubical projection** forgetting the coordinate `none`: it sends a cube without the
direction `none` to its projection `TauCeti.PlumbingCube.dropNone`, and a cube spanning the
direction `none`, whose projection has lower dimension, to zero. -/
noncomputable def dropNoneChain :
    (PlumbingCube (Option V) →₀ ZMod 2) →ₗ[ZMod 2] PlumbingCube V →₀ ZMod 2 :=
  Finsupp.linearCombination (ZMod 2) dropNoneCube

/-- The projection of a cube without the direction `none` is its projected cube. -/
@[simp]
theorem dropNoneChain_single_of_none_notMem {C : PlumbingCube (Option V)}
    (h : none ∉ C.directions) (a : ZMod 2) :
    dropNoneChain V (Finsupp.single C a) = Finsupp.single C.dropNone a := by
  simp [dropNoneChain, dropNoneCube, h]

/-- The projection of a cube spanning the direction `none` vanishes. -/
@[simp]
theorem dropNoneChain_single_of_none_mem {C : PlumbingCube (Option V)}
    (h : none ∈ C.directions) (a : ZMod 2) :
    dropNoneChain V (Finsupp.single C a) = 0 := by
  simp [dropNoneChain, dropNoneCube, h]

/-- **The projection is a cubical chain map.** The two faces of a cube in the direction `none`
have the same projection and cancel over `𝔽₂`; the faces in the other directions project to the
faces of the projected cube. -/
theorem dropNoneChain_comp_cubicalBoundary :
    dropNoneChain V ∘ₗ cubicalBoundary (Option V) = cubicalBoundary V ∘ₗ dropNoneChain V := by
  refine Finsupp.lhom_ext' fun C => LinearMap.ext_ring ?_
  obtain ⟨y, J⟩ := C
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, cubicalBoundary_single, one_smul,
    faceSum_eq_sum, map_sum, map_add]
  by_cases h : none ∈ J
  · rw [dropNoneChain_single_of_none_mem h, map_zero, ← Finset.add_sum_erase _ _ h,
      Finset.sum_eq_zero fun a ha => ?_, add_zero]
    · rw [dropNoneChain_single_of_none_notMem (by simp), dropNoneChain_single_of_none_notMem
        (by simp), dropNone_mk, dropNone_mk]
      simp [ZModModule.add_self]
    · have ha' : a ≠ none := (Finset.mem_erase.mp ha).1
      rw [dropNoneChain_single_of_none_mem (Finset.mem_erase.mpr ⟨ha'.symm, h⟩),
        dropNoneChain_single_of_none_mem (Finset.mem_erase.mpr ⟨ha'.symm, h⟩), add_zero]
  · rw [dropNoneChain_single_of_none_notMem h, cubicalBoundary_single, one_smul, faceSum_eq_sum]
    have hJ : J.eraseNone.map Function.Embedding.some = J := by
      rw [Finset.map_some_eraseNone, Finset.erase_eq_of_notMem h]
    refine (Finset.sum_congr hJ.symm fun _ _ => rfl).trans ?_
    rw [Finset.sum_map, dropNone_directions]
    refine Finset.sum_congr rfl fun w _ => ?_
    have hw : none ∉ J.erase (some w) := fun hn => h (Finset.mem_of_mem_erase hn)
    rw [Function.Embedding.some_apply, dropNoneChain_single_of_none_notMem hw,
      dropNoneChain_single_of_none_notMem hw, dropNone_mk, dropNone_mk, dropNone_mk,
      Finset.eraseNone_erase_some]
    congr 2
    exact PlumbingCube.ext (funext fun u => by simp [Pi.single_apply]) rfl

/-- The projection preserves the dimension of cubes. -/
theorem dimension_of_mem_support_dropNoneChain_single {C : PlumbingCube (Option V)}
    {D : PlumbingCube V} (hD : D ∈ (dropNoneChain V (Finsupp.single C 1)).support) :
    D.dimension = C.dimension := by
  by_cases h : none ∈ C.directions
  · simp [dropNoneChain_single_of_none_mem h] at hD
  · rw [dropNoneChain_single_of_none_notMem h] at hD
    rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hD),
      dimension_dropNone_of_none_notMem C h]

end Projection

/-! ### Lifting to a constant height, prisms and strips -/

variable (V) in
/-- **Lifting chains to the constant height `j`** in the coordinate `none`. -/
noncomputable def levelLift (j : ℤ) :
    (PlumbingCube V →₀ ZMod 2) →ₗ[ZMod 2] PlumbingCube (Option V) →₀ ZMod 2 :=
  Finsupp.lmapDomain (ZMod 2) (ZMod 2) fun D => D.liftAt j

@[simp]
theorem levelLift_single (j : ℤ) (D : PlumbingCube V) (a : ZMod 2) :
    levelLift V j (Finsupp.single D a) = Finsupp.single (D.liftAt j) a :=
  Finsupp.mapDomain_single

variable (V) in
/-- The **prisms** from the height `j` to `j + 1` over the cubes of a chain. -/
noncomputable def levelPrism (j : ℤ) :
    (PlumbingCube V →₀ ZMod 2) →ₗ[ZMod 2] PlumbingCube (Option V) →₀ ZMod 2 :=
  Finsupp.lmapDomain (ZMod 2) (ZMod 2) fun D => D.prismAt j

@[simp]
theorem levelPrism_single (j : ℤ) (D : PlumbingCube V) (a : ZMod 2) :
    levelPrism V j (Finsupp.single D a) = Finsupp.single (D.prismAt j) a :=
  Finsupp.mapDomain_single

variable (V) in
/-- The **strip between the heights `a` and `b`** over the cubes of a chain: the sum of the prisms
from `j` to `j + 1` for the integers `j` from `a` to `b`, either way round. -/
noncomputable def levelStrip (a b : ℤ) :
    (PlumbingCube V →₀ ZMod 2) →ₗ[ZMod 2] PlumbingCube (Option V) →₀ ZMod 2 :=
  ∑ j ∈ Finset.Ico (min a b) (max a b), levelPrism V j

theorem levelStrip_apply (a b : ℤ) (c : PlumbingCube V →₀ ZMod 2) :
    levelStrip V a b c = ∑ j ∈ Finset.Ico (min a b) (max a b), levelPrism V j c := by
  rw [levelStrip, LinearMap.sum_apply]

theorem levelStrip_single (a b : ℤ) (D : PlumbingCube V) :
    levelStrip V a b (Finsupp.single D 1) =
      ∑ j ∈ Finset.Ico (min a b) (max a b), Finsupp.single (D.prismAt j) 1 := by
  simp only [levelStrip_apply, levelPrism_single]

/-- The strip between `a` and `b` is the strip between `b` and `a`. -/
theorem levelStrip_comm (a b : ℤ) : levelStrip V a b = levelStrip V b a := by
  rw [levelStrip, levelStrip, min_comm, max_comm]

/-- **Strips add along heights:** `S(a, b) + S(b, c) = S(a, c)` over `𝔽₂`. -/
theorem levelStrip_add_levelStrip (a b c : ℤ) :
    levelStrip V a b + levelStrip V b c = levelStrip V a c := by
  rw [levelStrip, levelStrip, levelStrip]
  exact Finset.sum_Ico_min_max_add_sum_Ico_min_max (fun j => levelPrism V j) a b c

/-- The strip from a height to the next one is the prism between them. -/
theorem levelStrip_add_one (j : ℤ) : levelStrip V j (j + 1) = levelPrism V j := by
  have h : Finset.Ico j (j + 1) = {j} := by
    ext i
    simp only [Finset.mem_Ico, Finset.mem_singleton]
    omega
  rw [levelStrip, min_eq_left (by omega), max_eq_right (by omega), h, Finset.sum_singleton]

variable [DecidableEq V]

-- Moving the base point of a lifted cube in an old direction.
private theorem elim_add_single_some (x : V → ℤ) (j : ℤ) (w : V) :
    (fun a : Option V => a.elim j x) + Pi.single (some w) 1 =
      fun a => a.elim j (x + Pi.single w 1) := by
  funext a
  cases a <;> simp [Pi.single_apply]

-- Moving the base point of a lifted cube in the direction `none`.
private theorem elim_add_single_none (x : V → ℤ) (j : ℤ) :
    (fun a : Option V => a.elim j x) + Pi.single none 1 = fun a => a.elim (j + 1) x := by
  funext a
  cases a <;> simp

-- Erasing an old direction commutes with the inclusion of the old directions.
private theorem map_some_erase (I : Finset V) (w : V) :
    (I.map Function.Embedding.some).erase (some w) = (I.erase w).map Function.Embedding.some :=
  (Finset.map_erase _ _ _).symm

/-- **Lifting to a constant height is a cubical chain map.** -/
theorem cubicalBoundary_comp_levelLift (j : ℤ) :
    cubicalBoundary (Option V) ∘ₗ levelLift V j = levelLift V j ∘ₗ cubicalBoundary V := by
  refine Finsupp.lhom_ext' fun D => LinearMap.ext_ring ?_
  obtain ⟨x, I⟩ := D
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, levelLift_single, cubicalBoundary_single,
    one_smul, faceSum_eq_sum, map_sum, map_add]
  rw [liftAt_directions, Finset.sum_map]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [Function.Embedding.some_apply, liftAt, map_some_erase, elim_add_single_some]

/-- Lifting to a constant height is a right inverse of the projection. -/
theorem dropNoneChain_comp_levelLift (j : ℤ) : dropNoneChain V ∘ₗ levelLift V j = LinearMap.id := by
  refine Finsupp.lhom_ext' fun D => LinearMap.ext_ring ?_
  simp [dropNoneChain_single_of_none_notMem (none_notMem_liftAt_directions D j)]

/-- **The boundary of a prism** consists of the cube lifted to its two ends and the prisms over
the faces of the cube: `∂ P_j + P_j ∂ = L_j + L_{j + 1}` over `𝔽₂`. -/
theorem cubicalBoundary_comp_levelPrism_add (j : ℤ) :
    cubicalBoundary (Option V) ∘ₗ levelPrism V j + levelPrism V j ∘ₗ cubicalBoundary V =
      levelLift V j + levelLift V (j + 1) := by
  refine Finsupp.lhom_ext' fun D => LinearMap.ext_ring ?_
  obtain ⟨x, I⟩ := D
  simp only [LinearMap.add_apply, LinearMap.comp_apply, Finsupp.lsingle_apply, levelPrism_single,
    levelLift_single, cubicalBoundary_single, one_smul, faceSum_eq_sum, map_sum, map_add]
  rw [prismAt_directions, Finset.sum_insertNone]
  simp only [prismAt, liftAt, Finset.insertNone_erase_none, Finset.insertNone_erase_some,
    elim_add_single_none, elim_add_single_some]
  rw [add_assoc, ← Finset.sum_add_distrib]
  simp [ZModModule.add_self]

/-- The projection kills prisms. -/
theorem dropNoneChain_comp_levelPrism (j : ℤ) : dropNoneChain V ∘ₗ levelPrism V j = 0 := by
  refine Finsupp.lhom_ext' fun D => LinearMap.ext_ring ?_
  simp [dropNoneChain_single_of_none_mem (none_mem_prismAt_directions D j)]

/-- **Strips are homotopies between lifts:** `∂ S(a, b) + S(a, b) ∂ = L_a + L_b` over `𝔽₂`. -/
theorem cubicalBoundary_comp_levelStrip_add (a b : ℤ) :
    cubicalBoundary (Option V) ∘ₗ levelStrip V a b + levelStrip V a b ∘ₗ cubicalBoundary V =
      levelLift V a + levelLift V b := by
  refine LinearMap.ext fun c => ?_
  simp only [LinearMap.add_apply, LinearMap.comp_apply, levelStrip_apply, map_sum,
    ← Finset.sum_add_distrib]
  have h : ∀ j, cubicalBoundary (Option V) (levelPrism V j c) +
      levelPrism V j (cubicalBoundary V c) = levelLift V j c + levelLift V (j + 1) c := fun j =>
    LinearMap.congr_fun (cubicalBoundary_comp_levelPrism_add j) c
  simp only [h]
  exact Finset.sum_Ico_min_max_add_add_one (fun j => levelLift V j c) a b

/-- The projection kills strips. -/
theorem dropNoneChain_comp_levelStrip (a b : ℤ) : dropNoneChain V ∘ₗ levelStrip V a b = 0 := by
  refine LinearMap.ext fun c => ?_
  simp only [LinearMap.comp_apply, levelStrip_apply, map_sum, LinearMap.zero_apply]
  exact Finset.sum_eq_zero fun j _ =>
    (LinearMap.congr_fun (dropNoneChain_comp_levelPrism j) c).trans (LinearMap.zero_apply c)

/-! ### The section through prescribed heights -/

variable (ℓ : PlumbingCube V → ℤ)

/-- The strips over the cubes `G` of a chain from their heights `ℓ G` to the common height `z`. -/
noncomputable def levelStripTo (z : ℤ) :
    (PlumbingCube V →₀ ZMod 2) →ₗ[ZMod 2] PlumbingCube (Option V) →₀ ZMod 2 :=
  Finsupp.linearCombination (ZMod 2) fun G => levelStrip V (ℓ G) z (Finsupp.single G 1)

omit [DecidableEq V] in
@[simp]
theorem levelStripTo_single (z : ℤ) (G : PlumbingCube V) :
    levelStripTo ℓ z (Finsupp.single G 1) = levelStrip V (ℓ G) z (Finsupp.single G 1) := by
  rw [levelStripTo, Finsupp.linearCombination_single, one_smul]

omit [DecidableEq V] in
/-- A strip between two common heights splits at the heights of the cubes:
`S(a, b) = S(ℓ, a) + S(ℓ, b)`. -/
theorem levelStrip_eq_levelStripTo_add (a b : ℤ) :
    levelStrip V a b = levelStripTo ℓ a + levelStripTo ℓ b := by
  refine Finsupp.lhom_ext' fun G => LinearMap.ext_ring ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.add_apply,
    levelStripTo_single, levelStripTo_single, ← LinearMap.add_apply, levelStrip_comm (ℓ G) a,
    levelStrip_add_levelStrip]

/-- The projection kills the strips to a common height. -/
theorem dropNoneChain_comp_levelStripTo (z : ℤ) : dropNoneChain V ∘ₗ levelStripTo ℓ z = 0 := by
  refine Finsupp.lhom_ext' fun G => LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.zero_comp, LinearMap.zero_apply,
    levelStripTo_single]
  exact LinearMap.congr_fun (dropNoneChain_comp_levelStrip (ℓ G) z) _

/-- The **section of the projection through the heights `ℓ`**: a cube `D` goes to its lift to the
height `ℓ D` plus the strips over its faces `F` from their heights `ℓ F` to `ℓ D`. -/
noncomputable def levelSection :
    (PlumbingCube V →₀ ZMod 2) →ₗ[ZMod 2] PlumbingCube (Option V) →₀ ZMod 2 :=
  Finsupp.linearCombination (ZMod 2) fun D =>
    Finsupp.single (D.liftAt (ℓ D)) 1 + levelStripTo ℓ (ℓ D) D.faceSum

theorem levelSection_single (D : PlumbingCube V) :
    levelSection ℓ (Finsupp.single D 1) =
      Finsupp.single (D.liftAt (ℓ D)) 1 + levelStripTo ℓ (ℓ D) D.faceSum := by
  rw [levelSection, Finsupp.linearCombination_single, one_smul]

/-- The boundary of the strips to a common height `z`: `∂ S(ℓ, z) = σ + L_z + S(ℓ, z) ∂`. -/
theorem cubicalBoundary_comp_levelStripTo (z : ℤ) :
    cubicalBoundary (Option V) ∘ₗ levelStripTo ℓ z =
      levelSection ℓ + levelLift V z + levelStripTo ℓ z ∘ₗ cubicalBoundary V := by
  refine Finsupp.lhom_ext' fun G => LinearMap.ext_ring ?_
  have h₀ := LinearMap.congr_fun (cubicalBoundary_comp_levelStrip_add (V := V) (ℓ G) z)
    (Finsupp.single G 1)
  have hsplit := LinearMap.congr_fun (levelStrip_eq_levelStripTo_add ℓ (ℓ G) z)
    (cubicalBoundary V (Finsupp.single G 1))
  simp only [LinearMap.add_apply, LinearMap.comp_apply] at h₀ hsplit
  -- The boundary of the strip over `G`, read off the homotopy formula of strips.
  have h₁ : cubicalBoundary (Option V) (levelStrip V (ℓ G) z (Finsupp.single G 1)) =
      levelLift V (ℓ G) (Finsupp.single G 1) + levelLift V z (Finsupp.single G 1) +
        levelStrip V (ℓ G) z (cubicalBoundary V (Finsupp.single G 1)) :=
    ZModModule.add_eq_iff_eq_add.mp h₀
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.add_apply]
  rw [levelStripTo_single, h₁, hsplit, levelSection_single, levelLift_single,
    cubicalBoundary_single, one_smul]
  abel

/-- **The section through prescribed heights is a cubical chain map.** -/
theorem cubicalBoundary_comp_levelSection :
    cubicalBoundary (Option V) ∘ₗ levelSection ℓ = levelSection ℓ ∘ₗ cubicalBoundary V := by
  refine Finsupp.lhom_ext' fun D => LinearMap.ext_ring ?_
  have h := LinearMap.congr_fun (cubicalBoundary_comp_levelStripTo ℓ (ℓ D)) D.faceSum
  have hL := LinearMap.congr_fun (cubicalBoundary_comp_levelLift (V := V) (ℓ D))
    (Finsupp.single D 1)
  simp only [LinearMap.comp_apply, LinearMap.add_apply, levelLift_single, cubicalBoundary_single,
    one_smul, cubicalBoundary_faceSum, map_zero, add_zero] at h hL
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, levelSection_single, map_add, h, hL,
    cubicalBoundary_single, one_smul]
  rw [add_left_comm, ZModModule.add_self, add_zero]

/-- **The section through prescribed heights is a right inverse of the projection.** -/
theorem dropNoneChain_comp_levelSection : dropNoneChain V ∘ₗ levelSection ℓ = LinearMap.id := by
  refine Finsupp.lhom_ext' fun D => LinearMap.ext_ring ?_
  have h := LinearMap.congr_fun (dropNoneChain_comp_levelStripTo ℓ (ℓ D)) D.faceSum
  simp only [LinearMap.comp_apply, LinearMap.zero_apply] at h
  simp [levelSection_single, h, dropNoneChain_single_of_none_notMem
    (none_notMem_liftAt_directions D (ℓ D))]

/-! ### The homotopy -/

-- The homotopy on a single cube.
private noncomputable def levelHomotopyCube (C : PlumbingCube (Option V)) :
    PlumbingCube (Option V) →₀ ZMod 2 :=
  if none ∈ C.directions then 0 else
    levelStrip V (C.base none) (ℓ C.dropNone) (Finsupp.single C.dropNone 1)

/-- The **homotopy contracting the fibres of the projection** onto the section through the heights
`ℓ`. A cube `C` without the direction `none`, at the height `c` over the cube `D`, goes to the strip
over `D` from `c` to `ℓ D`; a cube spanning the direction `none` goes to zero. -/
noncomputable def levelHomotopy :
    (PlumbingCube (Option V) →₀ ZMod 2) →ₗ[ZMod 2] PlumbingCube (Option V) →₀ ZMod 2 :=
  Finsupp.linearCombination (ZMod 2) (levelHomotopyCube ℓ)

/-- The homotopy of a cube without the direction `none` is the strip over its projection from its
height to the prescribed one. -/
theorem levelHomotopy_single_of_none_notMem {C : PlumbingCube (Option V)}
    (h : none ∉ C.directions) :
    levelHomotopy ℓ (Finsupp.single C 1) =
      levelStrip V (C.base none) (ℓ C.dropNone) (Finsupp.single C.dropNone 1) := by
  rw [levelHomotopy, Finsupp.linearCombination_single, one_smul, levelHomotopyCube]
  simp only [h, ↓reduceIte]

/-- The homotopy vanishes on a cube spanning the direction `none`. -/
theorem levelHomotopy_single_of_none_mem {C : PlumbingCube (Option V)}
    (h : none ∈ C.directions) : levelHomotopy ℓ (Finsupp.single C 1) = 0 := by
  rw [levelHomotopy, Finsupp.linearCombination_single, one_smul, levelHomotopyCube]
  simp only [h, ↓reduceIte]

/-- On the lifts to the height `z`, the homotopy is the strip to `z`. -/
theorem levelHomotopy_comp_levelLift (z : ℤ) :
    levelHomotopy ℓ ∘ₗ levelLift V z = levelStripTo ℓ z := by
  refine Finsupp.lhom_ext' fun G => LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, levelLift_single, levelStripTo_single,
    levelHomotopy_single_of_none_notMem ℓ (none_notMem_liftAt_directions G z), liftAt_base_none,
    dropNone_liftAt, levelStrip_comm z]

/-- The homotopy vanishes on prisms. -/
theorem levelHomotopy_comp_levelPrism (j : ℤ) : levelHomotopy ℓ ∘ₗ levelPrism V j = 0 := by
  refine Finsupp.lhom_ext' fun G => LinearMap.ext_ring ?_
  simp [levelHomotopy_single_of_none_mem ℓ (none_mem_prismAt_directions G j)]

/-- **The homotopy contracts the fibres of the projection onto the section:**
`∂ H + H ∂ = id + σ π` over `𝔽₂`. -/
theorem cubicalBoundary_comp_levelHomotopy_add :
    cubicalBoundary (Option V) ∘ₗ levelHomotopy ℓ + levelHomotopy ℓ ∘ₗ cubicalBoundary (Option V) =
      LinearMap.id + levelSection ℓ ∘ₗ dropNoneChain V := by
  refine Finsupp.lhom_ext' fun C => LinearMap.ext_ring ?_
  simp only [LinearMap.add_apply, LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.id_apply]
  by_cases h : none ∈ C.directions
  · -- A prism `P_c(D)`: its boundary is `L_c(D) + L_{c + 1}(D) + P_c(∂ D)`, which the homotopy
    -- sends to the strips from `c` and from `c + 1`, whose sum is `P_c(D)`.
    rw [levelHomotopy_single_of_none_mem ℓ h, map_zero, zero_add,
      dropNoneChain_single_of_none_mem h, map_zero, add_zero]
    rw [← prismAt_dropNone_of_none_mem h, ← levelPrism_single]
    have hP := LinearMap.congr_fun (cubicalBoundary_comp_levelPrism_add (V := V) (C.base none))
      (Finsupp.single C.dropNone 1)
    simp only [LinearMap.add_apply, LinearMap.comp_apply] at hP
    have hP' :
        cubicalBoundary (Option V) (levelPrism V (C.base none) (Finsupp.single C.dropNone 1)) =
        levelLift V (C.base none) (Finsupp.single C.dropNone 1) +
          levelLift V (C.base none + 1) (Finsupp.single C.dropNone 1) +
          levelPrism V (C.base none) (cubicalBoundary V (Finsupp.single C.dropNone 1)) :=
      ZModModule.add_eq_iff_eq_add.mp hP
    have h₁ := LinearMap.congr_fun (levelHomotopy_comp_levelLift ℓ (C.base none))
      (Finsupp.single C.dropNone 1)
    have h₂ := LinearMap.congr_fun (levelHomotopy_comp_levelLift ℓ (C.base none + 1))
      (Finsupp.single C.dropNone 1)
    have h₃ := LinearMap.congr_fun (levelHomotopy_comp_levelPrism ℓ (C.base none))
      (cubicalBoundary V (Finsupp.single C.dropNone 1))
    have h₄ := LinearMap.congr_fun (levelStrip_eq_levelStripTo_add ℓ (C.base none)
      (C.base none + 1)) (Finsupp.single C.dropNone 1)
    simp only [LinearMap.comp_apply, LinearMap.zero_apply, LinearMap.add_apply,
      levelStrip_add_one] at h₁ h₂ h₃ h₄
    rw [hP', map_add, map_add, h₁, h₂, h₃, add_zero, h₄]
  · -- A lift `L_c(D)`: the homotopy sends it and its boundary to the strips to `c`, whose
    -- boundary is `σ(D) + L_c(D)` plus the strips over the faces of `D`.
    rw [dropNoneChain_single_of_none_notMem h, ← liftAt_dropNone_of_none_notMem h,
      ← levelLift_single, dropNone_liftAt]
    have hL := LinearMap.congr_fun (cubicalBoundary_comp_levelLift (V := V) (C.base none))
      (Finsupp.single C.dropNone 1)
    have hH := LinearMap.congr_fun (levelHomotopy_comp_levelLift ℓ (C.base none))
    have hS := LinearMap.congr_fun (cubicalBoundary_comp_levelStripTo ℓ (C.base none))
      (Finsupp.single C.dropNone 1)
    simp only [LinearMap.comp_apply, LinearMap.add_apply] at hL hH hS
    rw [hL, hH, hH, hS, add_assoc, ZModModule.add_self, add_zero, add_comm]

/-! ### Dimensions -/

variable (V) in
-- The chains of cubes of dimension `n`.
private noncomputable def dimensionChains (n : ℕ) :
    Submodule (ZMod 2) (PlumbingCube V →₀ ZMod 2) :=
  Finsupp.supported (ZMod 2) (ZMod 2) {C | C.dimension = n}

omit [DecidableEq V] in
private theorem single_mem_dimensionChains {C : PlumbingCube V} {n : ℕ} (h : C.dimension = n) :
    Finsupp.single C 1 ∈ dimensionChains V n :=
  Finsupp.single_mem_supported _ _ h

omit [DecidableEq V] in
-- A linear map sending the cubes of dimension `n` to chains of dimension `m` sends all chains of
-- dimension `n` there.
private theorem map_mem_dimensionChains {W : Type*}
    {f : (PlumbingCube V →₀ ZMod 2) →ₗ[ZMod 2] PlumbingCube W →₀ ZMod 2} {n m : ℕ}
    (hf : ∀ C : PlumbingCube V, C.dimension = n → f (Finsupp.single C 1) ∈ dimensionChains W m)
    {c : PlumbingCube V →₀ ZMod 2} (hc : c ∈ dimensionChains V n) : f c ∈ dimensionChains W m := by
  induction hc using Finsupp.supported_induction with
  | zero => simp
  | add c d _ _ hc hd => simpa using add_mem hc hd
  | single C hC a =>
    rw [← Finsupp.smul_single_one, map_smul]
    exact Submodule.smul_mem _ _ (hf C hC)

omit [DecidableEq V] in
private theorem levelStrip_mem_dimensionChains (a b : ℤ) {c : PlumbingCube V →₀ ZMod 2} {n : ℕ}
    (hc : c ∈ dimensionChains V n) : levelStrip V a b c ∈ dimensionChains (Option V) (n + 1) := by
  refine map_mem_dimensionChains (fun G hG => ?_) hc
  rw [levelStrip_single]
  exact Submodule.sum_mem _ fun j _ => single_mem_dimensionChains (by simp [hG])

-- The faces of a cube of dimension `n + 1` are a chain of dimension `n`.
private theorem faceSum_mem_dimensionChains {D : PlumbingCube V} {n : ℕ}
    (h : D.dimension = n + 1) : D.faceSum ∈ dimensionChains V n :=
  (Finsupp.mem_supported _ _).mpr fun _ hE => dimension_of_mem_support_faceSum h hE

-- The section through prescribed heights preserves the dimension of a cube.
private theorem levelSection_mem_dimensionChains (D : PlumbingCube V) :
    levelSection ℓ (Finsupp.single D 1) ∈ dimensionChains (Option V) D.dimension := by
  rw [levelSection_single]
  refine add_mem (single_mem_dimensionChains (by simp)) ?_
  obtain h | ⟨n, h⟩ : D.dimension = 0 ∨ ∃ n, D.dimension = n + 1 := by
    rcases D.dimension with _ | n
    · exact Or.inl rfl
    · exact Or.inr ⟨n, rfl⟩
  · rw [faceSum_eq_sum, Finset.card_eq_zero.mp h, Finset.sum_empty, map_zero]
    exact zero_mem _
  · rw [h]
    refine map_mem_dimensionChains (fun G hG => ?_) (faceSum_mem_dimensionChains h)
    rw [levelStripTo_single]
    exact levelStrip_mem_dimensionChains _ _ (single_mem_dimensionChains hG)

/-- The section through prescribed heights preserves the dimension of cubes. -/
theorem dimension_of_mem_support_levelSection_single {D : PlumbingCube V}
    {E : PlumbingCube (Option V)} (hE : E ∈ (levelSection ℓ (Finsupp.single D 1)).support) :
    E.dimension = D.dimension :=
  (Finsupp.mem_supported _ _).mp (levelSection_mem_dimensionChains ℓ D) hE

/-- The homotopy raises the dimension of cubes by one. -/
theorem dimension_of_mem_support_levelHomotopy_single {C E : PlumbingCube (Option V)}
    (hE : E ∈ (levelHomotopy ℓ (Finsupp.single C 1)).support) :
    E.dimension = C.dimension + 1 := by
  by_cases h : none ∈ C.directions
  · simp [levelHomotopy_single_of_none_mem ℓ h] at hE
  · rw [levelHomotopy_single_of_none_notMem ℓ h] at hE
    refine (Finsupp.mem_supported _ _).mp (levelStrip_mem_dimensionChains _ _
      (single_mem_dimensionChains (dimension_dropNone_of_none_notMem C h))) hE

end PlumbingCube

end TauCeti
