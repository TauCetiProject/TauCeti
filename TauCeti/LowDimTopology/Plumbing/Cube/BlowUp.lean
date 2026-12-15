/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Plumbing.BlowUp
public import TauCeti.LowDimTopology.Plumbing.Cube.Level

/-!
# The cubical section of a vertex blow-up and its homotopy

The lattice of the blow-up of a plumbing graph at a vertex `v` is `Option V → ℤ`, the new vertex
being `none`, and its cubes are the plumbing cubes on `Option V`. Forgetting the coordinate at
`none` projects this cube complex onto the cube complex of `V → ℤ`
(`TauCeti.PlumbingCube.dropNoneChain`). This file specializes the section and the homotopy of
`TauCeti.LowDimTopology.Plumbing.Cube.Level` to the heights `x v + c` over a cube based at `x`,
for an integer `c`; with the weight bounds of
`TauCeti.LowDimTopology.Plumbing.BlowUp.Invariance` they become the homotopy equivalences of
sublevel sets in Némethi's proof of blow-up invariance.

**The section** (`TauCeti.PlumbingCube.blowUpSection v c`) lifts a lattice point `x` of `V → ℤ` to
the point `φ(x, c)` with the coordinate `x v + c` at `none` (`φ` is
`TauCeti.PlumbingGraph.blowUpVertexEquiv`). A cube `(x, I)` with `v ∉ I` lifts to the cube
`(φ(x, c), I)`. If `v ∈ I` the lifted vertices are not the vertices of a cube, since the coordinate
at `none` follows the coordinate at `v`; there the edge from `x` to `x + E_v` lifts to the path
going first along `E_v` and then along `E_none`, and the cube `(x, I)` lifts to the sum of
`(φ(x, c), I)` and the cube `(φ(x, c) + E_v, I - v + none)`
(`TauCeti.PlumbingCube.blowUpSection_single`). It is a cubical chain map
(`TauCeti.PlumbingCube.blowUpSection_comp_cubicalBoundary`) and a right inverse of the projection
(`TauCeti.PlumbingCube.dropNoneChain_comp_blowUpSection`).

**The homotopy** (`TauCeti.PlumbingCube.blowUpHomotopy v c`) sends a cube `C = (y, J)` without the
direction `none` to the strip of cubes `(y[none ↦ j], J + none)` for the integers `j` between the
section level `y v + c` and `y none`, and kills the other cubes
(`TauCeti.PlumbingCube.blowUpHomotopy_single_of_none_notMem`). It contracts each fibre of the
projection onto the section:
`∂ H + H ∂ = id + σ π`
(`TauCeti.PlumbingCube.cubicalBoundary_blowUpHomotopy_add_blowUpHomotopy_cubicalBoundary`), the
cubical form of the statement that the projection is a homotopy equivalence. Both the section and
the homotopy depend on the integer `c`, which the weight bounds fix in terms of the value of the
characteristic covector on the exceptional class.

## Main definitions

* `TauCeti.PlumbingCube.blowUpSection`: the cubical section of the projection through the level
  `x v + c`.
* `TauCeti.PlumbingCube.blowUpHomotopy`: the homotopy between the identity and section after
  projection.

## References

* A. Némethi, *Lattice cohomology of normal surface singularities*,
  [arXiv:0709.0841](https://arxiv.org/abs/0709.0841), Proposition 3.4.2 (blow-up invariance, by
  projection in the direction of the exceptional class).
-/

public section

namespace TauCeti

namespace PlumbingCube

variable {V : Type*} [DecidableEq V]

open PlumbingGraph (blowUpVertexEquiv blowUpVertexEquiv_apply_none blowUpVertexEquiv_apply_some)

/-! ### The section -/

/-- The **cubical section** of the projection through the level `x v + c`: the section
`TauCeti.PlumbingCube.levelSection` through the height `x v + c` over a cube based at `x`. A cube
`(x, I)` goes to the cube `(φ(x, c), I)`, where `φ(x, c)` is `x` with the coordinate `x v + c` at
`none`; if `v ∈ I`, the cube `(φ(x, c) + E_v, I - v + none)` is added, so that the edge from `x` to
`x + E_v` lifts to the path from `φ(x, c)` along `E_v` and then along `E_none` to
`φ(x + E_v, c)`. -/
noncomputable def blowUpSection (v : V) (c : ℤ) :
    (PlumbingCube V →₀ ZMod 2) →ₗ[ZMod 2] PlumbingCube (Option V) →₀ ZMod 2 :=
  levelSection fun D => D.base v + c

/-- The section of a single cube. -/
theorem blowUpSection_single (v : V) (c : ℤ) (D : PlumbingCube V) :
    blowUpSection v c (Finsupp.single D 1) =
      Finsupp.single ⟨blowUpVertexEquiv v (D.base, c), D.directions.map Function.Embedding.some⟩ 1 +
        if v ∈ D.directions then
          Finsupp.single ⟨blowUpVertexEquiv v (D.base, c) + Pi.single (some v) 1,
            Finset.insertNone (D.directions.erase v)⟩ 1
        else 0 := by
  obtain ⟨x, I⟩ := D
  rw [blowUpSection, levelSection_single, faceSum_eq_sum, map_sum]
  dsimp only
  congr 1
  · -- The lift of the cube to its height.
    congr 1
    ext1
    · funext a
      cases a <;> simp [blowUpVertexEquiv_apply_none, blowUpVertexEquiv_apply_some]
    · exact liftAt_directions _ _
  · -- Only the upper face in the direction `v` lies at another height, one above the cube.
    refine (Finset.sum_congr rfl fun w _ => ?_).trans (Finset.sum_ite_eq' I v fun w =>
      Finsupp.single (⟨blowUpVertexEquiv v (x, c) + Pi.single (some v) 1,
        Finset.insertNone (I.erase w)⟩ : PlumbingCube (Option V)) (1 : ZMod 2))
    simp only [map_add, levelStripTo_single, levelStrip_single, min_self, max_self,
      Finset.Ico_self, Finset.sum_empty, zero_add, Pi.add_apply]
    by_cases hw : w = v
    · subst hw
      have h : Finset.Ico (min (x w + 1 + c) (x w + c)) (max (x w + 1 + c) (x w + c)) =
          {x w + c} := by
        ext j
        simp only [Finset.mem_Ico, Finset.mem_singleton]
        omega
      simp only [Pi.single_eq_same, h, Finset.sum_singleton, ↓reduceIte]
      congr 1
      ext1
      · funext a
        cases a <;> simp [blowUpVertexEquiv_apply_none, blowUpVertexEquiv_apply_some,
          Pi.single_apply]
      · exact prismAt_directions _ _
    · simp [Ne.symm hw, hw]

/-- **The section is a right inverse of the projection.** -/
theorem dropNoneChain_comp_blowUpSection (v : V) (c : ℤ) :
    dropNoneChain V ∘ₗ blowUpSection v c = LinearMap.id :=
  dropNoneChain_comp_levelSection _

/-- The section preserves the dimension of cubes. -/
theorem dimension_of_mem_support_blowUpSection_single (v : V) (c : ℤ) {D : PlumbingCube V}
    {E : PlumbingCube (Option V)} (hE : E ∈ (blowUpSection v c (Finsupp.single D 1)).support) :
    E.dimension = D.dimension :=
  dimension_of_mem_support_levelSection_single _ hE

/-- **The section is a cubical chain map.** -/
theorem blowUpSection_comp_cubicalBoundary (v : V) (c : ℤ) :
    blowUpSection v c ∘ₗ cubicalBoundary V = cubicalBoundary (Option V) ∘ₗ blowUpSection v c :=
  (cubicalBoundary_comp_levelSection _).symm

/-! ### The homotopy -/

/-- The **cubical homotopy** contracting the fibres of the projection onto the section through the
level `x v + c`: the homotopy `TauCeti.PlumbingCube.levelHomotopy` for the heights `x v + c`. A
cube `(y, J)` without the direction `none` goes to the strip of the cubes `(y[none ↦ j], J + none)`
for the integers `j` from the section level `y v + c` to `y none` (either way round); a cube
spanning the direction `none` goes to zero. -/
noncomputable def blowUpHomotopy (v : V) (c : ℤ) :
    (PlumbingCube (Option V) →₀ ZMod 2) →ₗ[ZMod 2] PlumbingCube (Option V) →₀ ZMod 2 :=
  levelHomotopy fun D => D.base v + c

/-- The homotopy of a cube without the direction `none` is the strip of cubes between the section
level and the cube. -/
theorem blowUpHomotopy_single_of_none_notMem (v : V) (c : ℤ) {C : PlumbingCube (Option V)}
    (h : none ∉ C.directions) :
    blowUpHomotopy v c (Finsupp.single C 1) =
      ∑ j ∈ Finset.Ico (min (C.base (some v) + c) (C.base none))
          (max (C.base (some v) + c) (C.base none)),
        Finsupp.single ⟨Function.update C.base none j, insert none C.directions⟩ 1 := by
  rw [blowUpHomotopy, levelHomotopy_single_of_none_notMem _ h, levelStrip_single, dropNone_base,
    min_comm, max_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  ext1
  · funext a
    cases a <;> simp
  · rw [prismAt_directions, dropNone_directions, Finset.insertNone_eraseNone]

/-- The homotopy vanishes on a cube spanning the direction `none`. -/
theorem blowUpHomotopy_single_of_none_mem (v : V) (c : ℤ) {C : PlumbingCube (Option V)}
    (h : none ∈ C.directions) : blowUpHomotopy v c (Finsupp.single C 1) = 0 :=
  levelHomotopy_single_of_none_mem _ h

/-- The homotopy raises the dimension of cubes by one. -/
theorem dimension_of_mem_support_blowUpHomotopy_single (v : V) (c : ℤ)
    {C D : PlumbingCube (Option V)} (hD : D ∈ (blowUpHomotopy v c (Finsupp.single C 1)).support) :
    D.dimension = C.dimension + 1 :=
  dimension_of_mem_support_levelHomotopy_single _ hD

/-- **The homotopy contracts the fibres of the projection onto the section:**
`∂ H + H ∂ = id + σ π` over `𝔽₂`. -/
theorem cubicalBoundary_blowUpHomotopy_add_blowUpHomotopy_cubicalBoundary (v : V) (c : ℤ)
    (x : PlumbingCube (Option V) →₀ ZMod 2) :
    cubicalBoundary (Option V) (blowUpHomotopy v c x) +
        blowUpHomotopy v c (cubicalBoundary (Option V) x) =
      x + blowUpSection v c (dropNoneChain V x) :=
  LinearMap.congr_fun (cubicalBoundary_comp_levelHomotopy_add _) x

end PlumbingCube

end TauCeti
