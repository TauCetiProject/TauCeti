/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Plumbing.ChainComplex
public import TauCeti.LowDimTopology.Plumbing.Cube.Level
public import TauCeti.LowDimTopology.Plumbing.Filtration.Lift

/-!
# Lattice complexes related by forgetting one coordinate

Let `P` be a plumbing graph on `V` with a characteristic covector `k`, and `P'` a plumbing graph on
`Option V` with a characteristic covector `k'`, as for the blow-up of `P` at a vertex or along an
edge, the new vertex being `none`. Forgetting the coordinate at `none` projects the cubes of `P'`
onto those of `P` (`TauCeti.PlumbingCube.dropNoneChain`), and for every choice of heights
`ℓ : PlumbingCube V → ℤ` the section `TauCeti.PlumbingCube.levelSection ℓ` and the homotopy
`TauCeti.PlumbingCube.levelHomotopy ℓ` of `TauCeti.LowDimTopology.Plumbing.Cube.Level` satisfy the
cubical identities `π σ = id` and `∂ H + H ∂ = id + σ π`. This file turns these identities into a
homotopy equivalence of `𝔽₂[U]`-lattice complexes, once the three maps respect the weights up to a
common shift `κ`:

* every lattice point of `P'` has weight at least that of the point of `P` below it minus `κ`,
  so the projection raises weights by at most `κ`
  (`TauCeti.PlumbingGraph.characteristicWeight_dropNone_le_add`,
  `TauCeti.PlumbingGraph.dropNoneChain_single_mem_sublevelCubeChains`);
* the section sends each cube `D` of `P` into the sublevel set of `P'` at level `w(D) - κ`;
* the homotopy sends each cube `C` of `P'` into the sublevel set of `P'` at level `w(C)`.

Then the projection maps each sublevel set `S_n(P', k')` into `S_{n + κ}(P, k)`, the section maps
`S_n(P, k)` back into `S_{n - κ}(P', k')`, and the homotopy stays inside each `S_n(P', k')`.
Lifting them with `TauCeti.PlumbingGraph.liftCubicalMap`, the shifts `κ` and `-κ` cancel, which
gives the homotopy equivalence `TauCeti.PlumbingGraph.dropNoneHomotopyEquiv`. The weight bounds
are where the two blow-ups differ: they are proved in
`TauCeti.LowDimTopology.Plumbing.BlowUp.Invariance` and
`TauCeti.LowDimTopology.Plumbing.EdgeBlowUp.Invariance`.

## Main definitions

* `TauCeti.PlumbingGraph.dropNoneHomotopyEquiv`: the homotopy equivalence of lattice complexes
  given by the projection forgetting the coordinate `none`, with homotopy inverse the section
  through the heights `ℓ`.

## Main results

* `TauCeti.PlumbingGraph.characteristicWeight_dropNone_le_add`: a pointwise weight bound gives the
  bound on cubes.
* `TauCeti.PlumbingGraph.dropNoneHomotopyEquiv_inv_hom_id`: the section followed by the projection
  is the identity on the nose.

## References

* A. Némethi, *Lattice cohomology of normal surface singularities*,
  [arXiv:0709.0841](https://arxiv.org/abs/0709.0841), Proposition 3.4.2 (homotopy equivalences of
  sublevel sets compatible with the inclusions, by projection in the direction of the exceptional
  class) and Remark 3.4.3(a) (the homological form over `𝔽₂[U]`).
-/

public section

namespace TauCeti

namespace PlumbingGraph

universe u

open CategoryTheory PlumbingCube

variable {V : Type u} [DecidableEq V] [Fintype V] (P : PlumbingGraph V)
  (k : P.characteristicVectors) {P' : PlumbingGraph (Option V)} {k' : P'.characteristicVectors}
  {κ : ℤ}

/-! ### The projection -/

/-- **Forgetting the coordinate `none` raises weights by at most `κ`**, if it does so at every
lattice point. This includes cubes containing the direction `none`. -/
theorem characteristicWeight_dropNone_le_add
    (hw : ∀ y : Option V → ℤ,
      P.characteristicWeight k (fun w => y (some w)) ≤ P'.characteristicWeight k' y + κ)
    (C : PlumbingCube (Option V)) :
    PlumbingCube.characteristicWeight P k C.dropNone ≤ C.characteristicWeight P' k' + κ := by
  classical
  rw [PlumbingCube.characteristicWeight_def]
  refine P.characteristicCubeWeight_le k fun z hz => ?_
  have hz' : z ∈ C.dropNone.vertices := by
    simpa only [PlumbingCube.vertices_def] using hz
  rw [PlumbingCube.vertices_dropNone, Finset.mem_image] at hz'
  obtain ⟨y, hy, rfl⟩ := hz'
  refine (hw y).trans (add_le_add_left ?_ _)
  simpa only [PlumbingCube.characteristicWeight_def] using
    P'.characteristicWeight_le_characteristicCubeWeight _
      (by simpa only [PlumbingCube.vertices_def] using hy)

/-- **The projection raises weights by at most `κ`**, if it does so at every lattice point: it
sends a cube `C` of `P'` into the sublevel set of `P` at level `w(C) + κ`. -/
theorem dropNoneChain_single_mem_sublevelCubeChains
    (hw : ∀ y : Option V → ℤ,
      P.characteristicWeight k (fun w => y (some w)) ≤ P'.characteristicWeight k' y + κ)
    (C : PlumbingCube (Option V)) :
    dropNoneChain V (Finsupp.single C 1) ∈
      P.sublevelCubeChains k (C.characteristicWeight P' k' + κ) := by
  by_cases hC : none ∈ C.directions
  · rw [dropNoneChain_single_of_none_mem hC]
    exact zero_mem _
  · rw [dropNoneChain_single_of_none_notMem hC]
    exact single_mem_sublevelCubeChains (P.characteristicWeight_dropNone_le_add k hw C) 1

/-! ### The homotopy equivalence of lattice complexes -/

variable {ℓ : PlumbingCube V → ℤ}
  (hw : ∀ y : Option V → ℤ,
    P.characteristicWeight k (fun w => y (some w)) ≤ P'.characteristicWeight k' y + κ)
  (hσ : ∀ D : PlumbingCube V, levelSection ℓ (Finsupp.single D 1) ∈
    P'.sublevelCubeChains k' (D.characteristicWeight P k + -κ))
  (hH : ∀ C : PlumbingCube (Option V), levelHomotopy ℓ (Finsupp.single C 1) ∈
    P'.sublevelCubeChains k' (C.characteristicWeight P' k'))

include hw hσ in
-- The lifted section followed by the lifted projection is the identity.
private theorem liftCubicalMap_dropNoneChain_comp_liftCubicalMap_levelSection :
    P'.liftCubicalMap k' P k κ (dropNoneChain V) ∘ₗ
        P.liftCubicalMap k P' k' (-κ) (levelSection ℓ) = LinearMap.id := by
  rw [liftCubicalMap_comp hσ (P.dropNoneChain_single_mem_sublevelCubeChains k hw),
    dropNoneChain_comp_levelSection, neg_add_cancel, liftCubicalMap_id]

include hw hσ hH in
-- The lifted homotopy contracts the lattice complex of `P'` onto the image of the section:
-- `id = H ∂ + ∂ H + σ π`.
private theorem eq_liftCubicalMap_levelHomotopy_add (x : PlumbingChain (Option V)) :
    x = P'.liftCubicalMap k' P' k' 0 (levelHomotopy ℓ) (P'.latticeDifferential k' x) +
      P'.latticeDifferential k' (P'.liftCubicalMap k' P' k' 0 (levelHomotopy ℓ) x) +
      P.liftCubicalMap k P' k' (-κ) (levelSection ℓ)
        (P'.liftCubicalMap k' P k κ (dropNoneChain V) x) := by
  -- The homotopy and the cubical boundary, in the form of the filtration hypothesis with
  -- shift `0`.
  have hH₀ : ∀ C : PlumbingCube (Option V), levelHomotopy ℓ (Finsupp.single C 1) ∈
      P'.sublevelCubeChains k' (C.characteristicWeight P' k' + 0) := fun C => by
    rw [add_zero]
    exact hH C
  have hB : ∀ C : PlumbingCube (Option V), cubicalBoundary (Option V) (Finsupp.single C 1) ∈
      P'.sublevelCubeChains k' (C.characteristicWeight P' k' + 0) := fun C => by
    rw [add_zero]
    exact cubicalBoundary_single_mem_sublevelCubeChains C
  have hid : P'.latticeDifferential k' ∘ₗ P'.liftCubicalMap k' P' k' 0 (levelHomotopy ℓ) +
        P'.liftCubicalMap k' P' k' 0 (levelHomotopy ℓ) ∘ₗ P'.latticeDifferential k' =
      LinearMap.id + P.liftCubicalMap k P' k' (-κ) (levelSection ℓ) ∘ₗ
        P'.liftCubicalMap k' P k κ (dropNoneChain V) := by
    rw [← liftCubicalMap_cubicalBoundary, liftCubicalMap_comp hH₀ hB, liftCubicalMap_comp hB hH₀,
      liftCubicalMap_comp (P.dropNoneChain_single_mem_sublevelCubeChains k hw) hσ,
      add_neg_cancel, add_zero, ← liftCubicalMap_add, ← liftCubicalMap_id, ← liftCubicalMap_add]
    congr 1
    exact cubicalBoundary_comp_levelHomotopy_add _
  have hx := LinearMap.congr_fun hid x
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply] at hx
  rw [add_comm (P'.liftCubicalMap k' P' k' 0 (levelHomotopy ℓ) _), hx, add_assoc,
    ZModModule.add_self, add_zero]

/-- **Forgetting the coordinate `none` is a homotopy equivalence of lattice complexes**, if the
projection raises weights by at most `κ` at every lattice point, the section through the heights
`ℓ` lowers the weights of cubes by `κ`, and the homotopy through the heights `ℓ` does not raise
them. The equivalence is the lift of the cubical projection
`TauCeti.PlumbingCube.dropNoneChain` with weight shift `κ`, and its homotopy inverse is the lift of
the cubical section `TauCeti.PlumbingCube.levelSection ℓ` with weight shift `-κ`; the section
followed by the projection is the identity on the nose. -/
noncomputable def dropNoneHomotopyEquiv :
    HomotopyEquiv (P'.latticeChainComplex k') (P.latticeChainComplex k) where
  hom := latticeChainMap (P'.liftCubicalMap k' P k κ (dropNoneChain V))
    (fun _ _ hc => liftCubicalMap_mem_degreePart (r := 0)
      (fun _ _ hD => dimension_of_mem_support_dropNoneChain_single hD) hc)
    (latticeDifferential_comp_liftCubicalMap (P.dropNoneChain_single_mem_sublevelCubeChains k hw)
      dropNoneChain_comp_cubicalBoundary)
  inv := latticeChainMap (P.liftCubicalMap k P' k' (-κ) (levelSection ℓ))
    (fun _ _ hc => liftCubicalMap_mem_degreePart (r := 0)
      (fun _ _ hD => dimension_of_mem_support_levelSection_single _ hD) hc)
    (latticeDifferential_comp_liftCubicalMap hσ (cubicalBoundary_comp_levelSection _).symm)
  homotopyHomInvId := (Homotopy.ofEq (latticeChainMap_comp _ _ _ _ _ _)).trans
    ((latticeChainHomotopy (f := LinearMap.id) (P'.liftCubicalMap k' P' k' 0 (levelHomotopy ℓ))
      (fun _ _ hc => liftCubicalMap_mem_degreePart
        (fun _ _ hD => dimension_of_mem_support_levelHomotopy_single _ hD) hc)
      (P.eq_liftCubicalMap_levelHomotopy_add k hw hσ hH)).symm.trans
      (Homotopy.ofEq latticeChainMap_id))
  homotopyInvHomId := Homotopy.ofEq (by
    rw [latticeChainMap_comp]
    simp only [P.liftCubicalMap_dropNoneChain_comp_liftCubicalMap_levelSection k hw hσ]
    exact latticeChainMap_id)

/-- The homotopy equivalence `TauCeti.PlumbingGraph.dropNoneHomotopyEquiv` is, in each cubical
degree, the lift of the cubical projection `TauCeti.PlumbingCube.dropNoneChain` with weight shift
`κ`. -/
theorem coe_dropNoneHomotopyEquiv_hom_f_apply (q : ℕ) (c : (P'.latticeChainComplex k').X q) :
    (eqToHom (P.latticeChainComplex_X k q) ((P.dropNoneHomotopyEquiv k hw hσ hH).hom.f q c) :
        PlumbingChain V) =
      P'.liftCubicalMap k' P k κ (dropNoneChain V)
        (eqToHom (P'.latticeChainComplex_X k' q) c : PlumbingChain (Option V)) :=
  coe_latticeChainMap_f_apply _ _ _ q c

/-- The homotopy inverse of `TauCeti.PlumbingGraph.dropNoneHomotopyEquiv` is, in each cubical
degree, the lift of the cubical section `TauCeti.PlumbingCube.levelSection ℓ` with weight shift
`-κ`. -/
theorem coe_dropNoneHomotopyEquiv_inv_f_apply (q : ℕ) (c : (P.latticeChainComplex k).X q) :
    (eqToHom (P'.latticeChainComplex_X k' q) ((P.dropNoneHomotopyEquiv k hw hσ hH).inv.f q c) :
        PlumbingChain (Option V)) =
      P.liftCubicalMap k P' k' (-κ) (levelSection ℓ)
        (eqToHom (P.latticeChainComplex_X k q) c : PlumbingChain V) :=
  coe_latticeChainMap_f_apply _ _ _ q c

/-- The homotopy inverse of `TauCeti.PlumbingGraph.dropNoneHomotopyEquiv` is a right inverse on
the nose: the section followed by the projection is the identity of the lattice complex of `P`. -/
@[simp]
theorem dropNoneHomotopyEquiv_inv_hom_id :
    (P.dropNoneHomotopyEquiv k hw hσ hH).inv ≫ (P.dropNoneHomotopyEquiv k hw hσ hH).hom =
      𝟙 (P.latticeChainComplex k) := by
  rw [dropNoneHomotopyEquiv, latticeChainMap_comp]
  simp only [P.liftCubicalMap_dropNoneChain_comp_liftCubicalMap_levelSection k hw hσ]
  exact latticeChainMap_id

end PlumbingGraph

end TauCeti
