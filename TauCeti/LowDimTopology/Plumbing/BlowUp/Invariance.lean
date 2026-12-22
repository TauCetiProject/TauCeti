/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Plumbing.Cube.BlowUp
import TauCeti.Data.Int.MulPred
public import TauCeti.LowDimTopology.Plumbing.Filtration.Projection
public import TauCeti.LowDimTopology.Plumbing.Weight.BlowUp

/-!
# Lattice homology is invariant under blowing up a vertex

Let `P'` be the blow-up of a plumbing graph `P` at a vertex `v`, and `k'` the characteristic
covector of `P'` extending a characteristic covector `k` of `P` by an odd value `2 m + 1` on the
exceptional class. This file proves that the lattice homology of `(P', k')` is isomorphic to that
of `(P, k)` as an `𝔽₂[U]`-module in every cubical degree
(`TauCeti.PlumbingGraph.nonempty_latticeChainHomology_blowUpVertex`), by a homotopy equivalence of
lattice complexes (`TauCeti.PlumbingGraph.blowUpVertexHomotopyEquiv`). No negative-definiteness
is needed.

**The weights.** In total-transform coordinates the weight of a lattice point of `P'` is the
weight of the point of `P` below it plus `s (s - 2 m - 1) / 2`, where `s` is the exceptional
multiplicity (`TauCeti.PlumbingGraph.two_mul_characteristicWeight_blowUpVertex`). Along each fibre
of the projection this is a convex function of `s`, minimal, with value `-κ` for
`κ = m (m + 1) / 2`, exactly at the two multiplicities `m` and `m + 1`. Hence:

* the cubical projection `TauCeti.PlumbingCube.dropNoneChain` raises weights by at most `κ`
  (`TauCeti.PlumbingGraph.characteristicWeight_le_blowUpVertex_add`, at every lattice point);
* the cubical section `TauCeti.PlumbingCube.blowUpSection v (m + 1)`, which lifts to the
  multiplicities `m` and `m + 1`, lowers weights by `κ`
  (`TauCeti.PlumbingGraph.blowUpSection_single_mem_sublevelCubeChains`);
* the cubical homotopy `TauCeti.PlumbingCube.blowUpHomotopy v (m + 1)`, which fills each fibre
  between the section and a cube, does not raise weights
  (`TauCeti.PlumbingGraph.blowUpHomotopy_single_mem_sublevelCubeChains`), by convexity.

So the projection maps each sublevel set `S_n(P', k')` into `S_{n + κ}(P, k)`, the section maps
`S_n(P, k)` back into `S_{n - κ}(P', k')`, and the homotopy stays inside each `S_n(P', k')`: these
are Némethi's homotopy equivalences of sublevel sets, compatible with all the inclusions. Since the
section and the homotopy are those of `TauCeti.LowDimTopology.Plumbing.Cube.Level` for the heights
`x v + m + 1`, these three bounds are the hypotheses of
`TauCeti.PlumbingGraph.dropNoneHomotopyEquiv`, which lifts the maps with
`TauCeti.PlumbingGraph.liftCubicalMap` to a homotopy equivalence of `𝔽₂[U]`-lattice complexes.

## Main definitions

* `TauCeti.PlumbingGraph.blowUpVertexHomotopyEquiv`: the homotopy equivalence between the lattice
  complex of the blow-up and that of `P`.

## Main results

* `TauCeti.PlumbingGraph.nonempty_latticeChainHomology_blowUpVertex`: **blow-up invariance of
  lattice homology** at a vertex, for every odd value on the exceptional class.

## References

* A. Némethi, *Lattice cohomology of normal surface singularities*,
  [arXiv:0709.0841](https://arxiv.org/abs/0709.0841), Proposition 3.4.2 (invariance under the
  blow-up of a vertex, by projection in the direction of the exceptional class) and
  Remark 3.4.3(a) (the homological form over `𝔽₂[U]`).
-/

public section

namespace TauCeti

namespace PlumbingGraph

universe u

open CategoryTheory PlumbingCube

variable {V : Type u} [DecidableEq V] [Fintype V] (P : PlumbingGraph V) (v : V)
  (k : P.characteristicVectors) (m : ℤ)

/-! ### Weight bounds -/

-- A cube of the blow-up all of whose vertices have exceptional multiplicity `m` or `m + 1` and lie
-- over vertices of the cube `(x, I)` has weight at most `w(x, I) - m (m + 1) / 2`.
private theorem characteristicCubeWeight_blowUpVertex_le {y : Option V → ℤ}
    {S : Finset (Option V)} {x : V → ℤ} {I : Finset V}
    (h : ∀ z ∈ cubeVertices y S, (fun w => z (some w)) ∈ cubeVertices x I ∧
      (z none - z (some v) = m ∨ z none - z (some v) = m + 1)) :
    (P.blowUpVertex v).characteristicCubeWeight
        (P.blowUpCharacteristic v k (2 * m + 1) (odd_two_mul_add_one m)) y S ≤
      P.characteristicCubeWeight k x I + -(m * (m + 1) / 2) := by
  refine (P.blowUpVertex v).characteristicCubeWeight_le _ fun z hz => ?_
  obtain ⟨hzI, hs⟩ := h z hz
  have hw := P.two_mul_characteristicWeight_blowUpVertex v k _ (odd_two_mul_add_one m) z
  have hm := Int.two_mul_ediv_two_of_even (Int.even_mul_succ_self m)
  have hle := P.characteristicWeight_le_characteristicCubeWeight k hzI
  rcases hs with hs | hs <;> rw [hs] at hw <;> nlinarith

/-- **The section lowers weights by `m (m + 1) / 2`.** The section through the multiplicity
`m + 1` sends a cube `D` of `P` into the sublevel set of the blow-up at level
`w(D) - m (m + 1) / 2`, for the exceptional value `2 m + 1`. -/
theorem blowUpSection_single_mem_sublevelCubeChains (D : PlumbingCube V) :
    blowUpSection v (m + 1) (Finsupp.single D 1) ∈
      (P.blowUpVertex v).sublevelCubeChains
        (P.blowUpCharacteristic v k (2 * m + 1) (odd_two_mul_add_one m))
        (D.characteristicWeight P k + -(m * (m + 1) / 2)) := by
  obtain ⟨x, I⟩ := D
  rw [blowUpSection_single]
  refine add_mem (single_mem_sublevelCubeChains ?_ 1) ?_
  · rw [characteristicWeight_mk, characteristicWeight_mk]
    refine P.characteristicCubeWeight_blowUpVertex_le v k m fun z hz => ?_
    obtain ⟨T, hT, rfl⟩ := (mem_cubeVertices _ _ _).mp hz
    have hnT : none ∉ T := fun h => by simpa using hT h
    refine ⟨(mem_cubeVertices _ _ _).mpr ⟨T.eraseNone, fun w hw => ?_, ?_⟩, ?_⟩
    · simpa using hT (Finset.mem_eraseNone.mp hw)
    · funext w
      simp
    · simp only [cubeVertex_apply, blowUpVertexEquiv_apply_none, blowUpVertexEquiv_apply_some, hnT,
        ↓reduceIte]
      split_ifs <;> omega
  · split_ifs with hv
    · refine single_mem_sublevelCubeChains ?_ 1
      rw [characteristicWeight_mk, characteristicWeight_mk]
      refine P.characteristicCubeWeight_blowUpVertex_le v k m fun z hz => ?_
      obtain ⟨T, hT, rfl⟩ := (mem_cubeVertices _ _ _).mp hz
      have hvT : some v ∉ T := fun h => by simpa using hT h
      refine ⟨(mem_cubeVertices _ _ _).mpr ⟨insert v T.eraseNone, ?_, ?_⟩, ?_⟩
      · refine Finset.insert_subset hv fun w hw => ?_
        exact Finset.mem_of_mem_erase (by simpa using hT (Finset.mem_eraseNone.mp hw))
      · funext w
        by_cases hw : w = v
        · subst hw
          simp [hvT]
        · simp [hw]
      · simp only [cubeVertex_apply, Pi.add_apply, blowUpVertexEquiv_apply_none,
          blowUpVertexEquiv_apply_some, hvT, ↓reduceIte, Pi.single_eq_same,
          Pi.single_apply, reduceCtorEq]
        split_ifs <;> omega
    · exact zero_mem _

omit [Fintype V] in
-- At height `j` of the strip of a cube `(y, J)` without the direction `none`, between the section
-- level `y v + c` and `y none`, the exceptional multiplicity of the vertex `y[none ↦ j] + E_T` lies
-- between that of the section level and that of the vertex `y + E_{T - none}` of `(y, J)`.
private theorem cubeVertex_none_sub_some_between {y : Option V → ℤ} {T : Finset (Option V)}
    {c j : ℤ}
    (hj : j ∈ Finset.Ico (min (y (some v) + c) (y none)) (max (y (some v) + c) (y none))) :
    min (y (some v) + c - cubeVertex y (T.erase none) (some v))
        (cubeVertex y (T.erase none) none - cubeVertex y (T.erase none) (some v)) ≤
      cubeVertex (Function.update y none j) T none -
        cubeVertex (Function.update y none j) T (some v) ∧
    cubeVertex (Function.update y none j) T none -
        cubeVertex (Function.update y none j) T (some v) ≤
      max (y (some v) + c - cubeVertex y (T.erase none) (some v))
        (cubeVertex y (T.erase none) none - cubeVertex y (T.erase none) (some v)) := by
  have hj' := Finset.mem_Ico.mp hj
  simp only [cubeVertex_apply, Function.update_self, Function.update_of_ne (Option.some_ne_none v),
    Finset.mem_erase, ne_eq, not_true_eq_false, false_and, ↓reduceIte, reduceCtorEq,
    not_false_eq_true, true_and]
  split_ifs <;> omega

/-- **The homotopy does not raise weights.** It sends a cube `C` of the blow-up into the sublevel
set of the weight of `C`: along each fibre the weight is convex in the exceptional multiplicity and
minimal at the section, so it is no larger between the section and `C` than at `C`. -/
theorem blowUpHomotopy_single_mem_sublevelCubeChains (C : PlumbingCube (Option V)) :
    blowUpHomotopy v (m + 1) (Finsupp.single C 1) ∈
      (P.blowUpVertex v).sublevelCubeChains
        (P.blowUpCharacteristic v k (2 * m + 1) (odd_two_mul_add_one m))
        (C.characteristicWeight (P.blowUpVertex v)
          (P.blowUpCharacteristic v k (2 * m + 1) (odd_two_mul_add_one m))) := by
  obtain ⟨y, J⟩ := C
  by_cases h : none ∈ J
  · rw [levelHomotopy_single_of_none_mem _ h]
    exact zero_mem _
  rw [blowUpHomotopy_single_of_none_notMem v _ h]
  refine Submodule.sum_mem _ fun j hj => single_mem_sublevelCubeChains ?_ 1
  rw [characteristicWeight_mk, characteristicWeight_mk]
  refine (P.blowUpVertex v).characteristicCubeWeight_le _ fun z hz => ?_
  obtain ⟨T, hT, rfl⟩ := (mem_cubeVertices _ _ _).mp hz
  have hT' : T.erase none ⊆ J := fun a ha => by
    simpa [(Finset.mem_erase.mp ha).1] using hT (Finset.mem_of_mem_erase ha)
  refine le_trans ?_ ((P.blowUpVertex v).characteristicWeight_cubeVertex_le_characteristicCubeWeight
    _ hT' y)
  have hw := P.two_mul_characteristicWeight_blowUpVertex v k _ (odd_two_mul_add_one m)
    (cubeVertex (Function.update y none j) T)
  have hw' := P.two_mul_characteristicWeight_blowUpVertex v k _ (odd_two_mul_add_one m)
    (cubeVertex y (T.erase none))
  have hsome : (fun w => cubeVertex (Function.update y none j) T (some w)) =
      fun w => cubeVertex y (T.erase none) (some w) := by
    funext w
    simp
  rw [hsome] at hw
  have hbetween := cubeVertex_none_sub_some_between v (T := T) hj
  have key := Int.mul_sub_le_mul_sub_of_between m
    (by simp only [cubeVertex_apply]; split_ifs <;> omega) hbetween.1 hbetween.2
  simp only [cubeVertex_apply, Function.update_of_ne (Option.some_ne_none v)] at hw hw' key ⊢
  linarith

/-! ### The homotopy equivalence of lattice complexes -/

/-- **The lattice complex of a vertex blow-up is homotopy equivalent to the original one.** For the
characteristic covector of the blow-up with the odd value `2 m + 1` on the exceptional class, the
lift of the cubical projection forgetting the exceptional coordinate is a homotopy equivalence of
`𝔽₂[U]`-lattice complexes. Its homotopy inverse is the lift of the cubical section through the
exceptional multiplicity `m + 1`; the section followed by the projection is the identity on the
nose. -/
noncomputable def blowUpVertexHomotopyEquiv :
    HomotopyEquiv ((P.blowUpVertex v).latticeChainComplex
        (P.blowUpCharacteristic v k (2 * m + 1) (odd_two_mul_add_one m)))
      (P.latticeChainComplex k) :=
  P.dropNoneHomotopyEquiv k (P.characteristicWeight_le_blowUpVertex_add v k m)
    (P.blowUpSection_single_mem_sublevelCubeChains v k m)
    (P.blowUpHomotopy_single_mem_sublevelCubeChains v k m)

/-- The homotopy equivalence `TauCeti.PlumbingGraph.blowUpVertexHomotopyEquiv` is, in each cubical
degree, the lift of the cubical projection `TauCeti.PlumbingCube.dropNoneChain` with weight shift
`m (m + 1) / 2`. -/
theorem coe_blowUpVertexHomotopyEquiv_hom_f_apply (q : ℕ)
    (c : ((P.blowUpVertex v).latticeChainComplex
      (P.blowUpCharacteristic v k (2 * m + 1) (odd_two_mul_add_one m))).X q) :
    (eqToHom (P.latticeChainComplex_X k q) ((P.blowUpVertexHomotopyEquiv v k m).hom.f q c) :
        PlumbingChain V) =
      (P.blowUpVertex v).liftCubicalMap
        (P.blowUpCharacteristic v k (2 * m + 1) (odd_two_mul_add_one m)) P k (m * (m + 1) / 2)
        (dropNoneChain V)
        (eqToHom ((P.blowUpVertex v).latticeChainComplex_X _ q) c : PlumbingChain (Option V)) :=
  P.coe_dropNoneHomotopyEquiv_hom_f_apply k _ _ _ q c

/-- The homotopy inverse of `TauCeti.PlumbingGraph.blowUpVertexHomotopyEquiv` is, in each cubical
degree, the lift of the cubical section `TauCeti.PlumbingCube.blowUpSection v (m + 1)` with weight
shift `-(m (m + 1) / 2)`. -/
theorem coe_blowUpVertexHomotopyEquiv_inv_f_apply (q : ℕ) (c : (P.latticeChainComplex k).X q) :
    (eqToHom ((P.blowUpVertex v).latticeChainComplex_X
        (P.blowUpCharacteristic v k (2 * m + 1) (odd_two_mul_add_one m)) q)
        ((P.blowUpVertexHomotopyEquiv v k m).inv.f q c) : PlumbingChain (Option V)) =
      P.liftCubicalMap k (P.blowUpVertex v)
        (P.blowUpCharacteristic v k (2 * m + 1) (odd_two_mul_add_one m)) (-(m * (m + 1) / 2))
        (blowUpSection v (m + 1)) (eqToHom (P.latticeChainComplex_X k q) c : PlumbingChain V) :=
  P.coe_dropNoneHomotopyEquiv_inv_f_apply k _ _ _ q c

/-- The homotopy inverse of `TauCeti.PlumbingGraph.blowUpVertexHomotopyEquiv` is a right inverse on
the nose: the section followed by the projection is the identity of the lattice complex of `P`. -/
@[simp]
theorem blowUpVertexHomotopyEquiv_inv_hom_id :
    (P.blowUpVertexHomotopyEquiv v k m).inv ≫ (P.blowUpVertexHomotopyEquiv v k m).hom =
      𝟙 (P.latticeChainComplex k) :=
  P.dropNoneHomotopyEquiv_inv_hom_id k _ _ _

/-- **Lattice homology is invariant under blowing up a vertex.** For every odd value `ε` on the
exceptional class, the lattice homology of the blow-up of `P` at `v`, for the characteristic
covector extending `k` by `ε`, is isomorphic to the lattice homology of `P` for `k`, as an
`𝔽₂[U]`-module in every cubical degree. -/
theorem nonempty_latticeChainHomology_blowUpVertex (ε : ℤ) (hε : Odd ε) (q : ℕ) :
    Nonempty ((P.blowUpVertex v).latticeChainHomology (P.blowUpCharacteristic v k ε hε) q ≅
      P.latticeChainHomology k q) := by
  obtain ⟨m, rfl⟩ := hε
  rw [latticeChainHomology_def, latticeChainHomology_def]
  exact ⟨(P.blowUpVertexHomotopyEquiv v k m).toHomologyIso q⟩

end PlumbingGraph

end TauCeti
