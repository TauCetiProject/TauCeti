/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Plumbing.ChainComplex
public import TauCeti.LowDimTopology.Plumbing.Cube.BlowUp
public import TauCeti.LowDimTopology.Plumbing.Filtration.Lift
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
  (`TauCeti.PlumbingGraph.characteristicWeight_dropNone_le_blowUpVertex_add`);
* the cubical section `TauCeti.PlumbingCube.blowUpSection v (m + 1)`, which lifts to the
  multiplicities `m` and `m + 1`, lowers weights by `κ`
  (`TauCeti.PlumbingGraph.blowUpSection_single_mem_sublevelCubeChains`);
* the cubical homotopy `TauCeti.PlumbingCube.blowUpHomotopy v (m + 1)`, which fills each fibre
  between the section and a cube, does not raise weights
  (`TauCeti.PlumbingGraph.blowUpHomotopy_single_mem_sublevelCubeChains`), by convexity.

So the projection maps each sublevel set `S_n(P', k')` into `S_{n + κ}(P, k)`, the section maps
`S_n(P, k)` back into `S_{n - κ}(P', k')`, and the homotopy stays inside each `S_n(P', k')`: these
are Némethi's homotopy equivalences of sublevel sets, compatible with all the inclusions. Lifting
them with `TauCeti.PlumbingGraph.liftCubicalMap`, the shifts `κ` and `-κ` cancel, and the cubical
identities `π σ = id` and `∂ H + H ∂ = id + σ π` of `TauCeti.LowDimTopology.Plumbing.Cube.BlowUp`
become a homotopy equivalence of `𝔽₂[U]`-lattice complexes.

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

-- Convexity of `s ↦ s (s - 2 m - 1)` on the integers: between one of its two minima `m`, `m + 1`
-- and a point `b`, it is at most its value at `b`.
private theorem mul_sub_le_mul_sub_of_between {a b s : ℤ} (ha : a = m ∨ a = m + 1)
    (h₁ : min a b ≤ s) (h₂ : s ≤ max a b) :
    s * (s - (2 * m + 1)) ≤ b * (b - (2 * m + 1)) := by
  have hcases : s = b ∨ (s ≤ b ∧ 2 * m + 1 ≤ b + s) ∨ (b ≤ s ∧ b + s ≤ 2 * m + 1) := by
    rcases ha with rfl | rfl <;> omega
  rcases hcases with rfl | ⟨h3, h4⟩ | ⟨h3, h4⟩
  · exact le_rfl
  · nlinarith [mul_nonneg (sub_nonneg.mpr h3) (by linarith : (0 : ℤ) ≤ b + s - 2 * m - 1)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr h3) (by linarith : (0 : ℤ) ≤ 2 * m + 1 - b - s)]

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
  · rw [blowUpHomotopy_single_of_none_mem v _ h]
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
  have key := mul_sub_le_mul_sub_of_between m
    (by simp only [cubeVertex_apply]; split_ifs <;> omega) hbetween.1 hbetween.2
  simp only [cubeVertex_apply, Function.update_of_ne (Option.some_ne_none v)] at hw hw' key ⊢
  linarith

/-! ### The homotopy equivalence of lattice complexes -/

-- The projection sends a cube `C` of the blow-up into the sublevel set of `P` at level
-- `w(C) + m (m + 1) / 2`.
private theorem dropNoneChain_single_mem_sublevelCubeChains (C : PlumbingCube (Option V)) :
    dropNoneChain V (Finsupp.single C 1) ∈ P.sublevelCubeChains k
      (C.characteristicWeight (P.blowUpVertex v)
        (P.blowUpCharacteristic v k (2 * m + 1) (odd_two_mul_add_one m)) + m * (m + 1) / 2) := by
  by_cases h : none ∈ C.directions
  · rw [dropNoneChain_single_of_none_mem h]
    exact zero_mem _
  · rw [dropNoneChain_single_of_none_notMem h]
    exact single_mem_sublevelCubeChains
      (P.characteristicWeight_dropNone_le_blowUpVertex_add v k m C) 1

-- The projection, lifted to the lattice complexes.
private noncomputable def blowUpProjection :
    PlumbingChain (Option V) →ₗ[PlumbingCoefficient] PlumbingChain V :=
  (P.blowUpVertex v).liftCubicalMap (P.blowUpCharacteristic v k (2 * m + 1)
    (odd_two_mul_add_one m)) P k (m * (m + 1) / 2) (dropNoneChain V)

-- The section, lifted to the lattice complexes.
private noncomputable def blowUpInclusion :
    PlumbingChain V →ₗ[PlumbingCoefficient] PlumbingChain (Option V) :=
  P.liftCubicalMap k (P.blowUpVertex v) (P.blowUpCharacteristic v k (2 * m + 1)
    (odd_two_mul_add_one m)) (-(m * (m + 1) / 2)) (blowUpSection v (m + 1))

-- The homotopy, lifted to the lattice complex of the blow-up.
private noncomputable def blowUpChainHomotopy :
    PlumbingChain (Option V) →ₗ[PlumbingCoefficient] PlumbingChain (Option V) :=
  (P.blowUpVertex v).liftCubicalMap (P.blowUpCharacteristic v k (2 * m + 1)
    (odd_two_mul_add_one m)) (P.blowUpVertex v) (P.blowUpCharacteristic v k (2 * m + 1)
      (odd_two_mul_add_one m)) 0 (blowUpHomotopy v (m + 1))

private theorem latticeDifferential_comp_blowUpProjection :
    P.latticeDifferential k ∘ₗ P.blowUpProjection v k m =
      P.blowUpProjection v k m ∘ₗ (P.blowUpVertex v).latticeDifferential
        (P.blowUpCharacteristic v k (2 * m + 1) (odd_two_mul_add_one m)) :=
  latticeDifferential_comp_liftCubicalMap (P.dropNoneChain_single_mem_sublevelCubeChains v k m)
    dropNoneChain_comp_cubicalBoundary

private theorem latticeDifferential_comp_blowUpInclusion :
    (P.blowUpVertex v).latticeDifferential
        (P.blowUpCharacteristic v k (2 * m + 1) (odd_two_mul_add_one m)) ∘ₗ
          P.blowUpInclusion v k m =
      P.blowUpInclusion v k m ∘ₗ P.latticeDifferential k :=
  latticeDifferential_comp_liftCubicalMap (P.blowUpSection_single_mem_sublevelCubeChains v k m)
    (blowUpSection_comp_cubicalBoundary v (m + 1))

private theorem blowUpProjection_mem_degreePart (q : ℕ) :
    PlumbingChain.degreePart (Option V) q ≤
      (PlumbingChain.degreePart V q).comap (P.blowUpProjection v k m) :=
  fun _ hc => liftCubicalMap_mem_degreePart (r := 0)
    (fun _ _ hD => dimension_of_mem_support_dropNoneChain_single hD) hc

private theorem blowUpInclusion_mem_degreePart (q : ℕ) :
    PlumbingChain.degreePart V q ≤
      (PlumbingChain.degreePart (Option V) q).comap (P.blowUpInclusion v k m) :=
  fun _ hc => liftCubicalMap_mem_degreePart (r := 0)
    (fun _ _ hD => dimension_of_mem_support_blowUpSection_single v (m + 1) hD) hc

private theorem blowUpProjection_comp_blowUpInclusion :
    P.blowUpProjection v k m ∘ₗ P.blowUpInclusion v k m = LinearMap.id := by
  rw [blowUpProjection, blowUpInclusion,
    liftCubicalMap_comp (P.blowUpSection_single_mem_sublevelCubeChains v k m)
      (P.dropNoneChain_single_mem_sublevelCubeChains v k m),
    dropNoneChain_comp_blowUpSection, neg_add_cancel, liftCubicalMap_id]

-- The lifted homotopy contracts the lattice complex of the blow-up onto the image of the
-- section: `id = H ∂ + ∂ H + σ π`.
private theorem eq_blowUpChainHomotopy_add (x : PlumbingChain (Option V)) :
    x = P.blowUpChainHomotopy v k m ((P.blowUpVertex v).latticeDifferential
        (P.blowUpCharacteristic v k (2 * m + 1) (odd_two_mul_add_one m)) x) +
      (P.blowUpVertex v).latticeDifferential
        (P.blowUpCharacteristic v k (2 * m + 1) (odd_two_mul_add_one m))
          (P.blowUpChainHomotopy v k m x) +
      P.blowUpInclusion v k m (P.blowUpProjection v k m x) := by
  -- The homotopy and the cubical boundary, in the form of the filtration hypothesis with
  -- shift `0`.
  have hH : ∀ C : PlumbingCube (Option V), blowUpHomotopy v (m + 1) (Finsupp.single C 1) ∈
      (P.blowUpVertex v).sublevelCubeChains
        (P.blowUpCharacteristic v k (2 * m + 1) (odd_two_mul_add_one m))
        (C.characteristicWeight (P.blowUpVertex v)
          (P.blowUpCharacteristic v k (2 * m + 1) (odd_two_mul_add_one m)) + 0) := fun C => by
    rw [add_zero]
    exact P.blowUpHomotopy_single_mem_sublevelCubeChains v k m C
  have hB : ∀ C : PlumbingCube (Option V), cubicalBoundary (Option V) (Finsupp.single C 1) ∈
      (P.blowUpVertex v).sublevelCubeChains
        (P.blowUpCharacteristic v k (2 * m + 1) (odd_two_mul_add_one m))
        (C.characteristicWeight (P.blowUpVertex v)
          (P.blowUpCharacteristic v k (2 * m + 1) (odd_two_mul_add_one m)) + 0) := fun C => by
    rw [add_zero]
    exact cubicalBoundary_single_mem_sublevelCubeChains C
  have h : (P.blowUpVertex v).latticeDifferential
        (P.blowUpCharacteristic v k (2 * m + 1) (odd_two_mul_add_one m)) ∘ₗ
          P.blowUpChainHomotopy v k m +
        P.blowUpChainHomotopy v k m ∘ₗ (P.blowUpVertex v).latticeDifferential
          (P.blowUpCharacteristic v k (2 * m + 1) (odd_two_mul_add_one m)) =
      LinearMap.id + P.blowUpInclusion v k m ∘ₗ P.blowUpProjection v k m := by
    rw [blowUpChainHomotopy, blowUpInclusion, blowUpProjection, ← liftCubicalMap_cubicalBoundary,
      liftCubicalMap_comp hH hB, liftCubicalMap_comp hB hH,
      liftCubicalMap_comp (P.dropNoneChain_single_mem_sublevelCubeChains v k m)
        (P.blowUpSection_single_mem_sublevelCubeChains v k m), add_neg_cancel, add_zero,
      ← liftCubicalMap_add, ← liftCubicalMap_id, ← liftCubicalMap_add]
    congr 1
    exact LinearMap.ext
      (cubicalBoundary_blowUpHomotopy_add_blowUpHomotopy_cubicalBoundary v (m + 1))
  have hx := LinearMap.congr_fun h x
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply] at hx
  rw [add_comm (P.blowUpChainHomotopy v k m _), hx, add_assoc, ZModModule.add_self, add_zero]

/-- **The lattice complex of a vertex blow-up is homotopy equivalent to the original one.** For the
characteristic covector of the blow-up with the odd value `2 m + 1` on the exceptional class, the
lift of the cubical projection forgetting the exceptional coordinate is a homotopy equivalence of
`𝔽₂[U]`-lattice complexes. Its homotopy inverse is the lift of the cubical section through the
exceptional multiplicity `m + 1`; the section followed by the projection is the identity on the
nose. -/
noncomputable def blowUpVertexHomotopyEquiv :
    HomotopyEquiv ((P.blowUpVertex v).latticeChainComplex
        (P.blowUpCharacteristic v k (2 * m + 1) (odd_two_mul_add_one m)))
      (P.latticeChainComplex k) where
  hom := latticeChainMap (P.blowUpProjection v k m) (P.blowUpProjection_mem_degreePart v k m)
    (P.latticeDifferential_comp_blowUpProjection v k m)
  inv := latticeChainMap (P.blowUpInclusion v k m) (P.blowUpInclusion_mem_degreePart v k m)
    (P.latticeDifferential_comp_blowUpInclusion v k m)
  homotopyHomInvId := (Homotopy.ofEq (latticeChainMap_comp _ _ _ _ _ _)).trans
    ((latticeChainHomotopy (f := LinearMap.id) (P.blowUpChainHomotopy v k m)
      (fun _ _ hc => liftCubicalMap_mem_degreePart
        (fun _ _ hD => dimension_of_mem_support_blowUpHomotopy_single v (m + 1) hD) hc)
      (P.eq_blowUpChainHomotopy_add v k m)).symm.trans (Homotopy.ofEq latticeChainMap_id))
  homotopyInvHomId := Homotopy.ofEq (by
    rw [latticeChainMap_comp]
    simp only [P.blowUpProjection_comp_blowUpInclusion v k m]
    exact latticeChainMap_id)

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
  coe_latticeChainMap_f_apply _ _ _ q c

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
  coe_latticeChainMap_f_apply _ _ _ q c

/-- The homotopy inverse of `TauCeti.PlumbingGraph.blowUpVertexHomotopyEquiv` is a right inverse on
the nose: the section followed by the projection is the identity of the lattice complex of `P`. -/
@[simp]
theorem blowUpVertexHomotopyEquiv_inv_comp_hom :
    (P.blowUpVertexHomotopyEquiv v k m).inv ≫ (P.blowUpVertexHomotopyEquiv v k m).hom =
      𝟙 (P.latticeChainComplex k) := by
  rw [blowUpVertexHomotopyEquiv, latticeChainMap_comp]
  simp only [P.blowUpProjection_comp_blowUpInclusion v k m]
  exact latticeChainMap_id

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
