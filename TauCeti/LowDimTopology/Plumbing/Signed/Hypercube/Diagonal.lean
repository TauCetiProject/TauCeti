/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Plumbing.Signed.Hypercube.Comparison
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.Data.Finset.Grade
import TauCeti.Algebra.Group.Pi.Lemmas
import TauCeti.LowDimTopology.Plumbing.Cube.VertexWeight
import TauCeti.RingTheory.PowerSeries.Zigzag.Splitting

/-!
# The longest arrow of a surgery hypercube of a plumbing graph

A hypercube of chain complexes on the subsets of the vertices of a plumbing graph, which contracts
onto the towers `R[[U]]` over the points of the lattice, is compared with the completed oriented
lattice complex in `TauCeti.LowDimTopology.Plumbing.Signed.Hypercube.Comparison`. The obstructions
to this comparison are the transferred arrows of odd length at least three. This file shows that the
longest arrow, from `∅` to the set `V` of all vertices, is no obstruction, for every plumbing graph
and every coefficient ring: it can be removed by a homotopy. So the comparison holds as soon as the
arrows of odd length at least three and less than the number of vertices vanish. In particular it
holds for all plumbing graphs with at most three vertices
(`PlumbingGraph.nonempty_linearHomotopyEquiv_completedSignedLatticeDifferential_of_card_le_three`,
in the namespace `TauCeti`), for instance for chains of three spheres and for the triangle, the
smallest cycle.

The reason is that one of the edge maps next to the longest arrow splits. Choose a vertex `v`, and
let `e` be its framing. On the lines in the direction `v` of the lattice, the edge maps in the
direction `v` are weighted zigzags (`PowerSeries.zigzagMap`).

* If `e < 0`, the weight of a cube is strictly convex along these lines, because it is a maximum of
  quadratic functions with second difference `-e`. So the first edge map, from `∅` to `{v}`, has a
  linear left inverse (`PlumbingGraph.exists_comp_arrow_completedSignedLatticeHypercube_eq_id`).
* If `e ≥ 0`, the weight of a point is concave along these lines. So the last edge map, from
  `V ∖ {v}` to `V`, has a linear right inverse
  (`PlumbingGraph.exists_arrow_completedSignedLatticeHypercube_comp_eq_id`).

In both cases the longest arrow factors through an edge map. These splittings use arbitrary families
of power series, so they are special to the completed lattice complex.

As in the file on the comparison, surgery hypercubes are not constructed here: they enter as an
arbitrary hypercube whose edge maps are the face maps of the lattice, multiplied by units.

## Main results

* `TauCeti.PlumbingGraph.exists_comp_arrow_completedSignedLatticeHypercube_eq_id`,
  `TauCeti.PlumbingGraph.exists_arrow_completedSignedLatticeHypercube_comp_eq_id`: the splittings of
  the edge maps.
* `TauCeti.PlumbingGraph.exists_homotopyEquiv_completedSignedLatticeHypercube`: a hypercube with
  unit face maps, whose only other arrow is the longest one, is homotopy equivalent to the lattice
  hypercube.
* `TauCeti.PlumbingGraph.nonempty_linearHomotopyEquiv_completedSignedLatticeDifferential`: the
  comparison for hypercubes contracting onto the lattice, without a condition on the longest arrow.
* `PlumbingGraph.nonempty_linearHomotopyEquiv_completedSignedLatticeDifferential_of_card_le_three`,
  in the namespace `TauCeti`: the comparison for at most three vertices.

## References

* I. Zemke, *The equivalence of lattice and Heegaard Floer homology*,
  [arXiv:2111.14962](https://arxiv.org/abs/2111.14962) (the comparison over `𝔽₂[[U]]` for plumbing
  trees, through the vanishing of the higher transferred arrows).
* C. Manolescu and P. Ozsváth, *Heegaard Floer homology and integer surgeries on links*,
  [arXiv:1011.1317](https://arxiv.org/abs/1011.1317) (the link surgery hypercube).
-/

public section

noncomputable section

open Finset Function

namespace TauCeti

namespace PlumbingCube

/-! ### Edge maps as families of zigzags -/

section Line

variable {V : Type*} [LinearOrder V] {R : Type*} [CommRing R]

/-- Subtracting a basis vector from a point on a line in its direction. -/
private theorem update_sub_single_one (z : V → ℤ) (v : V) (t : ℤ) :
    update z v t - Pi.single v 1 = update z v (t - 1) := by
  rw [sub_eq_iff_eq_add, update_add_single_eq_update_add, sub_add_cancel]

/-- The sign `(-1) ^ k` as a power series. -/
private abbrev lineSign (R : Type*) [CommRing R] (k : ℤ) : PowerSeries R :=
  ((k.negOnePow : ℤ) : PowerSeries R)

private theorem lineSign_mul_self (k : ℤ) : lineSign R k * lineSign R k = 1 := by
  rw [lineSign, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]

private theorem lineSign_add_one (k : ℤ) : lineSign R (k + 1) = -lineSign R k := by
  rw [lineSign, Int.negOnePow_succ, Units.val_neg, Int.cast_neg]

/-- The increments, along the line through `z` in the direction `v`, of the weight of the cubes with
the directions `E`. -/
private def lineIncrement (w : PlumbingCube V → ℤ) (E : Finset V) (v : V) (z : V → ℤ) (k : ℤ) : ℤ :=
  w ⟨update z v k, E⟩ - w ⟨update z v (k - 1), E⟩

/-- The restriction of a family on the lattice to the line through `z` in the direction `v`, with
alternating signs, the point with the coordinate `k - 1` standing for the edge `k`. -/
private def edgeLine (R : Type*) [CommRing R] (v : V) (z : V → ℤ) :
    ((V → ℤ) → PowerSeries R) →ₗ[PowerSeries R] ℤ → PowerSeries R :=
  LinearMap.pi fun k ↦ lineSign R k • LinearMap.proj (update z v (k - 1))

/-- The restriction of a family on the lattice to the line through `z` in the direction `v`, with
the signs for which the edge map becomes a zigzag. -/
private def nodeLine (R : Type*) [CommRing R] (i : ℕ) (v : V) (z : V → ℤ) :
    ((V → ℤ) → PowerSeries R) →ₗ[PowerSeries R] ℤ → PowerSeries R :=
  LinearMap.pi fun k ↦ ((-1) ^ i * lineSign R (k + 1)) • LinearMap.proj (update z v k)

private theorem edgeLine_apply (v : V) (z : V → ℤ) (f : (V → ℤ) → PowerSeries R) (k : ℤ) :
    edgeLine R v z f k = lineSign R k * f (update z v (k - 1)) := by
  simp [edgeLine]

private theorem nodeLine_apply (i : ℕ) (v : V) (z : V → ℤ) (f : (V → ℤ) → PowerSeries R) (k : ℤ) :
    nodeLine R i v z f k = (-1) ^ i * lineSign R (k + 1) * f (update z v k) := by
  simp [nodeLine]

variable [Fintype V] {w : PlumbingCube V → ℤ}

/-- **On each line, an edge map of the lattice hypercube is a weighted zigzag**, if the weight of
the cubes at the start of the edge is the maximum of the weights of their two faces. -/
private theorem nodeLine_arrow_eq_zigzagMap (hw : IsFaceMonotone w) {S : Finset V} {v : V}
    (hv : v ∉ S)
    (hmax : ∀ y, w ⟨y, Sᶜ⟩ = max (w ⟨y, (insert v S)ᶜ⟩) (w ⟨y + Pi.single v 1, (insert v S)ᶜ⟩))
    (z : V → ℤ) (f : (V → ℤ) → PowerSeries R) :
    nodeLine R #{u ∈ Sᶜ | u ≤ v} v z
        ((completedSignedWeightedHypercube R w hw).arrow S (insert v S) f) =
      PowerSeries.zigzagMap (lineIncrement w (insert v S)ᶜ v z) (edgeLine R v z f) := by
  funext k
  have hsq : ((-1 : PowerSeries R) ^ #{u ∈ Sᶜ | u ≤ v}) * (-1) ^ #{u ∈ Sᶜ | u ≤ v} = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  rw [nodeLine_apply, arrow_completedSignedWeightedHypercube_insert_apply hw hv, directionIndex_mk,
    PowerSeries.zigzagMap_apply, edgeLine_apply, edgeLine_apply, update_sub_single_one, hmax, hmax,
    update_add_single_eq_update_add, update_add_single_eq_update_add, sub_add_cancel,
    lineSign_add_one, lineIncrement, lineIncrement, add_sub_cancel_right]
  set u := fun t : ℤ ↦ w ⟨update z v t, (insert v S)ᶜ⟩
  rw [show (max (u k) (u (k + 1)) - u k).toNat = (u (k + 1) - u k).toNat by omega,
    show (max (u (k - 1)) (u k) - u k).toNat = (-(u k - u (k - 1))).toNat by omega]
  linear_combination -lineSign R k * (PowerSeries.X ^ (u (k + 1) - u k).toNat * f (update z v k) -
    PowerSeries.X ^ (-(u k - u (k - 1))).toNat * f (update z v (k - 1))) * hsq

/-- If the weight of the cubes at the end of an edge is strictly convex along the lines in the
direction of the edge, then the edge map has a linear left inverse. -/
private theorem exists_comp_arrow_eq_id (hw : IsFaceMonotone w) {S : Finset V} {v : V} (hv : v ∉ S)
    (hmax : ∀ y, w ⟨y, Sᶜ⟩ = max (w ⟨y, (insert v S)ᶜ⟩) (w ⟨y + Pi.single v 1, (insert v S)ᶜ⟩))
    (hd : ∀ z, StrictMono (lineIncrement w (insert v S)ᶜ v z)) :
    ∃ K : ((V → ℤ) → PowerSeries R) →ₗ[PowerSeries R] (V → ℤ) → PowerSeries R,
      K ∘ₗ (completedSignedWeightedHypercube R w hw).arrow S (insert v S) = LinearMap.id := by
  have hL (z : V → ℤ) := (PowerSeries.exists_isZigzagMinimum_of_strictMono
    (hd z)).choose_spec.exists_comp_zigzagMap_eq_id (R := R)
  choose L hL using hL
  refine ⟨LinearMap.pi fun x ↦ lineSign R (x v + 1) • LinearMap.proj (x v + 1) ∘ₗ L x ∘ₗ
    nodeLine R #{u ∈ Sᶜ | u ≤ v} v x, LinearMap.ext fun f ↦ funext fun x ↦ ?_⟩
  have h := congrFun (LinearMap.congr_fun (hL x) (edgeLine R v x f)) (x v + 1)
  rw [LinearMap.comp_apply, ← nodeLine_arrow_eq_zigzagMap hw hv hmax, LinearMap.id_apply,
    edgeLine_apply, add_sub_cancel_right, update_eq_self] at h
  simp only [LinearMap.comp_apply, LinearMap.pi_apply, LinearMap.smul_apply, LinearMap.proj_apply,
    LinearMap.id_apply, h, smul_eq_mul]
  rw [← mul_assoc, lineSign_mul_self, one_mul]

/-- If the weight of the cubes at the end of an edge is concave along the lines in the direction of
the edge, then the edge map has a linear right inverse. -/
private theorem exists_arrow_comp_eq_id (hw : IsFaceMonotone w) {S : Finset V} {v : V} (hv : v ∉ S)
    (hmax : ∀ y, w ⟨y, Sᶜ⟩ = max (w ⟨y, (insert v S)ᶜ⟩) (w ⟨y + Pi.single v 1, (insert v S)ᶜ⟩))
    (hd : ∀ z, Antitone (lineIncrement w (insert v S)ᶜ v z)) :
    ∃ K : ((V → ℤ) → PowerSeries R) →ₗ[PowerSeries R] (V → ℤ) → PowerSeries R,
      (completedSignedWeightedHypercube R w hw).arrow S (insert v S) ∘ₗ K = LinearMap.id := by
  have hL (z : V → ℤ) := PowerSeries.exists_zigzagMap_comp_eq_id_of_antitone (R := R) (hd z)
  choose L hL using hL
  -- Use the same right inverse at all points of a line.
  let K : ((V → ℤ) → PowerSeries R) →ₗ[PowerSeries R] (V → ℤ) → PowerSeries R :=
    LinearMap.pi fun x ↦ lineSign R (x v + 1) • LinearMap.proj (x v + 1) ∘ₗ L (update x v 0) ∘ₗ
      nodeLine R #{u ∈ Sᶜ | u ≤ v} v (update x v 0)
  refine ⟨K, LinearMap.ext fun g ↦ funext fun x ↦ ?_⟩
  have hK : edgeLine R v (update x v 0) (K g) =
      L (update x v 0) (nodeLine R #{u ∈ Sᶜ | u ≤ v} v (update x v 0) g) := by
    funext k
    simp only [edgeLine_apply, K, LinearMap.pi_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      LinearMap.proj_apply, smul_eq_mul, update_idem, update_self, sub_add_cancel]
    rw [← mul_assoc, lineSign_mul_self, one_mul]
  have h := congrFun (LinearMap.congr_fun (hL (update x v 0))
    (nodeLine R #{u ∈ Sᶜ | u ≤ v} v (update x v 0) g)) (x v)
  rw [LinearMap.comp_apply, ← hK, ← nodeLine_arrow_eq_zigzagMap hw hv hmax, LinearMap.id_apply,
    nodeLine_apply, nodeLine_apply, update_idem, update_eq_self] at h
  have hunit : IsUnit ((-1) ^ #{u ∈ Sᶜ | u ≤ v} * lineSign R (x v + 1) : PowerSeries R) :=
    (isUnit_one.neg.pow _).mul (.of_mul_eq_one _ (lineSign_mul_self _))
  exact hunit.mul_left_cancel h

end Line

end PlumbingCube

namespace PlumbingGraph

variable {V : Type*} [LinearOrder V] [Fintype V] {R : Type*} [CommRing R] (P : PlumbingGraph V)
  (k : P.characteristicVectors)

/-! ### The splittings of the first and last edge maps -/

/-- The weight of a cube is the maximum of the weights of its two faces in the direction `v`. -/
private theorem characteristicWeight_compl_eq_max {S : Finset V} {v : V} (hv : v ∉ S)
    (y : V → ℤ) :
    PlumbingCube.characteristicWeight P k ⟨y, Sᶜ⟩ =
      max (PlumbingCube.characteristicWeight P k ⟨y, (insert v S)ᶜ⟩)
        (PlumbingCube.characteristicWeight P k ⟨y + Pi.single v 1, (insert v S)ᶜ⟩) := by
  rw [PlumbingCube.characteristicWeight_eq_max_faces P k ⟨y, Sᶜ⟩ (mem_compl.2 hv),
    PlumbingCube.lowerFace_mk, PlumbingCube.upperFace_mk, compl_insert]

/-- **An edge map in a direction of negative framing has a linear left inverse.** If the framing of
the vertex `v` is negative, then the edge map of the completed oriented lattice hypercube from `S`
to `S ∪ {v}`, for `v ∉ S`, has a linear left inverse: along the lines in the direction `v` the
weight of a cube is strictly convex, so the edge map is a family of unimodal zigzags. -/
theorem exists_comp_arrow_completedSignedLatticeHypercube_eq_id {S : Finset V} {v : V}
    (hv : v ∉ S) (hneg : P.weight v < 0) :
    ∃ K : ((V → ℤ) → PowerSeries R) →ₗ[PowerSeries R] (V → ℤ) → PowerSeries R,
      K ∘ₗ (P.completedSignedLatticeHypercube R k).arrow S (insert v S) = LinearMap.id := by
  refine PlumbingCube.exists_comp_arrow_eq_id _ hv (P.characteristicWeight_compl_eq_max k hv)
    fun z ↦ strictMono_int_of_lt_succ fun t ↦ ?_
  have h := P.two_mul_characteristicCubeWeight_sub_weight_le k (update z v t) (insert v S)ᶜ v
  rw [update_add_single_eq_update_add, PlumbingCube.update_sub_single_one] at h
  simp only [PlumbingCube.lineIncrement, PlumbingCube.characteristicWeight_mk, add_sub_cancel_right]
  omega

/-- **The last edge map in a direction of nonnegative framing has a linear right inverse.** If the
framing of the vertex `v` is nonnegative, then the edge map of the completed oriented lattice
hypercube from `V ∖ {v}` to `V` has a linear right inverse: along the lines in the direction `v` the
weight of a point is concave. -/
theorem exists_arrow_completedSignedLatticeHypercube_comp_eq_id {v : V} (hv : 0 ≤ P.weight v) :
    ∃ K : ((V → ℤ) → PowerSeries R) →ₗ[PowerSeries R] (V → ℤ) → PowerSeries R,
      (P.completedSignedLatticeHypercube R k).arrow {v}ᶜ univ ∘ₗ K = LinearMap.id := by
  have hv' : v ∉ ({v}ᶜ : Finset V) := by simp
  have huniv : insert v ({v}ᶜ : Finset V) = univ := insert_compl_self v
  have key := PlumbingCube.exists_arrow_comp_eq_id (R := R)
    (P.isFaceMonotone_plumbingCube_characteristicWeight k) hv'
    (P.characteristicWeight_compl_eq_max k hv') fun z ↦ antitone_int_of_succ_le fun t ↦ ?_
  · rwa [huniv] at key
  · have h := P.characteristicWeight_add_single_add_sub_single k (update z v t) v
    rw [update_add_single_eq_update_add, PlumbingCube.update_sub_single_one] at h
    simp only [PlumbingCube.lineIncrement, PlumbingCube.characteristicWeight_mk, huniv,
      compl_univ, characteristicCubeWeight_empty, add_sub_cancel_right]
    omega

/-! ### Removing the longest arrow -/

/-- **The longest arrow is no obstruction.** Let `H` be a hypercube on the completed chains of the
lattice of a nonempty plumbing graph, whose edge maps are the face maps of the characteristic cube
weight multiplied by units, and whose other arrows vanish, except possibly the longest one, from `∅`
to the set of all vertices. Then `H` is homotopy equivalent to the completed oriented lattice
hypercube, by a homotopy equivalence whose component at every vertex is a rescaling of the cubes by
units. -/
theorem exists_homotopyEquiv_completedSignedLatticeHypercube [Nonempty V]
    {H : ChainHypercube (PowerSeries R) fun _ : Finset V ↦ (V → ℤ) → PowerSeries R}
    {a b : V → PlumbingCube V → (PowerSeries R)ˣ}
    (h : PlumbingCube.HasUnitFaceMaps (PlumbingCube.characteristicWeight P k) H a b)
    (h₀ : ∀ ⦃S T⦄, ¬S ⋖ T → ¬(S = ∅ ∧ T = univ) → H.arrow S T = 0) :
    ∃ (g : PlumbingCube V → (PowerSeries R)ˣ)
      (E : ChainHypercube.HomotopyEquiv H (P.completedSignedLatticeHypercube R k)),
      ∀ S, E.hom.arrow S S = (PlumbingCube.rescale g S).toLinearMap := by
  have hw := P.isFaceMonotone_plumbingCube_characteristicWeight k
  by_cases hedge : (∅ : Finset V) ⋖ univ
  · -- With one vertex, the longest arrow is an edge map.
    exact h.exists_homotopyEquiv hw fun S T hST ↦ h₀ hST fun h' ↦ hST (h'.1 ▸ h'.2 ▸ hedge)
  have hself (S : Finset V) : H.arrow S S = 0 := h₀ (fun h' ↦ h'.lt.ne rfl) fun h' ↦
    univ_nonempty.ne_empty (h'.2.symm.trans h'.1)
  obtain ⟨g, hg⟩ := h.exists_arrow_comp_rescale_eq hw hself
    (PlumbingCube.hasUnitFaceMaps_completedSignedWeightedHypercube hw)
    (PlumbingCube.arrow_completedSignedWeightedHypercube_self hw)
  let f : Finset V → Finset V →
      ((V → ℤ) → PowerSeries R) →ₗ[PowerSeries R] (V → ℤ) → PowerSeries R :=
    fun S T ↦ if S = T then (PlumbingCube.rescale g S).toLinearMap else 0
  have hf : ∀ ⦃S T⦄, ¬S ⊆ T → f S T = 0 := fun S T hST ↦ ite_eq_right fun h' ↦ hST h'.subset
  have hO : ∀ ⦃S T⦄, ¬(S = ∅ ∧ T = univ) →
      ChainHypercube.homObstruction H (P.completedSignedLatticeHypercube R k) f S T = 0 := by
    intro S T hST
    refine (PlumbingCube.homObstruction_rescale_eq hw hg S T).trans ?_
    split_ifs with hcov
    · rfl
    · rw [h₀ hcov hST, LinearMap.comp_zero, neg_zero]
  obtain ⟨v⟩ := ‹Nonempty V›
  have hsingle : (∅ : Finset V) ⋖ {v} := empty_covBy_singleton v
  have hne : ({v} : Finset V) ≠ univ := fun h' ↦ hedge (h' ▸ hsingle)
  obtain ⟨F, hF⟩ : ∃ F : ChainHypercube.Hom H (P.completedSignedLatticeHypercube R k),
      ∀ S, F.arrow S S = f S S := by
    rcases lt_or_ge (P.weight v) 0 with hneg | hnonneg
    · obtain ⟨K, hK⟩ := P.exists_comp_arrow_completedSignedLatticeHypercube_eq_id (R := R) k
        (notMem_empty v) hneg
      rw [insert_empty_eq] at hK
      -- The rescaling turns the left inverse into one of the first edge map of `H`.
      have hK' : ((PlumbingCube.rescale g ∅).symm.toLinearMap ∘ₗ K ∘ₗ
          (PlumbingCube.rescale g {v}).toLinearMap) ∘ₗ H.arrow ∅ {v} = LinearMap.id := by
        have hgv : (P.completedSignedLatticeHypercube R k).arrow ∅ {v} ∘ₗ
            (PlumbingCube.rescale g ∅).toLinearMap =
              (PlumbingCube.rescale g {v}).toLinearMap ∘ₗ H.arrow ∅ {v} := hg hsingle
        rw [LinearMap.comp_assoc, LinearMap.comp_assoc, ← hgv, ← LinearMap.comp_assoc _ _ K, hK,
          LinearMap.id_comp, LinearEquiv.symm_comp]
      obtain ⟨F, hF⟩ := ChainHypercube.exists_hom_of_comp_arrow_eq_id hf hO (hself {v})
        (PlumbingCube.arrow_completedSignedWeightedHypercube_self hw univ) hK'
      exact ⟨F, fun S ↦ hF fun h' ↦ hne (h'.1.symm.trans h'.2)⟩
    · obtain ⟨K, hK⟩ := P.exists_arrow_completedSignedLatticeHypercube_comp_eq_id (R := R) k hnonneg
      obtain ⟨F, hF⟩ := ChainHypercube.exists_hom_of_arrow_comp_eq_id hf hO (hself ∅)
        (PlumbingCube.arrow_completedSignedWeightedHypercube_self hw {v}ᶜ) hK
      exact ⟨F, fun S ↦ hF fun h' ↦ hne ((compl_eq_empty_iff _).1 (h'.2.symm.trans h'.1))⟩
  have hF' (S : Finset V) : F.arrow S S = (PlumbingCube.rescale g S).toLinearMap :=
    (hF S).trans (ite_eq_left rfl)
  obtain ⟨E, rfl⟩ := PlumbingCube.exists_homotopyEquiv_hom_eq hw hself hF'
  exact ⟨g, E, hF'⟩

/-! ### Hypercubes that contract onto the lattice -/

section Transfer

variable {C : Finset V → Type*} [∀ S, AddCommGroup (C S)] [∀ S, Module (PowerSeries R) (C S)]
  {H : ChainHypercube (PowerSeries R) C}
  {dN : Finset V → Module.End (PowerSeries R) ((V → ℤ) → PowerSeries R)}
  {c : ∀ S, LinearSpecialContraction (H.arrow S S) (dN S)}
  {Cg : ∀ S, ZMod 2 → Submodule (PowerSeries R) (C S)}
  {Ng : Finset V → ZMod 2 → Submodule (PowerSeries R) ((V → ℤ) → PowerSeries R)}
  {a b : V → PlumbingCube V → (PowerSeries R)ˣ}

/-- **Comparison of a hypercube which contracts onto the lattice with the lattice complex.** Let `H`
be a hypercube of chain complexes over `R[[U]]` on the subsets of the vertices of a plumbing graph,
graded modulo two, whose vertex complexes contract by graded contractions onto the functions from
the lattice to `R[[U]]`, placed in even degree. Suppose that along the edges the transferred arrows
are the face maps of the characteristic cube weight of `k`, multiplied by units of `R[[U]]`, and
that the transferred arrows of odd length at least three vanish, except possibly the longest one,
from `∅` to the set of all vertices. Then the total complex of `H` is homotopy equivalent to the
completed oriented lattice complex. -/
theorem nonempty_linearHomotopyEquiv_completedSignedLatticeDifferential (hH : H.IsGraded Cg 1)
    (hi : ∀ S, (c S).incl.IsHomogeneous (Ng S) (Cg S) 0)
    (hp : ∀ S, (c S).proj.IsHomogeneous (Cg S) (Ng S) 0)
    (hh : ∀ S, (c S).homotopy.IsHomogeneous (Cg S) (Cg S) 1) (hN₀ : ∀ S, Ng S 0 = ⊤)
    (hN₁ : ∀ S, Ng S 1 = ⊥)
    (h : PlumbingCube.HasUnitFaceMaps (PlumbingCube.characteristicWeight P k) (H.transfer c) a b)
    (hodd : ∀ ⦃S T : Finset V⦄, S ⊆ T → Odd #(T \ S) → 3 ≤ #(T \ S) → ¬(S = ∅ ∧ T = univ) →
      (H.transfer c).arrow S T = 0) :
    Nonempty (LinearHomotopyEquiv H.total (P.completedSignedLatticeDifferential R k)) := by
  rw [completedSignedLatticeDifferential_eq_completedSignedWeightedBoundary]
  have hw := P.isFaceMonotone_plumbingCube_characteristicWeight k
  rcases isEmpty_or_nonempty V with hV | hV
  · refine PlumbingCube.nonempty_linearHomotopyEquiv_completedSignedWeightedBoundary_of_card_le_two
      hw ?_ hH hi hp hh hN₀ hN₁ h
    simp
  · obtain ⟨-, E, -⟩ := P.exists_homotopyEquiv_completedSignedLatticeHypercube k h
      fun S T hST hne ↦ PlumbingCube.arrow_transfer_eq_zero_of_not_covBy hH hi hp hh hN₀ hN₁ hST
        fun hsub ho h₃ ↦ hodd hsub ho h₃ hne
    exact PlumbingCube.nonempty_linearHomotopyEquiv_of_homotopyEquiv_transfer hw E

/-- **The comparison for plumbing graphs with at most three vertices.** Let `H` be a hypercube of
chain complexes over `R[[U]]` on the subsets of the vertices of a plumbing graph with at most three
vertices, graded modulo two, whose vertex complexes contract by graded contractions onto the
functions from the lattice to `R[[U]]`, placed in even degree. If along the edges the transferred
arrows are the face maps of the characteristic cube weight of `k`, multiplied by arbitrary units of
`R[[U]]`, then the total complex of `H` is homotopy equivalent to the completed oriented lattice
complex.

There is no condition on the framings, on the shape of the graph, which may be a triangle, on the
units, on the coefficient ring, which may be `ℤ`, or on the transferred arrows of length two and
three: those of length two vanish by parity, and the one of length three can be removed by a
homotopy. -/
theorem nonempty_linearHomotopyEquiv_completedSignedLatticeDifferential_of_card_le_three
    (hV : Fintype.card V ≤ 3) (hH : H.IsGraded Cg 1)
    (hi : ∀ S, (c S).incl.IsHomogeneous (Ng S) (Cg S) 0)
    (hp : ∀ S, (c S).proj.IsHomogeneous (Cg S) (Ng S) 0)
    (hh : ∀ S, (c S).homotopy.IsHomogeneous (Cg S) (Cg S) 1) (hN₀ : ∀ S, Ng S 0 = ⊤)
    (hN₁ : ∀ S, Ng S 1 = ⊥)
    (h : PlumbingCube.HasUnitFaceMaps (PlumbingCube.characteristicWeight P k) (H.transfer c) a b) :
    Nonempty (LinearHomotopyEquiv H.total (P.completedSignedLatticeDifferential R k)) := by
  refine P.nonempty_linearHomotopyEquiv_completedSignedLatticeDifferential k hH hi hp hh hN₀ hN₁ h
    fun S T _ _ h₃ hne ↦ (hne ?_).elim
  -- A pair of length three is the longest one.
  have hcard : #(T \ S) = Fintype.card V := le_antisymm (card_le_univ _) (hV.trans h₃)
  have hall : T \ S = univ := (card_eq_iff_eq_univ _).1 hcard
  exact ⟨eq_empty_iff_forall_notMem.2 fun u hu ↦ (mem_sdiff.1 (hall ▸ mem_univ u)).2 hu,
    univ_subset_iff.1 (hall ▸ sdiff_subset)⟩

end Transfer

end PlumbingGraph

end TauCeti
