/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Module
public import TauCeti.LowDimTopology.Heegaard.HopfLink.Tower
public import TauCeti.LowDimTopology.Plumbing.Covector.Hypercube
public import TauCeti.LowDimTopology.Plumbing.Covector.TwoVertex
import Mathlib.Data.Finset.Grade

/-!
# The lattice complex of two vertices and the surgery hypercube of the Hopf link

The boundary of the two-vertex plumbing with framings `n₀` and `n₁`
(`TauCeti.twoVertexPlumbing n`) is the surgery on the Hopf link with these framings. The link
surgery formula of Manolescu and Ozsváth computes its Heegaard Floer homology from a hypercube
built from the generalized Floer complexes `A⁻(H, s)` of the link. This file takes the homology of
the vertices of that hypercube for the Hopf link diagram, with the maps induced by its edges, and
proves that the resulting hypercube is the lattice complex on characteristic covectors.

**The surgery hypercube on homology.** The vertices of the cube are the sets `S` of components
already filled. At the vertex `S` sits `⨁_s H_*(A⁻(H, p^S(s)))`, the sum over `s ∈ ℤ²`
(`TauCeti.HopfLinkSurgeryVertex`). Here `p^S(s)` replaces the coordinates in `S` by `+∞`; since
`A⁻(H, s)` does not depend on `s_q` in the range `s_q ≥ 1`
(`TauCeti.HeegaardRegionSystem.linkSurgeryDifferential_hopfLink_eq_of_forall`), it is represented
by `max(s_q, 1)` for `q ∈ S` (`TauCeti.hopfLinkSurgeryIndex`). Along the edge from `S` to
`S ∪ {v}` the map is `Φ^{+v} + Φ^{-v}` (`TauCeti.hopfLinkSurgeryEdge`):

* `Φ^{+v}` is induced by the inclusion `A⁻(H, p^S(s)) → A⁻(H, p^{S ∪ v}(s))` and preserves `s`;
* `Φ^{-v}` is induced by the descending inclusion of `A⁻(H, p^S(s))` into the complex whose
  coordinate at `v` is `-∞`, represented by `min(s_v, 0)`, followed by the isomorphism with the
  homology of `A⁻(H, p^{S ∪ v}(s + Λ_v))`. The vector `Λ_v` is the row of `v` in the framing matrix
  `!![n₀, -1; -1, n₁]` (`TauCeti.hopfLinkFraming`): the basepoints orient the Hopf link with
  linking number `-1`
  (`TauCeti.HeegaardRegionSystem.hopfLinkTowerExponent_eq_add_of_nonpos`).

In the surgery formula the last isomorphism is induced by a homotopy equivalence coming from
Heegaard moves. On homology no choice is involved: there is only one isomorphism between the two
towers (`TauCeti.HeegaardRegionSystem.subsingleton_linearEquiv_hopfLinkSurgeryHomology`).

**The comparison.** In the plumbing the two spheres meet with sign `+1`, so the comparison reverses
the orientation of the component `1`. It sends the tower of `s` at the vertex `∅` to the generator
`[K_t, {v₀, v₁}]` with `t = (s₀ - 1, -s₁)`, and in general the tower of `s` at `S` to
`[K, V ∖ S]` for the covector `K = TauCeti.hopfLinkSurgeryCovector n S s`. In the direction `0` the
maps `Φ^{+0}` and `Φ^{-0}` become the lower and the upper face map; in the direction `1`, where the
orientation is reversed, they become the upper and the lower one. The exponents of `U` agree
(`TauCeti.hopfLinkTowerExponent_sub_eq_faceExponent_zero`,
`TauCeti.hopfLinkTowerExponent_sub_eq_faceExponent_one`), so the comparison intertwines the edge
maps with the arrows of `TauCeti.PlumbingGraph.covectorHypercube`
(`TauCeti.hopfLinkSurgeryVertexMap_hopfLinkSurgeryEdge`). Consequently the edge maps satisfy the
hypercube relation (`TauCeti.hopfLinkSurgeryHypercube`), the total complex is carried to the lattice
complex by a bijection semilinear over `𝔽₂[U₀, U₁] → 𝔽₂[U]`
(`TauCeti.hopfLinkSurgeryLatticeMap_bijective`, `TauCeti.hopfLinkSurgeryLatticeMap_total`), and its
homology is the lattice homology (`TauCeti.hopfLinkSurgeryLatticeHomologyMap_bijective`).

The complexes here are the polynomial ones, with direct sums over `s`; the surgery formula uses
power series and direct products. The hypercube of this file has the homology of the vertices of
the surgery hypercube, not their chains, so it does not see the diagonal map of the surgery
hypercube. Neither the surgery formula nor the identification of `A⁻(H, p^S(s))` with the complex of
the sublink `L ∖ S` is formalized here. For one vertex, the comparison with the surgery mapping cone
of the unknot is in `TauCeti.LowDimTopology.Plumbing.Covector.UnknotSurgery`.

## Main definitions

* `TauCeti.HopfLinkSurgeryVertex S`: the homology at the vertex `S`.
* `TauCeti.hopfLinkSurgeryEdge`: the edge maps `Φ^{+v} + Φ^{-v}`.
* `TauCeti.hopfLinkSurgeryHypercube n`: the hypercube of these homologies and edge maps.
* `TauCeti.hopfLinkSurgeryVertexMap n S`: the comparison with the lattice complex at `S`.
* `TauCeti.hopfLinkSurgeryLatticeMap n`: the comparison of the total complexes.
* `TauCeti.hopfLinkSurgeryLatticeHomologyMap n`: the map it induces on homology.

## Main results

* `TauCeti.hopfLinkSurgeryVertexMap_hopfLinkSurgeryEdge`: the edge maps are the face maps of the
  lattice complex.
* `TauCeti.hopfLinkSurgeryLatticeMap_bijective` and `TauCeti.hopfLinkSurgeryLatticeMap_total`: the
  total complex of the hypercube is the lattice complex.
* `TauCeti.hopfLinkSurgeryLatticeHomologyMap_bijective`: its homology is the lattice homology.

## References

* C. Manolescu and P. Ozsváth, *Heegaard Floer homology and integer surgeries on links*,
  [arXiv:1011.1317](https://arxiv.org/abs/1011.1317) (the complexes `A⁻(H, s)`, the projections
  `p^M`, the inclusion maps and the surgery hypercube).
* P. Ozsváth, A. Stipsicz and Z. Szabó, *A spectral sequence on lattice homology*,
  [arXiv:1206.1654](https://arxiv.org/abs/1206.1654) (lattice homology from the homology of the
  vertices of the surgery hypercube).
* I. Zemke, *The equivalence of lattice and Heegaard Floer homology*,
  [arXiv:2111.14962](https://arxiv.org/abs/2111.14962) (the comparison for plumbing trees).
-/

public section

open scoped DirectSum

noncomputable section

namespace TauCeti

open HeegaardRegionSystem PlumbingGraph

/-! ### The surgery indices -/

/-- The index `p^S(s)` of the generalized Floer complex at the vertex `S` of the surgery hypercube:
the coordinates of `s` in `S` are replaced by `max(s_q, 1)`, which lies in the range `s_q ≥ 1` where
the complex is the one with `s_q = +∞`. -/
def hopfLinkSurgeryIndex (S : Finset (Fin 2)) (s : Fin 2 → ℤ) : Fin 2 → ℤ :=
  fun q => if q ∈ S then max (s q) 1 else s q

theorem hopfLinkSurgeryIndex_apply (S : Finset (Fin 2)) (s : Fin 2 → ℤ) (q : Fin 2) :
    hopfLinkSurgeryIndex S s q = if q ∈ S then max (s q) 1 else s q :=
  (rfl)

@[simp]
theorem hopfLinkSurgeryIndex_empty (s : Fin 2 → ℤ) : hopfLinkSurgeryIndex ∅ s = s :=
  funext fun q => by simp [hopfLinkSurgeryIndex_apply]

/-- The index `p^S(s)` increases with `S`. -/
theorem hopfLinkSurgeryIndex_mono {S T : Finset (Fin 2)} (h : S ⊆ T) (s : Fin 2 → ℤ) :
    hopfLinkSurgeryIndex S s ≤ hopfLinkSurgeryIndex T s := fun q => by
  simp only [hopfLinkSurgeryIndex_apply]
  split_ifs with h1 h2
  · rfl
  · exact absurd (h h1) h2
  · exact le_max_left _ _
  · rfl

/-- The index of the target of the descending inclusion in the direction `v`: the coordinate `s_v`
is replaced by `min(s_v, 0)`, which lies in the range `s_v ≤ 0` where the complex is the one with
`s_v = -∞`. -/
def hopfLinkSurgeryLowerIndex (v : Fin 2) (s : Fin 2 → ℤ) : Fin 2 → ℤ :=
  Function.update s v (min (s v) 0)

theorem hopfLinkSurgeryLowerIndex_def (v : Fin 2) (s : Fin 2 → ℤ) :
    hopfLinkSurgeryLowerIndex v s = Function.update s v (min (s v) 0) :=
  (rfl)

theorem hopfLinkSurgeryLowerIndex_le (v : Fin 2) (s : Fin 2 → ℤ) :
    hopfLinkSurgeryLowerIndex v s ≤ s :=
  update_le_self_iff.2 (min_le_left _ _)

/-- The row `Λ_v` of the framing matrix `!![n₀, -1; -1, n₁]` of the Hopf link, whose components have
linking number `-1` for the orientation given by the basepoints. -/
def hopfLinkFraming (n : Fin 2 → ℤ) (v : Fin 2) : Fin 2 → ℤ :=
  Function.update (fun _ => -1) v (n v)

theorem hopfLinkFraming_def (n : Fin 2 → ℤ) (v : Fin 2) :
    hopfLinkFraming n v = Function.update (fun _ => -1) v (n v) :=
  (rfl)

/-! ### The edge maps -/

/-- The module `⨁_s H_*(A⁻(H, p^S(s)))` at the vertex `S` of the surgery hypercube of the Hopf link
on homology. -/
abbrev HopfLinkSurgeryVertex (S : Finset (Fin 2)) : Type :=
  ⨁ s : Fin 2 → ℤ, HopfLinkSurgeryHomology (hopfLinkSurgeryIndex S s)

/-- **The edge map `Φ^{+v} + Φ^{-v}`** from the vertex `S` to a larger vertex `T`, which is
`S ∪ {v}` in the hypercube. On the summand of `s`, the first term is induced by the inclusion
`A⁻(H, p^S(s)) → A⁻(H, p^T(s))`. The second is induced by the descending inclusion of
`A⁻(H, p^S(s))` in the direction `v`, followed by the unique isomorphism with the homology of
`A⁻(H, p^T(s + Λ_v))`. -/
def hopfLinkSurgeryEdge (n : Fin 2 → ℤ) {S T : Finset (Fin 2)} (h : S ⊆ T) (v : Fin 2) :
    HopfLinkSurgeryVertex S →ₗ[MvPolynomial (Fin 2) (ZMod 2)] HopfLinkSurgeryVertex T :=
  DirectSum.toModule _ _ _ fun s =>
    DirectSum.lof _ _ (fun s => HopfLinkSurgeryHomology (hopfLinkSurgeryIndex T s)) s ∘ₗ
        hopfLinkSurgeryPlusMap (hopfLinkSurgeryIndex_mono h s) +
      DirectSum.lof _ _ (fun s => HopfLinkSurgeryHomology (hopfLinkSurgeryIndex T s))
          (s + hopfLinkFraming n v) ∘ₗ
        (hopfLinkSurgeryHomologyEquiv _ _).toLinearMap ∘ₗ
          hopfLinkSurgeryMinusMap (hopfLinkSurgeryLowerIndex_le v (hopfLinkSurgeryIndex S s))

/-- The edge map on the summand of `s`. -/
theorem hopfLinkSurgeryEdge_lof (n : Fin 2 → ℤ) {S T : Finset (Fin 2)} (h : S ⊆ T) (v : Fin 2)
    (s : Fin 2 → ℤ) (c : HopfLinkSurgeryHomology (hopfLinkSurgeryIndex S s)) :
    hopfLinkSurgeryEdge n h v (DirectSum.lof (MvPolynomial (Fin 2) (ZMod 2)) _ _ s c) =
      DirectSum.lof (MvPolynomial (Fin 2) (ZMod 2)) _ _ s
          (hopfLinkSurgeryPlusMap (hopfLinkSurgeryIndex_mono h s) c) +
        DirectSum.lof (MvPolynomial (Fin 2) (ZMod 2)) _
          (fun s => HopfLinkSurgeryHomology (hopfLinkSurgeryIndex T s)) (s + hopfLinkFraming n v)
          (hopfLinkSurgeryHomologyEquiv _ _ (hopfLinkSurgeryMinusMap
            (hopfLinkSurgeryLowerIndex_le v (hopfLinkSurgeryIndex S s)) c)) := by
  rw [hopfLinkSurgeryEdge, DirectSum.toModule_lof]
  rfl

/-- The arrows of the surgery hypercube on homology: the edge maps along the edges, and `0`
otherwise. -/
private def hopfLinkSurgeryArrow (n : Fin 2 → ℤ) (S T : Finset (Fin 2)) :
    HopfLinkSurgeryVertex S →ₗ[MvPolynomial (Fin 2) (ZMod 2)] HopfLinkSurgeryVertex T :=
  ∑ v, if h : v ∉ S ∧ insert v S = T then
    hopfLinkSurgeryEdge n ((Finset.subset_insert v S).trans h.2.subset) v else 0

private theorem hopfLinkSurgeryArrow_insert (n : Fin 2 → ℤ) {S : Finset (Fin 2)} {v : Fin 2}
    (hv : v ∉ S) : hopfLinkSurgeryArrow n S (insert v S) =
      hopfLinkSurgeryEdge n (Finset.subset_insert v S) v := by
  rw [hopfLinkSurgeryArrow, Finset.sum_eq_single v]
  · rw [dite_eq_left ⟨hv, rfl⟩]
  · refine fun w _ hw => dite_eq_right fun h => hw ?_
    have := h.2 ▸ Finset.mem_insert_self w S
    exact (Finset.mem_insert.1 this).resolve_right h.1
  · simp

private theorem hopfLinkSurgeryArrow_eq_zero (n : Fin 2 → ℤ) {S T : Finset (Fin 2)}
    (h : ¬S ⋖ T) : hopfLinkSurgeryArrow n S T = 0 :=
  Finset.sum_eq_zero fun v _ => dite_eq_right fun hv : v ∉ S ∧ insert v S = T =>
    h (hv.2 ▸ Finset.covBy_insert hv.1)

/-! ### The comparison -/

/-- The characteristic covector matched with the tower of `s` at the vertex `S`: it is `K_t` with
`t = (s₀ - 1, -s₁)` when `1 ∉ S` and `t = (s₀, n₁ - s₁)` when `1 ∈ S`. The second is the first at
`s - Λ₁`, because the comparison reverses the orientation of the component `1`. -/
def hopfLinkSurgeryCovector (n : Fin 2 → ℤ) (S : Finset (Fin 2)) (s : Fin 2 → ℤ) :
    (twoVertexPlumbing n).characteristicVectors :=
  twoVertexCovector n (if 1 ∈ S then ![s 0, n 1 - s 1] else ![s 0 - 1, -s 1])

theorem hopfLinkSurgeryCovector_of_mem (n : Fin 2 → ℤ) {S : Finset (Fin 2)} (h : 1 ∈ S)
    (s : Fin 2 → ℤ) :
    hopfLinkSurgeryCovector n S s = twoVertexCovector n ![s 0, n 1 - s 1] := by
  rw [hopfLinkSurgeryCovector, ite_eq_left h]

theorem hopfLinkSurgeryCovector_of_notMem (n : Fin 2 → ℤ) {S : Finset (Fin 2)} (h : 1 ∉ S)
    (s : Fin 2 → ℤ) :
    hopfLinkSurgeryCovector n S s = twoVertexCovector n ![s 0 - 1, -s 1] := by
  rw [hopfLinkSurgeryCovector, ite_eq_right h]

/-- At every vertex, each characteristic covector is matched with exactly one `s`. -/
theorem hopfLinkSurgeryCovector_bijective (n : Fin 2 → ℤ) (S : Finset (Fin 2)) :
    Function.Bijective (hopfLinkSurgeryCovector n S) := by
  by_cases h : 1 ∈ S
  · rw [funext (hopfLinkSurgeryCovector_of_mem n h)]
    refine (twoVertexCovector_bijective n).comp (Function.bijective_iff_has_inverse.2
      ⟨fun t => ![t 0, n 1 - t 1], fun s => ?_, fun s => ?_⟩) <;>
    · ext q
      fin_cases q <;> simp
  · rw [funext (hopfLinkSurgeryCovector_of_notMem n h)]
    refine (twoVertexCovector_bijective n).comp (Function.bijective_iff_has_inverse.2
      ⟨fun t => ![t 0 + 1, -t 1], fun s => ?_, fun s => ?_⟩) <;>
    · ext q
      fin_cases q <;> simp

/-- **The comparison at the vertex `S`**: the class `c` in the summand of `s` goes to the multiple
of the covector `hopfLinkSurgeryCovector n S s` by the value of `c` in the tower `𝔽₂[U]`. It is
semilinear over `𝔽₂[U₀, U₁] → 𝔽₂[U]`. -/
def hopfLinkSurgeryVertexMap (n : Fin 2 → ℤ) (S : Finset (Fin 2)) :
    HopfLinkSurgeryVertex S →ₛₗ[mergeVariables]
      (twoVertexPlumbing n).characteristicVectors →₀ PlumbingCoefficient where
  __ := DirectSum.toAddMonoid fun s =>
    (Finsupp.singleAddHom (hopfLinkSurgeryCovector n S s)).comp
      (hopfLinkTower (hopfLinkSurgeryIndex S s)).toAddMonoidHom
  map_smul' p x := by
    induction x using DirectSum.induction_on with
    | zero => simp
    | of s c =>
      rw [← DirectSum.lof_eq_of (MvPolynomial (Fin 2) (ZMod 2)), ← map_smul,
        DirectSum.lof_eq_of, DirectSum.lof_eq_of]
      simp
    | add x y hx hy => simp_all

@[simp]
theorem hopfLinkSurgeryVertexMap_lof (n : Fin 2 → ℤ) (S : Finset (Fin 2)) (s : Fin 2 → ℤ)
    (c : HopfLinkSurgeryHomology (hopfLinkSurgeryIndex S s)) :
    hopfLinkSurgeryVertexMap n S (DirectSum.lof (MvPolynomial (Fin 2) (ZMod 2)) _ _ s c) =
      Finsupp.single (hopfLinkSurgeryCovector n S s) (hopfLinkTower _ c) :=
  DirectSum.toAddMonoid_of _ _ _

/-- The coefficient of the covector matched with `s` is the value in the tower of the component
at `s`. -/
theorem hopfLinkSurgeryVertexMap_apply (n : Fin 2 → ℤ) (S : Finset (Fin 2))
    (x : HopfLinkSurgeryVertex S) (s : Fin 2 → ℤ) :
    hopfLinkSurgeryVertexMap n S x (hopfLinkSurgeryCovector n S s) = hopfLinkTower _ (x s) := by
  classical
  induction x using DirectSum.induction_on with
  | zero => simp
  | of s' c =>
    rw [← DirectSum.lof_eq_of (MvPolynomial (Fin 2) (ZMod 2)), hopfLinkSurgeryVertexMap_lof]
    rcases eq_or_ne s' s with rfl | h
    · rw [Finsupp.single_eq_same, DirectSum.lof_apply]
    · rw [Finsupp.single_eq_of_ne' ((hopfLinkSurgeryCovector_bijective n S).1.ne h),
        DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ h.symm, map_zero]
  | add x y hx hy => rw [map_add, add_apply, hx, hy, DirectSum.add_apply, map_add]

/-- The comparison at every vertex is bijective. -/
theorem hopfLinkSurgeryVertexMap_bijective (n : Fin 2 → ℤ) (S : Finset (Fin 2)) :
    Function.Bijective (hopfLinkSurgeryVertexMap n S) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => DFinsupp.ext fun s => ?_, fun f => ?_⟩
  · refine (hopfLinkTower_bijective _).1 ?_
    rw [← hopfLinkSurgeryVertexMap_apply, hx]
    simp
  · induction f using Finsupp.induction_linear with
    | zero => exact ⟨0, map_zero _⟩
    | add f g hf hg =>
      obtain ⟨x, rfl⟩ := hf
      obtain ⟨y, rfl⟩ := hg
      exact ⟨x + y, map_add _ _ _⟩
    | single K a =>
      obtain ⟨s, rfl⟩ := (hopfLinkSurgeryCovector_bijective n S).2 K
      obtain ⟨c, rfl⟩ := (hopfLinkTower_bijective (hopfLinkSurgeryIndex S s)).2 a
      exact ⟨_, hopfLinkSurgeryVertexMap_lof n S s c⟩

/-! ### The edge maps are the face maps -/

/-- In the direction `0`, the shift of the surgery index by the framing is the shift of the covector
by `2 v₀*`. -/
theorem hopfLinkSurgeryCovector_insert_zero (n : Fin 2 → ℤ) (S : Finset (Fin 2))
    (s : Fin 2 → ℤ) :
    hopfLinkSurgeryCovector n (insert 0 S) s = hopfLinkSurgeryCovector n S s ∧
      hopfLinkSurgeryCovector n (insert 0 S) (s + hopfLinkFraming n 0) =
        (twoVertexPlumbing n).addTwoMulVec (hopfLinkSurgeryCovector n S s) (Pi.single 0 1) := by
  by_cases h : 1 ∈ S
  · have h' : 1 ∈ insert 0 S := Finset.mem_insert_of_mem h
    simp only [hopfLinkSurgeryCovector_of_mem n h, hopfLinkSurgeryCovector_of_mem n h',
      addTwoMulVec_twoVertexCovector_single, true_and]
    congr 1
    ext q
    fin_cases q <;> simp [hopfLinkFraming_def]
    ring
  · have h' : 1 ∉ insert 0 S := by simpa using h
    simp only [hopfLinkSurgeryCovector_of_notMem n h, hopfLinkSurgeryCovector_of_notMem n h',
      addTwoMulVec_twoVertexCovector_single, true_and]
    congr 1
    ext q
    fin_cases q <;> simp [hopfLinkFraming_def] <;> ring

/-- In the direction `1`, where the comparison reverses the orientation of the component, the
covector is shifted by `2 v₁*` exactly when the surgery index is not shifted. -/
theorem hopfLinkSurgeryCovector_insert_one (n : Fin 2 → ℤ) {S : Finset (Fin 2)} (h : 1 ∉ S)
    (s : Fin 2 → ℤ) :
    hopfLinkSurgeryCovector n (insert 1 S) s =
        (twoVertexPlumbing n).addTwoMulVec (hopfLinkSurgeryCovector n S s) (Pi.single 1 1) ∧
      hopfLinkSurgeryCovector n (insert 1 S) (s + hopfLinkFraming n 1) =
        hopfLinkSurgeryCovector n S s := by
  have h' : 1 ∈ insert 1 S := Finset.mem_insert_self 1 S
  simp only [hopfLinkSurgeryCovector_of_notMem n h, hopfLinkSurgeryCovector_of_mem n h',
    addTwoMulVec_twoVertexCovector_single]
  constructor <;> congr 1 <;> ext q <;> fin_cases q <;> simp [hopfLinkFraming_def] <;> ring

/-- **The exponents in the direction `0`.** The exponent of `Φ^{+0}` on the tower of `s` is the
lower face exponent of the matched generator in the direction `0`, and the exponent of `Φ^{-0}` is
the upper one. -/
theorem hopfLinkTowerExponent_sub_eq_faceExponent_zero (n : Fin 2 → ℤ) {S : Finset (Fin 2)}
    (h : 0 ∉ S) (s : Fin 2 → ℤ) :
    hopfLinkTowerExponent (hopfLinkSurgeryIndex S s) -
        hopfLinkTowerExponent (hopfLinkSurgeryIndex (insert 0 S) s) =
      (twoVertexPlumbing n).characteristicLowerFaceExponent (hopfLinkSurgeryCovector n S s) 0
        Sᶜ 0 ∧
    hopfLinkTowerExponent (1 - hopfLinkSurgeryIndex S s) - hopfLinkTowerExponent
        (1 - hopfLinkSurgeryLowerIndex 0 (hopfLinkSurgeryIndex S s)) =
      (twoVertexPlumbing n).characteristicUpperFaceExponent (hopfLinkSurgeryCovector n S s) 0
        Sᶜ (Finset.mem_compl.2 h) := by
  obtain rfl | rfl : S = ∅ ∨ S = {1} := by revert S; decide
  · have hl := natCast_characteristicLowerFaceExponent_twoVertexCovector_univ n
      ![s 0 - 1, -s 1] 0
    have hu := natCast_characteristicUpperFaceExponent_twoVertexCovector_univ n
      ![s 0 - 1, -s 1] (Finset.mem_univ 0)
    simp only [hopfLinkSurgeryCovector_of_notMem n (Finset.notMem_empty 1), Finset.compl_empty]
    simp only [show (1 : Fin 2) - 0 = 1 by decide, hopfLinkTowerExponent_def,
      hopfLinkSurgeryIndex_apply, hopfLinkSurgeryLowerIndex_def, Function.update_apply,
      Pi.sub_apply, Pi.one_apply, Finset.mem_insert, Finset.notMem_empty, one_ne_zero, or_false,
      ite_true, ite_false, Matrix.cons_val_zero, Matrix.cons_val_one] at hl hu ⊢
    constructor <;> split_ifs <;> omega
  · simp only [hopfLinkSurgeryCovector_of_mem n (Finset.mem_singleton_self 1),
      show ({1} : Finset (Fin 2))ᶜ = {0} by decide,
      characteristicLowerFaceExponent_twoVertexCovector_singleton,
      characteristicUpperFaceExponent_twoVertexCovector_singleton]
    simp only [hopfLinkTowerExponent_def, hopfLinkSurgeryIndex_apply, hopfLinkSurgeryLowerIndex_def,
      Function.update_apply, Pi.sub_apply, Pi.one_apply, Finset.mem_insert, Finset.mem_singleton,
      zero_ne_one, one_ne_zero, or_false, or_true, ite_true, ite_false, Matrix.cons_val_zero]
    constructor <;> split_ifs <;> omega

/-- **The exponents in the direction `1`.** The exponent of `Φ^{+1}` on the tower of `s` is the
upper face exponent of the matched generator in the direction `1`, and the exponent of `Φ^{-1}` is
the lower one. -/
theorem hopfLinkTowerExponent_sub_eq_faceExponent_one (n : Fin 2 → ℤ) {S : Finset (Fin 2)}
    (h : 1 ∉ S) (s : Fin 2 → ℤ) :
    hopfLinkTowerExponent (hopfLinkSurgeryIndex S s) -
        hopfLinkTowerExponent (hopfLinkSurgeryIndex (insert 1 S) s) =
      (twoVertexPlumbing n).characteristicUpperFaceExponent (hopfLinkSurgeryCovector n S s) 0
        Sᶜ (Finset.mem_compl.2 h) ∧
    hopfLinkTowerExponent (1 - hopfLinkSurgeryIndex S s) - hopfLinkTowerExponent
        (1 - hopfLinkSurgeryLowerIndex 1 (hopfLinkSurgeryIndex S s)) =
      (twoVertexPlumbing n).characteristicLowerFaceExponent (hopfLinkSurgeryCovector n S s) 0
        Sᶜ 1 := by
  rw [hopfLinkSurgeryCovector_of_notMem n h]
  obtain rfl | rfl : S = ∅ ∨ S = {0} := by revert S; decide
  · have hl := natCast_characteristicLowerFaceExponent_twoVertexCovector_univ n
      ![s 0 - 1, -s 1] 1
    have hu := natCast_characteristicUpperFaceExponent_twoVertexCovector_univ n
      ![s 0 - 1, -s 1] (Finset.mem_univ 1)
    simp only [Finset.compl_empty]
    simp only [show (1 : Fin 2) - 1 = 0 by decide, hopfLinkTowerExponent_def,
      hopfLinkSurgeryIndex_apply, hopfLinkSurgeryLowerIndex_def, Function.update_apply,
      Pi.sub_apply, Pi.one_apply, Finset.mem_insert, Finset.notMem_empty, zero_ne_one, or_false,
      ite_true, ite_false, Matrix.cons_val_zero, Matrix.cons_val_one] at hl hu ⊢
    constructor <;> split_ifs <;> omega
  · simp only [show ({0} : Finset (Fin 2))ᶜ = {1} by decide,
      characteristicLowerFaceExponent_twoVertexCovector_singleton,
      characteristicUpperFaceExponent_twoVertexCovector_singleton]
    simp only [hopfLinkTowerExponent_def, hopfLinkSurgeryIndex_apply, hopfLinkSurgeryLowerIndex_def,
      Function.update_apply, Pi.sub_apply, Pi.one_apply, Finset.mem_insert, Finset.mem_singleton,
      zero_ne_one, one_ne_zero, or_false, or_true, ite_true, ite_false, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    constructor <;> split_ifs <;> omega

/-- **The edge maps are the face maps.** Along the edge from `S` to `S ∪ {v}`, the comparison
carries `Φ^{+v} + Φ^{-v}` to the arrow of the lattice hypercube, the sum of the two face maps in the
direction `v`. -/
theorem hopfLinkSurgeryVertexMap_hopfLinkSurgeryEdge (n : Fin 2 → ℤ) {S : Finset (Fin 2)}
    {v : Fin 2} (hv : v ∉ S) (x : HopfLinkSurgeryVertex S) :
    hopfLinkSurgeryVertexMap n (insert v S)
        (hopfLinkSurgeryEdge n (Finset.subset_insert v S) v x) =
      (twoVertexPlumbing n).covectorHypercube.arrow S (insert v S)
        (hopfLinkSurgeryVertexMap n S x) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | of s c =>
    rw [← DirectSum.lof_eq_of (MvPolynomial (Fin 2) (ZMod 2)), hopfLinkSurgeryEdge_lof, map_add,
      hopfLinkSurgeryVertexMap_lof, hopfLinkSurgeryVertexMap_lof, hopfLinkSurgeryVertexMap_lof,
      arrow_covectorHypercube_insert_single _ hv, hopfLinkTower_linearEquiv_apply,
      hopfLinkTower_hopfLinkSurgeryPlusMap, hopfLinkTower_hopfLinkSurgeryMinusMap,
      mul_comm _ (Polynomial.X ^ _), mul_comm _ (Polynomial.X ^ _)]
    obtain rfl | rfl : v = 0 ∨ v = 1 := (by decide : ∀ v : Fin 2, v = 0 ∨ v = 1) v
    · obtain ⟨hK, hK'⟩ := hopfLinkSurgeryCovector_insert_zero n S s
      obtain ⟨hl, hu⟩ := hopfLinkTowerExponent_sub_eq_faceExponent_zero n hv s
      rw [hK, hK', hl, hu]
    · obtain ⟨hK, hK'⟩ := hopfLinkSurgeryCovector_insert_one n hv s
      obtain ⟨hu, hl⟩ := hopfLinkTowerExponent_sub_eq_faceExponent_one n hv s
      rw [hK, hK', hu, hl, add_comm]

/-! ### The hypercube -/

/-- The comparison intertwines all the arrows with those of the lattice hypercube. -/
private theorem hopfLinkSurgeryVertexMap_hopfLinkSurgeryArrow (n : Fin 2 → ℤ)
    (S T : Finset (Fin 2)) (x : HopfLinkSurgeryVertex S) :
    hopfLinkSurgeryVertexMap n T (hopfLinkSurgeryArrow n S T x) =
      (twoVertexPlumbing n).covectorHypercube.arrow S T (hopfLinkSurgeryVertexMap n S x) := by
  by_cases h : S ⋖ T
  · obtain ⟨v, hv, rfl⟩ := Finset.covBy_iff_exists_insert.1 h
    rw [hopfLinkSurgeryArrow_insert n hv, hopfLinkSurgeryVertexMap_hopfLinkSurgeryEdge n hv]
  · rw [hopfLinkSurgeryArrow_eq_zero n h, arrow_covectorHypercube_eq_zero_of_not_covBy _ h]
    simp

/-- **The surgery hypercube of the Hopf link on homology**, for the framings `n₀` and `n₁`. At the
vertex `S` sits `⨁_s H_*(A⁻(H, p^S(s)))` with zero differential, along the edge from `S` to
`S ∪ {v}` the arrow is `Φ^{+v} + Φ^{-v}` (`TauCeti.arrow_hopfLinkSurgeryHypercube_insert`), and the
diagonal arrow vanishes. The hypercube relation, that the two composites around the square agree,
follows from the comparison with the lattice hypercube. -/
def hopfLinkSurgeryHypercube (n : Fin 2 → ℤ) :
    ChainHypercube (MvPolynomial (Fin 2) (ZMod 2)) HopfLinkSurgeryVertex where
  arrow := hopfLinkSurgeryArrow n
  arrow_eq_zero _ _ h := hopfLinkSurgeryArrow_eq_zero n fun h' => h h'.le
  sum_arrow_comp_arrow_of_subset S T _ := by
    -- The comparison maps are injective and intertwine the arrows with those of the lattice.
    refine LinearMap.ext fun x => (hopfLinkSurgeryVertexMap_bijective n T).1 ?_
    have h := congr($((twoVertexPlumbing n).covectorHypercube.sum_arrow_comp_arrow S T)
      (hopfLinkSurgeryVertexMap n S x))
    simpa [LinearMap.sum_apply, hopfLinkSurgeryVertexMap_hopfLinkSurgeryArrow] using h

/-- The arrow along the edge from `S` to `S ∪ {v}` is the edge map `Φ^{+v} + Φ^{-v}`. -/
theorem arrow_hopfLinkSurgeryHypercube_insert (n : Fin 2 → ℤ) {S : Finset (Fin 2)} {v : Fin 2}
    (hv : v ∉ S) : (hopfLinkSurgeryHypercube n).arrow S (insert v S) =
      hopfLinkSurgeryEdge n (Finset.subset_insert v S) v :=
  hopfLinkSurgeryArrow_insert n hv

/-- Only the edges of the cube carry arrows. -/
theorem arrow_hopfLinkSurgeryHypercube_eq_zero_of_not_covBy (n : Fin 2 → ℤ)
    {S T : Finset (Fin 2)} (h : ¬S ⋖ T) : (hopfLinkSurgeryHypercube n).arrow S T = 0 :=
  hopfLinkSurgeryArrow_eq_zero n h

/-- **The surgery hypercube of the Hopf link on homology is the lattice hypercube**: the bijections
`hopfLinkSurgeryVertexMap n S` intertwine the arrows. -/
@[simp]
theorem hopfLinkSurgeryVertexMap_arrow (n : Fin 2 → ℤ) (S T : Finset (Fin 2))
    (x : HopfLinkSurgeryVertex S) :
    hopfLinkSurgeryVertexMap n T ((hopfLinkSurgeryHypercube n).arrow S T x) =
      (twoVertexPlumbing n).covectorHypercube.arrow S T (hopfLinkSurgeryVertexMap n S x) :=
  hopfLinkSurgeryVertexMap_hopfLinkSurgeryArrow n S T x

/-- **The comparison of the total complexes**: the chain of the lattice complex whose component at
every vertex `S` is the image of the component at `S` under `hopfLinkSurgeryVertexMap n S`. -/
def hopfLinkSurgeryLatticeMap (n : Fin 2 → ℤ) :
    ((S : Finset (Fin 2)) → HopfLinkSurgeryVertex S) →ₛₗ[mergeVariables]
      (twoVertexPlumbing n).CovectorChain where
  toFun x := (twoVertexPlumbing n).covectorChainVertexEquiv.symm
    fun S => hopfLinkSurgeryVertexMap n S (x S)
  map_add' x y := by
    rw [← map_add]
    exact congrArg _ (funext fun S => map_add _ _ _)
  map_smul' p x := by
    rw [← map_smul]
    exact congrArg _ (funext fun S => LinearMap.map_smulₛₗ _ _ _)

/-- Read over the vertices of the cube, the comparison of the total complexes is
`hopfLinkSurgeryVertexMap n S` at every vertex `S`. -/
@[simp]
theorem covectorChainVertexEquiv_hopfLinkSurgeryLatticeMap (n : Fin 2 → ℤ)
    (x : (S : Finset (Fin 2)) → HopfLinkSurgeryVertex S) :
    (twoVertexPlumbing n).covectorChainVertexEquiv (hopfLinkSurgeryLatticeMap n x) =
      fun S => hopfLinkSurgeryVertexMap n S (x S) :=
  LinearEquiv.apply_symm_apply _ _

/-- The comparison of the total complexes is bijective. -/
theorem hopfLinkSurgeryLatticeMap_bijective (n : Fin 2 → ℤ) :
    Function.Bijective (hopfLinkSurgeryLatticeMap n) :=
  (twoVertexPlumbing n).covectorChainVertexEquiv.symm.bijective.comp
    (Function.Bijective.piMap (hopfLinkSurgeryVertexMap_bijective n))

/-- **The total complex is the lattice complex**: the comparison carries the total differential of
the surgery hypercube on homology to the differential of the lattice complex of the two-vertex
plumbing. -/
theorem hopfLinkSurgeryLatticeMap_total (n : Fin 2 → ℤ)
    (x : (S : Finset (Fin 2)) → HopfLinkSurgeryVertex S) :
    hopfLinkSurgeryLatticeMap n ((hopfLinkSurgeryHypercube n).total x) =
      (twoVertexPlumbing n).covectorDifferential (hopfLinkSurgeryLatticeMap n x) := by
  apply (twoVertexPlumbing n).covectorChainVertexEquiv.injective
  rw [← total_covectorHypercube_covectorChainVertexEquiv,
    covectorChainVertexEquiv_hopfLinkSurgeryLatticeMap,
    covectorChainVertexEquiv_hopfLinkSurgeryLatticeMap]
  funext T
  simp [ChainHypercube.total_apply, map_sum, hopfLinkSurgeryVertexMap_arrow]

/-- The map induced on homology by the comparison of the total complexes. -/
def hopfLinkSurgeryLatticeHomologyMap (n : Fin 2 → ℤ) :
    LinearMap.homology (S := MvPolynomial (Fin 2) (ZMod 2))
        (M := (S : Finset (Fin 2)) → HopfLinkSurgeryVertex S) (hopfLinkSurgeryHypercube n).total
        (hopfLinkSurgeryHypercube n).total_comp_total →ₛₗ[mergeVariables]
      (twoVertexPlumbing n).covectorDifferential.homology
        (twoVertexPlumbing n).covectorDifferential_comp_self :=
  LinearMap.homologyMap (hopfLinkSurgeryLatticeMap n) _ _
    (LinearMap.ext (hopfLinkSurgeryLatticeMap_total n))

/-- **The homology of the total complex is the lattice homology** of the two-vertex plumbing. -/
theorem hopfLinkSurgeryLatticeHomologyMap_bijective (n : Fin 2 → ℤ) :
    Function.Bijective (hopfLinkSurgeryLatticeHomologyMap n) :=
  LinearMap.homologyMap_bijective_of_bijective _ _ _ _ (hopfLinkSurgeryLatticeMap_bijective n)

end TauCeti
