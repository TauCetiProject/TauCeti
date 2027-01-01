/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Homotopy.NConnectedCover
public import TauCeti.AlgebraicTopology.JamesReducedProduct.Connectivity
public import TauCeti.Topology.Homotopy.MappingPath.LoopSpace
import TauCeti.AlgebraicTopology.Sphere.Freudenthal
import TauCeti.AlgebraicTopology.Sphere.HomotopyGroup
import TauCeti.Topology.Homotopy.HomotopyGroup.ConnectedMap.Loop
import TauCeti.Topology.Homotopy.HomotopyGroup.ConnectedMap.Suspension

/-!
# Connected covers of the stages of the James reduced product

Let `W` be a space with basepoint `w₀` and `u : W → ℝ≥0` a continuous function vanishing exactly at
`w₀`. The James map `J W → Ωᴹ(ΣW)` attached to `u`, restricted to the stage `J_r W` of the
word-length filtration and followed by the comparison of Moore loops with loops, is a map
`j_r : J_r W → Ω(ΣW)` (`TauCeti.JamesReducedProduct.filtrationLoopMap`). For a natural number `n`
let `ΣW → P` be the Postnikov section which keeps the homotopy groups of `ΣW` up to dimension
`n + 1` and kills the others (`TauCeti.killHomotopyGroups (n + 2)`). This file studies the homotopy
fibre of

`J_r W → Ω(ΣW) → Ω P`

(`TauCeti.JamesReducedProduct.filtrationPostnikovMap`), written `J_r W⟨n⟩` and called
`TauCeti.JamesReducedProduct.FiltrationConnectedCover`.

Assume that `W` is a Hausdorff CW complex all of whose cells other than the basepoint have dimension
at least `c ≥ 1`, and that `n + 2 ≤ (r + 1) c`. Then `J_r W → Ω P` is an isomorphism on `π_k` for
`k ≤ n`, and `J_r W⟨n⟩` is the `n`-connected cover of `J_r W`:

* `π_k(J_r W⟨n⟩)` is trivial for `k ≤ n`, including `k = 0`;
* the projection `J_r W⟨n⟩ → J_r W` is an isomorphism on `π_k` for `k > n`. This needs no
  hypothesis on the cells of `W` or on `r`.

Since taking loops commutes with taking homotopy fibres, `j_r` lifts to a map
`J_r W⟨n⟩ → Ω(ΣW⟨n + 1⟩)` to the loop space of the `(n + 1)`-connected cover of `ΣW`, compatible
with the projections and with the inclusions of the stages. It is `((r + 1) c - 1)`-connected, for
every `n` and `r`, and its loop map `Ω(J_r W⟨n⟩) → Ω²(ΣW⟨n + 1⟩)` is `((r + 1) c - 2)`-connected. So
the spaces `Ω(J_r W⟨n⟩)` filter the double loop space `Ω²(ΣW⟨n + 1⟩)`, with connectivity growing
linearly in `r`.

For `W = Sᵈ`, `d ≥ 2`, and `n = d`, the space `Ω P` is an Eilenberg--Mac Lane space `K(ℤ, d)`, and
`J_r Sᵈ⟨d⟩` for `r ≥ 1` is the homotopy fibre of a map `J_r Sᵈ → K(ℤ, d)` which is an isomorphism on
`π_d`. For `S²` it is the `2`-connected cover of `J_r S²`, and `Ω(J_r S²⟨2⟩) → Ω²(ΣS²⟨3⟩)` is
`2 r`-connected. Many authors write `X⟨m⟩` for the `(m - 1)`-connected cover of `X`; the last two
covers are then `J_r S²⟨3⟩` and `S³⟨4⟩`.

## Main declarations

* `TauCeti.JamesReducedProduct.filtrationLoopMap`,
  `TauCeti.JamesReducedProduct.filtrationPostnikovMap`: the maps `J_r W → Ω(ΣW)` and
  `J_r W → Ω P`.
* `TauCeti.JamesReducedProduct.FiltrationConnectedCover`: the space `J_r W⟨n⟩`, with its projection
  `TauCeti.JamesReducedProduct.filtrationConnectedCoverProj` and the maps
  `TauCeti.JamesReducedProduct.filtrationConnectedCoverMap` between the stages.
* `TauCeti.JamesReducedProduct.filtrationConnectedCoverLoopMap`: the map
  `J_r W⟨n⟩ → Ω(ΣW⟨n + 1⟩)`.
* `TauCeti.JamesReducedProduct.subsingleton_homotopyGroup_filtrationConnectedCover`,
  `TauCeti.JamesReducedProduct.bijective_homotopyGroupMap_filtrationConnectedCoverProj`: the
  homotopy groups of `J_r W⟨n⟩`.
* `TauCeti.JamesReducedProduct.isNConnected_filtrationConnectedCoverLoopMap`,
  `TauCeti.JamesReducedProduct.isNConnected_loopMap_filtrationConnectedCoverLoopMap`: the
  connectivity of `J_r W⟨n⟩ → Ω(ΣW⟨n + 1⟩)` and of its loop map.
* `TauCeti.JamesReducedProduct.isEilenbergMacLaneSpace_loopSpace_killHomotopyGroups_sphere`: for the
  sphere, the target `Ω P` is a `K(ℤ, d)`.

## References

* I. M. James, *Reduced product spaces*, Ann. of Math. (2) 62 (1955), 170–197.
* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 4.3 for connected covers and Section 4.J for the James reduced product.
-/

public section

noncomputable section

open CategoryTheory Metric Set Topology Topology.RelCWComplex
open scoped NNReal Topology.Homotopy unitInterval

universe u

namespace TauCeti.JamesReducedProduct

/-! ### The maps to loop spaces and the connected covers -/

section Defs

variable {W : Type u} [TopologicalSpace W] {w₀ : W} (u : C(W, ℝ≥0)) (hu : ∀ w, u w = 0 ↔ w = w₀)
  (n : ℕ)

/-- The restriction `J_r W → Ω(ΣW)` of the James map to the `r`-th stage of the word-length
filtration, with values in the loops parametrized by the unit interval. -/
def filtrationLoopMap (r : ℕ) :
    C(filtration W w₀ r, Ω (ReducedSuspension W w₀) ReducedSuspension.basepoint) :=
  (MooreLoopSpace.homotopyEquivPath _).toFun.comp
    ((jamesMap u hu).toContinuousMap.comp (.subtypeVal (filtration W w₀ r)))

@[simp]
theorem filtrationLoopMap_apply {r : ℕ} (w : filtration W w₀ r) :
    filtrationLoopMap u hu r w = (jamesMap u hu w.val).toPath :=
  MooreLoopSpace.homotopyEquivPath_apply _

/-- The map `J_r W → Ω(ΣW)` sends the empty word to the constant loop. -/
theorem filtrationLoopMap_one (r : ℕ) :
    filtrationLoopMap u hu r ⟨1, one_mem_filtration r⟩ = Path.refl _ := by
  rw [filtrationLoopMap_apply, map_one, MooreLoopSpace.toPath_one]

/-- The maps `J_r W → Ω(ΣW)` are compatible with the inclusions of the stages. -/
theorem filtrationLoopMap_comp_inclusion {r s : ℕ} (h : r ≤ s) :
    (filtrationLoopMap u hu s).comp (.inclusion (filtration_monotone h)) =
      filtrationLoopMap u hu r := (rfl)

/-- The map `J_r W → Ω(ΣW) → Ω P`, where `P` is the Postnikov section of `ΣW` which keeps the
homotopy groups up to dimension `n + 1`. -/
def filtrationPostnikovMap (r : ℕ) :
    C(filtration W w₀ r,
      Ω (killHomotopyGroups (n + 2) (TopCat.of (ReducedSuspension W w₀))
        ReducedSuspension.basepoint)
        (killHomotopyGroupsIncl (n + 2) _ _ ReducedSuspension.basepoint)) :=
  ((killHomotopyGroupsIncl (n + 2) (TopCat.of (ReducedSuspension W w₀))
    ReducedSuspension.basepoint).hom.loopMap rfl).comp (filtrationLoopMap u hu r)

@[simp]
theorem filtrationPostnikovMap_apply_apply {r : ℕ} (w : filtration W w₀ r) (t : I) :
    filtrationPostnikovMap u hu n r w t =
      killHomotopyGroupsIncl (n + 2) (TopCat.of (ReducedSuspension W w₀)) _
        (filtrationLoopMap u hu r w t) :=
  ContinuousMap.loopMap_apply _ _ _ _

/-- The map `J_r W → Ω P` sends the empty word to the constant loop. -/
theorem filtrationPostnikovMap_one (r : ℕ) :
    filtrationPostnikovMap u hu n r ⟨1, one_mem_filtration r⟩ = Path.refl _ := by
  rw [filtrationPostnikovMap, ContinuousMap.comp_apply, filtrationLoopMap_one,
    ContinuousMap.loopMap_refl]

/-- The maps `J_r W → Ω P` are compatible with the inclusions of the stages. -/
theorem filtrationPostnikovMap_comp_inclusion {r s : ℕ} (h : r ≤ s) :
    (filtrationPostnikovMap u hu n s).comp (.inclusion (filtration_monotone h)) =
      filtrationPostnikovMap u hu n r := (rfl)

/-- The space `J_r W⟨n⟩`: the homotopy fibre of `J_r W → Ω P`, of the points `w` of `J_r W` with a
path from the image of `w` to the constant loop. It is the `n`-connected cover of `J_r W` when the
cells of `W` other than the basepoint have dimension at least `c ≥ 1` and `n + 2 ≤ (r + 1) c`
(`TauCeti.JamesReducedProduct.subsingleton_homotopyGroup_filtrationConnectedCover`,
`TauCeti.JamesReducedProduct.bijective_homotopyGroupMap_filtrationConnectedCoverProj`). -/
abbrev FiltrationConnectedCover (r : ℕ) : Type u :=
  MappingPathFiber (filtrationPostnikovMap u hu n r) (Path.refl _)

/-- The projection `J_r W⟨n⟩ → J_r W`, `(w, γ) ↦ w`, a Hurewicz fibration
(`TauCeti.MappingPathFiber.isHurewiczFibration_proj`). -/
abbrev filtrationConnectedCoverProj (r : ℕ) :
    C(FiltrationConnectedCover u hu n r, filtration W w₀ r) :=
  MappingPathFiber.proj _ _

/-- The base point of `J_r W⟨n⟩`: the empty word with the constant path. -/
def filtrationConnectedCoverBasepoint (r : ℕ) : FiltrationConnectedCover u hu n r :=
  MappingPathFiber.ofFiber _ _ ⟨⟨1, one_mem_filtration r⟩, filtrationPostnikovMap_one u hu n r⟩

@[simp]
theorem filtrationConnectedCoverBasepoint_val (r : ℕ) :
    (filtrationConnectedCoverBasepoint u hu n r).val =
      (⟨1, one_mem_filtration r⟩, .const I (Path.refl _)) :=
  MappingPathFiber.ofFiber_val _ _ _

/-- The map `J_r W⟨n⟩ → J_s W⟨n⟩`, `r ≤ s`, induced by the inclusion of the stages. -/
def filtrationConnectedCoverMap {r s : ℕ} (h : r ≤ s) :
    C(FiltrationConnectedCover u hu n r, FiltrationConnectedCover u hu n s) :=
  MappingPathFiber.map (.inclusion (filtration_monotone h)) (.id _)
    ((ContinuousMap.id_comp _).trans (filtrationPostnikovMap_comp_inclusion u hu n h).symm) rfl

@[simp]
theorem filtrationConnectedCoverMap_val {r s : ℕ} (h : r ≤ s)
    (z : FiltrationConnectedCover u hu n r) :
    (filtrationConnectedCoverMap u hu n h z).val =
      (Set.inclusion (filtration_monotone h) z.val.1, z.val.2) :=
  MappingPathFiber.map_val _ _ _ _ z

/-- The map `J_r W⟨n⟩ → J_s W⟨n⟩` lies over the inclusion `J_r W → J_s W`. -/
theorem proj_comp_filtrationConnectedCoverMap {r s : ℕ} (h : r ≤ s) :
    (filtrationConnectedCoverProj u hu n s).comp (filtrationConnectedCoverMap u hu n h) =
      (ContinuousMap.inclusion (filtration_monotone h)).comp
        (filtrationConnectedCoverProj u hu n r) :=
  MappingPathFiber.proj_comp_map _ _ _ _

@[simp]
theorem filtrationConnectedCoverMap_refl (r : ℕ) :
    filtrationConnectedCoverMap u hu n le_rfl = .id (FiltrationConnectedCover u hu n r) := by
  ext z : 2
  exact filtrationConnectedCoverMap_val u hu n le_rfl z

theorem filtrationConnectedCoverMap_comp {r s t : ℕ} (h : r ≤ s) (h' : s ≤ t) :
    (filtrationConnectedCoverMap u hu n h').comp (filtrationConnectedCoverMap u hu n h) =
      filtrationConnectedCoverMap u hu n (h.trans h') := by
  ext z : 2
  simp

@[simp]
theorem filtrationConnectedCoverMap_basepoint {r s : ℕ} (h : r ≤ s) :
    filtrationConnectedCoverMap u hu n h (filtrationConnectedCoverBasepoint u hu n r) =
      filtrationConnectedCoverBasepoint u hu n s :=
  Subtype.ext (by simp)

/-- The map `J_r W⟨n⟩ → Ω(ΣW⟨n + 1⟩)` to the loop space of the `(n + 1)`-connected cover of `ΣW`:
the map of homotopy fibres over `Ω P` induced by `J_r W → Ω(ΣW)`, followed by the identification
`TauCeti.MappingPathFiber.loopHomeomorph` of the homotopy fibre of `Ω(ΣW) → Ω P` with the loop space
of the homotopy fibre of `ΣW → P`. -/
def filtrationConnectedCoverLoopMap (r : ℕ) :
    C(FiltrationConnectedCover u hu n r,
      Ω (nConnectedCover (n + 1) (TopCat.of (ReducedSuspension W w₀)) ReducedSuspension.basepoint)
        (nConnectedCoverBasepoint (n + 1) _ _)) :=
  (MappingPathFiber.loopHomeomorph _ rfl
    (TopCat.Hom.homotopyFiberBasepoint_val _ _)).symm.toContinuousMap.comp
    (MappingPathFiber.map (filtrationLoopMap u hu r) (.id _) (ContinuousMap.id_comp _) rfl)

/-- The source point of the image of `(w, γ)` at time `t` is the point `j_r w t` of `ΣW`. -/
@[simp]
theorem filtrationConnectedCoverLoopMap_apply_val_fst {r : ℕ}
    (z : FiltrationConnectedCover u hu n r) (t : I) :
    (filtrationConnectedCoverLoopMap u hu n r z t).val.1 = filtrationLoopMap u hu r z.val.1 t :=
  (MappingPathFiber.loopHomeomorph_symm_apply_val_fst _ _ _ _ t).trans
    (congrArg (fun q : Ω _ _ × C(I, Ω _ _) ↦ q.1 t) (MappingPathFiber.map_val _ _ _ _ z))

/-- The path of the image of `(w, γ)` at time `t` is `s ↦ γ s t`. -/
@[simp]
theorem filtrationConnectedCoverLoopMap_apply_val_snd {r : ℕ}
    (z : FiltrationConnectedCover u hu n r) (s t : I) :
    (filtrationConnectedCoverLoopMap u hu n r z t).val.2 s = z.val.2 s t :=
  (MappingPathFiber.loopHomeomorph_symm_apply_val_snd_apply _ _ _ _ s t).trans
    (congrArg (fun q : Ω _ _ × C(I, Ω _ _) ↦ q.2 s t) (MappingPathFiber.map_val _ _ _ _ z))

/-- The maps `J_r W⟨n⟩ → Ω(ΣW⟨n + 1⟩)` are compatible with the maps between the stages. -/
theorem filtrationConnectedCoverLoopMap_comp_map {r s : ℕ} (h : r ≤ s) :
    (filtrationConnectedCoverLoopMap u hu n s).comp (filtrationConnectedCoverMap u hu n h) =
      filtrationConnectedCoverLoopMap u hu n r := by
  refine ContinuousMap.ext fun z ↦ Path.ext (funext fun t ↦ Subtype.ext (Prod.ext ?_
    (ContinuousMap.ext fun q ↦ ?_)))
  · rw [ContinuousMap.comp_apply, filtrationConnectedCoverLoopMap_apply_val_fst,
      filtrationConnectedCoverLoopMap_apply_val_fst, filtrationConnectedCoverMap_val]
    exact congrArg (· t) (DFunLike.congr_fun (filtrationLoopMap_comp_inclusion u hu h) z.val.1)
  · rw [ContinuousMap.comp_apply, filtrationConnectedCoverLoopMap_apply_val_snd,
      filtrationConnectedCoverLoopMap_apply_val_snd, filtrationConnectedCoverMap_val]

/-- The map `J_r W⟨n⟩ → Ω(ΣW⟨n + 1⟩)` lifts `J_r W → Ω(ΣW)` along the projections of the connected
covers. -/
theorem loopMap_proj_comp_filtrationConnectedCoverLoopMap (r : ℕ) :
    ((nConnectedCoverProj (n + 1) _ _).hom.loopMap
      (nConnectedCoverProj_nConnectedCoverBasepoint (n + 1) _ _)).comp
        (filtrationConnectedCoverLoopMap u hu n r) =
      (filtrationLoopMap u hu r).comp (filtrationConnectedCoverProj u hu n r) := by
  refine ContinuousMap.ext fun z ↦ Path.ext (funext fun t ↦ ?_)
  rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply, ContinuousMap.loopMap_apply,
    MappingPathFiber.proj_apply]
  exact (TopCat.Hom.homotopyFiberProj_apply _ _ _).trans
    (filtrationConnectedCoverLoopMap_apply_val_fst u hu n z t)

/-- The map `J_r W⟨n⟩ → Ω(ΣW⟨n + 1⟩)` sends the base point to the constant loop. -/
@[simp]
theorem filtrationConnectedCoverLoopMap_basepoint (r : ℕ) :
    filtrationConnectedCoverLoopMap u hu n r (filtrationConnectedCoverBasepoint u hu n r) =
      Path.refl _ := by
  refine Path.ext (funext fun t ↦ Subtype.ext (Prod.ext ?_ (ContinuousMap.ext fun q ↦ ?_)))
  · rw [filtrationConnectedCoverLoopMap_apply_val_fst, filtrationConnectedCoverBasepoint_val,
      filtrationLoopMap_one]
    simp
  · rw [filtrationConnectedCoverLoopMap_apply_val_snd, filtrationConnectedCoverBasepoint_val]
    simp

end Defs

/-! ### Connectivity -/

section Connectivity

variable {W : Type u} [TopologicalSpace W] [CWComplex (univ : Set W)] [T2Space W] {w₀ : W} {c : ℕ}
  (u : C(W, ℝ≥0)) (hu : ∀ w, u w = 0 ↔ w = w₀)
  (hc : ∀ m (e : cell (univ : Set W) m), w₀ ∉ openCell m e → c ≤ m)
include hc

/-- **The stages of the James reduced product approximate `Ω(ΣW)`**: if all cells of `W` other than
the basepoint have dimension at least `c ≥ 1`, then `J_r W → Ω(ΣW)` is `((r + 1) c - 1)`-connected.
This is `TauCeti.JamesReducedProduct.isNConnected_jamesMap_comp_subtypeVal` for loops parametrized
by the unit interval. -/
theorem isNConnected_filtrationLoopMap (hc₁ : 1 ≤ c) (r : ℕ) :
    (filtrationLoopMap u hu r).IsNConnected ((r + 1) * c - 1) :=
  (MooreLoopSpace.homotopyEquivPath _).isWeakHomotopyEquivalence.isNConnected_comp_iff.2
    (isNConnected_jamesMap_comp_subtypeVal u hu hc hc₁ r)

/-- The map `J_r W → Ω P` is `(n + 1)`-connected when `n + 2 ≤ (r + 1) c`. -/
theorem isNConnected_filtrationPostnikovMap {n r : ℕ} (hr : n + 2 ≤ (r + 1) * c) :
    (filtrationPostnikovMap u hu n r).IsNConnected (n + 1) :=
  have h := isNConnected_filtrationLoopMap u hu hc
    (Nat.pos_of_mul_pos_left (a := r + 1) (by omega)) r
  ((isNConnected_killHomotopyGroupsIncl (n + 2) (TopCat.of (ReducedSuspension W w₀))
    ReducedSuspension.basepoint).loopMap rfl).comp (h.mono (by omega))

/-- **The map `J_r W → Ω P` is an isomorphism on `π_k` for `k ≤ n`** when `n + 2 ≤ (r + 1) c`. -/
theorem bijective_homotopyGroupMap_filtrationPostnikovMap {n r : ℕ} (hr : n + 2 ≤ (r + 1) * c)
    {k : ℕ} (hk : k ≤ n) :
    Function.Bijective (HomotopyGroup.map (N := Fin k) (filtrationPostnikovMap u hu n r)
      (filtrationPostnikovMap_one u hu n r)) :=
  have h := isNConnected_filtrationPostnikovMap u hu hc hr
  (HomotopyGroup.bijective_map_congr rfl rfl _).1
    ⟨h.map_injective (Fin k) (by simpa using by omega) _,
      h.map_surjective (Fin k) (by simpa using by omega) _⟩

/-- **The space `J_r W⟨n⟩` is `n`-connected** when `n + 2 ≤ (r + 1) c`: its homotopy groups `π_k`
are trivial for `k ≤ n`, including `k = 0`, at every point. -/
theorem subsingleton_homotopyGroup_filtrationConnectedCover {n r : ℕ} (hr : n + 2 ≤ (r + 1) * c)
    (z : FiltrationConnectedCover u hu n r) {k : ℕ} (hk : k ≤ n) :
    Subsingleton (π_ k (FiltrationConnectedCover u hu n r) z) :=
  ((ContinuousMap.isNConnected_iff_forall_mappingPathFiber _ (n + 1)).1
    (isNConnected_filtrationPostnikovMap u hu hc hr) _).2 z k (Nat.lt_succ_of_le hk)

/-- **The connected covers of the stages approximate `Ω(ΣW⟨n + 1⟩)`**: the map
`J_r W⟨n⟩ → Ω(ΣW⟨n + 1⟩)` is `((r + 1) c - 1)`-connected, for every `n` and `r`. -/
theorem isNConnected_filtrationConnectedCoverLoopMap (n r : ℕ) :
    (filtrationConnectedCoverLoopMap u hu n r).IsNConnected ((r + 1) * c - 1) := by
  rcases c.eq_zero_or_pos with rfl | hc₁
  · -- The assertion is surjectivity on path components, and the target is path-connected.
    have := (pathConnectedSpace_loopSpace_iff_subsingleton_pi1 _).2
      (subsingleton_homotopyGroup_nConnectedCover (n + 1) (TopCat.of (ReducedSuspension W w₀))
        ReducedSuspension.basepoint one_ne_zero (by omega))
    rw [Nat.mul_zero]
    refine ⟨fun y ↦ ⟨filtrationConnectedCoverBasepoint u hu n r, PathConnectedSpace.joined _ y⟩,
      fun k hk ↦ absurd hk k.not_lt_zero, fun k hk z ↦ ?_⟩
    obtain rfl := Nat.le_zero.1 hk
    have := (pathConnectedSpace_iff_subsingleton_homotopyGroup_zero (N := Fin 0)
      (filtrationConnectedCoverLoopMap u hu n r z)).1 this
    exact Function.surjective_to_subsingleton _
  · exact (Homeomorph.isWeakHomotopyEquivalence _).isNConnected_comp_iff.2
      ((isNConnected_filtrationLoopMap u hu hc hc₁ r).mappingPathFiberMap _ _)

/-- **The looped connected covers of the stages approximate `Ω²(ΣW⟨n + 1⟩)`**: the loop map
`Ω(J_r W⟨n⟩) → Ω²(ΣW⟨n + 1⟩)` is `((r + 1) c - 2)`-connected as soon as `(r + 1) c ≥ 2`. -/
theorem isNConnected_loopMap_filtrationConnectedCoverLoopMap (n : ℕ) {r : ℕ}
    (hr : 2 ≤ (r + 1) * c) :
    ((filtrationConnectedCoverLoopMap u hu n r).loopMap
      (filtrationConnectedCoverLoopMap_basepoint u hu n r)).IsNConnected ((r + 1) * c - 2) := by
  have h := isNConnected_filtrationConnectedCoverLoopMap u hu hc n r
  rw [show (r + 1) * c - 1 = (r + 1) * c - 2 + 1 by omega] at h
  exact h.loopMap _

/-- The space `J_r W⟨n⟩` is path-connected when `n + 2 ≤ (r + 1) c`. -/
theorem pathConnectedSpace_filtrationConnectedCover {n r : ℕ} (hr : n + 2 ≤ (r + 1) * c) :
    PathConnectedSpace (FiltrationConnectedCover u hu n r) :=
  (pathConnectedSpace_iff_subsingleton_homotopyGroup_zero
    (filtrationConnectedCoverBasepoint u hu n r)).2
    (subsingleton_homotopyGroup_filtrationConnectedCover u hu hc hr _ n.zero_le)

/-- The loop space `Ω(J_r W⟨n⟩)` is path-connected when `n ≥ 1` and `n + 2 ≤ (r + 1) c`. -/
theorem pathConnectedSpace_loopSpace_filtrationConnectedCover {n r : ℕ} (hn : 1 ≤ n)
    (hr : n + 2 ≤ (r + 1) * c) (z : FiltrationConnectedCover u hu n r) :
    PathConnectedSpace (Ω (FiltrationConnectedCover u hu n r) z) :=
  (pathConnectedSpace_loopSpace_iff_subsingleton_pi1 z).2
    (subsingleton_homotopyGroup_filtrationConnectedCover u hu hc hr z hn)

end Connectivity

/-- **The space `J_r W⟨n⟩` has the homotopy groups of `J_r W` above dimension `n`**: the projection
`J_r W⟨n⟩ → J_r W` induces a bijection on `π_k` for every `k > n`, at every point. Here `W` is any
completely regular Hausdorff space, for instance a Hausdorff CW complex. -/
theorem bijective_homotopyGroupMap_filtrationConnectedCoverProj {W : Type u} [TopologicalSpace W]
    [T35Space W] {w₀ : W} (u : C(W, ℝ≥0)) (hu : ∀ w, u w = 0 ↔ w = w₀) {n r k : ℕ} (hk : n < k)
    (z : FiltrationConnectedCover u hu n r) {w : filtration W w₀ r}
    (hz : filtrationConnectedCoverProj u hu n r z = w) :
    Function.Bijective
      (HomotopyGroup.map (N := Fin k) (filtrationConnectedCoverProj u hu n r) hz) := by
  have hK (i : ℕ) (hi : n < i) := (subsingleton_homotopyGroup_loopSpace_iff
    (killHomotopyGroupsIncl (n + 2) (TopCat.of (ReducedSuspension W w₀)) ReducedSuspension.basepoint
      ReducedSuspension.basepoint) i).2
      (subsingleton_homotopyGroup_killHomotopyGroups (n + 2) _ _ (by omega))
  exact MappingPathFiber.bijective_homotopyGroupMap_proj _ z (hK k hk) (hK (k + 1) (by omega)) hz

/-! ### Spheres -/

section Sphere

variable {ι : Type u} [Fintype ι] {n : ℕ}

/-- **For a sphere the target of `J_r Sᵈ → Ω P` is a `K(ℤ, d)`**: for `d = n + 2` and the Postnikov
section `P` of `ΣSᵈ` which keeps the homotopy groups up to dimension `d + 1`, the loop space `Ω P`
is an Eilenberg--Mac Lane space `K(ℤ, d)`, since `π_{d+1}(ΣSᵈ) ≅ π_d(Sᵈ) ≅ ℤ` by suspension. -/
theorem isEilenbergMacLaneSpace_loopSpace_killHomotopyGroups_sphere (h : Fintype.card ι = n + 3)
    (x : sphere (0 : EuclideanSpace ℝ ι) 1) :
    IsEilenbergMacLaneSpace (Multiplicative ℤ) (n + 2)
      (Ω (killHomotopyGroups (n + 4) (TopCat.of (ReducedSuspension _ x))
          ReducedSuspension.basepoint)
        (killHomotopyGroupsIncl (n + 4) _ _ ReducedSuspension.basepoint)) (Path.refl _) := by
  have hm := ReducedSuspension.isNConnected_meridian_sphere (n := n + 2) h x (by omega)
  refine (isEilenbergMacLaneSpace_killHomotopyGroups (n + 3) (TopCat.of (ReducedSuspension _ x)) _
    fun k _ hk ↦ ReducedSuspension.subsingleton_homotopyGroup_sphere (n := n + 2) h x
      (by omega)).loopSpace.of_mulEquiv ?_
  exact (MulEquiv.ofBijective (HomotopyGroup.suspension _ x (n + 1))
    ⟨HomotopyGroup.injective_suspension hm (by omega),
      HomotopyGroup.surjective_suspension hm (by omega)⟩).symm.trans <|
    AddEquiv.toMultiplicative
      (homotopyGroupSphereAddEquivOfFinrankEq (finrank_euclideanSpace.trans h) x)

variable {d : ℕ} (h : Fintype.card ι = d + 1)
  (u : C(sphere (0 : EuclideanSpace ℝ ι) 1, ℝ≥0)) (hu : ∀ w, u w = 0 ↔ w = spherePolePoint h)

/-- **The homotopy groups of `J_r Sᵈ → Ω P`**, `d ≥ 2`, `r ≥ 1`, for the Postnikov section `P` of
`ΣSᵈ` which keeps the homotopy groups up to dimension `d + 1`, so that `Ω P` is a `K(ℤ, d)`: the map
is an isomorphism on `π_k` for `k ≤ d`. -/
theorem bijective_homotopyGroupMap_filtrationPostnikovMap_sphere (hd : 2 ≤ d) {r : ℕ} (hr : 1 ≤ r)
    {k : ℕ} (hk : k ≤ d) :
    Function.Bijective (HomotopyGroup.map (N := Fin k) (filtrationPostnikovMap u hu d r)
      (filtrationPostnikovMap_one u hu d r)) := by
  let _ := sphereSpaceCWComplex h
  exact bijective_homotopyGroupMap_filtrationPostnikovMap u hu
    (fun _ _ ↦ le_of_spherePolePoint_notMem_openCell h) (by nlinarith) hk

/-- **The space `J_r Sᵈ⟨d⟩` is `d`-connected** for `d ≥ 2` and `r ≥ 1`. For `S²` it is the homotopy
fibre of a map `J_r S² → K(ℤ, 2)` which is an isomorphism on `π₂`, and is `2`-connected. -/
theorem subsingleton_homotopyGroup_filtrationConnectedCover_sphere (hd : 2 ≤ d) {r : ℕ}
    (hr : 1 ≤ r) (z : FiltrationConnectedCover u hu d r) {k : ℕ} (hk : k ≤ d) :
    Subsingleton (π_ k (FiltrationConnectedCover u hu d r) z) := by
  let _ := sphereSpaceCWComplex h
  exact subsingleton_homotopyGroup_filtrationConnectedCover u hu
    (fun _ _ ↦ le_of_spherePolePoint_notMem_openCell h) (by nlinarith) z hk

/-- The map `J_r Sᵈ⟨n⟩ → Ω(ΣSᵈ⟨n + 1⟩)` is `((r + 1) d - 1)`-connected. For `S²` it is
`(2 r + 1)`-connected. -/
theorem isNConnected_filtrationConnectedCoverLoopMap_sphere (n r : ℕ) :
    (filtrationConnectedCoverLoopMap u hu n r).IsNConnected ((r + 1) * d - 1) := by
  let _ := sphereSpaceCWComplex h
  exact isNConnected_filtrationConnectedCoverLoopMap u hu
    (fun _ _ ↦ le_of_spherePolePoint_notMem_openCell h) n r

/-- For `(r + 1) d ≥ 2` the loop map `Ω(J_r Sᵈ⟨n⟩) → Ω²(ΣSᵈ⟨n + 1⟩)` is
`((r + 1) d - 2)`-connected. For `S²` it is `2 r`-connected. -/
theorem isNConnected_loopMap_filtrationConnectedCoverLoopMap_sphere (n : ℕ) {r : ℕ}
    (hr : 2 ≤ (r + 1) * d) :
    ((filtrationConnectedCoverLoopMap u hu n r).loopMap
      (filtrationConnectedCoverLoopMap_basepoint u hu n r)).IsNConnected ((r + 1) * d - 2) := by
  let _ := sphereSpaceCWComplex h
  exact isNConnected_loopMap_filtrationConnectedCoverLoopMap u hu
    (fun _ _ ↦ le_of_spherePolePoint_notMem_openCell h) n hr

end Sphere

end TauCeti.JamesReducedProduct
