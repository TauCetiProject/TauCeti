/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Homotopy.NConnectedCover
public import TauCeti.AlgebraicTopology.JamesReducedProduct.Connectivity
public import TauCeti.Topology.Homotopy.MappingPath.LoopSpace
import TauCeti.Topology.Homotopy.HomotopyGroup.ConnectedMap.Loop

/-!
# Connected covers of the stages of the James reduced product

Let `W` be a space with basepoint `w₀` and `u : W → ℝ≥0` a continuous function vanishing exactly at
`w₀`. The James map `J W → Ωᴹ(ΣW)` attached to `u`, restricted to the stage `J_r W` of the
word-length filtration and followed by the comparison of Moore loops with loops, is a map
`j_r : J_r W → Ω(ΣW)` (`TauCeti.JamesReducedProduct.filtrationJamesMap`). For a natural number `n`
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
every `n` and `r`. When `(r + 1) c ≥ 2`, its loop map `Ω(J_r W⟨n⟩) → Ω²(ΣW⟨n + 1⟩)` is
`((r + 1) c - 2)`-connected. So the spaces `Ω(J_r W⟨n⟩)` approximate the double loop space
`Ω²(ΣW⟨n + 1⟩)`, with connectivity growing linearly in `r`.

The cells of `W` enter only through the connectivity of `j_r`, which is `((r + 1) c - 1)`-connected
for `c ≥ 1`. The results are therefore stated first for every Hausdorff space `W` whose map `j_r` is
`m`-connected, for a given `m`, and then for CW complexes and spheres.

For `W = Sᵈ`, `d ≥ 1`, and `n = d`, the space `Ω P` is an Eilenberg--Mac Lane space `K(ℤ, d)`
(`TauCeti.ReducedSuspension.isEilenbergMacLaneSpace_loopSpace_killHomotopyGroups_sphere`), and
`J_r Sᵈ⟨d⟩` is the homotopy fibre of a map `J_r Sᵈ → K(ℤ, d)`, which is an isomorphism on `π_d` for
`d + 2 ≤ (r + 1) d`, that is, for `r ≥ 1` if `d ≥ 2` and for `r ≥ 2` if `d = 1`. For `S²` and
`r ≥ 1` it is the `2`-connected cover of `J_r S²`, and `Ω(J_r S²⟨2⟩) → Ω²(ΣS²⟨3⟩)` is
`2 r`-connected. Many authors write `X⟨m⟩` for the `(m - 1)`-connected cover of `X`; the last two
covers are then `J_r S²⟨3⟩` and `S³⟨4⟩`.

The fibre of `J_r S² → K(ℤ, 2)` and the map from its loop space to the double loop space of the
`3`-connected cover of `S³` are due, for `r = 2ᵐ - 1`, to Angelini-Knoll and Quigley, who index
covers as in this file. Land, Mathew, Meier and Tamme use the looped stages `Ω(J_r S²) → Ω²S³`, for
`r = pᵐ - 1`, in the same way to construct Thom spectra.

## Main declarations

* `TauCeti.JamesReducedProduct.filtrationJamesMap`,
  `TauCeti.JamesReducedProduct.filtrationPostnikovMap`: the maps `J_r W → Ω(ΣW)` and
  `J_r W → Ω P`.
* `TauCeti.JamesReducedProduct.FiltrationConnectedCover`: the space `J_r W⟨n⟩`, with its projection
  `TauCeti.JamesReducedProduct.filtrationConnectedCoverProj` and the maps
  `TauCeti.JamesReducedProduct.filtrationConnectedCoverMap` between the stages.
* `TauCeti.JamesReducedProduct.filtrationConnectedCoverJamesMap`: the map
  `J_r W⟨n⟩ → Ω(ΣW⟨n + 1⟩)`.
* `TauCeti.JamesReducedProduct.subsingleton_homotopyGroup_filtrationConnectedCover`,
  `TauCeti.JamesReducedProduct.subsingleton_homotopyGroup_filtrationConnectedCover_of_cwComplex`,
  `TauCeti.JamesReducedProduct.bijective_homotopyGroupMap_filtrationConnectedCoverProj`: the
  homotopy groups of `J_r W⟨n⟩`.
* `TauCeti.JamesReducedProduct.isNConnected_filtrationConnectedCoverJamesMap`,
  `TauCeti.JamesReducedProduct.isNConnected_filtrationConnectedCoverJamesMap_of_cwComplex`,
  `TauCeti.JamesReducedProduct.isNConnected_loopMap_filtrationConnectedCoverJamesMap_of_cwComplex`:
  the connectivity of `J_r W⟨n⟩ → Ω(ΣW⟨n + 1⟩)` and of its loop map.

## References

* I. M. James, *Reduced product spaces*, Ann. of Math. (2) 62 (1955), 170–197.
* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 4.3 for connected covers and Section 4.J for the James reduced product.
* G. Angelini-Knoll, J. D. Quigley, *A homological approach to chromatic complexity of algebraic
  K-theory*, arXiv:1908.09164v3, Construction 2.1, for the cover of `J_r S²` and the
  map from its loop space to `Ω²S³⟨3⟩`, and Lemma 2.2, for the Thom spectra.
* M. Land, A. Mathew, L. Meier, G. Tamme, *Purity in chromatically localized algebraic K-theory*,
  J. Amer. Math. Soc. 37 (2024), 1011–1040, the construction before Lemma 4.15, for the
  looped stages.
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
def filtrationJamesMap (r : ℕ) :
    C(filtration W w₀ r, Ω (ReducedSuspension W w₀) ReducedSuspension.basepoint) :=
  (MooreLoopSpace.homotopyEquivPath _).toFun.comp
    ((jamesMap u hu).toContinuousMap.comp (.subtypeVal (filtration W w₀ r)))

@[simp]
theorem filtrationJamesMap_apply {r : ℕ} (w : filtration W w₀ r) :
    filtrationJamesMap u hu r w = (jamesMap u hu w.val).toPath :=
  MooreLoopSpace.homotopyEquivPath_apply _

/-- The map `J_r W → Ω(ΣW)` sends the empty word to the constant loop. -/
theorem filtrationJamesMap_one (r : ℕ) :
    filtrationJamesMap u hu r ⟨1, one_mem_filtration r⟩ = Path.refl _ := by
  rw [filtrationJamesMap_apply, map_one, MooreLoopSpace.toPath_one]

/-- The maps `J_r W → Ω(ΣW)` are compatible with the inclusions of the stages. -/
theorem filtrationJamesMap_comp_inclusion {r s : ℕ} (h : r ≤ s) :
    (filtrationJamesMap u hu s).comp (.inclusion (filtration_monotone h)) =
      filtrationJamesMap u hu r := (rfl)

/-- The map `J_r W → Ω(ΣW) → Ω P`, where `P` is the Postnikov section of `ΣW` which keeps the
homotopy groups up to dimension `n + 1`. -/
def filtrationPostnikovMap (r : ℕ) :
    C(filtration W w₀ r,
      Ω (killHomotopyGroups (n + 2) (TopCat.of (ReducedSuspension W w₀))
        ReducedSuspension.basepoint)
        (killHomotopyGroupsIncl (n + 2) _ _ ReducedSuspension.basepoint)) :=
  ((killHomotopyGroupsIncl (n + 2) (TopCat.of (ReducedSuspension W w₀))
    ReducedSuspension.basepoint).hom.loopMap rfl).comp (filtrationJamesMap u hu r)

@[simp]
theorem filtrationPostnikovMap_apply_apply {r : ℕ} (w : filtration W w₀ r) (t : I) :
    filtrationPostnikovMap u hu n r w t =
      killHomotopyGroupsIncl (n + 2) (TopCat.of (ReducedSuspension W w₀)) _
        (filtrationJamesMap u hu r w t) :=
  ContinuousMap.loopMap_apply _ _ _ _

/-- The map `J_r W → Ω P` sends the empty word to the constant loop. -/
@[simp]
theorem filtrationPostnikovMap_one (r : ℕ) :
    filtrationPostnikovMap u hu n r ⟨1, one_mem_filtration r⟩ = Path.refl _ := by
  rw [filtrationPostnikovMap, ContinuousMap.comp_apply, filtrationJamesMap_one,
    ContinuousMap.loopMap_refl]

/-- The maps `J_r W → Ω P` are compatible with the inclusions of the stages. -/
theorem filtrationPostnikovMap_comp_inclusion {r s : ℕ} (h : r ≤ s) :
    (filtrationPostnikovMap u hu n s).comp (.inclusion (filtration_monotone h)) =
      filtrationPostnikovMap u hu n r := (rfl)

/-- The space `J_r W⟨n⟩`: the homotopy fibre of `J_r W → Ω P`, of the points `w` of `J_r W` with a
path from the image of `w` to the constant loop. It is the `n`-connected cover of `J_r W` when the
cells of `W` other than the basepoint have dimension at least `c ≥ 1` and `n + 2 ≤ (r + 1) c`
(`TauCeti.JamesReducedProduct.subsingleton_homotopyGroup_filtrationConnectedCover_of_cwComplex`,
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

/-- The base point of `J_r W⟨n⟩` lies over the empty word. -/
theorem filtrationConnectedCoverProj_filtrationConnectedCoverBasepoint (r : ℕ) :
    filtrationConnectedCoverProj u hu n r (filtrationConnectedCoverBasepoint u hu n r) =
      ⟨1, one_mem_filtration r⟩ := by
  simp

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
@[simp]
theorem filtrationConnectedCoverProj_comp_filtrationConnectedCoverMap {r s : ℕ} (h : r ≤ s) :
    (filtrationConnectedCoverProj u hu n s).comp (filtrationConnectedCoverMap u hu n h) =
      (ContinuousMap.inclusion (filtration_monotone h)).comp
        (filtrationConnectedCoverProj u hu n r) :=
  MappingPathFiber.proj_comp_map _ _ _ _

@[simp]
theorem filtrationConnectedCoverMap_refl (r : ℕ) :
    filtrationConnectedCoverMap u hu n le_rfl = .id (FiltrationConnectedCover u hu n r) := by
  ext z : 2
  simp

theorem filtrationConnectedCoverMap_comp {r s t : ℕ} (h : r ≤ s) (h' : s ≤ t) :
    (filtrationConnectedCoverMap u hu n h').comp (filtrationConnectedCoverMap u hu n h) =
      filtrationConnectedCoverMap u hu n (h.trans h') := by
  ext z : 2
  simp

@[simp]
theorem filtrationConnectedCoverMap_filtrationConnectedCoverBasepoint {r s : ℕ} (h : r ≤ s) :
    filtrationConnectedCoverMap u hu n h (filtrationConnectedCoverBasepoint u hu n r) =
      filtrationConnectedCoverBasepoint u hu n s :=
  Subtype.ext (by simp)

/-- The map `J_r W⟨n⟩ → Ω(ΣW⟨n + 1⟩)` to the loop space of the `(n + 1)`-connected cover of `ΣW`:
the map of homotopy fibres over `Ω P` induced by `J_r W → Ω(ΣW)`, followed by the identification
`TauCeti.MappingPathFiber.loopHomeomorph` of the homotopy fibre of `Ω(ΣW) → Ω P` with the loop space
of the homotopy fibre of `ΣW → P`. -/
def filtrationConnectedCoverJamesMap (r : ℕ) :
    C(FiltrationConnectedCover u hu n r,
      Ω (nConnectedCover (n + 1) (TopCat.of (ReducedSuspension W w₀)) ReducedSuspension.basepoint)
        (nConnectedCoverBasepoint (n + 1) _ _)) :=
  (MappingPathFiber.loopHomeomorph _ rfl
    (TopCat.Hom.homotopyFiberBasepoint_val _ _)).symm.toContinuousMap.comp
    (MappingPathFiber.map (filtrationJamesMap u hu r) (.id _) (ContinuousMap.id_comp _) rfl)

/-- The source point of the image of `(w, γ)` at time `t` is the point `j_r w t` of `ΣW`. -/
@[simp]
theorem filtrationConnectedCoverJamesMap_apply_val_fst {r : ℕ}
    (z : FiltrationConnectedCover u hu n r) (t : I) :
    (filtrationConnectedCoverJamesMap u hu n r z t).val.1 = filtrationJamesMap u hu r z.val.1 t :=
  (MappingPathFiber.loopHomeomorph_symm_apply_val_fst _ _ _ _ t).trans
    (congrArg (fun q : Ω _ _ × C(I, Ω _ _) ↦ q.1 t) (MappingPathFiber.map_val _ _ _ _ z))

/-- The path of the image of `(w, γ)` at time `t` is `s ↦ γ s t`. -/
@[simp]
theorem filtrationConnectedCoverJamesMap_apply_val_snd {r : ℕ}
    (z : FiltrationConnectedCover u hu n r) (s t : I) :
    (filtrationConnectedCoverJamesMap u hu n r z t).val.2 s = z.val.2 s t :=
  (MappingPathFiber.loopHomeomorph_symm_apply_val_snd_apply _ _ _ _ s t).trans
    (congrArg (fun q : Ω _ _ × C(I, Ω _ _) ↦ q.2 s t) (MappingPathFiber.map_val _ _ _ _ z))

/-- The maps `J_r W⟨n⟩ → Ω(ΣW⟨n + 1⟩)` are compatible with the maps between the stages. -/
theorem filtrationConnectedCoverJamesMap_comp_filtrationConnectedCoverMap {r s : ℕ} (h : r ≤ s) :
    (filtrationConnectedCoverJamesMap u hu n s).comp (filtrationConnectedCoverMap u hu n h) =
      filtrationConnectedCoverJamesMap u hu n r := by
  refine ContinuousMap.ext fun z ↦ Path.ext (funext fun t ↦ Subtype.ext (Prod.ext ?_
    (ContinuousMap.ext fun q ↦ ?_)))
  · rw [ContinuousMap.comp_apply, filtrationConnectedCoverJamesMap_apply_val_fst,
      filtrationConnectedCoverJamesMap_apply_val_fst, filtrationConnectedCoverMap_val]
    exact congrArg (· t) (DFunLike.congr_fun (filtrationJamesMap_comp_inclusion u hu h) z.val.1)
  · rw [ContinuousMap.comp_apply, filtrationConnectedCoverJamesMap_apply_val_snd,
      filtrationConnectedCoverJamesMap_apply_val_snd, filtrationConnectedCoverMap_val]

/-- The map `J_r W⟨n⟩ → Ω(ΣW⟨n + 1⟩)` lifts `J_r W → Ω(ΣW)` along the projections of the connected
covers. -/
theorem loopMap_nConnectedCoverProj_comp_filtrationConnectedCoverJamesMap (r : ℕ) :
    ((nConnectedCoverProj (n + 1) _ _).hom.loopMap
      (nConnectedCoverProj_nConnectedCoverBasepoint (n + 1) _ _)).comp
        (filtrationConnectedCoverJamesMap u hu n r) =
      (filtrationJamesMap u hu r).comp (filtrationConnectedCoverProj u hu n r) := by
  refine ContinuousMap.ext fun z ↦ Path.ext (funext fun t ↦ ?_)
  rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply, ContinuousMap.loopMap_apply,
    MappingPathFiber.proj_apply]
  exact (TopCat.Hom.homotopyFiberProj_apply _ _ _).trans
    (filtrationConnectedCoverJamesMap_apply_val_fst u hu n z t)

/-- The map `J_r W⟨n⟩ → Ω(ΣW⟨n + 1⟩)` sends the base point to the constant loop. -/
@[simp]
theorem filtrationConnectedCoverJamesMap_filtrationConnectedCoverBasepoint (r : ℕ) :
    filtrationConnectedCoverJamesMap u hu n r (filtrationConnectedCoverBasepoint u hu n r) =
      Path.refl _ := by
  refine Path.ext (funext fun t ↦ Subtype.ext (Prod.ext ?_ (ContinuousMap.ext fun q ↦ ?_)))
  · rw [filtrationConnectedCoverJamesMap_apply_val_fst, filtrationConnectedCoverBasepoint_val,
      filtrationJamesMap_one]
    simp
  · rw [filtrationConnectedCoverJamesMap_apply_val_snd, filtrationConnectedCoverBasepoint_val]
    simp

end Defs

/-! ### Connectivity -/

section Connectivity

variable {W : Type u} [TopologicalSpace W] [T2Space W] {w₀ : W} {u : C(W, ℝ≥0)}
  {hu : ∀ w, u w = 0 ↔ w = w₀} {n r m k : ℕ}

/-- The map `J_r W → Ω P` is `m`-connected when `J_r W → Ω(ΣW)` is and `m ≤ n + 1`. -/
theorem isNConnected_filtrationPostnikovMap (h : (filtrationJamesMap u hu r).IsNConnected m)
    (hm : m ≤ n + 1) : (filtrationPostnikovMap u hu n r).IsNConnected m :=
  (((isNConnected_killHomotopyGroupsIncl (n + 2) (TopCat.of (ReducedSuspension W w₀))
    ReducedSuspension.basepoint).loopMap rfl).mono hm).comp h

/-- The map `J_r W → Ω P` is an isomorphism on `π_k` for `k ≤ n` when `J_r W → Ω(ΣW)` is
`(k + 1)`-connected. -/
theorem bijective_homotopyGroupMap_filtrationPostnikovMap
    (h : (filtrationJamesMap u hu r).IsNConnected (k + 1)) (hk : k ≤ n) :
    Function.Bijective (HomotopyGroup.map (N := Fin k) (filtrationPostnikovMap u hu n r)
      (filtrationPostnikovMap_one u hu n r)) :=
  have h' := isNConnected_filtrationPostnikovMap h (Nat.succ_le_succ hk)
  (HomotopyGroup.bijective_map_congr rfl rfl _).1
    ⟨h'.injective k k.lt_succ_self _, h'.surjective k k.le_succ _⟩

/-- The homotopy group `π_k(J_r W⟨n⟩)` is trivial for `k ≤ n`, including `k = 0`, at every point,
when `J_r W → Ω(ΣW)` is `(k + 1)`-connected. -/
theorem subsingleton_homotopyGroup_filtrationConnectedCover
    (h : (filtrationJamesMap u hu r).IsNConnected (k + 1)) (hk : k ≤ n)
    (z : FiltrationConnectedCover u hu n r) :
    Subsingleton (π_ k (FiltrationConnectedCover u hu n r) z) :=
  ((ContinuousMap.isNConnected_iff_forall_mappingPathFiber _ (k + 1)).1
    (isNConnected_filtrationPostnikovMap h (Nat.succ_le_succ hk)) _).2 z k k.lt_succ_self

/-- The space `J_r W⟨n⟩` is path-connected when `J_r W → Ω(ΣW)` is `1`-connected. -/
theorem pathConnectedSpace_filtrationConnectedCover
    (h : (filtrationJamesMap u hu r).IsNConnected 1) (n : ℕ) :
    PathConnectedSpace (FiltrationConnectedCover u hu n r) :=
  (pathConnectedSpace_iff_subsingleton_homotopyGroup_zero
    (filtrationConnectedCoverBasepoint u hu n r)).2
    (subsingleton_homotopyGroup_filtrationConnectedCover h n.zero_le _)

/-- The loop space `Ω(J_r W⟨n⟩)` is path-connected when `n ≥ 1` and `J_r W → Ω(ΣW)` is
`2`-connected. -/
theorem pathConnectedSpace_loopSpace_filtrationConnectedCover
    (h : (filtrationJamesMap u hu r).IsNConnected 2) (hn : 1 ≤ n)
    (z : FiltrationConnectedCover u hu n r) :
    PathConnectedSpace (Ω (FiltrationConnectedCover u hu n r) z) :=
  (pathConnectedSpace_loopSpace_iff_subsingleton_pi1 z).2
    (subsingleton_homotopyGroup_filtrationConnectedCover h hn z)

omit [T2Space W] in
/-- The map `J_r W⟨n⟩ → Ω(ΣW⟨n + 1⟩)` is `m`-connected when `J_r W → Ω(ΣW)` is. -/
theorem isNConnected_filtrationConnectedCoverJamesMap
    (h : (filtrationJamesMap u hu r).IsNConnected m) (n : ℕ) :
    (filtrationConnectedCoverJamesMap u hu n r).IsNConnected m := by
  rw [filtrationConnectedCoverJamesMap]
  exact (Homeomorph.isWeakHomotopyEquivalence _).isNConnected_comp_iff.2
    (h.mappingPathFiber_map _ _)

end Connectivity

/-! ### CW complexes -/

section CWComplex

variable {W : Type u} [TopologicalSpace W] [CWComplex (univ : Set W)] [T2Space W] {w₀ : W} {c : ℕ}
  (u : C(W, ℝ≥0)) (hu : ∀ w, u w = 0 ↔ w = w₀)
  (hc : ∀ m (e : cell (univ : Set W) m), w₀ ∉ openCell m e → c ≤ m)
include hc

/-- **The stages of the James reduced product approximate `Ω(ΣW)`**: if all cells of `W` other than
the basepoint have dimension at least `c ≥ 1`, then `J_r W → Ω(ΣW)` is `((r + 1) c - 1)`-connected.
This is `TauCeti.JamesReducedProduct.isNConnected_jamesMap_comp_subtypeVal` for loops parametrized
by the unit interval. -/
theorem isNConnected_filtrationJamesMap_of_cwComplex (hc₁ : 1 ≤ c) (r : ℕ) :
    (filtrationJamesMap u hu r).IsNConnected ((r + 1) * c - 1) := by
  rw [filtrationJamesMap]
  exact (MooreLoopSpace.homotopyEquivPath _).isWeakHomotopyEquivalence.isNConnected_comp_iff.2
    (isNConnected_jamesMap_comp_subtypeVal u hu hc hc₁ r)

/-- The map `J_r W → Ω(ΣW)` is `(k + 1)`-connected when `k + 2 ≤ (r + 1) c`. -/
private theorem isNConnected_filtrationJamesMap_add_one {r k : ℕ} (hr : k + 2 ≤ (r + 1) * c) :
    (filtrationJamesMap u hu r).IsNConnected (k + 1) :=
  (isNConnected_filtrationJamesMap_of_cwComplex u hu hc
    (Nat.pos_of_mul_pos_left (a := r + 1) (by omega)) r).mono (by omega)

/-- **The map `J_r W → Ω P` is an isomorphism on `π_k`** for `k ≤ n` with `k + 2 ≤ (r + 1) c`. -/
theorem bijective_homotopyGroupMap_filtrationPostnikovMap_of_cwComplex {n r k : ℕ} (hk : k ≤ n)
    (hr : k + 2 ≤ (r + 1) * c) :
    Function.Bijective (HomotopyGroup.map (N := Fin k) (filtrationPostnikovMap u hu n r)
      (filtrationPostnikovMap_one u hu n r)) :=
  bijective_homotopyGroupMap_filtrationPostnikovMap
    (isNConnected_filtrationJamesMap_add_one u hu hc hr) hk

/-- **The homotopy group `π_k(J_r W⟨n⟩)` is trivial** for `k ≤ n` with `k + 2 ≤ (r + 1) c`,
including `k = 0`, at every point. So `J_r W⟨n⟩` is `n`-connected when `n + 2 ≤ (r + 1) c`. -/
theorem subsingleton_homotopyGroup_filtrationConnectedCover_of_cwComplex {n r k : ℕ} (hk : k ≤ n)
    (hr : k + 2 ≤ (r + 1) * c) (z : FiltrationConnectedCover u hu n r) :
    Subsingleton (π_ k (FiltrationConnectedCover u hu n r) z) :=
  subsingleton_homotopyGroup_filtrationConnectedCover
    (isNConnected_filtrationJamesMap_add_one u hu hc hr) hk z

/-- **The connected covers of the stages approximate `Ω(ΣW⟨n + 1⟩)`**: the map
`J_r W⟨n⟩ → Ω(ΣW⟨n + 1⟩)` is `((r + 1) c - 1)`-connected, for every `n` and `r`. -/
theorem isNConnected_filtrationConnectedCoverJamesMap_of_cwComplex (n r : ℕ) :
    (filtrationConnectedCoverJamesMap u hu n r).IsNConnected ((r + 1) * c - 1) := by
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
      (filtrationConnectedCoverJamesMap u hu n r z)).1 this
    exact Function.surjective_to_subsingleton _
  · exact isNConnected_filtrationConnectedCoverJamesMap
      (isNConnected_filtrationJamesMap_of_cwComplex u hu hc hc₁ r) n

/-- **The looped connected covers of the stages approximate `Ω²(ΣW⟨n + 1⟩)`**: the loop map
`Ω(J_r W⟨n⟩) → Ω²(ΣW⟨n + 1⟩)` is `((r + 1) c - 2)`-connected as soon as `(r + 1) c ≥ 2`. -/
theorem isNConnected_loopMap_filtrationConnectedCoverJamesMap_of_cwComplex (n : ℕ) {r : ℕ}
    (hr : 2 ≤ (r + 1) * c) :
    ((filtrationConnectedCoverJamesMap u hu n r).loopMap
      (filtrationConnectedCoverJamesMap_filtrationConnectedCoverBasepoint u hu n r)).IsNConnected
        ((r + 1) * c - 2) := by
  have h := isNConnected_filtrationConnectedCoverJamesMap_of_cwComplex u hu hc n r
  rw [show (r + 1) * c - 1 = (r + 1) * c - 2 + 1 by omega] at h
  exact h.loopMap _

end CWComplex

/-! ### The homotopy groups above dimension `n` -/

/-- **The space `J_r W⟨n⟩` has the homotopy groups of `J_r W` above dimension `n`**: the projection
`J_r W⟨n⟩ → J_r W` induces a bijection on `π_k` for every `k > n`, at every point. Here `W` is any
Hausdorff space, for instance a Hausdorff CW complex. -/
theorem bijective_homotopyGroupMap_filtrationConnectedCoverProj {W : Type u} [TopologicalSpace W]
    [T2Space W] {w₀ : W} (u : C(W, ℝ≥0)) (hu : ∀ w, u w = 0 ↔ w = w₀) {n r k : ℕ} (hk : n < k)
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

variable {ι : Type u} [Fintype ι] {d : ℕ} (h : Fintype.card ι = d + 1)
  (u : C(sphere (0 : EuclideanSpace ℝ ι) 1, ℝ≥0)) (hu : ∀ w, u w = 0 ↔ w = spherePolePoint h)

/-- **The homotopy groups of `J_r Sᵈ → Ω P`**, for the Postnikov section `P` of `ΣSᵈ` which keeps
the homotopy groups up to dimension `n + 1`: the map is an isomorphism on `π_k` for `k ≤ n` with
`k + 2 ≤ (r + 1) d`. For `n = d ≥ 1`, where `Ω P` is a `K(ℤ, d)`, these are all `k ≤ d` if `r ≥ 2`,
or if `r = 1` and `d ≥ 2`. -/
theorem bijective_homotopyGroupMap_filtrationPostnikovMap_sphere {n r k : ℕ} (hk : k ≤ n)
    (hr : k + 2 ≤ (r + 1) * d) :
    Function.Bijective (HomotopyGroup.map (N := Fin k) (filtrationPostnikovMap u hu n r)
      (filtrationPostnikovMap_one u hu n r)) := by
  let _ := sphereSpaceCWComplex h
  exact bijective_homotopyGroupMap_filtrationPostnikovMap_of_cwComplex u hu
    (fun _ _ ↦ le_of_spherePolePoint_notMem_openCell h) hk hr

/-- **The homotopy group `π_k(J_r Sᵈ⟨n⟩)` is trivial** for `k ≤ n` with `k + 2 ≤ (r + 1) d`. For
`n = d = 2` and `r ≥ 1` these are all `k ≤ 2`, so the homotopy fibre `J_r S²⟨2⟩` of
`J_r S² → K(ℤ, 2)` is `2`-connected. -/
theorem subsingleton_homotopyGroup_filtrationConnectedCover_sphere {n r k : ℕ} (hk : k ≤ n)
    (hr : k + 2 ≤ (r + 1) * d) (z : FiltrationConnectedCover u hu n r) :
    Subsingleton (π_ k (FiltrationConnectedCover u hu n r) z) := by
  let _ := sphereSpaceCWComplex h
  exact subsingleton_homotopyGroup_filtrationConnectedCover_of_cwComplex u hu
    (fun _ _ ↦ le_of_spherePolePoint_notMem_openCell h) hk hr z

/-- The map `J_r Sᵈ⟨n⟩ → Ω(ΣSᵈ⟨n + 1⟩)` is `((r + 1) d - 1)`-connected. For `S²` it is
`(2 r + 1)`-connected. -/
theorem isNConnected_filtrationConnectedCoverJamesMap_sphere (n r : ℕ) :
    (filtrationConnectedCoverJamesMap u hu n r).IsNConnected ((r + 1) * d - 1) := by
  let _ := sphereSpaceCWComplex h
  exact isNConnected_filtrationConnectedCoverJamesMap_of_cwComplex u hu
    (fun _ _ ↦ le_of_spherePolePoint_notMem_openCell h) n r

/-- For `(r + 1) d ≥ 2` the loop map `Ω(J_r Sᵈ⟨n⟩) → Ω²(ΣSᵈ⟨n + 1⟩)` is
`((r + 1) d - 2)`-connected. For `S²` it is `2 r`-connected. -/
theorem isNConnected_loopMap_filtrationConnectedCoverJamesMap_sphere (n : ℕ) {r : ℕ}
    (hr : 2 ≤ (r + 1) * d) :
    ((filtrationConnectedCoverJamesMap u hu n r).loopMap
      (filtrationConnectedCoverJamesMap_filtrationConnectedCoverBasepoint u hu n r)).IsNConnected
        ((r + 1) * d - 2) := by
  let _ := sphereSpaceCWComplex h
  exact isNConnected_loopMap_filtrationConnectedCoverJamesMap_of_cwComplex u hu
    (fun _ _ ↦ le_of_spherePolePoint_notMem_openCell h) n hr

end Sphere

end TauCeti.JamesReducedProduct
