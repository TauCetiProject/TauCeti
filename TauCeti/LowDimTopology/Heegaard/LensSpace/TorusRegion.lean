/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.LensSpace.Diagram
public import TauCeti.LowDimTopology.Heegaard.StraightDiagram
public import TauCeti.Topology.ConnectedComponents
import Mathlib.Analysis.Convex.PathConnected
import TauCeti.Topology.Homeomorph.SetCongr
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus
import TauCeti.Topology.Maps.IsOpenMap
import Mathlib.Tactic.FinCases

/-!
# The regions of the straight lens space diagram

Fix `p ≥ 1` and an integer `m`. On the torus `T² = ℝ² / ℤ²` the straight circles `α` of direction
`(1, 0)` and `β` of direction `(m, p)` form the genus-one Heegaard diagram of the lens space
`L(p, m)` of `TauCeti.LowDimTopology.Heegaard.StraightDiagram`, whose generators were compared with
those of the incidence data `TauCeti.HeegaardRegionSystem.lensSpace` in
`TauCeti.LowDimTopology.Heegaard.LensSpace.StraightDiagram`. This file compares their regions.

**The equations of the curves.** A point `[v]` of the torus, `v ∈ ℝ²`, lies on `α` exactly when
`v₁ ∈ ℤ`, and, for `m` coprime to `p`, on `β` exactly when `p v₀ - m v₁ ∈ ℤ`
(`TauCeti.coe_mem_straightCircle_iff`). So the complement of `α ∪ β` is cut by the two families of
lines `v₁ ∈ ℤ` and `p v₀ - m v₁ ∈ ℤ` into the open parallelograms
`0 < v₁ < 1`, `k < p v₀ - m v₁ < k + 1`, of which those with `k` differing by a multiple of `p`
are translates of each other by integer vectors.

**The regions.** For `k ∈ ℤ/p`, `TauCeti.lensSpaceTorusRegion p m k` is the image of such a
parallelogram. These `p` sets are open (`TauCeti.isOpen_lensSpaceTorusRegion`), connected
(`TauCeti.isConnected_lensSpaceTorusRegion`) and pairwise disjoint
(`TauCeti.pairwise_disjoint_lensSpaceTorusRegion`), and for `m` coprime to `p` they cover the
complement of `α ∪ β` exactly (`TauCeti.iUnion_lensSpaceTorusRegion`). So they are its connected
components (`TauCeti.connectedComponentIn_eq_lensSpaceTorusRegion`), and `k ↦ R_k` is a bijection
from `ℤ/p` onto the components (`TauCeti.lensSpaceTorusRegionEquiv`).

**The regions are discs.** The affine map `(a, b) ↦ ((a + k + m b) / p, b)` sends the open unit
square onto the parallelogram of `R_k`, and the quotient map `ℝ² → T²` is injective on that
parallelogram. So `R_k` is homeomorphic to the open unit square
(`TauCeti.lensSpaceTorusRegionHomeomorph`): every region of the straight lens space diagram is an
open disc. This is the topology behind the Euler characteristic one assigned to every region of
`lensSpace p q r` in `TauCeti.HeegaardRegionSystem.isNice_lensSpace`.

**Incidences.** The region system `lensSpace p q r`, for the unit `q = [m]` of `ℤ/p`, has the
regions `ℤ/p`, and records to which side of each arc of `α` and `β` each region lies. These labels
are those of the torus: the points just to the left of the arc of `α` from `x_j = [(j / p, 0)]` to
`x_{j+1}`, pushed off it in the direction `(0, 1)`, lie in `R_{alphaLeft j}`, and those pushed off
in the direction `(0, -1)` in `R_{alphaRight j}`
(`TauCeti.HeegaardRegionSystem.eventually_mem_lensSpaceTorusRegion_alphaLeft`,
`TauCeti.HeegaardRegionSystem.eventually_mem_lensSpaceTorusRegion_alphaRight`); likewise for the
arc of `β` from `x_j` to `x_{j+q}`, pushed off in the directions `±(-p, m)`
(`TauCeti.HeegaardRegionSystem.eventually_mem_lensSpaceTorusRegion_betaLeft`,
`TauCeti.HeegaardRegionSystem.eventually_mem_lensSpaceTorusRegion_betaRight`). The left normal of a
direction `u` is its rotation `(-u₁, u₀)` by a quarter turn, for the standard orientation of the
torus. Points of the arcs are written as in
`TauCeti.lensSpaceTorusPoint_add_straightCircleHom_one_zero_notMem` and
`TauCeti.lensSpaceTorusPoint_add_straightCircleHom_notMem`. A basepoint of the torus diagram off
`α ∪ β` lies in exactly one region `R_r`, and `r` is then the basepoint region of the region
system `lensSpace p q r`.

## Main definitions

* `TauCeti.lensSpaceTorusRegion`: the region `R_k` of the straight lens space diagram.
* `TauCeti.lensSpaceTorusRegionEquiv`: `ℤ/p` is the set of connected components of the complement
  of `α ∪ β`.
* `TauCeti.lensSpaceTorusRegionHomeomorph`: each region is homeomorphic to the open unit square.

## Main results

* `TauCeti.iUnion_lensSpaceTorusRegion`, `TauCeti.pairwise_disjoint_lensSpaceTorusRegion`: the
  regions partition the complement of `α ∪ β`.
* `TauCeti.connectedComponentIn_eq_lensSpaceTorusRegion`: the regions are the connected components
  of the complement of `α ∪ β`.
* `TauCeti.HeegaardRegionSystem.eventually_mem_lensSpaceTorusRegion_alphaLeft` and its three
  companions: the regions of `lensSpace p q r` to either side of its arcs are those of the torus.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. **159** (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §2.1 (pointed Heegaard diagrams and
  their regions) and §3.1 (the genus-one diagrams of lens spaces).
-/

public section

noncomputable section

open Filter Function Set Topology

namespace TauCeti

variable (p : ℕ) (m : ℤ)

/-- The open parallelogram `0 < v₁ < 1`, `k < p v₀ - m v₁ < k + 1` of `ℝ²`. -/
private def lensSpaceParallelogram (k : ℤ) : Set (Fin 2 → ℝ) :=
  (fun v ↦ v 1) ⁻¹' Ioo 0 1 ∩ (fun v ↦ p * v 0 - m * v 1) ⁻¹' Ioo (k : ℝ) (k + 1)

/-- **The regions of the straight lens space diagram.** For `k ∈ ℤ/p`, the image `R_k` in the
torus `T² = ℝ² / ℤ²` of the open parallelogram `0 < v₁ < 1`, `k < p v₀ - m v₁ < k + 1`, with `k`
read as its representative in `[0, p)`. For `m` coprime to `p` these are the connected components
of the complement of the straight circles `α` of direction `(1, 0)` and `β` of direction `(m, p)`
(`TauCeti.connectedComponentIn_eq_lensSpaceTorusRegion`). -/
def lensSpaceTorusRegion (k : ZMod p) : Set (UnitAddTorus (Fin 2)) :=
  (fun v : Fin 2 → ℝ ↦ fun i ↦ (v i : UnitAddCircle)) ''
    lensSpaceParallelogram p m (k.val : ℤ)

variable {p m}

/-- A point lies in the region `R_k` exactly when it has a lift `v ∈ ℝ²` with `0 < v₁ < 1` and
`k < p v₀ - m v₁ < k + 1`, for the representative of `k` in `[0, p)`. -/
theorem mem_lensSpaceTorusRegion_iff {k : ZMod p} {x : UnitAddTorus (Fin 2)} :
    x ∈ lensSpaceTorusRegion p m k ↔
      ∃ v : Fin 2 → ℝ, (fun i ↦ (v i : UnitAddCircle)) = x ∧ 0 < v 1 ∧ v 1 < 1 ∧
        (k.val : ℝ) < p * v 0 - m * v 1 ∧ p * v 0 - m * v 1 < k.val + 1 := by
  simp only [lensSpaceTorusRegion, lensSpaceParallelogram, mem_image, mem_inter_iff, mem_preimage,
    mem_Ioo, Int.cast_natCast]
  exact exists_congr fun v ↦ by tauto

/-- **A criterion for membership in `R_k`.** The image of a point `v ∈ ℝ²` with `0 < v₁ < 1` and
`n < p v₀ - m v₁ < n + 1` for an integer `n` lies in the region `R_k` of the class `k = [n]`: any
representative of `k` will do, since the parallelograms of `n` and `n + p` differ by the
translation by `(1, 0)`. -/
theorem coe_mem_lensSpaceTorusRegion [NeZero p] {v : Fin 2 → ℝ} {n : ℤ} (h₀ : 0 < v 1)
    (h₁ : v 1 < 1) (hn₀ : (n : ℝ) < p * v 0 - m * v 1) (hn₁ : p * v 0 - m * v 1 < n + 1) :
    (fun i ↦ (v i : UnitAddCircle)) ∈ lensSpaceTorusRegion p m (n : ZMod p) := by
  -- `n = [n] + p (n / p)` with `[n] = n % p` the representative in `[0, p)`; translate `v` by
  -- `(-(n / p), 0)`.
  have hval : (((n : ZMod p).val : ℤ) : ℝ) = n - p * (n / p : ℤ) := by
    rw [ZMod.val_intCast, Int.emod_def]
    push_cast
    ring
  refine mem_lensSpaceTorusRegion_iff.2 ⟨v - fun i ↦ ((![n / p, 0] i : ℤ) : ℝ), ?_, ?_⟩
  · exact (UnitAddTorus.coe_eq_coe_iff.2
      ⟨fun i ↦ -(![n / p, 0] i), by ext i; simp [sub_eq_add_neg]⟩).symm
  · simp only [Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_zero, sub_zero]
    rw [Int.cast_natCast] at hval
    exact ⟨h₀, h₁, by rw [hval]; linarith, by rw [hval]; linarith⟩

/-- Each region `R_k` is nonempty. -/
theorem lensSpaceTorusRegion_nonempty [NeZero p] (k : ZMod p) :
    (lensSpaceTorusRegion p m k).Nonempty := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne p)
  have h := coe_mem_lensSpaceTorusRegion (p := p) (m := m)
    (v := ![(k.val + (1 + m) / 2) / p, 1 / 2]) (n := k.val) (by norm_num) (by norm_num)
    (by simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_natCast]
        field_simp
        linarith)
    (by simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_natCast]
        field_simp
        linarith)
  rw [Int.cast_natCast, ZMod.natCast_zmod_val] at h
  exact ⟨_, h⟩

/-- The parallelograms are open. -/
private theorem isOpen_lensSpaceParallelogram (n : ℤ) : IsOpen (lensSpaceParallelogram p m n) := by
  have h₁ : Continuous fun v : Fin 2 → ℝ ↦ v 1 := continuous_apply 1
  have h₂ : Continuous fun v : Fin 2 → ℝ ↦ (p : ℝ) * v 0 - m * v 1 :=
    (continuous_const.mul (continuous_apply 0)).sub (continuous_const.mul h₁)
  exact (isOpen_Ioo.preimage h₁).inter (isOpen_Ioo.preimage h₂)

/-- The regions are open: each is the image of an open parallelogram under the open quotient map
`ℝ² → T²`. -/
theorem isOpen_lensSpaceTorusRegion (k : ZMod p) : IsOpen (lensSpaceTorusRegion p m k) :=
  UnitAddTorus.isOpenQuotientMap_coe.isOpenMap _ (isOpen_lensSpaceParallelogram _)

/-- The open parallelograms are convex. -/
private theorem convex_lensSpaceParallelogram (n : ℤ) :
    Convex ℝ (lensSpaceParallelogram p m n) := by
  intro v ⟨hv₁, hv₂⟩ w ⟨hw₁, hw₂⟩ a b ha hb hab
  refine ⟨by simpa using convex_Ioo (0 : ℝ) 1 hv₁ hw₁ ha hb hab, ?_⟩
  have h := convex_Ioo (n : ℝ) (n + 1) hv₂ hw₂ ha hb hab
  simp only [mem_preimage, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h ⊢
  convert h using 1
  ring

/-- The regions are connected: each is the image of a convex parallelogram. -/
theorem isConnected_lensSpaceTorusRegion [NeZero p] (k : ZMod p) :
    IsConnected (lensSpaceTorusRegion p m k) :=
  ⟨lensSpaceTorusRegion_nonempty k, (convex_lensSpaceParallelogram _).isPreconnected.image _
    UnitAddTorus.isOpenQuotientMap_coe.continuous.continuousOn⟩

/-- No integer lies strictly between two consecutive integers. -/
private theorem false_of_intCast_mem_Ioo {a b : ℤ} (h₀ : (b : ℝ) < a) (h₁ : (a : ℝ) < b + 1) :
    False := by
  have h₀' : b < a := by exact_mod_cast h₀
  have h₁' : a < b + 1 := by exact_mod_cast h₁
  omega

/-- An integer strictly between `-1` and `1` is `0`. -/
private theorem eq_zero_of_intCast_mem_Ioo {a : ℤ} (h₀ : (-1 : ℝ) < a) (h₁ : (a : ℝ) < 1) :
    a = 0 := by
  have h₀' : (-1 : ℤ) < a := by exact_mod_cast h₀
  have h₁' : a < 1 := by exact_mod_cast h₁
  omega

/-- **The regions are pairwise disjoint.** Two lifts of a common point differ by an integer
vector `(n₀, n₁)`; the conditions `0 < v₁ < 1` force `n₁ = 0`, and then `p v₀ - m v₁` moves by
`p n₀`, which keeps it between consecutive integers of the same class only for `n₀ = 0`. -/
theorem pairwise_disjoint_lensSpaceTorusRegion [NeZero p] :
    Pairwise (Disjoint on (lensSpaceTorusRegion p m)) := by
  intro j k hjk
  refine Set.disjoint_left.2 fun x hj hk ↦ hjk ?_
  obtain ⟨v, rfl, hv₀, hv₁, hv₂, hv₃⟩ := mem_lensSpaceTorusRegion_iff.1 hj
  obtain ⟨w, hw, hw₀, hw₁, hw₂, hw₃⟩ := mem_lensSpaceTorusRegion_iff.1 hk
  obtain ⟨n, rfl⟩ := UnitAddTorus.coe_eq_coe_iff.1 hw.symm
  simp only [Pi.add_apply] at hw₀ hw₁ hw₂ hw₃
  have hn₁ : n 1 = 0 := eq_zero_of_intCast_mem_Ioo (by linarith) (by linarith)
  rw [hn₁, Int.cast_zero, add_zero] at hw₂ hw₃
  -- Now `k.val - j.val - p n₀` is an integer strictly between `-1` and `1`, so it is `0`, and
  -- `k.val - j.val` is a multiple of `p` strictly between `-p` and `p`.
  have hd : (k.val : ℤ) - j.val - p * n 0 = 0 :=
    eq_zero_of_intCast_mem_Ioo (by push_cast; linarith) (by push_cast; linarith)
  have hj' : (j.val : ℤ) < p := by exact_mod_cast ZMod.val_lt j
  have hk' : (k.val : ℤ) < p := by exact_mod_cast ZMod.val_lt k
  have hjk' : (k.val : ℤ) - j.val = 0 :=
    Int.eq_zero_of_abs_lt_dvd (m := p) ⟨n 0, by linarith⟩ (abs_lt.2 ⟨by omega, by omega⟩)
  exact ZMod.val_injective p (by omega)

/-- A point `[v]` of the torus lies on `α`, the straight circle of direction `(1, 0)`, exactly when
`v₁` is an integer. -/
private theorem coe_mem_straightCircle_one_zero_iff' (v : Fin 2 → ℝ) :
    (fun i ↦ (v i : UnitAddCircle)) ∈ range (straightCircleHom UnitAddCircle ![1, 0]) ↔
      ∃ n : ℤ, (n : ℝ) = v 1 := by
  rw [← AddMonoidHom.coe_range, SetLike.mem_coe,
    coe_mem_straightCircle_iff (by simp [isCoprime_one_left])]
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero, zero_smul, one_smul, zero_sub,
    zsmul_eq_mul, mul_one]
  exact ⟨fun ⟨n, hn⟩ ↦ ⟨-n, by rw [Int.cast_neg, hn, neg_neg]⟩,
    fun ⟨n, hn⟩ ↦ ⟨-n, by rw [Int.cast_neg, hn]⟩⟩

/-- For `m` coprime to `p`, a point `[v]` of the torus lies on `β`, the straight circle of
direction `(m, p)`, exactly when `p v₀ - m v₁` is an integer. -/
private theorem coe_mem_straightCircle_iff' (hm : IsCoprime m p) (v : Fin 2 → ℝ) :
    (fun i ↦ (v i : UnitAddCircle)) ∈ range (straightCircleHom UnitAddCircle ![m, (p : ℤ)]) ↔
      ∃ n : ℤ, (n : ℝ) = p * v 0 - m * v 1 := by
  rw [← AddMonoidHom.coe_range, SetLike.mem_coe, coe_mem_straightCircle_iff (by simpa using hm)]
  simp [zsmul_eq_mul]

/-- **The regions cover the complement of `α ∪ β`.** For `m` coprime to `p`, the union of the
regions `R_k` is the complement of the union of the straight circles `α` of direction `(1, 0)` and
`β` of direction `(m, p)`. -/
theorem iUnion_lensSpaceTorusRegion [NeZero p] (hm : IsCoprime m p) :
    ⋃ k, lensSpaceTorusRegion p m k =
      (range (straightCircleHom UnitAddCircle ![1, 0]) ∪
        range (straightCircleHom UnitAddCircle ![m, (p : ℤ)]))ᶜ := by
  ext x
  simp only [mem_iUnion, mem_compl_iff, mem_union, not_or]
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun ⟨hα, hβ⟩ ↦ ?_⟩
  · obtain ⟨v, rfl, hv₀, hv₁, hv₂, hv₃⟩ := mem_lensSpaceTorusRegion_iff.1 hk
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · obtain ⟨n, hn⟩ := (coe_mem_straightCircle_one_zero_iff' v).1 h
      exact false_of_intCast_mem_Ioo (b := 0) (by rw [hn, Int.cast_zero]; exact hv₀)
        (by rw [hn, Int.cast_zero, zero_add]; exact hv₁)
    · obtain ⟨n, hn⟩ := (coe_mem_straightCircle_iff' hm v).1 h
      exact false_of_intCast_mem_Ioo (b := k.val) (by rw [hn, Int.cast_natCast]; exact hv₂)
        (by rw [hn, Int.cast_natCast]; exact hv₃)
  · -- Lift `x` to `v` with `0 ≤ v₁ < 1`; then `v₁ ≠ 0` and `p v₀ - m v₁ ∉ ℤ`.
    obtain ⟨v, rfl⟩ := UnitAddTorus.surjective_coe x
    beta_reduce at hα hβ ⊢
    set w : Fin 2 → ℝ := ![v 0, Int.fract (v 1)]
    have hw : (fun i ↦ (w i : UnitAddCircle)) = fun i ↦ (v i : UnitAddCircle) :=
      UnitAddTorus.coe_eq_coe_iff.2 ⟨![0, ⌊v 1⌋], by
        ext i
        fin_cases i
        · simp [w]
        · simp [w, Int.fract_add_floor]⟩
    rw [← hw] at hα hβ ⊢
    have hw₀ : 0 < w 1 := (Int.fract_nonneg (v 1)).lt_of_ne' fun h ↦
      hα ((coe_mem_straightCircle_one_zero_iff' w).2 ⟨0, by simp [w, h]⟩)
    have hw₁ : w 1 < 1 := Int.fract_lt_one (v 1)
    have hne : (⌊(p : ℝ) * w 0 - m * w 1⌋ : ℝ) ≠ p * w 0 - m * w 1 := fun h ↦
      hβ ((coe_mem_straightCircle_iff' hm w).2 ⟨_, h⟩)
    exact ⟨_, coe_mem_lensSpaceTorusRegion hw₀ hw₁ ((Int.floor_le _).lt_of_ne hne)
      (Int.lt_floor_add_one _)⟩

/-- **The regions are the connected components of the complement of `α ∪ β`.** For `m` coprime to
`p` and `x` in the region `R_k`, the connected component of `x` in the complement of the straight
circles `α` of direction `(1, 0)` and `β` of direction `(m, p)` is `R_k`. -/
theorem connectedComponentIn_eq_lensSpaceTorusRegion [NeZero p] (hm : IsCoprime m p) {k : ZMod p}
    {x : UnitAddTorus (Fin 2)} (hx : x ∈ lensSpaceTorusRegion p m k) :
    connectedComponentIn (range (straightCircleHom UnitAddCircle ![1, 0]) ∪
        range (straightCircleHom UnitAddCircle ![m, (p : ℤ)]))ᶜ x = lensSpaceTorusRegion p m k := by
  rw [← iUnion_lensSpaceTorusRegion hm]
  exact (isConnected_lensSpaceTorusRegion k).isPreconnected.connectedComponentIn_iUnion_eq
    isOpen_lensSpaceTorusRegion pairwise_disjoint_lensSpaceTorusRegion hx

/-- **The regions are the connected components.** For `m` coprime to `p`, `k ↦ R_k` is a bijection
from `ℤ/p` onto the connected components of the complement of the straight circles `α` of
direction `(1, 0)` and `β` of direction `(m, p)`: the component of `k` has the carrier `R_k`
(`TauCeti.carrierIn_lensSpaceTorusRegionEquiv`), and the component of a point of `R_k` is that of
`k` (`TauCeti.lensSpaceTorusRegionEquiv_symm_mk`). -/
def lensSpaceTorusRegionEquiv [NeZero p] (hm : IsCoprime m p) :
    ZMod p ≃ ConnectedComponents
      ↥(range (straightCircleHom UnitAddCircle ![1, 0]) ∪
        range (straightCircleHom UnitAddCircle ![m, (p : ℤ)]))ᶜ :=
  (ConnectedComponents.equivOfIsOpenOfIsConnected isOpen_lensSpaceTorusRegion
    pairwise_disjoint_lensSpaceTorusRegion (iUnion_lensSpaceTorusRegion hm)
    isConnected_lensSpaceTorusRegion).symm

/-- The connected component of the complement of `α ∪ β` corresponding to `k ∈ ℤ/p` is the region
`R_k`. -/
@[simp]
theorem carrierIn_lensSpaceTorusRegionEquiv [NeZero p] (hm : IsCoprime m p) (k : ZMod p) :
    (lensSpaceTorusRegionEquiv hm k).carrierIn = lensSpaceTorusRegion p m k :=
  ConnectedComponents.carrierIn_equivOfIsOpenOfIsConnected_symm_apply _ _ _ _ k

/-- A point of the region `R_k` lies in the connected component of the complement of `α ∪ β`
corresponding to `k ∈ ℤ/p`. -/
theorem lensSpaceTorusRegionEquiv_symm_mk [NeZero p] (hm : IsCoprime m p) {k : ZMod p}
    (x : ↥(range (straightCircleHom UnitAddCircle ![1, 0]) ∪
        range (straightCircleHom UnitAddCircle ![m, (p : ℤ)]))ᶜ)
    (hx : (x : UnitAddTorus (Fin 2)) ∈ lensSpaceTorusRegion p m k) :
    (lensSpaceTorusRegionEquiv hm).symm (.mk x) = k :=
  ConnectedComponents.equivOfIsOpenOfIsConnected_mk _ _ _ _ x hx

/-! ### The regions are discs -/

/-- The affine homeomorphism `(a, b) ↦ ((a + n + m b) / p, b)` of `ℝ²`, which maps the open unit
square onto the parallelogram `0 < v₁ < 1`, `n < p v₀ - m v₁ < n + 1`. -/
private def lensSpaceSquareHomeomorph [NeZero p] (n : ℤ) : ℝ × ℝ ≃ₜ (Fin 2 → ℝ) :=
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne p)
  ({ toFun q := ((q.1 + n + m * q.2) / p, q.2)
     invFun v := (p * v.1 - m * v.2 - n, v.2)
     left_inv q := by
       ext
       · simp only
         field_simp
         ring
       · rfl
     right_inv v := by
       ext
       · simp only
         field_simp
         ring
       · rfl
     continuous_toFun := by fun_prop
     continuous_invFun := by fun_prop } : ℝ × ℝ ≃ₜ ℝ × ℝ).trans Homeomorph.finTwoArrow.symm

/-- The affine homeomorphism in coordinates. -/
private theorem lensSpaceSquareHomeomorph_apply [NeZero p] (n : ℤ) (q : ℝ × ℝ) :
    lensSpaceSquareHomeomorph (p := p) (m := m) n q = ![(q.1 + n + m * q.2) / p, q.2] := by
  ext i
  fin_cases i <;> simp [lensSpaceSquareHomeomorph, Homeomorph.finTwoArrow_symm_apply]

/-- The affine homeomorphism maps the open unit square onto the parallelogram. -/
private theorem image_lensSpaceSquareHomeomorph [NeZero p] (n : ℤ) :
    lensSpaceSquareHomeomorph (p := p) (m := m) n '' Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 =
      lensSpaceParallelogram p m n := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne p)
  ext v
  rw [Homeomorph.image_eq_preimage_symm]
  have hv : (lensSpaceSquareHomeomorph (p := p) (m := m) n).symm v =
      (p * v 0 - m * v 1 - n, v 1) := by
    rw [Homeomorph.symm_apply_eq, lensSpaceSquareHomeomorph_apply]
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      field_simp
      ring
    · simp
  simp only [mem_preimage, hv, mem_prod, mem_Ioo, lensSpaceParallelogram, mem_inter_iff]
  constructor
  · rintro ⟨⟨h₀, h₁⟩, h₂, h₃⟩
    exact ⟨⟨h₂, h₃⟩, by linarith, by linarith⟩
  · rintro ⟨⟨h₂, h₃⟩, h₀, h₁⟩
    exact ⟨⟨by linarith, by linarith⟩, h₂, h₃⟩

/-- The quotient map `ℝ² → T²` is injective on each open parallelogram: two lifts of a common
point differ by an integer vector `(n₀, n₁)`, the conditions `0 < v₁ < 1` force `n₁ = 0`, and then
`p v₀ - m v₁` moves by `p n₀`, which stays between the same consecutive integers only for
`n₀ = 0`. -/
private theorem injOn_coe_lensSpaceParallelogram [NeZero p] (n : ℤ) :
    InjOn (fun v : Fin 2 → ℝ ↦ fun i ↦ (v i : UnitAddCircle)) (lensSpaceParallelogram p m n) := by
  rintro v ⟨hv₁, hv₂⟩ w ⟨hw₁, hw₂⟩ h
  obtain ⟨k, rfl⟩ := UnitAddTorus.coe_eq_coe_iff.1 h
  simp only [mem_preimage, mem_Ioo, Pi.add_apply] at hv₁ hv₂ hw₁ hw₂
  have hk₁ : k 1 = 0 := eq_zero_of_intCast_mem_Ioo (by linarith) (by linarith)
  rw [hk₁, Int.cast_zero, add_zero] at hw₂
  have hk₀ : (p : ℤ) * k 0 = 0 :=
    eq_zero_of_intCast_mem_Ioo (by push_cast; linarith) (by push_cast; linarith)
  have hk₀' : k 0 = 0 := (mul_eq_zero.1 hk₀).resolve_left (by exact_mod_cast NeZero.ne p)
  ext i
  fin_cases i <;> simp [hk₀', hk₁]

/-- The region `R_k` is the image of its parallelogram in the torus. -/
private theorem lensSpaceTorusRegion_eq_image (k : ZMod p) :
    lensSpaceTorusRegion p m k =
      (fun v : Fin 2 → ℝ ↦ fun i ↦ (v i : UnitAddCircle)) '' lensSpaceParallelogram p m k.val :=
  rfl

variable (m) in
/-- **The regions of the straight lens space diagram are discs.** For `p ≥ 1`, each region `R_k`
is homeomorphic to the open unit square. The inverse sends `(a, b)` to the image of
`((a + k + m b) / p, b)`, for the representative of `k` in `[0, p)`
(`TauCeti.coe_lensSpaceTorusRegionHomeomorph_symm_apply`): the parallelogram of `R_k` is the
image of the square under this affine map, and the quotient map to the torus is injective on it.
The hypothesis `[NeZero p]` is needed: for `p = 0` the parallelogram, when nonempty, is invariant
under integer translation in the first coordinate, so the quotient map is not injective on it. -/
noncomputable def lensSpaceTorusRegionHomeomorph [NeZero p] (k : ZMod p) :
    lensSpaceTorusRegion p m k ≃ₜ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 :=
  ((((lensSpaceSquareHomeomorph (p := p) (m := m) k.val).image _).trans
    (Homeomorph.setCongr (image_lensSpaceSquareHomeomorph _))).trans
      ((UnitAddTorus.isOpenQuotientMap_coe.isOpenMap.homeomorphImage
        UnitAddTorus.isOpenQuotientMap_coe.continuous.continuousOn
        (isOpen_lensSpaceParallelogram _) (injOn_coe_lensSpaceParallelogram _)).trans
        (Homeomorph.setCongr (lensSpaceTorusRegion_eq_image k).symm))).symm

/-- The inverse of the homeomorphism of `R_k` with the open unit square sends `(a, b)` to the image
of `((a + k + m b) / p, b)` in the torus, for the representative of `k` in `[0, p)`. -/
@[simp]
theorem coe_lensSpaceTorusRegionHomeomorph_symm_apply [NeZero p] (k : ZMod p)
    (q : Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) :
    ((lensSpaceTorusRegionHomeomorph m k).symm q : UnitAddTorus (Fin 2)) =
      ![(((((q : ℝ × ℝ).1 + k.val + m * (q : ℝ × ℝ).2) / p : ℝ)) : UnitAddCircle),
        ((q : ℝ × ℝ).2 : UnitAddCircle)] := by
  simp only [lensSpaceTorusRegionHomeomorph, Homeomorph.symm_symm, Homeomorph.trans_apply,
    Homeomorph.setCongr_apply, IsOpenMap.coe_homeomorphImage_apply, Homeomorph.image_apply_coe,
    lensSpaceSquareHomeomorph_apply]
  ext i
  fin_cases i <;> simp

/-! ### The regions to either side of the arcs -/

namespace HeegaardRegionSystem

variable {p : ℕ} [NeZero p] {q : (ZMod p)ˣ} {r : ZMod p} {m : ℤ}

/-- An affine function of `ε` with value at `0` in an open interval stays in it near `0`. -/
private theorem eventually_lt_add_mul_and_lt {a b lo hi : ℝ} (h₀ : lo < a) (h₁ : a < hi) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), lo < a + b * ε ∧ a + b * ε < hi :=
  ((continuous_const.add (continuous_const.mul continuous_id)).tendsto (0 : ℝ)).eventually
    (Ioo_mem_nhds (by simpa using h₀) (by simpa using h₁))

/-- The point reached from `x_j` by moving `s` along the straight circle of direction `u` and then
`ε` along that of direction `w` is the image of `(j / p + u₀ s + w₀ ε, u₁ s + w₁ ε)`. -/
private theorem lensSpaceTorusPoint_add_add_eq (j : ZMod p) (u w : Fin 2 → ℤ) (s ε : ℝ) :
    lensSpaceTorusPoint p j + straightCircleHom UnitAddCircle u (s : UnitAddCircle) +
        straightCircleHom UnitAddCircle w (ε : UnitAddCircle) =
      fun i ↦ ((![(j.val : ℝ) / p, 0] i + u i * s + w i * ε : ℝ) : UnitAddCircle) := by
  ext i
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Pi.add_apply, straightCircleHom_apply,
      lensSpaceTorusPoint_apply_zero, lensSpaceTorusPoint_apply_one, ZMod.toAddCircle_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, ← AddCircle.coe_zsmul, zsmul_eq_mul,
      AddCircle.coe_add, AddCircle.coe_zero]

/-- The point reached from `x_j` by moving `s` along the straight circle of direction `u` and then
`ε` along that of direction `w` lies in the region `R_[n]` when its lift
`(j / p + u₀ s + w₀ ε, u₁ s + w₁ ε + t)`, for some integer `t`, lies in the parallelogram of `n`. -/
private theorem lensSpaceTorusPoint_add_add_mem (j : ZMod p) (u w : Fin 2 → ℤ) {s ε : ℝ} (t n : ℤ)
    (h₀ : 0 < u 1 * s + w 1 * ε + t) (h₁ : u 1 * s + w 1 * ε + t < 1)
    (h₂ : (n : ℝ) < j.val + p * (u 0 * s + w 0 * ε) - m * (u 1 * s + w 1 * ε + t))
    (h₃ : j.val + p * (u 0 * s + w 0 * ε) - m * (u 1 * s + w 1 * ε + t) < n + 1) :
    lensSpaceTorusPoint p j + straightCircleHom UnitAddCircle u (s : UnitAddCircle) +
        straightCircleHom UnitAddCircle w ((ε : ℝ) : UnitAddCircle) ∈
      lensSpaceTorusRegion p m (n : ZMod p) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne p)
  have hv : (fun i ↦ ((![(j.val : ℝ) / p, 0] i + u i * s + w i * ε : ℝ) : UnitAddCircle)) =
      fun i ↦ (((![(j.val : ℝ) / p, 0] i + u i * s + w i * ε) + ((![0, t] i : ℤ) : ℝ) : ℝ) :
        UnitAddCircle) :=
    UnitAddTorus.coe_eq_coe_iff.2 ⟨![0, t], rfl⟩
  rw [lensSpaceTorusPoint_add_add_eq, hv]
  refine coe_mem_lensSpaceTorusRegion ?_ ?_ ?_ ?_ <;>
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_zero, add_zero, zero_add]
  · linarith
  · linarith
  · convert h₂ using 1
    field_simp
    ring
  · convert h₃ using 1
    field_simp
    ring

/-- For `0 < s < 1 / p`, the point `p s` lies in the interval `(0, 1)`. -/
private theorem natCast_mul_mem_Ioo {s : ℝ} (hs₀ : 0 < s) (hs : s < (p : ℝ)⁻¹) :
    0 < (p : ℝ) * s ∧ (p : ℝ) * s < 1 := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (NeZero.pos p)
  exact ⟨mul_pos hp hs₀, (mul_lt_mul_of_pos_left hs hp).trans_eq (mul_inv_cancel₀ hp.ne')⟩

/-- Near `ε = 0`, the push-off of a point `x_j + s (1, 0)` of `α`, `0 < s < 1 / p`, by `ε (0, 1)`
has the lift coordinates `ε ∈ (-1, 1)` and `p s - m ε ∈ (0, 1)`. -/
private theorem eventually_alpha_pushoff_mem_Ioo {s : ℝ} (hs₀ : 0 < s) (hs : s < (p : ℝ)⁻¹) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), (-1 < ε ∧ ε < 1) ∧ 0 < p * s - m * ε ∧ p * s - m * ε < 1 := by
  obtain ⟨hps₀, hps₁⟩ := natCast_mul_mem_Ioo hs₀ hs
  filter_upwards [eventually_lt_add_mul_and_lt (b := 1) (neg_lt_zero.2 one_pos) one_pos,
    eventually_lt_add_mul_and_lt (b := -m) hps₀ hps₁] with ε h₁ h₂
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]

/-- The squared length `p² + m²` of the direction `(m, p)` of `β` is positive. -/
private theorem natCast_sq_add_sq_pos : (0 : ℝ) < p ^ 2 + m ^ 2 := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (NeZero.pos p)
  positivity

/-- Near `ε = 0`, the push-off of a point `x_j + s (m, p)` of `β`, `0 < s < 1 / p`, by
`ε (-p, m)` has the lift coordinates `p s + m ε ∈ (0, 1)`, and moves `p v₀ - m v₁` from `j` by
`-(p² + m²) ε ∈ (-1, 1)`. -/
private theorem eventually_beta_pushoff_mem_Ioo {s : ℝ} (hs₀ : 0 < s) (hs : s < (p : ℝ)⁻¹) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), (-1 < ((p : ℝ) ^ 2 + m ^ 2) * ε ∧ ((p : ℝ) ^ 2 + m ^ 2) * ε < 1) ∧
      0 < p * s + m * ε ∧ p * s + m * ε < 1 := by
  obtain ⟨hps₀, hps₁⟩ := natCast_mul_mem_Ioo hs₀ hs
  filter_upwards [eventually_lt_add_mul_and_lt (b := p ^ 2 + m ^ 2) (neg_lt_zero.2 one_pos) one_pos,
    eventually_lt_add_mul_and_lt (b := m) hps₀ hps₁] with ε h₁ h₂
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]

/-- **The region to the left of an arc of `α`.** The points pushed off the arc of `α` from `x_j` to
`x_{j+1}` by a small `ε > 0` in its left normal direction `(0, 1)` lie in the region `R_k` of the
torus for the region `k = alphaLeft j` of `lensSpace p q r`. -/
theorem eventually_mem_lensSpaceTorusRegion_alphaLeft (j : ZMod p) {s : ℝ} (hs₀ : 0 < s)
    (hs : s < (p : ℝ)⁻¹) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), lensSpaceTorusPoint p j +
        straightCircleHom UnitAddCircle ![1, 0] (s : UnitAddCircle) +
        straightCircleHom UnitAddCircle ![0, 1] ((ε : ℝ) : UnitAddCircle) ∈
      lensSpaceTorusRegion p m ((lensSpace p q r).alphaLeft j) := by
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (eventually_alpha_pushoff_mem_Ioo (m := m) hs₀ hs)]
    with ε (hε : 0 < ε) ⟨h₁, h₂⟩
  have h := lensSpaceTorusPoint_add_add_mem (m := m) j ![1, 0] ![0, 1] (s := s) (ε := ε) 0 j.val
    ?_ ?_ ?_ ?_
  · rw [lensSpace_alphaLeft]
    rwa [Int.cast_natCast, ZMod.natCast_zmod_val] at h
  all_goals
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_zero, Int.cast_one,
      Int.cast_natCast]
    linarith [h₁.2, h₂.1, h₂.2]

/-- **The region to the right of an arc of `α`.** For an integer `m` lifting `q`, the points of the
arc of `α` from `x_j` to `x_{j+1}` moved by `ε (0, 1)` for a small `ε < 0`, that is, pushed off in
its right normal direction `(0, -1)`, lie in the region `R_k` of the torus for the region
`k = alphaRight j` of `lensSpace p q r`. -/
theorem eventually_mem_lensSpaceTorusRegion_alphaRight (hm : (m : ZMod p) = q) (j : ZMod p) {s : ℝ}
    (hs₀ : 0 < s) (hs : s < (p : ℝ)⁻¹) :
    ∀ᶠ ε in 𝓝[<] (0 : ℝ), lensSpaceTorusPoint p j +
        straightCircleHom UnitAddCircle ![1, 0] (s : UnitAddCircle) +
        straightCircleHom UnitAddCircle ![0, 1] ((ε : ℝ) : UnitAddCircle) ∈
      lensSpaceTorusRegion p m ((lensSpace p q r).alphaRight j) := by
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (eventually_alpha_pushoff_mem_Ioo (m := m) hs₀ hs)]
    with ε (hε : ε < 0) ⟨h₁, h₂⟩
  -- The lift `(j / p + s, 1 + ε)` lies in the parallelogram of `j - m`.
  have h := lensSpaceTorusPoint_add_add_mem (m := m) j ![1, 0] ![0, 1] (s := s) (ε := ε) 1
    (j.val - m) ?_ ?_ ?_ ?_
  · rw [lensSpace_alphaRight, ← hm]
    rwa [Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val] at h
  all_goals
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_zero, Int.cast_one,
      Int.cast_sub, Int.cast_natCast]
    linarith [h₁.1, h₂.1, h₂.2]

/-- **The region to the left of an arc of `β`.** The points pushed off the arc of the straight
circle `β` of direction `(m, p)` from `x_j` by a small `ε > 0` in its left normal direction
`(-p, m)` lie in the region `R_k` of the torus for the region `k = betaLeft j` of
`lensSpace p q r`. For `m` lifting `q`, the arc ends at `x_{j+q}`. -/
theorem eventually_mem_lensSpaceTorusRegion_betaLeft (j : ZMod p) {s : ℝ} (hs₀ : 0 < s)
    (hs : s < (p : ℝ)⁻¹) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), lensSpaceTorusPoint p j +
        straightCircleHom UnitAddCircle ![m, (p : ℤ)] (s : UnitAddCircle) +
        straightCircleHom UnitAddCircle ![-(p : ℤ), m] ((ε : ℝ) : UnitAddCircle) ∈
      lensSpaceTorusRegion p m ((lensSpace p q r).betaLeft j) := by
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (eventually_beta_pushoff_mem_Ioo (m := m) hs₀ hs)]
    with ε (hε : 0 < ε) ⟨h₁, h₂⟩
  -- The lift `(j / p + m s - p ε, p s + m ε)` has `p v₀ - m v₁ = j - (p² + m²) ε`.
  have h := lensSpaceTorusPoint_add_add_mem (m := m) j ![m, (p : ℤ)] ![-(p : ℤ), m] (s := s)
    (ε := ε) 0 (j.val - 1) ?_ ?_ ?_ ?_
  · rw [lensSpace_betaLeft]
    rwa [Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val, Int.cast_one] at h
  all_goals
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_zero, Int.cast_one,
      Int.cast_neg, Int.cast_sub, Int.cast_natCast]
    linarith [h₁.2, h₂.1, h₂.2, mul_pos (natCast_sq_add_sq_pos (p := p) (m := m)) hε]

/-- **The region to the right of an arc of `β`.** The points of the arc of the straight circle `β`
of direction `(m, p)` from `x_j` moved by `ε (-p, m)` for a small `ε < 0`, that is, pushed off in
its right normal direction `(p, -m)`, lie in the region `R_k` of the torus for the region
`k = betaRight j` of `lensSpace p q r`. -/
theorem eventually_mem_lensSpaceTorusRegion_betaRight (j : ZMod p) {s : ℝ} (hs₀ : 0 < s)
    (hs : s < (p : ℝ)⁻¹) :
    ∀ᶠ ε in 𝓝[<] (0 : ℝ), lensSpaceTorusPoint p j +
        straightCircleHom UnitAddCircle ![m, (p : ℤ)] (s : UnitAddCircle) +
        straightCircleHom UnitAddCircle ![-(p : ℤ), m] ((ε : ℝ) : UnitAddCircle) ∈
      lensSpaceTorusRegion p m ((lensSpace p q r).betaRight j) := by
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (eventually_beta_pushoff_mem_Ioo (m := m) hs₀ hs)]
    with ε (hε : ε < 0) ⟨h₁, h₂⟩
  have h := lensSpaceTorusPoint_add_add_mem (m := m) j ![m, (p : ℤ)] ![-(p : ℤ), m] (s := s)
    (ε := ε) 0 j.val ?_ ?_ ?_ ?_
  · rw [lensSpace_betaRight]
    rwa [Int.cast_natCast, ZMod.natCast_zmod_val] at h
  all_goals
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_zero, Int.cast_neg,
      Int.cast_natCast]
    linarith [h₁.1, h₂.1, h₂.2, mul_neg_of_pos_of_neg (natCast_sq_add_sq_pos (p := p) (m := m)) hε]

end HeegaardRegionSystem

end TauCeti
