/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.ProperSpace
public import TauCeti.GroupTheory.SpecificGroups.Affine.Padic
public import TauCeti.GroupTheory.SpecificGroups.Affine.Topology
public import TauCeti.NumberTheory.Padics.RingHoms
public import TauCeti.Topology.Algebra.Group.Clopens
public import TauCeti.Topology.MetricSpace.Ultra.CompactOpens
public import TauCeti.Topology.Sets.Clopens
import TauCeti.NumberTheory.Padics.PadicNumbers

/-!
# Traces on `ℤ_p` of scaled clopen subsets of `ℚ_p`

A clopen subset `U` of `ℚ_p` is described by the clopen subsets `p^n U ∩ ℤ_p` of `ℤ_p`, for
`n ≥ 0`: the `n`-th one is `U ∩ p^{-n} ℤ_p`, transported to `ℤ_p` by `x ↦ p^n x`. This file
constructs them, computes them for `U = ℤ_p`, and describes how the affine group `P(ℚ_p)` moves
them and the balls of `ℚ_p`.

## Main definitions

* `TopologicalSpace.Clopens.padicIntTrace`: the clopen subset `p^n U ∩ ℤ_p` of `ℤ_p`.

## Main results

* `TopologicalSpace.Clopens.mem_padicIntTrace`: `y ∈ p^n U ∩ ℤ_p` exactly when `p^{-n} y ∈ U`.
* `TopologicalSpace.Clopens.comap_mulLeft_padicIntTrace_succ`: the preimage of `p^{n+1} U ∩ ℤ_p`
  under multiplication by `p` is `p^n U ∩ ℤ_p`.
* `TopologicalSpace.Clopens.padicIntTrace_closedBall_zero_one`: `p^n ℤ_p ∩ ℤ_p` is the residue
  class of `0` modulo `p^n`.
* `TopologicalSpace.Clopens.smul_padicIntTrace`: if `h = φ^m g φ^{-l}` lies in `P(ℤ_p)`, then `h`
  carries `p^l U ∩ ℤ_p` to `p^m (g U) ∩ ℤ_p`.
* `TopologicalSpace.Clopens.smul_closedBall_zero_one`: `u(a) φ^m` carries `ℤ_p` to `a + p^m ℤ_p`.
-/

public noncomputable section

open TauCeti TauCeti.AffineGroup
open scoped Pointwise

namespace TopologicalSpace.Clopens

variable {p : ℕ} [Fact p.Prime]

/-- The clopen subset `p^n U ∩ ℤ_p` of `ℤ_p` attached to a clopen subset `U` of `ℚ_p`. -/
def padicIntTrace (U : Clopens ℚ_[p]) (n : ℕ) : Clopens ℤ_[p] :=
  U.comap ⟨fun y ↦ ((p : ℚ_[p]) ^ n)⁻¹ * y, by fun_prop⟩

/-- A `p`-adic integer `y` lies in `p^n U` exactly when `p^{-n} y` lies in `U`. -/
@[simp]
theorem mem_padicIntTrace {U : Clopens ℚ_[p]} {n : ℕ} {y : ℤ_[p]} :
    y ∈ U.padicIntTrace n ↔ ((p : ℚ_[p]) ^ n)⁻¹ * y ∈ U :=
  mem_comap

/-- The trace of the empty set is empty. -/
@[simp]
theorem padicIntTrace_bot (n : ℕ) : (⊥ : Clopens ℚ_[p]).padicIntTrace n = ⊥ :=
  comap_bot _

/-- The trace of `ℚ_p` is `ℤ_p`. -/
@[simp]
theorem padicIntTrace_top (n : ℕ) : (⊤ : Clopens ℚ_[p]).padicIntTrace n = ⊤ :=
  comap_top _

/-- Traces commute with intersections. -/
@[simp]
theorem padicIntTrace_inf (U V : Clopens ℚ_[p]) (n : ℕ) :
    (U ⊓ V).padicIntTrace n = U.padicIntTrace n ⊓ V.padicIntTrace n :=
  comap_inf _ U V

/-- Traces commute with unions. -/
@[simp]
theorem padicIntTrace_sup (U V : Clopens ℚ_[p]) (n : ℕ) :
    (U ⊔ V).padicIntTrace n = U.padicIntTrace n ⊔ V.padicIntTrace n :=
  comap_sup _ U V

/-- The `p`-adic integers `y` with `p y ∈ p^{n+1} U` are those with `y ∈ p^n U`. -/
@[simp]
theorem comap_mulLeft_padicIntTrace_succ (U : Clopens ℚ_[p]) (n : ℕ) :
    (U.padicIntTrace (n + 1)).comap (ContinuousMap.mulLeft (p : ℤ_[p])) = U.padicIntTrace n := by
  have hp : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  refine SetLike.ext fun y ↦ ?_
  rw [mem_comap, mem_padicIntTrace, mem_padicIntTrace, ContinuousMap.coe_mulLeft,
    PadicInt.coe_mul, PadicInt.coe_natCast, pow_succ, mul_inv, mul_assoc,
    inv_mul_cancel_left₀ hp]

/-- The trace `p^n ℤ_p ∩ ℤ_p` of the unit ball `ℤ_p` of `ℚ_p` is the residue class of `0` modulo
`p^n`. -/
@[simp]
theorem padicIntTrace_closedBall_zero_one (n : ℕ) :
    (CompactOpens.closedBall (0 : ℚ_[p]) one_ne_zero).toClopens.padicIntTrace n =
      PadicInt.residueClopen n 0 := by
  refine SetLike.ext fun y ↦ ?_
  have hnorm : ‖((p : ℚ_[p]) ^ n)⁻¹ * y‖ ≤ 1 ↔ ‖y‖ ≤ (p : ℝ) ^ (-(n : ℤ)) := by
    simpa only [zpow_neg, zpow_natCast, PadicInt.norm_coe] using
      Padic.norm_p_zpow_mul_le_one_iff (x := (y : ℚ_[p])) (N := -(n : ℤ))
  have hres : ‖y‖ ≤ (p : ℝ) ^ (-(n : ℤ)) ↔ PadicInt.toZModPow n y = 0 := by
    simpa only [dist_zero_right, map_zero] using
      PadicInt.dist_le_pow_iff_toZModPow_eq n (x := y) (y := 0)
  have hball (x : ℚ_[p]) :
      x ∈ (CompactOpens.closedBall (0 : ℚ_[p]) one_ne_zero).toClopens ↔ ‖x‖ ≤ 1 := by
    simp only [← SetLike.mem_coe, CompactOpens.coe_toClopens, CompactOpens.coe_closedBall,
      mem_closedBall_zero_iff]
  simp only [mem_padicIntTrace, PadicInt.mem_residueClopen, hball, hnorm, hres]

/-- If `φ^m g φ^{-l} = h` for some `h ∈ P(ℤ_p)`, then `h` carries `p^l U ∩ ℤ_p` to
`p^m (g U) ∩ ℤ_p`. -/
theorem smul_padicIntTrace (U : Clopens ℚ_[p]) {g : AffineGroup ℚ_[p]} {m l : ℕ}
    {h : AffineGroup ℤ_[p]}
    (hh : map PadicInt.Coe.ringHom h = padicPhi p ^ m * g * (padicPhi p ^ l)⁻¹) :
    h • U.padicIntTrace l = (g • U).padicIntTrace m := by
  have hφ (k : ℕ) (y : ℚ_[p]) : ((p : ℚ_[p]) ^ k)⁻¹ * y = (padicPhi p ^ k)⁻¹ • y := by
    rw [eq_inv_smul_iff, padicPhi_pow_smul, mul_inv_cancel_left₀
      (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))]
  have hcoe (y : ℤ_[p]) :
      ((h⁻¹ • y : ℤ_[p]) : ℚ_[p]) = (map PadicInt.Coe.ringHom h)⁻¹ • (y : ℚ_[p]) := by
    rw [← map_inv]
    simpa using (AffineGroup.map_smul PadicInt.Coe.ringHom h⁻¹ y).symm
  have hgroup : (padicPhi p ^ l)⁻¹ * (map PadicInt.Coe.ringHom h)⁻¹ =
      g⁻¹ * (padicPhi p ^ m)⁻¹ := by
    rw [hh]
    group
  refine SetLike.ext fun y ↦ ?_
  simp only [mem_smul_iff_inv_smul_mem, mem_padicIntTrace, hcoe, hφ, smul_smul, hgroup]

/-- The affine map `u(a) φ^m : x ↦ a + p^m x` carries the unit ball `ℤ_p` of `ℚ_p` to the ball
`a + p^m ℤ_p`. -/
theorem smul_closedBall_zero_one (a : ℚ_[p]) (m : ℤ) :
    (SemidirectProduct.inl (.ofAdd a) * padicPhi p ^ m : AffineGroup ℚ_[p]) •
        (CompactOpens.closedBall (0 : ℚ_[p]) one_ne_zero).toClopens =
      (CompactOpens.closedBall (r := (p : ℝ) ^ (-m)) a
        (zpow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) _).ne').toClopens := by
  set g : AffineGroup ℚ_[p] := SemidirectProduct.inl (.ofAdd a) * padicPhi p ^ m with hg
  have hp : (0 : ℝ) < (p : ℝ) ^ (-m) := zpow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) _
  have hy (y : ℚ_[p]) : g • y = a + (p : ℚ_[p]) ^ m * y := by
    rw [hg, mul_smul, smul_def, smul_def, coe_padicPhi_zpow_right, padicPhi_zpow_left]
    simp
  refine SetLike.ext fun y ↦ ?_
  obtain ⟨z, rfl⟩ := MulAction.surjective g y
  rw [smul_mem_smul_iff, ← SetLike.mem_coe, ← SetLike.mem_coe]
  simp [hy, norm_mul, -zpow_neg, hp]

end TopologicalSpace.Clopens
