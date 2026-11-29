/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.Topology.Algebra.OpenSubgroup
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Instances.ZMod
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Topology.Algebra.Group.Matrix
import TauCeti.Algebra.Group.Subgroup.Ker
import TauCeti.NumberTheory.Padics.RingHoms
import TauCeti.Topology.Algebra.Group.Profinite.Limit
import TauCeti.Topology.Instances.Matrix

/-!
# Congruence subgroups of `GLₙ(ℤ_p)`

Entrywise reduction modulo `p ^ k` defines a family of continuous group homomorphisms
`TauCeti.redPadicIntPow p k : GL n ℤ_[p] →* GL n (ZMod (p ^ k))`. Because `ℤ_[p]` carries the
`p`-adic metric topology and `GL n ℤ_[p]` has the unit-group topology of `Matrix n n ℤ_[p]`, the
principal
congruence kernels `(TauCeti.redPadicIntPow p k).ker` are open and form a neighborhood basis of `1`
(`TauCeti.nhds_one_hasBasis_ker_redPadicIntPow`). Every open subgroup `U ≤ GL n ℤ_[p]` therefore
contains some congruence kernel `(TauCeti.redPadicIntPow p k).ker`
(`OpenSubgroup.exists_ker_redPadicIntPow_le`), giving a well-defined local level
`U.localLevel = p ^ U.localLevelExp`, the smallest prime power `p ^ k` whose congruence kernel is
contained in `U`.

## Main definitions

* `TauCeti.redPadicIntPow`: reduction modulo `p ^ k` on `GL n ℤ_[p]`.
* `OpenSubgroup.localLevelExp`: the least exponent `k` with `(TauCeti.redPadicIntPow p k).ker ≤ U`.
* `OpenSubgroup.localLevel`: the local level `p ^ U.localLevelExp`.

## Main results

* `TauCeti.continuous_redPadicIntPow`, `TauCeti.isOpen_ker_redPadicIntPow`: `redPadicIntPow p k` is
  continuous and its kernel is open.
* `TauCeti.ker_redPadicIntPow_le_of_le`: `(redPadicIntPow p k).ker ≤ (redPadicIntPow p m).ker` for
  `m ≤ k`.
* `TauCeti.nhds_one_hasBasis_ker_redPadicIntPow`: the kernels `(redPadicIntPow p k).ker` form a
  neighborhood basis of `1` in `GL n ℤ_[p]`.
* `OpenSubgroup.exists_ker_redPadicIntPow_le`: every open subgroup of `GL n ℤ_[p]` contains
  `(redPadicIntPow p k).ker` for some `k`.
* `OpenSubgroup.localLevel_def`: `U.localLevel = p ^ U.localLevelExp`.
* `OpenSubgroup.ker_redPadicIntPow_le_iff`, `OpenSubgroup.ker_redPadicIntPow_le_iff_dvd`: level
  tests for congruence kernels inside an open subgroup of `GL n ℤ_[p]`.
* `OpenSubgroup.localLevel_top`, `OpenSubgroup.localLevel_eq_one_iff`: local level `1`
  characterizes the whole group `GL n ℤ_[p]`.
-/

public section

namespace TauCeti

open Matrix Filter Topology

/-- Reduction modulo `p ^ k` on `GL n ℤ_[p]`, given by entrywise `PadicInt.toZModPow k`. -/
noncomputable def redPadicIntPow {n : Type*} [Fintype n] [DecidableEq n] (p : ℕ) [Fact p.Prime]
    (k : ℕ) : GL n ℤ_[p] →* GL n (ZMod (p ^ k)) :=
  GeneralLinearGroup.map (PadicInt.toZModPow k)

@[simp]
theorem redPadicIntPow_apply {n : Type*} [Fintype n] [DecidableEq n] (p : ℕ) [Fact p.Prime]
    (k : ℕ) (A : GL n ℤ_[p]) (i j : n) :
    (redPadicIntPow p k A : Matrix n n (ZMod (p ^ k))) i j =
      PadicInt.toZModPow k ((A : Matrix n n ℤ_[p]) i j) := by
  simp [redPadicIntPow]

/-- Reduction modulo `p ^ k` on `GL n ℤ_[p]` is continuous. -/
@[continuity, fun_prop]
theorem continuous_redPadicIntPow {n : Type*} [Fintype n] [DecidableEq n] (p : ℕ) [Fact p.Prime]
    (k : ℕ) : Continuous (redPadicIntPow (n := n) p k) :=
  (PadicInt.continuous_toZModPow k).generalLinearGroup_map

/-- The principal congruence kernel `(redPadicIntPow p k).ker` is open in `GL n ℤ_[p]`. -/
theorem isOpen_ker_redPadicIntPow {n : Type*} [Fintype n] [DecidableEq n] (p : ℕ) [Fact p.Prime]
    (k : ℕ) : IsOpen ((redPadicIntPow (n := n) p k).ker : Set (GL n ℤ_[p])) :=
  (isOpen_discrete {1}).preimage (continuous_redPadicIntPow p k)

/-- `(redPadicIntPow p k).ker ≤ (redPadicIntPow p m).ker` whenever `m ≤ k`. -/
theorem ker_redPadicIntPow_le_of_le {n : Type*} [Fintype n] [DecidableEq n] {p : ℕ}
    [Fact p.Prime] {m k : ℕ} (h : m ≤ k) :
    (redPadicIntPow (n := n) p k).ker ≤ (redPadicIntPow p m).ker := by
  have hcomp : redPadicIntPow (n := n) p m =
      (GeneralLinearGroup.map (ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ m)))).comp
        (redPadicIntPow p k) := by
    rw [redPadicIntPow, redPadicIntPow, ← GeneralLinearGroup.map_comp]
    congr 1
    exact RingHom.ext fun x ↦ (PadicInt.cast_toZModPow m k h x).symm
  exact hcomp ▸ MonoidHom.ker_le_ker_comp _ _

/-- The principal congruence kernels `(redPadicIntPow p k).ker` form a neighborhood basis of `1` in
`GL n ℤ_[p]`. -/
theorem nhds_one_hasBasis_ker_redPadicIntPow {n : Type*} [Fintype n] [DecidableEq n] {p : ℕ}
    [Fact p.Prime] :
    (𝓝 (1 : GL n ℤ_[p])).HasBasis (fun _ : ℕ ↦ True)
      fun k ↦ ((redPadicIntPow (n := n) p k).ker : Set (GL n ℤ_[p])) := by
  have : CompactSpace (GL n ℤ_[p]) := Units.isClosedEmbedding_embedProduct.compactSpace
  refine (TauCeti.hasAntitoneBasis_nhds_one_of_iInf_eq_bot
    (N := fun k ↦ (redPadicIntPow (n := n) p k).ker)
    (fun _ _ h ↦ ker_redPadicIntPow_le_of_le h)
    (fun k ↦ isOpen_ker_redPadicIntPow p k) ?_).toHasBasis
  refine le_antisymm (fun A hA ↦ ?_) bot_le
  rw [Subgroup.mem_bot]
  apply Units.ext
  apply Matrix.ext
  intro i j
  exact PadicInt.ext_of_toZModPow.mp fun k ↦ by
    have hk := congrArg
      (fun M : GL n (ZMod (p ^ k)) ↦ (M : Matrix n n (ZMod (p ^ k))) i j)
      (MonoidHom.mem_ker.mp (Subgroup.mem_iInf.mp hA k))
    simpa [redPadicIntPow_apply, Matrix.one_apply, apply_ite] using hk

/-- Reduction modulo `p ^ 0 = 1` is trivial, so its kernel is the whole group. -/
@[simp]
theorem ker_redPadicIntPow_zero {n : Type*} [Fintype n] [DecidableEq n] (p : ℕ)
    [Fact p.Prime] :
    (redPadicIntPow (n := n) p 0).ker = ⊤ := by
  rw [eq_top_iff]
  intro A _
  rw [MonoidHom.mem_ker]
  have : Subsingleton (ZMod (p ^ 0)) := by
    rw [pow_zero]
    infer_instance
  ext i j
  exact Subsingleton.elim _ _

end TauCeti

namespace OpenSubgroup

open Matrix

/-- Every open subgroup of `GL n ℤ_[p]` contains the principal congruence kernel
`(TauCeti.redPadicIntPow p k).ker` for some `k : ℕ`. -/
theorem exists_ker_redPadicIntPow_le {n : Type*} [Fintype n] [DecidableEq n] {p : ℕ}
    [Fact p.Prime] (U : OpenSubgroup (GL n ℤ_[p])) :
    ∃ k : ℕ, (TauCeti.redPadicIntPow p k).ker ≤ U.toSubgroup := by
  obtain ⟨k, -, hk⟩ := TauCeti.nhds_one_hasBasis_ker_redPadicIntPow.mem_iff.mp U.mem_nhds_one
  exact ⟨k, hk⟩

/-- The least exponent `k : ℕ` such that `(TauCeti.redPadicIntPow p k).ker ≤ U`. -/
noncomputable def localLevelExp {n : Type*} [Fintype n] [DecidableEq n] {p : ℕ} [Fact p.Prime]
    (U : OpenSubgroup (GL n ℤ_[p])) : ℕ := by
  classical
  exact Nat.find U.exists_ker_redPadicIntPow_le

/-- The **local level** of an open subgroup `U ≤ GL n ℤ_[p]`: `p` raised to the least exponent
whose reduction kernel lies in `U`. -/
noncomputable def localLevel {n : Type*} [Fintype n] [DecidableEq n] {p : ℕ} [Fact p.Prime]
    (U : OpenSubgroup (GL n ℤ_[p])) : ℕ :=
  p ^ U.localLevelExp

/-- Definition lemma for `OpenSubgroup.localLevel`. -/
theorem localLevel_def {n : Type*} [Fintype n] [DecidableEq n] {p : ℕ} [Fact p.Prime]
    (U : OpenSubgroup (GL n ℤ_[p])) : U.localLevel = p ^ U.localLevelExp :=
  (rfl)

/-- The local level of an open subgroup of `GL n ℤ_[p]` is positive. -/
theorem localLevel_pos {n : Type*} [Fintype n] [DecidableEq n] {p : ℕ} [Fact p.Prime]
    (U : OpenSubgroup (GL n ℤ_[p])) : 0 < U.localLevel :=
  pow_pos (Fact.out : p.Prime).pos _

/-- Every open subgroup `U ≤ GL n ℤ_[p]` contains
`(TauCeti.redPadicIntPow p U.localLevelExp).ker`. -/
theorem ker_redPadicIntPow_localLevelExp_le {n : Type*} [Fintype n] [DecidableEq n] {p : ℕ}
    [Fact p.Prime] (U : OpenSubgroup (GL n ℤ_[p])) :
    (TauCeti.redPadicIntPow p U.localLevelExp).ker ≤ U.toSubgroup := by
  classical
  exact Nat.find_spec U.exists_ker_redPadicIntPow_le

/-- `(TauCeti.redPadicIntPow p k).ker ≤ U` if and only if `U.localLevelExp ≤ k`. -/
theorem ker_redPadicIntPow_le_iff {n : Type*} [Fintype n] [DecidableEq n] {p : ℕ} [Fact p.Prime]
    {U : OpenSubgroup (GL n ℤ_[p])} {k : ℕ} :
    (TauCeti.redPadicIntPow p k).ker ≤ U.toSubgroup ↔ U.localLevelExp ≤ k := by
  classical
  exact ⟨fun hk ↦ Nat.find_min' U.exists_ker_redPadicIntPow_le hk,
    fun hle ↦ (TauCeti.ker_redPadicIntPow_le_of_le hle).trans U.ker_redPadicIntPow_localLevelExp_le⟩

/-- `(TauCeti.redPadicIntPow p k).ker ≤ U` if and only if `U.localLevel ∣ p ^ k`. -/
theorem ker_redPadicIntPow_le_iff_dvd {n : Type*} [Fintype n] [DecidableEq n] {p : ℕ}
    [Fact p.Prime] {U : OpenSubgroup (GL n ℤ_[p])} {k : ℕ} :
    (TauCeti.redPadicIntPow p k).ker ≤ U.toSubgroup ↔ U.localLevel ∣ p ^ k := by
  rw [ker_redPadicIntPow_le_iff, localLevel_def,
    Nat.pow_dvd_pow_iff_le_right (Fact.out : p.Prime).one_lt]

/-- The whole group `GL n ℤ_[p]` has local level `1`. -/
@[simp]
theorem localLevel_top {n : Type*} [Fintype n] [DecidableEq n] {p : ℕ} [Fact p.Prime] :
    (⊤ : OpenSubgroup (GL n ℤ_[p])).localLevel = 1 :=
  Nat.dvd_one.mp <| by
    simpa only [pow_zero] using
      (ker_redPadicIntPow_le_iff_dvd (U := (⊤ : OpenSubgroup (GL n ℤ_[p]))) (k := 0)).mp le_top

/-- An open subgroup of `GL n ℤ_[p]` has local level `1` if and only if it is the whole group
`GL n ℤ_[p]`. -/
@[simp]
theorem localLevel_eq_one_iff {n : Type*} [Fintype n] [DecidableEq n] {p : ℕ} [Fact p.Prime]
    (U : OpenSubgroup (GL n ℤ_[p])) :
    U.localLevel = 1 ↔ U = ⊤ := by
  refine ⟨fun h1 ↦ eq_top_iff.mpr ?_, fun htop ↦ htop ▸ localLevel_top⟩
  rw [← OpenSubgroup.toSubgroup_le, OpenSubgroup.toSubgroup_top,
    ← TauCeti.ker_redPadicIntPow_zero p]
  exact ker_redPadicIntPow_le_iff_dvd.mpr (by simpa only [pow_zero] using h1.dvd)

end OpenSubgroup
