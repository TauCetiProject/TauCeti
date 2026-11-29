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
import TauCeti.NumberTheory.Padics.RingHoms
import TauCeti.Topology.Algebra.Group.Profinite.Limit
import TauCeti.Topology.Instances.Matrix

/-!
# Congruence subgroups of `GLₙ(ℤ_p)`

Entrywise reduction modulo `p ^ k` defines a family of continuous group homomorphisms
`TauCeti.redPadicPow p k : GL n ℤ_[p] →* GL n (ZMod (p ^ k))`. Because `ℤ_[p]` carries the `p`-adic
metric topology and `GL n ℤ_[p]` has the unit-group topology of `Matrix n n ℤ_[p]`, the principal
congruence kernels `(TauCeti.redPadicPow p k).ker` are open and form a neighborhood basis of `1`
(`TauCeti.nhds_one_hasBasis_ker_redPadicPow`). Every open subgroup `U ≤ GL n ℤ_[p]` therefore
contains some congruence kernel `(TauCeti.redPadicPow p k).ker`
(`OpenSubgroup.exists_ker_redPadicPow_le`), giving a well-defined local level
`U.localLevel = p ^ U.localLevelExp`, the smallest prime power `p ^ k` whose congruence kernel is
contained in `U`.

## Main definitions

* `TauCeti.redPadicPow`: reduction modulo `p ^ k` on `GL n ℤ_[p]`.
* `OpenSubgroup.localLevelExp`: the least exponent `k` with `(TauCeti.redPadicPow p k).ker ≤ U`.
* `OpenSubgroup.localLevel`: the local level `p ^ U.localLevelExp`.

## Main results

* `TauCeti.continuous_redPadicPow`, `TauCeti.isOpen_ker_redPadicPow`: `redPadicPow p k` is
  continuous and its kernel is open.
* `TauCeti.ker_redPadicPow_le_of_le`: `(redPadicPow p k).ker ≤ (redPadicPow p m).ker` for `m ≤ k`.
* `TauCeti.nhds_one_hasBasis_ker_redPadicPow`: the kernels `(redPadicPow p k).ker` form a
  neighborhood basis of `1` in `GL n ℤ_[p]`.
* `OpenSubgroup.exists_ker_redPadicPow_le`: every open subgroup of `GL n ℤ_[p]` contains
  `(redPadicPow p k).ker` for some `k`.
* `OpenSubgroup.ker_redPadicPow_le_iff`, `OpenSubgroup.ker_redPadicPow_le_iff_dvd`: level tests
  for congruence kernels inside an open subgroup of `GL n ℤ_[p]`.
-/

public section

namespace TauCeti

open Matrix Filter Topology

/-- Reduction modulo `p ^ k` on `GL n ℤ_[p]`, given by entrywise `PadicInt.toZModPow k`. -/
noncomputable def redPadicPow {n : Type*} [Fintype n] [DecidableEq n] (p : ℕ) [Fact p.Prime]
    (k : ℕ) : GL n ℤ_[p] →* GL n (ZMod (p ^ k)) :=
  GeneralLinearGroup.map (PadicInt.toZModPow k)

@[simp]
theorem redPadicPow_apply {n : Type*} [Fintype n] [DecidableEq n] (p : ℕ) [Fact p.Prime]
    (k : ℕ) (A : GL n ℤ_[p]) (i j : n) :
    (redPadicPow p k A : Matrix n n (ZMod (p ^ k))) i j =
      PadicInt.toZModPow k ((A : Matrix n n ℤ_[p]) i j) := by
  simp [redPadicPow]

/-- Reduction modulo `p ^ k` on `GL n ℤ_[p]` is continuous. -/
@[continuity, fun_prop]
theorem continuous_redPadicPow {n : Type*} [Fintype n] [DecidableEq n] (p : ℕ) [Fact p.Prime]
    (k : ℕ) : Continuous (redPadicPow (n := n) p k) :=
  (PadicInt.continuous_toZModPow k).generalLinearGroup_map

/-- The principal congruence kernel `(redPadicPow p k).ker` is open in `GL n ℤ_[p]`. -/
theorem isOpen_ker_redPadicPow {n : Type*} [Fintype n] [DecidableEq n] (p : ℕ) [Fact p.Prime]
    (k : ℕ) : IsOpen ((redPadicPow (n := n) p k).ker : Set (GL n ℤ_[p])) :=
  (isOpen_discrete {1}).preimage (continuous_redPadicPow p k)

/-- `(redPadicPow p k).ker ≤ (redPadicPow p m).ker` whenever `m ≤ k`. -/
theorem ker_redPadicPow_le_of_le {n : Type*} [Fintype n] [DecidableEq n] {p : ℕ}
    [Fact p.Prime] {m k : ℕ} (h : m ≤ k) :
    (redPadicPow (n := n) p k).ker ≤ (redPadicPow p m).ker := by
  have hcomp : redPadicPow (n := n) p m =
      (GeneralLinearGroup.map (ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ m)))).comp
        (redPadicPow p k) := by
    rw [redPadicPow, redPadicPow, ← GeneralLinearGroup.map_comp]
    congr 1
    exact RingHom.ext fun x ↦ (PadicInt.cast_toZModPow m k h x).symm
  rw [hcomp, ← MonoidHom.comap_ker]
  exact MonoidHom.ker_le_comap _ _

/-- The principal congruence kernels `(redPadicPow p k).ker` form a neighborhood basis of `1` in
`GL n ℤ_[p]`. -/
theorem nhds_one_hasBasis_ker_redPadicPow {n : Type*} [Fintype n] [DecidableEq n] {p : ℕ}
    [Fact p.Prime] :
    (𝓝 (1 : GL n ℤ_[p])).HasBasis (fun _ : ℕ ↦ True)
      fun k ↦ ((redPadicPow (n := n) p k).ker : Set (GL n ℤ_[p])) := by
  have : CompactSpace (GL n ℤ_[p]) := Units.isClosedEmbedding_embedProduct.compactSpace
  refine (TauCeti.hasAntitoneBasis_nhds_one_of_iInf_eq_bot
    (N := fun k ↦ (redPadicPow (n := n) p k).ker)
    (fun _ _ h ↦ ker_redPadicPow_le_of_le h)
    (fun k ↦ isOpen_ker_redPadicPow p k) ?_).toHasBasis
  refine le_antisymm (fun A hA ↦ ?_) bot_le
  rw [Subgroup.mem_bot]
  apply Units.ext
  apply Matrix.ext
  intro i j
  exact PadicInt.ext_of_toZModPow.mp fun k ↦ by
    have hk := congrArg
      (fun M : GL n (ZMod (p ^ k)) ↦ (M : Matrix n n (ZMod (p ^ k))) i j)
      (MonoidHom.mem_ker.mp (Subgroup.mem_iInf.mp hA k))
    simpa [redPadicPow_apply, Matrix.one_apply, apply_ite] using hk

end TauCeti

namespace OpenSubgroup

open Matrix

/-- Every open subgroup of `GL n ℤ_[p]` contains the principal congruence kernel
`(TauCeti.redPadicPow p k).ker` for some `k : ℕ`. -/
theorem exists_ker_redPadicPow_le {n : Type*} [Fintype n] [DecidableEq n] {p : ℕ}
    [Fact p.Prime] (U : OpenSubgroup (GL n ℤ_[p])) :
    ∃ k : ℕ, (TauCeti.redPadicPow p k).ker ≤ U.toSubgroup := by
  obtain ⟨k, -, hk⟩ := TauCeti.nhds_one_hasBasis_ker_redPadicPow.mem_iff.mp U.mem_nhds_one
  exact ⟨k, hk⟩

/-- The least exponent `k : ℕ` such that `(TauCeti.redPadicPow p k).ker ≤ U`. -/
noncomputable def localLevelExp {n : Type*} [Fintype n] [DecidableEq n] {p : ℕ} [Fact p.Prime]
    (U : OpenSubgroup (GL n ℤ_[p])) : ℕ := by
  classical
  exact Nat.find U.exists_ker_redPadicPow_le

/-- The **local level** of an open subgroup `U ≤ GL n ℤ_[p]`: `p` raised to the least exponent
whose reduction kernel lies in `U`. -/
noncomputable def localLevel {n : Type*} [Fintype n] [DecidableEq n] {p : ℕ} [Fact p.Prime]
    (U : OpenSubgroup (GL n ℤ_[p])) : ℕ :=
  p ^ U.localLevelExp

/-- The local level of an open subgroup of `GL n ℤ_[p]` is positive. -/
theorem localLevel_pos {n : Type*} [Fintype n] [DecidableEq n] {p : ℕ} [Fact p.Prime]
    (U : OpenSubgroup (GL n ℤ_[p])) : 0 < U.localLevel :=
  pow_pos (Fact.out : p.Prime).pos _

/-- Every open subgroup `U ≤ GL n ℤ_[p]` contains `(TauCeti.redPadicPow p U.localLevelExp).ker`. -/
theorem ker_redPadicPow_localLevelExp_le {n : Type*} [Fintype n] [DecidableEq n] {p : ℕ}
    [Fact p.Prime] (U : OpenSubgroup (GL n ℤ_[p])) :
    (TauCeti.redPadicPow p U.localLevelExp).ker ≤ U.toSubgroup := by
  classical
  exact Nat.find_spec U.exists_ker_redPadicPow_le

/-- `(TauCeti.redPadicPow p k).ker ≤ U` if and only if `U.localLevelExp ≤ k`. -/
theorem ker_redPadicPow_le_iff {n : Type*} [Fintype n] [DecidableEq n] {p : ℕ} [Fact p.Prime]
    {U : OpenSubgroup (GL n ℤ_[p])} {k : ℕ} :
    (TauCeti.redPadicPow p k).ker ≤ U.toSubgroup ↔ U.localLevelExp ≤ k := by
  classical
  exact ⟨fun hk ↦ Nat.find_min' U.exists_ker_redPadicPow_le hk,
    fun hle ↦ (TauCeti.ker_redPadicPow_le_of_le hle).trans U.ker_redPadicPow_localLevelExp_le⟩

/-- `(TauCeti.redPadicPow p k).ker ≤ U` if and only if `U.localLevel ∣ p ^ k`. -/
theorem ker_redPadicPow_le_iff_dvd {n : Type*} [Fintype n] [DecidableEq n] {p : ℕ}
    [Fact p.Prime] {U : OpenSubgroup (GL n ℤ_[p])} {k : ℕ} :
    (TauCeti.redPadicPow p k).ker ≤ U.toSubgroup ↔ U.localLevel ∣ p ^ k := by
  rw [ker_redPadicPow_le_iff, localLevel, Nat.pow_dvd_pow_iff_le_right (Fact.out : p.Prime).one_lt]

end OpenSubgroup
