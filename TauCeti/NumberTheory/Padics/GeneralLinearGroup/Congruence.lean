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
import TauCeti.Topology.Algebra.Group.OpenSubgroup.Level
import TauCeti.Topology.Algebra.Group.Profinite.Limit
import TauCeti.Topology.Instances.Matrix

/-!
# Congruence subgroups of `GLₙ(ℤ_p)`

Entrywise reduction modulo `p ^ k` defines a family of continuous group homomorphisms
`TauCeti.redPadicIntPow p k : GL n ℤ_[p] →* GL n (ZMod (p ^ k))`. Because `ℤ_[p]` carries the
`p`-adic metric topology and `GL n ℤ_[p]` has the unit-group topology of `Matrix n n ℤ_[p]`, the
principal congruence kernels `(TauCeti.redPadicIntPow p k).ker` are open and form a neighborhood
basis of `1` (`TauCeti.nhds_one_hasBasis_ker_redPadicIntPow`). Every open subgroup
`U ≤ GL n ℤ_[p]` therefore contains some congruence kernel `(TauCeti.redPadicIntPow p k).ker`
(`OpenSubgroup.exists_ker_redPadicIntPow_le`), giving a well-defined `p`-adic level
`U.glPadicLevel = p ^ U.glPadicLevelExp`, the smallest prime power `p ^ k` whose congruence kernel
is contained in `U`.

## Main definitions

* `TauCeti.redPadicIntPow`: reduction modulo `p ^ k` on `GL n ℤ_[p]`.
* `TauCeti.redPadicIntPowOpenSubgroup`: the kernel of `TauCeti.redPadicIntPow p k` bundled as an
  `OpenSubgroup (GL n ℤ_[p])`.
* `OpenSubgroup.glPadicLevelExp`: the least exponent `k` with
  `TauCeti.redPadicIntPowOpenSubgroup p k ≤ U`.
* `OpenSubgroup.glPadicLevel`: the `p`-adic level `p ^ U.glPadicLevelExp`.

## Main results

* `TauCeti.continuous_redPadicIntPow`, `TauCeti.isOpen_ker_redPadicIntPow`: `redPadicIntPow p k` is
  continuous and its kernel is open.
* `TauCeti.ker_redPadicIntPow_le_of_le`, `TauCeti.redPadicIntPowOpenSubgroup_antitone`,
  `TauCeti.redPadicIntPowOpenSubgroup_zero`: antitonicity and level-`0` triviality of the
  congruence kernels.
* `TauCeti.nhds_one_hasBasis_ker_redPadicIntPow`: the kernels `(redPadicIntPow p k).ker` form a
  neighborhood basis of `1` in `GL n ℤ_[p]`.
* `OpenSubgroup.exists_ker_redPadicIntPow_le`,
  `OpenSubgroup.exists_redPadicIntPowOpenSubgroup_le`: every open subgroup of `GL n ℤ_[p]` contains
  `TauCeti.redPadicIntPowOpenSubgroup p k` for some `k`.
* `OpenSubgroup.glPadicLevel_def`: `U.glPadicLevel = p ^ U.glPadicLevelExp`.
* `OpenSubgroup.ker_redPadicIntPow_le_iff`, `OpenSubgroup.ker_redPadicIntPow_le_iff_dvd`,
  `OpenSubgroup.glPadicLevel_dvd_of_le`: level tests and inclusion-divisibility for congruence
  kernels inside an open subgroup of `GL n ℤ_[p]`.
* `OpenSubgroup.glPadicLevel_top`, `OpenSubgroup.glPadicLevel_eq_one_iff`: `p`-adic level `1`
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
  rw [hcomp, ← MonoidHom.comap_ker]
  exact MonoidHom.ker_le_comap _ _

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

/-- The principal congruence subgroup of level `p ^ k` in `GL n ℤ_[p]`, i.e., the kernel of
`redPadicIntPow p k` bundled as an `OpenSubgroup`. -/
noncomputable def redPadicIntPowOpenSubgroup {n : Type*} [Fintype n] [DecidableEq n]
    (p : ℕ) [Fact p.Prime] (k : ℕ) : OpenSubgroup (GL n ℤ_[p]) where
  toSubgroup := (redPadicIntPow p k).ker
  isOpen' := isOpen_ker_redPadicIntPow p k

/-- The underlying subgroup of `redPadicIntPowOpenSubgroup p k` is the kernel of
`redPadicIntPow p k`. -/
theorem toSubgroup_redPadicIntPowOpenSubgroup {n : Type*} [Fintype n] [DecidableEq n]
    (p : ℕ) [Fact p.Prime] (k : ℕ) :
    (redPadicIntPowOpenSubgroup (n := n) p k).toSubgroup = (redPadicIntPow p k).ker :=
  (rfl)

@[simp]
theorem mem_redPadicIntPowOpenSubgroup_iff {n : Type*} [Fintype n] [DecidableEq n]
    (p : ℕ) [Fact p.Prime] (k : ℕ) (A : GL n ℤ_[p]) :
    A ∈ redPadicIntPowOpenSubgroup p k ↔ redPadicIntPow p k A = 1 :=
  Iff.rfl

/-- `redPadicIntPowOpenSubgroup p` is antitone: larger exponents yield smaller congruence
subgroups. -/
theorem redPadicIntPowOpenSubgroup_antitone {n : Type*} [Fintype n] [DecidableEq n]
    {p : ℕ} [Fact p.Prime] : Antitone (redPadicIntPowOpenSubgroup (n := n) p) :=
  fun _ _ h ↦ OpenSubgroup.toSubgroup_le.mp (ker_redPadicIntPow_le_of_le h)

/-- `redPadicIntPowOpenSubgroup p 0` is the whole group `GL n ℤ_[p]`. -/
@[simp]
theorem redPadicIntPowOpenSubgroup_zero {n : Type*} [Fintype n] [DecidableEq n]
    (p : ℕ) [Fact p.Prime] : redPadicIntPowOpenSubgroup (n := n) p 0 = ⊤ :=
  OpenSubgroup.toSubgroup_injective (ker_redPadicIntPow_zero p)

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

/-- Every open subgroup of `GL n ℤ_[p]` contains `TauCeti.redPadicIntPowOpenSubgroup p k` for
some `k : ℕ`. -/
theorem exists_redPadicIntPowOpenSubgroup_le {n : Type*} [Fintype n] [DecidableEq n]
    {p : ℕ} [Fact p.Prime] (U : OpenSubgroup (GL n ℤ_[p])) :
    ∃ k : ℕ, TauCeti.redPadicIntPowOpenSubgroup p k ≤ U := by
  obtain ⟨k, hk⟩ := U.exists_ker_redPadicIntPow_le
  exact ⟨k, OpenSubgroup.toSubgroup_le.mp hk⟩

/-- The least exponent `k : ℕ` such that `TauCeti.redPadicIntPowOpenSubgroup p k ≤ U`. -/
noncomputable def glPadicLevelExp {n : Type*} [Fintype n] [DecidableEq n] {p : ℕ} [Fact p.Prime]
    (U : OpenSubgroup (GL n ℤ_[p])) : ℕ :=
  U.natLevel (TauCeti.redPadicIntPowOpenSubgroup p) exists_redPadicIntPowOpenSubgroup_le

/-- The **`p`-adic level** of an open subgroup `U ≤ GL n ℤ_[p]`: `p` raised to the least exponent
whose reduction kernel lies in `U`. -/
noncomputable def glPadicLevel {n : Type*} [Fintype n] [DecidableEq n] {p : ℕ} [Fact p.Prime]
    (U : OpenSubgroup (GL n ℤ_[p])) : ℕ :=
  p ^ U.glPadicLevelExp

/-- Definition lemma for `OpenSubgroup.glPadicLevel`. -/
theorem glPadicLevel_def {n : Type*} [Fintype n] [DecidableEq n] {p : ℕ} [Fact p.Prime]
    (U : OpenSubgroup (GL n ℤ_[p])) : U.glPadicLevel = p ^ U.glPadicLevelExp :=
  (rfl)

/-- The `p`-adic level of an open subgroup of `GL n ℤ_[p]` is positive. -/
theorem glPadicLevel_pos {n : Type*} [Fintype n] [DecidableEq n] {p : ℕ} [Fact p.Prime]
    (U : OpenSubgroup (GL n ℤ_[p])) : 0 < U.glPadicLevel :=
  pow_pos (Fact.out : p.Prime).pos _

/-- Every open subgroup `U ≤ GL n ℤ_[p]` contains
`(TauCeti.redPadicIntPow p U.glPadicLevelExp).ker`. -/
theorem ker_redPadicIntPow_glPadicLevelExp_le {n : Type*} [Fintype n] [DecidableEq n] {p : ℕ}
    [Fact p.Prime] (U : OpenSubgroup (GL n ℤ_[p])) :
    (TauCeti.redPadicIntPow p U.glPadicLevelExp).ker ≤ U.toSubgroup :=
  OpenSubgroup.toSubgroup_le.mpr
    (U.apply_natLevel_le (TauCeti.redPadicIntPowOpenSubgroup p)
      exists_redPadicIntPowOpenSubgroup_le)

/-- `(TauCeti.redPadicIntPow p k).ker ≤ U` if and only if `U.glPadicLevelExp ≤ k`. -/
theorem ker_redPadicIntPow_le_iff {n : Type*} [Fintype n] [DecidableEq n] {p : ℕ} [Fact p.Prime]
    {U : OpenSubgroup (GL n ℤ_[p])} {k : ℕ} :
    (TauCeti.redPadicIntPow p k).ker ≤ U.toSubgroup ↔ U.glPadicLevelExp ≤ k :=
  OpenSubgroup.toSubgroup_le.symm.trans
    (OpenSubgroup.apply_le_iff_natLevel_le TauCeti.redPadicIntPowOpenSubgroup_antitone)

/-- `(TauCeti.redPadicIntPow p k).ker ≤ U` if and only if `U.glPadicLevel ∣ p ^ k`. -/
theorem ker_redPadicIntPow_le_iff_dvd {n : Type*} [Fintype n] [DecidableEq n] {p : ℕ}
    [Fact p.Prime] {U : OpenSubgroup (GL n ℤ_[p])} {k : ℕ} :
    (TauCeti.redPadicIntPow p k).ker ≤ U.toSubgroup ↔ U.glPadicLevel ∣ p ^ k := by
  rw [ker_redPadicIntPow_le_iff, glPadicLevel_def,
    Nat.pow_dvd_pow_iff_le_right (Fact.out : p.Prime).one_lt]

/-- Inclusion reverses divisibility of `p`-adic levels: if `U₁ ≤ U₂`, then
`U₂.glPadicLevel ∣ U₁.glPadicLevel`. -/
theorem glPadicLevel_dvd_of_le {n : Type*} [Fintype n] [DecidableEq n] {p : ℕ} [Fact p.Prime]
    {U₁ U₂ : OpenSubgroup (GL n ℤ_[p])} (h : U₁ ≤ U₂) :
    U₂.glPadicLevel ∣ U₁.glPadicLevel :=
  ker_redPadicIntPow_le_iff_dvd.mp
    (U₁.ker_redPadicIntPow_glPadicLevelExp_le.trans (OpenSubgroup.toSubgroup_le.mpr h))

/-- The whole group `GL n ℤ_[p]` has `p`-adic level `1`. -/
@[simp]
theorem glPadicLevel_top {n : Type*} [Fintype n] [DecidableEq n] {p : ℕ} [Fact p.Prime] :
    (⊤ : OpenSubgroup (GL n ℤ_[p])).glPadicLevel = 1 := by
  rw [glPadicLevel_def, glPadicLevelExp, natLevel_top, pow_zero]

/-- An open subgroup of `GL n ℤ_[p]` has `p`-adic level `1` if and only if it is the whole group
`GL n ℤ_[p]`. -/
@[simp]
theorem glPadicLevel_eq_one_iff {n : Type*} [Fintype n] [DecidableEq n] {p : ℕ} [Fact p.Prime]
    (U : OpenSubgroup (GL n ℤ_[p])) :
    U.glPadicLevel = 1 ↔ U = ⊤ := by
  rw [glPadicLevel_def]
  have hiff : p ^ U.glPadicLevelExp = 1 ↔ U.glPadicLevelExp = 0 := by
    refine ⟨fun h ↦ ?_, fun h ↦ h ▸ pow_zero p⟩
    by_contra hne
    exact (Nat.one_lt_pow hne (Fact.out : p.Prime).one_lt).ne' h
  exact hiff.trans (natLevel_eq_zero_iff TauCeti.redPadicIntPowOpenSubgroup_antitone
    (TauCeti.redPadicIntPowOpenSubgroup_zero p) U)

end OpenSubgroup
