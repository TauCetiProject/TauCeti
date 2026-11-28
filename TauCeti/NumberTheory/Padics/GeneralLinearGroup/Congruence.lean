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
import Mathlib.Topology.Algebra.Group.Matrix
import TauCeti.NumberTheory.Padics.RingHoms
import TauCeti.Topology.Algebra.Group.Units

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
  intro A hA
  rw [MonoidHom.mem_ker] at hA ⊢
  have hcast : GeneralLinearGroup.map
      (ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ m))) (redPadicPow p k A) =
        redPadicPow p m A := by
    ext i j
    simp [PadicInt.cast_toZModPow m k h]
  rw [← hcast, hA, map_one]

private theorem exists_ker_redPadicPow_subset_matrix_nhds {n : Type*} [Fintype n] [DecidableEq n]
    {p : ℕ} [Fact p.Prime] {t : Set (Matrix n n ℤ_[p])} (ht : t ∈ 𝓝 (1 : Matrix n n ℤ_[p])) :
    ∃ k : ℕ, ∀ B ∈ (redPadicPow (n := n) p k).ker, (B : Matrix n n ℤ_[p]) ∈ t := by
  let I₁ : n → n → ℤ_[p] := Matrix.of.symm (1 : Matrix n n ℤ_[p])
  have hI₁ (i j : n) : I₁ i j = (1 : Matrix n n ℤ_[p]) i j := rfl
  have htt : t ∈ 𝓝 (Matrix.of I₁) := by
    rw [Matrix.of.apply_symm_apply]
    exact ht
  have h1 : Matrix.of ⁻¹' t ∈ 𝓝 I₁ :=
    continuous_id.matrixOf.continuousAt.preimage_mem_nhds htt
  rw [nhds_pi, Filter.mem_pi] at h1
  obtain ⟨_, _, U, hU, hUsub⟩ := h1
  have hrow : ∀ i : n, ∃ r : n → ℝ, (∀ j, 0 < r j) ∧
      {v : n → ℤ_[p] | ∀ j, dist (v j) (I₁ i j) < r j} ⊆ U i := fun i ↦ by
    have hiU := hU i
    rw [nhds_pi, Filter.mem_pi] at hiU
    obtain ⟨_, _, V, hV, hVsub⟩ := hiU
    choose r hrpos hrball using fun j ↦ Metric.mem_nhds_iff.mp (hV j)
    exact ⟨r, hrpos, fun v hv ↦ hVsub fun j _ ↦ hrball j (hv j)⟩
  choose r hrpos hrsub using hrow
  choose k₀ hk₀ using fun ij : n × n ↦ PadicInt.exists_pow_neg_lt p (hrpos ij.1 ij.2)
  refine ⟨Finset.univ.sup k₀, fun B hB ↦ hUsub fun i _ ↦ hrsub i fun j ↦ ?_⟩
  have hBij := congrArg
    (fun M : GL n (ZMod (p ^ Finset.univ.sup k₀)) ↦
      (M : Matrix n n (ZMod (p ^ Finset.univ.sup k₀))) i j)
    (MonoidHom.mem_ker.mp hB)
  simp only [redPadicPow_apply, Units.val_one] at hBij
  have h1ij : PadicInt.toZModPow (Finset.univ.sup k₀) (I₁ i j) =
      (1 : Matrix n n (ZMod (p ^ Finset.univ.sup k₀))) i j := by
    rw [hI₁, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp
  have hker : ((B : Matrix n n ℤ_[p]) i j - I₁ i j) ∈
      Ideal.span {(p : ℤ_[p]) ^ Finset.univ.sup k₀} := by
    rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, hBij, h1ij, sub_self]
  rw [dist_eq_norm]
  exact ((PadicInt.norm_le_pow_iff_mem_span_pow _ _).mpr hker).trans_lt
    ((zpow_le_zpow_right₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
      (Int.neg_le_neg (Int.ofNat_le.mpr (Finset.le_sup (Finset.mem_univ (i, j)))))).trans_lt
      (hk₀ (i, j)))

/-- The principal congruence kernels `(redPadicPow p k).ker` form a neighborhood basis of `1` in
`GL n ℤ_[p]`. -/
theorem nhds_one_hasBasis_ker_redPadicPow {n : Type*} [Fintype n] [DecidableEq n] {p : ℕ}
    [Fact p.Prime] :
    (𝓝 (1 : GL n ℤ_[p])).HasBasis (fun _ : ℕ ↦ True)
      fun k ↦ ((redPadicPow (n := n) p k).ker : Set (GL n ℤ_[p])) := by
  refine ⟨fun s ↦ ⟨fun hs ↦ ?_, fun ⟨k, _, hk⟩ ↦ ?_⟩⟩
  · obtain ⟨t, ht, t', ht', hsub⟩ := Units.mem_nhds_iff.mp hs
    obtain ⟨k, hk⟩ := exists_ker_redPadicPow_subset_matrix_nhds (n := n) (p := p)
      (Filter.inter_mem ht (by simpa using ht'))
    exact ⟨k, trivial, fun A hA ↦ hsub A (hk A hA).1 (hk A⁻¹ (inv_mem hA)).2⟩
  · exact Filter.mem_of_superset ((isOpen_ker_redPadicPow p k).mem_nhds (one_mem _)) hk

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
