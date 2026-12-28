/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LocalModel.ModuleChain.Datum
public import TauCeti.RingTheory.IntegralOrder.Uniformizer
import Mathlib.Order.Int.LeastGreatest
import TauCeti.Algebra.Module.Lattice.LengthIndex
import TauCeti.Algebra.Module.Submodule.Quotient.Basic

/-!
# The lattices of an EL datum modulo periodicity

Let `(B, V, O_B, 𝓛)` be an EL datum over a discrete valuation ring `O`, and let `ϖ` be a uniformizer
of the maximal order `O_B`. Multiplication by `ϖ` maps the chain `𝓛` to itself, and it makes every
lattice strictly smaller if `V ≠ 0`. If `V = 0` there is only one lattice, and `ϖ Λ = Λ`. There are
only finitely many lattices between two given ones, and every lattice has a multiple `ϖ ^ k Λ` in
the interval from `ϖ Λ₀` to `Λ₀`. So the chain is determined by the finitely many lattices in the
interval `ϖ Λ₀ ≤ Λ ≤ Λ₀`.

## Main results

* The instance `LocallyFiniteOrder D.Lattice`: intervals in `𝓛` are finite, more generally if
  `O` is a noetherian domain of dimension at most `1`. So a lattice strictly containing another one
  has an immediate predecessor containing it, by `exists_le_covBy_of_lt`.
* `TauCeti.ELDatum.Lattice.exists_pow_smul_le`: `ϖ ^ n Λ ≤ Λ'` for some `n`.
* `TauCeti.ELDatum.Lattice.exists_zpow_smul_mem_Icc`: every lattice has a multiple `ϖ ^ k Λ` with
  `ϖ Λ₀ ≤ ϖ ^ k Λ ≤ Λ₀`.
* `TauCeti.ELDatum.Lattice.exists_zpow_smul_mem_Ioc`: if `ϖ Λ < Λ`, the lattice `Λ` has a multiple
  `ϖ ^ k Λ` with `ϖ Λ₀ < ϖ ^ k Λ ≤ Λ₀`.
* `TauCeti.ELDatum.Lattice.exists_least_zpow_smul_le`: if `ϖ L < L`, there is a least `k` with
  `ϖ ^ k L ≤ Λ`.
-/

public section

open IsLocalRing TauCeti.IntegralOrder
open scoped Pointwise

namespace TauCeti.ELDatum.Lattice

variable {O K B V : Type*} [CommRing O] [Field K] [Algebra O K] [Ring B] [Algebra K B]
  [Algebra O B] [IsScalarTower O K B] [AddCommGroup V] [Module O V] [Module K V] [Module B V]
  [IsScalarTower O K V] [IsScalarTower O B V] {D : ELDatum O K B V}

/-- There are only finitely many lattices of an EL datum between two given ones. -/
noncomputable instance [IsNoetherianRing O] [Ring.KrullDimLE 1 O] [IsFractionRing O K] :
    LocallyFiniteOrder D.Lattice := .ofFiniteIcc fun Λ Λ' ↦ by
  rcases le_or_gt Λ Λ' with h | h
  swap
  · exact Set.Icc_eq_empty_of_lt h ▸ Set.finite_empty
  obtain ⟨_, _⟩ := isFiniteLength_iff_isNoetherian_isArtinian.1 <|
    Submodule.isFiniteLength_quotient_comap_subtype K
      (A := Λ'.toSubmodule) (Submodule.IsLattice.fg K _) Λ.toSubmodule
  -- the lattices between `Λ` and `Λ'` correspond to submodules of `Λ' ⧸ Λ`
  let e := Submodule.iccOrderIsoQuotientOfMapEq (Λ.toSubmodule.comap Λ'.toSubmodule.subtype)
    (by rw [Submodule.map_comap_subtype, inf_eq_right.2 (toSubmodule_le_toSubmodule.2 h)])
  let f (M : Set.Icc Λ Λ') : Submodule O (Λ'.toSubmodule ⧸ Λ.toSubmodule.comap _) :=
    e ⟨M.val.toSubmodule, toSubmodule_le_toSubmodule.2 M.property.1,
      toSubmodule_le_toSubmodule.2 M.property.2⟩
  -- the order of `D.Lattice` is by definition the inclusion of submodules
  have hf : StrictMono f := fun _ _ h ↦ e.strictMono h
  have := hf.wellFoundedLT
  have := hf.wellFoundedGT
  exact Finite.of_wellFoundedLT_of_wellFoundedGT (Set.Icc Λ Λ')

/-- The lattices `b ^ k Λ` decrease with `k` if `b` lies in `O_B`. -/
theorem zpow_smul_antitone {b : D.normalizer} (hb : ((b : Bˣ) : B) ∈ D.order) (Λ : D.Lattice) :
    Antitone fun k : ℤ ↦ b ^ k • Λ :=
  antitone_int_of_succ_le fun k ↦ by
    rw [zpow_add_one, mul_smul, smul_le_smul_iff]
    exact smul_le_self hb Λ

variable [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O K] {ϖ : D.normalizer}
  (hϖ : IsUniformizer D.order ϖ)
include hϖ

/-- The lattices `ϖ ^ n Λ` become arbitrarily small. -/
theorem exists_pow_smul_le (Λ Λ' : D.Lattice) : ∃ n : ℕ, ϖ ^ n • Λ ≤ Λ' := by
  obtain ⟨n, hn⟩ := hϖ.exists_pow_mem
  obtain ⟨m, hm⟩ := Submodule.IsFullLattice.exists_maximalIdeal_pow_smul_le K Λ'.toSubmodule
    (Submodule.IsLattice.fg K Λ.toSubmodule)
  -- `O_B` maps `N Λ` into itself, and so `𝔪 O_B` maps it into `𝔪 N Λ`
  have hstable (a : D.order) (N : Ideal O) :
      N • Λ.toSubmodule ≤ (N • Λ.toSubmodule).comap (Algebra.lsmul O O V (a : B)) :=
    (Submodule.smul_mono le_rfl fun _ hv ↦ Λ.smul_mem a.property hv).trans
      (Submodule.smul_comap_le_comap_smul _ _ _)
  have key (a : D.order) (ha : a ∈ maximalIdeal O • (⊤ : Submodule O D.order)) (N : Ideal O)
      (v : V) (hv : v ∈ N • Λ.toSubmodule) : (a : B) • v ∈ maximalIdeal O • N • Λ.toSubmodule :=
    Submodule.smul_comap_le_comap_smul
      ((LinearMap.toSpanSingleton B V v).restrictScalars O ∘ₗ D.order.val.toLinearMap) _ _
      (Submodule.smul_mono le_rfl (fun a _ ↦ hstable a N hv) ha)
  have h (k : ℕ) : ∀ v ∈ Λ.toSubmodule, (((ϖ ^ n) ^ k : Bˣ) : B) • v ∈
      maximalIdeal O ^ k • Λ.toSubmodule := by
    induction k with
    | zero => simp
    | succ k ih =>
      intro v hv
      rw [pow_succ', pow_succ', mul_smul, Units.val_mul, mul_smul]
      simpa using key _ hn _ _ (ih v hv)
  refine ⟨n * m, smul_le_iff.2 fun v hv ↦ hm ?_⟩
  simpa [pow_mul] using h m v hv

/-- If `ϖ L` is strictly contained in `L`, there is a least integer `k` with `ϖ ^ k L ≤ Λ`. -/
theorem exists_least_zpow_smul_le {L : D.Lattice} (hL : ϖ • L < L) (Λ : D.Lattice) :
    ∃ k : ℤ, ϖ ^ k • L ≤ Λ ∧ ∀ z : ℤ, ϖ ^ z • L ≤ Λ → k ≤ z := by
  obtain ⟨n, hn⟩ := exists_pow_smul_le hϖ L Λ
  obtain ⟨m, hm⟩ := exists_pow_smul_le hϖ Λ (ϖ • L)
  refine Int.exists_least_of_bdd ⟨-m, fun z hz ↦ le_of_not_gt fun hlt ↦ hL.not_ge ?_⟩
    ⟨n, by simpa using hn⟩
  have h := (smul_le_smul_iff (ϖ ^ m)).2 ((zpow_smul_antitone hϖ.mem L hlt.le).trans hz)
  simp only [zpow_neg, zpow_natCast, smul_inv_smul] at h
  exact h.trans hm

/-- If there are two lattices `Λ' < Λ`, then `ϖ Λ` is strictly contained in `Λ`. The other case is
that `V = 0`. -/
theorem smul_lt_self_of_lt {Λ' Λ : D.Lattice} (h : Λ' < Λ) : ϖ • Λ < Λ := by
  refine (smul_le_self hϖ.mem Λ).lt_of_ne fun hΛ ↦ ?_
  obtain ⟨n, hn⟩ := exists_pow_smul_le hϖ Λ Λ'
  have hpow : ϖ ^ n • Λ = Λ :=
    MulAction.mem_stabilizer_iff.1 (pow_mem (MulAction.mem_stabilizer_iff.2 hΛ) n)
  exact h.not_ge (hpow ▸ hn)

/-- If `ϖ Λ` is strictly contained in `Λ`, then `Λ` has a multiple `ϖ ^ k Λ` in the period
`ϖ Λ₀ < ϖ ^ k Λ ≤ Λ₀`. -/
theorem exists_zpow_smul_mem_Ioc (Λ₀ : D.Lattice) {Λ : D.Lattice} (hΛ : ϖ • Λ < Λ) :
    ∃ k : ℤ, ϖ ^ k • Λ ∈ Set.Ioc (ϖ • Λ₀) Λ₀ := by
  obtain ⟨k, hk, hmin⟩ := exists_least_zpow_smul_le hϖ hΛ Λ₀
  refine ⟨k, lt_of_not_ge fun h ↦ ?_, hk⟩
  have := hmin (k - 1) (by rwa [← smul_le_smul_iff ϖ, ← mul_smul, ← zpow_one_add, add_sub_cancel])
  omega

/-- Every lattice has a multiple `ϖ ^ k Λ` between `ϖ Λ₀` and `Λ₀`. -/
theorem exists_zpow_smul_mem_Icc (Λ₀ Λ : D.Lattice) :
    ∃ k : ℤ, ϖ ^ k • Λ ∈ Set.Icc (ϖ • Λ₀) Λ₀ := by
  rcases (smul_le_self hϖ.mem Λ).lt_or_eq with hΛ | hΛ
  · exact (exists_zpow_smul_mem_Ioc hϖ Λ₀ hΛ).imp fun _ h ↦ Set.Ioc_subset_Icc_self h
  · -- here `V = 0`, and `Λ` is the only lattice
    refine ⟨0, ?_, ?_⟩ <;> rw [zpow_zero, one_smul]
    · obtain ⟨n, hn⟩ := exists_pow_smul_le hϖ (ϖ • Λ₀) Λ
      have hpow : ϖ ^ n • Λ = Λ :=
        MulAction.mem_stabilizer_iff.1 (pow_mem (MulAction.mem_stabilizer_iff.2 hΛ) n)
      exact (smul_le_smul_iff (ϖ ^ n)).1 (hn.trans hpow.ge)
    · exact le_of_not_gt fun h ↦ (smul_lt_self_of_lt hϖ h).ne hΛ

end TauCeti.ELDatum.Lattice
