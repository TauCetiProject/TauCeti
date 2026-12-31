/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Cyclotomic.TameEigenspace
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import TauCeti.RingTheory.Idempotents.SquareRootOne
import TauCeti.NumberTheory.Padics.PadicInt.Basic

/-!
# Complex conjugation on tame class components

For an odd prime `p`, complex conjugation `c = σ_{-1}` acts on the tame component of
index `i` for a faithful character by the sign `(-1)^i`. The fixed part is the sum of the even
components and the anti-fixed part is the sum of the odd ones. These are
integral statements over the p-adic integers, including for classes killed by a power of p.

See R. Sharifi, *Iwasawa Theory*, §2.8 and §4.4. The sign projector identities follow
the statements of `BernoulliRegular.plusIdempotent_eq_sum_even` and
`BernoulliRegular.minusIdempotent_eq_sum_odd` in AINTLIB (Chris Birkbeck, Apache-2.0,
FltRegularBernoulli,
`BernoulliRegular.Idempotents`, revision `c3bc9bfafaf32cf281da174a7ec287c1e56acc99`).
Here we prove them directly on the class tensor using completeness of its tame projectors.
-/

public noncomputable section

open NumberField
open scoped TensorProduct

namespace TauCeti

variable {p r : ℕ} [Fact p.Prime] [NeZero r] {K : Type*} [Field K] [NumberField K]
  [IsCyclotomicExtension {p ^ r} ℚ K] {ω : (ZMod p)ˣ →* ℤ_[p]ˣ}

/-- Complex conjugation acts on the tame component of index `i` by `(-1)^i`.
Only the value of the character at `-1` matters here. -/
theorem cyclotomicClassAction_neg_one_of_mem_cyclotomicClassEigenspace
    (hω : ω (-1) ≠ 1) {i : ℤ}
    {x : ℤ_[p] ⊗[ℤ] Additive (ClassGroup (𝓞 K))}
    (hx : x ∈ cyclotomicClassEigenspace p r K ω i) :
    cyclotomicClassAction ℤ_[p] (p ^ r) K (-1) x =
      (((-1 : ℤ_[p]ˣ) ^ i : ℤ_[p]ˣ) : ℤ_[p]) • x := by
  have hp : p ≠ 2 := by
    intro he
    have hu : (-1 : (ZMod p)ˣ) = 1 :=
      Units.ext (by rw [Units.coe_neg_one, Units.val_one, ZMod.neg_one_eq_one_iff]; exact Or.inr he)
    exact hω (by rw [hu, map_one])
  have hs : ω (-1) = -1 := by
    have hsq : (ω (-1) : ℤ_[p]) ^ 2 = 1 := by
      rw [← Units.val_pow_eq_pow_val, ← map_pow, neg_one_sq, map_one, Units.val_one]
    exact Units.ext ((sq_eq_one_iff.mp hsq).resolve_left fun h ↦ hω (Units.ext h))
  have hc : (-1 : (ZMod (p ^ r))ˣ) ∈ rootsOfUnity (p - 1) (ZMod (p ^ r)) :=
    (mem_rootsOfUnity _ _).mpr ((Fact.out : p.Prime).even_sub_one hp).neg_one_pow
  have hred : ZMod.unitsMap (dvd_pow_self p (NeZero.ne r)) (-1) = -1 := by
    rw [ZMod.unitsMap_def, Units.map_neg_one]
  simpa only [Subgroup.coe_mk, hred, hs] using
    (mem_cyclotomicClassEigenspace_iff.mp hx) ⟨-1, hc⟩

private theorem cyclotomicClassEigenspace_le_eigenspace_neg_one (hp : p ≠ 2)
    (hω : Function.Injective ω) (i : ℕ) :
    cyclotomicClassEigenspace p r K ω i ≤
      (cyclotomicClassAction ℤ_[p] (p ^ r) K (-1)).eigenspace ((-1 : ℤ_[p]) ^ i) := by
  have hn : ω (-1) ≠ 1 := by
    rw [map_ne_one_iff ω hω, Ne, ← Units.val_eq_one, Units.coe_neg_one, ZMod.neg_one_eq_one_iff]
    exact not_or.mpr ⟨(Fact.out : p.Prime).ne_one, hp⟩
  intro x hx
  rw [Module.End.mem_eigenspace_iff,
    cyclotomicClassAction_neg_one_of_mem_cyclotomicClassEigenspace hn hx]
  simp only [zpow_natCast, Units.val_pow_eq_pow_val, Units.coe_neg_one]

/-- The integral sign projector `(1 + ε c)/2` is the sum of the tame projectors
of parity `ε`, even for `ε = 1` and odd for `ε = -1`. -/
theorem sum_filter_cyclotomicClassProjector [Invertible (2 : ℤ_[p])]
    (hω : Function.Injective ω)
    {ε : ℤ_[p]} [DecidablePred fun i : ℕ ↦ (-1 : ℤ_[p]) ^ i = ε]
    (hε : ε ^ 2 = 1) :
    (∑ i ∈ (Finset.range (p - 1)).filter (fun i ↦ (-1 : ℤ_[p]) ^ i = ε),
      cyclotomicClassProjector p r K ω i) =
      halfOneAdd ℤ_[p] (ε • cyclotomicClassAction ℤ_[p] (p ^ r) K (-1)) := by
  have hp : p ≠ 2 := by
    rintro rfl
    exact PadicInt.not_isUnit_two (isUnit_of_invertible _)
  apply LinearMap.ext
  intro x
  have hx : ∑ i ∈ Finset.range (p - 1), cyclotomicClassProjector p r K ω i x = x := by
    rw [← LinearMap.sum_apply, sum_range_cyclotomicClassProjector hω, one_apply_eq_self]
  rw [LinearMap.sum_apply, Finset.sum_filter]
  conv_rhs => arg 2; rw [← hx]
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hc := Module.End.mem_eigenspace_iff.mp
    (cyclotomicClassEigenspace_le_eigenspace_neg_one hp hω i
      (cyclotomicClassProjector_apply_mem (r := r) ω i x))
  have hact : (ε • cyclotomicClassAction ℤ_[p] (p ^ r) K (-1))
      (cyclotomicClassProjector p r K ω i x) =
      (ε * (-1 : ℤ_[p]) ^ i) • cyclotomicClassProjector p r K ω i x := by
    rw [LinearMap.smul_apply, hc, smul_smul]
  conv_rhs => rw [← Module.End.smul_def]
  by_cases hi : (-1 : ℤ_[p]) ^ i = ε
  · rw [ite_eq_left hi, eq_comm, halfOneAdd_smul_eq_self_iff, Module.End.smul_def,
      hact, hi, ← sq, hε, one_smul]
  · have hneg : ε * (-1 : ℤ_[p]) ^ i = -1 := by
      rcases sq_eq_one_iff.mp hε with rfl | rfl <;>
        rcases Nat.even_or_odd i with h | h <;> simp [h.neg_one_pow] at hi ⊢
    rw [ite_eq_right hi, eq_comm, halfOneAdd_smul_eq_zero_iff, Module.End.smul_def,
      hact, hneg, neg_one_smul]

/-- The plus and minus parts are the sums of the even and odd components, respectively.
The summands are independent by `isInternal_cyclotomicClassEigenspace`. -/
theorem eigenspace_cyclotomicClassAction_neg_one_eq_iSup (hp : p ≠ 2)
    (hω : Function.Injective ω) {ε : ℤ_[p]} (hε : ε ^ 2 = 1) :
    (cyclotomicClassAction ℤ_[p] (p ^ r) K (-1)).eigenspace ε =
      ⨆ i ∈ Finset.range (p - 1), ⨆ (_ : (-1 : ℤ_[p]) ^ i = ε),
        cyclotomicClassEigenspace p r K ω i := by
  classical
  apply le_antisymm
  · intro x hx
    let _ := (PadicInt.isUnit_two hp).invertible
    have hfix : halfOneAdd ℤ_[p] (ε • cyclotomicClassAction ℤ_[p] (p ^ r) K (-1)) x = x := by
      rw [← Module.End.smul_def, halfOneAdd_smul_eq_self_iff, Module.End.smul_def,
        LinearMap.smul_apply, Module.End.mem_eigenspace_iff.mp hx, smul_smul, ← sq, hε, one_smul]
    rw [← sum_filter_cyclotomicClassProjector hω hε, LinearMap.sum_apply] at hfix
    rw [← hfix]
    refine Submodule.sum_mem _ fun i hi ↦ ?_
    obtain ⟨hir, his⟩ := Finset.mem_filter.mp hi
    exact Submodule.mem_iSup_of_mem i <| Submodule.mem_iSup_of_mem hir <|
      Submodule.mem_iSup_of_mem his (cyclotomicClassProjector_apply_mem ω i x)
  · refine iSup_le fun i ↦ iSup_le fun _ ↦ iSup_le fun hi ↦ ?_
    rw [← hi]
    exact cyclotomicClassEigenspace_le_eigenspace_neg_one hp hω i

end TauCeti
