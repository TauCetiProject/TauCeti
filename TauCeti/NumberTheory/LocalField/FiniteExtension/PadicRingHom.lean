/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.AbsoluteRamificationIndex
public import TauCeti.NumberTheory.LocalField.UnitFiltration.Pow.Basic
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.Topology.Algebra.Group.Neighborhood
import TauCeti.Topology.Algebra.ValuativeRel.ContinuousRingHom

/-!
# Ring homomorphisms between finite extensions of `ℚ_[p]`

Let `K` and `K'` be finite extensions of `ℚ_[p]`. This file shows that every ring homomorphism
`f : K →+* K'` is continuous and `ℚ_[p]`-linear, with no hypothesis on `f`. In particular a ring
isomorphism between finite extensions of `ℚ_[p]` is the same thing as an isomorphism of
`ℚ_[p]`-algebras, and as a continuous ring isomorphism, and `ℚ_[p]` has no ring endomorphism
other than the identity.

The argument is by divisibility of values. A principal unit `1 + p x` of `K`, `x` integral, is an
`n`-th power for every `n` prime to `p`, so `f (1 + p x)` has `n`-th roots in `K'` for arbitrarily
large `n`. Its normalized valuation is then divisible by arbitrarily large integers, hence zero,
so `f (1 + p x)` is a unit of `𝒪[K']` and `p · f x` is integral. Thus `f` maps `p ^ (k + 1) 𝒪[K]`
into `p ^ k 𝒪[K']`, which is continuity at `0`. The two continuous ring homomorphisms
`f ∘ algebraMap ℚ_[p] K` and `algebraMap ℚ_[p] K'` agree on the dense subfield `ℚ`, so they are
equal.

## Main results

* `TauCeti.valuation_eq_one_of_forall_exists_pow_eq`: in a nonarchimedean local field, a unit
  with `n`-th roots for arbitrarily large `n` has valuation one.
* `TauCeti.valuation_natCast_lt_one`: the residue prime `p` has valuation less than one.
* `TauCeti.valuation_natCast_mul_map_le_one`: a ring homomorphism `f : K →+* K'` sends an
  integral `x` to an element with `p · f x` integral.
* `RingHom.continuous_of_finitePadicExtension`: every ring homomorphism between finite extensions
  of `ℚ_[p]` is continuous.
* `RingHom.comp_algebraMap_of_finitePadicExtension`: every ring homomorphism between finite
  extensions of `ℚ_[p]` is `ℚ_[p]`-linear.
* `RingHom.toPadicAlgHom`: such a ring homomorphism, as a `ℚ_[p]`-algebra homomorphism.
* `TauCeti.FinitePadicExtension.subsingleton_ringHom`: the structure map is the only ring
  homomorphism from `ℚ_[p]` to a finite extension of `ℚ_[p]`.

## References

* J. Neukirch, A. Schmidt and K. Wingberg, *Cohomology of number fields*, 2nd ed., footnote to
  (12.2.7), where the argument is given for automorphisms.
-/

public section

open Topology ValuativeRel IsNonarchimedeanLocalField

namespace TauCeti

section Divisibility

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- In a nonarchimedean local field, a unit that has `n`-th roots for arbitrarily large `n` has
valuation one: its normalized valuation is an integer divisible by arbitrarily large
integers. -/
theorem valuation_eq_one_of_forall_exists_pow_eq {a : Kˣ}
    (h : ∀ N : ℕ, ∃ n, N < n ∧ ∃ b : Kˣ, b ^ n = a) : valuation K (a : K) = 1 := by
  rw [← normalizedValuation_eq_one_iff, ← toAdd_eq_zero]
  obtain ⟨n, hn, b, rfl⟩ := h (normalizedValuation K a).toAdd.natAbs
  rw [map_pow, toAdd_pow, nsmul_eq_mul] at hn ⊢
  exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (dvd_mul_right _ _) (by simpa using hn)

end Divisibility

variable {p : ℕ} [Fact p.Prime]
  {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [FinitePadicExtension K p]
  {K' : Type*} [Field K'] [ValuativeRel K'] [TopologicalSpace K'] [IsNonarchimedeanLocalField K']

variable (K p) in
/-- The residue prime `p` has valuation less than one in a finite extension of `ℚ_[p]`. -/
theorem valuation_natCast_lt_one : valuation K (p : K) < 1 := by
  have h := residuePrime_mem_maximalIdeal K p
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    Valuation.Integer.not_isUnit_iff_valuation_lt_one] at h
  simpa using h

/-- In a finite extension of `ℚ_[p]`, a principal unit `1 + p x` with `x` integral is an `n`-th
power for every `n` prime to `p`. -/
private theorem exists_pow_eq_one_add_natCast_mul {x : K} (hx : valuation K x ≤ 1) {n : ℕ}
    (hn : ¬ p ∣ n) : ∃ b : Kˣ, (b : K) ^ n = 1 + p * x := by
  have hlt : valuation K ((p : K) * x) < 1 := by
    rw [map_mul]
    exact mul_lt_one_of_lt_of_le (valuation_natCast_lt_one p K) hx
  have hu : (1 + (p : K) * x) ≠ 0 := by
    intro h
    rw [show (p : K) * x = -1 by linear_combination h, Valuation.map_neg, map_one] at hlt
    exact lt_irrefl _ hlt
  have hmem : Units.mk0 _ hu ∈ unitFiltration K 1 := by
    rw [unitFiltration_one, ValuationSubring.mem_principalUnitGroup_iff,
      ← (Valuation.isEquiv_valuation_valuationSubring (valuation K)).lt_one_iff_lt_one]
    simpa using hlt
  have hunit : IsUnit (n : 𝒪[K]) := by
    have := charP_residueField K p
    rw [IsLocalRing.isUnit_natCast_iff_not_dvd, ringChar.eq 𝓀[K] p]
    exact hn
  rw [← map_powMonoidHom_unitFiltration_succ_of_isUnit hunit 0] at hmem
  obtain ⟨b, -, hb⟩ := hmem
  exact ⟨b, by simpa using congrArg Units.val hb⟩

/-- **Ring homomorphisms are bounded on integers.** For a ring homomorphism `f : K →+* K'` from a
finite extension of `ℚ_[p]` to a nonarchimedean local field and an integral `x : K`, the element
`p · f x` of `K'` is integral. -/
theorem valuation_natCast_mul_map_le_one (f : K →+* K') {x : K} (hx : valuation K x ≤ 1) :
    valuation K' ((p : K') * f x) ≤ 1 := by
  have hu : (1 + (p : K) * x) ≠ 0 := by
    obtain ⟨b, hb⟩ := exists_pow_eq_one_add_natCast_mul hx (n := 1)
      (Fact.out : p.Prime).not_dvd_one
    exact hb ▸ pow_ne_zero _ b.ne_zero
  -- `f (1 + p x)` has `n`-th roots in `K'` for every `n = p N + 1`, so it is a unit.
  have hval : valuation K' (f (1 + p * x)) = 1 := by
    refine valuation_eq_one_of_forall_exists_pow_eq (a := Units.mk0 _ ((map_ne_zero f).mpr hu))
      fun N ↦ ⟨p * N + 1, ?_, ?_⟩
    · nlinarith [(Fact.out : p.Prime).one_lt]
    · obtain ⟨b, hb⟩ := exists_pow_eq_one_add_natCast_mul hx (n := p * N + 1)
        (by rw [Nat.dvd_add_right (dvd_mul_right p N)]; exact (Fact.out : p.Prime).not_dvd_one)
      exact ⟨Units.map f b, Units.ext (by simp [← hb])⟩
  have hsub : (p : K') * f x = f (1 + p * x) - 1 := by simp
  rw [hsub]
  exact Valuation.map_sub_le _ hval.le (by simp)

end TauCeti

namespace RingHom

open TauCeti

variable {p : ℕ} [Fact p.Prime]
  {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [FinitePadicExtension K p]
  {K' : Type*} [Field K'] [ValuativeRel K'] [TopologicalSpace K'] [IsNonarchimedeanLocalField K']
  [FinitePadicExtension K' p]

variable (p) in
include p in
/-- **Automatic continuity.** Every ring homomorphism between finite extensions of `ℚ_[p]` is
continuous. -/
theorem continuous_of_finitePadicExtension (f : K →+* K') : Continuous f := by
  refine continuous_of_continuousAt_zero f ?_
  rw [ContinuousAt, map_zero]
  refine ((IsValuativeTopology.hasBasis_nhds_zero K).tendsto_iff
    (IsValuativeTopology.hasBasis_nhds_zero K')).mpr fun γ _ ↦ ?_
  obtain ⟨k, hk⟩ := exists_pow_lt₀ (valuation_natCast_lt_one p K') γ
  have hp : valuation K (p : K) ≠ 0 := (valuation K).ne_zero_iff.mpr (NeZero.ne (p : K))
  refine ⟨Units.mk0 _ (pow_ne_zero (k + 1) hp), trivial, fun x hx ↦ ?_⟩
  -- Write `x = p ^ (k + 1) * y` with `y` integral.
  have hpK : ((p : K) ^ (k + 1)) ≠ 0 := pow_ne_zero _ (NeZero.ne (p : K))
  set y := x / (p : K) ^ (k + 1)
  have hy : valuation K y ≤ 1 := by
    rw [map_div₀, map_pow]
    exact (div_le_one₀ (pow_pos (pos_iff_ne_zero.mpr hp) _)).mpr (le_of_lt (by simpa using hx))
  have hxy : f x = (p : K') ^ k * ((p : K') * f y) := by
    rw [← mul_assoc, ← pow_succ, ← map_natCast f, ← map_pow, ← map_mul, mul_div_cancel₀ _ hpK]
  rw [Set.mem_ofPred_eq, hxy, map_mul, map_pow]
  exact (mul_le_of_le_one_right zero_le
    (valuation_natCast_mul_map_le_one (p := p) f hy)).trans_lt hk

/-- **Ring homomorphisms are `ℚ_[p]`-linear.** Every ring homomorphism between finite extensions
of `ℚ_[p]` commutes with the structure maps from `ℚ_[p]`: the two continuous ring homomorphisms
`ℚ_[p] → K'` agree on the dense subfield `ℚ`. -/
theorem comp_algebraMap_of_finitePadicExtension (f : K →+* K') :
    f.comp (algebraMap ℚ_[p] K) = algebraMap ℚ_[p] K' := by
  refine DFunLike.coe_injective ((Padic.denseRange_ratCast p).equalizer
    ((continuous_of_finitePadicExtension p f).comp
      (continuous_algebraMap_of_valuativeExtension ℚ_[p] K))
    (continuous_algebraMap_of_valuativeExtension ℚ_[p] K') (funext fun q ↦ ?_))
  simp

/-- A ring homomorphism between finite extensions of `ℚ_[p]`, as a homomorphism of
`ℚ_[p]`-algebras. -/
def toPadicAlgHom (f : K →+* K') : K →ₐ[ℚ_[p]] K' where
  __ := f
  commutes' r := RingHom.congr_fun (comp_algebraMap_of_finitePadicExtension f) r

@[simp]
theorem coe_toPadicAlgHom (f : K →+* K') : ⇑(toPadicAlgHom (p := p) f) = f := (rfl)

@[simp]
theorem toRingHom_toPadicAlgHom (f : K →+* K') : (toPadicAlgHom (p := p) f : K →+* K') = f :=
  (rfl)

end RingHom

namespace TauCeti.FinitePadicExtension

variable {p : ℕ} [Fact p.Prime]
  {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [FinitePadicExtension K p]

/-- The structure map is the only ring homomorphism from `ℚ_[p]` to a finite extension of
`ℚ_[p]`. In particular `ℚ_[p]` has no ring endomorphism other than the identity. -/
instance subsingleton_ringHom : Subsingleton (ℚ_[p] →+* K) where
  allEq f g := by
    have hf := RingHom.comp_algebraMap_of_finitePadicExtension (p := p) (K := ℚ_[p]) f
    have hg := RingHom.comp_algebraMap_of_finitePadicExtension (p := p) (K := ℚ_[p]) g
    rw [Algebra.algebraMap_self, RingHom.comp_id] at hf hg
    rw [hf, hg]

end TauCeti.FinitePadicExtension
