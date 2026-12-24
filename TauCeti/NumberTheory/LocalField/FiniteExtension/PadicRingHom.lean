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
import TauCeti.NumberTheory.LocalField.FiniteExtension.Basic
import TauCeti.NumberTheory.Padics.FractionField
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

* `RingHom.valuation_residuePrime_mul_map_le_one`: a ring homomorphism `f : K →+* K'` sends an
  integral `x` to an element with `p · f x` integral.
* `RingHom.continuous_of_finitePadicExtension`: every ring homomorphism between finite extensions
  of `ℚ_[p]` is continuous.
* `RingHom.comp_algebraMap_of_finitePadicExtension`: every ring homomorphism between finite
  extensions of `ℚ_[p]` is `ℚ_[p]`-linear.
* `RingHom.toPadicAlgHom`: such a ring homomorphism, as a `ℚ_[p]`-algebra homomorphism.
* `RingEquiv.toPadicAlgEquiv`: a ring isomorphism between finite extensions of `ℚ_[p]`, as a
  `ℚ_[p]`-algebra isomorphism.
* `TauCeti.FinitePadicExtension.subsingleton_ringHom`: the structure map is the only ring
  homomorphism from `ℚ_[p]` to a finite extension of `ℚ_[p]`.
* `TauCeti.subsingleton_ringHom_padic_of_finiteDimensional`: the same uniqueness for a domain
  finite-dimensional over `ℚ_[p]`, which is automatically a field.

## References

* J. Neukirch, A. Schmidt and K. Wingberg, *Cohomology of number fields*, 2nd ed., footnote to
  (12.2.7), where the argument is given for automorphisms.
-/

public section

open Topology ValuativeRel IsNonarchimedeanLocalField

namespace TauCeti

variable {p : ℕ} [Fact p.Prime]
  {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [FinitePadicExtension K p]

private theorem valuation_residuePrime_mul_lt_one {x : K} (hx : valuation K x ≤ 1) :
    valuation K ((p : K) * x) < 1 := by
  rw [map_mul]
  exact mul_lt_one_of_lt_of_le (valuation_residuePrime_lt_one K p) hx

private theorem one_add_residuePrime_mul_ne_zero {x : K} (hx : valuation K x ≤ 1) :
    1 + (p : K) * x ≠ 0 := by
  rw [← (valuation K).ne_zero_iff,
    Valuation.map_one_add_of_lt _ (valuation_residuePrime_mul_lt_one hx)]
  exact one_ne_zero

/-- In a finite extension of `ℚ_[p]`, a principal unit `1 + p x` with `x` integral is an `n`-th
power for every `n` prime to `p`. -/
private theorem exists_pow_eq_one_add_residuePrime_mul {x : K} (hx : valuation K x ≤ 1) {n : ℕ}
    (hn : ¬ p ∣ n) : ∃ b : Kˣ, (b : K) ^ n = 1 + p * x := by
  have hmem : Units.mk0 _ (one_add_residuePrime_mul_ne_zero (p := p) hx) ∈ unitFiltration K 1 := by
    rw [unitFiltration_one, ValuationSubring.mem_principalUnitGroup_iff,
      ← (Valuation.isEquiv_valuation_valuationSubring (valuation K)).lt_one_iff_lt_one]
    simpa using valuation_residuePrime_mul_lt_one hx
  have hunit : IsUnit (n : 𝒪[K]) := by
    have := charP_residueField K p
    rw [IsLocalRing.isUnit_natCast_iff_not_dvd, ringChar.eq 𝓀[K] p]
    exact hn
  rw [← map_powMonoidHom_unitFiltration_succ_of_isUnit hunit 0] at hmem
  obtain ⟨b, -, hb⟩ := hmem
  exact ⟨b, by simpa using congrArg Units.val hb⟩

end TauCeti

namespace RingHom

open TauCeti

variable {p : ℕ} [Fact p.Prime]
  {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [FinitePadicExtension K p]
  {K' : Type*} [Field K'] [ValuativeRel K'] [TopologicalSpace K'] [IsNonarchimedeanLocalField K']

/-- **Ring homomorphisms are bounded on integers.** For a ring homomorphism `f : K →+* K'` from a
finite extension of `ℚ_[p]` to a nonarchimedean local field and an integral `x : K`, the element
`p · f x` of `K'` is integral. -/
theorem valuation_residuePrime_mul_map_le_one (f : K →+* K') {x : K} (hx : valuation K x ≤ 1) :
    valuation K' ((p : K') * f x) ≤ 1 := by
  -- `f (1 + p x)` has `n`-th roots in `K'` for every `n = p N + 1`, so it is a unit.
  have hval : valuation K' (f (1 + p * x)) = 1 := by
    refine valuation_eq_one_of_forall_exists_pow_eq
      (a := Units.mk0 _ ((map_ne_zero f).mpr (one_add_residuePrime_mul_ne_zero (p := p) hx)))
      fun N ↦ ⟨p * N + 1, ?_, ?_⟩
    · nlinarith [(Fact.out : p.Prime).one_lt]
    · obtain ⟨b, hb⟩ := exists_pow_eq_one_add_residuePrime_mul hx (n := p * N + 1)
        (by rw [Nat.dvd_add_right (dvd_mul_right p N)]; exact (Fact.out : p.Prime).not_dvd_one)
      exact ⟨Units.map f b, Units.ext (by simp [← hb])⟩
  have hsub : (p : K') * f x = f (1 + p * x) - 1 := by simp
  rw [hsub]
  exact Valuation.map_sub_le _ hval.le (by simp)

variable [FinitePadicExtension K' p]

variable (p) in
include p in
/-- **Automatic continuity.** Every ring homomorphism between finite extensions of `ℚ_[p]` is
continuous. -/
theorem continuous_of_finitePadicExtension (f : K →+* K') : Continuous f := by
  refine continuous_of_continuousAt_zero f ?_
  rw [ContinuousAt, map_zero]
  refine ((IsValuativeTopology.hasBasis_nhds_zero K).tendsto_iff
    (IsValuativeTopology.hasBasis_nhds_zero K')).mpr fun γ _ ↦ ?_
  obtain ⟨k, hk⟩ := exists_pow_lt₀ (valuation_residuePrime_lt_one K' p) γ
  have hp : valuation K (p : K) ≠ 0 := (valuation K).ne_zero_iff.mpr (NeZero.ne (p : K))
  refine ⟨Units.mk0 _ (pow_ne_zero (k + 1) hp), trivial, fun x hx ↦ ?_⟩
  -- Write `x = p ^ (k + 1) * y` with `y` integral.
  have hpK : ((p : K) ^ (k + 1)) ≠ 0 := pow_ne_zero _ (NeZero.ne (p : K))
  set y := x / (p : K) ^ (k + 1) with hy_def
  have hy : valuation K y ≤ 1 := by
    rw [map_div₀, map_pow]
    exact (div_le_one₀ (pow_pos (pos_iff_ne_zero.mpr hp) _)).mpr (le_of_lt (by simpa using hx))
  have hxy : f x = (p : K') ^ k * ((p : K') * f y) := by
    have hx_eq : x = (p : K) ^ (k + 1) * y := by rw [hy_def, mul_div_cancel₀ _ hpK]
    simp [hx_eq, pow_succ, mul_assoc]
  rw [Set.mem_ofPred_eq, hxy, map_mul, map_pow]
  exact (mul_le_of_le_one_right zero_le
    (f.valuation_residuePrime_mul_map_le_one (p := p) hy)).trans_lt hk

/-- **Ring homomorphisms are `ℚ_[p]`-linear.** Every ring homomorphism between finite extensions
of `ℚ_[p]` commutes with the structure maps from `ℚ_[p]`. -/
theorem comp_algebraMap_of_finitePadicExtension (f : K →+* K') :
    f.comp (algebraMap ℚ_[p] K) = algebraMap ℚ_[p] K' :=
  Padic.ringHom_ext_of_continuous
    ((continuous_of_finitePadicExtension p f).comp
      (continuous_algebraMap_of_valuativeExtension ℚ_[p] K))
    (continuous_algebraMap_of_valuativeExtension ℚ_[p] K')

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

namespace RingEquiv

open TauCeti

variable {p : ℕ} [Fact p.Prime]
  {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [FinitePadicExtension K p]
  {K' : Type*} [Field K'] [ValuativeRel K'] [TopologicalSpace K'] [IsNonarchimedeanLocalField K']
  [FinitePadicExtension K' p]

/-- A ring isomorphism between finite extensions of `ℚ_[p]`, as an isomorphism of
`ℚ_[p]`-algebras. -/
noncomputable def toPadicAlgEquiv (f : K ≃+* K') : K ≃ₐ[ℚ_[p]] K' :=
  AlgEquiv.ofCommutes f fun r ↦
    RingHom.congr_fun (RingHom.comp_algebraMap_of_finitePadicExtension (f : K →+* K')) r

@[simp]
theorem coe_toPadicAlgEquiv (f : K ≃+* K') : ⇑(toPadicAlgEquiv (p := p) f) = f := (rfl)

@[simp]
theorem toRingEquiv_toPadicAlgEquiv (f : K ≃+* K') :
    (toPadicAlgEquiv (p := p) f : K ≃+* K') = f :=
  (rfl)

end RingEquiv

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

namespace TauCeti

/-- There is only one ring homomorphism from `ℚ_[p]` to an integral domain finite-dimensional
over `ℚ_[p]`. The domain is automatically a field and needs no given topology. -/
theorem subsingleton_ringHom_padic_of_finiteDimensional (p : ℕ) [Fact p.Prime] (E : Type*)
    [CommRing E] [IsDomain E] [Algebra ℚ_[p] E] [FiniteDimensional ℚ_[p] E] :
    Subsingleton (ℚ_[p] →+* E) := by
  let _ := fieldOfFiniteDimensional ℚ_[p] E
  let _ := algebraicExtensionValuativeRel ℚ_[p] E
  let _ := algebraicExtensionNormedFieldTopology ℚ_[p] E
  have := finiteExtension_isNonarchimedeanLocalField ℚ_[p] E
  have := algebraicExtension_valuativeExtension ℚ_[p] E
  exact FinitePadicExtension.subsingleton_ringHom

end TauCeti
