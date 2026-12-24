/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.RingHoms
public import TauCeti.Algebra.AddCircle
public import TauCeti.Algebra.GroupAction.TypeTags
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Character
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Over
public import TauCeti.RingTheory.Valuation.Ramification.DecompositionGroup.Basic
import TauCeti.Algebra.Algebra.Units.Action
import TauCeti.Algebra.BigOperators.GroupWithZero.Units
import TauCeti.Data.ZMod.Pow
import TauCeti.FieldTheory.IsAlgClosed.Units
import TauCeti.NumberTheory.Cyclotomic.Place.Frobenius
import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.AboveLevel
import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.CyclotomicInertia
import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.Tame.Generator
import TauCeti.NumberTheory.Padics.HeightOneSpectrum.Norm
import TauCeti.RingTheory.RootsOfUnity.ZMod
import TauCeti.RingTheory.Valuation.Basic
import TauCeti.RingTheory.Valuation.Ramification.DecompositionGroup.InertiaSubgroup

/-!
# Exponents of roots of unity for Kolyvagin's cocycles

Let `L` be a field and `ζ ∈ Lˣ` a primitive `m`-th root of unity. This file sets up the arithmetic
of `m`-th roots of unity in `Lˣ` used to build Kolyvagin's cocycles, with the group of units written
additively. The definitions are for any field `L`, with `Gal(L/K)` acting; the results on places
above a rational prime are for `L = Ω`, the algebraic closure of `ℚ`.

* `TauCeti.GaloisRep.Kolyvagin.rootHom`: `t ↦ ζᵗ` from `ℤ/m` to `Additive Lˣ`.
* `TauCeti.GaloisRep.Kolyvagin.commutatorLog γ y g`: the exponent `t` with
  `γ y / (g γ g⁻¹) y = ζᵗ`.
* `TauCeti.GaloisRep.Kolyvagin.principalUnits A`: the principal units at a valuation subring `A`
  of `L`.

## Main results

* `TauCeti.GaloisRep.Kolyvagin.nsmul_eq_sub_of_rootHom_eq`: the cocycle rule for the exponents.
* `TauCeti.GaloisRep.Kolyvagin.isLocallyConstant_commutatorLog`: the exponents are locally constant
  in `g`.
* `TauCeti.GaloisRep.Kolyvagin.eq_of_rootHom_sub_mem_principalUnits`: `m`-th roots of unity stay
  distinct modulo a place where `m` is a unit.
* `TauCeti.GaloisRep.Kolyvagin.exists_mem_inertiaGroup_nsmul_add_eq`: inertia at a place above `q`
  acts on `ℚ/ℤ`, through the cyclotomic character, by any prescribed unit on the `q`-torsion.
* `TauCeti.GaloisRep.Kolyvagin.sum_sub_mem_principalUnits`: the congruence between Frobenius and
  inertia at a place above `q` behind Kolyvagin's relation.
* `TauCeti.GaloisRep.Kolyvagin.exists_mem_inertiaGroup_smul_sub_eq`: at a place above `p`, some
  element of inertia moves an `m`-th root of `p` by `ζ`.

## References

* K. Rubin, *Kolyvagin's system of Gauss sums*, Arithmetic Algebraic Geometry (Texel 1989),
  Progr. Math. 89 (1991), 309–324, for the relation between Frobenius and inertia.

## Provenance

Adapted from the first half of `src/Lib/Cyclotomic/Kolyvagin/DerivativeCocycles.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC), which descends from grh-lean (https://github.com/lsernau/grh-lean,
commit `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC). There
the units of `Ω` are a type of their own with a Galois representation, and places are bundled
structures; here the action is `Additive.distribMulAction` and places are valuation subrings of `Ω`.
-/

public section

open IsDedekindDomain NumberField Rat.HeightOneSpectrum

namespace TauCeti.GaloisRep.Kolyvagin

/-! ### The exponents of roots of unity -/

section General

variable {K L : Type*} [Field K] [Field L] [Algebra K L] {m : ℕ} [NeZero m] {ζ : Lˣ}
  (hζ : IsPrimitiveRoot ζ m)

/-- `t ↦ ζᵗ` from `ℤ/m` to `Lˣ`, written additively. -/
noncomputable def rootHom : ZMod m →+ Additive Lˣ :=
  (rootsOfUnity m L).subtype.toAdditive.comp hζ.zmodEquivRootsOfUnity.toAddMonoidHom

/-- The class of an integer `i` goes to `ζⁱ`. -/
@[simp]
theorem rootHom_intCast (i : ℤ) : rootHom hζ (i : ZMod m) = i • Additive.ofMul ζ := by
  simp [rootHom, hζ.coe_zmodEquivRootsOfUnity_apply_intCast]

/-- The class of a natural number `i` goes to `ζⁱ`. -/
@[simp]
theorem rootHom_natCast (i : ℕ) : rootHom hζ (i : ZMod m) = i • Additive.ofMul ζ := by
  simpa using rootHom_intCast hζ i

/-- The class of `1` goes to `ζ`. -/
@[simp]
theorem rootHom_one : rootHom hζ 1 = Additive.ofMul ζ := by
  simpa using rootHom_natCast hζ 1

include hζ in
theorem rootHom_injective : Function.Injective (rootHom hζ) :=
  Subtype.val_injective.comp hζ.zmodEquivRootsOfUnity.injective

include hζ in
/-- The `m`-torsion of `Lˣ` is the image of `t ↦ ζᵗ`. -/
theorem exists_rootHom_eq {u : Additive Lˣ} (hu : m • u = 0) :
    ∃ t, rootHom hζ t = u := by
  have hmem : u.toMul ∈ rootsOfUnity m L := by
    rw [mem_rootsOfUnity, ← toMul_nsmul, hu, toMul_zero]
  obtain ⟨t, ht⟩ := hζ.zmodEquivRootsOfUnity.surjective (Additive.ofMul ⟨u.toMul, hmem⟩)
  exact ⟨t, by simp [rootHom, ht]⟩

include hζ in
@[simp]
theorem nsmul_rootHom (t : ZMod m) : m • rootHom hζ t = 0 := by
  rw [← map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul, map_zero]

/-- The exponent `t` with `γ y / (g γ g⁻¹) y = ζᵗ`, when this quotient is an `m`-th root of unity
(and an unspecified value otherwise). -/
noncomputable def commutatorLog (γ : Gal(L/K)) (y : Additive Lˣ) (g : Gal(L/K)) : ZMod m :=
  Function.invFun (rootHom hζ) (γ • y - (g * γ * g⁻¹) • y)

theorem rootHom_commutatorLog {γ g : Gal(L/K)} {y : Additive Lˣ}
    (h : m • (γ • y - (g * γ * g⁻¹) • y) = 0) :
    rootHom hζ (commutatorLog hζ γ y g) = γ • y - (g * γ * g⁻¹) • y :=
  Function.invFun_eq (exists_rootHom_eq hζ h)

@[simp]
theorem commutatorLog_self (γ : Gal(L/K)) (y : Additive Lˣ) :
    commutatorLog hζ γ y γ = 0 := by
  have h : γ • y - (γ * γ * γ⁻¹) • y = 0 := by
    rw [mul_inv_cancel_right, sub_self]
  rw [commutatorLog, h, ← map_zero (rootHom hζ)]
  exact Function.leftInverse_invFun (rootHom_injective hζ) 0

/-- `g ↦ commutatorLog γ y g` is locally constant, as the orbit map `g ↦ (g γ g⁻¹) y` is. -/
theorem isLocallyConstant_commutatorLog [Algebra.IsIntegral K L] (γ : Gal(L/K)) (y : Additive Lˣ) :
    IsLocallyConstant (commutatorLog hζ γ y) := by
  have h_val : IsLocallyConstant fun g : Gal(L/K) ↦ (g * γ * g⁻¹) (y.toMul : L) :=
    (Algebra.IsIntegral.isIntegral (R := K) (y.toMul : L)).isLocallyConstant_apply.comp_continuous
      (by fun_prop)
  have h_orbit : IsLocallyConstant fun g : Gal(L/K) ↦ (g * γ * g⁻¹) • y :=
    .desc _ (fun z : Additive Lˣ ↦ (z.toMul : L)) h_val fun _ _ h ↦
      Additive.toMul.injective (Units.ext (by simpa only [AlgEquiv.coe_toMul_smul] using h))
  exact h_orbit.comp fun z ↦ Function.invFun (rootHom hζ) (γ • y - z)

/-- The principal units at a valuation subring `A` of `L`, inside the additive group of units. -/
noncomputable def principalUnits (A : ValuationSubring L) : AddSubgroup (Additive Lˣ) :=
  Subgroup.toAddSubgroup A.principalUnitGroup

theorem mem_principalUnits {A : ValuationSubring L} {x : Additive Lˣ} :
    x ∈ principalUnits A ↔ A.valuation ((x.toMul : L) - 1) < 1 :=
  A.mem_principalUnitGroup_iff _

/-- Let `g` act as the `a`-th power modulo `A`, and let `uᵏ` be a unit at `A`, `k ≠ 0`. Then
`g u / uᵃ` is a principal unit at `A`. -/
theorem smul_sub_nsmul_mem_principalUnits_of_isFrob {A : ValuationSubring L} {a k : ℕ} (hk : k ≠ 0)
    {g : Gal(L/K)} (hg : A.IsFrob Gal(L/K) a g) {u : Additive Lˣ}
    (hu : A.valuation ((k • u).toMul : L) = 1) : g • u - a • u ∈ principalUnits A := by
  have h_unit : A.valuation (u.toMul : L) = 1 := by
    rw [toMul_nsmul, Units.val_pow_eq_pow_val, map_pow] at hu
    exact (pow_eq_one_iff_of_nonneg zero_le hk).mp hu
  have h_cong := ValuationSubring.IsFrob.valuation_smul_sub_pow_lt_one _ A hg (u.toMul : L)
    h_unit.le
  have hne : ((u.toMul : L) ^ a) ≠ 0 := pow_ne_zero _ (Units.ne_zero _)
  rw [mem_principalUnits, toMul_sub, toMul_nsmul, Units.val_div_eq_div_val,
    AlgEquiv.coe_toMul_smul, Units.val_pow_eq_pow_val,
    div_sub_one hne, map_div₀, map_pow, h_unit, one_pow, div_one]
  simpa [AlgEquiv.smul_def] using h_cong

include hζ in
/-- Roots of unity of order prime to the residue characteristic stay distinct modulo a place: if
`m` is a unit at `A` and `ζ^{a - b}` is a principal unit at `A`, then `a = b`. -/
theorem eq_of_rootHom_sub_mem_principalUnits {A : ValuationSubring L}
    (hm : A.valuation (m : L) = 1) {a b : ZMod m} (h : rootHom hζ (a - b) ∈ principalUnits A) :
    a = b := by
  have hpow : ((rootHom hζ (a - b)).toMul : L) ^ m = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← toMul_nsmul, nsmul_rootHom, toMul_zero, Units.val_one]
  have h1 := A.valuation.eq_of_pow_eq_one_of_sub_lt_one hpow (one_pow m) hm
    (mem_principalUnits.mp h)
  rw [← sub_eq_zero]
  apply rootHom_injective hζ
  rw [map_zero]
  exact Additive.toMul.injective (Units.ext (by rw [h1, toMul_zero, Units.val_one]))

open scoped Pointwise in
/-- `x` is a principal unit at `δ • A` exactly when `δ⁻¹ x` is one at `A`. -/
theorem mem_principalUnits_smul_iff {A : ValuationSubring L} {δ : Gal(L/K)}
    {x : Additive Lˣ} : x ∈ principalUnits (δ • A) ↔ δ⁻¹ • x ∈ principalUnits A := by
  have e : ((x.toMul : Lˣ) : L) - 1 = δ • ((((δ⁻¹ • x).toMul : Lˣ) : L) - 1) := by
    rw [AlgEquiv.smul_def, map_sub, map_one, ← AlgEquiv.coe_toMul_smul, smul_inv_smul]
  rw [mem_principalUnits, mem_principalUnits, ← A.mem_nonunits_iff, ← (δ • A).mem_nonunits_iff, e,
    ValuationSubring.smul_mem_nonunits_pointwise_smul_iff]

end General

section CocycleRule

variable {K : Type*} [Field K] {m : ℕ} [NeZero m] [NeZero (m : K)] {ζ : (AlgebraicClosure K)ˣ}
  (hζ : IsPrimitiveRoot ζ m)

/-- **The cocycle rule** for the exponents. Let `g` act on the `m`-th roots of unity by `a`, and let
`g y / y'` be an `m`-th root of unity. If `ζᵗ = γ y / (g' γ g'⁻¹) y`,
`ζˢ = γ y' / (g g' γ (g g')⁻¹) y'` and `ζ^{s'} = γ y' / (g γ g⁻¹) y'`, then `a t = s - s'`. -/
theorem nsmul_eq_sub_of_rootHom_eq {γ g g' : Gal(AlgebraicClosure K/K)}
    {y y' : Additive (AlgebraicClosure K)ˣ} {a : ℕ} {t s s' : ZMod m}
    (hg : (localModularCyclotomicCharacter K m g : ZMod m) = a)
    (hgy : m • (g • y - y') = 0)
    (ht : rootHom hζ t = γ • y - (g' * γ * g'⁻¹) • y)
    (hs : rootHom hζ s = γ • y' - (g * g' * γ * (g * g')⁻¹) • y')
    (hs' : rootHom hζ s' = γ • y' - (g * γ * g⁻¹) • y') :
    a • t = s - s' := by
  apply rootHom_injective hζ
  have g_pow : g • rootHom hζ t = a • rootHom hζ t := by
    rw [smul_eq_val_localModularCyclotomicCharacter_nsmul g (nsmul_rootHom hζ t), hg,
      val_natCast_nsmul (nsmul_rootHom hζ t)]
  set w := g • y - y' with hw
  have hy' : y' = g • y - w := by rw [hw]; abel
  have c1 := (conj_smul_eq_smul_of_nsmul_eq_zero γ g hgy).symm
  have c2 := (conj_smul_eq_smul_of_nsmul_eq_zero γ (g * g') hgy).symm
  have h1 : (g * γ * g⁻¹) • g • y = g • γ • y := by
    rw [← mul_smul, ← mul_smul, inv_mul_cancel_right]
  have h2 : (g * g' * γ * (g * g')⁻¹) • g • y = g • (g' * γ * g'⁻¹) • y := by
    rw [← mul_smul, ← mul_smul]
    congr 1
    group
  rw [map_nsmul, ← g_pow, map_sub (rootHom hζ), ht, hs, hs', smul_sub g, ← h1, ← h2, hy']
  simp only [smul_sub]
  rw [← c1, ← c2]
  abel

end CocycleRule

/-! ### Places of the algebraic closure of `ℚ` -/

local notation "Ω" => AlgebraicClosure ℚ

/-- `χ M` is the cyclotomic character mod `M` on `Gal(Ω/ℚ)`. -/
local notation "χ" => localModularCyclotomicCharacter ℚ

variable {m : ℕ} [NeZero m] {ζ : Ωˣ} (hζ : IsPrimitiveRoot ζ m)

/-- Let `A` lie above the prime `q` and let `M` be a unit at `A`. For a unit `v` mod `q` some
element `τ` of the inertia group of `A` acts on `ℚ/ℤ`, through its cyclotomic character mod
`q M`, by `x + v u / q ↦ x + u / q` on the `M`-torsion. -/
theorem exists_mem_inertiaGroup_nsmul_add_eq {A : ValuationSubring Ω} {q : ℕ}
    [Fact q.Prime] {M : ℕ} [NeZero M] (hq : A.valuation (q : Ω) < 1) (hM : A.valuation (M : Ω) = 1)
    (v : (ZMod q)ˣ) :
    ∃ τ ∈ A.inertiaGroup Gal(Ω/ℚ), ∀ x : AddCircle (1 : ℚ), M • x = 0 → ∀ u : ZMod q,
      (χ (q * M) τ : ZMod (q * M)).val • (x + ZMod.toRatAddCircle q (v * u)) =
        x + ZMod.toRatAddCircle q u := by
  have hq1 : ¬(q : ℤ) ∣ ((v⁻¹ : (ZMod q)ˣ) : ZMod q).val := by
    rw [Int.natCast_dvd_natCast, ← ZMod.natCast_eq_zero_iff, ZMod.natCast_val, ZMod.cast_id]
    exact Units.ne_zero _
  obtain ⟨τ, hτ, hτc⟩ :=
    ValuationSubring.exists_mem_inertiaSubgroup_coe_cyclotomicCharacter_eq_intCast hq hq1
  rw [← ValuationSubring.inertiaGroup_algEquiv_eq_map_inertiaSubgroup] at hτ
  refine ⟨τ, hτ, fun x hx u ↦ ?_⟩
  obtain ⟨b, rfl⟩ := ZMod.exists_toRatAddCircle_eq_of_nsmul_eq_zero _ hx
  -- the character of `τ` is `1` mod `M` and `v⁻¹` mod `q`
  have cyc_M : (χ M τ : ZMod M) = (1 : ℕ) := by
    rw [Nat.cast_one]
    exact congrArg Units.val ((localModularCyclotomicCharacter_apply ℚ M τ).trans
      (ValuationSubring.modularCyclotomicCharacter_eq_one_of_mem_inertiaGroup hτ
        (HasEnoughRootsOfUnity.natCard_rootsOfUnity Ω M) hM))
  have cyc_q : (χ q τ : ZMod q) = ((v⁻¹ : (ZMod q)ˣ) : ZMod q).val := by
    have h1 : (χ (q ^ 1) τ : ZMod (q ^ 1)) = ((v⁻¹ : (ZMod q)ˣ) : ZMod q).val := by
      have hc := (congrArg Units.val (localCyclotomicCharacter_apply q ℚ τ)).trans hτc
      refine (toZModPow_localCyclotomicCharacter ℚ (k := 1) τ).symm.trans ?_
      exact (congrArg _ hc).trans (by rw [map_intCast, Int.cast_natCast])
    exact coe_localModularCyclotomicCharacter_eq_of_dvd (dvd_pow_self q one_ne_zero) h1
  set c := (χ (q * M) τ : ZMod (q * M)).val
  have hcM : (c : ZMod M) = 1 := by
    rw [← Nat.cast_one, ← coe_localModularCyclotomicCharacter_eq_of_dvd (dvd_mul_left M q) (σ := τ)
      (ZMod.natCast_zmod_val _).symm]
    exact cyc_M
  have hcq : (c : ZMod q) = ((v⁻¹ : (ZMod q)ˣ) : ZMod q) := by
    rw [coe_localModularCyclotomicCharacter_eq_of_dvd (dvd_mul_right q M) (σ := τ)
      (ZMod.natCast_zmod_val _).symm] at cyc_q
    rw [cyc_q, ZMod.natCast_zmod_val]
  rw [nsmul_add, ZMod.nsmul_toRatAddCircle, ZMod.nsmul_toRatAddCircle, hcM, one_mul, hcq,
    ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]

section Telescoping

variable {q : ℕ} [Fact q.Prime] {A : ValuationSubring Ω} {τ φ : Gal(Ω/ℚ)}
  {Y : ZMod q → Additive Ωˣ} {v : (ZMod q)ˣ} {lg : (ZMod q)ˣ → ℤ}

/-- Let `τ` lie in the inertia group of `A` and `φ` be a `q`-Frobenius at `A`. Let the `Y b` have
`m`-th powers that are units at `A` and congruent to each other modulo `A`, and let
`lg (v u) ≡ lg u + 1 mod m`. Then `∏_b Y b / φ (Y 0) · ∏_u (τ Y(v u) / Y u) ^ lg u` is a principal
unit at `A`. -/
private theorem telescoping_mem_principalUnits (hτ : A.IsFrob Gal(Ω/ℚ) 1 τ)
    (hφ : A.IsFrob Gal(Ω/ℚ) q φ) (h_unit : ∀ b, A.valuation ((m • Y b).toMul : Ω) = 1)
    (h_cong : ∀ b, m • (Y b - Y 0) ∈ principalUnits A)
    (hlg : ∀ u : (ZMod q)ˣ, (m : ℤ) ∣ lg (v * u) - lg u - 1) :
    ∑ b, Y b - φ • Y 0 + ∑ u : (ZMod q)ˣ, lg u • (τ • Y (v * u) - Y u) ∈ principalUnits A := by
  choose k hk using hlg
  have inertia (b : ZMod q) : τ • Y b - 1 • Y b ∈ principalUnits A :=
    smul_sub_nsmul_mem_principalUnits_of_isFrob (NeZero.ne m) hτ (h_unit b)
  have frobenius : φ • Y 0 - q • Y 0 ∈ principalUnits A :=
    smul_sub_nsmul_mem_principalUnits_of_isFrob (NeZero.ne m) hφ (h_unit 0)
  have h_mem : ∑ u : (ZMod q)ˣ, (lg u • (τ • Y (v * u) - 1 • Y (v * u)) -
      k u • m • (Y (v * u) - Y 0)) - (φ • Y 0 - q • Y 0) ∈ principalUnits A :=
    sub_mem (sum_mem fun u _ ↦ sub_mem (zsmul_mem (inertia (v * u)) (lg u))
      (zsmul_mem (h_cong (v * u)) (k u))) frobenius
  convert h_mem using 1
  have hk' (u : (ZMod q)ˣ) : k u • m • (Y (v * u) - Y 0) =
      (lg (v * u) - lg u - 1) • (Y (v * u) - Y 0) := by
    rw [hk u, mul_comm (m : ℤ) (k u), ← smul_smul, natCast_zsmul]
  have hre (f : (ZMod q)ˣ → Additive Ωˣ) : ∑ u, f (v * u) = ∑ u, f u :=
    Fintype.sum_equiv (Equiv.mulLeft v) _ _ fun _ ↦ rfl
  have hcard : Fintype.card (ZMod q)ˣ = q - 1 := ZMod.card_units q
  have hq1 : 1 ≤ q := (Fact.out : q.Prime).one_le
  simp only [hk', one_smul, smul_sub, sub_smul, Finset.sum_sub_distrib,
    Fintype.sum_eq_add_sum_units (fun b ↦ Y b)]
  have r1 : ∑ x : (ZMod q)ˣ, lg (v * x) • Y (↑v * ↑x) = ∑ x, lg x • Y x := by
    simpa only [Units.val_mul] using hre fun u ↦ lg u • Y u
  have r2 : ∑ x : (ZMod q)ˣ, Y (↑v * ↑x) = ∑ x : (ZMod q)ˣ, Y x := by
    simpa only [Units.val_mul] using hre fun u ↦ Y u
  have r3 : ∑ x : (ZMod q)ˣ, lg (v * x) • Y 0 = ∑ x, lg x • Y 0 := hre fun u ↦ lg u • Y 0
  rw [r1, r2, r3]
  simp only [Finset.sum_const, Finset.card_univ, hcard, zsmul_sub, Finset.sum_sub_distrib]
  rw [show q • Y 0 = (q - 1) • Y 0 + Y 0 by rw [← succ_nsmul, Nat.sub_add_cancel hq1]]
  abel

variable (τ φ Y v lg) in
/-- The telescoping product `∏_b Y b / (δφδ⁻¹)(Y 0) · ∏_u ((δτδ⁻¹) Y(v u) / Y u) ^ lg u`. -/
private noncomputable def telescopingQuotient (δ : Gal(Ω/ℚ)) : Additive Ωˣ :=
  ∑ b, Y b - (δ * φ * δ⁻¹) • Y 0 + ∑ u : (ZMod q)ˣ, lg u • ((δ * τ * δ⁻¹) • Y (v * u) - Y u)

open scoped Pointwise in
/-- For every `δ`, `δ⁻¹ (W δ)` is a principal unit at `A`, for the telescoping product `W δ` of
`τ` and `φ` conjugated by `δ`. -/
private theorem inv_smul_telescopingQuotient_mem (hq : A.valuation (q : Ω) < 1)
    (hτ : A.IsFrob Gal(Ω/ℚ) 1 τ) (hφ : A.IsFrob Gal(Ω/ℚ) q φ)
    (h_unit : ∀ A' : ValuationSubring Ω, A'.valuation (q : Ω) < 1 →
      ∀ b, A'.valuation ((m • Y b).toMul : Ω) = 1)
    (h_cong : ∀ A' : ValuationSubring Ω, A'.valuation (q : Ω) < 1 →
      ∀ b, m • (Y b - Y 0) ∈ principalUnits A')
    (hlg : ∀ u : (ZMod q)ˣ, (m : ℤ) ∣ lg (v * u) - lg u - 1) (δ : Gal(Ω/ℚ)) :
    δ⁻¹ • telescopingQuotient τ φ Y v lg δ ∈ principalUnits A := by
  have hqδ : (δ • A).valuation (q : Ω) < 1 :=
    isAboveLevel_iff.mp ((isAboveLevel_smul_iff δ).mpr (isAboveLevel_iff.mpr hq))
  exact mem_principalUnits_smul_iff.mp (telescoping_mem_principalUnits
    (ValuationSubring.IsFrob.conj _ A hτ δ) (ValuationSubring.IsFrob.conj _ A hφ δ)
    (h_unit _ hqδ) (h_cong _ hqδ) hlg)

/-- If `φ (Y 0) / y` and `τ Y(v u) / Y u` are `m`-th roots of unity, conjugating by `φ` and `τ`
does not change how `γ` acts on them, which gives
`∏_u (γ Y u / τγτ⁻¹ Y u) ^ lg u / (γ y / φγφ⁻¹ y) = γ (W 1) / γ (W γ⁻¹)`. -/
private theorem sum_sub_eq_sub_telescopingQuotient (γ : Gal(Ω/ℚ)) {y : Additive Ωˣ}
    (hφY : m • (φ • Y 0 - y) = 0)
    (hτY : ∀ u : ZMod q, m • (τ • Y (v * u) - Y u) = 0) :
    ∑ u : (ZMod q)ˣ, lg u • (γ • Y u - (τ * γ * τ⁻¹) • Y u) -
        (γ • y - (φ * γ * φ⁻¹) • y) =
      γ • telescopingQuotient τ φ Y v lg 1 - γ • telescopingQuotient τ φ Y v lg γ⁻¹ := by
  have h_conj_τ (u : (ZMod q)ˣ) : γ • (τ • Y (v * u) - Y u) =
      (τ * γ * τ⁻¹) • (τ • Y (v * u) - Y u) :=
    (conj_smul_eq_smul_of_nsmul_eq_zero γ τ (hτY u)).symm
  have h_conj_φ := (conj_smul_eq_smul_of_nsmul_eq_zero γ φ hφY).symm
  simp only [smul_sub, ← mul_smul] at h_conj_τ h_conj_φ
  simp only [telescopingQuotient, smul_add, smul_sub, Finset.smul_sum, smul_comm γ (lg _),
    ← mul_smul, one_mul, inv_one, mul_one, inv_inv]
  have e1 : ∀ u : (ZMod q)ˣ, lg u • (γ • Y u - (τ * γ * τ⁻¹) • Y u) =
      lg u • ((γ * τ) • Y (v * u) - (τ * γ * τ⁻¹ * τ) • Y (v * u)) := by
    intro u
    congr 1
    have := h_conj_τ u
    rw [sub_eq_sub_iff_sub_eq_sub] at this
    exact this.symm
  simp only [inv_mul_cancel_right] at e1 h_conj_φ
  rw [Finset.sum_congr rfl fun u _ ↦ e1 u]
  simp only [← mul_assoc, mul_inv_cancel, one_mul]
  have hφ' : (φ * γ) • Y 0 = (γ * φ) • Y 0 - γ • y + (φ * γ * φ⁻¹) • y := by
    rw [h_conj_φ]; abel
  rw [hφ']
  simp only [zsmul_sub, Finset.sum_sub_distrib]
  abel

/-- Let `Y` be a family whose `m`-th powers are units congruent to each other at the places above
`q`, let `τ` and `φ` be an inertia element and a Frobenius at `A`, let `v` be a unit mod `q` and let
`lg (v u) ≡ lg u + 1 mod m`. If moreover `φ (Y 0) / y` and `τ Y(v u) / Y u` are `m`-th roots
of unity and `(∏_b Y b / y) ^ m` is a root of unity, then
`∏_u (γ Y u / τγτ⁻¹ Y u) ^ lg u / (γ y / φγφ⁻¹ y)` is a principal unit at `A`. -/
theorem sum_sub_mem_principalUnits (γ : Gal(Ω/ℚ)) (hq : A.valuation (q : Ω) < 1)
    (hτ : A.IsFrob Gal(Ω/ℚ) 1 τ) (hφ : A.IsFrob Gal(Ω/ℚ) q φ)
    (h_unit : ∀ A' : ValuationSubring Ω, A'.valuation (q : Ω) < 1 →
      ∀ b, A'.valuation ((m • Y b).toMul : Ω) = 1)
    (h_cong : ∀ A' : ValuationSubring Ω, A'.valuation (q : Ω) < 1 →
      ∀ b, m • (Y b - Y 0) ∈ principalUnits A')
    (hlg : ∀ u : (ZMod q)ˣ, (m : ℤ) ∣ lg (v * u) - lg u - 1) {y : Additive Ωˣ}
    (hφY : m • (φ • Y 0 - y) = 0)
    (hτY : ∀ u : ZMod q, m • (τ • Y (v * u) - Y u) = 0)
    (h_dist : IsOfFinAddOrder (m • (∑ b, Y b - y))) :
    ∑ u : (ZMod q)ˣ, lg u • (γ • Y u - (τ * γ * τ⁻¹) • Y u) -
        (γ • y - (φ * γ * φ⁻¹) • y) ∈ principalUnits A := by
  have W_mem (δ : Gal(Ω/ℚ)) :=
    inv_smul_telescopingQuotient_mem hq hτ hφ h_unit h_cong hlg δ
  obtain ⟨k, k_pos, hk⟩ := h_dist.exists_nsmul_eq_zero
  have : NeZero k := NeZero.of_pos k_pos
  have h_diff : k • m • (∑ b, Y b - y) - k • m • (φ • Y 0 - y) = 0 := by
    rw [hk, hφY, smul_zero, sub_zero]
  have root : (k * m) • telescopingQuotient τ φ Y v lg 1 = 0 := by
    have hz (u : (ZMod q)ˣ) :
        (k * m) • (lg u • (τ • Y (v * u) - Y u)) = 0 := by
      rw [← natCast_zsmul, smul_smul, mul_comm, ← smul_smul, natCast_zsmul, mul_comm k m,
        mul_nsmul, hτY, nsmul_zero, zsmul_zero]
    rw [← nsmul_sub, ← nsmul_sub, sub_sub_sub_cancel_right] at h_diff
    rw [telescopingQuotient, one_mul, inv_one, mul_one, one_mul, mul_one, nsmul_add,
      ← Finset.sum_nsmul, Finset.sum_eq_zero fun u _ ↦ hz u,
      add_zero, mul_comm k m, mul_nsmul, ← h_diff]
  have γ_mem : γ • telescopingQuotient τ φ Y v lg 1 ∈ principalUnits A := by
    rw [smul_eq_val_localModularCyclotomicCharacter_nsmul γ root]
    exact AddSubgroup.nsmul_mem _ (by simpa using W_mem 1) _
  rw [sum_sub_eq_sub_telescopingQuotient γ hφY hτY]
  exact sub_mem γ_mem (W_mem γ⁻¹)

end Telescoping

/-- **A tame generator at a place above `p`.** Let `B` lie above the prime `p`, with `m` a unit at
`B`. Some `m`-th root `r` of `p` and some `τ` in the inertia group of `B` have `τ r = ζ r`. -/
theorem exists_mem_inertiaGroup_smul_sub_eq {B : ValuationSubring Ω}
    {p : ℕ} (hp : p.Prime) (hpB : B.valuation (p : Ω) < 1) (hm : B.valuation (m : Ω) = 1) :
    ∃ r : Additive Ωˣ, ((m • r).toMul : Ω) = p ∧ ∃ τ ∈ B.inertiaGroup Gal(Ω/ℚ),
      τ • r - r = rootHom hζ 1 := by
  obtain ⟨v, hv⟩ := B.exists_liesOver (K := ℚ)
    ⟨p, Nat.cast_ne_zero.mpr hp.ne_zero, by rwa [map_natCast]⟩
  have hpv : (p : 𝓞 ℚ) ∈ v.asIdeal := by
    rw [← (B.liesOver_iff.mp hv p), ValuationSubring.mem_nonunits_iff, map_natCast]
    exact hpB
  -- `p` is the rational prime of `v`, so it is a uniformiser at `v`
  have hp_unif : v.valuation ℚ (p : ℚ) = WithZero.exp (-1) := by
    have hvp : natGenerator v = p := by
      simpa only [absNorm_asIdeal] using absNorm_asIdeal_eq_of_natCast_mem hp hpv
    rw [← hvp]
    exact valuation_natGenerator v
  have hmv : (m : 𝓞 ℚ) ∉ v.asIdeal := (hv.valuation_natCast_eq_one_iff m).mp hm
  obtain ⟨r, hr⟩ := IsRootableBy.surjective_pow Ωˣ ℕ (NeZero.ne m)
    (Units.mk0 (p : Ω) (Nat.cast_ne_zero.mpr hp.ne_zero))
  have hrp : (r : Ω) ^ m = p := congrArg Units.val hr
  obtain ⟨τ, hτ, hτy⟩ := hv.exists_mem_inertiaSubgroup_apply_eq_mul hmv
    hp_unif (hrp.trans (map_natCast _ p).symm) (ζ := (ζ : Ω))
    (by rw [← Units.val_pow_eq_pow_val, hζ.pow_eq_one, Units.val_one])
  rw [← ValuationSubring.inertiaGroup_algEquiv_eq_map_inertiaSubgroup] at hτ
  refine ⟨Additive.ofMul r, hrp, τ, hτ, ?_⟩
  rw [rootHom_one]
  refine Additive.toMul.injective (Units.ext ?_)
  rw [toMul_sub, Units.val_div_eq_div_val, AlgEquiv.coe_toMul_smul, toMul_ofMul, toMul_ofMul, hτy,
    mul_div_cancel_right₀ _ r.ne_zero]

end TauCeti.GaloisRep.Kolyvagin
