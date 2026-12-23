/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.RingHoms
public import TauCeti.Algebra.AddCircle
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Character
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Over
public import TauCeti.RingTheory.Valuation.Ramification.DecompositionGroup.Basic
import TauCeti.NumberTheory.Cyclotomic.Kolyvagin.DerivativeSum
import TauCeti.NumberTheory.Cyclotomic.PlaceFrobenius
import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.CyclotomicInertia
import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.Tame.Generator
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.RingTheory.Valuation.Basic
import TauCeti.RingTheory.Valuation.Ramification.DecompositionGroup.InertiaSubgroup
import TauCeti.RingTheory.Valuation.ResidueCharacteristic

/-!
# Exponents of roots of unity for Kolyvagin's cocycles

Let `Ω` be the algebraic closure of `ℚ` and `ζ ∈ Ωˣ` a primitive `m`-th root of unity. This file
sets up the arithmetic of `m`-th roots of unity in `Ωˣ` used to build Kolyvagin's cocycles, with the
group of units written additively.

* `TauCeti.GaloisRep.Kolyvagin.unitsAct g`: the action of `g ∈ Gal(Ω/ℚ)` on `Additive Ωˣ`.
* `TauCeti.GaloisRep.Kolyvagin.rootHom`: `t ↦ ζᵗ` from `ℤ/m` to `Additive Ωˣ`.
* `TauCeti.GaloisRep.Kolyvagin.commutatorLog γ y g`: the exponent `t` with
  `γ y / (g γ g⁻¹) y = ζᵗ`.
* `TauCeti.GaloisRep.Kolyvagin.principal A`: the principal units at a place `A` of `Ω`.

## Main results

* `TauCeti.GaloisRep.Kolyvagin.nsmul_exponent_eq_sub`: the cocycle rule for the exponents.
* `TauCeti.GaloisRep.Kolyvagin.isLocallyConstant_commutatorLog`: the exponents are locally constant
  in `g`.
* `TauCeti.GaloisRep.Kolyvagin.eq_of_rootHom_sub_mem_principal`: `m`-th roots of unity stay distinct
  modulo a place where `m` is a unit.
* `TauCeti.GaloisRep.Kolyvagin.exists_mem_inertiaGroup_nsmul_add_eq`: inertia at a place above `q`
  acts on `ℚ/ℤ`, through the cyclotomic character, by any prescribed unit on the `q`-torsion.
* `TauCeti.GaloisRep.Kolyvagin.sum_sub_mem_principal`: the congruence between Frobenius and inertia
  at a place above `q` behind Kolyvagin's relation.
* `TauCeti.GaloisRep.Kolyvagin.exists_mem_inertiaGroup_unitsAct_sub_eq`: at a place above `p`, some
  element of inertia moves an `m`-th root of `p` by `ζ`.

## Provenance

Adapted from the first half of `src/Lib/Cyclotomic/Kolyvagin/DerivativeCocycles.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC), which descends from grh-lean (https://github.com/lsernau/grh-lean,
commit `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC). There
the units of `Ω` are a type of their own with a Galois representation, and places are bundled
structures; here the action is `Units.map` written additively and places are valuation subrings of
`Ω`.
-/

public section

open IsDedekindDomain NumberField

namespace TauCeti.GaloisRep.Kolyvagin


/-! ### The Galois action on `Ωˣ`, written additively -/

local notation "Ω" => AlgebraicClosure ℚ

/-- The cyclotomic character mod `M` on `Gal(Ω/ℚ)`. -/
noncomputable abbrev cycMod (M : ℕ) [NeZero M] : Gal(Ω/ℚ) →* (ZMod M)ˣ :=
  localModularCyclotomicCharacter ℚ M

/-- `g` acting on the additive group of units of `Ω`. -/
@[expose] noncomputable def unitsAct (g : Gal(Ω/ℚ)) : Additive Ωˣ →+ Additive Ωˣ :=
  (Units.map (g : Ω →* Ω)).toAdditive

theorem coe_toMul_unitsAct (g : Gal(Ω/ℚ)) (u : Additive Ωˣ) :
    ((unitsAct g u).toMul : Ω) = g (u.toMul : Ω) :=
  rfl

theorem unitsAct_mul (g h : Gal(Ω/ℚ)) (u : Additive Ωˣ) :
    unitsAct (g * h) u = unitsAct g (unitsAct h u) :=
  rfl

theorem unitsAct_one (u : Additive Ωˣ) : unitsAct 1 u = u :=
  rfl

/-- On the `M`-torsion of `Ωˣ`, `g` acts as the power `χ_M(g)`. -/
theorem unitsAct_eq_nsmul {M : ℕ} [NeZero M] (g : Gal(Ω/ℚ)) {u : Additive Ωˣ}
    (hu : M • u = 0) :
    unitsAct g u = (cycMod M g : ZMod M).val • u := by
  have hmem : u.toMul ∈ rootsOfUnity M Ω := by
    rw [mem_rootsOfUnity, ← toMul_nsmul, hu, toMul_zero]
  apply Additive.toMul.injective
  apply Units.ext
  rw [coe_toMul_unitsAct, toMul_nsmul, Units.val_pow_eq_pow_val]
  exact localModularCyclotomicCharacter_spec ℚ M g hmem

/-- Roots of unity of order `m` moved alike by `γ` and by its conjugate `g γ g⁻¹`. -/
theorem unitsAct_conj {m : ℕ} [NeZero m] (γ g : Gal(Ω/ℚ)) {u : Additive Ωˣ}
    (hu : m • u = 0) : unitsAct γ u = unitsAct (g * γ * g⁻¹) u := by
  rw [unitsAct_eq_nsmul γ hu, unitsAct_eq_nsmul (g * γ * g⁻¹) hu, map_mul, map_mul, map_inv,
    mul_comm (cycMod m g), mul_assoc, mul_inv_cancel, mul_one]

variable {m : ℕ} {ζ : Ωˣ} (hζ : IsPrimitiveRoot ζ m)

/-- `t ↦ ζᵗ` from `ℤ/m` to `Ωˣ`, written additively. -/
noncomputable def rootHom : ZMod m →+ Additive Ωˣ :=
  (Subgroup.zpowers ζ).subtype.toAdditive.comp hζ.zmodEquivZPowers.toAddMonoidHom

include hζ in
theorem rootHom_injective : Function.Injective (rootHom hζ) :=
  Subtype.val_injective.comp hζ.zmodEquivZPowers.injective

include hζ in
/-- The `m`-torsion of `Ωˣ` is the image of `t ↦ ζᵗ`. -/
theorem exists_rootHom_eq [NeZero m] {u : Additive Ωˣ} (hu : m • u = 0) :
    ∃ t, rootHom hζ t = u := by
  have hmem : u.toMul ∈ Subgroup.zpowers ζ := by
    rw [hζ.zpowers_eq, mem_rootsOfUnity, ← toMul_nsmul, hu, toMul_zero]
  exact ⟨hζ.zmodEquivZPowers.symm (Additive.ofMul ⟨u.toMul, hmem⟩), by
    simp [rootHom, AddEquiv.apply_symm_apply]⟩

include hζ in
theorem nsmul_rootHom (t : ZMod m) : m • rootHom hζ t = 0 := by
  rw [← map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul, map_zero]

/-- The exponent `t` with `γ y / (g γ g⁻¹) y = ζᵗ`, when this quotient is an `m`-th root of unity
(and an unspecified value otherwise). -/
noncomputable def commutatorLog (γ : Gal(Ω/ℚ)) (y : Additive Ωˣ) (g : Gal(Ω/ℚ)) : ZMod m :=
  Function.invFun (rootHom hζ) (unitsAct γ y - unitsAct (g * γ * g⁻¹) y)

theorem rootHom_commutatorLog [NeZero m] {γ g : Gal(Ω/ℚ)} {y : Additive Ωˣ}
    (h : m • (unitsAct γ y - unitsAct (g * γ * g⁻¹) y) = 0) :
    rootHom hζ (commutatorLog hζ γ y g) = unitsAct γ y - unitsAct (g * γ * g⁻¹) y :=
  Function.invFun_eq (exists_rootHom_eq hζ h)

theorem commutatorLog_self (γ : Gal(Ω/ℚ)) (y : Additive Ωˣ) :
    commutatorLog hζ γ y γ = 0 := by
  have h : unitsAct γ y - unitsAct (γ * γ * γ⁻¹) y = 0 := by
    rw [mul_inv_cancel_right, sub_self]
  rw [commutatorLog, h, ← map_zero (rootHom hζ)]
  exact Function.leftInverse_invFun (rootHom_injective hζ) 0

/-- `g ↦ commutatorLog γ y g` is locally constant, as the orbit map `g ↦ (g γ g⁻¹) y` is. -/
theorem isLocallyConstant_commutatorLog (γ : Gal(Ω/ℚ)) (y : Additive Ωˣ) :
    IsLocallyConstant (commutatorLog hζ γ y) := by
  have h_val : IsLocallyConstant fun g : Gal(Ω/ℚ) ↦ (g * γ * g⁻¹) (y.toMul : Ω) :=
    (Algebra.IsIntegral.isIntegral (R := ℚ) (y.toMul : Ω)).isLocallyConstant_apply.comp_continuous
      (by fun_prop)
  have h_orbit : IsLocallyConstant fun g : Gal(Ω/ℚ) ↦ unitsAct (g * γ * g⁻¹) y :=
    .desc _ (fun z : Additive Ωˣ ↦ (z.toMul : Ω)) h_val fun _ _ h ↦
      Additive.toMul.injective (Units.ext h)
  exact h_orbit.comp fun z ↦ Function.invFun (rootHom hζ) (unitsAct γ y - z)

/-- On the `m`-torsion, `(k mod m) • u = k • u`. -/
theorem val_natCast_nsmul {u : Additive Ωˣ} (hu : m • u = 0) (k : ℕ) :
    (k : ZMod m).val • u = k • u := by
  conv_rhs => rw [← Nat.mod_add_div k m, add_nsmul, mul_nsmul, hu, nsmul_zero, add_zero]
  rw [ZMod.val_natCast]

/-- **The cocycle rule** for the exponents. Let `g` act on the `m`-th roots of unity by `a`, and let
`g y / y'` be an `m`-th root of unity. If `ζᵗ = γ y / (g' γ g'⁻¹) y`,
`ζˢ = γ y' / (g g' γ (g g')⁻¹) y'` and `ζ^{s'} = γ y' / (g γ g⁻¹) y'`, then `a t = s - s'`. -/
theorem nsmul_exponent_eq_sub [NeZero m] {γ g g' : Gal(Ω/ℚ)} {y y' : Additive Ωˣ}
    {a : ℕ} {t s s' : ZMod m} (hg : (cycMod m g : ZMod m) = a)
    (hgy : m • (unitsAct g y - y') = 0)
    (ht : rootHom hζ t = unitsAct γ y - unitsAct (g' * γ * g'⁻¹) y)
    (hs : rootHom hζ s = unitsAct γ y' - unitsAct (g * g' * γ * (g * g')⁻¹) y')
    (hs' : rootHom hζ s' = unitsAct γ y' - unitsAct (g * γ * g⁻¹) y') :
    a • t = s - s' := by
  apply rootHom_injective hζ
  have g_pow : unitsAct g (rootHom hζ t) = a • rootHom hζ t := by
    rw [unitsAct_eq_nsmul g (nsmul_rootHom hζ t), hg, val_natCast_nsmul (nsmul_rootHom hζ t)]
  set w := unitsAct g y - y' with hw
  have hy' : y' = unitsAct g y - w := by rw [hw]; abel
  have c1 := unitsAct_conj γ g hgy
  have c2 := unitsAct_conj γ (g * g') hgy
  have h1 : unitsAct (g * γ * g⁻¹) (unitsAct g y) = unitsAct g (unitsAct γ y) := by
    rw [← unitsAct_mul, ← unitsAct_mul, inv_mul_cancel_right]
  have h2 : unitsAct (g * g' * γ * (g * g')⁻¹) (unitsAct g y) =
      unitsAct g (unitsAct (g' * γ * g'⁻¹) y) := by
    rw [← unitsAct_mul, ← unitsAct_mul]
    congr 1
    group
  rw [map_nsmul, ← g_pow, map_sub (rootHom hζ), ht, hs, hs', map_sub (unitsAct g), ← h1, ← h2,
    hy']
  simp only [map_sub]
  rw [← c1, ← c2]
  abel

/-- The principal units at a place `A` of `Ω`, inside the additive group of units. -/
noncomputable def principal (A : ValuationSubring Ω) : AddSubgroup (Additive Ωˣ) :=
  Subgroup.toAddSubgroup A.principalUnitGroup

theorem mem_principal {A : ValuationSubring Ω} {x : Additive Ωˣ} :
    x ∈ principal A ↔ A.valuation ((x.toMul : Ω) - 1) < 1 :=
  A.mem_principalUnitGroup_iff _

/-- Let `g` act as the `a`-th power modulo `A`, and let `uᵐ` be a unit at `A`, `m ≠ 0`. Then
`g u / uᵃ` is a principal unit at `A`. -/
theorem sub_nsmul_mem_principal_of_isFrob {A : ValuationSubring Ω} {a k : ℕ} (hk : k ≠ 0)
    {g : Gal(Ω/ℚ)} (hg : A.IsFrob Gal(Ω/ℚ) a g) {u : Additive Ωˣ}
    (hu : A.valuation ((k • u).toMul : Ω) = 1) : unitsAct g u - a • u ∈ principal A := by
  have h_unit : A.valuation (u.toMul : Ω) = 1 := by
    rw [toMul_nsmul, Units.val_pow_eq_pow_val, map_pow] at hu
    exact (pow_eq_one_iff_of_nonneg zero_le hk).mp hu
  have h_cong := ValuationSubring.IsFrob.valuation_smul_sub_pow_lt_one _ A hg (u.toMul : Ω)
    h_unit.le
  have hne : ((u.toMul : Ω) ^ a) ≠ 0 := pow_ne_zero _ (Units.ne_zero _)
  rw [mem_principal, toMul_sub, toMul_nsmul, Units.val_div_eq_div_val, coe_toMul_unitsAct,
    Units.val_pow_eq_pow_val, div_sub_one hne, map_div₀, map_pow, h_unit, one_pow, div_one]
  simpa [AlgEquiv.smul_def] using h_cong

/-- **Inertia and the roots of unity.** Let `g` lie in the inertia group of `A` and fix the
`m`-th roots of unity, and let `a` be a unit at `A`. Then `g` fixes the `(m a)`-th roots of
unity. -/
theorem cycMod_mul_eq_one_of_mem_inertiaGroup {A : ValuationSubring Ω} {g : Gal(Ω/ℚ)}
    (hg : g ∈ A.inertiaGroup Gal(Ω/ℚ)) {m a : ℕ} [NeZero m] [NeZero a]
    (ha : A.valuation (a : Ω) = 1) (hgm : cycMod m g = 1) : cycMod (m * a) g = 1 := by
  have hfix {u : Additive Ωˣ} (hu : (m * a) • u = 0) : unitsAct g u = u := by
    have hau : m • (a • u) = 0 := by rw [smul_smul, hu]
    have h_fix : unitsAct g (a • u) = a • u := by
      rw [unitsAct_eq_nsmul g hau, hgm, Units.val_one, ← Nat.cast_one,
        val_natCast_nsmul hau, one_nsmul]
    have h_mem : unitsAct g u - 1 • u ∈ principal A :=
      sub_nsmul_mem_principal_of_isFrob (k := m * a) (NeZero.ne _)
        ((A.mem_inertiaGroup_iff _).mp hg) (by rw [hu, toMul_zero, Units.val_one, map_one])
    have h_pow : (((unitsAct g u - u).toMul : Ωˣ) : Ω) ^ a = 1 := by
      rw [← Units.val_pow_eq_pow_val, ← toMul_nsmul, nsmul_sub, ← map_nsmul, h_fix, sub_self,
        toMul_zero, Units.val_one]
    have h_one := A.valuation.eq_of_pow_eq_one_of_sub_lt_one h_pow (one_pow a) ha
      (by rwa [one_nsmul, mem_principal] at h_mem)
    rw [← sub_eq_zero]
    exact Additive.toMul.injective (Units.ext (by rw [h_one, toMul_zero, Units.val_one]))
  apply Units.ext
  rw [Units.val_one]
  symm
  refine localModularCyclotomicCharacter_unique ℚ (m * a) g fun ζ hζ ↦ ?_
  have hu : (m * a) • Additive.ofMul ζ = 0 := by
    rw [← ofMul_pow, (mem_rootsOfUnity _ _).mp hζ, ofMul_one]
  have h := congrArg (fun u : Additive Ωˣ ↦ (u.toMul : Ω)) (hfix hu)
  simp only [coe_toMul_unitsAct, toMul_ofMul] at h
  have hζ' : (ζ : Ω) ^ (m * a) = 1 := by
    rw [← Units.val_pow_eq_pow_val, (mem_rootsOfUnity _ _).mp hζ, Units.val_one]
  rw [ZMod.val_one_eq_one_mod, ← pow_eq_pow_mod _ hζ', pow_one]
  exact h

theorem cycMod_apply (M : ℕ) [NeZero M] (σ : Gal(Ω/ℚ)) :
    cycMod M σ = modularCyclotomicCharacter Ω (HasEnoughRootsOfUnity.natCard_rootsOfUnity Ω M)
      (MulSemiringAction.toRingEquiv Gal(Ω/ℚ) Ω σ) :=
  localModularCyclotomicCharacter_apply ℚ M σ

/-- A Frobenius element for `q` at a place `A` where `M` is a unit acts on the `M`-th roots of
unity as the power `q`. -/
theorem coe_cycMod_eq_of_isFrob {A : ValuationSubring Ω} {q M : ℕ} [NeZero M]
    {σ : Gal(Ω/ℚ)} (h : A.IsFrob Gal(Ω/ℚ) q σ) (hM : A.valuation (M : Ω) = 1) :
    (cycMod M σ : ZMod M) = q := by
  rw [cycMod_apply]
  exact h.coe_modularCyclotomicCharacter_eq (HasEnoughRootsOfUnity.natCard_rootsOfUnity Ω M) hM

theorem toZModPow_cyclotomicCharacter (q : ℕ) [Fact q.Prime] (k : ℕ) (σ : Gal(Ω/ℚ)) :
    PadicInt.toZModPow k (cyclotomicCharacter Ω q σ.toRingEquiv : ℤ_[q]) =
      (cycMod (q ^ k) σ : ZMod (q ^ k)) :=
  (congrArg (fun z : ℤ_[q]ˣ ↦ PadicInt.toZModPow k (z : ℤ_[q]))
    (localCyclotomicCharacter_apply q ℚ σ)).symm.trans
    (toZModPow_localCyclotomicCharacter (p := q) ℚ (k := k) σ)

/-- Reducing the cyclotomic character mod `M` to a divisor `N` of `M`. -/
theorem coe_cycMod_eq_of_dvd {M N : ℕ} [NeZero M] [NeZero N] (h : N ∣ M)
    {σ : Gal(Ω/ℚ)} {a : ℕ} (ha : (cycMod M σ : ZMod M) = a) : (cycMod N σ : ZMod N) = a := by
  change ((localModularCyclotomicCharacter ℚ M σ : (ZMod M)ˣ) : ZMod M) = a at ha
  change ((localModularCyclotomicCharacter ℚ N σ : (ZMod N)ˣ) : ZMod N) = a
  rw [← unitsMap_localModularCyclotomicCharacter ℚ h σ, ZMod.unitsMap_val, ha,
    ZMod.cast_natCast h]

/-- Let `A` lie above the prime `q` and let `M` be a unit at `A`. For a unit `v` mod `q` some
element `τ` of the inertia group of `A` acts on `ℚ/ℤ`, through its cyclotomic character mod
`q M`, by `x + v u / q ↦ x + u / q` on the `M`-torsion. -/
theorem exists_mem_inertiaGroup_nsmul_add_eq {A : ValuationSubring Ω} {q : ℕ}
    [Fact q.Prime] {M : ℕ} [NeZero M] (hq : A.valuation (q : Ω) < 1) (hM : A.valuation (M : Ω) = 1)
    (v : (ZMod q)ˣ) :
    ∃ τ ∈ A.inertiaGroup Gal(Ω/ℚ), ∀ x : AddCircle (1 : ℚ), M • x = 0 → ∀ u : ZMod q,
      (cycMod (q * M) τ : ZMod (q * M)).val • (x + ZMod.toRatAddCircle q (v * u)) =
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
  have cyc_M : (cycMod M τ : ZMod M) = (1 : ℕ) := by
    rw [Nat.cast_one, cycMod_apply]
    exact congrArg Units.val
      (ValuationSubring.modularCyclotomicCharacter_eq_one_of_mem_inertiaGroup hτ
        (HasEnoughRootsOfUnity.natCard_rootsOfUnity Ω M) hM)
  have cyc_q : (cycMod q τ : ZMod q) = ((v⁻¹ : (ZMod q)ˣ) : ZMod q).val := by
    have h1 : (cycMod (q ^ 1) τ : ZMod (q ^ 1)) = ((v⁻¹ : (ZMod q)ˣ) : ZMod q).val := by
      rw [← toZModPow_cyclotomicCharacter, hτc, map_intCast, Int.cast_natCast]
    exact coe_cycMod_eq_of_dvd (dvd_pow_self q one_ne_zero) h1
  set c := (cycMod (q * M) τ : ZMod (q * M)).val
  have hcM : (c : ZMod M) = 1 := by
    rw [← Nat.cast_one, ← coe_cycMod_eq_of_dvd (dvd_mul_left M q) (σ := τ)
      (ZMod.natCast_zmod_val _).symm]
    exact cyc_M
  have hcq : (c : ZMod q) = ((v⁻¹ : (ZMod q)ˣ) : ZMod q) := by
    rw [coe_cycMod_eq_of_dvd (dvd_mul_right q M) (σ := τ) (ZMod.natCast_zmod_val _).symm] at cyc_q
    rw [cyc_q, ZMod.natCast_zmod_val]
  rw [nsmul_add, nsmul_toRatAddCircle, nsmul_toRatAddCircle, hcM, one_mul, hcq, ← mul_assoc,
    ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]

include hζ in
/-- Roots of unity of order prime to the residue characteristic stay distinct modulo a place: if
`m` is a unit at `A` and `ζ^{a - b}` is a principal unit at `A`, then `a = b`. -/
theorem eq_of_rootHom_sub_mem_principal {A : ValuationSubring Ω}
    (hm : A.valuation (m : Ω) = 1) {a b : ZMod m} (h : rootHom hζ (a - b) ∈ principal A) :
    a = b := by
  have hpow : ((rootHom hζ (a - b)).toMul : Ω) ^ m = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← toMul_nsmul, nsmul_rootHom, toMul_zero, Units.val_one]
  have h1 := A.valuation.eq_of_pow_eq_one_of_sub_lt_one hpow (one_pow m) hm (mem_principal.mp h)
  rw [← sub_eq_zero]
  apply rootHom_injective hζ
  rw [map_zero]
  exact Additive.toMul.injective (Units.ext (by rw [h1, toMul_zero, Units.val_one]))

open scoped Pointwise in
/-- `x` is a principal unit at `δ • A` exactly when `δ⁻¹ x` is one at `A`. -/
theorem mem_principal_smul_iff {A : ValuationSubring Ω} {δ : Gal(Ω/ℚ)}
    {x : Additive Ωˣ} : x ∈ principal (δ • A) ↔ unitsAct δ⁻¹ x ∈ principal A := by
  have e : ((x.toMul : Ωˣ) : Ω) - 1 = δ • ((((unitsAct δ⁻¹ x).toMul : Ωˣ) : Ω) - 1) := by
    rw [AlgEquiv.smul_def, map_sub, map_one, coe_toMul_unitsAct, ← AlgEquiv.mul_apply,
      mul_inv_cancel, AlgEquiv.one_apply]
  rw [mem_principal, mem_principal, ← A.mem_nonunits_iff, ← (δ • A).mem_nonunits_iff, e,
    ValuationSubring.smul_mem_nonunits_pointwise_smul_iff]

open scoped Pointwise in
/-- A natural number `n` is a nonunit at `δ • A` exactly when it is one at `A`. -/
theorem valuation_natCast_smul_lt_one_iff {A : ValuationSubring Ω} {δ : Gal(Ω/ℚ)}
    {n : ℕ} : (δ • A).valuation (n : Ω) < 1 ↔ A.valuation (n : Ω) < 1 := by
  rw [← A.mem_nonunits_iff, ← (δ • A).mem_nonunits_iff,
    ← ValuationSubring.smul_mem_nonunits_pointwise_smul_iff (g := δ) (A := A), AlgEquiv.smul_def,
    map_natCast]

section Telescoping

variable {q : ℕ} [Fact q.Prime] {A : ValuationSubring Ω} {τ φ : Gal(Ω/ℚ)}
  {Y : ZMod q → Additive Ωˣ} {v : (ZMod q)ˣ} {lg : (ZMod q)ˣ → ℤ}

/-- Let `τ` lie in the inertia group of `A` and `φ` be a `q`-Frobenius at `A`. Let the `Y b` have
`m`-th powers that are units at `A` and congruent to each other modulo `A`, and let
`lg (v u) ≡ lg u + 1 mod m`. Then `∏_b Y b / φ (Y 0) · ∏_u (τ Y(v u) / Y u) ^ lg u` is a principal
unit at `A`. -/
theorem telescoping_mem_principal [NeZero m] (hτ : A.IsFrob Gal(Ω/ℚ) 1 τ)
    (hφ : A.IsFrob Gal(Ω/ℚ) q φ) (h_unit : ∀ b, A.valuation ((m • Y b).toMul : Ω) = 1)
    (h_cong : ∀ b, m • (Y b - Y 0) ∈ principal A)
    (hlg : ∀ u : (ZMod q)ˣ, (m : ℤ) ∣ lg (v * u) - lg u - 1) :
    ∑ b, Y b - unitsAct φ (Y 0) + ∑ u : (ZMod q)ˣ, lg u • (unitsAct τ (Y (v * u)) - Y u) ∈
      principal A := by
  choose k hk using hlg
  have inertia (b : ZMod q) : unitsAct τ (Y b) - 1 • Y b ∈ principal A :=
    sub_nsmul_mem_principal_of_isFrob (NeZero.ne m) hτ (h_unit b)
  have frobenius : unitsAct φ (Y 0) - q • Y 0 ∈ principal A :=
    sub_nsmul_mem_principal_of_isFrob (NeZero.ne m) hφ (h_unit 0)
  have h_mem : ∑ u : (ZMod q)ˣ, (lg u • (unitsAct τ (Y (v * u)) - 1 • Y (v * u)) -
      k u • m • (Y (v * u) - Y 0)) - (unitsAct φ (Y 0) - q • Y 0) ∈ principal A :=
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
    sum_eq_add_sum_units (fun b ↦ Y b)]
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
  ∑ b, Y b - unitsAct (δ * φ * δ⁻¹) (Y 0) +
    ∑ u : (ZMod q)ˣ, lg u • (unitsAct (δ * τ * δ⁻¹) (Y (v * u)) - Y u)

open scoped Pointwise in
/-- For every `δ`, `δ⁻¹ (W δ)` is a principal unit at `A`, for the telescoping product `W δ` of
`τ` and `φ` conjugated by `δ`. -/
private theorem unitsAct_inv_telescopingQuotient_mem [NeZero m] (hq : A.valuation (q : Ω) < 1)
    (hτ : A.IsFrob Gal(Ω/ℚ) 1 τ) (hφ : A.IsFrob Gal(Ω/ℚ) q φ)
    (h_unit : ∀ A' : ValuationSubring Ω, A'.valuation (q : Ω) < 1 →
      ∀ b, A'.valuation ((m • Y b).toMul : Ω) = 1)
    (h_cong : ∀ A' : ValuationSubring Ω, A'.valuation (q : Ω) < 1 →
      ∀ b, m • (Y b - Y 0) ∈ principal A')
    (hlg : ∀ u : (ZMod q)ˣ, (m : ℤ) ∣ lg (v * u) - lg u - 1) (δ : Gal(Ω/ℚ)) :
    unitsAct δ⁻¹ (telescopingQuotient τ φ Y v lg δ) ∈ principal A := by
  have hqδ : (δ • A).valuation (q : Ω) < 1 := valuation_natCast_smul_lt_one_iff.mpr hq
  exact mem_principal_smul_iff.mp (telescoping_mem_principal
    (ValuationSubring.IsFrob.conj _ A hτ δ) (ValuationSubring.IsFrob.conj _ A hφ δ)
    (h_unit _ hqδ) (h_cong _ hqδ) hlg)

/-- If `φ (Y 0) / y` and `τ Y(v u) / Y u` are `m`-th roots of unity, conjugating by `φ` and `τ`
does not change how `γ` acts on them, which gives
`∏_u (γ Y u / τγτ⁻¹ Y u) ^ lg u / (γ y / φγφ⁻¹ y) = γ (W 1) / γ (W γ⁻¹)`. -/
private theorem sum_sub_eq_sub_telescopingQuotient [NeZero m] (γ : Gal(Ω/ℚ)) {y : Additive Ωˣ}
    (hφY : m • (unitsAct φ (Y 0) - y) = 0)
    (hτY : ∀ u : ZMod q, m • (unitsAct τ (Y (v * u)) - Y u) = 0) :
    ∑ u : (ZMod q)ˣ, lg u • (unitsAct γ (Y u) - unitsAct (τ * γ * τ⁻¹) (Y u)) -
        (unitsAct γ y - unitsAct (φ * γ * φ⁻¹) y) =
      unitsAct γ (telescopingQuotient τ φ Y v lg 1) -
        unitsAct γ (telescopingQuotient τ φ Y v lg γ⁻¹) := by
  have h_conj_τ (u : (ZMod q)ˣ) : unitsAct γ (unitsAct τ (Y (v * u)) - Y u) =
      unitsAct (τ * γ * τ⁻¹) (unitsAct τ (Y (v * u)) - Y u) :=
    unitsAct_conj γ τ (hτY u)
  have h_conj_φ := unitsAct_conj γ φ hφY
  simp only [map_sub, ← unitsAct_mul] at h_conj_τ h_conj_φ
  simp only [telescopingQuotient, map_add, map_sub, map_sum, map_zsmul, ← unitsAct_mul, one_mul,
    inv_one, mul_one, inv_inv]
  have e1 : ∀ u : (ZMod q)ˣ, lg u • (unitsAct γ (Y u) - unitsAct (τ * γ * τ⁻¹) (Y u)) =
      lg u • (unitsAct (γ * τ) (Y (v * u)) - unitsAct (τ * γ * τ⁻¹ * τ) (Y (v * u))) := by
    intro u
    congr 1
    have := h_conj_τ u
    rw [sub_eq_sub_iff_sub_eq_sub] at this
    exact this.symm
  simp only [inv_mul_cancel_right] at e1 h_conj_φ
  rw [Finset.sum_congr rfl fun u _ ↦ e1 u]
  simp only [← mul_assoc, mul_inv_cancel, one_mul]
  have hφ' : unitsAct (φ * γ) (Y 0) =
      unitsAct (γ * φ) (Y 0) - unitsAct γ y + unitsAct (φ * γ * φ⁻¹) y := by
    rw [h_conj_φ]; abel
  rw [hφ']
  simp only [zsmul_sub, Finset.sum_sub_distrib]
  abel

/-- Let `Y` be a family whose `m`-th powers are units congruent to each other at the places above
`q`, let `τ` and `φ` be an inertia element and a Frobenius at `A`, and let `lg` be a discrete
logarithm for `τ` on the roots `Y`. If moreover `φ (Y 0) / y` and `τ Y(v u) / Y u` are `m`-th roots
of unity and `(∏_b Y b / y) ^ m` is a root of unity, then
`∏_u (γ Y u / τγτ⁻¹ Y u) ^ lg u / (γ y / φγφ⁻¹ y)` is a principal unit at `A`. -/
theorem sum_sub_mem_principal [NeZero m] (γ : Gal(Ω/ℚ)) (hq : A.valuation (q : Ω) < 1)
    (hτ : A.IsFrob Gal(Ω/ℚ) 1 τ) (hφ : A.IsFrob Gal(Ω/ℚ) q φ)
    (h_unit : ∀ A' : ValuationSubring Ω, A'.valuation (q : Ω) < 1 →
      ∀ b, A'.valuation ((m • Y b).toMul : Ω) = 1)
    (h_cong : ∀ A' : ValuationSubring Ω, A'.valuation (q : Ω) < 1 →
      ∀ b, m • (Y b - Y 0) ∈ principal A')
    (hlg : ∀ u : (ZMod q)ˣ, (m : ℤ) ∣ lg (v * u) - lg u - 1) {y : Additive Ωˣ}
    (hφY : m • (unitsAct φ (Y 0) - y) = 0)
    (hτY : ∀ u : ZMod q, m • (unitsAct τ (Y (v * u)) - Y u) = 0)
    (h_dist : IsOfFinAddOrder (m • (∑ b, Y b - y))) :
    ∑ u : (ZMod q)ˣ, lg u • (unitsAct γ (Y u) - unitsAct (τ * γ * τ⁻¹) (Y u)) -
        (unitsAct γ y - unitsAct (φ * γ * φ⁻¹) y) ∈ principal A := by
  have W_mem (δ : Gal(Ω/ℚ)) :=
    unitsAct_inv_telescopingQuotient_mem hq hτ hφ h_unit h_cong hlg δ
  obtain ⟨k, k_pos, hk⟩ := h_dist.exists_nsmul_eq_zero
  have : NeZero k := NeZero.of_pos k_pos
  have h_diff : k • m • (∑ b, Y b - y) - k • m • (unitsAct φ (Y 0) - y) = 0 := by
    rw [hk, hφY, smul_zero, sub_zero]
  have root : (k * m) • telescopingQuotient τ φ Y v lg 1 = 0 := by
    have hz (u : (ZMod q)ˣ) :
        (k * m) • (lg u • (unitsAct τ (Y (v * u)) - Y u)) = 0 := by
      rw [← natCast_zsmul, smul_smul, mul_comm, ← smul_smul, natCast_zsmul, mul_comm k m,
        mul_nsmul, hτY, nsmul_zero, zsmul_zero]
    rw [← nsmul_sub, ← nsmul_sub, sub_sub_sub_cancel_right] at h_diff
    rw [telescopingQuotient, one_mul, inv_one, mul_one, one_mul, mul_one, nsmul_add,
      ← Finset.sum_nsmul, Finset.sum_eq_zero fun u _ ↦ hz u,
      add_zero, mul_comm k m, mul_nsmul, ← h_diff]
  have γ_mem : unitsAct γ (telescopingQuotient τ φ Y v lg 1) ∈ principal A := by
    rw [unitsAct_eq_nsmul γ root]
    exact AddSubgroup.nsmul_mem _ (by simpa [unitsAct_one] using W_mem 1) _
  rw [sum_sub_eq_sub_telescopingQuotient γ hφY hτY]
  exact sub_mem γ_mem (W_mem γ⁻¹)

end Telescoping

/-- A natural number prime to `p` is a unit at a place above `p`. -/
theorem valuation_natCast_eq_one_of_coprime {A : ValuationSubring Ω} {p n : ℕ}
    (hp : p.Prime) (hpA : A.valuation (p : Ω) < 1) (hn : p.Coprime n) :
    A.valuation (n : Ω) = 1 := by
  rw [A.valuation_natCast_eq_one_iff]
  intro hdvd
  have hp' : ringChar (IsLocalRing.ResidueField A) ∣ p := by
    by_contra h
    rw [← A.valuation_natCast_eq_one_iff] at h
    exact hpA.ne h
  rcases (Nat.dvd_prime hp).mp hp' with h | h
  · exact CharP.ringChar_ne_one h
  · exact hp.ne_one (hn.eq_one_of_dvd (h ▸ hdvd))

/-- At a prime `v` of `𝓞 ℚ` containing the rational prime `p`, `p` is a uniformiser. -/
theorem valuation_natCast_eq_exp_neg_one {v : HeightOneSpectrum (𝓞 ℚ)} {p : ℕ}
    (hp : p.Prime) (hpv : (p : 𝓞 ℚ) ∈ v.asIdeal) :
    v.valuation ℚ (p : ℚ) = WithZero.exp (-1) := by
  have hmax : (Ideal.span {(p : ℤ)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hp).irreducible
  have : v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) :=
    ⟨hmax.eq_of_le (Ideal.IsPrime.ne_top inferInstance) (by
      rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.under, Ideal.mem_comap,
        map_natCast]
      exact hpv)⟩
  have : Algebra.IsUnramifiedAt ℤ v.asIdeal :=
    (Ideal.isUnramifiedAt_ringOfIntegers_rat_iff v.asIdeal).mp inferInstance
  rw [← map_natCast (algebraMap (𝓞 ℚ) ℚ), HeightOneSpectrum.valuation_of_algebraMap]
  exact v.intValuation_natCast_of_isUnramifiedAt

/-- **A tame generator at a place above `p`.** Let `B` lie above the prime `p`, with `m` a unit at
`B`. Some `m`-th root `r` of `p` and some `τ` in the inertia group of `B` have `τ r = ζ r`. -/
theorem exists_mem_inertiaGroup_unitsAct_sub_eq [NeZero m] {B : ValuationSubring Ω}
    {p : ℕ} (hp : p.Prime) (hpB : B.valuation (p : Ω) < 1) (hm : B.valuation (m : Ω) = 1) :
    ∃ r : Additive Ωˣ, ((m • r).toMul : Ω) = p ∧ ∃ τ ∈ B.inertiaGroup Gal(Ω/ℚ),
      unitsAct τ r - r = rootHom hζ 1 := by
  obtain ⟨v, hv⟩ := B.exists_liesOver (K := ℚ)
    ⟨p, Nat.cast_ne_zero.mpr hp.ne_zero, by rwa [map_natCast]⟩
  have hpv : (p : 𝓞 ℚ) ∈ v.asIdeal := by
    rw [← (B.liesOver_iff.mp hv p), ValuationSubring.mem_nonunits_iff, map_natCast]
    exact hpB
  have hmv : (m : 𝓞 ℚ) ∉ v.asIdeal := by
    rw [← (B.liesOver_iff.mp hv m), ValuationSubring.mem_nonunits_iff, map_natCast, hm]
    exact lt_irrefl 1
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap ℚ Ω p) (NeZero.pos m)
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [zero_pow (NeZero.ne m), map_natCast] at hy
    exact Nat.cast_ne_zero.mpr hp.ne_zero hy.symm
  obtain ⟨τ, hτ, hτy⟩ := hv.exists_mem_inertiaSubgroup_apply_eq_mul hmv
    (valuation_natCast_eq_exp_neg_one hp hpv) hy (ζ := (ζ : Ω))
    (by rw [← Units.val_pow_eq_pow_val, hζ.pow_eq_one, Units.val_one])
  rw [← ValuationSubring.inertiaGroup_algEquiv_eq_map_inertiaSubgroup] at hτ
  refine ⟨Additive.ofMul (Units.mk0 y hy0), ?_, τ, hτ, ?_⟩
  · rw [toMul_nsmul, toMul_ofMul, Units.val_pow_eq_pow_val, Units.val_mk0, hy, map_natCast]
  have h1 : rootHom hζ 1 = Additive.ofMul ζ := by
    have := hζ.zmodEquivZPowers_apply_natCast 1
    simp only [Nat.cast_one] at this
    simp [rootHom, this]
  rw [h1]
  refine Additive.toMul.injective (Units.ext ?_)
  rw [toMul_sub, Units.val_div_eq_div_val, coe_toMul_unitsAct, toMul_ofMul, toMul_ofMul,
    Units.val_mk0]
  change τ y / y = (ζ : Ω)
  rw [hτy, mul_div_cancel_right₀ _ hy0]

/-- A natural number outside the prime `v` of `𝓞 ℚ` is a unit at the places above `v`. -/
theorem valuation_natCast_eq_one_of_liesOver {A : ValuationSubring Ω}
    {v : HeightOneSpectrum (𝓞 ℚ)} (hv : A.LiesOver v) {n : ℕ} (hn : (n : 𝓞 ℚ) ∉ v.asIdeal) :
    A.valuation (n : Ω) = 1 := by
  have h := (A.liesOver_iff.mp hv n).not.mpr hn
  rw [ValuationSubring.mem_nonunits_iff, map_natCast, not_lt] at h
  exact le_antisymm ((A.valuation_le_one_iff _).mpr (natCast_mem A n)) h


end TauCeti.GaloisRep.Kolyvagin
