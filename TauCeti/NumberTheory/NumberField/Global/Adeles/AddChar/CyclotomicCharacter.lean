/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import TauCeti.NumberTheory.NumberField.Global.Adeles.AddChar
public import TauCeti.NumberTheory.NumberField.Global.Adeles.AddChar.Torsion
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Annihilator
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Denominator
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Extension
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel

/-!
# Ring maps to `ℂ` act on the values of `ψ_f` through a unit of `Ô_ℚ`

Let `O` be an integrally closed domain with fraction field `ℂ`, for instance a valuation ring with
fraction field `ℂ` (a valuative arc), and `κ : O → ℂ` any ring map. The roots of unity of `ℂ` lie
in `O`, and `κ` permutes them compatibly with powers, so it acts on them as a cyclotomic character.
This file shows that this action is multiplication by one unit `ε` of the integral finite adeles
`Ô_ℚ` of `ℚ`, on all values of the standard character `ψ_f` of the finite adeles of a number field
`E`, which are roots of unity: every `ψ_f (t)` is the image of some `c ∈ O` with
`κ c = ψ_f (ε t)`.

## Main results

* `TauCeti.GlobalNumberFields.exists_pow_eq_map_of_pow_eq_one`: on the `N`-th roots of unity, `κ`
  is a power map, undone by another power map.
* `TauCeti.GlobalNumberFields.exists_zhatUnit_forall_exists_finiteAdeleAddChar`: the unit `ε`.

## References

* Adapted from `New.ThetaObject.TorusModel.exists_unit_on_roots_of_unity` in
  `src/Lib/Shimura/Uniformisation/TorusModel.lean` of
  https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`
  (Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Polynomial

open scoped NumberField.AdeleRing

namespace TauCeti.GlobalNumberFields

variable {O : Type*} [CommRing O] [IsDomain O] [Algebra O ℂ]

/-- A ring map `κ : O → ℂ` acts on the `N`-th roots of unity of `O` as a power map, undone by
another power map: if `ζ` lifts the roots of unity of `ℂ` to `O` and `O → ℂ` is injective, there
are `k` and `l` with `κ c = c ^ k` and `(c ^ k) ^ l = c` in `ℂ` for every `c` with `c ^ N = 1`. -/
theorem exists_pow_eq_map_of_pow_eq_one (κ : O →+* ℂ) {ζ : ℂ → O}
    (hζ : ∀ z : ℂ, IsOfFinOrder z → algebraMap O ℂ (ζ z) = z)
    (h_inj : Function.Injective (algebraMap O ℂ)) {N : ℕ} (hN : N ≠ 0) :
    ∃ k l : ℕ, ∀ c : O, c ^ N = 1 →
      κ c = algebraMap O ℂ c ^ k ∧ (algebraMap O ℂ c ^ k) ^ l = algebraMap O ℂ c := by
  have : NeZero N := ⟨hN⟩
  have hω : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / N)) N :=
    Complex.isPrimitiveRoot_exp N hN
  set ω := Complex.exp (2 * Real.pi * Complex.I / N)
  have hω_alg : algebraMap O ℂ (ζ ω) = ω := hζ ω (hω.isOfFinOrder hN)
  have hζω : IsPrimitiveRoot (ζ ω) N := .of_map_of_injective (by rwa [hω_alg]) h_inj
  -- `κ (ζ ω)` is a root of the cyclotomic polynomial, so it and `ω` are powers of each other
  have hκω : IsPrimitiveRoot (κ (ζ ω)) N := by
    rw [← isRoot_cyclotomic_iff, ← map_cyclotomic N κ]
    exact Polynomial.IsRoot.map (f := κ) (hζω.isRoot_cyclotomic (Nat.pos_of_ne_zero hN))
  obtain ⟨k, -, hk⟩ := hω.eq_pow_of_pow_eq_one hκω.pow_eq_one
  obtain ⟨l, -, hl⟩ := hκω.eq_pow_of_pow_eq_one hω.pow_eq_one
  refine ⟨k, l, fun c hc ↦ ?_⟩
  -- `c` is a power of `ζ ω`
  obtain ⟨a, -, ha⟩ := hζω.eq_pow_of_pow_eq_one hc
  have h_pow : ω ^ a = algebraMap O ℂ c := by rw [← hω_alg, ← map_pow, ha]
  constructor
  · rw [← h_pow, ← ha, map_pow, ← hk, pow_right_comm]
  · rw [← h_pow, pow_right_comm ω a k, hk, pow_right_comm, hl]

variable (E : Type*) [Field E] [NumberField E]

variable {E} in
/-- The values of `ψ_f` are roots of unity. -/
private theorem isOfFinOrder_coe_finiteAdeleAddChar (t : 𝔸ᶠ[E]) :
    IsOfFinOrder (finiteAdeleAddChar E t : ℂ) := by
  obtain ⟨m, hm, h⟩ := (isOfFinOrder_finiteAdeleAddChar t).exists_pow_eq_one
  exact isOfFinOrder_iff_pow_eq_one.2 ⟨m, hm, by rw [← Circle.coe_pow, h, Circle.coe_one]⟩

/-- For finitely many finite adeles `t`, the powers `k`, `l` by which `κ` acts on the roots of
unity `ψ_f (t)` and is undone give `κ (ζ (ψ_f t)) = ψ_f (k t)` and `ψ_f (k l t) = ψ_f t`. -/
private theorem exists_forall_mem_finset (κ : O →+* ℂ) {ζ : ℂ → O}
    (hζ : ∀ z : ℂ, IsOfFinOrder z → algebraMap O ℂ (ζ z) = z)
    (h_inj : Function.Injective (algebraMap O ℂ)) (U : Finset 𝔸ᶠ[E]) :
    ∃ k l : ℕ, ∀ t ∈ U,
      κ (ζ (finiteAdeleAddChar E t)) = finiteAdeleAddChar E ((k : 𝔸ᶠ[E]) * t) ∧
        finiteAdeleAddChar E ((k * l : 𝔸ᶠ[E]) * t) = finiteAdeleAddChar E t := by
  -- all `ψ_f t`, `t ∈ U`, are `N`-th roots of unity
  obtain ⟨N, hN, hU⟩ := NumberField.FiniteAdeleRing.exists_natCast_mul_forall_mem_integralAdeles
    fun t : U ↦ (t : 𝔸ᶠ[E])
  -- `κ` acts on the `N`-th roots of unity of `O` as the `k`-th power, undone by `l`
  obtain ⟨k, l, h_kl⟩ := exists_pow_eq_map_of_pow_eq_one κ hζ h_inj hN
  refine ⟨k, l, fun t ht ↦ ?_⟩
  have ht_alg : algebraMap O ℂ (ζ (finiteAdeleAddChar E t)) = finiteAdeleAddChar E t :=
    hζ _ (isOfFinOrder_coe_finiteAdeleAddChar t)
  have ht_pow : ζ (finiteAdeleAddChar E t) ^ N = 1 := by
    apply h_inj
    rw [map_pow, ht_alg, map_one, ← Circle.coe_pow, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul,
      finiteAdeleAddChar_apply_of_mem_integralAdeles (hU ⟨t, ht⟩), Circle.coe_one]
  obtain ⟨h_act, h_undo⟩ := h_kl _ ht_pow
  rw [ht_alg] at h_act h_undo
  refine ⟨?_, Circle.ext ?_⟩
  · rw [← nsmul_eq_mul, AddChar.map_nsmul_eq_pow, Circle.coe_pow, h_act]
  · rw [mul_assoc, ← nsmul_eq_mul, ← nsmul_eq_mul, AddChar.map_nsmul_eq_pow,
      AddChar.map_nsmul_eq_pow, Circle.coe_pow, Circle.coe_pow, pow_right_comm, h_undo]

variable [IsIntegrallyClosed O] [IsFractionRing O ℂ]

/-- **Ring maps to `ℂ` act on roots of unity through a unit of `Ô_ℚ`.** Let `O` be an integrally
closed domain with fraction field `ℂ`, for instance a valuation ring, and `κ : O → ℂ` a ring map.
There is a unit `ε` of the integral finite adeles of `ℚ` such that every value `ψ_f (t)` of the
standard character of the finite adeles of a number field `E` is the image of some `c ∈ O` with
`κ c = ψ_f (ε t)`. -/
theorem exists_zhatUnit_forall_exists_finiteAdeleAddChar (κ : O →+* ℂ) :
    ∃ ε : (integralAdeles ℤ ℚ)ˣ, ∀ t : 𝔸ᶠ[E], ∃ c : O,
      algebraMap O ℂ c = finiteAdeleAddChar E t ∧
        κ c = finiteAdeleAddChar E (zhatUnitsMap E ε * t) := by
  have h_inj : Function.Injective (algebraMap O ℂ) := IsFractionRing.injective O ℂ
  -- roots of unity are integral, so they lie in `O`: `ζ z` is the preimage of `z`
  have h_lift (z : ℂ) (hz : IsOfFinOrder z) : ∃ c : O, algebraMap O ℂ c = z :=
    IsIntegrallyClosed.algebraMap_eq_of_integral (R := O) (K := ℂ)
      (IsIntegral.tower_top (R := ℤ) (A := O) (B := ℂ)
        ((IsPrimitiveRoot.orderOf z).isIntegral (orderOf_pos_iff.mpr hz)))
  choose! ζ hζ using h_lift
  set ι := finiteAdeleExtension ℤ ℚ (𝓞 E) E
  -- the sets `C t` of pairs `(ε, ε')` with `κ (ζ (ψ_f t)) = ψ_f (ε t)` and `ψ_f (ε ε' t) = ψ_f t`
  -- are closed; by compactness of `Ô_ℚ × Ô_ℚ` it is enough to treat finitely many `t` at a time
  let C (t : 𝔸ᶠ[E]) : Set (FiniteAdeleRing ℤ ℚ × FiniteAdeleRing ℤ ℚ) :=
    {p | κ (ζ (finiteAdeleAddChar E t)) = finiteAdeleAddChar E (ι p.1 * t) ∧
      finiteAdeleAddChar E (ι (p.1 * p.2) * t) = finiteAdeleAddChar E t}
  have hι : Continuous ι := continuous_finiteAdeleExtension ℤ ℚ (𝓞 E) E
  have hC_closed (t : 𝔸ᶠ[E]) : IsClosed (C t) := by
    refine (isClosed_eq continuous_const ?_).inter (isClosed_eq ?_ continuous_const)
    · exact continuous_subtypeVal.comp (continuous_finiteAdeleAddChar.comp
        ((hι.comp continuous_fst).mul continuous_const))
    · exact continuous_finiteAdeleAddChar.comp
        ((hι.comp (continuous_fst.mul continuous_snd)).mul continuous_const)
  have h_fin (U : Finset 𝔸ᶠ[E]) :
      ((integralAdeles ℤ ℚ : Set (FiniteAdeleRing ℤ ℚ)) ×ˢ (integralAdeles ℤ ℚ : Set _) ∩
        ⋂ t ∈ U, C t).Nonempty := by
    obtain ⟨k, l, h⟩ := exists_forall_mem_finset E κ hζ h_inj U
    refine ⟨((k : FiniteAdeleRing ℤ ℚ), (l : FiniteAdeleRing ℤ ℚ)),
      ⟨natCast_mem _ k, natCast_mem _ l⟩, Set.mem_iInter₂.2 fun t ht ↦ ?_⟩
    simpa only [C, Set.mem_ofPred_eq, map_mul, map_natCast] using h t ht
  have (v : HeightOneSpectrum ℤ) : Finite (ℤ ⧸ v.asIdeal) :=
    Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  obtain ⟨⟨ε, ε'⟩, ⟨hε, hε'⟩, h_mem⟩ :=
    ((isCompact_integralAdeles (R := ℤ) (K := ℚ)).prod
      (isCompact_integralAdeles (R := ℤ) (K := ℚ))).inter_iInter_nonempty C hC_closed
      h_fin
  rw [Set.mem_iInter] at h_mem
  -- `ψ_f` separates finite adeles, so `ε ε' = 1`
  have h_unit : ε * ε' = 1 := by
    refine finiteAdeleExtension_int_rat_injective E ?_
    rw [map_one, ← sub_eq_zero]
    refine eq_zero_of_forall_finiteAdeleAddChar_algebraMap_mul_eq_one fun ξ ↦ ?_
    rw [mul_sub, mul_one, AddChar.map_sub_eq_div, mul_comm, (h_mem _).2, div_self']
  refine ⟨.mkOfMulEqOne ⟨ε, hε⟩ ⟨ε', hε'⟩ (Subtype.ext h_unit), fun t ↦
    ⟨ζ (finiteAdeleAddChar E t), hζ _ (isOfFinOrder_coe_finiteAdeleAddChar t),
      (h_mem t).1.trans (by rw [coe_zhatUnitsMap, Units.val_mkOfMulEqOne])⟩⟩

end TauCeti.GlobalNumberFields
