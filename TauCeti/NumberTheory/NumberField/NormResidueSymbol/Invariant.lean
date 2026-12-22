/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Brauer.Kummer.Symbol
public import TauCeti.NumberTheory.ClassFieldTheory.Global.Brauer.PlaceInvariant
public import TauCeti.NumberTheory.NumberField.NormResidueSymbol.SymbolGroup
import TauCeti.FieldTheory.GaloisCohomology.MuTwo.LocalSymbol
import TauCeti.NumberTheory.LocalField.NormResidueSymbol.Invariant
import TauCeti.NumberTheory.NumberField.NormResidueSymbol.Quadratic
import TauCeti.RingTheory.RootsOfUnity.ZMod

/-!
# Local factors on `K₂` of a number field and Brauer invariants

Let `K` be a number field and `ζ ∈ K` a primitive `n`-th root of unity. A class `x ∈ K₂(K)` gives
two families indexed by the places `v` of `K`:

* the local factors `normResidueHomAt v n x ∈ μ_n(K)`, with `{a, b} ↦ (a, b)_v`;
* the local invariants `invAt K v (β_ζ(x)) ∈ ℚ/ℤ` of the Brauer symbol
  `β_ζ = brauerSymbol ζ hζ : K₂(K) → Br K`.

This file proves that at every place, finite or infinite, the local factor of `x` is `ζ ^ (-k)`
exactly when the local invariant of `β_ζ(x)` is `k / n`. The sign is the one of the signed
invariant formula for local fields, where the first entry of a symbol acts through the Artin map.
No assumption is made on the places above `n`. At a real place `n` is `1` or `2`, and for `n = 2`
the factor `-1` corresponds to the invariant `1 / 2`; at a complex place both sides are trivial.

Multiplying over any finite set `S` of places, `∏_{v ∈ S} normResidueHomAt v n x = ζ ^ (-k)`
exactly when `∑_{v ∈ S} invAt K v (β_ζ(x)) = k / n`. So the two families have the same support, and
the reciprocity law `∏_v normResidueHomAt v n x = 1`
(`TauCeti.GlobalNumberFields.finprod_normResidueHomAt_eq_one`) and the sum formula
`∑_v invAt K v (β_ζ(x)) = 0` (`TauCeti.ClassFieldTheory.finsum_invAt_eq_zero`) express the same
relation, multiplicatively and additively.

## Main results

* `TauCeti.GlobalNumberFields.coe_normResidueHomAt_eq_zpow_neg_iff`: the signed invariant formula
  on `K₂(K)` at every place.
* `TauCeti.GlobalNumberFields.coe_prod_normResidueHomAt_eq_zpow_neg_iff`: the same for a product
  of local factors over a finite set of places.
* `TauCeti.GlobalNumberFields.prod_normResidueHomAt_eq_one_iff`: such a product is `1` exactly
  when the corresponding invariants sum to zero.
* `TauCeti.GlobalNumberFields.support_invAt_brauerSymbol`: the local factors of `x` and the local
  invariants of `β_ζ(x)` have the same support.

## References

* J. S. Milne, *Class Field Theory*, Chapter III, §4, Remark 4.5, Chapter V, Theorem 5.3 and
  Example 5.4, and Chapter VIII, Theorem 4.2.
-/

public section

noncomputable section

namespace TauCeti.GlobalNumberFields

open ClassFieldTheory IsDedekindDomain IsDedekindDomain.HeightOneSpectrum SymbolGroup
  _root_.NumberField

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n] [HasEnoughRootsOfUnity K n]
  {ζ : K} (hζ : IsPrimitiveRoot ζ n)

/-- The signed invariant formula for a symbol at a finite place, from the formula in `K_v`. -/
private theorem finiteInvAt_kummerBrauerClass_of_eq_zpow (v : HeightOneSpectrum (𝓞 K))
    (a b : Kˣ) {k : ℤ} (hk : ((v.normResidueSymbolAtFinitePlace n a b : Kˣ) : K) = ζ ^ k) :
    finiteInvAt K v (kummerBrauerClass ζ hζ a b) = -((k / n : ℚ) : AddCircle (1 : ℚ)) := by
  rw [finiteInvAt_apply, brBaseChange_kummerBrauerClass]
  apply invMap_kummerBrauerClass_of_normResidueSymbol_eq_zpow
  rw [← map_zpow₀, ← hk, ← restrictRootsOfUnity_coe_apply,
    restrictRootsOfUnity_normResidueSymbolAtFinitePlace, RingHom.toMonoidHom_eq_coe]

/-- The signed invariant formula for a symbol at an infinite place. -/
private theorem infiniteInvAt_kummerBrauerClass_of_eq_zpow (w : InfinitePlace K)
    (a b : Kˣ) {k : ℤ} (hk : ((w.normResidueSymbol n a b : Kˣ) : K) = ζ ^ k) :
    infiniteInvAt K w (kummerBrauerClass ζ hζ a b) = -((k / n : ℚ) : AddCircle (1 : ℚ)) := by
  have hz (j : ℤ) := hζ.zpow_eq_zpow_iff_ratAddCircle (NeZero.ne n) k j
  rcases w.isReal_or_isComplex with hw | hw
  · -- A real place forces `n ≤ 2`, since `K_w` contains only the roots of unity `±1`.
    have hn : n ≤ 2 := by
      by_contra! h
      have h0 := NumberField.InfinitePlace.IsPrimitiveRoot.nrRealPlaces_eq_zero_of_two_lt h hζ
      exact InfinitePlace.not_isReal_iff_isComplex.2
        ((nrRealPlaces_eq_zero_iff.1 h0).isComplex w) hw
    obtain rfl | rfl : n = 1 ∨ n = 2 := by have := NeZero.pos n; omega
    · have h := nsmul_kummerBrauerClass_eq_zero ζ hζ a b
      rw [one_nsmul] at h
      simp [h, AddCircle.coe_intCast_eq_zero]
    · obtain rfl := hζ.eq_neg_one_of_two_right
      have : Invertible (2 : w.Completion) := invertibleOfNonzero (by
        have : CharZero w.Completion := charZero_of_injective_algebraMap (algebraMap K _).injective
        exact two_ne_zero)
      -- Both sides are read off the Hilbert sign `s` of `a` and `b` in `K_w`.
      obtain ⟨s, hs, hinv⟩ : ∃ s : ℤˣ,
          w.normResidueSymbol 2 a b = intUnitsMulEquivRootsOfUnityTwo K s ∧
            (kummerBrauerClass (algebraMap K w.Completion (-1))
              (hζ.map_of_injective (algebraMap K w.Completion).injective)
              (Units.map (algebraMap K w.Completion : K →* w.Completion) a)
              (Units.map (algebraMap K w.Completion : K →* w.Completion) b) = 0 ↔ s = 1) :=
        ⟨_, w.normResidueSymbol_two_eq a b,
          kummerBrauerClass_eq_zero_iff_hilbertSymbol_eq_one _ _ _⟩
      rw [hs, coe_intUnitsMulEquivRootsOfUnityTwo_apply] at hk
      rw [infiniteInvAt_apply, brBaseChange_kummerBrauerClass, infiniteInvMap_apply_eq_ite]
      simp only [hinv]
      rcases Int.units_eq_one_or s with rfl | rfl
      · rw [(hz 0).1 (by simpa using hk.symm)]
        simp
      · rw [(hz 1).1 (by simpa using hk.symm), eq_neg_iff_add_eq_zero]
        simp only [show (-1 : ℤˣ) ≠ 1 by decide, ite_false, ← AddCircle.coe_add]
        norm_num
  · rw [w.normResidueSymbol_eq_one_of_isComplex hw] at hk
    rw [infiniteInvAt_eq_zero_of_isComplex K w hw, (hz 0).1 (by simpa using hk.symm)]
    simp

/-- The injection `μ_n(K) → ℚ/ℤ`, `ζ ^ k ↦ k / n`. -/
private def rootsOfUnityLog : Additive (rootsOfUnity n K) →+ AddCircle (1 : ℚ) :=
  (ZMod.toRatAddCircle n).comp
    (hζ.isUnit_unit (NeZero.ne n)).zmodEquivRootsOfUnity.symm.toAddMonoidHom

omit [NumberField K] in
/-- `rootsOfUnityLog hζ η = k / n` exactly when `η = ζ ^ k`. -/
private theorem rootsOfUnityLog_eq_iff (η : Additive (rootsOfUnity n K)) (k : ℤ) :
    rootsOfUnityLog hζ η = ((k / n : ℚ) : AddCircle (1 : ℚ)) ↔
      ((η.toMul : Kˣ) : K) = ζ ^ k := by
  rw [rootsOfUnityLog, AddMonoidHom.comp_apply, ← ZMod.toRatAddCircle_intCast,
    (ZMod.toRatAddCircle_injective n).eq_iff, AddEquiv.coe_toAddMonoidHom,
    AddEquiv.symm_apply_eq, ← Additive.toMul.injective.eq_iff, Subtype.ext_iff, Units.ext_iff,
    IsPrimitiveRoot.coe_zmodEquivRootsOfUnity_apply_intCast, Units.val_zpow_eq_zpow_val,
    IsUnit.unit_spec]

/-- The signed invariant formula at every place, as an equality of homomorphisms `K₂(K) → ℚ/ℤ`. -/
private theorem rootsOfUnityLog_normResidueHomAt (v : Place K) (x : SymbolGroup K) :
    rootsOfUnityLog hζ (normResidueHomAt v n x) = -invAt K v (brauerSymbol ζ hζ x) := by
  suffices h : (rootsOfUnityLog hζ).comp (normResidueHomAt v n) =
      -(invAt K v).comp (brauerSymbol ζ hζ) from DFunLike.congr_fun h x
  refine addMonoidHom_ext fun a b ↦ ?_
  rw [AddMonoidHom.comp_apply, normResidueHomAt_symbol, neg_apply, AddMonoidHom.comp_apply,
    brauerSymbol_symbol]
  obtain ⟨j, -, hj⟩ := hζ.eq_pow_of_pow_eq_one
    (ξ := ((normResidueSymbolAt v n a b : Kˣ) : K)) <| by
      rw [← Units.val_pow_eq_pow_val, (mem_rootsOfUnity _ _).1 (Subtype.prop _), Units.val_one]
  rw [← zpow_natCast, eq_comm] at hj
  refine ((rootsOfUnityLog_eq_iff hζ _ _).2 (by rwa [toMul_ofMul])).trans ?_
  cases v with
  | inl v =>
    rw [normResidueSymbolAt_inl] at hj
    rw [invAt_inl, finiteInvAt_kummerBrauerClass_of_eq_zpow hζ v a b hj, neg_neg]
  | inr w =>
    rw [normResidueSymbolAt_inr] at hj
    rw [invAt_inr, infiniteInvAt_kummerBrauerClass_of_eq_zpow hζ w a b hj, neg_neg]

/-- **The signed invariant formula over a finite set of places.** For `x ∈ K₂(K)` and a finite set
`S` of places, the product over `S` of the local factors of `x` is `ζ ^ (-k)` exactly when the local
invariants over `S` of the Brauer symbol `β_ζ(x)` sum to `k / n`. -/
theorem coe_prod_normResidueHomAt_eq_zpow_neg_iff (S : Finset (Place K)) (x : SymbolGroup K)
    (k : ℤ) :
    (((∏ v ∈ S, (normResidueHomAt v n x).toMul : rootsOfUnity n K) : Kˣ) : K) = ζ ^ (-k) ↔
      ∑ v ∈ S, invAt K v (brauerSymbol ζ hζ x) = ((k / n : ℚ) : AddCircle (1 : ℚ)) := by
  rw [← toMul_sum, ← rootsOfUnityLog_eq_iff hζ, map_sum]
  simp only [rootsOfUnityLog_normResidueHomAt, Finset.sum_neg_distrib, Int.cast_neg, neg_div,
    AddCircle.coe_neg, neg_inj]

/-- **The signed invariant formula at a place of a number field.** For `x ∈ K₂(K)`, the local factor
of `x` at `v` is `ζ ^ (-k)` exactly when the local invariant at `v` of the Brauer symbol `β_ζ(x)` is
`k / n`. -/
theorem coe_normResidueHomAt_eq_zpow_neg_iff (v : Place K) (x : SymbolGroup K) (k : ℤ) :
    (((normResidueHomAt v n x).toMul : Kˣ) : K) = ζ ^ (-k) ↔
      invAt K v (brauerSymbol ζ hζ x) = ((k / n : ℚ) : AddCircle (1 : ℚ)) := by
  simpa only [Finset.prod_singleton, Finset.sum_singleton] using
    coe_prod_normResidueHomAt_eq_zpow_neg_iff hζ {v} x k

/-- **Products of local factors and sums of invariants.** For `x ∈ K₂(K)` and a finite set `S` of
places, the product over `S` of the local factors of `x` is `1` exactly when the local invariants
over `S` of the Brauer symbol `β_ζ(x)` sum to zero. -/
theorem prod_normResidueHomAt_eq_one_iff (S : Finset (Place K)) (x : SymbolGroup K) :
    ∏ v ∈ S, (normResidueHomAt v n x).toMul = 1 ↔
      ∑ v ∈ S, invAt K v (brauerSymbol ζ hζ x) = 0 := by
  simpa only [neg_zero, zpow_zero, Int.cast_zero, zero_div, AddCircle.coe_zero, Units.val_eq_one,
    OneMemClass.coe_eq_one] using coe_prod_normResidueHomAt_eq_zpow_neg_iff hζ S x 0

/-- The local factor of `x ∈ K₂(K)` at `v` is trivial exactly when the local invariant at `v` of the
Brauer symbol `β_ζ(x)` vanishes. -/
theorem normResidueHomAt_eq_zero_iff (v : Place K) (x : SymbolGroup K) :
    normResidueHomAt v n x = 0 ↔ invAt K v (brauerSymbol ζ hζ x) = 0 := by
  simpa using prod_normResidueHomAt_eq_one_iff hζ {v} x

/-- The local invariants of the Brauer symbol `β_ζ(x)` and the local factors of `x ∈ K₂(K)` are
nontrivial at the same places. -/
theorem support_invAt_brauerSymbol (x : SymbolGroup K) :
    Function.support (fun v : Place K ↦ invAt K v (brauerSymbol ζ hζ x)) =
      Function.support fun v : Place K ↦ normResidueHomAt v n x :=
  Set.ext fun v ↦ (normResidueHomAt_eq_zero_iff hζ v x).not.symm

end TauCeti.GlobalNumberFields
