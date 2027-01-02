/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.FixedPointFree
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import TauCeti.NumberTheory.LocalField.Unramified.ResidueField
public import TauCeti.RingTheory.Norm.Units
public import TauCeti.RingTheory.Valuation.Discrete.AddVal
import Mathlib.Data.Nat.Prime.Infinite
import TauCeti.Algebra.Ring.Frobenius.Lift
import TauCeti.Data.Nat.Factorization.Basic
import TauCeti.FieldTheory.Galois.Compositum
import TauCeti.FieldTheory.Galois.FixedField
import TauCeti.FieldTheory.Galois.Restriction
import TauCeti.FieldTheory.IntermediateField.Adjoin.BaseChange
import TauCeti.FieldTheory.IntermediateField.Isomorphic
import TauCeti.NumberTheory.LocalField.Henselian
import TauCeti.RingTheory.Algebraic.Basic
import TauCeti.RingTheory.AlgebraicIndependent.Automorphism
import TauCeti.RingTheory.AlgebraicIndependent.TranscendenceBasis
import TauCeti.RingTheory.DiscreteValuationRing.AlgClosedResidue
import TauCeti.RingTheory.LocalRing.DifferenceEquation
import TauCeti.RingTheory.LocalRing.Frobenius.Lift
import TauCeti.RingTheory.Valuation.Basic
import TauCeti.RingTheory.Valuation.ValuativeRel.Frobenius
import TauCeti.RingTheory.Valuation.ZPow

/-!
# Frobenius congruence, fixed fields, and transcendence of `Breve E`

Let `E` be a nonarchimedean local field with residue field `𝓀[E]` of cardinality `q`, and let `σ`
(`TauCeti.MaxUnramifiedCompletion.frobenius E`) be the arithmetic Frobenius of the completed maximal
unramified extension `Breve E`.

Every Galois automorphism of `E^{ur}/E` preserves the valuation on `E^{ur}`, so by continuity its
extension to `Breve E` preserves the canonical valuation of `Breve E`. In particular `σ` restricts
to an `𝒪[E]`-algebra automorphism `integerFrobenius E : 𝒪[Breve E] ≃ₐ[𝒪[E]] 𝒪[Breve E]` satisfying
the Frobenius congruence `σ(x) ≡ x^q (mod 𝓂[Breve E])` for every `x ∈ 𝒪[Breve E]`.

Uniformizer-adic approximation
(`ValuativeExtension.eq_self_iff_mem_range_algebraMap_of_valuation_sub_pow_lt_one`) then shows
that:
* the fixed field of `σ` on `Breve E` is `E`, and its fixed ring on `𝒪[Breve E]` is `𝒪[E]`;
* for every `n ≠ 0`, the fixed field of `σ^n` on `Breve E` is the finite unramified extension
  `E_n` of degree `n`;
* consequently an element of `Breve E` is algebraic over `E` if and only if it belongs to `E^{ur}`.

Diagonalizing the powers of `σ` on `𝒪[Breve E]` produces elements of `Breve E` transcendental over
`E` in every characteristic. When `CharZero E`, following [Chen], Proposition 2.0.3, solving
`σ(y_ℓ) = ℓ^{q-1} y_ℓ` for primes `ℓ` strictly larger than the residue characteristic produces an
infinite algebraically independent family in `Breve E`, proving that `Breve E` has infinite
transcendence degree over both `E` and `E^{ur}`.

## Main definitions

* `TauCeti.MaxUnramifiedCompletion.integerFrobenius E`: the restriction of `σ` to an `𝒪[E]`-algebra
  automorphism of `𝒪[Breve E]`.
* `TauCeti.MaxUnramifiedCompletion.fixedFieldFrobeniusPowEquiv`: the isomorphism of the intermediate
  field fixed by `σ^n` with `E_n`, for `n ≠ 0`.

## Main results

* `AlgHom.exists_frobenius_breve_comp_eq`: along every embedding of a normal extension `L/k` into
  `Breve E`, for a subfield `k` of `E`, the Frobenius `σ` acts on `L` by an automorphism over `k`.
* `TauCeti.MaxUnramifiedCompletion.frobenius_congr`,
  `TauCeti.MaxUnramifiedCompletion.residue_integerFrobenius`: `σ(x) ≡ x^q (mod 𝓂[Breve E])` for
  `x ∈ 𝒪[Breve E]`.
* `TauCeti.MaxUnramifiedCompletion.exists_residue_integerFrobenius_eq_pow`: `σ` lifts a nontrivial
  power `x ↦ x^(p^f)` of the Frobenius of `𝓀[Breve E]`.
* `TauCeti.MaxUnramifiedCompletion.of_integer_breve`: the reduction of statements about `Breve E`
  and `σ` to the complete discrete valuation ring `𝒪[Breve E]` with a lift of a power of Frobenius.
* `TauCeti.MaxUnramifiedCompletion.exists_minimalPeriod_frobenius_eq`: `σ` has elements of every
  minimal period `n ≠ 0`.
* `TauCeti.MaxUnramifiedCompletion.surjective_sub_iterate_integerFrobenius` and
  `TauCeti.MaxUnramifiedCompletion.surjective_commutatorMap_iterate_integerFrobenius`: Lang's
  theorem for the additive group and for the units of `𝒪[Breve E]`: for `n ≠ 0`, every element has
  the form `x - σⁿ x`, and every unit the form `x / σⁿ x` for a unit `x`.
* `TauCeti.MaxUnramifiedCompletion.exists_frobenius_eq_mul`: `σ(y) = c y` has a nonzero solution
  for every `c` of valuation `1`.
* `TauCeti.MaxUnramifiedCompletion.ker_normalizedValuation_subset_range_commutatorMap_iterate`:
  Lang's theorem for the units of `Breve E`: for `n ≠ 0`, every unit of `𝒪[Breve E]` has the form
  `z / σⁿ z`. More generally,
  `TauCeti.MaxUnramifiedCompletion.ker_normalizedValuation_comp_normUnits_subset_range_commutatorMap_iterate`
  is the same statement for a finite extension of `Breve E` and an extension of `σ` to it.
* `TauCeti.MaxUnramifiedCompletion.exists_isGalois_algEquiv_frobenius`: every Galois extension of
  `E` lies in a Galois extension of `Breve E` to which `σ` extends, which is finite if the given one
  is.
* `TauCeti.MaxUnramifiedCompletion.fixedPoints_frobenius`,
  `TauCeti.MaxUnramifiedCompletion.fixedField_zpowers_frobenius`,
  `TauCeti.MaxUnramifiedCompletion.fixedPoints_integerFrobenius`,
  `TauCeti.MaxUnramifiedCompletion.fixedPoints_frobenius_pow`: the fixed field of `σ` is `E`, its
  integral fixed ring is `𝒪[E]`, and the fixed field of `σ^n` (`n ≠ 0`) is `E_n`.
* `TauCeti.MaxUnramifiedCompletion.eq_zero_of_frobenius_pow_eq_zpow_mul`: a power of `σ` has no
  eigenvector with eigenvalue `ϖ ^ n`, for `n ≠ 0` and a unit `ϖ` of `E` of valuation `≠ 1`.
* `TauCeti.MaxUnramifiedCompletion.periodicPts_frobenius`: the periodic points of `σ` are the
  elements of `E^{ur}`.
* `TauCeti.MaxUnramifiedCompletion.coe_fixedFieldFrobeniusPowEquiv_symm_frobeniusAlgEquiv`,
  `TauCeti.MaxUnramifiedCompletion.coe_fixedFieldFrobeniusPowEquiv_symm_unramifiedExtensionFrobenius`:
  the isomorphism of the field fixed by `σ^n` with `E_n` carries `σ` to the arithmetic Frobenius of
  `E_n / E`. This gives the coefficient field in the cyclic presentation of the endomorphism algebra
  of a standard isocrystal over `Breve E`.
* `TauCeti.MaxUnramifiedCompletion.frobenius_pow_apply_of_pow_natCard_pow_eq_self`: `σ^m` raises the
  roots of `X^{q^n} − X` in `Breve E`, for `n ≠ 0`, to the `q^m`-th power.
* `TauCeti.MaxUnramifiedCompletion.isAlgebraic_iff_mem_range_coe`,
  `TauCeti.MaxUnramifiedCompletion.exists_transcendental`,
  `TauCeti.MaxUnramifiedCompletion.not_isAlgebraic`: the elements of `Breve E` algebraic over `E`
  are precisely `E^{ur}`, and `Breve E` contains transcendental elements over `E` in every
  characteristic.
* `TauCeti.MaxUnramifiedCompletion.transcendenceDegree_infinite`,
  `TauCeti.MaxUnramifiedCompletion.transcendenceDegree_unramified_infinite`: when `CharZero E`,
  `Breve E` has infinite transcendence degree over `E` and over `E^{ur}`.

## References

* M. Chen, *Composantes connexes géométriques d'espaces de modules de groupes `p`-divisibles*,
  Ann. Sci. Éc. Norm. Supér. (4) 47 (2014), 723–764, Proposition 2.0.3.
* X. He, *Some results on affine Deligne–Lusztig varieties*, Proc. ICM 2018, §4.3.
* R. E. Kottwitz, *Isocrystals with additional structure. II*, Compositio Math. 109 (1997), §1.1.
* [J.-P. Serre, *Corps Locaux*][serre1968], Chapter III, §5, and Chapter XIII, §2.
-/

public section
noncomputable section

open ValuativeRel UniformSpace IntermediateField

namespace TauCeti.MaxUnramifiedCompletion

universe u v

variable {E : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E]

/-! ### Galois invariance of the valuation and Frobenius congruence -/

/-- The continuous action of `Gal(E^{ur}/E)` on `Breve E` preserves the canonical valuation. -/
theorem galAction_valuation_eq (τ : Gal(Unramified E/E)) (x : Breve E) :
    valuation (Breve E) (galAction τ x) = valuation (Breve E) x :=
  Completion.valuation_eq_of_continuous (continuous_galAction τ) (fun _ ↦ map_eq_zero _)
    (galAction_coe τ) (fun r ↦ τ.valuation_eq (K := E) r) x

/-- Frobenius on `Breve E` preserves the canonical valuation. -/
theorem frobenius_valuation_eq (x : Breve E) :
    valuation (Breve E) (frobenius E x) = valuation (Breve E) x := by
  rw [frobenius_eq_galAction, galAction_valuation_eq]

variable (E) in
/-- The Frobenius of `Breve E` preserves the normalized discrete valuation. -/
theorem discreteNormalization_frobenius (x : Breve E) :
    (valuation (Breve E)).discreteNormalization ((frobenius E : Breve E →+* Breve E) x) =
      (valuation (Breve E)).discreteNormalization x :=
  (valuation (Breve E)).isEquiv_discreteNormalization.eq_iff.2 (frobenius_valuation_eq x)

/-- The action of `Gal(E^{ur}/E)` preserves the valuation ring `𝒪[Breve E]`. -/
@[simp]
theorem galAction_mem_integer_iff (τ : Gal(Unramified E/E)) (x : Breve E) :
    galAction τ x ∈ 𝒪[Breve E] ↔ x ∈ 𝒪[Breve E] := by
  simp only [Valuation.mem_integer_iff, galAction_valuation_eq]

/-- Frobenius on `Breve E` preserves the valuation ring `𝒪[Breve E]`. -/
@[simp]
theorem frobenius_mem_integer_iff (x : Breve E) :
    frobenius E x ∈ 𝒪[Breve E] ↔ x ∈ 𝒪[Breve E] := by
  rw [frobenius_eq_galAction, galAction_mem_integer_iff]

variable (E) in
/-- **The arithmetic Frobenius on the ring of integers `𝒪[Breve E]`** as an `𝒪[E]`-algebra
automorphism. -/
def integerFrobenius : 𝒪[Breve E] ≃ₐ[𝒪[E]] 𝒪[Breve E] :=
  (frobenius E).integerAlgEquivOfMemInteger frobenius_mem_integer_iff

/-- `integerFrobenius E` agrees with `frobenius E` upon coercion to `Breve E`. -/
@[simp]
theorem coe_integerFrobenius_apply (x : 𝒪[Breve E]) :
    (integerFrobenius E x : Breve E) = frobenius E (x : Breve E) :=
  (frobenius E).coe_integerAlgEquivOfMemInteger_apply frobenius_mem_integer_iff x

/-- `(integerFrobenius E).symm` agrees with `(frobenius E).symm` upon coercion to `Breve E`. -/
@[simp]
theorem coe_integerFrobenius_symm_apply (x : 𝒪[Breve E]) :
    ((integerFrobenius E).symm x : Breve E) = (frobenius E).symm (x : Breve E) :=
  (frobenius E).coe_integerAlgEquivOfMemInteger_symm_apply frobenius_mem_integer_iff x

/-- Iterates of `integerFrobenius E` agree with iterates of `frobenius E` upon coercion to
`Breve E`. -/
theorem coe_integerFrobenius_pow_apply (n : ℕ) (x : 𝒪[Breve E]) :
    ((integerFrobenius E ^ n) x : Breve E) = (frobenius E ^ n) (x : Breve E) :=
  (frobenius E).coe_integerAlgEquivOfMemInteger_pow_apply frobenius_mem_integer_iff n x

/-- **Congruence of Frobenius on `𝒪[E^{ur}]`.** For every integer `x` of `E^{ur}`,
`σ(x) ≡ x^q` modulo the maximal ideal. -/
theorem unramifiedFrobenius_congr {x : Unramified E} (hx : x ∈ 𝒪[Unramified E]) :
    valuation (Unramified E) (unramifiedFrobenius E x - x ^ Nat.card 𝓀[E]) < 1 := by
  obtain ⟨f, _, hxf⟩ := mem_maximalUnramifiedExtension_iff.1 x.property
  let L := unramifiedExtension E (AlgebraicClosure E) f
  let := finiteIntermediateFieldValuativeRel E (AlgebraicClosure E) L
  let := finiteIntermediateFieldTopology E (AlgebraicClosure E) L
  have := finiteIntermediateField_isNonarchimedeanLocalField E (AlgebraicClosure E) L
  have := finiteIntermediateField_valuativeExtension E (AlgebraicClosure E) L
  have : IsUnramified E L := isUnramified_unramifiedExtension
  let j : L →ₐ[E] Unramified E :=
    inclusion (unramifiedExtension_le_maximalUnramifiedExtension E (AlgebraicClosure E) f)
  let := j.toAlgebra
  have := j.valuativeExtension
  let xL : L := ⟨x.val, hxf⟩
  have hxL_eq : algebraMap L (Unramified E) xL = x :=
    Subtype.ext (IntermediateField.coe_inclusion _ _)
  have hxL1 : valuation L xL ≤ 1 :=
    (ValuativeExtension.valuation_algebraMap_le_one_iff xL).1 (by rw [hxL_eq]; exact hx)
  have hsub_eq : unramifiedFrobenius E x - x ^ Nat.card 𝓀[E] =
      algebraMap L (Unramified E)
        (frobeniusAlgEquiv (K := E) (L := L) xL - xL ^ Nat.card 𝓀[E]) := by
    refine Subtype.ext ?_
    have hcoe := coe_maximalUnramifiedFrobenius_apply_of_mem (K := E)
      (Ω := AlgebraicClosure E) (f := f) hxf
    have hx_pair : (⟨x.val, unramifiedExtension_le_maximalUnramifiedExtension E
        (AlgebraicClosure E) f hxf⟩ : Unramified E) = x := Subtype.ext rfl
    rw [hx_pair] at hcoe
    have hmap : ((algebraMap L (Unramified E)
        (frobeniusAlgEquiv (K := E) (L := L) xL - xL ^ Nat.card 𝓀[E]) : Unramified E) :
        AlgebraicClosure E) =
        ((frobeniusAlgEquiv (K := E) (L := L) xL - xL ^ Nat.card 𝓀[E] : L) :
          AlgebraicClosure E) :=
      IntermediateField.coe_inclusion _ _
    rw [hmap]
    simp only [AddSubgroupClass.coe_sub, SubmonoidClass.coe_pow, hcoe, xL]
  rw [hsub_eq, ValuativeExtension.valuation_algebraMap_lt_one_iff]
  exact valuation_frobeniusAlgEquiv_sub_pow (K := E) (L := L) ⟨xL, hxL1⟩

/-- **Congruence of Frobenius on `𝒪[Breve E]`.** For every integer `x` of `Breve E`,
`σ(x) − x^q` has valuation strictly less than `1`, i.e., lies in `𝓂[Breve E]`. -/
theorem frobenius_congr {x : Breve E} (hx : x ∈ 𝒪[Breve E]) :
    valuation (Breve E) (frobenius E x - x ^ Nat.card 𝓀[E]) < 1 := by
  have hcont : Continuous fun z : 𝒪[Breve E] ↦ frobenius E z.val - z.val ^ Nat.card 𝓀[E] :=
    (continuous_frobenius.comp continuous_subtypeVal).sub
      (continuous_subtypeVal.pow (Nat.card 𝓀[E]))
  refine Completion.valuation_lt_one_of_continuous_integer (K := Unramified E) hcont
    (fun y ↦ ?_) ⟨x, hx⟩
  have hcoe : ((algebraMap 𝒪[Unramified E] 𝒪[Breve E] y : 𝒪[Breve E]) : Breve E) =
      ((y : Unramified E) : Breve E) := by
    rw [Valuation.HasExtension.val_algebraMap, Completion.algebraMap_def, Algebra.algebraMap_self,
      RingHom.id_apply]
  rw [hcoe, frobenius_coe]
  have hcast : ((unramifiedFrobenius E (y : Unramified E) : Unramified E) : Breve E) -
      ((y : Unramified E) : Breve E) ^ Nat.card 𝓀[E] =
      ((unramifiedFrobenius E (y : Unramified E) - (y : Unramified E) ^ Nat.card 𝓀[E] :
        Unramified E) : Breve E) :=
    ((Completion.coe_sub _ _).trans
      (congrArg _ (map_pow Completion.coeRingHom (y : Unramified E) _))).symm
  rw [hcast, ← map_one (valuation (Breve E)), ← (valuation (Breve E)).vlt_iff_lt,
    ← Completion.coe_one, Completion.coe_vlt_coe_iff, (valuation (Unramified E)).vlt_iff_lt,
    map_one]
  exact unramifiedFrobenius_congr y.property

/-- On `𝒪[Breve E]`, `integerFrobenius E x - x ^ q` lies in the maximal ideal `𝓂[Breve E]`. -/
theorem integerFrobenius_sub_pow_mem_maximalIdeal (x : 𝒪[Breve E]) :
    integerFrobenius E x - x ^ Nat.card 𝓀[E] ∈ 𝓂[Breve E] :=
  (frobenius E).integerAlgEquivOfMemInteger_sub_pow_mem_maximalIdeal
    frobenius_mem_integer_iff (fun _ hz ↦ frobenius_congr hz) x

/-- Reduction modulo `𝓂[Breve E]` intertwines `integerFrobenius E` with the `q`-th power map on
`𝓀[Breve E]`. -/
@[simp]
theorem residue_integerFrobenius (x : 𝒪[Breve E]) :
    IsLocalRing.residue 𝒪[Breve E] (integerFrobenius E x) =
      IsLocalRing.residue 𝒪[Breve E] x ^ Nat.card 𝓀[E] :=
  (frobenius E).residue_integerAlgEquivOfMemInteger_of_valuation_sub_pow_lt_one
    frobenius_mem_integer_iff (fun _ hz ↦ frobenius_congr hz) x

/-- Reduction modulo `𝓂[Breve E]` intertwines the `n`-th power of `integerFrobenius E` with the
`q^n`-th power map on `𝓀[Breve E]`. -/
theorem residue_integerFrobenius_pow (n : ℕ) (x : 𝒪[Breve E]) :
    IsLocalRing.residue 𝒪[Breve E] ((integerFrobenius E ^ n) x) =
      IsLocalRing.residue 𝒪[Breve E] x ^ Nat.card 𝓀[E] ^ n :=
  (frobenius E).residue_integerAlgEquivOfMemInteger_pow_of_valuation_sub_pow_lt_one
    frobenius_mem_integer_iff (fun _ hz ↦ frobenius_congr hz) n x

variable (E) in
/-- The Frobenius of the ring of integers of `Breve E` lifts a nontrivial power of the Frobenius of
its residue field. -/
theorem exists_residue_integerFrobenius_eq_pow :
    ∃ p f : ℕ, Fact p.Prime ∧ CharP 𝓀[Breve E] p ∧ f ≠ 0 ∧
      ∀ x : 𝒪[Breve E], IsLocalRing.residue 𝒪[Breve E] (integerFrobenius E x) =
        IsLocalRing.residue 𝒪[Breve E] x ^ p ^ f := by
  obtain ⟨p, hp⟩ := CharP.exists 𝓀[E]
  have := Fintype.ofFinite 𝓀[E]
  obtain ⟨f, hp', hf⟩ := FiniteField.card 𝓀[E] p
  exact ⟨p, f, ⟨hp'⟩, charP_of_injective_algebraMap (algebraMap 𝓀[E] 𝓀[Breve E]).injective p,
    f.ne_zero, fun x ↦ by simp [Nat.card_eq_fintype_card, hf]⟩

/-- **Reduction to the ring of integers of `Breve E`.** To prove a statement about `Breve E` and
`σ`, one may use that `σ` restricts to an endomorphism of the complete discrete valuation ring
`𝒪[Breve E]` which lifts a nontrivial power of Frobenius, and that every uniformizer of `E` is
the image of a uniformizer of `𝒪[Breve E]` which is fixed by `σ`. -/
theorem of_integer_breve {P : Prop}
    (h : ∀ {p f : ℕ} [Fact p.Prime] [CharP 𝓀[Breve E] p] {φ : 𝒪[Breve E] →+* 𝒪[Breve E]},
      (∀ x, (frobenius E : Breve E →+* Breve E) (algebraMap 𝒪[Breve E] (Breve E) x) =
        algebraMap 𝒪[Breve E] (Breve E) (φ x)) → f ≠ 0 →
      (∀ x, IsLocalRing.residue 𝒪[Breve E] (φ x) = IsLocalRing.residue 𝒪[Breve E] x ^ p ^ f) →
      (∀ {π : 𝒪[E]}, Irreducible π → ∃ ϖ, Irreducible ϖ ∧ φ ϖ = ϖ ∧
        algebraMap 𝒪[Breve E] (Breve E) ϖ = algebraMap E (Breve E) π) → P) : P := by
  obtain ⟨p, f, _, _, hf, hφ⟩ := exists_residue_integerFrobenius_eq_pow E
  refine h (φ := (integerFrobenius E : 𝒪[Breve E] →+* 𝒪[Breve E]))
    (by simp [Algebra.algebraMap_ofSubsemiring_apply]) hf hφ
    fun {π} hπ ↦ ⟨_, hπ.algebraMap_integer_breve, by simp,
      algebraMap_algebraMap_integer_breve π⟩

variable (E) in
/-- The Frobenius of `Breve E` has elements of every minimal period `n ≠ 0`. -/
theorem exists_minimalPeriod_frobenius_eq {n : ℕ} (hn : n ≠ 0) :
    ∃ x, Function.minimalPeriod (frobenius E : Breve E →+* Breve E) x = n := by
  obtain ⟨p, f, _, _, hf, hφ⟩ := exists_residue_integerFrobenius_eq_pow E
  exact IsLocalRing.exists_minimalPeriod_eq_of_injective (i := algebraMap 𝒪[Breve E] (Breve E))
    (φ := (integerFrobenius E : 𝒪[Breve E] →+* 𝒪[Breve E])) Subtype.val_injective
    (by simp [Algebra.algebraMap_ofSubsemiring_apply]) hf hφ hn

/-- For every `n : ℕ` and `x ∈ 𝒪[Breve E]`, `(σ ^ n)(x) ≡ x^{q^n} (mod 𝓂[Breve E])`. -/
theorem frobenius_pow_congr (n : ℕ) {x : Breve E} (hx : x ∈ 𝒪[Breve E]) :
    valuation (Breve E) ((frobenius E ^ n) x - x ^ Nat.card 𝓀[E] ^ n) < 1 :=
  (frobenius E).valuation_pow_sub_pow_lt_one_of_valuation_sub_pow_lt_one
    Nat.card_pos.ne' (fun _ hz ↦ frobenius_congr hz) n hx

/-! ### Frobenius on the units -/

/-- The normalized valuation is invariant under Frobenius. -/
theorem normalizedValuation_comp_frobenius :
    (valuation (Breve E)).normalizedValuation.comp
        (Units.map (frobenius E : Breve E →* Breve E)) =
      (valuation (Breve E)).normalizedValuation :=
  Valuation.comp_unitsMap_eq_self (Valuation.toAdd_normalizedValuation_apply _)
    (discreteNormalization_frobenius E)

/-- **Lang's theorem for the units of a finite extension of `Breve E`**: let `φ` be an endomorphism
of a finite extension `L` of `Breve E` that extends Frobenius. For `n ≠ 0`, every element of `L`
whose norm to `Breve E` is a unit of the valuation ring has the form `z / φⁿ z`. -/
theorem ker_normalizedValuation_comp_normUnits_subset_range_commutatorMap_iterate {L F : Type*}
    [Field L] [Algebra (Breve E) L] [FiniteDimensional (Breve E) L] [FunLike F L L]
    [RingHomClass F L L] {φ : F}
    (hφ : ∀ x, φ (algebraMap (Breve E) L x) = algebraMap (Breve E) L (frobenius E x))
    {n : ℕ} (hn : n ≠ 0) :
    (((valuation (Breve E)).normalizedValuation.comp
      (Algebra.normUnits (Breve E) : Lˣ →* (Breve E)ˣ)).ker : Set Lˣ) ⊆
      Set.range (MonoidHom.commutatorMap (Units.map (φ : L →* L))^[n]) := by
  intro x hx
  let v := valuation (Breve E)
  let u : 𝒪[Breve E]ˣ := v.valuationSubring.unitGroupMulEquiv ⟨Algebra.normUnits (Breve E) x,
    (v.mem_unitGroup_iff _ _).2 (v.normalizedValuation_eq_one_iff.mp hx)⟩
  have hu : Algebra.norm (Breve E) (x : L) = algebraMap 𝒪[Breve E] (Breve E) u := by
    rw [← Algebra.coe_normUnits]
    -- The equivalence with the units of `𝒪[Breve E]` does not move the element of `Breve E`.
    rfl
  refine of_integer_breve (E := E) fun {p f _ _ σ} hσ₀ hf hpow _ ↦ ?_
  let := Algebra.restrictScalars 𝒪[Breve E] (Breve E) L
  have := IsScalarTower.restrictScalars 𝒪[Breve E] (Breve E) L
  have hσ : Function.Semiconj (algebraMap 𝒪[Breve E] L) σ φ := fun r ↦ by
    rw [IsScalarTower.algebraMap_apply 𝒪[Breve E] (Breve E) L,
      IsScalarTower.algebraMap_apply 𝒪[Breve E] (Breve E) L, hφ, ← hσ₀, RingHom.coe_coe]
  have hval : Function.Semiconj Units.val (Units.map (φ : L →* L)) φ := fun _ ↦ by
    rw [Units.coe_map, MonoidHom.coe_ofClass]
  obtain ⟨z, hz⟩ := exists_units_div_map_eq_of_norm_eq (K := Breve E) (σ := σ ^ n)
    (φ := (φ : L →+* L) ^ n) (mul_ne_zero hf hn) (fun r ↦ by
      rw [(IsLocalRing.residue 𝒪[Breve E]).map_pow_endomorphism_apply hpow, ← pow_mul])
    (fun r ↦ by rw [RingHom.coe_pow, RingHom.coe_pow, RingHom.coe_coe, (hσ.iterate_right n).eq])
    ⟨u, hu⟩
  refine ⟨z, Units.ext ?_⟩
  rw [MonoidHom.commutatorMap_apply, Units.val_div_eq_div_val, (hval.iterate_right n).eq,
    ← hz, RingHom.coe_pow, RingHom.coe_coe]

/-- **Extension of Frobenius to a Galois extension.** Every Galois extension `M` of `E` is contained
in a Galois extension `L` of `Breve E` to which Frobenius extends. If `M / E` is finite, so is
`L / Breve E`. -/
theorem exists_isGalois_algEquiv_frobenius {E : Type u} [Field E] [ValuativeRel E]
    [TopologicalSpace E] [IsNonarchimedeanLocalField E] (M : Type v) [Field M]
    [Algebra E M] [IsGalois E M] :
    ∃ (L : Type max v u) (_ : Field L) (_ : Algebra E L) (_ : Algebra (Breve E) L)
      (_ : IsScalarTower E (Breve E) L) (_ : Algebra M L) (_ : IsScalarTower E M L),
      (FiniteDimensional E M → FiniteDimensional (Breve E) L) ∧ IsGalois (Breve E) L ∧
        ∃ φ : L ≃ₐ[E] L, ∀ x, φ (algebraMap (Breve E) L x) =
          algebraMap (Breve E) L (frobenius E x) := by
  obtain ⟨L, _, _, _, _, _, _, hfin, hgal, hs⟩ :=
    IntermediateField.exists_isGalois_fieldRange_sup_fieldRange_eq_top E M (Breve E)
  exact ⟨L, _, _, _, inferInstance, _, inferInstance, hfin, hgal,
    (frobenius E).exists_algEquiv_apply_algebraMap_of_fieldRange_sup_fieldRange_eq_top hs⟩

/-- Let `k` be a field with a homomorphism to `E`, and let `L` be a normal extension of `k`. Along
every embedding of `L` over `k` into `Breve E`, the Frobenius acts on `L` by an automorphism over
`k`. -/
theorem _root_.AlgHom.exists_frobenius_breve_comp_eq {k L : Type*} [Field k] [Algebra k E]
    [Field L] [Algebra k L] [Normal k L] (ι : L →ₐ[k] Breve E) :
    ∃ τ : L ≃ₐ[k] L, ∀ x, frobenius E (ι x) = ι (τ x) :=
  ⟨ι.restrictNormalHom ((frobenius E).restrictScalars k), fun x ↦ by
    rw [AlgHom.restrictNormalHom_commutes, AlgEquiv.restrictScalars_apply]⟩

/-- **Lang's theorem for the units of `Breve E`**: for `n ≠ 0`, every unit of the valuation ring of
`Breve E` has the form `z / σⁿ z`. -/
theorem ker_normalizedValuation_subset_range_commutatorMap_iterate {n : ℕ} (hn : n ≠ 0) :
    ((valuation (Breve E)).normalizedValuation.ker : Set (Breve E)ˣ) ⊆
      Set.range (MonoidHom.commutatorMap (Units.map (frobenius E : Breve E →* Breve E))^[n]) := by
  have h := ker_normalizedValuation_comp_normUnits_subset_range_commutatorMap_iterate (E := E)
    (L := Breve E) (φ := frobenius E) (fun x ↦ by simp only [Algebra.algebraMap_self_apply]) hn
  have hid : (Algebra.normUnits (Breve E) : (Breve E)ˣ →* (Breve E)ˣ) = .id _ :=
    MonoidHom.ext (Algebra.normUnits_self _)
  rwa [hid, MonoidHom.comp_id] at h

/-! ### Fixed points of Frobenius -/

/-- An element of `Breve E` is fixed by Frobenius if and only if it belongs to the image of `E`. -/
theorem frobenius_eq_self_iff {x : Breve E} :
    frobenius E x = x ↔ x ∈ Set.range (algebraMap E (Breve E)) :=
  ValuativeExtension.eq_self_iff_mem_range_algebraMap_of_valuation_sub_pow_lt_one
    mapValueGroupWithZero_breve_surjective (frobenius E) (fun _ hz ↦ frobenius_congr hz) x

variable (E) in
/-- **The fixed field of Frobenius on `Breve E` is the base local field `E`.** -/
theorem fixedPoints_frobenius :
    {x : Breve E | frobenius E x = x} = Set.range (algebraMap E (Breve E)) :=
  Set.ext fun _ ↦ frobenius_eq_self_iff

variable (E) in
/-- **The fixed ring of Frobenius on `𝒪[Breve E]` is `𝒪[E]`.** -/
theorem fixedPoints_integerFrobenius :
    {x : 𝒪[Breve E] | integerFrobenius E x = x} = Set.range (algebraMap 𝒪[E] 𝒪[Breve E]) :=
  Set.ext fun x ↦
    (frobenius E).integerAlgEquivOfMemInteger_eq_self_iff_mem_range_algebraMap
      frobenius_mem_integer_iff mapValueGroupWithZero_breve_surjective
      (fun _ hz ↦ frobenius_congr hz) x

/-- The `n`-th power of Frobenius on `Breve E` extends the `n`-th power of the arithmetic
Frobenius of `E^{ur}`. -/
@[simp]
theorem frobenius_pow_coe (n : ℕ) (x : Unramified E) :
    (frobenius E ^ n) (x : Breve E) = ((unramifiedFrobenius E ^ n) x : Breve E) := by
  rw [frobenius_eq_galAction, ← map_pow, galAction_coe]

/-- The `n`-th power of Frobenius on `Breve E`, for an integer `n`, extends the `n`-th power of the
arithmetic Frobenius of `E^{ur}`. -/
@[simp]
theorem frobenius_zpow_coe (x : Unramified E) (n : ℤ) :
    (frobenius E ^ n) (x : Breve E) = ((unramifiedFrobenius E ^ n) x : Breve E) := by
  rw [frobenius_eq_galAction, ← map_zpow, galAction_coe]

/-- **The fixed field of `σ^n` (`n ≠ 0`) on `Breve E` is the unramified extension `E_n` of degree
`n`.** -/
theorem fixedPoints_frobenius_pow {n : ℕ} (hn : n ≠ 0) :
    {x : Breve E | (frobenius E ^ n) x = x} =
      Set.range (unramifiedExtensionEmbedding E n) := by
  let L := unramifiedExtension E (AlgebraicClosure E) n
  let := finiteIntermediateFieldValuativeRel E (AlgebraicClosure E) L
  let := finiteIntermediateFieldTopology E (AlgebraicClosure E) L
  have := finiteIntermediateField_isNonarchimedeanLocalField E (AlgebraicClosure E) L
  have := finiteIntermediateField_valuativeExtension E (AlgebraicClosure E) L
  have : IsUnramified E L := isUnramified_unramifiedExtension
  let j : L →ₐ[E] Unramified E :=
    inclusion (unramifiedExtension_le_maximalUnramifiedExtension E (AlgebraicClosure E) n)
  let := j.toAlgebra
  have : IsScalarTower E L (Unramified E) := .of_algebraMap_eq fun c ↦ (j.commutes c).symm
  have := j.valuativeExtension
  have : ContinuousConstSMul L (Unramified E) :=
    IsScalarTower.continuousConstSMul L (Unramified E) (Unramified E)
  have : UniformContinuousConstSMul L (Unramified E) :=
    uniformContinuousConstSMul_of_continuousConstSMul L (Unramified E)
  have : ValuativeExtension L (Breve E) := ValuativeExtension.trans L (Unramified E) (Breve E)
  have hsurjL : Function.Surjective (ValuativeExtension.mapValueGroupWithZero L (Breve E)) :=
    ValuativeExtension.mapValueGroupWithZero_surjective_of_isScalarTower E
      mapValueGroupWithZero_breve_surjective
  have hfixL (z : L) :
      (frobenius E ^ n) (algebraMap L (Breve E) z) = algebraMap L (Breve E) z := by
    have hord : orderOf (frobeniusAlgEquiv (K := E) (L := L)) = n := by
      rw [orderOf_frobeniusAlgEquiv, IsUnramified.inertiaDegree_eq_finrank,
        finrank_unramifiedExtension hn]
    have hpowL : (frobeniusAlgEquiv (K := E) (L := L) ^ n) z = z := by
      have h1 := hord ▸ pow_orderOf_eq_one (frobeniusAlgEquiv (K := E) (L := L))
      exact congr($h1 z)
    have hcoe := coe_maximalUnramifiedFrobenius_zpow_apply_of_mem (K := E)
      (Ω := AlgebraicClosure E) (f := n) (n : ℤ) z.property
    rw [zpow_natCast, zpow_natCast, hpowL] at hcoe
    have hU : (unramifiedFrobenius E ^ n) (algebraMap L (Unramified E) z) =
        algebraMap L (Unramified E) z :=
      Subtype.ext (hcoe.trans (IntermediateField.coe_inclusion _ _).symm)
    rw [Completion.algebraMap_def, frobenius_pow_coe, hU]
  let σL : Breve E ≃ₐ[L] Breve E := .ofCommutes (frobenius E ^ n).toRingEquiv hfixL
  have hcardL : Nat.card 𝓀[L] = Nat.card 𝓀[E] ^ n := by
    rw [natCard_residueField E L, IsUnramified.inertiaDegree_eq_finrank,
      finrank_unramifiedExtension hn]
  ext x
  simp only [Set.mem_range, unramifiedExtensionEmbedding_apply]
  exact ValuativeExtension.eq_self_iff_mem_range_algebraMap_of_valuation_sub_pow_lt_one
    hsurjL σL (fun _ hz ↦ hcardL ▸ frobenius_pow_congr n hz) x

/-- Let `ϖ` be a unit of `E` whose valuation is not `1`. A power of the Frobenius of `Breve E` has
no eigenvector with eigenvalue `ϖ ^ n` for `n ≠ 0`: if `σ ^ r c = ϖ ^ n c`, then `c = 0`. -/
theorem eq_zero_of_frobenius_pow_eq_zpow_mul {ϖ : Eˣ} (hϖ : valuation E ϖ ≠ 1) (r : ℕ)
    (n : ℤ) (hn : n ≠ 0) (c : Breve E) (hc : (frobenius E ^ r) c =
      ((Units.map (algebraMap E (Breve E) : E →* Breve E) ϖ ^ n : (Breve E)ˣ) : Breve E) * c) :
    c = 0 := by
  refine (valuation (Breve E)).eq_zero_of_apply_eq_zpow_mul (σ := ⇑(frobenius E ^ r))
    (fun x ↦ ?_) ?_ hn hc
  · rw [frobenius_eq_galAction, ← map_pow, galAction_valuation_eq]
  · rw [Units.coe_map, MonoidHom.coe_ofClass]
    exact (Valuation.HasExtension.val_map_eq_one_iff (valuation E) (valuation (Breve E)) _).not.2 hϖ

variable (E) in
/-- **The periodic points of Frobenius on `Breve E` are the elements of `E^{ur}`.** -/
theorem periodicPts_frobenius :
    Function.periodicPts (frobenius E) = Set.range ((↑) : Unramified E → Breve E) := by
  ext x
  constructor
  · rintro ⟨n, hn, hx⟩
    have hmem : x ∈ {z : Breve E | (frobenius E ^ n) z = z} := by
      rwa [Set.mem_ofPred_eq, AlgEquiv.coe_pow]
    rw [fixedPoints_frobenius_pow hn.ne'] at hmem
    obtain ⟨z, rfl⟩ := hmem
    exact ⟨_, (unramifiedExtensionEmbedding_apply E _ z).symm⟩
  · rintro ⟨y, rfl⟩
    obtain ⟨n, hn, hy⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := E)
      y).exists_pow_apply_eq_self_of_algEquiv (unramifiedFrobenius E)
    refine ⟨n, Nat.pos_of_ne_zero hn, ?_⟩
    rw [Function.IsPeriodicPt, Function.IsFixedPt, ← AlgEquiv.coe_pow, frobenius_pow_coe, hy]

/-! ### The fixed field of `σ^n` as an intermediate field -/

variable (E) in
/-- The field fixed by the Frobenius of `Breve E` is `E`, as an intermediate field. -/
theorem fixedField_zpowers_frobenius : fixedField (Subgroup.zpowers (frobenius E)) = ⊥ :=
  eq_bot_iff.2 fun _ hx ↦
    mem_bot.2 (frobenius_eq_self_iff.1 ((mem_fixedField_zpowers_iff _ _).1 hx))

variable (E) in
/-- **The image of `E_n` in `Breve E` is the field fixed by `σ^n`**, for `n ≠ 0`. -/
theorem fieldRange_unramifiedExtensionEmbedding {n : ℕ} (hn : n ≠ 0) :
    (unramifiedExtensionEmbedding E n).fieldRange =
      fixedField (Subgroup.zpowers (frobenius E ^ n)) := by
  ext x
  rw [mem_fixedField_zpowers_iff, AlgHom.mem_fieldRange]
  exact (Set.ext_iff.1 (fixedPoints_frobenius_pow hn) x).symm

variable (E) in
/-- **The field fixed by `σ^n` on `Breve E` is the unramified extension `E_n` of degree `n`**,
for `n ≠ 0`. -/
def fixedFieldFrobeniusPowEquiv {n : ℕ} (hn : n ≠ 0) :
    fixedField (Subgroup.zpowers (frobenius E ^ n)) ≃ₐ[E]
      unramifiedExtension E (AlgebraicClosure E) n :=
  (algHomFieldRangeEquiv _
    ⟨unramifiedExtensionEmbedding E n, fieldRange_unramifiedExtensionEmbedding E hn⟩).symm

/-- The inverse of `fixedFieldFrobeniusPowEquiv` is the embedding of `E_n` into `Breve E`. -/
@[simp]
theorem coe_fixedFieldFrobeniusPowEquiv_symm_apply {n : ℕ} (hn : n ≠ 0)
    (x : unramifiedExtension E (AlgebraicClosure E) n) :
    ((fixedFieldFrobeniusPowEquiv E hn).symm x : Breve E) = unramifiedExtensionEmbedding E n x := by
  rw [fixedFieldFrobeniusPowEquiv, AlgEquiv.symm_symm, coe_algHomFieldRangeEquiv_apply]

/-- `fixedFieldFrobeniusPowEquiv`, followed by the embedding of `E_n` into `Breve E`, is the
inclusion of the fixed field. -/
@[simp]
theorem unramifiedExtensionEmbedding_fixedFieldFrobeniusPowEquiv {n : ℕ} (hn : n ≠ 0)
    (x : fixedField (Subgroup.zpowers (frobenius E ^ n))) :
    unramifiedExtensionEmbedding E n (fixedFieldFrobeniusPowEquiv E hn x) = x := by
  rw [← coe_fixedFieldFrobeniusPowEquiv_symm_apply hn, AlgEquiv.symm_apply_apply]

section Frobenius

variable {n : ℕ} [ValuativeRel (unramifiedExtension E (AlgebraicClosure E) n)]
  [TopologicalSpace (unramifiedExtension E (AlgebraicClosure E) n)]
  [IsNonarchimedeanLocalField (unramifiedExtension E (AlgebraicClosure E) n)]
  [ValuativeExtension E (unramifiedExtension E (AlgebraicClosure E) n)]

attribute [local instance] isUnramified_unramifiedExtension

/-- The isomorphism of the field fixed by `σ^n` with `E_n` carries `σ` to the arithmetic
Frobenius of `E_n / E`. -/
theorem coe_fixedFieldFrobeniusPowEquiv_symm_frobeniusAlgEquiv (hn : n ≠ 0)
    (x : fixedField (Subgroup.zpowers (frobenius E ^ n))) :
    ((fixedFieldFrobeniusPowEquiv E hn).symm
        (frobeniusAlgEquiv (K := E) (fixedFieldFrobeniusPowEquiv E hn x)) : Breve E) =
      frobenius E x := by
  rw [coe_fixedFieldFrobeniusPowEquiv_symm_apply, ← frobenius_unramifiedExtensionEmbedding,
    unramifiedExtensionEmbedding_fixedFieldFrobeniusPowEquiv]

end Frobenius

/-- The isomorphism of the field fixed by `σ^n` with `E_n` carries `σ` to the arithmetic Frobenius
`unramifiedExtensionFrobenius` of `E_n / E`, which needs no choice of a local field structure on
`E_n`. -/
theorem coe_fixedFieldFrobeniusPowEquiv_symm_unramifiedExtensionFrobenius {n : ℕ} (hn : n ≠ 0)
    (x : fixedField (Subgroup.zpowers (frobenius E ^ n))) :
    ((fixedFieldFrobeniusPowEquiv E hn).symm (unramifiedExtensionFrobenius E (AlgebraicClosure E) n
        (fixedFieldFrobeniusPowEquiv E hn x)) : Breve E) = frobenius E x := by
  let F := unramifiedExtension E (AlgebraicClosure E) n
  let := finiteIntermediateFieldValuativeRel E (AlgebraicClosure E) F
  let := finiteIntermediateFieldTopology E (AlgebraicClosure E) F
  have := finiteIntermediateField_isNonarchimedeanLocalField E (AlgebraicClosure E) F
  have := finiteIntermediateField_valuativeExtension E (AlgebraicClosure E) F
  have : IsUnramified E F := isUnramified_unramifiedExtension
  rw [unramifiedExtensionFrobenius_eq_frobeniusAlgEquiv]
  exact coe_fixedFieldFrobeniusPowEquiv_symm_frobeniusAlgEquiv hn x

/-! ### Algebraic elements and transcendence of `Breve E` -/

/-- **An element of `Breve E` is algebraic over `E` if and only if it belongs to `E^{ur}`.** -/
theorem isAlgebraic_iff_mem_range_coe {x : Breve E} :
    IsAlgebraic E x ↔ x ∈ Set.range ((↑) : Unramified E → Breve E) := by
  refine ⟨fun hx ↦ ?_, ?_⟩
  · obtain ⟨n, hn, hnx⟩ := hx.exists_pow_apply_eq_self_of_algEquiv (frobenius E)
    rw [← periodicPts_frobenius]
    exact ⟨n, Nat.pos_of_ne_zero hn, by
      rwa [Function.IsPeriodicPt, Function.IsFixedPt, ← AlgEquiv.coe_pow]⟩
  · rintro ⟨y, rfl⟩
    obtain ⟨p, hp0, hpy⟩ := Algebra.IsAlgebraic.isAlgebraic (R := E) y
    refine ⟨p, hp0, ?_⟩
    rw [← coe_toAlgHom, Polynomial.aeval_algHom_apply, hpy, map_zero]

/-- **The equation of the powers of Frobenius on `Breve E`.** The `m`-th power of Frobenius raises
every root of `X^{q^n} − X` in `Breve E`, for `n ≠ 0`, to the `q^m`-th power. -/
theorem frobenius_pow_apply_of_pow_natCard_pow_eq_self {x : Breve E} {n : ℕ} (hn : n ≠ 0)
    (hx : x ^ Nat.card 𝓀[E] ^ n = x) (m : ℕ) :
    (frobenius E ^ m) x = x ^ Nat.card 𝓀[E] ^ m := by
  have halg : IsAlgebraic E x :=
    ⟨.X ^ Nat.card 𝓀[E] ^ n - .X, Polynomial.X_pow_sub_X_ne_zero
      (Nat.one_lt_pow hn Finite.one_lt_card), by simp [hx]⟩
  obtain ⟨ζ, rfl⟩ := isAlgebraic_iff_mem_range_coe.mp halg
  have hpow (k : ℕ) : ((ζ ^ k : Unramified E) : Breve E) = (ζ : Breve E) ^ k := by
    rw [← Completion.coeRingHom_apply, map_pow, Completion.coeRingHom_apply]
  rw [← hpow] at hx ⊢
  rw [frobenius_pow_coe, maximalUnramifiedFrobenius_pow_apply_of_pow_natCard_pow_eq_self hn
    (Completion.coe_injective _ hx)]

/-- **The equation of Frobenius on the roots of `X^{q^n} − X` in `Breve E`.** Frobenius raises
them to the `q`-th power, for `n ≠ 0`. These roots lie in `E^{ur}`; for elements that are given
in `E^{ur}` this is `frobenius_coe_of_pow_natCard_pow_eq_self`. -/
theorem frobenius_apply_of_pow_natCard_pow_eq_self {x : Breve E} {n : ℕ} (hn : n ≠ 0)
    (hx : x ^ Nat.card 𝓀[E] ^ n = x) : frobenius E x = x ^ Nat.card 𝓀[E] := by
  simpa using frobenius_pow_apply_of_pow_natCard_pow_eq_self hn hx 1

variable (E) in
/-- **`Breve E` contains elements transcendental over `E` in every characteristic.** -/
theorem exists_transcendental : ∃ x : Breve E, Transcendental E x :=
  ValuativeExtension.exists_transcendental_of_valuation_sub_pow_lt_one
    mapValueGroupWithZero_breve_surjective (frobenius E) Finite.one_lt_card
    (fun _ hz ↦ frobenius_congr hz)

variable (E) in
/-- **`Breve E` is not algebraic over `E` in any characteristic.** -/
theorem not_isAlgebraic : ¬ Algebra.IsAlgebraic E (Breve E) := by
  obtain ⟨x, hx⟩ := exists_transcendental E
  exact fun h ↦ hx (h.isAlgebraic x)

/-- **Lang's theorem for the additive group of `𝒪[Breve E]`**: for `n ≠ 0`, every element of
`𝒪[Breve E]` has the form `x - σⁿ x`. -/
theorem surjective_sub_iterate_integerFrobenius {n : ℕ} (hn : n ≠ 0) :
    Function.Surjective fun x ↦ x - (integerFrobenius E : 𝒪[Breve E] →+* 𝒪[Breve E])^[n] x := by
  obtain ⟨p, f, _, _, hf, hφ⟩ := exists_residue_integerFrobenius_eq_pow E
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[E]
  have h := IsLocalRing.surjective_sum_mul_iterate
    (φ := (integerFrobenius E : 𝒪[Breve E] →+* 𝒪[Breve E])) hf hφ
    hπ.algebraMap_integer_breve.maximalIdeal_eq (by simp) {0, n}
    (fun i ↦ if i = 0 then 1 else -1) ⟨0, by simp⟩
  simpa [Finset.sum_pair hn.symm, hn, sub_eq_add_neg] using h

/-- **Lang's theorem for the units of `𝒪[Breve E]`**: for `n ≠ 0`, every unit of `𝒪[Breve E]` has
the form `x / σⁿ x` for a unit `x`. -/
theorem surjective_commutatorMap_iterate_integerFrobenius {n : ℕ} (hn : n ≠ 0) :
    Function.Surjective (MonoidHom.commutatorMap (Units.map
      ((integerFrobenius E : 𝒪[Breve E] →+* 𝒪[Breve E]) : 𝒪[Breve E] →* 𝒪[Breve E]))^[n]) := by
  obtain ⟨p, f, _, _, hf, hφ⟩ := exists_residue_integerFrobenius_eq_pow E
  intro u
  obtain ⟨x, hx⟩ := IsLocalRing.exists_units_map_eq_mul
    (φ := (integerFrobenius E : 𝒪[Breve E] →+* 𝒪[Breve E]) ^ n) (IsNoetherian.noetherian _)
    (mul_ne_zero hf hn) (fun r ↦ by
      rw [(IsLocalRing.residue 𝒪[Breve E]).map_pow_endomorphism_apply hφ, ← pow_mul]) u⁻¹
  refine ⟨x, ?_⟩
  have hval : Function.Semiconj Units.val (Units.map
      ((integerFrobenius E : 𝒪[Breve E] →+* 𝒪[Breve E]) : 𝒪[Breve E] →* 𝒪[Breve E]))
      (integerFrobenius E : 𝒪[Breve E] →+* 𝒪[Breve E]) := fun _ ↦ by
    rw [Units.coe_map, MonoidHom.coe_ofClass]
  rw [MonoidHom.commutatorMap_apply, div_eq_iff_eq_mul, ← inv_mul_eq_iff_eq_mul]
  refine Units.ext ?_
  rw [(hval.iterate_right n).eq, ← RingHom.coe_pow, hx, Units.val_mul]

/-- **Lang's theorem for `𝔾ₘ` over `Breve E`.** For every `c` of valuation `1`, the Frobenius
eigenvector equation `σ(y) = c y` has a nonzero solution in `Breve E`. -/
theorem exists_frobenius_eq_mul {c : Breve E} (hc : valuation (Breve E) c = 1) :
    ∃ y : Breve E, y ≠ 0 ∧ frobenius E y = c * y := by
  obtain ⟨u, rfl⟩ : ∃ u : 𝒪[Breve E]ˣ, ((u : 𝒪[Breve E]) : Breve E) = c :=
    ⟨((Valuation.integer.integers (valuation (Breve E))).isUnit_iff_valuation_eq_one
      (x := ⟨c, hc.le⟩)).2 hc |>.unit, by rw [IsUnit.unit_spec]⟩
  obtain ⟨y, hy⟩ := surjective_commutatorMap_iterate_integerFrobenius one_ne_zero u⁻¹
  rw [MonoidHom.commutatorMap_apply, Function.iterate_one, div_eq_iff_eq_mul,
    ← inv_mul_eq_iff_eq_mul, inv_inv] at hy
  exact ⟨((y : 𝒪[Breve E]) : Breve E), by simp,
    by simpa using congrArg (fun z : 𝒪[Breve E]ˣ ↦ ((z : 𝒪[Breve E]) : Breve E)) hy.symm⟩

variable (E) in
/-- **In characteristic zero, `Breve E` has infinite transcendence degree over `E`.** Following
[Chen], Proposition 2.0.3, solving `σ(y_ℓ) = ℓ^{q-1} y_ℓ` for primes `ℓ` strictly exceeding the
residue characteristic yields an infinite family of nonzero `σ`-eigenvectors with multiplicatively
independent eigenvalues in `E`. -/
theorem transcendenceDegree_infinite [CharZero E] :
    Cardinal.aleph0 ≤ Algebra.trdeg E (Breve E) := by
  classical
  let p : ℕ := ringChar 𝓀[E]
  let _ : Fintype 𝓀[E] := Fintype.ofFinite 𝓀[E]
  let q : ℕ := Nat.card 𝓀[E]
  have hq_card : q = Fintype.card 𝓀[E] := Nat.card_eq_fintype_card
  have hq_sub : q - 1 ≠ 0 := Nat.sub_ne_zero_of_lt Finite.one_lt_card
  let ι := {ℓ : ℕ // Nat.Prime ℓ ∧ p < ℓ}
  have hinf : Infinite ι := by
    have hs : {ℓ : ℕ | Nat.Prime ℓ ∧ p < ℓ}.Infinite := by
      refine (Nat.infinite_setOfPred_prime.sdiff (Set.finite_le_nat p)).mono ?_
      exact fun _ h ↦ ⟨h.1, not_le.1 h.2⟩
    exact hs.to_subtype
  let u₀ : ι → 𝒪[E] := fun ℓ ↦ (ℓ.val : 𝒪[E]) ^ (q - 1)
  have hu₀_mem (ℓ : ι) : u₀ ℓ - 1 ∈ 𝓂[E] := by
    let ψ := IsLocalRing.residue 𝒪[E]
    refine (IsLocalRing.residue_eq_zero_iff _).1 ?_
    have hℓ_ne : (ℓ.val : 𝓀[E]) ≠ 0 := fun h0 ↦ by
      rcases (Nat.dvd_prime ℓ.property.1).1 ((CharP.cast_eq_zero_iff 𝓀[E] p ℓ.val).1 h0) with hp1 |
          hp_eq
      · exact (CharP.char_is_prime 𝓀[E] p).ne_one hp1
      · exact ℓ.property.2.ne hp_eq
    rw [ψ.map_sub, ψ.map_one, ψ.map_pow, map_natCast, sub_eq_zero, hq_card]
    exact FiniteField.pow_card_sub_one_eq_one (ℓ.val : 𝓀[E]) hℓ_ne
  choose y hy0 hy_frob using fun ℓ : ι ↦ exists_frobenius_eq_mul
    ((Valuation.HasExtension.val_map_eq_one_iff (valuation E) (valuation (Breve E)) _).2
      (Valuation.map_eq_one_of_sub_one_lt_one (valuation E) (x := (u₀ ℓ : E))
        ((valuation E).mem_maximalIdeal_iff.1 (hu₀_mem ℓ))))
  let u : ι → E := fun ℓ ↦ ((u₀ ℓ : 𝒪[E]) : E)
  have hu_eq : (fun d : ι →₀ ℕ ↦ d.prod fun ℓ k ↦ u ℓ ^ k) =
      fun d : ι →₀ ℕ ↦ d.prod fun ℓ k ↦ ((ℓ.val : E) ^ (q - 1)) ^ k := by
    ext d
    exact Finsupp.prod_congr fun ℓ _ ↦ by simp [u, u₀]
  have hu_inj : Function.Injective fun d : ι →₀ ℕ ↦ d.prod fun ℓ k ↦ u ℓ ^ k := by
    rw [hu_eq]
    exact finsuppProd_natCast_prime_pow_injective (fun ℓ ↦ ℓ.property.1) Subtype.val_injective
        hq_sub
  have hind : AlgebraicIndependent E y :=
    (frobenius E).toAlgHom.algebraicIndependent_of_algHom_eigenvectors hy0 hy_frob hu_inj
  have hle : Cardinal.lift.{_, 0} (Cardinal.mk ι) ≤ Algebra.trdeg E (Breve E) := by
    simpa only [Cardinal.lift_uzero] using hind.lift_cardinalMk_le_trdeg
  exact Cardinal.lift_aleph0.symm.trans_le
    ((Cardinal.lift_le.2 (Cardinal.aleph0_le_mk ι)).trans hle)

variable (E) in
/-- **In characteristic zero, `Breve E` has infinite transcendence degree over `E^{ur}`.** -/
theorem transcendenceDegree_unramified_infinite [CharZero E] :
    Cardinal.aleph0 ≤ Algebra.trdeg (Unramified E) (Breve E) := by
  rw [trdeg_eq_of_isAlgebraic_base (R := E) (S := Unramified E) (A := Breve E)]
  exact transcendenceDegree_infinite E

end TauCeti.MaxUnramifiedCompletion
