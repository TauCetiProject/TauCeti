/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.FinitePlace
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.TameModulus

import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.Ray

/-!
# Critical pairs for characters of the norm-one torus

At a fixed CM type, a critical pair consists of an automorphic character of weight `-c` with tame
part supported on `Q` (in the sense of `TauCeti.CMType.HasWeightTamePart`) and a point `z`
satisfying `1 ≤ z ≤ t` and `z ≤ c(w) ≤ B` at every infinite place `w`. The weight and the tame
presentation certify criticality; they are not extra data in the pair. Lowering the point keeps
the same character and weight, as needed to compare ratios at successive critical points of the
same character. There are finitely many pairs: the weight fixes the restriction to one common
norm-one congruence subgroup, and the point is bounded.

A pair is ramified (`TauCeti.CriticalPair.IsRamified`) if `Q` contains no conjugate of a place of
`Q` and its character has a presentation, with the pair's weight, whose residue character is
nontrivial at every place of `Q`. On the norm-one torus the residue characters at two conjugate
places could cancel, so without the condition on `Q` a character with trivial finite part could
have a presentation that is nontrivial at every place of `Q`. When `Q` is the set of primes
dividing a proper ideal `𝔪`, the character of a ramified pair is tame for `𝔪`
(`TauCeti.CriticalPair.IsRamified.exists_isTameFor`). The same holds for the character of a
ramified pair times a character whose tame part is nontrivial at every place of a set `Q'` disjoint
from `Q`, for an ideal whose prime divisors are the places of `Q ∪ Q'`
(`TauCeti.CriticalPair.IsRamified.exists_isTameFor_mul`). Lowering the point keeps a pair ramified
(`TauCeti.CriticalPair.isRamified_lowerPoint`); so does `TauCeti.CriticalPair.atPoint`, which
lowers the point when it can and does nothing otherwise. The tame part is not shown to be unique, so
the presentation is part of the statement, as in `TauCeti.CMType.IsTameFor`.

`TauCeti.CriticalPair.ofWeightZero` constructs a pair with empty row, meaning its negative
weight equals its point `z` at every infinite place. The point satisfies `0 < z`, `z ≤ t`,
and `z ≤ B`. Its character `υ₁ ^ (-z) * μ` must kill principal ideles, with `υ₁` of weight
one and trivial tame part and `μ` of weight zero and tame part `ψ`.

The definitions follow `New.Data.CriticalPair`, `New.Data.CriticalPair.lowerPoint` and
`New.Data.CriticalPair.IsRamified` in `New/Derivatives/Field/ChosenPlaces.lean`,
`New/OneLift/HeckeValues/TwistedRatio.lean` and `New/Determinant/Twist/FitTwists.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) at `72fead1`.
`TauCeti.CriticalPair.IsRamified.exists_isTameFor_mul` is adapted from
`New.Data.CriticalPair.isTameFor_mul` in `src/New/Determinant/Chain/Moduli.lean` of
leanprover-community/riemann-hypothesis at `bc0e48a9c6` (Apache 2.0), where the second character
is a twist and the ideal is the twist modulus.
-/

public section

open NumberField IsDedekindDomain
open IsDedekindDomain.FiniteAdeleRing (integralUnits)
open TauCeti.GlobalNumberFields

namespace TauCeti

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]

local notation "U" => MonoidHom.ker
  (ContinuousMonoidHom.toMonoidHom (ideleNormMap (maximalRealSubfield E) E))

/-- A pair consisting of an automorphic character of weight `-c` with tame part supported on
`Q` and a critical point `z`, with `1 ≤ z ≤ t` and `z ≤ c(w) ≤ B` at every infinite place.
The exponents are read in the embeddings chosen by the CM type `Φ`. -/
@[ext]
structure CriticalPair (Φ : CMType E) (Q : Finset (HeightOneSpectrum (𝓞 E))) (t B : ℕ) where
  /-- The continuous character on the relative norm-one ideles. -/
  character : U →ₜ* Circle
  /-- The critical point. -/
  point : ℕ
  /-- The character is trivial on rational norm-one points. -/
  apply_principal (x : U) (hx : x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E) : character x = 1
  /-- The critical point is positive. -/
  point_pos : 0 < point
  /-- The critical point is at most the cutoff. -/
  point_le : point ≤ t
  /-- The character has an admissible weight and residue characters at the selected places. -/
  exists_presentation : ∃ (c : InfinitePlace E → ℕ)
    (ψ : (v : Q) → (IsLocalRing.ResidueField (v.val.adicCompletionIntegers E))ˣ →* Circle),
    (∀ w, point ≤ c w ∧ c w ≤ B) ∧ Φ.HasWeightTamePart (fun w ↦ -(c w : ℤ)) ψ character

namespace CriticalPair

variable {Φ : CMType E} {Q : Finset (HeightOneSpectrum (𝓞 E))} {t B : ℕ}

/-- The nonnegative function whose negative is the character's archimedean weight. -/
noncomputable def negWeight (p : CriticalPair Φ Q t B) : InfinitePlace E → ℕ :=
  p.exists_presentation.choose

/-- Every component of the negative weight lies between the critical point and the weight bound. -/
theorem negWeight_mem_Icc (p : CriticalPair Φ Q t B) (w : InfinitePlace E) :
    p.negWeight w ∈ Set.Icc p.point B :=
  p.exists_presentation.choose_spec.choose_spec.1 w

/-- A critical pair has a tame presentation with its intrinsic negative weight. -/
theorem exists_residueCharacter (p : CriticalPair Φ Q t B) : ∃
    (ψ : (v : Q) → (IsLocalRing.ResidueField (v.val.adicCompletionIntegers E))ˣ →* Circle),
    Φ.HasWeightTamePart (fun w ↦ -(p.negWeight w : ℤ)) ψ p.character := by
  obtain ⟨ψ, -, hψ⟩ := p.exists_presentation.choose_spec
  exact ⟨ψ, hψ⟩

/-- On norm-one ideles whose finite part is integral and reduces to one at every place in `Q`,
the character equals its archimedean weight character. -/
theorem character_apply_of_integralUnitsReduction_eq_one (p : CriticalPair Φ Q t B) (x : U)
    (hx : IdeleGroup.toFiniteIdele (𝓞 E) E x.val ∈ integralUnits (𝓞 E) E)
    (hred : ∀ v : Q,
      v.val.integralUnitsReduction ⟨IdeleGroup.toFiniteIdele (𝓞 E) E x.val, hx⟩ = 1) :
    p.character x = Φ.normOneWeightCharacter (fun w ↦ -(p.negWeight w : ℤ)) x := by
  obtain ⟨ψ, hψ⟩ := p.exists_residueCharacter
  exact hψ.apply_of_integralUnitsReduction_eq_one x hx hred

/-- On ideles with trivial finite part, only the weight contributes to the character. -/
theorem character_apply_of_toFiniteIdele_eq_one (p : CriticalPair Φ Q t B) (x : U)
    (hx : IdeleGroup.toFiniteIdele (𝓞 E) E x.val = 1) :
    p.character x = Φ.normOneWeightCharacter (fun w ↦ -(p.negWeight w : ℤ)) x := by
  obtain ⟨ψ, hψ⟩ := p.exists_residueCharacter
  exact hψ.apply_of_toFiniteIdele_eq_one x hx

/-- A signed weight is the weight of the pair exactly when its weight character agrees with the
pair's character on norm-one ideles with trivial finite part. -/
theorem weight_eq_iff (p : CriticalPair Φ Q t B) (e : InfinitePlace E → ℤ) :
    (fun w ↦ -(p.negWeight w : ℤ)) = e ↔
      ∀ x : U, IdeleGroup.toFiniteIdele (𝓞 E) E x.val = 1 →
        p.character x = Φ.normOneWeightCharacter e x := by
  constructor
  · rintro rfl
    exact p.character_apply_of_toFiniteIdele_eq_one
  · intro h
    exact Φ.eq_of_normOneWeightCharacter_eq_on_trivialFinite fun x hx ↦
      (p.character_apply_of_toFiniteIdele_eq_one x hx).symm.trans (h x hx)

/-- Any weight presentation of the character, with any tame part on any set of places, gives the
negative weight of the pair. -/
theorem negWeight_eq_of_hasWeightTamePart (p : CriticalPair Φ Q t B) {c : InfinitePlace E → ℕ}
    {Q' : Finset (HeightOneSpectrum (𝓞 E))}
    {ψ : (v : Q') → (IsLocalRing.ResidueField (v.val.adicCompletionIntegers E))ˣ →* Circle}
    (h : Φ.HasWeightTamePart (fun w ↦ -(c w : ℤ)) ψ p.character) : p.negWeight = c := by
  have hw := (p.weight_eq_iff _).2 h.apply_of_toFiniteIdele_eq_one
  funext w
  exact_mod_cast neg_injective (congrFun hw w)

/-- The negative weight is determined by the restriction of the character to ideles with
trivial finite part, even for pairs with different tame supports and bounds. -/
theorem negWeight_eq_of_character_eq_on_trivialFinite
    {Q' : Finset (HeightOneSpectrum (𝓞 E))} {t' B' : ℕ}
    (p : CriticalPair Φ Q t B) (p' : CriticalPair Φ Q' t' B')
    (h : ∀ x : U, IdeleGroup.toFiniteIdele (𝓞 E) E x.val = 1 → p.character x = p'.character x) :
    p.negWeight = p'.negWeight := by
  have hw := (p.weight_eq_iff (fun w ↦ -(p'.negWeight w : ℤ))).2 fun x hx ↦
    (h x hx).trans (p'.character_apply_of_toFiniteIdele_eq_one x hx)
  funext w
  exact_mod_cast neg_injective (congrFun hw w)

section WeightZero

variable {υ₁ μ : MonoidHom.ker (ContinuousMonoidHom.toMonoidHom
    (ideleNormMap (maximalRealSubfield E) E)) →ₜ* Circle} {z : ℕ}
  {ψ : (v : Q) → (IsLocalRing.ResidueField (v.val.adicCompletionIntegers E))ˣ →* Circle}
  (hυ : Φ.HasWeightTamePart (Q := Q) 1 1 υ₁) (hμ : Φ.HasWeightTamePart 0 ψ μ)
  (hprincipal : ∀ x : MonoidHom.ker (ContinuousMonoidHom.toMonoidHom
    (ideleNormMap (maximalRealSubfield E) E)),
    ↑x ∈ IdeleGroup.principalSubgroup (𝓞 E) E → (υ₁ ^ (-(z : ℤ)) * μ) x = 1)
  (hz : 0 < z) (hzt : z ≤ t) (hzB : z ≤ B)

/-- At `0 < z`, `z ≤ t`, and `z ≤ B`, a pair with negative weight `z` at every infinite place.
It uses `υ₁` of weight one and trivial tame part and `μ` of weight zero and tame part `ψ`,
provided `υ₁ ^ (-z) * μ` is trivial on principal ideles. -/
noncomputable def ofWeightZero : CriticalPair Φ Q t B where
  character := υ₁ ^ (-(z : ℤ)) * μ
  point := z
  apply_principal := hprincipal
  point_pos := hz
  point_le := hzt
  exists_presentation := ⟨fun _ ↦ z, ψ, fun _ ↦ ⟨le_rfl, hzB⟩,
    by simpa only [Pi.zero_apply, add_zero] using hυ.zpow_mul_of_weight_one hμ (-(z : ℤ))⟩

/-- The point of the critical pair constructed from `μ` is `z`. -/
@[simp] theorem ofWeightZero_point :
    (ofWeightZero hυ hμ hprincipal hz hzt hzB).point = z := (rfl)

/-- The character of the critical pair constructed from `μ` is `υ₁ ^ (-z) * μ`. -/
@[simp] theorem ofWeightZero_character :
    (ofWeightZero hυ hμ hprincipal hz hzt hzB).character = υ₁ ^ (-(z : ℤ)) * μ := (rfl)

/-- For `υ₁` of weight one and trivial tame part, `μ` of weight zero and tame part `ψ`, and
`υ₁ ^ (-z) * μ` trivial on principal ideles, the pair at `0 < z`, `z ≤ t`, `z ≤ B` has weight
`-z` and tame part `ψ`. -/
theorem ofWeightZero_hasWeightTamePart :
    Φ.HasWeightTamePart (fun _ ↦ -(z : ℤ)) ψ
      (ofWeightZero hυ hμ hprincipal hz hzt hzB).character := by
  simpa only [ofWeightZero_character, Pi.zero_apply, add_zero] using
    hυ.zpow_mul_of_weight_one hμ (-(z : ℤ))

/-- For `υ₁` of weight one and trivial tame part, `μ` of weight zero and tame part `ψ`, and
`υ₁ ^ (-z) * μ` trivial on principal ideles, the pair at `0 < z`, `z ≤ t`, `z ≤ B` has constant
negative weight `z`. -/
@[simp] theorem ofWeightZero_negWeight :
    (ofWeightZero hυ hμ hprincipal hz hzt hzB).negWeight = (fun _ ↦ z) :=
  negWeight_eq_of_hasWeightTamePart _ (ofWeightZero_hasWeightTamePart hυ hμ hprincipal hz hzt hzB)

end WeightZero

/-- A critical point can be lowered to any positive integer at most the original point. -/
def lowerPoint (p : CriticalPair Φ Q t B) (z : ℕ) (hz : 0 < z) (hzp : z ≤ p.point) :
    CriticalPair Φ Q t B where
  character := p.character
  point := z
  apply_principal := p.apply_principal
  point_pos := hz
  point_le := hzp.trans p.point_le
  exists_presentation := by
    obtain ⟨c, ψ, hc, hψ⟩ := p.exists_presentation
    exact ⟨c, ψ, fun w ↦ ⟨hzp.trans (hc w).1, (hc w).2⟩, hψ⟩

/-- Lowering a critical point leaves the character unchanged. -/
@[simp] theorem lowerPoint_character (p : CriticalPair Φ Q t B) (z : ℕ) (hz : 0 < z)
    (hzp : z ≤ p.point) : (p.lowerPoint z hz hzp).character = p.character := (rfl)

/-- The point of the lowered pair is the prescribed integer. -/
@[simp] theorem lowerPoint_point (p : CriticalPair Φ Q t B) (z : ℕ) (hz : 0 < z)
    (hzp : z ≤ p.point) : (p.lowerPoint z hz hzp).point = z := (rfl)

/-- Lowering a critical point leaves the negative weight unchanged. -/
@[simp] theorem lowerPoint_negWeight (p : CriticalPair Φ Q t B) (z : ℕ) (hz : 0 < z)
    (hzp : z ≤ p.point) : (p.lowerPoint z hz hzp).negWeight = p.negWeight :=
  (p.lowerPoint z hz hzp).negWeight_eq_of_character_eq_on_trivialFinite p fun x _ ↦ by simp

/-- Lowering to the original point leaves the pair unchanged. -/
@[simp] theorem lowerPoint_self (p : CriticalPair Φ Q t B) :
    p.lowerPoint p.point p.point_pos le_rfl = p :=
  CriticalPair.ext rfl rfl

/-- Lowering twice is the same as lowering directly to the final point. -/
@[simp] theorem lowerPoint_lowerPoint (p : CriticalPair Φ Q t B) {z w : ℕ} (hz : 0 < z)
    (hzp : z ≤ p.point) (hw : 0 < w) (hwz : w ≤ z) :
    (p.lowerPoint z hz hzp).lowerPoint w hw (by simpa only [lowerPoint_point] using hwz) =
      p.lowerPoint w hw (hwz.trans hzp) :=
  CriticalPair.ext rfl rfl

/-- A critical pair is **ramified** if the tame support `Q` contains no conjugate of a place of
`Q`, and its character has a presentation, with the pair's weight, whose residue character is
nontrivial at every place of `Q`. The condition on `Q` keeps the residue characters at conjugate
places from cancelling on the norm-one torus. -/
def IsRamified (p : CriticalPair Φ Q t B) : Prop :=
  (∀ v ∈ Q, v.conjPlace ∉ Q) ∧
    ∃ ψ : (v : Q) → (IsLocalRing.ResidueField (v.val.adicCompletionIntegers E))ˣ →* Circle,
      Φ.HasWeightTamePart (fun w ↦ -(p.negWeight w : ℤ)) ψ p.character ∧ ∀ v, ψ v ≠ 1

/-- The defining formula of `TauCeti.CriticalPair.IsRamified`. -/
theorem isRamified_iff (p : CriticalPair Φ Q t B) : p.IsRamified ↔
    (∀ v ∈ Q, v.conjPlace ∉ Q) ∧
      ∃ ψ : (v : Q) → (IsLocalRing.ResidueField (v.val.adicCompletionIntegers E))ˣ →* Circle,
        Φ.HasWeightTamePart (fun w ↦ -(p.negWeight w : ℤ)) ψ p.character ∧ ∀ v, ψ v ≠ 1 :=
  Iff.rfl

/-- Lowering the point keeps the character and the weight, so it keeps a pair ramified. -/
@[simp] theorem isRamified_lowerPoint (p : CriticalPair Φ Q t B) (z : ℕ) (hz : 0 < z)
    (hzp : z ≤ p.point) : (p.lowerPoint z hz hzp).IsRamified ↔ p.IsRamified := by
  simp only [isRamified_iff, lowerPoint_negWeight, lowerPoint_character]

/-- The pair `p` lowered to the point `y` when `0 < y ≤ z`, and `p` itself otherwise. -/
def atPoint (p : CriticalPair Φ Q t B) (y : ℕ) : CriticalPair Φ Q t B :=
  if h : 0 < y ∧ y ≤ p.point then p.lowerPoint y h.1 h.2 else p

@[simp] theorem atPoint_of_le (p : CriticalPair Φ Q t B) {y : ℕ} (hy : 0 < y) (hyp : y ≤ p.point) :
    p.atPoint y = p.lowerPoint y hy hyp :=
  by simp [atPoint, hy, hyp]

@[simp] theorem atPoint_of_not (p : CriticalPair Φ Q t B) {y : ℕ} (h : ¬ (0 < y ∧ y ≤ p.point)) :
    p.atPoint y = p :=
  by simp [atPoint, h]

/-- Lowering the point, or not, keeps a pair ramified. -/
@[simp] theorem isRamified_atPoint (p : CriticalPair Φ Q t B) (y : ℕ) :
    (p.atPoint y).IsRamified ↔ p.IsRamified := by
  unfold atPoint
  split_ifs <;> simp

/-- If `Q` is the set of primes dividing a proper ideal `𝔪`, the character of a ramified pair is
tame for `𝔪`, with the pair's weight and some character of `(𝓞_E ⧸ 𝔪)ˣ`. -/
theorem IsRamified.exists_isTameFor {p : CriticalPair Φ Q t B} (hp : p.IsRamified)
    {𝔪 : Ideal (𝓞 E)} (hQ : ∀ v, v ∈ Q ↔ 𝔪 ≤ v.asIdeal) (h𝔪 : 𝔪 ≠ ⊤) :
    ∃ χ, Φ.IsTameFor 𝔪 p.character (fun w ↦ -(p.negWeight w : ℤ)) χ := by
  obtain ⟨-, ψ, hψ, hne⟩ := hp
  exact ⟨_, hψ.isTameFor hne hQ h𝔪⟩

open scoped Classical in
/-- Let `p` be a ramified pair with tame support `Q`, and `ξ` a character of weight `e` with a tame
part on a set `Q'` disjoint from `Q`, nontrivial at every place of `Q'`. If `Q ∪ Q'` is the set of
primes dividing a proper ideal `𝔪`, then the product of the character of `p` and `ξ` is tame for
`𝔪`, with weight the sum of the two weights and some character of `(𝓞_E ⧸ 𝔪)ˣ`. -/
theorem IsRamified.exists_isTameFor_mul {p : CriticalPair Φ Q t B} (hp : p.IsRamified)
    {Q' : Finset (HeightOneSpectrum (𝓞 E))} {e : InfinitePlace E → ℤ}
    {ψ' : (v : Q') → (IsLocalRing.ResidueField (v.val.adicCompletionIntegers E))ˣ →* Circle}
    {ξ : U →ₜ* Circle} (hξ : Φ.HasWeightTamePart e ψ' ξ) (hψ' : ∀ v, ψ' v ≠ 1)
    (hQQ' : Disjoint Q Q') {𝔪 : Ideal (𝓞 E)} (hQ : ∀ v, v ∈ Q ∪ Q' ↔ 𝔪 ≤ v.asIdeal)
    (h𝔪 : 𝔪 ≠ ⊤) :
    ∃ χ, Φ.IsTameFor 𝔪 (p.character * ξ) ((fun w ↦ -(p.negWeight w : ℤ)) + e) χ := by
  obtain ⟨-, ψ, hψ, hne⟩ := hp
  exact ⟨_, (hψ.mul_union hξ).isTameFor (CMType.extendTamePart_mul_ne_one hQQ' hne hψ') hQ h𝔪⟩

end CriticalPair

section Finiteness

open Set

variable {E : Type} [Field E] [NumberField E] [IsCMField E]

/-- For a fixed CM type, finite tame support, and bounds on the point and weight, there are
only finitely many critical pairs. This is the finiteness statement of
`New.Data.finite_criticalPair` in `New/Derivatives/Field/ChosenPlaces.lean` of lsernau/grh-lean
at `72fead1`. -/
instance CriticalPair.instFinite (Φ : CMType E) (Q : Finset (HeightOneSpectrum (𝓞 E))) (t B : ℕ) :
    Finite (CriticalPair Φ Q t B) := by
  let I := ∏ v ∈ Q, (v : HeightOneSpectrum (𝓞 E)).asIdeal
  have hI : I ≠ ⊥ := Finset.prod_ne_zero_iff.mpr fun v _ ↦ v.ne_bot
  let 𝔪 : Modulus E := Modulus.ofIdeal I hI
  let N := (ideleNormMap (maximalRealSubfield E) E).toMonoidHom.ker
  let V := (ideleCongruenceSubgroup 𝔪).subgroupOf N
  let W := InfinitePlace E → Iic B
  have : Finite W := Pi.finite
  let ρ (c : W) (x : V) := Φ.normOneWeightCharacter (fun w ↦ -((c w : ℕ) : ℤ)) x.val
  have hN : normOneIdeles (maximalRealSubfield E) E = N :=
    Subgroup.ext fun _ ↦ mem_normOneIdeles_iff.trans MonoidHom.mem_ker.symm
  have hRestrict := @finite_cmNormOneCharacters_of_restriction E _ _ _
  rw [hN] at hRestrict
  let S (c : W) : Set (N →ₜ* Circle) :=
    {χ | (∀ x : (IdeleGroup.principalSubgroup (𝓞 E) E).subgroupOf N, χ x.val = 1) ∧
      ∀ x : V, χ x.val = ρ c x}
  have hfin : (⋃ c, S c).Finite := finite_iUnion fun c ↦ hRestrict 𝔪 (ρ c)
  have hmem (p : CriticalPair Φ Q t B) : p.character ∈ ⋃ c, S c := by
    refine mem_iUnion.mpr ⟨fun w ↦ ⟨p.negWeight w, (p.negWeight_mem_Icc w).2⟩,
      fun x ↦ p.apply_principal x (Subgroup.mem_subgroupOf.mp x.property), fun x ↦ ?_⟩
    have hx : x.val.val ∈ ideleCongruenceSubgroup 𝔪 := Subgroup.mem_subgroupOf.mp x.property
    refine p.character_apply_of_integralUnitsReduction_eq_one x.val
      (ideleCongruenceSubgroup.toFiniteIdele_mem_integralUnits hx) fun v ↦ ?_
    exact ideleCongruenceSubgroup.integralUnitsReduction_eq_one hx
      (by simpa only [𝔪, Modulus.ofIdeal_finitePart] using
        Finset.dvd_prod_of_mem (fun w ↦ w.asIdeal) v.property)
  have := hfin.to_subtype
  exact Finite.of_injective
    (fun p : CriticalPair Φ Q t B ↦
      ((⟨p.character, hmem p⟩ : ⋃ c, S c), (⟨p.point, p.point_le⟩ : Iic t)))
    (fun _ _ h ↦ CriticalPair.ext (congrArg (fun x ↦ x.1.val) h) (congrArg (fun x ↦ x.2.val) h))

end Finiteness

end TauCeti
