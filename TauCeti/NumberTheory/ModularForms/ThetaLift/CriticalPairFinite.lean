/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.ThetaLift.CriticalPair

/-!
# Finiteness of bundled critical pairs

The finiteness clause of §1.6(b) is a statement about characters and critical points, not about
presentations: a bundled critical pair is determined by its character and its point, since every
remaining field of `CriticalPair` is a proposition. This file records the resulting transfer:
finiteness of the set of character–point pairs satisfying the unbundled §1.6(b) conditions
implies finiteness of the bundled type `CriticalPair Φ Q t B`.

The unbundled set below is the one counted by `New.Data.finite_criticalPair` in
`New/Derivatives/Field/ChosenPlaces.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) at `72fead1`: a principal-trivial
norm-one character together with a point `z` with `1 ≤ z ≤ t`, of weight `-c` with
`z ≤ c(w) ≤ B` at every infinite place and tame part supported on `Q`, where the
presentation by a weight and residue characters is an existence condition, not data.

Staging: the transfer theorem `CriticalPair.finite_of_unbundled_finite` is conditional. It takes
finiteness of `unbundledCriticalPairSet` as a hypothesis; that hypothesis is the unbundled
§1.6(b) count, proved separately as `TauCeti.GlobalNumberFields.finite_normOneCriticalPairs`
(TauCeti PR #50573, still in flight), whose theorem discharges the hypothesis once it lands.
As in `CriticalPair`, the local notation `U` denotes the relative norm-one ideles, the kernel
of the norm map from `E` to its maximal real subfield.
-/

public section

open NumberField IsDedekindDomain
open IsDedekindDomain.FiniteAdeleRing (integralUnits)
open TauCeti.GlobalNumberFields

namespace TauCeti

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]

local notation "U" => MonoidHom.ker
  (ContinuousMonoidHom.toMonoidHom (ideleNormMap (maximalRealSubfield E) E))

/-- The set of character–point pairs satisfying the unbundled form of the §1.6(b) conditions:
a principal-trivial character of the norm-one ideles and a critical point `z` with `1 ≤ z ≤ t`,
admitting a weight `c` with `z ≤ c(w) ≤ B` at every infinite place `w` and residue characters
at the places of `Q` presenting the character on integral ideles. -/
def unbundledCriticalPairSet (Φ : CMType E) (Q : Finset (HeightOneSpectrum (𝓞 E))) (t B : ℕ) :
    Set ((U →ₜ* Circle) × ℕ) :=
  {p : (U →ₜ* Circle) × ℕ | p.2 ∈ Set.Icc 1 t ∧
    (∀ x : U, x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → p.1 x = 1) ∧
    ∃ c : InfinitePlace E → ℕ, (∀ v, c v ∈ Set.Icc p.2 B) ∧
      ∃ η : ∀ w : Q, (IsLocalRing.ResidueField (w.val.adicCompletionIntegers E))ˣ →* Circle,
      ∀ (x : U) (hx : IdeleGroup.toFiniteIdele (𝓞 E) E x.val ∈ integralUnits (𝓞 E) E),
        (p.1 x : ℂ) = (∏ v, Φ.completionEmbedding v (v.ideleInfiniteCoord x.val) ^ (-(c v : ℤ))) *
          ∏ w : Q, (η w (w.val.integralUnitsReduction
            ⟨IdeleGroup.toFiniteIdele (𝓞 E) E x.val, hx⟩) : ℂ)}

namespace CriticalPair

variable {Φ : CMType E} {Q : Finset (HeightOneSpectrum (𝓞 E))} {t B : ℕ}

omit [IsCMField E] in
/-- Membership in the unbundled critical-pair set, unfolded: a character--point pair lies in
the set exactly when the point is critical, the character is principal-trivial, and some weight
and residue characters present the character on integral ideles. -/
@[simp]
theorem mem_unbundledCriticalPairSet_iff {χ : U →ₜ* Circle} {z : ℕ} :
    (χ, z) ∈ unbundledCriticalPairSet Φ Q t B ↔
      z ∈ Set.Icc 1 t ∧
      (∀ x : U, x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → χ x = 1) ∧
      ∃ c : InfinitePlace E → ℕ, (∀ v, c v ∈ Set.Icc z B) ∧
        ∃ η : ∀ w : Q, (IsLocalRing.ResidueField (w.val.adicCompletionIntegers E))ˣ →* Circle,
        ∀ (x : U) (hx : IdeleGroup.toFiniteIdele (𝓞 E) E x.val ∈ integralUnits (𝓞 E) E),
          (χ x : ℂ) = (∏ v, Φ.completionEmbedding v (v.ideleInfiniteCoord x.val) ^ (-(c v : ℤ))) *
            ∏ w : Q, (η w (w.val.integralUnitsReduction
              ⟨IdeleGroup.toFiniteIdele (𝓞 E) E x.val, hx⟩) : ℂ) :=
  Iff.rfl

/-- The character and point of a bundled critical pair satisfy the unbundled §1.6(b)
conditions, with the pair's intrinsic negative weight and its residue characters as the
presentation. -/
theorem mem_unbundledCriticalPairSet (p : CriticalPair Φ Q t B) :
    (p.character, p.point) ∈ unbundledCriticalPairSet Φ Q t B := by
  obtain ⟨ψ, hψ⟩ := p.exists_residueCharacter
  refine ⟨Set.mem_Icc.mpr ⟨p.point_pos, p.point_le⟩, p.apply_principal,
    p.negWeight, fun w ↦ p.negWeight_mem_Icc w, ψ, fun x hx ↦ ?_⟩
  have h1 := congrArg (fun z : Circle ↦ (z : ℂ)) (hψ x hx)
  have hprod : ((∏ v, ψ v (v.val.integralUnitsReduction
        ⟨IdeleGroup.toFiniteIdele (𝓞 E) E x.val, hx⟩) : Circle) : ℂ) =
      ∏ v : Q, (ψ v (v.val.integralUnitsReduction
        ⟨IdeleGroup.toFiniteIdele (𝓞 E) E x.val, hx⟩) : ℂ) :=
    map_prod Circle.coeHom _ _
  rw [Circle.coe_mul, CMType.coe_normOneWeightCharacter_apply, hprod] at h1
  exact h1

/-- A bundled critical pair, viewed as an element of the unbundled character–point set. -/
def toUnbundled (p : CriticalPair Φ Q t B) : unbundledCriticalPairSet Φ Q t B :=
  ⟨(p.character, p.point), p.mem_unbundledCriticalPairSet⟩

/-- The underlying character–point pair of `toUnbundled p` is `(p.character, p.point)`. -/
@[simp]
theorem toUnbundled_val (p : CriticalPair Φ Q t B) :
    (p.toUnbundled : (U →ₜ* Circle) × ℕ) = (p.character, p.point) :=
  -- `(rfl)`, not `rfl`: this theorem is exported while `toUnbundled` is not `@[expose]`.
  (rfl)

/-- The character component of `toUnbundled p` is `p.character`. Not `@[simp]`:
`simp` already derives it from `toUnbundled_val` (the simpNF linter flags it otherwise). -/
theorem toUnbundled_character (p : CriticalPair Φ Q t B) :
    p.toUnbundled.val.fst = p.character :=
  congrArg Prod.fst p.toUnbundled_val

/-- The point component of `toUnbundled p` is `p.point`. Not `@[simp]`:
`simp` already derives it from `toUnbundled_val` (the simpNF linter flags it otherwise). -/
theorem toUnbundled_point (p : CriticalPair Φ Q t B) :
    p.toUnbundled.val.snd = p.point :=
  congrArg Prod.snd p.toUnbundled_val

/-- The character and the point determine a bundled critical pair: every other field is a
proposition, so the passage to unbundled pairs loses no information. -/
theorem toUnbundled_injective :
    Function.Injective (toUnbundled : CriticalPair Φ Q t B → unbundledCriticalPairSet Φ Q t B) := by
  intro p p' h
  exact CriticalPair.ext (congrArg Prod.fst (Subtype.ext_iff.mp h))
    (congrArg Prod.snd (Subtype.ext_iff.mp h))

/-- Transfer of §1.6(b) finiteness from unbundled character–point pairs to bundled critical
pairs: if the unbundled set is finite, there are only finitely many bundled pairs. -/
theorem finite_of_unbundled_finite (h : (unbundledCriticalPairSet Φ Q t B).Finite) :
    Finite (CriticalPair Φ Q t B) := by
  have : Fintype (unbundledCriticalPairSet Φ Q t B) := h.fintype
  exact Finite.of_injective _ toUnbundled_injective

end CriticalPair

end TauCeti
