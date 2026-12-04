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
