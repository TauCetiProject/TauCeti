/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.Basic
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Splitting.Basic
import TauCeti.Algebra.Group.Hom.SplittingTwist
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Descent

/-!
# Base change from the CM norm-one torus and splitting characters of rank `k`

Let `E` be a CM field with maximal real subfield `E⁺`. A Hecke character `ξ` of `E` is a base
change `y ↦ ν(y / conj y)` of an automorphic character `ν` of the norm-one torus `U(1)` of `E / E⁺`
exactly when `ξ` is trivial on the ideles fixed by conjugation. The character descends along the
division map `ideleDivConj`, which is a quotient map (`isQuotientMap_ideleDivConj`); the
descended character kills the principal norm-one ideles by Hilbert's Theorem 90
(`exists_ideleDivConj_unitEmbedding_eq`).

For a splitting character `υ` of `E`, a Hecke character `χ` is *splitting of rank `k`* when it
agrees with `υ ^ k` on the ideles fixed by conjugation. This holds exactly when
`χ = ν(· / conj ·) · υ⁻ᵏ` for a unique automorphic character `ν` of `U(1)`.

## Main definitions

* `TauCeti.GlobalNumberFields.HeckeCharacter.normOneAutomorphicCharacters`: the subgroup of
  continuous characters of the norm-one ideles trivial on the principal ones.
* `TauCeti.GlobalNumberFields.HeckeCharacter.ofNormOneHom`: `ofNormOne` as an injective
  homomorphism from that subgroup to the Hecke characters.
* `TauCeti.GlobalNumberFields.HeckeCharacter.IsSplittingOfRank χ υ k`: `χ` agrees with `υ ^ k`
  on the ideles fixed by conjugation.

## Main results

* `TauCeti.GlobalNumberFields.HeckeCharacter.exists_ofNormOne_eq_iff`: a Hecke character is a
  base change from `U(1)` iff it is trivial on the ideles fixed by conjugation.
* `TauCeti.GlobalNumberFields.HeckeCharacter.mem_range_ofNormOneHom_iff`: the same for the bundled
  map `ofNormOneHom`.
* `TauCeti.GlobalNumberFields.HeckeCharacter.isSplittingOfRank_iff_of_sq`: if `υ` squares to one
  on the ideles fixed by conjugation, `χ` is splitting of rank `k` iff
  `χ = ofNormOneHom ν * υ⁻¹ ^ k` for exactly one `ν`; this applies to a splitting character `υ`
  (`TauCeti.GlobalNumberFields.HeckeCharacter.IsSplitting.isSplittingOfRank_iff`).

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0,
Copyright 2026 Anthropic, PBC), `grh/src/Lib/ClassField/HeckeCharacter/SplittingCharacters.lean`:
`New.HeckeChar.exists_baseChange_eq`, `New.HeckeChar.exists_baseChange_iff`,
`New.HeckeChar.IsSplitting` and `New.HeckeChar.isSplitting_iff`.

## References

* M. Harris, S. S. Kudla and W. J. Sweet, *Theta dichotomy for unitary groups*, J. Amer. Math. Soc.
  9 (1996), §1.
-/

public noncomputable section

open IsDedekindDomain NumberField NumberField.IsCMField
open scoped AdeleGaloisAction

namespace TauCeti.GlobalNumberFields

variable {E : Type} [Field E] [NumberField E] [IsCMField E]

namespace HeckeCharacter

variable (E) in
/-- The automorphic characters of the CM norm-one torus `U(1)`: continuous characters of the
norm-one ideles that are trivial on the principal norm-one ideles. -/
def normOneAutomorphicCharacters :
    Subgroup (normOneIdeles (maximalRealSubfield E) E →ₜ* ℂˣ) where
  carrier := {ν | ∀ x : normOneIdeles (maximalRealSubfield E) E,
    x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → ν x = 1}
  mul_mem' {ν ν'} hν hν' x hx := by
    rw [ContinuousMonoidHom.mul_apply, hν x hx, hν' x hx, mul_one]
  one_mem' _ _ := rfl
  inv_mem' {ν} hν x hx := by simp [hν x hx]

omit [IsCMField E] in
/-- Membership in the automorphic characters of `U(1)` is triviality on principal ideles. -/
@[simp] theorem mem_normOneAutomorphicCharacters_iff
    {ν : normOneIdeles (maximalRealSubfield E) E →ₜ* ℂˣ} :
    ν ∈ normOneAutomorphicCharacters E ↔ ∀ x : normOneIdeles (maximalRealSubfield E) E,
      x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → ν x = 1 :=
  Iff.rfl

/-- Base change from `U(1)`, `ν ↦ ν(· / conj ·)`, as a homomorphism from the automorphic
characters of the norm-one torus to the Hecke characters. -/
def ofNormOneHom : normOneAutomorphicCharacters E →* HeckeCharacter E where
  toFun ν := ofNormOne ν.val (mem_normOneAutomorphicCharacters_iff.mp ν.property)
  map_one' := ContinuousMonoidHom.ext fun c ↦ QuotientGroup.induction_on c fun x ↦ by simp
  map_mul' ν ν' := ContinuousMonoidHom.ext fun c ↦ QuotientGroup.induction_on c fun x ↦ by simp

/-- `ofNormOneHom ν` is `ofNormOne` of the underlying character of `ν`. -/
theorem ofNormOneHom_apply (ν : normOneAutomorphicCharacters E) :
    ofNormOneHom ν = ofNormOne ν.val (mem_normOneAutomorphicCharacters_iff.mp ν.property) :=
  (rfl)

/-- On an idele representative, `ofNormOneHom ν` evaluates `ν` at the quotient by the
conjugate. -/
@[simp] theorem ofNormOneHom_apply_mk (ν : normOneAutomorphicCharacters E)
    (x : IdeleGroup (𝓞 E) E) :
    ofNormOneHom ν (QuotientGroup.mk x) = ν.val (ideleDivConj x) :=
  ofNormOne_apply_mk _ _ x

/-- Base change from `U(1)` is injective, since `ideleDivConj` is onto the norm-one ideles. -/
theorem ofNormOneHom_injective : Function.Injective (ofNormOneHom (E := E)) := by
  intro ν ν' h
  refine Subtype.ext (injective_comp_ideleDivConj (ContinuousMonoidHom.ext fun x ↦ ?_))
  simp only [ContinuousMonoidHom.coe_comp, Function.comp_apply]
  rw [← ofNormOneHom_apply_mk, ← ofNormOneHom_apply_mk, h]

/-- **Base change from `U(1)`.** A Hecke character `ξ` of a CM field is of the form
`y ↦ ν(y / conj y)` for an automorphic character `ν` of the norm-one torus if and only if `ξ` is
trivial on the ideles fixed by conjugation. -/
theorem exists_ofNormOne_eq_iff {ξ : HeckeCharacter E} :
    (∃ ν hν, ofNormOne ν hν = ξ) ↔
      ∀ x : IdeleGroup (𝓞 E) E, complexConj E • x = x → ξ (QuotientGroup.mk x) = 1 := by
  have hdiv {x : IdeleGroup (𝓞 E) E} : ideleDivConj x = 1 ↔ complexConj E • x = x := by
    rw [← Subtype.coe_inj, coe_ideleDivConj_apply, OneMemClass.coe_one, div_eq_one, eq_comm]
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨ν, hν, rfl⟩ x hx
    rw [ofNormOne_apply_mk, hdiv.mpr hx, map_one]
  let q : IdeleGroup (𝓞 E) E →ₜ* IdeleClassGroup (𝓞 E) E :=
    ⟨QuotientGroup.mk' _, QuotientGroup.continuous_mk⟩
  let ν := ContinuousMonoidHom.liftOfIsQuotientMap ideleDivConj isQuotientMap_ideleDivConj
    (ξ.comp q) fun x hx ↦ h x (hdiv.mp hx)
  have hν (x : IdeleGroup (𝓞 E) E) : ν (ideleDivConj x) = ξ (QuotientGroup.mk x) :=
    ContinuousMonoidHom.liftOfIsQuotientMap_comp_apply _ _ _ _ x
  refine ⟨ν, fun u hu ↦ ?_, ContinuousMonoidHom.ext fun c ↦ QuotientGroup.induction_on c fun x ↦
    (ofNormOne_apply_mk _ _ x).trans (hν x)⟩
  obtain ⟨b, rfl⟩ := exists_ideleDivConj_unitEmbedding_eq u hu
  rw [hν, (QuotientGroup.eq_one_iff (N := IdeleGroup.principalSubgroup (𝓞 E) E) _).mpr
    ⟨b, rfl⟩, map_one]

/-- **Base change from `U(1)`**, for the bundled map: a Hecke character of a CM field lies in the
range of `ofNormOneHom` if and only if it is trivial on the ideles fixed by conjugation. -/
theorem mem_range_ofNormOneHom_iff {ξ : HeckeCharacter E} :
    ξ ∈ Set.range ofNormOneHom ↔
      ∀ x : IdeleGroup (𝓞 E) E, complexConj E • x = x → ξ (QuotientGroup.mk x) = 1 :=
  Iff.trans ⟨fun ⟨ν, hν⟩ ↦ ⟨ν.val, _, hν⟩, fun ⟨ν, hν, h⟩ ↦ ⟨⟨ν, hν⟩, h⟩⟩ exists_ofNormOne_eq_iff

/-- A Hecke character `χ` of a CM field is **splitting of rank `k`** relative to `υ` when it agrees
with `υ ^ k` on the ideles fixed by conjugation. For a splitting character `υ`, whose restriction
there is the quadratic character of `E / E⁺`, this is the condition of Harris, Kudla and Sweet. -/
def IsSplittingOfRank (χ υ : HeckeCharacter E) (k : ℕ) : Prop :=
  ∀ x : IdeleGroup (𝓞 E) E, complexConj E • x = x →
    χ (QuotientGroup.mk x) = υ (QuotientGroup.mk x) ^ k

/-- Unfolding `IsSplittingOfRank`. -/
theorem isSplittingOfRank_iff {χ υ : HeckeCharacter E} {k : ℕ} :
    χ.IsSplittingOfRank υ k ↔ ∀ x : IdeleGroup (𝓞 E) E, complexConj E • x = x →
      χ (QuotientGroup.mk x) = υ (QuotientGroup.mk x) ^ k :=
  Iff.rfl

/-- **Splitting characters of rank `k`.** If `υ` squares to one on the ideles fixed by
conjugation, a Hecke character `χ` is splitting of rank `k` relative to `υ` if and only if
`χ = ν(· / conj ·) · υ⁻ᵏ` for exactly one automorphic character `ν` of the norm-one torus. -/
theorem isSplittingOfRank_iff_of_sq {υ : HeckeCharacter E}
    (hυ : ∀ x : IdeleGroup (𝓞 E) E, complexConj E • x = x → υ (QuotientGroup.mk x) ^ 2 = 1)
    (χ : HeckeCharacter E) (k : ℕ) :
    χ.IsSplittingOfRank υ k ↔ ∃! ν, ofNormOneHom ν * υ⁻¹ ^ k = χ := by
  -- Restriction to the ideles fixed by conjugation; it cuts out the range of `ofNormOneHom`.
  let res : HeckeCharacter E →* ({x : IdeleGroup (𝓞 E) E // complexConj E • x = x} → ℂˣ) :=
    { toFun := fun ψ x ↦ ψ (QuotientGroup.mk x.val)
      map_one' := rfl
      map_mul' := fun _ _ ↦ funext fun _ ↦ ContinuousMonoidHom.mul_apply _ _ _ }
  have hres {a b : {x : IdeleGroup (𝓞 E) E // complexConj E • x = x} → ℂˣ} :
      a = b ↔ ∀ x hx, a ⟨x, hx⟩ = b ⟨x, hx⟩ :=
    funext_iff.trans Subtype.forall
  rw [MonoidHom.existsUnique_mul_inv_pow_eq_iff_map_eq_map_pow _ ofNormOneHom_injective res
    (fun ψ ↦ mem_range_ofNormOneHom_iff.trans (hres (a := res ψ) (b := 1)).symm)
    (funext fun x ↦ hυ x.val x.property)]
  exact (hres (a := res χ) (b := res υ ^ k)).symm

/-- **Splitting characters of rank `k`.** For a splitting character `υ`, a Hecke character `χ` is
splitting of rank `k` if and only if `χ = ν(· / conj ·) · υ⁻ᵏ` for exactly one automorphic
character `ν` of the norm-one torus. -/
theorem IsSplitting.isSplittingOfRank_iff {Φ : CMType E} {υ : HeckeCharacter E}
    (hυ : υ.IsSplitting Φ) (χ : HeckeCharacter E) (k : ℕ) :
    χ.IsSplittingOfRank υ k ↔ ∃! ν, ofNormOneHom ν * υ⁻¹ ^ k = χ := by
  refine isSplittingOfRank_iff_of_sq (fun x hx ↦ ?_) χ k
  -- Conjugation inverts `υ` and fixes `x`, so `υ` squares to one at `x`.
  have h := hυ.apply_conj (QuotientGroup.mk x)
  rw [ideleClass_smul_mk, hx] at h
  exact (pow_two _).trans (mul_eq_one_iff_eq_inv.mpr h)

end HeckeCharacter

end TauCeti.GlobalNumberFields
