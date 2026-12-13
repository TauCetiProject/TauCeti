/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Circle
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Ray.CM
import TauCeti.Analysis.Complex.Circle.CharacterExtension

/-!
# Finiteness of CM norm-one characters with prescribed restriction

Fixing the restriction of an automorphic character to an integral congruence subgroup
leaves only finitely many choices. The ratio of two extensions factors through the
norm-one ray class group. In particular, a fixed archimedean weight and tame part, which
prescribe the values on the integral ideles, determine the character up to finitely many
choices.

This is the fixed-restriction argument of `New.AutChar.finite_setOf_hasWeight` in
`Lib/ClassField/HeckeCharacter/Basic.lean` of lsernau/grh-lean (revision `72fead1`).
-/

public section

open NumberField

namespace TauCeti.GlobalNumberFields

/-- There are only finitely many automorphic characters of the CM norm-one torus with
prescribed values on the norm-one congruence subgroup of a modulus. The prescription
need not itself be given as a character: if it admits no extension, the set is empty. -/
theorem finite_cmNormOneCharacters_of_restriction {E : Type} [Field E] [NumberField E]
    [IsCMField E] (𝔪 : Modulus E)
    (ρ : (ideleCongruenceSubgroup 𝔪).subgroupOf (normOneIdeles (maximalRealSubfield E) E) →
      Circle) :
    {χ : normOneIdeles (maximalRealSubfield E) E →ₜ* Circle |
      (∀ x : (IdeleGroup.principalSubgroup (𝓞 E) E).subgroupOf
        (normOneIdeles (maximalRealSubfield E) E), χ x = 1) ∧
      ∀ x : (ideleCongruenceSubgroup 𝔪).subgroupOf (normOneIdeles (maximalRealSubfield E) E),
        χ x = ρ x}.Finite := by
  let P := (IdeleGroup.principalSubgroup (𝓞 E) E).subgroupOf
    (normOneIdeles (maximalRealSubfield E) E)
  let U := (ideleCongruenceSubgroup 𝔪).subgroupOf (normOneIdeles (maximalRealSubfield E) E)
  let S := {χ : normOneIdeles (maximalRealSubfield E) E →ₜ* Circle |
    (∀ x : P, χ x = 1) ∧ ∀ x : U, χ x = ρ x}
  suffices S.Finite from this
  rcases S.eq_empty_or_nonempty with h | ⟨χ₀, h₀⟩
  · rw [h]
    exact Set.finite_empty
  have : (Subgroup.normalClosure
      (↑(U ⊔ P) : Set (normOneIdeles (maximalRealSubfield E) E))).FiniteIndex :=
    Subgroup.finiteIndex_of_le (cmNormOneRaySubgroup_le_iff.mpr
      ⟨le_sup_left.trans Subgroup.le_normalClosure, le_sup_right.trans Subgroup.le_normalClosure⟩)
  have hf := MonoidHom.finite_setOf_domRestrict_eq_of_finite_quotient (N := P)
    (χ₀.toMonoidHom.domRestrict U)
  refine (hf.preimage ContinuousMonoidHom.toMonoidHom_injective.injOn).subset ?_
  intro χ hχ
  refine ⟨MonoidHom.ext fun x ↦ (hχ.2 x).trans (h₀.2 x).symm, fun x hx ↦ ?_⟩
  exact MonoidHom.mem_ker.mpr (hχ.1 ⟨x, hx⟩)

end TauCeti.GlobalNumberFields
