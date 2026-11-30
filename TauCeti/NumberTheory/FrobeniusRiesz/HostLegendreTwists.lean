/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.DirichletCharacter.Primitive.CyclicFamily.Basic
public import TauCeti.NumberTheory.DirichletCharacter.Primitive.LegendreTwist
import TauCeti.GroupTheory.FiniteAbelian.QuadraticTwists
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Legendre twists in Frobenius-restricted averages

Among the characters trivial on the common kernel of a base character and two auxiliary
quadratic characters, the terms outside the primitive cyclic family are genuine Legendre
twists of members of that family. This identifies the primitive characters to which
quadratic-twist estimates must be applied; the individual powers of the base character need
not be primitive at the ambient level.

The identification is the one used in Levent Alpöge's `UpperTheory.Top.GChi` in
`Development/AutomorphicArithmetic/CharacterBoxes/Supply.lean`.
-/

public section

open DirichletCharacter TauCeti.PrimitiveDirichletCharacter

namespace MonoidHom

/-- If the two auxiliary characters pull back to the lifted Legendre characters, a character
trivial on the common kernel but outside the primitive cyclic family pulls back, after taking
its primitive source, to a twist of a member by either prime or by both. No primitivity of the
base character or its powers at the common level is required. -/
theorem exists_mem_cyclicFamily_of_ofUnitHom_comp_eq_legendreTwist
    {N q d : ℕ} [NeZero N] [Fact q.Prime] [Fact d.Prime] {G : Type*} [Group G]
    (f : (ZMod N)ˣ →* G) (ψ α β χ : G →* ℂˣ) (hq : q ∣ N) (hd : d ∣ N)
    (hα : MulChar.ofUnitHom (α.comp f) =
      changeLevel hq ((quadraticChar (ZMod q)).ringHomComp (Int.castRingHom ℂ)))
    (hβ : MulChar.ofUnitHom (β.comp f) =
      changeLevel hd ((quadraticChar (ZMod d)).ringHomComp (Int.castRingHom ℂ)))
    (hχ : ψ.ker ⊓ α.ker ⊓ β.ker ≤ χ.ker)
    (hnot : of (MulChar.ofUnitHom (χ.comp f)) ∉ (of (MulChar.ofUnitHom (ψ.comp f))).cyclicFamily) :
    ∃ κ ∈ (of (MulChar.ofUnitHom (ψ.comp f))).cyclicFamily,
      of (MulChar.ofUnitHom (χ.comp f)) = of (κ.character.legendreTwist q) ∨
      of (MulChar.ofUnitHom (χ.comp f)) = of (κ.character.legendreTwist d) ∨
      of (MulChar.ofUnitHom (χ.comp f)) = of ((κ.character.legendreTwist q).legendreTwist d) := by
  let e : ((ZMod N)ˣ →* ℂˣ) ≃* DirichletCharacter ℂ N := MulChar.mulEquivToUnitHom.symm
  have hsquare {p : ℕ} [Fact p.Prime] {η : G →* ℂˣ} (hp : p ∣ N)
      (hη : MulChar.ofUnitHom (η.comp f) =
        changeLevel hp ((quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ))) :
      (η.comp f) ^ 2 = 1 := by
    apply e.injective
    have heη : e (η.comp f) = _ := hη
    rw [map_pow, map_one, heη]
    exact (((quadraticChar_isQuadratic _).comp _).changeLevel hp).sq_eq_one
  have hker : (ψ.comp f).ker ⊓ (α.comp f).ker ⊓ (β.comp f).ker ≤ (χ.comp f).ker := by
    intro x hx
    simp only [Subgroup.mem_inf, mem_ker, comp_apply] at hx ⊢
    exact mem_ker.mp (hχ (by simpa only [Subgroup.mem_inf, mem_ker] using hx))
  have hdual := (CommGroup.mem_subgroupOrderIsoSubgroupMonoidHom_iff (M := ℂ) _ _).mpr hker
  obtain ⟨l, i, j, hij⟩ := ((ψ.comp f).mem_dual_inf_ker_iff_exists_pow_mul _ _ _
    (hsquare hq hα) (hsquare hd hβ)).mp hdual
  have hprod := congrArg e hij
  simp only [map_mul e, _root_.map_pow e] at hprod
  have he (η : G →* ℂˣ) : e (η.comp f) = MulChar.ofUnitHom (η.comp f) := rfl
  simp only [he, hα, hβ] at hprod
  let ξ := MulChar.ofUnitHom (ψ.comp f) ^ l.val
  have hξ : of ξ ∈ (of (MulChar.ofUnitHom (ψ.comp f))).cyclicFamily := by
    have h := of_zpow_mem_cyclicFamily (of (MulChar.ofUnitHom (ψ.comp f))) (l.val : ℤ)
    rwa [← of_zpow, zpow_natCast] at h
  have hstep {p : ℕ} [Fact p.Prime] (hp : p ∣ N) (η : DirichletCharacter ℂ N) :
      of (η * changeLevel hp ((quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ))) =
        of ((of η).character.legendreTwist p) :=
    (of_mul_changeLevel_quadraticChar η hp).trans (of_legendreTwist_character_of η).symm
  refine ⟨of ξ, hξ, ?_⟩
  fin_cases i <;> fin_cases j
  · simp only [pow_zero, mul_one] at hprod
    exact (hnot (hprod ▸ hξ)).elim
  · simp only [pow_zero, pow_one, mul_one] at hprod
    exact Or.inr (Or.inl ((congrArg of hprod.symm).trans (hstep hd ξ)))
  · simp only [pow_zero, pow_one, mul_one] at hprod
    exact Or.inl ((congrArg of hprod.symm).trans (hstep hq ξ))
  · simp only [pow_one] at hprod
    refine Or.inr (Or.inr ?_)
    -- Identify the primitive source of the inner twist before applying the outer one.
    rw [← hprod, hstep hd, hstep hq, of_legendreTwist_character_of]

end MonoidHom
