/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Matrix
public import TauCeti.NumberTheory.LocalField.Norm.Unramified.Basic
public import TauCeti.NumberTheory.LocalField.NormalizedValuation
public import TauCeti.NumberTheory.LocalField.Unramified.Character
public import TauCeti.RingTheory.Norm.Character
import TauCeti.NumberTheory.LocalField.InertiaDegree
import TauCeti.NumberTheory.LocalField.Norm.Open

/-!
# The norm character over a nonarchimedean local field

Let `K` be a nonarchimedean local field. This file records the descriptions of the norm character
`η_{L/K} = TauCeti.normCharacter K L` that follow from the structure of norm groups over `K`
alone, without local class field theory.

* **Continuity.** The norm group of a finite separable extension of `K` is open
  (`TauCeti.isOpen_normGroup`), so `η_{L/K}` is continuous
  (`TauCeti.continuous_normCharacter_of_isSeparable`), and so is the character `g ↦ η_{L/K}(det g)`
  of `GL_n(K)` (`TauCeti.continuous_normCharacter_comp_det_of_isSeparable`). Read in `ℂˣ` through
  `{±1} = ℤˣ ⊆ ℂˣ`, `η_{L/K}` is the continuous character `TauCeti.complexNormCharacter K L`,
  with the same kernel (`TauCeti.ker_complexNormCharacter`).
* **Unramified case.** If `L/K` is an unramified quadratic extension, the norms are the elements of
  even valuation (`TauCeti.mem_normGroup_iff_dvd_normalizedValuation`), so
  `η_{L/K}(a) = (-1) ^ v(a)` for the normalized valuation `v` of `K`
  (`TauCeti.normCharacter_eq_neg_one_zpow_normalizedValuation`).
* **The unramified lift.** For such `L`, the character `x ↦ (-1) ^ v_L(x)` of `Lˣ`, the unramified
  character `TauCeti.unramifiedCharacter L (-1)`, trivial on the units of `𝒪[L]`, restricts on
  `Kˣ` to `η_{L/K}` (`TauCeti.unramifiedCharacter_neg_one_algebraMap`), and
  `g ↦ (-1) ^ v_L(det g)` restricts on `GL_n(K)` to `g ↦ η_{L/K}(det g)`
  (`TauCeti.unramifiedCharacter_neg_one_det_map`). For a ramified quadratic extension the
  ramification index is `2`, and the same formula restricts to the trivial character of `Kˣ`
  (`TauCeti.unramifiedCharacter_neg_one_algebraMap_of_not_isUnramified`).

## Main definitions

* `TauCeti.complexNormCharacter K L`: the norm character `η_{L/K}` read in `ℂˣ`, as a continuous
  character of `Kˣ`.

## References

* J.-P. Serre, *Local Fields*, Chapter V, §2 (norms in an unramified extension).
* J. Neukirch, *Algebraic Number Theory*, Chapter II, §5 (norm groups are open).
-/

public section

noncomputable section

namespace TauCeti

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

variable (K) in
/-- **The norm character of a finite separable extension is continuous**, because the norm group
of a finite separable extension of a nonarchimedean local field is open (`isOpen_normGroup`). -/
theorem continuous_normCharacter_of_isSeparable (L : Type*) [Field L] [Algebra K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L] : Continuous (normCharacter K L) :=
  continuous_normCharacter_of_isOpen isOpen_normGroup

section Separable

variable (K) (L : Type*) [Field L] [Algebra K L] [FiniteDimensional K L] [Algebra.IsSeparable K L]

/-- **The norm character of `GL_n` of a finite separable extension is continuous**: for such an
extension `L/K`, the character `g ↦ η_{L/K}(det g)` of `GL_n(K)` is continuous, because `η_{L/K}`
is (`continuous_normCharacter_of_isSeparable`). -/
theorem continuous_normCharacter_comp_det_of_isSeparable (n : Type*) [Fintype n] [DecidableEq n] :
    Continuous ((normCharacter K L).comp (Matrix.GeneralLinearGroup.det : GL n K →* Kˣ)) :=
  continuous_normCharacter_comp_det (continuous_normCharacter_of_isSeparable K L) n

/-- **The norm character read in `ℂˣ`**: the norm character `η_{L/K}` of a finite separable
extension, followed by the inclusion `{±1} = ℤˣ → ℂˣ`, as a continuous character of `Kˣ`. It is
continuous because `η_{L/K}` is (`continuous_normCharacter_of_isSeparable`) and `ℤˣ` is
discrete. This is the form in which `η_{L/K}` is a quasi-character of `Kˣ`, with a conductor
exponent in the sense of characters. -/
def complexNormCharacter : Kˣ →ₜ* ℂˣ where
  toMonoidHom := (Units.map (Int.castRingHom ℂ).toMonoidHom).comp (normCharacter K L)
  continuous_toFun :=
    (continuous_of_discreteTopology (f := Units.map (Int.castRingHom ℂ).toMonoidHom)).comp
      (continuous_normCharacter_of_isSeparable K L)

variable {K L} in
/-- The norm character read in `ℂˣ` takes the value `η_{L/K}(a) = ±1`. -/
@[simp]
theorem coe_complexNormCharacter_apply (a : Kˣ) :
    (complexNormCharacter K L a : ℂ) = ((normCharacter K L a : ℤ) : ℂ) :=
  Units.coe_map _ _

/-- **The norm character read in `ℂˣ` has the kernel of the norm character**, since the inclusion
`ℤˣ → ℂˣ` is injective. -/
@[simp]
theorem ker_complexNormCharacter :
    (complexNormCharacter K L : Kˣ →* ℂˣ).ker = (normCharacter K L).ker :=
  MonoidHom.ker_comp_of_injective _ _ (Units.map_injective Int.cast_injective)

end Separable

section Unramified

variable (L : Type*) [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]
  [Algebra.IsQuadraticExtension K L] [IsUnramified K L]

/-- **The norm character of an unramified quadratic extension** is `a ↦ (-1) ^ v(a)` for the
normalized valuation `v` of `K`: the norms are exactly the elements of even valuation
(`mem_normGroup_iff_dvd_normalizedValuation`), so `η_{L/K}` is trivial on the units and `-1` on a
uniformizer. -/
theorem normCharacter_eq_neg_one_zpow_normalizedValuation (a : Kˣ) :
    normCharacter K L a = (-1) ^ (normalizedValuation K a).toAdd := by
  -- the norm group is the kernel of `a ↦ (-1) ^ v(a)`, whose index divides `#ℤˣ = 2`
  let χ : Kˣ →* ℤˣ := (zpowersHom ℤˣ (-1)).comp (normalizedValuation K)
  have hmem (b : Kˣ) : b ∈ normGroup K L ↔ χ b = 1 := by
    rw [mem_normGroup_iff_dvd_normalizedValuation, IsUnramified.inertiaDegree_eq_finrank,
      Algebra.IsQuadraticExtension.finrank_eq_two, Nat.cast_ofNat, ← even_iff_two_dvd]
    obtain he | ho := Int.even_or_odd (normalizedValuation K b).toAdd
    · simp [χ, he, he.neg_one_zpow]
    · simp [χ, Int.not_even_iff_odd.2 ho, ho.neg_one_zpow]
  have hker : normGroup K L = χ.ker := Subgroup.ext fun b ↦ (hmem b).trans MonoidHom.mem_ker.symm
  have hindex : (normGroup K L).index ∣ 2 := by
    rw [hker, Subgroup.index_ker, ← Fintype.card_units_int,
      ← Nat.card_eq_fintype_card]
    exact Subgroup.card_subgroup_dvd_card _
  have hχ : χ a = (-1) ^ (normalizedValuation K a).toAdd := by
    simp only [χ, MonoidHom.comp_apply, zpowersHom_apply]
  -- `χ a` is a sign, and the norm character takes the same sign since its kernel is `ker χ`
  rw [← hχ]
  obtain h | h := Int.units_eq_one_or (χ a)
  · rw [h, normCharacter_eq_one_iff hindex, hmem, h]
  · rw [h, normCharacter_eq_neg_one_iff hindex, hmem, h]
    decide

/-- **The unramified lift of the norm character.** For an unramified quadratic extension `L/K`,
the character `x ↦ (-1) ^ v_L(x)` of `Lˣ`, the unramified character `μ_{-1}` of `L`, which is
trivial on the units `U(L,0)` (`unitFiltration_zero_le_ker_unramifiedCharacter`), restricts on
`Kˣ` to the norm character `η_{L/K}`: the ramification index is `1`, so `v_L = v_K` on `Kˣ`. -/
theorem unramifiedCharacter_neg_one_algebraMap (a : Kˣ) :
    unramifiedCharacter L (-1 : ℤˣ) (Units.map (algebraMap K L : K →* L) a) =
      normCharacter K L a := by
  rw [unramifiedCharacter_algebraMap, IsUnramified.ramificationIndex_eq_one, pow_one,
    unramifiedCharacter_apply, normCharacter_eq_neg_one_zpow_normalizedValuation]

/-- **The unramified lift of the norm character of `GL_n`.** For an unramified quadratic
extension `L/K`, the character `g ↦ (-1) ^ v_L(det g)` of `GL_n(L)` restricts on `GL_n(K)` to the
character `g ↦ η_{L/K}(det g)`. -/
theorem unramifiedCharacter_neg_one_det_map {n : Type*} [Fintype n] [DecidableEq n]
    (g : GL n K) :
    unramifiedCharacter L (-1 : ℤˣ) (Matrix.GeneralLinearGroup.map (algebraMap K L) g).det =
      normCharacter K L g.det := by
  rw [Matrix.GeneralLinearGroup.map_det, ← unramifiedCharacter_neg_one_algebraMap L]

end Unramified

section Ramified

variable (L : Type*) [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]
  [Algebra.IsQuadraticExtension K L]

/-- **For a ramified quadratic extension, `(-1) ^ v_L` is trivial on `Kˣ`.** If the quadratic
extension `L/K` is ramified, its ramification index is `2`, so `v_L = 2 v_K` on `Kˣ` and the
character `x ↦ (-1) ^ v_L(x)` of `Lˣ` is trivial on `Kˣ`. When `L/K` is moreover separable,
`η_{L/K}` is nontrivial (`TauCeti.ClassFieldTheory.normCharacter_ne_one`), so this character does
not restrict to it, in contrast with the unramified case. -/
theorem unramifiedCharacter_neg_one_algebraMap_of_not_isUnramified (h : ¬ IsUnramified K L)
    (a : Kˣ) :
    unramifiedCharacter L (-1 : ℤˣ) (Units.map (algebraMap K L : K →* L) a) = 1 := by
  -- `e · f = 2` and `e ≠ 1`, so `e = 2`
  have hef := ramificationIndex_mul_inertiaDegree K L
  rw [Algebra.IsQuadraticExtension.finrank_eq_two] at hef
  have he1 : ramificationIndex K L ≠ 1 := mt (isUnramified_iff_ramificationIndex_eq_one K L).2 h
  have he2 : ramificationIndex K L = 2 :=
    ((Nat.dvd_prime Nat.prime_two).1 (Dvd.intro _ hef)).resolve_left he1
  rw [unramifiedCharacter_algebraMap, he2, neg_one_sq, unramifiedCharacter_one, one_apply]

end Ramified

end TauCeti
