/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.AbsoluteGaloisGroup
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Character
import Mathlib.FieldTheory.IntermediateField.Algebraic
import Mathlib.RingTheory.IntegralDomain
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Rational
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.OpenSubgroup
import TauCeti.FieldTheory.Galois.FixedField
import TauCeti.GroupTheory.SpecificGroups.Cyclic.Range

/-!
# Separation of a Galois character from twists of its bounded powers

Let `F` be a field with absolute Galois group `Γ_F`, let `k` be a field and let
`χ κ : Γ_F →* kˣ` be characters. For natural numbers `s`, `t`, `N`, the predicate
`MonoidHom.IsTwistSeparated χ κ s t N` says that for every automorphism `σ` of `k`, every
extension `F'/F` of degree at most `N` and all integers `m₁`, `m₂` with `|mᵢ| ≤ t`, the characters
`σ ∘ χ ^ m₁` and `χ ^ m₂ * κ ^ s` have different restrictions to `Γ_{F'}`. Both exponents may be
zero. When `κ` is the cyclotomic character modulo a prime `p`, viewed in `kˣ` for a field `k` of
characteristic `p`, this is property `D(s, t, N)` of Fakhruddin, Khare and Patrikis
([FKP22], Definition A.13). It is the character-separation hypothesis under which the residual
conditions on the adjoint module of a representation valued in a maximal parabolic can be
checked from its Levi quotient.

Every finite extension `F'/F` embeds in `AlgebraicClosure F` over `F`, and the image of `Γ_{F'}`
in `Γ_F` is the fixing subgroup of the image of `F'`. The definition therefore quantifies over
finite intermediate fields `L` of `AlgebraicClosure F / F` with `[L : F] ≤ N` and over the
elements of `L.fixingSubgroup`. Inseparable `L` are allowed; since `L` and its separable part
have the same fixing subgroup, it is equivalent to test separable `L` only
(`MonoidHom.isTwistSeparated_iff_forall_isSeparable`).

## Main results

* `MonoidHom.IsTwistSeparated.mono`: the property passes to smaller `t` and `N`.
* `MonoidHom.IsTwistSeparated.exists_pow_ne_one`: `κ ^ s` stays nontrivial on `Γ_{F'}` for every
  extension `F'/F` of degree at most `N`; in particular `κ ^ s ≠ 1` when `N ≥ 1`
  (`MonoidHom.IsTwistSeparated.pow_ne_one`).
* `MonoidHom.not_isTwistSeparated_pow_self`: `κ ^ s` is never separated from the twists by `κ ^ s`
  once `t, N ≥ 1`.
* `MonoidHom.isTwistSeparated_iff_lt_orderOf`: if `χ` is fixed by every automorphism of `k` (for
  a finite field `k`, if `χ` takes values in the prime field) and `χ`, `κ` have open kernels,
  the property holds exactly when `χ ^ a * κ ^ s` has order greater than `N` for every integer
  `a` with `|a| ≤ 2t`. This rests on
  `IntermediateField.exists_finrank_le_fixingSubgroup_le_ker_iff_orderOf_le`.
* `MonoidHom.isTwistSeparated_one_iff`: the trivial character is separated from the twists by a
  character `κ` with open kernel exactly when `κ ^ s` has order greater than `N`.
* `MonoidHom.isTwistSeparated_one_localModularCyclotomicCharacter_rat_iff`: over `ℚ`, the trivial
  character is separated in this sense from the twists by the cyclotomic character modulo `p`,
  with `s = 1`, exactly when `N < p - 1`.

## References

* [FKP22] N. Fakhruddin, C. Khare, S. Patrikis, *Lifting and automorphy of reducible mod `p`
  Galois representations over global fields*, Invent. Math. 228 (2022), Appendix A,
  Definition A.13 and Example A.17.
-/

public section

namespace MonoidHom

open IntermediateField

variable {F k : Type*} [Field F] [Field k]

/-- **Separation from twists**, property `D(s, t, N)` of [FKP22] when `κ` is the cyclotomic
character modulo `p`. For every automorphism `σ` of `k`, every finite intermediate field `L` of
`AlgebraicClosure F / F` with `[L : F] ≤ N` and all integers `m₁`, `m₂` with `|mᵢ| ≤ t`, some
element of the absolute Galois group fixing `L` distinguishes `σ ∘ χ ^ m₁` from
`χ ^ m₂ * κ ^ s`. -/
def IsTwistSeparated (χ κ : Field.absoluteGaloisGroup F →* kˣ) (s t N : ℕ) : Prop :=
  ∀ σ : k ≃+* k, ∀ L : IntermediateField F (AlgebraicClosure F), FiniteDimensional F L →
    Module.finrank F L ≤ N → ∀ m₁ m₂ : ℤ, |m₁| ≤ t → |m₂| ≤ t →
      ∃ g : Field.absoluteGaloisGroup F, g ∈ L.fixingSubgroup ∧
          Units.map (σ : k →* k) (χ g ^ m₁) ≠ χ g ^ m₂ * κ g ^ s

variable {χ κ : Field.absoluteGaloisGroup F →* kˣ} {s t N : ℕ}

/-- Unfolding `MonoidHom.IsTwistSeparated`. -/
theorem isTwistSeparated_iff : χ.IsTwistSeparated κ s t N ↔
    ∀ σ : k ≃+* k, ∀ L : IntermediateField F (AlgebraicClosure F), FiniteDimensional F L →
      Module.finrank F L ≤ N → ∀ m₁ m₂ : ℤ, |m₁| ≤ t → |m₂| ≤ t →
        ∃ g : Field.absoluteGaloisGroup F, g ∈ L.fixingSubgroup ∧
          Units.map (σ : k →* k) (χ g ^ m₁) ≠ χ g ^ m₂ * κ g ^ s :=
  Iff.rfl

/-- Separation from twists may be tested on separable extensions: an intermediate field and its
separable part have the same fixing subgroup, and the separable part has smaller degree. -/
theorem isTwistSeparated_iff_forall_isSeparable : χ.IsTwistSeparated κ s t N ↔
    ∀ σ : k ≃+* k, ∀ L : IntermediateField F (AlgebraicClosure F), Algebra.IsSeparable F L →
      FiniteDimensional F L → Module.finrank F L ≤ N → ∀ m₁ m₂ : ℤ, |m₁| ≤ t → |m₂| ≤ t →
        ∃ g : Field.absoluteGaloisGroup F, g ∈ L.fixingSubgroup ∧
          Units.map (σ : k →* k) (χ g ^ m₁) ≠ χ g ^ m₂ * κ g ^ s := by
  refine ⟨fun h σ L _ ↦ h σ L, fun h σ L hL hLN ↦ ?_⟩
  have hsep : Algebra.IsSeparable F ↥(L ⊓ separableClosure F (AlgebraicClosure F)) :=
    (le_separableClosure_iff F _ _).mp inf_le_right
  have hfin : FiniteDimensional F ↥(L ⊓ separableClosure F (AlgebraicClosure F)) :=
    FiniteDimensional.of_injective (inclusion inf_le_left).toLinearMap
      (inclusion inf_le_left).injective
  rw [← fixingSubgroup_inf_separableClosure L]
  exact h σ _ hsep hfin ((finrank_le_of_le_right inf_le_left).trans hLN)

/-- Separation from twists passes to smaller exponent bounds and smaller degree bounds. -/
theorem IsTwistSeparated.mono {t' N' : ℕ} (h : χ.IsTwistSeparated κ s t N) (ht : t' ≤ t)
    (hN : N' ≤ N) : χ.IsTwistSeparated κ s t' N' :=
  fun σ L hL hLN m₁ m₂ h₁ h₂ ↦ h σ L hL (hLN.trans hN) m₁ m₂
    (h₁.trans (by exact_mod_cast ht)) (h₂.trans (by exact_mod_cast ht))

/-- Under separation from twists, `κ ^ s` is nontrivial on the absolute Galois group of every
extension of degree at most `N`: this is the comparison with both exponents zero. -/
theorem IsTwistSeparated.exists_pow_ne_one (h : χ.IsTwistSeparated κ s t N)
    (L : IntermediateField F (AlgebraicClosure F)) [FiniteDimensional F L]
    (hLN : Module.finrank F L ≤ N) :
    ∃ g : Field.absoluteGaloisGroup F, g ∈ L.fixingSubgroup ∧ κ g ^ s ≠ 1 := by
  obtain ⟨g, hg, hne⟩ := h (RingEquiv.refl k) L inferInstance hLN 0 0 (by simp) (by simp)
  exact ⟨g, hg, by simpa [eq_comm] using hne⟩

/-- Under separation from twists with `N ≥ 1`, the character `κ ^ s` is nontrivial. -/
theorem IsTwistSeparated.pow_ne_one (h : χ.IsTwistSeparated κ s t N) (hN : 1 ≤ N) :
    κ ^ s ≠ 1 := by
  obtain ⟨g, -, hg⟩ := h.exists_pow_ne_one ⊥ (by rwa [IntermediateField.finrank_bot])
  exact fun h ↦ hg (by simpa using DFunLike.congr_fun h g)

/-- The character `κ ^ s` is not separated from the twists by `κ ^ s` as soon as `t ≥ 1` and
`N ≥ 1`: the comparison with `m₁ = 1`, `m₂ = 0` over `F` itself is an equality. -/
theorem not_isTwistSeparated_pow_self (ht : 1 ≤ t) (hN : 1 ≤ N) :
    ¬ (κ ^ s).IsTwistSeparated κ s t N := fun h ↦ by
  obtain ⟨g, -, hne⟩ := h (RingEquiv.refl k) ⊥ inferInstance
    (by rwa [IntermediateField.finrank_bot]) 1 0 (by simpa using ht) (by simp)
  exact hne (by ext; simp)

/-- **Separation from twists for a character fixed by `Aut(k)`.** If `χ` is fixed by every
automorphism of `k`, for instance if `k` is finite and `χ` takes values in its prime field, and
`χ` and `κ` have open kernels, then `χ` is separated in `D(s, t, N)` from the twists by `κ`
exactly when `χ ^ a * κ ^ s` has order greater than `N` for every integer `a` with `|a| ≤ 2t`. -/
theorem isTwistSeparated_iff_lt_orderOf (hχ : ∀ (σ : k ≃+* k) g, σ (χ g : k) = χ g)
    (hχo : IsOpen (χ.ker : Set (Field.absoluteGaloisGroup F)))
    (hκo : IsOpen (κ.ker : Set (Field.absoluteGaloisGroup F))) :
    χ.IsTwistSeparated κ s t N ↔ ∀ a : ℤ, |a| ≤ 2 * t → N < orderOf (χ ^ a * κ ^ s) := by
  have hord (a : ℤ) : N < orderOf (χ ^ a * κ ^ s) ↔
      ∀ L : IntermediateField F (AlgebraicClosure F), FiniteDimensional F L →
        Module.finrank F L ≤ N → ∃ g : Field.absoluteGaloisGroup F, g ∈ L.fixingSubgroup ∧
          χ g ^ a * κ g ^ s ≠ 1 := by
    have hopen : IsOpen ((χ ^ a * κ ^ s).ker : Set (Field.absoluteGaloisGroup F)) :=
      Subgroup.isOpen_mono (H₁ := χ.ker ⊓ κ.ker) (fun g hg ↦ by
        simp_all [Subgroup.mem_inf, MonoidHom.mem_ker]) (by
          rw [Subgroup.coe_inf]; exact hχo.inter hκo)
    have hψ (g : Field.absoluteGaloisGroup F) : (χ ^ a * κ ^ s) g = χ g ^ a * κ g ^ s := by simp
    -- `Field.absoluteGaloisGroup F` is `Gal(AlgebraicClosure F/F)` only by unfolding its
    -- definition, so the general criterion is composed with `Iff.trans` rather than rewritten.
    have key := exists_finrank_le_fixingSubgroup_le_ker_iff_orderOf_le
      (K := F) (Ω := AlgebraicClosure F) (ψ := χ ^ a * κ ^ s) hopen (n := N)
    refine (not_le.symm.trans (not_congr key).symm).trans
      ⟨fun h L hL hLN ↦ ?_, fun h ⟨L, hL, hLN, hle⟩ ↦ ?_⟩
    · by_contra! hcon
      exact h ⟨L, hL, hLN, fun g hg ↦ MonoidHom.mem_ker.mpr ((hψ g).trans (hcon g hg))⟩
    · obtain ⟨g, hg, hne⟩ := h L hL hLN
      exact hne ((hψ g).symm.trans (MonoidHom.mem_ker.mp (hle hg)))
  have hfix (σ : k ≃+* k) (g : Field.absoluteGaloisGroup F) (m : ℤ) :
      Units.map (σ : k →* k) (χ g ^ m) = χ g ^ m := by
    rw [map_zpow]
    congr 1
    ext
    simp [hχ]
  refine ⟨fun h a ha ↦ (hord a).mpr fun L hL hLN ↦ ?_, fun h σ L hL hLN m₁ m₂ h₁ h₂ ↦ ?_⟩
  · -- Write `a = m₂ - m₁` with `m₂ = a - a / 2` and `m₁ = -(a / 2)`, both of size at most `t`.
    obtain ⟨g, hg, hne⟩ := h (RingEquiv.refl k) L hL hLN (-(a / 2)) (a - a / 2)
      (by rw [abs_le] at *; omega) (by rw [abs_le] at *; omega)
    refine ⟨g, hg, fun hg' ↦ hne ?_⟩
    rwa [hfix, eq_comm, ← mul_inv_eq_one, mul_right_comm, ← zpow_sub,
      show a - a / 2 - -(a / 2) = a by ring]
  · obtain ⟨g, hg, hne⟩ := (hord (m₂ - m₁)).mp (h _ (by rw [abs_le] at *; omega)) L hL hLN
    exact ⟨g, hg, by
      rwa [hfix, ne_comm, Ne, ← mul_inv_eq_one, mul_right_comm, ← zpow_sub]⟩

/-- The trivial character is separated in `D(s, t, N)` from the twists by a character `κ` with open
kernel exactly when `κ ^ s` has order greater than `N`. -/
theorem isTwistSeparated_one_iff (hκo : IsOpen (κ.ker : Set (Field.absoluteGaloisGroup F))) :
    (1 : Field.absoluteGaloisGroup F →* kˣ).IsTwistSeparated κ s t N ↔ N < orderOf (κ ^ s) := by
  rw [isTwistSeparated_iff_lt_orderOf (by simp) (by simp) hκo]
  -- The group laws of characters into `kˣ` are not found by `simp` at reducible transparency, so
  -- `1 ^ a * κ ^ s = κ ^ s` is checked pointwise.
  have hψ (a : ℤ) : (1 : Field.absoluteGaloisGroup F →* kˣ) ^ a * κ ^ s = κ ^ s := by
    ext
    simp
  simp_rw [hψ]
  exact ⟨fun h ↦ h 0 (by simp), fun h _ _ ↦ h⟩

/-- Over `ℚ`, the trivial character is separated in `D(1, t, N)` from the twists by the
cyclotomic character modulo a prime `p` exactly when `N < p - 1`: that character has order
`p - 1`, and it becomes trivial over `ℚ(ζ_p)`, of degree `p - 1`. -/
theorem isTwistSeparated_one_localModularCyclotomicCharacter_rat_iff (p : ℕ) [Fact p.Prime]
    (t N : ℕ) :
    (1 : Field.absoluteGaloisGroup ℚ →* (ZMod p)ˣ).IsTwistSeparated
      (TauCeti.localModularCyclotomicCharacter ℚ p) 1 t N ↔ N < p - 1 := by
  rw [isTwistSeparated_one_iff (TauCeti.isOpen_ker_localModularCyclotomicCharacter ℚ p),
    pow_one (TauCeti.localModularCyclotomicCharacter ℚ p),
    (surjective_iff_orderOf_eq_natCard _).mp
      (TauCeti.surjective_localModularCyclotomicCharacter_rat p),
    Nat.card_eq_fintype_card, ZMod.card_units]

end MonoidHom
