/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.NumberTheory.Padics.RingHoms
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
import TauCeti.NumberTheory.Padics.PrimitiveRootModEq
import TauCeti.NumberTheory.Padics.RingHoms
import TauCeti.RingTheory.RootsOfUnity.ZMod

/-!
# Characters of the Iwahori subgroup `U₀(ℓ)` of `GL₂(ℤ_ℓ)`

Let `ℓ` be a prime and `k` a field of characteristic `ℓ`. The Iwahori subgroup
`U₀(ℓ) = TauCeti.iwahori (Fin 2) ℤ_[ℓ]` consists of the matrices `!![a, b; c, d]` of `GL₂(ℤ_ℓ)`
with `ℓ ∣ c`. Its diagonal entries are units, and their reductions `r(a), r(d) ∈ 𝔽_ℓ^×` depend
multiplicatively on the matrix. For `m₁ m₂ : ℤ` the **Iwahori character**

`χ_{m₁,m₂} : !![a, b; c, d] ↦ r(a) ^ m₁ * r(d) ^ m₂`

is a character of `U₀(ℓ)` with values in `kˣ` (`TauCeti.iwahoriCharacter`). It is trivial on the
pro-`ℓ` Iwahori subgroup `TauCeti.iwahoriOne`, the kernel of `U₀(ℓ) → (𝔽_ℓ^×)²`. These characters
are the irreducible smooth representations of `U₀(ℓ)` over `k` (BCDT, §1.3), as proved in
`TauCeti.NumberTheory.Padics.GeneralLinearGroup.Iwahori.Classification`. They are the building
blocks of the irreducible representations of the normaliser of `U₀(ℓ)` in `GL₂(ℚ_ℓ)`, which
exchanges `χ_{m₁,m₂}` and `χ_{m₂,m₁}`.

This file proves:

* `χ_{m₁,m₂}` is trivial on the pro-`ℓ` Iwahori subgroup
  (`TauCeti.iwahoriCharacter_apply_of_mem_iwahoriOne`);
* `χ_{m₁,m₂} = χ_{m₁',m₂'}` exactly when `m₁ ≡ m₁'` and `m₂ ≡ m₂'` modulo `ℓ - 1`
  (`TauCeti.iwahoriCharacter_eq_iwahoriCharacter_iff`), so there are `(ℓ - 1)²` Iwahori
  characters; at `ℓ = 2` they are all trivial (`TauCeti.iwahoriCharacter_two`);
* in particular `χ_{m₁,m₂} = χ_{m₂,m₁}` exactly when `m₁ ≡ m₂` modulo `ℓ - 1`
  (`TauCeti.iwahoriCharacter_eq_iwahoriCharacter_swap_iff`).

## Main definitions

* `TauCeti.iwahoriCharacter ℓ k m₁ m₂`: the character `!![a, b; c, d] ↦ r(a) ^ m₁ * r(d) ^ m₂` of
  `U₀(ℓ)`.

## References

* C. Breuil, B. Conrad, F. Diamond and R. Taylor, *On the modularity of elliptic curves over `ℚ`:
  wild 3-adic exercises*, J. Amer. Math. Soc. 14 (2001), §1.3, p. 854: the characters of `U₀(ℓ)`.
-/

public section

open Matrix IsLocalRing

namespace TauCeti

variable (ℓ : ℕ) [Fact ℓ.Prime] (k : Type*) [Field k] [CharP k ℓ]

/-- **The Iwahori character `χ_{m₁,m₂}` of `U₀(ℓ)`**, for a field `k` of characteristic `ℓ`: a
matrix `!![a, b; c, d]` of the Iwahori subgroup of `GL₂(ℤ_ℓ)` goes to `r(a) ^ m₁ * r(d) ^ m₂`,
where `r(a)` and `r(d)` are the reductions modulo `ℓ` of its diagonal entries, viewed in `k`. -/
noncomputable def iwahoriCharacter (m₁ m₂ : ℤ) : iwahori (Fin 2) ℤ_[ℓ] →* kˣ :=
  let r : (ResidueField ℤ_[ℓ])ˣ →* kˣ :=
    Units.map ((ZMod.castHom dvd_rfl k).comp PadicInt.residueField.toRingHom).toMonoidHom
  (zpowGroupHom m₁).comp (r.comp ((Pi.evalMonoidHom _ 0).comp (iwahoriDiag (Fin 2) ℤ_[ℓ]))) *
    (zpowGroupHom m₂).comp (r.comp ((Pi.evalMonoidHom _ 1).comp (iwahoriDiag (Fin 2) ℤ_[ℓ])))

variable {ℓ k}

/-- **The value of an Iwahori character**: `χ_{m₁,m₂}` sends `!![a, b; c, d]` to
`r(a) ^ m₁ * r(d) ^ m₂`, where `r : ℤ_ℓ → 𝔽_ℓ → k` is reduction modulo `ℓ`. -/
@[simp]
theorem coe_iwahoriCharacter_apply (m₁ m₂ : ℤ) (g : iwahori (Fin 2) ℤ_[ℓ]) :
    (iwahoriCharacter ℓ k m₁ m₂ g : k) =
      ZMod.castHom dvd_rfl k (PadicInt.toZMod ((g : GL (Fin 2) ℤ_[ℓ]) 0 0)) ^ m₁ *
        ZMod.castHom dvd_rfl k (PadicInt.toZMod ((g : GL (Fin 2) ℤ_[ℓ]) 1 1)) ^ m₂ := by
  simp [iwahoriCharacter, Units.val_zpow_eq_zpow_val, PadicInt.toZMod_eq_residueField_comp_residue]

/-- Exchanging the two exponents of an Iwahori character amounts to exchanging the two diagonal
entries of the matrix. -/
theorem iwahoriCharacter_apply_eq_swap {m₁ m₂ : ℤ} {g h : iwahori (Fin 2) ℤ_[ℓ]}
    (h₀ : PadicInt.toZMod ((g : GL (Fin 2) ℤ_[ℓ]) 0 0) =
      PadicInt.toZMod ((h : GL (Fin 2) ℤ_[ℓ]) 1 1))
    (h₁ : PadicInt.toZMod ((g : GL (Fin 2) ℤ_[ℓ]) 1 1) =
      PadicInt.toZMod ((h : GL (Fin 2) ℤ_[ℓ]) 0 0)) :
    iwahoriCharacter ℓ k m₁ m₂ g = iwahoriCharacter ℓ k m₂ m₁ h :=
  Units.ext <| by simp [h₀, h₁, mul_comm]

/-- **Iwahori characters are trivial on the pro-`ℓ` Iwahori subgroup**: a matrix whose diagonal
entries are congruent to `1` modulo `ℓ` lies in the kernel of every `χ_{m₁,m₂}`. -/
theorem iwahoriCharacter_apply_of_mem_iwahoriOne {m₁ m₂ : ℤ} {g : iwahori (Fin 2) ℤ_[ℓ]}
    (hg : (g : GL (Fin 2) ℤ_[ℓ]) ∈ iwahoriOne (Fin 2) ℤ_[ℓ]) :
    iwahoriCharacter ℓ k m₁ m₂ g = 1 := by
  have h : iwahoriDiag (Fin 2) ℤ_[ℓ] g = 1 := by
    rwa [← MonoidHom.mem_ker, ker_iwahoriDiag, Subgroup.mem_subgroupOf]
  simp [iwahoriCharacter, h]

/-- A unit of the residue field of `ℤ_ℓ`, viewed in `k`, has order dividing `ℓ - 1`. -/
private theorem unitsMap_residue_pow_sub_one (u : (ResidueField ℤ_[ℓ])ˣ) :
    Units.map ((ZMod.castHom dvd_rfl k).comp PadicInt.residueField.toRingHom).toMonoidHom u ^
      (ℓ - 1) = 1 := by
  have hu : u ^ (ℓ - 1) = 1 := by
    have := pow_card_eq_one' (x := u)
    rwa [Nat.card_units, PadicInt.card_residueField] at this
  rw [← map_pow, hu, map_one]

/-- **Iwahori characters only depend on the exponents modulo `ℓ - 1`**: the reductions of the
diagonal entries lie in `𝔽_ℓ^×`, whose elements have order dividing `ℓ - 1`. -/
theorem iwahoriCharacter_eq_of_modEq {m₁ m₂ m₁' m₂' : ℤ} (h₁ : m₁ ≡ m₁' [ZMOD (ℓ - 1 : ℕ)])
    (h₂ : m₂ ≡ m₂' [ZMOD (ℓ - 1 : ℕ)]) :
    iwahoriCharacter ℓ k m₁ m₂ = iwahoriCharacter ℓ k m₁' m₂' := by
  refine MonoidHom.ext fun g ↦ ?_
  simp only [iwahoriCharacter, mul_apply, MonoidHom.comp_apply, zpowGroupHom_apply]
  have hu := unitsMap_residue_pow_sub_one (k := k)
  rw [zpow_eq_zpow_emod' m₁ (hu _), zpow_eq_zpow_emod' m₂ (hu _), h₁.eq, h₂.eq,
    ← zpow_eq_zpow_emod' m₁' (hu _), ← zpow_eq_zpow_emod' m₂' (hu _)]

/-- **Classification of Iwahori characters**: `χ_{m₁,m₂} = χ_{m₁',m₂'}` exactly when
`m₁ ≡ m₁'` and `m₂ ≡ m₂'` modulo `ℓ - 1`. Thus the characters `χ_{m₁,m₂}` with `m₁, m₂` modulo
`ℓ - 1` are `(ℓ - 1)²` distinct characters of `U₀(ℓ)`. -/
theorem iwahoriCharacter_eq_iwahoriCharacter_iff {m₁ m₂ m₁' m₂' : ℤ} :
    iwahoriCharacter ℓ k m₁ m₂ = iwahoriCharacter ℓ k m₁' m₂' ↔
      m₁ ≡ m₁' [ZMOD (ℓ - 1 : ℕ)] ∧ m₂ ≡ m₂' [ZMOD (ℓ - 1 : ℕ)] := by
  refine ⟨fun h ↦ ?_, fun h ↦ iwahoriCharacter_eq_of_modEq h.1 h.2⟩
  -- A unit `u` of `ℤ_ℓ` whose image in `k` is a primitive `(ℓ - 1)`-st root of unity.
  obtain ⟨u, hu⟩ := PadicInt.exists_unit_isPrimitiveRoot_toZMod ℓ
  have hv := hu.map_of_injective (ZMod.castHom dvd_rfl k).injective
  have hℓ : ℓ - 1 ≠ 0 := Nat.sub_ne_zero_of_lt (Fact.out : ℓ.Prime).one_lt
  -- Evaluating at `diag(u, 1)` and `diag(1, u)` isolates one exponent at a time.
  have key {n n' : ℤ} (hn : ZMod.castHom dvd_rfl k (PadicInt.toZMod (u : ℤ_[ℓ])) ^ n =
      ZMod.castHom dvd_rfl k (PadicInt.toZMod (u : ℤ_[ℓ])) ^ n') : n ≡ n' [ZMOD (ℓ - 1 : ℕ)] :=
    (ZMod.intCast_eq_intCast_iff _ _ _).mp ((hv.zpow_eq_zpow_iff_intCast_eq hℓ _ _).mp hn)
  have h₁ := congrArg (fun χ ↦
    (χ ⟨_, diagGL_mem_upperTriangularCongruenceSubgroup ![u, 1]⟩ : k)) h
  have h₂ := congrArg (fun χ ↦
    (χ ⟨_, diagGL_mem_upperTriangularCongruenceSubgroup ![1, u]⟩ : k)) h
  exact ⟨key (by simpa using h₁), key (by simpa using h₂)⟩

/-- `χ_{m₁,m₂}` equals `χ_{m₂,m₁}` exactly when `m₁ ≡ m₂` modulo `ℓ - 1`. -/
theorem iwahoriCharacter_eq_iwahoriCharacter_swap_iff {m₁ m₂ : ℤ} :
    iwahoriCharacter ℓ k m₁ m₂ = iwahoriCharacter ℓ k m₂ m₁ ↔ m₁ ≡ m₂ [ZMOD (ℓ - 1 : ℕ)] := by
  rw [iwahoriCharacter_eq_iwahoriCharacter_iff, and_iff_left_iff_imp]
  exact Int.ModEq.symm

/-- **At `ℓ = 2` every Iwahori character is trivial**, since `𝔽₂^×` is trivial. -/
theorem iwahoriCharacter_two [CharP k 2] (m₁ m₂ : ℤ) : iwahoriCharacter 2 k m₁ m₂ = 1 := by
  have h := iwahoriCharacter_eq_of_modEq (k := k) (ℓ := 2) (m₁ := m₁) (m₂ := m₂) (m₁' := 0)
    (m₂' := 0) (Int.modEq_one ..) (Int.modEq_one ..)
  rw [h]
  ext g
  simp

end TauCeti
