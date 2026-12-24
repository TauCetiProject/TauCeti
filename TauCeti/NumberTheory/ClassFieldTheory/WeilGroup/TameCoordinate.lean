/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.Topology
public import TauCeti.NumberTheory.LocalField.Tame.Coordinate
import Mathlib.Tactic.LinearCombination
import TauCeti.NumberTheory.LocalField.Unramified.Inertia.Cyclotomic

/-!
# The tame coordinate of the local Weil group

Let `K` be a nonarchimedean local field with residue field of cardinality `q`, let `ℓ` be a prime
different from the residue characteristic and fix an isomorphism `T : ℤ_ℓ(1) ≃ ℤ_ℓ`. The tame
coordinate `t : I_K → ℤ_ℓ` (`TauCeti.inertiaTameCoordinate`) does not extend to a homomorphism on
the Weil group `W_K`, as conjugation by `w` multiplies it by the cyclotomic character
`χ(w) = q ^ deg w`. It extends to a cocycle for `χ`. Choose an element `Φ ∈ W_K` of degree one, that
is, an arithmetic Frobenius lift. Then

`τ_Φ(w) = t(w Φ^(-deg w))`

is continuous, equals `t` on inertia, vanishes at `Φ` and satisfies
`τ_Φ(w w') = τ_Φ(w) + χ(w) τ_Φ(w')`.

This is the function in Deligne's dictionary between Weil–Deligne parameters and `ℓ`-adic
representations, `ρ(w) = exp (τ_Φ(w) N) r(w)`.

## Main definitions

* `TauCeti.ClassFieldTheory.weilTameCoordinate hℓ T hΦ`: the function `τ_Φ : W_K → ℤ_ℓ`.

## Main results

* `TauCeti.ClassFieldTheory.coe_localCyclotomicCharacter_weilToAbsolute`: `χ(w) = q ^ deg w`.
* `TauCeti.ClassFieldTheory.weilTameCoordinate_mul`: the cocycle relation.
* `TauCeti.ClassFieldTheory.continuous_weilTameCoordinate`: continuity for the Weil topology.
* `TauCeti.ClassFieldTheory.exists_weilTameCoordinate_ne_zero`: `τ_Φ` is not zero on the inertia
  elements of an open subgroup.
* `TauCeti.ClassFieldTheory.weilTameCoordinate_eq_mul`: the dependence on `T`.
* `TauCeti.ClassFieldTheory.coe_weilTameCoordinate_eq_add`: the dependence on `Φ`. Two choices give
  cocycles that differ by a coboundary with values in `ℚ_ℓ`.

## References

* P. Deligne, *Les constantes des équations fonctionnelles des fonctions L*, in *Modular functions
  of one variable II*, Lecture Notes in Math. 349 (1973), §8.4.2-8.4.3, p. 569.
* J. Tate, *Number theoretic background*, in *Automorphic forms, representations and
  L-functions*, Proc. Sympos. Pure Math. 33, Part 2 (1979), §4.2.
-/

public section

noncomputable section

namespace TauCeti.ClassFieldTheory

open PadicTateTwist _root_.ValuativeRel

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {ℓ : ℕ} [Fact ℓ.Prime]

/-! ### Decomposition by the degree, and the cyclotomic character -/

/-- For `Φ` of degree one, the element `w Φ^(-deg w)` lies in inertia. -/
private theorem weilToAbsolute_mul_zpow_mem {Φ : WeilGroup K} (hΦ : weilDegree K Φ = .ofAdd 1)
    (w : WeilGroup K) :
    weilToAbsolute K (w * Φ ^ (-(weilDegree K w).toAdd)) ∈ inertiaSubgroup K := by
  rw [← Subgroup.mem_comap, ← ker_weilDegree, MonoidHom.mem_ker, map_mul, map_zpow, hΦ]
  simp [← ofAdd_zsmul]

/-- For `Φ` of degree one, each element of the Weil group is `σ Φ ^ n` with `σ` in inertia and `n`
its degree. -/
private theorem exists_eq_inertiaToWeil_mul_zpow {Φ : WeilGroup K}
    (hΦ : weilDegree K Φ = .ofAdd 1) (w : WeilGroup K) :
    ∃ σ : inertiaSubgroup K, w = inertiaToWeil K σ * Φ ^ (weilDegree K w).toAdd := by
  refine ⟨⟨_, weilToAbsolute_mul_zpow_mem hΦ w⟩, injective_weilToAbsolute K ?_⟩
  simp

/-- **The cyclotomic character on the Weil group**: `χ(w) = q ^ deg w` in `ℚ_ℓ`, for `ℓ` different
from the residue characteristic. -/
theorem coe_localCyclotomicCharacter_weilToAbsolute (hℓ : ℓ.Coprime (ringChar 𝓀[K]))
    (w : WeilGroup K) :
    ((localCyclotomicCharacter ℓ K (weilToAbsolute K w) : ℤ_[ℓ]) : ℚ_[ℓ]) =
      (Nat.card 𝓀[K] : ℚ_[ℓ]) ^ (weilDegree K w).toAdd := by
  obtain ⟨Φ, hΦ⟩ := exists_isArithFrobeniusLift_weilToAbsolute K
  obtain ⟨σ, hσ⟩ := exists_eq_inertiaToWeil_mul_zpow (weilDegree_eq_ofAdd_one_iff.2 hΦ) w
  have hpow (u : ℤ_[ℓ]ˣ) (n : ℤ) : (((u ^ n : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) : ℚ_[ℓ]) = (u : ℤ_[ℓ]) ^ n :=
    (congrArg Units.val
      (map_zpow (Units.map (PadicInt.Coe.ringHom (p := ℓ) : ℤ_[ℓ] →* ℚ_[ℓ])) u n)).trans
      (Units.val_zpow_eq_zpow_val _ n)
  conv_lhs => rw [hσ, map_mul, map_mul, weilToAbsolute_inertiaToWeil,
    localCyclotomicCharacter_eq_one_of_mem_inertiaSubgroup ℓ hℓ σ.property, one_mul, map_zpow,
    map_zpow, hpow, hΦ.coe_localCyclotomicCharacter ℓ hℓ, PadicInt.coe_natCast]

/-! ### The tame coordinate -/

section Coordinate

variable (hℓ : ℓ.Coprime (ringChar 𝓀[K]))
  (T : PadicTateTwist ℓ (AlgebraicClosure K) ≃ₗ[ℤ_[ℓ]] ℤ_[ℓ])
  {Φ : WeilGroup K} (hΦ : weilDegree K Φ = .ofAdd 1)

/-- **The tame coordinate of the Weil group** for an element `Φ` of degree one: the function
`τ_Φ(w) = t(w Φ^(-deg w))`, where `t : I_K → ℤ_ℓ` is the tame coordinate of inertia. -/
def weilTameCoordinate (w : WeilGroup K) : ℤ_[ℓ] :=
  (inertiaTameCoordinate K hℓ T ⟨_, weilToAbsolute_mul_zpow_mem hΦ w⟩).toAdd

/-- The value of the tame coordinate on `σ Φ ^ n`, for `σ` in inertia, is the tame coordinate of
`σ`. Each element of the Weil group has this form. -/
@[simp]
theorem weilTameCoordinate_inertiaToWeil_mul_zpow (σ : inertiaSubgroup K) (n : ℤ) :
    weilTameCoordinate hℓ T hΦ (inertiaToWeil K σ * Φ ^ n) =
      (inertiaTameCoordinate K hℓ T σ).toAdd := by
  rw [weilTameCoordinate]
  congr 2
  refine Subtype.ext ?_
  simp [hΦ, ← ofAdd_zsmul, mul_assoc]

/-- The tame coordinate of the Weil group extends the tame coordinate of inertia. -/
@[simp]
theorem weilTameCoordinate_inertiaToWeil (σ : inertiaSubgroup K) :
    weilTameCoordinate hℓ T hΦ (inertiaToWeil K σ) = (inertiaTameCoordinate K hℓ T σ).toAdd := by
  simpa using weilTameCoordinate_inertiaToWeil_mul_zpow hℓ T hΦ σ 0

/-- The tame coordinate vanishes on the powers of `Φ`. -/
@[simp]
theorem weilTameCoordinate_zpow (n : ℤ) : weilTameCoordinate hℓ T hΦ (Φ ^ n) = 0 := by
  simpa using weilTameCoordinate_inertiaToWeil_mul_zpow hℓ T hΦ 1 n

/-- The tame coordinate vanishes at `Φ`. -/
@[simp]
theorem weilTameCoordinate_self : weilTameCoordinate hℓ T hΦ Φ = 0 := by
  simpa using weilTameCoordinate_zpow hℓ T hΦ 1

/-- **The cocycle relation**: `τ_Φ(w w') = τ_Φ(w) + χ(w) τ_Φ(w')` for the cyclotomic
character `χ`. -/
theorem weilTameCoordinate_mul (w w' : WeilGroup K) :
    weilTameCoordinate hℓ T hΦ (w * w') = weilTameCoordinate hℓ T hΦ w +
      (localCyclotomicCharacter ℓ K (weilToAbsolute K w) : ℤ_[ℓ]) *
        weilTameCoordinate hℓ T hΦ w' := by
  obtain ⟨σ, hσ⟩ := exists_eq_inertiaToWeil_mul_zpow hΦ w
  obtain ⟨σ', hσ'⟩ := exists_eq_inertiaToWeil_mul_zpow hΦ w'
  generalize (weilDegree K w).toAdd = m at hσ
  generalize (weilDegree K w').toAdd = n at hσ'
  subst hσ hσ'
  have h : inertiaToWeil K σ * Φ ^ m * (inertiaToWeil K σ' * Φ ^ n) =
      inertiaToWeil K (σ * MulAut.conjNormal (weilToAbsolute K (Φ ^ m)) σ') * Φ ^ (m + n) :=
    injective_weilToAbsolute K <| by
      rw [zpow_add]
      simp only [map_mul, weilToAbsolute_inertiaToWeil, MulAut.conjNormal_apply]
      group
  rw [h, weilTameCoordinate_inertiaToWeil_mul_zpow, weilTameCoordinate_inertiaToWeil_mul_zpow,
    weilTameCoordinate_inertiaToWeil_mul_zpow, map_mul, toAdd_mul,
    toAdd_inertiaTameCoordinate_conjNormal, map_mul (weilToAbsolute K), map_mul,
    weilToAbsolute_inertiaToWeil,
    localCyclotomicCharacter_eq_one_of_mem_inertiaSubgroup ℓ hℓ σ.property, one_mul]

/-- **The tame coordinate is continuous** for the Weil topology. -/
@[fun_prop]
theorem continuous_weilTameCoordinate : Continuous (weilTameCoordinate hℓ T hΦ) := by
  have h : Continuous fun w : WeilGroup K ↦ w * Φ ^ (-(weilDegree K w).toAdd) :=
    continuous_id.mul ((continuous_of_discreteTopology
      (f := fun n : Multiplicative ℤ ↦ Φ ^ (-n.toAdd))).comp (continuous_weilDegree K))
  exact continuous_toAdd.comp <| (inertiaTameCoordinate K hℓ T).continuous.comp <|
    ((continuous_weilToAbsolute K).comp h).subtype_mk _

/-- Each open subgroup of the Weil group has an element of inertia at which the tame coordinate is
not zero. -/
theorem exists_weilTameCoordinate_ne_zero {U : Subgroup (WeilGroup K)}
    (hU : IsOpen (U : Set (WeilGroup K))) :
    ∃ w ∈ U, weilDegree K w = 1 ∧ weilTameCoordinate hℓ T hΦ w ≠ 0 := by
  obtain ⟨σ, hσ, h⟩ := exists_toAdd_inertiaTameCoordinate_ne_zero hℓ T
    (J := U.comap (inertiaToWeil K)) (hU.preimage (isOpenEmbedding_inertiaToWeil K).continuous)
  exact ⟨inertiaToWeil K σ, hσ, weilDegree_inertiaToWeil σ, by simpa using h⟩

/-- Two isomorphisms `T, T' : ℤ_ℓ(1) ≃ ℤ_ℓ` give tame coordinates that differ by the factor
`T' (T⁻¹ 1)`. -/
theorem weilTameCoordinate_eq_mul
    (T' : PadicTateTwist ℓ (AlgebraicClosure K) ≃ₗ[ℤ_[ℓ]] ℤ_[ℓ]) (w : WeilGroup K) :
    weilTameCoordinate hℓ T' hΦ w = T' (T.symm 1) * weilTameCoordinate hℓ T hΦ w :=
  toAdd_inertiaTameCoordinate_eq_mul hℓ T T' _

/-- **The dependence on `Φ`.** The tame coordinates for two elements `Φ` and `Φ'` of degree one
differ by the coboundary `w ↦ (1 - q ^ deg w) c`, with `c = τ_{Φ'}(Φ) / (1 - q)`. -/
theorem coe_weilTameCoordinate_eq_add {Φ' : WeilGroup K} (hΦ' : weilDegree K Φ' = .ofAdd 1)
    (w : WeilGroup K) :
    (weilTameCoordinate hℓ T hΦ' w : ℚ_[ℓ]) = weilTameCoordinate hℓ T hΦ w +
      (1 - (Nat.card 𝓀[K] : ℚ_[ℓ]) ^ (weilDegree K w).toAdd) *
        (weilTameCoordinate hℓ T hΦ' Φ / (1 - Nat.card 𝓀[K])) := by
  have hq : (1 - Nat.card 𝓀[K] : ℚ_[ℓ]) ≠ 0 :=
    sub_ne_zero.2 (by exact_mod_cast (Finite.one_lt_card (α := 𝓀[K])).ne)
  -- `w Φ = σ Φ w` for an element `σ` of inertia.
  obtain ⟨σ, hσ⟩ : w * Φ * (Φ * w)⁻¹ ∈ (inertiaToWeil K).range := by
    rw [range_inertiaToWeil, ← ker_weilDegree, MonoidHom.mem_ker, map_mul, map_inv,
      map_mul, map_mul]
    exact mul_inv_eq_one.2 (mul_comm _ _)
  have hw : w * Φ = inertiaToWeil K σ * (Φ * w) := by rw [hσ, inv_mul_cancel_right]
  have hχ (x : WeilGroup K) := coe_localCyclotomicCharacter_weilToAbsolute hℓ x
  -- Expand `τ(w Φ) = τ(σ Φ w)` by the cocycle relation, for both coordinates.
  have h {Ψ : WeilGroup K} (hΨ : weilDegree K Ψ = .ofAdd 1) :
      (weilTameCoordinate hℓ T hΨ w : ℚ_[ℓ]) +
          (Nat.card 𝓀[K] : ℚ_[ℓ]) ^ (weilDegree K w).toAdd * weilTameCoordinate hℓ T hΨ Φ =
        ((inertiaTameCoordinate K hℓ T σ).toAdd : ℤ_[ℓ]) +
          (weilTameCoordinate hℓ T hΨ Φ + Nat.card 𝓀[K] * weilTameCoordinate hℓ T hΨ w) := by
    have h1 := congrArg (fun x : ℤ_[ℓ] ↦ (x : ℚ_[ℓ]))
      (congrArg (weilTameCoordinate hℓ T hΨ) hw)
    simpa only [weilTameCoordinate_mul, PadicInt.coe_add, PadicInt.coe_mul, hχ, hΦ,
      weilDegree_inertiaToWeil, weilTameCoordinate_inertiaToWeil, toAdd_one, toAdd_ofAdd, zpow_zero,
      zpow_one, one_mul] using h1
  have h1 := h hΦ
  have h2 := h hΦ'
  rw [weilTameCoordinate_self] at h1
  field_simp
  push_cast at h1 h2
  linear_combination h2 - h1

end Coordinate

end TauCeti.ClassFieldTheory
