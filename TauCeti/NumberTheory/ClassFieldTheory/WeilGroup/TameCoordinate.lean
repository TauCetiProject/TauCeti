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
* `TauCeti.ClassFieldTheory.exists_isUnit_algebraMap_weilTameCoordinate`: in a commutative
  `ℚ_ℓ`-algebra, its image takes a unit value at such elements.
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

/-! ### The cyclotomic character -/

/-- **The cyclotomic character on the Weil group**: `χ(w) = q ^ deg w` in `ℚ_ℓ`, for `ℓ` different
from the residue characteristic. -/
theorem coe_localCyclotomicCharacter_weilToAbsolute (hℓ : ℓ.Coprime (ringChar 𝓀[K]))
    (w : WeilGroup K) :
    ((localCyclotomicCharacter ℓ K (weilToAbsolute K w) : ℤ_[ℓ]) : ℚ_[ℓ]) =
      (Nat.card 𝓀[K] : ℚ_[ℓ]) ^ (weilDegree K w).toAdd := by
  obtain ⟨Φ, hΦ⟩ := exists_isArithFrobeniusLift_weilToAbsolute K
  obtain ⟨σ, hσ⟩ := exists_eq_inertiaToWeil_mul_zpow (weilDegree_eq_ofAdd_one_iff.2 hΦ) w
  -- The left side is a homomorphism `f : W_K → ℚ_ℓ`, trivial on inertia and equal to `q` at `Φ`.
  let f : WeilGroup K →* ℚ_[ℓ] := (PadicInt.Coe.ringHom (p := ℓ) : ℤ_[ℓ] →* ℚ_[ℓ]).comp <|
    (Units.coeHom ℤ_[ℓ]).comp <|
      (localCyclotomicCharacter ℓ K : _ →* ℤ_[ℓ]ˣ).comp (weilToAbsolute K)
  have hf (x : WeilGroup K) :
      f x = ((localCyclotomicCharacter ℓ K (weilToAbsolute K x) : ℤ_[ℓ]) : ℚ_[ℓ]) := rfl
  have hfσ : f (inertiaToWeil K σ) = 1 := by
    simp [hf, localCyclotomicCharacter_eq_one_of_mem_inertiaSubgroup ℓ hℓ σ.property]
  have hfΦ : f Φ = Nat.card 𝓀[K] := by
    rw [hf, hΦ.coe_localCyclotomicCharacter ℓ hℓ, PadicInt.coe_natCast]
  calc _ = f (inertiaToWeil K σ * Φ ^ (weilDegree K w).toAdd) := by rw [← hσ, hf]
    _ = _ := by simp only [map_mul, map_zpow, hfσ, hfΦ, one_mul]

/-! ### The tame coordinate -/

section Coordinate

variable (hℓ : ℓ.Coprime (ringChar 𝓀[K]))
  (T : PadicTateTwist ℓ (AlgebraicClosure K) ≃ₗ[ℤ_[ℓ]] ℤ_[ℓ])
  {Φ : WeilGroup K} (hΦ : weilDegree K Φ = .ofAdd 1)

/-- **The tame coordinate of the Weil group** for an element `Φ` of degree one: the function
`τ_Φ(w) = t(w Φ^(-deg w))`, where `t : I_K → ℤ_ℓ` is the tame coordinate of inertia. -/
def weilTameCoordinate (w : WeilGroup K) : ℤ_[ℓ] :=
  (inertiaTameCoordinate K hℓ T 
    ⟨_, weilToAbsolute_mul_zpow_mem_inertiaSubgroup hΦ w⟩).toAdd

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

/-- The tame coordinate vanishes on the natural powers of `Φ`. -/
@[simp]
theorem weilTameCoordinate_pow (n : ℕ) : weilTameCoordinate hℓ T hΦ (Φ ^ n) = 0 := by
  simpa using weilTameCoordinate_zpow hℓ T hΦ n

/-- The tame coordinate vanishes at `Φ`. -/
@[simp]
theorem weilTameCoordinate_self : weilTameCoordinate hℓ T hΦ Φ = 0 := by
  simpa using weilTameCoordinate_zpow hℓ T hΦ 1

/-- The tame coordinate vanishes at `Φ⁻¹`. -/
@[simp]
theorem weilTameCoordinate_inv_self : weilTameCoordinate hℓ T hΦ Φ⁻¹ = 0 := by
  simpa using weilTameCoordinate_zpow hℓ T hΦ (-1)

/-- The tame coordinate vanishes at the identity. -/
@[simp]
theorem weilTameCoordinate_one : weilTameCoordinate hℓ T hΦ 1 = 0 := by
  simpa using weilTameCoordinate_zpow hℓ T hΦ 0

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
  have hσ : localCyclotomicCharacter ℓ K σ = 1 :=
    localCyclotomicCharacter_eq_one_of_mem_inertiaSubgroup ℓ hℓ σ.property
  rw [h]
  simp only [weilTameCoordinate_inertiaToWeil_mul_zpow]
  simp only [map_mul, toAdd_mul, toAdd_inertiaTameCoordinate_conjNormal,
    weilToAbsolute_inertiaToWeil, hσ, one_mul]

/-- **The tame coordinate is continuous** for the Weil topology. -/
@[fun_prop]
theorem continuous_weilTameCoordinate : Continuous (weilTameCoordinate hℓ T hΦ) := by
  have h : Continuous fun w : WeilGroup K ↦ w * Φ ^ (-(weilDegree K w).toAdd) :=
    continuous_id.mul ((continuous_of_discreteTopology
      (f := fun n : Multiplicative ℤ ↦ Φ ^ (-n.toAdd))).comp (continuous_weilDegree K))
  unfold weilTameCoordinate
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
    weilTameCoordinate hℓ T' hΦ w = T' (T.symm 1) * weilTameCoordinate hℓ T hΦ w := by
  rw [weilTameCoordinate, weilTameCoordinate, toAdd_inertiaTameCoordinate_eq_mul hℓ T T']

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

/-! ### The tame coordinate with values in a coefficient ring -/

/-- The cocycle relation for the tame coordinate with values in an extension `E` of `ℚ_ℓ`. -/
theorem algebraMap_weilTameCoordinate_mul (E : Type*) [Field E] [Algebra ℚ_[ℓ] E]
    (w w' : WeilGroup K) :
    algebraMap ℚ_[ℓ] E (weilTameCoordinate hℓ T hΦ (w * w')) =
      algebraMap ℚ_[ℓ] E (weilTameCoordinate hℓ T hΦ w) +
        (Nat.card 𝓀[K] : E) ^ (weilDegree K w).toAdd *
          algebraMap ℚ_[ℓ] E (weilTameCoordinate hℓ T hΦ w') := by
  simp only [weilTameCoordinate_mul, PadicInt.coe_add, PadicInt.coe_mul,
    coe_localCyclotomicCharacter_weilToAbsolute hℓ, map_add, map_mul, map_zpow₀, map_natCast]

/-- Each open subgroup of the Weil group has an element of inertia at which the tame coordinate with
values in a commutative `ℚ_ℓ`-algebra `E` is a unit. -/
theorem exists_isUnit_algebraMap_weilTameCoordinate (E : Type*) [CommRing E] [Algebra ℚ_[ℓ] E]
    (U : Subgroup (WeilGroup K)) (hU : IsOpen (U : Set (WeilGroup K))) :
    ∃ w ∈ U, weilDegree K w = 1 ∧
      IsUnit (algebraMap ℚ_[ℓ] E (weilTameCoordinate hℓ T hΦ w)) := by
  obtain ⟨w, hw, hdeg, h⟩ := exists_weilTameCoordinate_ne_zero hℓ T hΦ hU
  exact ⟨w, hw, hdeg, (IsUnit.mk0 _ (PadicInt.coe_ne_zero.2 h)).map (algebraMap ℚ_[ℓ] E)⟩

/-- Each open subgroup of the Weil group has an element of inertia at which the tame coordinate with
values in a nonzero commutative `ℚ_ℓ`-algebra `E` is not zero. -/
theorem exists_algebraMap_weilTameCoordinate_ne_zero (E : Type*) [CommRing E] [Nontrivial E]
    [Algebra ℚ_[ℓ] E] (U : Subgroup (WeilGroup K)) (hU : IsOpen (U : Set (WeilGroup K))) :
    ∃ w ∈ U, weilDegree K w = 1 ∧ algebraMap ℚ_[ℓ] E (weilTameCoordinate hℓ T hΦ w) ≠ 0 :=
  (exists_isUnit_algebraMap_weilTameCoordinate hℓ T hΦ E U hU).imp
    fun _ h ↦ ⟨h.1, h.2.1, h.2.2.ne_zero⟩

end Coordinate

end TauCeti.ClassFieldTheory
