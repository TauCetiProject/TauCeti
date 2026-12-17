/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.Herbrand.Basic
public import TauCeti.NumberTheory.LocalField.Norm.Basic
import TauCeti.NumberTheory.LocalField.FiniteExtension.GaloisInduction
import TauCeti.NumberTheory.LocalField.Herbrand.UpperQuotient
import TauCeti.NumberTheory.LocalField.Norm.Index
import TauCeti.NumberTheory.LocalField.Norm.Unramified.Basic

/-!
# Integers are norms modulo a power of the maximal ideal

Let `L/K` be a finite Galois extension of nonarchimedean local fields, and suppose that the upper
ramification group `G^u` is the whole Galois group. This file proves that every integer `a` of `K`
is congruent to the norm of an integer of `L`:

`N(α) ≡ a  (mod 𝓂[K] ^ ⌈u⌉₊)`   for some `α ∈ 𝒪[L]`.

If `p` is the residue characteristic, `⌈(p - 1) u / p⌉₊ ≤ ⌈u⌉₊`, so this contains Wintenberger's
approximation statement. Together with his additivity estimate
`TauCeti.norm_add_sub_norm_sub_norm_mem_maximalIdeal_pow_of_upperRamificationGroup_eq_top`, it
says that modulo `𝓂[K] ^ ⌈(p - 1) u / p⌉₊` the norm `𝒪[L] → 𝒪[K]` is additive and surjective.
These are the two properties of the norm maps between truncated rings of integers on which
Wintenberger's construction of the field of norms rests.

The heart of the proof is a statement about units: every unit of `K` is the norm of a unit of `L`
up to `U(K, ⌈u⌉₊)`. In prime degree with `G_t = Gal(L/K)`, the graded norm on the unit filtration
is bijective at every depth `v < t`
(`TauCeti.normGradedMap_bijective_of_lowerRamificationGroup_eq_top`), so this follows by
successive approximation. In general the Galois group is solvable, so `L/K` has
a Galois step `F/K` of prime degree, and both `F/K` and `L/F` inherit `G^u = Gal`. Since
`Gal(F/K)_t = Gal(F/K)` for `t = ⌈u⌉₊`, the integral inverse Herbrand function fixes `t`, so the
norm carries `U(F, t)` into `U(K, t)` and the statements for `F/K` and `L/F` compose. Finally
`L/K` is totally ramified, so writing a nonzero integer as a unit times a power of `N(π)`, for a
uniformizer `π` of `L`, extends the statement from units to integers.

## Main results

* `TauCeti.exists_norm_sub_mem_maximalIdeal_pow_of_upperRamificationGroup_eq_top`: if
  `G^u = Gal(L/K)`, every `a ∈ 𝒪[K]` satisfies `N(α) - a ∈ 𝓂[K] ^ ⌈u⌉₊` for some `α ∈ 𝒪[L]`.

## References

* J.-P. Wintenberger, [*Le corps des normes de certaines extensions infinies de corps locaux;
  applications*](https://www.numdam.org/item/ASENS_1983_4_16_1_59_0/),
  Annales scientifiques de l’École Normale Supérieure 16 (1983), 59–89, Proposition 2.2.1 and
  §2.2.2.
* [J.-P. Serre, *Corps Locaux*][serre1968], Chapter V, §3, Lemma 5 and Proposition 5.
-/

public section

open ValuativeRel IsLocalRing Module TauCeti.LocalFieldsRamification

universe u v

namespace TauCeti

variable {K : Type u} {L : Type v} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L] [Module.Finite K L]
  [IsGalois K L]

/-- In prime degree with `G_t = Gal(L/K)`, every unit of `K` is the norm of a unit of `L` up to
`U(K, t)`: the graded norm is surjective at every depth below `t`. -/
private theorem unitFiltration_zero_le_map_normUnits_sup (hℓ : (finrank K L).Prime) {t : ℕ}
    (hG : lowerRamificationGroup K L t = ⊤) :
    unitFiltration K 0 ≤
      (unitFiltration L 0).map (Algebra.normUnits K) ⊔ unitFiltration K t := by
  set S := (unitFiltration L 0).map (Algebra.normUnits K)
  have hstep (n : ℕ) (hn : n < t) : unitFiltration K n ≤ S ⊔ unitFiltration K (n + 1) := by
    have hbij := normGradedMap_bijective_of_lowerRamificationGroup_eq_top hℓ
      (top_le_iff.1 (hG.ge.trans (lowerRamificationGroup_antitone K L
        (show (n : ℤ) + 1 ≤ t by omega))))
    have hindex : (((unitFiltration L (psiNat K L n)).map (Algebra.normUnits K)) ⊔
        unitFiltration K (n + 1)).relIndex (unitFiltration K n) = 1 := by
      rw [relIndex_normUnits_unitFiltration_sup_eq_index_range_normGradedMap,
        MonoidHom.range_eq_top.2 hbij.2, Subgroup.index_top]
    exact (Subgroup.relIndex_eq_one.1 hindex).trans <|
      sup_le_sup_right (Subgroup.map_mono (unitFiltration_antitone (Nat.zero_le _))) _
  have happrox (n : ℕ) (hn : n ≤ t) : unitFiltration K 0 ≤ S ⊔ unitFiltration K n := by
    induction n with
    | zero => exact le_sup_right
    | succ n ih => exact (ih (by omega)).trans (sup_le le_sup_left (hstep n (by omega)))
  exact happrox t le_rfl

/-- If `G^u = Gal(L/K)` at a positive index `u`, then the lower ramification group `G_t` is the
whole Galois group for `t = ⌈u⌉₊`: the inverse Herbrand function fixes `u`. -/
private theorem lowerRamificationGroup_ceil_eq_top {u : RamificationIndexDomain}
    (hu0 : 0 < (u : ℝ)) (hu : upperRamificationGroup K L u = ⊤) :
    lowerRamificationGroup K L ⌈(u : ℝ)⌉₊ = ⊤ := by
  simpa only [upperRamificationGroup_def,
    inverseHerbrand_eq_self_of_upperRamificationGroup_eq_top K L hu,
    lowerRamificationGroupReal_def, ← Int.natCast_ceil_eq_ceil hu0.le] using hu

variable (K L) in
/-- Every unit of `K` is the norm of a unit of `L` up to `U(K, ⌈u⌉₊)` whenever `G^u = Gal(L/K)`,
as a proposition about the extension `L/K`; the induction on the degree runs through it. -/
private def UnitNormApprox : Prop :=
  ∀ u : RamificationIndexDomain, upperRamificationGroup K L u = ⊤ →
    unitFiltration K 0 ≤
      (unitFiltration L 0).map (Algebra.normUnits K) ⊔ unitFiltration K ⌈(u : ℝ)⌉₊

/-- The induction step: if the unit approximation holds for `L` over every local field over which
`L` has smaller degree than over `K`, it holds for `L/K`. A trivial Galois group makes `L/K`
unramified, where every unit is a norm. Otherwise a normal subgroup of prime index gives a tower
`L/F/K` with `F/K` Galois of prime degree; the norm carries `U(F, t)` into `U(K, t)` for
`t = ⌈u⌉₊`, because `Gal(F/K)_t = Gal(F/K)` makes `ψℕ_{F/K}(t) = t`. -/
private theorem unitNormApprox_of_forall_finrank_lt
    (ih : ∀ (F : Type v) [Field F] [ValuativeRel F] [TopologicalSpace F]
      [IsNonarchimedeanLocalField F] [Algebra F L] [ValuativeExtension F L] [Module.Finite F L]
      [IsGalois F L], finrank F L < finrank K L → UnitNormApprox F L) :
    UnitNormApprox K L := by
  intro u hu
  by_cases hu0 : (u : ℝ) ≤ 0
  · rw [Nat.ceil_eq_zero.2 hu0]
    exact le_sup_right
  rcases subsingleton_or_nontrivial (L ≃ₐ[K] L) with hG | hG
  · -- A trivial Galois group: `L/K` is unramified, and every unit is a norm.
    have he : ramificationIndex K L = 1 := by
      rw [← natCard_lowerRamificationGroup_zero K L,
        Subgroup.eq_bot_of_subsingleton (lowerRamificationGroup K L 0), Subgroup.card_bot]
    have := (isUnramified_iff_ramificationIndex_eq_one (K := K) (L := L)).2 he
    rw [map_normUnits_unitFiltration K L 0]
    exact le_sup_left
  obtain ⟨F, hGalois, hℓ, hlt⟩ := exists_prime_degree_intermediateField K L
  let _ := finiteIntermediateFieldValuativeRel K L F
  let _ := finiteIntermediateFieldTopology K L F
  have := finiteIntermediateField_isNonarchimedeanLocalField K L F
  have := finiteIntermediateField_valuativeExtension K L F
  have := hGalois
  have := IsGalois.tower_top_of_isGalois K F L
  have hF := upperRamificationGroup_eq_top_tower_bot K F L hu
  set t := ⌈(u : ℝ)⌉₊
  have hFt := lowerRamificationGroup_ceil_eq_top (not_le.1 hu0) hF
  have hF0 : lowerRamificationGroup K F 0 = ⊤ :=
    top_le_iff.1 (hFt.ge.trans (lowerRamificationGroup_antitone K F (Int.natCast_nonneg t)))
  have hψ : psiNat K F t = t := (psiNat_eq_self_iff K F).2 (hFt.trans hF0.symm)
  have hNt : (unitFiltration F t).map (Algebra.normUnits K) ≤ unitFiltration K t := by
    simpa only [hψ] using map_normUnits_unitFiltration_psiNat_le K F t
  have hnorm : (Algebra.normUnits K : Fˣ →* Kˣ).comp (Algebra.normUnits F : Lˣ →* Fˣ) =
      Algebra.normUnits K :=
    MonoidHom.ext fun y ↦ Units.ext (by simp [Algebra.norm_norm])
  calc unitFiltration K 0
      ≤ (unitFiltration F 0).map (Algebra.normUnits K) ⊔ unitFiltration K t :=
        unitFiltration_zero_le_map_normUnits_sup hℓ hFt
    _ ≤ ((unitFiltration L 0).map (Algebra.normUnits F) ⊔ unitFiltration F t).map
          (Algebra.normUnits K) ⊔ unitFiltration K t :=
        sup_le_sup_right (Subgroup.map_mono
          (ih F hlt u (upperRamificationGroup_eq_top_tower_top K F L hu))) _
    _ ≤ (unitFiltration L 0).map (Algebra.normUnits K) ⊔ unitFiltration K t := by
        rw [Subgroup.map_sup, Subgroup.map_map, hnorm]
        exact sup_le (sup_le le_sup_left (hNt.trans le_sup_right)) le_sup_right

/-- The unit approximation for every finite Galois extension `L/F` with `F` in the universe of `L`
and `[L : F] ≤ d`, by induction on `d`. -/
private theorem unitNormApprox_of_finrank_le (d : ℕ) :
    ∀ (F : Type v) [Field F] [ValuativeRel F] [TopologicalSpace F]
      [IsNonarchimedeanLocalField F] [Algebra F L] [ValuativeExtension F L] [Module.Finite F L]
      [IsGalois F L], finrank F L ≤ d → UnitNormApprox F L :=
  finiteGaloisLocalField_induction_finrank_le L
    (fun F _ _ _ _ _ _ _ _ ↦ UnitNormApprox F L)
    (fun F _ _ _ _ _ _ _ _ ↦ unitNormApprox_of_forall_finrank_lt (K := F)) d

/-- **Every integer is a norm, to high order.** Let `L/K` be a finite Galois extension of
nonarchimedean local fields. If the upper ramification group `G^u` is the whole Galois group,
then every integer `a` of `K` is congruent to the norm of an integer of `L` modulo
`𝓂[K] ^ ⌈u⌉₊`. Since `⌈(p - 1) * u / p⌉₊ ≤ ⌈u⌉₊`, this contains Wintenberger (1983),
Proposition 2.2.1 (ii), in the Galois case. -/
theorem exists_norm_sub_mem_maximalIdeal_pow_of_upperRamificationGroup_eq_top
    {u : RamificationIndexDomain} (hu : upperRamificationGroup K L u = ⊤) (a : 𝒪[K]) :
    ∃ α : 𝒪[L], Algebra.norm 𝒪[K] α - a ∈ 𝓂[K] ^ ⌈(u : ℝ)⌉₊ := by
  by_cases hu0 : (u : ℝ) ≤ 0
  · refine ⟨1, ?_⟩
    rw [Nat.ceil_eq_zero.2 hu0, pow_zero, Ideal.one_eq_top]
    exact Submodule.mem_top
  set t := ⌈(u : ℝ)⌉₊
  have htot := isTotallyRamified_of_lowerRamificationGroup_eq_top (Int.natCast_nonneg t)
    (lowerRamificationGroup_ceil_eq_top (not_le.1 hu0) hu)
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[L]
  have hϖ := htot.irreducible_norm hπ
  rcases eq_or_ne a 0 with rfl | ha
  · refine ⟨π ^ t, ?_⟩
    rw [sub_zero, map_pow]
    exact Ideal.pow_mem_pow ((mem_maximalIdeal _).2 hϖ.not_isUnit) t
  -- Write `a = w N(π) ^ k` with `w` a unit, and `w = N(y) z` with `y` a unit and `z ∈ U(K, t)`.
  obtain ⟨k, w, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha hϖ
  have hw : Units.map (Subring.subtype 𝒪[K]).toMonoidHom w ∈ unitFiltration K 0 :=
    mem_unitFiltration_iff_exists.2 ⟨w, by simp, rfl⟩
  obtain ⟨_, ⟨y, hy, rfl⟩, z, hz, hyz⟩ := Subgroup.mem_sup.1 <| unitNormApprox_of_forall_finrank_lt
    (fun F _ _ _ _ _ _ _ _ _ ↦ unitNormApprox_of_finrank_le _ F le_rfl) u hu hw
  obtain ⟨y', -, hy'⟩ := mem_unitFiltration_iff_exists.1 hy
  obtain ⟨z', hz', hz'z⟩ := mem_unitFiltration_iff_exists.1 hz
  have hwyz : (w : 𝒪[K]) = Algebra.norm 𝒪[K] (y' : 𝒪[L]) * z' := by
    apply Subtype.ext
    have h := congrArg (fun x : Kˣ ↦ (x : K)) hyz
    simp only [Units.val_mul, Algebra.coe_normUnits, Units.coe_map] at h
    rw [Subring.coe_mul, coe_norm_integerRing, hy', hz'z, h]
    rfl
  refine ⟨y' * π ^ k, ?_⟩
  rw [map_mul, map_pow, hwyz]
  have heq : Algebra.norm 𝒪[K] (y' : 𝒪[L]) * Algebra.norm 𝒪[K] π ^ k -
      Algebra.norm 𝒪[K] (y' : 𝒪[L]) * z' * Algebra.norm 𝒪[K] π ^ k =
      -(Algebra.norm 𝒪[K] (y' : 𝒪[L]) * Algebra.norm 𝒪[K] π ^ k) * ((z' : 𝒪[K]) - 1) := by
    ring
  rw [heq]
  exact Ideal.mul_mem_left _ _ hz'

end TauCeti
