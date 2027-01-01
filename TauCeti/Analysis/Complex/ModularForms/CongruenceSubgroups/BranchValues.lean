/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.Branch.Values
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic
public import TauCeti.NumberTheory.ModularForms.LevelOne.FunctionField
import TauCeti.Analysis.Complex.Fuchsian.Compactification.Cusp.LocalMultiplicity
import TauCeti.Analysis.Complex.Fuchsian.Compactification.Elliptic.LocalMultiplicity
import TauCeti.Analysis.Complex.Fuchsian.Elliptic.Finite
import TauCeti.Analysis.Complex.ModularForms.CongruenceSubgroups.Degree

/-!
# Branch values of the modular invariant

For a finite-index subgroup of Γ₀(N) with N > 1, the map
to the j-line branches exactly over 0, 1728 and infinity. In particular, on X₁(N)
for N > 1 every other fibre has as many distinct points as the projective index.
These are the fibres on which to separate points by modular functions when computing
the degree of the function field over ℂ(j).

The finite fibres use the stabilizer formula for the quotient map and the
level-one identification `TauCeti.ModularGroup.jBiholomorph`. At infinity, if all
cusps were unramified then the translations fixing infinity and zero would generate
the full modular group inside the projective image.

See Diamond and Shurman, *A First Course in Modular Forms*, §§2.4 and 3.1.
-/

public section

open TauCeti TauCeti.RiemannSurface TauCeti.ModularGroup TauCeti.ModularForm
open CongruenceSubgroup MulAction OnePoint UpperHalfPlane ModularGroup Subgroup.CompactifiedQuotient
open UpperHalfPlane (I)
open scoped MatrixGroups

namespace Subgroup

variable (H : Subgroup SL(2, ℤ)) [H.FiniteIndex]

/-- Passing from X(1) to the j-line preserves every ramification index. -/
theorem localMultiplicity_compactifiedModularJMap
    (x : (H.map sl2zToPSL2R).CompactifiedQuotient) :
    localMultiplicity H.compactifiedModularJMap x =
      localMultiplicity (compactifiedQuotientMap H.map_sl2zToPSL2R_le_range_psl2zToPSL2R) x := by
  rw [compactifiedModularJMap, localMultiplicity_comp, coe_jFiniteHolomorphicMap,
    ← coe_jBiholomorph, jBiholomorph.localMultiplicity_eq_one (by simp), one_mul,
    Fuchsian.coe_compactifiedQuotientFiniteHolomorphicMap]

/-- Infinity is a branch value of the modular invariant precisely for a proper
projective subgroup. -/
theorem infty_mem_branchValues_compactifiedModularJMap_iff :
    ∞ ∈ H.compactifiedModularJMap.branchValues ↔ H.withCenter ≠ ⊤ := by
  constructor
  · rintro h heq
    obtain ⟨x, _, hx⟩ := (FiniteHolomorphicMap.mem_branchValues_iff _ _).mp h
    have hle := localMultiplicity_le_degree H.compactifiedModularJMap x
    rw [compactifiedModularJMap,
      degree_jFiniteHolomorphicMap_comp_compactifiedQuotientFiniteHolomorphicMap,
      degree_compactifiedQuotientMap_map_sl2zToPSL2R, heq, index_top] at hle
    exact hx.not_ge hle
  contrapose
  intro h
  have hT (γ : SL(2, ℤ)) : γ * T * γ⁻¹ ∈ H.withCenter := by
    let c : (H.map sl2zToPSL2R).cuspPoints := ⟨sl2zToPSL2R γ • ∞,
      mem_cuspPoints.mpr (H.isCuspPoint_map_sl2zToPSL2R_smul_infty γ)⟩
    have he := (FiniteHolomorphicMap.notMem_branchValues_iff _ _).mp h
      (ofCusp ((H.map sl2zToPSL2R).cuspOrbitMk c)) (by simp)
    rw [localMultiplicity_compactifiedModularJMap,
      localMultiplicity_compactifiedQuotientMap_ofCusp_cuspOrbitMk, relIndex_eq_one] at he
    rw [withCenter_def, ← sl2zToPSL2R_ker, ← comap_map_eq, mem_comap]
    let g : psl2zToPSL2R.range := ⟨sl2zToPSL2R (γ * T * γ⁻¹), _, psl2zToPSL2R_mk _⟩
    suffices g ∈ stabilizer psl2zToPSL2R.range (c : OnePoint ℝ) from he this
    rw [mem_stabilizer_iff, subgroup_smul_def]
    dsimp only [g, c]
    rw [map_mul, map_mul, map_inv, mul_smul, inv_smul_smul, mul_smul,
      (sl2zToPSL2R_smul_infty_eq_infty_iff T).mpr (by decide)]
  have ht : T ∈ H.withCenter := by simpa using hT 1
  have hs : S⁻¹ = T * (S * T * S⁻¹) * T := by decide
  rw [eq_top_iff, ← SpecialLinearGroup.SL2Z_generators, closure_le,
    Set.insert_subset_iff, Set.singleton_subset_iff]
  refine ⟨inv_mem_iff.mp ?_, ht⟩
  rw [hs]
  exact mul_mem (mul_mem ht (hT S)) ht

/-- The stabilizer order on the source times the multiplicity of the j-map is
the elliptic order on X(1), expressed in terms of the j-value. -/
theorem card_stabilizer_mul_localMultiplicity_compactifiedModularJMap (z : ℍ) :
    Nat.card (stabilizer (H.map sl2zToPSL2R) z) *
      localMultiplicity H.compactifiedModularJMap (ofQuotient (Quotient.mk _ z)) =
        if j z = 0 then 3 else if j z = 1728 then 2 else 1 := by
  rw [localMultiplicity_compactifiedModularJMap,
    localMultiplicity_compactifiedQuotientMap_ofQuotient_eq_ellipticRamificationIndex,
    card_stabilizer_mul_ellipticRamificationIndex, ← localMultiplicity_j]
  split_ifs with h₀ h₁
  · exact (localMultiplicity_j_eq_of_j_eq (h₀.trans j_ρ.symm)).trans localMultiplicity_j_ρ
  · exact (localMultiplicity_j_eq_of_j_eq (h₁.trans j_I.symm)).trans localMultiplicity_j_I
  · exact localMultiplicity_j_eq_one h₀ h₁

/-- Points of a finite j-fibre are precisely the orbits of upper half-plane points
with the prescribed modular invariant. -/
theorem compactifiedModularJMap_eq_coe_iff
    {x : (H.map sl2zToPSL2R).CompactifiedQuotient} {a : ℂ} :
    H.compactifiedModularJMap x = (a : OnePoint ℂ) ↔
      ∃ z : ℍ, x = ofQuotient (Quotient.mk _ z) ∧ j z = a := by
  constructor
  · cases x with
    | ofCusp C => simp
    | ofQuotient p =>
      induction p using Quotient.inductionOn with | h z => ?_
      intro hx
      exact ⟨z, rfl, by simpa [Fuchsian.coe_compactifiedQuotientFiniteHolomorphicMap] using hx⟩
  · rintro ⟨z, rfl, rfl⟩
    simp [Fuchsian.coe_compactifiedQuotientFiniteHolomorphicMap]

/-- A finite value branches exactly when it is an elliptic value with at least
one lift having trivial effective stabilizer. -/
theorem coe_mem_branchValues_compactifiedModularJMap_iff (a : ℂ) :
    (a : OnePoint ℂ) ∈ H.compactifiedModularJMap.branchValues ↔
      (a = 0 ∨ a = 1728) ∧ ∃ z : ℍ, j z = a ∧ stabilizer (H.map sl2zToPSL2R) z = ⊥ := by
  rw [FiniteHolomorphicMap.mem_branchValues_iff]
  constructor
  · rintro ⟨x, hx, hm⟩
    obtain ⟨z, rfl, rfl⟩ := H.compactifiedModularJMap_eq_coe_iff.mp hx
    have he := H.card_stabilizer_mul_localMultiplicity_compactifiedModularJMap z
    refine ⟨?_, z, rfl, card_eq_one.mp ?_⟩
    · by_contra! h
      rw [ite_eq_right h.1, ite_eq_right h.2] at he
      exact hm.ne (Nat.dvd_one.mp (he ▸ dvd_mul_left _ _)).symm
    · split_ifs at he <;> nlinarith
  · rintro ⟨ha, z, rfl, hz⟩
    refine ⟨ofQuotient (Quotient.mk _ z), by
      simp [Fuchsian.coe_compactifiedQuotientFiniteHolomorphicMap], ?_⟩
    have he := H.card_stabilizer_mul_localMultiplicity_compactifiedModularJMap z
    rw [hz, card_bot, one_mul] at he
    rw [he]
    split_ifs <;> grind

/-- The number of distinct points above a finite value times its level-one elliptic
order equals the projective index exactly when every lift has trivial effective
stabilizer. This holds over every finite value on X₁(N) for N ≥ 4. -/
theorem ncard_fiber_compactifiedModularJMap_mul_eq_iff (a : ℂ) :
    (H.compactifiedModularJMap ⁻¹' {(a : OnePoint ℂ)}).ncard *
      (if a = 0 then 3 else if a = 1728 then 2 else 1) = H.withCenter.index ↔
      ∀ z : ℍ, j z = a → stabilizer (H.map sl2zToPSL2R) z = ⊥ := by
  let F := H.compactifiedModularJMap.finite_fiber (a : OnePoint ℂ)
  have hmem (x) : x ∈ F.toFinset ↔
      ∃ z : ℍ, x = ofQuotient (Quotient.mk _ z) ∧ j z = a := by
    rw [F.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff,
      compactifiedModularJMap_eq_coe_iff]
  have hle (x) (hx : x ∈ F.toFinset) : localMultiplicity H.compactifiedModularJMap x ≤
      (if a = 0 then 3 else if a = 1728 then 2 else 1) := by
    obtain ⟨z, rfl, rfl⟩ := (hmem x).mp hx
    rw [← H.card_stabilizer_mul_localMultiplicity_compactifiedModularJMap]
    exact Nat.le_mul_of_pos_left _ (card_stabilizer_pos _ z)
  rw [← degree_compactifiedQuotientMap_map_sl2zToPSL2R,
    ← degree_jFiniteHolomorphicMap_comp_compactifiedQuotientFiniteHolomorphicMap,
    degree_eq_fiber_sum H.compactifiedModularJMap (a : OnePoint ℂ),
    Set.ncard_eq_toFinset_card _ (H.compactifiedModularJMap.finite_fiber _),
    ← smul_eq_mul, ← Finset.sum_const, eq_comm, Finset.sum_eq_sum_iff_of_le hle]
  constructor
  · intro h z hz
    have he := H.card_stabilizer_mul_localMultiplicity_compactifiedModularJMap z
    rw [hz, ← h _ ((hmem _).mpr ⟨z, rfl, hz⟩)] at he
    exact card_eq_one.mp (mul_right_cancel₀ (localMultiplicity_pos _ _).ne'
      (he.trans (one_mul _).symm))
  · intro h x hx
    obtain ⟨z, rfl, hz⟩ := (hmem x).mp hx
    have he := H.card_stabilizer_mul_localMultiplicity_compactifiedModularJMap z
    rw [h z hz, card_bot, one_mul, hz] at he
    exact he

/-- The j-map for any finite-index subgroup of Γ₀(N) with N > 1 has exactly three
branch values, including X₁(2) and X₁(3) where the action is not free. -/
theorem branchValues_compactifiedModularJMap_of_le_Gamma0 {N : ℕ} (hN : N ≠ 1)
    (hH : H ≤ Gamma0 N) :
    H.compactifiedModularJMap.branchValues =
      {((0 : ℂ) : OnePoint ℂ), ((1728 : ℂ) : OnePoint ℂ), ∞} := by
  classical
  have hS : S ∉ Gamma0 N := by
    rw [Gamma0_mem, show S 1 0 = 1 by decide, Int.cast_one, ZMod.one_eq_zero_iff]
    exact hN
  have hTS : T⁻¹ * S ∉ Gamma0 N := by
    rw [Gamma0_mem, show (T⁻¹ * S) 1 0 = 1 by decide, Int.cast_one, ZMod.one_eq_zero_iff]
    exact hN
  ext y
  induction y using OnePoint.rec with
  | infty =>
    simp only [infty_mem_branchValues_compactifiedModularJMap_iff, Set.mem_insert_iff,
      Set.mem_singleton_iff, or_true, iff_true]
    exact fun heq ↦ hS (withCenter_le_Gamma0 hH (heq.symm ▸ mem_top S))
  | coe a =>
    simp only [coe_mem_branchValues_compactifiedModularJMap_iff, Set.mem_insert_iff,
      Set.mem_singleton_iff, OnePoint.coe_eq_coe, OnePoint.coe_ne_infty, or_false]
    refine and_iff_left_of_imp ?_
    rintro (rfl | rfl)
    · refine ⟨ρ, j_ρ, card_eq_one.mp ?_⟩
      simpa [mt (@hH _) hTS] using H.card_stabilizer_map_smul_ρ 1
    · refine ⟨I, j_I, card_eq_one.mp ?_⟩
      simpa [mt (@hH _) hS] using H.card_stabilizer_map_smul_I 1

end Subgroup
