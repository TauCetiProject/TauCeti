/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Fuchsian.Compactification.Degree
public import TauCeti.Analysis.Complex.Fuchsian.Cusp.Regular
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Fuchsian
import TauCeti.Analysis.Complex.Fuchsian.Cusp.Tower
import TauCeti.Analysis.Complex.Fuchsian.LevelOne.Cusp
import TauCeti.Analysis.Complex.ModularForms.CongruenceSubgroups.Degree
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic

/-!
# The cusps of `Γ(N)`

Every cusp of `Γ(N)` has width `N`, and the number `ε∞` of cusps of `Γ(N)` satisfies
`2 N ε∞ = |SL(2, ℤ / N)|` for `N ≥ 3`, while `Γ(1)` has one cusp, `Γ(2)` has three and `Γ(3)` has
four. Every cusp of `Γ(N)` is regular, so in odd weight all of them count in `c_reg`. These are
the cusp counts of the dimension formulas for `Γ(N)`. Cusps are counted as the cusp orbits of the
effective image of `Γ(N)` in `PSL(2, ℝ)`, the boundary orbits adjoined to its analytic quotient
`X(N)`.

The width of a cusp is the local multiplicity of the map `X(N) → X(1)` there. For `N > 0` the cusp
`∞` has width `N`: the normalized cusp datum `TauCeti.cuspDatumInftyGamma` of the image of `Γ(N)`
has width `N`, and the level-one datum has width `1`. Since `Γ(N)` is normal in `SL(2, ℤ)`, its
image is normal in the level-one group, and all cusps of `X(N)` lie over the single cusp of `X(1)`,
so every cusp has the width of `∞`
(`localMultiplicity_compactifiedQuotientMap_ofCusp_eq_of_cuspOrbitMap_eq`).
The widths add up to the degree `[SL(2, ℤ) : ±Γ(N)]`
(`Subgroup.finsum_localMultiplicity_compactifiedQuotientMap_map_sl2zToPSL2R_ofCusp`), so `N ε∞`
is that index, which is half of `|SL(2, ℤ / N)|` exactly when `-I ∉ Γ(N)`, that is, for `N ≥ 3`.

At level `0` the group `Γ(0)` is trivial, so it has no cusps, and `±Γ(0)` has index `0` in
`SL(2, ℤ)`: the statements hold there too.

## Main results

* `TauCeti.localMultiplicity_compactifiedQuotientMap_Gamma_ofCusp`: every cusp of `X(N)` has local
  multiplicity `N` over `X(1)`.
* `TauCeti.mul_card_cuspOrbit_Gamma`: `N ε∞ = [SL(2, ℤ) : ±Γ(N)]`.
* `TauCeti.two_mul_mul_card_cuspOrbit_Gamma`: `2 N ε∞ = |SL(2, ℤ / N)|` for `N ≥ 3`.
* `TauCeti.card_cuspOrbit_Gamma_one`, `TauCeti.card_cuspOrbit_Gamma_two`,
  `TauCeti.card_cuspOrbit_Gamma_three`: `Γ(1)` has one cusp, `Γ(2)` has three and `Γ(3)` has four.
* `TauCeti.isRegular_cuspOrbit_Gamma`: every cusp of `Γ(N)` is regular for the image of `Γ(N)` in
  `SL(2, ℝ)`, so `c_reg = ε∞` and `c_irr = 0` (`TauCeti.card_isRegular_cuspOrbit_Gamma` and
  `TauCeti.card_not_isRegular_cuspOrbit_Gamma`).

## References

* F. Diamond and J. Shurman, *A First Course in Modular Forms*, §§3.8–3.9.
-/

public section

open MulAction OnePoint Subgroup Subgroup.CompactifiedQuotient CongruenceSubgroup
open TauCeti.RiemannSurface
open scoped MatrixGroups

namespace TauCeti

variable (N : ℕ)

/-- `Γ(0)` is trivial, so its image has no cusps: a cusp needs a parabolic element. -/
instance isEmpty_cuspOrbit_map_Gamma_zero : IsEmpty ((Gamma 0).map sl2zToPSL2R).CuspOrbit := by
  refine ⟨fun C ↦ ?_⟩
  obtain ⟨c, -⟩ := cuspOrbitMk_surjective C
  obtain ⟨g, hg, -⟩ :=
    isCuspPoint_iff_exists_parabolicFixedPoint_eq.mp (mem_cuspPoints.mp c.property)
  obtain ⟨γ, hγ, hγg⟩ := Subgroup.mem_map.mp g.property
  rw [Gamma_zero_bot, Subgroup.mem_bot] at hγ
  rw [← hγg, hγ, map_one] at hg
  exact Matrix.ProjectiveSpecialLinearGroup.not_isParabolic_one hg

/-- **Every cusp of `X(N)` has local multiplicity `N` over `X(1)`**, that is, every cusp of `Γ(N)`
has width `N`. All cusps of `X(N)` lie over the single cusp of `X(1)` and the image of `Γ(N)` is
normal in the level-one group, so they all have the multiplicity of the cusp `∞`, which is the
width `N` of `TauCeti.cuspDatumInftyGamma`. -/
@[simp]
theorem localMultiplicity_compactifiedQuotientMap_Gamma_ofCusp
    (C : ((Gamma N).map sl2zToPSL2R).CuspOrbit) :
    localMultiplicity
      (compactifiedQuotientMap (Gamma N).map_sl2zToPSL2R_le_range_psl2zToPSL2R) (ofCusp C) = N := by
  rcases eq_or_ne N 0 with rfl | hN
  · exact isEmptyElim C
  have : NeZero N := ⟨hN⟩
  have h := (Gamma N).map_sl2zToPSL2R_le_range_psl2zToPSL2R
  have hσ : (cuspDatumInftyGamma N).scaling = ModularGroup.cuspDatumInfty.scaling := by
    rw [cuspDatumInftyGamma_scaling, ModularGroup.cuspDatumInfty_scaling]
  have hw := Subgroup.CuspDatum.width_eq_widthIndex_mul h (cuspDatumInftyGamma N)
    ModularGroup.cuspDatumInfty hσ
  rw [cuspDatumInftyGamma_width, ModularGroup.cuspDatumInfty_width, mul_one] at hw
  rw [localMultiplicity_compactifiedQuotientMap_ofCusp_eq_of_cuspOrbitMap_eq h
      (Subsingleton.elim _ (cuspOrbitMap h (cuspDatumInftyGamma N).cuspOrbit)),
    localMultiplicity_compactifiedQuotientMap_ofCusp_eq_widthIndex h _ _ hσ]
  exact_mod_cast hw.symm

/-- **The cusp count of `Γ(N)` times its width is the index of `±Γ(N)`**: the widths of the cusps
of `X(N)` are all `N` and add up to `[SL(2, ℤ) : ±Γ(N)]`. At level `0` both sides are `0`. -/
theorem mul_card_cuspOrbit_Gamma :
    N * Nat.card ((Gamma N).map sl2zToPSL2R).CuspOrbit = (Gamma N).withCenter.index := by
  rcases eq_or_ne N 0 with rfl | hN
  · rw [zero_mul, ← Subgroup.relIndex_mul_index (withCenter_le_Gamma0 (Gamma_le_Gamma0 0)),
      Gamma0_zero_index, mul_zero]
  have : NeZero N := ⟨hN⟩
  have := Fintype.ofFinite ((Gamma N).map sl2zToPSL2R).CuspOrbit
  rw [← Subgroup.finsum_localMultiplicity_compactifiedQuotientMap_map_sl2zToPSL2R_ofCusp,
    finsum_eq_sum_of_fintype]
  simp only [localMultiplicity_compactifiedQuotientMap_Gamma_ofCusp, Finset.sum_const,
    Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card, mul_comm]

/-- **The count `ε∞(Γ(N))` for `N ≥ 3`**: `2 N ε∞ = |SL(2, ℤ / N)|`, as `-I ∉ Γ(N)`. -/
theorem two_mul_mul_card_cuspOrbit_Gamma {N : ℕ} (hN : 3 ≤ N) :
    2 * N * Nat.card ((Gamma N).map sl2zToPSL2R).CuspOrbit = Nat.card SL(2, ZMod N) := by
  have hneg : (-1 : SL(2, ℤ)) ∉ Gamma N := fun h ↦ by
    have := Nat.le_of_dvd two_pos (neg_one_mem_Gamma_iff.mp h)
    omega
  rw [mul_assoc, mul_card_cuspOrbit_Gamma, ← index_Gamma,
    Matrix.SpecialLinearGroup.index_eq_two_mul_index_withCenter_of_neg_one_notMem hneg]

/-- **`Γ(1)` has one cusp**, as `Γ(1) = SL(2, ℤ)`. -/
@[simp]
theorem card_cuspOrbit_Gamma_one : Nat.card ((Gamma 1).map sl2zToPSL2R).CuspOrbit = 1 := by
  simpa [Gamma_one_top, Subgroup.withCenter_def] using mul_card_cuspOrbit_Gamma 1

/-- **`Γ(2)` has three cusps**: there `-I ∈ Γ(2)`, so `2 ε∞ = |SL(2, ℤ / 2)| = 6`. -/
@[simp]
theorem card_cuspOrbit_Gamma_two : Nat.card ((Gamma 2).map sl2zToPSL2R).CuspOrbit = 3 := by
  have h := mul_card_cuspOrbit_Gamma 2
  rw [Subgroup.withCenter_eq_self_iff.mpr (Matrix.SpecialLinearGroup.center_le_iff_neg_one_mem.mpr
    (neg_one_mem_Gamma_iff.mpr dvd_rfl)), index_Gamma_two] at h
  omega

/-- **`Γ(3)` has four cusps**: `-I ∉ Γ(3)`, so `6 ε∞ = |SL(2, ℤ / 3)| = 24`. -/
@[simp]
theorem card_cuspOrbit_Gamma_three : Nat.card ((Gamma 3).map sl2zToPSL2R).CuspOrbit = 4 := by
  have h := two_mul_mul_card_cuspOrbit_Gamma (N := 3) le_rfl
  rw [← index_Gamma, index_Gamma_three] at h
  omega

variable {N} in
/-- **Every cusp of `Γ(N)` is regular**, for the image of `Γ(N)` in `SL(2, ℝ)`. For `N ∣ 2` that
image contains `-1`. Otherwise the trace of an element of `Γ(N)` is `2` modulo `N ^ 2`
(`CongruenceSubgroup.sq_dvd_two_sub_trace_of_mem_Gamma`), so it is never `-2`. -/
@[simp]
theorem isRegular_cuspOrbit_Gamma (C : ((Gamma N).map sl2zToPSL2R).CuspOrbit) :
    C.IsRegular ((Gamma N).map (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ))) := by
  by_cases h2 : N ∣ 2
  · refine Subgroup.CuspOrbit.isRegular_of_neg_one_mem (Gamma N).map_mk'_map_specialLinearGroupMap
      (Subgroup.mem_map.mpr ⟨-1, neg_one_mem_Gamma_iff.mpr h2, ?_⟩) C
    exact Matrix.SpecialLinearGroup.map_neg_one _
  refine Subgroup.CuspOrbit.isRegular_of_forall_trace_ne_neg_two
    (Gamma N).map_mk'_map_specialLinearGroupMap (fun g hg htr ↦ h2 ?_) C
  obtain ⟨γ, hγ, rfl⟩ := Subgroup.mem_map.mp hg
  have htr' : (γ : Matrix (Fin 2) (Fin 2) ℤ).trace = -2 := by
    simp only [Matrix.trace_fin_two, Matrix.SpecialLinearGroup.map_apply_coe, Matrix.map_apply,
      eq_intCast] at htr ⊢
    exact_mod_cast htr
  have h4 := sq_dvd_two_sub_trace_of_mem_Gamma hγ
  rw [htr', sub_neg_eq_add, ← two_mul, ← sq] at h4
  exact Int.natCast_dvd_natCast.mp ((Int.pow_dvd_pow_iff two_ne_zero).mp h4)

/-- **All cusps of `Γ(N)` are regular**: `c_reg = ε∞`. -/
theorem card_isRegular_cuspOrbit_Gamma :
    Nat.card {C : ((Gamma N).map sl2zToPSL2R).CuspOrbit //
        C.IsRegular ((Gamma N).map (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)))} =
      Nat.card ((Gamma N).map sl2zToPSL2R).CuspOrbit :=
  Nat.card_congr (Equiv.subtypeUnivEquiv isRegular_cuspOrbit_Gamma)

/-- **`Γ(N)` has no irregular cusp**: `c_irr = 0`. -/
theorem card_not_isRegular_cuspOrbit_Gamma :
    Nat.card {C : ((Gamma N).map sl2zToPSL2R).CuspOrbit //
      ¬C.IsRegular ((Gamma N).map (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)))} = 0 :=
  Nat.card_eq_zero.mpr (.inl ⟨fun C ↦ C.property (isRegular_cuspOrbit_Gamma C.val)⟩)

end TauCeti
