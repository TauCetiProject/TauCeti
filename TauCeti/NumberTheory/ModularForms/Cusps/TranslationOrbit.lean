/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GroupAction.Period
public import TauCeti.NumberTheory.ModularForms.Cusps.Basic
import Mathlib.Data.ZMod.QuotientGroup
import TauCeti.GroupTheory.QuotientGroup.Basic
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic

/-!
# Cusp translation orbits and their widths

The coset space `𝒮ℒ ⧸ 𝒢.subgroupOf 𝒮ℒ` admits a left action by powers of the integral
translation `TSL` (`T = [1, 1; 0, 1]`). Its orbits are the **cusp translation orbits**
`TauCeti.ModularForm.CuspTranslationOrbit 𝒢`, and their periods are the orbit widths
`TauCeti.ModularForm.cuspTranslationOrbitWidth c`.

## Main declarations

* `TauCeti.ModularForm.TSL`: the image of `ModularGroup.T` in `𝒮ℒ`.
* `TauCeti.ModularForm.CuspTranslationOrbit`: the `⟨TSL⟩`-orbits on `𝒮ℒ ⧸ 𝒢.subgroupOf 𝒮ℒ`.
* `TauCeti.ModularForm.cuspTranslationOrbitWidth`: the period of the `TSL`-action on an orbit,
  characterized at integral representatives by `cuspTranslationOrbitWidth_mk_dvd_iff` and
  `cuspTranslationOrbitWidth_mk_inf`, and at the base coset by `cuspTranslationOrbitWidth_mk_one`.
* `TauCeti.ModularForm.sum_cuspTranslationOrbitWidth` and
  `TauCeti.ModularForm.sum_div_cuspTranslationOrbitWidth`: the widths sum to the index, and
  summing a function weighted by reciprocal width over cosets equals its sum over orbits.
-/

public section

open Function MulAction

open scoped MatrixGroups ModularForm

namespace TauCeti.ModularForm

variable {𝒢 : Subgroup (GL (Fin 2) ℝ)}

/-- The translation `T = [1, 1; 0, 1]`, viewed as an element of `𝒮ℒ`. Its powers generate the
translations of `ℍ` by integers, and left multiplication by them is the action whose orbits on
`𝒮ℒ ⧸ 𝒢 ⊓ 𝒮ℒ` are the cusp translation orbits. -/
def TSL : 𝒮ℒ := (Matrix.SpecialLinearGroup.mapGL ℝ).rangeRestrict ModularGroup.T

/-- The image of `TSL ^ j` in `GL(2, ℝ)` is the image of `T ^ j`. -/
lemma coe_TSL_zpow (j : ℤ) :
    ((TSL ^ j : 𝒮ℒ) : GL (Fin 2) ℝ) = ((ModularGroup.T ^ j : SL(2, ℤ)) : GL (Fin 2) ℝ) := by
  rw [TSL, ← map_zpow, MonoidHom.coe_rangeRestrict,
    ← Matrix.SpecialLinearGroup.coe_GL_eq_mapGL]

/-- The **cusp translation orbits** of `𝒢`: the orbits of left translation by `T` on the coset
space `𝒮ℒ ⧸ 𝒢 ⊓ 𝒮ℒ`. The orbit of the coset of `x` represents the cusp `x⁻¹ ∞` of `𝒢`, indexed
for the full coset space rather than its projective quotient. -/
abbrev CuspTranslationOrbit (𝒢 : Subgroup (GL (Fin 2) ℝ)) : Type :=
  orbitRel.Quotient (Subgroup.zpowers TSL) (𝒮ℒ ⧸ 𝒢.subgroupOf 𝒮ℒ)

/-- To prove a property of cusp translation orbits, it suffices to consider the orbits of
cosets represented by integral matrices. -/
@[elab_as_elim]
theorem CuspTranslationOrbit.induction_on {P : CuspTranslationOrbit 𝒢 → Prop}
    (c : CuspTranslationOrbit 𝒢)
    (h : ∀ γ : SL(2, ℤ), P
      (⟦(QuotientGroup.mk ((Matrix.SpecialLinearGroup.mapGL ℝ).rangeRestrict γ) :
        𝒮ℒ ⧸ 𝒢.subgroupOf 𝒮ℒ)⟧ : CuspTranslationOrbit 𝒢)) : P c := by
  induction c using Quotient.inductionOn with | h q =>
  induction q using Quotient.inductionOn with | h x =>
  obtain ⟨γ, hγ⟩ := x.property
  have hx : x = (Matrix.SpecialLinearGroup.mapGL ℝ).rangeRestrict γ := Subtype.ext hγ.symm
  rw [hx]
  exact h γ

/-- A subgroup of finite relative index has finitely many cusp translation orbits: they are the
orbits of an action on the finite coset space. -/
noncomputable instance fintypeCuspTranslationOrbit [𝒢.IsFiniteRelIndex 𝒮ℒ] :
    Fintype (CuspTranslationOrbit 𝒢) := Fintype.ofFinite _

section Width

/-- The **width** of a cusp translation orbit of `𝒢`: the period of the `T`-action. Under
`[𝒢.IsFiniteRelIndex 𝒮ℒ]`, `minimalPeriod_TSL_dvd_iff` and
`cuspTranslationOrbitWidth_mk` identify it with the least `m > 0` such that
`x⁻¹ T ^ m x ∈ 𝒢` for any representative `x` of the orbit. -/
noncomputable def cuspTranslationOrbitWidth (c : CuspTranslationOrbit 𝒢) : ℕ :=
  minimalPeriod (TSL • ·) c.out

/-- Definitional characterization of `cuspTranslationOrbitWidth` via the chosen representative. -/
lemma cuspTranslationOrbitWidth_def (c : CuspTranslationOrbit 𝒢) :
    cuspTranslationOrbitWidth c = minimalPeriod (TSL • ·) c.out := (rfl)

/-- Every coset in a cusp translation orbit is carried to the chosen representative `out` by some
integer power of `TSL`. -/
lemma exists_zpow_smul_eq_out (q : 𝒮ℒ ⧸ 𝒢.subgroupOf 𝒮ℒ) :
    ∃ j : ℤ, TSL ^ j • q = (⟦q⟧ : CuspTranslationOrbit 𝒢).out := by
  obtain ⟨h, hh⟩ := (orbitRel_apply (G := Subgroup.zpowers TSL)).mp
    (Quotient.eq.mp (Quotient.out_eq (⟦q⟧ : CuspTranslationOrbit 𝒢)))
  obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp h.property
  exact ⟨j, by rw [hj]; exact hh⟩

/-- The width of a cusp translation orbit is the period of the `T`-action at any representative
coset. -/
@[simp] lemma cuspTranslationOrbitWidth_mk (q : 𝒮ℒ ⧸ 𝒢.subgroupOf 𝒮ℒ) :
    cuspTranslationOrbitWidth (⟦q⟧ : CuspTranslationOrbit 𝒢) = minimalPeriod (TSL • ·) q := by
  obtain ⟨j, hj⟩ := exists_zpow_smul_eq_out (𝒢 := 𝒢) q
  rw [cuspTranslationOrbitWidth_def, ← hj, minimalPeriod_zpow_smul]

/-- **What the period of a coset says about the group**: `T ^ n` fixes the coset of `x` exactly
when `x⁻¹ T ^ n x ∈ 𝒢`. Thus the action period is characterized by divisibility of exactly these
exponents. -/
lemma minimalPeriod_TSL_dvd_iff (x : 𝒮ℒ) (n : ℕ) :
    minimalPeriod (TSL • ·) (QuotientGroup.mk x : 𝒮ℒ ⧸ 𝒢.subgroupOf 𝒮ℒ) ∣ n ↔
      ((x⁻¹ * TSL ^ n * x : 𝒮ℒ) : GL (Fin 2) ℝ) ∈ 𝒢 := by
  rw [← MulAction.pow_smul_eq_iff_minimalPeriod_dvd]
  exact (TauCeti.smul_quotientGroup_mk_eq_self_iff (𝒢.subgroupOf 𝒮ℒ) (TSL ^ n) x).trans
    (Subgroup.mem_subgroupOf)

/-- For `Γ ≤ SL(2, ℤ)`, the width of the cusp translation orbit of the coset of `γ` (the cusp
`γ⁻¹ ∞`) divides `m` exactly when `γ⁻¹ T ^ m γ ∈ Γ`. -/
lemma cuspTranslationOrbitWidth_mk_dvd_iff {Γ : Subgroup SL(2, ℤ)} (γ : SL(2, ℤ)) (m : ℕ) :
    cuspTranslationOrbitWidth
        (⟦(QuotientGroup.mk ((Matrix.SpecialLinearGroup.mapGL ℝ).rangeRestrict γ) :
          𝒮ℒ ⧸ (Γ : Subgroup (GL (Fin 2) ℝ)).subgroupOf 𝒮ℒ)⟧ :
            CuspTranslationOrbit (Γ : Subgroup (GL (Fin 2) ℝ))) ∣ m ↔
      γ⁻¹ * ModularGroup.T ^ m * γ ∈ Γ := by
  have hconj : (((((Matrix.SpecialLinearGroup.mapGL ℝ).rangeRestrict γ)⁻¹ * TSL ^ m *
      (Matrix.SpecialLinearGroup.mapGL ℝ).rangeRestrict γ) : 𝒮ℒ) : GL (Fin 2) ℝ) =
        Matrix.SpecialLinearGroup.mapGL ℝ (γ⁻¹ * ModularGroup.T ^ m * γ) := by
    have hT : ((TSL ^ m : 𝒮ℒ) : GL (Fin 2) ℝ) =
        Matrix.SpecialLinearGroup.mapGL ℝ (ModularGroup.T ^ m) := by
      rw [← zpow_natCast, coe_TSL_zpow, zpow_natCast, Matrix.SpecialLinearGroup.coe_GL_eq_mapGL]
    simp only [InvMemClass.coe_inv, Subgroup.coe_mul, MonoidHom.coe_rangeRestrict, map_inv, hT,
      map_mul]
  rw [cuspTranslationOrbitWidth_mk, minimalPeriod_TSL_dvd_iff, hconj,
    Subgroup.mem_map_iff_mem Matrix.SpecialLinearGroup.mapGL_injective]

/-- **Widths of an intersection**: at every coset, the width of the cusp translation orbit for
`𝒢₁ ⊓ 𝒢₂` is the least common multiple of the widths for `𝒢₁` and for `𝒢₂`. -/
lemma cuspTranslationOrbitWidth_mk_inf (𝒢₁ 𝒢₂ : Subgroup (GL (Fin 2) ℝ)) (x : 𝒮ℒ) :
    cuspTranslationOrbitWidth
        (⟦(QuotientGroup.mk x : 𝒮ℒ ⧸ (𝒢₁ ⊓ 𝒢₂).subgroupOf 𝒮ℒ)⟧ : CuspTranslationOrbit (𝒢₁ ⊓ 𝒢₂)) =
      (cuspTranslationOrbitWidth
        (⟦(QuotientGroup.mk x : 𝒮ℒ ⧸ 𝒢₁.subgroupOf 𝒮ℒ)⟧ : CuspTranslationOrbit 𝒢₁)).lcm
      (cuspTranslationOrbitWidth
        (⟦(QuotientGroup.mk x : 𝒮ℒ ⧸ 𝒢₂.subgroupOf 𝒮ℒ)⟧ : CuspTranslationOrbit 𝒢₂)) :=
  Nat.dvd_right_iff_eq.mp fun n ↦ by
    simp only [cuspTranslationOrbitWidth_mk, Nat.lcm_dvd_iff, minimalPeriod_TSL_dvd_iff,
      Subgroup.mem_inf]

instance [𝒢.IsFiniteRelIndex 𝒮ℒ] (c : CuspTranslationOrbit 𝒢) :
    NeZero (cuspTranslationOrbitWidth c) :=
  inferInstanceAs (NeZero (minimalPeriod (TSL • ·) c.out))

/-- Every cusp translation orbit of a finite-index subgroup has positive width. -/
lemma cuspTranslationOrbitWidth_pos [𝒢.IsFiniteRelIndex 𝒮ℒ] (c : CuspTranslationOrbit 𝒢) :
    0 < cuspTranslationOrbitWidth c := Nat.pos_of_neZero _

/-- The orbit of the base coset represents the cusp `∞`, whose width is the integer cusp width. -/
@[simp 1100] lemma cuspTranslationOrbitWidth_mk_one :
    cuspTranslationOrbitWidth
        (⟦(QuotientGroup.mk 1 : 𝒮ℒ ⧸ 𝒢.subgroupOf 𝒮ℒ)⟧ : CuspTranslationOrbit 𝒢) =
      Subgroup.integerCuspWidth 𝒢 := by
  rw [cuspTranslationOrbitWidth_mk]
  refine Nat.dvd_right_iff_eq.mp fun n ↦ ?_
  rw [minimalPeriod_TSL_dvd_iff, inv_one, one_mul, mul_one, TSL, Subgroup.coe_pow,
    MonoidHom.coe_rangeRestrict, ← Matrix.SpecialLinearGroup.coe_GL_eq_mapGL,
    Subgroup.T_pow_mem_iff]

/-- **The widths of the cusp translation orbits sum to the index**
`[SL(2, ℤ) : 𝒢 ⊓ SL(2, ℤ)]`. -/
lemma sum_cuspTranslationOrbitWidth [𝒢.IsFiniteRelIndex 𝒮ℒ] :
    ∑ c : CuspTranslationOrbit 𝒢, cuspTranslationOrbitWidth c =
      Nat.card (𝒮ℒ ⧸ 𝒢.subgroupOf 𝒮ℒ) := by
  simp_rw [cuspTranslationOrbitWidth_def]
  exact ((𝒢.subgroupOf 𝒮ℒ).index_eq_card ▸
    Subgroup.index_eq_sum_minimalPeriod (𝒢.subgroupOf 𝒮ℒ) TSL).symm

/-- **A cusp translation orbit of width `m` contains `m` cosets**, in the form of a sum: weighting
each coset by the reciprocal width of its orbit, a sum over the cosets is the sum over the
orbits. -/
lemma sum_div_cuspTranslationOrbitWidth [𝒢.IsFiniteRelIndex 𝒮ℒ]
    [Fintype (𝒮ℒ ⧸ 𝒢.subgroupOf 𝒮ℒ)] (G : CuspTranslationOrbit 𝒢 → ℚ) :
    ∑ q : 𝒮ℒ ⧸ 𝒢.subgroupOf 𝒮ℒ,
        G ⟦q⟧ / cuspTranslationOrbitWidth (⟦q⟧ : CuspTranslationOrbit 𝒢) =
      ∑ c, G c := by
  rw [← (Subgroup.quotientEquivSigmaZMod (𝒢.subgroupOf 𝒮ℒ) TSL).symm.sum_comp,
    Fintype.sum_sigma]
  refine Fintype.sum_congr _ _ fun c ↦ ?_
  have hc (x : ZMod (minimalPeriod (TSL • ·) c.out)) :
      (⟦(Subgroup.quotientEquivSigmaZMod (𝒢.subgroupOf 𝒮ℒ) TSL).symm ⟨c, x⟩⟧ :
        CuspTranslationOrbit 𝒢) = c := by
    rw [Subgroup.quotientEquivSigmaZMod_symm_apply]
    exact (Quotient.sound (orbitRel_apply.mpr (mem_orbit _
      (⟨TSL ^ (ZMod.cast x : ℤ), Subgroup.zpow_mem_zpowers _ _⟩ : Subgroup.zpowers TSL)))).trans
      (Quotient.out_eq c)
  have hw : (cuspTranslationOrbitWidth c : ℚ) ≠ 0 := by
    exact_mod_cast (cuspTranslationOrbitWidth_pos c).ne'
  simp only [hc, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  rw [← cuspTranslationOrbitWidth_def, mul_div_cancel₀ _ hw]

end Width

end TauCeti.ModularForm
