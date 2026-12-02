/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.QuotientGroup
public import TauCeti.NumberTheory.ModularForms.Cusps.Basic
import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Translation
import TauCeti.Analysis.Complex.UpperHalfPlane.Topology
import TauCeti.GroupTheory.GroupAction.Period
import TauCeti.NumberTheory.Modular.ConjugateTranslation

/-!
# Cusp translation orbits and their widths

For `𝒢 ≤ GL(2, ℝ)`, `CuspTranslationOrbit 𝒢` is the quotient of `𝒮ℒ ⧸ 𝒢 ⊓ 𝒮ℒ` by left
translation by `TSL = [1, 1; 0, 1]`, and `cuspTranslationOrbitWidth` is its `T`-period (positive
under `[𝒢.IsFiniteRelIndex 𝒮ℒ]`, agreeing with `strictWidthInfty` on `γ⁻¹ Γ γ` and summing to
`[SL(2, ℤ) : 𝒢 ⊓ SL(2, ℤ)]`). We also record coset translation and periodicity of `quotientFunc`.
-/

public noncomputable section

open Matrix Matrix.SpecialLinearGroup MulAction UpperHalfPlane Function

open scoped ModularForm MatrixGroups Pointwise

namespace TauCeti.ModularForm

variable {𝒢 : Subgroup (GL (Fin 2) ℝ)}

/-- The translation `T = [1, 1; 0, 1]`, viewed as an element of `𝒮ℒ`. -/
def TSL : 𝒮ℒ := (mapGL ℝ).rangeRestrict ModularGroup.T

/-- The image of `TSL ^ j` in `GL(2, ℝ)` is the image of `T ^ j`. -/
lemma coe_TSL_zpow (j : ℤ) :
    ((TSL ^ j : 𝒮ℒ) : GL (Fin 2) ℝ) = ((ModularGroup.T ^ j : SL(2, ℤ)) : GL (Fin 2) ℝ) := by
  rw [TSL, ← map_zpow, MonoidHom.coe_rangeRestrict, ← coe_GL_eq_mapGL]

/-- The **cusp translation orbits** of `𝒢`: orbits of left translation by `TSL` on
`𝒮ℒ ⧸ 𝒢 ⊓ 𝒮ℒ`. -/
abbrev CuspTranslationOrbit (𝒢 : Subgroup (GL (Fin 2) ℝ)) : Type :=
  orbitRel.Quotient (Subgroup.zpowers TSL) (𝒮ℒ ⧸ 𝒢.subgroupOf 𝒮ℒ)

/-- Induction on cusp translation orbits via integral representatives. -/
@[elab_as_elim]
theorem CuspTranslationOrbit.induction_on {P : CuspTranslationOrbit 𝒢 → Prop}
    (c : CuspTranslationOrbit 𝒢)
    (h : ∀ γ : SL(2, ℤ), P (⟦(QuotientGroup.mk ((mapGL ℝ).rangeRestrict γ) :
      𝒮ℒ ⧸ 𝒢.subgroupOf 𝒮ℒ)⟧ : CuspTranslationOrbit 𝒢)) : P c := by
  induction c using Quotient.inductionOn with | h q =>
  induction q using Quotient.inductionOn with | h x =>
  obtain ⟨γ, hγ⟩ := x.property
  exact (show x = (mapGL ℝ).rangeRestrict γ from Subtype.ext hγ.symm) ▸ h γ

/-- Lift a function on `SL(2, ℤ)` that is constant on cusp translation orbits of `𝒢` to
`CuspTranslationOrbit 𝒢`. -/
def CuspTranslationOrbit.lift {α : Sort*} (f : SL(2, ℤ) → α)
    (hf : ∀ γ₁ γ₂ : SL(2, ℤ),
      (⟦QuotientGroup.mk ((mapGL ℝ).rangeRestrict γ₁)⟧ : CuspTranslationOrbit 𝒢) =
        ⟦QuotientGroup.mk ((mapGL ℝ).rangeRestrict γ₂)⟧ → f γ₁ = f γ₂) :
    CuspTranslationOrbit 𝒢 → α :=
  let e := MonoidHom.ofInjective (mapGL_injective (S := ℝ))
  have hlift {x y : 𝒮ℒ}
      (h : (⟦QuotientGroup.mk x⟧ : CuspTranslationOrbit 𝒢) = ⟦QuotientGroup.mk y⟧) :
      f (e.symm x) = f (e.symm y) := by
    rw [← e.apply_symm_apply x, ← e.apply_symm_apply y] at h; exact hf _ _ h
  Quotient.lift (Quotient.lift (fun x : 𝒮ℒ ↦ f (e.symm x))
      fun _ _ h ↦ hlift (congrArg Quotient.mk'' (Quotient.sound h)))
    fun q₁ q₂ h ↦ Quotient.inductionOn₂ q₁ q₂ (fun _ _ h ↦ hlift (Quotient.sound h)) h

/-- Evaluating `CuspTranslationOrbit.lift` on the orbit of an integral representative `γ`
recovers `f γ`. -/
@[simp] theorem CuspTranslationOrbit.lift_mk {α : Sort*} (f : SL(2, ℤ) → α)
    (hf : ∀ γ₁ γ₂ : SL(2, ℤ),
      (⟦QuotientGroup.mk ((mapGL ℝ).rangeRestrict γ₁)⟧ : CuspTranslationOrbit 𝒢) =
        ⟦QuotientGroup.mk ((mapGL ℝ).rangeRestrict γ₂)⟧ → f γ₁ = f γ₂) (γ : SL(2, ℤ)) :
    CuspTranslationOrbit.lift f hf
        (⟦QuotientGroup.mk ((mapGL ℝ).rangeRestrict γ)⟧ : CuspTranslationOrbit 𝒢) = f γ :=
  congrArg f ((MonoidHom.ofInjective (mapGL_injective (S := ℝ))).symm_apply_apply γ)

private lemma coe_inv_TSL_zpow_mul (j : ℤ) (α δ : SL(2, ℤ)) :
    (((TSL ^ j * (mapGL ℝ).rangeRestrict α)⁻¹ * (mapGL ℝ).rangeRestrict δ : 𝒮ℒ) : GL (Fin 2) ℝ) =
      mapGL ℝ ((ModularGroup.T ^ j * α)⁻¹ * δ) := by
  simp only [Subgroup.coe_mul, InvMemClass.coe_inv, coe_TSL_zpow, coe_GL_eq_mapGL,
    MonoidHom.coe_rangeRestrict, map_mul, map_inv]

/-- Two integral matrices `δ, α ∈ SL(2, ℤ)` determine the same cusp translation orbit for
`H.map (mapGL ℝ)` iff `δ = T ^ j * α * h₀` for some `j : ℤ` and `h₀ ∈ H`. -/
theorem cuspTranslationOrbit_mk_rangeRestrict_eq_iff {H : Subgroup SL(2, ℤ)} {δ α : SL(2, ℤ)} :
    (⟦QuotientGroup.mk ((mapGL ℝ).rangeRestrict δ)⟧ :
        CuspTranslationOrbit (H.map (mapGL ℝ))) =
      ⟦QuotientGroup.mk ((mapGL ℝ).rangeRestrict α)⟧ ↔
      ∃ j : ℤ, ∃ h₀ ∈ H, δ = ModularGroup.T ^ j * α * h₀ := by
  constructor
  · intro h
    obtain ⟨⟨_, hg⟩, hgq⟩ := MulAction.orbitRel_apply.mp (Quotient.exact h)
    obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
    simp only [Subgroup.mk_smul, MulAction.Quotient.smul_mk, smul_eq_mul] at hgq
    obtain ⟨h₀, hh₀, he⟩ :=
      Subgroup.mem_map.mp (Subgroup.mem_subgroupOf.mp (QuotientGroup.eq.mp hgq))
    exact ⟨j, h₀, hh₀, by rw [mapGL_injective (he.trans (coe_inv_TSL_zpow_mul j α δ))]; group⟩
  · rintro ⟨j, h₀, hh₀, rfl⟩
    refine Quotient.sound ⟨⟨TSL ^ j, Subgroup.mem_zpowers_iff.mpr ⟨j, rfl⟩⟩, ?_⟩
    dsimp only; rw [Subgroup.mk_smul, MulAction.Quotient.smul_mk, smul_eq_mul, QuotientGroup.eq,
      Subgroup.mem_subgroupOf, coe_inv_TSL_zpow_mul, inv_mul_cancel_left]
    exact Subgroup.mem_map_of_mem _ hh₀

/-- The **width** of a cusp translation orbit of `𝒢`: the period of the `T`-action. -/
noncomputable def cuspTranslationOrbitWidth (c : CuspTranslationOrbit 𝒢) : ℕ :=
  minimalPeriod (TSL • ·) c.out

/-- Unfolding `cuspTranslationOrbitWidth` across module boundaries. -/
lemma cuspTranslationOrbitWidth_def (c : CuspTranslationOrbit 𝒢) :
    cuspTranslationOrbitWidth c = minimalPeriod (TSL • ·) c.out := (rfl)

/-- The width of a cusp translation orbit is the period of the `T`-action at any representative
coset. -/
@[simp] lemma cuspTranslationOrbitWidth_mk (q : 𝒮ℒ ⧸ 𝒢.subgroupOf 𝒮ℒ) :
    cuspTranslationOrbitWidth (⟦q⟧ : CuspTranslationOrbit 𝒢) = minimalPeriod (TSL • ·) q := by
  obtain ⟨j, hj⟩ := MulAction.exists_zpow_smul_eq_out TSL q
  rw [cuspTranslationOrbitWidth_def, ← hj, MulAction.minimalPeriod_zpow_smul]

/-- `T ^ j` fixes the coset of `x` iff `x⁻¹ T ^ j x ∈ 𝒢` (integer exponent). -/
lemma natCast_minimalPeriod_TSL_dvd_iff (x : 𝒮ℒ) (j : ℤ) :
    (minimalPeriod (TSL • ·) (QuotientGroup.mk x : 𝒮ℒ ⧸ 𝒢.subgroupOf 𝒮ℒ) : ℤ) ∣ j ↔
      ((x⁻¹ * TSL ^ j * x : 𝒮ℒ) : GL (Fin 2) ℝ) ∈ 𝒢 := by
  have hconj : ((TSL ^ j * x : 𝒮ℒ)⁻¹ * x : 𝒮ℒ) = (x⁻¹ * TSL ^ j * x : 𝒮ℒ)⁻¹ := by group
  rw [← MulAction.zpow_smul_eq_iff_minimalPeriod_dvd, MulAction.Quotient.smul_mk, smul_eq_mul,
    QuotientGroup.eq, Subgroup.mem_subgroupOf, hconj, InvMemClass.coe_inv, Subgroup.inv_mem_iff]

/-- `T ^ n` fixes the coset of `x` iff `x⁻¹ T ^ n x ∈ 𝒢`. -/
lemma minimalPeriod_TSL_dvd_iff (x : 𝒮ℒ) (n : ℕ) :
    minimalPeriod (TSL • ·) (QuotientGroup.mk x : 𝒮ℒ ⧸ 𝒢.subgroupOf 𝒮ℒ) ∣ n ↔
      ((x⁻¹ * TSL ^ n * x : 𝒮ℒ) : GL (Fin 2) ℝ) ∈ 𝒢 := by
  simpa only [← Int.natCast_dvd_natCast, zpow_natCast] using natCast_minimalPeriod_TSL_dvd_iff x n

/-- For `Γ ≤ SL(2, ℤ)`, the width of the cusp translation orbit of `γ` divides `j : ℤ` iff
`γ⁻¹ T ^ j γ ∈ Γ`. -/
lemma natCast_cuspTranslationOrbitWidth_mk_dvd_iff {Γ : Subgroup SL(2, ℤ)} (γ : SL(2, ℤ))
    (j : ℤ) :
    (cuspTranslationOrbitWidth (⟦(QuotientGroup.mk ((mapGL ℝ).rangeRestrict γ) :
        𝒮ℒ ⧸ (Γ : Subgroup (GL (Fin 2) ℝ)).subgroupOf 𝒮ℒ)⟧ :
        CuspTranslationOrbit (Γ : Subgroup (GL (Fin 2) ℝ))) : ℤ) ∣ j ↔
      γ⁻¹ * ModularGroup.T ^ j * γ ∈ Γ := by
  have hconj : (((((mapGL ℝ).rangeRestrict γ)⁻¹ * TSL ^ j *
      (mapGL ℝ).rangeRestrict γ) : 𝒮ℒ) : GL (Fin 2) ℝ) =
        mapGL ℝ (γ⁻¹ * ModularGroup.T ^ j * γ) := by
    simp only [InvMemClass.coe_inv, Subgroup.coe_mul, coe_TSL_zpow, coe_GL_eq_mapGL,
      MonoidHom.coe_rangeRestrict, map_inv, map_mul]
  rw [cuspTranslationOrbitWidth_mk, natCast_minimalPeriod_TSL_dvd_iff, hconj,
    Subgroup.mem_map_iff_mem mapGL_injective]

/-- For `Γ ≤ SL(2, ℤ)`, the width of the cusp translation orbit of `γ` divides `m : ℕ` iff
`γ⁻¹ T ^ m γ ∈ Γ`. -/
lemma cuspTranslationOrbitWidth_mk_dvd_iff {Γ : Subgroup SL(2, ℤ)} (γ : SL(2, ℤ)) (m : ℕ) :
    cuspTranslationOrbitWidth (⟦(QuotientGroup.mk ((mapGL ℝ).rangeRestrict γ) :
        𝒮ℒ ⧸ (Γ : Subgroup (GL (Fin 2) ℝ)).subgroupOf 𝒮ℒ)⟧ :
        CuspTranslationOrbit (Γ : Subgroup (GL (Fin 2) ℝ))) ∣ m ↔
      γ⁻¹ * ModularGroup.T ^ m * γ ∈ Γ := by
  simpa only [← Int.natCast_dvd_natCast, zpow_natCast] using
    natCast_cuspTranslationOrbitWidth_mk_dvd_iff γ m

/-- **Strict cusp width equals integer cusp-translation-orbit width**: `strictWidthInfty` of
`γ⁻¹ Γ γ` equals the width of the cusp translation orbit of `γ⁻¹`. -/
theorem natCast_cuspTranslationOrbitWidth_mk_inv_eq_strictWidthInfty {Γ : Subgroup SL(2, ℤ)}
    (γ : SL(2, ℤ)) :
    (cuspTranslationOrbitWidth (⟦QuotientGroup.mk ((mapGL ℝ).rangeRestrict γ⁻¹)⟧ :
        CuspTranslationOrbit (Γ : Subgroup (GL (Fin 2) ℝ))) : ℝ) =
      (ConjAct.toConjAct (mapGL ℝ γ)⁻¹ • (Γ : Subgroup (GL (Fin 2) ℝ))).strictWidthInfty := by
  set w₀ := cuspTranslationOrbitWidth (⟦QuotientGroup.mk ((mapGL ℝ).rangeRestrict γ⁻¹)⟧ :
    CuspTranslationOrbit (Γ : Subgroup (GL (Fin 2) ℝ)))
  refine (Subgroup.strictWidthInfty_eq_of_strictPeriods_eq_zmultiples ?_ (Nat.cast_nonneg _)).symm
  ext x; rw [Subgroup.mem_strictPeriods_iff, AddSubgroup.mem_zmultiples_iff]
  refine ⟨fun hx ↦ ?_, fun ⟨m, hm⟩ ↦ ?_⟩
  · obtain ⟨j, rfl, hj_mem⟩ := exists_int_eq_and_conj_T_zpow_mem_of_upperRightHom_mem_conj γ hx
    obtain ⟨m, hm⟩ :=
      (natCast_cuspTranslationOrbitWidth_mk_dvd_iff γ⁻¹ j).mpr (by simpa using hj_mem)
    exact ⟨m, by rw [zsmul_eq_mul, mul_comm, ← Int.cast_natCast, ← Int.cast_mul, ← hm]⟩
  · have hm_mem : γ * ModularGroup.T ^ ((w₀ : ℤ) * m) * γ⁻¹ ∈ Γ := by
      simpa only [inv_inv] using
        (natCast_cuspTranslationOrbitWidth_mk_dvd_iff γ⁻¹ ((w₀ : ℤ) * m)).mp ⟨m, rfl⟩
    rw [← hm, zsmul_eq_mul, mul_comm, ← Int.cast_natCast, ← Int.cast_mul,
      ← TauCeti.ModularGroup.mapGL_T_zpow_eq_upperRightHom, Subgroup.mem_conjAct_smul_iff, inv_inv]
    simpa [map_mul, map_inv, mul_assoc] using Subgroup.mem_map_of_mem (mapGL ℝ) hm_mem

/-- At every coset, the width of the cusp translation orbit for `𝒢₁ ⊓ 𝒢₂` is the `lcm` of the
widths for `𝒢₁` and `𝒢₂`. -/
lemma cuspTranslationOrbitWidth_mk_inf (𝒢₁ 𝒢₂ : Subgroup (GL (Fin 2) ℝ)) (x : 𝒮ℒ) :
    cuspTranslationOrbitWidth
        (⟦(QuotientGroup.mk x : 𝒮ℒ ⧸ (𝒢₁ ⊓ 𝒢₂).subgroupOf 𝒮ℒ)⟧ : CuspTranslationOrbit (𝒢₁ ⊓ 𝒢₂)) =
      (cuspTranslationOrbitWidth (⟦(QuotientGroup.mk x : 𝒮ℒ ⧸ 𝒢₁.subgroupOf 𝒮ℒ)⟧ :
          CuspTranslationOrbit 𝒢₁)).lcm
        (cuspTranslationOrbitWidth (⟦(QuotientGroup.mk x : 𝒮ℒ ⧸ 𝒢₂.subgroupOf 𝒮ℒ)⟧ :
          CuspTranslationOrbit 𝒢₂)) :=
  Nat.dvd_right_iff_eq.mp fun _ ↦ by
    simp only [cuspTranslationOrbitWidth_mk, Nat.lcm_dvd_iff, minimalPeriod_TSL_dvd_iff,
      Subgroup.mem_inf]

/-- Under `[𝒢.IsFiniteRelIndex 𝒮ℒ]`, the coset space `𝒮ℒ ⧸ 𝒢 ⊓ 𝒮ℒ` is finite, so the
`T`-action permutes a finite type and every cusp translation orbit has nonzero width. -/
instance [𝒢.IsFiniteRelIndex 𝒮ℒ] (c : CuspTranslationOrbit 𝒢) :
    NeZero (cuspTranslationOrbitWidth c) :=
  inferInstanceAs (NeZero (minimalPeriod (TSL • ·) c.out))

/-- Every cusp translation orbit of a finite-index subgroup has positive width. -/
lemma cuspTranslationOrbitWidth_pos [𝒢.IsFiniteRelIndex 𝒮ℒ] (c : CuspTranslationOrbit 𝒢) :
    0 < cuspTranslationOrbitWidth c := Nat.pos_of_neZero _

/-- A subgroup of finite relative index has finitely many cusp translation orbits. -/
noncomputable instance fintypeCuspTranslationOrbit [𝒢.IsFiniteRelIndex 𝒮ℒ] :
    Fintype (CuspTranslationOrbit 𝒢) := Fintype.ofFinite _

/-- The period of the base coset is the integer cusp width of `𝒢`. -/
lemma minimalPeriod_TSL_mk_one :
    minimalPeriod (TSL • ·) (QuotientGroup.mk 1 : 𝒮ℒ ⧸ 𝒢.subgroupOf 𝒮ℒ) =
      Subgroup.integerCuspWidth 𝒢 := by
  rw [_root_.Subgroup.integerCuspWidth_def, ← TSL, MulAction.period_eq_minimalPeriod]

/-- The width of the cusp translation orbit of the base coset is `Subgroup.integerCuspWidth 𝒢`. -/
@[simp 1100] lemma cuspTranslationOrbitWidth_mk_one :
    cuspTranslationOrbitWidth
        (⟦(QuotientGroup.mk 1 : 𝒮ℒ ⧸ 𝒢.subgroupOf 𝒮ℒ)⟧ : CuspTranslationOrbit 𝒢) =
      Subgroup.integerCuspWidth 𝒢 := by rw [cuspTranslationOrbitWidth_mk, minimalPeriod_TSL_mk_one]

/-- **The widths of the cusp translation orbits sum to `[SL(2, ℤ) : 𝒢 ⊓ SL(2, ℤ)]`**. -/
lemma sum_cuspTranslationOrbitWidth [𝒢.IsFiniteRelIndex 𝒮ℒ] :
    ∑ c : CuspTranslationOrbit 𝒢, cuspTranslationOrbitWidth c =
      Nat.card (𝒮ℒ ⧸ 𝒢.subgroupOf 𝒮ℒ) :=
  ((𝒢.subgroupOf 𝒮ℒ).index_eq_card ▸
    Subgroup.index_eq_sum_minimalPeriod (𝒢.subgroupOf 𝒮ℒ) TSL).symm

/-- Functoriality of cusp translation orbits under subgroup inclusion `𝒢₁ ≤ 𝒢₂`. -/
def CuspTranslationOrbit.mapOfLE {𝒢₁ 𝒢₂ : Subgroup (GL (Fin 2) ℝ)} (h : 𝒢₁ ≤ 𝒢₂) :
    CuspTranslationOrbit 𝒢₁ → CuspTranslationOrbit 𝒢₂ :=
  Quotient.map' (Subgroup.quotientMapOfLE (Subgroup.subgroupOf_mono 𝒮ℒ h))
    fun _ _ ⟨⟨_, j, rfl⟩, hj⟩ ↦ ⟨⟨_, j, rfl⟩, by
      dsimp only at hj ⊢
      have hπ (x : 𝒮ℒ) (q : 𝒮ℒ ⧸ 𝒢₁.subgroupOf 𝒮ℒ) :
          Subgroup.quotientMapOfLE (Subgroup.subgroupOf_mono 𝒮ℒ h) (x • q) =
            x • Subgroup.quotientMapOfLE (Subgroup.subgroupOf_mono 𝒮ℒ h) q := by
        induction q using QuotientGroup.induction_on with | H y => simp
      simpa only [Subgroup.smul_def, hπ] using
        congrArg (Subgroup.quotientMapOfLE (Subgroup.subgroupOf_mono 𝒮ℒ h)) hj⟩

/-- `CuspTranslationOrbit.mapOfLE` sends `⟦q⟧` to `⟦Subgroup.quotientMapOfLE _ q⟧`. -/
@[simp] theorem CuspTranslationOrbit.mapOfLE_mk {𝒢₁ 𝒢₂ : Subgroup (GL (Fin 2) ℝ)} (h : 𝒢₁ ≤ 𝒢₂)
    (q : 𝒮ℒ ⧸ 𝒢₁.subgroupOf 𝒮ℒ) :
    CuspTranslationOrbit.mapOfLE h (⟦q⟧ : CuspTranslationOrbit 𝒢₁) =
      ⟦Subgroup.quotientMapOfLE (Subgroup.subgroupOf_mono 𝒮ℒ h) q⟧ := Quotient.map'_mk'' _ _ q

/-- `CuspTranslationOrbit.mapOfLE` along reflexivity is the identity. -/
@[simp] theorem CuspTranslationOrbit.mapOfLE_refl (h : 𝒢 ≤ 𝒢) (c : CuspTranslationOrbit 𝒢) :
    CuspTranslationOrbit.mapOfLE h c = c := by
  induction c using CuspTranslationOrbit.induction_on with | h γ => simp

/-- `CuspTranslationOrbit.mapOfLE` is functorial under subgroup inclusion. -/
@[simp] theorem CuspTranslationOrbit.mapOfLE_mapOfLE {𝒢₁ 𝒢₂ 𝒢₃ : Subgroup (GL (Fin 2) ℝ)}
    (h₁₂ : 𝒢₁ ≤ 𝒢₂) (h₂₃ : 𝒢₂ ≤ 𝒢₃) (c : CuspTranslationOrbit 𝒢₁) :
    CuspTranslationOrbit.mapOfLE h₂₃ (CuspTranslationOrbit.mapOfLE h₁₂ c) =
      CuspTranslationOrbit.mapOfLE (h₁₂.trans h₂₃) c := by
  induction c using CuspTranslationOrbit.induction_on with | h γ => simp

/-- `CuspTranslationOrbit.mapOfLE` is surjective. -/
theorem CuspTranslationOrbit.mapOfLE_surjective {𝒢₁ 𝒢₂ : Subgroup (GL (Fin 2) ℝ)} (h : 𝒢₁ ≤ 𝒢₂) :
    Function.Surjective (CuspTranslationOrbit.mapOfLE h) := fun c ↦ by
  induction c using CuspTranslationOrbit.induction_on with | h γ =>
    exact ⟨⟦QuotientGroup.mk ((mapGL ℝ).rangeRestrict γ)⟧, by simp⟩

section Translate

open Filter _root_.SlashInvariantForm

variable {F : Type*} [FunLike F ℍ ℂ] {k : ℤ} [SlashInvariantFormClass F 𝒢 k]

/-- Translating a coset by a power of `T` shifts its factor of the norm. -/
lemma quotientFunc_TSL_zpow_smul (f : F) (q : 𝒮ℒ ⧸ 𝒢.subgroupOf 𝒮ℒ) (j : ℤ) (τ : ℍ) :
    quotientFunc f (TSL ^ j • q) τ = quotientFunc f q ((-j : ℝ) +ᵥ τ) := by
  have hmem : ((TSL ^ (-j) : 𝒮ℒ) : GL (Fin 2) ℝ) ∈ 𝒮ℒ := (TSL ^ (-j) : 𝒮ℒ).property
  have hinv : (⟨((TSL ^ (-j) : 𝒮ℒ) : GL (Fin 2) ℝ), hmem⟩ : 𝒮ℒ)⁻¹ = TSL ^ j := by
    rw [Subtype.coe_eta, ← _root_.zpow_neg, neg_neg]
  rw [← hinv, ← quotientFunc_smul f hmem q, coe_TSL_zpow, ← _root_.ModularForm.SL_slash,
    slash_T_zpow_apply]; norm_num

/-- Integer translation of a coset does not change its constant term. -/
lemma valueAtInfty_quotientFunc_TSL_zpow_smul (f : F) (q : 𝒮ℒ ⧸ 𝒢.subgroupOf 𝒮ℒ) (j : ℤ) :
    valueAtInfty (quotientFunc f (TSL ^ j • q)) = valueAtInfty (quotientFunc f q) := by
  have hshift (r : ℝ) : Tendsto (fun τ : ℍ ↦ r +ᵥ τ) atImInfty atImInfty := by
    simpa only [TauCeti.Matrix.GeneralLinearGroup.upperRightHom_smul] using
      tendsto_smul_atImInfty (g := Matrix.GeneralLinearGroup.upperRightHom r) (by simp)
  have hmap : map (fun τ : ℍ ↦ (-j : ℝ) +ᵥ τ) atImInfty = atImInfty :=
    Filter.map_eq_of_inverse (fun τ : ℍ ↦ (j : ℝ) +ᵥ τ)
      (funext fun τ ↦ by simp [vadd_vadd]) (hshift _) (hshift _)
  have hfun : quotientFunc f (TSL ^ j • q) = quotientFunc f q ∘ fun τ ↦ (-j : ℝ) +ᵥ τ :=
    funext (quotientFunc_TSL_zpow_smul f q j)
  rw [valueAtInfty, valueAtInfty, hfun, limUnder, limUnder, ← Filter.map_map, hmap]

/-- Each factor of the norm is periodic with the period of its coset as a period. -/
lemma periodic_quotientFunc (f : F) (q : 𝒮ℒ ⧸ 𝒢.subgroupOf 𝒮ℒ) :
    Periodic (quotientFunc f q ∘ ofComplex) ((minimalPeriod (TSL • ·) q : ℕ) : ℝ) := by
  refine TauCeti.UpperHalfPlane.periodic_comp_ofComplex_iff.mpr fun τ ↦ ?_
  have h := quotientFunc_TSL_zpow_smul f q (-(minimalPeriod (TSL • ·) q : ℤ)) τ
  rw [MulAction.zpow_smul_eq_iff_minimalPeriod_dvd.mpr (dvd_neg.mpr dvd_rfl)] at h
  simpa [neg_neg] using h.symm

/-- Each factor of the norm is periodic with the width of its cusp translation orbit as a
period. -/
lemma periodic_quotientFunc_out (f : F) (c : CuspTranslationOrbit 𝒢) :
    Periodic (quotientFunc f c.out ∘ ofComplex) (cuspTranslationOrbitWidth c : ℝ) :=
  cuspTranslationOrbitWidth_def c ▸ periodic_quotientFunc f c.out

end Translate

end TauCeti.ModularForm

end
