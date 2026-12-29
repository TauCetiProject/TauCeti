/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Cusp.Width
import TauCeti.Analysis.Complex.UpperHalfPlane.Cpow
import TauCeti.Analysis.Complex.UpperHalfPlane.MoebiusAction

/-!
# The strict level of a subgroup of `SL₂(ℤ)`

The **strict level** of `Γ ≤ SL(2, ℤ)` is the least `N > 0` such that every conjugate
`σ Tᴺ σ⁻¹` of the translation `Tᴺ` lies in `Γ`, or `0` if there is no such `N`. Equivalently it
is the least common multiple of the strict widths of `Γ` at all of its cusps, the strict width at
the cusp `σ ∞` being the least `h > 0` with `σ Tʰ σ⁻¹ ∈ Γ`. No sign is allowed: when `-1 ∉ Γ`, a
cusp at which only `-σ Tʰ σ⁻¹` lies in `Γ` has strict width `2h`, so the strict level can be
twice the level of `±Γ`, as for `{γ ∈ Γ(2) | a ≡ 1 mod 4}`, of strict level `4`. It is the
modulus in the strict form of Wohlfahrt's theorem: a finite-index `Γ` is a congruence subgroup
exactly when it contains `Γ(N)` for `N` its strict level.

The definition is the order of the image of `T` modulo the normal core of `Γ`, the largest normal
subgroup of `SL(2, ℤ)` contained in `Γ`, whose elements are exactly those all of whose conjugates
lie in `Γ`.

The conjugate `σ Tⁿ σ⁻¹` acts on the upper half-plane as the translation by `n` in the coordinate
`τ` of the cusp `σ ∞`, that is, at the points `σ τ`. The last section describes this action and its
automorphy factor.

## Main declarations

* `Subgroup.strictLevel`: the strict level.
* `Subgroup.strictLevel_dvd_iff`, `Subgroup.strictLevel_dvd_iff_zpow`: the exponents `m` with
  `σ Tᵐ σ⁻¹ ∈ Γ` for every `σ` are exactly the multiples of the strict level.
* `Subgroup.strictLevel_eq_sInf`: the strict level is the least such positive exponent.
* `Subgroup.strictLevel_dvd_iff_T_pow_mem_normalCore`: the same multiples, read in the normal
  core.
* `Subgroup.strictLevel_pos`, `Subgroup.instNeZeroStrictLevel`: a finite-index subgroup has
  positive strict level.
* `Subgroup.exists_mem_mul_lowerLeft_ne_zero`: if the strict level is positive, every coset `Γ g`
  contains a matrix with nonzero lower-left entry.
* `Subgroup.strictLevel_dvd_iff_forall_cuspTranslationOrbitWidth_dvd`,
  `Subgroup.strictLevel_eq_lcm_cuspTranslationOrbitWidth`: the strict level is the least common
  multiple of the widths of the cusp translation orbits.
* `Subgroup.strictLevel_inf`, `Subgroup.strictLevel_normalCore`: the strict level of an
  intersection is the least common multiple of the strict levels, and passing to the normal core
  does not change it.
* `Subgroup.strictLevel_normalClosure_T_pow`: the normal closure of `T ^ N` has strict level `N`.
* `CongruenceSubgroup.strictLevel_Gamma`, `CongruenceSubgroup.strictLevel_Gamma0`,
  `CongruenceSubgroup.strictLevel_Gamma1`: `Γ(N)`, `Γ₀(N)` and `Γ₁(N)` have strict level `N`.
* `CongruenceSubgroup.strictLevel_dvd_of_Gamma_le`: a subgroup containing `Γ(N)` has strict level
  dividing `N`.
* `CongruenceSubgroup.IsCongruenceSubgroup.strictLevel_pos`,
  `CongruenceSubgroup.IsCongruenceSubgroup.strictLevel_ne_zero`: every congruence subgroup has
  positive (hence nonzero) strict level.
* `Matrix.SpecialLinearGroup.conj_T_zpow_smul_smul`: `σ Tⁿ σ⁻¹` carries `σ τ` to `σ (τ + n)`.
* `Matrix.SpecialLinearGroup.denom_conj_T_zpow_cpow_mul`: the cocycle relation for complex powers
  of the automorphy factor of `σ Tⁿ σ⁻¹`.

## References

* K. Wohlfahrt, *An extension of F. Klein's level concept*, Illinois J. Math. 8 (1964), 529–535.
* I. Kiming, M. Schütt and H. A. Verrill, *Lifts of projective congruence groups*,
  J. London Math. Soc. 83 (2011), 96–120, §3.
-/

public section

open Matrix Matrix.SpecialLinearGroup TauCeti.ModularForm
open scoped MatrixGroups

namespace Subgroup

variable {Γ Γ₁ Γ₂ : Subgroup SL(2, ℤ)}

/-- The **strict level** of `Γ ≤ SL(2, ℤ)`: the least `N > 0` such that `σ * T ^ N * σ⁻¹ ∈ Γ`
for every `σ ∈ SL(2, ℤ)`, or `0` if there is no such `N` (`strictLevel_eq_sInf`). It is defined
as the order of the image of `T` modulo the normal core of `Γ`. -/
noncomputable def strictLevel (Γ : Subgroup SL(2, ℤ)) : ℕ :=
  orderOf (QuotientGroup.mk ModularGroup.T : SL(2, ℤ) ⧸ Γ.normalCore)

/-- The integers `m` with `σ * T ^ m * σ⁻¹ ∈ Γ` for every `σ` are the multiples of the strict
level. -/
theorem strictLevel_dvd_iff_zpow {m : ℤ} :
    (Γ.strictLevel : ℤ) ∣ m ↔ ∀ σ : SL(2, ℤ), σ * ModularGroup.T ^ m * σ⁻¹ ∈ Γ := by
  rw [strictLevel, orderOf_dvd_iff_zpow_eq_one, ← QuotientGroup.mk_zpow,
    QuotientGroup.eq_one_iff]
  -- membership in `normalCore` is, by definition, membership of every conjugate
  exact Iff.rfl

/-- The natural numbers `m` with `σ * T ^ m * σ⁻¹ ∈ Γ` for every `σ` are the multiples of the
strict level. -/
theorem strictLevel_dvd_iff {m : ℕ} :
    Γ.strictLevel ∣ m ↔ ∀ σ : SL(2, ℤ), σ * ModularGroup.T ^ m * σ⁻¹ ∈ Γ := by
  simpa only [Int.natCast_dvd_natCast, zpow_natCast] using strictLevel_dvd_iff_zpow (m := m)

/-- The strict level divides `m` exactly when `T ^ m` lies in the normal core of `Γ`. -/
theorem strictLevel_dvd_iff_T_pow_mem_normalCore {m : ℕ} :
    Γ.strictLevel ∣ m ↔ ModularGroup.T ^ m ∈ Γ.normalCore := by
  rw [strictLevel, orderOf_dvd_iff_pow_eq_one, ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]

/-- Every conjugate of `T ^ strictLevel Γ` lies in `Γ`. -/
theorem conj_T_pow_strictLevel_mem (σ : SL(2, ℤ)) :
    σ * ModularGroup.T ^ Γ.strictLevel * σ⁻¹ ∈ Γ :=
  strictLevel_dvd_iff.mp dvd_rfl σ

/-- The strict level is at most any positive `N` all of whose conjugates `σ * T ^ N * σ⁻¹` lie
in `Γ`. -/
theorem strictLevel_le {N : ℕ} (hN : 0 < N)
    (h : ∀ σ : SL(2, ℤ), σ * ModularGroup.T ^ N * σ⁻¹ ∈ Γ) : Γ.strictLevel ≤ N :=
  Nat.le_of_dvd hN (strictLevel_dvd_iff.mpr h)

/-- The strict level is the least positive `N` with `σ * T ^ N * σ⁻¹ ∈ Γ` for every `σ`, and `0`
when there is none. -/
theorem strictLevel_eq_sInf :
    Γ.strictLevel =
      sInf {N : ℕ | 0 < N ∧ ∀ σ : SL(2, ℤ), σ * ModularGroup.T ^ N * σ⁻¹ ∈ Γ} := by
  rw [strictLevel, orderOf, Function.minimalPeriod_eq_sInf_n_pos_IsPeriodicPt]
  simp only [isPeriodicPt_mul_iff_pow_eq_one, ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff,
    ← strictLevel_dvd_iff_T_pow_mem_normalCore, strictLevel_dvd_iff, gt_iff_lt]

/-- A subgroup of finite index has positive strict level. -/
theorem strictLevel_pos [Γ.FiniteIndex] : 0 < Γ.strictLevel :=
  orderOf_pos _

/-- A finite-index subgroup of `SL(2, ℤ)` has nonzero strict level. -/
instance instNeZeroStrictLevel (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] :
    NeZero Γ.strictLevel :=
  ⟨Γ.strictLevel_pos.ne'⟩

/-- If `Γ` has positive strict level, for instance finite index, then every coset `Γ g` contains a
matrix with nonzero lower-left entry. So every cusp is `Γ`-equivalent to a finite one. -/
theorem exists_mem_mul_lowerLeft_ne_zero (Γ : Subgroup SL(2, ℤ)) [NeZero Γ.strictLevel]
    (g : SL(2, ℤ)) : ∃ γ ∈ Γ, (γ * g) 1 0 ≠ 0 := by
  by_cases hg : g 1 0 = 0
  · refine ⟨_, Γ.conj_T_pow_strictLevel_mem ModularGroup.S, ?_⟩
    have ha : g 0 0 ≠ 0 := fun h ↦ by
      have := (g : Matrix (Fin 2) (Fin 2) ℤ).det_fin_two
      simp [hg, h] at this
    have hT : ((ModularGroup.T ^ Γ.strictLevel : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
        !![1, (Γ.strictLevel : ℤ); 0, 1] := by
      exact_mod_cast ModularGroup.coe_T_zpow Γ.strictLevel
    simp [hT, ModularGroup.coe_S, Matrix.mul_apply, Fin.sum_univ_two, hg, ha, NeZero.ne]
  · exact ⟨1, Γ.one_mem, by rwa [one_mul]⟩

/-- For a normal subgroup, the strict level divides `m` exactly when `T ^ m ∈ Γ`. -/
theorem strictLevel_dvd_iff_of_normal [Γ.Normal] {m : ℕ} :
    Γ.strictLevel ∣ m ↔ ModularGroup.T ^ m ∈ Γ := by
  rw [strictLevel_dvd_iff]
  exact ⟨fun h ↦ by simpa using h 1, fun h σ ↦ ‹Γ.Normal›.conj_mem _ h σ⟩

/-- A larger subgroup has strict level dividing that of a smaller one. -/
theorem strictLevel_dvd_of_le (h : Γ₁ ≤ Γ₂) : Γ₂.strictLevel ∣ Γ₁.strictLevel :=
  strictLevel_dvd_iff.mpr fun σ ↦ h (conj_T_pow_strictLevel_mem σ)

/-- **The intersection law**: the strict level of `Γ₁ ⊓ Γ₂` is the least common multiple of the
strict levels of `Γ₁` and `Γ₂`. -/
theorem strictLevel_inf : (Γ₁ ⊓ Γ₂).strictLevel = Γ₁.strictLevel.lcm Γ₂.strictLevel :=
  Nat.dvd_right_iff_eq.mp fun m ↦ by
    simp only [strictLevel_dvd_iff, Nat.lcm_dvd_iff, mem_inf, forall_and]

/-- Passing to the normal core does not change the strict level. -/
@[simp]
theorem strictLevel_normalCore : Γ.normalCore.strictLevel = Γ.strictLevel :=
  Nat.dvd_right_iff_eq.mp fun m ↦ by
    rw [strictLevel_dvd_iff_of_normal, strictLevel_dvd_iff_T_pow_mem_normalCore]

/-- `SL(2, ℤ)` has strict level `1`. -/
@[simp]
theorem strictLevel_top : (⊤ : Subgroup SL(2, ℤ)).strictLevel = 1 :=
  Nat.dvd_one.mp (strictLevel_dvd_iff.mpr fun _ ↦ mem_top _)

/-- **The strict level is the least common multiple of the cusp widths**: it divides `m` exactly
when the width of every cusp translation orbit of `Γ` does. -/
theorem strictLevel_dvd_iff_forall_cuspTranslationOrbitWidth_dvd {m : ℕ} :
    Γ.strictLevel ∣ m ↔
      ∀ c : CuspTranslationOrbit (Γ : Subgroup (GL (Fin 2) ℝ)),
        cuspTranslationOrbitWidth c ∣ m := by
  rw [strictLevel_dvd_iff]
  refine ⟨fun h c ↦ ?_, fun h σ ↦ ?_⟩
  · induction c using CuspTranslationOrbit.induction_on with
    | h γ => simpa only [cuspTranslationOrbitWidth_mk_dvd_iff, inv_inv] using h γ⁻¹
  · simpa only [cuspTranslationOrbitWidth_mk_dvd_iff, inv_inv] using
      h ⟦QuotientGroup.mk ((mapGL ℝ).rangeRestrict σ⁻¹)⟧

/-- For `Γ` of finite index, the strict level is the least common multiple of the widths of its
finitely many cusp translation orbits. -/
theorem strictLevel_eq_lcm_cuspTranslationOrbitWidth [Γ.FiniteIndex] :
    Γ.strictLevel =
      (Finset.univ : Finset (CuspTranslationOrbit (Γ : Subgroup (GL (Fin 2) ℝ)))).lcm
        cuspTranslationOrbitWidth :=
  Nat.dvd_right_iff_eq.mp fun m ↦ by
    simp [strictLevel_dvd_iff_forall_cuspTranslationOrbitWidth_dvd, Finset.lcm_dvd_iff]

end Subgroup

namespace CongruenceSubgroup

/-- `Γ(N)` has strict level `N`. -/
@[simp]
theorem strictLevel_Gamma (N : ℕ) : (Gamma N).strictLevel = N := by
  have := Gamma_normal N
  refine Nat.dvd_right_iff_eq.mp fun m ↦ ?_
  rw [Subgroup.strictLevel_dvd_iff_of_normal, ← zpow_natCast]
  refine ⟨fun h ↦ ?_, fun h ↦ by simpa using ModularGroup_T_pow_mem_Gamma N m (by exact_mod_cast h)⟩
  have h01 := (Gamma_mem.mp h).2.1
  rw [ModularGroup.coe_T_zpow] at h01
  simpa [ZMod.natCast_eq_zero_iff] using h01

/-- The trivial subgroup of `SL(2, ℤ)` has strict level `0`. -/
@[simp]
theorem _root_.Subgroup.strictLevel_bot : (⊥ : Subgroup SL(2, ℤ)).strictLevel = 0 := by
  rw [← Gamma_zero_bot, strictLevel_Gamma]

/-- A subgroup containing `Γ(N)` has strict level dividing `N`. -/
theorem strictLevel_dvd_of_Gamma_le {Γ : Subgroup SL(2, ℤ)} {N : ℕ} (h : Gamma N ≤ Γ) :
    Γ.strictLevel ∣ N :=
  strictLevel_Gamma N ▸ Subgroup.strictLevel_dvd_of_le h

/-- The normal closure of `T ^ N` in `SL(2, ℤ)` has strict level `N`, at every `N` (`0`
included). -/
@[simp]
theorem _root_.Subgroup.strictLevel_normalClosure_T_pow (N : ℕ) :
    (Subgroup.normalClosure ({ModularGroup.T ^ N} : Set SL(2, ℤ))).strictLevel = N :=
  Nat.dvd_antisymm
    (Subgroup.strictLevel_dvd_iff_of_normal.mpr (Subgroup.subset_normalClosure rfl))
    (by simpa using Subgroup.strictLevel_dvd_of_le (normalClosure_T_pow_le_Gamma N))

/-- `Γ₀(N)` has strict level `N`. -/
@[simp]
theorem strictLevel_Gamma0 (N : ℕ) : (Gamma0 N).strictLevel = N := by
  refine Nat.dvd_antisymm (strictLevel_dvd_of_Gamma_le (Gamma_le_Gamma0 N)) ?_
  -- conjugating by `S` turns `T ^ m` into the lower-triangular `[1, 0; -m, 1]`
  have h := (TauCeti.conj_T_zpow_mem_Gamma0_iff N ModularGroup.S (Gamma0 N).strictLevel).mp
    (by simpa using Subgroup.conj_T_pow_strictLevel_mem (Γ := Gamma0 N) ModularGroup.S)
  simpa [ModularGroup.coe_S, Int.natCast_dvd_natCast] using h

/-- `Γ₁(N)` has strict level `N`. -/
@[simp]
theorem strictLevel_Gamma1 (N : ℕ) : (Gamma1 N).strictLevel = N :=
  Nat.dvd_antisymm (strictLevel_dvd_of_Gamma_le (Gamma_le_Gamma1 N))
    (by simpa using Subgroup.strictLevel_dvd_of_le (Gamma1_le_Gamma0 N))

/-- Every congruence subgroup of `SL(2, ℤ)` has positive strict level. -/
theorem IsCongruenceSubgroup.strictLevel_pos {Γ : Subgroup SL(2, ℤ)}
    (h : IsCongruenceSubgroup Γ) : 0 < Γ.strictLevel := by
  have := h.finiteIndex
  exact Γ.strictLevel_pos

/-- Every congruence subgroup of `SL(2, ℤ)` has nonzero strict level. -/
theorem IsCongruenceSubgroup.strictLevel_ne_zero {Γ : Subgroup SL(2, ℤ)}
    (h : IsCongruenceSubgroup Γ) : Γ.strictLevel ≠ 0 :=
  h.strictLevel_pos.ne'

end CongruenceSubgroup

/-! ### The action of conjugate translations -/

namespace Matrix.SpecialLinearGroup

open UpperHalfPlane

/-- The conjugate `σ Tⁿ σ⁻¹` carries `σ τ` to `σ (τ + n)`. -/
theorem conj_T_zpow_smul_smul (σ : SL(2, ℤ)) (n : ℤ) (τ : ℍ) :
    (σ * ModularGroup.T ^ n * σ⁻¹) • σ • τ = σ • ((n : ℝ) +ᵥ τ) := by
  rw [smul_smul, inv_mul_cancel_right, mul_smul, modular_T_zpow_smul]

/-- **Complex powers of the automorphy factor of a conjugate translation.** For `γ = σ Tⁿ σ⁻¹`, the
cocycle relation `j(γ, σ τ) j(σ, τ) = j(σ, τ + n)` for `j([a, b; c, d], τ) = c τ + d` also holds for
the principal branches of the `w`-th powers. For a general product of two matrices it holds only up
to a constant. -/
theorem denom_conj_T_zpow_cpow_mul (σ : SL(2, ℤ)) (n : ℤ) (w : ℂ) (τ : ℍ) :
    denom (σ * ModularGroup.T ^ n * σ⁻¹ : SL(2, ℤ)) (σ • τ : ℍ) ^ w * denom σ τ ^ w =
      denom σ ((n : ℝ) +ᵥ τ : ℍ) ^ w := by
  have hd : denom σ τ ≠ 0 := denom_ne_zero σ τ
  have hdw : denom σ τ ^ w ≠ 0 := by simp [Complex.cpow_eq_zero_iff, hd]
  have hcoc : denom (σ * ModularGroup.T ^ n * σ⁻¹ : SL(2, ℤ)) (σ • τ : ℍ) =
      denom σ ((n : ℝ) +ᵥ τ : ℍ) / denom σ τ := by
    have h₁ := denom_mapGL_mul (σ * ModularGroup.T ^ n * σ⁻¹) σ τ
    have h₂ := denom_mapGL_mul σ (ModularGroup.T ^ n) τ
    have hT : denom (mapGL ℝ (ModularGroup.T ^ n)) τ = 1 := by
      rw [ModularGroup.denom_mapGL, ModularGroup.coe_T_zpow]
      simp
    rw [inv_mul_cancel_right, h₂, hT, mul_one, modular_T_zpow_smul] at h₁
    simp only [ModularGroup.denom_mapGL, ← ModularGroup.denom_apply] at h₁
    exact eq_div_of_mul_eq hd h₁.symm
  -- `c τ + d` and `c (τ + n) + d` lie on the same side of the real axis, or `c = 0`
  have him (z : ℍ) : (denom σ z).im = σ 1 0 * z.im := by simp [ModularGroup.denom_apply]
  rw [hcoc, ← eq_div_iff hdw]
  rcases lt_trichotomy (σ 1 0) 0 with hc | hc | hc
  · have h (z : ℍ) : (denom σ z).im < 0 := him z ▸ mul_neg_of_neg_of_pos (mod_cast hc) z.im_pos
    exact TauCeti.div_cpow_of_im_neg (h _) (h _) w
  · have h (z : ℍ) : denom σ z = σ 1 1 := by rw [ModularGroup.denom_apply]; simp [hc]
    rw [h ((n : ℝ) +ᵥ τ), ← h τ, div_self hd, div_self hdw, Complex.one_cpow]
  · have h (z : ℍ) : 0 < (denom σ z).im := him z ▸ mul_pos (mod_cast hc) z.im_pos
    exact TauCeti.div_cpow_of_im_pos (h _) (h _) w

end Matrix.SpecialLinearGroup
