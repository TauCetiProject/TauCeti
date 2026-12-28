/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic
public import TauCeti.NumberTheory.ModularForms.Norm.Trace
public import TauCeti.NumberTheory.ModularForms.QExpansion.Basic
import Mathlib.LinearAlgebra.LinearIndependent.BaseChange
import TauCeti.NumberTheory.ModularForms.FiniteDimensional

/-!
# The Sturm bound for finite-index subgroups of `SL(2, ℤ)`

For `𝒢 ≤ GL(2, ℝ)` of finite relative index in `𝒮ℒ` with discrete strict periods and
`f : ModularForm 𝒢 k`, if the `q`-expansion of `f` at the cusp `∞` (with cusp width
`𝒢.strictWidthInfty`) has order strictly greater than `k · [𝒮ℒ : 𝒢 ⊓ 𝒮ℒ] / 12`, then
`f = 0`.

The proof lifts the level-one bound `ModularForm.sturm_bound_levelOne` through the norm map:
the norm of `f` vanishes exactly when `f` does, and the norm-order comparison
`TauCeti.ModularForm.qExpansion_order_le_qExpansion_norm_order`, derived from the
decomposition `TauCeti.ModularForm.qExpansion_one_norm_order_eq`, carries sufficient
vanishing of `f` at `∞` to the norm.

## Main declarations

* `ModularForm.sturm_bound_finiteIndex`: the Sturm bound for finite relative index.
* `ModularForm.sturm_bound_finiteIndex_SL2Z`: the classical form for finite-index
  subgroups of `SL(2, ℤ)`.
* `ModularForm.eq_of_sturm_bound`: forms agreeing up to the bound are equal.
* `CuspForm.eq_of_sturm_bound`: cusp forms whose coefficients `aₙ` agree for `1 ≤ n` up to the
  bound are equal, with no discreteness assumption on the strict periods;
  `CuspForm.eq_of_sturm_bound_SL2Z` is the classical form for finite-index subgroups of
  `SL(2, ℤ)`.
* `CuspForm.sturmCoeffsₗ` records the coefficients `a₁, …, a_B` up to the Sturm bound `B`,
  omitting the constant term. For finite relative index this linear map is injective
  (`CuspForm.sturmCoeffsₗ_injective`).
* `CuspForm.eq_zero_of_mul_index_lt_twelve`, `CuspForm.finrank_eq_zero_of_mul_index_lt_twelve`:
  if `k · [SL(2, ℤ) : Γ] < 12`, the cusp forms of weight `k` for `Γ` vanish, so
  `dim S_k(Γ) = 0`.
* `ModularForm.sturmBound`, `ModularForm.sturmLength`, `ModularForm.sturmCoeffsₗ`: the Sturm
  bound `max 0 ⌊k [𝒮ℒ : 𝒢 ⊓ 𝒮ℒ] / 12⌋`, the number `sturmBound 𝒢 k + 1` of coefficients at `∞` up
  to it (`ModularForm.sturmLength_eq_sturmBound_add_one`), and the `ℂ`-linear map recording them,
  which is injective (`ModularForm.sturmCoeffsₗ_injective`). The bound is positive when there is a
  nonzero cusp form (`ModularForm.sturmBound_pos`).
* `TauCeti.CuspForm.linearIndependent_of_forall_qExpansion_coeff_mem`: cusp forms with coefficients
  at `∞` in a subring `O` of `ℂ` that are independent over `O` are independent over `ℂ`.
* `TauCeti.finiteDimensional_modularForm_finiteIndex`: `ModularForm 𝒢 k` is
  finite-dimensional over `ℂ`.
* `TauCeti.sturmBound N k`: the Sturm bound `ModularForm.sturmBound` of `Γ₁(N)`, which is
  `max 0 ⌊k [SL(2, ℤ) : Γ₁(N)] / 12⌋` (`TauCeti.sturmBound_def`) and one less than its
  `ModularForm.sturmLength` (`TauCeti.sturmLength_Gamma1`).

## References

* [Mathlib PR #39000](https://github.com/leanprover-community/mathlib4/pull/39000)
  (Chris Birkbeck) — the upstream draft this file ports onto the current Mathlib pin.
-/

public noncomputable section

open UpperHalfPlane Complex Function SlashInvariantForm Periodic Subgroup

open scoped ModularForm Topology Filter Manifold MatrixGroups

namespace ModularForm

variable {𝒢 : Subgroup (GL (Fin 2) ℝ)} [𝒢.IsFiniteRelIndex 𝒮ℒ] {k : ℤ} (f : ModularForm 𝒢 k)

/-- **Sturm bound for subgroups of `GL(2, ℝ)` of finite relative index in `SL(2, ℤ)`** with
discrete strict periods. A modular form of weight `k` whose `q`-expansion at the cusp `∞`
has order strictly greater than `k · [𝒮ℒ : 𝒢 ⊓ 𝒮ℒ] / 12` is identically zero. -/
theorem sturm_bound_finiteIndex [DiscreteTopology 𝒢.strictPeriods]
    (h : (↑((k * Nat.card (𝒮ℒ ⧸ 𝒢.subgroupOf 𝒮ℒ)).toNat / 12) : ℕ∞) <
      (qExpansion 𝒢.strictWidthInfty f).order) : f = 0 := by
  rw [← FunLike.coe_zero_iff, ← _root_.ModularForm.norm_eq_zero_iff (ℋ := 𝒮ℒ)]
  exact sturm_bound_levelOne <|
    h.trans_le (TauCeti.ModularForm.qExpansion_order_le_qExpansion_norm_order f)

/-- **Classical Sturm bound for finite-index subgroups of `SL(2, ℤ)`.** -/
theorem sturm_bound_finiteIndex_SL2Z {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex]
    {k : ℤ} (f : ModularForm (Γ.map (Matrix.SpecialLinearGroup.mapGL ℝ)) k)
    (h : (↑((k * Γ.index).toNat / 12) : ℕ∞) <
      (qExpansion (Γ.map (Matrix.SpecialLinearGroup.mapGL ℝ)).strictWidthInfty f).order) :
    f = 0 := by
  exact sturm_bound_finiteIndex f ((Γ.card_quotient_mapGL_eq_index).symm ▸ h)

/-- **Modular forms agreeing up to the Sturm bound are equal**: two weight-`k` forms whose
`q`-expansions at `∞` agree in every coefficient up to `k · [𝒮ℒ : 𝒢 ⊓ 𝒮ℒ] / 12` coincide. -/
theorem eq_of_sturm_bound [DiscreteTopology 𝒢.strictPeriods]
    (g : ModularForm 𝒢 k)
    (h : ∀ i ≤ (k * Nat.card (𝒮ℒ ⧸ 𝒢.subgroupOf 𝒮ℒ)).toNat / 12,
      PowerSeries.coeff i (qExpansion 𝒢.strictWidthInfty f) =
        PowerSeries.coeff i (qExpansion 𝒢.strictWidthInfty g)) : f = g := by
  rw [← sub_eq_zero]
  refine sturm_bound_finiteIndex (f - g) (lt_of_lt_of_le
    (by exact_mod_cast Nat.lt_succ_self _) (PowerSeries.nat_le_order _ _ fun i hi ↦ ?_))
  rw [FunLike.coe_sub, _root_.ModularForm.qExpansion_sub
    TauCeti.Subgroup.strictWidthInfty_pos_of_finiteRelIndex 𝒢.strictWidthInfty_mem_strictPeriods,
    map_sub, sub_eq_zero]
  exact h i (Nat.lt_succ_iff.mp hi)

variable (𝒢 k) in
/-- The number of `q`-expansion coefficients at `∞` that determine a modular form of weight `k`
on `𝒢`: one more than the Sturm bound `k · [𝒮ℒ : 𝒢 ⊓ 𝒮ℒ] / 12`. -/
def sturmLength : ℕ :=
  (k * Nat.card (𝒮ℒ ⧸ 𝒢.subgroupOf 𝒮ℒ)).toNat / 12 + 1

omit [𝒢.IsFiniteRelIndex 𝒮ℒ] in
variable (𝒢 k) in
/-- The Sturm truncation length is one more than the Sturm bound. -/
theorem sturmLength_def :
    sturmLength 𝒢 k = (k * Nat.card (𝒮ℒ ⧸ 𝒢.subgroupOf 𝒮ℒ)).toNat / 12 + 1 := by
  rfl

omit [𝒢.IsFiniteRelIndex 𝒮ℒ] in
/-- The indices below the Sturm truncation length are exactly those up to the Sturm bound. -/
theorem lt_sturmLength_iff {i : ℕ} :
    i < sturmLength 𝒢 k ↔ i ≤ (k * Nat.card (𝒮ℒ ⧸ 𝒢.subgroupOf 𝒮ℒ)).toNat / 12 := by
  rw [sturmLength_def, Nat.lt_succ_iff]

variable (𝒢 k) in
/-- The **Sturm bound** `B = max 0 ⌊k [𝒮ℒ : 𝒢 ⊓ 𝒮ℒ] / 12⌋` of `𝒢` in weight `k`, one less than
`sturmLength 𝒢 k`. For `𝒢` of finite relative index in `𝒮ℒ`, cusp forms of weight `k` for `𝒢`
whose `q`-expansions agree in `a₁, …, a_B` are equal (`CuspForm.eq_of_sturm_bound`). -/
def sturmBound : ℕ :=
  sturmLength 𝒢 k - 1

omit [𝒢.IsFiniteRelIndex 𝒮ℒ] in
variable (𝒢 k) in
/-- The Sturm truncation length is one more than the Sturm bound. -/
theorem sturmLength_eq_sturmBound_add_one : sturmLength 𝒢 k = sturmBound 𝒢 k + 1 := by
  rw [sturmBound, Nat.sub_add_cancel (by rw [sturmLength_def]; omega)]

omit [𝒢.IsFiniteRelIndex 𝒮ℒ] in
variable (𝒢 k) in
/-- The Sturm bound as `⌊k [𝒮ℒ : 𝒢 ⊓ 𝒮ℒ] / 12⌋`, with `Int.toNat` sending a negative numerator
to `0`. -/
theorem sturmBound_def : sturmBound 𝒢 k = (k * Nat.card (𝒮ℒ ⧸ 𝒢.subgroupOf 𝒮ℒ)).toNat / 12 := by
  rw [sturmBound, sturmLength_def, Nat.add_sub_cancel]

/-- **Modular forms agreeing below `sturmLength` are equal**: `ModularForm.eq_of_sturm_bound`
with the bound phrased through `ModularForm.sturmLength`. -/
theorem eq_of_coeff_eq_of_lt_sturmLength [DiscreteTopology 𝒢.strictPeriods]
    (g : ModularForm 𝒢 k)
    (h : ∀ i < sturmLength 𝒢 k,
      PowerSeries.coeff i (qExpansion 𝒢.strictWidthInfty f) =
        PowerSeries.coeff i (qExpansion 𝒢.strictWidthInfty g)) : f = g :=
  eq_of_sturm_bound f g fun i hi ↦ h i (Nat.lt_succ_of_le hi)

variable [𝒢.HasDetOne] [DiscreteTopology 𝒢.strictPeriods]

variable (k) in
/-- The first `sturmLength 𝒢 k` coefficients at `∞` of a modular form, as a `ℂ`-linear map. By
the Sturm bound it is injective (`ModularForm.sturmCoeffsₗ_injective`). -/
def sturmCoeffsₗ : ModularForm 𝒢 k →ₗ[ℂ] Fin (sturmLength 𝒢 k) → ℂ :=
  LinearMap.pi fun i ↦ (PowerSeries.coeff (i : ℕ)).comp
    (TauCeti.ModularForm.qExpansionLinearMap TauCeti.Subgroup.strictWidthInfty_pos_of_finiteRelIndex
      𝒢.strictWidthInfty_mem_strictPeriods k)

@[simp]
theorem sturmCoeffsₗ_apply (i : Fin (sturmLength 𝒢 k)) :
    sturmCoeffsₗ k f i = (qExpansion 𝒢.strictWidthInfty f).coeff i := by
  simp [sturmCoeffsₗ]

/-- **A modular form is determined by its coefficients up to the Sturm bound.** -/
theorem sturmCoeffsₗ_injective :
    Function.Injective (sturmCoeffsₗ (𝒢 := 𝒢) k) := fun f g h ↦
  eq_of_coeff_eq_of_lt_sturmLength f g fun i hi ↦ by
    simpa using congrFun h ⟨i, hi⟩

end ModularForm

namespace CuspForm

/-- **Cusp forms agreeing up to the Sturm bound are equal**: for `𝒢` of finite relative index in
`𝒮ℒ`, two weight-`k` cusp forms for `𝒢` whose `q`-expansions at `∞`, of width the strict width
`𝒢.strictWidthInfty`, agree in every coefficient `aₙ` with `1 ≤ n ≤ k · [𝒮ℒ : 𝒢 ⊓ 𝒮ℒ] / 12`
coincide. The strict periods of `𝒢` need not be discrete. If they are, this is
`ModularForm.eq_of_sturm_bound`, since the constant coefficients of cusp forms vanish; if not,
every cusp form for `𝒢` is constant
(`ModularFormClass.exists_const_of_not_discreteTopology_strictPeriods`), hence zero
(`CuspFormClass.coe_eq_zero_of_coe_eq_const`). -/
theorem eq_of_sturm_bound {𝒢 : Subgroup (GL (Fin 2) ℝ)} [𝒢.IsFiniteRelIndex 𝒮ℒ] {k : ℤ}
    {f g : CuspForm 𝒢 k}
    (h : ∀ i, 0 < i → i ≤ (k * Nat.card (𝒮ℒ ⧸ 𝒢.subgroupOf 𝒮ℒ)).toNat / 12 →
      PowerSeries.coeff i (qExpansion 𝒢.strictWidthInfty f) =
        PowerSeries.coeff i (qExpansion 𝒢.strictWidthInfty g)) :
    f = g := by
  by_cases hd : DiscreteTopology 𝒢.strictPeriods
  · have hh := TauCeti.Subgroup.strictWidthInfty_pos_of_finiteRelIndex (𝒢 := 𝒢)
    have hΓ := 𝒢.strictWidthInfty_mem_strictPeriods
    -- the modular forms underlying `f` and `g` agree up to the bound, `a₀` included
    have hfg : ModularFormClass.modularForm f = ModularFormClass.modularForm g :=
      ModularForm.eq_of_sturm_bound _ _ fun i hi ↦ by
        rw [ModularFormClass.coe_modularForm, ModularFormClass.coe_modularForm]
        obtain rfl | hi0 := i.eq_zero_or_pos
        · rw [CuspFormClass.qExpansion_coeff_zero f hh hΓ,
            CuspFormClass.qExpansion_coeff_zero g hh hΓ]
        · exact h i hi0 hi
    exact DFunLike.coe_injective
      (by simpa only [ModularFormClass.coe_modularForm] using congrArg DFunLike.coe hfg)
  · have : Fact (IsCusp OnePoint.infty 𝒢) := ⟨TauCeti.Subgroup.isCusp_infty_of_finiteRelIndex⟩
    have h0 (F : CuspForm 𝒢 k) : F = 0 := by
      obtain ⟨c, hc⟩ := ModularFormClass.exists_const_of_not_discreteTopology_strictPeriods F hd
      exact DFunLike.ext _ _ (congrFun (CuspFormClass.coe_eq_zero_of_coe_eq_const hc))
    rw [h0 f, h0 g]

section

variable {𝒢 : Subgroup (GL (Fin 2) ℝ)} [𝒢.HasDetOne] {k : ℤ}

/-- The Fourier coefficients `a₁, …, a_B` of a cusp form at `∞`, where
`B = ModularForm.sturmBound 𝒢 k`. At width zero the expansion is constant, so this map is zero. -/
def sturmCoeffsₗ (k : ℤ) : CuspForm 𝒢 k →ₗ[ℂ] Fin (ModularForm.sturmBound 𝒢 k) → ℂ :=
  if hh : 0 < 𝒢.strictWidthInfty then
    LinearMap.pi fun i ↦ qExpansionCoeffₗ hh 𝒢.strictWidthInfty_mem_strictPeriods k (i.val + 1)
  else 0

/-- Entry `i` records the coefficient of `q ^ (i + 1)`, skipping the constant term. -/
@[simp]
theorem sturmCoeffsₗ_apply (f : CuspForm 𝒢 k) (i : Fin (ModularForm.sturmBound 𝒢 k)) :
    sturmCoeffsₗ k f i = (qExpansion 𝒢.strictWidthInfty f).coeff (i.val + 1) := by
  by_cases hh : 0 < 𝒢.strictWidthInfty
  · simp [sturmCoeffsₗ, hh]
  · rw [TauCeti.UpperHalfPlane.qExpansion_of_nonpos (le_of_not_gt hh)]
    simp [sturmCoeffsₗ, hh]

/-- A cusp form for a subgroup of finite relative index is determined by its coefficients
`a₁, …, a_B` up to the Sturm bound, even when the strict periods are not discrete. -/
theorem sturmCoeffsₗ_injective [𝒢.IsFiniteRelIndex 𝒮ℒ] :
    Function.Injective (sturmCoeffsₗ (𝒢 := 𝒢) k) := by
  intro f g h
  apply eq_of_sturm_bound
  rw [← ModularForm.sturmBound_def]
  intro n hn hnB
  simpa only [sturmCoeffsₗ_apply, Nat.sub_add_cancel (Nat.succ_le_of_lt hn)] using
    congrFun h ⟨n - 1, by omega⟩

end

open Matrix.SpecialLinearGroup in
/-- **Cusp forms agreeing up to the Sturm bound are equal**, for a finite-index subgroup `Γ` of
`SL(2, ℤ)`: two weight-`k` cusp forms for `Γ` whose `q`-expansions at `∞`, of width the strict
width `(Γ.map (mapGL ℝ)).strictWidthInfty`, agree in every coefficient `aₙ` with
`1 ≤ n ≤ k · [SL(2, ℤ) : Γ] / 12` coincide. -/
theorem eq_of_sturm_bound_SL2Z {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] {k : ℤ}
    {f g : CuspForm (Γ.map (mapGL ℝ)) k}
    (h : ∀ i, 0 < i → i ≤ (k * Γ.index).toNat / 12 →
      PowerSeries.coeff i (qExpansion (Γ.map (mapGL ℝ)).strictWidthInfty f) =
        PowerSeries.coeff i (qExpansion (Γ.map (mapGL ℝ)).strictWidthInfty g)) :
    f = g :=
  eq_of_sturm_bound ((Γ.card_quotient_mapGL_eq_index).symm ▸ h)

/-- **Cusp forms of small weight times index vanish.** If `k · [𝒮ℒ : 𝒢 ⊓ 𝒮ℒ] < 12`, the Sturm
bound is `0`, so `CuspForm.eq_of_sturm_bound` compares no coefficients with the zero form: every
cusp form of weight `k` for `𝒢` is zero. At `𝒢 = 𝒮ℒ` this recovers the vanishing of cusp forms of
level one and weight `k < 12`. -/
theorem eq_zero_of_mul_card_quotient_lt_twelve {𝒢 : Subgroup (GL (Fin 2) ℝ)}
    [𝒢.IsFiniteRelIndex 𝒮ℒ] {k : ℤ} (h : k * Nat.card (𝒮ℒ ⧸ 𝒢.subgroupOf 𝒮ℒ) < 12)
    (f : CuspForm 𝒢 k) : f = 0 :=
  eq_of_sturm_bound fun _ hi hiB ↦ absurd hiB (by omega)

/-- **Cusp forms of small weight times index vanish**, for a finite-index subgroup `Γ` of
`SL(2, ℤ)`: if `k · [SL(2, ℤ) : Γ] < 12`, every cusp form of weight `k` for `Γ` is zero. -/
theorem eq_zero_of_mul_index_lt_twelve {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] {k : ℤ}
    (h : k * Γ.index < 12) (f : CuspForm (Γ.map (Matrix.SpecialLinearGroup.mapGL ℝ)) k) :
    f = 0 :=
  eq_of_sturm_bound_SL2Z fun _ hi hiB ↦ absurd hiB (by omega)

/-- **`dim S_k(Γ) = 0` for small weight times index**, for a finite-index subgroup `Γ` of
`SL(2, ℤ)`: if `k · [SL(2, ℤ) : Γ] < 12`, every cusp form of weight `k` for `Γ` is zero
(`CuspForm.eq_zero_of_mul_index_lt_twelve`). -/
theorem finrank_eq_zero_of_mul_index_lt_twelve {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] {k : ℤ}
    (h : k * Γ.index < 12) :
    Module.finrank ℂ (CuspForm (Γ.map (Matrix.SpecialLinearGroup.mapGL ℝ)) k) = 0 :=
  have : Subsingleton (CuspForm (Γ.map (Matrix.SpecialLinearGroup.mapGL ℝ)) k) :=
    ⟨fun f g ↦ (eq_zero_of_mul_index_lt_twelve h f).trans
      (eq_zero_of_mul_index_lt_twelve h g).symm⟩
  Module.finrank_zero_of_subsingleton

end CuspForm

namespace ModularForm

/-- **The Sturm bound is positive when there is a nonzero cusp form**: if it is `0`, every cusp
form of weight `k` for `𝒢` vanishes (`CuspForm.eq_zero_of_mul_card_quotient_lt_twelve`). -/
theorem sturmBound_pos {𝒢 : Subgroup (GL (Fin 2) ℝ)} [𝒢.IsFiniteRelIndex 𝒮ℒ] {k : ℤ}
    {f : CuspForm 𝒢 k} (hf : f ≠ 0) : 0 < sturmBound 𝒢 k := by
  by_contra hB
  rw [sturmBound_def] at hB
  exact hf (CuspForm.eq_zero_of_mul_card_quotient_lt_twelve (by omega) f)

end ModularForm

namespace TauCeti

/-- **Finite-dimensionality of modular forms.** As a corollary of the Sturm bound, the space
`ModularForm 𝒢 k` is finite-dimensional over `ℂ` for any subgroup `𝒢 ≤ GL(2, ℝ)` of finite
relative index in `𝒮ℒ` with determinant-one elements and discrete strict periods. -/
instance finiteDimensional_modularForm_finiteIndex
    {𝒢 : Subgroup (GL (Fin 2) ℝ)} [𝒢.HasDetOne] [𝒢.IsFiniteRelIndex 𝒮ℒ]
    [DiscreteTopology 𝒢.strictPeriods] {k : ℤ} :
    Module.Finite ℂ (ModularForm 𝒢 k) :=
  Module.Finite.of_injective (ModularForm.sturmCoeffsₗ k) ModularForm.sturmCoeffsₗ_injective

/-- **Finite-dimensionality of cusp forms.** A cusp form is a modular form, injectively, so this
is `TauCeti.finiteDimensional_modularForm_finiteIndex` transported along
`CuspForm.toModularFormₗ`, under exactly the same hypotheses.

It is stated here rather than at its use sites because cusp-form finite-dimensionality is a
standing hypothesis of the old/new theory, not a fact local to any one argument: before this,
the two proofs in `TauCeti/NumberTheory/ModularForms/Petersson/Orthogonal.lean` that need it
each built it inline. -/
instance finiteDimensional_cuspForm_finiteIndex
    {𝒢 : Subgroup (GL (Fin 2) ℝ)} [𝒢.HasDetOne] [𝒢.IsFiniteRelIndex 𝒮ℒ]
    [DiscreteTopology 𝒢.strictPeriods] {k : ℤ} :
    Module.Finite ℂ (CuspForm 𝒢 k) :=
  Module.Finite.of_injective CuspForm.toModularFormₗ CuspForm.toModularFormₗ_injective

/-- **Independence over a subring of `ℂ`.** Cusp forms for `𝒢` of finite relative index in `𝒮ℒ`
whose `q`-expansion coefficients at the width `𝒢.strictWidthInfty` all lie in a subring `O` of `ℂ`
and that are linearly independent over `O` are linearly independent over `ℂ`. -/
theorem CuspForm.linearIndependent_of_forall_qExpansion_coeff_mem
    {𝒢 : Subgroup (GL (Fin 2) ℝ)} [𝒢.HasDetOne] [𝒢.IsFiniteRelIndex 𝒮ℒ] {k : ℤ}
    {O : Subring ℂ} {ι : Type*} {v : ι → _root_.CuspForm 𝒢 k}
    (hv : ∀ i n, (qExpansion 𝒢.strictWidthInfty (v i)).coeff n ∈ O)
    (h : LinearIndependent O v) : LinearIndependent ℂ v := by
  -- The coefficients up to the Sturm bound embed the forms into finitely many copies of `O`,
  -- compatibly with the injective map `CuspForm.sturmCoeffsₗ` into finitely many copies of `ℂ`,
  -- and vectors with entries in `O` that are independent over `O` are independent over `ℂ`
  -- (`linearIndependent_algebraMap_comp_iff`).
  let T := _root_.CuspForm.sturmCoeffsₗ (𝒢 := 𝒢) k
  -- coordinates in `O` of the forms `v i`
  let w : ι → Fin (ModularForm.sturmBound 𝒢 k) → O := fun i j ↦ ⟨_, hv i (j.val + 1)⟩
  have hTw : (fun i ↦ algebraMap O ℂ ∘ w i) = T ∘ v := by
    ext i j
    simp [T, w, Algebra.algebraMap_ofSubsemiring_apply]
  have hO : LinearIndependent O (fun i ↦ algebraMap O ℂ ∘ w i) := by
    rw [hTw]
    exact h.map' (T.restrictScalars O)
      (LinearMap.ker_eq_bot_of_injective _root_.CuspForm.sturmCoeffsₗ_injective)
  have hC : LinearIndependent ℂ (T ∘ v) := by
    rw [← hTw, linearIndependent_algebraMap_comp_iff]
    exact hO.of_comp (LinearMap.compLeft (Algebra.linearMap O ℂ) _)
  exact hC.of_comp T

/-- The **Sturm bound** of `Γ₁(N)` in weight `k`: `ModularForm.sturmBound` of `Γ₁(N)`, one less
than its `ModularForm.sturmLength`. It is `B = max 0 ⌊k [SL(2, ℤ) : Γ₁(N)] / 12⌋`
(`sturmBound_def`), so `B = 0` for `k < 0`. For `N ≠ 0`, cusp forms for `Γ₁(N)` of weight `k`
whose `q`-expansions agree in `a₁, …, a_B` are equal (`CuspForm.eq_of_sturm_bound_SL2Z`). -/
abbrev sturmBound (N : ℕ) (k : ℤ) : ℕ :=
  ModularForm.sturmBound ((CongruenceSubgroup.Gamma1 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) k

/-- The Sturm bound of `Γ₁(N)` as `⌊k [SL(2, ℤ) : Γ₁(N)] / 12⌋`, with `Int.toNat` sending a
negative numerator to `0`. -/
theorem sturmBound_def (N : ℕ) (k : ℤ) :
    sturmBound N k = (k * (CongruenceSubgroup.Gamma1 N).index).toNat / 12 := by
  rw [sturmBound, ModularForm.sturmBound_def, Subgroup.card_quotient_mapGL_eq_index]

/-- `ModularForm.sturmLength` of `Γ₁(N)` is one more than the Sturm bound `B = sturmBound N k`.
For `N ≠ 0` it is the number of coefficients `a₀, …, a_B` that determine a modular form for
`Γ₁(N)`. -/
theorem sturmLength_Gamma1 (N : ℕ) (k : ℤ) :
    ModularForm.sturmLength
      ((CongruenceSubgroup.Gamma1 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) k =
      sturmBound N k + 1 :=
  ModularForm.sturmLength_eq_sturmBound_add_one _ k

end TauCeti

end
