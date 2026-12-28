/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.DiamondOperators
public import TauCeti.NumberTheory.ModularForms.QExpansion.Basic
public import TauCeti.NumberTheory.ModularForms.QExpansion.Order
public import TauCeti.NumberTheory.ModularForms.Norm.Cusps
import TauCeti.NumberTheory.ModularForms.Cusps.Basic
import TauCeti.NumberTheory.Modular.ConjugateTranslation
import TauCeti.NumberTheory.ModularForms.QExpansion.Affine
import TauCeti.NumberTheory.ModularForms.QExpansion.BigO
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Transvection.FinTwo

/-!
# Constant terms at the cusps

For an arithmetic subgroup `Γ` of determinant one (that is, contained in `SL₂(ℝ)`) and
`γ ∈ SL₂(ℤ)`, the constant term of a modular form at the cusp
represented by `γ` is the constant coefficient of the q-expansion of `f ∣ γ`.  We package this as
a linear functional.  We index by every representative, avoiding a choice of cusp
representatives; the common vanishing condition is intrinsic.  Bundling all of them gives the
linear map `ModularForm.constantTerms` to `SL₂(ℤ) → ℂ`.

For any subgroup of finite relative index in `SL₂(ℤ)`, constant terms are also indexed by
`CuspTranslationOrbit`, using the full-coset convention. For slash-invariant forms they are
independent of the representative coset; for modular forms they equal the zeroth q-expansion
coefficients in the orbit widths.
At arithmetic determinant-one levels their common kernel is the cusp-form submodule.

The constant term at `γ` depends only on the cusp `γ ∞` and on the sign of `γ`: it is unchanged
when `γ` is multiplied on the left by an element of `Γ` or on the right by a power of
`T = [1, 1; 0, 1]`, and replacing `γ` by `-γ` multiplies it by `(-1)^k`. When `Γ` contains the
principal congruence subgroup `Γ(N)`, which is normal in `SL₂(ℤ)`, it therefore depends only on
the bottom row of `γ⁻¹` modulo `N`: for `γ = [a, b; c, d]` this row is `(-c, a)`, which encodes
the cusp `a / c` modulo `N`.

The common kernel of these functionals is exactly the cusp-form submodule.  Restricting this
statement to a nebentypus space identifies the image of `S_k(N, χ)` inside `M_k(N, χ)` with the
common kernel there.  This is the linear-algebraic interface used to compare cusp forms with
Eisenstein series through their constant terms.

## Main definitions

* `ModularForm.qExpansionAt`: the `q`-expansion at the cusp represented by an element of
  `SL₂(ℤ)`, as a linear map to power series.
* `ModularForm.constantTermAt`: the constant-term functional attached to an element of
  `SL₂(ℤ)`, the constant coefficient of `ModularForm.qExpansionAt`.
* `ModularForm.constantTerms`: all constant terms at once, as a linear map to `SL₂(ℤ) → ℂ`.
* `TauCeti.constantTermsAtDivisors`: constant terms at the divisor representatives `1/d`
  of `Γ₀(N)`, available at every nonzero level.
* `TauCeti.ModularForm.constantTermAtCuspTranslationOrbit`: the constant term indexed by a cusp
  translation orbit.

## Main results

* `ModularForm.qExpansionAt_mul`: the `q`-expansion at a cusp is multiplicative.
* `ModularForm.qExpansionAt_mul_T_zpow`: right translation of the representative by `T ʲ` twists
  the coefficient of `qⁿ` by `exp (2 π i n j / w)`, `w` the strict width at the cusp.
* `ModularForm.qExpansionAt_mul_left`, `ModularForm.qExpansionAt_neg`,
  `ModularForm.qExpansionAt_SL2Z`: the dependence of the `q`-expansion at a cusp on the
  representative, and collapse to `qExpansion 1` at level one.
* `ModularForm.qExpansionAt_diamondOp`: diamond operators act on the `q`-expansions at the
  cusps by left multiplication of cusp representatives.
* `ModularForm.exists_qExpansion_translate_eq_expand_qExpansionAt`: at a positive strict period
  `h` of the cusp, the expansion of `f ∣ γ` is `ModularForm.qExpansionAt γ f` in the
  variable `q ^ m`, where `m` is `h` divided by the width of the cusp. On a group containing
  `Γ(N)`, this compares the expansions at all cusps at the one common period `N`.
* `ModularForm.hasSum_qExpansion_translate`: on a group containing `Γ(N)`, `f ∣ γ` is the sum of
  its `q`-expansion of period `N`, a power series in `q^{1/N}`, for every `γ ∈ SL₂(ℤ)`.
* `ModularForm.exists_qExpansionAt_restrict_eq_expand`: for `Γ' ≤ Γ` the strict width at a cusp
  for `Γ'` is a multiple `m` of that for `Γ`, and the expansion of the restriction is the expansion
  in `q ^ m`.
* `ModularForm.tendsto_translate_constantTermAt`: `f ∣ γ` tends to the constant term at `i∞`.
* `ModularForm.constantTermAt_mul_left`, `ModularForm.constantTermAt_mul_T_zpow`,
  `ModularForm.constantTermAt_neg`, `ModularForm.constantTermAt_mul_of_c_eq_zero`: the
  dependence of the constant term on the representative.
* `ModularForm.constantTermAt_mul`: the constant term at a cusp is multiplicative.
* `ModularForm.constantTermAt_eq_zero_of_odd`: in odd weight the constant term vanishes at a cusp
  whose stabilizer in `Γ` contains a conjugate of some `-Tʲ`, such as an irregular cusp.
* `ModularForm.constantTermAt_diamondOp`: diamond operators act on constant terms by left
  multiplication of cusp representatives.
* `ModularForm.nebentypusConstantTermSubspace`: functions on cusp representatives that
  transform with a fixed nebentypus under `Γ₀(N)`.
* `ModularForm.constantTermAt_eq_of_vecMul_inv_eq`: on a group containing `Γ(N)`, the constant
  term at `γ` depends only on the bottom row of `γ⁻¹` modulo `N`.
* `ModularForm.mem_cuspFormSubmodule_iff_constantTermAt_eq_zero`: a modular form is cuspidal if
  and only if every translated constant term vanishes.
* `ModularForm.ker_constantTerms`: the kernel of `constantTerms` is the cusp-form submodule.
* `TauCeti.ModularForm.constantTermAtCuspTranslationOrbit_mk_mapGL`: identifies an integral
  coset's orbit constant term with the constant term at the cusp represented by the inverse matrix.
* `ModularForm.constantTermAtCuspTranslationOrbit_mul`: the constant term at a cusp translation
  orbit is multiplicative.
* `TauCeti.ModularForm.mem_cuspFormSubmodule_iff_constantTermAtCuspTranslationOrbit_eq_zero`:
  a modular form is cuspidal if and only if all its cusp translation orbit constant terms vanish.
* `TauCeti.mem_range_cuspToModFormCharSpace_iff_constantTermAt_eq_zero`: the same
  characterization inside a nebentypus space.
* `TauCeti.range_cuspToModFormCharSpace_eq_ker_constantTerms`: the image of `S_k(N, χ)` in
  `M_k(N, χ)` is the kernel of `constantTerms` restricted to `M_k(N, χ)`.

## References

* [F. Diamond and J. Shurman, *A First Course in Modular Forms*][diamondshurman2005], §3.1.
-/

public section

noncomputable section

open Complex CongruenceSubgroup Filter Matrix Matrix.SpecialLinearGroup ModularForm OnePoint TauCeti
  UpperHalfPlane
open scoped CongruenceSubgroup MatrixGroups Pointwise Topology

section CuspTranslationOrbits

open UpperHalfPlane Filter Function SlashInvariantForm
open scoped MatrixGroups Topology ModularForm

namespace TauCeti.ModularForm

variable {𝒢 : Subgroup (GL (Fin 2) ℝ)} [𝒢.IsFiniteRelIndex 𝒮ℒ]
variable {F : Type*} [FunLike F ℍ ℂ] {k : ℤ}

section SlashInvariant

variable [SlashInvariantFormClass F 𝒢 k]

/-- The constant term at a cusp translation orbit, computed from the chosen coset
representative `c.out`. -/
def constantTermAtCuspTranslationOrbit (f : F) (c : CuspTranslationOrbit 𝒢) : ℂ :=
  valueAtInfty (quotientFunc f c.out)

omit [𝒢.IsFiniteRelIndex 𝒮ℒ] in
/-- The defining expression for the constant term at a cusp translation orbit. -/
theorem constantTermAtCuspTranslationOrbit_def (f : F) (c : CuspTranslationOrbit 𝒢) :
    constantTermAtCuspTranslationOrbit f c = valueAtInfty (quotientFunc f c.out) := (rfl)

omit [𝒢.IsFiniteRelIndex 𝒮ℒ] in
/-- The constant term may be read at any coset representing the cusp translation orbit. -/
@[simp]
theorem constantTermAtCuspTranslationOrbit_mk (f : F)
    (q : 𝒮ℒ ⧸ 𝒢.subgroupOf 𝒮ℒ) :
    constantTermAtCuspTranslationOrbit f (⟦q⟧ : CuspTranslationOrbit 𝒢) =
      valueAtInfty (quotientFunc f q) := by
  obtain ⟨h, hh⟩ := (MulAction.orbitRel_apply (G := Subgroup.zpowers TSL)).mp
    (Quotient.eq.mp (Quotient.out_eq (⟦q⟧ : CuspTranslationOrbit 𝒢)))
  obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp h.property
  have heq : TSL ^ j • q = (⟦q⟧ : CuspTranslationOrbit 𝒢).out := by
    simpa only [hj, Subgroup.smul_def] using hh
  rw [constantTermAtCuspTranslationOrbit_def, ← heq]
  exact valueAtInfty_quotientFunc_TSL_zpow_smul f q j

end SlashInvariant

variable [ModularFormClass F 𝒢 k]

/-- The constant term is the zeroth coefficient in the orbit's own width parameter. -/
theorem constantTermAtCuspTranslationOrbit_eq_qExpansion_coeff_zero (f : F)
    (c : CuspTranslationOrbit 𝒢) :
    constantTermAtCuspTranslationOrbit f c =
      (qExpansion (cuspTranslationOrbitWidth c : ℝ) (quotientFunc f c.out)).coeff 0 := by
  have hw : (0 : ℝ) < cuspTranslationOrbitWidth c := by
    exact_mod_cast cuspTranslationOrbitWidth_pos c
  have hper := periodic_quotientFunc_out f c
  have hana := analyticAt_cuspFunction_zero hw hper
    (TauCeti.SlashInvariantForm.mdifferentiable_quotientFunc f c.out)
    (TauCeti.SlashInvariantForm.isBoundedAtImInfty_quotientFunc f c.out)
  rw [qExpansion_coeff_zero hw hana hper, constantTermAtCuspTranslationOrbit_def]

end TauCeti.ModularForm

end CuspTranslationOrbits

namespace ModularForm

variable {Γ : Subgroup (GL (Fin 2) ℝ)} {k : ℤ}

private local instance isArithmeticConjMapGL [Γ.IsArithmetic] (γ : SL(2, ℤ)) :
    (ConjAct.toConjAct (mapGL ℝ γ)⁻¹ • Γ).IsArithmetic := by
  simpa [← (Rat.castHom ℝ).algebraMap_toAlgebra, map_inv, map_mapGL]
    using Subgroup.IsArithmetic.conj Γ (mapGL ℚ γ)⁻¹

variable [Γ.HasDetOne] [Γ.IsArithmetic]

/-- The `q`-expansion of `f` at the cusp represented by `γ ∈ SL₂(ℤ)`, as a linear map.

It is the `q`-expansion of the translate `f ∣ γ`, in the canonical strict width at infinity of
the conjugated arithmetic subgroup. -/
def qExpansionAt (γ : SL(2, ℤ)) : ModularForm Γ k →ₗ[ℂ] PowerSeries ℂ :=
  let Γγ := ConjAct.toConjAct (mapGL ℝ γ)⁻¹ • Γ
  (TauCeti.ModularForm.qExpansionLinearMap
      (Γγ.strictWidthInfty_pos_iff.mpr Fact.out) Γγ.strictWidthInfty_mem_strictPeriods k).comp
    (translateₗ (mapGL ℝ γ) (by simp))

/-- The `q`-expansion at the cusp represented by `γ` is the `q`-expansion of the translate. -/
lemma qExpansionAt_apply (γ : SL(2, ℤ)) (f : ModularForm Γ k) :
    qExpansionAt γ f =
      qExpansion (ConjAct.toConjAct (mapGL ℝ γ)⁻¹ • Γ).strictWidthInfty
        (translate f (mapGL ℝ γ)) := by
  rw [qExpansionAt, LinearMap.comp_apply, TauCeti.ModularForm.qExpansionLinearMap_apply,
    translateₗ_apply]

/-- At the identity representative, the `q`-expansion at the cusp is the `q`-expansion at `∞`. -/
@[simp]
lemma qExpansionAt_one (f : ModularForm Γ k) :
    qExpansionAt 1 f = qExpansion Γ.strictWidthInfty f := by
  simp only [qExpansionAt_apply, coe_translate, map_one, inv_one, one_smul,
    SlashAction.slash_one]

/-- The `q`-expansion at a cusp is multiplicative: the expansion of a product of forms of
weights `k₁` and `k₂` is the product of their expansions. -/
theorem qExpansionAt_mul {k₁ k₂ : ℤ} (γ : SL(2, ℤ)) (f : ModularForm Γ k₁)
    (g : ModularForm Γ k₂) : qExpansionAt γ (f.mul g) = qExpansionAt γ f * qExpansionAt γ g := by
  let Γγ := ConjAct.toConjAct (mapGL ℝ γ)⁻¹ • Γ
  have hprod : ⇑(translate (f.mul g) (mapGL ℝ γ)) =
      ⇑(translate f (mapGL ℝ γ)) * ⇑(translate g (mapGL ℝ γ)) := by
    simp only [coe_translate, coe_mul, mul_slash, det_mapGL, Units.val_one, abs_one, one_smul]
  rw [qExpansionAt_apply, qExpansionAt_apply, qExpansionAt_apply, hprod]
  exact ModularForm.qExpansion_mul_coe (Γγ.strictWidthInfty_pos_iff.mpr Fact.out)
    Γγ.strictWidthInfty_mem_strictPeriods _ _

/-- Multiplying the representative on the left by an element of `Γ` does not change the
`q`-expansion at the cusp: the conjugated subgroups and the translates both agree. -/
theorem qExpansionAt_mul_left {h : SL(2, ℤ)} (hh : mapGL ℝ h ∈ Γ) (γ : SL(2, ℤ))
    (f : ModularForm Γ k) : qExpansionAt (h * γ) f = qExpansionAt γ f := by
  have hΓ : ConjAct.toConjAct (mapGL ℝ h)⁻¹ • Γ = Γ :=
    Subgroup.conjAct_pointwise_smul_eq_self (Subgroup.le_normalizer (Γ.inv_mem hh))
  simp only [qExpansionAt_apply, coe_translate, map_mul, SlashAction.slash_mul,
    SlashInvariantFormClass.slash_action_eq f _ hh, _root_.mul_inv_rev, mul_smul, hΓ]

/-- At level one, `SL₂(ℤ)` acts transitively on the cusps with trivial slash action, so the
`q`-expansion at every representative `γ ∈ SL₂(ℤ)` is the expansion `qExpansion 1 f` at `∞`. -/
@[simp]
theorem qExpansionAt_SL2Z (γ : SL(2, ℤ)) (f : ModularForm 𝒮ℒ k) :
    qExpansionAt γ f = qExpansion 1 f := by
  have hγ : mapGL ℝ γ ∈ 𝒮ℒ := ⟨γ, rfl⟩
  rw [← mul_one γ, qExpansionAt_mul_left hγ, qExpansionAt_one, Subgroup.strictWidthInfty_SL2Z]

/-- Negating the representative multiplies the `q`-expansion at the cusp by `(-1)^k`. -/
theorem qExpansionAt_neg (γ : SL(2, ℤ)) (f : ModularForm Γ k) :
    qExpansionAt (-γ) f = (-1 : ℂ) ^ k • qExpansionAt γ f := by
  let Γγ := ConjAct.toConjAct (mapGL ℝ γ)⁻¹ • Γ
  have hneg : mapGL ℝ (-γ) = mapGL ℝ γ * (-1) := by
    rw [← mapGL_neg_one (R := ℤ), ← map_mul, mul_neg_one]
  have hΓ : ConjAct.toConjAct (-1 : GL (Fin 2) ℝ)⁻¹ • ConjAct.toConjAct (mapGL ℝ γ)⁻¹ • Γ =
      Γγ :=
    Subgroup.conjAct_pointwise_smul_eq_self (Subgroup.mem_normalizer_iff.mpr fun x ↦ by simp)
  simp only [qExpansionAt_apply, coe_translate, hneg, SlashAction.slash_mul,
    ModularForm.slash_neg_one]
  have hΓneg : ConjAct.toConjAct (mapGL ℝ γ * (-1))⁻¹ • Γ = Γγ := by
    rw [_root_.mul_inv_rev, ConjAct.toConjAct_mul, mul_smul]
    exact hΓ
  rw [hΓneg]
  -- The translate wrapper coerces to this slash action. Expose it so the public
  -- `qExpansion_smul` lemma applies without unfolding the cusp-function construction.
  change qExpansion Γγ.strictWidthInfty
    ((-1 : ℂ) ^ k • (⇑f ∣[k] mapGL ℝ γ)) = _
  exact qExpansion_smul (ModularFormClass.analyticAt_cuspFunction_zero
    (translate f (mapGL ℝ γ)) (Γγ.strictWidthInfty_pos_iff.mpr Fact.out)
    Γγ.strictWidthInfty_mem_strictPeriods) _

/-- **Right translation of the representative twists the coefficients by roots of unity.** Let `w`
be the strict width at the cusp represented by `γ`, that of `γ⁻¹ Γ γ` at `∞`. Then `γ T ʲ`
represents the same cusp with the same width, since conjugating by `T ʲ` fixes the translations,
and `f ∣ γ T ʲ` is `f ∣ γ` translated by `j`. So the coefficient of `qⁿ` in the expansion at
`γ T ʲ` is `exp (2 π i n j / w)` times that at `γ`. The twist is trivial for every `n` when `w`
divides `j`, that is, when `γ T ʲ γ⁻¹ ∈ Γ`. -/
theorem qExpansionAt_mul_T_zpow (γ : SL(2, ℤ)) (j : ℤ) (f : ModularForm Γ k) :
    qExpansionAt (γ * ModularGroup.T ^ j) f = PowerSeries.rescale
      (Function.Periodic.qParam (ConjAct.toConjAct (mapGL ℝ γ)⁻¹ • Γ).strictWidthInfty j)
      (qExpansionAt γ f) := by
  let Γγ := ConjAct.toConjAct (mapGL ℝ γ)⁻¹ • Γ
  have hT : (mapGL ℝ (ModularGroup.T ^ j) : GL (Fin 2) ℝ) 1 0 = 0 := by
    simp
  have hw : (ConjAct.toConjAct (mapGL ℝ (γ * ModularGroup.T ^ j))⁻¹ • Γ).strictWidthInfty =
      Γγ.strictWidthInfty := by
    rw [map_mul, _root_.mul_inv_rev, ConjAct.toConjAct_mul, mul_smul,
      Subgroup.strictWidthInfty_conj_of_upperTriangular _ hT]
    simp [Γγ]
  have hfun : ⇑(translate f (mapGL ℝ (γ * ModularGroup.T ^ j))) =
      fun τ ↦ (translate f (mapGL ℝ γ)) ((j : ℝ) +ᵥ τ) := by
    funext τ
    rw [coe_translate, coe_translate, map_mul, SlashAction.slash_mul]
    exact TauCeti.ModularForm.slash_T_zpow_apply k j _ τ
  rw [qExpansionAt_apply, qExpansionAt_apply, hw, hfun]
  exact TauCeti.UpperHalfPlane.qExpansion_vadd (Γγ.strictWidthInfty_pos_iff.mpr Fact.out)
    (SlashInvariantFormClass.periodic_comp_ofComplex (translate f (mapGL ℝ γ))
      Γγ.strictWidthInfty_mem_strictPeriods)
    (ModularFormClass.analyticAt_cuspFunction_zero (translate f (mapGL ℝ γ))
      (Γγ.strictWidthInfty_pos_iff.mpr Fact.out) Γγ.strictWidthInfty_mem_strictPeriods) j

/-- **The expansion at a cusp, read at a common period.** A positive strict period `h` at the
cusp represented by `γ` is a multiple `m` of the strict width there. The expansion of `f ∣ γ`
at period `h` is `qExpansionAt γ f` in the variable `q ^ m`. -/
theorem exists_qExpansion_translate_eq_expand_qExpansionAt {h : ℝ} (hh : 0 < h)
    {γ : SL(2, ℤ)} (hγ : h ∈ (ConjAct.toConjAct (mapGL ℝ γ)⁻¹ • Γ).strictPeriods)
    (f : ModularForm Γ k) : ∃ (m : ℕ) (hm : 0 < m),
      h = m * (ConjAct.toConjAct (mapGL ℝ γ)⁻¹ • Γ).strictWidthInfty ∧
      qExpansion h (translate f (mapGL ℝ γ)) = PowerSeries.expand m hm.ne' (qExpansionAt γ f) := by
  let Γγ := ConjAct.toConjAct (mapGL ℝ γ)⁻¹ • Γ
  have hw := Γγ.strictWidthInfty_pos
  obtain ⟨m, hm, hwidth⟩ := TauCeti.Subgroup.exists_pos_nat_eq_mul_strictWidthInfty hh hγ
  refine ⟨m, hm, hwidth, ?_⟩
  rw [qExpansionAt_apply, hwidth]
  exact TauCeti.qExpansion_nat_mul hw.ne' hm
    (SlashInvariantFormClass.periodic_comp_ofComplex _ Γγ.strictWidthInfty_mem_strictPeriods)
    (ModularFormClass.analyticAt_cuspFunction_zero _ hw Γγ.strictWidthInfty_mem_strictPeriods)

/-- **Expansions under restriction to a subgroup.** Let `Γ' ≤ Γ` be arithmetic, and let `w` and `w'`
be the strict widths of `γ⁻¹ Γ γ` and `γ⁻¹ Γ' γ` at `∞`. Then `w' = m w` for a positive integer
`m`, and the expansion at `γ` of `f`, regarded as a form for `Γ'`, is the expansion of `f` at `γ`
in the variable `q ^ m`, with `𝕢 w τ = (𝕢 w' τ) ^ m`. The widths need not be integers, and
`m` is the ratio of strict widths; when `-I ∈ Γ` and `-I ∉ Γ'` it can be twice the ratio of the
widths up to `±I`. -/
theorem exists_qExpansionAt_restrict_eq_expand {Γ' : Subgroup (GL (Fin 2) ℝ)} [Γ'.HasDetOne]
    [Γ'.IsArithmetic] (h : Γ' ≤ Γ) (γ : SL(2, ℤ)) (f : ModularForm Γ k) :
    ∃ (m : ℕ) (hm : 0 < m),
      (ConjAct.toConjAct (mapGL ℝ γ)⁻¹ • Γ').strictWidthInfty =
        m * (ConjAct.toConjAct (mapGL ℝ γ)⁻¹ • Γ).strictWidthInfty ∧
      qExpansionAt γ (ModularForm.restrict h f) =
        PowerSeries.expand m hm.ne' (qExpansionAt γ f) := by
  set G := ConjAct.toConjAct (mapGL ℝ γ)⁻¹ • Γ
  set G' := ConjAct.toConjAct (mapGL ℝ γ)⁻¹ • Γ'
  have hmem : G'.strictWidthInfty ∈ G.strictPeriods :=
    Subgroup.mem_strictPeriods_iff.mpr (Subgroup.pointwise_smul_le_pointwise_smul_iff.mpr h
      (Subgroup.mem_strictPeriods_iff.mp G'.strictWidthInfty_mem_strictPeriods))
  obtain ⟨m, hm, hwidth, he⟩ :=
    exists_qExpansion_translate_eq_expand_qExpansionAt G'.strictWidthInfty_pos hmem f
  have hcoe : ⇑(translate (ModularForm.restrict h f) (mapGL ℝ γ)) =
      ⇑(translate f (mapGL ℝ γ)) := by
    rw [coe_translate, coe_translate, ModularForm.coe_restrict]
  refine ⟨m, hm, hwidth, ?_⟩
  rw [qExpansionAt_apply, hcoe]
  exact he

omit [Γ.HasDetOne] [Γ.IsArithmetic] in
/-- **The expansion of `f ∣ γ` in `q^{1/N}`.** If `Γ` contains `Γ(N)`, then for every
`γ ∈ SL₂(ℤ)` the translate `f ∣ γ` is the sum of its `q`-expansion of period `N`, a power series
in `𝕢 N τ = e^(2π i τ / N)`, as `N` is a strict period of `γ⁻¹ Γ γ`
(`TauCeti.natCast_mem_strictPeriods_conjAct_of_Gamma_le`). -/
theorem hasSum_qExpansion_translate {N : ℕ} [NeZero N]
    (hΓ : (CongruenceSubgroup.Gamma N : Subgroup (GL (Fin 2) ℝ)) ≤ Γ) (γ : SL(2, ℤ))
    (f : ModularForm Γ k) (τ : ℍ) :
    HasSum (fun m ↦ (qExpansion N (translate f (mapGL ℝ γ))).coeff m *
      Function.Periodic.qParam N τ ^ m) ((⇑f ∣[k] γ) τ) := by
  have hN := natCast_mem_strictPeriods_conjAct_of_Gamma_le hΓ γ
  have hpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have : Fact (IsCusp OnePoint.infty _) := ⟨Subgroup.isCusp_of_mem_strictPeriods hpos hN⟩
  have h := ModularForm.hasSum_qExpansion (translate f (mapGL ℝ γ)) hpos hN τ
  rw [ModularForm.coe_translate] at h
  rw [ModularForm.SL_slash]
  exact h

/-- The constant term of `f` at the cusp represented by `γ ∈ SL₂(ℤ)`, as a linear functional.

It is the constant coefficient of the `q`-expansion at that cusp. -/
def constantTermAt (γ : SL(2, ℤ)) : ModularForm Γ k →ₗ[ℂ] ℂ :=
  (PowerSeries.coeff 0).comp (qExpansionAt γ)

/-- The constant term at `γ` is the constant coefficient of the `q`-expansion at `γ`. -/
lemma constantTermAt_eq_coeff_zero_qExpansionAt (γ : SL(2, ℤ)) (f : ModularForm Γ k) :
    constantTermAt γ f = (qExpansionAt γ f).coeff 0 := by
  rw [constantTermAt, LinearMap.comp_apply]

/-- The constant-term functional evaluates to the constant coefficient of the translated
q-expansion. -/
@[simp]
lemma constantTermAt_apply (γ : SL(2, ℤ)) (f : ModularForm Γ k) :
    constantTermAt γ f =
      (qExpansion (ConjAct.toConjAct (mapGL ℝ γ)⁻¹ • Γ).strictWidthInfty
        (translate f (mapGL ℝ γ))).coeff 0 := by
  rw [constantTermAt_eq_coeff_zero_qExpansionAt, qExpansionAt_apply]

/-- The constant term is the value at infinity of the translated modular form. -/
lemma constantTermAt_eq_valueAtInfty (γ : SL(2, ℤ)) (f : ModularForm Γ k) :
    constantTermAt γ f = valueAtInfty (translate f (mapGL ℝ γ)) := by
  let Γγ := ConjAct.toConjAct (mapGL ℝ γ)⁻¹ • Γ
  have hw : 0 < Γγ.strictWidthInfty := Γγ.strictWidthInfty_pos_iff.mpr Fact.out
  rw [constantTermAt_apply, qExpansion_coeff_zero hw
    (ModularFormClass.analyticAt_cuspFunction_zero (translate f (mapGL ℝ γ)) hw
      Γγ.strictWidthInfty_mem_strictPeriods)
    (SlashInvariantFormClass.periodic_comp_ofComplex (translate f (mapGL ℝ γ))
      Γγ.strictWidthInfty_mem_strictPeriods)]

/-- The translate `f ∣ γ` tends to the constant term of `f` at `γ` at `i∞`. -/
theorem tendsto_translate_constantTermAt (γ : SL(2, ℤ)) (f : ModularForm Γ k) :
    Tendsto (translate f (mapGL ℝ γ)) atImInfty (𝓝 (constantTermAt γ f)) := by
  let Γγ := ConjAct.toConjAct (mapGL ℝ γ)⁻¹ • Γ
  rw [constantTermAt_eq_valueAtInfty]
  exact TauCeti.ModularFormClass.tendsto_valueAtInfty _
    (Γγ.strictWidthInfty_pos_iff.mpr Fact.out) Γγ.strictWidthInfty_mem_strictPeriods

/-- Multiplying the representative on the left by an element of `Γ` does not change the
constant term. -/
theorem constantTermAt_mul_left {h : SL(2, ℤ)} (hh : mapGL ℝ h ∈ Γ) (γ : SL(2, ℤ))
    (f : ModularForm Γ k) : constantTermAt (h * γ) f = constantTermAt γ f := by
  rw [constantTermAt_eq_coeff_zero_qExpansionAt, constantTermAt_eq_coeff_zero_qExpansionAt,
    qExpansionAt_mul_left hh]

/-- Multiplying the representative on the right by a power of `T` does not change the constant
term: the twist `exp (2 π i n j / w)` of `ModularForm.qExpansionAt_mul_T_zpow` is `1` at `n = 0`. -/
theorem constantTermAt_mul_T_zpow (γ : SL(2, ℤ)) (j : ℤ) (f : ModularForm Γ k) :
    constantTermAt (γ * ModularGroup.T ^ j) f = constantTermAt γ f := by
  rw [constantTermAt_eq_coeff_zero_qExpansionAt, constantTermAt_eq_coeff_zero_qExpansionAt,
    qExpansionAt_mul_T_zpow, PowerSeries.coeff_rescale, pow_zero, one_mul]

/-- Negating the representative multiplies the constant term by `(-1)^k`. -/
theorem constantTermAt_neg (γ : SL(2, ℤ)) (f : ModularForm Γ k) :
    constantTermAt (-γ) f = (-1) ^ k * constantTermAt γ f := by
  rw [constantTermAt_eq_coeff_zero_qExpansionAt, constantTermAt_eq_coeff_zero_qExpansionAt,
    qExpansionAt_neg, PowerSeries.coeff_smul, smul_eq_mul]

/-- The constant term at a cusp is multiplicative: the constant term of a product of forms of
weights `k₁` and `k₂` is the product of their constant terms. -/
theorem constantTermAt_mul {k₁ k₂ : ℤ} (γ : SL(2, ℤ)) (f : ModularForm Γ k₁)
    (g : ModularForm Γ k₂) :
    constantTermAt γ (f.mul g) = constantTermAt γ f * constantTermAt γ g := by
  simp only [constantTermAt_eq_coeff_zero_qExpansionAt, qExpansionAt_mul,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul]

/-- Multiplying the representative on the right by an element `m` fixing `∞` (that is, with
vanishing lower-left entry, so `m = ±Tʲ`) multiplies the constant term by `(m₀₀)ᵏ = (±1)ᵏ`. -/
theorem constantTermAt_mul_of_c_eq_zero (γ : SL(2, ℤ)) {m : SL(2, ℤ)} (hm : m 1 0 = 0)
    (f : ModularForm Γ k) :
    constantTermAt (γ * m) f = (m 0 0 : ℂ) ^ k * constantTermAt γ f := by
  rcases TauCeti.ModularGroup.eq_T_zpow_or_eq_neg_T_zpow_of_c_eq_zero hm with h | h <;> rw [h]
  · rw [constantTermAt_mul_T_zpow]
    simp [ModularGroup.coe_T_zpow]
  · rw [mul_neg, constantTermAt_neg, constantTermAt_mul_T_zpow]
    simp [ModularGroup.coe_T_zpow]

/-- **Constant terms vanish in odd weight at a cusp fixed by a negative translation.** If `Γ`
contains `γ m γ⁻¹` for some `m` fixing `∞` with `m₀₀ = -1`, that is `m = -Tʲ`, then every modular
form of odd weight on `Γ` has constant term zero at `γ`: the constant term equals its own
negative. This covers the irregular cusps of `Γ` (`j` the width), and every cusp when `-1 ∈ Γ`
(`j = 0`). -/
theorem constantTermAt_eq_zero_of_odd {γ m : SL(2, ℤ)} (hm : mapGL ℝ (γ * m * γ⁻¹) ∈ Γ)
    (hm₁₀ : m 1 0 = 0) (hm₀₀ : m 0 0 = -1) (hk : Odd k) (f : ModularForm Γ k) :
    constantTermAt γ f = 0 := by
  have h := constantTermAt_mul_of_c_eq_zero γ hm₁₀ f
  have hγm : γ * m = γ * m * γ⁻¹ * γ := by group
  rw [hγm, constantTermAt_mul_left hm, hm₀₀,
    Int.cast_neg, Int.cast_one, hk.neg_one_zpow] at h
  linear_combination h / 2

/-- A modular form is cuspidal exactly when its constant term vanishes after every
`SL₂(ℤ)`-translate. -/
theorem mem_cuspFormSubmodule_iff_constantTermAt_eq_zero (f : ModularForm Γ k) :
    f ∈ cuspFormSubmodule Γ k ↔ ∀ γ : SL(2, ℤ), constantTermAt γ f = 0 := by
  rw [mem_cuspFormSubmodule_iff, isCuspForm_iff]
  constructor
  · intro hf γ
    rw [constantTermAt_eq_valueAtInfty]
    have hcγ : IsCusp (mapGL ℝ γ • ∞) Γ :=
      (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z Γ).mpr <| by
        rw [isCusp_SL2Z_iff']
        exact ⟨γ, rfl⟩
    exact (hf hcγ (mapGL ℝ γ) rfl).valueAtInfty_eq_zero
  · intro h c hc
    rw [OnePoint.isZeroAt_iff_forall_SL2Z
      ((Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z Γ).mp hc)]
    intro γ _
    have hcoeff := h γ
    rw [constantTermAt_eq_valueAtInfty] at hcoeff
    rw [SL_slash, ← ModularForm.coe_translate]
    exact isZeroAtImInfty_of_valueAtInfty_eq_zero (translate f (mapGL ℝ γ)) hcoeff

/-- All constant terms at once: the linear map sending `f` to `γ ↦ constantTermAt γ f`. -/
def constantTerms : ModularForm Γ k →ₗ[ℂ] SL(2, ℤ) → ℂ :=
  LinearMap.pi constantTermAt

@[simp]
lemma constantTerms_apply (f : ModularForm Γ k) (γ : SL(2, ℤ)) :
    constantTerms f γ = constantTermAt γ f := by
  rw [constantTerms, LinearMap.pi_apply]

/-- Applying a diamond operator to a modular form acts on its cusp `q`-expansions by left
multiplication of the cusp representative. The representative `g ∈ Γ₀(N)` may be any lift
of the unit indexing the diamond operator. -/
theorem qExpansionAt_diamondOp {N : ℕ} [NeZero N] (k : ℤ) (d : (ZMod N)ˣ)
    (g : ↥(CongruenceSubgroup.Gamma0 N))
    (hg : (CongruenceSubgroup.Gamma0Map N).toHomUnits g = d) (γ : SL(2, ℤ))
    (f : ModularForm ((CongruenceSubgroup.Gamma1 N).map (mapGL ℝ)) k) :
    qExpansionAt γ (diamondOp k d f) = qExpansionAt ((g : SL(2, ℤ)) * γ) f := by
  simp only [qExpansionAt_apply, coe_translate, coe_diamondOp k d g hg, map_mul,
    CongruenceSubgroup.conjAct_mapGL_mul_smul_Gamma1 g.property, SlashAction.slash_mul]

/-- Applying a diamond operator to a modular form acts on its cusp constant terms by left
multiplication of the cusp representative. The representative `g ∈ Γ₀(N)` may be any lift
of the unit indexing the diamond operator. -/
theorem constantTermAt_diamondOp {N : ℕ} [NeZero N] (k : ℤ) (d : (ZMod N)ˣ)
    (g : ↥(CongruenceSubgroup.Gamma0 N))
    (hg : (CongruenceSubgroup.Gamma0Map N).toHomUnits g = d) (γ : SL(2, ℤ))
    (f : ModularForm ((CongruenceSubgroup.Gamma1 N).map (mapGL ℝ)) k) :
    constantTermAt γ (diamondOp k d f) =
      constantTermAt ((g : SL(2, ℤ)) * γ) f := by
  rw [constantTermAt_eq_coeff_zero_qExpansionAt, constantTermAt_eq_coeff_zero_qExpansionAt,
    qExpansionAt_diamondOp k d g hg]

/-- The subspace of functions on cusp representatives that transform with nebentypus `chi`
under left multiplication by `Γ₀(N)`. This is the natural codomain for the constant terms of
forms in `M_k(N, chi)`; no right-translation or cusp-orbit relation is imposed on arbitrary
elements of this ambient function space. -/
def nebentypusConstantTermSubspace {N : ℕ} (chi : (ZMod N)ˣ →* ℂˣ) :
    Submodule ℂ (SL(2, ℤ) → ℂ) where
  carrier := {F | ∀ (g : ↥(CongruenceSubgroup.Gamma0 N)) (γ : SL(2, ℤ)),
    F ((g : SL(2, ℤ)) * γ) = (chi ((CongruenceSubgroup.Gamma0Map N).toHomUnits g) : ℂ) * F γ}
  zero_mem' := by simp
  add_mem' hF hG := by
    intro g γ
    simp only [Pi.add_apply, hF g γ, hG g γ]
    ring
  smul_mem' c F hF := by
    intro g γ
    simp only [Pi.smul_apply, smul_eq_mul, hF g γ]
    ring

/-- Membership in the nebentypus subspace of functions on cusp representatives. -/
@[simp]
theorem mem_nebentypusConstantTermSubspace {N : ℕ} (chi : (ZMod N)ˣ →* ℂˣ)
    (F : SL(2, ℤ) → ℂ) :
    F ∈ nebentypusConstantTermSubspace chi ↔
      ∀ (g : ↥(CongruenceSubgroup.Gamma0 N)) (γ : SL(2, ℤ)),
        F ((g : SL(2, ℤ)) * γ) =
          (chi ((CongruenceSubgroup.Gamma0Map N).toHomUnits g) : ℂ) * F γ :=
  Iff.rfl

/-- The cusp constant terms of a form with nebentypus `chi` transform by `chi` under left
multiplication by `Γ₀(N)`. -/
theorem constantTermAt_mul_left_of_mem_modFormCharSpace {N : ℕ} [NeZero N]
    {k : ℤ} (chi : (ZMod N)ˣ →* ℂˣ)
    {f : ModularForm ((CongruenceSubgroup.Gamma1 N).map (mapGL ℝ)) k}
    (hf : f ∈ modFormCharSpace k chi) (g : ↥(CongruenceSubgroup.Gamma0 N)) (γ : SL(2, ℤ)) :
    constantTermAt ((g : SL(2, ℤ)) * γ) f =
      (chi ((CongruenceSubgroup.Gamma0Map N).toHomUnits g) : ℂ) * constantTermAt γ f := by
  rw [← constantTermAt_diamondOp k ((CongruenceSubgroup.Gamma0Map N).toHomUnits g) g rfl,
    diamondOp_apply_of_mem_modFormCharSpace k chi _ hf, _root_.map_smul, smul_eq_mul]

/-- All cusp constant terms of a modular form with nebentypus `chi` belong to the corresponding
nebentypus subspace of boundary functions. -/
theorem constantTerms_mem_nebentypusConstantTermSubspace {N : ℕ} [NeZero N]
    {k : ℤ} (chi : (ZMod N)ˣ →* ℂˣ)
    {f : ModularForm ((CongruenceSubgroup.Gamma1 N).map (mapGL ℝ)) k}
    (hf : f ∈ modFormCharSpace k chi) :
    constantTerms f ∈ nebentypusConstantTermSubspace chi := by
  rw [mem_nebentypusConstantTermSubspace]
  intro g γ
  simp only [constantTerms_apply]
  exact constantTermAt_mul_left_of_mem_modFormCharSpace chi hf g γ

/-- The common kernel of the constant-term functionals is the cusp-form submodule. -/
theorem ker_constantTerms : LinearMap.ker (constantTerms (Γ := Γ) (k := k)) =
    cuspFormSubmodule Γ k := by
  ext f
  rw [LinearMap.mem_ker, mem_cuspFormSubmodule_iff_constantTermAt_eq_zero, funext_iff]
  simp only [constantTerms_apply, Pi.zero_apply]

/-- If `Γ` contains `Γ(N)`, the constant term at `γ` depends only on the bottom row of `γ⁻¹`
modulo `N`. For `γ = [a, b; c, d]` that row is `(-c, a)`, so the constant term depends only on the
cusp `a / c` modulo `N`. -/
theorem constantTermAt_eq_of_vecMul_inv_eq {N : ℕ} (hΓ : (Γ(N) : Subgroup (GL (Fin 2) ℝ)) ≤ Γ)
    {γ₁ γ₂ : SL(2, ℤ)}
    (h : ((![0, 1] : Fin 2 → ZMod N) ᵥ* (γ₁⁻¹ : SL(2, ℤ)) : Fin 2 → ZMod N) =
      ![0, 1] ᵥ* (γ₂⁻¹ : SL(2, ℤ))) (f : ModularForm Γ k) :
    constantTermAt γ₁ f = constantTermAt γ₂ f := by
  -- `m = γ₂⁻¹ γ₁` is `[1, j; 0, 1]` modulo `N` for `j = m 0 1`, so `m T⁻ʲ ∈ Γ(N)` and
  -- `γ₁ = (γ₂ (m T⁻ʲ) γ₂⁻¹) γ₂ Tʲ` with `γ₂ (m T⁻ʲ) γ₂⁻¹ ∈ Γ(N)` by normality.
  obtain ⟨m, hm⟩ : ∃ m : SL(2, ℤ), m = γ₂⁻¹ * γ₁ := ⟨_, rfl⟩
  have hrow (j : Fin 2) :
      (((γ₁⁻¹ : SL(2, ℤ)) 1 j : ℤ) : ZMod N) = (((γ₂⁻¹ : SL(2, ℤ)) 1 j : ℤ) : ZMod N) := by
    have := congrFun h j
    simp only [vecMul, dotProduct, Fin.sum_univ_two, cons_val_zero, cons_val_one, zero_mul,
      one_mul, zero_add, Matrix.SpecialLinearGroup.map_apply_coe,
      Matrix.map_apply, eq_intCast] at this
    exact this
  have hentry (g : SL(2, ℤ)) (j : Fin 2) : (g⁻¹ * γ₁ : SL(2, ℤ)) 1 j =
      (g⁻¹ : SL(2, ℤ)) 1 0 * γ₁ 0 j + (g⁻¹ : SL(2, ℤ)) 1 1 * γ₁ 1 j := by
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  have hm1 (j : Fin 2) : ((m 1 j : ℤ) : ZMod N) = (((1 : SL(2, ℤ)) 1 j : ℤ) : ZMod N) := by
    rw [← inv_mul_cancel γ₁, hm, hentry, hentry]
    push_cast
    rw [hrow 0, hrow 1]
  have h10 : (m 1 0 : ZMod N) = 0 := by simpa using hm1 0
  have h11 : (m 1 1 : ZMod N) = 1 := by simpa using hm1 1
  have h00 : (m 0 0 : ZMod N) = 1 := by
    have hdet := Matrix.SpecialLinearGroup.intCast_fin_two_mul_sub_mul_eq_one (R := ZMod N) m
    rw [h10, h11] at hdet
    simpa using hdet
  have hg : m * ModularGroup.T ^ (-m 0 1) ∈ Γ(N) := by
    rw [Gamma_mem]
    simp only [Matrix.SpecialLinearGroup.coe_mul, ModularGroup.coe_T_zpow, Matrix.mul_apply,
      Fin.sum_univ_two]
    simp [h00, h10, h11]
  have hγ : γ₁ = (γ₂ * (m * ModularGroup.T ^ (-m 0 1)) * γ₂⁻¹) * γ₂ *
      ModularGroup.T ^ (m 0 1) := by
    simp [hm, mul_assoc]
  rw [hγ, constantTermAt_mul_T_zpow, constantTermAt_mul_left]
  exact hΓ (Subgroup.mem_map_of_mem _ ((Gamma_normal N).conj_mem _ hg γ₂))

end ModularForm

namespace TauCeti

variable {N : ℕ}

/-- The integral matrix representing the divisor cusp `1/d` of `Γ₀(N)`. -/
def divisorCuspRep (d : N.divisors) : SL(2, ℤ) :=
  Matrix.SpecialLinearGroup.transvection (one_ne_zero : (1 : Fin 2) ≠ 0) (d.val : ℤ)

/-- The matrix entries of the representative of the divisor cusp `1/d`. -/
@[simp]
theorem coe_divisorCuspRep (d : N.divisors) :
    (divisorCuspRep d : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 0; (d.val : ℤ), 1] := by
  simp [divisorCuspRep]

variable [NeZero N] {k : ℤ} {χ : (ZMod N)ˣ →* ℂˣ}

/-- The constant terms at the cusps `1/d` indexed by the divisors of `N`. -/
def constantTermsAtDivisors :
    ModularForm ((Gamma0 N).map (mapGL ℝ)) k →ₗ[ℂ] (N.divisors → ℂ) :=
  (LinearMap.funLeft ℂ ℂ divisorCuspRep) ∘ₗ ModularForm.constantTerms

/-- Evaluation of the divisor-indexed constant-term map. -/
@[simp]
theorem constantTermsAtDivisors_apply
    (f : ModularForm ((Gamma0 N).map (mapGL ℝ)) k) (d : N.divisors) :
    constantTermsAtDivisors f d = _root_.ModularForm.constantTermAt (divisorCuspRep d) f :=
  (rfl)

/-- Inside `M_k(N, χ)`, the common kernel of the cusp constant terms is precisely the image of
`S_k(N, χ)`. -/
theorem mem_range_cuspToModFormCharSpace_iff_constantTermAt_eq_zero
    (f : modFormCharSpace k χ) :
    f ∈ LinearMap.range (cuspToModFormCharSpace k χ) ↔
      ∀ γ : SL(2, ℤ), ModularForm.constantTermAt
        (Γ := (Gamma1 N).map (mapGL ℝ)) γ (f : ModularForm _ k) = 0 := by
  rw [mem_range_cuspToModFormCharSpace_iff,
    ModularForm.mem_cuspFormSubmodule_iff_constantTermAt_eq_zero]

/-- The image of `S_k(N, χ)` in `M_k(N, χ)` is the kernel of the constant terms restricted to
`M_k(N, χ)`. -/
theorem range_cuspToModFormCharSpace_eq_ker_constantTerms :
    LinearMap.range (cuspToModFormCharSpace k χ) =
      LinearMap.ker (ModularForm.constantTerms.comp (modFormCharSpace k χ).subtype) := by
  ext f
  rw [mem_range_cuspToModFormCharSpace_iff_constantTermAt_eq_zero, LinearMap.mem_ker,
    funext_iff]
  simp only [LinearMap.comp_apply, Submodule.subtype_apply, ModularForm.constantTerms_apply,
    Pi.zero_apply]

end TauCeti

namespace TauCeti.ModularForm

open _root_.ModularForm _root_.Matrix.SpecialLinearGroup
open UpperHalfPlane _root_.SlashInvariantForm
open scoped MatrixGroups ModularForm

variable {𝒢 : Subgroup (GL (Fin 2) ℝ)} [𝒢.IsArithmetic] [𝒢.HasDetOne] {k : ℤ}

/-- The constant term at the orbit of an integral matrix coset is the constant term at the
cusp represented by its inverse. -/
@[simp high]
theorem constantTermAtCuspTranslationOrbit_mk_mapGL {f : ModularForm 𝒢 k} {γ : SL(2, ℤ)} :
    TauCeti.ModularForm.constantTermAtCuspTranslationOrbit f
        (⟦(QuotientGroup.mk ((mapGL ℝ).rangeRestrict γ) :
          𝒮ℒ ⧸ 𝒢.subgroupOf 𝒮ℒ)⟧ : CuspTranslationOrbit 𝒢) = constantTermAt γ⁻¹ f := by
  rw [constantTermAtCuspTranslationOrbit_mk, quotientFunc_mk,
    constantTermAt_eq_valueAtInfty, _root_.ModularForm.coe_translate,
    MonoidHom.coe_rangeRestrict, map_inv]

/-- A modular form is cuspidal exactly when its constant terms at all cusp translation
orbits vanish. -/
theorem mem_cuspFormSubmodule_iff_constantTermAtCuspTranslationOrbit_eq_zero
    {f : ModularForm 𝒢 k} :
    f ∈ cuspFormSubmodule 𝒢 k ↔
      ∀ c : CuspTranslationOrbit 𝒢,
        TauCeti.ModularForm.constantTermAtCuspTranslationOrbit f c = 0 := by
  rw [mem_cuspFormSubmodule_iff_constantTermAt_eq_zero]
  constructor
  · intro hf c
    induction c using CuspTranslationOrbit.induction_on with
    | h γ =>
      rw [constantTermAtCuspTranslationOrbit_mk_mapGL]
      exact hf γ⁻¹
  · intro hf γ
    simpa only [constantTermAtCuspTranslationOrbit_mk_mapGL, inv_inv] using
      hf (⟦(QuotientGroup.mk ((mapGL ℝ).rangeRestrict γ⁻¹) :
        𝒮ℒ ⧸ 𝒢.subgroupOf 𝒮ℒ)⟧ : CuspTranslationOrbit 𝒢)

end TauCeti.ModularForm

namespace ModularForm

open TauCeti.ModularForm Matrix.SpecialLinearGroup
open scoped MatrixGroups

variable {𝒢 : Subgroup (GL (Fin 2) ℝ)} [𝒢.IsArithmetic] [𝒢.HasDetOne]

/-- The constant term at a cusp translation orbit is multiplicative: the constant term of a
product of forms of weights `k₁` and `k₂` is the product of their constant terms. -/
@[simp]
theorem constantTermAtCuspTranslationOrbit_mul {k₁ k₂ : ℤ} (f : ModularForm 𝒢 k₁)
    (g : ModularForm 𝒢 k₂) (c : CuspTranslationOrbit 𝒢) :
    constantTermAtCuspTranslationOrbit (f.mul g) c =
      constantTermAtCuspTranslationOrbit f c * constantTermAtCuspTranslationOrbit g c := by
  induction c using CuspTranslationOrbit.induction_on with
  | h γ => simp only [constantTermAtCuspTranslationOrbit_mk_mapGL, constantTermAt_mul]

end ModularForm
