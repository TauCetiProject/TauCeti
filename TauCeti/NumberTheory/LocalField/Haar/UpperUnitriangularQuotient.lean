/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.GroupAction.OrbitRelQuotient
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.Quotient
public import TauCeti.MeasureTheory.Constructions.BorelSpace.OrbitQuotient
public import TauCeti.MeasureTheory.Measure.Haar.DistribChar.AbsDet
public import TauCeti.NumberTheory.HeckeRing.GLn.LocalField
public import TauCeti.NumberTheory.LocalField.Uniformizer
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.SpecificLimits.BilateralGeometric
import TauCeti.Data.Int.Sign
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.NumberTheory.LocalField.Haar.Character
import TauCeti.NumberTheory.LocalField.Topology
import TauCeti.NumberTheory.LocalField.Units.Shell
import TauCeti.Topology.Algebra.InfiniteSum.ENNReal
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Diagonal

/-!
# Integration on `N \ GL_m(F)` over the cells of the Iwasawa decomposition

Let `F` be a nonarchimedean local field with uniformizer `π`, `K = GL_m(𝒪[F])`, and `N` the group of
upper unitriangular matrices. By the Iwasawa decomposition, `N \ GL_m(F)` is the union of the
compact cells `N π^a K`, for `a ∈ ℤ^m` and `π^a = diag(π^{a₁}, …, π^{a_m})`. This file bounds the
measure of the cells for a `GL_m(F)`-invariant measure and deduces a criterion for the finiteness of
integrals over `N \ GL_m(F)`.

The measure of `N π^a K` is a constant times the value at `π^a` of the modular character of the
Borel subgroup. The bound here, `C ^ (∑ᵢ |aᵢ|)`, is weaker. It only uses the invariance: a compact
set containing all `π^e K`, for `e` with entries `-1`, `0` and `1`, is covered by finitely many
translates `K g`, so the measure of `N π^{a + e} K` is at most a constant times that of `N π^a K`.

## Main definitions

* `TauCeti.UpperUnitriangularQuotient.iwasawaCell π a`: the cell `N π^a K`.

## Main results

* `TauCeti.UpperUnitriangularQuotient.iUnion_iwasawaCell`: the cells cover `N \ GL_m(F)`.
* `TauCeti.UpperUnitriangularQuotient.exists_forall_measure_iwasawaCell_le`: the growth of the
  measure of the cells.
* `TauCeti.UpperUnitriangularQuotient.exists_forall_lintegral_lt_top_of_lt`: a function on
  `N \ GL_m(F)` that is supported on cells with `aᵢ` bounded below and is `O(M ^ |a| |det| ^ σ)` has
  a finite integral for large `σ`.

## References

* J. W. Cogdell, *Lectures on L-functions, converse theorems, and functoriality for GLₙ*, in
  *Lectures on Automorphic L-functions*, Fields Institute Monographs 20 (2004), Lecture 6.
-/

public section

open HeckeRing.GLn Matrix MeasureTheory Measure ValuativeRel
open scoped ENNReal NNReal Pointwise Topology

namespace TauCeti.UpperUnitriangularQuotient

variable {m F : Type*} [Fintype m] [LinearOrder m] [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- The cell `N π^a K` of `N \ GL_m(F)`, for `K = GL_m(𝒪[F])` and
`π^a = diag(π^{a₁}, …, π^{a_m})`. -/
noncomputable def iwasawaCell (π : Fˣ) (a : m → ℤ) : Set (UpperUnitriangularQuotient m F) :=
  (fun k : GL m F ↦ Quotient.mk _ (GeneralLinearGroup.diagonal (fun i ↦ π ^ a i) * k)) ''
    (integralGL 𝒪[F] F m : Set (GL m F))

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem mem_iwasawaCell {π : Fˣ} {a : m → ℤ} {q : UpperUnitriangularQuotient m F} :
    q ∈ iwasawaCell π a ↔ ∃ k ∈ integralGL 𝒪[F] F m,
      Quotient.mk _ (GeneralLinearGroup.diagonal (fun i ↦ π ^ a i) * k) = q :=
  Iff.rfl

/-- The cells are compact. -/
theorem isCompact_iwasawaCell (π : Fˣ) (a : m → ℤ) : IsCompact (iwasawaCell π a) :=
  (isCompact_integralGL_integer F m).image
    (continuous_quot_mk.comp (continuous_const_mul _))

/-- **The Iwasawa decomposition of `N \ GL_m(F)`**: the cells cover the quotient. -/
theorem iUnion_iwasawaCell {π : Fˣ} (hπ : IsUniformizer F π) :
    ⋃ a : m → ℤ, iwasawaCell π a = Set.univ := by
  refine Set.eq_univ_of_forall fun q ↦ ?_
  induction q using Quotient.inductionOn with | _ g
  obtain ⟨u, hu, t, k, hk, rfl⟩ := exists_eq_mul_diagonal_mul_mem_integralGL g
  -- Move the unit parts of the diagonal entries into `k`.
  let a (i : m) : ℤ := (normalizedValuation F (t i)).toAdd
  let s (i : m) : Fˣ := t i / π ^ a i
  have hs : GeneralLinearGroup.diagonal s ∈ integralGL 𝒪[F] F m := by
    have hv (i) : (normalizedValuation F (s i)).toAdd = 0 := by
      rw [map_div, normalizedValuation_zpow_of_eq_ofAdd_one ((isUniformizer_def π).1 hπ)]
      simp [a]
    have hmem (r : m → Fˣ) (hr : ∀ i, (normalizedValuation F (r i)).toAdd = 0) (i j : m) :
        (GeneralLinearGroup.diagonal r : Matrix m m F) i j ∈ 𝒪[F] := by
      rw [GeneralLinearGroup.coe_diagonal_apply, diagonal_apply]
      split_ifs
      · rw [Valuation.mem_integer_iff, valuation_eq_uniformizer_zpow, hr, zpow_zero]
      · exact zero_mem _
    rw [integralGL, GeneralLinearGroup.mem_range_map_iff_of_injective Subtype.val_injective]
    refine ⟨fun i j ↦ ⟨⟨_, hmem s hv i j⟩, rfl⟩, fun i j ↦ ?_⟩
    rw [← map_inv]
    exact ⟨⟨_, hmem s⁻¹ (fun i ↦ by simp [hv]) i j⟩, rfl⟩
  refine Set.mem_iUnion.2 ⟨a, _, mul_mem hs hk, Quotient.sound ⟨⟨u, hu⟩⁻¹, ?_⟩⟩
  have : (fun i ↦ π ^ a i) * s = t := funext fun i ↦ mul_div_cancel _ _
  rw [← this, map_mul]
  simp only [Subgroup.smul_def, smul_eq_mul, Subgroup.coe_inv]
  group

variable [MeasurableSpace (GL m F)]

/-- **Growth of the measure of the cells.** For a `GL_m(F)`-invariant measure on `N \ GL_m(F)`, the
measure of the cell of `a` is at most `B ^ N` times that of the cell of `0`, if `|aᵢ| ≤ N` for
every `i`. -/
theorem exists_forall_measure_iwasawaCell_le {π : Fˣ} (hπ : IsUniformizer F π)
    (ρ : Measure (UpperUnitriangularQuotient m F))
    [SMulInvariantMeasure (GL m F)ᵐᵒᵖ (UpperUnitriangularQuotient m F) ρ] :
    ∃ B : ℝ≥0, ∀ (a : m → ℤ) (N : ℕ), (∀ i, (a i).natAbs ≤ N) →
      ρ (iwasawaCell π a) ≤ (B : ℝ≥0∞) ^ N * ρ (iwasawaCell π 0) := by
  have hKo := isOpen_integralGL_integer F m
  have hS : IsCompact ((GeneralLinearGroup.diagonal '' Set.univ.pi fun _ : m ↦
      ⋃ k ∈ Set.Icc (-1 : ℤ) 1, valuationShell F k) * (integralGL 𝒪[F] F m : Set (GL m F))) :=
    ((isCompact_univ_pi fun _ ↦ (Set.finite_Icc _ _).isCompact_biUnion fun k _ ↦
      isCompact_valuationShell k).image continuous_diagGL).mul
        (isCompact_integralGL_integer F m)
  -- Finitely many right translates of the maximal compact subgroup cover this compact set.
  obtain ⟨J, -, hJ⟩ := hS.elim_nhds_subcover (fun g ↦ (· * g⁻¹) ⁻¹' (integralGL 𝒪[F] F m : Set _))
    fun g _ ↦ (hKo.preimage (continuous_mul_const g⁻¹)).mem_nhds
      (by rw [Set.mem_preimage, mul_inv_cancel]; exact one_mem _)
  refine ⟨J.card, fun a N hN ↦ Int.le_pow_mul_apply_zero_of_forall_sub_sign (p := fun _ ↦ True)
    (G := fun a ↦ ρ (iwasawaCell π a)) (fun _ _ ↦ trivial) zero_le (fun a _ ↦ ?_) trivial hN⟩
  have hsub : iwasawaCell π a ⊆
      ⋃ j ∈ J, MulOpposite.op j • iwasawaCell π fun i ↦ a i - (a i).sign := by
    rintro _ ⟨k, hk, rfl⟩
    have hmem := hJ (Set.mul_mem_mul (Set.mem_image_of_mem GeneralLinearGroup.diagonal
      (x := fun i ↦ π ^ (a i).sign) (Set.mem_univ_pi.2 fun i ↦ Set.mem_iUnion₂.2
        ⟨(a i).sign, ?_, mem_valuationShell.2 ?_⟩)) hk)
    · obtain ⟨j, hj, hjk⟩ := Set.mem_iUnion₂.1 hmem
      refine Set.mem_iUnion₂.2 ⟨j, hj, _, ⟨_, hjk, rfl⟩, ?_⟩
      have : (fun i ↦ π ^ a i) = (fun i ↦ π ^ (a i - (a i).sign)) * fun i ↦ π ^ (a i).sign :=
        funext fun i ↦ by rw [Pi.mul_apply, ← _root_.zpow_add, sub_add_cancel]
      rw [this, map_mul]
      refine congr_arg (Quotient.mk _) ?_
      simp only [MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
      group
    · rcases Int.sign_trichotomy (a i) with h | h | h <;> simp [h]
    · rw [normalizedValuation_zpow_of_eq_ofAdd_one ((isUniformizer_def π).1 hπ), toAdd_ofAdd]
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans_eq ?_)
  simp

/-- For a `GL_m(F)`-invariant measure that is finite on compact sets, there is a constant `B` such
that a function on `N \ GL_m(F)` has a finite integral if on the cell of `a` it vanishes unless
`c ≤ aᵢ` for every `i`, and is at most a constant times `∏ᵢ M ^ |aᵢ| w ^ aᵢ`, with `B M w < 1`. -/
theorem exists_forall_lintegral_lt_top {π : Fˣ} (hπ : IsUniformizer F π)
    (ρ : Measure (UpperUnitriangularQuotient m F)) [IsFiniteMeasureOnCompacts ρ]
    [SMulInvariantMeasure (GL m F)ᵐᵒᵖ (UpperUnitriangularQuotient m F) ρ] :
    ∃ B : ℝ≥0, ∀ {M w : ℝ≥0}, B * M * w < 1 → ∀ (c : ℤ) {A : ℝ≥0∞}, A ≠ ∞ →
      ∀ f : UpperUnitriangularQuotient m F → ℝ≥0∞,
        (∀ (a : m → ℤ), ∀ k ∈ integralGL 𝒪[F] F m,
          f (Quotient.mk _ (GeneralLinearGroup.diagonal (fun i ↦ π ^ a i) * k)) ≤
            A * ∏ i, if c ≤ a i then ((M ^ (a i).natAbs * w ^ a i : ℝ≥0) : ℝ≥0∞) else 0) →
        ∫⁻ q, f q ∂ρ < ∞ := by
  obtain ⟨B, hB⟩ := exists_forall_measure_iwasawaCell_le hπ ρ
  refine ⟨max B 1, fun {M w} hw c A hA f hf ↦ ?_⟩
  have hprod (a : m → ℤ) :
      (∏ i, if c ≤ a i then ((M ^ (a i).natAbs * w ^ a i : ℝ≥0) : ℝ≥0∞) else 0) *
        ((max B 1 : ℝ≥0) : ℝ≥0∞) ^ ∑ i, (a i).natAbs =
        ∏ i, if c ≤ a i then (((max B 1 * M) ^ (a i).natAbs * w ^ a i : ℝ≥0) : ℝ≥0∞) else 0 := by
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    split_ifs
    · push_cast [mul_pow]
      ring
    · simp
  calc ∫⁻ q, f q ∂ρ = ∫⁻ q in ⋃ a : m → ℤ, iwasawaCell π a, f q ∂ρ := by
        rw [iUnion_iwasawaCell hπ, Measure.restrict_univ]
    _ ≤ ∑' a : m → ℤ, ∫⁻ q in iwasawaCell π a, f q ∂ρ := lintegral_iUnion_le _ _
    _ ≤ ∑' a : m → ℤ, A * ρ (iwasawaCell π 0) * ∏ i,
          if c ≤ a i then (((max B 1 * M) ^ (a i).natAbs * w ^ a i : ℝ≥0) : ℝ≥0∞) else 0 := by
        refine tsum_le_tsum fun a ↦ ?_
        rw [← hprod]
        refine (setLIntegral_mono measurable_const (g := fun _ ↦ A * ∏ i,
          if c ≤ a i then ((M ^ (a i).natAbs * w ^ a i : ℝ≥0) : ℝ≥0∞) else 0) ?_).trans ?_
        · rintro _ ⟨k, hk, rfl⟩
          exact hf a k hk
        · rw [setLIntegral_const]
          calc _ ≤ _ := mul_le_mul_right ((hB a _ fun i ↦ Finset.single_le_sum
                (f := fun i ↦ (a i).natAbs) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans
                (mul_le_mul_left (pow_le_pow_left (ENNReal.coe_le_coe.2 (le_max_left B 1)) _) _)) _
            _ = _ := by ring
    _ = A * ρ (iwasawaCell π 0) * ∏ _i : m, ∑' k : ℤ,
          if c ≤ k then (((max B 1 * M) ^ k.natAbs * w ^ k : ℝ≥0) : ℝ≥0∞) else 0 := by
        rw [ENNReal.tsum_mul_left, ENNReal.prod_tsum]
    _ < ∞ := ENNReal.mul_lt_top (ENNReal.mul_lt_top hA.lt_top
        (isCompact_iwasawaCell π 0).measure_lt_top)
          (ENNReal.prod_lt_top fun _ _ ↦ tsum_ite_pow_natAbs_mul_zpow_lt_top hw c)

omit [MeasurableSpace (GL m F)] in
/-- The determinant of a matrix in `GL_m(𝒪[F])` has absolute value `1`. -/
theorem absDet_eq_one_of_mem_integralGL {k : GL m F} (hk : k ∈ integralGL 𝒪[F] F m) :
    GeneralLinearGroup.absDet k = 1 := by
  obtain ⟨k, rfl⟩ := hk
  rw [GeneralLinearGroup.absDet_apply, distribHaarChar_eq_one_iff, GeneralLinearGroup.map_det]
  exact (Valuation.integer.integers (valuation F)).valuation_unit _

/-- **Convergence for large exponents.** For a `GL_m(F)`-invariant measure on `N \ GL_m(F)` that is
finite on compact sets and every `M`, there is an `α` with the following property for `σ > α`. A
function that vanishes on the cell of `a` unless `c ≤ aᵢ` for every `i`, and is at most a constant
times `M ^ (∑ᵢ |aᵢ|) |det π^a| ^ σ` on this cell, has a finite integral. -/
theorem exists_forall_lintegral_lt_top_of_lt {π : Fˣ}
    (hπ : IsUniformizer F π) (ρ : Measure (UpperUnitriangularQuotient m F))
    [IsFiniteMeasureOnCompacts ρ]
    [SMulInvariantMeasure (GL m F)ᵐᵒᵖ (UpperUnitriangularQuotient m F) ρ] (M : ℝ≥0) :
    ∃ α : ℝ, ∀ σ, α < σ → ∀ f : UpperUnitriangularQuotient m F → ℝ≥0∞,
      (∃ (c : ℤ) (A : ℝ≥0), ∀ (a : m → ℤ), ∀ k ∈ integralGL 𝒪[F] F m,
        f (Quotient.mk _ (GeneralLinearGroup.diagonal (fun i ↦ π ^ a i) * k)) ≠ 0 →
          (∀ i, c ≤ a i) ∧
          f (Quotient.mk _ (GeneralLinearGroup.diagonal (fun i ↦ π ^ a i) * k)) ≤
            ((A * M ^ (∑ i, (a i).natAbs) * GeneralLinearGroup.absDet
              (GeneralLinearGroup.diagonal fun i ↦ π ^ a i) ^ σ : ℝ≥0) : ℝ≥0∞)) →
      ∫⁻ q, f q ∂ρ < ∞ := by
  obtain ⟨B, h⟩ := exists_forall_lintegral_lt_top hπ ρ
  set w := distribHaarChar F π with hw
  have hw1 : w < 1 := by
    rw [hw, distribHaarChar_of_isUniformizer hπ]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast Finite.one_lt_card)
  obtain ⟨α, hα⟩ : ∃ α : ℝ, ∀ σ, α ≤ σ → B * M * w ^ σ < 1 := by
    have h := ((tendsto_rpow_atTop_of_base_lt_one (w : ℝ) (by linarith [w.coe_nonneg])
      (by exact_mod_cast hw1)).const_mul ((B * M : ℝ≥0) : ℝ)).eventually_lt_const (u := 1) (by simp)
    exact Filter.eventually_atTop.1 (by exact_mod_cast h)
  refine ⟨α, fun σ hσ f ⟨c, A, hf⟩ ↦ h (hα σ hσ.le) c (A := A) ENNReal.coe_ne_top f fun a k hk ↦ ?_⟩
  by_cases h0 : f (Quotient.mk _ (GeneralLinearGroup.diagonal (fun i ↦ π ^ a i) * k)) = 0
  · rw [h0]
    exact zero_le
  obtain ⟨hc, hle⟩ := hf a k hk h0
  refine hle.trans_eq ?_
  simp only [hc, ↓reduceIte]
  simp only [GeneralLinearGroup.absDet_diagonal, map_zpow]
  rw [← hw, ← ENNReal.ofNNReal_finsetProd, ← ENNReal.coe_mul,
    Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, mul_assoc, ← NNReal.finsetProd_rpow]
  simp only [← NNReal.rpow_intCast, ← NNReal.rpow_mul, mul_comm]

end TauCeti.UpperUnitriangularQuotient
