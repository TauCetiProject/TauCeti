/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.GroupAction.OrbitRelQuotient
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.ModulusChar
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.Quotient
public import TauCeti.MeasureTheory.Measure.Haar.DistribChar.AbsDet
public import TauCeti.NumberTheory.HeckeRing.GLn.LocalField
public import TauCeti.NumberTheory.LocalField.Uniformizer
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.NNRat.BigOperators
import TauCeti.Algebra.BigOperators.ZPow
import TauCeti.Analysis.SpecificLimits.BilateralGeometric
import TauCeti.Data.Int.Sign
import TauCeti.MeasureTheory.Group.ModularCharacter.GeneralLinearGroup
import TauCeti.MeasureTheory.Integral.Bochner.Set
import TauCeti.MeasureTheory.Measure.Haar.NormalizerConj
import TauCeti.NumberTheory.HeckeRing.GLn.UnitriangularCosets
import TauCeti.NumberTheory.HeckeRing.GLn.ValuationSubring
import TauCeti.NumberTheory.LocalField.Haar.Character
import TauCeti.NumberTheory.LocalField.Haar.Parabolic.Modulus
import TauCeti.RingTheory.Valuation.ValuativeRel.ResidueCard
import TauCeti.Topology.Algebra.GroupAction.Quotient
import TauCeti.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Integration on `N \ GL_m(F)` over the cells of the Iwasawa decomposition

Let `F` be a nonarchimedean local field with uniformizer `π`, `K = GL_m(𝒪[F])`, and `N` the group of
upper unitriangular matrices. By the Iwasawa decomposition, `N \ GL_m(F)` is the union of the
compact cells `N π^a K`, for `a ∈ ℤ^m` and `π^a = diag(π^{a₁}, …, π^{a_m})`. This file computes the
measure of the cells for a `GL_m(F)`-invariant measure, writes the integral of a function that is
constant on the cells as a sum over `ℤ^m`, and proves a criterion for the finiteness of integrals
over `N \ GL_m(F)`.

The measure of `N π^a K` is that of `N K` times `∏_{i < j} |π| ^ (aⱼ - aᵢ)`, the inverse of the
value at `π^a` of the modular character `b ↦ |det Ad b|` of the Borel subgroup. The criterion for
finiteness only needs the weaker bound `C ^ (∑ᵢ |aᵢ|)`, which follows directly from the invariance,
for any `σ`-algebra on `GL_m(F)`: a compact set containing all `π^e K`, for `e` with entries `-1`,
`0` and `1`, is covered by finitely many translates `K g`, so the measure of `N π^{a + e} K` is at
most a constant times that of `N π^a K`.

## Main definitions

* `TauCeti.UpperUnitriangularQuotient.iwasawaCell π a`: the cell `N π^a K`.

## Main results

* `TauCeti.UpperUnitriangularQuotient.iwasawaCell_zero`: the cell of `0` is `N K`.
* `TauCeti.UpperUnitriangularQuotient.isCompact_iwasawaCell`,
  `TauCeti.UpperUnitriangularQuotient.isOpen_iwasawaCell`: the cells are compact and open.
* `TauCeti.UpperUnitriangularQuotient.iUnion_iwasawaCell`: the cells cover `N \ GL_m(F)`.
* `TauCeti.UpperUnitriangularQuotient.pairwise_disjoint_iwasawaCell`: different cells are disjoint.
* `TauCeti.UpperUnitriangularQuotient.isFiniteMeasureOnCompacts_of_measure_iwasawaCell_ne_top`: an
  invariant measure that is finite on one cell is finite on compact sets.
* `TauCeti.UpperUnitriangularQuotient.measure_iwasawaCell`,
  `TauCeti.UpperUnitriangularQuotient.measureReal_iwasawaCell_fin`: the measure of the cells.
* `TauCeti.UpperUnitriangularQuotient.integrable_iff_summable_iwasawaCell`,
  `TauCeti.UpperUnitriangularQuotient.hasSum_integral_iwasawaCell`: integration of functions that
  are constant on the cells.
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

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The cell of `0` is `N K`, the image of `K = GL_m(𝒪[F])`. In particular, it does not depend on
`π`. -/
theorem iwasawaCell_zero (π : Fˣ) :
    iwasawaCell π (0 : m → ℤ) = Quotient.mk _ '' (integralGL 𝒪[F] F m : Set (GL m F)) := by
  simp only [iwasawaCell, Pi.zero_apply, zpow_zero, ← Pi.one_def, map_one, one_mul]

/-- The cells are compact. -/
theorem isCompact_iwasawaCell (π : Fˣ) (a : m → ℤ) : IsCompact (iwasawaCell π a) :=
  (isCompact_integralGL_integer F m).image
    (continuous_quot_mk.comp (continuous_const_mul _))

/-- The cells are open. -/
theorem isOpen_iwasawaCell (π : Fˣ) (a : m → ℤ) : IsOpen (iwasawaCell π a) := by
  rw [iwasawaCell, ← Set.image_image (Quotient.mk _), Set.image_mul_left]
  exact isOpenMap_quotient_mk'_mul _
    ((isOpen_integralGL_integer F m).preimage (continuous_const_mul _))

/-- **The Iwasawa decomposition of `N \ GL_m(F)`**: the cells cover the quotient. -/
theorem iUnion_iwasawaCell {π : Fˣ} (hπ : IsUniformizer F π) :
    ⋃ a : m → ℤ, iwasawaCell π a = Set.univ := by
  refine Set.eq_univ_of_forall fun q ↦ ?_
  induction q using Quotient.inductionOn with | _ g
  obtain ⟨u, hu, t, k, hk, rfl⟩ := (valuation F).exists_eq_mul_diagGL_mul_mem_integralGL g
  -- Move the unit parts of the diagonal entries into `k`.
  let a (i : m) : ℤ := (normalizedValuation F (t i)).toAdd
  let s (i : m) : Fˣ := t i / π ^ a i
  have hs : GeneralLinearGroup.diagonal s ∈ integralGL 𝒪[F] F m := by
    refine diagGL_mem_integralGL_integer_iff.2 fun i ↦ ?_
    have hv : (normalizedValuation F (s i)).toAdd = 0 := by
      rw [map_div, normalizedValuation_zpow_of_eq_ofAdd_one ((isUniformizer_def π).1 hπ)]
      simp [a]
    rw [valuation_eq_uniformizer_zpow, hv, zpow_zero]
  refine Set.mem_iUnion.2 ⟨a, _, mul_mem hs hk, Quotient.sound ⟨⟨u, hu⟩⁻¹, ?_⟩⟩
  have : (fun i ↦ π ^ a i) * s = t := funext fun i ↦ mul_div_cancel _ _
  rw [← this, map_mul]
  simp only [Subgroup.smul_def, smul_eq_mul, Subgroup.coe_inv]
  group

/-- **Uniqueness of the exponents in the Iwasawa decomposition**: different cells are disjoint. -/
theorem pairwise_disjoint_iwasawaCell {π : Fˣ} (hπ : IsUniformizer F π) :
    Pairwise (Function.onFun Disjoint (iwasawaCell (m := m) π)) := by
  refine fun a b hab ↦ Set.disjoint_left.2 fun q ha hb ↦ hab ?_
  obtain ⟨k, hk, rfl⟩ := mem_iwasawaCell.1 ha
  obtain ⟨k', hk', h⟩ := mem_iwasawaCell.1 hb
  obtain ⟨u, hu⟩ := MulAction.mem_orbit_iff.1 (MulAction.orbitRel_apply.1 (Quotient.exact h))
  obtain ⟨ϖ, hϖ, hϖπ⟩ := hπ.exists_irreducible_algebraMap_eq
  exact eq_of_mul_diagonal_zpow_mul_eq hϖ.not_isUnit hϖπ u.property (one_mem _) hk hk'
    (by simpa only [Subgroup.smul_def, smul_eq_mul, one_mul, mul_assoc] using hu)

variable [MeasurableSpace (GL m F)]

/-! ### The measure of the cells and integration over them -/

section Measure

/-- For a `GL_m(F)`-invariant measure on `N \ GL_m(F)`, if one of the cells has finite measure, then
so have all compact sets. -/
theorem isFiniteMeasureOnCompacts_of_measure_iwasawaCell_ne_top {π : Fˣ} {a : m → ℤ}
    {ρ : Measure (UpperUnitriangularQuotient m F)}
    [SMulInvariantMeasure (GL m F)ᵐᵒᵖ (UpperUnitriangularQuotient m F) ρ]
    (h : ρ (iwasawaCell π a) ≠ ∞) : IsFiniteMeasureOnCompacts ρ := by
  have := isLocallyFiniteMeasure_of_smulInvariant (GL m F)ᵐᵒᵖ (isOpen_iwasawaCell π a)
    ⟨_, Set.mem_image_of_mem _ (one_mem _)⟩ h
  infer_instance

variable [BorelSpace (GL m F)]

/-- **The measure of the cells.** For a `GL_m(F)`-invariant measure on `N \ GL_m(F)`, the measure
of `N π^a K` is `|∏_{i < j} π^{aᵢ - aⱼ}|⁻¹` times that of `N K`. If the measure is not finite on
compact sets, then both are infinite. -/
theorem measure_iwasawaCell (π : Fˣ) (a : m → ℤ) (ρ : Measure (UpperUnitriangularQuotient m F))
    [SMulInvariantMeasure (GL m F)ᵐᵒᵖ (UpperUnitriangularQuotient m F) ρ] :
    ρ (iwasawaCell π a) = ((normalizedAbsoluteValue F
      (borelModulusChar (MonoidHom.id Fˣ) fun i ↦ π ^ a i : Fˣ) : ℝ≥0) : ℝ≥0∞)⁻¹ *
        ρ (iwasawaCell π 0) := by
  have hc : ((normalizedAbsoluteValue F
      (borelModulusChar (MonoidHom.id Fˣ) fun i ↦ π ^ a i : Fˣ) : ℝ≥0) : ℝ≥0∞)⁻¹ ≠ 0 := by simp
  by_cases hρ : IsFiniteMeasureOnCompacts ρ
  swap
  · rw [of_not_not (mt isFiniteMeasureOnCompacts_of_measure_iwasawaCell_ne_top hρ),
      of_not_not (mt isFiniteMeasureOnCompacts_of_measure_iwasawaCell_ne_top hρ),
      ENNReal.mul_top hc]
  have hcell (b : m → ℤ) : iwasawaCell π b = Quotient.mk _ ''
      (GeneralLinearGroup.diagonal (fun i ↦ π ^ b i) • (integralGL 𝒪[F] F m : Set (GL m F))) := by
    ext q
    simp [mem_iwasawaCell, Set.mem_smul_set]
  have h := Subgroup.measure_image_mk_smul_eq_mul (upperUnitriangularGroup m F) ρ
    (Subgroup.inclusion (UpperTriangularGroup.le_normalizer_upperUnitriangularGroup m F)
      (UpperTriangularGroup.diagonalHom fun i ↦ π ^ a i)) (integralGL 𝒪[F] F m)
  rw [← Subgroup.conjHaarChar_eq_mulEquivHaarChar, Subgroup.conjHaarChar_eq_conjModulus,
    conjModulus_upperUnitriangularGroup,
    UpperTriangularGroup.diag_diagonalHom, Subgroup.coe_inclusion,
    UpperTriangularGroup.coe_diagonalHom, GeneralLinearGroup.modularCharacter_eq_one, one_apply,
    one_mul, ENNReal.coe_inv (by simp [Nat.card_pos.ne'])] at h
  rw [hcell, hcell, h]
  simp

/-- **The measure of the cells for `GLₙ`**: with the coordinates numbered `0, …, n - 1` and `q` the
order of the residue field, the measure of `N π^a K` is `q ^ (∑ᵢ (n - 1 - 2 i) aᵢ)` times that of
`N K`. -/
theorem measureReal_iwasawaCell_fin {n : ℕ} [MeasurableSpace (GL (Fin n) F)]
    [BorelSpace (GL (Fin n) F)] {π : Fˣ} (hπ : IsUniformizer F π) (a : Fin n → ℤ)
    (ρ : Measure (UpperUnitriangularQuotient (Fin n) F))
    [SMulInvariantMeasure (GL (Fin n) F)ᵐᵒᵖ (UpperUnitriangularQuotient (Fin n) F) ρ] :
    ρ.real (iwasawaCell π a) =
      (Nat.card 𝓀[F] : ℝ) ^ (∑ i : Fin n, ((n : ℤ) - 1 - 2 * (i : ℤ)) * a i) *
        ρ.real (iwasawaCell π 0) := by
  have hq : (Nat.card 𝓀[F] : ℝ) ≠ 0 := natCard_residueField_ne_zero F
  rw [measureReal_def, measure_iwasawaCell, normalizedAbsoluteValue_borelModulusChar,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.coe_toReal, measureReal_def]
  congr 1
  have hcast (x : ℚ≥0) : ((x : ℝ≥0) : ℝ) = x := by
    rw [← NNReal.coe_toRealHom, map_nnratCast]
  rw [hcast, NNRat.cast_prod, ← Finset.prod_inv_distrib,
    ← Finset.prod_zpow_eq_zpow_sum_of_isUnit _ hq.isUnit]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [NNRat.cast_zpow, hπ.coe_normalizedAbsoluteValue_zpow, ← _root_.zpow_mul, ← _root_.zpow_neg]
  congr 1
  ring

variable {E : Type*} [NormedAddCommGroup E] {f : UpperUnitriangularQuotient m F → E}
  {c : (m → ℤ) → E}

/-- For a measure that is finite on compact sets, a function on `N \ GL_m(F)` that is constant on
the cells, with value `c a` on that of `a`, is integrable exactly when the sum of `‖c a‖`, weighted
by the measures of the cells, converges. -/
theorem integrable_iff_summable_iwasawaCell {π : Fˣ} (hπ : IsUniformizer F π)
    (ρ : Measure (UpperUnitriangularQuotient m F)) [IsFiniteMeasureOnCompacts ρ]
    (hf : ∀ a, ∀ q ∈ iwasawaCell π a, f q = c a) :
    Integrable f ρ ↔ Summable fun a ↦ ρ.real (iwasawaCell π a) * ‖c a‖ :=
  integrable_iff_summable_of_forall_mem_eq
    (fun a ↦ (isCompact_iwasawaCell π a).measurableSet) (pairwise_disjoint_iwasawaCell hπ)
    (iUnion_iwasawaCell hπ) (fun a ↦ (isCompact_iwasawaCell π a).measure_lt_top.ne) hf

/-- **Integration over the Iwasawa decomposition.** The integral over `N \ GL_m(F)` of an integrable
function that is constant on the cells, with value `c a` on that of `a`, is the sum of the `c a`,
weighted by the measures of the cells. -/
theorem hasSum_integral_iwasawaCell [NormedSpace ℝ E] [CompleteSpace E] {π : Fˣ}
    (hπ : IsUniformizer F π)
    (ρ : Measure (UpperUnitriangularQuotient m F))
    (hf : ∀ a, ∀ q ∈ iwasawaCell π a, f q = c a) (hi : Integrable f ρ) :
    HasSum (fun a ↦ ρ.real (iwasawaCell π a) • c a) (∫ q, f q ∂ρ) :=
  hasSum_integral_of_forall_mem_eq (fun a ↦ (isCompact_iwasawaCell π a).measurableSet)
    (pairwise_disjoint_iwasawaCell hπ) (iUnion_iwasawaCell hπ) hf hi

end Measure

/-! ### A criterion for finite integrals -/

/-- **Growth of the measure of the cells.** For a `GL_m(F)`-invariant measure on `N \ GL_m(F)`, the
measure of the cell of `a` is at most `B ^ N` times that of the cell of `0`, if `|aᵢ| ≤ N` for
every `i`. -/
theorem exists_forall_measure_iwasawaCell_le (π : Fˣ)
    (ρ : Measure (UpperUnitriangularQuotient m F))
    [SMulInvariantMeasure (GL m F)ᵐᵒᵖ (UpperUnitriangularQuotient m F) ρ] :
    ∃ B : ℝ≥0, ∀ (a : m → ℤ) (N : ℕ), (∀ i, (a i).natAbs ≤ N) →
      ρ (iwasawaCell π a) ≤ (B : ℝ≥0∞) ^ N * ρ (iwasawaCell π 0) := by
  have hKo := isOpen_integralGL_integer F m
  have hS : IsCompact ((GeneralLinearGroup.diagonal '' Set.univ.pi fun _ : m ↦
      (π ^ ·) '' Set.Icc (-1 : ℤ) 1) * (integralGL 𝒪[F] F m : Set (GL m F))) :=
    ((Set.Finite.pi fun _ ↦ (Set.finite_Icc _ _).image _).image _).isCompact.mul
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
      (x := fun i ↦ π ^ (a i).sign) (Set.mem_univ_pi.2 fun i ↦
        Set.mem_image_of_mem _ ?_)) hk)
    · obtain ⟨j, hj, hjk⟩ := Set.mem_iUnion₂.1 hmem
      refine Set.mem_iUnion₂.2 ⟨j, hj, _, ⟨_, hjk, rfl⟩, ?_⟩
      have : (fun i ↦ π ^ a i) = (fun i ↦ π ^ (a i - (a i).sign)) * fun i ↦ π ^ (a i).sign :=
        funext fun i ↦ by rw [Pi.mul_apply, ← _root_.zpow_add, sub_add_cancel]
      rw [this, map_mul]
      beta_reduce
      rw [MulAction.orbitRel.Quotient.smul_mk, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
      congr 1
      group
    · rcases Int.sign_trichotomy (a i) with h | h | h <;> simp [h]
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
  obtain ⟨B, hB⟩ := exists_forall_measure_iwasawaCell_le π ρ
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
          have hcell : ρ (iwasawaCell π a) ≤
              ((max B 1 : ℝ≥0) : ℝ≥0∞) ^ (∑ i, (a i).natAbs) * ρ (iwasawaCell π 0) := by
            refine (hB a _ fun i ↦ Finset.single_le_sum_of_canonicallyOrdered
              (f := fun i ↦ (a i).natAbs) (Finset.mem_univ i)).trans ?_
            gcongr
            exact le_max_left B 1
          grw [hcell]
          exact le_of_eq (by ring)
    _ = A * ρ (iwasawaCell π 0) * ∏ _i : m, ∑' k : ℤ,
          if c ≤ k then (((max B 1 * M) ^ k.natAbs * w ^ k : ℝ≥0) : ℝ≥0∞) else 0 := by
        rw [ENNReal.tsum_mul_left, ENNReal.prod_tsum]
    _ < ∞ := ENNReal.mul_lt_top (ENNReal.mul_lt_top hA.lt_top
        (isCompact_iwasawaCell π 0).measure_lt_top)
          (ENNReal.prod_lt_top fun _ _ ↦ tsum_ite_pow_natAbs_mul_zpow_lt_top hw c)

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
  have hdet : GeneralLinearGroup.absDet (GeneralLinearGroup.diagonal fun i ↦ π ^ a i) ^ σ =
      ∏ i, (w ^ σ) ^ a i := by
    simp only [GeneralLinearGroup.absDet_diagGL, map_zpow, ← hw, ← NNReal.finsetProd_rpow]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← NNReal.rpow_intCast_mul, ← NNReal.rpow_mul_intCast, mul_comm]
  refine hle.trans_eq ?_
  simp only [hdet, hc, ↓reduceIte, ← Finset.prod_pow_eq_pow_sum, mul_assoc,
    ← Finset.prod_mul_distrib, ENNReal.coe_mul, ENNReal.ofNNReal_finsetProd]

end TauCeti.UpperUnitriangularQuotient
