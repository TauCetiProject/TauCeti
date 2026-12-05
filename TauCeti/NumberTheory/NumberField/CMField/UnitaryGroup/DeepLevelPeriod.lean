/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Haar
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.OrthogonalSum
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.PrincipalLevel
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CongruenceLevel.BlockDiagonal
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.Group.Matrix

/-!
# The identity term in a deep-level period

On an orthogonal summand, the restriction of the larger group's principal-level cutoff
is the cutoff of the same ideal on the smaller group. For the identity term of an unfolded
period, right level invariance removes the finite variable from the integrand on this
support. Its integral is the real convolution multiplied by the finite Haar volume of the
smaller principal level.

This is the identity contribution in `New.Exchange.norm_poincare_period_sub_le` in
`New/Determinant/AuxiliaryForms/DeepLevelPoincarePeriod.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh).
-/

public section

open IsDedekindDomain Matrix MeasureTheory NumberField Set TauCeti
open scoped NumberField.AdeleRing

namespace TauCeti.adelicUnitaryGroup

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {s : ι → ℤˣ} {t : κ → ℤˣ}

/-- A principal level on an orthogonal sum pulls back to the product of the principal
levels on the two summands. -/
@[simp] theorem finitePart_sumHom_mem_principalUnitaryLevel_iff (N : Ideal (𝓞 E))
    (g : adelicUnitaryGroup E s) (h : adelicUnitaryGroup E t) :
    finitePart E _ (sumHom E s t (g, h)) ∈ principalUnitaryLevel E (ι ⊕ κ) N ↔
      finitePart E s g ∈ principalUnitaryLevel E ι N ∧
        finitePart E t h ∈ principalUnitaryLevel E κ N := by
  simp only [principalUnitaryLevel_def, Subgroup.mem_subgroupOf,
    ← FiniteAdeleRing.principalLevel_eq_map_ker, coe_finitePart, coe_sumHom,
    FiniteAdeleRing.fromBlocksGL_mem_principalLevel_iff]

variable (N : Ideal (𝓞 E))
  (x : adelicUnitaryGroup E s) (F : adelicUnitaryGroup E s → ℂ)
  (B : infiniteAdelicUnitaryGroup E (Sum.elim s t) → ℂ)

open Classical in
/-- The larger cutoff on the identity term is the indicator of the smaller level;
on its support the coefficient and the level-invariant function depend only on the real part. -/
private theorem deepLevel_identity_term_eq_indicator
    (hF : ∀ (r : infiniteAdelicUnitaryGroup E s) (k : finiteAdelicUnitaryGroup E ι),
      k ∈ principalUnitaryLevel E ι N →
        F (x * ofInfinite E s r * ofFinite E s k) = F (x * ofInfinite E s r)) :
    (fun p : infiniteAdelicUnitaryGroup E s × finiteAdelicUnitaryGroup E ι ↦
      if finitePart E _ (sumHom E s t (ofInfinite E s p.1 * ofFinite E s p.2, 1)) ∈
          principalUnitaryLevel E (ι ⊕ κ) N then
        F (x * (ofInfinite E s p.1 * ofFinite E s p.2)) *
          B (infinitePart E _ (sumHom E s t (ofInfinite E s p.1 * ofFinite E s p.2, 1)))
      else 0) =
      (univ ×ˢ (principalUnitaryLevel E ι N : Set (finiteAdelicUnitaryGroup E ι))).indicator
        (fun p ↦ F (x * ofInfinite E s p.1) *
          B (infinitePart E _ (sumHom E s t (ofInfinite E s p.1, 1)))) := by
  funext ⟨r, k⟩
  dsimp only
  have hs : finitePart E _ (sumHom E s t (ofInfinite E s r * ofFinite E s k, 1)) ∈
      principalUnitaryLevel E (ι ⊕ κ) N ↔
      (r, k) ∈ univ ×ˢ (principalUnitaryLevel E ι N : Set (finiteAdelicUnitaryGroup E ι)) := by
    simp
  by_cases hk : k ∈ principalUnitaryLevel E ι N
  · have hp : (r, k) ∈ univ ×ˢ (principalUnitaryLevel E ι N :
        Set (finiteAdelicUnitaryGroup E ι)) := ⟨mem_univ r, hk⟩
    rw [ite_eq_left (hs.mpr hp), indicator_of_mem hp, ← mul_assoc, hF _ _ hk]
    apply congrArg (fun z ↦ F (x * ofInfinite E s r) * B z)
    apply Subtype.ext
    simp [coe_sumHom, coe_ofInfinite, coe_ofFinite]
  · have hp : (r, k) ∉ univ ×ˢ (principalUnitaryLevel E ι N :
        Set (finiteAdelicUnitaryGroup E ι)) := fun h ↦ hk h.2
    rw [ite_eq_right (hs.not.mpr hp), indicator_of_notMem hp]

variable [MeasurableSpace (infiniteAdelicUnitaryGroup E s)]
  (μ : Measure (infiniteAdelicUnitaryGroup E s)) [SFinite μ]

local instance : SFinite (finiteAdelicUnitaryGroup.haar E ι) := by
  let : SecondCountableTopology (finiteAdelicUnitaryGroup E ι) :=
    Topology.IsInducing.subtypeVal.secondCountableTopology
  infer_instance

open Classical in
/-- The unfolded identity integrand cut off by the larger principal level is absolutely
integrable if its real section is integrable. The finite Haar factor is the restriction to
the smaller principal level. -/
theorem integrable_deepLevel_identity_term
    (hF : ∀ (r : infiniteAdelicUnitaryGroup E s) (k : finiteAdelicUnitaryGroup E ι),
      k ∈ principalUnitaryLevel E ι N →
        F (x * ofInfinite E s r * ofFinite E s k) = F (x * ofInfinite E s r))
    (hB : Integrable (fun r ↦ F (x * ofInfinite E s r) *
      B (infinitePart E _ (sumHom E s t (ofInfinite E s r, 1)))) μ) :
    Integrable (fun p : infiniteAdelicUnitaryGroup E s × finiteAdelicUnitaryGroup E ι ↦
      if finitePart E _ (sumHom E s t (ofInfinite E s p.1 * ofFinite E s p.2, 1)) ∈
          principalUnitaryLevel E (ι ⊕ κ) N then
        F (x * (ofInfinite E s p.1 * ofFinite E s p.2)) *
          B (infinitePart E _ (sumHom E s t (ofInfinite E s p.1 * ofFinite E s p.2, 1)))
      else 0) (μ.prod (finiteAdelicUnitaryGroup.haar E ι)) := by
  classical
  let S : Set (finiteAdelicUnitaryGroup E ι) := principalUnitaryLevel E ι N
  let ν := finiteAdelicUnitaryGroup.haar E ι
  have : IsFiniteMeasure (ν.restrict S) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono (principalUnitaryLevel_le_integralAdelicUnitaryGroup E ι N)).trans_lt
      (isCompact_integralAdelicUnitaryGroup E ι).measure_lt_top⟩
  have hS : MeasurableSet S := by
    rcases eq_or_ne N ⊥ with rfl | hN
    · simpa only [S, principalUnitaryLevel_bot, Subgroup.coe_bot] using
        (measurableSet_singleton (1 : finiteAdelicUnitaryGroup E ι))
    · exact (isOpen_principalUnitaryLevel hN).measurableSet
  have hf := hB.comp_fst (ν.restrict S)
  rw [← Measure.restrict_univ (μ := μ), Measure.prod_restrict] at hf
  rw [deepLevel_identity_term_eq_indicator N x F B hF]
  exact IntegrableOn.integrable_indicator hf (MeasurableSet.univ.prod hS)

open Classical in
/-- In the identity term, the finite integration contributes exactly the Haar volume of
`K(N)` on the smaller group. What remains is the archimedean convolution by the coefficient
restricted to the first orthogonal summand. -/
theorem integral_deepLevel_identity_term
    (hF : ∀ (r : infiniteAdelicUnitaryGroup E s) (k : finiteAdelicUnitaryGroup E ι),
      k ∈ principalUnitaryLevel E ι N →
        F (x * ofInfinite E s r * ofFinite E s k) = F (x * ofInfinite E s r)) :
    (∫ p : infiniteAdelicUnitaryGroup E s × finiteAdelicUnitaryGroup E ι,
      if finitePart E _ (sumHom E s t (ofInfinite E s p.1 * ofFinite E s p.2, 1)) ∈
          principalUnitaryLevel E (ι ⊕ κ) N then
        F (x * (ofInfinite E s p.1 * ofFinite E s p.2)) *
          B (infinitePart E _ (sumHom E s t (ofInfinite E s p.1 * ofFinite E s p.2, 1)))
      else 0 ∂(μ.prod (finiteAdelicUnitaryGroup.haar E ι))) =
      (finiteAdelicUnitaryGroup.haar E ι).real (principalUnitaryLevel E ι N) •
        ∫ r, F (x * ofInfinite E s r) *
          B (infinitePart E _ (sumHom E s t (ofInfinite E s r, 1))) ∂μ := by
  classical
  let S : Set (finiteAdelicUnitaryGroup E ι) := principalUnitaryLevel E ι N
  have hS : MeasurableSet S := by
    by_cases hN : N = ⊥
    · dsimp only [S]
      rw [hN, principalUnitaryLevel_bot, Subgroup.coe_bot]
      exact measurableSet_singleton _
    · exact (isOpen_principalUnitaryLevel hN).measurableSet
  rw [deepLevel_identity_term_eq_indicator N x F B hF,
    integral_indicator (MeasurableSet.univ.prod hS), ← Measure.prod_restrict, Measure.restrict_univ]
  rw [integral_fun_fst (fun r ↦ F (x * ofInfinite E s r) *
    B (infinitePart E _ (sumHom E s t (ofInfinite E s r, 1)))),
    measureReal_def, Measure.restrict_apply_univ, ← measureReal_def]

end TauCeti.adelicUnitaryGroup
