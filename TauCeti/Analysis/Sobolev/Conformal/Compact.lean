/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import TauCeti.Analysis.Sobolev.Conformal
public import TauCeti.Analysis.Sobolev.JetOperator.Compact
import TauCeti.Analysis.Fredholm.CompactPerturbation

/-!
# Zeroth-order operators with coefficients vanishing at infinity

Let `U ⊆ ℝ × ℝ` be open with a conformal weight `ρ` (`TauCeti.ConformalSobolev.IsWeight`), and let
`G` be an essentially bounded coefficient field on conformal jets `(√ρ ξ, ∂s ξ, ∂t ξ)` that acts on
weighted values only, `G z (0, a, b) = 0`. If `G` vanishes off a compact subset of `U`, the
operator `ξ ↦ (z ↦ G z (√ρ ξ z))` from `W^{1,2}_0(U, V)` to `L²(U, W)` is compact by Rellich's
theorem (`TauCeti.ConformalSobolev.isCompactOperator_jetOperator_comp_subtypeL_of_eq_zero`). This
file proves the same when `G` only tends to zero at the ideal boundary of `U`: for every `ε > 0`,
`‖G z‖ ≤ ε` off some compact subset of `U`
(`TauCeti.ConformalSobolev.isCompactOperator_jetOperator_comp_subtypeL_of_tendsto_zero`). Cutting
`G` off at such a compact set gives a compact operator within `ε` of the given one, and compact
operators are closed in the operator norm
(`TauCeti.isCompactOperator_jetOperator_comp_subtypeL_of_indicator`).

For a surface with cylindrical ends, such as the pair of pants with its cylindrical weight, this
says that two first-order operators with the same principal part and the same limits along the ends
differ by a compact operator, so that one is Fredholm with the index of the other
(`TauCeti.ConformalSobolev.isFredholm_and_index_eq_of_tendsto_zero`). These are the conformal
counterparts of the statements on the cylinder,
`TauCeti.CylinderSobolev.isCompactOperator_jetOperator_comp_subtypeL_of_tendsto_zero` and
`TauCeti.CylinderSobolev.isFredholm_and_index_eq_of_tendsto_zero`.

## Main results

* `TauCeti.ConformalSobolev.isCompactOperator_jetOperator_comp_subtypeL_of_tendsto_zero`:
  zeroth-order operators with coefficients vanishing at infinity are compact on `W^{1,2}_0`.
* `TauCeti.ConformalSobolev.isFredholm_and_index_eq_of_tendsto_zero`: such perturbations of a
  Fredholm first-order operator are Fredholm, with the same index.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Section 3.1 and Appendix B, on Sobolev spaces on surfaces with
  cylindrical ends and Rellich's theorem.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 2, on the Fredholm index of `∂s + J ∂t + S(s, t)`, which depends
  only on the asymptotic operators.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti.ConformalSobolev

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] {U : Set (ℝ × ℝ)} {ρ : ℝ × ℝ → ℝ}

/-- **Zeroth-order operators with coefficients vanishing at infinity are compact on `W^{1,2}_0`.**
If the coefficient field `G` is essentially bounded on `U`, acts on weighted values only,
`G z (0, a, b) = 0`, and tends to zero at the ideal boundary of `U`, in the sense that for every
`ε > 0` there is a compact set `K ⊆ U` with `‖G z‖ ≤ ε` off `K`, then the operator
`ξ ↦ (z ↦ G z (√ρ ξ z))`, that is `(jetOperator 2 (volume.restrict U) G).comp (H1 V U ρ).subtypeL`,
is compact from `W^{1,2}_0(U, V)` to `L²(U, W)`. -/
theorem isCompactOperator_jetOperator_comp_subtypeL_of_tendsto_zero [FiniteDimensional ℝ V]
    [CompleteSpace W] (hρ : IsWeight U ρ) {G : ℝ × ℝ → V × V × V →L[ℝ] W}
    (hG : MemLp G ∞ (volume.restrict U))
    (hval : ∀ᵐ z ∂volume.restrict U, ∀ a b : V, G z (0, a, b) = 0)
    (hlim : ∀ ε > 0, ∃ K, IsCompact K ∧ K ⊆ U ∧
      ∀ᵐ z ∂volume.restrict U, z ∉ K → ‖G z‖ ≤ ε) :
    IsCompactOperator ((jetOperator 2 (volume.restrict U) G).comp (H1 V U ρ).subtypeL) := by
  -- The part of `G` over a compact set `K ⊆ U` gives a compact operator by Rellich's theorem.
  refine isCompactOperator_jetOperator_comp_subtypeL_of_indicator hG fun ε hε ↦ ?_
  obtain ⟨K, hK, hKU, hsmall⟩ := hlim ε hε
  refine ⟨K, hK.measurableSet, isCompactOperator_jetOperator_comp_subtypeL_of_eq_zero hρ
    (hG.indicator hK.measurableSet.nullMeasurableSet) ?_ hK hKU
    (ae_of_all _ fun z hz ↦ indicator_of_notMem hz _), hsmall⟩
  filter_upwards [hval] with z hz a b
  by_cases h : z ∈ K <;> simp [h, hz]

/-- **Zeroth-order perturbations vanishing at infinity preserve the Fredholm index.** Let `M` and
`M'` be essentially bounded coefficient fields on conformal jets over `U` that agree on the
derivatives, `M z (0, a, b) = M' z (0, a, b)`, and that come together at the ideal boundary of
`U`: for every `ε > 0`, `‖M z - M' z‖ ≤ ε` off some compact subset of `U`. If the operator of `M`
is Fredholm from `W^{1,2}_0(U, V)` to `L²(U, W)`, then so is the operator of `M'`, with the same
index: the difference of the two operators is compact
(`TauCeti.ConformalSobolev.isCompactOperator_jetOperator_comp_subtypeL_of_tendsto_zero`). -/
theorem isFredholm_and_index_eq_of_tendsto_zero [FiniteDimensional ℝ V] [CompleteSpace W]
    (hρ : IsWeight U ρ) {M M' : ℝ × ℝ → V × V × V →L[ℝ] W}
    (hM : MemLp M ∞ (volume.restrict U)) (hM' : MemLp M' ∞ (volume.restrict U))
    (hval : ∀ᵐ z ∂volume.restrict U, ∀ a b : V, M z (0, a, b) = M' z (0, a, b))
    (hlim : ∀ ε > 0, ∃ K, IsCompact K ∧ K ⊆ U ∧
      ∀ᵐ z ∂volume.restrict U, z ∉ K → ‖M z - M' z‖ ≤ ε)
    (hF : ((jetOperator 2 (volume.restrict U) M).comp (H1 V U ρ).subtypeL).IsFredholm) :
    ((jetOperator 2 (volume.restrict U) M').comp (H1 V U ρ).subtypeL).IsFredholm ∧
      ((jetOperator 2 (volume.restrict U) M').comp (H1 V U ρ).subtypeL).index =
        ((jetOperator 2 (volume.restrict U) M).comp (H1 V U ρ).subtypeL).index := by
  have hG := isCompactOperator_jetOperator_comp_subtypeL_of_tendsto_zero hρ (hM'.sub hM)
    (hval.mono fun z hz a b ↦ by simp [hz])
    fun ε hε ↦ (hlim ε hε).imp fun _ ⟨hK, hKU, h⟩ ↦ ⟨hK, hKU, h.mono fun z hz hzK ↦ by
      rw [Pi.sub_apply, norm_sub_rev]
      exact hz hzK⟩
  rw [show M' = M + (M' - M) from (add_sub_cancel M M').symm, jetOperator_add hM (hM'.sub hM),
    ContinuousLinearMap.add_comp]
  exact ⟨hF.add_of_isCompactOperator hG, ContinuousLinearMap.index_add_of_isCompactOperator hF hG⟩

end TauCeti.ConformalSobolev
