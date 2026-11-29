/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.QuasilinearSection.Newton
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Section
import TauCeti.Analysis.Calculus.MeanValue.Lipschitz

/-!
# The Newton step for the Floer equation

Let `(V, ω)` be a finite-dimensional symplectic vector space and `2 < p < ∞`, and let `w` be an
approximate solution of the Floer equation `F(w) = ∂s w - X_{K_s}(w) + J(w) (∂t w - X_{K_t}(w))`:
a `C¹` map of the plane with `∂t w` bounded and `‖F(w)‖_{Lᵖ} ≤ δ`. If the linearized operator
`D_w : W^{1,p}(ℝ × S¹, V) → Lᵖ` has a right inverse `Q` with `2 ‖Q‖² Λ δ < 1`, the Newton iteration
for the Floer section (`TauCeti.SymplecticForm.floerSection`) around `w` converges: there is
`ξ` in the range of `Q` with `‖ξ‖ ≤ 2 ‖Q‖ δ` for which `w + ξ` solves the Floer equation almost
everywhere, with the weak derivatives of `ξ`
(`TauCeti.SymplecticForm.exists_norm_le_ae_floer_of_comp_eq_id`).

The constant `Λ = ‖e‖ (2 K + M B + N)` is formed from the norm of the Sobolev embedding `e`, a
bound `K` and a Lipschitz constant `M` of the derivative `J'` of `J` in the value, the bound `B`
for `∂t w`, and a Lipschitz constant `N` of the derivative `G'` of the zeroth-order term
`G = -X_{K_s} - J X_{K_t}`. It combines the abstract Newton step for quasilinear sections
(`TauCeti.exists_mem_range_norm_le_add_quasilinearSection_eq_zero`) with the identification of the
linearization of the Floer section at `0` with `D_w`
(`TauCeti.SymplecticForm.quasilinearLinearization_zero_eq_floerSobolevOperator`). This is the
analytic core of gluing Floer trajectories, where `w` is a pre-glued map.

## Main results

* `TauCeti.SymplecticForm.exists_norm_le_ae_floer_of_comp_eq_id`: the Newton step at one
  approximate solution of the Floer equation.

## References

* A. Floer, *The unregularized gradient flow of the symplectic action*, Comm. Pure Appl. Math. 41
  (1988), 775–813.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52 (2012), Chapter 10, on gluing by the Newton iteration.
-/

public section

open Filter Function MeasureTheory
open scoped ENNReal NNReal

namespace TauCeti.SymplecticForm

open CylinderSobolev
open StripSobolev (stripMeasure)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **The Newton step at one approximate solution.** Let `w` be a `C¹` map with `∂t w` bounded by
`B`, whose Floer operator has `Lᵖ` norm at most `δ`. If the linearized operator
`D_w : W^{1,p} → Lᵖ` has a right inverse `Q` with `2 ‖Q‖² Λ δ < 1`, where
`Λ = ‖e‖ (2 K + M B + N)` is formed from the norm of the Sobolev embedding `e`, the bound `K` and
the Lipschitz constant `M` of `J'`, and the Lipschitz constant `N` of `G'`, then there is a jet
`(ξ, ξ_s, ξ_t) ∈ W^{1,p}` in the range of `Q`, of norm at most `2 ‖Q‖ δ`, for which `w + ξ` solves
the Floer equation almost everywhere. The range condition is the one under which the abstract
Newton step makes the correction unique (`TauCeti.eq_of_add_quasilinearSection_eq_zero`). -/
theorem exists_norm_le_ae_floer_of_comp_eq_id (ω : SymplecticForm V) (hp : 2 < p)
    (hpt : p ≠ ∞) {J : ℝ × ℝ → V → V →L[ℝ] V} {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V}
    {Ks Kt : ℝ × ℝ → V → ℝ} {G' : ℝ × ℝ → V → V →L[ℝ] V} {w : ℝ × ℝ → V} {B CJ δ : ℝ}
    {K L M N : ℝ≥0} (hJc : Continuous (uncurry J)) (hJ' : ∀ z y, HasFDerivAt (J z) (J' z y) y)
    (hJ'c : Continuous (uncurry J')) (hJC : ∀ z y, ‖J z y‖ ≤ CJ) (hJ'K : ∀ z y, ‖J' z y‖ ≤ K)
    (hJ'L : ∀ z, LipschitzWith M (J' z)) (hGc : Continuous (uncurry (ω.floerZerothOrder J Ks Kt)))
    (hG : ∀ z y, HasFDerivAt (ω.floerZerothOrder J Ks Kt z) (G' z y) y)
    (hG'c : Continuous (uncurry G')) (hG'K : ∀ z y, ‖G' z y‖ ≤ L)
    (hG'L : ∀ z, LipschitzWith N (G' z))
    (hKs : ∀ z, DifferentiableAt ℝ (ω.hamiltonianVectorField (Ks z)) (w z))
    (hKt : ∀ z, DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt z)) (w z)) (hw : ContDiff ℝ 1 w)
    (hwB : ∀ z, ‖fderiv ℝ w z (0, 1)‖ ≤ B) (hδ : 0 ≤ δ)
    (hF : eLpNorm (ω.floerOperator J Ks Kt w) p stripMeasure ≤ ENNReal.ofReal δ)
    {Q : Lp V p stripMeasure →L[ℝ] W1p V p}
    (hQ : (ω.floerSobolevOperator p J Ks Kt w).comp Q = ContinuousLinearMap.id ℝ _)
    (hQc : 2 * ‖Q‖ ^ 2 * (‖continuousValue (V := V) p‖ * (2 * K + M * B + N)) * δ < 1) :
    ∃ ξ ∈ Set.range Q, ‖ξ‖ ≤ 2 * ‖Q‖ * δ ∧
      ∀ᵐ z ∂stripMeasure,
        fderiv ℝ w z (1, 0) + ((ξ : Lp (V × V × V) p stripMeasure) z).2.1 -
            ω.hamiltonianVectorField (Ks z) (w z + continuousValue p ξ z) +
          J z (w z + continuousValue p ξ z)
            (fderiv ℝ w z (0, 1) + ((ξ : Lp (V × V × V) p stripMeasure) z).2.2 -
              ω.hamiltonianVectorField (Kt z) (w z + continuousValue p ξ z)) = 0 := by
  -- The defect `c = F(w)` as an element of `Lᵖ`, of norm at most `δ`.
  have hmem : MemLp (ω.floerOperator J Ks Kt w) p stripMeasure :=
    hF.trans_lt ENNReal.ofReal_lt_top
  have hc : ‖hmem.toLp _‖ ≤ δ := by
    rw [Lp.norm_toLp]
    exact ENNReal.toReal_le_of_le_ofReal hδ hF
  have hB : 0 ≤ B := (norm_nonneg _).trans (hwB 0)
  -- The right inverse `Q` of `D_w` is a right inverse of the linearization of the Floer section.
  have hlin := quasilinearLinearization_zero_eq_floerSobolevOperator (ω := ω) hp hpt hJc hJ'c hG'c
    hw.continuous.aestronglyMeasurable hwB hJC hJ'K hG'K (fun z ↦ hJ' z (w z))
    (fun z ↦ hG z (w z)) hKs hKt
  obtain ⟨ξ, hξQ, hξn, hξ0⟩ := exists_mem_range_norm_le_add_quasilinearSection_eq_zero
    (fst_ae_eq_continuousValue hp hpt) hJc hGc hJ'c hG'c hw.continuous.aestronglyMeasurable
    ((hw.continuous_fderiv one_ne_zero).clm_apply continuous_const).aestronglyMeasurable hwB
    hJC hJ' hJ'K hJ'L hG hG'K hG'L (Q := Q) (by rw [hlin]; exact hQ) (c := hmem.toLp _)
    (hQc.trans_le' (by gcongr))
  refine ⟨ξ, hξQ, hξn.trans (by gcongr), ?_⟩
  -- The equation `c + S ξ = 0` in `Lᵖ` is the Floer equation for `w + ξ` almost everywhere.
  rw [← floerSection_def] at hξ0
  have hzero := (Lp.coeFn_add _ _).symm.trans (hξ0 ▸ Lp.coeFn_zero V p stripMeasure)
  filter_upwards [hzero, hmem.coeFn_toLp, floerSection_apply_ae (fst_ae_eq_continuousValue hp hpt)
    hJc hGc hw.continuous.aestronglyMeasurable hwB hJC
    (fun z ↦ lipschitzWith_of_norm_hasFDerivAt_le (hJ' z) (hJ'K z))
    (fun z ↦ lipschitzWith_of_norm_hasFDerivAt_le (hG z) (hG'K z)) ξ] with z h h₁ h₂
  rw [Pi.add_apply, h₁, h₂, floerOperator_eq_add_floerZerothOrder, Pi.zero_apply] at h
  rw [← h]
  simp only [floerZerothOrder_def, map_sub]
  abel

end TauCeti.SymplecticForm
