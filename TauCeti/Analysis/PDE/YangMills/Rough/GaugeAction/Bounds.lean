/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.YangMills.Rough.GaugeAction
public import TauCeti.Analysis.Sobolev.Local.FirstOrder.MixedNorm
import TauCeti.Data.ENNReal.Holder
import TauCeti.Data.ENNReal.NatCastDiv

/-!
# Bounds for gauge transformations in the critical norm

Let `O ∈ G^{2,d/2}_loc(Ω)` be a gauge transformation in dimension `d ≥ 3`. No norm of `O·A` is
bounded by one of `A`, as `O·0 = -O;x` shows. But if `A' = O·A` and `B' = O·B` for the same `O`,
then `A' - B' = Ad(O) (A - B)`, and the derivative of `O` in the derivative of this is expressed by
`B` and `B'`. So `A'` is bounded by `A`, `B` and `B'`, with no norm of `O`, in the critical norm
`‖A‖_{L^d(Ω)} + ‖DA‖_{L^{d/2}(Ω)}` (`TauCeti.eLpNormW1`). By Hölder's inequality the
product of two `L^d` functions is in `L^{d/2}`, so the constants do not depend on `Ω` either.

## Main results

* `TauCeti.CompactMatrixStructureGroup.IsGaugeTransformOn.eLpNormW1_sub_le`: the bound for
  `A' - B'`.
* `TauCeti.CompactMatrixStructureGroup.IsGaugeTransformOn.eLpNormW1_le`: the bound for `A'`.

## References

* S.-J. Oh and D. Tataru, *The hyperbolic Yang–Mills equation for connections in an arbitrary
  topological class*, Comm. Math. Phys. 365 (2019), arXiv:1709.08604, Section 3.
-/

public section

noncomputable section

open MeasureTheory Module Set TopologicalSpace
open scoped ENNReal NNReal Matrix.Norms.Frobenius

namespace TauCeti.CompactMatrixStructureGroup.IsGaugeTransformOn

variable {n E : Type*} [Fintype n] [DecidableEq n] {S : CompactMatrixStructureGroup n}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E} {O : E → Matrix n n ℂ}
  {A A' B B' : E → E →L[ℝ] S.NormedLieAlgebra}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The pointwise form of `TauCeti.CompactMatrixStructureGroup.IsGaugeTransformOn.eLpNormW1_sub_le`:
if `Y = Ad(g) X` and `T' = Ad(g) (T + [b, X]) - [b', Y]`, then `‖T'‖` is at most
`‖T‖ + κ ‖b‖ ‖X‖ + κ ‖b'‖ ‖X‖`, where `κ` is the norm of the bracket. -/
private theorem norm_le_of_eq_Ad_sub {g : S.group} {X Y b b' : E →L[ℝ] S.NormedLieAlgebra}
    {T T' : E →L[ℝ] E →L[ℝ] S.NormedLieAlgebra} (hY : ∀ w, Y w = S.Ad g (X w))
    (hT : ∀ v w, T' v w = S.Ad g (T v w + ⁅b v, X w⁆) - ⁅b' v, Y w⁆) :
    ‖T'‖ ≤ ‖T‖ + ‖lieL ℝ S.NormedLieAlgebra S.NormedLieAlgebra‖ * (‖b‖ * ‖X‖) +
      ‖lieL ℝ S.NormedLieAlgebra S.NormedLieAlgebra‖ * (‖b'‖ * ‖X‖) := by
  set κ := ‖lieL ℝ S.NormedLieAlgebra S.NormedLieAlgebra‖
  have hlie (x y : S.NormedLieAlgebra) : ‖⁅x, y⁆‖ ≤ κ * ‖x‖ * ‖y‖ := by
    simpa using (lieL ℝ S.NormedLieAlgebra S.NormedLieAlgebra).le_opNorm₂ x y
  refine ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity) fun v w => ?_
  have h₁ : ‖⁅b v, X w⁆‖ ≤ κ * (‖b‖ * ‖v‖) * (‖X‖ * ‖w‖) :=
    (hlie _ _).trans (by gcongr <;> exact ContinuousLinearMap.le_opNorm _ _)
  have h₂ : ‖⁅b' v, Y w⁆‖ ≤ κ * (‖b'‖ * ‖v‖) * (‖X‖ * ‖w‖) := by
    refine (hlie _ _).trans ?_
    rw [hY, LinearIsometryEquiv.norm_map]
    gcongr <;> exact ContinuousLinearMap.le_opNorm _ _
  rw [hT]
  calc _ ≤ ‖T v w‖ + ‖⁅b v, X w⁆‖ + ‖⁅b' v, Y w⁆‖ := by
        refine (norm_sub_le _ _).trans (add_le_add_left ?_ _)
        rw [LinearIsometryEquiv.norm_map]
        exact norm_add_le _ _
    _ ≤ ‖T‖ * ‖v‖ * ‖w‖ + κ * (‖b‖ * ‖v‖) * (‖X‖ * ‖w‖) + κ * (‖b'‖ * ‖v‖) * (‖X‖ * ‖w‖) :=
        add_le_add_three (T.le_opNorm₂ v w) h₁ h₂
    _ = _ := by ring

/-- **Gauge transforms of two potentials by the same gauge transformation.** In dimension `d ≥ 3`,
let `A` and `B` be rough potentials, let `O ∈ G^{2,d/2}_loc(Ω)`, and let `A' = O·A` and `B' = O·B`.
Then the critical norm of `A' - B'` is at most that of `A - B` plus
`κ (‖B‖_{L^d} + ‖B'‖_{L^d}) ‖A - B‖_{L^d}`, where `κ` is the norm of the bracket of the Lie algebra.
The bound does not involve `O`. -/
theorem eLpNormW1_sub_le (h : S.IsGaugeTransformOn Ω O A A' μ)
    (h' : S.IsGaugeTransformOn Ω O B B' μ) (hO : S.group.MemWkpLoc 2 (finrank ℝ E / 2) Ω O μ)
    (hd : 3 ≤ finrank ℝ E) (hA : S.IsRoughPotential Ω A μ) (hB : S.IsRoughPotential Ω B μ) :
    eLpNormW1 (finrank ℝ E) (finrank ℝ E / 2) Ω (A' - B') μ ≤
      eLpNormW1 (finrank ℝ E) (finrank ℝ E / 2) Ω (A - B) μ +
        ‖lieL ℝ S.NormedLieAlgebra S.NormedLieAlgebra‖₊ *
          (eLpNorm B (finrank ℝ E) (μ.restrict Ω) + eLpNorm B' (finrank ℝ E) (μ.restrict Ω)) *
          eLpNorm (A - B) (finrank ℝ E) (μ.restrict Ω) := by
  have := ENNReal.HolderTriple.div_two (finrank ℝ E)
  have hp : (1 : ℝ≥0∞) ≤ finrank ℝ E / 2 := (ENNReal.one_lt_natCast_div_two_iff.2 hd).le
  have hA' := h.isRoughPotential hO hd hA
  have hB' := h'.isRoughPotential hO hd hB
  obtain ⟨DX, hDX, -⟩ := ((isRoughPotential_iff.1 hA).sub
    (isRoughPotential_iff.1 hB)).exists_hasWeakFDerivOn
  obtain ⟨DY, hDY, -⟩ := ((isRoughPotential_iff.1 hA').sub
    (isRoughPotential_iff.1 hB')).exists_hasWeakFDerivOn
  have key := h.ae_sub_eq_and_weakFDeriv_sub_eq h' hO hd hA hB hDX hDY
  have hXm := hDX.locallyIntegrableOn.aestronglyMeasurable
  have hDXm := hDX.locallyIntegrableOn_deriv.aestronglyMeasurable
  have hYm := hDY.locallyIntegrableOn.aestronglyMeasurable
  have hDYm := hDY.locallyIntegrableOn_deriv.aestronglyMeasurable
  have hBm := (isRoughPotential_iff.1 hB).aestronglyMeasurable_restrict
  have hB'm := (isRoughPotential_iff.1 hB').aestronglyMeasurable_restrict
  set C := ‖lieL ℝ S.NormedLieAlgebra S.NormedLieAlgebra‖₊
  have hmul {f : E → E →L[ℝ] S.NormedLieAlgebra} (hf : AEStronglyMeasurable f (μ.restrict Ω)) :
      eLpNorm (fun x => (C : ℝ) * (‖f x‖ * ‖(A - B) x‖)) (finrank ℝ E / 2) (μ.restrict Ω) ≤
        C * (eLpNorm f (finrank ℝ E) (μ.restrict Ω) *
          eLpNorm (A - B) (finrank ℝ E) (μ.restrict Ω)) := by
    refine (eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (p := finrank ℝ E) (q := finrank ℝ E)
      (fun y z : E →L[ℝ] S.NormedLieAlgebra => (C : ℝ) * (‖y‖ * ‖z‖)) C
      (by simp only [Function.uncurry_def]; fun_prop) hf hXm
      (.of_forall fun x => ?_)).trans_eq (mul_assoc _ _ _)
    exact ((Real.norm_of_nonneg (by positivity)).trans (mul_assoc _ _ _).symm).le
  rw [hDX.eLpNormW1_eq, hDY.eLpNormW1_eq, add_assoc]
  refine add_le_add ?_ ?_
  · refine eLpNorm_mono_ae hYm (key.mono fun x ⟨g, hg, _⟩ => ?_)
    exact (ContinuousLinearMap.opNorm_ext _ _ fun w => by rw [hg, LinearIsometryEquiv.norm_map]).le
  -- The type arguments are explicit because unifying them through the norms on spaces of
  -- continuous linear maps is slow.
  have hd : AEStronglyMeasurable (fun x => ‖DX x‖) (μ.restrict Ω) :=
    AEStronglyMeasurable.norm (E := E →L[ℝ] E →L[ℝ] S.NormedLieAlgebra) hDXm
  have hDXn : eLpNorm (fun x => ‖DX x‖) (finrank ℝ E / 2) (μ.restrict Ω) ≤
      eLpNorm DX (finrank ℝ E / 2) (μ.restrict Ω) :=
    eLpNorm_mono_ae hd (.of_forall fun x => (norm_norm _).le)
  refine (eLpNorm_mono_ae_real (F := E →L[ℝ] E →L[ℝ] S.NormedLieAlgebra)
    (g := (fun x => ‖DX x‖) + (fun x => (C : ℝ) * (‖B x‖ * ‖(A - B) x‖)) +
      fun x => (C : ℝ) * (‖B' x‖ * ‖(A - B) x‖)) hDYm
    (key.mono fun x ⟨g, hg, hg'⟩ => norm_le_of_eq_Ad_sub hg hg')).trans ?_
  refine (eLpNorm_add_le hp).trans ((add_le_add ((eLpNorm_add_le hp).trans
    (add_le_add hDXn (hmul hBm))) (hmul hB'm)).trans_eq ?_)
  ring

/-- **The critical norm of a gauge transform**, in terms of a second potential. In dimension
`d ≥ 3`, let `A` and `B` be rough potentials, let `O ∈ G^{2,d/2}_loc(Ω)`, and let `A' = O·A` and
`B' = O·B`. If the critical norms of `A`, `B` and `B'` are at most `M`, then that of `A'` is at most
`3 M + 4 κ M ^ 2`, where `κ` is the norm of the bracket of the Lie algebra. -/
theorem eLpNormW1_le (h : S.IsGaugeTransformOn Ω O A A' μ) (h' : S.IsGaugeTransformOn Ω O B B' μ)
    (hO : S.group.MemWkpLoc 2 (finrank ℝ E / 2) Ω O μ) (hd : 3 ≤ finrank ℝ E)
    (hA : S.IsRoughPotential Ω A μ) (hB : S.IsRoughPotential Ω B μ) {M : ℝ≥0∞}
    (hAM : eLpNormW1 (finrank ℝ E) (finrank ℝ E / 2) Ω A μ ≤ M)
    (hBM : eLpNormW1 (finrank ℝ E) (finrank ℝ E / 2) Ω B μ ≤ M)
    (hB'M : eLpNormW1 (finrank ℝ E) (finrank ℝ E / 2) Ω B' μ ≤ M) :
    eLpNormW1 (finrank ℝ E) (finrank ℝ E / 2) Ω A' μ ≤
      3 * M + 4 * ‖lieL ℝ S.NormedLieAlgebra S.NormedLieAlgebra‖₊ * M ^ 2 := by
  have hp : (1 : ℝ≥0∞) ≤ finrank ℝ E / 2 := (ENNReal.one_lt_natCast_div_two_iff.2 hd).le
  have hq : (1 : ℝ≥0∞) ≤ finrank ℝ E := Nat.one_le_cast.2 (by omega)
  have hAB : eLpNormW1 (finrank ℝ E) (finrank ℝ E / 2) Ω (A - B) μ ≤ M + M :=
    (TauCeti.eLpNormW1_sub_le hq hp).trans (add_le_add hAM hBM)
  calc _ = eLpNormW1 (finrank ℝ E) (finrank ℝ E / 2) Ω (B' + (A' - B')) μ := by
        rw [add_sub_cancel]
    _ ≤ M + ((M + M) + ‖lieL ℝ S.NormedLieAlgebra S.NormedLieAlgebra‖₊ * (M + M) * (M + M)) := by
        refine (eLpNormW1_add_le hq hp).trans (add_le_add hB'M ((h.eLpNormW1_sub_le h' hO hd hA
          hB).trans ?_))
        gcongr
        · exact eLpNorm_le_eLpNormW1.trans hBM
        · exact eLpNorm_le_eLpNormW1.trans hB'M
        · exact eLpNorm_le_eLpNormW1.trans hAB
    _ = _ := by ring

end TauCeti.CompactMatrixStructureGroup.IsGaugeTransformOn
