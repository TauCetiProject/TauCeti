/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.YangMills.Rough.GaugeAction
public import TauCeti.Analysis.Sobolev.VectorD1p.Norm
import TauCeti.Analysis.Normed.Operator.Bilinear
import TauCeti.Data.ENNReal.Holder
import TauCeti.Data.ENNReal.NatCastDiv
import TauCeti.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Bounds for gauge transformations in the critical norm

Let `O ∈ G^{2,d/2}_loc(Ω)` be a gauge transformation in dimension `d ≥ 3`. No norm of `O·A` is
bounded by one of `A`, as `O·0 = -O;x` shows. But if `A' = O·A` and `B' = O·B` for the same `O`,
then `A' - B' = Ad(O) (A - B)`, and the derivative of `O` in the derivative of this is expressed by
`B` and `B'`. So `A'` is bounded by `A`, `B` and `B'`, with no norm of `O`, in the critical norm
`‖A‖_{L^d(Ω)} + ‖DA‖_{L^{d/2}(Ω)}` (`TauCeti.eLpNormD1p`). By Hölder's inequality the
product of two `L^d` functions is in `L^{d/2}`, so the constants do not depend on `Ω` either.

## Main results

* `TauCeti.CompactMatrixStructureGroup.IsGaugeTransformOn.eLpNormD1p_sub_le`: the bound for
  `A' - B'`.
* `TauCeti.CompactMatrixStructureGroup.IsGaugeTransformOn.eLpNormD1p_le`: the bound for `A'`.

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
/-- The pointwise form of
`TauCeti.CompactMatrixStructureGroup.IsGaugeTransformOn.eLpNormD1p_sub_le`:
if `Y = Ad(g) X`, and the covariant derivatives satisfy `T' + [b', Y] = Ad(g) (T + [b, X])`, then
`‖T'‖` is at most `‖T‖ + κ ‖b‖ ‖X‖ + κ ‖b'‖ ‖X‖`, where `κ` is the norm of the bracket. -/
private theorem norm_le_of_covariantDerivOfFDeriv_eq_Ad {g : S.group}
    {X Y b b' : E →L[ℝ] S.NormedLieAlgebra} {T T' : E →L[ℝ] E →L[ℝ] S.NormedLieAlgebra}
    (hY : ∀ w, Y w = S.Ad g (X w)) (hT : ∀ v w, S.covariantDerivOfFDeriv b' Y T' v w =
      S.Ad g (S.covariantDerivOfFDeriv b X T v w)) :
    ‖T'‖ ≤ ‖T‖ + ‖lieL ℝ S.NormedLieAlgebra S.NormedLieAlgebra‖ * (‖b‖ * ‖X‖) +
      ‖lieL ℝ S.NormedLieAlgebra S.NormedLieAlgebra‖ * (‖b'‖ * ‖X‖) := by
  let L := lieL ℝ S.NormedLieAlgebra S.NormedLieAlgebra
  -- The type arguments below are explicit because unifying them through the norms on spaces of
  -- continuous linear maps fails.
  have hYX : ‖Y‖ = ‖X‖ :=
    ContinuousLinearMap.opNorm_ext _ _ fun w => by rw [hY, LinearIsometryEquiv.norm_map]
  have hcov : ‖S.covariantDerivOfFDeriv b' Y T'‖ = ‖S.covariantDerivOfFDeriv b X T‖ :=
    ContinuousLinearMap.opNorm_ext _ _ fun v => ContinuousLinearMap.opNorm_ext _ _ fun w => by
      rw [hT, LinearIsometryEquiv.norm_map]
  calc ‖T'‖ = ‖S.covariantDerivOfFDeriv b' Y T' - L.bilinearComp b' Y‖ := by
        congr 1
        ext1 v; ext1 w
        simp [L]
    _ ≤ ‖S.covariantDerivOfFDeriv b' Y T'‖ + ‖L.bilinearComp b' Y‖ :=
        norm_sub_le (E := E →L[ℝ] E →L[ℝ] S.NormedLieAlgebra) _ _
    _ = ‖T + L.bilinearComp b X‖ + ‖L.bilinearComp b' Y‖ := by
        rw [hcov]
        congr 2
        ext1 v; ext1 w
        simp [L]
    _ ≤ ‖T‖ + ‖L.bilinearComp b X‖ + ‖L.bilinearComp b' Y‖ := by
        gcongr
        exact norm_add_le (E := E →L[ℝ] E →L[ℝ] S.NormedLieAlgebra) _ _
    _ ≤ ‖T‖ + ‖L‖ * ‖b‖ * ‖X‖ + ‖L‖ * ‖b'‖ * ‖Y‖ := by
        gcongr <;> exact ContinuousLinearMap.norm_bilinearComp_le _ _ _
    _ = _ := by rw [hYX, mul_assoc, mul_assoc]

/-- **Gauge transforms of two potentials by the same gauge transformation.** In dimension `d ≥ 3`,
let `A` and `B` be rough potentials, let `O ∈ G^{2,d/2}_loc(Ω)`, and let `A' = O·A` and `B' = O·B`.
Then the critical norm of `A' - B'` is at most that of `A - B` plus
`κ (‖B‖_{L^d} + ‖B'‖_{L^d}) ‖A - B‖_{L^d}`, where `κ` is the norm of the bracket of the Lie algebra.
The bound does not involve `O`. -/
theorem eLpNormD1p_sub_le (h : S.IsGaugeTransformOn Ω O A A' μ)
    (h' : S.IsGaugeTransformOn Ω O B B' μ) (hO : S.group.MemWkpLoc 2 (finrank ℝ E / 2) Ω O μ)
    (hd : 3 ≤ finrank ℝ E) (hA : S.IsRoughPotential Ω A μ) (hB : S.IsRoughPotential Ω B μ) :
    eLpNormD1p (finrank ℝ E) (finrank ℝ E / 2) Ω (A' - B') μ ≤
      eLpNormD1p (finrank ℝ E) (finrank ℝ E / 2) Ω (A - B) μ +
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
  have hsub := h.ae_exists_sub_eq_Ad h' hO.ae_mem
  have hcov := h.ae_exists_covariantDerivOfFDeriv_sub_eq_Ad h' hO hd hA hB hDX hDY
  have hXm := hDX.locallyIntegrableOn.aestronglyMeasurable
  have hDXm := hDX.locallyIntegrableOn_deriv.aestronglyMeasurable
  have hYm := hDY.locallyIntegrableOn.aestronglyMeasurable
  have hDYm := hDY.locallyIntegrableOn_deriv.aestronglyMeasurable
  have hBm := (isRoughPotential_iff.1 hB).aestronglyMeasurable_restrict
  have hB'm := (isRoughPotential_iff.1 hB').aestronglyMeasurable_restrict
  set C := ‖lieL ℝ S.NormedLieAlgebra S.NormedLieAlgebra‖₊
  have hmul {f : E → E →L[ℝ] S.NormedLieAlgebra} (hf : AEStronglyMeasurable f (μ.restrict Ω)) :=
    eLpNorm_const_mul_norm_mul_norm_le (p := finrank ℝ E) (q := finrank ℝ E)
      (r := finrank ℝ E / 2) C hf hXm
  rw [hDX.eLpNormD1p_eq, hDY.eLpNormD1p_eq, add_assoc]
  refine add_le_add ?_ ?_
  · refine eLpNorm_mono_ae hYm (hsub.mono fun x ⟨g, _, hg⟩ => ?_)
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
      fun x => (C : ℝ) * (‖B' x‖ * ‖(A - B) x‖)) hDYm ?_).trans ?_
  · filter_upwards [hsub, hcov] with x ⟨g, hgx, hg⟩ ⟨g', hgx', hg'⟩
    obtain rfl : g' = g := Subtype.ext (Subtype.ext (hgx'.trans hgx.symm))
    exact norm_le_of_covariantDerivOfFDeriv_eq_Ad hg hg'
  refine (eLpNorm_add_le hp).trans ((add_le_add ((eLpNorm_add_le hp).trans
    (add_le_add hDXn (hmul hBm))) (hmul hB'm)).trans_eq ?_)
  ring

/-- **The critical norm of a gauge transform**, in terms of a second potential. In dimension
`d ≥ 3`, let `O ∈ G^{2,d/2}_loc(Ω)`, and let `A' = O·A` and `B' = O·B`. If the critical norms of
`A`, `B` and `B'` are at most `M`, then that of `A'` is at most `3 M + 4 κ M ^ 2`, where `κ` is the
norm of the bracket of the Lie algebra. -/
theorem eLpNormD1p_le (h : S.IsGaugeTransformOn Ω O A A' μ) (h' : S.IsGaugeTransformOn Ω O B B' μ)
    (hO : S.group.MemWkpLoc 2 (finrank ℝ E / 2) Ω O μ) (hd : 3 ≤ finrank ℝ E) {M : ℝ≥0∞}
    (hAM : eLpNormD1p (finrank ℝ E) (finrank ℝ E / 2) Ω A μ ≤ M)
    (hBM : eLpNormD1p (finrank ℝ E) (finrank ℝ E / 2) Ω B μ ≤ M)
    (hB'M : eLpNormD1p (finrank ℝ E) (finrank ℝ E / 2) Ω B' μ ≤ M) :
    eLpNormD1p (finrank ℝ E) (finrank ℝ E / 2) Ω A' μ ≤
      3 * M + 4 * ‖lieL ℝ S.NormedLieAlgebra S.NormedLieAlgebra‖₊ * M ^ 2 := by
  rcases eq_or_ne M ∞ with rfl | hM
  · simp
  have hp : (1 : ℝ≥0∞) ≤ finrank ℝ E / 2 := (ENNReal.one_lt_natCast_div_two_iff.2 hd).le
  have hq : (1 : ℝ≥0∞) ≤ finrank ℝ E := Nat.one_le_cast.2 (by omega)
  -- Potentials of finite critical norm are rough potentials.
  have hrough {X : E → E →L[ℝ] S.NormedLieAlgebra}
      (hX : eLpNormD1p (finrank ℝ E) (finrank ℝ E / 2) Ω X μ ≤ M) : S.IsRoughPotential Ω X μ :=
    isRoughPotential_iff.2 (memW1pLoc_of_eLpNormD1p_ne_top (one_pos.trans_le hp).ne'
      ENNReal.half_le_self (ne_top_of_le_ne_top hM hX))
  have hAB : eLpNormD1p (finrank ℝ E) (finrank ℝ E / 2) Ω (A - B) μ ≤ M + M :=
    (TauCeti.eLpNormD1p_sub_le hq hp).trans (add_le_add hAM hBM)
  calc _ = eLpNormD1p (finrank ℝ E) (finrank ℝ E / 2) Ω (B' + (A' - B')) μ := by
        rw [add_sub_cancel]
    _ ≤ M + ((M + M) + ‖lieL ℝ S.NormedLieAlgebra S.NormedLieAlgebra‖₊ * (M + M) * (M + M)) := by
        refine (eLpNormD1p_add_le hq hp).trans (add_le_add hB'M ((h.eLpNormD1p_sub_le h' hO hd
          (hrough hAM) (hrough hBM)).trans ?_))
        gcongr
        · exact eLpNorm_le_eLpNormD1p.trans hBM
        · exact eLpNorm_le_eLpNormD1p.trans hB'M
        · exact eLpNorm_le_eLpNormD1p.trans hAB
    _ = _ := by ring

end TauCeti.CompactMatrixStructureGroup.IsGaugeTransformOn
