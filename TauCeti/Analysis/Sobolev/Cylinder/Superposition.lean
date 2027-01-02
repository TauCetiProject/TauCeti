/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Cylinder.W1p
import TauCeti.Analysis.Sobolev.JetOperator.Superposition
import TauCeti.MeasureTheory.Function.Lp.ClosureToLp.ExtendZero

/-!
# The part of a quasilinear operator on the cylinder that depends on a parameter

Let `A_p(z, y) ∈ End(V)` and `G_p(z, y) ∈ V` be the coefficients of a quasilinear first-order
operator `ξ ↦ ∂_s (w + ξ) + A_p(w + ξ) ∂_t (w + ξ) + G_p(w + ξ)` on the cylinder, depending on a
parameter `p` in an open subset `O` of a normed space, and suppose that they depend on `p` only over
a compact set `K` of points `z`. For `2 < q < ∞` every `ξ ∈ W^{1,q}(ℝ × S¹, V)` has a bounded
continuous representative `TauCeti.CylinderSobolev.continuousValue q ξ`. The difference of the
operators at `p` and at a fixed `p₀`,
`(A_p - A_{p₀})(w + ξ) (∂_t w + ξ_t) + (G_p - G_{p₀})(w + ξ)`, is supported in `K`, and it is as
smooth in `(ξ, p) ∈ W^{1,q}(ℝ × S¹, V) × O` as the coefficients
(`TauCeti.CylinderSobolev.exists_contDiffAt_ae_eq_quasilinear_sub`). This is the case of the
cylinder of `TauCeti.exists_contDiffAt_ae_eq_quasilinear_sub`, for any space of jets with a
continuous linear map to the bounded continuous maps.
-/

public section

open Function MeasureTheory Set
open scoped ENNReal

namespace TauCeti.CylinderSobolev

open StripSobolev (stripMeasure)

variable {P V : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  {O : Set P} {p₀ : P} {q : ℝ≥0∞} [Fact (1 ≤ q)]

/-- **The part of a quasilinear operator that depends on a parameter.** Let the coefficients
`A_p(z, y)` and `G_p(z, y)` of a quasilinear first-order operator be `C^n` in the parameter
`p ∈ O`, the point `z` of the plane and the point `y` of `V`, and depend on `p` only over a compact
set `K` of points `z`. Let `w` be continuous on `K` and `b` of class `L^q` on `K`. Then
`(ξ, p) ↦ (A_p - A_{p₀})(w + η) (b + ξ_t) + (G_p - G_{p₀})(w + η)`, where `η = continuousValue q ξ`
is the continuous representative of `ξ` if `2 < q < ∞`, is `C^n` as a map from
`W^{1,q}(ℝ × S¹, V) × O` to `L^q(ℝ × S¹, V)`. -/
theorem exists_contDiffAt_ae_eq_quasilinear_sub (n : ℕ∞) {K : Set (ℝ × ℝ)} [CompactSpace K]
    (hO : IsOpen O) (hp₀ : p₀ ∈ O) {A : P → ℝ × ℝ → V → V →L[ℝ] V} {G : P → ℝ × ℝ → V → V}
    (hA : ContDiffOn ℝ n (uncurry (uncurry A)) ((O ×ˢ univ) ×ˢ univ))
    (hG : ContDiffOn ℝ n (uncurry (uncurry G)) ((O ×ˢ univ) ×ˢ univ))
    (hAG : ∀ p ∈ O, ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1, z ∉ K → A p z = A p₀ z ∧ G p z = G p₀ z)
    {w b : ℝ × ℝ → V} (hw : ContinuousOn w K) (hb : MemLp (K.indicator b) q stripMeasure) :
    ∃ T : W1p V q × P → Lp V q stripMeasure,
      (∀ x, x.2 ∈ O → ContDiffAt ℝ n T x) ∧
      ∀ x, x.2 ∈ O → T x =ᵐ[stripMeasure] fun z ↦
        (A x.2 z (w z + continuousValue q x.1 z) - A p₀ z (w z + continuousValue q x.1 z))
            (b z + ((x.1 : Lp (V × V × V) q stripMeasure) z).2.2) +
          (G x.2 z (w z + continuousValue q x.1 z) - G p₀ z (w z + continuousValue q x.1 z)) := by
  have hKc : IsCompact K := isCompact_iff_compactSpace.2 ‹_›
  have hKn : NullMeasurableSet K stripMeasure := hKc.measurableSet.nullMeasurableSet
  have hKfin : stripMeasure K ≠ ∞ :=
    (hKc.measure_lt_top.trans_le' (Measure.restrict_apply_le _ _)).ne
  simpa only [one_smul] using TauCeti.exists_contDiffAt_ae_eq_quasilinear_sub n hO isOpen_univ
    (subset_univ K) hp₀ hA hG (fun p hp ↦ by
      filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Icc)] with z hz
      exact hAG p hp z hz) hw hb (continuousValue q) (m := fun _ ↦ 1)
    (ContinuousMap.extendZeroToLpL ℝ q hKn hKfin) fun f ↦ by
      simpa only [one_smul] using ContinuousMap.coeFn_extendZeroToLpL ℝ q hKn hKfin f

end TauCeti.CylinderSobolev
