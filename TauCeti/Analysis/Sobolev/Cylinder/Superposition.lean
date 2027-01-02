/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Cylinder.W1p
import TauCeti.Analysis.Calculus.ContinuousMap.Parameter.Difference
import TauCeti.Analysis.Sobolev.JetOperator.Affine
import TauCeti.MeasureTheory.Function.Lp.ClosureToLp

/-!
# The part of a quasilinear operator on the cylinder that depends on a parameter

Let `A_p(z, y) ∈ End(V)` and `G_p(z, y) ∈ V` be the coefficients of a quasilinear first-order
operator `ξ ↦ ∂_s (w + ξ) + A_p(w + ξ) ∂_t (w + ξ) + G_p(w + ξ)` on the cylinder, depending on a
parameter `p` in an open subset `O` of a normed space, and suppose that they depend on `p` only over
a compact set `K` of points `z`. Then the difference of the operators at `p` and at a fixed `p₀`,
`(A_p - A_{p₀})(w + ξ) (∂_t w + ξ_t) + (G_p - G_{p₀})(w + ξ)`, is supported in `K`, and it is as
smooth in `(ξ, p) ∈ W^{1,q}(ℝ × S¹, V) × O` as the coefficients
(`TauCeti.CylinderSobolev.exists_contDiffAt_ae_eq_quasilinear_sub`). No bound on the coefficients
away from a compact set of points `y` is needed: on `K` the Sobolev space embeds into the continuous
maps, on which superposition operators lose no derivatives.
-/

public section

open Function MeasureTheory Set
open scoped ENNReal

namespace TauCeti.CylinderSobolev

open StripSobolev (stripMeasure)

variable {P V : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {O : Set P} {p₀ : P} {q : ℝ≥0∞} [Fact (1 ≤ q)]

/-- **The part of a quasilinear operator that depends on a parameter.** Let the coefficients
`A_p(z, y)` and `G_p(z, y)` of a quasilinear first-order operator be `C^n` in the parameter
`p ∈ O`, the point `z` of the plane and the point `y` of `V`, and depend on `p` only over a compact
set `K` of points `z`. Let `w` be continuous and `b` bounded and measurable. Then
`(ξ, p) ↦ (A_p - A_{p₀})(w + ξ) (b + ξ_t) + (G_p - G_{p₀})(w + ξ)` is `C^n` as a map from
`W^{1,q}(ℝ × S¹, V) × O` to `L^q(ℝ × S¹, V)`. -/
theorem exists_contDiffAt_ae_eq_quasilinear_sub (n : ℕ∞) {K : Set (ℝ × ℝ)} [CompactSpace K]
    (hO : IsOpen O) (hp₀ : p₀ ∈ O) {A : P → ℝ × ℝ → V → V →L[ℝ] V} {G : P → ℝ × ℝ → V → V}
    (hA : ContDiffOn ℝ n (uncurry (uncurry A)) ((O ×ˢ univ) ×ˢ univ))
    (hG : ContDiffOn ℝ n (uncurry (uncurry G)) ((O ×ˢ univ) ×ˢ univ))
    (hAG : ∀ p ∈ O, ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1, z ∉ K → A p z = A p₀ z ∧ G p z = G p₀ z)
    {w b : ℝ × ℝ → V} (hw : Continuous w) (hb : AEStronglyMeasurable b stripMeasure) {M : ℝ}
    (hbM : ∀ z, ‖b z‖ ≤ M) :
    ∃ T : W1p V q × P → Lp V q stripMeasure,
      (∀ x, x.2 ∈ O → ContDiffAt ℝ n T x) ∧
      ∀ x, x.2 ∈ O → T x =ᵐ[stripMeasure] fun z ↦
        (A x.2 z (w z + continuousValue q x.1 z) - A p₀ z (w z + continuousValue q x.1 z))
            (b z + ((x.1 : Lp (V × V × V) q stripMeasure) z).2.2) +
          (G x.2 z (w z + continuousValue q x.1 z) - G p₀ z (w z + continuousValue q x.1 z)) := by
  have hKc : IsCompact K := isCompact_iff_compactSpace.2 ‹_›
  have hKn : NullMeasurableSet K (stripMeasure) := hKc.measurableSet.nullMeasurableSet
  have hKfin : stripMeasure K ≠ ∞ :=
    (hKc.measure_lt_top.trans_le' (Measure.restrict_apply_le _ _)).ne
  -- The coefficients along `w + ξ` are superposition operators with values in `C(K, ·)`.
  have hNA (x : W1p V q × P) (hx : x.2 ∈ O) :=
    ContinuousMap.contDiffAt_mkD_sub_comp_graph n hO isOpen_univ (subset_univ K) hA hp₀
      hw.continuousOn (continuousValue q) hx
  have hNG (x : W1p V q × P) (hx : x.2 ∈ O) :=
    ContinuousMap.contDiffAt_mkD_sub_comp_graph n hO isOpen_univ (subset_univ K) hG hp₀
      hw.continuousOn (continuousValue q) hx
  set NA := fun x : W1p V q × P ↦ ContinuousMap.mkD (fun t : K ↦
    A x.2 t (w t + continuousValue q x.1 t) - A p₀ t (w t + continuousValue q x.1 t)) 0
  set NG := fun x : W1p V q × P ↦ ContinuousMap.mkD (fun t : K ↦
    G x.2 t (w t + continuousValue q x.1 t) - G p₀ t (w t + continuousValue q x.1 t)) 0
  -- The derivative `b + ξ_t`, cut off outside `K`, is an affine function of `ξ`.
  obtain ⟨β, hβs, hβ⟩ := exists_contDiff_ae_eq_indicator_add_snd_snd (W1p V q)
    hKc.measurableSet hKfin hb hbM
  have h1K : MemLp (K.indicator fun _ ↦ (1 : ℝ)) q stripMeasure :=
    memLp_indicator_const q hKc.measurableSet.nullMeasurableSet 1 (.inr hKfin)
  let E₁ := (ContinuousLinearMap.id ℝ (V →L[ℝ] V)).extendZeroHolderL hKn q
  let E₂ := (ContinuousLinearMap.lsmul ℝ ℝ (E := V)).flip.extendZeroHolderL hKn q
  refine ⟨fun x ↦ E₁ (NA x) (β x.1) + E₂ (NG x) (h1K.toLp _), fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · exact ((E₁.contDiff.contDiffAt.comp x (hNA x hx).1).clm_apply
      ((hβs.of_le (by exact_mod_cast le_top)).contDiffAt.comp x contDiffAt_fst)).add
      ((E₂.contDiff.contDiffAt.comp x (hNG x hx).1).clm_apply contDiffAt_const)
  · filter_upwards [Lp.coeFn_add (E₁ (NA x) (β x.1)) (E₂ (NG x) (h1K.toLp _)),
      (ContinuousLinearMap.id ℝ (V →L[ℝ] V)).coeFn_extendZeroHolderL hKn q (NA x) (β x.1),
      (ContinuousLinearMap.lsmul ℝ ℝ (E := V)).flip.coeFn_extendZeroHolderL hKn q (NG x)
        (h1K.toLp _), hβ x.1, h1K.coeFn_toLp,
      ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Icc)] with z h₁ h₂ h₃ h₄ h₅ hz
    rw [h₁, Pi.add_apply, h₂, h₃, h₄, h₅, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.flip_apply, ContinuousLinearMap.lsmul_apply]
    by_cases hzK : z ∈ K
    · rw [(NA x).extendZero_of_mem hzK, (NG x).extendZero_of_mem hzK,
        ContinuousMap.mkD_apply_of_continuous (hNA x hx).2,
        ContinuousMap.mkD_apply_of_continuous (hNG x hx).2, indicator_of_mem hzK,
        indicator_of_mem hzK, one_smul]
    · obtain ⟨e₁, e₂⟩ := hAG x.2 hx z hz hzK
      rw [(NA x).extendZero_of_notMem hzK, (NG x).extendZero_of_notMem hzK, e₁, e₂]
      simp

end TauCeti.CylinderSobolev
