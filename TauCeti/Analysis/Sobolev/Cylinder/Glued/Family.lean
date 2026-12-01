/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Cylinder.Glued.Index
import TauCeti.Analysis.Fredholm.SmallPerturbation
import TauCeti.Analysis.Fredholm.UniversalLevelSet
import TauCeti.MeasureTheory.Function.LpSeminorm.Tendsto

/-!
# Gluing cylinder operators uniformly in the pieces and over parameter families

Let `D₁` and `D₂` be first-order operators on the cylinder `ℝ × S¹`, with essentially bounded
coefficient fields `M₁` and `M₂` whose ends match, and let `D_R` be the operator of the glued
coefficient field `M_R = gluedCoeff M₁ M₂ R` (neck length `2 R`). The linear gluing theorems for a
single pair of pieces give, for long necks, uniformly bounded right inverses of the stabilized glued
operators and the additivity `ind D_R = ind D₁ + ind D₂`. This file shows that these conclusions
hold uniformly when the pieces vary, first under small perturbations of the coefficient fields and
then along continuous families over a compact parameter space.

**Perturbing the pieces.** Gluing is uniformly Lipschitz in the pieces: if `M₁'` and `M₂'` are
almost everywhere within `δ` of `M₁` and `M₂`, then so are the glued fields, and the glued
operators differ by at most `δ` in operator norm, for every neck length
(`TauCeti.CylinderSobolev.ae_norm_uncurry_gluedCoeff_sub_le`,
`TauCeti.CylinderSobolev.norm_jetOperator_uncurry_gluedCoeff_sub_le`). The perturbed fields need
not have matching ends. Hence the stabilizers and the neck length chosen for `(M₁, M₂)` serve every
pair within `δ`, with `δ (‖Q₁‖ + ‖Q₂‖) ≤ 1 / 8` for right inverses `Qᵢ` of the stabilized pieces:
the stabilized perturbed pieces and glued operators keep bounded right inverses, of norms at most
`2 ‖Qᵢ‖` and `8 (‖Q₁‖ + ‖Q₂‖)`
(`exists_forall_ge_exists_rightInverse_coprod_jetOperator_gluedCoeff_of_ae_norm_sub_le`).
Similarly, there is `ε > 0` such that for every pair within `ε` of `(M₁, M₂)`, the perturbed pieces
are Fredholm of the same indices, and for long necks every operator within `ε` of the perturbed
glued operator is Fredholm of index `ind D₁ + ind D₂`
(`exists_pos_exists_forall_ge_isFredholm_and_index_eq_of_ae_norm_sub_le`).

**Parameter families.** Let the coefficient fields `M₁ x` and `M₂ x` depend continuously in `L^∞` on
a parameter `x`.

* Near each parameter `x₀` at which the pieces are Fredholm, fixed finite-dimensional stabilizers
  made of smooth sections supported in a common compact piece of the cylinder make the stabilized
  pieces and glued operators onto, with right inverses bounded by one constant, for every
  parameter near `x₀` and every neck beyond one length
  (`exists_eventually_forall_ge_exists_rightInverse_coprod_jetOperator_gluedCoeff`).
  The kernels and cokernels of the pieces may jump in dimension near `x₀`; the stabilizers chosen at
  `x₀` still make the stabilized operators onto. A compact parameter space is covered by finitely
  many such neighbourhoods.
* Over a compact set `K` of parameters at which the pieces are Fredholm and the ends match, there
  are a single radius `ε > 0` and a single neck length `R₀` such that for every parameter in `K`
  and every `R ≥ R₀`, every operator within `ε` of the glued operator is Fredholm, of index
  `ind D₁ + ind D₂` at that parameter
  (`TauCeti.CylinderSobolev.exists_pos_exists_forall_ge_isFredholm_and_index_eq_of_isCompact`).

These are the uniform family statements of linear gluing, in which constants and neck lengths do not
depend on the parameter; they are the linear input for gluing parametrized families of Floer
trajectories.

## Main results

* `TauCeti.CylinderSobolev.norm_jetOperator_uncurry_gluedCoeff_sub_le`: perturbing the pieces by
  `δ` in `L^∞` moves every glued operator by at most `δ`.
* `exists_forall_ge_exists_rightInverse_coprod_jetOperator_gluedCoeff_of_ae_norm_sub_le`:
  stabilized gluing with one neck length and one bound for all nearby pieces.
* `TauCeti.CylinderSobolev.exists_pos_exists_forall_ge_isFredholm_and_index_eq_of_ae_norm_sub_le`:
  index additivity with one neck length and one radius for all nearby pieces.
* `exists_eventually_forall_ge_exists_rightInverse_coprod_jetOperator_gluedCoeff`:
  locally fixed stabilizers for a family of pieces, with uniform bounds.
* `TauCeti.CylinderSobolev.exists_pos_exists_forall_ge_isFredholm_and_index_eq_of_isCompact`: index
  additivity with one neck length over a compact family.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Chapter 10
  (gluing, with constants uniform over compact sets of parameters) and Section 3.1 (stabilizing a
  Fredholm operator by a finite-dimensional space complementing its range).
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal

namespace TauCeti.CylinderSobolev

open StripSobolev

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {S₁ S₂ : Type*} [NormedAddCommGroup S₁] [NormedSpace ℝ S₁]
  [NormedAddCommGroup S₂] [NormedSpace ℝ S₂] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-! ### Perturbing the pieces -/

/-- If the coefficient fields `M₁'` and `M₂'` are almost everywhere within `δ` of `M₁` and `M₂`,
then for every neck length the glued field of `M₁'` and `M₂'` is almost everywhere within `δ` of
the glued field of `M₁` and `M₂`. -/
theorem ae_norm_uncurry_gluedCoeff_sub_le {M₁ M₂ M₁' M₂' : ℝ × ℝ → V × V × V →L[ℝ] W} {δ : ℝ}
    (h₁ : ∀ᵐ z ∂stripMeasure, ‖M₁' z - M₁ z‖ ≤ δ) (h₂ : ∀ᵐ z ∂stripMeasure, ‖M₂' z - M₂ z‖ ≤ δ)
    (R : ℝ) :
    ∀ᵐ z ∂stripMeasure,
      ‖Function.uncurry (gluedCoeff (Function.curry M₁') (Function.curry M₂') R) z -
        Function.uncurry (gluedCoeff (Function.curry M₁) (Function.curry M₂) R) z‖ ≤ δ := by
  -- On each half of the cylinder both glued fields are translates of the same piece.
  filter_upwards [(measurePreserving_add_strip R).quasiMeasurePreserving.ae h₁,
    (measurePreserving_add_strip (-R)).quasiMeasurePreserving.ae h₂] with z hz₁ hz₂
  rcases lt_or_ge z.1 0 with h | h
  · rwa [uncurry_gluedCoeff_of_neg _ _ _ h, uncurry_gluedCoeff_of_neg _ _ _ h]
  · rwa [uncurry_gluedCoeff_of_nonneg _ _ _ h, uncurry_gluedCoeff_of_nonneg _ _ _ h]

/-- **Gluing is uniformly Lipschitz in the pieces.** If the coefficient fields `M₁'` and `M₂'`
differ from `M₁` and `M₂` by measurable fields bounded by `δ` almost everywhere, then for every
neck length the first-order operators of the two glued fields differ by at most `δ` in operator
norm. None of the fields needs to be essentially bounded. -/
theorem norm_jetOperator_uncurry_gluedCoeff_sub_le {M₁ M₂ M₁' M₂' : ℝ × ℝ → V × V × V →L[ℝ] W}
    (hD₁ : AEStronglyMeasurable (M₁' - M₁) stripMeasure)
    (hD₂ : AEStronglyMeasurable (M₂' - M₂) stripMeasure) {δ : ℝ} (hδ : 0 ≤ δ)
    (h₁ : ∀ᵐ z ∂stripMeasure, ‖M₁' z - M₁ z‖ ≤ δ) (h₂ : ∀ᵐ z ∂stripMeasure, ‖M₂' z - M₂ z‖ ≤ δ)
    (R : ℝ) :
    ‖jetOperator p stripMeasure
        (Function.uncurry (gluedCoeff (Function.curry M₁') (Function.curry M₂') R)) -
      jetOperator p stripMeasure
        (Function.uncurry (gluedCoeff (Function.curry M₁) (Function.curry M₂) R))‖ ≤ δ := by
  -- The difference of the glued fields is the glued field of the differences.
  have heq : Function.uncurry (gluedCoeff (Function.curry M₁') (Function.curry M₂') R) -
      Function.uncurry (gluedCoeff (Function.curry M₁) (Function.curry M₂) R) =
        Function.uncurry
          (gluedCoeff (Function.curry (M₁' - M₁)) (Function.curry (M₂' - M₂)) R) := by
    funext z
    rcases lt_or_ge z.1 0 with h | h
    · simp only [Pi.sub_apply, uncurry_gluedCoeff_of_neg _ _ _ h]
    · simp only [Pi.sub_apply, uncurry_gluedCoeff_of_nonneg _ _ _ h]
  refine norm_jetOperator_sub_le_of_ae_norm_sub_le ?_ hδ (ae_norm_uncurry_gluedCoeff_sub_le h₁ h₂ R)
  rw [heq]
  exact (memLp_uncurry_gluedCoeff (memLp_top_of_bound hD₁ δ h₁) (memLp_top_of_bound hD₂ δ h₂)
    R).1.aestronglyMeasurable

variable [CompleteSpace W] in
/-- **Stabilized gluing, uniformly for nearby pieces.** Under the hypotheses of
`TauCeti.CylinderSobolev.exists_forall_ge_exists_rightInverse_coprod_jetOperator_gluedCoeff`, with
right inverses `Q₁` and `Q₂` of the stabilized pieces, one neck length `R₀` serves every pair of
measurable coefficient fields `M₁'` and `M₂'` almost everywhere within `δ` of `M₁` and `M₂`, where
`δ (‖Q₁‖ + ‖Q₂‖) ≤ 1 / 8`, with the same stabilizers `ι₁` and `ι₂`: the stabilized operators
`(ξ, σ) ↦ Dᵢ' ξ + ιᵢ σ` of the perturbed pieces have bounded linear right inverses of norm at most
`2 ‖Qᵢ‖`, and for every `R ≥ R₀` the stabilized operator `(ξ, σ₁, σ₂) ↦ D_R' ξ + j_R (σ₁, σ₂)` of
the glued field of `M₁'` and `M₂'` has a bounded linear right inverse of norm at most
`8 (‖Q₁‖ + ‖Q₂‖)`. The perturbed fields need not have matching ends. -/
theorem exists_forall_ge_exists_rightInverse_coprod_jetOperator_gluedCoeff_of_ae_norm_sub_le
    {M₁ M₂ : ℝ × ℝ → V × V × V →L[ℝ] W} {M : ℝ → V × V × V →L[ℝ] W}
    (hM₁ : MemLp M₁ ∞ stripMeasure) (hM₂ : MemLp M₂ ∞ stripMeasure)
    (h₁ : TendstoUniformlyOn (Function.curry M₁) M atTop (Icc 0 1))
    (h₂ : TendstoUniformlyOn (Function.curry M₂) M atBot (Icc 0 1))
    {ι₁ : S₁ →L[ℝ] Lp W p stripMeasure} {ι₂ : S₂ →L[ℝ] Lp W p stripMeasure} {T : ℝ}
    (hι₁ : ∀ σ, ∀ᵐ z ∂stripMeasure, T < z.1 → ι₁ σ z = 0)
    (hι₂ : ∀ σ, ∀ᵐ z ∂stripMeasure, z.1 < -T → ι₂ σ z = 0)
    {Q₁ : Lp W p stripMeasure →L[ℝ] W1p V p × S₁} {Q₂ : Lp W p stripMeasure →L[ℝ] W1p V p × S₂}
    (hQ₁ : (((jetOperator p stripMeasure M₁).comp (W1p V p).subtypeL).coprod ι₁).comp Q₁ =
      ContinuousLinearMap.id ℝ _)
    (hQ₂ : (((jetOperator p stripMeasure M₂).comp (W1p V p).subtypeL).coprod ι₂).comp Q₂ =
      ContinuousLinearMap.id ℝ _) :
    ∃ R₀ : ℝ, ∀ {M₁' M₂' : ℝ × ℝ → V × V × V →L[ℝ] W} {δ : ℝ},
      AEStronglyMeasurable M₁' stripMeasure → AEStronglyMeasurable M₂' stripMeasure →
      (∀ᵐ z ∂stripMeasure, ‖M₁' z - M₁ z‖ ≤ δ) → (∀ᵐ z ∂stripMeasure, ‖M₂' z - M₂ z‖ ≤ δ) →
      δ * (‖Q₁‖ + ‖Q₂‖) ≤ 1 / 8 →
      (∃ Q₁' : Lp W p stripMeasure →L[ℝ] W1p V p × S₁,
        (((jetOperator p stripMeasure M₁').comp (W1p V p).subtypeL).coprod ι₁).comp Q₁' =
          ContinuousLinearMap.id ℝ _ ∧ ‖Q₁'‖ ≤ 2 * ‖Q₁‖) ∧
      (∃ Q₂' : Lp W p stripMeasure →L[ℝ] W1p V p × S₂,
        (((jetOperator p stripMeasure M₂').comp (W1p V p).subtypeL).coprod ι₂).comp Q₂' =
          ContinuousLinearMap.id ℝ _ ∧ ‖Q₂'‖ ≤ 2 * ‖Q₂‖) ∧
      ∀ R ≥ R₀, ∃ Q : Lp W p stripMeasure →L[ℝ] W1p V p × (S₁ × S₂),
        (((jetOperator p stripMeasure
            (Function.uncurry (gluedCoeff (Function.curry M₁') (Function.curry M₂') R))).comp
            (W1p V p).subtypeL).coprod (gluedStabilizer ι₁ ι₂ R)).comp Q =
            ContinuousLinearMap.id ℝ _ ∧
          ‖Q‖ ≤ 8 * (‖Q₁‖ + ‖Q₂‖) := by
  obtain ⟨R₀, hR₀⟩ :=
    exists_forall_ge_exists_rightInverse_coprod_jetOperator_gluedCoeff hM₁ hM₂ h₁ h₂ hι₁ hι₂ hQ₁ hQ₂
  refine ⟨R₀, fun {M₁' M₂' δ} hM₁' hM₂' hδ₁ hδ₂ hδ ↦ ?_⟩
  have hn₁ := norm_nonneg Q₁
  have hn₂ := norm_nonneg Q₂
  -- A bound `δ c ≤ 1 / 2` for every `c ≤ 4 (‖Q₁‖ + ‖Q₂‖)`, whatever the sign of `δ`.
  have hsmall : ∀ c, 0 ≤ c → c ≤ 4 * (‖Q₁‖ + ‖Q₂‖) → δ * c ≤ 1 / 2 := fun c hc hcQ ↦ by
    rcases le_total 0 δ with h | h
    · nlinarith [mul_le_mul_of_nonneg_left hcQ h]
    · nlinarith
  have hN₁ : MemLp M₁' ∞ stripMeasure := by
    simpa using (memLp_top_of_bound (hM₁'.sub hM₁.aestronglyMeasurable) δ hδ₁).add hM₁
  have hN₂ : MemLp M₂' ∞ stripMeasure := by
    simpa using (memLp_top_of_bound (hM₂'.sub hM₂.aestronglyMeasurable) δ hδ₂).add hM₂
  refine ⟨exists_rightInverse_coprod_jetOperator_comp_subtypeL_of_norm_sub_le hM₁ hM₁' hδ₁ hQ₁
      (hsmall _ hn₁ (by linarith)),
    exists_rightInverse_coprod_jetOperator_comp_subtypeL_of_norm_sub_le hM₂ hM₂' hδ₂ hQ₂
      (hsmall _ hn₂ (by linarith)), fun R hR ↦ ?_⟩
  obtain ⟨Q, hQ, hQn⟩ := hR₀ R hR
  obtain ⟨Q', hQ', hQ'n⟩ := exists_rightInverse_coprod_jetOperator_comp_subtypeL_of_norm_sub_le
    (memLp_uncurry_gluedCoeff hM₁ hM₂ R).1
    (memLp_uncurry_gluedCoeff hN₁ hN₂ R).1.aestronglyMeasurable
    (ae_norm_uncurry_gluedCoeff_sub_le hδ₁ hδ₂ R) hQ (hsmall _ (norm_nonneg Q) hQn)
  exact ⟨Q', hQ', hQ'n.trans (by linarith)⟩

/-- The operators of two coefficient fields, restricted to `W^{1,2}`, are at most as far apart as
the operators on all `L²` jets. -/
private theorem norm_jetOperator_comp_subtypeL_sub_le (A B : ℝ × ℝ → V × V × V →L[ℝ] W) :
    ‖(jetOperator 2 stripMeasure A).comp (H1 V).subtypeL -
        (jetOperator 2 stripMeasure B).comp (H1 V).subtypeL‖ ≤
      ‖jetOperator 2 stripMeasure A - jetOperator 2 stripMeasure B‖ := by
  rw [← ContinuousLinearMap.sub_comp]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) (Submodule.norm_subtypeL_le _))

variable [CompleteSpace V] [CompleteSpace W] in
/-- **Index additivity under gluing, uniformly for nearby pieces.** Under the hypotheses of
`TauCeti.CylinderSobolev.exists_forall_ge_isFredholm_and_index_jetOperator_gluedCoeff_eq`, there
are `ε > 0` and a neck length `R₀` with the following property, for every pair of measurable
coefficient fields `M₁'` and `M₂'` almost everywhere within `ε` of `M₁` and `M₂`: the operators
`D₁'` and `D₂'` of `M₁'` and `M₂'` from `W^{1,2}` to `L²` are Fredholm, of the same indices as `D₁`
and `D₂`, and for every `R ≥ R₀`, every operator `P` within `ε` in operator norm of the operator
`D_R'` of the glued field of `M₁'` and `M₂'` is Fredholm, of index `ind D₁ + ind D₂`. The perturbed
fields need not have matching ends. -/
theorem exists_pos_exists_forall_ge_isFredholm_and_index_eq_of_ae_norm_sub_le
    {M₁ M₂ : ℝ × ℝ → V × V × V →L[ℝ] W}
    {M : ℝ → V × V × V →L[ℝ] W} (hM₁ : MemLp M₁ ∞ stripMeasure) (hM₂ : MemLp M₂ ∞ stripMeasure)
    (h₁ : TendstoUniformlyOn (Function.curry M₁) M atTop (Icc 0 1))
    (h₂ : TendstoUniformlyOn (Function.curry M₂) M atBot (Icc 0 1))
    (hD₁ : ((jetOperator 2 stripMeasure M₁).comp (H1 V).subtypeL).IsFredholm)
    (hD₂ : ((jetOperator 2 stripMeasure M₂).comp (H1 V).subtypeL).IsFredholm) :
    ∃ ε > 0, ∃ R₀ : ℝ, ∀ {M₁' M₂' : ℝ × ℝ → V × V × V →L[ℝ] W},
      AEStronglyMeasurable M₁' stripMeasure → AEStronglyMeasurable M₂' stripMeasure →
      (∀ᵐ z ∂stripMeasure, ‖M₁' z - M₁ z‖ ≤ ε) → (∀ᵐ z ∂stripMeasure, ‖M₂' z - M₂ z‖ ≤ ε) →
      ((jetOperator 2 stripMeasure M₁').comp (H1 V).subtypeL).IsFredholm ∧
      ((jetOperator 2 stripMeasure M₁').comp (H1 V).subtypeL).index =
        ((jetOperator 2 stripMeasure M₁).comp (H1 V).subtypeL).index ∧
      ((jetOperator 2 stripMeasure M₂').comp (H1 V).subtypeL).IsFredholm ∧
      ((jetOperator 2 stripMeasure M₂').comp (H1 V).subtypeL).index =
        ((jetOperator 2 stripMeasure M₂).comp (H1 V).subtypeL).index ∧
      ∀ R ≥ R₀, ∀ P : H1 V →L[ℝ] Lp W 2 stripMeasure,
        ‖P - (jetOperator 2 stripMeasure
          (Function.uncurry (gluedCoeff (Function.curry M₁') (Function.curry M₂') R))).comp
            (H1 V).subtypeL‖ ≤ ε →
        P.IsFredholm ∧
          P.index = ((jetOperator 2 stripMeasure M₁).comp (H1 V).subtypeL).index +
            ((jetOperator 2 stripMeasure M₂).comp (H1 V).subtypeL).index := by
  obtain ⟨ε₀, hε₀, R₀, hR₀⟩ :=
    exists_pos_exists_forall_ge_isFredholm_and_index_eq_of_norm_sub_jetOperator_gluedCoeff_le hM₁
      hM₂ h₁ h₂ hD₁ hD₂
  obtain ⟨r₁, hr₁, hF₁⟩ := hD₁.exists_pos_isFredholm_and_index_eq_of_norm_sub_lt
  obtain ⟨r₂, hr₂, hF₂⟩ := hD₂.exists_pos_isFredholm_and_index_eq_of_norm_sub_lt
  refine ⟨min (ε₀ / 2) (min (r₁ / 2) (r₂ / 2)), by positivity, R₀,
    fun {M₁' M₂'} hM₁' hM₂' hδ₁ hδ₂ ↦ ?_⟩
  set ε := min (ε₀ / 2) (min (r₁ / 2) (r₂ / 2))
  have hε : 0 ≤ ε := by positivity
  have hεε₀ : ε ≤ ε₀ / 2 := min_le_left _ _
  have hεr₁ : ε < r₁ := (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (by linarith))
  have hεr₂ : ε < r₂ := (min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt (by linarith))
  -- Each perturbed piece is within `ε` of the original one.
  have hd₁ := (norm_jetOperator_comp_subtypeL_sub_le M₁' M₁).trans
    (norm_jetOperator_sub_le_of_ae_norm_sub_le (p := 2) (hM₁'.sub hM₁.aestronglyMeasurable) hε hδ₁)
  have hd₂ := (norm_jetOperator_comp_subtypeL_sub_le M₂' M₂).trans
    (norm_jetOperator_sub_le_of_ae_norm_sub_le (p := 2) (hM₂'.sub hM₂.aestronglyMeasurable) hε hδ₂)
  refine ⟨(hF₁ _ (hd₁.trans_lt hεr₁)).1, (hF₁ _ (hd₁.trans_lt hεr₁)).2,
    (hF₂ _ (hd₂.trans_lt hεr₂)).1, (hF₂ _ (hd₂.trans_lt hεr₂)).2, fun R hR P hP ↦ hR₀ R hR P ?_⟩
  -- The glued operators of the perturbed and the original pieces are within `ε` too.
  have hg := (norm_jetOperator_comp_subtypeL_sub_le _ _).trans
    (norm_jetOperator_uncurry_gluedCoeff_sub_le (p := 2) (hM₁'.sub hM₁.aestronglyMeasurable)
      (hM₂'.sub hM₂.aestronglyMeasurable) hε hδ₁ hδ₂ R)
  calc _ ≤ ‖P - (jetOperator 2 stripMeasure
          (Function.uncurry (gluedCoeff (Function.curry M₁') (Function.curry M₂') R))).comp
            (H1 V).subtypeL‖ +
        ‖(jetOperator 2 stripMeasure
          (Function.uncurry (gluedCoeff (Function.curry M₁') (Function.curry M₂') R))).comp
            (H1 V).subtypeL - (jetOperator 2 stripMeasure
          (Function.uncurry (gluedCoeff (Function.curry M₁) (Function.curry M₂) R))).comp
            (H1 V).subtypeL‖ := norm_sub_le_norm_sub_add_norm_sub P _ _
    _ ≤ ε₀ := by linarith

/-! ### Parameter families -/

variable [CompleteSpace W] in
/-- **Locally fixed stabilizers for families of pieces.** Let `M₁ x` and `M₂ x` be measurable
coefficient fields depending on a parameter `x`, tending in `L^∞` along a filter `l` to `M₁ x₀`
and `M₂ x₀`, where `M₁ x₀` and `M₂ x₀` are essentially bounded with matching ends and give
Fredholm operators `W^{1,2} → L²`. There are finite-dimensional stabilizers `S₁` and `S₂` made of
smooth sections supported in a common compact piece `[-T, T] × (0, 1)` of the cylinder, a constant
`C` and a neck length `R₀` such that for every parameter `x` eventually along `l`, the stabilized
pieces `(ξ, σ) ↦ Dᵢ(x) ξ + σ` on `W^{1,2} × Sᵢ` and, for every `R ≥ R₀`, the stabilized glued
operators `(ξ, σ₁, σ₂) ↦ D_R(x) ξ + j_R (σ₁, σ₂)` have bounded linear right inverses of norm at
most `C`. The stabilizers do not depend on `x` even where the kernels and cokernels of the pieces
change dimension. -/
theorem exists_eventually_forall_ge_exists_rightInverse_coprod_jetOperator_gluedCoeff
    {X : Type*} {l : Filter X} {x₀ : X} {M₁ M₂ : X → ℝ × ℝ → V × V × V →L[ℝ] W}
    {M : ℝ → V × V × V →L[ℝ] W} (hM₁ : MemLp (M₁ x₀) ∞ stripMeasure)
    (hM₂ : MemLp (M₂ x₀) ∞ stripMeasure)
    (h₁ : TendstoUniformlyOn (Function.curry (M₁ x₀)) M atTop (Icc 0 1))
    (h₂ : TendstoUniformlyOn (Function.curry (M₂ x₀)) M atBot (Icc 0 1))
    (hD₁ : ((jetOperator 2 stripMeasure (M₁ x₀)).comp (H1 V).subtypeL).IsFredholm)
    (hD₂ : ((jetOperator 2 stripMeasure (M₂ x₀)).comp (H1 V).subtypeL).IsFredholm)
    (hm₁ : ∀ᶠ x in l, AEStronglyMeasurable (M₁ x) stripMeasure)
    (hm₂ : ∀ᶠ x in l, AEStronglyMeasurable (M₂ x) stripMeasure)
    (hc₁ : Tendsto (fun x ↦ eLpNorm (M₁ x - M₁ x₀) ∞ stripMeasure) l (𝓝 0))
    (hc₂ : Tendsto (fun x ↦ eLpNorm (M₂ x - M₂ x₀) ∞ stripMeasure) l (𝓝 0)) :
    ∃ T, ∃ S₁ S₂ : Submodule ℝ (Lp W 2 stripMeasure),
      S₁ ≤ smoothSectionLp W T ∧ S₂ ≤ smoothSectionLp W T ∧
      FiniteDimensional ℝ S₁ ∧ FiniteDimensional ℝ S₂ ∧ ∃ C R₀ : ℝ, ∀ᶠ x in l,
        (∃ Q₁ : Lp W 2 stripMeasure →L[ℝ] H1 V × S₁,
          (((jetOperator 2 stripMeasure (M₁ x)).comp (H1 V).subtypeL).coprod S₁.subtypeL).comp
            Q₁ = ContinuousLinearMap.id ℝ _ ∧ ‖Q₁‖ ≤ C) ∧
        (∃ Q₂ : Lp W 2 stripMeasure →L[ℝ] H1 V × S₂,
          (((jetOperator 2 stripMeasure (M₂ x)).comp (H1 V).subtypeL).coprod S₂.subtypeL).comp
            Q₂ = ContinuousLinearMap.id ℝ _ ∧ ‖Q₂‖ ≤ C) ∧
        ∀ R ≥ R₀, ∃ Q : Lp W 2 stripMeasure →L[ℝ] H1 V × (S₁ × S₂),
          (((jetOperator 2 stripMeasure (Function.uncurry
              (gluedCoeff (Function.curry (M₁ x)) (Function.curry (M₂ x)) R))).comp
              (H1 V).subtypeL).coprod (gluedStabilizer S₁.subtypeL S₂.subtypeL R)).comp Q =
              ContinuousLinearMap.id ℝ _ ∧
            ‖Q‖ ≤ C := by
  -- Stabilizers of smooth sections for the pieces at `x₀`, as in the gluing theorem at `x₀`.
  obtain ⟨T₁, S₁, hS₁T, hS₁fin, -, hsurj₁, -⟩ := exists_le_smoothSectionLp_isTopCompl_range hD₁
  obtain ⟨T₂, S₂, hS₂T, hS₂fin, -, hsurj₂, -⟩ := exists_le_smoothSectionLp_isTopCompl_range hD₂
  set T := max T₁ T₂
  have hS₁T' := hS₁T.trans (smoothSectionLp_mono (le_max_left T₁ T₂))
  have hS₂T' := hS₂T.trans (smoothSectionLp_mono (le_max_right T₁ T₂))
  have hQ₁ := hD₁.hasRightInverse_coprod hsurj₁
  have hQ₂ := hD₂.hasRightInverse_coprod hsurj₂
  obtain ⟨R₀, hR₀⟩ :=
    exists_forall_ge_exists_rightInverse_coprod_jetOperator_gluedCoeff_of_ae_norm_sub_le hM₁ hM₂
      h₁ h₂ (ι₁ := S₁.subtypeL) (ι₂ := S₂.subtypeL) (T := T)
      (ae_subtypeL_eq_zero_of_lt (fun _ hη ↦ ae_eq_zero_of_mem_smoothSectionLp (hS₁T' hη)) le_rfl)
      (ae_subtypeL_eq_zero_of_lt_neg (fun _ hη ↦ ae_eq_zero_of_mem_smoothSectionLp (hS₂T' hη))
        le_rfl)
      (ContinuousLinearMap.ext hQ₁.rightInverse_rightInverse)
      (ContinuousLinearMap.ext hQ₂.rightInverse_rightInverse)
  -- Nearby pieces are within `δ` of the pieces at `x₀`, with `δ (‖Q₁‖ + ‖Q₂‖) ≤ 1 / 8`.
  set K := ‖hQ₁.rightInverse‖ + ‖hQ₂.rightInverse‖
  have hK : 0 ≤ K := by positivity
  have hδ : 0 < 1 / (8 * (K + 1)) := by positivity
  have hδK : 1 / (8 * (K + 1)) * K ≤ 1 / 8 := by
    rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  refine ⟨T, S₁, S₂, hS₁T', hS₂T', hS₁fin, hS₂fin, 8 * K, R₀, ?_⟩
  filter_upwards [hm₁, hm₂, eventually_ae_norm_le_of_tendsto_eLpNorm_top hc₁ hδ,
    eventually_ae_norm_le_of_tendsto_eLpNorm_top hc₂ hδ] with x hx₁ hx₂ hb₁ hb₂
  obtain ⟨⟨Q₁, hQ₁x, hQ₁n⟩, ⟨Q₂, hQ₂x, hQ₂n⟩, hglue⟩ := hR₀ hx₁ hx₂ hb₁ hb₂ hδK
  refine ⟨⟨Q₁, hQ₁x, hQ₁n.trans ?_⟩, ⟨Q₂, hQ₂x, hQ₂n.trans ?_⟩, hglue⟩
  · linarith [norm_nonneg hQ₂.rightInverse]
  · linarith [norm_nonneg hQ₁.rightInverse]

variable [CompleteSpace V] [CompleteSpace W] in
/-- **Index additivity under gluing, uniformly over a compact family.** Let `M₁ x` and `M₂ x` be
coefficient fields depending on a parameter `x` of a topological space, continuously in `L^∞` on a
compact set `K`. Suppose that for every `x ∈ K` they are essentially bounded, their ends match,
`M₁ x (s, t) → M x t` as `s → +∞` and `M₂ x (s, t) → M x t` as `s → -∞`, and their operators
`D₁(x)` and `D₂(x)` from `W^{1,2}` to `L²` are Fredholm. Then there are a single radius `ε > 0` and
a single neck length `R₀` such that for every `x ∈ K` and every `R ≥ R₀`, every operator within
`ε` in operator norm of the glued operator `D_R(x)` is Fredholm, of index
`ind D₁(x) + ind D₂(x)`. -/
theorem exists_pos_exists_forall_ge_isFredholm_and_index_eq_of_isCompact
    {X : Type*} [TopologicalSpace X] {K : Set X} {M₁ M₂ : X → ℝ × ℝ → V × V × V →L[ℝ] W}
    {M : X → ℝ → V × V × V →L[ℝ] W} (hM₁ : ∀ x ∈ K, MemLp (M₁ x) ∞ stripMeasure)
    (hM₂ : ∀ x ∈ K, MemLp (M₂ x) ∞ stripMeasure)
    (h₁ : ∀ x ∈ K, TendstoUniformlyOn (Function.curry (M₁ x)) (M x) atTop (Icc 0 1))
    (h₂ : ∀ x ∈ K, TendstoUniformlyOn (Function.curry (M₂ x)) (M x) atBot (Icc 0 1))
    (hD₁ : ∀ x ∈ K, ((jetOperator 2 stripMeasure (M₁ x)).comp (H1 V).subtypeL).IsFredholm)
    (hD₂ : ∀ x ∈ K, ((jetOperator 2 stripMeasure (M₂ x)).comp (H1 V).subtypeL).IsFredholm)
    (hc₁ : ∀ x ∈ K, Tendsto (fun y ↦ eLpNorm (M₁ y - M₁ x) ∞ stripMeasure) (𝓝[K] x) (𝓝 0))
    (hc₂ : ∀ x ∈ K, Tendsto (fun y ↦ eLpNorm (M₂ y - M₂ x) ∞ stripMeasure) (𝓝[K] x) (𝓝 0))
    (hK : IsCompact K) :
    ∃ ε > 0, ∃ R₀ : ℝ, ∀ x ∈ K, ∀ R ≥ R₀, ∀ P : H1 V →L[ℝ] Lp W 2 stripMeasure,
      ‖P - (jetOperator 2 stripMeasure
        (Function.uncurry (gluedCoeff (Function.curry (M₁ x)) (Function.curry (M₂ x)) R))).comp
          (H1 V).subtypeL‖ ≤ ε →
      P.IsFredholm ∧
        P.index = ((jetOperator 2 stripMeasure (M₁ x)).comp (H1 V).subtypeL).index +
          ((jetOperator 2 stripMeasure (M₂ x)).comp (H1 V).subtypeL).index := by
  refine hK.induction_on (p := fun s ↦ ∃ ε > 0, ∃ R₀ : ℝ, ∀ x ∈ s, ∀ R ≥ R₀,
    ∀ P : H1 V →L[ℝ] Lp W 2 stripMeasure,
      ‖P - (jetOperator 2 stripMeasure
        (Function.uncurry (gluedCoeff (Function.curry (M₁ x)) (Function.curry (M₂ x)) R))).comp
          (H1 V).subtypeL‖ ≤ ε →
      P.IsFredholm ∧
        P.index = ((jetOperator 2 stripMeasure (M₁ x)).comp (H1 V).subtypeL).index +
          ((jetOperator 2 stripMeasure (M₂ x)).comp (H1 V).subtypeL).index)
    ⟨1, one_pos, 0, by simp⟩ ?_ ?_ ?_
  · rintro s t hst ⟨ε, hε, R₀, h⟩
    exact ⟨ε, hε, R₀, fun x hx ↦ h x (hst hx)⟩
  · rintro s t ⟨ε, hε, R₀, hs⟩ ⟨ε', hε', R₀', ht⟩
    refine ⟨min ε ε', lt_min hε hε', max R₀ R₀', fun x hx R hR P hP ↦ ?_⟩
    rcases hx with hx | hx
    · exact hs x hx R (le_of_max_le_left hR) P (hP.trans (min_le_left _ _))
    · exact ht x hx R (le_of_max_le_right hR) P (hP.trans (min_le_right _ _))
  · -- Near `x₀ ∈ K`, the pieces are within the radius of the uniform statement at `x₀`.
    intro x₀ hx₀
    obtain ⟨ε, hε, R₀, h⟩ := exists_pos_exists_forall_ge_isFredholm_and_index_eq_of_ae_norm_sub_le
      (hM₁ x₀ hx₀) (hM₂ x₀ hx₀) (h₁ x₀ hx₀) (h₂ x₀ hx₀) (hD₁ x₀ hx₀) (hD₂ x₀ hx₀)
    refine ⟨{x | x ∈ K ∧ (∀ᵐ z ∂stripMeasure, ‖M₁ x z - M₁ x₀ z‖ ≤ ε) ∧
      ∀ᵐ z ∂stripMeasure, ‖M₂ x z - M₂ x₀ z‖ ≤ ε},
      eventually_mem_nhdsWithin.and
        ((eventually_ae_norm_le_of_tendsto_eLpNorm_top (hc₁ x₀ hx₀) hε).and
          (eventually_ae_norm_le_of_tendsto_eLpNorm_top (hc₂ x₀ hx₀) hε)), ε, hε, R₀, ?_⟩
    rintro x ⟨hx, hb₁, hb₂⟩ R hR P hP
    obtain ⟨-, hi₁, -, hi₂, hglue⟩ := h (hM₁ x hx).aestronglyMeasurable
      (hM₂ x hx).aestronglyMeasurable hb₁ hb₂
    rw [hi₁, hi₂]
    exact hglue R hR P hP

end TauCeti.CylinderSobolev
