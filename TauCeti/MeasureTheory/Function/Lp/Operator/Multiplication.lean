/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lp
public import Mathlib.Topology.ContinuousMap.Bounded.Star
public import TauCeti.MeasureTheory.Function.StronglyMeasurable.InnerRegular
import TauCeti.Analysis.InnerProductSpace.StrongUnitary.Basic
import TauCeti.Analysis.Normed.Operator.Basic
import TauCeti.Analysis.Normed.Operator.Dense
import TauCeti.Topology.Compactness.Compact

/-!
# Multiplication by bounded operator fields on `Lᵖ`

Let `X` be a topological space with a Borel measure `μ` that is inner regular with respect to
compact sets on sets of finite measure, for instance the Haar measure `MeasureTheory.Measure.haar`
of a locally compact group. A uniformly bounded operator field acts on `Lᵖ` by
`MeasureTheory.Lp.strongOperatorMultiplication` when each fixed-vector evaluation is continuous,
and on a topological group `G` a strongly continuous uniformly bounded two-variable operator field
`M : G → G → E →L[𝕜] E'` acts on `Lᵖ(G, E)` by `MeasureTheory.Lp.modulationOp` via the modulated
slice `s ↦ M r (r⁻¹ * s)`. In particular, a bounded continuous function `F : X →ᵇ (E →L[𝕜] E')`
acts on `Lᵖ(X, E)`, for `1 ≤ p < ∞`, by pointwise application, `f ↦ (x ↦ F x (f x))`. This file
bundles that action as `BoundedContinuousFunction.mulLp F μ p hp`, a bounded operator of norm at
most `‖F‖`. When `p = 2` and `E = E' = H` is a Hilbert space, `F ↦ F.mulLp μ 2 _` is a unital
⋆-homomorphism `BoundedContinuousFunction.mulL2StarAlgHom` from `X →ᵇ (H →L[𝕜] H)` to the bounded
operators on `L²(X, H)`. A symbol with unitary values gives a unitary operator
(`BoundedContinuousFunction.mulLp_mem_unitary`). These operators carry the coefficient
representation of the regular covariant representation of a C⋆-dynamical system on `L²(G, H)`.

The symbol is not regarded as an element of `L∞`: on a locally compact group that is not
σ-compact, a Haar measure is not σ-finite, and a continuous operator-valued function need not be
a.e. strongly measurable. Mathlib's Hölder multiplication `ContinuousLinearMap.holderL` therefore
does not apply. Each `f ∈ Lᵖ` with `p < ∞` vanishes outside a σ-finite set, however, and there
inner regularity makes `x ↦ F x (f x)` a.e. strongly measurable,
`MeasureTheory.AEFinStronglyMeasurable.aestronglyMeasurable_apply_continuous`.
This is why `p = ∞` is excluded. For scalar symbols in `L∞`,
see `MeasureTheory.Lp.multiplicationOperator`.
-/

public section

noncomputable section

open Filter MeasureTheory Topology
open scoped ENNReal InnerProductSpace

namespace MeasureTheory.Lp

variable {X 𝕜 E E' : Type*} [TopologicalSpace X] [MeasurableSpace X] [R1Space X] [BorelSpace X]
  [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  (μ : Measure X) [μ.InnerRegularCompactLTTop] {p : ℝ≥0∞}

/-- A uniformly bounded, strongly continuous operator field acts pointwise on `Lᵖ`,
for `0 < p < ∞`. Strong continuity requires continuity after evaluation at each vector. -/
theorem memLp_apply_of_continuous_apply (F : X → E →L[𝕜] E')
    (hF : ∀ v, Continuous fun x ↦ F x v)
    {C : ℝ} (hC : ∀ x, ‖F x‖ ≤ C) (hp₀ : p ≠ 0) (hp : p ≠ ∞) (f : Lp E p μ) :
    MemLp (fun x ↦ F x (f x)) p μ :=
  (Lp.memLp f).of_le_mul (c := C)
    (((Lp.memLp f).aefinStronglyMeasurable hp₀ hp).aestronglyMeasurable_apply_continuous hF
      (fun x ↦ (F x).continuous) (fun x ↦ map_zero (F x)))
    (.of_forall fun x ↦ (F x).le_of_opNorm_le (hC x) _)

omit [TopologicalSpace X] [R1Space X] [BorelSpace X] [μ.InnerRegularCompactLTTop] in
private theorem norm_toLp_strongOperatorMultiplication_le (F : X → E →L[𝕜] E') {f : Lp E p μ}
    (hf : MemLp (fun x ↦ F x (f x)) p μ) {C : ℝ} (hC : ∀ x, ‖F x‖ ≤ C) :
    ‖hf.toLp _‖ ≤ C * ‖f‖ :=
  Lp.norm_le_mul_norm_of_ae_le_mul <| by
    filter_upwards [hf.coeFn_toLp] with x hx
    rw [hx]
    exact (F x).le_of_opNorm_le (hC x) _

variable [Fact (1 ≤ p)] in
/-- Pointwise multiplication by a uniformly bounded, strongly continuous operator field,
as a bounded linear map on `Lᵖ` for `1 ≤ p < ∞`. -/
def strongOperatorMultiplication (hp : p ≠ ∞) (F : X → E →L[𝕜] E')
    (hF : ∀ v, Continuous fun x ↦ F x v)
    (hB : ∃ C : ℝ, ∀ x, ‖F x‖ ≤ C) : Lp E p μ →L[𝕜] Lp E' p μ :=
  let mem (f : Lp E p μ) : MemLp (fun x ↦ F x (f x)) p μ := by
    obtain ⟨C, hC⟩ := hB
    exact memLp_apply_of_continuous_apply μ F hF hC (zero_lt_one.trans_le Fact.out).ne' hp f
  LinearMap.mkContinuousOfExistsBound
    { toFun f := (mem f).toLp _
      map_add' f g := by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_add f g] with x hx
        simp only [hx, Pi.add_apply, map_add]
      map_smul' c f := by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_smul c f] with x hx
        simp only [hx, Pi.smul_apply, map_smul] }
    (by
      obtain ⟨C, hC⟩ := hB
      exact ⟨C, fun f ↦ norm_toLp_strongOperatorMultiplication_le μ F (mem f) hC⟩)

/-- Multiplication by a strongly continuous operator field acts by pointwise application
almost everywhere. -/
theorem strongOperatorMultiplication_ae [Fact (1 ≤ p)] (hp : p ≠ ∞) (F : X → E →L[𝕜] E')
    (hF : ∀ v, Continuous fun x ↦ F x v) (hB : ∃ C : ℝ, ∀ x, ‖F x‖ ≤ C) (f : Lp E p μ) :
    strongOperatorMultiplication μ hp F hF hB f =ᵐ[μ] fun x ↦ F x (f x) := by
  obtain ⟨C, hC⟩ := hB
  exact
    (memLp_apply_of_continuous_apply μ F hF hC (zero_lt_one.trans_le Fact.out).ne' hp f).coeFn_toLp

/-- The operator norm of multiplication is bounded by any nonnegative uniform bound on
the field. -/
theorem norm_strongOperatorMultiplication_le [Fact (1 ≤ p)] (hp : p ≠ ∞) (F : X → E →L[𝕜] E')
    (hF : ∀ v, Continuous fun x ↦ F x v) (hB : ∃ C : ℝ, ∀ x, ‖F x‖ ≤ C)
    {C : ℝ} (hC₀ : 0 ≤ C) (hC : ∀ x, ‖F x‖ ≤ C) :
    ‖strongOperatorMultiplication μ hp F hF hB‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ hC₀ fun f ↦ norm_toLp_strongOperatorMultiplication_le μ F
    (memLp_apply_of_continuous_apply μ F hF hC (zero_lt_one.trans_le Fact.out).ne' hp f) hC

section Algebra

variable [Fact (1 ≤ p)] (hp : p ≠ ∞)

/-- The zero operator field acts as zero on `Lᵖ`. -/
@[simp]
theorem strongOperatorMultiplication_zero (h₀ : ∀ v, Continuous fun x ↦ (0 : X → E →L[𝕜] E') x v)
    (hC : ∃ C : ℝ, ∀ x, ‖(0 : X → E →L[𝕜] E') x‖ ≤ C) :
    strongOperatorMultiplication μ hp (0 : X → E →L[𝕜] E') h₀ hC = 0 := by
  ext1 f
  refine Lp.ext ?_
  rw [_root_.zero_apply]
  filter_upwards [strongOperatorMultiplication_ae μ hp (0 : X → E →L[𝕜] E') h₀ hC f,
    Lp.coeFn_zero E' p μ] with x h₁ h₂
  rw [h₁, h₂]
  simp

/-- The constant identity field acts as the identity on `Lᵖ`. -/
@[simp]
theorem strongOperatorMultiplication_one (h₁ : ∀ v, Continuous fun x ↦ (1 : X → E →L[𝕜] E) x v)
    (hC : ∃ C : ℝ, ∀ x, ‖(1 : X → E →L[𝕜] E) x‖ ≤ C) :
    strongOperatorMultiplication μ hp (1 : X → E →L[𝕜] E) h₁ hC = 1 := by
  ext1 f
  refine Lp.ext ?_
  simpa using strongOperatorMultiplication_ae μ hp (1 : X → E →L[𝕜] E) h₁ hC f

/-- The sum of two operator fields acts as the sum of their multiplication operators. -/
theorem strongOperatorMultiplication_add (F G : X → E →L[𝕜] E')
    (hF : ∀ v, Continuous fun x ↦ F x v) (hG : ∀ v, Continuous fun x ↦ G x v)
    (hFG : ∀ v, Continuous fun x ↦ (F + G) x v)
    (hC : ∃ C : ℝ, ∀ x, ‖F x‖ ≤ C) (hD : ∃ D : ℝ, ∀ x, ‖G x‖ ≤ D)
    (hB : ∃ B : ℝ, ∀ x, ‖(F + G) x‖ ≤ B) :
    strongOperatorMultiplication μ hp (F + G) hFG hB =
      strongOperatorMultiplication μ hp F hF hC + strongOperatorMultiplication μ hp G hG hD := by
  ext1 f
  refine Lp.ext ?_
  rw [_root_.add_apply]
  filter_upwards [strongOperatorMultiplication_ae μ hp _ hFG hB f,
    strongOperatorMultiplication_ae μ hp F hF hC f,
    strongOperatorMultiplication_ae μ hp G hG hD f,
    Lp.coeFn_add (strongOperatorMultiplication μ hp F hF hC f)
      (strongOperatorMultiplication μ hp G hG hD f)] with x h₁ h₂ h₃ h₄
  rw [h₁, h₄]
  simp [h₂, h₃]

/-- Scaling an operator field scales its multiplication operator by the same scalar. -/
theorem strongOperatorMultiplication_smul (c : 𝕜) (F : X → E →L[𝕜] E')
    (hF : ∀ v, Continuous fun x ↦ F x v) (hcF : ∀ v, Continuous fun x ↦ (c • F) x v)
    (hC : ∃ C : ℝ, ∀ x, ‖F x‖ ≤ C) (hB : ∃ B : ℝ, ∀ x, ‖(c • F) x‖ ≤ B) :
    strongOperatorMultiplication μ hp (c • F) hcF hB =
      c • strongOperatorMultiplication μ hp F hF hC := by
  ext1 f
  refine Lp.ext ?_
  rw [_root_.smul_apply]
  filter_upwards [strongOperatorMultiplication_ae μ hp _ hcF hB f,
    strongOperatorMultiplication_ae μ hp F hF hC f,
    Lp.coeFn_smul c (strongOperatorMultiplication μ hp F hF hC f)] with x h₁ h₂ h₃
  simp [h₁, h₂, h₃]

/-- Pointwise composition of operator fields acts by composing the multiplication operators
in the same order. -/
theorem strongOperatorMultiplication_comp {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace 𝕜 E'']
    (F : X → E' →L[𝕜] E'') (G : X → E →L[𝕜] E')
    (hF : ∀ v, Continuous fun x ↦ F x v) (hG : ∀ v, Continuous fun x ↦ G x v)
    (hFG : ∀ v, Continuous fun x ↦ (F x).comp (G x) v)
    (hC : ∃ C : ℝ, ∀ x, ‖F x‖ ≤ C) (hD : ∃ D : ℝ, ∀ x, ‖G x‖ ≤ D)
    (hB : ∃ B : ℝ, ∀ x, ‖(F x).comp (G x)‖ ≤ B) :
    strongOperatorMultiplication μ hp (fun x ↦ (F x).comp (G x)) hFG hB =
      (strongOperatorMultiplication μ hp F hF hC).comp
        (strongOperatorMultiplication μ hp G hG hD) := by
  ext1 f
  refine Lp.ext ?_
  rw [ContinuousLinearMap.comp_apply]
  filter_upwards [strongOperatorMultiplication_ae μ hp _ hFG hB f,
    strongOperatorMultiplication_ae μ hp F hF hC (strongOperatorMultiplication μ hp G hG hD f),
    strongOperatorMultiplication_ae μ hp G hG hD f] with x h₁ h₂ h₃
  simp [h₁, h₂, h₃]

end Algebra

section Hilbert

variable {𝕜 H H' : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace 𝕜 H'] [CompleteSpace H']

/-- If the pointwise adjoint field is strongly continuous, it acts on `L²` by the adjoint of the
original multiplication operator. -/
theorem adjoint_strongOperatorMultiplication (F : X → H →L[𝕜] H')
    (hF : ∀ v, Continuous fun x ↦ F x v)
    (hB : ∃ C : ℝ, ∀ x, ‖F x‖ ≤ C)
    (hF' : ∀ v, Continuous fun x ↦ ContinuousLinearMap.adjoint (F x) v) :
    ContinuousLinearMap.adjoint
      (strongOperatorMultiplication (p := 2) μ ENNReal.ofNat_ne_top F hF hB) =
      strongOperatorMultiplication (p := 2) μ ENNReal.ofNat_ne_top
        (fun x ↦ ContinuousLinearMap.adjoint (F x)) hF'
        (by
          obtain ⟨C, hC⟩ := hB
          exact ⟨C, fun x ↦ by simpa only [ContinuousLinearMap.adjoint.norm_map] using hC x⟩) := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun f g ↦ ?_).symm
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [strongOperatorMultiplication_ae μ ENNReal.ofNat_ne_top _ hF' _ f,
    strongOperatorMultiplication_ae μ ENNReal.ofNat_ne_top F hF hB g] with x hx hy
  rw [hx, hy, ContinuousLinearMap.adjoint_inner_left]

end Hilbert

/-- Pointwise multiplication by a uniformly bounded family acts strongly continuously on
`Lᵖ` when the symbol is jointly continuous after evaluation at each fixed vector. The parameter
space can be arbitrary, so this also applies to nets in groups without a countability axiom. -/
theorem continuous_strongOperatorMultiplication_apply {Z : Type*} [TopologicalSpace Z]
    [Fact (1 ≤ p)] (hp : p ≠ ∞) (F : Z → X → E →L[𝕜] E')
    (hF : ∀ v, Continuous fun q : Z × X ↦ F q.1 q.2 v)
    {C : ℝ} (hC : ∀ z x, ‖F z x‖ ≤ C) (ξ : Lp E p μ) :
    Continuous fun z ↦ strongOperatorMultiplication μ hp (F z)
      (fun v ↦ (hF v).comp (continuous_const.prodMk continuous_id)) ⟨C, hC z⟩ ξ := by
  let M (z : Z) := strongOperatorMultiplication μ hp (F z)
    (fun v ↦ (hF v).comp (continuous_const.prodMk continuous_id)) ⟨C, hC z⟩
  have hM z (u : Lp E p μ) : M z u =ᵐ[μ] fun x ↦ F z x (u x) :=
    strongOperatorMultiplication_ae μ hp _ _ _ u
  refine ContinuousLinearMap.continuous_apply_of_dense
    (f := M) (MeasureTheory.Lp.simpleFunc.dense hp)
    (fun z ↦ norm_strongOperatorMultiplication_le μ hp _ _ _ (le_max_right C 0)
      fun x ↦ (hC z x).trans (le_max_left C 0)) ?_ ξ
  intro u hu
  lift u to Lp.simpleFunc E p μ using hu
  induction u using Lp.simpleFunc.induction (zero_lt_one.trans_le Fact.out).ne' hp with
  | add _ _ _ ihf ihg =>
    simp only [AddSubgroup.coe_add, map_add]
    exact ihf.add ihg
  | @indicatorConst c s hs hμs =>
    dsimp only [Lp.simpleFunc.coe_indicatorConst]
    refine continuous_iff_continuousAt.2 fun z₀ ↦ Metric.continuousAt_iff'.2 fun ε hε ↦ ?_
    let B : ℝ := 2 * max C 0 * ‖c‖ + 1
    have hB : 0 < B := by positivity
    have hp₀ : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
    have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp₀ hp
    let η : ℝ≥0∞ := ENNReal.ofReal ((ε / (2 * B)) ^ p.toReal)
    have hη_ne_zero : η ≠ 0 :=
      (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos (by positivity) _)).ne'
    obtain ⟨K, hKs, hK, hKm, hμK⟩ := hs.exists_isCompact_isClosed_sdiff_lt hμs.ne hη_ne_zero
    have hKμ : μ K ≠ ∞ := ((measure_mono hKs).trans_lt hμs).ne
    have hKm' : MeasurableSet K := hKm.measurableSet
    have hsK : MeasurableSet (s \ K) := hs.diff hKm'
    have hsKμ : μ (s \ K) ≠ ∞ := ((measure_mono Set.sdiff_subset).trans_lt hμs).ne
    let a : ℝ := μ.real K ^ (1 / p.toReal)
    have ha : 0 ≤ a := Real.rpow_nonneg measureReal_nonneg _
    let δ : ℝ := (ε / 2) / (a + 1)
    have hδ : 0 < δ := div_pos (half_pos hε) (add_pos_of_nonneg_of_pos ha zero_lt_one)
    have hd : Continuous fun q : Z × X ↦ ‖F q.1 q.2 c - F z₀ q.2 c‖ :=
      ((hF c).sub ((hF c).comp (continuous_const.prodMk continuous_snd))).norm
    have hsmall : ∀ᶠ z in 𝓝 z₀, ∀ x ∈ K, ‖F z x c - F z₀ x c‖ < δ := by
      refine hK.eventually_forall_mem_of_tendsto_prod_nhds (g := fun _ ↦ 0) (isOpen_Iio (a := δ))
        (fun x _ ↦ ?_) (fun _ _ ↦ hδ)
      rw [← nhds_prod_eq]
      simpa only [sub_self, _root_.norm_zero] using hd.tendsto (z₀, x)
    filter_upwards [hsmall] with z hz
    rw [_root_.dist_eq_norm]
    let u₀ : Lp E p μ := indicatorConstLp p hs hμs.ne c
    have hbound : ‖M z u₀ - M z₀ u₀‖ ≤
        ‖indicatorConstLp p hKm' hKμ δ‖ + ‖indicatorConstLp p hsK hsKμ B‖ := by
      refine (Lp.norm_le_norm_of_ae_le ?_).trans (norm_add_le _ _)
      filter_upwards [Lp.coeFn_sub (M z u₀) (M z₀ u₀), hM z u₀, hM z₀ u₀,
        Lp.coeFn_add (indicatorConstLp p hKm' hKμ δ) (indicatorConstLp p hsK hsKμ B),
        indicatorConstLp_coeFn (p := p) (hs := hs) (hμs := hμs.ne) (c := c),
        indicatorConstLp_coeFn (p := p) (hs := hKm') (hμs := hKμ) (c := δ),
        indicatorConstLp_coeFn (p := p) (hs := hsK) (hμs := hsKμ) (c := B)]
        with x hsub hz' hz₀' hadd hi hiK hisK
      rw [hsub, Pi.sub_apply, hz', hz₀', hi, hadd, Pi.add_apply, hiK, hisK]
      by_cases hxs : x ∈ s
      · rw [Set.indicator_of_mem hxs]
        by_cases hxK : x ∈ K
        · have hx_not : x ∉ s \ K := fun h ↦ h.2 hxK
          rw [Set.indicator_of_mem hxK, Set.indicator_of_notMem hx_not, add_zero,
            Real.norm_of_nonneg (by positivity)]
          exact (hz x hxK).le
        · have hxsK : x ∈ s \ K := ⟨hxs, hxK⟩
          rw [Set.indicator_of_notMem hxK, Set.indicator_of_mem hxsK, zero_add,
            Real.norm_of_nonneg (by positivity)]
          calc
            ‖F z x c - F z₀ x c‖ ≤ ‖F z x c‖ + ‖F z₀ x c‖ := norm_sub_le _ _
            _ ≤ max C 0 * ‖c‖ + max C 0 * ‖c‖ :=
              add_le_add ((F z x).le_of_opNorm_le ((hC z x).trans (le_max_left C 0)) c)
                ((F z₀ x).le_of_opNorm_le ((hC z₀ x).trans (le_max_left C 0)) c)
            _ ≤ B := by dsimp only [B]; linarith
      · have hxK : x ∉ K := fun h ↦ hxs (hKs h)
        have hxsK : x ∉ s \ K := fun h ↦ hxs h.1
        simp [Set.indicator_of_notMem hxs, Set.indicator_of_notMem hxK,
          Set.indicator_of_notMem hxsK]
    have hterm₁ : ‖indicatorConstLp p hKm' hKμ δ‖ < ε / 2 := by
      rw [norm_indicatorConstLp hp₀ hp, Real.norm_of_nonneg hδ.le]
      change δ * a < ε / 2
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : 0 < a + 1)]
      nlinarith
    have hterm₂ : ‖indicatorConstLp p hsK hsKμ B‖ < ε / 2 := by
      rw [norm_indicatorConstLp hp₀ hp, Real.norm_of_nonneg hB.le]
      have hreal_lt : μ.real (s \ K) < (ε / (2 * B)) ^ p.toReal := by
        calc
          μ.real (s \ K) < η.toReal :=
            ENNReal.toReal_strict_mono ENNReal.ofReal_lt_top.ne hμK
          _ = (ε / (2 * B)) ^ p.toReal := ENNReal.toReal_ofReal (by positivity)
      have hrpow_lt : μ.real (s \ K) ^ (1 / p.toReal) < ε / (2 * B) := by
        calc
          μ.real (s \ K) ^ (1 / p.toReal)
              < ((ε / (2 * B)) ^ p.toReal) ^ (1 / p.toReal) :=
                Real.rpow_lt_rpow measureReal_nonneg hreal_lt (by positivity)
          _ = ε / (2 * B) := by
            rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hp_pos.ne', Real.rpow_one]
      calc
        B * μ.real (s \ K) ^ (1 / p.toReal) < B * (ε / (2 * B)) :=
          mul_lt_mul_of_pos_left hrpow_lt hB
        _ = ε / 2 := by field_simp
    linarith [hbound, hterm₁, hterm₂]

section Unitary

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H]

/-- A strongly continuous field of unitary operators acts unitarily on `L²`. -/
theorem strongOperatorMultiplication_mem_unitary (F : X → H →L[𝕜] H)
    (hF : ∀ v, Continuous fun x ↦ F x v)
    (hB : ∃ C : ℝ, ∀ x, ‖F x‖ ≤ C) (hU : ∀ x, F x ∈ unitary (H →L[𝕜] H)) :
    strongOperatorMultiplication (p := 2) μ ENNReal.ofNat_ne_top F hF hB ∈
      unitary (Lp H 2 μ →L[𝕜] Lp H 2 μ) := by
  have hF' := TauCeti.StrongUnitary.continuous_adjoint_apply_of_mem_unitary hF hU
  have hB' : ∃ C : ℝ, ∀ x, ‖ContinuousLinearMap.adjoint (F x)‖ ≤ C := by
    simpa only [ContinuousLinearMap.adjoint.norm_map] using hB
  let T := strongOperatorMultiplication (p := 2) μ ENNReal.ofNat_ne_top F hF hB
  let S := strongOperatorMultiplication (p := 2) μ ENNReal.ofNat_ne_top
    (fun x ↦ ContinuousLinearMap.adjoint (F x)) hF' hB'
  have hSF (x) : (ContinuousLinearMap.adjoint (F x)).comp (F x) = 1 := by
    simpa only [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.mul_def] using
      Unitary.star_mul_self_of_mem (hU x)
  have hFS (x) : (F x).comp (ContinuousLinearMap.adjoint (F x)) = 1 := by
    simpa only [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.mul_def] using
      Unitary.mul_star_self_of_mem (hU x)
  have hadj : S = star T := by
    rw [ContinuousLinearMap.star_eq_adjoint]
    exact (adjoint_strongOperatorMultiplication μ F hF hB hF').symm
  refine Unitary.mem_iff.2 ⟨?_, ?_⟩
  · rw [← hadj]
    rw [ContinuousLinearMap.mul_def,
      ← strongOperatorMultiplication_comp (p := 2) μ ENNReal.ofNat_ne_top
      (fun x ↦ ContinuousLinearMap.adjoint (F x)) F hF' hF
      (fun v ↦ by simp only [hSF]; exact continuous_const) hB' hB
      ⟨‖(1 : H →L[𝕜] H)‖, fun x ↦ by rw [hSF]⟩]
    simp only [show (fun x ↦ (ContinuousLinearMap.adjoint (F x)).comp (F x)) = 1
      from funext hSF, strongOperatorMultiplication_one]
  · rw [← hadj]
    rw [ContinuousLinearMap.mul_def,
      ← strongOperatorMultiplication_comp (p := 2) μ ENNReal.ofNat_ne_top F
      (fun x ↦ ContinuousLinearMap.adjoint (F x)) hF hF'
      (fun v ↦ by simp only [hFS]; exact continuous_const) hB hB'
      ⟨‖(1 : H →L[𝕜] H)‖, fun x ↦ by rw [hFS]⟩]
    simp only [show (fun x ↦ (F x).comp (ContinuousLinearMap.adjoint (F x))) = 1
      from funext hFS, strongOperatorMultiplication_one]

end Unitary

section Modulation

variable {G 𝕜 E E' : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]
  [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  (μ : Measure G) [μ.InnerRegularCompactLTTop] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)

/-- Pointwise left multiplication on `Lp E p μ` by the modulated operator slice
`s ↦ M r (r⁻¹ * s)` for a uniformly bounded strongly continuous two-variable operator field
`M : G → G → E →L[𝕜] E'`. -/
def modulationOp (M : G → G → E →L[𝕜] E')
    (hM_cont : ∀ v : E, Continuous fun q : G × G => M q.1 q.2 v)
    {C : ℝ} (hM_norm : ∀ r t, ‖M r t‖ ≤ C) (r : G) : Lp E p μ →L[𝕜] Lp E' p μ :=
  strongOperatorMultiplication μ hp (fun s => M r (r⁻¹ * s))
    (fun v => (hM_cont v).comp (continuous_const.prodMk (continuous_const.inv.mul continuous_id)))
    ⟨C, fun _ => hM_norm _ _⟩

/-- `MeasureTheory.Lp.modulationOp` acts almost everywhere by `s ↦ M r (r⁻¹ * s) (u s)`. -/
theorem coeFn_modulationOp (M : G → G → E →L[𝕜] E')
    (hM_cont : ∀ v : E, Continuous fun q : G × G => M q.1 q.2 v)
    {C : ℝ} (hM_norm : ∀ r t, ‖M r t‖ ≤ C) (r : G) (u : Lp E p μ) :
    modulationOp μ hp M hM_cont hM_norm r u =ᵐ[μ] fun s => M r (r⁻¹ * s) (u s) :=
  strongOperatorMultiplication_ae μ hp _ _ _ u

/-- Evaluating `MeasureTheory.Lp.modulationOp` at a fixed `u : Lp E p μ` depends continuously on
the group parameter `r : G`. -/
@[fun_prop]
theorem continuous_modulationOp_apply (M : G → G → E →L[𝕜] E')
    (hM_cont : ∀ v : E, Continuous fun q : G × G => M q.1 q.2 v)
    {C : ℝ} (hM_norm : ∀ r t, ‖M r t‖ ≤ C) (u : Lp E p μ) :
    Continuous fun r => modulationOp μ hp M hM_cont hM_norm r u := by
  let F : G → G → E →L[𝕜] E' := fun r s => M r (r⁻¹ * s)
  have hF : ∀ v : E, Continuous fun q : G × G => F q.1 q.2 v := fun v =>
    (hM_cont v).comp (continuous_fst.prodMk (continuous_fst.inv.mul continuous_snd))
  exact continuous_strongOperatorMultiplication_apply μ hp F hF (fun _ _ => hM_norm _ _) u

/-- The operator norm of `MeasureTheory.Lp.modulationOp μ hp M hM_cont hM_norm r` is bounded by any
nonnegative uniform bound on `M`. -/
theorem norm_modulationOp_le (M : G → G → E →L[𝕜] E')
    (hM_cont : ∀ v : E, Continuous fun q : G × G => M q.1 q.2 v)
    {C : ℝ} (hC₀ : 0 ≤ C) (hM_norm : ∀ r t, ‖M r t‖ ≤ C) (r : G) :
    ‖modulationOp μ hp M hM_cont hM_norm r‖ ≤ C :=
  norm_strongOperatorMultiplication_le μ hp (fun s => M r (r⁻¹ * s))
    (fun v => (hM_cont v).comp (continuous_const.prodMk (continuous_const.inv.mul continuous_id)))
    ⟨C, fun _ => hM_norm _ _⟩ hC₀ fun _ => hM_norm _ _

/-- Specializing `MeasureTheory.Lp.modulationOp` to the identity operator field recovers the
identity operator on `Lp E p μ`. -/
@[simp]
theorem modulationOp_id (r : G) :
    modulationOp μ hp (fun _ _ => ContinuousLinearMap.id 𝕜 E) (fun _ => continuous_const)
      (fun _ _ => ContinuousLinearMap.norm_id_le) r = ContinuousLinearMap.id 𝕜 (Lp E p μ) := by
  ext1 u
  refine Lp.ext ?_
  filter_upwards [coeFn_modulationOp μ hp (fun _ _ => ContinuousLinearMap.id 𝕜 E)
    (fun _ => continuous_const) (fun _ _ => ContinuousLinearMap.norm_id_le) r u] with s hs
  exact hs

end Modulation

end MeasureTheory.Lp

namespace BoundedContinuousFunction

variable {X 𝕜 E E' : Type*} [TopologicalSpace X] [MeasurableSpace X] [R1Space X] [BorelSpace X]
  [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {μ : Measure X} [μ.InnerRegularCompactLTTop]

section Lp

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)

variable (μ p) in
/-- Pointwise application of a bounded continuous operator-valued function `F`, as a bounded
operator `f ↦ (x ↦ F x (f x))` from `Lᵖ(X, E)` to `Lᵖ(X, E')` for `1 ≤ p < ∞`. -/
def mulLp (F : X →ᵇ (E →L[𝕜] E')) : Lp E p μ →L[𝕜] Lp E' p μ :=
  Lp.strongOperatorMultiplication μ hp F
    (fun v ↦ F.continuous.clm_apply (continuous_const (y := v)))
    ⟨‖F‖, F.norm_coe_le_norm⟩

/-- The multiplication operator acts by pointwise application almost everywhere. -/
theorem coeFn_mulLp (F : X →ᵇ (E →L[𝕜] E')) (f : Lp E p μ) :
    F.mulLp μ p hp f =ᵐ[μ] fun x ↦ F x (f x) :=
  Lp.strongOperatorMultiplication_ae μ hp F
    (fun v ↦ F.continuous.clm_apply (continuous_const (y := v)))
    ⟨‖F‖, F.norm_coe_le_norm⟩ f

variable {hp}

/-- Multiplication operators are determined by their pointwise action: an `Lᵖ` class equal almost
everywhere to `x ↦ F x (f x)` is `F.mulLp μ p hp f`. -/
theorem mulLp_eq_iff {F : X →ᵇ (E →L[𝕜] E')} {f : Lp E p μ} {g : Lp E' p μ} :
    F.mulLp μ p hp f = g ↔ (fun x ↦ F x (f x)) =ᵐ[μ] g :=
  ⟨fun h ↦ h ▸ (F.coeFn_mulLp hp f).symm, fun h ↦ Lp.ext ((F.coeFn_mulLp hp f).trans h)⟩

/-- The operator norm of a multiplication operator is at most the supremum norm of its symbol. -/
theorem norm_mulLp_le (F : X →ᵇ (E →L[𝕜] E')) : ‖F.mulLp μ p hp‖ ≤ ‖F‖ :=
  Lp.norm_strongOperatorMultiplication_le μ hp F _ _ (norm_nonneg F) F.norm_coe_le_norm

@[simp]
theorem mulLp_zero : (0 : X →ᵇ (E →L[𝕜] E')).mulLp μ p hp = 0 := by
  unfold mulLp
  exact Lp.strongOperatorMultiplication_zero μ hp _ _

@[simp]
theorem mulLp_add (F G : X →ᵇ (E →L[𝕜] E')) :
    (F + G).mulLp μ p hp = F.mulLp μ p hp + G.mulLp μ p hp := by
  unfold mulLp
  exact Lp.strongOperatorMultiplication_add μ hp F G _ _ _ _ _ _

@[simp]
theorem mulLp_smul (c : 𝕜) (F : X →ᵇ (E →L[𝕜] E')) :
    (c • F).mulLp μ p hp = c • F.mulLp μ p hp := by
  unfold mulLp
  exact Lp.strongOperatorMultiplication_smul μ hp c F _ _ _ _

/-- Multiplication by the constant identity function is the identity operator. -/
@[simp]
theorem mulLp_one : (1 : X →ᵇ (E →L[𝕜] E)).mulLp μ p hp = 1 := by
  unfold mulLp
  exact Lp.strongOperatorMultiplication_one μ hp _ _

/-- Multiplication operators compose by pointwise composition of their symbols. -/
@[simp]
theorem mulLp_mul (F G : X →ᵇ (E →L[𝕜] E)) :
    (F * G).mulLp μ p hp = F.mulLp μ p hp * G.mulLp μ p hp := by
  unfold mulLp
  rw [ContinuousLinearMap.mul_def]
  exact Lp.strongOperatorMultiplication_comp μ hp F G _ _ _ _ _ _

end Lp

section Hilbert

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- The adjoint of multiplication by `F` is multiplication by the pointwise adjoint `star F`. -/
@[simp]
theorem adjoint_mulLp (F : X →ᵇ (H →L[𝕜] H)) :
    ContinuousLinearMap.adjoint (F.mulLp μ 2 ENNReal.ofNat_ne_top) =
      (star F).mulLp μ 2 ENNReal.ofNat_ne_top := by
  unfold mulLp
  have hF' (v : H) : Continuous fun x ↦ ContinuousLinearMap.adjoint (F x) v := by
    simpa only [BoundedContinuousFunction.star_apply, ContinuousLinearMap.star_eq_adjoint] using
      (star F).continuous.clm_apply (continuous_const (y := v))
  simpa only [← ContinuousLinearMap.star_eq_adjoint, ← BoundedContinuousFunction.star_apply] using
    Lp.adjoint_strongOperatorMultiplication μ F
      (fun v ↦ F.continuous.clm_apply (continuous_const (y := v)))
      ⟨‖F‖, F.norm_coe_le_norm⟩ hF'

variable (μ) in
/-- Multiplication of `L²(X, H)` by bounded continuous operator-valued functions, as a unital
⋆-homomorphism into the bounded operators on `L²(X, H)`. -/
def mulL2StarAlgHom : (X →ᵇ (H →L[𝕜] H)) →⋆ₐ[𝕜] (Lp H 2 μ →L[𝕜] Lp H 2 μ) where
  toFun F := F.mulLp μ 2 ENNReal.ofNat_ne_top
  map_one' := mulLp_one
  map_mul' := mulLp_mul
  map_zero' := mulLp_zero
  map_add' := mulLp_add
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, mulLp_smul, mulLp_one]
  map_star' F := by
    rw [ContinuousLinearMap.star_eq_adjoint, adjoint_mulLp]

@[simp]
theorem mulL2StarAlgHom_apply (F : X →ᵇ (H →L[𝕜] H)) :
    mulL2StarAlgHom μ F = F.mulLp μ 2 ENNReal.ofNat_ne_top :=
  (rfl)

/-- Multiplication by a bounded continuous function with unitary values is a unitary operator on
`L²(X, H)`, so `Unitary.linearIsometryEquiv` makes it a linear isometry equivalence. -/
theorem mulLp_mem_unitary {F : X →ᵇ (H →L[𝕜] H)} (hF : ∀ x, F x ∈ unitary (H →L[𝕜] H)) :
    F.mulLp μ 2 ENNReal.ofNat_ne_top ∈ unitary (Lp H 2 μ →L[𝕜] Lp H 2 μ) :=
  Lp.strongOperatorMultiplication_mem_unitary μ F
    (fun v ↦ F.continuous.clm_apply (continuous_const (y := v)))
    ⟨‖F‖, F.norm_coe_le_norm⟩ hF

end Hilbert

end BoundedContinuousFunction
