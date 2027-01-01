/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
public import TauCeti.MeasureTheory.Function.Lp.Restriction
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# Convergence of Hölder bilinear products

Continuous bilinear maps send convergent pairs of `Lp` classes at Hölder exponents to convergent
products. On finite-measure subsets, this gives convergence in the `L¹` distance of arbitrary
almost-everywhere representatives. For functions, if `fᵢ → f` in `Lᵖ` and `gᵢ → g` in `L^q`, then
`B (fᵢ x) (gᵢ x) → B (f x) (g x)` in `L^r` for `1/r = 1/p + 1/q`
(`ContinuousLinearMap.tendsto_eLpNorm_bilin_sub`), for every exponent and with no measurability
assumption on `fᵢ` and `gᵢ`. In particular, if `uᵢ → w` in `L^q` and `fᵢ → B(a, w)` in `L^r`, for a
fixed `a ∈ Lᵖ`, then `fᵢ - B(a, uᵢ) → 0` in `L^r` (`ContinuousLinearMap.tendsto_eLpNorm_sub_bilin`).
If instead the `hᵢ` are bounded in `L^∞` and tend to `0` only in `L¹`, then `B (hᵢ x) (g x) → 0` in
`L^q` for every fixed `g ∈ L^q` with `q < ∞`
(`ContinuousLinearMap.tendsto_eLpNorm_bilin_of_eLpNorm_top_le`).

Hölder multiplication also preserves compactness. If `V : X → L^q` is a compact operator and
`ι : X → L^s` is a bounded operator with the same values, then for `a ∈ L^p` with `p < ∞` and
`1/p + 1/s = 1/q` the operator `u ↦ B(a, ι u) : X → L^q` is compact, although `ι` itself need not
be. For a simple function `a`, which lies in `L^∞`, the operator factors through `V`. Simple
functions are dense in `L^p`, the operator depends continuously on `a`, and compact operators form
a closed set. For a bounded coefficient `α ∈ L^∞` the composite `u ↦ (V u) α` is compact directly,
since Hölder multiplication `L^∞ × L^q → L^q` is bounded.

Pointwise application `f ↦ (x ↦ Φ x (f x))` of an `L^∞` function `Φ` of operators `E →L F` is
Hölder multiplication `L^∞ × L^p → L^p`. Where `Ψ Φ = 1` almost everywhere it is undone by
application of `Ψ` (`ContinuousLinearMap.holder_holder_of_comp_eq_id`), so for a two-sided
pointwise inverse it is a continuous linear equivalence `MeasureTheory.Lp.pointwiseApplyEquiv`
from `L^p(E)` to `L^p(F)`. The `L^∞` classes of pointwise inverse functions are again pointwise
inverse almost everywhere (`MeasureTheory.Lp.ae_comp_eq_id_of_ae_eq`). Multiplication and scalar
multiplication via `ContinuousLinearMap.mul` and `ContinuousLinearMap.lsmul` coincide with
heterogeneous `Lp` scalar multiplication
(`ContinuousLinearMap.holder_mul_eq_smul`, `ContinuousLinearMap.holder_lsmul_eq_smul`).
-/

public section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace ContinuousLinearMap

/-- A Hölder product agrees with the bilinear product of chosen representatives for any
dominated measure. -/
theorem holderL_ae_eq_of_measure_le {E F G H : Type*} [MeasurableSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {μ : Measure E} {p q r : ENNReal}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ r)] [ENNReal.HolderTriple p q r]
    (B : F →L[ℝ] G →L[ℝ] H) {ν : Measure E} (hν : ν ≤ μ)
    (a : Lp F p μ) (c : Lp G q μ)
    {f : E → F} {g : E → G} (ha : a =ᵐ[ν] f) (hc : c =ᵐ[ν] g) :
    B.holderL μ p q r a c =ᵐ[ν] fun x => B (f x) (g x) := by
  filter_upwards [(B.coeFn_holder (r := r) a c).filter_mono (ae_mono hν), ha, hc] with x h₁ h₂ h₃
  exact h₁.trans (congrArg₂ (fun u v => B u v) h₂ h₃)

/-- **Hölder's inequality for a multiple of the product of two norms.** For `1/r = 1/p + 1/q`, the
function `C ‖f‖ ‖g‖` has `L^r` seminorm at most `C ‖f‖_{Lᵖ} ‖g‖_{L^q}`. -/
theorem _root_.TauCeti.eLpNorm_const_mul_norm_mul_norm_le {α F G : Type*} [MeasurableSpace α]
    {μ : Measure α} [NormedAddCommGroup F] [NormedAddCommGroup G] {p q r : ℝ≥0∞}
    [ENNReal.HolderTriple p q r] {f : α → F} {g : α → G} (C : ℝ≥0) (hf : AEStronglyMeasurable f μ)
    (hg : AEStronglyMeasurable g μ) :
    eLpNorm (fun x => (C : ℝ) * (‖f x‖ * ‖g x‖)) r μ ≤ C * (eLpNorm f p μ * eLpNorm g q μ) := by
  refine (eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (p := p) (q := q) (r := r)
    (fun (y : F) (z : G) => (C : ℝ) * (‖y‖ * ‖z‖)) C
    (by simp only [Function.uncurry_def]; fun_prop) hf hg
    (.of_forall fun x => ?_)).trans_eq (mul_assoc _ _ _)
  exact ((Real.norm_of_nonneg (by positivity)).trans (mul_assoc _ _ _).symm).le

/-- **Hölder products of convergent functions converge.** Let `B` be a continuous bilinear map and
let `1/r = 1/p + 1/q`. If `fᵢ → f` in `Lᵖ` and `gᵢ → g` in `L^q`, with `f ∈ Lᵖ` and `g ∈ L^q`, then
`B (fᵢ x) (gᵢ x) → B (f x) (g x)` in `L^r`. -/
theorem tendsto_eLpNorm_bilin_sub {α ι 𝕜 E F G : Type*} [MeasurableSpace α] {μ : Measure α}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G] {p q r : ℝ≥0∞}
    [ENNReal.HolderTriple p q r] (B : E →L[𝕜] F →L[𝕜] G) {l : Filter ι} {f : ι → α → E}
    {f₀ : α → E} {g : ι → α → F} {g₀ : α → F} (hf₀ : MemLp f₀ p μ) (hg₀ : MemLp g₀ q μ)
    (hf : Tendsto (fun i ↦ eLpNorm (f i - f₀) p μ) l (𝓝 0))
    (hg : Tendsto (fun i ↦ eLpNorm (g i - g₀) q μ) l (𝓝 0)) :
    Tendsto (fun i ↦ eLpNorm (fun x ↦ B (f i x) (g i x) - B (f₀ x) (g₀ x)) r μ) l (𝓝 0) := by
  -- Expand `B fᵢ gᵢ - B f g = B (fᵢ - f) (gᵢ - g) + (B (fᵢ - f) g + B f (gᵢ - g))` and bound each
  -- term by Hölder's inequality; the errors are measurable once their norms are finite.
  set C := ENNReal.LpAddConst r
  have hlim : Tendsto (fun i ↦ C * (‖B‖ₑ * eLpNorm (f i - f₀) p μ * eLpNorm (g i - g₀) q μ +
      C * (‖B‖ₑ * eLpNorm (f i - f₀) p μ * eLpNorm g₀ q μ +
        ‖B‖ₑ * eLpNorm f₀ p μ * eLpNorm (g i - g₀) q μ))) l (𝓝 0) := by
    have hB : ‖B‖ₑ ≠ ∞ := eNorm_ne_top
    have hC : C ≠ ∞ := (ENNReal.LpAddConst_lt_top r).ne
    have h₁ := ENNReal.Tendsto.mul (ENNReal.Tendsto.const_mul hf (.inr hB))
      (.inr ENNReal.zero_ne_top) hg (.inr (by simp))
    have h₂ := ENNReal.Tendsto.mul_const (ENNReal.Tendsto.const_mul hf (.inr hB))
      (.inr hg₀.eLpNorm_ne_top)
    have h₃ := ENNReal.Tendsto.const_mul hg (.inr (ENNReal.mul_ne_top hB hf₀.eLpNorm_ne_top))
    simpa using ENNReal.Tendsto.const_mul (h₁.add (ENNReal.Tendsto.const_mul (h₂.add h₃)
      (.inr hC))) (.inr hC)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hf.eventually (gt_mem_nhds ENNReal.zero_lt_top),
    hg.eventually (gt_mem_nhds ENNReal.zero_lt_top)] with i hfi hgi
  replace hfi := aestronglyMeasurable_of_eLpNorm_ne_top hfi.ne
  replace hgi := aestronglyMeasurable_of_eLpNorm_ne_top hgi.ne
  have heq : (fun x ↦ B (f i x) (g i x) - B (f₀ x) (g₀ x)) =
      (fun x ↦ B ((f i - f₀) x) ((g i - g₀) x)) +
        ((fun x ↦ B ((f i - f₀) x) (g₀ x)) + fun x ↦ B (f₀ x) ((g i - g₀) x)) := by
    ext x
    simp only [Pi.add_apply, Pi.sub_apply, map_sub, sub_apply]
    abel
  rw [heq]
  refine (eLpNorm_add_le' r).trans (mul_le_mul_right (add_le_add
    (eLpNorm_le_eNorm_mul_eLpNorm_mul_eLpNorm B hfi hgi)
    ((eLpNorm_add_le' r).trans (mul_le_mul_right (add_le_add
      (eLpNorm_le_eNorm_mul_eLpNorm_mul_eLpNorm B hfi hg₀.aestronglyMeasurable)
      (eLpNorm_le_eNorm_mul_eLpNorm_mul_eLpNorm B hf₀.aestronglyMeasurable hgi)) _))) _)

/-- Let `B` be a continuous bilinear map, `1/r = 1/p + 1/q` and `a ∈ Lᵖ`. If `uᵢ → w` in `L^q` and
`fᵢ → B (a x) (w x)` in `L^r`, then `fᵢ x - B (a x) (uᵢ x) → 0` in `L^r`. The limit `w` need not be
in `L^q`. -/
theorem tendsto_eLpNorm_sub_bilin {α ι 𝕜 E F G : Type*} [MeasurableSpace α] {μ : Measure α}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G] {p q r : ℝ≥0∞}
    [ENNReal.HolderTriple p q r] (B : E →L[𝕜] F →L[𝕜] G) {l : Filter ι} {a : α → E}
    (ha : MemLp a p μ) {u : ι → α → F} {w : α → F} {f : ι → α → G}
    (hu : Tendsto (fun i ↦ eLpNorm (u i - w) q μ) l (𝓝 0))
    (hf : Tendsto (fun i ↦ eLpNorm (f i - fun x ↦ B (a x) (w x)) r μ) l (𝓝 0)) :
    Tendsto (fun i ↦ eLpNorm (fun x ↦ f i x - B (a x) (u i x)) r μ) l (𝓝 0) := by
  have h := (-B).tendsto_eLpNorm_bilin_sub (p := p) (r := r) (f := fun _ : ι ↦ a)
    (g := fun i ↦ u i - w) (g₀ := 0) ha .zero (by simp [tendsto_const_nhds])
    (by simpa only [sub_zero] using hu)
  refine (TauCeti.tendsto_eLpNorm_add_of_tendsto hf h).congr fun i ↦ ?_
  congr 1
  funext x
  simp

/-- **Multiplication by a bounded family that tends to `0` in `L¹`.** Let `B` be a continuous
bilinear map and `g ∈ L^q` with `q < ∞`. If the functions `h i` are eventually bounded in `L^∞` and
tend to `0` in `L¹`, then `x ↦ B (h i x) (g x)` tends to `0` in `L^q`. The filter is arbitrary. -/
theorem tendsto_eLpNorm_bilin_of_eLpNorm_top_le {α ι 𝕜 E F G : Type*}
    [MeasurableSpace α] {μ : Measure α} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G]
    [NormedSpace 𝕜 G] (B : E →L[𝕜] F →L[𝕜] G) {q : ℝ≥0∞} (hq : q ≠ ∞) {l : Filter ι}
    {h : ι → α → E} {C : ℝ≥0∞} (hC : C ≠ ∞) (hhC : ∀ᶠ i in l, eLpNorm (h i) ∞ μ ≤ C)
    (hh : Tendsto (fun i ↦ eLpNorm (h i) 1 μ) l (𝓝 0)) {g : α → F} (hg : MemLp g q μ) :
    Tendsto (fun i ↦ eLpNorm (fun x ↦ B (h i x) (g x)) q μ) l (𝓝 0) := by
  -- The statement is about functions `h : α → E` tending to `0` along a countably generated filter,
  -- so that it can be tested on sequences.
  suffices H : Tendsto (fun h : α → E ↦ eLpNorm (fun x ↦ B (h x) (g x)) q μ)
      (comap (fun h : α → E ↦ eLpNorm h 1 μ) (𝓝 0) ⊓ 𝓟 {h | eLpNorm h ∞ μ ≤ C}) (𝓝 0) from
    H.comp (tendsto_inf.2 ⟨tendsto_comap_iff.2 hh, tendsto_principal.2 hhC⟩)
  refine tendsto_of_subseq_tendsto fun u hu ↦ ?_
  obtain ⟨hu1, huC⟩ := tendsto_inf.1 hu
  replace hu1 : Tendsto (fun n ↦ eLpNorm (u n - 0) 1 μ) atTop (𝓝 0) := by
    simpa only [sub_zero, Function.comp_def] using tendsto_comap_iff.1 hu1
  obtain ⟨ns, hns, hae⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero hu1).exists_seq_tendsto_ae
  refine ⟨ns, ?_⟩
  have hbd := hns.tendsto_atTop.eventually (tendsto_principal.1 huC)
  have hlim := TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto (g := 0) hq
    (f := fun n x ↦ B (u (ns n) x) (g x)) (C := ‖B‖₊ * C.toNNReal)
    (hbd.mono fun n hn ↦ B.aestronglyMeasurable_comp₂
      (aestronglyMeasurable_of_eLpNorm_ne_top (ne_top_of_le_ne_top hC hn)) hg.aestronglyMeasurable)
    hg (hbd.mono fun n hn ↦ ?_) (hae.mono fun x hx ↦ ?_)
  · simpa only [sub_zero] using hlim
  · have hm := aestronglyMeasurable_of_eLpNorm_ne_top (ne_top_of_le_ne_top hC hn)
    rw [Set.mem_ofPred_eq, eLpNorm_exponent_top hm] at hn
    filter_upwards [ae_le_eLpNormEssSup (f := u (ns n)) (μ := μ)] with x hx
    rw [Pi.zero_apply, sub_zero, ENNReal.coe_mul, ENNReal.coe_toNNReal hC]
    calc ‖B (u (ns n) x) (g x)‖ₑ ≤ ‖B (u (ns n) x)‖ₑ * ‖g x‖ₑ := (B _).le_opENorm _
      _ ≤ ‖B‖ₑ * C * ‖g x‖ₑ := by
        gcongr
        exact (B.le_opENorm _).trans (by gcongr; exact hx.trans hn)
  · simpa [Function.comp_def] using ((B.flip (g x)).continuous.tendsto _).comp hx

/-- **Hölder multiplication preserves compactness.** Let `V : X → L^q` be a compact operator and
`ι : X → L^s` a bounded operator with the same values. For `a ∈ L^p` with `p < ∞` and
`1/p + 1/s = 1/q`, the operator `u ↦ B(a, ι u) : X → L^q` is compact.

The operator `ι` need only be bounded, not compact: in the application to Sobolev spaces it is a
subcritical Sobolev embedding (Morrey's embedding into `L^∞` when `q = p`), while `V` is the
Rellich--Kondrachov embedding. -/
theorem isCompactOperator_holderL_comp_of_ae_eq {α 𝕜 X E F G : Type*} [MeasurableSpace α]
    {μ : Measure α} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G] [CompleteSpace G] {p s q : ENNReal}
    [Fact (1 ≤ p)] [Fact (1 ≤ s)] [Fact (1 ≤ q)] [ENNReal.HolderTriple p s q]
    (B : E →L[𝕜] F →L[𝕜] G) (hp : p ≠ ∞) {V : X →L[𝕜] Lp F q μ} (hV : IsCompactOperator V)
    (ι : X →L[𝕜] Lp F s μ) (hι : ∀ u, ι u =ᵐ[μ] V u) (a : Lp E p μ) :
    IsCompactOperator ((B.holderL μ p s q a).comp ι) := by
  -- The operator depends continuously and linearly on the multiplier.
  let Φ : Lp E p μ →L[𝕜] X →L[𝕜] Lp G q μ :=
    ((ContinuousLinearMap.compL 𝕜 X (Lp F s μ) (Lp G q μ)).flip ι).comp (B.holderL μ p s q)
  have hΦ (b : Lp E p μ) : Φ b = (B.holderL μ p s q b).comp ι := by
    simp only [Φ, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.compL_apply]
  rw [← hΦ]
  refine (Lp.simpleFunc.denseRange hp).induction_on a
    (isClosed_setOfPred_isCompactOperator.preimage Φ.continuous) fun f => ?_
  -- A simple multiplier lies in `L^∞`, so the operator factors through `V`.
  let g : Lp E ∞ μ := (SimpleFunc.memLp_top (Lp.simpleFunc.toSimpleFunc f) μ).toLp _
  have hfac : Φ f = (B.holderL μ ∞ q q g).comp V := by
    ext u : 1
    apply Lp.ext
    filter_upwards [B.coeFn_holder (r := q) (f : Lp E p μ) (ι u),
      B.coeFn_holder (r := q) g (V u), hι u, Lp.simpleFunc.toSimpleFunc_eq_toFun f,
      MemLp.coeFn_toLp (SimpleFunc.memLp_top (Lp.simpleFunc.toSimpleFunc f) μ)]
      with x h₁ h₂ h₃ h₄ h₅
    simp only [hΦ, ContinuousLinearMap.comp_apply, ContinuousLinearMap.holderL_apply_apply, h₁, h₂,
      h₃, g, h₅, h₄]
  rw [hfac]
  exact hV.clm_comp (B.holderL μ ∞ q q g)

/-- Pointwise application of an `L^∞` function `Ψ` of operators undoes pointwise application of
`Φ` on `L^p` where `Ψ Φ = 1` almost everywhere. -/
theorem holder_holder_of_comp_eq_id {α 𝕜 E F : Type*} [MeasurableSpace α] {μ : Measure α}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] {p : ℝ≥0∞} {Φ : Lp (E →L[𝕜] F) ∞ μ} {Ψ : Lp (F →L[𝕜] E) ∞ μ}
    (hΨΦ : ∀ᵐ x ∂μ, Ψ x ∘L Φ x = ContinuousLinearMap.id 𝕜 E) (f : Lp E p μ) :
    (ContinuousLinearMap.id 𝕜 (F →L[𝕜] E)).holder p Ψ
      ((ContinuousLinearMap.id 𝕜 (E →L[𝕜] F)).holder p Φ f) = f := by
  apply Lp.ext
  filter_upwards [(ContinuousLinearMap.id 𝕜 (F →L[𝕜] E)).coeFn_holder (r := p) Ψ
      ((ContinuousLinearMap.id 𝕜 (E →L[𝕜] F)).holder p Φ f),
    (ContinuousLinearMap.id 𝕜 (E →L[𝕜] F)).coeFn_holder (r := p) Φ f, hΨΦ] with x h₁ h₂ hx
  rw [h₁, h₂]
  simpa using congrArg (fun T : E →L[𝕜] E ↦ T (f x)) hx

/-- Hölder multiplication via `ContinuousLinearMap.mul 𝕜 R` coincides with heterogeneous `Lp`
scalar multiplication. -/
theorem holder_mul_eq_smul {α 𝕜 R : Type*} [MeasurableSpace α] {μ : Measure α}
    [NontriviallyNormedField 𝕜] [NormedRing R] [NormedAlgebra 𝕜 R]
    {p q r : ℝ≥0∞} [ENNReal.HolderTriple p q r] (a : Lp R p μ) (f : Lp R q μ) :
    (ContinuousLinearMap.mul 𝕜 R).holder r a f = a • f := by
  apply Lp.ext
  filter_upwards [(ContinuousLinearMap.mul 𝕜 R).coeFn_holder (r := r) a f,
    Lp.coeFn_lpSMul (r := r) a f] with x hx hy
  rw [hx, ContinuousLinearMap.mul_apply', hy, Pi.smul_apply', smul_eq_mul]

/-- Hölder multiplication via `ContinuousLinearMap.lsmul 𝕜 R` coincides with heterogeneous `Lp`
scalar multiplication. -/
theorem holder_lsmul_eq_smul {α 𝕜 R E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NontriviallyNormedField 𝕜] [NormedRing R] [NormedAlgebra 𝕜 R]
    [NormedAddCommGroup E] [Module R E] [IsBoundedSMul R E]
    [NormedSpace 𝕜 E] [IsScalarTower 𝕜 R E]
    {p q r : ℝ≥0∞} [ENNReal.HolderTriple p q r] (a : Lp R p μ) (f : Lp E q μ) :
    (ContinuousLinearMap.lsmul 𝕜 R : R →L[𝕜] E →L[𝕜] E).holder r a f = a • f := by
  apply Lp.ext
  filter_upwards [(ContinuousLinearMap.lsmul 𝕜 R : R →L[𝕜] E →L[𝕜] E).coeFn_holder (r := r) a f,
    Lp.coeFn_lpSMul (r := r) a f] with x hx hy
  rw [hx, ContinuousLinearMap.lsmul_apply, hy, Pi.smul_apply']

end ContinuousLinearMap

namespace MeasureTheory.Lp

variable {α 𝕜 E F : Type*} [MeasurableSpace α] {μ : Measure α} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {Φ : Lp (E →L[𝕜] F) ∞ μ} {Ψ : Lp (F →L[𝕜] E) ∞ μ}

/-- The `L^∞` classes `Φ` and `Ψ` of functions `f` and `g` of operators with `g f = 1` almost
everywhere satisfy `Ψ Φ = 1` almost everywhere. -/
theorem ae_comp_eq_id_of_ae_eq {f : α → E →L[𝕜] F} {g : α → F →L[𝕜] E} (hΦ : Φ =ᵐ[μ] f)
    (hΨ : Ψ =ᵐ[μ] g) (hgf : ∀ᵐ x ∂μ, g x ∘L f x = ContinuousLinearMap.id 𝕜 E) :
    ∀ᵐ x ∂μ, Ψ x ∘L Φ x = ContinuousLinearMap.id 𝕜 E := by
  filter_upwards [hΦ, hΨ, hgf] with x hΦx hΨx hx
  rwa [hΦx, hΨx]

variable (p) in
/-- **Pointwise application of an invertible `L^∞` function of operators** `Φ x : E →L F` as an
equivalence `L^p(E) ≃ L^p(F)`, `f ↦ (x ↦ Φ x (f x))`, with inverse the pointwise application of
the pointwise inverse `Ψ`. -/
noncomputable def pointwiseApplyEquiv
    (hΨΦ : ∀ᵐ x ∂μ, Ψ x ∘L Φ x = ContinuousLinearMap.id 𝕜 E)
    (hΦΨ : ∀ᵐ x ∂μ, Φ x ∘L Ψ x = ContinuousLinearMap.id 𝕜 F) : Lp E p μ ≃L[𝕜] Lp F p μ :=
  ContinuousLinearEquiv.ofContinuousLinearMap
    ((ContinuousLinearMap.id 𝕜 (E →L[𝕜] F)).holderL μ ∞ p p Φ)
    ((ContinuousLinearMap.id 𝕜 (F →L[𝕜] E)).holderL μ ∞ p p Ψ)
    (ContinuousLinearMap.ext (ContinuousLinearMap.holder_holder_of_comp_eq_id hΦΨ))
    (ContinuousLinearMap.ext (ContinuousLinearMap.holder_holder_of_comp_eq_id hΨΦ))

/-- The equivalence `pointwiseApplyEquiv` is pointwise application of `Φ`. -/
@[simp]
theorem pointwiseApplyEquiv_apply (hΨΦ : ∀ᵐ x ∂μ, Ψ x ∘L Φ x = ContinuousLinearMap.id 𝕜 E)
    (hΦΨ : ∀ᵐ x ∂μ, Φ x ∘L Ψ x = ContinuousLinearMap.id 𝕜 F) (f : Lp E p μ) :
    pointwiseApplyEquiv p hΨΦ hΦΨ f = (ContinuousLinearMap.id 𝕜 (E →L[𝕜] F)).holder p Φ f :=
  (rfl)

/-- As a continuous linear map, `pointwiseApplyEquiv` is Hölder multiplication by `Φ`. -/
theorem coe_pointwiseApplyEquiv (hΨΦ : ∀ᵐ x ∂μ, Ψ x ∘L Φ x = ContinuousLinearMap.id 𝕜 E)
    (hΦΨ : ∀ᵐ x ∂μ, Φ x ∘L Ψ x = ContinuousLinearMap.id 𝕜 F) :
    (pointwiseApplyEquiv p hΨΦ hΦΨ : Lp E p μ →L[𝕜] Lp F p μ) =
      (ContinuousLinearMap.id 𝕜 (E →L[𝕜] F)).holderL μ ∞ p p Φ :=
  (rfl)

/-- The inverse of `pointwiseApplyEquiv` is pointwise application of `Ψ`. -/
@[simp]
theorem pointwiseApplyEquiv_symm_apply
    (hΨΦ : ∀ᵐ x ∂μ, Ψ x ∘L Φ x = ContinuousLinearMap.id 𝕜 E)
    (hΦΨ : ∀ᵐ x ∂μ, Φ x ∘L Ψ x = ContinuousLinearMap.id 𝕜 F) (f : Lp F p μ) :
    (pointwiseApplyEquiv p hΨΦ hΦΨ).symm f =
      (ContinuousLinearMap.id 𝕜 (F →L[𝕜] E)).holder p Ψ f :=
  (rfl)

end MeasureTheory.Lp

namespace TauCeti

/-- Hölder bilinear products of convergent `Lp` classes converge in `L¹` on finite-measure sets,
with the limits and approximants stated for arbitrary almost-everywhere representatives. -/
theorem tendsto_setLIntegral_enorm_bilin_sub {E F G H ι : Type*} [MeasurableSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {μ : Measure E} {p q r : ENNReal}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ r)] [ENNReal.HolderTriple p q r]
    (B : F →L[ℝ] G →L[ℝ] H) {W : Set E} (hW : μ W < ⊤)
    {l : Filter ι} {A : ι → Lp F p μ} {A₀ : Lp F p μ}
    {C : ι → Lp G q μ} {C₀ : Lp G q μ}
    (hA : Tendsto A l (𝓝 A₀)) (hC : Tendsto C l (𝓝 C₀))
    {a : ι → E → F} {a₀ : E → F} {c : ι → E → G} {c₀ : E → G}
    (ha : ∀ n, A n =ᵐ[μ] a n) (ha₀ : A₀ =ᵐ[μ.restrict W] a₀)
    (hc : ∀ n, C n =ᵐ[μ] c n) (hc₀ : C₀ =ᵐ[μ.restrict W] c₀) :
    Tendsto (fun n => ∫⁻ x in W, ‖B (a n x) (c n x) - B (a₀ x) (c₀ x)‖ₑ ∂μ) l (𝓝 0) := by
  have ht := ((B.holderL μ p q r).continuous₂.tendsto (A₀, C₀)).comp (hA.prodMk_nhds hC)
  apply tendsto_setLIntegral_enorm_sub_of_tendsto_Lp hW ht
  · intro n
    filter_upwards [B.coeFn_holder (r := r) (A n) (C n), ha n, hc n] with x h₁ h₂ h₃
    exact h₁.trans (congrArg₂ (fun u v => B u v) h₂ h₃)
  · exact B.holderL_ae_eq_of_measure_le Measure.restrict_le_self A₀ C₀ ha₀ hc₀

end TauCeti

namespace IsCompactOperator

/-- **Compact multiplication by a bounded coefficient.** For a compact operator `V : X → L^q(ν)`
and `α ∈ L^∞(ν, G)`, the operator `u ↦ (V u) α : X → L^q(ν, G)` is compact: it is Hölder
multiplication `L^∞ × L^q → L^q` composed with `V`. -/
theorem exists_isCompactOperator_smul_of_memLp_top {𝕜 X Y G : Type*}
    [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] [MeasurableSpace Y]
    {ν : Measure Y} [NormedAddCommGroup G] [NormedSpace 𝕜 G] {q : ℝ≥0∞} [Fact (1 ≤ q)]
    {V : X →L[𝕜] Lp 𝕜 q ν} (hV : IsCompactOperator V) {α : Y → G} (hα : MemLp α ∞ ν) :
    ∃ M : X →L[𝕜] Lp G q ν, (∀ u, M u =ᵐ[ν] fun x => V u x • α x) ∧ IsCompactOperator M := by
  let B : G →L[𝕜] 𝕜 →L[𝕜] G := (ContinuousLinearMap.lsmul 𝕜 𝕜).flip
  refine ⟨(B.holderL ν ∞ q q (hα.toLp α)).comp V, fun u => ?_, ?_⟩
  · filter_upwards [B.coeFn_holder (r := q) (hα.toLp α) (V u), hα.coeFn_toLp] with x h₁ h₂
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.holderL_apply_apply, h₁, h₂]
    simp [B]
  · rw [ContinuousLinearMap.coe_comp]
    exact hV.clm_comp _

end IsCompactOperator
