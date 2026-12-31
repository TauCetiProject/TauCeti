/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import TauCeti.MeasureTheory.Function.Lp.One
import Mathlib.Analysis.InnerProductSpace.Continuous
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.LpSeminorm.ENNReal
import TauCeti.MeasureTheory.Function.LpSeminorm.Norm

/-!
# Hölder estimates for pointwise pairings

Consequences of Mathlib's Hölder estimates for the pairings used in duality and weak
integration-by-parts arguments:

* `MeasureTheory.MemLp.integrable_apply`: evaluating an `L^p` function with values in continuous
  linear maps `V →L[𝕜] W` on a `V`-valued `L^q` function, for Hölder conjugate exponents, gives
  an integrable function. This supplies the integrability needed to split integrals in weak
  integration-by-parts formulas. It specializes Mathlib's bilinear Hölder estimate
  `ContinuousLinearMap.memLp_of_bilin` to evaluation.
* `MeasureTheory.eLpNorm_clm_apply_le`: Hölder's inequality
  `‖x ↦ f x (g x)‖_{Lᶜ} ≤ ‖f‖_{Lᵃ} ‖g‖_{Lᵇ}` for evaluation, and
  `MeasureTheory.eLpNorm_clm_apply_const_le`, evaluation at a fixed vector.
* `MeasureTheory.MemLp.integrable_smul`: a scalar `L^p` function times a vector-valued `L^q`
  function is integrable when the exponents are Hölder conjugate.
* `MeasureTheory.MemLp.clm_comp`: the pointwise composition of fields of continuous linear maps in
  `Lᵖ` and `L^q` lies in `L^r` for a Hölder triple `(p, q, r)`; in particular two `L^∞` fields
  compose to an `L^∞` field.
* `MeasureTheory.MemLp.integrable_bilinear_apply`: more generally, an essentially bounded field of
  continuous bilinear maps applied to an `L^p` function and an `L^q` function is integrable.
* `MeasureTheory.MemLp.integrable_inner_of_holderConjugate`: Hölder's inequality makes the
  pointwise inner product `⟪h, g⟫` of `h ∈ L^q` and `g ∈ L^{q'}` integrable.
* `MeasureTheory.MemLp.integrable_inner_apply_mul_inner_apply`: a product `⟪a, A v⟫ ⟪b, B w⟫` of
  matrix coefficients of operator fields `A ∈ Lᵖ` and `B ∈ L^q` with Hölder conjugate exponents is
  integrable.
* `ContinuousLinearMap.lpPairing_mul_eq_integral`: the Hölder pairing
  `ContinuousLinearMap.lpPairing` of the multiplication of a complete normed algebra is the
  integral of the product. `ContinuousLinearMap.lpPairing_mul_toLp_left_eq_integral`,
  `ContinuousLinearMap.lpPairing_mul_toLp_right_eq_integral` and
  `ContinuousLinearMap.lpPairing_mul_toLp_toLp_eq_integral` state the same for factors given
  by `Lᵖ` representatives.
* `ContinuousLinearMap.integrableOn_of_bilin_of_continuousOn_of_ae_mem`: a continuous bilinear
  pairing of a function integrable on a set `s` with a function continuous on a compact set `K` of
  full measure for `μ.restrict s` is integrable on `s`.
* `ContinuousLinearMap.integrable_of_bilin_of_continuousOn`: a continuous bilinear pairing of a
  function integrable on a compact set `K` and vanishing almost everywhere off `K` with a function
  continuous on `K` is integrable.
* `ContinuousLinearMap.norm_holder_le`: Hölder's inequality `‖B.holder r f g‖ ≤ ‖f‖ * ‖g‖` for a
  bilinear map `B` with `‖B x y‖ ≤ ‖x‖ * ‖y‖`.
* `ContinuousLinearMap.norm_holder_precompL_le`: Hölder's inequality
  `‖x ↦ B (f x ·) (g x)‖_r ≤ ‖B‖ ‖f‖_p ‖g‖_q` for a field `f` of continuous linear maps composed
  with a bilinear map `B`.
* `TauCeti.enorm_integral_smul_le`: Hölder's inequality `‖∫ a • f‖ ≤ ‖a‖_p ‖f‖_q` for the
  Bochner integral of a pointwise scalar multiple, for any boundedly acting scalars, and
  `TauCeti.enorm_integral_clm_apply_le`: `‖∫ x, f x (g x) ∂μ‖ₑ ≤ eLpNorm f p μ * eLpNorm g q μ`
  for a field `f` of continuous linear maps, which bounds the integral pairing of dual-valued with
  vector-valued functions.
* `TauCeti.one_le_eLpNorm_mul_eLpNorm_of_integral_mul_conj_eq_one`: a scalar pairing equal to one
  forces the product of the conjugate-exponent seminorms to be at least one.
  `TauCeti.inv_eLpNorm_le_of_integral_mul_conj_eq_one` gives the resulting
  lower bound on the conjugate-exponent seminorm of a test against any coordinate.
* `TauCeti.eNorm_integral_smul_sub_integral_smul_le`: against an integrable weight, the integrals
  of two products `a • b` and `f • g` of `L^∞` functions differ by at most
  `‖b‖_∞ ∫ |ψ| ‖a - f‖ + ‖f‖_∞ ∫ |ψ| ‖b - g‖`.
* `MeasureTheory.AEStronglyMeasurable.eLpNorm_le_mul_eLpNorm_mul_eLpNorm_of_ae_eNorm_le`:
  Hölder's inequality `‖h‖_r ≤ c ‖f‖_p ‖g‖_q` for a function `h` with `‖h‖ ≤ c ‖f‖ ‖g‖` almost
  everywhere.
* `TauCeti.lintegral_enorm_mul_enorm_le`: Hölder's inequality `∫ ‖f‖ ‖g‖ ≤ ‖f‖_p ‖g‖_q` for
  the lower integral of a product of extended norms, for `1/p + 1/q = 1`, without measurability
  hypotheses; this includes weights with values in `[0, ∞]`. The integral is finite if both
  seminorms are (`TauCeti.lintegral_enorm_mul_enorm_ne_top`). For a power of an extended norm,
  `TauCeti.lintegral_rpow_enorm_mul_enorm_le`: `∫ ‖f‖ ^ t ‖g‖ ≤ ‖f‖_q ^ t ‖g‖_b` for
  `t/q + 1/b = 1`, including `t = 0`, again without measurability hypotheses.
* `TauCeti.lintegral_enorm_mul_enorm_mul_enorm_le`, its Bochner form
  `TauCeti.integral_norm_mul_norm_mul_norm_le` and
  `MeasureTheory.MemLp.integrable_norm_mul_norm_mul_norm`: Hölder's inequality in three factors,
  `∫ |w| |g| |f| ≤ ‖w‖_p ‖g‖_r ‖f‖_q` for `1/p + 1/q = 1/s` and `1/r + 1/s = 1`, and the resulting
  integrability; `TauCeti.integrable_const_add_norm_mul_norm_mul_norm`: `(C + ‖d‖) ‖g‖ ‖f‖` is
  integrable for `d ∈ Lᵖ`, `g ∈ L²` and `f ∈ L² ∩ L^q` with `1/p + 1/q = 1/2`.
* `TauCeti.norm_integral_inner_apply_le_of_holderTriple`: Hölder's inequality
  `|∫ ⟪U(x) u(x), v(x)⟫| ≤ ‖v‖_p ‖U‖₂ ‖u‖_s` for `1/p + 1/s = 1/2`, which bounds convective
  integrands.
* `MeasureTheory.Lp.sum_smul` and `MeasureTheory.Lp.smul_sum`: the heterogeneous scalar
  multiplication `Lᵖ × L^q → Lʳ` distributes over finite sums in each factor.
* `MeasureTheory.Lp.lpSMul_comm`, `MeasureTheory.Lp.lpSMulₗ`, `MeasureTheory.Lp.tendsto_lpSMul`,
  and `MeasureTheory.Lp.continuous_lpSMul`: commutativity over a commutative normed ring, bilinear
  map packaging, and joint continuity of heterogeneous `Lp` scalar multiplication.
* `MeasureTheory.MemLp.toLp_smul_toLp`: the product of the classes of `f` and `g` is the class of
  `f • g`; `MeasureTheory.Lp.one_smul`: the constant one of `L^∞` acts trivially.
* `TauCeti.bochnerDualMap`: the integral pairing `L^q(μ; X⋆) →L[𝕜] (Lᵖ(μ; X))⋆`,
  `g ↦ (f ↦ ∫ g s (f s) dμ)`, of Bochner spaces for Hölder conjugate exponents, as Mathlib's
  `ContinuousLinearMap.lpPairing` of the evaluation map. It is a contraction
  (`TauCeti.norm_bochnerDualMap_apply_le`), its value is the integral of any almost everywhere
  equal representatives (`TauCeti.bochnerDualMap_apply_of_ae_eq`), and it is natural in the
  target (`ContinuousLinearMap.bochnerDualMap_apply_compLp`). Its isometry and norming properties
  are in `TauCeti.MeasureTheory.Function.Lp.BochnerDual`.
* `MeasureTheory.Lp.smul_eq_smul_of_ae_eq`: products of almost everywhere equal factors agree,
  even across different Hölder triples with the same target exponent. For different target
  exponents they agree almost everywhere (`MeasureTheory.Lp.smul_ae_eq_smul_of_ae_eq`).
-/

public section

open Filter
open scoped ENNReal Topology

namespace MeasureTheory.MemLp

variable {α 𝕜 : Type*} [MeasurableSpace α] [NontriviallyNormedField 𝕜] {μ : Measure α}
  {p q : ℝ≥0∞} [p.HolderConjugate q]

section Evaluation

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedAddCommGroup W]
  [NormedSpace 𝕜 W] {f : α → V →L[𝕜] W} {g : α → V}

/-- Evaluating an `L^p` function with values in continuous linear maps on an `L^q` function is
integrable when the exponents are Hölder conjugate. This covers dual pairings, where
`W = 𝕜`. -/
theorem integrable_apply (hf : MemLp f p μ) (hg : MemLp g q μ) :
    Integrable (fun x ↦ f x (g x)) μ :=
  memLp_one_iff_integrable.1
    ((ContinuousLinearMap.id 𝕜 (V →L[𝕜] W)).memLp_of_bilin 1 hf hg)

omit [p.HolderConjugate q] in
/-- Hölder's inequality for evaluation: `‖x ↦ f x (g x)‖_{Lᶜ} ≤ ‖f‖_{Lᵃ} ‖g‖_{Lᵇ}` for a Hölder
triple `1/a + 1/b = 1/c`. -/
theorem _root_.MeasureTheory.eLpNorm_clm_apply_le {a b c : ℝ≥0∞} [ENNReal.HolderTriple a b c]
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) :
    eLpNorm (fun x ↦ f x (g x)) c μ ≤ eLpNorm f a μ * eLpNorm g b μ := by
  simpa using eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (p := a) (q := b)
    (fun (A : V →L[𝕜] W) (v : V) ↦ A v) 1 isBoundedBilinearMap_apply.continuous hf hg
    (.of_forall fun x ↦ by simpa using (f x).le_opNorm (g x))

omit [p.HolderConjugate q] in
/-- Evaluating a field of continuous linear maps at a fixed vector `v`:
`‖x ↦ f x v‖_{Lᵖ} ≤ ‖v‖ ‖f‖_{Lᵖ}`. -/
theorem _root_.MeasureTheory.eLpNorm_clm_apply_const_le (v : V) :
    eLpNorm (fun x ↦ f x v) p μ ≤ ‖v‖₊ * eLpNorm f p μ := by
  by_cases hf : AEStronglyMeasurable f μ
  · have h := eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (f := fun x ↦ f x v) (g := f)
      (c := ‖v‖₊) ((ContinuousLinearMap.apply 𝕜 W v).continuous.comp_aestronglyMeasurable hf)
      (.of_forall fun x ↦ by simpa [mul_comm] using (f x).le_opNNNorm v) p
    simpa [ENNReal.smul_def] using h
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  · rw [eLpNorm_of_not_aestronglyMeasurable hf, ENNReal.mul_top (by simpa using hv)]
    exact le_top

end Evaluation

section Composition

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F]
  [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G]

omit [p.HolderConjugate q] in
/-- **Hölder's inequality for composition of operator fields.** If `A ∈ Lᵖ(μ)` and `B ∈ L^q(μ)`
are fields of continuous linear maps and `(p, q, r)` is a Hölder triple, then the pointwise
composition `x ↦ A x ∘L B x` lies in `L^r(μ)`; in particular two `L^∞` fields compose to an `L^∞`
field. -/
theorem clm_comp (r : ℝ≥0∞) [ENNReal.HolderTriple p q r] {A : α → F →L[𝕜] G}
    {B : α → E →L[𝕜] F} (hA : MemLp A p μ) (hB : MemLp B q μ) :
    MemLp (fun x ↦ (A x).comp (B x)) r μ :=
  (ContinuousLinearMap.compL 𝕜 E F G).memLp_of_bilin r hA hB

end Composition

section Bilinear

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F]
  [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G] {B : α → E →L[𝕜] F →L[𝕜] G}
  {f : α → E} {g : α → F}

/-- Applying an essentially bounded field of continuous bilinear maps to an `L^p` function and
an `L^q` function gives an integrable function when the exponents are Hölder conjugate. -/
theorem integrable_bilinear_apply (hB : MemLp B ⊤ μ) (hf : MemLp f p μ) (hg : MemLp g q μ) :
    Integrable (fun x ↦ B x (f x) (g x)) μ := by
  -- The Hölder exponents are pinned explicitly, and the application goes through `exact`:
  -- elaborating it against the expected type in term mode unfolds `MemLp` and loops.
  have hBf : MemLp (fun x ↦ B x (f x)) p μ := by
    exact (ContinuousLinearMap.id 𝕜 (E →L[𝕜] F →L[𝕜] G)).memLp_of_bilin (𝕜 := 𝕜)
      (p := ⊤) (q := p) (f := B) (g := f) p hB hf
  -- The partial application `x ↦ B x (f x)` is an `L^p` field of linear maps `F →L[𝕜] G`.
  exact hBf.integrable_apply hg

end Bilinear

/-- A scalar `L^p` function times a vector-valued `L^q` function is integrable when the exponents
are Hölder conjugate. -/
theorem integrable_smul {R E : Type*} [NormedRing R] [NormedAddCommGroup E]
    [MulActionWithZero R E] [IsBoundedSMul R E] {f : α → R} {g : α → E} (hf : MemLp f p μ)
    (hg : MemLp g q μ) : Integrable (fun x ↦ f x • g x) μ :=
  memLp_one_iff_integrable.1 (hf.smul hg)

end MeasureTheory.MemLp

namespace MeasureTheory

open scoped InnerProductSpace

variable {α 𝕜 H : Type*} [MeasurableSpace α] [RCLike 𝕜] [NormedAddCommGroup H]
  [InnerProductSpace 𝕜 H] {μ : Measure α}

/-- Hölder's inequality makes the pairing `x ↦ ⟪h x, g x⟫` integrable for `h ∈ L^q` and
`g ∈ L^{q'}`. For `q = q' = 2` this is `MeasureTheory.MemLp.integrable_inner`. -/
theorem MemLp.integrable_inner_of_holderConjugate {q q' : ℝ≥0∞} [q.HolderConjugate q']
    {h g : α → H} (hh : MemLp h q μ) (hg : MemLp g q' μ) :
    Integrable (fun x => ⟪h x, g x⟫_𝕜) μ :=
  memLp_one_iff_integrable.1 <| hh.of_bilin (fun a b => ⟪a, b⟫_𝕜) 1 hg continuous_inner
    (ae_of_all _ fun x => by simpa [← NNReal.coe_le_coe] using norm_inner_le_norm (h x) (g x))

/-- **Products of matrix coefficients of operator fields are integrable.** If `A ∈ Lᵖ` and
`B ∈ L^q` are fields of continuous linear maps and `p`, `q` are Hölder conjugate, then
`x ↦ ⟪a, A x v⟫ ⟪b, B x w⟫` is integrable for all fixed vectors `a`, `v`, `b`, `w`. -/
theorem MemLp.integrable_inner_apply_mul_inner_apply {V W K : Type*} [NormedAddCommGroup V]
    [NormedSpace 𝕜 V] [NormedAddCommGroup W] [NormedSpace 𝕜 W] [NormedAddCommGroup K]
    [InnerProductSpace 𝕜 K] {p q : ℝ≥0∞} [p.HolderConjugate q] {A : α → V →L[𝕜] H}
    {B : α → W →L[𝕜] K} (hA : MemLp A p μ) (hB : MemLp B q μ) (a : H) (v : V) (b : K) (w : W) :
    Integrable (fun x ↦ ⟪a, A x v⟫_𝕜 * ⟪b, B x w⟫_𝕜) μ := by
  have hA' := ((innerSL 𝕜 a).comp (ContinuousLinearMap.apply 𝕜 H v)).comp_memLp' hA
  have hB' := ((innerSL 𝕜 b).comp (ContinuousLinearMap.apply 𝕜 K w)).comp_memLp' hB
  simp only [Function.comp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    innerSL_apply_apply] at hA' hB'
  exact hA'.integrable_mul hB'

/-- Hölder's inequality in three factors makes `‖w‖ ‖g‖ ‖f‖` integrable for `w ∈ Lᵖ`, `g ∈ Lʳ`
and `f ∈ L^q` with `1/p + 1/q = 1/s` and `1/r + 1/s = 1`. -/
theorem MemLp.integrable_norm_mul_norm_mul_norm {E F G : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] [NormedAddCommGroup G] {p q r s : ℝ≥0∞} [p.HolderTriple q s]
    [r.HolderTriple s 1] {w : α → E} {g : α → F} {f : α → G} (hw : MemLp w p μ)
    (hg : MemLp g r μ) (hf : MemLp f q μ) :
    Integrable (fun x ↦ ‖w x‖ * (‖g x‖ * ‖f x‖)) μ :=
  (memLp_one_iff_integrable.1 (hg.norm.mul (hw.norm.mul hf.norm (r := s)))).congr
    (ae_of_all _ fun x ↦ by simp only [Pi.mul_apply]; ring)

end MeasureTheory

namespace ContinuousLinearMap

open MeasureTheory

variable {α 𝕜 R : Type*} [NontriviallyNormedField 𝕜] [NonUnitalNormedRing R] [NormedSpace 𝕜 R]
  [IsScalarTower 𝕜 R R] [SMulCommClass 𝕜 R R] [NormedSpace ℝ R] [SMulCommClass ℝ 𝕜 R]
  [CompleteSpace R] {mα : MeasurableSpace α} {μ : Measure α} {q q' : ℝ≥0∞} [Fact (1 ≤ q)]
  [Fact (1 ≤ q')] [q.HolderConjugate q']

/-- The Hölder pairing of the multiplication `ContinuousLinearMap.mul 𝕜 R` is the integral of the
product. -/
theorem lpPairing_mul_eq_integral (g : Lp R q μ) (f : Lp R q' μ) :
    (mul 𝕜 R).lpPairing μ q q' g f = ∫ x, g x * f x ∂μ := by
  simp [lpPairing_eq_integral]

/-- The Hölder pairing of the multiplication is the integral of the product, with the left factor
given by an `Lᵖ` representative. -/
theorem lpPairing_mul_toLp_left_eq_integral {g : α → R} (hg : MemLp g q μ) (f : Lp R q' μ) :
    (mul 𝕜 R).lpPairing μ q q' (hg.toLp g) f = ∫ x, g x * f x ∂μ := by
  rw [lpPairing_mul_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [hg.coeFn_toLp] with x hx
  rw [hx]

/-- The Hölder pairing of the multiplication is the integral of the product, with the right factor
given by an `Lᵖ` representative. -/
theorem lpPairing_mul_toLp_right_eq_integral (g : Lp R q μ) {f : α → R} (hf : MemLp f q' μ) :
    (mul 𝕜 R).lpPairing μ q q' g (hf.toLp f) = ∫ x, g x * f x ∂μ := by
  rw [lpPairing_mul_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx]

/-- The Hölder pairing of the multiplication is the integral of the product, with both factors
given by `Lᵖ` representatives. -/
theorem lpPairing_mul_toLp_toLp_eq_integral {g f : α → R} (hg : MemLp g q μ)
    (hf : MemLp f q' μ) :
    (mul 𝕜 R).lpPairing μ q q' (hg.toLp g) (hf.toLp f) = ∫ x, g x * f x ∂μ := by
  rw [lpPairing_mul_toLp_left_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx]

end ContinuousLinearMap

namespace ContinuousLinearMap

open MeasureTheory

/-- Integrating a continuous linear family of real `Lᵖ` functions against a fixed function of the
conjugate exponent is continuous. -/
theorem continuous_integral_apply_mul {α X : Type*} {mα : MeasurableSpace α} {ν : Measure α}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] [TopologicalSpace X] [AddCommMonoid X] [Module ℝ X]
    (T : X →L[ℝ] Lp ℝ p ν) {g : α → ℝ} (hg : MemLp g p.conjExponent ν) :
    Continuous fun w ↦ ∫ x, T w x * g x ∂ν := by
  let _ : Fact (1 ≤ p.conjExponent) := ⟨ENNReal.HolderConjugate.one_le _ p⟩
  let P := (mul ℝ ℝ).lpPairing ν p.conjExponent p (hg.toLp _)
  refine (P.continuous.comp T.continuous).congr fun w ↦ ?_
  simp only [Function.comp_apply, P, lpPairing_mul_toLp_left_eq_integral, mul_comm]

end ContinuousLinearMap

namespace ContinuousLinearMap

open MeasureTheory

variable {α 𝕜 E F G : Type*} [TopologicalSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]
  [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 E] [NormedSpace 𝕜 F] [NormedSpace 𝕜 G] {μ : Measure α}

/-- A continuous bilinear pairing of a function integrable on a set `s` with a function continuous
on a compact set `K` of full measure for `μ.restrict s` (that is, `∀ᵐ x ∂μ.restrict s, x ∈ K`) is
integrable on `s`. Neither `s` nor `K` needs to be measurable. -/
theorem integrableOn_of_bilin_of_continuousOn_of_ae_mem (B : E →L[𝕜] F →L[𝕜] G) {f : α → E}
    {g : α → F} {s K : Set α} (hf : IntegrableOn f s μ) (hg : ContinuousOn g K)
    (hK : IsCompact K) (hsK : ∀ᵐ x ∂μ.restrict s, x ∈ K) :
    IntegrableOn (fun x ↦ B (f x) (g x)) s μ := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hg
  -- `K` need not be measurable, so measure `g` on a measurable `T ⊆ K` of full measure.
  obtain ⟨T, hTae, hTm, hTK⟩ := hsK.exists_measurable_mem
  have hgT : AEStronglyMeasurable g ((μ.restrict s).restrict T) :=
    (hg.aestronglyMeasurable_of_subset_isCompact hK hTm hTK).mono_measure
      (Measure.restrict_mono subset_rfl Measure.restrict_le_self)
  rw [Measure.restrict_eq_self_of_ae_mem hTae] at hgT
  exact B.integrable_of_bilin_of_bdd_right C hf hgT (hsK.mono fun x hx ↦ hC x hx)

/-- A continuous bilinear pairing of a function integrable on a compact set `K` and vanishing
almost everywhere off `K` with a function continuous on `K` is integrable. The domain need not be
Hausdorff, and `K` need not be measurable. -/
theorem integrable_of_bilin_of_continuousOn (B : E →L[𝕜] F →L[𝕜] G) {f : α → E} {K : Set α}
    (hf : IntegrableOn f K μ) (hK : IsCompact K) (hfK : ∀ᵐ x ∂μ, x ∉ K → f x = 0) {g : α → F}
    (hg : ContinuousOn g K) : Integrable (fun x => B (f x) (g x)) μ := by
  have hfi := hf.integrable_of_ae_notMem_eq_zero hfK
  -- `K` need not be measurable, so integrate over the support of `f` instead: it is
  -- null-measurable, and almost all of it lies in `K`.
  refine (B.integrableOn_of_bilin_of_continuousOn_of_ae_mem (s := Function.support f)
    hfi.integrableOn hg hK ?_).integrable_of_forall_notMem_eq_zero fun x hx ↦ ?_
  · filter_upwards [ae_restrict_mem₀ hfi.aestronglyMeasurable.nullMeasurableSet_support,
      ae_restrict_of_ae hfK] with x hx hxK
    exact by_contra fun h ↦ Function.mem_support.mp hx (hxK h)
  · simp [Function.notMem_support.mp hx]

end ContinuousLinearMap

namespace ContinuousLinearMap

open MeasureTheory

/-- **Hölder's inequality** `‖B.holder r f g‖ ≤ ‖f‖ * ‖g‖` for a bilinear map `B` with
`‖B x y‖ ≤ ‖x‖ * ‖y‖`. Stating the bound pointwise avoids computing the operator norm of `B`. -/
theorem norm_holder_le {α 𝕜 E F G : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G]
    [NormedSpace 𝕜 G] {mα : MeasurableSpace α} {μ : Measure α} {p q : ℝ≥0∞} (r : ℝ≥0∞)
    [p.HolderTriple q r] (B : E →L[𝕜] F →L[𝕜] G) (hB : ∀ x y, ‖B x y‖ ≤ ‖x‖ * ‖y‖)
    (f : Lp E p μ) (g : Lp F q μ) : ‖B.holder r f g‖ ≤ ‖f‖ * ‖g‖ := by
  -- Without `Fact (1 ≤ p)` the norm on `Lp` is not a group norm, so `norm_nonneg` is unavailable.
  have hf : 0 ≤ ‖f‖ := by rw [Lp.norm_def]; exact ENNReal.toReal_nonneg
  have hg : 0 ≤ ‖g‖ := by rw [Lp.norm_def]; exact ENNReal.toReal_nonneg
  refine (B.norm_holder_apply_apply_le f g).trans (mul_le_mul_of_nonneg_right ?_ hg)
  exact mul_le_of_le_one_left hf
    (B.opNorm_le_bound₂ zero_le_one fun x y ↦ by simpa only [one_mul] using hB x y)

/-- **Hölder's inequality** `‖(precompL E B).holder r f g‖ ≤ ‖B‖ * ‖f‖ * ‖g‖` for the pointwise
composition `x ↦ B (f x ·) (g x)` of a field `f` of continuous linear maps with a bilinear map
`B`. -/
theorem norm_holder_precompL_le {α 𝕜 E F G H : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G] [NormedAddCommGroup H] [NormedSpace 𝕜 H]
    {mα : MeasurableSpace α} {μ : Measure α} {p q r : ℝ≥0∞} [p.HolderTriple q r]
    (B : F →L[𝕜] G →L[𝕜] H) (f : Lp (E →L[𝕜] F) p μ) (g : Lp G q μ) :
    ‖(precompL E B).holder r f g‖ ≤ ‖B‖ * ‖f‖ * ‖g‖ := by
  -- Without `Fact (1 ≤ p)` the norm on `Lp` is not a group norm, so `norm_nonneg` is unavailable.
  have hf : 0 ≤ ‖f‖ := by rw [Lp.norm_def]; exact ENNReal.toReal_nonneg
  have hg : 0 ≤ ‖g‖ := by rw [Lp.norm_def]; exact ENNReal.toReal_nonneg
  refine (norm_holder_apply_apply_le _ f g).trans ?_
  gcongr
  exact norm_precompL_le E B

end ContinuousLinearMap

namespace MeasureTheory.Lp

variable {α ι 𝕜 E : Type*} {mα : MeasurableSpace α} {μ : Measure α} {p q r : ℝ≥0∞}
  [p.HolderTriple q r] [NormedRing 𝕜] [NormedAddCommGroup E] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]

/-- The heterogeneous scalar multiplication of `Lp` functions distributes over finite sums in the
scalar factor. -/
protected theorem sum_smul (s : Finset ι) (f : ι → Lp 𝕜 p μ) (g : Lp E q μ) :
    (∑ i ∈ s, f i) • g = ∑ i ∈ s, (f i • g : Lp E r μ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, Lp.smul_add, ih]

/-- The heterogeneous scalar multiplication of `Lp` functions distributes over finite sums in the
vector factor. -/
protected theorem smul_sum (s : Finset ι) (f : Lp 𝕜 p μ) (g : ι → Lp E q μ) :
    f • (∑ i ∈ s, g i) = ∑ i ∈ s, (f • g i : Lp E r μ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, Lp.add_smul, ih]

/-- When `R` is a commutative normed ring, the heterogeneous `Lp` product is commutative:
`(f • g : Lp R r μ) = g • f` for `f ∈ Lᵖ` and `g ∈ L^q` with `1/p + 1/q = 1/r`. -/
theorem lpSMul_comm {R : Type*} [NormedCommRing R] (f : Lp R p μ) (g : Lp R q μ) :
    (f • g : Lp R r μ) = g • f := by
  ext
  filter_upwards [coeFn_lpSMul (r := r) f g, coeFn_lpSMul (r := r) g f] with x h₁ h₂
  simp [h₁, h₂, mul_comm]

/-- Heterogeneous `Lp` scalar multiplication `(f, g) ↦ (f • g : Lp E r μ)` as a `𝕜'`-bilinear
map. -/
noncomputable def lpSMulₗ (𝕜' : Type*) [NormedCommRing 𝕜'] [Module 𝕜' E] [Module 𝕜' 𝕜]
    [IsBoundedSMul 𝕜' E] [IsBoundedSMul 𝕜' 𝕜] [IsScalarTower 𝕜' 𝕜 E] [SMulCommClass 𝕜' 𝕜 E] :
    Lp 𝕜 p μ →ₗ[𝕜'] Lp E q μ →ₗ[𝕜'] Lp E r μ :=
  LinearMap.mk₂ 𝕜' (fun f g ↦ (f • g : Lp E r μ))
    Lp.smul_add Lp.smul_assoc Lp.add_smul fun c f g ↦ (Lp.smul_comm c f g).symm

@[simp]
theorem lpSMulₗ_apply_apply (𝕜' : Type*) [NormedCommRing 𝕜'] [Module 𝕜' E] [Module 𝕜' 𝕜]
    [IsBoundedSMul 𝕜' E] [IsBoundedSMul 𝕜' 𝕜] [IsScalarTower 𝕜' 𝕜 E] [SMulCommClass 𝕜' 𝕜 E]
    (f : Lp 𝕜 p μ) (g : Lp E q μ) :
    lpSMulₗ (p := p) (q := q) (r := r) (𝕜 := 𝕜) (E := E) (μ := μ) 𝕜' f g = f • g := by
  simp [lpSMulₗ]

/-- The heterogeneous `Lp` scalar multiplication `Lᵖ × L^q → Lʳ` is jointly continuous. -/
theorem continuous_lpSMul [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ r)] :
    Continuous fun x : Lp 𝕜 p μ × Lp E q μ ↦ (x.1 • x.2 : Lp E r μ) :=
  -- `𝕜` is only assumed to be a `[NormedRing 𝕜]` without a commutative scalar field `𝕜'` in
  -- scope, so we invoke `IsBoundedBilinearMap.continuous` with `𝕜 := ℕ` via
  -- `AddMonoidHom.map_nsmul`.
  IsBoundedBilinearMap.continuous (𝕜 := ℕ)
    { add_left := Lp.smul_add
      smul_left := fun c f g ↦ map_nsmul
        ({ toFun := (· • g)
           map_zero' := Lp.zero_smul _ _ _
           map_add' := fun f₁ f₂ ↦ Lp.smul_add f₁ f₂ g } : Lp 𝕜 p μ →+ Lp E r μ) c f
      add_right := Lp.add_smul
      smul_right := fun c f g ↦ map_nsmul
        ({ toFun := (f • ·)
           map_zero' := Lp.smul_zero _ _ _
           map_add' := Lp.add_smul f } : Lp E q μ →+ Lp E r μ) c g
      bound := ⟨1, one_pos, fun f g ↦ by simpa using Lp.norm_smul_le f g⟩ }

/-- If `f i → f₀` in `Lᵖ` and `g i → g₀` in `L^q` (`1/p + 1/q = 1/r`), then `f i • g i → f₀ • g₀`
in `Lʳ`. -/
theorem tendsto_lpSMul [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ r)] {l : Filter ι}
    {f : ι → Lp 𝕜 p μ} {g : ι → Lp E q μ} {f₀ : Lp 𝕜 p μ} {g₀ : Lp E q μ}
    (hf : Tendsto f l (𝓝 f₀)) (hg : Tendsto g l (𝓝 g₀)) :
    Tendsto (fun i ↦ (f i • g i : Lp E r μ)) l (𝓝 (f₀ • g₀)) :=
  (continuous_lpSMul.tendsto _).comp (hf.prodMk_nhds hg)

/-- The heterogeneous product of the `Lp` classes of `f` and `g` is the class of the pointwise
product `f • g`. -/
theorem _root_.MeasureTheory.MemLp.toLp_smul_toLp {f : α → 𝕜} {g : α → E} (hf : MemLp f p μ)
    (hg : MemLp g q μ) : (hf.toLp f • hg.toLp g : Lp E r μ) = (hf.smul hg).toLp (f • g) :=
  MemLp.toLp_congr _ _ <| by
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x h₁ h₂
    rw [Pi.smul_apply', h₁, h₂, Pi.smul_apply']

/-- Heterogeneous `Lp` products of almost everywhere equal factors agree almost everywhere, for any
two Hölder triples `(p, q, r)` and `(p', q', r')`. -/
theorem smul_ae_eq_smul_of_ae_eq {p' q' r' : ℝ≥0∞} [p'.HolderTriple q' r'] {f : Lp 𝕜 p μ}
    {g : Lp E q μ} {f' : Lp 𝕜 p' μ} {g' : Lp E q' μ} (hf : f =ᵐ[μ] f') (hg : g =ᵐ[μ] g') :
    (f • g : Lp E r μ) =ᵐ[μ] (f' • g' : Lp E r' μ) := by
  filter_upwards [coeFn_lpSMul (r := r) f g, coeFn_lpSMul (r := r') f' g', hf, hg]
    with x h₁ h₂ h₃ h₄
  rw [h₁, h₂, Pi.smul_apply', Pi.smul_apply', h₃, h₄]

/-- Heterogeneous `Lp` products of almost everywhere equal factors agree, even when the two
products are taken in different Hölder triples `(p, q, r)` and `(p', q', r)`. -/
theorem smul_eq_smul_of_ae_eq {p' q' : ℝ≥0∞} [p'.HolderTriple q' r] {f : Lp 𝕜 p μ}
    {g : Lp E q μ} {f' : Lp 𝕜 p' μ} {g' : Lp E q' μ} (hf : f =ᵐ[μ] f') (hg : g =ᵐ[μ] g') :
    (f • g : Lp E r μ) = f' • g' :=
  Lp.ext (smul_ae_eq_smul_of_ae_eq hf hg)

omit [p.HolderTriple q r] in
/-- The constant one of `L^∞` acts trivially on every `L^q` function. -/
@[simp]
protected theorem one_smul (g : Lp E q μ) : ((1 : Lp 𝕜 ∞ μ) • g : Lp E q μ) = g := by
  conv_lhs => rw [one_def, ← Lp.toLp_coeFn g (Lp.memLp g), MemLp.toLp_smul_toLp]
  conv_rhs => rw [← Lp.toLp_coeFn g (Lp.memLp g)]
  exact MemLp.toLp_congr _ _ (.of_forall fun x ↦ by simp)

end MeasureTheory.Lp

namespace MeasureTheory.AEStronglyMeasurable

/-- **Hölder's inequality** for a function bounded by a product: if `‖h‖ ≤ c ‖f‖ ‖g‖` almost
everywhere, then `‖h‖_r ≤ c ‖f‖_p ‖g‖_q` for `1/p + 1/q = 1/r`. In Mathlib's
`MeasureTheory.eLpNorm_le_eLpNorm_mul_eLpNorm_of_eNorm` the function `h` is a pointwise operation
applied to `f` and `g`; here `h` is arbitrary. -/
theorem eLpNorm_le_mul_eLpNorm_mul_eLpNorm_of_ae_eNorm_le {α ε ε' ε'' : Type*}
    [MeasurableSpace α] {μ : Measure α} [TopologicalSpace ε] [ENormedAddMonoid ε]
    [TopologicalSpace ε'] [ENormedAddMonoid ε'] [TopologicalSpace ε''] [ContinuousENorm ε'']
    {p q r : ℝ≥0∞} [p.HolderTriple q r] {f : α → ε} {g : α → ε'} {h : α → ε''} {c : ℝ≥0∞}
    (hh : AEStronglyMeasurable h μ) (hfg : ∀ᵐ x ∂μ, ‖h x‖ₑ ≤ c * ‖f x‖ₑ * ‖g x‖ₑ) :
    eLpNorm h r μ ≤ c * eLpNorm f p μ * eLpNorm g q μ := by
  rcases eq_zero_or_pos r with rfl | hr
  · rw [eLpNorm_exponent_zero hh]
    exact zero_le
  refine (eLpNorm_mono_eNorm_ae (g := fun x ↦ c * ‖f x‖ₑ * ‖g x‖ₑ) hh hfg).trans ?_
  exact eLpNorm_le_eLpNorm_mul_eLpNorm_of_eNorm_of_pos (fun a b ↦ c * ‖a‖ₑ * ‖b‖ₑ) c
    (fun hf hg ↦ ((hf.eNorm.const_mul c).mul hg.eNorm).aestronglyMeasurable)
    (.of_forall fun _ ↦ le_rfl) hr

end MeasureTheory.AEStronglyMeasurable

open MeasureTheory

namespace TauCeti

/-- **Hölder's inequality** for the Bochner integral of a pointwise scalar multiple:
`‖∫ a • f‖ ≤ ‖a‖_p ‖f‖_q` for Hölder conjugate exponents `p` and `q`. The scalars only need to
act boundedly, as a normed field does on a normed space and a normed ring does on itself. -/
theorem enorm_integral_smul_le {α 𝕜 F : Type*} [MeasurableSpace α]
    [NormedAddGroup 𝕜] [NormedAddCommGroup F] [SMulZeroClass 𝕜 F] [IsBoundedSMul 𝕜 F]
    [NormedSpace ℝ F] {μ : Measure α} {p q : ℝ≥0∞} [p.HolderConjugate q] {a : α → 𝕜}
    {f : α → F} :
    ‖∫ x, a x • f x ∂μ‖ₑ ≤ eLpNorm a p μ * eLpNorm f q μ := by
  calc ‖∫ x, a x • f x ∂μ‖ₑ ≤ eLpNorm (fun x => a x • f x) 1 μ :=
      (eNorm_integral_le_lintegral_eNorm _).trans lintegral_eNorm_le_eLpNorm_one
    _ ≤ eLpNorm a p μ * eLpNorm f q μ := by
      simpa using eLpNorm_le_eLpNorm_mul_eLpNorm_of_eNorm_of_pos (· • ·) 1
        continuous_smul.comp_aestronglyMeasurable₂
        (.of_forall fun _ => by simpa using eNorm_smul_le) zero_lt_one

/-- A scalar pairing equal to one forces the product of the conjugate-exponent seminorms
of its arguments to be at least one, without measurability assumptions. -/
theorem one_le_eLpNorm_mul_eLpNorm_of_integral_mul_conj_eq_one {Ω 𝕜 : Type*}
    [MeasurableSpace Ω] [RCLike 𝕜] {μ : Measure Ω} {p q : ℝ≥0∞} [p.HolderConjugate q]
    {a b : Ω → 𝕜} (hab : ∫ ω, a ω * (starRingEnd 𝕜) (b ω) ∂μ = 1) :
    1 ≤ eLpNorm a p μ * eLpNorm b q μ := by
  have hb := enorm_integral_smul_le (μ := μ) (p := p) (q := q)
    (a := a) (f := fun ω ↦ (starRingEnd 𝕜) (b ω))
  have hconj : eLpNorm (fun ω ↦ (starRingEnd 𝕜) (b ω)) q μ = eLpNorm b q μ :=
    eLpNorm_conj _ _ _
  rw [hconj] at hb
  simpa only [smul_eq_mul, hab, eNorm_one] using hb

/-- A scalar coordinate pairing to one with a test has nonzero seminorm at any exponent
Hölder conjugate to the test's exponent, without measurability assumptions. -/
theorem eLpNorm_ne_zero_of_integral_mul_conj_eq_one {Ω 𝕜 : Type*}
    [MeasurableSpace Ω] [RCLike 𝕜] {μ : Measure Ω} {p q : ℝ≥0∞} [p.HolderConjugate q]
    {a b : Ω → 𝕜} (hab : ∫ ω, a ω * (starRingEnd 𝕜) (b ω) ∂μ = 1) :
    eLpNorm a p μ ≠ 0 := by
  have hb := one_le_eLpNorm_mul_eLpNorm_of_integral_mul_conj_eq_one (p := p) (q := q) hab
  intro h
  simp [h] at hb

/-- Any scalar test pairing to one with a coordinate has conjugate-exponent seminorm
at least the reciprocal of the coordinate's seminorm, without measurability assumptions. -/
theorem inv_eLpNorm_le_of_integral_mul_conj_eq_one
    {Ω 𝕜 : Type*} [MeasurableSpace Ω] [RCLike 𝕜] {μ : Measure Ω}
    {p q : ℝ≥0∞} [p.HolderConjugate q] {a b : Ω → 𝕜}
    (hab : ∫ ω, a ω * (starRingEnd 𝕜) (b ω) ∂μ = 1) :
    (eLpNorm a p μ)⁻¹ ≤ eLpNorm b q μ := by
  have hb := one_le_eLpNorm_mul_eLpNorm_of_integral_mul_conj_eq_one (p := p) (q := q) hab
  have h0 := eLpNorm_ne_zero_of_integral_mul_conj_eq_one (p := p) (q := q) hab
  exact (ENNReal.inv_le_iff_le_mul (fun _ ↦ h0)
    (fun _ h ↦ by simp [h] at hb)).2 hb

/-- **Hölder's inequality** for the Bochner integral of a pointwise evaluation:
`‖∫ x, f x (g x) ∂μ‖ₑ ≤ eLpNorm f p μ * eLpNorm g q μ` for a field `f` of continuous linear maps
and Hölder conjugate exponents `p` and `q`, with extended norms, so that either seminorm may be
infinite. For `W = 𝕜` this bounds the integral pairing of `X⋆`-valued functions with
`X`-valued functions. -/
theorem enorm_integral_clm_apply_le {α 𝕜 V W : Type*} [MeasurableSpace α]
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedAddCommGroup W]
    [NormedSpace 𝕜 W] [NormedSpace ℝ W] {μ : Measure α} {p q : ℝ≥0∞} [p.HolderConjugate q]
    {f : α → V →L[𝕜] W} {g : α → V} :
    ‖∫ x, f x (g x) ∂μ‖ₑ ≤ eLpNorm f p μ * eLpNorm g q μ := by
  calc ‖∫ x, f x (g x) ∂μ‖ₑ ≤ eLpNorm (fun x => f x (g x)) 1 μ :=
      (eNorm_integral_le_lintegral_eNorm _).trans lintegral_eNorm_le_eLpNorm_one
    _ ≤ eLpNorm f p μ * eLpNorm g q μ := by
      simpa using eLpNorm_le_eLpNorm_mul_eLpNorm_of_eNorm_of_pos
        (fun (A : V →L[𝕜] W) (v : V) => A v) 1
        isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable₂
        (.of_forall fun x => by simpa using (f x).le_opENorm (g x)) zero_lt_one

/-- Against an integrable weight `ψ`, the products `a • b` and `f • g` of bounded functions differ
by at most `‖b‖_∞ ∫ |ψ| ‖a - f‖ + ‖f‖_∞ ∫ |ψ| ‖b - g‖`, from
`a • b - f • g = (a - f) • b + f • (b - g)`. -/
theorem eNorm_integral_smul_sub_integral_smul_le {α 𝕜 F : Type*} [MeasurableSpace α]
    {μ : Measure α} [NormedRing 𝕜] [NormedAddCommGroup F] [Module 𝕜 F] [IsBoundedSMul 𝕜 F]
    [NormedSpace ℝ F] {ψ : α → 𝕜} (hψ : Integrable ψ μ) (a f : Lp 𝕜 ∞ μ) (b g : Lp F ∞ μ) :
    ‖(∫ x, ψ x • (a • b : Lp F ∞ μ) x ∂μ) - ∫ x, ψ x • (f • g : Lp F ∞ μ) x ∂μ‖ₑ ≤
      ‖b‖ₑ * (∫⁻ x, ‖ψ x‖ₑ * ‖a x - f x‖ₑ ∂μ) + ‖f‖ₑ * ∫⁻ x, ‖ψ x‖ₑ * ‖b x - g x‖ₑ ∂μ := by
  have hint : ∀ u : Lp F ∞ μ, Integrable (fun x ↦ ψ x • u x) μ :=
    fun u ↦ hψ.smul_of_top_left (Lp.memLp u)
  have hm : AEMeasurable (fun x ↦ ‖ψ x‖ₑ * ‖a x - f x‖ₑ) μ :=
    hψ.aestronglyMeasurable.eNorm.mul
      ((Lp.aestronglyMeasurable _).sub (Lp.aestronglyMeasurable _)).eNorm
  rw [← integral_sub (hint _) (hint _), ← lintegral_const_mul' _ _ eNorm_ne_top,
    ← lintegral_const_mul' _ _ eNorm_ne_top, ← lintegral_add_left' (hm.const_mul _)]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono_ae ?_)
  filter_upwards [Lp.coeFn_lpSMul (r := ∞) a b, Lp.coeFn_lpSMul (r := ∞) f g,
    Lp.ae_norm_le_norm_top b, Lp.ae_norm_le_norm_top f] with x hab hfg hb hf
  rw [← smul_sub, hab, hfg, Pi.smul_apply', Pi.smul_apply']
  have hsplit : a x • b x - f x • g x = (a x - f x) • b x + f x • (b x - g x) := by
    rw [sub_smul, smul_sub]
    abel
  have hb' : ‖b x‖ₑ ≤ ‖b‖ₑ := eNorm_le_iff_norm_le.2 hb
  have hf' : ‖f x‖ₑ ≤ ‖f‖ₑ := eNorm_le_iff_norm_le.2 hf
  calc ‖ψ x • (a x • b x - f x • g x)‖ₑ
      ≤ ‖ψ x‖ₑ * (‖a x - f x‖ₑ * ‖b‖ₑ + ‖f‖ₑ * ‖b x - g x‖ₑ) := by
        refine eNorm_smul_le.trans ?_
        rw [hsplit]
        gcongr
        refine (eNorm_add_le _ _).trans ?_
        gcongr
        · exact eNorm_smul_le.trans (by gcongr)
        · exact eNorm_smul_le.trans (by gcongr)
    _ = ‖b‖ₑ * (‖ψ x‖ₑ * ‖a x - f x‖ₑ) + ‖f‖ₑ * (‖ψ x‖ₑ * ‖b x - g x‖ₑ) := by ring

/-- **Hölder's inequality** for the lower integral of a product of extended norms:
`∫ ‖f‖ ‖g‖ ≤ ‖f‖_p ‖g‖_q` for `1/p + 1/q = 1`. The functions need not be measurable. For a weight
`g` with values in `[0, ∞]` rewrite `‖g x‖ₑ` as `g x` with `eNorm_eq_self`. -/
theorem lintegral_enorm_mul_enorm_le {α E F : Type*} [MeasurableSpace α] {μ : Measure α}
    [TopologicalSpace E] [ContinuousENorm E] [TopologicalSpace F] [ContinuousENorm F]
    {p q : ℝ≥0∞} [p.HolderTriple q 1] (f : α → E) (g : α → F) :
    ∫⁻ x, ‖f x‖ₑ * ‖g x‖ₑ ∂μ ≤ eLpNorm f p μ * eLpNorm g q μ :=
  calc ∫⁻ x, ‖f x‖ₑ * ‖g x‖ₑ ∂μ
      ≤ eLpNorm (fun x ↦ ‖f x‖ₑ * ‖g x‖ₑ) 1 μ := by
        simpa only [eNorm_eq_self] using
          lintegral_eNorm_le_eLpNorm_one (f := fun x ↦ ‖f x‖ₑ * ‖g x‖ₑ)
    _ ≤ eLpNorm (fun x ↦ ‖f x‖ₑ) p μ * eLpNorm (fun x ↦ ‖g x‖ₑ) q μ :=
      eLpNorm_le_eLpNorm_mul_eLpNorm_ennreal_of_pos one_pos
    _ ≤ eLpNorm f p μ * eLpNorm g q μ := mul_le_mul' (eLpNorm_eNorm_le f) (eLpNorm_eNorm_le g)

/-- The lower integral of a product of extended norms is finite if the factors have finite seminorms
for exponents with `1/p + 1/q = 1`. -/
theorem lintegral_enorm_mul_enorm_ne_top {α E F : Type*} [MeasurableSpace α] {μ : Measure α}
    [TopologicalSpace E] [ContinuousENorm E] [TopologicalSpace F] [ContinuousENorm F]
    {p q : ℝ≥0∞} [p.HolderTriple q 1] {f : α → E} {g : α → F} (hf : eLpNorm f p μ ≠ ∞)
    (hg : eLpNorm g q μ ≠ ∞) : ∫⁻ x, ‖f x‖ₑ * ‖g x‖ₑ ∂μ ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top hf hg) (lintegral_enorm_mul_enorm_le f g)

/-- **Hölder's inequality** for a power of an extended norm times an extended norm:
`∫ ‖f‖ ^ t ‖g‖ ≤ ‖f‖_q ^ t ‖g‖_b` for `0 ≤ t`, `0 < q` and `t/q + 1/b = 1`. For `t = 0` the first
factor is the constant `1` in `L^∞`, and `b = 1`. The functions need not be measurable. -/
theorem lintegral_rpow_enorm_mul_enorm_le {α E F : Type*} [MeasurableSpace α] {μ : Measure α}
    [TopologicalSpace E] [ContinuousENorm E] [TopologicalSpace F] [ContinuousENorm F] (f : α → E)
    (g : α → F) {q t : ℝ} (hq : 0 < q) (ht : 0 ≤ t) {b : ℝ≥0∞}
    [h : ENNReal.HolderTriple (ENNReal.ofReal (t / q))⁻¹ b 1] :
    ∫⁻ x, ‖f x‖ₑ ^ t * ‖g x‖ₑ ∂μ ≤ eLpNorm f (ENNReal.ofReal q) μ ^ t * eLpNorm g b μ := by
  rcases ht.eq_or_lt with rfl | ht
  · have : ENNReal.HolderTriple ∞ b 1 := by simpa using h
    obtain rfl : b = 1 := ENNReal.HolderTriple.unique ∞ b b 1
    simpa using lintegral_eNorm_le_eLpNorm_one (f := g)
  · have hqt : (ENNReal.ofReal (t / q))⁻¹ * ENNReal.ofReal t = ENNReal.ofReal q := by
      rw [ENNReal.ofReal_div_of_pos hq, ENNReal.inv_div (.inl ENNReal.ofReal_ne_top)
        (.inl (ENNReal.ofReal_pos.2 hq).ne'),
        ENNReal.div_mul_cancel (ENNReal.ofReal_pos.2 ht).ne' ENNReal.ofReal_ne_top]
    calc ∫⁻ x, ‖f x‖ₑ ^ t * ‖g x‖ₑ ∂μ
        ≤ eLpNorm (fun x ↦ ‖f x‖ₑ ^ t) (ENNReal.ofReal (t / q))⁻¹ μ * eLpNorm g b μ := by
          simpa only [eNorm_eq_self] using lintegral_enorm_mul_enorm_le (fun x ↦ ‖f x‖ₑ ^ t) g
      _ = eLpNorm (fun x ↦ ‖f x‖ₑ) (ENNReal.ofReal q) μ ^ t * eLpNorm g b μ := by
          rw [eLpNorm_ennreal_rpow _ ht, hqt]
      _ ≤ eLpNorm f (ENNReal.ofReal q) μ ^ t * eLpNorm g b μ := by
          gcongr
          exact eLpNorm_eNorm_le f

/-- **Hölder's inequality in three factors**: `∫ |w| |g| |f| ≤ ‖w‖_p ‖g‖_r ‖f‖_q` for
`1/p + 1/q = 1/s` and `1/r + 1/s = 1`, by Hölder's inequality applied twice. -/
theorem lintegral_enorm_mul_enorm_mul_enorm_le {α E F G : Type*} [MeasurableSpace α]
    {μ : Measure α} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
    {p q r s : ℝ≥0∞} [p.HolderTriple q s] [r.HolderTriple s 1] {w : α → E} {g : α → F}
    {f : α → G} (hw : AEStronglyMeasurable w μ) (hg : AEStronglyMeasurable g μ)
    (hf : AEStronglyMeasurable f μ) :
    ∫⁻ x, ‖w x‖ₑ * (‖g x‖ₑ * ‖f x‖ₑ) ∂μ ≤
      eLpNorm w p μ * (eLpNorm g r μ * eLpNorm f q μ) := by
  have h₁ := eLpNorm_smul_le_mul_eLpNorm (p := r) (q := s) (r := 1) hg.norm
    (hw.norm.smul hf.norm) (μ := μ)
  have h₂ := eLpNorm_smul_le_mul_eLpNorm (p := p) (q := q) (r := s) hw.norm hf.norm (μ := μ)
  rw [eLpNorm_norm _ hg] at h₁
  rw [eLpNorm_norm _ hw, eLpNorm_norm _ hf] at h₂
  calc ∫⁻ x, ‖w x‖ₑ * (‖g x‖ₑ * ‖f x‖ₑ) ∂μ
      = eLpNorm ((fun x ↦ ‖g x‖) • ((fun x ↦ ‖w x‖) • fun x ↦ ‖f x‖)) 1 μ := by
        rw [eLpNorm_one_eq_lintegral_eNorm (hg.norm.smul (hw.norm.smul hf.norm))]
        refine lintegral_congr fun x ↦ ?_
        simp only [Pi.smul_apply', Pi.mul_apply, smul_eq_mul, eNorm_mul, eNorm_norm]
        ring
    _ ≤ eLpNorm g r μ * eLpNorm ((fun x ↦ ‖w x‖) • fun x ↦ ‖f x‖) s μ := h₁
    _ ≤ eLpNorm w p μ * (eLpNorm g r μ * eLpNorm f q μ) := by
        rw [mul_left_comm]
        gcongr

/-- **Hölder's inequality in three factors**, for the Bochner integral:
`∫ |w| |g| |f| ≤ ‖w‖_p ‖g‖_r ‖f‖_q` for `w ∈ Lᵖ`, `g ∈ Lʳ` and `f ∈ L^q` with
`1/p + 1/q = 1/s` and `1/r + 1/s = 1`. This is the real form of
`TauCeti.lintegral_enorm_mul_enorm_mul_enorm_le`. -/
theorem integral_norm_mul_norm_mul_norm_le {α E F G : Type*} [MeasurableSpace α]
    {μ : Measure α} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
    {p q r s : ℝ≥0∞} [p.HolderTriple q s] [r.HolderTriple s 1] {w : α → E} {g : α → F}
    {f : α → G} (hw : MemLp w p μ) (hg : MemLp g r μ) (hf : MemLp f q μ) :
    ∫ x, ‖w x‖ * (‖g x‖ * ‖f x‖) ∂μ ≤
      (eLpNorm w p μ).toReal * ((eLpNorm g r μ).toReal * (eLpNorm f q μ).toReal) := by
  have hle := lintegral_enorm_mul_enorm_mul_enorm_le (p := p) (q := q) (r := r) (s := s)
    (μ := μ) hw.aestronglyMeasurable hg.aestronglyMeasurable hf.aestronglyMeasurable
  rw [integral_eq_lintegral_of_nonneg_ae (f := fun x ↦ ‖w x‖ * (‖g x‖ * ‖f x‖))
    (ae_of_all _ fun x ↦ by positivity)
    (hw.aestronglyMeasurable.norm.mul
      (hg.aestronglyMeasurable.norm.mul hf.aestronglyMeasurable.norm)),
    ← ENNReal.toReal_mul, ← ENNReal.toReal_mul]
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top hw.eLpNorm_ne_top
      (ENNReal.mul_ne_top hg.eLpNorm_ne_top hf.eLpNorm_ne_top))
    ((lintegral_congr fun x ↦ ?_).trans_le hle)
  rw [ENNReal.ofReal_mul (norm_nonneg _), ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm,
    ofReal_norm, ofReal_norm]

/-- If `d ∈ Lᵖ`, `g ∈ L²` and `f ∈ L² ∩ L^q` with `1/p + 1/q = 1/2`, then `(C + ‖d‖) ‖g‖ ‖f‖` is
integrable for every constant `C`. -/
theorem integrable_const_add_norm_mul_norm_mul_norm {α E F G : Type*} [MeasurableSpace α]
    {μ : Measure α} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
    {d : α → E} {p q : ℝ≥0∞} (C : ℝ) (hd : MemLp d p μ) (hpq : p⁻¹ + q⁻¹ = 2⁻¹) {g : α → F}
    (hg : MemLp g 2 μ) {f : α → G} (hf : MemLp f 2 μ) (hfq : MemLp f q μ) :
    Integrable (fun x ↦ (C + ‖d x‖) * (‖g x‖ * ‖f x‖)) μ := by
  have : p.HolderTriple q 2 := ⟨hpq⟩
  exact (((hg.norm.integrable_mul hf.norm).const_mul C).add
    (hd.integrable_norm_mul_norm_mul_norm (r := 2) (s := 2) hg hfq)).congr
    (ae_of_all _ fun x ↦ by simp only [Pi.add_apply, Pi.mul_apply]; ring)

/-- **An `L^∞ × L²` interpolation.** If `f ∈ L^∞` and `g ∈ L²`, then for `0 ≤ θ ≤ 1` and every
constant `K`, the function `K ‖f‖^{1 - θ} ‖g‖^{1 + θ}` lies in `L^{2 / (1 + θ)}`. -/
theorem _root_.MeasureTheory.MemLp.const_mul_norm_rpow_mul_norm_rpow {α E F : Type*}
    [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {f : α → E} {g : α → F} (hf : MemLp f ∞ μ) (hg : MemLp g 2 μ) (K : ℝ) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    MemLp (fun t ↦ K * ‖f t‖ ^ (1 - θ) * ‖g t‖ ^ (1 + θ)) (2 / ENNReal.ofReal (1 + θ)) μ := by
  have hg' :=
    hg.norm_rpow_div (q := ENNReal.ofReal (1 + θ)) (.inl two_ne_zero) ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal (by linarith)] at hg'
  refine hg'.of_le_mul (c := |K| * lpNorm f ∞ μ ^ (1 - θ)) ?_ ?_
  · exact (aestronglyMeasurable_const.mul ((continuous_norm.rpow_const
      fun _ ↦ .inr (by linarith)).comp_aestronglyMeasurable hf.aestronglyMeasurable)).mul
      ((continuous_norm.rpow_const fun _ ↦ .inr (by linarith)).comp_aestronglyMeasurable
        hg.aestronglyMeasurable)
  · filter_upwards [ae_le_lpNorm_exponent_top hf] with t hM
    simp only [norm_mul, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg _) hM (by linarith)) (abs_nonneg K)) (by positivity)

open scoped InnerProductSpace in
/-- **Hölder's inequality for a pointwise inner product `⟪U(x) u(x), v(x)⟫`**, for exponents with
`1/p + 1/s = 1/2`: `|∫ ⟪U(x) u(x), v(x)⟫| ≤ ‖v‖_p ‖U‖₂ ‖u‖_s`, where `‖U‖₂` is the `L²` norm of the
pointwise operator norm. For `U = ∇v'` this bounds the convective integrand `⟪(u · ∇) v', v⟫`. -/
theorem norm_integral_inner_apply_le_of_holderTriple {α E F : Type*} [MeasurableSpace α]
    {μ : Measure α} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {p s : ℝ≥0∞} [p.HolderTriple s 2] {u : α → E} {U : α → E →L[ℝ] F}
    {v : α → F} (hu : MemLp u s μ) (hU : MemLp U 2 μ) (hv : MemLp v p μ) :
    ‖∫ x, ⟪U x (u x), v x⟫_ℝ ∂μ‖ ≤
      (eLpNorm v p μ).toReal * ((eLpNorm U 2 μ).toReal * (eLpNorm u s μ).toReal) :=
  calc ‖∫ x, ⟪U x (u x), v x⟫_ℝ ∂μ‖ ≤ ∫ x, ‖v x‖ * (‖U x‖ * ‖u x‖) ∂μ :=
        norm_integral_le_of_norm_le (hv.integrable_norm_mul_norm_mul_norm (r := 2) (s := 2) hU hu)
          (ae_of_all _ fun x ↦ (norm_inner_le_norm _ _).trans (by
            rw [mul_comm]
            gcongr
            exact (U x).le_opNorm (u x)))
    _ ≤ _ := integral_norm_mul_norm_mul_norm_le (r := 2) (s := 2) hv hU hu

section Pairing

variable {𝕜 S X : Type*} [NontriviallyNormedField 𝕜] [NormedSpace ℝ 𝕜] [SMulCommClass ℝ 𝕜 𝕜]
  [CompleteSpace 𝕜] [MeasurableSpace S] {μ : Measure S}
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
  [q.HolderConjugate p]

variable (𝕜 X μ p q) in
/-- The integral pairing `g ↦ (f ↦ ∫ g s (f s) dμ)` from `L^q(μ; X⋆)` to the continuous dual of
`Lᵖ(μ; X)`, for Hölder conjugate exponents `p` and `q`. This abbreviation of Mathlib's bilinear
pairing `ContinuousLinearMap.lpPairing` of the evaluation map only fixes the order of the
arguments. -/
noncomputable abbrev bochnerDualMap : Lp (StrongDual 𝕜 X) q μ →L[𝕜] StrongDual 𝕜 (Lp X p μ) :=
  (ContinuousLinearMap.id 𝕜 (StrongDual 𝕜 X)).lpPairing μ q p

/-- The integral formula for the pairing of `g ∈ L^q(μ; X⋆)` with `f ∈ Lᵖ(μ; X)`. -/
@[simp]
theorem bochnerDualMap_apply (g : Lp (StrongDual 𝕜 X) q μ) (f : Lp X p μ) :
    bochnerDualMap 𝕜 X μ p q g f = ∫ s, g s (f s) ∂μ := by
  simp [ContinuousLinearMap.lpPairing_eq_integral]

/-- The integral formula for the pairing of `g ∈ L^q(μ; X⋆)` with `f ∈ Lᵖ(μ; X)`, through any
almost everywhere equal representatives `g'` of `g` and `f'` of `f`. -/
theorem bochnerDualMap_apply_of_ae_eq {g : Lp (StrongDual 𝕜 X) q μ} {f : Lp X p μ}
    {g' : S → StrongDual 𝕜 X} {f' : S → X} (hg : g =ᵐ[μ] g') (hf : f =ᵐ[μ] f') :
    bochnerDualMap 𝕜 X μ p q g f = ∫ s, g' s (f' s) ∂μ := by
  rw [bochnerDualMap_apply]
  refine integral_congr_ae ?_
  filter_upwards [hg, hf] with s hgs hfs
  rw [hgs, hfs]

/-- The integral pairing is a contraction: Hölder's inequality. -/
theorem norm_bochnerDualMap_apply_le (g : Lp (StrongDual 𝕜 X) q μ) :
    ‖bochnerDualMap 𝕜 X μ p q g‖ ≤ ‖g‖ :=
  ((bochnerDualMap 𝕜 X μ p q).le_opNorm g).trans <| mul_le_of_le_one_left (norm_nonneg g) <|
    (ContinuousLinearMap.norm_lpPairing_le _).trans ContinuousLinearMap.norm_id_le

end Pairing

end TauCeti

namespace ContinuousLinearMap

open MeasureTheory TauCeti

variable {𝕜 S X Y : Type*} [NontriviallyNormedField 𝕜] [NormedSpace ℝ 𝕜] [SMulCommClass ℝ 𝕜 𝕜]
  [CompleteSpace 𝕜] [MeasurableSpace S] {μ : Measure S}
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
  {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [q.HolderConjugate p]

/-- **Naturality of the integral pairing.** For a bounded linear map `T : X →L[𝕜] Y`, pairing
`g ∈ L^q(μ; Y⋆)` with `T ∘ f` is pairing the pullback `s ↦ g s ∘L T` by the adjoint
`T.precomp 𝕜` with `f ∈ Lᵖ(μ; X)`. -/
theorem bochnerDualMap_apply_compLp (T : X →L[𝕜] Y) (g : Lp (StrongDual 𝕜 Y) q μ)
    (f : Lp X p μ) :
    bochnerDualMap 𝕜 Y μ p q g (T.compLp f) =
      bochnerDualMap 𝕜 X μ p q ((T.precomp 𝕜).compLp g) f := by
  simp only [bochnerDualMap_apply]
  refine integral_congr_ae ?_
  filter_upwards [T.coeFn_compLp f, (T.precomp 𝕜).coeFn_compLp g] with s hf hg
  simp [hf, hg]

end ContinuousLinearMap
