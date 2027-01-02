/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.MeasureTheory.Function.Lp.Operator.Integral.L2
public import TauCeti.Probability.Malliavin.Kernel
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Data.Fin.Tuple.Basic
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreserving.Equiv
import TauCeti.MeasureTheory.Function.Lp.Operator.Integral.HilbertSchmidt

/-!
# Contractions of kernels of multiple Wiener–Itô integrals

For a σ-finite measure space `(T, μ)`, the kernels of order `q` of multiple Wiener–Itô integrals
on `H = L²(T, μ)` are the elements of `L²(μ^q)`, where `μ^q = TauCeti.kernelMeasure μ q`. For
kernels `f` of order `p` and `g` of order `q` and `r ≤ min p q`, the contraction of `r` variables
is

`(f ⊗ᵣ g)(s, t) = ∫ f(s, u) g(t, u) dμ^r(u)`, for `s ∈ T^{p−r}` and `t ∈ T^{q−r}`,

a kernel of order `p + q − 2r`. The point `x = (s, t)` of `T^{p+q−2r}` and the integration
variable `u` are distributed among the arguments of `f` and `g` by
`TauCeti.contractionArgLeft` and `TauCeti.contractionArgRight`. Contractions enter the product
formula for multiple integrals, the formulas for the norm of the Malliavin derivative and for
the fourth cumulant of an element of a fixed chaos, and the fourth moment theorem.

The contraction of two square-integrable kernels is square integrable, with
`‖f ⊗ᵣ g‖ ≤ ‖f‖ ‖g‖`. Splitting `T^{p+q−2r}` into `T^{p−r} × T^{q−r}`, `T^p` into
`T^{p−r} × T^r` and `T^q` into `T^{q−r} × T^r` by concatenation of tuples
(`TauCeti.measurePreserving_append_kernelMeasure`) turns the contraction into the composition of
the kernels `(s, u) ↦ f(s, u)` and `(u, t) ↦ g(t, u)`, which is bounded by
`TauCeti.eLpNorm_integral_mul_kernel_le`. On `L²` classes it is the composed kernel
`TauCeti.compKernel`, whose bilinearity (`TauCeti.compKernel_add_left` and its companions) gives
that of the contraction. In particular the contraction is a continuous bilinear map of norm at
most `1`.

## Main definitions

* `TauCeti.contractionArgLeft`, `TauCeti.contractionArgRight`: the arguments of `f` and `g` in
  the contraction.
* `TauCeti.contraction μ r f g`: the contraction `f ⊗ᵣ g`, the `L²` class of the integral above,
  and `0` when that integral is not square integrable (which does not happen for `r ≤ min p q`).
* `TauCeti.contractionL μ hr`: for `r ≤ min p q`, the contraction as a continuous bilinear map.

## Main results

* `TauCeti.coeFn_contraction`: for `r ≤ min p q`, `f ⊗ᵣ g` is represented by the integral above;
  `TauCeti.coeFn_contraction_of_ae_eq`: any representatives of `f` and `g` may be used in it.
* `TauCeti.quasiMeasurePreserving_contractionArgLeft`,
  `TauCeti.quasiMeasurePreserving_contractionArgRight`: the arguments of `f` and `g` depend on
  `(x, u)` through quasi-measure-preserving maps.
* `TauCeti.norm_contraction_le`: `‖f ⊗ᵣ g‖ ≤ ‖f‖ ‖g‖`, from the bound
  `TauCeti.eLpNorm_integral_contraction_le` for arbitrary measurable functions.
* `TauCeti.compMeasurePreserving_contraction`: after splitting the tuples by concatenation,
  `f ⊗ᵣ g` is the composed kernel `TauCeti.compKernel` of `(s, u) ↦ f(s, u)` and
  `(u, t) ↦ g(t, u)`.
* `TauCeti.contraction_add_left`, `TauCeti.contraction_smul_left`,
  `TauCeti.contraction_add_right`, `TauCeti.contraction_smul_right`: bilinearity.
* `TauCeti.norm_contractionL_le`: the bundled contraction has operator norm at most `1`.
* `TauCeti.coeFn_contraction_eq_inner`: the full contraction `f ⊗_p g` of two kernels of order
  `p` is the constant `⟪f, g⟫`.

## References

* D. Nualart, *The Malliavin Calculus and Related Topics*, 2nd ed., Springer, 2006, p. 10
  (contractions of kernels).
* I. Nourdin and G. Peccati, *Normal Approximations with Malliavin Calculus*, Cambridge
  University Press, 2012, p. 41 and Appendix B.4 (contractions).
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace TauCeti

variable {T : Type*} [MeasurableSpace T]

variable (μ : Measure T)

/-- The variables of `f` in the contraction `f ⊗ᵣ g`: the first `p − r` come from `x`, the last
`r` from the integration variable `u`. Used only for `r ≤ min p q`. -/
def contractionArgLeft (p q r : ℕ) (x : Fin (p + q - 2 * r) → T) (u : Fin r → T) : Fin p → T :=
  fun i ↦ if hi : (i : ℕ) < p - r ∧ (i : ℕ) < p + q - 2 * r then x ⟨i, hi.2⟩
    else u ⟨i - (p - r), by have := i.isLt; omega⟩

/-- The variables of `g` in the contraction `f ⊗ᵣ g`: the first `q − r` come from the last
`q − r` coordinates of `x`, the last `r` from `u`. Used only for `r ≤ min p q`. -/
def contractionArgRight (p q r : ℕ) (x : Fin (p + q - 2 * r) → T) (u : Fin r → T) : Fin q → T :=
  fun j ↦ if hj : (j : ℕ) < q - r ∧ p - r + (j : ℕ) < p + q - 2 * r then x ⟨p - r + j, hj.2⟩
    else u ⟨j - (q - r), by have := j.isLt; omega⟩

/-- The arguments of `f` in the contraction depend measurably on the pair `(x, u)`. -/
theorem measurable_contractionArgLeft (p q r : ℕ) :
    Measurable fun z : (Fin (p + q - 2 * r) → T) × (Fin r → T) ↦
      contractionArgLeft p q r z.1 z.2 := by
  refine measurable_pi_iff.2 fun i ↦ ?_
  unfold contractionArgLeft
  split_ifs
  · exact (measurable_pi_apply _).comp measurable_fst
  · exact (measurable_pi_apply _).comp measurable_snd

/-- The arguments of `g` in the contraction depend measurably on the pair `(x, u)`. -/
theorem measurable_contractionArgRight (p q r : ℕ) :
    Measurable fun z : (Fin (p + q - 2 * r) → T) × (Fin r → T) ↦
      contractionArgRight p q r z.1 z.2 := by
  refine measurable_pi_iff.2 fun i ↦ ?_
  unfold contractionArgRight
  split_ifs
  · exact (measurable_pi_apply _).comp measurable_fst
  · exact (measurable_pi_apply _).comp measurable_snd

omit [MeasurableSpace T] in
/-- For `r ≤ min p q`, at the point `x = (s, t)` of `T^{p−r} × T^{q−r}` the arguments of `f` in
the contraction are `(s, u)`. -/
theorem contractionArgLeft_append {p q r : ℕ} (hr : r ≤ min p q) (s : Fin (p - r) → T)
    (t : Fin (q - r) → T) (u : Fin r → T) :
    contractionArgLeft p q r (Fin.append s t ∘ Fin.cast (by omega)) u =
      Fin.append s u ∘ Fin.cast (by omega) := by
  funext i
  simp only [contractionArgLeft, Function.comp_apply, Fin.append_apply_cast]
  split_ifs <;> first | rfl | omega

omit [MeasurableSpace T] in
/-- For `r ≤ min p q`, at the point `x = (s, t)` of `T^{p−r} × T^{q−r}` the arguments of `g` in
the contraction are `(t, u)`. -/
theorem contractionArgRight_append {p q r : ℕ} (hr : r ≤ min p q) (s : Fin (p - r) → T)
    (t : Fin (q - r) → T) (u : Fin r → T) :
    contractionArgRight p q r (Fin.append s t ∘ Fin.cast (by omega)) u =
      Fin.append t u ∘ Fin.cast (by omega) := by
  funext i
  simp only [contractionArgRight, Function.comp_apply, Fin.append_apply_cast]
  split_ifs <;> first | rfl | omega | (congr 2; omega)

/-- The `L²` bound behind the contraction: for measurable `F` and `G` on `T^p` and `T^q`, the
function `x ↦ ∫ F(s, u) G(t, u) dμ^r(u)` of `x = (s, t) ∈ T^{p−r} × T^{q−r}` has `L²` norm at most
`‖F‖₂ ‖G‖₂`. -/
theorem eLpNorm_integral_contraction_le [SigmaFinite μ] {p q r : ℕ} (hr : r ≤ min p q)
    {F : (Fin p → T) → ℝ} {G : (Fin q → T) → ℝ} (hF : Measurable F) (hG : Measurable G) :
    eLpNorm (fun x ↦ ∫ u, F (contractionArgLeft p q r x u) * G (contractionArgRight p q r x u)
        ∂kernelMeasure μ r) 2 (kernelMeasure μ (p + q - 2 * r)) ≤
      eLpNorm F 2 (kernelMeasure μ p) * eLpNorm G 2 (kernelMeasure μ q) := by
  have eN := measurePreserving_append_kernelMeasure μ
    (by omega : p + q - 2 * r = (p - r) + (q - r))
  have eP := measurePreserving_append_kernelMeasure μ (by omega : p = (p - r) + r)
  have eQ := (measurePreserving_append_kernelMeasure μ (by omega : q = (q - r) + r)).comp
    (Measure.measurePreserving_swap (μ := kernelMeasure μ r) (ν := kernelMeasure μ (q - r)))
  have hΦ : StronglyMeasurable fun x ↦ ∫ u, F (contractionArgLeft p q r x u) *
      G (contractionArgRight p q r x u) ∂kernelMeasure μ r :=
    ((hF.comp (measurable_contractionArgLeft p q r)).mul
      (hG.comp (measurable_contractionArgRight p q r))).stronglyMeasurable.integral_prod_right'
  rw [← eLpNorm_comp_measurePreserving hΦ.aestronglyMeasurable eN,
    ← eLpNorm_comp_measurePreserving hF.aestronglyMeasurable eP,
    ← eLpNorm_comp_measurePreserving hG.aestronglyMeasurable eQ, Function.comp_def]
  -- After the splittings, the contraction is the composition of the kernels `F` and `G`.
  simp only [contractionArgLeft_append hr, contractionArgRight_append hr]
  simpa only [Function.comp_def, Prod.fst_swap, Prod.snd_swap] using
    eLpNorm_integral_mul_kernel_le (μ := kernelMeasure μ (p - r)) (ν := kernelMeasure μ r)
      (ρ := kernelMeasure μ (q - r)) (hF.comp eP.measurable).aestronglyMeasurable
      (hG.comp eQ.measurable).aestronglyMeasurable

/-- The contraction `f ⊗ᵣ g` of `r` variables of kernels `f` of order `p` and `g` of order `q`,
`(f ⊗ᵣ g)(s, t) = ∫ f(s, u) g(t, u) dμ^r(u)` for `s ∈ T^{p−r}`, `t ∈ T^{q−r}`. It is used for
`r ≤ min p q`; otherwise it is `0` when the integral is not square integrable. -/
def contraction (r : ℕ) {p q : ℕ} (f : Lp ℝ 2 (kernelMeasure μ p))
    (g : Lp ℝ 2 (kernelMeasure μ q)) : Lp ℝ 2 (kernelMeasure μ (p + q - 2 * r)) :=
  open Classical in
  if h : MemLp (fun x ↦ ∫ u, f (contractionArgLeft p q r x u) *
      g (contractionArgRight p q r x u) ∂kernelMeasure μ r) 2 (kernelMeasure μ (p + q - 2 * r))
  then h.toLp _ else 0

variable {μ}

/-- For `r ≤ min p q` the integral defining `f ⊗ᵣ g` is square integrable. -/
theorem memLp_integral_contraction [SigmaFinite μ] {p q r : ℕ} (hr : r ≤ min p q)
    (f : Lp ℝ 2 (kernelMeasure μ p)) (g : Lp ℝ 2 (kernelMeasure μ q)) :
    MemLp (fun x ↦ ∫ u, f (contractionArgLeft p q r x u) * g (contractionArgRight p q r x u)
      ∂kernelMeasure μ r) 2 (kernelMeasure μ (p + q - 2 * r)) :=
  (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 <|
    (eLpNorm_integral_contraction_le μ hr (Lp.stronglyMeasurable f).measurable
      (Lp.stronglyMeasurable g).measurable).trans_lt
        (ENNReal.mul_lt_top (Lp.memLp f).eLpNorm_lt_top (Lp.memLp g).eLpNorm_lt_top)

/-- For `r ≤ min p q`, `f ⊗ᵣ g` is represented by `x ↦ ∫ f(s, u) g(t, u) dμ^r(u)`. -/
theorem coeFn_contraction [SigmaFinite μ] {p q r : ℕ} (hr : r ≤ min p q)
    (f : Lp ℝ 2 (kernelMeasure μ p)) (g : Lp ℝ 2 (kernelMeasure μ q)) :
    contraction μ r f g =ᵐ[kernelMeasure μ (p + q - 2 * r)] fun x ↦
      ∫ u, f (contractionArgLeft p q r x u) * g (contractionArgRight p q r x u)
        ∂kernelMeasure μ r := by
  rw [contraction, dite_eq_left (memLp_integral_contraction hr f g)]
  exact MemLp.coeFn_toLp _

/-- The arguments `(s, u)` of `f` in the contraction are a quasi-measure-preserving function of the
pair `(x, u)`, where `x = (s, t)`. -/
theorem quasiMeasurePreserving_contractionArgLeft [SigmaFinite μ] {p q r : ℕ} (hr : r ≤ min p q) :
    QuasiMeasurePreserving
      (fun z : (Fin (p + q - 2 * r) → T) × (Fin r → T) ↦ contractionArgLeft p q r z.1 z.2)
      ((kernelMeasure μ (p + q - 2 * r)).prod (kernelMeasure μ r)) (kernelMeasure μ p) := by
  have eN := (measurePreserving_append_kernelMeasure μ
    (by omega : p + q - 2 * r = (p - r) + (q - r))).prod (.id (kernelMeasure μ r))
  have eP := measurePreserving_append_kernelMeasure μ (by omega : p = (p - r) + r)
  refine ⟨(measurable_contractionArgLeft p q r).aemeasurable, ?_⟩
  -- Along the splitting `x = (s, t)` the map is `((s, t), u) ↦ (s, u)`, followed by concatenation.
  rw [← eN.map_eq, Measure.map_map (measurable_contractionArgLeft p q r) eN.measurable]
  convert (eP.quasiMeasurePreserving.comp
    ((Measure.quasiMeasurePreserving_fst (μ := kernelMeasure μ (p - r))
      (ν := kernelMeasure μ (q - r))).prodMap (.id (kernelMeasure μ r)))).absolutelyContinuous
      using 2
  exact funext fun z ↦ contractionArgLeft_append hr z.1.1 z.1.2 z.2

/-- The arguments `(t, u)` of `g` in the contraction are a quasi-measure-preserving function of the
pair `(x, u)`, where `x = (s, t)`. -/
theorem quasiMeasurePreserving_contractionArgRight [SigmaFinite μ] {p q r : ℕ}
    (hr : r ≤ min p q) :
    QuasiMeasurePreserving
      (fun z : (Fin (p + q - 2 * r) → T) × (Fin r → T) ↦ contractionArgRight p q r z.1 z.2)
      ((kernelMeasure μ (p + q - 2 * r)).prod (kernelMeasure μ r)) (kernelMeasure μ q) := by
  have eN := (measurePreserving_append_kernelMeasure μ
    (by omega : p + q - 2 * r = (p - r) + (q - r))).prod (.id (kernelMeasure μ r))
  have eQ := measurePreserving_append_kernelMeasure μ (by omega : q = (q - r) + r)
  refine ⟨(measurable_contractionArgRight p q r).aemeasurable, ?_⟩
  rw [← eN.map_eq, Measure.map_map (measurable_contractionArgRight p q r) eN.measurable]
  convert (eQ.quasiMeasurePreserving.comp
    ((Measure.quasiMeasurePreserving_snd (μ := kernelMeasure μ (p - r))
      (ν := kernelMeasure μ (q - r))).prodMap (.id (kernelMeasure μ r)))).absolutelyContinuous
      using 2
  exact funext fun z ↦ contractionArgRight_append hr z.1.1 z.1.2 z.2

/-- For `r ≤ min p q`, the integral `x ↦ ∫ F(s, u) G(t, u) dμ^r(u)` represents `f ⊗ᵣ g` for all
representatives `F` of `f` and `G` of `g`. -/
theorem coeFn_contraction_of_ae_eq [SigmaFinite μ] {p q r : ℕ} (hr : r ≤ min p q)
    {f : Lp ℝ 2 (kernelMeasure μ p)} {g : Lp ℝ 2 (kernelMeasure μ q)}
    {F : (Fin p → T) → ℝ} {G : (Fin q → T) → ℝ}
    (hF : f =ᵐ[kernelMeasure μ p] F) (hG : g =ᵐ[kernelMeasure μ q] G) :
    contraction μ r f g =ᵐ[kernelMeasure μ (p + q - 2 * r)] fun x ↦
      ∫ u, F (contractionArgLeft p q r x u) * G (contractionArgRight p q r x u)
        ∂kernelMeasure μ r := by
  filter_upwards [coeFn_contraction hr f g,
    Measure.ae_ae_of_ae_prod ((quasiMeasurePreserving_contractionArgLeft hr).ae_eq_comp hF),
    Measure.ae_ae_of_ae_prod ((quasiMeasurePreserving_contractionArgRight hr).ae_eq_comp hG)]
    with x hx hx₁ hx₂
  rw [hx]
  refine integral_congr_ae ?_
  filter_upwards [hx₁, hx₂] with u hu₁ hu₂
  exact congrArg₂ (· * ·) hu₁ hu₂

/-- The contraction is bounded by the product of the norms: `‖f ⊗ᵣ g‖ ≤ ‖f‖ ‖g‖`. -/
theorem norm_contraction_le [SigmaFinite μ] {p q r : ℕ} (hr : r ≤ min p q)
    (f : Lp ℝ 2 (kernelMeasure μ p)) (g : Lp ℝ 2 (kernelMeasure μ q)) :
    ‖contraction μ r f g‖ ≤ ‖f‖ * ‖g‖ := by
  rw [Lp.norm_def, Lp.norm_def, Lp.norm_def, ← ENNReal.toReal_mul,
    eLpNorm_congr_ae (coeFn_contraction hr f g)]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top (Lp.eLpNorm_ne_top f) (Lp.eLpNorm_ne_top g))
    (eLpNorm_integral_contraction_le μ hr (Lp.stronglyMeasurable f).measurable
      (Lp.stronglyMeasurable g).measurable)

/-- After splitting `T^{p+q−2r}`, `T^p` and `T^q` by concatenation of tuples, the contraction is
the composed kernel of `(s, u) ↦ f(s, u)` and `(u, t) ↦ g(t, u)`. -/
theorem compMeasurePreserving_contraction [SigmaFinite μ] {p q r : ℕ} (hr : r ≤ min p q)
    (f : Lp ℝ 2 (kernelMeasure μ p)) (g : Lp ℝ 2 (kernelMeasure μ q)) :
    Lp.compMeasurePreserving _ (measurePreserving_append_kernelMeasure μ
        (by omega : p + q - 2 * r = (p - r) + (q - r))) (contraction μ r f g) =
      compKernel
        (Lp.compMeasurePreserving _ (measurePreserving_append_kernelMeasure μ
          (by omega : p = (p - r) + r)) f)
        (Lp.compMeasurePreserving _ ((measurePreserving_append_kernelMeasure μ
          (by omega : q = (q - r) + r)).comp Measure.measurePreserving_swap) g) := by
  have eN := measurePreserving_append_kernelMeasure μ
    (by omega : p + q - 2 * r = (p - r) + (q - r))
  have eP := measurePreserving_append_kernelMeasure μ (by omega : p = (p - r) + r)
  have eQ := (measurePreserving_append_kernelMeasure μ (by omega : q = (q - r) + r)).comp
    (Measure.measurePreserving_swap (μ := kernelMeasure μ r) (ν := kernelMeasure μ (q - r)))
  -- `z = (s, t)`; for almost every `z`, almost every section of either kernel is the pulled-back
  -- representative of `f` or `g`.
  have hfst := Measure.quasiMeasurePreserving_fst (μ := kernelMeasure μ (p - r))
    (ν := kernelMeasure μ (q - r))
  have hsnd := Measure.quasiMeasurePreserving_snd (μ := kernelMeasure μ (p - r))
    (ν := kernelMeasure μ (q - r))
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_compMeasurePreserving (contraction μ r f g) eN,
    eN.quasiMeasurePreserving.ae_eq_comp (coeFn_contraction hr f g),
    coeFn_compKernel (Lp.compMeasurePreserving _ eP f) (Lp.compMeasurePreserving _ eQ g),
    hfst.ae (Measure.ae_ae_of_ae_prod (Lp.coeFn_compMeasurePreserving f eP)),
    hsnd.ae (Measure.ae_ae_of_ae_prod
      (Measure.measurePreserving_swap.quasiMeasurePreserving.ae_eq_comp
        (Lp.coeFn_compMeasurePreserving g eQ)))]
    with z h₁ h₂ h₃ h₄ h₅
  rw [h₁, h₂, h₃]
  simp only [Function.comp_apply, contractionArgLeft_append hr, contractionArgRight_append hr]
  refine integral_congr_ae ?_
  filter_upwards [h₄, h₅] with u hu hu'
  exact (congrArg₂ (· * ·) hu hu').symm

/-- The contraction is additive in its left argument. -/
theorem contraction_add_left [SigmaFinite μ] {p q r : ℕ} (hr : r ≤ min p q)
    (f₁ f₂ : Lp ℝ 2 (kernelMeasure μ p)) (g : Lp ℝ 2 (kernelMeasure μ q)) :
    contraction μ r (f₁ + f₂) g = contraction μ r f₁ g + contraction μ r f₂ g := by
  refine (Lp.isometry_compMeasurePreserving (measurePreserving_append_kernelMeasure μ
    (by omega : p + q - 2 * r = (p - r) + (q - r)))).injective ?_
  simp only [map_add, compMeasurePreserving_contraction hr, compKernel_add_left]

/-- The contraction is homogeneous in its left argument. -/
theorem contraction_smul_left [SigmaFinite μ] {p q r : ℕ} (hr : r ≤ min p q) (a : ℝ)
    (f : Lp ℝ 2 (kernelMeasure μ p)) (g : Lp ℝ 2 (kernelMeasure μ q)) :
    contraction μ r (a • f) g = a • contraction μ r f g := by
  refine (Lp.isometry_compMeasurePreserving (measurePreserving_append_kernelMeasure μ
    (by omega : p + q - 2 * r = (p - r) + (q - r)))).injective ?_
  simp only [Lp.compMeasurePreserving_smul, compMeasurePreserving_contraction hr,
    compKernel_smul_left]

/-- The contraction is additive in its right argument. -/
theorem contraction_add_right [SigmaFinite μ] {p q r : ℕ} (hr : r ≤ min p q)
    (f : Lp ℝ 2 (kernelMeasure μ p)) (g₁ g₂ : Lp ℝ 2 (kernelMeasure μ q)) :
    contraction μ r f (g₁ + g₂) = contraction μ r f g₁ + contraction μ r f g₂ := by
  refine (Lp.isometry_compMeasurePreserving (measurePreserving_append_kernelMeasure μ
    (by omega : p + q - 2 * r = (p - r) + (q - r)))).injective ?_
  simp only [map_add, compMeasurePreserving_contraction hr, compKernel_add_right]

/-- The contraction is homogeneous in its right argument. -/
theorem contraction_smul_right [SigmaFinite μ] {p q r : ℕ} (hr : r ≤ min p q) (a : ℝ)
    (f : Lp ℝ 2 (kernelMeasure μ p)) (g : Lp ℝ 2 (kernelMeasure μ q)) :
    contraction μ r f (a • g) = a • contraction μ r f g := by
  refine (Lp.isometry_compMeasurePreserving (measurePreserving_append_kernelMeasure μ
    (by omega : p + q - 2 * r = (p - r) + (q - r)))).injective ?_
  simp only [Lp.compMeasurePreserving_smul, compMeasurePreserving_contraction hr,
    compKernel_smul_right]

variable (μ) in
/-- For `r ≤ min p q`, the contraction `(f, g) ↦ f ⊗ᵣ g` as a continuous bilinear map, of norm at
most `1`. -/
def contractionL [SigmaFinite μ] {p q r : ℕ} (hr : r ≤ min p q) :
    Lp ℝ 2 (kernelMeasure μ p) →L[ℝ] Lp ℝ 2 (kernelMeasure μ q) →L[ℝ]
      Lp ℝ 2 (kernelMeasure μ (p + q - 2 * r)) :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (contraction μ r) (contraction_add_left hr) (contraction_smul_left hr)
      (contraction_add_right hr) (contraction_smul_right hr)) 1
    fun f g ↦ by simpa [one_mul] using norm_contraction_le hr f g

/-- The bundled contraction applied to `f` and `g` is `f ⊗ᵣ g`. -/
@[simp]
theorem contractionL_apply [SigmaFinite μ] {p q r : ℕ} (hr : r ≤ min p q)
    (f : Lp ℝ 2 (kernelMeasure μ p)) (g : Lp ℝ 2 (kernelMeasure μ q)) :
    contractionL μ hr f g = contraction μ r f g := (rfl)

/-- The bundled contraction has operator norm at most `1`. -/
theorem norm_contractionL_le [SigmaFinite μ] {p q r : ℕ} (hr : r ≤ min p q) :
    ‖contractionL μ hr‖ ≤ 1 :=
  LinearMap.mkContinuous₂_norm_le _ zero_le_one _

/-- The full contraction `f ⊗_p g` of two kernels of order `p` is the constant `⟪f, g⟫` on the
one-point space `T^0`. -/
theorem coeFn_contraction_eq_inner [SigmaFinite μ] {p : ℕ} (f g : Lp ℝ 2 (kernelMeasure μ p)) :
    contraction μ p f g =ᵐ[kernelMeasure μ (p + p - 2 * p)] fun _ ↦ ⟪f, g⟫_ℝ := by
  filter_upwards [coeFn_contraction (le_of_eq (min_self p).symm) f g] with x hx
  have hL : ∀ u, contractionArgLeft p p p x u = u := fun u ↦ by
    funext i
    simp [contractionArgLeft]
  have hR : ∀ u, contractionArgRight p p p x u = u := fun u ↦ by
    funext i
    simp [contractionArgRight]
  simp only [hx, hL, hR, L2.inner_def, RCLike.inner_apply, conj_trivial]
  exact integral_congr_ae (Filter.Eventually.of_forall fun u ↦ mul_comm _ _)

end TauCeti
