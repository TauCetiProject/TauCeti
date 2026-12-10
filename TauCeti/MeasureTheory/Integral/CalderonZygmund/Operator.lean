/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.CalderonZygmund.InnerProductSpace
public import TauCeti.MeasureTheory.Function.L2Space
public import TauCeti.MeasureTheory.Function.Lp.Operator.Integral.Adjoint
public import TauCeti.MeasureTheory.Function.BoundedMeanOscillation
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.MeasureTheory.Function.Lp.Exhaustion
import TauCeti.MeasureTheory.Function.Lp.Operator.Extension
import TauCeti.MeasureTheory.Integral.CalderonZygmund.BoundedMeanOscillation
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Calderón–Zygmund operators

A **Calderón–Zygmund operator** on a finite-dimensional real inner product space `V` of dimension
`n` is a bounded linear operator `T` on `L²(V)` which, away from the support of its argument, is
integration against a **standard kernel** `K`: `‖K x y‖ ≤ C / dist x y ^ n`, `K` is `δ`-Hölder in
each variable off the diagonal at the scale of `dist x y`, and `T f x = ∫ K x y f y dy` for almost
every `x` outside a compact set carrying `f` (`TauCeti.HasStandardKernel`). This file proves the
basic theorems about this class.

* **Adjoints.** The adjoint of an `L²` operator with an off-diagonal kernel `k` has the transposed
  kernel `(x, y) ↦ (k y x)†` (`ContinuousLinearMap.ae_adjoint_apply_eq_integral`, proved for any
  proper metric measure space and operator-valued kernels bounded away from the diagonal in
  `TauCeti.MeasureTheory.Function.Lp.Operator.Integral.Adjoint`). Hence the adjoint of a
  Calderón–Zygmund operator with kernel `K` is a Calderón–Zygmund operator with the kernel
  `(x, y) ↦ conj (K y x)` and the same constants (`TauCeti.HasStandardKernel.adjoint`).
* **The Calderón–Zygmund theorem.** A Calderón–Zygmund operator is of weak type `(1, 1)`
  (`TauCeti.HasStandardKernel.exists_mul_volume_lt_enorm_le`) and bounded in the `Lᵖ` norm for
  every `1 < p < ∞` (`TauCeti.HasStandardKernel.exists_eLpNorm_le`), with constants depending
  only on `p`, `C`, `δ`, a bound for `‖T‖` and the dimension of `V`
  (`TauCeti.exists_mul_volume_lt_enorm_le_of_hasStandardKernel`,
  `TauCeti.exists_eLpNorm_le_of_hasStandardKernel`). A standard kernel satisfies Hörmander's
  condition in each variable with a bound depending only on `C`, `δ` and `V`
  (`TauCeti.HasStandardKernel.setLIntegral_enorm_sub_le`,
  `TauCeti.HasStandardKernel.setLIntegral_enorm_sub_left_le`), so these are the real
  Calderón–Zygmund theorems under Hörmander's condition on `V`
  (`TauCeti.exists_mul_volume_lt_enorm_le_of_hormander`, `TauCeti.exists_eLpNorm_le_of_hormander`),
  whose hypotheses on the adjoint the adjoint theorem supplies.
* **The kernel off an open set.** If `f ∈ L²` vanishes on an open set `U`, then
  `T f x = ∫ K x y • f y dy` for almost every `x ∈ U`, the integral converging absolutely
  (`TauCeti.HasStandardKernel.ae_apply_eq_integral_of_isOpen`,
  `TauCeti.HasStandardKernel.integrable_smul_of_isOpen`): the definition asks this only when `f`
  also vanishes off a compact set, and the size estimate removes that condition.
* **The `L^∞` endpoint.** A Calderón–Zygmund operator maps bounded functions to functions of
  bounded mean oscillation, `‖T f‖_{BMO} ≤ 2 (5^{n/2} ‖T‖ + B) ‖f‖_∞` with `B` the bound of
  Hörmander's condition (`TauCeti.HasStandardKernel.bmoSeminorm_le`,
  `TauCeti.HasStandardKernel.memBMO`), by the general bound for kernels satisfying Hörmander's
  condition in the first variable
  (`ContinuousLinearMap.setLAverage_enorm_sub_setAverage_le_of_hormander`). The extension of `T`
  to every essentially bounded function, defined modulo constants, is in
  `TauCeti.MeasureTheory.Integral.CalderonZygmund.EssentiallyBounded`.
* **The Coifman–Rochberg–Weiss theorem.** For `b : V → ℝ` of bounded mean oscillation and
  `1 < p < ∞`, the commutator `[b, T] f = b T f - T (b f)` satisfies
  `‖[b, T] f‖_p ≤ A ‖b‖_{BMO} ‖f‖_p` (`TauCeti.HasStandardKernel.exists_eLpNorm_smul_sub_le`), and
  so extends uniquely to a bounded complex-linear operator on `Lᵖ(V, F)` of norm at most
  `A ‖b‖_{BMO}` (`TauCeti.HasStandardKernel.exists_continuousLinearMap_apply_ae_eq_smul_sub`). On
  a ball `B(x₀, r)` the commutator applied to functions carried by the ball is bounded by the VMO
  modulus of `b` at the scale `16 √n r`
  (`TauCeti.HasStandardKernel.exists_eLpNorm_restrict_ball_smul_sub_le_of_vmoModulus_le`), so it
  is small on small balls when `b` has vanishing mean oscillation. The constant `A` depends only
  on `p`, `C`, `δ`, a bound for `‖T‖` and the dimension of `V`
  (`TauCeti.exists_eLpNorm_smul_sub_le_of_hasStandardKernel`,
  `TauCeti.exists_continuousLinearMap_apply_ae_eq_smul_sub_of_hasStandardKernel`,
  `TauCeti.exists_eLpNorm_restrict_ball_smul_sub_le_of_hasStandardKernel_of_vmoModulus_le`).
  These follow from the commutator theorems on `V`
  (`TauCeti.exists_eLpNorm_smul_sub_le_of_norm_le_mul_rpow`).
* **Linear combinations.** If `T₁` and `T₂` have the standard kernels `K₁` and `K₂`, then
  `T₁ + T₂`, `T₁ - T₂`, `c • T₁` and `-T₁` have the kernels `K₁ + K₂`, `K₁ - K₂`, `c • K₁` and `-K₁`
  (`TauCeti.HasStandardKernel.add`, `TauCeti.HasStandardKernel.sub`,
  `TauCeti.HasStandardKernel.smul`, `TauCeti.HasStandardKernel.neg`), and the zero operator has
  the kernel `0` (`TauCeti.hasStandardKernel_zero`). Lowering the exponent keeps a standard kernel
  (`TauCeti.HasStandardKernel.mono_exponent`), so kernels with different exponents can be added.
  The class is not closed under composition with multiplication operators: on the real line,
  `f ↦ a · H f` for the Hilbert transform `H` has a standard kernel only for almost everywhere
  constant `a ∈ L^∞`
  (`TauCeti.exists_hasStandardKernel_multiplicationOperator_comp_rieszTransform_iff`).
* **Examples.** The identity has the kernel `0` (`TauCeti.hasStandardKernel_id`), and the Riesz
  transforms are Calderón–Zygmund operators (`TauCeti.hasStandardKernel_rieszTransform`). The
  multiples `M • id` of the identity have the kernel `0` and norm at most `M`, and multiply every
  norm by `M`, so the uniform constants of the Calderón–Zygmund theorem are at least the bound `M`
  for `‖T‖`, and at least `1` once the identity is admitted
  (`TauCeti.le_of_forall_eLpNorm_le_of_hasStandardKernel`,
  `TauCeti.le_of_forall_mul_volume_lt_enorm_le_of_hasStandardKernel`). A difference kernel
  `(x, y) ↦ k (x - y)` satisfies the smoothness estimate in both variables once `k` satisfies it
  in one (`TauCeti.norm_sub_add_norm_sub_le_of_norm_sub_le`).

The definition asks nothing of `K` on the diagonal, and no measurability: the smoothness estimate
makes `K` continuous off the diagonal (`TauCeti.HasStandardKernel.continuousOn_uncurry`), which is
all the measure theory needs. Boundedness on `L²` is part of the definition, since the kernel
estimates do not imply it: multiplication by `x` on `ℝ` has the kernel `0` off the diagonal and is
unbounded (`TauCeti.Examples.CoordinateMultiplication.not_exists_continuousLinearMap_ae_eq_smul`).

## References

* E. Stein, *Harmonic Analysis: Real-Variable Methods, Orthogonality, and Oscillatory Integrals*,
  Chapter I, §6, and Chapter VII, §3.
* L. Grafakos, *Classical Fourier Analysis*, Section 5.3 (standard kernels and the
  Calderón–Zygmund theorem, Theorem 5.3.3).
* L. Grafakos, *Modern Fourier Analysis*, Section 3.1 (the `L^∞ → BMO` bound).
* R. R. Coifman, R. Rochberg, G. Weiss, *Factorization theorems for Hardy spaces in several
  variables*, Ann. of Math. **103** (1976), 611–635 (the commutator theorem).
-/

public section

noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal InnerProductSpace ComplexConjugate Topology

namespace TauCeti

/-- **The smoothness estimate for a difference kernel.** If `k` satisfies the one-variable estimate
`‖k a - k b‖ ≤ c ‖a - b‖ ^ δ / ‖b‖ ^ e` whenever `2 ‖a - b‖ < ‖b‖`, then the kernel
`(x, y) ↦ k (x - y)` satisfies the smoothness estimate in both variables with the constant `2 c`,
as in the field `TauCeti.HasStandardKernel.norm_sub_add_norm_sub_le`. -/
theorem norm_sub_add_norm_sub_le_of_norm_sub_le {X E : Type*} [SeminormedAddCommGroup X]
    [SeminormedAddCommGroup E] {k : X → E} {c δ e : ℝ}
    (hk : ∀ a b, 2 * ‖a - b‖ < ‖b‖ → ‖k a - k b‖ ≤ c * ‖a - b‖ ^ δ / ‖b‖ ^ e) {x y y' : X}
    (hy : 2 * dist y y' < dist x y) :
    ‖k (x - y) - k (x - y')‖ + ‖k (y - x) - k (y' - x)‖ ≤
      2 * c * dist y y' ^ δ / dist x y ^ e := by
  have b₁ := hk (x - y') (x - y) (by rwa [sub_sub_sub_cancel_left, ← dist_eq_norm, ← dist_eq_norm])
  have b₂ := hk (y' - x) (y - x) (by
    rwa [sub_sub_sub_cancel_right, ← dist_eq_norm, ← dist_eq_norm, dist_comm y' y, dist_comm y x])
  rw [sub_sub_sub_cancel_left, norm_sub_rev (k _), ← dist_eq_norm y, ← dist_eq_norm x] at b₁
  rw [sub_sub_sub_cancel_right, norm_sub_rev (k _), ← dist_eq_norm y', ← dist_eq_norm y,
    dist_comm y' y, dist_comm y x] at b₂
  exact (add_le_add b₁ b₂).trans_eq (by ring)

variable {V F : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- **Calderón–Zygmund operators.** A bounded operator `T` on `L²(V, F)` **has the standard kernel**
`K` with constant `C` and exponent `δ > 0` when, writing `n` for the dimension of `V`,

* `K` satisfies the size estimate `‖K x y‖ ≤ C / dist x y ^ n` for `x ≠ y`;
* `K` satisfies the smoothness estimate in both variables,
  `‖K x y - K x y'‖ + ‖K y x - K y' x‖ ≤ C dist y y' ^ δ / dist x y ^ (n + δ)` whenever
  `2 dist y y' < dist x y`;
* `T` is given by `K` away from the support of its argument: if `f` vanishes outside a compact
  set `s`, then `T f x = ∫ K x y • f y dy` for almost every `x ∉ s`.

Such a `T` is a **Calderón–Zygmund operator**. Boundedness on `L²` is part of the data, since the
kernel estimates alone do not imply it: multiplication by `x` on `ℝ` has the kernel `0` off the
diagonal but is unbounded on `L²`. The kernel acts on `F`-valued functions by scalar
multiplication, as the Riesz transforms do. -/
structure HasStandardKernel (T : Lp F 2 (volume : Measure V) →L[ℂ] Lp F 2 (volume : Measure V))
    (K : V → V → ℂ) (C : ℝ≥0) (δ : ℝ) : Prop where
  /-- The smoothness exponent is positive. -/
  exponent_pos : 0 < δ
  /-- The size estimate. -/
  norm_le : ∀ x y, x ≠ y → ‖K x y‖ ≤ C / dist x y ^ Module.finrank ℝ V
  /-- The smoothness estimate in both variables. -/
  norm_sub_add_norm_sub_le : ∀ x y y', 2 * dist y y' < dist x y →
    ‖K x y - K x y'‖ + ‖K y x - K y' x‖ ≤
      C * dist y y' ^ δ / dist x y ^ (Module.finrank ℝ V + δ)
  /-- `T` is integration against `K` away from the support of its argument. -/
  ae_apply_eq_integral : ∀ (f : Lp F 2 (volume : Measure V)) (s : Set V), IsCompact s →
    (∀ᵐ x, x ∉ s → f x = 0) → ∀ᵐ x, x ∉ s → T f x = ∫ y, K x y • f y

namespace HasStandardKernel

variable {T : Lp F 2 (volume : Measure V) →L[ℂ] Lp F 2 (volume : Measure V)} {K : V → V → ℂ}
  {C : ℝ≥0} {δ : ℝ}

/-- The estimates of a standard kernel persist under a larger constant. -/
theorem mono (h : HasStandardKernel T K C δ) {C' : ℝ≥0} (hC : C ≤ C') :
    HasStandardKernel T K C' δ where
  exponent_pos := h.exponent_pos
  norm_le x y hxy := (h.norm_le x y hxy).trans (by gcongr)
  norm_sub_add_norm_sub_le x y y' hy := (h.norm_sub_add_norm_sub_le x y y' hy).trans (by gcongr)
  ae_apply_eq_integral := h.ae_apply_eq_integral

/-- A standard kernel is continuous off the diagonal. -/
theorem continuousOn_uncurry (h : HasStandardKernel T K C δ) :
    ContinuousOn (Function.uncurry K) {p : V × V | p.1 ≠ p.2} := by
  rintro ⟨x₀, y₀⟩ (hxy : x₀ ≠ y₀)
  refine ContinuousAt.continuousWithinAt ?_
  have hd : 0 < dist x₀ y₀ := dist_pos.2 hxy
  set n : ℝ := (Module.finrank ℝ V : ℝ)
  -- The two smoothness estimates bound the oscillation of `K` near `(x₀, y₀)` by `b`.
  set b : V × V → ℝ := fun p ↦ C * dist p.2 y₀ ^ δ / dist p.1 p.2 ^ (n + δ) +
    C * dist p.1 x₀ ^ δ / dist y₀ p.1 ^ (n + δ)
  have hδ := h.exponent_pos
  have hb : ContinuousAt b (x₀, y₀) := by
    have hpow : ∀ {f : V × V → ℝ}, Continuous f → (∀ p, 0 ≤ f p) → ∀ {e : ℝ}, 0 ≤ e →
        Continuous fun p ↦ f p ^ e := fun hf _ _ he ↦ hf.rpow_const fun _ ↦ Or.inr he
    refine ContinuousAt.add (ContinuousAt.div ?_ ?_ ?_) (ContinuousAt.div ?_ ?_ ?_)
    · exact (continuous_const.mul (hpow (continuous_snd.dist continuous_const)
        (fun _ ↦ dist_nonneg) hδ.le)).continuousAt
    · exact (hpow (continuous_fst.dist continuous_snd) (fun _ ↦ dist_nonneg)
        (by positivity)).continuousAt
    · exact (Real.rpow_pos_of_pos hd _).ne'
    · exact (continuous_const.mul (hpow (continuous_fst.dist continuous_const)
        (fun _ ↦ dist_nonneg) hδ.le)).continuousAt
    · exact (hpow (continuous_const.dist continuous_fst) (fun _ ↦ dist_nonneg)
        (by positivity)).continuousAt
    · exact (Real.rpow_pos_of_pos (dist_comm x₀ y₀ ▸ hd) _).ne'
  have hb0 : b (x₀, y₀) = 0 := by simp [b, Real.zero_rpow hδ.ne']
  have h₁ : ∀ᶠ p : V × V in 𝓝 (x₀, y₀), 2 * dist p.2 y₀ < dist p.1 p.2 :=
    ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simpa using hd)
  have h₂ : ∀ᶠ p : V × V in 𝓝 (x₀, y₀), 2 * dist p.1 x₀ < dist y₀ p.1 :=
    ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simpa [dist_comm] using hd)
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_ (hb0 ▸ hb.tendsto)
  filter_upwards [h₁, h₂] with ⟨x, y⟩ hp₁ hp₂
  calc ‖K x y - K x₀ y₀‖ ≤ ‖K x y - K x y₀‖ + ‖K x y₀ - K x₀ y₀‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ b (x, y) := add_le_add
        ((le_add_of_nonneg_right (norm_nonneg _)).trans (h.norm_sub_add_norm_sub_le x y y₀ hp₁))
        ((le_add_of_nonneg_left (norm_nonneg _)).trans (h.norm_sub_add_norm_sub_le y₀ x x₀ hp₂))

/-- For fixed `x`, the kernel `y ↦ K x y` is continuous on every set avoiding `x`. -/
theorem continuousOn_of_notMem (h : HasStandardKernel T K C δ) {x : V} {s : Set V} (hx : x ∉ s) :
    ContinuousOn (K x) s :=
  -- Membership of `(x, y)` in the off-diagonal `{p | p.1 ≠ p.2}` is `x ≠ y` by definition.
  h.continuousOn_uncurry.comp (Continuous.prodMk_right x).continuousOn
    fun y hy ↦ show x ≠ y from fun hxy ↦ hx (hxy ▸ hy)

/-! ### The kernel off an open set

The definition asks that `T f x = ∫ K x y • f y dy` only off a compact set carrying `f`. The size
estimate extends this to every `f ∈ L²` vanishing on an open set `U`, at almost every point of
`U`: off a ball about `x ∈ U` the kernel `y ↦ K x y` is square integrable, so the integral
converges, and cutting `f` off to large balls passes to the limit. This is the form in which
the kernel enters the `L^∞ → BMO` bound below. -/

/-- **The kernel integral converges off an open set.** If `f ∈ L²` vanishes almost everywhere on
an open set `U` and `x ∈ U`, then `y ↦ K x y • f y` is integrable. -/
theorem integrable_smul_of_isOpen (h : HasStandardKernel T K C δ)
    {f : Lp F 2 (volume : Measure V)} {U : Set V} (hU : IsOpen U) (hf : ∀ᵐ y, y ∈ U → f y = 0)
    {x : V} (hx : x ∈ U) :
    Integrable fun y ↦ K x y • f y := by
  -- In dimension zero `U` is the whole space, so the integrand vanishes almost everywhere.
  rcases subsingleton_or_nontrivial V with hV | hV
  · refine (integrable_zero V F volume).congr ?_
    filter_upwards [hf] with y hy
    rw [hy (Subsingleton.elim y x ▸ hx), smul_zero, Pi.zero_apply]
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU x hx
  set n : ℝ := (Module.finrank ℝ V : ℝ)
  have hn : 0 < n := Nat.cast_pos.2 Module.finrank_pos
  -- Off `B(x, ε / 2)`, `y ↦ dist y x ^ (-n)` is square integrable.
  set S : Set V := (closedBall x (ε / 2))ᶜ
  have hg : MemLp (fun y ↦ dist y x ^ (-n)) 2 (volume.restrict S) := by
    -- Translate the bound for `‖y‖ ^ (-n)` off `closedBall 0 (ε / 2)` by `x`.
    have h0 := (memLp_norm_rpow_compl_closedBall_iff (mu := (volume : Measure V)) (s := -n)
      (half_pos hε) two_ne_zero ENNReal.ofNat_ne_top).2 (by rw [ENNReal.toReal_ofNat]; linarith)
    have hS : (fun y ↦ y - x) ⁻¹' (closedBall (0 : V) (ε / 2))ᶜ = S := by
      ext y
      simp [S, dist_eq_norm]
    simpa only [hS, dist_eq_norm, Function.comp_def] using h0.comp_measurePreserving
      ((measurePreserving_sub_right volume x).restrict_preimage measurableSet_closedBall.compl)
  -- On `Uᶜ ⊆ S` the size estimate bounds the integrand by `C dist y x ^ (-n) ‖f y‖`.
  have hUc : MeasurableSet Uᶜ := hU.isClosed_compl.measurableSet
  have hUS : Uᶜ ⊆ S := fun y hy ↦ by
    have : ε ≤ dist y x := not_lt.1 fun h ↦ hy (hball (mem_ball.2 h))
    simp only [S, mem_compl_iff, mem_closedBall, not_le]
    linarith
  have hprod : IntegrableOn (fun y ↦ C * dist y x ^ (-n) * ‖f y‖) S :=
    (hg.const_mul (C : ℝ)).integrable_mul ((Lp.memLp f).restrict S).norm
  refine IntegrableOn.integrable_of_ae_notMem_eq_zero (s := Uᶜ) ?_ ?_
  · refine (hprod.mono_set hUS).mono' (((h.continuousOn_of_notMem
      (notMem_compl_iff.2 hx)).aestronglyMeasurable hUc).smul
        (Lp.aestronglyMeasurable f).restrict) ?_
    filter_upwards [ae_restrict_mem hUc] with y hy
    have hxy : x ≠ y := fun hxy ↦ hy (hxy ▸ hx)
    rw [norm_smul]
    gcongr
    rw [Real.rpow_neg dist_nonneg, Real.rpow_natCast, ← div_eq_mul_inv, dist_comm]
    exact h.norm_le x y hxy
  · filter_upwards [hf] with y hy hyU
    rw [hy (not_not.1 hyU), smul_zero]

/-- **The kernel represents `T` off an open set.** If `f ∈ L²` vanishes almost everywhere on an
open set `U`, then `T f x = ∫ K x y • f y dy` for almost every `x ∈ U`, the integral converging
by `TauCeti.HasStandardKernel.integrable_smul_of_isOpen`. The definition of a standard kernel asks
this only when `f` also vanishes off a compact set. -/
theorem ae_apply_eq_integral_of_isOpen (h : HasStandardKernel T K C δ)
    (f : Lp F 2 (volume : Measure V)) {U : Set V} (hU : IsOpen U)
    (hf : ∀ᵐ y, y ∈ U → f y = 0) :
    ∀ᵐ x, x ∈ U → T f x = ∫ y, K x y • f y := by
  -- The cut-offs `f k = 1_{B(0, k)} f` vanish off the compact sets `B(0, k) \ U`.
  set f' : ℕ → Lp F 2 (volume : Measure V) := fun k ↦
    ((Lp.memLp f).indicator
      (measurableSet_closedBall (x := (0 : V)) (ε := k)).nullMeasurableSet).toLp _
  have hf' (k : ℕ) : ⇑(f' k) =ᵐ[volume] (closedBall (0 : V) k).indicator f :=
    MemLp.coeFn_toLp _
  have hrep (k : ℕ) : ∀ᵐ x, x ∈ U → T (f' k) x = ∫ y in closedBall (0 : V) k, K x y • f y := by
    have hs : ∀ᵐ y, y ∉ closedBall (0 : V) k \ U → f' k y = 0 := by
      filter_upwards [hf' k, hf] with y hy hyU hys
      rw [hy]
      by_cases hk : y ∈ closedBall (0 : V) k
      · rw [indicator_of_mem hk, hyU (not_not.1 fun hyU' ↦ hys ⟨hk, hyU'⟩)]
      · rw [indicator_of_notMem hk]
    filter_upwards [h.ae_apply_eq_integral (f' k) _ ((isCompact_closedBall 0 _).diff hU) hs]
      with x hx hxU
    rw [hx fun hx' ↦ hx'.2 hxU, ← integral_indicator measurableSet_closedBall]
    refine integral_congr_ae ?_
    filter_upwards [hf' k] with y hy
    by_cases hk : y ∈ closedBall (0 : V) k <;> simp [hy, hk]
  -- `f' k → f` in `L²`, so along a subsequence `T (f' k) → T f` almost everywhere.
  have hlim : Tendsto f' atTop (𝓝 f) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    refine (tendsto_eLpNorm_indicator_closedBall_sub ENNReal.ofNat_ne_top (Lp.memLp f) 0).congr
      fun k ↦ (eLpNorm_congr_ae ((hf' k).sub EventuallyEq.rfl)).symm
  obtain ⟨φ, hφ, hφlim⟩ :=
    (tendstoInMeasure_of_tendsto_Lp ((T.continuous.tendsto f).comp hlim)).exists_seq_tendsto_ae
  filter_upwards [ae_all_iff.2 hrep, hφlim] with x hx hxφ hxU
  -- The truncated integrals converge to the full one by monotone convergence of the sets.
  have hmono := tendsto_setIntegral_of_monotone (μ := volume)
    (fun k : ℕ ↦ measurableSet_closedBall (x := (0 : V)) (ε := k))
    (fun i j hij ↦ closedBall_subset_closedBall (Nat.cast_le.2 hij))
    (h.integrable_smul_of_isOpen hU hf hxU).integrableOn
  rw [iUnion_closedBall_nat, setIntegral_univ] at hmono
  exact tendsto_nhds_unique hxφ
    ((hmono.comp hφ.tendsto_atTop).congr fun i ↦ (hx (φ i) hxU).symm)

/-! ### Linear combinations

The Calderón–Zygmund operators on `L²(V, F)` form a complex vector space, and their standard
kernels combine in the same way: `T₁ + T₂` has the kernel `K₁ + K₂` and `c • T` the kernel `c • K`.
Two kernels with different exponents are combined after lowering the larger exponent, which only
weakens the smoothness estimate. -/

/-- The estimates of a standard kernel persist under a smaller positive exponent: the smoothness
estimate is only asked where `dist y y' / dist x y < 1 / 2`. -/
theorem mono_exponent (h : HasStandardKernel T K C δ) {δ' : ℝ} (hδ' : 0 < δ') (hδ : δ' ≤ δ) :
    HasStandardKernel T K C δ' where
  exponent_pos := hδ'
  norm_le := h.norm_le
  norm_sub_add_norm_sub_le x y y' hy := by
    refine (h.norm_sub_add_norm_sub_le x y y' hy).trans ?_
    have hd : 0 < dist x y := (mul_nonneg zero_le_two dist_nonneg).trans_lt hy
    -- Both sides are `C (dist y y' / dist x y) ^ e / dist x y ^ n`, and the ratio is below `1`.
    have key (e : ℝ) : C * dist y y' ^ e / dist x y ^ (Module.finrank ℝ V + e) =
        C * (dist y y' / dist x y) ^ e / dist x y ^ (Module.finrank ℝ V : ℝ) := by
      have := (Real.rpow_pos_of_pos hd e).ne'
      rw [Real.rpow_add hd, Real.div_rpow dist_nonneg hd.le]
      field_simp
    rw [key, key]
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ C.property) (by positivity)
    exact Real.rpow_le_rpow_of_exponent_ge' (div_nonneg dist_nonneg hd.le)
      ((div_le_one hd).2 (by linarith [dist_nonneg (x := y) (y := y')])) hδ'.le hδ
  ae_apply_eq_integral := h.ae_apply_eq_integral

/-- **Sums of Calderón–Zygmund operators.** If `T₁` and `T₂` have the standard kernels `K₁` and
`K₂` with the same exponent, then `T₁ + T₂` has the standard kernel `K₁ + K₂`, with the sum of the
constants. -/
theorem add {T₁ T₂ : Lp F 2 (volume : Measure V) →L[ℂ] Lp F 2 (volume : Measure V)}
    {K₁ K₂ : V → V → ℂ} {C₁ C₂ : ℝ≥0} (h₁ : HasStandardKernel T₁ K₁ C₁ δ)
    (h₂ : HasStandardKernel T₂ K₂ C₂ δ) : HasStandardKernel (T₁ + T₂) (K₁ + K₂) (C₁ + C₂) δ where
  exponent_pos := h₁.exponent_pos
  norm_le x y hxy := by
    rw [Pi.add_apply, Pi.add_apply, NNReal.coe_add, add_div]
    exact (norm_add_le _ _).trans (add_le_add (h₁.norm_le x y hxy) (h₂.norm_le x y hxy))
  norm_sub_add_norm_sub_le x y y' hy := by
    simp only [Pi.add_apply, add_sub_add_comm, NNReal.coe_add, add_mul, add_div]
    linarith [norm_add_le (K₁ x y - K₁ x y') (K₂ x y - K₂ x y'),
      norm_add_le (K₁ y x - K₁ y' x) (K₂ y x - K₂ y' x), h₁.norm_sub_add_norm_sub_le x y y' hy,
      h₂.norm_sub_add_norm_sub_le x y y' hy]
  ae_apply_eq_integral f s hs hf := by
    have hU : IsOpen sᶜ := hs.isClosed.isOpen_compl
    have hf' : ∀ᵐ y, y ∈ sᶜ → f y = 0 := by simpa only [mem_compl_iff] using hf
    filter_upwards [h₁.ae_apply_eq_integral f s hs hf, h₂.ae_apply_eq_integral f s hs hf,
      Lp.coeFn_add (T₁ f) (T₂ f)] with x h₁x h₂x hadd hxs
    rw [add_apply, hadd, Pi.add_apply, h₁x hxs, h₂x hxs,
      ← integral_add (h₁.integrable_smul_of_isOpen hU hf' (mem_compl hxs))
        (h₂.integrable_smul_of_isOpen hU hf' (mem_compl hxs))]
    simp only [Pi.add_apply, add_smul]

/-- **Scalar multiples of Calderón–Zygmund operators.** If `T` has the standard kernel `K`, then
`c • T` has the standard kernel `c • K`, with the constant multiplied by `‖c‖`. -/
theorem smul (h : HasStandardKernel T K C δ) (c : ℂ) :
    HasStandardKernel (c • T) (c • K) (‖c‖₊ * C) δ where
  exponent_pos := h.exponent_pos
  norm_le x y hxy := by
    rw [Pi.smul_apply, Pi.smul_apply, norm_smul, NNReal.coe_mul, coe_nnNorm, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (h.norm_le x y hxy) (norm_nonneg c)
  norm_sub_add_norm_sub_le x y y' hy := by
    simp only [Pi.smul_apply, ← smul_sub, norm_smul, ← mul_add, NNReal.coe_mul, coe_nnNorm,
      mul_assoc, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left
      (by simpa only [mul_div_assoc] using h.norm_sub_add_norm_sub_le x y y' hy) (norm_nonneg c)
  ae_apply_eq_integral f s hs hf := by
    filter_upwards [h.ae_apply_eq_integral f s hs hf, Lp.coeFn_smul c (T f)] with x hx hsmul hxs
    rw [smul_apply, hsmul, Pi.smul_apply, hx hxs, ← integral_smul]
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul]

/-- **Negatives of Calderón–Zygmund operators.** If `T` has the standard kernel `K`, then `-T` has
the standard kernel `-K`, with the same constants. -/
theorem neg (h : HasStandardKernel T K C δ) : HasStandardKernel (-T) (-K) C δ := by
  have h' := h.smul (-1)
  rwa [neg_one_smul ℂ T, neg_one_smul ℂ K, nnNorm_neg, nnNorm_one, one_mul] at h'

/-- **Differences of Calderón–Zygmund operators.** If `T₁` and `T₂` have the standard kernels `K₁`
and `K₂` with the same exponent, then `T₁ - T₂` has the standard kernel `K₁ - K₂`, with the sum of
the constants. -/
theorem sub {T₁ T₂ : Lp F 2 (volume : Measure V) →L[ℂ] Lp F 2 (volume : Measure V)}
    {K₁ K₂ : V → V → ℂ} {C₁ C₂ : ℝ≥0} (h₁ : HasStandardKernel T₁ K₁ C₁ δ)
    (h₂ : HasStandardKernel T₂ K₂ C₂ δ) : HasStandardKernel (T₁ - T₂) (K₁ - K₂) (C₁ + C₂) δ := by
  simpa only [sub_eq_add_neg] using h₁.add h₂.neg

/-! ### The kernel modified on the diagonal

The estimates say nothing about `K` on the diagonal, where it need not even be measurable. The
real Calderón–Zygmund theorems and the kernel of the adjoint take a strongly measurable
operator-valued kernel, so they are applied to `K` set to `0` on the diagonal, which is continuous
off the diagonal. The change is invisible in the integrals `∫ K x y • f y dy` for `x` outside the
set carrying `f`. -/

open scoped Classical in
/-- The kernel `K` set to `0` on the diagonal. -/
private def offDiag (K : V → V → ℂ) (x y : V) : ℂ := if x = y then 0 else K x y

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] in
private theorem offDiag_of_ne {x y : V} (hxy : x ≠ y) : offDiag K x y = K x y := by
  simp [offDiag, hxy]

private theorem stronglyMeasurable_offDiag (h : HasStandardKernel T K C δ) :
    StronglyMeasurable (Function.uncurry (offDiag K)) := by
  classical
  have : Function.uncurry (offDiag K) =
      {p : V × V | p.1 ≠ p.2}.piecewise (Function.uncurry K) 0 := by
    ext ⟨x, y⟩
    by_cases hxy : x = y <;> simp [offDiag, hxy, Set.piecewise]
  rw [this]
  exact (h.continuousOn_uncurry.measurable_piecewise continuousOn_const
    (isOpen_ne_fun continuous_fst continuous_snd).measurableSet).stronglyMeasurable

/-- Changing a kernel on the diagonal does not change its integrals at points outside the set
carrying the integrand. -/
private theorem integral_offDiag_smul (K : V → V → ℂ) {f : V → F} {s : Set V}
    (hf : ∀ᵐ y, y ∉ s → f y = 0) {x : V} (hx : x ∉ s) :
    ∫ y, offDiag K x y • f y = ∫ y, K x y • f y := by
  refine integral_congr_ae ?_
  filter_upwards [hf] with y hy
  by_cases hxy : x = y
  · subst hxy
    simp [hy hx]
  · rw [offDiag_of_ne hxy]

private theorem norm_offDiag_le (h : HasStandardKernel T K C δ) {x y : V} (hxy : x ≠ y) :
    ‖offDiag K x y‖ ≤ C * dist x y ^ (-(Module.finrank ℝ V : ℝ)) := by
  rw [offDiag_of_ne hxy, Real.rpow_neg dist_nonneg, Real.rpow_natCast, ← div_eq_mul_inv]
  exact h.norm_le x y hxy

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- Changing a kernel on the diagonal does not change its differences on the set where Hörmander's
condition integrates. -/
private theorem offDiag_sub_offDiag {x y y' : V} (hy : 2 * dist y y' < dist x y') :
    offDiag K x y - offDiag K x y' = K x y - K x y' := by
  have hxy' : x ≠ y' := dist_pos.1 ((mul_nonneg zero_le_two dist_nonneg).trans_lt hy)
  have hxy : x ≠ y := by
    rintro rfl
    linarith [dist_nonneg (x := x) (y := y')]
  rw [offDiag_of_ne hxy, offDiag_of_ne hxy']

/-- The smoothness estimate in the second variable, in the form taken by Hörmander's condition. -/
private theorem norm_sub_le_mul_rpow (h : HasStandardKernel T K C δ) {x y y' : V}
    (hy : 2 * dist y y' < dist x y') :
    ‖K x y - K x y'‖ ≤ C * (dist y y' ^ δ * dist x y' ^ (-(Module.finrank ℝ V + δ))) := by
  rw [norm_sub_rev, Real.rpow_neg dist_nonneg, ← mul_assoc, ← div_eq_mul_inv, dist_comm y y']
  exact (le_add_of_nonneg_right (norm_nonneg _)).trans
    (h.norm_sub_add_norm_sub_le x y' y (by rwa [dist_comm y' y]))

/-- **Hörmander's condition.** A standard kernel satisfies Hörmander's integral condition, with a
bound depending only on `C`, `δ` and `V`. -/
theorem setLIntegral_enorm_sub_le (h : HasStandardKernel T K C δ) (y y' : V) :
    ∫⁻ x in {x | 2 * dist y y' < dist x y'}, ‖K x y - K x y'‖ₑ ≤
      C * volume (ball (0 : V) 1) *
        ENNReal.ofReal (2 ^ (Module.finrank ℝ V : ℝ) / (2 ^ δ - 1)) :=
  setLIntegral_enorm_sub_le_of_norm_sub_le_mul_rpow
    (fun r hr ↦ by rw [Measure.addHaar_closedBall _ _ hr.le, Real.rpow_natCast, mul_comm])
    h.exponent_pos fun _ hx ↦ h.norm_sub_le_mul_rpow hx

/-- **Hörmander's condition in the first variable.** A standard kernel satisfies Hörmander's
integral condition in its first variable, `∫_{dist y x' > 2 dist x x'} ‖K x y - K x' y‖ dy ≤ B`,
with the bound `B` of `TauCeti.HasStandardKernel.setLIntegral_enorm_sub_le`. -/
theorem setLIntegral_enorm_sub_left_le (h : HasStandardKernel T K C δ) (x x' : V) :
    ∫⁻ y in {y | 2 * dist x x' < dist y x'}, ‖K x y - K x' y‖ₑ ≤
      C * volume (ball (0 : V) 1) *
        ENNReal.ofReal (2 ^ (Module.finrank ℝ V : ℝ) / (2 ^ δ - 1)) :=
  setLIntegral_enorm_sub_le_of_norm_sub_le_mul_rpow (K := fun y x ↦ K x y)
    (fun r hr ↦ by rw [Measure.addHaar_closedBall _ _ hr.le, Real.rpow_natCast, mul_comm])
    h.exponent_pos fun y hy ↦ by
      rw [norm_sub_rev, Real.rpow_neg dist_nonneg, ← mul_assoc, ← div_eq_mul_inv, dist_comm x x']
      exact (le_add_of_nonneg_left (norm_nonneg _)).trans
        (h.norm_sub_add_norm_sub_le y x' x (by rwa [dist_comm x' x]))

variable (V C δ) in
/-- The bound in Hörmander's condition (`TauCeti.HasStandardKernel.setLIntegral_enorm_sub_le`) is
finite. -/
theorem coe_mul_volume_ball_mul_ofReal_ne_top :
    C * volume (ball (0 : V) 1) *
      ENNReal.ofReal (2 ^ (Module.finrank ℝ V : ℝ) / (2 ^ δ - 1)) ≠ ∞ :=
  ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top measure_ball_lt_top.ne)
    ENNReal.ofReal_ne_top

section OpKernel

variable {𝕜 : Type*} [RCLike 𝕜] [NormedAlgebra 𝕜 ℂ] [NormedSpace 𝕜 F] [IsScalarTower 𝕜 ℂ F]

variable (F 𝕜) in
/-- The kernel as a `𝕜`-linear operator-valued kernel `v ↦ K x y • v`, set to `0` on the
diagonal. For `𝕜 = ℝ` it is in the form taken by the real Calderón–Zygmund theorems, and for
`𝕜 = ℂ` in the form taken by `ContinuousLinearMap.ae_adjoint_apply_eq_integral`. -/
private def opKernel (K : V → V → ℂ) (x y : V) : F →L[𝕜] F :=
  ContinuousLinearMap.lsmul 𝕜 ℂ (offDiag K x y)

private theorem stronglyMeasurable_opKernel (h : HasStandardKernel T K C δ) :
    StronglyMeasurable (Function.uncurry (opKernel F 𝕜 K)) :=
  (ContinuousLinearMap.lsmul 𝕜 ℂ).continuous.comp_stronglyMeasurable
    h.stronglyMeasurable_offDiag

private theorem norm_opKernel_le (h : HasStandardKernel T K C δ) (x y : V) (hxy : x ≠ y) :
    ‖opKernel F 𝕜 K x y‖ ≤ C * dist x y ^ (-(Module.finrank ℝ V : ℝ)) :=
  (ContinuousLinearMap.opNorm_lsmul_apply_le _).trans (h.norm_offDiag_le hxy)

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
private theorem norm_opKernel_sub_le {x y y' : V} (hy : 2 * dist y y' < dist x y') :
    ‖opKernel F 𝕜 K x y - opKernel F 𝕜 K x y'‖ ≤ ‖K x y - K x y'‖ := by
  rw [opKernel, opKernel, ← map_sub, offDiag_sub_offDiag hy]
  exact ContinuousLinearMap.opNorm_lsmul_apply_le _

/-- Hörmander's condition (`TauCeti.HasStandardKernel.setLIntegral_enorm_sub_le`) for the
operator-valued kernel. -/
private theorem setLIntegral_enorm_opKernel_sub_le (h : HasStandardKernel T K C δ) (y y' : V) :
    ∫⁻ x in {x | 2 * dist y y' < dist x y'}, ‖opKernel F 𝕜 K x y - opKernel F 𝕜 K x y'‖ₑ ≤
      C * volume (ball (0 : V) 1) *
        ENNReal.ofReal (2 ^ (Module.finrank ℝ V : ℝ) / (2 ^ δ - 1)) :=
  (setLIntegral_mono' (measurableSet_lt measurable_const (by fun_prop))
    fun _ hx ↦ eNorm_le_iff_norm_le.2 (norm_opKernel_sub_le hx)).trans
    (h.setLIntegral_enorm_sub_le y y')

private theorem ae_apply_eq_integral_opKernel (h : HasStandardKernel T K C δ)
    (f : Lp F 2 (volume : Measure V)) (s : Set V) (hs : IsCompact s)
    (hf : ∀ᵐ x, x ∉ s → f x = 0) :
    ∀ᵐ x, x ∉ s → T f x = ∫ z, opKernel F 𝕜 K x z (f z) := by
  filter_upwards [h.ae_apply_eq_integral f s hs hf] with x hx hxs
  rw [hx hxs, ← integral_offDiag_smul K hf hxs]
  simp [opKernel]

/-- `ae_apply_eq_integral_opKernel` for the realification `T.restrictScalars ℝ`, the operator
taken by the real Calderón–Zygmund theorems. -/
private theorem ae_restrictScalars_apply_eq_integral_opKernel (h : HasStandardKernel T K C δ)
    (f : Lp F 2 (volume : Measure V)) (s : Set V) (hs : IsCompact s)
    (hf : ∀ᵐ x, x ∉ s → f x = 0) :
    ∀ᵐ x, x ∉ s → T.restrictScalars ℝ f x = ∫ z, opKernel F ℝ K x z (f z) := by
  simpa only [ContinuousLinearMap.coe_restrictScalars'] using
    h.ae_apply_eq_integral_opKernel f s hs hf

end OpKernel


/-! ### Adjoints and the Calderón–Zygmund bounds -/

variable [CompleteSpace F]

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] in
/-- The adjoint of the operator kernel is the operator kernel of the conjugate transposed kernel
`(x, y) ↦ conj (K y x)`. -/
private theorem adjoint_opKernel (x y : V) :
    ContinuousLinearMap.adjoint (opKernel F ℂ K x y) =
      opKernel F ℂ (fun x y ↦ conj (K y x)) y x := by
  ext v
  by_cases hxy : x = y
  · simp [opKernel, offDiag, hxy]
  · have hid : ContinuousLinearMap.lsmul ℂ ℂ (K x y) = K x y • ContinuousLinearMap.id ℂ F := by
      ext; simp
    simp [opKernel, offDiag_of_ne hxy, offDiag_of_ne (Ne.symm hxy), hid, map_smulₛₗ,
      ContinuousLinearMap.adjoint_id]

/-- **Calderón–Zygmund operators are closed under adjoints.** The adjoint of a Calderón–Zygmund
operator with kernel `K` is a Calderón–Zygmund operator with the conjugate transposed kernel
`(x, y) ↦ conj (K y x)`, with the same constants. -/
theorem adjoint (h : HasStandardKernel T K C δ) :
    HasStandardKernel (ContinuousLinearMap.adjoint T) (fun x y ↦ conj (K y x)) C δ where
  exponent_pos := h.exponent_pos
  norm_le x y hxy := by simpa [dist_comm] using h.norm_le y x hxy.symm
  norm_sub_add_norm_sub_le x y y' hy := by
    simpa only [← map_sub, RCLike.norm_conj, add_comm] using h.norm_sub_add_norm_sub_le x y y' hy
  ae_apply_eq_integral g s hs hg := by
    have hk : ∀ r > 0, ∃ M, ∀ x y, r ≤ dist x y → ‖opKernel F ℂ K x y‖ ≤ M := fun r hr ↦
      ⟨C * r ^ (-(Module.finrank ℝ V : ℝ)), fun x y hxy ↦
        (h.norm_opKernel_le x y (dist_pos.1 (hr.trans_le hxy))).trans
          (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos hr hxy (neg_nonpos.2 (Nat.cast_nonneg _))) C.property)⟩
    filter_upwards [ContinuousLinearMap.ae_adjoint_apply_eq_integral T
      h.stronglyMeasurable_opKernel hk h.ae_apply_eq_integral_opKernel g hs hg] with x hx hxs
    simp_rw [hx hxs, adjoint_opKernel]
    rw [← integral_offDiag_smul (fun x y ↦ conj (K y x)) hg hxs]
    simp [opKernel]

/-- **Calderón–Zygmund operators are of weak type `(1, 1)`, uniformly.** Given `C`, `δ` and `M`,
there is a constant `A` with `t · |{x | ‖T f x‖ > t}| ≤ A ‖f‖₁` for every `f ∈ L²` and every `t`,
whenever `T` is a Calderón–Zygmund operator with constant `C`, exponent `δ` and `‖T‖ ≤ M`. So `A`
depends only on `C`, `δ`, `M` and the dimension of `V`, and the bound holds uniformly over families
of operators. -/
theorem _root_.TauCeti.exists_mul_volume_lt_enorm_le_of_hasStandardKernel (C : ℝ≥0) (δ M : ℝ) :
    ∃ A : ℝ≥0, ∀ (T : Lp F 2 (volume : Measure V) →L[ℂ] Lp F 2 (volume : Measure V))
      (K : V → V → ℂ), ‖T‖ ≤ M → HasStandardKernel T K C δ →
      ∀ (f : Lp F 2 (volume : Measure V)) (t : ℝ≥0∞),
        t * volume {x | t < ‖T f x‖ₑ} ≤ A * eLpNorm f 1 volume := by
  have hB := coe_mul_volume_ball_mul_ofReal_ne_top V C δ
  obtain ⟨A, hA⟩ := exists_mul_volume_lt_enorm_le_of_hormander (V := V) (E := F) (F := F)
    (M := .ofReal M) ENNReal.ofReal_ne_top hB
  refine ⟨A, fun T K hT h f t ↦ ?_⟩
  rw [eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable f)]
  simpa only [ContinuousLinearMap.coe_restrictScalars'] using
    hA (T.restrictScalars ℝ) (opKernel F ℝ K)
      (by
        rw [← ofReal_norm, ContinuousLinearMap.norm_restrictScalars]
        exact ENNReal.ofReal_le_ofReal hT)
      h.stronglyMeasurable_opKernel h.setLIntegral_enorm_opKernel_sub_le
      h.ae_restrictScalars_apply_eq_integral_opKernel f t

/-- **Calderón–Zygmund operators are of weak type `(1, 1)`**: there is a constant `A` with
`t · |{x | ‖T f x‖ > t}| ≤ A ‖f‖₁` for every `f ∈ L²` and every `t`. A Calderón–Zygmund operator
need not be bounded on `L¹`, and this is the substitute at the endpoint. The constant depends only
on `C`, `δ`, `‖T‖` and the dimension of `V`
(`TauCeti.exists_mul_volume_lt_enorm_le_of_hasStandardKernel`). -/
theorem exists_mul_volume_lt_enorm_le (h : HasStandardKernel T K C δ) :
    ∃ A : ℝ≥0, ∀ (f : Lp F 2 (volume : Measure V)) (t : ℝ≥0∞),
      t * volume {x | t < ‖T f x‖ₑ} ≤ A * eLpNorm f 1 volume :=
  let ⟨A, hA⟩ := exists_mul_volume_lt_enorm_le_of_hasStandardKernel (V := V) (F := F) C δ ‖T‖
  ⟨A, hA T K le_rfl h⟩

/-- **Calderón–Zygmund operators are bounded on `Lᵖ`, uniformly**, for `1 < p < ∞`. Given `C`, `δ`
and `M`, there is a constant `A` with `‖T f‖_p ≤ A ‖f‖_p` for every `f ∈ L²`, whenever `T` is a
Calderón–Zygmund operator with constant `C`, exponent `δ` and `‖T‖ ≤ M`. So `A` depends only on
`p`, `C`, `δ`, `M` and the dimension of `V`, and the bound holds uniformly over families of
operators. The adjoint of `T` is a Calderón–Zygmund operator with the same constants
(`TauCeti.HasStandardKernel.adjoint`), which gives the range `p > 2` by duality. -/
theorem _root_.TauCeti.exists_eLpNorm_le_of_hasStandardKernel (C : ℝ≥0) (δ M : ℝ) {p : ℝ≥0∞}
    (hp : 1 < p) (hp_top : p ≠ ∞) :
    ∃ A : ℝ≥0, ∀ (T : Lp F 2 (volume : Measure V) →L[ℂ] Lp F 2 (volume : Measure V))
      (K : V → V → ℂ), ‖T‖ ≤ M → HasStandardKernel T K C δ →
      ∀ f : Lp F 2 (volume : Measure V), eLpNorm (T f) p volume ≤ A * eLpNorm f p volume := by
  -- The Calderón–Zygmund theorem is stated for real Hilbert spaces.
  let : InnerProductSpace ℝ F := InnerProductSpace.complexToReal
  have hB := coe_mul_volume_ball_mul_ofReal_ne_top V C δ
  obtain ⟨A, hA⟩ := exists_eLpNorm_le_of_hormander (V := V) (H := F) (K := F)
    (M := .ofReal M) ENNReal.ofReal_ne_top hB hB hp hp_top
  refine ⟨A, fun T K hT h f ↦ ?_⟩
  have h' := h.adjoint
  simpa only [ContinuousLinearMap.coe_restrictScalars'] using
    hA (T.restrictScalars ℝ) (opKernel F ℝ K) (opKernel F ℝ fun x y ↦ conj (K y x))
      (by
        rw [← ofReal_norm, ContinuousLinearMap.norm_restrictScalars]
        exact ENNReal.ofReal_le_ofReal hT)
      h.stronglyMeasurable_opKernel h'.stronglyMeasurable_opKernel
      h.setLIntegral_enorm_opKernel_sub_le h'.setLIntegral_enorm_opKernel_sub_le
      h.ae_restrictScalars_apply_eq_integral_opKernel
      (fun f s hs hf ↦ by
        rw [L2.adjoint_restrictScalars]
        exact h'.ae_restrictScalars_apply_eq_integral_opKernel f s hs hf) f

/-- **Calderón–Zygmund operators are bounded on `Lᵖ`** for `1 < p < ∞`: there is a constant `A`
with `‖T f‖_p ≤ A ‖f‖_p` for every `f ∈ L²`. The constant depends only on `p`, `C`, `δ`, `‖T‖` and
the dimension of `V` (`TauCeti.exists_eLpNorm_le_of_hasStandardKernel`). -/
theorem exists_eLpNorm_le (h : HasStandardKernel T K C δ) {p : ℝ≥0∞} (hp : 1 < p)
    (hp_top : p ≠ ∞) :
    ∃ A : ℝ≥0, ∀ f : Lp F 2 (volume : Measure V),
      eLpNorm (T f) p volume ≤ A * eLpNorm f p volume :=
  let ⟨A, hA⟩ := exists_eLpNorm_le_of_hasStandardKernel (V := V) (F := F) C δ ‖T‖ hp hp_top
  ⟨A, hA T K le_rfl h⟩

/-! ### Bounded functions go to functions of bounded mean oscillation

A Calderón–Zygmund operator is not bounded on `L^∞`; the substitute at this endpoint is that it
maps bounded functions to functions of bounded mean oscillation. This is the general bound
`ContinuousLinearMap.setLAverage_enorm_sub_setAverage_le_of_hormander`: Hörmander's condition in
the first variable is the smoothness estimate of `K` in its first variable, which is that of the
conjugate transposed kernel of the adjoint in its second
(`TauCeti.HasStandardKernel.setLIntegral_enorm_sub_le` applied to
`TauCeti.HasStandardKernel.adjoint`), and the kernel represents `T` on every ball on which the
argument vanishes (`TauCeti.HasStandardKernel.ae_apply_eq_integral_of_isOpen`). -/

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [CompleteSpace F] in
/-- The first-variable counterpart of `norm_opKernel_sub_le`. -/
private theorem norm_opKernel_sub_left_le {x x' y : V} (hy : 2 * dist x x' < dist y x') :
    ‖opKernel F ℝ K x y - opKernel F ℝ K x' y‖ ≤ ‖K x y - K x' y‖ := by
  have hd := dist_nonneg (x := x) (y := x')
  have hx'y : x' ≠ y := by
    rintro rfl
    rw [dist_self] at hy
    linarith
  have hxy : x ≠ y := by
    rintro rfl
    linarith
  rw [opKernel, opKernel, ← map_sub, offDiag_of_ne hxy, offDiag_of_ne hx'y]
  exact ContinuousLinearMap.opNorm_lsmul_apply_le _

omit [CompleteSpace F] in
/-- **Hörmander's condition in the first variable** for the operator-valued kernel, with the bound
of `TauCeti.HasStandardKernel.setLIntegral_enorm_sub_le`. -/
private theorem setLIntegral_enorm_opKernel_sub_left_le (h : HasStandardKernel T K C δ)
    (x x' : V) :
    ∫⁻ y in {y | 2 * dist x x' < dist y x'}, ‖opKernel F ℝ K x y - opKernel F ℝ K x' y‖ₑ ≤
      C * volume (ball (0 : V) 1) *
        ENNReal.ofReal (2 ^ (Module.finrank ℝ V : ℝ) / (2 ^ δ - 1)) :=
  (setLIntegral_mono' (measurableSet_lt measurable_const (by fun_prop))
    fun y hy ↦ eNorm_le_iff_norm_le.2 (norm_opKernel_sub_left_le hy)).trans
    (h.setLIntegral_enorm_sub_left_le x x')

omit [CompleteSpace F] in
/-- `TauCeti.HasStandardKernel.ae_apply_eq_integral_of_isOpen` for the realification
`T.restrictScalars ℝ` and the operator-valued kernel. -/
private theorem ae_restrictScalars_apply_eq_integral_opKernel_of_isOpen
    (h : HasStandardKernel T K C δ) (f : Lp F 2 (volume : Measure V)) {U : Set V}
    (hU : IsOpen U) (hf : ∀ᵐ y, y ∈ U → f y = 0) :
    ∀ᵐ x, x ∈ U → T.restrictScalars ℝ f x = ∫ z, opKernel F ℝ K x z (f z) := by
  have hf' : ∀ᵐ y, y ∉ Uᶜ → f y = 0 := by
    filter_upwards [hf] with y hy hyU using hy (notMem_compl_iff.1 hyU)
  filter_upwards [h.ae_apply_eq_integral_of_isOpen f hU hf] with x hx hxU
  rw [ContinuousLinearMap.coe_restrictScalars', hx hxU,
    ← integral_offDiag_smul K hf' (notMem_compl_iff.2 hxU)]
  simp [opKernel]

/-- **Calderón–Zygmund operators map `L^∞` to BMO**, on each closed ball. If `T` has the standard
kernel `K` with constant `C` and exponent `δ`, then for every `f ∈ L²` and every closed ball `Q`
of the `n`-dimensional space `V`,

`⨍_Q ‖T f - (T f)_Q‖ ≤ 2 (5^{n/2} ‖T‖ + B) ‖f‖_∞`, where `B = C |B(0, 1)| 2ⁿ / (2^δ - 1)`,

as an inequality in `ℝ≥0∞`. So the constant depends only on `n`, `C`, `δ` and `‖T‖`. -/
theorem setLAverage_enorm_sub_setAverage_le (h : HasStandardKernel T K C δ)
    (f : Lp F 2 (volume : Measure V)) (c : V) (r : ℝ) :
    ⨍⁻ x in closedBall c r, ‖T f x - ⨍ z in closedBall c r, T f z‖ₑ ≤
      2 * ((5 ^ Module.finrank ℝ V : ℝ≥0∞) ^ (2⁻¹ : ℝ) * ‖T‖ₑ +
        C * volume (ball (0 : V) 1) *
          ENNReal.ofReal (2 ^ (Module.finrank ℝ V : ℝ) / (2 ^ δ - 1))) * eLpNorm f ∞ volume := by
  have hT : ‖T.restrictScalars ℝ‖ₑ = ‖T‖ₑ := by
    rw [← ofReal_norm, ContinuousLinearMap.norm_restrictScalars, ofReal_norm]
  simpa only [ContinuousLinearMap.coe_restrictScalars', hT] using
    (T.restrictScalars ℝ).setLAverage_enorm_sub_setAverage_le_of_hormander
      (K := opKernel F ℝ K)
      (fun x ↦ h.stronglyMeasurable_opKernel.of_uncurry_left.aestronglyMeasurable)
      h.setLIntegral_enorm_opKernel_sub_left_le
      (fun b y ρ hb ↦ h.ae_restrictScalars_apply_eq_integral_opKernel_of_isOpen b isOpen_ball hb)
      f c r

/-- **Calderón–Zygmund operators map `L^∞` to BMO.** If `T` has the standard kernel `K` with
constant `C` and exponent `δ`, then for every `f ∈ L²` on the `n`-dimensional space `V`,

`‖T f‖_{BMO} ≤ 2 (5^{n/2} ‖T‖ + B) ‖f‖_∞`, where `B = C |B(0, 1)| 2ⁿ / (2^δ - 1)`,

as an inequality in `ℝ≥0∞`. -/
theorem bmoSeminorm_le (h : HasStandardKernel T K C δ) (f : Lp F 2 (volume : Measure V)) :
    bmoSeminorm (T f) volume ≤
      2 * ((5 ^ Module.finrank ℝ V : ℝ≥0∞) ^ (2⁻¹ : ℝ) * ‖T‖ₑ +
        C * volume (ball (0 : V) 1) *
          ENNReal.ofReal (2 ^ (Module.finrank ℝ V : ℝ) / (2 ^ δ - 1))) * eLpNorm f ∞ volume := by
  refine TauCeti.bmoSeminorm_le fun c r ↦ ?_
  rcases le_or_gt r 0 with hr | hr
  · simp [ball_eq_empty.2 hr]
  have hball := (volume.addHaar_closedBall_ae_eq_ball_of_ne_zero c r hr.ne').symm
  rw [setLAverage_congr hball, setAverage_congr hball]
  exact h.setLAverage_enorm_sub_setAverage_le f c r

/-- **Calderón–Zygmund operators map `L^∞` to BMO**: if `f ∈ L²` is also essentially bounded,
then `T f` has bounded mean oscillation. Its BMO seminorm is bounded by
`TauCeti.HasStandardKernel.bmoSeminorm_le`. -/
theorem memBMO (h : HasStandardKernel T K C δ) {f : Lp F 2 (volume : Measure V)}
    (hf : eLpNorm f ∞ volume ≠ ∞) : MemBMO (T f) volume :=
  memBMO_iff.2 ⟨(Lp.memLp (T f)).locallyIntegrable one_le_two, (h.bmoSeminorm_le f).trans_lt <|
    ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofNat_lt_top (ENNReal.add_lt_top.2
      ⟨ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (by simp)) eNorm_lt_top,
        (coe_mul_volume_ball_mul_ofReal_ne_top V C δ).lt_top⟩)) hf.lt_top⟩

/-! ### The Coifman–Rochberg–Weiss theorem

For `b` of bounded mean oscillation, the commutator `[b, T] f = b T f - T (b f)` of a
Calderón–Zygmund operator is bounded on `Lᵖ` for `1 < p < ∞`, although multiplication by `b` need
not be. This is the commutator theorem on `V`
(`TauCeti.exists_eLpNorm_smul_sub_le_of_norm_le_mul_rpow`), whose hypotheses a standard kernel
supplies: the size estimate is a field of the structure, the smoothness estimate in the first
variable is half of the field `TauCeti.HasStandardKernel.norm_sub_add_norm_sub_le`, the kernel
represents `T` on every ball on which the argument vanishes
(`TauCeti.HasStandardKernel.ae_apply_eq_integral_of_isOpen`), and `T` is bounded in the `Lˢ` and
`Lᵖ` norms for any `1 < s < p` (`TauCeti.exists_eLpNorm_le_of_hasStandardKernel`). As there, the
constants depend only on `p`, `C`, `δ`, a bound for `‖T‖` and the dimension of `V`. -/

/-- The hypotheses of the commutator theorems on `V` for the realification `T.restrictScalars ℝ`
and the operator-valued kernel: measurability, the size estimate, the smoothness estimate in the
first variable, and the representation on balls on which the argument vanishes. -/
private theorem commutator_hyps (h : HasStandardKernel T K C δ) :
    (∀ x, AEStronglyMeasurable (opKernel F ℝ K x) volume) ∧
    (∀ x y, x ≠ y → ‖opKernel F ℝ K x y‖ ≤ C * dist x y ^ (-(Module.finrank ℝ V : ℝ))) ∧
    (∀ x x' y, 2 * dist x x' < dist y x' →
      ‖opKernel F ℝ K x y - opKernel F ℝ K x' y‖ ≤
        C * (dist x x' ^ δ * dist y x' ^ (-(Module.finrank ℝ V + δ)))) ∧
    (∀ (u : Lp F 2 (volume : Measure V)) (y : V) (ρ : ℝ), (∀ᵐ z, z ∈ ball y ρ → u z = 0) →
      ∀ᵐ x, x ∈ ball y ρ → T.restrictScalars ℝ u x = ∫ z, opKernel F ℝ K x z (u z)) :=
  -- The first-variable estimate is the second-variable one for the kernel of the adjoint.
  ⟨fun x ↦ h.stronglyMeasurable_opKernel.of_uncurry_left.aestronglyMeasurable,
    h.norm_opKernel_le, fun x x' y hy ↦ (norm_opKernel_sub_left_le hy).trans <| by
      simpa only [← map_sub, RCLike.norm_conj] using h.adjoint.norm_sub_le_mul_rpow hy,
    fun u y ρ hu ↦ h.ae_restrictScalars_apply_eq_integral_opKernel_of_isOpen u isOpen_ball hu⟩

/-- The bounds on `T` taken by the commutator theorems on `V`. Unless `δ ≤ 0`, when there is no
Calderón–Zygmund operator, there is an auxiliary exponent `1 ≤ s < p` such that every
Calderón–Zygmund operator with constant `C`, exponent `δ` and `‖T‖ ≤ M` is bounded in the `Lˢ` and
`Lᵖ` norms with constants independent of `T`
(`TauCeti.exists_eLpNorm_le_of_hasStandardKernel`). The exponents are written as
`ENNReal.ofReal s` and `ENNReal.ofReal p.toReal`, as the commutator theorems on `V` take them. -/
private theorem commutator_bounds (C : ℝ≥0) (δ M : ℝ) {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞) :
    δ ≤ 0 ∨ 0 < δ ∧ ∃ s : ℝ, 1 ≤ s ∧ s < p.toReal ∧ ∃ A Aₚ : ℝ≥0,
      ∀ (T : Lp F 2 (volume : Measure V) →L[ℂ] Lp F 2 (volume : Measure V)) (K : V → V → ℂ),
        ‖T‖ ≤ M → HasStandardKernel T K C δ →
        (∀ f : Lp F 2 (volume : Measure V),
          eLpNorm (T f) (ENNReal.ofReal s) volume ≤ A * eLpNorm f (ENNReal.ofReal s) volume) ∧
        ∀ f : Lp F 2 (volume : Measure V), eLpNorm (T f) (ENNReal.ofReal p.toReal) volume ≤
          Aₚ * eLpNorm f (ENNReal.ofReal p.toReal) volume := by
  refine (le_or_gt δ 0).imp_right fun hδ ↦ ⟨hδ, ?_⟩
  obtain ⟨s, hs, hsp⟩ := exists_between <| by
    rwa [← ENNReal.ofReal_lt_iff_lt_toReal zero_le_one hp_top, ENNReal.ofReal_one]
  obtain ⟨A, hA⟩ := exists_eLpNorm_le_of_hasStandardKernel (V := V) (F := F) C δ M
    (p := ENNReal.ofReal s) (by rwa [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff_of_nonneg
      zero_le_one]) ENNReal.ofReal_ne_top
  obtain ⟨Aₚ, hAₚ⟩ := exists_eLpNorm_le_of_hasStandardKernel (V := V) (F := F) C δ M hp hp_top
  rw [ENNReal.ofReal_toReal hp_top]
  exact ⟨s, hs.le, hsp, A, Aₚ, fun T K hT h ↦ ⟨hA T K hT h, hAₚ T K hT h⟩⟩

/-- **The Coifman–Rochberg–Weiss theorem for Calderón–Zygmund operators, uniformly.** Let
`1 < p < ∞`. Given `C`, `δ` and `M`, there is a constant `A` with the following property. Let `T`
be a Calderón–Zygmund operator with constant `C`, exponent `δ` and `‖T‖ ≤ M`, let `b : V → ℝ` be
almost everywhere strongly measurable with `‖b‖_{BMO} ≤ N`, and let `f, g ∈ L²` with `g = b f`.
Then the commutator `[b, T] f = b T f - T g` satisfies

`‖[b, T] f‖_p ≤ A N ‖f‖_p`.

So `A` depends only on `p`, `C`, `δ`, `M` and the dimension of `V`. -/
theorem _root_.TauCeti.exists_eLpNorm_smul_sub_le_of_hasStandardKernel (C : ℝ≥0) (δ M : ℝ)
    {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞) :
    ∃ A : ℝ≥0, ∀ (T : Lp F 2 (volume : Measure V) →L[ℂ] Lp F 2 (volume : Measure V))
      (K : V → V → ℂ), ‖T‖ ≤ M → HasStandardKernel T K C δ →
      ∀ {b : V → ℝ} {N : ℝ≥0}, AEStronglyMeasurable b volume → bmoSeminorm b volume ≤ N →
      ∀ f g : Lp F 2 (volume : Measure V), g =ᵐ[volume] (fun y ↦ b y • f y) →
        eLpNorm (fun y ↦ b y • T f y - T g y) p volume ≤ A * N * eLpNorm f p volume := by
  -- Without a positive exponent there is no Calderón–Zygmund operator.
  obtain hδ | ⟨hδ, s, hs, hsp, A, Aₚ, hA⟩ := commutator_bounds (V := V) (F := F) C δ M hp hp_top
  · exact ⟨0, fun T K _ h ↦ absurd h.exponent_pos hδ.not_gt⟩
  obtain ⟨A', hA'⟩ := exists_eLpNorm_smul_sub_le_of_norm_le_mul_rpow (V := V) (E := F) (F := F)
    hs hsp A Aₚ C C hδ
  refine ⟨A', fun T K hT h b N hb hN f g hg ↦ ?_⟩
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h.commutator_hyps
  obtain ⟨hs, hp⟩ := hA T K hT h
  simpa only [ContinuousLinearMap.coe_restrictScalars', ENNReal.ofReal_toReal hp_top] using
    hA' (T.restrictScalars ℝ) h₁ h₂ h₃ h₄ hs hp hb hN f g hg

/-- **The Coifman–Rochberg–Weiss theorem for Calderón–Zygmund operators.** Let `1 < p < ∞`. There
is a constant `A` with the following property. Let `b : V → ℝ` be almost everywhere strongly
measurable with `‖b‖_{BMO} ≤ N`, and let `f, g ∈ L²` with `g = b f`. Then the commutator
`[b, T] f = b T f - T g` satisfies

`‖[b, T] f‖_p ≤ A N ‖f‖_p`.

The constant depends only on `p`, `C`, `δ`, `‖T‖` and the dimension of `V`
(`TauCeti.exists_eLpNorm_smul_sub_le_of_hasStandardKernel`). -/
theorem exists_eLpNorm_smul_sub_le (h : HasStandardKernel T K C δ) {p : ℝ≥0∞} (hp : 1 < p)
    (hp_top : p ≠ ∞) :
    ∃ A : ℝ≥0, ∀ {b : V → ℝ} {N : ℝ≥0}, AEStronglyMeasurable b volume →
      bmoSeminorm b volume ≤ N →
      ∀ f g : Lp F 2 (volume : Measure V), g =ᵐ[volume] (fun y ↦ b y • f y) →
        eLpNorm (fun y ↦ b y • T f y - T g y) p volume ≤ A * N * eLpNorm f p volume :=
  let ⟨A, hA⟩ := exists_eLpNorm_smul_sub_le_of_hasStandardKernel (V := V) (F := F) C δ ‖T‖ hp
    hp_top
  ⟨A, hA T K le_rfl h⟩

/-- **The commutator of a Calderón–Zygmund operator is bounded on `Lᵖ`, uniformly.** Let
`1 < p < ∞`. Given `C`, `δ` and `M`, there is a constant `A` with the following property. Let `T`
be a Calderón–Zygmund operator with constant `C`, exponent `δ` and `‖T‖ ≤ M`, and let `b : V → ℝ`
be almost everywhere strongly measurable with `‖b‖_{BMO} ≤ N`. Then the commutator
`[b, T] f = b T f - T (b f)` extends to a bounded complex-linear operator `S` on `Lᵖ(V, F)` with

`‖S‖ ≤ A N`,

in the sense that `S f = b T f - T g` for all `f, g ∈ L²` with `f ∈ Lᵖ` and `g = b f`. These `f`
are dense in `Lᵖ`, so `S` is the only bounded operator on `Lᵖ` with this property. -/
theorem _root_.TauCeti.exists_continuousLinearMap_apply_ae_eq_smul_sub_of_hasStandardKernel
    (C : ℝ≥0) (δ M : ℝ) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞) :
    ∃ A : ℝ≥0, ∀ (T : Lp F 2 (volume : Measure V) →L[ℂ] Lp F 2 (volume : Measure V))
      (K : V → V → ℂ), ‖T‖ ≤ M → HasStandardKernel T K C δ →
      ∀ {b : V → ℝ} {N : ℝ≥0}, AEStronglyMeasurable b volume → bmoSeminorm b volume ≤ N →
      ∃ S : Lp F p (volume : Measure V) →L[ℂ] Lp F p volume, ‖S‖ ≤ A * N ∧
        (∀ (f g : Lp F 2 (volume : Measure V)) (hf : MemLp f p volume),
          g =ᵐ[volume] (fun y ↦ b y • f y) →
            S (hf.toLp f) =ᵐ[volume] fun y ↦ b y • T f y - T g y) ∧
        ∀ S' : Lp F p (volume : Measure V) →L[ℂ] Lp F p volume,
          (∀ (f g : Lp F 2 (volume : Measure V)) (hf : MemLp f p volume),
            g =ᵐ[volume] (fun y ↦ b y • f y) →
              S' (hf.toLp f) =ᵐ[volume] fun y ↦ b y • T f y - T g y) → S' = S := by
  obtain ⟨A, hA⟩ := exists_eLpNorm_smul_sub_le_of_hasStandardKernel (V := V) (F := F) C δ M hp
    hp_top
  refine ⟨A, fun T K hT h b N hb hN ↦ ?_⟩
  -- The commutator with `b` is the commutator with the complex multiplier `y ↦ (b y : ℂ)`, which
  -- makes the extension complex-linear.
  simpa only [Complex.coe_smul, NNReal.coe_mul] using
    T.exists_continuousLinearMap_apply_ae_eq_smul_sub (p := p) (p' := p)
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hb) hp_top (B := A * N)
      fun f g _ hg ↦ by
        simpa only [Complex.coe_smul, ENNReal.coe_mul] using
          hA T K hT h hb hN f g (by simpa only [Complex.coe_smul] using hg)

/-- **The commutator of a Calderón–Zygmund operator is bounded on `Lᵖ`.** Let `1 < p < ∞`. There is
a constant `A` with the following property. For `b : V → ℝ` almost everywhere strongly measurable
with `‖b‖_{BMO} ≤ N`, the commutator `[b, T] f = b T f - T (b f)` extends to a bounded
complex-linear operator `S` on `Lᵖ(V, F)` with `‖S‖ ≤ A N`, in the sense that `S f = b T f - T g`
for all `f, g ∈ L²` with `f ∈ Lᵖ` and `g = b f`, and `S` is the only bounded operator with this
property. The constant depends only on `p`, `C`, `δ`, `‖T‖` and the dimension of `V`
(`TauCeti.exists_continuousLinearMap_apply_ae_eq_smul_sub_of_hasStandardKernel`). -/
theorem exists_continuousLinearMap_apply_ae_eq_smul_sub (h : HasStandardKernel T K C δ)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞) :
    ∃ A : ℝ≥0, ∀ {b : V → ℝ} {N : ℝ≥0}, AEStronglyMeasurable b volume →
      bmoSeminorm b volume ≤ N →
      ∃ S : Lp F p (volume : Measure V) →L[ℂ] Lp F p volume, ‖S‖ ≤ A * N ∧
        (∀ (f g : Lp F 2 (volume : Measure V)) (hf : MemLp f p volume),
          g =ᵐ[volume] (fun y ↦ b y • f y) →
            S (hf.toLp f) =ᵐ[volume] fun y ↦ b y • T f y - T g y) ∧
        ∀ S' : Lp F p (volume : Measure V) →L[ℂ] Lp F p volume,
          (∀ (f g : Lp F 2 (volume : Measure V)) (hf : MemLp f p volume),
            g =ᵐ[volume] (fun y ↦ b y • f y) →
              S' (hf.toLp f) =ᵐ[volume] fun y ↦ b y • T f y - T g y) → S' = S :=
  let ⟨A, hA⟩ := exists_continuousLinearMap_apply_ae_eq_smul_sub_of_hasStandardKernel (V := V)
    (F := F) C δ ‖T‖ hp hp_top
  ⟨A, hA T K le_rfl h⟩

/-- **The small-radius commutator estimate for Calderón–Zygmund operators, uniformly.** Let
`1 < p < ∞`. Given `C`, `δ` and `M`, there is a constant `A` with the following property. Let `T`
be a Calderón–Zygmund operator with constant `C`, exponent `δ` and `‖T‖ ≤ M` on the
`n`-dimensional space `V`. Then for every locally integrable `b : V → ℝ`, every ball
`B = B(x₀, r)` and all `f, g ∈ L²` with `f` vanishing off `B` and `g = b f`,

`‖[b, T] f‖_{Lᵖ(B)} = ‖b T f - T g‖_{Lᵖ(B)} ≤ A η_b(16 √n r) ‖f‖_p`,

where `η_b` is the VMO modulus of `b`, bounded here by `N`. For `b` of vanishing mean oscillation
the commutator is therefore small on small balls, uniformly in their centre and in the operator. -/
theorem
    _root_.TauCeti.exists_eLpNorm_restrict_ball_smul_sub_le_of_hasStandardKernel_of_vmoModulus_le
    (C : ℝ≥0) (δ M : ℝ) {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞) :
    ∃ A : ℝ≥0, ∀ (T : Lp F 2 (volume : Measure V) →L[ℂ] Lp F 2 (volume : Measure V))
      (K : V → V → ℂ), ‖T‖ ≤ M → HasStandardKernel T K C δ →
      ∀ {b : V → ℝ} {N : ℝ≥0}, LocallyIntegrable b volume → ∀ (x₀ : V) (r : ℝ),
      vmoModulus b volume (16 * √(Module.finrank ℝ V : ℝ) * r) ≤ N →
      ∀ f g : Lp F 2 (volume : Measure V), (∀ᵐ y, y ∉ ball x₀ r → f y = 0) →
      g =ᵐ[volume] (fun y ↦ b y • f y) →
      eLpNorm (fun y ↦ b y • T f y - T g y) p (volume.restrict (ball x₀ r)) ≤
        A * N * eLpNorm f p volume := by
  obtain hδ | ⟨hδ, s, hs, hsp, A, Aₚ, hA⟩ := commutator_bounds (V := V) (F := F) C δ M hp hp_top
  · exact ⟨0, fun T K _ h ↦ absurd h.exponent_pos hδ.not_gt⟩
  obtain ⟨A', hA'⟩ := exists_eLpNorm_restrict_ball_smul_sub_le_of_norm_le_mul_rpow_of_vmoModulus_le
    (V := V) (E := F) (F := F) hs hsp A Aₚ C C hδ
  refine ⟨A', fun T K hT h b N hb x₀ r hN f g hf hg ↦ ?_⟩
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h.commutator_hyps
  obtain ⟨hs, hp⟩ := hA T K hT h
  simpa only [ContinuousLinearMap.coe_restrictScalars', ENNReal.ofReal_toReal hp_top] using
    hA' (T.restrictScalars ℝ) h₁ h₂ h₃ h₄ hs hp hb x₀ r hN f g hf hg

/-- **The small-radius commutator estimate for Calderón–Zygmund operators.** Let `1 < p < ∞`.
There is a constant `A` with the following property. For every locally integrable `b : V → ℝ`,
every ball `B = B(x₀, r)` of the `n`-dimensional space `V` and all `f, g ∈ L²` with `f` vanishing
off `B` and `g = b f`,

`‖[b, T] f‖_{Lᵖ(B)} = ‖b T f - T g‖_{Lᵖ(B)} ≤ A η_b(16 √n r) ‖f‖_p`,

where `η_b` is the VMO modulus of `b`, bounded here by `N`. The constant depends only on `p`, `C`,
`δ`, `‖T‖` and the dimension of `V`
(`TauCeti.exists_eLpNorm_restrict_ball_smul_sub_le_of_hasStandardKernel_of_vmoModulus_le`). -/
theorem exists_eLpNorm_restrict_ball_smul_sub_le_of_vmoModulus_le (h : HasStandardKernel T K C δ)
    {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞) :
    ∃ A : ℝ≥0, ∀ {b : V → ℝ} {N : ℝ≥0}, LocallyIntegrable b volume → ∀ (x₀ : V) (r : ℝ),
      vmoModulus b volume (16 * √(Module.finrank ℝ V : ℝ) * r) ≤ N →
      ∀ f g : Lp F 2 (volume : Measure V), (∀ᵐ y, y ∉ ball x₀ r → f y = 0) →
      g =ᵐ[volume] (fun y ↦ b y • f y) →
      eLpNorm (fun y ↦ b y • T f y - T g y) p (volume.restrict (ball x₀ r)) ≤
        A * N * eLpNorm f p volume :=
  let ⟨A, hA⟩ := exists_eLpNorm_restrict_ball_smul_sub_le_of_hasStandardKernel_of_vmoModulus_le
    (V := V) (F := F) C δ ‖T‖ hp hp_top
  ⟨A, hA T K le_rfl h⟩

end HasStandardKernel

/-- The identity is a Calderón–Zygmund operator, with the kernel `0`. -/
theorem hasStandardKernel_id (C : ℝ≥0) {δ : ℝ} (hδ : 0 < δ) :
    HasStandardKernel (ContinuousLinearMap.id ℂ (Lp F 2 (volume : Measure V))) 0 C δ where
  exponent_pos := hδ
  norm_le x y _ := by
    simp only [Pi.zero_apply, norm_zero]
    positivity
  norm_sub_add_norm_sub_le x y y' _ := by
    simp only [Pi.zero_apply, sub_zero, norm_zero, add_zero]
    positivity
  ae_apply_eq_integral f s _ hf := by
    filter_upwards [hf] with x hx hxs
    simp [hx hxs]

/-- The zero operator is a Calderón–Zygmund operator, with the kernel `0`. -/
theorem hasStandardKernel_zero (C : ℝ≥0) {δ : ℝ} (hδ : 0 < δ) :
    HasStandardKernel (0 : Lp F 2 (volume : Measure V) →L[ℂ] Lp F 2 (volume : Measure V)) 0 C δ
    where
  exponent_pos := hδ
  norm_le x y _ := by
    simp only [Pi.zero_apply, norm_zero]
    positivity
  norm_sub_add_norm_sub_le x y y' _ := by
    simp only [Pi.zero_apply, sub_zero, norm_zero, add_zero]
    positivity
  ae_apply_eq_integral f s _ _ := .of_forall fun x _ ↦ by simp

/-! ### Lower bounds for the constants -/

/-- For `0 < M`, the multiple `M • id` of the identity on `L²(V, F)` is a Calderón–Zygmund operator
with the kernel `0`, any constant and norm at most `M`. -/
private theorem norm_le_and_hasStandardKernel_smul_id (C : ℝ≥0) {δ M : ℝ} (hδ : 0 < δ)
    (hM : 0 < M) :
    ‖(M : ℂ) • ContinuousLinearMap.id ℂ (Lp F 2 (volume : Measure V))‖ ≤ M ∧
      HasStandardKernel ((M : ℂ) • ContinuousLinearMap.id ℂ (Lp F 2 (volume : Measure V))) 0
        C δ := by
  refine ⟨(ContinuousLinearMap.opNorm_smul_le _ _).trans ?_, ?_⟩
  · rw [Complex.norm_real, Real.norm_of_nonneg hM.le]
    exact mul_le_of_le_one_right hM.le ContinuousLinearMap.norm_id_le
  · -- The kernel `0` satisfies the estimates with every constant, so rescale it before `smul`.
    have hK := (hasStandardKernel_id (V := V) (F := F) (C / ‖(M : ℂ)‖₊) hδ).smul (M : ℂ)
    rwa [mul_div_cancel₀ _ (nnNorm_ne_zero_iff.2 (by exact_mod_cast hM.ne')), smul_zero] at hK

omit [InnerProductSpace ℂ F] in
/-- The `Lᵖ` norm of `c 1_B` for the unit ball `B`, the test function for the lower bounds. -/
private theorem eLpNorm_indicatorConstLp_ball (c : F) (hs : volume (ball (0 : V) 1) ≠ ∞)
    {p : ℝ≥0∞} (hp : p ≠ 0) :
    eLpNorm (indicatorConstLp 2 measurableSet_ball hs c) p volume =
      ‖c‖ₑ * volume (ball (0 : V) 1) ^ (1 / p.toReal) := by
  rw [eLpNorm_congr_ae indicatorConstLp_coeFn, eLpNorm_indicator_const'
    measurableSet_ball.nullMeasurableSet (measure_ball_pos volume 0 one_pos).ne' hp]

/-- Cancelling a nonzero finite factor `a` from `‖M‖ₑ a ≤ A a` gives `M ≤ A`. -/
private theorem le_of_enorm_mul_le_mul {M : ℝ} (hM : 0 ≤ M) {A : ℝ≥0} {a : ℝ≥0∞} (ha0 : a ≠ 0)
    (ha : a ≠ ∞) (h : ‖(M : ℂ)‖ₑ * a ≤ A * a) : M ≤ A := by
  have h := (ENNReal.mul_le_mul_iff_left ha0 ha).1 h
  rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hM, ← ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_le_ofReal_iff A.coe_nonneg] at h
  exact h

/-- **The constants of the Calderón–Zygmund theorem in `Lᵖ` are at least the `L²` bound.** If `A`
satisfies `‖T f‖_p ≤ A ‖f‖_p` for every `f ∈ L²` and every Calderón–Zygmund operator `T` with
constant `C`, exponent `δ` and `‖T‖ ≤ M`, as the constant of
`TauCeti.exists_eLpNorm_le_of_hasStandardKernel` does, then `M ≤ A`. The multiple `M • id` of the
identity, with the kernel `0`, is one of these operators, and it multiplies every `Lᵖ` norm by `M`.
In particular `1 ≤ A` once `1 ≤ M`, the case that admits the identity itself. -/
theorem le_of_forall_eLpNorm_le_of_hasStandardKernel [Nontrivial F] {C : ℝ≥0} {δ M : ℝ}
    (hδ : 0 < δ) {p : ℝ≥0∞} (hp : p ≠ 0) {A : ℝ≥0}
    (hA : ∀ (T : Lp F 2 (volume : Measure V) →L[ℂ] Lp F 2 (volume : Measure V))
      (K : V → V → ℂ), ‖T‖ ≤ M → HasStandardKernel T K C δ →
      ∀ f : Lp F 2 (volume : Measure V), eLpNorm (T f) p volume ≤ A * eLpNorm f p volume) :
    M ≤ A := by
  rcases le_or_gt M 0 with hM | hM
  · exact hM.trans A.coe_nonneg
  obtain ⟨c, hc⟩ := exists_ne (0 : F)
  have hs0 : volume (ball (0 : V) 1) ≠ 0 := (measure_ball_pos volume 0 one_pos).ne'
  have hs : volume (ball (0 : V) 1) ≠ ∞ := measure_ball_lt_top.ne
  set f := indicatorConstLp 2 measurableSet_ball hs c
  have hf := eLpNorm_indicatorConstLp_ball c hs hp
  have hf0 : eLpNorm f p volume ≠ 0 := by
    rw [hf]
    exact mul_ne_zero (eNorm_ne_zero.2 hc) (ENNReal.rpow_pos (pos_iff_ne_zero.2 hs0) hs).ne'
  have hftop : eLpNorm f p volume ≠ ∞ := by
    rw [hf]
    exact ENNReal.mul_ne_top eNorm_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) hs)
  obtain ⟨hT, hK⟩ := norm_le_and_hasStandardKernel_smul_id (V := V) (F := F) C hδ hM
  have key := hA _ _ hT hK f
  rw [smul_apply, ContinuousLinearMap.id_apply, eLpNorm_congr_ae (Lp.coeFn_smul _ _),
    eLpNorm_const_smul] at key
  exact le_of_enorm_mul_le_mul hM.le hf0 hftop key

/-- **The weak type `(1, 1)` constants of the Calderón–Zygmund theorem are at least the `L²`
bound.** If `A` satisfies `t · |{x | ‖T f x‖ > t}| ≤ A ‖f‖₁` for every `f ∈ L²`, every `t` and every
Calderón–Zygmund operator `T` with constant `C`, exponent `δ` and `‖T‖ ≤ M`, as the constant of
`TauCeti.exists_mul_volume_lt_enorm_le_of_hasStandardKernel` does, then `M ≤ A`. The multiple
`M • id` of the identity, with the kernel `0`, is one of these operators, and for `f = c 1_B` on a
ball `B` the level sets `{‖M f‖ > t}` with `t < M ‖c‖` are `B`. In particular `1 ≤ A` once
`1 ≤ M`, the case that admits the identity itself. -/
theorem le_of_forall_mul_volume_lt_enorm_le_of_hasStandardKernel [Nontrivial F] {C : ℝ≥0}
    {δ M : ℝ} (hδ : 0 < δ) {A : ℝ≥0}
    (hA : ∀ (T : Lp F 2 (volume : Measure V) →L[ℂ] Lp F 2 (volume : Measure V))
      (K : V → V → ℂ), ‖T‖ ≤ M → HasStandardKernel T K C δ →
      ∀ (f : Lp F 2 (volume : Measure V)) (t : ℝ≥0∞),
        t * volume {x | t < ‖T f x‖ₑ} ≤ A * eLpNorm f 1 volume) :
    M ≤ A := by
  rcases le_or_gt M 0 with hM | hM
  · exact hM.trans A.coe_nonneg
  obtain ⟨c, hc⟩ := exists_ne (0 : F)
  have hs0 : volume (ball (0 : V) 1) ≠ 0 := (measure_ball_pos volume 0 one_pos).ne'
  have hs : volume (ball (0 : V) 1) ≠ ∞ := measure_ball_lt_top.ne
  set f := indicatorConstLp 2 measurableSet_ball hs c
  obtain ⟨hT, hK⟩ := norm_le_and_hasStandardKernel_smul_id (V := V) (F := F) C hδ hM
  set T := (M : ℂ) • ContinuousLinearMap.id ℂ (Lp F 2 (volume : Measure V))
  -- For `t < M ‖c‖`, the level set `{‖T f‖ > t}` is the ball, up to a null set.
  have key : ‖(M : ℂ)‖ₑ * ‖c‖ₑ ≤ A * ‖c‖ₑ := by
    refine le_of_forall_lt_imp_le_of_dense fun t ht ↦ ?_
    have hset : volume {x | t < ‖T f x‖ₑ} = volume (ball (0 : V) 1) := by
      refine measure_congr ?_
      filter_upwards [Lp.coeFn_smul (M : ℂ) f, indicatorConstLp_coeFn (p := 2)
        (hs := measurableSet_ball) (hμs := hs) (c := c)] with x h₁ h₂
      rw [smul_apply, ContinuousLinearMap.id_apply, h₁, Pi.smul_apply, h₂]
      by_cases hx : x ∈ ball (0 : V) 1
      · simpa [hx, eNorm_smul, -Complex.coe_smul] using ht
      · simp [hx]
    have h := hA T 0 hT hK f t
    rw [hset, eLpNorm_indicatorConstLp_ball c hs one_ne_zero] at h
    simp only [ENNReal.toReal_one, div_one, ENNReal.rpow_one, ← mul_assoc] at h
    exact (ENNReal.mul_le_mul_iff_left hs0 hs).1 h
  exact le_of_enorm_mul_le_mul hM.le (eNorm_ne_zero.2 hc) eNorm_ne_top key

end TauCeti
