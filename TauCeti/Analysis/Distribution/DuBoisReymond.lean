/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Distribution.TestFunction
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Triangle
import TauCeti.Topology.Order.ProjIcc

/-!
# The du Bois-Reymond lemma on an interval

A function on an open interval whose distributional derivative vanishes is constant. Concretely,
if `f : ℝ → F` is locally integrable on `Ioo a b` and

`∫ x, deriv ψ x • f x = 0`

for every smooth `ψ : ℝ → ℝ` with `tsupport ψ ⊆ Ioo a b`, then `f` is almost everywhere equal to a
constant on `Ioo a b`, and constant there if it is continuous on `Ioo a b`. This is the
one-variable **du Bois-Reymond lemma**, the derivative form of the fundamental lemma of the
calculus of variations, whose zeroth-order form is Mathlib's
`IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero`.

The reduction to the zeroth-order lemma is the classical one. Fix a test function `ρ` on the
interval with total integral `1`. For a test function `g`, the function `g - (∫ g) ρ` has total
integral zero, so its primitive `ψ` is again a test function on the interval, with `deriv ψ = g -
(∫ g) ρ`; the hypothesis applied to `ψ` gives `∫ g • f = (∫ g) • ∫ ρ • f`, that is
`∫ g • (f - c) = 0` for the constant `c = ∫ ρ • f`. Hence `f = c` almost everywhere on the
interval, and everywhere if `f` is continuous.

The one-sided version says that a continuous real function whose distributional derivative is
nonnegative is monotone: if `∫ x, deriv ψ x * f x ≤ 0` for every nonnegative test function `ψ` on
the interval, then `f` is monotone there. For `x ≤ y` in the interval, take `ψ` to be the
difference of the primitives of two copies of a narrow bump of integral one, centred at `x` and at
`y`; then `ψ ≥ 0`, and `∫ ψ' f` is the difference of the averages of `f` against the two bumps,
which are close to `f x` and `f y` by continuity.

## Main declarations

* `ContDiff.exists_contDiff_deriv_eq_of_integral_eq_zero`: the primitive of a test function on
  an interval with total integral zero is a test function on the interval.
* `MeasureTheory.LocallyIntegrableOn.exists_ae_eq_const_Ioo_of_integral_deriv_smul_eq_zero`:
  **the du Bois-Reymond lemma**.
* `ContinuousOn.exists_eqOn_const_Ioo_of_integral_deriv_smul_eq_zero`: its form for continuous
  functions.
* `LocallyIntegrableOn.exists_ae_eq_exp_smul_Ioo_of_integral_deriv_add_mul_smul_eq_zero`, in the
  namespace `MeasureTheory`: distributional solutions of `f' = c f` on an interval are
  `e^{c x} • v`.
* `LocallyIntegrableOn.exists_ae_eq_exp_smul_Ioi_of_integral_deriv_add_mul_smul_eq_zero`, in the
  namespace `MeasureTheory`: distributional solutions of `f' = c f` on a half-line `(a, ∞)` are
  `e^{c x} • v`.
* `MeasureTheory.LocallyIntegrable.exists_ae_eq_exp_smul_of_integral_deriv_add_mul_smul_eq_zero`:
  distributional solutions of `A' = λ A` on the line are `e^{λ x} • v`.
* `MeasureTheory.LocallyIntegrable.ae_eq_zero_of_integral_deriv_add_mul_smul_eq_zero`: a locally
  integrable distributional solution of `A' = λ A` on the line, `λ ≠ 0`, with uniformly bounded
  integrals of `‖A‖` over unit intervals vanishes.
* `ContinuousOn.eqOn_zero_Icc_of_integral_smul_eq_zero` and
  `ContinuousOn.contDiffOn_one_Icc_of_integral_deriv_smul_add_eq_zero`: closed-interval vanishing
  and `C¹` regularity from test-function interval integrals on `(a, b)`.
* `ContinuousOn.monotoneOn_of_integral_deriv_mul_nonpos`: a continuous function with nonnegative
  distributional derivative is monotone.
* `TauCeti.ae_eq_setIntegral_sub_smul_of_forall_setIntegral_deriv_deriv_smul_eq`: a weak solution
  of `a'' = b` on `[0, T]` with zero Cauchy data at `0` is `a(t) = ∫_{(0,t]} (t - s) b(s) ds`.

## Second-order equations with Cauchy data

A function `a` integrable on `[0, T]` solves `a'' = b` with `a(0) = a'(0) = 0` weakly when
`∫_{[0,T]} θ'' a = ∫_{[0,T]} θ b` for every `C²` function `θ` with `θ(T) = θ'(T) = 0`: integrating
by parts twice, the boundary terms at `T` vanish with `θ`, and those at `0` with the Cauchy data.
Then `a(t) = ∫_{(0,t]} (t - s) b(s) ds` almost everywhere. Every continuous `g` is `θ''` for the
second primitive `θ(t) = ∫_t^T (s - t) g(s) ds`, and Fubini's theorem on the triangle
`0 ≤ t ≤ s ≤ T` turns `∫ θ b` into `∫ g A` with `A(s) = ∫_{(0,s]} (s - t) b(t) dt`. So
`∫ g (a - A) = 0` for every test function `g` on `(0, T)`, and the zeroth-order lemma applies.
-/

public section

namespace TauCeti

open MeasureTheory Set Filter Topology _root_.intervalIntegral
open scoped ContDiff

/-- **The primitive of a mean-zero test function is a test function.** If `φ : ℝ → ℝ` is smooth
with `tsupport φ ⊆ Ioo a b` and `∫ φ = 0`, then `φ` is the derivative of a smooth function `ψ` with
`tsupport ψ ⊆ Ioo a b`. Such a `ψ` has compact support, since `Ioo a b` is bounded. -/
theorem _root_.ContDiff.exists_contDiff_deriv_eq_of_integral_eq_zero {a b : ℝ} {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hφs : tsupport φ ⊆ Ioo a b) (hint : ∫ x, φ x = 0) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ tsupport ψ ⊆ Ioo a b ∧ deriv ψ = φ := by
  have hφc : Continuous φ := hφ.continuous
  have hφ0 : ∀ x, x ∉ Ioo a b → φ x = 0 := fun x hx ↦
    image_eq_zero_of_notMem_tsupport fun h ↦ hx (hφs h)
  rcases le_or_gt b a with hba | hab
  · -- The interval is empty, so `φ = 0` and `ψ = 0` works.
    have hφ0' : φ = 0 := funext fun x ↦ hφ0 x (by simp [Ioo_eq_empty (not_lt.mpr hba)])
    exact ⟨0, contDiff_const, by simp, by simp [hφ0']⟩
  -- The primitive of `φ` based at `a`.
  set ψ : ℝ → ℝ := fun t ↦ ∫ s in a..t, φ s
  have hderiv : ∀ t, HasDerivAt ψ (φ t) t := fun t ↦
    integral_hasDerivAt_right (hφc.intervalIntegrable _ _) (hφc.stronglyMeasurableAtFilter _ _)
      hφc.continuousAt
  have hψd : deriv ψ = φ := funext fun t ↦ (hderiv t).deriv
  have hψ : ContDiff ℝ ∞ ψ :=
    contDiff_infty_iff_deriv.mpr ⟨fun t ↦ (hderiv t).differentiableAt, hψd ▸ hφ⟩
  -- `φ` vanishes near both endpoints, so the primitive vanishes near them as well.
  obtain ⟨εa, hεa, hφa⟩ := Metric.eventually_nhds_iff.mp
    (notMem_tsupport_iff_eventuallyEq.mp fun h ↦ (hφs h).1.ne rfl)
  obtain ⟨εb, hεb, hφb⟩ := Metric.eventually_nhds_iff.mp
    (notMem_tsupport_iff_eventuallyEq.mp fun h ↦ (hφs h).2.ne rfl)
  have hleft : ∀ t, t < a + εa → ψ t = 0 := fun t ht ↦
    integral_eq_zero_of_lt_add (fun x hx ↦ hφ0 x fun h ↦ h.1.not_ge hx) hφa ht
  have hright : ∀ t, b - εb < t → ψ t = 0 := fun t ht ↦ by
    -- The integral over the whole interval is `∫ φ = 0`, and the integral from `t` to `b` vanishes
    -- by the left-endpoint argument applied to `φ` reflected about `0`.
    have hab0 : ∫ s in a..b, φ s = 0 := by
      rw [integral_of_le hab.le, setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs ↦
        hφ0 s fun h ↦ hs (mem_Ioc.mpr ⟨h.1, h.2.le⟩), hint]
    have htb : ∫ s in t..b, φ s = 0 := by
      rw [← neg_neg t, ← neg_neg b, ← integral_comp_neg]
      exact integral_eq_zero_of_lt_add (fun x hx ↦ hφ0 _ fun h ↦ h.2.not_ge (le_neg.mp hx))
        (fun y hy ↦ hφb (by rwa [← dist_neg_neg, neg_neg])) (by linarith)
    have := integral_add_adjacent_intervals (hφc.intervalIntegrable (μ := volume) a t)
      (hφc.intervalIntegrable t b)
    rwa [htb, add_zero, hab0] at this
  have hsupp : tsupport ψ ⊆ Icc (a + εa) (b - εb) := closure_minimal
    (fun t ht ↦ ⟨not_lt.mp fun h ↦ ht (hleft t h), not_lt.mp fun h ↦ ht (hright t h)⟩) isClosed_Icc
  exact ⟨ψ, hψ, hsupp.trans (Icc_subset_Ioo (lt_add_of_pos_right a hεa) (sub_lt_self b hεb)), hψd⟩

end TauCeti

namespace MeasureTheory.LocallyIntegrableOn

open Set Filter
open scoped ContDiff

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- **The du Bois-Reymond lemma.** A function locally integrable on an open interval whose
pairing with the derivative of every test function on the interval vanishes,
`∫ x, deriv ψ x • f x = 0`, is almost everywhere equal to a constant on the interval. -/
theorem exists_ae_eq_const_Ioo_of_integral_deriv_smul_eq_zero
    {a b : ℝ} {f : ℝ → F} (hf : LocallyIntegrableOn f (Ioo a b))
    (h : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → tsupport ψ ⊆ Ioo a b → ∫ x, deriv ψ x • f x = 0) :
    ∃ c : F, f =ᵐ[volume.restrict (Ioo a b)] fun _ ↦ c := by
  rcases le_or_gt b a with hba | hab
  · exact ⟨0, by simp [Ioo_eq_empty (not_lt.mpr hba), EventuallyEq]⟩
  -- A test function `g` on the interval pairs integrably with `f`.
  have hint : ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ Ioo a b →
      Integrable fun x ↦ g x • f x := fun g hg hgc hgs ↦
    TestFunction.integrable_smul (Ω := ⟨Ioo a b, isOpen_Ioo⟩) ⟨g, hg, hgc, hgs⟩ hf
  -- A normalized bump function supported in the interval.
  let β : ContDiffBump ((a + b) / 2) := ⟨(b - a) / 8, (b - a) / 4, by linarith, by linarith⟩
  have hrOut : β.rOut = (b - a) / 4 := rfl
  set ρ : ℝ → ℝ := β.normed volume with hρ_def
  have hρ : ContDiff ℝ ∞ ρ := β.contDiff_normed
  have hρc : HasCompactSupport ρ := β.hasCompactSupport_normed
  have hρs : tsupport ρ ⊆ Ioo a b := by
    rw [hρ_def, β.tsupport_normed_eq, hrOut, Real.closedBall_eq_Icc]
    exact Icc_subset_Ioo (by linarith) (by linarith)
  have hρint : ∫ x, ρ x = 1 := β.integral_normed
  refine ⟨∫ x, ρ x • f x, ?_⟩
  -- Every test function on the interval is orthogonal to `f - c`.
  have key : ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ Ioo a b →
      ∫ x, g x • (f x - ∫ y, ρ y • f y) = 0 := by
    intro g hg hgc hgs
    have hgi : Integrable g := hg.continuous.integrable_of_hasCompactSupport hgc
    have hρi : Integrable ρ := hρ.continuous.integrable_of_hasCompactSupport hρc
    set φ : ℝ → ℝ := fun x ↦ g x - (∫ y, g y) * ρ x with hφ_def
    have hφ : ContDiff ℝ ∞ φ := hg.sub (contDiff_const.mul hρ)
    have hφs : tsupport φ ⊆ Ioo a b :=
      (tsupport_sub _ _).trans (union_subset hgs (tsupport_mul_subset_right.trans hρs))
    have hφint : ∫ x, φ x = 0 := by
      simp only [hφ_def]
      rw [integral_sub hgi (hρi.const_mul _), MeasureTheory.integral_const_mul, hρint, mul_one,
        sub_self]
    obtain ⟨ψ, hψ, hψs, hψd⟩ := hφ.exists_contDiff_deriv_eq_of_integral_eq_zero hφs hφint
    have h0 := h ψ hψ hψs
    rw [hψd] at h0
    simp only [hφ_def, sub_smul, mul_smul] at h0
    have hρf : Integrable fun x ↦ (∫ y, g y) • ρ x • f x := (hint ρ hρ hρc hρs).smul _
    rw [integral_sub (hint g hg hgc hgs) hρf, MeasureTheory.integral_smul, sub_eq_zero] at h0
    simp only [smul_sub]
    rw [integral_sub (hint g hg hgc hgs) (hgi.smul_const _), _root_.integral_smul_const, h0,
      sub_self]
  have hae := isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (hf.sub (locallyIntegrableOn_const _)) key
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mpr hae] with x hx
  exact sub_eq_zero.mp hx

/-- **Weak solutions of `f' = c f` on an interval.** A function locally integrable on an open
interval with `∫ x, (deriv φ x + c φ x) • f x = 0` for every test function `φ` on the interval,
that is, a distributional solution of `f' = c f`, is almost everywhere equal to `x ↦ e^{c x} • v`
on the interval for some vector `v`. Apply the du Bois-Reymond lemma to `e^{-c x} • f`: the test
function `φ = e^{-c x} ψ` has `φ' + c φ = e^{-c x} ψ'`. -/
theorem exists_ae_eq_exp_smul_Ioo_of_integral_deriv_add_mul_smul_eq_zero
    {a b : ℝ} {f : ℝ → F} (hf : LocallyIntegrableOn f (Ioo a b)) (c : ℝ)
    (h : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → tsupport φ ⊆ Ioo a b →
      ∫ x, (deriv φ x + c * φ x) • f x = 0) :
    ∃ v : F, f =ᵐ[volume.restrict (Ioo a b)] fun x ↦ Real.exp (c * x) • v := by
  have hexp : ContDiff ℝ ∞ fun x : ℝ ↦ Real.exp (-(c * x)) :=
    Real.contDiff_exp.comp (contDiff_const.mul contDiff_id).neg
  have hg : LocallyIntegrableOn (fun x ↦ Real.exp (-(c * x)) • f x) (Ioo a b) :=
    hf.continuousOn_smul isOpen_Ioo.isLocallyClosed hexp.continuous.continuousOn
  obtain ⟨v, hv⟩ := hg.exists_ae_eq_const_Ioo_of_integral_deriv_smul_eq_zero fun ψ hψ hψs ↦ by
    have hφ : ContDiff ℝ ∞ fun x ↦ Real.exp (-(c * x)) * ψ x := hexp.mul hψ
    have h0 := h _ hφ ((tsupport_mul_subset_right).trans hψs)
    have hd (x : ℝ) : deriv (fun x ↦ Real.exp (-(c * x)) * ψ x) x + c * (Real.exp (-(c * x)) * ψ x)
        = Real.exp (-(c * x)) * deriv ψ x := by
      have h1 : HasDerivAt (fun x ↦ Real.exp (-(c * x))) (Real.exp (-(c * x)) * -(c * 1)) x :=
        (((hasDerivAt_id x).const_mul c).neg).exp
      have h2 : HasDerivAt (fun x ↦ Real.exp (-(c * x)) * ψ x)
          (Real.exp (-(c * x)) * -(c * 1) * ψ x + Real.exp (-(c * x)) * deriv ψ x) x :=
        h1.mul ((hψ.differentiable (by simp)) x).hasDerivAt
      rw [h2.deriv]
      ring
    simp_rw [hd, mul_smul] at h0
    simpa [smul_comm (deriv ψ _)] using h0
  refine ⟨v, ?_⟩
  filter_upwards [hv] with x hx
  rw [← hx, smul_smul, ← Real.exp_add]
  simp

end MeasureTheory.LocallyIntegrableOn

namespace TauCeti

open MeasureTheory Set Filter
open scoped ContDiff

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Every unit interval `[n, n + 1]` lies in one of the intervals `(-(N + 1), N + 1)`. -/
private theorem exists_Icc_subset_Ioo_natCast (n : ℝ) :
    ∃ N : ℕ, Icc n (n + 1) ⊆ Ioo (-((N : ℝ) + 1)) (N + 1) := by
  refine ⟨⌈|n|⌉₊ + 1, fun x hx ↦ ⟨?_, ?_⟩⟩ <;> push_cast <;>
    linarith [Nat.le_ceil |n|, neg_abs_le n, le_abs_self n, hx.1, hx.2]

/-- **Gluing exponential solutions.** If `f` agrees almost everywhere on each set `S i` of a
countable family with `x ↦ e^{c x} • v i`, and all the `S i` contain a common set `T` of positive
measure, then the vectors `v i` agree, by comparison on `T`. So `f` agrees with
`x ↦ e^{c x} • v j` almost everywhere on the union of the `S i`, for every `j`. -/
private theorem ae_eq_restrict_iUnion_exp_smul {ι : Type*} [Countable ι] {f : ℝ → F} {c : ℝ}
    {S : ι → Set ℝ} {T : Set ℝ} (hT : ∀ i, T ⊆ S i) (hT0 : volume T ≠ 0) {v : ι → F}
    (hv : ∀ i, f =ᵐ[volume.restrict (S i)] fun x ↦ Real.exp (c * x) • v i) (j : ι) :
    f =ᵐ[volume.restrict (⋃ i, S i)] fun x ↦ Real.exp (c * x) • v j := by
  refine (ae_restrict_iUnion_iff S fun x ↦ f x = Real.exp (c * x) • v j).2 fun i ↦ ?_
  have : (ae (volume.restrict T)).NeBot := ae_restrict_neBot.2 hT0
  obtain ⟨x, hx₁, hx₂⟩ := ((ae_restrict_of_ae_restrict_of_subset (hT i) (hv i)).and
    (ae_restrict_of_ae_restrict_of_subset (hT j) (hv j))).exists
  rw [← smul_right_injective F (Real.exp_pos _).ne' (hx₁.symm.trans hx₂)]
  exact hv i

end TauCeti

namespace MeasureTheory.LocallyIntegrableOn

open Set Filter
open scoped ContDiff

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- **Weak solutions of `f' = c f` on a half-line.** A function locally integrable on `(a, ∞)`
with `∫ x, (deriv φ x + c φ x) • f x = 0` for every compactly supported test function `φ` on
`(a, ∞)`, that is, a distributional solution of `f' = c f`, is almost everywhere equal to
`x ↦ e^{c x} • v` on `(a, ∞)` for some vector `v`. -/
theorem exists_ae_eq_exp_smul_Ioi_of_integral_deriv_add_mul_smul_eq_zero
    {a : ℝ} {f : ℝ → F} (hf : LocallyIntegrableOn f (Ioi a)) (c : ℝ)
    (h : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioi a →
      ∫ x, (deriv φ x + c * φ x) • f x = 0) :
    ∃ v : F, f =ᵐ[volume.restrict (Ioi a)] fun x ↦ Real.exp (c * x) • v := by
  choose v hv using fun N : ℕ ↦
    (hf.mono_set (Ioo_subset_Ioi_self : Ioo a (a + N + 1) ⊆ Ioi a)
      ).exists_ae_eq_exp_smul_Ioo_of_integral_deriv_add_mul_smul_eq_zero c fun φ hφ hφs ↦
        h φ hφ (isCompact_Icc.of_isClosed_subset (isClosed_tsupport φ)
          (hφs.trans Ioo_subset_Icc_self)) (hφs.trans Ioo_subset_Ioi_self)
  refine ⟨v 0, ae_restrict_of_ae_restrict_of_subset (fun x (hx : a < x) ↦ ?_)
    (TauCeti.ae_eq_restrict_iUnion_exp_smul (T := Ioo a (a + 1))
      (S := fun N : ℕ ↦ Ioo a (a + N + 1))
      (fun N ↦ Ioo_subset_Ioo_right (by linarith [N.cast_nonneg (α := ℝ)]))
      (by simp [Real.volume_Ioo]) hv 0)⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (x - a)
  exact mem_iUnion.2 ⟨N, hx, by linarith⟩

end MeasureTheory.LocallyIntegrableOn

namespace MeasureTheory.LocallyIntegrable

open Set Filter
open scoped ContDiff

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- **Weak solutions of `A' = λ A` on the line.** A locally integrable function `A` with
`∫ s, (deriv φ s + λ φ s) • A s = 0` for every compactly supported test function `φ`, that is, a
distributional solution of `A' = λ A`, is almost everywhere equal to `s ↦ e^{λ s} • v` for some
vector `v`. The vectors given on the intervals `(-(N + 1), N + 1)` by the interval version agree,
by comparison on `(-1, 1)`. -/
theorem exists_ae_eq_exp_smul_of_integral_deriv_add_mul_smul_eq_zero
    {A : ℝ → F} (hA : LocallyIntegrable A) (lam : ℝ)
    (h : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ s, (deriv φ s + lam * φ s) • A s = 0) :
    ∃ v : F, A =ᵐ[volume] fun x ↦ Real.exp (lam * x) • v := by
  choose v hv using fun N : ℕ ↦
    LocallyIntegrableOn.exists_ae_eq_exp_smul_Ioo_of_integral_deriv_add_mul_smul_eq_zero
      (hA.locallyIntegrableOn (Ioo (-((N : ℝ) + 1)) (N + 1))) lam fun φ hφ hφs ↦
        h φ hφ (isCompact_Icc.of_isClosed_subset (isClosed_tsupport φ)
          (hφs.trans Ioo_subset_Icc_self))
  have hcover : univ ⊆ ⋃ N : ℕ, Ioo (-((N : ℝ) + 1)) (N + 1) := fun x _ ↦ by
    obtain ⟨N, hN⟩ := TauCeti.exists_Icc_subset_Ioo_natCast x
    exact mem_iUnion.2 ⟨N, hN ⟨le_rfl, by linarith⟩⟩
  refine ⟨v 0, ?_⟩
  rw [← Measure.restrict_univ (μ := volume)]
  exact ae_restrict_of_ae_restrict_of_subset hcover
    (TauCeti.ae_eq_restrict_iUnion_exp_smul (T := Ioo (-1) 1) (fun N ↦ Ioo_subset_Ioo
      (by linarith [N.cast_nonneg (α := ℝ)]) (by linarith [N.cast_nonneg (α := ℝ)]))
      (by simp [Real.volume_Ioo]) hv 0)

/-- **Distributional solutions of `A' = λ A` with uniformly bounded local integrals vanish.**
If `λ ≠ 0`, `A` is locally integrable with `∫_{[n, n + 1]} ‖A‖ ≤ M` for every `n`, and
`∫ (φ' + λ φ) • A = 0` for every test function `φ`, then `A = 0` almost everywhere. Indeed
`A = e^{λ s} • v`, and `∫_{[n, n + 1]} e^{λ s}` is unbounded in `n`. -/
theorem ae_eq_zero_of_integral_deriv_add_mul_smul_eq_zero {A : ℝ → F} (hA : LocallyIntegrable A)
    {lam : ℝ} (hlam : lam ≠ 0) {M : ℝ}
    (hM : ∀ n : ℝ, ∫ s in Icc n (n + 1), ‖A s‖ ≤ M)
    (h : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ s, (deriv φ s + lam * φ s) • A s = 0) :
    A =ᵐ[volume] 0 := by
  obtain ⟨c, hc⟩ := hA.exists_ae_eq_exp_smul_of_integral_deriv_add_mul_smul_eq_zero lam h
  -- The vector vanishes: otherwise `∫_{[n, n + 1]} ‖A‖ ≥ e^{λ n - |λ|} ‖c‖` is unbounded.
  have hc0 : c = 0 := by
    by_contra hne
    have hbound (n : ℝ) : Real.exp (lam * n - |lam|) * ‖c‖ ≤ M := by
      refine le_trans ?_ (hM n)
      rw [integral_congr_ae ((ae_restrict_of_ae hc).mono fun x hx ↦
        show ‖A x‖ = ‖Real.exp (lam * x) • c‖ by rw [hx])]
      have hle : ∀ x ∈ Icc n (n + 1), Real.exp (lam * n - |lam|) * ‖c‖ ≤
          ‖Real.exp (lam * x) • c‖ := fun x hx ↦ by
        rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
        gcongr
        have : |lam * (x - n)| ≤ |lam| := by
          rw [abs_mul]
          exact mul_le_of_le_one_right (abs_nonneg _)
            (abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩)
        linarith [neg_abs_le (lam * (x - n))]
      have := setIntegral_ge_of_const_le (μ := volume) measurableSet_Icc (by simp) hle
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul
          continuous_const).norm.integrableOn_Icc
      simpa [Real.volume_Icc] using this
    have hc' : 0 < ‖c‖ := norm_pos_iff.2 hne
    have := hbound ((|lam| + Real.log ((|M| + 1) / ‖c‖)) / lam)
    rw [mul_div_cancel₀ _ hlam, add_sub_cancel_left,
      Real.exp_log (div_pos (by positivity) hc'), div_mul_cancel₀ _ hc'.ne'] at this
    linarith [le_abs_self M]
  filter_upwards [hc] with x hx
  rw [hx, hc0, smul_zero, Pi.zero_apply]

end MeasureTheory.LocallyIntegrable

namespace TauCeti

open MeasureTheory Set Filter Topology _root_.intervalIntegral
open scoped ContDiff

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- **The du Bois-Reymond lemma** for continuous functions. A function continuous on an open
interval whose pairing with the derivative of every test function on the interval vanishes,
`∫ x, deriv ψ x • f x = 0`, is constant on the interval. -/
theorem _root_.ContinuousOn.exists_eqOn_const_Ioo_of_integral_deriv_smul_eq_zero {a b : ℝ}
    {f : ℝ → F} (hf : ContinuousOn f (Ioo a b))
    (h : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → tsupport ψ ⊆ Ioo a b → ∫ x, deriv ψ x • f x = 0) :
    ∃ c : F, EqOn f (fun _ ↦ c) (Ioo a b) := by
  have hf' := hf.locallyIntegrableOn (μ := volume) measurableSet_Ioo
  obtain ⟨c, hc⟩ := hf'.exists_ae_eq_const_Ioo_of_integral_deriv_smul_eq_zero h
  exact ⟨c, Measure.eqOn_open_of_ae_eq hc isOpen_Ioo hf continuousOn_const⟩

/-- For a nonnegative bump `β` of integral one vanishing outside `(-r, r)` and `x ≤ y`, the
difference `ψ t = B (t - x) - B (t - y)` of translates of the primitive `B` of `β` is a
nonnegative smooth function supported in `[x - r, y + r]` with `ψ' t = β (t - x) - β (t - y)`. -/
private lemma exists_nonneg_deriv_eq_sub_bump {β : ℝ → ℝ} {r : ℝ}
    (hβ : ContDiff ℝ ∞ β)
    (hβnn : ∀ t, 0 ≤ β t) (hβ0 : ∀ t, r ≤ |t| → β t = 0) (hβ1 : ∫ t, β t = 1) {x y : ℝ}
    (hxy : x ≤ y) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ (∀ t, 0 ≤ ψ t) ∧ tsupport ψ ⊆ Icc (x - r) (y + r) ∧
      ∀ t, deriv ψ t = β (t - x) - β (t - y) := by
  -- `0 < r`, since otherwise `β` vanishes identically, contradicting `∫ β = 1`.
  have hr : 0 < r := by
    by_contra! hr
    simp [fun t ↦ hβ0 t (hr.trans (abs_nonneg t))] at hβ1
  -- The primitive `B` of `β`: monotone, `0` on `(-∞, -r]` and `1` on `[r, ∞)`.
  set B : ℝ → ℝ := fun t ↦ ∫ s in (-r)..t, β s with hB_def
  have hBderiv : ∀ t, HasDerivAt B (β t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (hβ.continuous.intervalIntegrable _ _)
      (hβ.continuous.stronglyMeasurableAtFilter _ _) hβ.continuous.continuousAt
  have hderivB : deriv B = β := funext fun t ↦ (hBderiv t).deriv
  have hB : ContDiff ℝ ∞ B := contDiff_infty_iff_deriv.mpr
    ⟨fun t ↦ (hBderiv t).differentiableAt, hderivB ▸ hβ⟩
  have hBmono : Monotone B := monotone_of_deriv_nonneg (fun t ↦ (hBderiv t).differentiableAt)
    fun t ↦ (hBderiv t).deriv ▸ hβnn t
  have hBleft : ∀ t, t ≤ -r → B t = 0 := by
    intro t ht
    simp only [hB_def]
    refine (intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun s hs ↦ ?_).trans
      intervalIntegral.integral_zero
    rw [uIcc_of_ge ht] at hs
    exact hβ0 s (le_abs.mpr (Or.inr (by linarith [hs.2])))
  have hBright : ∀ t, r ≤ t → B t = 1 := by
    intro t ht
    simp only [hB_def]
    rw [intervalIntegral.integral_of_le (by linarith),
      setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs ↦ ?_, hβ1]
    rw [mem_Ioc, not_and_or, not_lt, not_le] at hs
    exact hβ0 s (le_abs.mpr (by grind))
  refine ⟨fun t ↦ B (t - x) - B (t - y),
    (hB.comp (contDiff_id.sub contDiff_const)).sub (hB.comp (contDiff_id.sub contDiff_const)),
    fun t ↦ sub_nonneg.mpr (hBmono (by linarith)), ?_, fun t ↦ ?_⟩
  · refine closure_minimal (fun t ht ↦ ⟨?_, ?_⟩) isClosed_Icc
    · by_contra h'
      exact ht (by simp [hBleft (t - x) (by linarith), hBleft (t - y) (by linarith)])
    · by_contra h'
      exact ht (by simp [hBright (t - x) (by linarith), hBright (t - y) (by linarith)])
  · exact (((hBderiv _).comp t ((hasDerivAt_id t).sub_const x)).sub
      ((hBderiv _).comp t ((hasDerivAt_id t).sub_const y))).deriv.trans (by simp)

/-- For a nonnegative bump `β` of integral one vanishing outside `(-r, r)`, and `f` continuous on
an open set containing `[z - r, z + r]` and within `η` of `f z` on `(z - r, z + r)`, the average
`∫ t, β (t - z) * f t` is within `η` of `f z`. -/
private lemma integral_bump_mul_mem_Icc {β f : ℝ → ℝ} {r z η : ℝ} {U : Set ℝ}
    (hβ : Continuous β) (hβnn : ∀ t, 0 ≤ β t) (hβ0 : ∀ t, r ≤ |t| → β t = 0)
    (hβ1 : ∫ t, β t = 1) (hf : ContinuousOn f U) (hU : IsOpen U) (hzU : Icc (z - r) (z + r) ⊆ U)
    (hfz : ∀ t, |t - z| < r → |f t - f z| < η) :
    Integrable (fun t ↦ β (t - z) * f t) ∧ ∫ t, β (t - z) * f t ∈ Icc (f z - η) (f z + η) := by
  have hts : tsupport (fun t ↦ β (t - z)) ⊆ Icc (z - r) (z + r) := by
    refine closure_minimal (fun t ht ↦ ?_) isClosed_Icc
    rw [← Real.closedBall_eq_Icc, Metric.mem_closedBall, Real.dist_eq]
    exact (not_le.mp (mt (hβ0 _) ht)).le
  have hcs : HasCompactSupport fun t ↦ β (t - z) :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hts
  have hcont : Continuous fun t ↦ β (t - z) * f t :=
    ((hβ.comp (continuous_sub_right z)).continuousOn.mul hf).continuous_of_tsupport_subset hU
      ((tsupport_mul_subset_left).trans (hts.trans hzU))
  have hI : Integrable fun t ↦ β (t - z) * f t :=
    hcont.integrable_of_hasCompactSupport hcs.mul_right
  have hβz : Integrable fun t ↦ β (t - z) :=
    (hβ.comp (continuous_sub_right z)).integrable_of_hasCompactSupport hcs
  have hconst : ∀ c, ∫ t, β (t - z) * c = c := fun c ↦ by
    rw [MeasureTheory.integral_mul_const, integral_sub_right_eq_self, hβ1, one_mul]
  -- Pointwise, `β (t - z) * f t` lies between `β (t - z) * (f z ∓ η)`.
  have hpt : ∀ t, |β (t - z) * f t - β (t - z) * f z| ≤ β (t - z) * η := fun t ↦ by
    by_cases ht : |t - z| < r
    · rw [← mul_sub, abs_mul, abs_of_nonneg (hβnn _)]
      exact mul_le_mul_of_nonneg_left (hfz t ht).le (hβnn _)
    · simp [hβ0 _ (not_lt.mp ht)]
  refine ⟨hI, ?_, ?_⟩
  · conv_lhs => rw [← hconst (f z - η)]
    refine integral_mono (hβz.mul_const _) hI fun t ↦ ?_
    have := (abs_le.mp (hpt t)).1
    simp only [mul_sub]
    linarith
  · conv_rhs => rw [← hconst (f z + η)]
    refine integral_mono hI (hβz.mul_const _) fun t ↦ ?_
    have := (abs_le.mp (hpt t)).2
    simp only [mul_add]
    linarith

/-- **The monotone du Bois-Reymond lemma.** A real function continuous on an open interval whose
distributional derivative is nonnegative, in the sense that `∫ x, deriv ψ x * f x ≤ 0` for every
nonnegative test function `ψ` on the interval, is monotone on the interval. -/
theorem _root_.ContinuousOn.monotoneOn_of_integral_deriv_mul_nonpos {a b : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Ioo a b))
    (h : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → tsupport ψ ⊆ Ioo a b → (∀ x, 0 ≤ ψ x) →
      ∫ x, deriv ψ x * f x ≤ 0) :
    MonotoneOn f (Ioo a b) := by
  intro x hx y hy hxy
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  -- A radius `r` such that, near `x` and near `y`, `f` stays within `η / 2` of its value at the
  -- centre, and the closed `r`-neighbourhoods of `x` and `y` lie in the interval.
  have hnear : ∀ z ∈ Ioo a b, ∃ r > 0, Icc (z - r) (z + r) ⊆ Ioo a b ∧
      ∀ t, |t - z| < r → |f t - f z| < η / 2 := by
    intro z hz
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp ((isOpen_Ioo.eventually_mem hz).and
      ((hf.continuousAt (isOpen_Ioo.mem_nhds hz)).eventually
        (Metric.ball_mem_nhds _ (half_pos hη))))
    refine ⟨ε / 2, half_pos hε, fun t ht ↦ (hball ?_).1, fun t ht ↦ ?_⟩
    · rw [Real.dist_eq, abs_sub_lt_iff]
      constructor <;> linarith [ht.1, ht.2]
    · simpa [Real.dist_eq] using (hball (by rw [Real.dist_eq]; linarith)).2
  obtain ⟨rx, hrx, hxsub, hfx⟩ := hnear x hx
  obtain ⟨ry, hry, hysub, hfy⟩ := hnear y hy
  set r := min rx ry
  have hr : 0 < r := lt_min hrx hry
  have hrx' : r ≤ rx := min_le_left _ _
  have hry' : r ≤ ry := min_le_right _ _
  -- A nonnegative bump `β` of integral one vanishing outside `(-r, r)`.
  let β₀ : ContDiffBump (0 : ℝ) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  set β : ℝ → ℝ := β₀.normed volume with hβ_def
  have hβ0 : ∀ t, r ≤ |t| → β t = 0 := fun t ht ↦ Function.notMem_support.mp <| by
    simpa [hβ_def, β₀.support_normed_eq] using ht
  obtain ⟨ψ, hψ, hψnn, hψs, hψd⟩ := exists_nonneg_deriv_eq_sub_bump β₀.contDiff_normed
    β₀.nonneg_normed hβ0 β₀.integral_normed hxy
  obtain ⟨hIx, hx1, -⟩ := integral_bump_mul_mem_Icc β₀.continuous_normed β₀.nonneg_normed hβ0
    β₀.integral_normed hf isOpen_Ioo
    ((Icc_subset_Icc (by linarith) (by linarith)).trans hxsub) fun t ht ↦ hfx t (by linarith)
  obtain ⟨hIy, -, hy2⟩ := integral_bump_mul_mem_Icc β₀.continuous_normed β₀.nonneg_normed hβ0
    β₀.integral_normed hf isOpen_Ioo
    ((Icc_subset_Icc (by linarith) (by linarith)).trans hysub) fun t ht ↦ hfy t (by linarith)
  have h0 := h ψ hψ (hψs.trans (Icc_subset_Ioo
    (hxsub ⟨by linarith, by linarith⟩).1 (hysub ⟨by linarith, by linarith⟩).2)) hψnn
  simp_rw [hψd, sub_mul] at h0
  rw [integral_sub hIx hIy] at h0
  linarith

/-- **Fundamental lemma of the calculus of variations on a closed interval.** If `f : ℝ → F` is
continuous on `[a, b]` (`a < b`) and `∫ t in a..b, ψ t • f t = 0` for every smooth `ψ` with
`tsupport ψ ⊆ Ioo a b`, then `f = 0` on `[a, b]`. -/
theorem _root_.ContinuousOn.eqOn_zero_Icc_of_integral_smul_eq_zero {a b : ℝ} (hab : a < b)
    {f : ℝ → F} (hf : ContinuousOn f (Icc a b))
    (h : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → tsupport ψ ⊆ Ioo a b → ∫ t in a..b, ψ t • f t = 0) :
    EqOn f 0 (Icc a b) := by
  have hae := isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    ((hf.mono Ioo_subset_Icc_self).locallyIntegrableOn measurableSet_Ioo) fun ψ hψ _ hψs ↦
      (_root_.intervalIntegral.integral_eq_integral_of_support_subset
        ((Function.support_smul_subset_left ψ f).trans
          ((subset_tsupport _).trans (hψs.trans Ioo_subset_Ioc_self)))).symm.trans (h ψ hψ hψs)
  exact (Measure.eqOn_open_of_ae_eq ((ae_restrict_iff' measurableSet_Ioo).mpr hae) isOpen_Ioo
    (hf.mono Ioo_subset_Icc_self) continuousOn_const).of_subset_closure hf continuousOn_const
      Ioo_subset_Icc_self (closure_Ioo hab.ne).ge

/-- **Weak-derivative `C¹` regularity on a closed interval.** If `f, g : ℝ → F` are continuous on
`[a, b]` and `∫ t in a..b, (deriv ψ t • f t + ψ t • g t) = 0` for every smooth `ψ` with
`tsupport ψ ⊆ Ioo a b`, then `f` is `C¹` on `[a, b]`. -/
theorem _root_.ContinuousOn.contDiffOn_one_Icc_of_integral_deriv_smul_add_eq_zero {a b : ℝ}
    {f g : ℝ → F} (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (h : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → tsupport ψ ⊆ Ioo a b →
      ∫ t in a..b, (deriv ψ t • f t + ψ t • g t) = 0) :
    ContDiffOn ℝ 1 f (Icc a b) := by
  rcases le_or_gt b a with hba | hab
  · exact fun x hx ↦ (subsingleton_Icc_of_ge hba).eq_singleton_of_mem hx ▸
      contDiffWithinAt_singleton
  obtain ⟨g', hg', hgf⟩ := hg.exists_continuous_eqOn_Icc
  set G : ℝ → F := fun t ↦ ∫ s in a..t, g' s
  have hGd (t : ℝ) : HasDerivAt G (g' t) t := integral_hasDerivAt_right (hg'.intervalIntegrable _ _)
    hg'.aestronglyMeasurable.stronglyMeasurableAtFilter hg'.continuousAt
  have hG : ContDiff ℝ 1 G := contDiff_one_iff_deriv.mpr
    ⟨fun t ↦ (hGd t).differentiableAt, (funext fun t ↦ (hGd t).deriv) ▸ hg'⟩
  have hdb : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → tsupport ψ ⊆ Ioo a b →
      ∫ t, deriv ψ t • (f t - G t) = 0 := fun ψ hψ hψs ↦ by
    have hdψ : Continuous (deriv ψ) := (contDiff_infty_iff_deriv.mp hψ).2.continuous
    have hdf : IntervalIntegrable (fun t ↦ deriv ψ t • f t) volume a b :=
      (hdψ.continuousOn.smul (uIcc_of_le hab.le ▸ hf)).intervalIntegrable
    have hdG : IntervalIntegrable (fun t ↦ deriv ψ t • G t) volume a b :=
      (hdψ.smul hG.continuous).intervalIntegrable a b
    have hψg : IntervalIntegrable (fun t ↦ ψ t • g t) volume a b :=
      (hψ.continuous.continuousOn.smul (uIcc_of_le hab.le ▸ hg)).intervalIntegrable
    have hibp : ∫ t in a..b, deriv ψ t • G t = -∫ t in a..b, ψ t • g t := by
      rw [TauCeti.intervalIntegral.integral_deriv_smul_primitive_eq_sub_of_le hab.le
        (hψ.of_le (by simp)) (hg'.intervalIntegrable a b),
        image_eq_zero_of_notMem_tsupport fun hm ↦ (hψs hm).2.ne rfl, zero_smul, zero_sub]
      exact congrArg Neg.neg (_root_.intervalIntegral.integral_congr fun t ht ↦ by
        rw [hgf (uIcc_of_le hab.le ▸ ht)])
    refine (_root_.intervalIntegral.integral_eq_integral_of_support_subset
      ((Function.support_smul_subset_left (deriv ψ) (f - G)).trans ((subset_tsupport _).trans
        (tsupport_deriv_subset.trans (hψs.trans Ioo_subset_Ioc_self))))).symm.trans ?_
    simp only [Pi.smul_apply', Pi.sub_apply, smul_sub]
    rw [_root_.intervalIntegral.integral_sub hdf hdG, hibp, sub_neg_eq_add,
      ← _root_.intervalIntegral.integral_add hdf hψg]
    exact h ψ hψ hψs
  obtain ⟨c, hc⟩ := ((hf.sub hG.continuous.continuousOn).mono
    Ioo_subset_Icc_self).exists_eqOn_const_Ioo_of_integral_deriv_smul_eq_zero hdb
  exact ((contDiff_const (c := c)).add hG).contDiffOn.congr fun t ht ↦ sub_eq_iff_eq_add.mp <|
    hc.of_subset_closure (hf.sub hG.continuous.continuousOn) continuousOn_const
      Ioo_subset_Icc_self (closure_Ioo hab.ne).ge ht

/-! ### Second-order equations with Cauchy data at the left endpoint -/

section CauchyData

open MeasureTheory Set Filter Topology _root_.intervalIntegral
open scoped ContDiff

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- The second primitive `θ(t) = t ∫_T^t g - ∫_T^t s g(s) ds = ∫_t^T (s - t) g(s) ds` of a
continuous `g` has derivative `∫_T^t g`. -/
private theorem hasDerivAt_mul_integral_sub_integral_mul {g : ℝ → ℝ} (hg : Continuous g)
    (T t : ℝ) :
    HasDerivAt (fun t ↦ t * (∫ s in T..t, g s) - ∫ s in T..t, s * g s) (∫ s in T..t, g s) t := by
  have h1 := (hg.integral_hasStrictDerivAt T t).hasDerivAt
  have h2 : HasDerivAt (fun u ↦ ∫ s in T..u, s * g s) (t * g t) t :=
    ((continuous_id.mul hg).integral_hasStrictDerivAt T t).hasDerivAt
  convert ((hasDerivAt_id' t).fun_mul h1).fun_sub h2 using 1
  ring

/-- The second primitive `θ(t) = ∫_t^T (s - t) g(s) ds` of a continuous `g` is `C²`, vanishes with
its derivative at `T`, and has second derivative `g`. -/
private theorem contDiff_two_mul_integral_sub_integral_mul {g : ℝ → ℝ} (hg : Continuous g)
    (T : ℝ) :
    ContDiff ℝ 2 (fun t ↦ t * (∫ s in T..t, g s) - ∫ s in T..t, s * g s) ∧
      deriv (fun t ↦ t * (∫ s in T..t, g s) - ∫ s in T..t, s * g s) T = 0 ∧
      deriv (deriv (fun t ↦ t * (∫ s in T..t, g s) - ∫ s in T..t, s * g s)) = g := by
  have hd : deriv (fun t ↦ t * (∫ s in T..t, g s) - ∫ s in T..t, s * g s) =
      fun t ↦ ∫ s in T..t, g s :=
    funext fun t ↦ (hasDerivAt_mul_integral_sub_integral_mul hg T t).deriv
  refine ⟨contDiff_succ_iff_deriv (n := 1).2 ⟨fun t ↦
    (hasDerivAt_mul_integral_sub_integral_mul hg T t).differentiableAt, by simp,
    hd ▸ hg.contDiff_one_primitive T⟩, by rw [hd]; simp, ?_⟩
  rw [hd]
  exact funext (hg.deriv_integral g T)

/-- The second primitive `t ∫_T^t g - ∫_T^t s g(s) ds` is `∫_t^T (s - t) g(s) ds`. -/
private theorem mul_integral_sub_integral_mul_eq_integral {g : ℝ → ℝ} (hg : Continuous g)
    (T t : ℝ) :
    t * (∫ s in T..t, g s) - ∫ s in T..t, s * g s = ∫ s in t..T, (s - t) * g s := by
  rw [integral_symm t T, integral_symm t T]
  simp_rw [sub_mul]
  rw [_root_.intervalIntegral.integral_sub (f := fun x ↦ x * g x) (g := fun x ↦ t * g x)
    ((continuous_id.mul hg).intervalIntegrable _ _)
    ((continuous_const.mul hg).intervalIntegrable _ _), _root_.intervalIntegral.integral_const_mul]
  ring

omit [CompleteSpace F] in
/-- On `[0, T]`, the integral of `(s - t) b(t)` over the `t ∈ [0, T]` with `t ≤ s` is the integral
over `(0, s]`. -/
private theorem setIntegral_indicator_Iic_eq {b : ℝ → F} {T s : ℝ} (hs : s ∈ Icc 0 T) :
    ∫ t in Icc 0 T, (Iic s).indicator (fun t ↦ (s - t) • b t) t =
      ∫ t in Ioc 0 s, (s - t) • b t := by
  have hI : Icc 0 T ∩ Iic s = Icc 0 s := by
    ext x
    simp only [mem_inter_iff, mem_Icc, mem_Iic]
    exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.trans hs.2⟩, h.2⟩⟩
  rw [setIntegral_indicator measurableSet_Iic, hI, integral_Icc_eq_integral_Ioc]

omit [CompleteSpace F] in
/-- The kernel `(t, s) ↦ 1_{t ≤ s} (s - t) b(t)` is integrable on `[0, T]²`. -/
private theorem integrable_indicator_sub_smul {b : ℝ → F} {T : ℝ}
    (hb : IntegrableOn b (Icc 0 T)) :
    Integrable (fun p : ℝ × ℝ ↦ (Iic p.2).indicator (fun t ↦ (p.2 - t) • b t) p.1)
      ((volume.restrict (Icc 0 T)).prod (volume.restrict (Icc 0 T))) := by
  have hmem : ∀ᵐ p ∂(volume.restrict (Icc 0 T)).prod (volume.restrict (Icc 0 T)),
      p ∈ Icc 0 T ×ˢ Icc 0 T := by
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)
  have heq : (fun p : ℝ × ℝ ↦ (Iic p.2).indicator (fun t ↦ (p.2 - t) • b t) p.1) =
      {p : ℝ × ℝ | p.1 ≤ p.2}.indicator fun p ↦ (p.2 - p.1) • b p.1 := by
    ext p
    simp [indicator_apply]
  refine Integrable.mono' ((hb.norm.const_mul T).comp_fst _) ?_ ?_
  · rw [heq]
    exact (((continuous_snd.sub continuous_fst).aestronglyMeasurable).smul
      hb.aestronglyMeasurable.comp_fst).indicator (measurableSet_le measurable_fst measurable_snd)
  · filter_upwards [hmem] with p hp
    rw [norm_indicator_eq_indicator_norm]
    refine indicator_apply_le' (fun ht ↦ ?_)
      (fun _ ↦ mul_nonneg (hp.1.1.trans hp.1.2) (norm_nonneg _))
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 (mem_Iic.1 ht))]
    exact mul_le_mul_of_nonneg_right (by linarith [hp.1.1, hp.2.2]) (norm_nonneg _)

/-- **Fubini for the second primitive.** For a continuous `g` and `b` integrable on `[0, T]`,
`∫_0^T θ(t) b(t) dt = ∫_0^T g(s) ∫_{(0,s]} (s - t) b(t) dt ds`, where
`θ(t) = ∫_t^T (s - t) g(s) ds`. -/
private theorem setIntegral_mul_integral_sub_integral_mul_smul_eq {g : ℝ → ℝ} (hg : Continuous g)
    {b : ℝ → F} {T : ℝ} (hb : IntegrableOn b (Icc 0 T)) :
    ∫ t in Icc 0 T, (t * (∫ s in T..t, g s) - ∫ s in T..t, s * g s) • b t =
      ∫ s in Icc 0 T, g s • ∫ t in Ioc 0 s, (s - t) • b t := by
  rcases lt_or_ge T 0 with hT | hT
  · simp [Icc_eq_empty (not_le.2 hT)]
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hg.continuousOn (s := Icc 0 T))
  -- The integrand `g(s) (s - t) b(t)` is integrable on the square `[0, T]²`.
  have hG : IntegrableOn (Function.uncurry fun s t ↦ g s • ((s - t) • b t))
      (uIcc 0 T ×ˢ uIcc 0 T) := by
    have hmem : ∀ᵐ p ∂(volume.restrict (Icc 0 T)).prod (volume.restrict (Icc 0 T)),
        p ∈ Icc 0 T ×ˢ Icc 0 T := by
      rw [Measure.prod_restrict]
      exact ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)
    rw [uIcc_of_le hT, IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    refine Integrable.mono' ((hb.norm.const_mul (C * T)).comp_snd _) ?_ ?_
    · exact (hg.comp continuous_fst).aestronglyMeasurable.smul
        ((continuous_fst.sub continuous_snd).aestronglyMeasurable.smul
          hb.aestronglyMeasurable.comp_snd)
    · filter_upwards [hmem] with p hp
      have habs : |p.1 - p.2| ≤ T :=
        abs_sub_le_iff.2 ⟨by linarith [hp.1.2, hp.2.1], by linarith [hp.1.1, hp.2.2]⟩
      simp only [Function.uncurry_def, norm_smul, Real.norm_eq_abs]
      calc ‖g p.1‖ * (|p.1 - p.2| * ‖b p.2‖) ≤ C * (T * ‖b p.2‖) :=
            mul_le_mul (hC _ hp.1) (mul_le_mul_of_nonneg_right habs (norm_nonneg _))
              (by positivity) ((norm_nonneg _).trans (hC _ hp.1))
        _ = C * T * ‖b p.2‖ := by ring
  rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc, ← integral_of_le hT,
    ← integral_of_le hT]
  calc ∫ t in 0..T, (t * (∫ s in T..t, g s) - ∫ s in T..t, s * g s) • b t
      = ∫ t in 0..T, ∫ s in t..T, g s • ((s - t) • b t) :=
        _root_.intervalIntegral.integral_congr fun t _ ↦ by
          rw [mul_integral_sub_integral_mul_eq_integral hg,
            ← _root_.intervalIntegral.integral_smul_const]
          exact _root_.intervalIntegral.integral_congr fun s _ ↦ by
            simp only [smul_smul, mul_comm]
    _ = ∫ s in 0..T, ∫ t in 0..s, g s • ((s - t) • b t) :=
        (integral_integral_swap_triangle hG).symm
    _ = ∫ s in 0..T, g s • ∫ t in Ioc 0 s, (s - t) • b t :=
        _root_.intervalIntegral.integral_congr fun s hs ↦ by
          rw [_root_.intervalIntegral.integral_smul,
            integral_of_le (uIcc_of_le hT ▸ hs).1]

/-- **Weak solutions of `a'' = b` with zero Cauchy data at the left endpoint.** Let `a, b` be
integrable on `[0, T]`. If

`∫_{[0,T]} θ''(t) a(t) dt = ∫_{[0,T]} θ(t) b(t) dt`

for every `C²` function `θ` with `θ(T) = θ'(T) = 0`, then for almost every `t ∈ [0, T]`,

`a(t) = ∫_{(0,t]} (t - s) b(s) ds`.

The test functions are not required to vanish near `0`: this is what imposes the Cauchy data
`a(0) = a'(0) = 0`, which enter the weak formulation through the boundary terms
`θ(0) a'(0) - θ'(0) a(0)` of the integration by parts. -/
theorem ae_eq_setIntegral_sub_smul_of_forall_setIntegral_deriv_deriv_smul_eq {a b : ℝ → F}
    {T : ℝ} (ha : IntegrableOn a (Icc 0 T)) (hb : IntegrableOn b (Icc 0 T))
    (h : ∀ θ : ℝ → ℝ, ContDiff ℝ 2 θ → θ T = 0 → deriv θ T = 0 →
      ∫ t in Icc 0 T, deriv (deriv θ) t • a t = ∫ t in Icc 0 T, θ t • b t) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T), a t = ∫ s in Ioc 0 t, (t - s) • b s := by
  set A : ℝ → F := fun t ↦ ∫ s in Ioc 0 t, (t - s) • b s
  -- `A` is integrable on `[0, T]`, as a partial integral of an integrable kernel.
  have hA : IntegrableOn A (Icc 0 T) := by
    refine (integrable_indicator_sub_smul hb).integral_prod_right.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    exact setIntegral_indicator_Iic_eq hs
  -- `a - A` vanishes against every test function on `(0, T)`.
  have key : ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ Ioo 0 T →
      ∫ x, g x • (a x - A x) = 0 := by
    intro g hg _ hgs
    obtain ⟨hθ, hθ'T, hθ''⟩ := contDiff_two_mul_integral_sub_integral_mul hg.continuous T
    have hθ := h _ hθ (by simp) hθ'T
    rw [hθ'', setIntegral_mul_integral_sub_integral_mul_smul_eq hg.continuous hb] at hθ
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      rw [image_eq_zero_of_notMem_tsupport fun hm ↦ hx (Ioo_subset_Icc_self (hgs hm)), zero_smul]]
    simp_rw [smul_sub]
    rw [MeasureTheory.integral_sub (ha.continuousOn_smul hg.continuous.continuousOn isCompact_Icc)
      (hA.continuousOn_smul hg.continuous.continuousOn isCompact_Icc), hθ, sub_self]
  have h0 := isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (((ha.sub hA).mono_set Ioo_subset_Icc_self).locallyIntegrableOn) key
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc, ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [h0] with x hx hxI
  exact sub_eq_zero.1 (hx hxI)

end CauchyData

end TauCeti
