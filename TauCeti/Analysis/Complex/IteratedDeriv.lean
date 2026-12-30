/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Normed.Group.FunctionSeries
import TauCeti.Analysis.Calculus.Deriv.Slope
import TauCeti.Analysis.Calculus.IteratedDeriv.Basic
import TauCeti.Analysis.Calculus.IteratedDeriv.Leibniz
import Mathlib.Analysis.Calculus.Deriv.Inverse
import TauCeti.Analysis.Complex.Basic

/-!
# Iterated derivatives of holomorphic functions and series of one complex variable

This file records that every iterated derivative of a complex differentiable function
`g : ℂ → E` is again complex differentiable (`Differentiable.iteratedDeriv`), the iterated form of
Mathlib's `Differentiable.deriv`. For `f : ℂ → ℂ` holomorphic on an open set, the iterated
derivatives of the real function `x ↦ Re f(x)` on the real line are the real parts of the complex
ones (`DifferentiableOn.iteratedDeriv_re_comp_ofReal`, and
`Differentiable.iteratedDeriv_re_comp_ofReal` for entire `f`). If the `(e + 1)`-th derivative
of an entire function `h` vanishes, so does the `e`-th derivative of `dslope h ζ`
(`Differentiable.iteratedDeriv_dslope_eq_zero`): dividing a polynomial by a linear factor lowers
its degree. It also computes the norms of the real iterated derivatives of the powers `z ^ m`
(`TauCeti.Complex.norm_iteratedFDeriv_pow`).

On an open set `U`, the iterated derivatives over any field below `ℂ`, such as `ℝ`, of a map
holomorphic on `U` are the restrictions of scalars of its complex iterated derivatives
(`DifferentiableOn.iteratedFDeriv_eq_restrictScalars`). Moreover, a function holomorphic on an
open subset `U ⊆ ℂ` that agrees with `(g · : ℂ)` on a real subset restricts to a `C^n` real
function `g` whose real iterated derivatives coerce to its complex iterated derivatives
(`DifferentiableOn.contDiffOn_ofReal`, `DifferentiableOn.iteratedDeriv_comp_ofReal`,
`DifferentiableOn.iteratedDeriv_ofReal`). At a real point where `F` is analytic, the restriction
`x ↦ F x` has first and second derivatives `F′`, `F′′`
(`AnalyticAt.hasDerivAt_and_hasDerivAt_deriv_comp_ofReal`). For any real function `g`, the iterated
derivatives within a set of `t ↦ (g t : ℂ)` are the coercions of those of `g`
(`TauCeti.iteratedDerivWithin_ofReal_comp`). Along a line `y ↦ a + y b` on which the complex
derivatives of `h` below order `k` are differentiable, the real `k`-th derivative of
`y ↦ h (a + y b)` is `b ^ k` times the complex one
(`TauCeti.iteratedDeriv_comp_const_add_ofReal_mul`); for `b = i` this restricts `h` to a vertical
line. Weierstrass's theorem upgrades locally
uniform convergence of holomorphic maps on `U` to locally uniform convergence of all iterated
derivatives (`TendstoLocallyUniformlyOn.iteratedDeriv`), and hence of all real iterated derivatives
(`TendstoLocallyUniformlyOn.iteratedFDeriv`). It also records the resulting Weierstrass M-test
formulas for differentiating holomorphic series (`Complex.hasDerivAt_tsum_of_summable_norm`,
`Complex.hasSum_iteratedDeriv_of_summable_norm`).

For a family `f t` of maps holomorphic on `U`, depending on a real variable `t` with derivative
`f' t` in `t`, Weierstrass's theorem applied to the difference quotients
`(t - x)⁻¹ (f t - f x)`, which are holomorphic on `U` (`TauCeti.eventually_differentiableOn_slope`),
shows that `f' x` is again holomorphic on `U` and that the complex derivatives of `f t` are
differentiable in `t` at `x`, with derivatives those of `f' x`, provided `f' t` converges to `f' x`
uniformly on `U`
(`TauCeti.differentiableOn_of_hasDerivAt_of_tendstoUniformlyOn`,
`TauCeti.hasDerivAt_iteratedDeriv_of_tendstoUniformlyOn`). No joint regularity in `t` and the
complex variable is assumed.
-/

public section

open scoped ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- An iterated derivative of a complex differentiable function `g : ℂ → E` is complex
differentiable. This is the iterated form of `Differentiable.deriv`. -/
theorem Differentiable.iteratedDeriv {g : ℂ → E} (hg : Differentiable ℂ g) (k : ℕ) :
    Differentiable ℂ (iteratedDeriv k g) :=
  (hg.contDiff (n := ⊤)).differentiable_iteratedDeriv k (by simp)

/-- **Iterated derivatives on the real line.** For `f : ℂ → ℂ` holomorphic on an open set `U`
and a real `x` with `(x : ℂ) ∈ U`, the `k`-th derivative at `x` of the real function
`y ↦ Re f(y)` is the real part of the complex `k`-th derivative of `f` at `x`. -/
theorem DifferentiableOn.iteratedDeriv_re_comp_ofReal {f : ℂ → ℂ} {U : Set ℂ}
    (hf : DifferentiableOn ℂ f U) (hU : IsOpen U) (k : ℕ) {x : ℝ} (hx : (x : ℂ) ∈ U) :
    _root_.iteratedDeriv k (fun y : ℝ => (f y).re) x = (_root_.iteratedDeriv k f x).re := by
  have hV : IsOpen ((↑) ⁻¹' U : Set ℝ) := hU.preimage Complex.continuous_ofReal
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    have heq : _root_.iteratedDeriv k (fun y : ℝ => (f y).re) =ᶠ[nhds x]
        fun y : ℝ => (_root_.iteratedDeriv k f y).re :=
      Filter.eventually_of_mem (hV.mem_nhds hx) fun y hy => ih hy
    have hd : HasDerivAt (_root_.iteratedDeriv k f) (_root_.iteratedDeriv (k + 1) f x) x := by
      rw [iteratedDeriv_succ, iteratedDeriv_eq_iterate]
      exact (((hf.analyticOnNhd hU).iterated_deriv k) x hx).differentiableAt.hasDerivAt
    rw [iteratedDeriv_succ, heq.deriv_eq, hd.real_of_complex.deriv]

/-- **Iterated derivatives on the real line.** For an entire function `f : ℂ → ℂ`, the `k`-th
derivative of the real function `x ↦ Re f(x)` is the real part of the complex `k`-th derivative
of `f` at `x`. -/
theorem Differentiable.iteratedDeriv_re_comp_ofReal {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (k : ℕ) :
    _root_.iteratedDeriv k (fun x : ℝ => (f x).re) =
      fun x : ℝ => (_root_.iteratedDeriv k f x).re :=
  funext fun _ => hf.differentiableOn.iteratedDeriv_re_comp_ofReal isOpen_univ k trivial

/-- **Dividing out a root lowers the degree.** If the `(e + 1)`-th derivative of an entire
function `h : ℂ → E` vanishes, that is, if `h` is a polynomial of degree at most `e`, then the
`e`-th derivative of `dslope h ζ` vanishes: `dslope h ζ` is a polynomial of degree less than `e`.
-/
theorem Differentiable.iteratedDeriv_dslope_eq_zero {h : ℂ → E} (hh : Differentiable ℂ h)
    {e : ℕ} (he : _root_.iteratedDeriv (e + 1) h = 0) (ζ : ℂ) :
    _root_.iteratedDeriv e (dslope h ζ) = 0 := by
  have hD : Differentiable ℂ (dslope h ζ) := fun z ↦ ((hh.analyticAt z).dslope ζ).differentiableAt
  -- The Taylor coefficients of `dslope h ζ` at `ζ` of order at least `e` are those of `h` of order
  -- at least `e + 1`, which vanish.
  have hcoeff (k : ℕ) : _root_.iteratedDeriv (k + e) (dslope h ζ) ζ = 0 := by
    have hshift := TauCeti.inv_factorial_smul_iteratedDeriv_pow_sub_smul 1 (k + e)
      ((hD.contDiff (n := ⊤)).contDiffAt.of_le le_top) (a := ζ)
    have hfun : (fun z ↦ (z - ζ) ^ 1 • dslope h ζ z) = fun z ↦ -h ζ + h z := by
      ext z
      rw [pow_one, sub_smul_dslope, neg_add_eq_sub]
    rw [hfun, iteratedDeriv_const_add (by omega), show 1 + (k + e) = k + (e + 1) by omega,
      ← TauCeti.iteratedDeriv_iteratedDeriv, he] at hshift
    simpa [Nat.factorial_ne_zero] using hshift.symm
  ext z
  rw [← Complex.taylorSeries_eq_of_entire (hD.iteratedDeriv e) ζ z]
  simp [TauCeti.iteratedDeriv_iteratedDeriv, hcoeff]

/-- On an open set `U`, the `k`-th iterated derivative over a field `𝕜` below `ℂ` of a map
holomorphic on `U` is the restriction of scalars of its complex `k`-th iterated derivative, which
is the multilinear map `(v₁, …, v_k) ↦ v₁ ⋯ v_k • iteratedDeriv k f z`. -/
theorem DifferentiableOn.iteratedFDeriv_eq_restrictScalars (𝕜 : Type*)
    [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ] [NormedSpace 𝕜 E] [IsScalarTower 𝕜 ℂ E]
    {f : ℂ → E} {U : Set ℂ} (hf : DifferentiableOn ℂ f U) (hU : IsOpen U) (k : ℕ) {z : ℂ}
    (hz : z ∈ U) :
    iteratedFDeriv 𝕜 k f z =
      (ContinuousMultilinearMap.piFieldEquiv ℂ (Fin k) E (iteratedDeriv k f z)).restrictScalars
        𝕜 := by
  rw [← ((hf.contDiffOn (n := k) hU).contDiffAt (hU.mem_nhds hz)).restrictScalars_iteratedFDeriv,
    iteratedFDeriv_eq_equiv_comp]
  rfl

/-- **Weierstrass's theorem for iterated derivatives.** If holomorphic maps `F n` converge to `f`
locally uniformly on an open set `U ⊆ ℂ`, then so do their iterated derivatives. This is the
iterated form of Mathlib's `TendstoLocallyUniformlyOn.deriv`. -/
theorem TendstoLocallyUniformlyOn.iteratedDeriv {ι : Type*} {l : Filter ι} {F : ι → ℂ → E}
    {f : ℂ → E} {U : Set ℂ} (hf : TendstoLocallyUniformlyOn F f l U)
    (hF : ∀ᶠ n in l, DifferentiableOn ℂ (F n) U) (hU : IsOpen U) (k : ℕ) :
    TendstoLocallyUniformlyOn (fun n => iteratedDeriv k (F n)) (iteratedDeriv k f) l U := by
  induction k generalizing F f with
  | zero => simpa using hf
  | succ k ih =>
    simp only [iteratedDeriv_succ']
    exact ih (hf.deriv hF hU) (hF.mono fun n hn => hn.deriv hU)

/-- **Weierstrass's theorem for real iterated derivatives.** If holomorphic maps `F n` converge
to `f` locally uniformly on an open set `U ⊆ ℂ`, then so do their iterated derivatives over any
field `𝕜` below `ℂ`; for `𝕜 = ℝ`, the convergence is `C^∞` on compact subsets of `U`. -/
theorem TendstoLocallyUniformlyOn.iteratedFDeriv (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    [NormedAlgebra 𝕜 ℂ] [NormedSpace 𝕜 E] [IsScalarTower 𝕜 ℂ E] {ι : Type*} {l : Filter ι}
    {F : ι → ℂ → E} {f : ℂ → E} {U : Set ℂ} (hf : TendstoLocallyUniformlyOn F f l U)
    (hF : ∀ᶠ n in l, DifferentiableOn ℂ (F n) U) (hU : IsOpen U) (k : ℕ) :
    TendstoLocallyUniformlyOn (fun n => iteratedFDeriv 𝕜 k (F n)) (iteratedFDeriv 𝕜 k f) l U := by
  rcases l.eq_or_neBot with rfl | _
  · exact fun _ _ _ _ => ⟨Set.univ, Filter.univ_mem, Filter.eventually_bot⟩
  have hT : UniformContinuous fun x : E =>
      (ContinuousMultilinearMap.piFieldEquiv ℂ (Fin k) E x).restrictScalars 𝕜 :=
    ((ContinuousMultilinearMap.restrictScalarsₗᵢ 𝕜).isometry.comp
      (ContinuousMultilinearMap.piFieldEquiv ℂ (Fin k) E).isometry).uniformContinuous
  have hf' := hf.differentiableOn hF hU
  refine ((hT.comp_tendstoLocallyUniformlyOn (hf.iteratedDeriv hF hU k)).congr_inseparable
    (hF.mono fun n hn z hz => .of_eq ?_)).congr_right fun z hz => ?_
  · exact (hn.iteratedFDeriv_eq_restrictScalars 𝕜 hU k hz).symm
  · exact (hf'.iteratedFDeriv_eq_restrictScalars 𝕜 hU k hz).symm

/-- A function holomorphic on an open set `U ⊆ ℂ` that agrees with `(g · : ℂ)` on a real subset
`s` with `(↑) '' s ⊆ U` restricts to a `C^n` real function `g` on `s`. -/
theorem DifferentiableOn.contDiffOn_ofReal {f : ℂ → ℂ} {g : ℝ → ℝ} {U : Set ℂ} {s : Set ℝ}
    {n : WithTop ℕ∞} (hf : DifferentiableOn ℂ f U) (hU : IsOpen U)
    (hmaps : Set.MapsTo ((↑) : ℝ → ℂ) s U) (hfg : ∀ x ∈ s, f (x : ℂ) = (g x : ℂ)) :
    ContDiffOn ℝ n g s := by
  have hf_cd : ContDiffOn ℝ n f U := (hf.contDiffOn hU).restrict_scalars ℝ
  have hcomp : ContDiffOn ℝ n (fun x : ℝ ↦ Complex.reCLM (f (Complex.ofRealCLM x))) s :=
    Complex.reCLM.contDiff.contDiffOn.comp
      (hf_cd.comp Complex.ofRealCLM.contDiff.contDiffOn hmaps) (Set.mapsTo_univ _ _)
  exact hcomp.congr fun x hx ↦ by
    simp only [Complex.reCLM_apply, Complex.ofRealCLM_apply, hfg x hx, Complex.ofReal_re]

/-- If `f : ℂ → E` is holomorphic on an open set `U ⊆ ℂ` and `(x : ℂ) ∈ U`, then the real
iterated derivative of `t ↦ f (t : ℂ)` at `x` equals the complex iterated derivative of `f` at
`x`. -/
theorem DifferentiableOn.iteratedDeriv_comp_ofReal {f : ℂ → E} {U : Set ℂ}
    (hf : DifferentiableOn ℂ f U) (hU : IsOpen U) (k : ℕ) {x : ℝ} (hx : (x : ℂ) ∈ U) :
    iteratedDeriv k (fun t : ℝ ↦ f (t : ℂ)) x = iteratedDeriv k f (x : ℂ) := by
  have hpre : IsOpen (Complex.ofRealCLM ⁻¹' U) := hU.preimage Complex.ofRealCLM.continuous
  have hcomp := Complex.ofRealCLM.iteratedFDerivWithin_comp_right
    ((hf.contDiffOn (n := k) hU).restrict_scalars ℝ) hU.uniqueDiffOn hpre.uniqueDiffOn
    (by simpa using hx) le_rfl (i := k)
  have h1 := congrArg (fun M : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ ℝ) E ↦ M fun _ ↦ 1) hcomp
  simp only [← iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDerivWithin_of_isOpen hpre hx,
    ContinuousMultilinearMap.compContinuousLinearMap_apply,
    iteratedFDerivWithin_of_isOpen k hU hx,
    hf.iteratedFDeriv_eq_restrictScalars ℝ hU k hx,
    ContinuousMultilinearMap.coe_restrictScalars, Complex.ofRealCLM_apply,
    Complex.ofReal_one] at h1
  simpa [ContinuousMultilinearMap.piFieldEquiv, Function.comp_def] using h1

/-- **Restriction to the real axis.** If `F : ℂ → E` is analytic at a real point `u`, the real
function `x ↦ F x` has derivative `F′(u)` at `u`, and its derivative has derivative `F′′(u)`
there. -/
theorem AnalyticAt.hasDerivAt_and_hasDerivAt_deriv_comp_ofReal {F : ℂ → E} {u : ℝ}
    (hF : AnalyticAt ℂ F u) :
    HasDerivAt (fun x : ℝ ↦ F x) (deriv F u) u ∧
      HasDerivAt (deriv fun x : ℝ ↦ F x) (deriv (deriv F) u) u := by
  have h₁ {x : ℝ} (hx : AnalyticAt ℂ F x) : HasDerivAt (fun x : ℝ ↦ F x) (deriv F x) x := by
    simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_smul, Function.comp_def] using
      hx.differentiableAt.hasDerivAt.scomp x Complex.ofRealCLM.hasDerivAt
  refine ⟨h₁ hF, ?_⟩
  have he : (deriv fun x : ℝ ↦ F x) =ᶠ[𝓝 u] fun x : ℝ ↦ deriv F x :=
    (Complex.continuous_ofReal.continuousAt.eventually hF.eventually_analyticAt).mono
      fun x hx ↦ (h₁ hx).deriv
  simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_smul, Function.comp_def] using
    (hF.deriv.differentiableAt.hasDerivAt.scomp u Complex.ofRealCLM.hasDerivAt
      ).congr_of_eventuallyEq he

/-- If `f : ℂ → ℂ` is holomorphic on an open set `U ⊆ ℂ` and agrees with `(g · : ℂ)` on an open
real set `s` mapped into `U`, then every complex iterated derivative of `f` on `s` is the coercion
of the real iterated derivative of `g`. -/
theorem DifferentiableOn.iteratedDeriv_ofReal {f : ℂ → ℂ} {g : ℝ → ℝ} {U : Set ℂ} {s : Set ℝ}
    (hf : DifferentiableOn ℂ f U) (hU : IsOpen U) (hs : IsOpen s)
    (hmaps : Set.MapsTo ((↑) : ℝ → ℂ) s U) (hfg : ∀ x ∈ s, f (x : ℂ) = (g x : ℂ))
    (k : ℕ) {x : ℝ} (hx : x ∈ s) :
    iteratedDeriv k f (x : ℂ) = ((iteratedDeriv k g x : ℝ) : ℂ) := by
  have hev : (fun t : ℝ ↦ f (t : ℂ)) =ᶠ[𝓝 x] Complex.ofRealCLM ∘ g :=
    Filter.eventually_of_mem (hs.mem_nhds hx) fun t ht ↦ hfg t ht
  have hcomp := Complex.ofRealCLM.iteratedFDeriv_comp_left
    ((hf.contDiffOn_ofReal hU hmaps hfg).contDiffAt (hs.mem_nhds hx)) le_rfl (i := k)
  have h1 := congrArg (fun M : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ ℝ) ℂ ↦ M fun _ ↦ 1) hcomp
  rw [← iteratedDeriv_eq_iteratedFDeriv, ← hev.iteratedDeriv_eq,
    hf.iteratedDeriv_comp_ofReal hU k (hmaps hx)] at h1
  simpa only [ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
    Complex.ofRealCLM_apply, ← iteratedDeriv_eq_iteratedFDeriv] using h1

namespace Complex

/-- If holomorphic functions `F i` on an open set `U ⊆ ℂ` satisfy a uniform summable norm bound
`‖F i w‖ ≤ u i`, then their sum has derivative `∑' i, deriv (F i) z` at every `z ∈ U`. -/
theorem hasDerivAt_tsum_of_summable_norm {ι : Type*} {F : ι → ℂ → E} {U : Set ℂ} {u : ι → ℝ}
    (hu : Summable u) (hF : ∀ i, DifferentiableOn ℂ (F i) U) (hU : IsOpen U)
    (hF_le : ∀ i, ∀ w ∈ U, ‖F i w‖ ≤ u i) {z : ℂ} (hz : z ∈ U) :
    HasDerivAt (fun w => ∑' i, F i w) (∑' i, deriv (F i) z) z := by
  have hd := ((Complex.differentiableOn_tsum_of_summable_norm hu hF hU hF_le).differentiableAt
    (hU.mem_nhds hz)).hasDerivAt
  rwa [← (Complex.hasSum_deriv_of_summable_norm hu hF hU hF_le hz).tsum_eq] at hd

/-- If holomorphic functions `F i` on an open set `U ⊆ ℂ` satisfy a uniform summable norm bound
`‖F i w‖ ≤ u i`, then for every `k : ℕ` and `z ∈ U`, the `k`-th iterated derivatives
`iteratedDeriv k (F i) z` sum to `iteratedDeriv k (fun w => ∑' i, F i w) z`. -/
theorem hasSum_iteratedDeriv_of_summable_norm {ι : Type*} {F : ι → ℂ → E} {U : Set ℂ}
    {u : ι → ℝ} (hu : Summable u) (hF : ∀ i, DifferentiableOn ℂ (F i) U) (hU : IsOpen U)
    (hF_le : ∀ i, ∀ w ∈ U, ‖F i w‖ ≤ u i) (k : ℕ) {z : ℂ} (hz : z ∈ U) :
    HasSum (fun i => iteratedDeriv k (F i) z) (iteratedDeriv k (fun w => ∑' i, F i w) z) := by
  rw [HasSum]
  have hc := (tendstoUniformlyOn_tsum hu hF_le).tendstoLocallyUniformlyOn
  refine ((hc.iteratedDeriv (Filter.Eventually.of_forall fun s =>
    DifferentiableOn.fun_sum fun i _ => hF i) hU k).tendsto_at hz).congr fun s => ?_
  exact iteratedDeriv_fun_sum fun i _ => ((hF i).analyticOnNhd hU z hz).contDiffAt

omit [CompleteSpace E] in
/-- If a function vanishes on the ray `[1, ∞)`, then so do all its derivatives, with the convention
that the derivative is `0` where it does not exist. -/
theorem iteratedDeriv_eq_zero_of_one_sub_notMem_slitPlane {f : ℂ → E}
    (hf : ∀ w, 1 - w ∉ slitPlane → f w = 0) (n : ℕ) :
    ∀ w, 1 - w ∉ slitPlane → iteratedDeriv n f w = 0 := by
  induction n with
  | zero => simpa using hf
  | succ n ih =>
    intro w hw
    rw [iteratedDeriv_succ]
    have hw' : 1 ≤ w.re ∧ w.im = 0 := by simpa [mem_slitPlane_iff] using hw
    have hwr : w = (w.re : ℂ) := ext rfl (by simp [hw'.2])
    rw [hwr]
    apply deriv_zero_of_frequently_const (c := 0)
    apply (tendsto_ofReal_nhdsGT_nhdsNE w.re).frequently
    refine Filter.Eventually.frequently ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    apply ih
    simpa [mem_slitPlane_iff] using hw'.1.trans (Set.mem_Ioi.mp ht).le

end Complex

namespace TauCeti

/-! ### Real functions viewed as complex functions -/

/-- For a real function `f`, the derivative within `s` of `t ↦ (f t : ℂ)` is the coercion of that
of `f`. No hypothesis is needed: `f` is differentiable within `s` exactly when its coercion is,
and where `s` lacks unique derivatives both derivatives are `0`. -/
@[simp]
theorem derivWithin_ofReal_comp (f : ℝ → ℝ) (s : Set ℝ) (x : ℝ) :
    derivWithin (fun t ↦ (f t : ℂ)) s x = derivWithin f s x := by
  by_cases hs : UniqueDiffWithinAt ℝ s x
  · by_cases hf : DifferentiableWithinAt ℝ f s x
    · exact hf.hasDerivWithinAt.ofReal_comp.derivWithin hs
    · have hf' : ¬DifferentiableWithinAt ℝ (fun t ↦ (f t : ℂ)) s x := fun h ↦
        hf (by simpa [Function.comp_def] using
          Complex.reCLM.differentiableAt.comp_differentiableWithinAt x h)
      rw [derivWithin_zero_of_not_differentiableWithinAt hf,
        derivWithin_zero_of_not_differentiableWithinAt hf', Complex.ofReal_zero]
  · rw [derivWithin_zero_of_not_uniqueDiffWithinAt hs,
      derivWithin_zero_of_not_uniqueDiffWithinAt hs, Complex.ofReal_zero]

/-- The derivative of a real function viewed as complex-valued is the real derivative
viewed in `ℂ`. -/
@[simp]
theorem deriv_ofReal_comp (f : ℝ → ℝ) (x : ℝ) :
    deriv (fun t ↦ (f t : ℂ)) x = deriv f x := by
  simpa only [derivWithin_univ] using derivWithin_ofReal_comp f Set.univ x

/-- For a real function `f`, the iterated derivatives within `s` of `t ↦ (f t : ℂ)` are the
coercions of those of `f`. -/
@[simp]
theorem iteratedDerivWithin_ofReal_comp (f : ℝ → ℝ) (s : Set ℝ) (n : ℕ) (x : ℝ) :
    iteratedDerivWithin n (fun t ↦ (f t : ℂ)) s x = iteratedDerivWithin n f s x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [iteratedDerivWithin_succ, iteratedDerivWithin_succ, funext ih]
    exact derivWithin_ofReal_comp _ s x

omit [CompleteSpace E] in
/-- **Restriction to a line.** If the complex derivatives of `h : ℂ → E` below order `k` are
differentiable at every point of the line `y ↦ a + y b` (`y` real), the `k`-th derivative of the
real function `y ↦ h (a + y b)` is `b ^ k` times the complex `k`-th derivative of `h` along the
line. -/
theorem iteratedDeriv_comp_const_add_ofReal_mul {h : ℂ → E} {a b : ℂ} {k : ℕ}
    (hh : ∀ j < k, ∀ y : ℝ, DifferentiableAt ℂ (iteratedDeriv j h) (a + y * b)) :
    iteratedDeriv k (fun y : ℝ ↦ h (a + y * b)) =
      fun y : ℝ ↦ b ^ k • iteratedDeriv k h (a + y * b) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, ih fun j hj ↦ hh j (by omega)]
    funext y
    have hd : HasDerivAt (iteratedDeriv k h) (iteratedDeriv (k + 1) h (a + y * b)) (a + y * b) := by
      rw [iteratedDeriv_succ]
      exact (hh k k.lt_succ_self y).hasDerivAt
    have hl : HasDerivAt (fun y : ℝ ↦ a + (y : ℂ) * b) b y := by
      simpa using ((hasDerivAt_id y).ofReal_comp.mul_const b).const_add a
    have h2 : HasDerivAt (fun y : ℝ ↦ b ^ k • iteratedDeriv k h (a + y * b))
        (b ^ k • b • iteratedDeriv (k + 1) h (a + y * b)) y :=
      (hd.scomp y hl).const_smul (b ^ k)
    rw [h2.deriv, smul_smul, pow_succ]

/-! ### Holomorphic families depending on a real variable -/

section RealVariable

open Filter Metric Topology

variable {f f' : ℝ → ℂ → E} {U : Set ℂ} {x δ : ℝ}

omit [CompleteSpace E] in
/-- If `f t` is holomorphic on `U` for every real `t` near `x`, then so are the difference
quotients `r ↦ (t - x)⁻¹ (f t r - f x r)` for every `t ≠ x` near `x`. -/
theorem eventually_differentiableOn_slope (hδ : 0 < δ)
    (hF : ∀ t ∈ ball x δ, DifferentiableOn ℂ (f t) U) :
    ∀ᶠ t in 𝓝[≠] x, DifferentiableOn ℂ (fun r ↦ slope (f · r) x t) U := by
  filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds x hδ)] with t ht
  simp only [slope_def_module]
  exact ((hF t ht).sub (hF x (mem_ball_self hδ))).const_smul (t - x)⁻¹

/-- **Differentiating a holomorphic family in a real variable.** Let `f t` be holomorphic on an
open set `U ⊆ ℂ` for every real `t` near `x`, and let `t ↦ f t r` have derivative `f' t r`, with
`f' t → f' x` uniformly on `U` as `t → x`. Then the derivative `f' x` at `t = x` is holomorphic
on `U`. -/
theorem differentiableOn_of_hasDerivAt_of_tendstoUniformlyOn (hU : IsOpen U) (hδ : 0 < δ)
    (hF : ∀ t ∈ ball x δ, DifferentiableOn ℂ (f t) U)
    (hf : ∀ r ∈ U, ∀ t ∈ ball x δ, HasDerivAt (f · r) (f' t r) t)
    (hf' : TendstoUniformlyOn f' (f' x) (𝓝 x) U) :
    DifferentiableOn ℂ (f' x) U :=
  (tendstoUniformlyOn_slope_of_tendstoUniformlyOn hδ hf hf').tendstoLocallyUniformlyOn
    |>.differentiableOn (eventually_differentiableOn_slope hδ hF) hU

/-- **The real and the complex derivatives of a holomorphic family commute.** Under the
hypotheses of `TauCeti.differentiableOn_of_hasDerivAt_of_tendstoUniformlyOn`, for every `k` and
`r ∈ U` the `k`-th complex derivative `∂_r^k f t r` has derivative `∂_r^k f' x r` in `t` at
`t = x`. -/
theorem hasDerivAt_iteratedDeriv_of_tendstoUniformlyOn (hU : IsOpen U) (hδ : 0 < δ)
    (hF : ∀ t ∈ ball x δ, DifferentiableOn ℂ (f t) U)
    (hf : ∀ r ∈ U, ∀ t ∈ ball x δ, HasDerivAt (f · r) (f' t r) t)
    (hf' : TendstoUniformlyOn f' (f' x) (𝓝 x) U) (k : ℕ) {r : ℂ} (hr : r ∈ U) :
    HasDerivAt (fun t ↦ iteratedDeriv k (f t) r) (iteratedDeriv k (f' x) r) x := by
  rw [hasDerivAt_iff_tendsto_slope]
  -- by Weierstrass's theorem, the derivatives of the difference quotients converge
  have hT := (tendstoUniformlyOn_slope_of_tendstoUniformlyOn hδ hf hf').tendstoLocallyUniformlyOn
  refine ((hT.iteratedDeriv (eventually_differentiableOn_slope hδ hF) hU k).tendsto_at hr).congr' ?_
  filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds x hδ)] with t ht
  have hc (s : ℝ) (hs : s ∈ ball x δ) : ContDiffAt ℂ k (f s) r :=
    ((hF s hs).contDiffOn hU).contDiffAt (hU.mem_nhds hr)
  simp only [slope_def_module]
  rw [iteratedDeriv_fun_const_smul_field, iteratedDeriv_fun_sub (hc t ht) (hc x (mem_ball_self hδ))]

end RealVariable

end TauCeti

namespace TauCeti.Complex

/-- The real iterated derivatives of `z ^ m` have the norms of the complex ones:
`‖D^k (z ^ m)‖ = m (m - 1) ⋯ (m - k + 1) ‖z‖ ^ (m - k)`. -/
theorem norm_iteratedFDeriv_pow (k m : ℕ) (z : ℂ) :
    ‖iteratedFDeriv ℝ k (fun w : ℂ => w ^ m) z‖ = m.descFactorial k * ‖z‖ ^ (m - k) := by
  have h : ContDiffAt ℂ k (fun w : ℂ => w ^ m) z := by fun_prop
  rw [← h.restrictScalars_iteratedFDeriv (𝕜 := ℝ), Function.comp_apply,
    ContinuousMultilinearMap.norm_restrictScalars, norm_iteratedFDeriv_eq_norm_iteratedDeriv,
    iteratedDeriv_pow, norm_mul, norm_pow, Complex.norm_natCast]

end TauCeti.Complex
