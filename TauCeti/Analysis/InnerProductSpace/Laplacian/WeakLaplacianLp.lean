/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.TemperedDistribution
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import TauCeti.Analysis.Distribution.TestFunction.Lp
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Normed.Module.Dual
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.Calculus.FDeriv.Integral
import TauCeti.Analysis.Convolution.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.Deriv
import TauCeti.Analysis.Distribution.TestFunction.LinearEquiv
import TauCeti.Analysis.Distribution.TestFunction.Schwartz
import TauCeti.Analysis.Distribution.TestFunction.Translation
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Convolution
import TauCeti.Analysis.InnerProductSpace.Laplacian.ZerothOrderMaximumPrinciple
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian
import TauCeti.LinearAlgebra.LinearPMap.SmulSub
import TauCeti.MeasureTheory.Function.Lp.FiniteDimensional

/-!
# The Laplacian on `Lᵖ` in the sense of distributions

Let `E` be a finite-dimensional real inner product space with its volume measure, `F` a real
Banach space and `1 ≤ p ≤ ∞`. An element `f ∈ Lᵖ(E; F)` has **Laplacian `g ∈ Lᵖ(E; F)` in the
sense of distributions** if

`∫ Δφ • f = ∫ φ • g` for every test function `φ ∈ 𝓓(E, ℝ)`.

The function `g` is then unique almost everywhere, so these pairs `(f, g)` form the graph of an
unbounded operator `TauCeti.weakLaplacianLp` on `Lᵖ(E; F)`, whose domain is
`{f ∈ Lᵖ : Δf ∈ Lᵖ}`. It is the natural `Lᵖ` realization of the Laplacian on the whole space,
with Mathlib's sign: on functions of class `C²` it is the classical Laplacian
(`TauCeti.mem_graph_weakLaplacianLp_of_contDiff`), and it extends the Laplacian of tempered
distributions (`TauCeti.mem_graph_weakLaplacianLp_of_laplacian_toTemperedDistribution_eq`).
For `1 ≤ p < ∞` it is the generator of the heat semigroup
(`TauCeti.generator_heatSemigroup_eq_weakLaplacianLp`).

The second result of the file is that `c - Δ` is injective on this domain for every `c > 0`
(`TauCeti.smul_sub_weakLaplacianLp_injective`): an `Lᵖ` solution of `Δf = c f` vanishes. For a
test function `ρ`, the convolution `ρ ⋆ f` is smooth, bounded because `f ∈ Lᵖ`, and solves
`Δ(ρ ⋆ f) = c (ρ ⋆ f)` classically, since its Laplacian at `y` is the pairing of `f` with the
Laplacian of the test function `t ↦ ρ(y - t)`. The maximum principle for `-Δ + c` on the whole
space (`TauCeti.eq_zero_of_laplacian_eq_mul_of_isBounded`) makes it vanish, and the values
`(ρ ⋆ f)(0)` are the pairings of `f` with all test functions. Vector-valued `f` are reduced to
the scalar case by continuous linear functionals.

## Main declarations

* `TauCeti.weakLaplacianLp`: the Laplacian in the sense of distributions as a partial linear map
  on `Lᵖ(E; F)`.
* `TauCeti.mem_graph_weakLaplacianLp_iff`, `TauCeti.mem_domain_weakLaplacianLp_iff`,
  `TauCeti.integral_laplacian_smul_eq_integral_smul_weakLaplacianLp`: its graph, its domain and
  its defining identity.
* `TauCeti.mem_graph_weakLaplacianLp_of_contDiff`: it extends the classical Laplacian.
* `TauCeti.mem_graph_weakLaplacianLp_of_hasDerivAt_off_countable`: on the line, a second derivative
  that exists off a countable set suffices, for a function with a continuous first derivative.
* `TauCeti.mem_graph_weakLaplacianLp_of_laplacian_toTemperedDistribution_eq`: it extends the
  Laplacian of tempered distributions.
* `ContinuousLinearMap.compLpL_mem_graph_weakLaplacianLp` and
  `TauCeti.mem_domain_weakLaplacianLp_iff_forall_strongDual`: it commutes with postcomposition by
  continuous linear maps, and for finite-dimensional `F` its domain is described componentwise.
* `TauCeti.eq_zero_of_mem_graph_weakLaplacianLp_smul`: an `Lᵖ` solution of `Δf = c f`, `c > 0`,
  is zero.
* `TauCeti.smul_sub_weakLaplacianLp_injective`: `c - Δ` is injective on the domain for `c > 0`.

## References

* K.-J. Engel and R. Nagel, *One-Parameter Semigroups for Linear Evolution Equations*,
  Chapter II, 2.12 (the diffusion semigroup and its generator).
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Section 3.1 (the maximum principle).
-/

public section

noncomputable section

namespace TauCeti

open ContinuousLinearMap InnerProductSpace Laplacian MeasureTheory Metric Set TopologicalSpace
open scoped Convolution Distributions ENNReal SchwartzMap

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The pairs `(f, g)` of `Lᵖ` functions with `Δf = g` in the sense of distributions. -/
private def weakLaplacianGraph :
    Submodule ℝ (Lp F p (volume : Measure E) × Lp F p (volume : Measure E)) where
  carrier := {fg | ∀ φ : 𝓓((⊤ : Opens E), ℝ),
    ∫ x, Δ (φ : E → ℝ) x • fg.1 x = ∫ x, φ x • fg.2 x}
  add_mem' {fg₁ fg₂} h₁ h₂ φ := by
    have hl : ∫ x, Δ (φ : E → ℝ) x • (fg₁ + fg₂).1 x =
        ∫ x, (Δ (φ : E → ℝ) x • fg₁.1 x + Δ (φ : E → ℝ) x • fg₂.1 x) :=
      integral_congr_ae <| (Lp.coeFn_add fg₁.1 fg₂.1).mono fun x hx ↦ by
        simp only [Prod.fst_add, hx, Pi.add_apply, smul_add]
    have hr : ∫ x, φ x • (fg₁ + fg₂).2 x = ∫ x, (φ x • fg₁.2 x + φ x • fg₂.2 x) :=
      integral_congr_ae <| (Lp.coeFn_add fg₁.2 fg₂.2).mono fun x hx ↦ by
        simp only [Prod.snd_add, hx, Pi.add_apply, smul_add]
    rw [hl, hr, integral_add (φ.integrable_laplacian_smul_of_memLp le_top (Lp.memLp _))
      (φ.integrable_laplacian_smul_of_memLp le_top (Lp.memLp _)),
      integral_add (φ.integrable_smul_of_memLp (Lp.memLp _))
        (φ.integrable_smul_of_memLp (Lp.memLp _)), h₁ φ, h₂ φ]
  zero_mem' φ := by simp
  smul_mem' c fg h φ := by
    have hl : ∫ x, Δ (φ : E → ℝ) x • (c • fg).1 x = ∫ x, c • (Δ (φ : E → ℝ) x • fg.1 x) :=
      integral_congr_ae <| (Lp.coeFn_smul c fg.1).mono fun x hx ↦ by
        simp only [Prod.smul_fst, hx, Pi.smul_apply, smul_comm c]
    have hr : ∫ x, φ x • (c • fg).2 x = ∫ x, c • (φ x • fg.2 x) :=
      integral_congr_ae <| (Lp.coeFn_smul c fg.2).mono fun x hx ↦ by
        simp only [Prod.smul_snd, hx, Pi.smul_apply, smul_comm c]
    have h' : ∫ x, Δ (φ : E → ℝ) x • fg.1 x = ∫ x, φ x • fg.2 x := h φ
    rw [hl, hr, integral_smul, integral_smul, h']

private theorem weakLaplacianGraph_snd_eq_zero
    (fg : Lp F p (volume : Measure E) × Lp F p (volume : Measure E))
    (hfg : fg ∈ weakLaplacianGraph (E := E) (F := F) (p := p)) (h0 : fg.1 = 0) : fg.2 = 0 := by
  refine Lp.eq_zero_of_forall_integral_testFunction_smul_eq_zero fun φ ↦ ?_
  have h : ∫ x, Δ (φ : E → ℝ) x • fg.1 x = ∫ x, φ x • fg.2 x := hfg φ
  simp [← h, h0]

variable (E F p) in
/-- **The Laplacian on `Lᵖ` in the sense of distributions**, as a partial linear map on
`Lᵖ(E; F)`. Its domain consists of the `f ∈ Lᵖ` whose distributional Laplacian is again in `Lᵖ`,
and it sends such `f` to the unique `g ∈ Lᵖ` with `∫ Δφ • f = ∫ φ • g` for every test function
`φ` (`TauCeti.mem_graph_weakLaplacianLp_iff`). -/
def weakLaplacianLp : Lp F p (volume : Measure E) →ₗ.[ℝ] Lp F p (volume : Measure E) :=
  (weakLaplacianGraph (E := E) (F := F) (p := p)).toLinearPMap

/-- The graph of `TauCeti.weakLaplacianLp` consists of the pairs `(f, g)` with `Δf = g` in the
sense of distributions. -/
theorem mem_graph_weakLaplacianLp_iff {f g : Lp F p (volume : Measure E)} :
    (f, g) ∈ (weakLaplacianLp E F p).graph ↔
      ∀ φ : 𝓓((⊤ : Opens E), ℝ), ∫ x, Δ (φ : E → ℝ) x • f x = ∫ x, φ x • g x := by
  rw [weakLaplacianLp, Submodule.toLinearPMap_graph_eq _ weakLaplacianGraph_snd_eq_zero]
  rfl

/-- The domain of `TauCeti.weakLaplacianLp` consists of the `f ∈ Lᵖ` whose Laplacian in the
sense of distributions lies in `Lᵖ`. -/
theorem mem_domain_weakLaplacianLp_iff {f : Lp F p (volume : Measure E)} :
    f ∈ (weakLaplacianLp E F p).domain ↔
      ∃ g : Lp F p (volume : Measure E),
        ∀ φ : 𝓓((⊤ : Opens E), ℝ), ∫ x, Δ (φ : E → ℝ) x • f x = ∫ x, φ x • g x := by
  simp_rw [LinearPMap.mem_domain_iff, mem_graph_weakLaplacianLp_iff]

/-- **The defining identity of `TauCeti.weakLaplacianLp`**: `∫ Δφ • f = ∫ φ • Δf` for every `f`
in the domain and every test function `φ`. -/
theorem integral_laplacian_smul_eq_integral_smul_weakLaplacianLp
    (f : (weakLaplacianLp E F p).domain) (φ : 𝓓((⊤ : Opens E), ℝ)) :
    ∫ x, Δ (φ : E → ℝ) x • (f : Lp F p (volume : Measure E)) x =
      ∫ x, φ x • weakLaplacianLp E F p f x :=
  mem_graph_weakLaplacianLp_iff.1 ((weakLaplacianLp E F p).mem_graph f) φ

/-- `TauCeti.weakLaplacianLp` sends `f` to `g` exactly when `Δf = g` in the sense of
distributions. -/
theorem weakLaplacianLp_apply_eq_iff (f : (weakLaplacianLp E F p).domain)
    {g : Lp F p (volume : Measure E)} :
    weakLaplacianLp E F p f = g ↔ ∀ φ : 𝓓((⊤ : Opens E), ℝ),
      ∫ x, Δ (φ : E → ℝ) x • (f : Lp F p (volume : Measure E)) x = ∫ x, φ x • g x := by
  rw [← mem_graph_weakLaplacianLp_iff, ← LinearPMap.image_iff f.property]
  exact eq_comm

/-- **On `C²` functions the distributional Laplacian is the classical one.** If `u` is of class
`C²` and `f, g ∈ Lᵖ` are the classes of `u` and `Δu`, then `(f, g)` lies in the graph of
`TauCeti.weakLaplacianLp`. -/
theorem mem_graph_weakLaplacianLp_of_contDiff {u : E → F} (hu : ContDiff ℝ 2 u)
    {f g : Lp F p (volume : Measure E)} (hf : f =ᵐ[volume] u) (hg : g =ᵐ[volume] Δ u) :
    (f, g) ∈ (weakLaplacianLp E F p).graph := by
  refine mem_graph_weakLaplacianLp_iff.2 fun φ ↦ ?_
  calc ∫ x, Δ (φ : E → ℝ) x • f x = ∫ x, Δ (φ : E → ℝ) x • u x :=
        integral_congr_ae (hf.mono fun x hx ↦ by simp only [hx])
    _ = ∫ x, φ x • Δ u x := hu.contDiffOn.integral_laplacian_smul_eq_integral_smul_laplacian φ
    _ = ∫ x, φ x • g x := integral_congr_ae (hg.mono fun x hx ↦ by simp only [hx])

/-- **Second derivatives off a countable set of the line.** Let `u` and `u'` be continuous functions
on `ℝ` such that, off a countable set, `u'` is the derivative of `u` and `u''` the derivative of
`u'`. If `f, g ∈ Lᵖ` are the classes of `u` and `u''`, then `Δf = g` in the sense of distributions.
The continuity of `u'` cannot be dropped: a jump of `u'` contributes a point mass to the
Laplacian. -/
theorem mem_graph_weakLaplacianLp_of_hasDerivAt_off_countable {u u' u'' : ℝ → F} {s : Set ℝ}
    (hs : s.Countable) (hu : Continuous u) (hu' : Continuous u')
    (hd : ∀ x ∉ s, HasDerivAt u (u' x) x) (hd' : ∀ x ∉ s, HasDerivAt u' (u'' x) x)
    {f g : Lp F p (volume : Measure ℝ)} (hf : f =ᵐ[volume] u) (hg : g =ᵐ[volume] u'') :
    (f, g) ∈ (weakLaplacianLp ℝ F p).graph := by
  refine mem_graph_weakLaplacianLp_iff.2 fun φ ↦ ?_
  have hφ (x : ℝ) : HasDerivAt φ (deriv φ x) x :=
    (φ.contDiff.differentiable (by simp) x).hasDerivAt
  have hφ' (x : ℝ) : HasDerivAt (deriv φ) (Δ (φ : ℝ → ℝ) x) x := by
    rw [laplacian_eq_iteratedDeriv_real, iteratedDeriv_succ, iteratedDeriv_one]
    exact ((φ.contDiff.of_le (by simp) : ContDiff ℝ 2 φ).differentiable_deriv_two x).hasDerivAt
  -- `φ' u - φ u'` is continuous with compact support, and its derivative is `φ'' u - φ u''`.
  have h : ∫ x, (Δ (φ : ℝ → ℝ) x • u x - φ x • u'' x) = 0 := by
    have h₀ := integral_apply_eq_zero_of_hasFDerivAt_off_countable (μ := volume) hs
      (f := fun x ↦ deriv φ x • u x - φ x • u' x)
      (D := fun x ↦ toSpanSingleton ℝ (Δ (φ : ℝ → ℝ) x • u x - φ x • u'' x))
      (((φ.contDiff.continuous_deriv (by simp)).smul hu).sub (φ.contDiff.continuous.smul hu'))
      ((φ.hasCompactSupport.deriv.smul_right).sub φ.hasCompactSupport.smul_right)
      (fun x hx ↦ (((hφ' x).smul (hd x hx)).sub ((hφ x).smul (hd' x hx))).congr_deriv
        (by abel) |>.hasFDerivAt) 1
    simpa using h₀
  rw [← sub_eq_zero, ← integral_sub (φ.integrable_laplacian_smul_of_memLp le_top (Lp.memLp f))
    (φ.integrable_smul_of_memLp (Lp.memLp g)), ← h]
  exact integral_congr_ae (by filter_upwards [hf, hg] with x hx hx' using by rw [hx, hx'])

/-- Each pair in the weak-Laplacian graph restricted to test functions is the pair of a
Schwartz function and its Laplacian in `Lᵖ`. -/
theorem graph_weakLaplacianLp_domRestrict_subset_range_toLp_laplacian :
    (((weakLaplacianLp E F p).domRestrict
      (LinearMap.range (TestFunction.ambientToLp ℝ p (volume : Measure E) :
        𝓓((⊤ : Opens E), F) →L[ℝ] Lp F p (volume : Measure E)).toLinearMap)).graph :
          Set (Lp F p (volume : Measure E) × Lp F p (volume : Measure E))) ⊆
      range (fun φ : 𝓢(E, F) ↦ (φ.toLp p, (Δ φ).toLp p)) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  intro q hq
  obtain ⟨⟨x, ⟨φ, hφ⟩, hx⟩, rfl⟩ := (LinearPMap.mem_graph_iff' _).1 hq
  set φ' := TestFunction.toSchwartzMapCLM ℝ φ
  have hφ' : (x : Lp F p (volume : Measure E)) =ᵐ[volume] φ' := by
    rw [← hφ, TestFunction.coe_toSchwartzMapCLM]
    exact TestFunction.coeFn_ambientToLp φ
  refine ⟨φ', Prod.ext (Lp.ext (φ'.coeFn_toLp hp0 volume |>.trans hφ'.symm)) ?_⟩
  refine (weakLaplacianLp E F p).mem_graph_snd_inj
    (mem_graph_weakLaplacianLp_of_contDiff (φ'.smooth 2) hφ'
      (((Δ φ').coeFn_toLp hp0 volume).trans
        (ae_of_all _ (SchwartzMap.laplacian_apply φ'))))
    ((weakLaplacianLp E F p).mem_graph ⟨x, hx⟩) rfl |>.trans ?_
  exact (LinearPMap.domRestrict_apply rfl).symm

/-- **On `Lᵖ` the distributional Laplacian extends the Laplacian of tempered distributions.** If
`f, g ∈ Lᵖ(E; G)` satisfy `Δf = g` as tempered distributions, then `(f, g)` lies in the graph of
`TauCeti.weakLaplacianLp`: real test functions are Schwartz functions. -/
theorem mem_graph_weakLaplacianLp_of_laplacian_toTemperedDistribution_eq {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G] {f g : Lp G p (volume : Measure E)}
    (h : Δ (f : 𝓢'(E, G)) = (g : 𝓢'(E, G))) :
    (f, g) ∈ (weakLaplacianLp E G p).graph := by
  refine mem_graph_weakLaplacianLp_iff.2 fun φ ↦ ?_
  have hφ := congrArg (fun T : 𝓢'(E, G) ↦
    T ((TestFunction.toSchwartzMapCLM ℝ φ).postcompCLM Complex.ofRealCLM)) h
  rw [TemperedDistribution.laplacian_apply_apply, SchwartzMap.laplacian_postcompCLM] at hφ
  simpa [SchwartzMap.laplacian_apply] using hφ

/-! ### Postcomposition with a continuous linear map -/

section Postcomposition

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

/-- **The distributional Laplacian commutes with postcomposition.** If `Δf = g` in the sense of
distributions on `Lᵖ(E; F)`, then `Δ(L ∘ f) = L ∘ g` for every continuous linear map
`L : F →L[ℝ] G`. -/
theorem _root_.ContinuousLinearMap.compLpL_mem_graph_weakLaplacianLp (L : F →L[ℝ] G)
    {f g : Lp F p (volume : Measure E)} (h : (f, g) ∈ (weakLaplacianLp E F p).graph) :
    (L.compLpL p volume f, L.compLpL p volume g) ∈ (weakLaplacianLp E G p).graph := by
  rw [mem_graph_weakLaplacianLp_iff] at h ⊢
  intro φ
  calc ∫ x, Δ (φ : E → ℝ) x • L.compLpL p volume f x = ∫ x, L (Δ (φ : E → ℝ) x • f x) :=
        integral_congr_ae <| (L.coeFn_compLpL f).mono fun x hx ↦ by simp only [hx, map_smul]
    _ = ∫ x, L (φ x • g x) := by
        rw [L.integral_comp_comm (φ.integrable_laplacian_smul_of_memLp le_top (Lp.memLp f)), h φ,
          L.integral_comp_comm (φ.integrable_smul_of_memLp (Lp.memLp g))]
    _ = ∫ x, φ x • L.compLpL p volume g x :=
        integral_congr_ae <| (L.coeFn_compLpL g).mono fun x hx ↦ by simp only [hx, map_smul]

/-- Postcomposition with a continuous linear map preserves the domain of the distributional
Laplacian. -/
theorem _root_.ContinuousLinearMap.compLpL_mem_domain_weakLaplacianLp (L : F →L[ℝ] G)
    {f : Lp F p (volume : Measure E)} (hf : f ∈ (weakLaplacianLp E F p).domain) :
    L.compLpL p volume f ∈ (weakLaplacianLp E G p).domain := by
  obtain ⟨g, hg⟩ := LinearPMap.mem_domain_iff.1 hf
  exact LinearPMap.mem_domain_iff.2 ⟨_, L.compLpL_mem_graph_weakLaplacianLp hg⟩

omit [CompleteSpace F] in
/-- **The domain of the distributional Laplacian, componentwise.** If `F` is finite-dimensional,
`f ∈ Lᵖ(E; F)` has its distributional Laplacian in `Lᵖ` if and only if every component `ℓ ∘ f`,
`ℓ ∈ F*`, does. -/
theorem mem_domain_weakLaplacianLp_iff_forall_strongDual [FiniteDimensional ℝ F]
    {f : Lp F p (volume : Measure E)} :
    f ∈ (weakLaplacianLp E F p).domain ↔
      ∀ ℓ : StrongDual ℝ F, ℓ.compLpL p volume f ∈ (weakLaplacianLp E ℝ p).domain := by
  refine ⟨fun hf ℓ ↦ ℓ.compLpL_mem_domain_weakLaplacianLp hf, fun h ↦ ?_⟩
  -- In a basis `b` of `F`, `f` is the sum of the functions `(bᵢ* ∘ f) • bᵢ`.
  rw [eq_sum_basis_compLpL (Module.finBasis ℝ F) f]
  exact sum_mem fun i _ ↦ compLpL_mem_domain_weakLaplacianLp _ (h _)

end Postcomposition

/-! ### `c - Δ` is injective -/

/-- **A scalar `Lᵖ` solution of `Δv = c v`, `c > 0`, is orthogonal to every test function.** -/
private theorem integral_smul_eq_zero_of_laplacian_eq_smul {c : ℝ} (hc : 0 < c) {v : E → ℝ}
    (hv : MemLp v p volume)
    (h : ∀ φ : 𝓓((⊤ : Opens E), ℝ), ∫ x, Δ (φ : E → ℝ) x • v x = ∫ x, φ x • (c * v x))
    (φ : 𝓓((⊤ : Opens E), ℝ)) : ∫ x, φ x • v x = 0 := by
  have hvl : LocallyIntegrable v volume := hv.locallyIntegrable Fact.out
  -- Mollify with the reflected test function `ρ = φ(-·)`.
  let ρ : 𝓓((⊤ : Opens E), ℝ) :=
    (ContinuousLinearEquiv.neg ℝ).transportTestFunction ℝ (fun _ _ ↦ Opens.mem_top _) φ
  have hρ_apply : (ρ : E → ℝ) = fun z ↦ φ (-z) := funext fun z ↦
    (ContinuousLinearEquiv.transportTestFunction_apply _ _ φ z).trans <| by
      rw [ContinuousLinearEquiv.symm_neg, ContinuousLinearEquiv.neg_apply]
  have hρ2 : ContDiff ℝ 2 ρ := ρ.contDiff.of_le (WithTop.coe_le_coe.2 le_top)
  have hΔρ : Δ (ρ : E → ℝ) = fun z ↦ Δ (φ : E → ℝ) (-z) := by
    simpa only [hρ_apply, zero_sub] using laplacian_comp_sub_left (φ : E → ℝ) 0
  set u : E → ℝ := ρ ⋆[lsmul ℝ ℝ, volume] v with hu_def
  have hu : ContDiff ℝ 2 u :=
    ρ.hasCompactSupport.contDiff_convolution_left (lsmul ℝ ℝ) hρ2 hvl
  -- `Δu(y)` is the pairing of `v` with the Laplacian of the translate `ψ = φ(· - y)`, which is
  -- the test function `t ↦ ρ(y - t)`.
  have hΔu : ∀ y, Δ u y = c * u y := by
    intro y
    let ψ : 𝓓((⊤ : Opens E), ℝ) := translateTestFunction (h := y) (fun _ _ ↦ Opens.mem_top _) φ
    have hψ_apply : (ψ : E → ℝ) = fun t ↦ φ (t - y) :=
      funext (translateTestFunction_apply _ φ)
    have hΔψ : Δ (ψ : E → ℝ) = fun t ↦ Δ (φ : E → ℝ) (t - y) := by
      simpa only [hψ_apply, ← sub_eq_add_neg] using laplacian_comp_add_right (φ : E → ℝ) (-y)
    have hlap : Δ u y = ∫ t, Δ (φ : E → ℝ) (t - y) • v t := by
      rw [hu_def, ← convolution_flip,
        HasCompactSupport.laplacian_convolution_right _ ρ.hasCompactSupport hvl hρ2,
        convolution_def, hΔρ]
      simp [mul_comm]
    have hψ := h ψ
    rw [hΔψ, hψ_apply] at hψ
    rw [hlap, hψ, hu_def, convolution_lsmul_swap, ← smul_eq_mul, ← integral_smul]
    exact integral_congr_ae (ae_of_all _ fun t ↦ by
      simp only [hρ_apply, neg_sub, smul_eq_mul]
      ring)
  -- `u` is bounded since `ρ` lies in the Hölder-conjugate space `L^{p'}`.
  have : (ENNReal.conjExponent p).HolderConjugate p :=
    (ENNReal.HolderConjugate.conjExponent Fact.out).symm
  have hub : Bornology.IsBounded (range u) :=
    isBounded_range_convolution_of_memLp (p := ENNReal.conjExponent p) (lsmul ℝ ℝ)
      (ρ.continuous.memLp_of_hasCompactSupport ρ.hasCompactSupport) hv
  -- The maximum principle makes `u` vanish, and `u 0` is the pairing of `v` with `φ`.
  have hu0 := congrFun (eq_zero_of_laplacian_eq_mul_of_isBounded hc hu hub hΔu) 0
  rwa [hu_def, hρ_apply, convolution_lsmul_comp_neg_apply_zero, Pi.zero_apply] at hu0

/-- **An `Lᵖ` solution of `Δf = c f`, `c > 0`, vanishes.** If the distributional Laplacian of
`f ∈ Lᵖ` is `c f` for a positive constant `c`, then `f = 0`. -/
theorem eq_zero_of_mem_graph_weakLaplacianLp_smul {c : ℝ} (hc : 0 < c)
    {f : Lp F p (volume : Measure E)} (h : (f, c • f) ∈ (weakLaplacianLp E F p).graph) :
    f = 0 := by
  refine Lp.eq_zero_of_forall_integral_testFunction_smul_eq_zero fun φ ↦ ?_
  refine SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ) fun ℓ ↦ ?_
  -- Apply the scalar statement to `ℓ ∘ f`.
  have hscal (ψ : 𝓓((⊤ : Opens E), ℝ)) : ∫ x, Δ (ψ : E → ℝ) x • ℓ.compLpL p volume f x =
      ∫ x, ψ x • (c * ℓ.compLpL p volume f x) := by
    rw [mem_graph_weakLaplacianLp_iff.1 (ℓ.compLpL_mem_graph_weakLaplacianLp h) ψ, map_smul]
    exact integral_congr_ae <| (Lp.coeFn_smul c (ℓ.compLpL p volume f)).mono fun x hx ↦ by
      simp only [hx, Pi.smul_apply, smul_eq_mul]
  rw [← ℓ.integral_comp_comm (φ.integrable_smul_of_memLp (Lp.memLp f))]
  refine (integral_congr_ae ?_).trans
    (integral_smul_eq_zero_of_laplacian_eq_smul hc (Lp.memLp _) hscal φ)
  exact (ℓ.coeFn_compLpL f).mono fun x hx ↦ by simp only [hx, map_smul]

/-- **`c - Δ` is injective on `Lᵖ` for `c > 0`.** -/
theorem smul_sub_weakLaplacianLp_injective {c : ℝ} (hc : 0 < c) :
    Function.Injective fun f : (weakLaplacianLp E F p).domain ↦
      c • (f : Lp F p (volume : Measure E)) - weakLaplacianLp E F p f := by
  simp_rw [← LinearPMap.smulSub_apply]
  refine (injective_iff_map_eq_zero ((weakLaplacianLp E F p).smulSub c)).2 fun f hf ↦ ?_
  rw [LinearPMap.smulSub_apply, sub_eq_zero] at hf
  have hmem := (weakLaplacianLp E F p).mem_graph f
  rw [← hf] at hmem
  exact Subtype.ext (eq_zero_of_mem_graph_weakLaplacianLp_smul hc hmem)

end TauCeti
