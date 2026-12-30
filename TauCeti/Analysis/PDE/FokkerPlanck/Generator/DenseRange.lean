/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import TauCeti.Probability.Distributions.Gibbs.Potential
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.ParametricIntegral.CompactSupport
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.PDE.FokkerPlanck.Generator.WeakSolution
import TauCeti.MeasureTheory.Function.L2Space.Dense
import TauCeti.MeasureTheory.Function.Lp.AverageProduct
import TauCeti.MeasureTheory.Integral.Prod.Basic

/-!
# Essential self-adjointness of the Gibbs and macroscopic operators of Langevin dynamics

Let `V` be a `C¹` potential on a finite-dimensional real inner product space `E`, and let
`L v = Δ v - ⟪∇ V, ∇ v⟫` be the generator of overdamped Langevin dynamics, which is symmetric and
nonpositive on `L²` of the Gibbs law of `V`. A symmetric nonpositive operator is essentially
self-adjoint if and only if `1 - t L` has dense range for some `t > 0`. We prove this density for
every `t ≥ 0`, with the smooth compactly supported functions as domain. No growth condition on `V`
is needed.

For the Langevin dynamics on the phase space `E × F` of positions and velocities, with `ρ` the law
of the velocities, the abstract hypocoercivity method needs the same statement for the macroscopic
operator, which applies `L` to the velocity average `f_S x = ∫ y, f (x, y) ∂ρ` of a function `f`.

## Main results

* `TauCeti.dense_setOf_ae_eq_sub_laplacian_sub_inner_gradient_withDensity`: density in
  `L²(exp (-V) μ)` for a Haar measure `μ`, where the weight need not be integrable.
* `TauCeti.dense_setOf_ae_eq_sub_laplacian_sub_inner_gradient_gibbsMeasure`: density in `L²` of the
  Gibbs law of `V`.
* `TauCeti.dense_setOf_ae_eq_sub_laplacian_sub_inner_gradient_integral_gibbsMeasure_prod`: density
  for the macroscopic operator, in `L²` of the product of the Gibbs law with a finite measure `ρ`.

## Proof

By duality, density in `L²` means that weak solutions `g` of `g = t L g` vanish, which is
`TauCeti.ae_eq_zero_of_forall_integral_sub_laplacian_sub_inner_gradient_eq_zero`. On the phase
space, testing with functions `v(x) ψ(y)` for cutoffs `ψ → 1` shows that the velocity average of `g`
is a weak solution on `E` with parameter `t ρ(F)`, hence zero. So the term with `L` drops out of the
weak equation for `g`, and `g` is orthogonal to all smooth compactly supported functions.

## References

* V. I. Bogachev, N. V. Krylov and M. Röckner, *Elliptic regularity and essential self-adjointness
  of Dirichlet operators on `ℝⁿ`*, Annali della Scuola Normale Superiore di Pisa, Classe di Scienze
  (4) 24 (1997), 451–461, Theorem 7.
* M. Grothaus and P. Stilgenbauer, *Hilbert space hypocoercivity for the Langevin dynamics
  revisited*, Methods of Functional Analysis and Topology 22 (2016), 152–168, Proposition 3.9.
-/

public section

open Filter InnerProductSpace MeasureTheory Set
open scoped ContDiff ENNReal Gradient Laplacian RealInnerProductSpace Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {V : E → ℝ} {t : ℝ}

/-- `Δ v - ⟪∇ V, ∇ v⟫` is continuous with compact support when `v` is `C²` with compact support. -/
private theorem continuous_and_hasCompactSupport_laplacian_sub (hV : ContDiff ℝ 1 V) {v : E → ℝ}
    (hv : ContDiff ℝ 2 v) (hvc : HasCompactSupport v) :
    Continuous (fun x ↦ Δ v x - ⟪∇ V x, ∇ v x⟫) ∧
      HasCompactSupport fun x ↦ Δ v x - ⟪∇ V x, ∇ v x⟫ := by
  refine ⟨hv.continuous_laplacian.sub ((hV.continuous_gradient one_ne_zero).inner
    (hv.continuous_gradient two_ne_zero)), hvc.laplacian.sub (hvc.gradient.mono fun x hx ↦ ?_)⟩
  by_contra h
  exact hx (by simp only [Function.notMem_support.1 h, inner_zero_right])

section Prod

variable [MeasurableSpace E] [BorelSpace E] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] {π : Measure E} {ρ : Measure F}

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [BorelSpace F] in
/-- Pairing a function of the position with `g` only sees the average of `g` over the second
variable. -/
private theorem integrable_and_integral_fst_mul_eq [IsFiniteMeasure π] [IsFiniteMeasure ρ]
    {g : E × F → ℝ} (hg : MemLp g 2 (π.prod ρ)) {a : E → ℝ} (ha : Continuous a)
    (hac : HasCompactSupport a) :
    Integrable (fun z : E × F ↦ a z.1 * g z) (π.prod ρ) ∧
      ∫ z, a z.1 * g z ∂π.prod ρ = ∫ x, a x * ∫ y, g (x, y) ∂ρ ∂π := by
  have hint : Integrable (fun z : E × F ↦ a z.1 * g z) (π.prod ρ) :=
    MemLp.integrable_mul (p := 2) (q := 2) ((ha.memLp_of_hasCompactSupport hac).comp_fst ρ) hg
  refine ⟨hint, ?_⟩
  rw [integral_prod _ hint]
  simp only [integral_const_mul]

/-- The weak equation for `g` on the product, tested with `v(x) ψ(y)`. -/
private theorem integral_mul_mul_eq_of_forall_integral_eq_zero [IsFiniteMeasure π]
    [IsFiniteMeasure ρ] (hV : ContDiff ℝ 1 V) {g : E × F → ℝ} (hg : MemLp g 2 (π.prod ρ))
    (h : ∀ f : E × F → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      ∫ z, (f z - t * (Δ (fun x ↦ ∫ y, f (x, y) ∂ρ) z.1 -
        ⟪∇ V z.1, ∇ (fun x ↦ ∫ y, f (x, y) ∂ρ) z.1⟫)) * g z ∂π.prod ρ = 0)
    {v : E → ℝ} (hv : ContDiff ℝ ∞ v) (hvc : HasCompactSupport v) {ψ : F → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) :
    ∫ z, v z.1 * ψ z.2 * g z ∂π.prod ρ =
      t * (∫ y, ψ y ∂ρ) * ∫ z, (Δ v z.1 - ⟪∇ V z.1, ∇ v z.1⟫) * g z ∂π.prod ρ := by
  have hv2 : ContDiff ℝ 2 v := hv.of_le (by simp)
  obtain ⟨hL, hLc⟩ := continuous_and_hasCompactSupport_laplacian_sub hV hv2 hvc
  have hf : ContDiff ℝ ∞ fun z : E × F ↦ v z.1 * ψ z.2 :=
    (hv.comp contDiff_fst).mul (hψ.comp contDiff_snd)
  have hfc : HasCompactSupport fun z : E × F ↦ v z.1 * ψ z.2 :=
    .intro (hvc.isCompact.prod hψc.isCompact) fun z hz ↦ by
      rcases not_and_or.1 hz with hz | hz <;> simp [image_eq_zero_of_notMem_tsupport hz]
  have hav : (fun x ↦ ∫ y, v x * ψ y ∂ρ) = (∫ y, ψ y ∂ρ) • v := by
    ext x
    simp [integral_const_mul, mul_comm]
  have hfg : Integrable (fun z : E × F ↦ v z.1 * ψ z.2 * g z) (π.prod ρ) :=
    MemLp.integrable_mul (p := 2) (q := 2) (hf.continuous.memLp_of_hasCompactSupport hfc) hg
  have := h _ hf hfc
  simp only [hav, laplacian_smul _ hv2.contDiffAt, gradient_const_smul, sub_mul] at this
  rw [← integral_const_mul, ← sub_eq_zero, ← integral_sub hfg
    ((integrable_and_integral_fst_mul_eq hg hL hLc).1.const_mul _), ← this]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  simp only [smul_eq_mul, real_inner_smul_right, starRingEnd_apply, star_trivial]
  ring

/-- If `g` solves the weak equation on the product, then its average over the second variable solves
the weak equation in the position variable, with the parameter `t ρ(F)`. -/
private theorem integral_mul_integral_eq_zero_of_forall_integral_eq_zero [IsFiniteMeasure π]
    [IsFiniteMeasure ρ] (hV : ContDiff ℝ 1 V) {g : E × F → ℝ} (hg : MemLp g 2 (π.prod ρ))
    (h : ∀ f : E × F → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      ∫ z, (f z - t * (Δ (fun x ↦ ∫ y, f (x, y) ∂ρ) z.1 -
        ⟪∇ V z.1, ∇ (fun x ↦ ∫ y, f (x, y) ∂ρ) z.1⟫)) * g z ∂π.prod ρ = 0)
    {v : E → ℝ} (hv : ContDiff ℝ ∞ v) (hvc : HasCompactSupport v) :
    ∫ x, (v x - t * ρ.real univ * (Δ v x - ⟪∇ V x, ∇ v x⟫)) * ∫ y, g (x, y) ∂ρ ∂π = 0 := by
  have hv2 : ContDiff ℝ 2 v := hv.of_le (by simp)
  obtain ⟨hL, hLc⟩ := continuous_and_hasCompactSupport_laplacian_sub hV hv2 hvc
  obtain ⟨hvg, hvg'⟩ := integrable_and_integral_fst_mul_eq hg hv.continuous hvc
  obtain ⟨-, hLg'⟩ := integrable_and_integral_fst_mul_eq hg hL hLc
  obtain ⟨ψ, _, -, hψ, hψ1⟩ := exists_expanding_cutoff (E := F)
  have hlim1 : Tendsto (fun k ↦ ∫ z, v z.1 * ψ k z.2 * g z ∂π.prod ρ) atTop
      (𝓝 (∫ z, v z.1 * g z ∂π.prod ρ)) := by
    refine tendsto_integral_of_dominated_convergence (fun z ↦ ‖v z.1 * g z‖) (fun k ↦ ?_)
      hvg.norm (fun k ↦ .of_forall fun z ↦ ?_) (.of_forall fun z ↦ ?_)
    · exact ((hv.continuous.comp continuous_fst).mul
        ((hψ k).1.continuous.comp continuous_snd)).aestronglyMeasurable.mul hg.aestronglyMeasurable
    · rw [mul_right_comm, norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) ((hψ k).2.2 z.2).1
    · simpa using ((hψ1 z.2).const_mul (v z.1)).mul_const (g z)
  have hlim2 : Tendsto (fun k ↦ ∫ y, ψ k y ∂ρ) atTop (𝓝 (ρ.real univ)) := by
    simpa using tendsto_integral_of_dominated_convergence (μ := ρ) (f := fun _ ↦ (1 : ℝ))
      (fun _ ↦ 1) (fun k ↦ (hψ k).1.continuous.aestronglyMeasurable) (integrable_const _)
      (fun k ↦ .of_forall fun y ↦ ((hψ k).2.2 y).1) (.of_forall hψ1)
  have hlim := tendsto_nhds_unique hlim1 (((hlim2.const_mul t).mul_const _).congr fun k ↦
    (integral_mul_mul_eq_of_forall_integral_eq_zero hV hg h hv hvc (hψ k).1 (hψ k).2.1).symm)
  have hG := hg.integral_prod_left one_le_two
  rw [hvg', hLg', ← integral_const_mul, ← sub_eq_zero, ← integral_sub] at hlim
  · rw [← hlim]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    ring
  · exact MemLp.integrable_mul (p := 2) (q := 2) (hv.continuous.memLp_of_hasCompactSupport hvc) hG
  · exact (MemLp.integrable_mul (p := 2) (q := 2) (hL.memLp_of_hasCompactSupport hLc)
      hG).const_mul _

/-- If the weak equation in the position variable has no nonzero solution in `L²(π)`, then its
analogue on `L²(π ⊗ ρ)`, in which the operator acts on the average over the second variable, has
none either. -/
private theorem ae_eq_zero_prod_of_forall_ae_eq_zero [IsFiniteMeasure π] [IsFiniteMeasure ρ]
    (hV : ContDiff ℝ 1 V) (ht : 0 ≤ t)
    (hπ : ∀ s : ℝ, 0 ≤ s → ∀ g : E → ℝ, MemLp g 2 π → (∀ v : E → ℝ, ContDiff ℝ ∞ v →
      HasCompactSupport v → ∫ x, (v x - s * (Δ v x - ⟪∇ V x, ∇ v x⟫)) * g x ∂π = 0) → g =ᵐ[π] 0)
    {g : E × F → ℝ} (hg : MemLp g 2 (π.prod ρ))
    (h : ∀ f : E × F → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      ∫ z, (f z - t * (Δ (fun x ↦ ∫ y, f (x, y) ∂ρ) z.1 -
        ⟪∇ V z.1, ∇ (fun x ↦ ∫ y, f (x, y) ∂ρ) z.1⟫)) * g z ∂π.prod ρ = 0) :
    g =ᵐ[π.prod ρ] 0 := by
  have hG : (fun x ↦ ∫ y, g (x, y) ∂ρ) =ᵐ[π] 0 :=
    hπ (t * ρ.real univ) (by positivity) _ (hg.integral_prod_left one_le_two) fun _ hv hvc ↦
      integral_mul_integral_eq_zero_of_forall_integral_eq_zero hV hg h hv hvc
  -- So the operator part of the weak equation vanishes, and `g` is orthogonal to test functions.
  refine ae_eq_zero_of_integral_contDiff_smul_eq_zero (hg.locallyIntegrable one_le_two)
    fun f hf hfc ↦ ?_
  obtain ⟨hL, hLc⟩ := continuous_and_hasCompactSupport_laplacian_sub hV
    ((contDiff_integral_of_contDiff_of_hasCompactSupport (ν := ρ) (n := ⊤) hf hfc).of_le
      (by simp)) (hasCompactSupport_integral_of_hasCompactSupport_uncurry (f := Function.curry f)
        hfc)
  have hLg : ∫ z, (Δ (fun x ↦ ∫ y, f (x, y) ∂ρ) z.1 -
      ⟪∇ V z.1, ∇ (fun x ↦ ∫ y, f (x, y) ∂ρ) z.1⟫) * g z ∂π.prod ρ = 0 := by
    rw [(integrable_and_integral_fst_mul_eq hg hL hLc).2]
    exact integral_eq_zero_of_ae (hG.mono fun x hx ↦ by simp [hx])
  have hfg : Integrable (fun z ↦ f z * g z) (π.prod ρ) :=
    MemLp.integrable_mul (p := 2) (q := 2) (hf.continuous.memLp_of_hasCompactSupport hfc) hg
  have := h f hf hfc
  simp only [sub_mul (f _), mul_assoc t] at this
  rwa [integral_sub hfg ((integrable_and_integral_fst_mul_eq hg hL hLc).1.const_mul t),
    integral_const_mul, hLg, mul_zero, sub_zero] at this

end Prod

/-- The operator `Δ - ⟪∇ V, ∇ ·⟫` is additive on `C²` functions. -/
private theorem laplacian_sub_inner_gradient_add {u v : E → ℝ} (hu : ContDiff ℝ 2 u)
    (hv : ContDiff ℝ 2 v) (x : E) :
    Δ (u + v) x - ⟪∇ V x, ∇ (u + v) x⟫ =
      (Δ u x - ⟪∇ V x, ∇ u x⟫) + (Δ v x - ⟪∇ V x, ∇ v x⟫) := by
  rw [hu.contDiffAt.laplacian_add hv.contDiffAt, gradient_add
    (hu.differentiable two_ne_zero x) (hv.differentiable two_ne_zero x), inner_add_right]
  ring

/-- The operator `Δ - ⟪∇ V, ∇ ·⟫` is homogeneous on `C²` functions. -/
private theorem laplacian_sub_inner_gradient_smul {v : E → ℝ} (c : ℝ) (hv : ContDiff ℝ 2 v)
    (x : E) :
    Δ (c • v) x - ⟪∇ V x, ∇ (c • v) x⟫ = c * (Δ v x - ⟪∇ V x, ∇ v x⟫) := by
  rw [laplacian_smul c hv.contDiffAt, gradient_const_smul, real_inner_smul_right, smul_eq_mul,
    starRingEnd_apply, star_trivial]
  ring

section Weighted

variable [MeasurableSpace E] [BorelSpace E]

/-- If the weak equation `∫ (v - t (Δ v - ⟪∇ V, ∇ v⟫)) g dπ = 0` has no nonzero solution
`g ∈ L²(π)`, then the functions `v - t (Δ v - ⟪∇ V, ∇ v⟫)` are dense in `L²(π)`. -/
private theorem dense_of_forall_ae_eq_zero {π : Measure E} [IsFiniteMeasureOnCompacts π]
    (hV : ContDiff ℝ 1 V)
    (hπ : ∀ g : E → ℝ, MemLp g 2 π → (∀ v : E → ℝ, ContDiff ℝ ∞ v → HasCompactSupport v →
      ∫ x, (v x - t * (Δ v x - ⟪∇ V x, ∇ v x⟫)) * g x ∂π = 0) → g =ᵐ[π] 0) :
    Dense {u : Lp ℝ 2 π | ∃ v : E → ℝ, ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧
      u =ᵐ[π] fun x ↦ v x - t * (Δ v x - ⟪∇ V x, ∇ v x⟫)} := by
  have h2 {v : E → ℝ} (hv : ContDiff ℝ ∞ v) : ContDiff ℝ 2 v := hv.of_le (by simp)
  let W : Submodule ℝ (E → ℝ) :=
    { carrier := {f | ∃ v : E → ℝ, ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧
        f = fun x ↦ v x - t * (Δ v x - ⟪∇ V x, ∇ v x⟫)}
      add_mem' := by
        rintro _ _ ⟨u, hu, huc, rfl⟩ ⟨v, hv, hvc, rfl⟩
        refine ⟨u + v, hu.add hv, huc.add hvc, funext fun x ↦ ?_⟩
        rw [laplacian_sub_inner_gradient_add (h2 hu) (h2 hv)]
        simp only [Pi.add_apply]
        ring
      zero_mem' := ⟨0, contDiff_const, .zero, funext fun x ↦ by simp⟩
      smul_mem' := by
        rintro c _ ⟨v, hv, hvc, rfl⟩
        refine ⟨c • v, hv.const_smul c, hvc.smul_left (f := fun _ ↦ c), funext fun x ↦ ?_⟩
        rw [laplacian_sub_inner_gradient_smul c (h2 hv)]
        simp only [Pi.smul_apply, smul_eq_mul]
        ring }
  have hW := dense_setOf_ae_eq_of_forall_integral_inner_eq_zero (μ := π) W (by
    rintro _ ⟨v, hv, hvc, rfl⟩
    obtain ⟨hL, hLc⟩ := continuous_and_hasCompactSupport_laplacian_sub hV (h2 hv) hvc
    exact (hv.continuous.sub (hL.const_mul t)).memLp_of_hasCompactSupport
      (hvc.sub (hLc.mul_left (f := fun _ ↦ t)))) fun g hg h ↦ hπ g hg fun v hv hvc ↦ by
    simpa [mul_comm] using h _ ⟨v, hv, hvc, rfl⟩
  convert hW using 3 with u
  exact ⟨fun ⟨v, hv, hvc, hu⟩ ↦ ⟨_, ⟨v, hv, hvc, rfl⟩, hu⟩,
    fun ⟨_, ⟨v, hv, hvc, hf⟩, hu⟩ ↦ ⟨v, hv, hvc, hf ▸ hu⟩⟩

/-- **Essential self-adjointness of the generator of overdamped Langevin dynamics.** Let `V` be a
`C¹` potential on a finite-dimensional real inner product space and `t ≥ 0`. As `v` ranges over the
smooth compactly supported functions, the functions `v - t (Δ v - ⟪∇ V, ∇ v⟫)` are dense in
`L²(e^{-V} μ)`. The weight `e^{-V}` need not be integrable, and `V` needs no lower bound. -/
theorem dense_setOf_ae_eq_sub_laplacian_sub_inner_gradient_withDensity {μ : Measure E}
    [μ.IsAddHaarMeasure] (hV : ContDiff ℝ 1 V) (ht : 0 ≤ t) :
    Dense {u : Lp ℝ 2 (μ.withDensity fun x ↦ ENNReal.ofReal (Real.exp (-V x))) |
      ∃ v : E → ℝ, ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧
        u =ᵐ[μ.withDensity fun x ↦ ENNReal.ofReal (Real.exp (-V x))]
          fun x ↦ v x - t * (Δ v x - ⟪∇ V x, ∇ v x⟫)} := by
  have : IsLocallyFiniteMeasure (μ.withDensity fun x ↦ ENNReal.ofReal (Real.exp (-V x))) :=
    IsLocallyFiniteMeasure.withDensity_ofReal hV.continuous.neg.rexp
  exact dense_of_forall_ae_eq_zero hV fun g hg h ↦
    ae_eq_zero_of_forall_integral_sub_laplacian_sub_inner_gradient_eq_zero hV ht hg h

end Weighted

section Gibbs

variable [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

/-- Weak solutions `g ∈ L²` of `g = t (Δ g - ⟪∇ V, ∇ g⟫)` against the Gibbs law of a `C¹` potential
`V` vanish. -/
private theorem ae_eq_zero_gibbsMeasure (hV : ContDiff ℝ 1 V) (ht : 0 ≤ t) {g : E → ℝ}
    (hg : MemLp g 2 (gibbsMeasure V))
    (h : ∀ v : E → ℝ, ContDiff ℝ ∞ v → HasCompactSupport v →
      ∫ x, (v x - t * (Δ v x - ⟪∇ V x, ∇ v x⟫)) * g x ∂gibbsMeasure V = 0) :
    g =ᵐ[gibbsMeasure V] 0 := by
  by_cases hZ : Integrable fun x ↦ Real.exp (-V x)
  · -- The normalising constant of the Gibbs law is absorbed into the potential.
    have hπ : gibbsMeasure V = (volume : Measure E).withDensity fun x ↦
        ENNReal.ofReal (Real.exp (-(V x + Real.log (∫ y, Real.exp (-V y))))) := by
      rw [gibbsMeasure_def, Measure.tilted]
      simp_rw [neg_add, Real.exp_add, Real.exp_neg (Real.log _),
        Real.exp_log (integral_exp_pos hZ), div_eq_mul_inv]
    rw [hπ] at hg h ⊢
    refine ae_eq_zero_of_forall_integral_sub_laplacian_sub_inner_gradient_eq_zero
      (hV.add contDiff_const) ht hg fun v hv hvc ↦ ?_
    simpa only [gradient_add_const] using h v hv hvc
  · simp [gibbsMeasure_of_not_integrable hZ, Filter.EventuallyEq]

/-- **Essential self-adjointness of the Gibbs generator.** For a `C¹` potential `V` on a
finite-dimensional real inner product space and `t ≥ 0`, the functions
`v - t (Δ v - ⟪∇ V, ∇ v⟫)`, with `v` smooth and compactly supported, are dense in `L²` of the Gibbs
law of `V`. -/
theorem dense_setOf_ae_eq_sub_laplacian_sub_inner_gradient_gibbsMeasure (hV : ContDiff ℝ 1 V)
    (ht : 0 ≤ t) :
    Dense {u : Lp ℝ 2 (gibbsMeasure V) | ∃ v : E → ℝ, ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧
      u =ᵐ[gibbsMeasure V] fun x ↦ v x - t * (Δ v x - ⟪∇ V x, ∇ v x⟫)} :=
  dense_of_forall_ae_eq_zero hV fun _ hg h ↦ ae_eq_zero_gibbsMeasure hV ht hg h

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

/-- **Essential self-adjointness of the macroscopic operator of Langevin dynamics.** Let `V` be a
`C¹` potential on a finite-dimensional real inner product space `E`, let `ρ` be a finite measure on
a finite-dimensional real normed space `F` of velocities, and let `t ≥ 0`. For a function `f` of the
position and the velocity, write `f_S x = ∫ y, f (x, y) ∂ρ` for its velocity average. The functions
`f - t (Δ f_S - ⟪∇ V, ∇ f_S⟫)`, with `f` smooth and compactly supported on `E × F`, are dense in
`L²` of the product of the Gibbs law of `V` with `ρ`. -/
theorem dense_setOf_ae_eq_sub_laplacian_sub_inner_gradient_integral_gibbsMeasure_prod
    (ρ : Measure F) [IsFiniteMeasure ρ] (hV : ContDiff ℝ 1 V) (ht : 0 ≤ t) :
    Dense {u : Lp ℝ 2 ((gibbsMeasure V).prod ρ) | ∃ f : E × F → ℝ, ContDiff ℝ ∞ f ∧
      HasCompactSupport f ∧ u =ᵐ[(gibbsMeasure V).prod ρ] fun z ↦
        f z - t * (Δ (fun x ↦ ∫ y, f (x, y) ∂ρ) z.1 -
          ⟪∇ V z.1, ∇ (fun x ↦ ∫ y, f (x, y) ∂ρ) z.1⟫)} := by
  have h2 {f : E × F → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
      ContDiff ℝ 2 fun x ↦ ∫ y, f (x, y) ∂ρ :=
    (contDiff_integral_of_contDiff_of_hasCompactSupport (n := ⊤) hf hfc).of_le (by simp)
  have hint {f : E × F → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) (x : E) :
      Integrable (fun y ↦ f (x, y)) ρ :=
    (hf.continuous.comp (.prodMk_right x)).integrable_of_hasCompactSupport
      (.intro (hfc.isCompact.image continuous_snd) fun y hy ↦
        image_eq_zero_of_notMem_tsupport (f := f) fun h ↦ hy ⟨(x, y), h, rfl⟩)
  let W : Submodule ℝ (E × F → ℝ) :=
    { carrier := {u | ∃ f : E × F → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
        u = fun z ↦ f z - t * (Δ (fun x ↦ ∫ y, f (x, y) ∂ρ) z.1 -
          ⟪∇ V z.1, ∇ (fun x ↦ ∫ y, f (x, y) ∂ρ) z.1⟫)}
      add_mem' := by
        rintro _ _ ⟨f, hf, hfc, rfl⟩ ⟨g, hg, hgc, rfl⟩
        refine ⟨f + g, hf.add hg, hfc.add hgc, funext fun z ↦ ?_⟩
        have : (fun x ↦ ∫ y, (f + g) (x, y) ∂ρ) =
            (fun x ↦ ∫ y, f (x, y) ∂ρ) + fun x ↦ ∫ y, g (x, y) ∂ρ :=
          funext fun x ↦ integral_add (hint hf hfc x) (hint hg hgc x)
        rw [this, laplacian_sub_inner_gradient_add (h2 hf hfc) (h2 hg hgc)]
        simp only [Pi.add_apply]
        ring
      zero_mem' := ⟨0, contDiff_const, .zero, funext fun z ↦ by simp⟩
      smul_mem' := by
        rintro c _ ⟨f, hf, hfc, rfl⟩
        refine ⟨c • f, hf.const_smul c, hfc.smul_left (f := fun _ ↦ c), funext fun z ↦ ?_⟩
        have : (fun x ↦ ∫ y, (c • f) (x, y) ∂ρ) = c • fun x ↦ ∫ y, f (x, y) ∂ρ :=
          funext fun x ↦ integral_const_mul c _
        rw [this, laplacian_sub_inner_gradient_smul c (h2 hf hfc)]
        simp only [Pi.smul_apply, smul_eq_mul]
        ring }
  have hW := dense_setOf_ae_eq_of_forall_integral_inner_eq_zero (μ := (gibbsMeasure V).prod ρ) W (by
    rintro _ ⟨f, hf, hfc, rfl⟩
    obtain ⟨hL, hLc⟩ := continuous_and_hasCompactSupport_laplacian_sub hV (h2 hf hfc)
      (hasCompactSupport_integral_of_hasCompactSupport_uncurry (f := Function.curry f) hfc)
    exact (hf.continuous.memLp_of_hasCompactSupport hfc).sub
      (((hL.memLp_of_hasCompactSupport hLc).comp_fst ρ).const_mul t)) fun g hg h ↦
    ae_eq_zero_prod_of_forall_ae_eq_zero hV ht
      (fun s hs g hg h ↦ ae_eq_zero_gibbsMeasure hV hs hg h) hg fun f hf hfc ↦ by
        simpa [mul_comm] using h _ ⟨f, hf, hfc, rfl⟩
  convert hW using 3 with u
  exact ⟨fun ⟨f, hf, hfc, hu⟩ ↦ ⟨_, ⟨f, hf, hfc, rfl⟩, hu⟩,
    fun ⟨_, ⟨f, hf, hfc, hu'⟩, hu⟩ ↦ ⟨f, hf, hfc, hu' ▸ hu⟩⟩

end Gibbs

end TauCeti
