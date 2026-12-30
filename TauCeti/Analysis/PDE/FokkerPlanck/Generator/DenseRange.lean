/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.FokkerPlanck.Generator.Basic
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.ParametricIntegral.CompactSupport
import TauCeti.Analysis.PDE.FokkerPlanck.Generator.WeakSolution
import TauCeti.MeasureTheory.Function.L2Space.Dense
import TauCeti.MeasureTheory.Function.Lp.AverageProduct
import TauCeti.MeasureTheory.Integral.Prod.Basic
import TauCeti.MeasureTheory.Integral.Prod.CompactSupport
import TauCeti.Topology.Algebra.Support.Prod

/-!
# Essential self-adjointness of the Gibbs and macroscopic operators of Langevin dynamics

Let `V` be a `C¹` potential on a finite-dimensional real inner product space `E`, and let
`L v = Δ v - ⟪∇ V, ∇ v⟫` (`TauCeti.gibbsGenerator V v`) be the generator of overdamped Langevin
dynamics, which is symmetric and nonpositive on `L²` of the Gibbs law of `V`. A symmetric
nonpositive operator is essentially self-adjoint if and only if `1 - t L` has dense range for some
`t > 0`. We prove this density for every `t ≥ 0`, with the smooth compactly supported functions as
domain. No growth condition on `V` is needed.

For the Langevin dynamics on the phase space `E × F` of positions and velocities, with `ρ` the law
of the velocities, the abstract hypocoercivity method needs the same statement for the macroscopic
operator, which applies `L` to the velocity average `f_S x = ∫ y, f (x, y) ∂ρ` of a function `f`.

## Main results

* `TauCeti.dense_setOf_ae_eq_sub_mul_gibbsGenerator_withDensity`: density in `L²(exp (-V) μ)` for a
  Haar measure `μ`, where the weight need not be integrable.
* `TauCeti.dense_setOf_ae_eq_sub_mul_gibbsGenerator_gibbsMeasure`: density in `L²` of the Gibbs law
  of `V`.
* `TauCeti.dense_setOf_ae_eq_sub_mul_gibbsGenerator_integral_withDensity_prod`,
  `TauCeti.dense_setOf_ae_eq_sub_mul_gibbsGenerator_integral_gibbsMeasure_prod`: density for the
  macroscopic operator, in `L²` of the product of either measure with a finite measure `ρ`.

## Proof

By duality, density in `L²` means that weak solutions `g` of `g = t L g` vanish, which is
`TauCeti.ae_eq_zero_of_forall_integral_sub_mul_gibbsGenerator_eq_zero`. On the phase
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

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {V : E → ℝ} {t : ℝ}

/-- If `T` is linear on smooth compactly supported functions, with values in `L²(π)`, and no nonzero
`g ∈ L²(π)` is orthogonal to its range, then that range is dense in `L²(π)`. -/
private theorem dense_setOf_ae_eq_of_forall_ae_eq_zero {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] [MeasurableSpace G] {π : Measure G} {T : (G → ℝ) → G → ℝ}
    (hadd : ∀ u v : G → ℝ, ContDiff ℝ ∞ u → HasCompactSupport u → ContDiff ℝ ∞ v →
      HasCompactSupport v → T (u + v) = T u + T v)
    (hsmul : ∀ (c : ℝ) (v : G → ℝ), T (c • v) = c • T v)
    (hT : ∀ v : G → ℝ, ContDiff ℝ ∞ v → HasCompactSupport v → MemLp (T v) 2 π)
    (h : ∀ g : G → ℝ, MemLp g 2 π → (∀ v : G → ℝ, ContDiff ℝ ∞ v → HasCompactSupport v →
      ∫ x, T v x * g x ∂π = 0) → g =ᵐ[π] 0) :
    Dense {u : Lp ℝ 2 π | ∃ v : G → ℝ, ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ u =ᵐ[π] T v} := by
  let W : Submodule ℝ (G → ℝ) :=
    { carrier := {f | ∃ v : G → ℝ, ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ f = T v}
      add_mem' := by
        rintro _ _ ⟨u, hu, huc, rfl⟩ ⟨v, hv, hvc, rfl⟩
        exact ⟨u + v, hu.add hv, huc.add hvc, (hadd u v hu huc hv hvc).symm⟩
      zero_mem' := ⟨0, contDiff_const, .zero, by simpa using (hsmul 0 0).symm⟩
      smul_mem' := by
        rintro c _ ⟨v, hv, hvc, rfl⟩
        exact ⟨c • v, hv.const_smul c, hvc.smul_left (f := fun _ ↦ c), (hsmul c v).symm⟩ }
  have hW := W.dense_setOf_ae_eq_of_forall_integral_inner_eq_zero (μ := π)
    (by rintro _ ⟨v, hv, hvc, rfl⟩; exact hT v hv hvc)
    fun g hg h' ↦ h g hg fun v hv hvc ↦ by simpa [mul_comm] using h' _ ⟨v, hv, hvc, rfl⟩
  convert hW using 3 with u
  exact ⟨fun ⟨v, hv, hvc, hu⟩ ↦ ⟨_, ⟨v, hv, hvc, rfl⟩, hu⟩,
    fun ⟨_, ⟨v, hv, hvc, hf⟩, hu⟩ ↦ ⟨v, hv, hvc, hf ▸ hu⟩⟩

section Prod

variable [MeasurableSpace E] [BorelSpace E] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] {π : Measure E} {ρ : Measure F}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ F] in
/-- The average over the second variable of a smooth compactly supported function is `C²`. -/
private theorem contDiff_two_integral [IsFiniteMeasure ρ] {f : E × F → ℝ} (hf : ContDiff ℝ ∞ f)
    (hfc : HasCompactSupport f) : ContDiff ℝ 2 fun x ↦ ∫ y, f (x, y) ∂ρ :=
  (contDiff_integral_of_contDiff_of_hasCompactSupport (n := ⊤) hf hfc).of_le (by simp)

omit [FiniteDimensional ℝ F] in
/-- The generator maps the average over the second variable of a smooth compactly supported function
into `L²(π)`. -/
private theorem memLp_gibbsGenerator_integral [IsFiniteMeasureOnCompacts π] [IsFiniteMeasure ρ]
    (hV : ContDiff ℝ 1 V) {f : E × F → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    MemLp (gibbsGenerator V fun x ↦ ∫ y, f (x, y) ∂ρ) 2 π :=
  (hV.continuous_gibbsGenerator (contDiff_two_integral hf hfc)).memLp_of_hasCompactSupport
    ((hasCompactSupport_integral_of_hasCompactSupport_uncurry
      (f := Function.curry f) hfc).gibbsGenerator V)

/-- The weak equation for `g` on the product, tested with `v(x) ψ(y)`. -/
private theorem integral_mul_mul_eq_of_forall_integral_eq_zero [IsFiniteMeasureOnCompacts π]
    [IsFiniteMeasure ρ] (hV : ContDiff ℝ 1 V) {g : E × F → ℝ} (hg : MemLp g 2 (π.prod ρ))
    (h : ∀ f : E × F → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      ∫ z, (f z - t * gibbsGenerator V (fun x ↦ ∫ y, f (x, y) ∂ρ) z.1) * g z ∂π.prod ρ = 0)
    {v : E → ℝ} (hv : ContDiff ℝ ∞ v) (hvc : HasCompactSupport v) {ψ : F → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) :
    ∫ z, v z.1 * ψ z.2 * g z ∂π.prod ρ =
      t * (∫ y, ψ y ∂ρ) * ∫ z, gibbsGenerator V v z.1 * g z ∂π.prod ρ := by
  have hv2 : ContDiff ℝ 2 v := hv.of_le (by simp)
  have hL : MemLp (gibbsGenerator V v) 2 π :=
    (hV.continuous_gibbsGenerator hv2).memLp_of_hasCompactSupport (hvc.gibbsGenerator V)
  have hf : ContDiff ℝ ∞ fun z : E × F ↦ v z.1 * ψ z.2 :=
    (hv.comp contDiff_fst).mul (hψ.comp contDiff_snd)
  have hfc : HasCompactSupport fun z : E × F ↦ v z.1 * ψ z.2 :=
    hasCompactSupport_fst_mul_snd hvc hψc
  have hav : (fun x ↦ ∫ y, v x * ψ y ∂ρ) = (∫ y, ψ y ∂ρ) • v := by
    ext x
    simp [integral_const_mul, mul_comm]
  have hfg : Integrable (fun z : E × F ↦ v z.1 * ψ z.2 * g z) (π.prod ρ) :=
    MemLp.integrable_mul (p := 2) (q := 2) (hf.continuous.memLp_of_hasCompactSupport hfc) hg
  have hLg : Integrable (fun z : E × F ↦ gibbsGenerator V v z.1 * g z) (π.prod ρ) :=
    hL.integrable_fst_smul hg
  have := h _ hf hfc
  simp only [hav, gibbsGenerator_const_smul, Pi.smul_apply, smul_eq_mul, sub_mul] at this
  rw [← integral_const_mul, ← sub_eq_zero, ← integral_sub hfg (hLg.const_mul _), ← this]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  ring

/-- If `g` solves the weak equation on the product, then its average over the second variable solves
the weak equation in the position variable, with the parameter `t ρ(F)`. -/
private theorem integral_mul_integral_eq_zero_of_forall_integral_eq_zero
    [IsFiniteMeasureOnCompacts π] [IsFiniteMeasure ρ] (hV : ContDiff ℝ 1 V) {g : E × F → ℝ}
    (hg : MemLp g 2 (π.prod ρ))
    (h : ∀ f : E × F → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      ∫ z, (f z - t * gibbsGenerator V (fun x ↦ ∫ y, f (x, y) ∂ρ) z.1) * g z ∂π.prod ρ = 0)
    {v : E → ℝ} (hv : ContDiff ℝ ∞ v) (hvc : HasCompactSupport v) :
    ∫ x, (v x - t * ρ.real univ * gibbsGenerator V v x) * ∫ y, g (x, y) ∂ρ ∂π = 0 := by
  have hv2 : ContDiff ℝ 2 v := hv.of_le (by simp)
  have hL : MemLp (gibbsGenerator V v) 2 π :=
    (hV.continuous_gibbsGenerator hv2).memLp_of_hasCompactSupport (hvc.gibbsGenerator V)
  have hvL : MemLp v 2 π := hv.continuous.memLp_of_hasCompactSupport hvc
  have hvg := hvL.integrable_fst_smul hg
  have hvg' := hvL.integral_fst_smul hg
  have hLg' := hL.integral_fst_smul hg
  simp only [smul_eq_mul] at hvg hvg' hLg'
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
  · exact MemLp.integrable_mul (p := 2) (q := 2) hvL hG
  · exact (MemLp.integrable_mul (p := 2) (q := 2) hL hG).const_mul _

/-- If the weak equation in the position variable has no nonzero solution in `L²(π)`, then its
analogue on `L²(π ⊗ ρ)`, in which the operator acts on the average over the second variable, has
none either. -/
private theorem ae_eq_zero_prod_of_forall_ae_eq_zero [IsFiniteMeasureOnCompacts π]
    [IsFiniteMeasure ρ] (hV : ContDiff ℝ 1 V) (ht : 0 ≤ t)
    (hπ : ∀ s : ℝ, 0 ≤ s → ∀ g : E → ℝ, MemLp g 2 π → (∀ v : E → ℝ, ContDiff ℝ ∞ v →
      HasCompactSupport v → ∫ x, (v x - s * gibbsGenerator V v x) * g x ∂π = 0) → g =ᵐ[π] 0)
    {g : E × F → ℝ} (hg : MemLp g 2 (π.prod ρ))
    (h : ∀ f : E × F → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      ∫ z, (f z - t * gibbsGenerator V (fun x ↦ ∫ y, f (x, y) ∂ρ) z.1) * g z ∂π.prod ρ = 0) :
    g =ᵐ[π.prod ρ] 0 := by
  have hG : (fun x ↦ ∫ y, g (x, y) ∂ρ) =ᵐ[π] 0 :=
    hπ (t * ρ.real univ) (by positivity) _ (hg.integral_prod_left one_le_two) fun _ hv hvc ↦
      integral_mul_integral_eq_zero_of_forall_integral_eq_zero hV hg h hv hvc
  -- So the operator part of the weak equation vanishes, and `g` is orthogonal to test functions.
  refine ae_eq_zero_of_integral_contDiff_smul_eq_zero (hg.locallyIntegrable one_le_two)
    fun f hf hfc ↦ ?_
  have hL : MemLp (gibbsGenerator V fun x ↦ ∫ y, f (x, y) ∂ρ) 2 π :=
    memLp_gibbsGenerator_integral hV hf hfc
  have hLi : Integrable (fun z : E × F ↦ gibbsGenerator V (fun x ↦ ∫ y, f (x, y) ∂ρ) z.1 * g z)
      (π.prod ρ) := hL.integrable_fst_smul hg
  have hLg : ∫ z, gibbsGenerator V (fun x ↦ ∫ y, f (x, y) ∂ρ) z.1 * g z ∂π.prod ρ = 0 := by
    refine (hL.integral_fst_smul hg).trans (integral_eq_zero_of_ae (hG.mono fun x hx ↦ ?_))
    simp [hx]
  have hfg : Integrable (fun z ↦ f z * g z) (π.prod ρ) :=
    MemLp.integrable_mul (p := 2) (q := 2) (hf.continuous.memLp_of_hasCompactSupport hfc) hg
  have := h f hf hfc
  simp only [sub_mul (f _), mul_assoc t] at this
  rwa [integral_sub hfg (hLi.const_mul t), integral_const_mul, hLg, mul_zero, sub_zero] at this

/-- If the weak equation in the position variable has no nonzero solution in `L²(π)`, then the
functions `f - t L f_S`, where `f_S` is the average of `f` over the second variable, are dense in
`L²(π ⊗ ρ)`. -/
private theorem dense_prod_of_forall_ae_eq_zero (π : Measure E) [IsFiniteMeasureOnCompacts π]
    (ρ : Measure F) [IsFiniteMeasure ρ] (hV : ContDiff ℝ 1 V) (ht : 0 ≤ t)
    (hπ : ∀ s : ℝ, 0 ≤ s → ∀ g : E → ℝ, MemLp g 2 π → (∀ v : E → ℝ, ContDiff ℝ ∞ v →
      HasCompactSupport v → ∫ x, (v x - s * gibbsGenerator V v x) * g x ∂π = 0) → g =ᵐ[π] 0) :
    Dense {u : Lp ℝ 2 (π.prod ρ) | ∃ f : E × F → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      u =ᵐ[π.prod ρ] fun z ↦ f z - t * gibbsGenerator V (fun x ↦ ∫ y, f (x, y) ∂ρ) z.1} := by
  refine dense_setOf_ae_eq_of_forall_ae_eq_zero
    (T := fun f z ↦ f z - t * gibbsGenerator V (fun x ↦ ∫ y, f (x, y) ∂ρ) z.1)
    (fun f g hf hfc hg hgc ↦ funext fun z ↦ ?_) (fun c f ↦ funext fun z ↦ ?_)
    (fun f hf hfc ↦ (hf.continuous.memLp_of_hasCompactSupport hfc).sub
      (((memLp_gibbsGenerator_integral hV hf hfc).comp_fst ρ).const_mul t))
    fun g hg h ↦ ae_eq_zero_prod_of_forall_ae_eq_zero hV ht hπ hg h
  · have : (fun x ↦ ∫ y, (f + g) (x, y) ∂ρ) =
        (fun x ↦ ∫ y, f (x, y) ∂ρ) + fun x ↦ ∫ y, g (x, y) ∂ρ :=
      funext fun x ↦ integral_add
        (hf.continuous.integrable_section_of_hasCompactSupport_uncurry
          (f := Function.curry f) hfc x)
        (hg.continuous.integrable_section_of_hasCompactSupport_uncurry
          (f := Function.curry g) hgc x)
    rw [this, gibbsGenerator_add (contDiff_two_integral hf hfc).contDiffAt
      (contDiff_two_integral hg hgc).contDiffAt]
    simp only [Pi.add_apply]
    ring
  · have : (fun x ↦ ∫ y, (c • f) (x, y) ∂ρ) = c • fun x ↦ ∫ y, f (x, y) ∂ρ :=
      funext fun x ↦ integral_const_mul c _
    rw [this, gibbsGenerator_const_smul]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring

end Prod

section Weighted

variable [MeasurableSpace E] [BorelSpace E]

/-- If the weak equation `∫ (v - t L v) g dπ = 0` has no nonzero solution `g ∈ L²(π)`, then the
functions `v - t L v` are dense in `L²(π)`. -/
private theorem dense_of_forall_ae_eq_zero {π : Measure E} [IsFiniteMeasureOnCompacts π]
    (hV : ContDiff ℝ 1 V)
    (hπ : ∀ g : E → ℝ, MemLp g 2 π → (∀ v : E → ℝ, ContDiff ℝ ∞ v → HasCompactSupport v →
      ∫ x, (v x - t * gibbsGenerator V v x) * g x ∂π = 0) → g =ᵐ[π] 0) :
    Dense {u : Lp ℝ 2 π | ∃ v : E → ℝ, ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧
      u =ᵐ[π] fun x ↦ v x - t * gibbsGenerator V v x} := by
  have h2 {v : E → ℝ} (hv : ContDiff ℝ ∞ v) : ContDiff ℝ 2 v := hv.of_le (by simp)
  refine dense_setOf_ae_eq_of_forall_ae_eq_zero (T := fun v x ↦ v x - t * gibbsGenerator V v x)
    (fun u v hu _ hv _ ↦ funext fun x ↦ ?_) (fun c v ↦ funext fun x ↦ ?_)
    (fun v hv hvc ↦ (hv.continuous.memLp_of_hasCompactSupport hvc).sub
      (((hV.continuous_gibbsGenerator (h2 hv)).memLp_of_hasCompactSupport
        (hvc.gibbsGenerator V)).const_mul t)) hπ
  · simp only [gibbsGenerator_add (h2 hu).contDiffAt (h2 hv).contDiffAt, Pi.add_apply]
    ring
  · simp only [gibbsGenerator_const_smul, Pi.smul_apply, smul_eq_mul]
    ring

/-- **Essential self-adjointness of the generator of overdamped Langevin dynamics.** Let `V` be a
`C¹` potential on a finite-dimensional real inner product space and `t ≥ 0`. As `v` ranges over the
smooth compactly supported functions, the functions `v - t (Δ v - ⟪∇ V, ∇ v⟫)` are dense in
`L²(e^{-V} μ)`. The weight `e^{-V}` need not be integrable, and `V` needs no lower bound. -/
theorem dense_setOf_ae_eq_sub_mul_gibbsGenerator_withDensity {μ : Measure E}
    [μ.IsAddHaarMeasure] (hV : ContDiff ℝ 1 V) (ht : 0 ≤ t) :
    Dense {u : Lp ℝ 2 (μ.withDensity fun x ↦ ENNReal.ofReal (Real.exp (-V x))) |
      ∃ v : E → ℝ, ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧
        u =ᵐ[μ.withDensity fun x ↦ ENNReal.ofReal (Real.exp (-V x))]
          fun x ↦ v x - t * gibbsGenerator V v x} := by
  have : IsLocallyFiniteMeasure (μ.withDensity fun x ↦ ENNReal.ofReal (Real.exp (-V x))) :=
    IsLocallyFiniteMeasure.withDensity_ofReal hV.continuous.neg.rexp
  exact dense_of_forall_ae_eq_zero hV fun g hg h ↦
    ae_eq_zero_of_forall_integral_sub_mul_gibbsGenerator_eq_zero hV ht hg h

/-- **Essential self-adjointness of the macroscopic operator, for a weight that need not be
integrable.** Let `V` be a `C¹` potential on a finite-dimensional real inner product space `E`, let
`ρ` be a finite measure on a finite-dimensional real normed space `F`, and let `t ≥ 0`. For a
function `f` on `E × F`, write `f_S x = ∫ y, f (x, y) ∂ρ`. The functions
`f - t (Δ f_S - ⟪∇ V, ∇ f_S⟫)`, with `f` smooth and compactly supported on `E × F`, are dense in
`L²` of the product of `e^{-V} μ` with `ρ`, for every Haar measure `μ`. -/
theorem dense_setOf_ae_eq_sub_mul_gibbsGenerator_integral_withDensity_prod {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F]
    [BorelSpace F] {μ : Measure E} [μ.IsAddHaarMeasure] (ρ : Measure F) [IsFiniteMeasure ρ]
    (hV : ContDiff ℝ 1 V) (ht : 0 ≤ t) :
    Dense {u : Lp ℝ 2 ((μ.withDensity fun x ↦ ENNReal.ofReal (Real.exp (-V x))).prod ρ) |
      ∃ f : E × F → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
        u =ᵐ[(μ.withDensity fun x ↦ ENNReal.ofReal (Real.exp (-V x))).prod ρ]
          fun z ↦ f z - t * gibbsGenerator V (fun x ↦ ∫ y, f (x, y) ∂ρ) z.1} := by
  have : IsLocallyFiniteMeasure (μ.withDensity fun x ↦ ENNReal.ofReal (Real.exp (-V x))) :=
    IsLocallyFiniteMeasure.withDensity_ofReal hV.continuous.neg.rexp
  exact dense_prod_of_forall_ae_eq_zero _ ρ hV ht fun s hs g hg h ↦
    ae_eq_zero_of_forall_integral_sub_mul_gibbsGenerator_eq_zero hV hs hg h

end Weighted

section Gibbs

variable [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

/-- Weak solutions `g ∈ L²` of `g = t (Δ g - ⟪∇ V, ∇ g⟫)` against the Gibbs law of a `C¹` potential
`V` vanish. -/
private theorem ae_eq_zero_gibbsMeasure (hV : ContDiff ℝ 1 V) (ht : 0 ≤ t) {g : E → ℝ}
    (hg : MemLp g 2 (gibbsMeasure V))
    (h : ∀ v : E → ℝ, ContDiff ℝ ∞ v → HasCompactSupport v →
      ∫ x, (v x - t * gibbsGenerator V v x) * g x ∂gibbsMeasure V = 0) :
    g =ᵐ[gibbsMeasure V] 0 := by
  by_cases hZ : Integrable fun x ↦ Real.exp (-V x)
  · -- The normalising constant of the Gibbs law is absorbed into the potential.
    have hπ : gibbsMeasure V = (volume : Measure E).withDensity fun x ↦
        ENNReal.ofReal (Real.exp (-(V x + Real.log (∫ y, Real.exp (-V y))))) := by
      rw [gibbsMeasure_def, Measure.tilted]
      simp_rw [neg_add, Real.exp_add, Real.exp_neg (Real.log _),
        Real.exp_log (integral_exp_pos hZ), div_eq_mul_inv]
    rw [hπ] at hg h ⊢
    refine ae_eq_zero_of_forall_integral_sub_mul_gibbsGenerator_eq_zero
      (hV.add contDiff_const) ht hg fun v hv hvc ↦ ?_
    simpa only [gibbsGenerator_apply, gradient_add_const] using h v hv hvc
  · simp [gibbsMeasure_of_not_integrable hZ, Filter.EventuallyEq]

/-- **Essential self-adjointness of the Gibbs generator.** For a `C¹` potential `V` on a
finite-dimensional real inner product space and `t ≥ 0`, the functions
`v - t (Δ v - ⟪∇ V, ∇ v⟫)`, with `v` smooth and compactly supported, are dense in `L²` of the Gibbs
law of `V`. -/
theorem dense_setOf_ae_eq_sub_mul_gibbsGenerator_gibbsMeasure (hV : ContDiff ℝ 1 V)
    (ht : 0 ≤ t) :
    Dense {u : Lp ℝ 2 (gibbsMeasure V) | ∃ v : E → ℝ, ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧
      u =ᵐ[gibbsMeasure V] fun x ↦ v x - t * gibbsGenerator V v x} :=
  dense_of_forall_ae_eq_zero hV fun _ hg h ↦ ae_eq_zero_gibbsMeasure hV ht hg h

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

/-- **Essential self-adjointness of the macroscopic operator of Langevin dynamics.** Let `V` be a
`C¹` potential on a finite-dimensional real inner product space `E`, let `ρ` be a finite measure on
a finite-dimensional real normed space `F` of velocities, and let `t ≥ 0`. For a function `f` of the
position and the velocity, write `f_S x = ∫ y, f (x, y) ∂ρ` for its velocity average. The functions
`f - t (Δ f_S - ⟪∇ V, ∇ f_S⟫)`, with `f` smooth and compactly supported on `E × F`, are dense in
`L²` of the product of the Gibbs law of `V` with `ρ`. -/
theorem dense_setOf_ae_eq_sub_mul_gibbsGenerator_integral_gibbsMeasure_prod
    (ρ : Measure F) [IsFiniteMeasure ρ] (hV : ContDiff ℝ 1 V) (ht : 0 ≤ t) :
    Dense {u : Lp ℝ 2 ((gibbsMeasure V).prod ρ) | ∃ f : E × F → ℝ, ContDiff ℝ ∞ f ∧
      HasCompactSupport f ∧ u =ᵐ[(gibbsMeasure V).prod ρ] fun z ↦
        f z - t * gibbsGenerator V (fun x ↦ ∫ y, f (x, y) ∂ρ) z.1} :=
  dense_prod_of_forall_ae_eq_zero _ ρ hV ht fun _ hs _ hg h ↦ ae_eq_zero_gibbsMeasure hV hs hg h

end Gibbs

end TauCeti
