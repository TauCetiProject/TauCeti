/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Incompressible.WeakSolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Analysis.Calculus.ParametricIntegral.CompactSupport
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Distribution.TestFunction.Prod
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Matrix
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Triangle

/-!
# The space-time weak formulation of the Navier–Stokes equations

A weak solution of the Navier–Stokes equations `∂ₜu + (u·∇)u + ∇p = νΔu + f`, `div u = 0`,
`u(a) = u₀` on `(a, b) × E` (`TauCeti.IsNavierStokesWeakSolution`) is defined by testing the
equations against time-independent solenoidal test fields `φ`, in the sense of distributions on
`(a, b)`. This file proves that the definition is equivalent to the classical space-time weak
formulation,

`-∫ₐᵇ ∫ ⟪u, ∂ₜΦ⟫ + ν ∫ₐᵇ ∫ ⟪∇u, ∇Φ⟫ - ∫ₐᵇ ∫ ⟪u, (u·∇)Φ⟫ = ∫ ⟪u₀, Φ (a, ·)⟫ + ∫ₐᵇ ∫ ⟪f, Φ⟫`,

for every smooth compactly supported field `Φ` on `ℝ × E` whose time slices `Φ (t, ·)` are
divergence-free and whose support lies in `(-∞, b) × E`
(`TauCeti.IsNavierStokesSpaceTimeWeakSolution`). For a divergence-free `u` the convective term
`-∫ ⟪u, (u·∇)Φ⟫` is `∫ ⟪(u·∇)u, Φ⟫`, and the formulation is the one of Leray and Hopf.

The space-time formulation follows from the definition for every field `Φ` that vanishes at time
`b` (`TauCeti.IsNavierStokesWeakSolution.neg_integral_integral_inner_add_eq`). The definition
gives, along a weakly continuous representative `w` of `u` with `w a = u₀`, the identity
`∫ ⟪w t, φ⟫ = ∫ ⟪u₀, φ⟫ + ∫ₐᵗ D(r, φ) dr` for each solenoidal test field `φ`, where
`D(r, φ) = ∫ ⟪f r, φ⟫ - ν ∫ ⟪∇u r, ∇φ⟫ + ∫ ⟪u r, (u r·∇)φ⟫`. It is applied to the time slices of
`∂ₜΦ`, which are solenoidal because mixed partial derivatives commute. Integrating in `t`,
Fubini's theorem on the triangle `a ≤ r ≤ t ≤ b` and the fundamental theorem of calculus for
`t ↦ D(r, Φ (t, ·))` give the formulation. The pairings with the locally integrable fields `f r`,
`∇u r` and `u r ⊗ u r` are differentiated in time under the integral sign
(`TauCeti.hasDerivAt_integral_inner_of_locallyIntegrable`), in an orthonormal basis.

Conversely, testing the space-time formulation with the products `Φ (t, x) = ψ t • φ x` gives the
weak time derivative of `t ↦ ∫ ⟪u t, φ⟫`, and a bump `ψ` equal to one at `a` gives the initial
value (`TauCeti.IsNavierStokesSpaceTimeWeakSolution.isNavierStokesWeakSolution`).

## Main declarations

* `TauCeti.IsNavierStokesSpaceTimeWeakSolution`: the space-time weak formulation.
* `TauCeti.IsNavierStokesWeakSolution.neg_integral_integral_inner_add_eq`: a weak solution
  satisfies the space-time formulation for every test field vanishing at time `b`.
* `TauCeti.IsNavierStokesWeakSolution.isNavierStokesSpaceTimeWeakSolution` and
  `TauCeti.IsNavierStokesSpaceTimeWeakSolution.isNavierStokesWeakSolution`: the two implications,
  the second for `a < b`.
* `TauCeti.isNavierStokesWeakSolution_iff_isNavierStokesSpaceTimeWeakSolution`: for `a < b` and
  `f ∈ L¹(a, b; L²)`, the two formulations are equivalent.

## References

* R. Temam, *Navier–Stokes Equations: Theory and Numerical Analysis*, AMS Chelsea, 2001,
  Chapter III, §1.1 (the weak formulation and its equivalence with the formulation in the sense of
  distributions in time, Lemma 1.1).
* W. S. Ozanski, B. C. Pooley, *Leray's fundamental work on the Navier–Stokes equations: a modern
  review of Sur le mouvement d'un liquide visqueux emplissant l'espace*, arXiv:1708.09787,
  Definition 4.5.
-/

public section

noncomputable section

open MeasureTheory Module Set Filter Topology TopologicalSpace ContinuousLinearMap
open scoped ENNReal InnerProductSpace Distributions LineDeriv

namespace TauCeti

open SolenoidalW1p

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

variable (ν : ℝ) (f : ℝ → Lp E 2 μ) (u₀ : (solenoidalLp E 2 μ).toSubmodule) (a b : ℝ)
  (u : ℝ → SolenoidalW1p E 2 μ) in
/-- **The space-time weak formulation of the Navier–Stokes equations**
`∂ₜu + (u·∇)u + ∇p = νΔu + f`, `div u = 0`, `u(a) = u₀` on `[a, b) × E`: `u` lies in the energy
class `L²(a, b; H¹_σ(E)) ∩ L^∞(a, b; L²(E; E))`, and for every smooth compactly supported field
`Φ` on `ℝ × E` with support in `(-∞, b) × E` whose time slices `Φ (t, ·)` are divergence-free,

`-∫ₐᵇ ∫ ⟪u, ∂ₜΦ⟫ + ν ∫ₐᵇ ∫ ⟪∇u, ∇Φ⟫ - ∫ₐᵇ ∫ ⟪u, (u·∇)Φ⟫ = ∫ ⟪u₀, Φ (a, ·)⟫ + ∫ₐᵇ ∫ ⟪f, Φ⟫`.

Here `∂ₜΦ (t, x) = DΦ (t, x) (1, 0)`, `∇Φ (t, x)` is the derivative of `y ↦ Φ (t, y)` at `x`,
`(u·∇)Φ = ∇Φ u`, and matrices are paired by the Hilbert–Schmidt inner product. For `a < b` and
`f ∈ L¹(a, b; L²)` this is equivalent to `TauCeti.IsNavierStokesWeakSolution`
(`TauCeti.isNavierStokesWeakSolution_iff_isNavierStokesSpaceTimeWeakSolution`). -/
structure IsNavierStokesSpaceTimeWeakSolution : Prop where
  /-- The solution lies in `L²(a, b; H¹_σ(E))`. -/
  memLp : MemLp u 2 (volume.restrict (Ioo a b))
  /-- The solution lies in `L^∞(a, b; L²(E; E))`. -/
  memLp_top : MemLp (fun t ↦ (toLpL E 2 μ (u t) : Lp E 2 μ)) ∞ (volume.restrict (Ioo a b))
  /-- The space-time weak formulation, tested with a smooth compactly supported field with
  divergence-free time slices and support in `(-∞, b) × E`. -/
  neg_integral_integral_inner_add_eq ⦃Φ : ℝ × E → E⦄ (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ)
    (hΦc : HasCompactSupport Φ) (hΦs : tsupport Φ ⊆ Iio b ×ˢ univ)
    (hdiv : ∀ t x, LinearMap.trace ℝ E (fderiv ℝ (fun y ↦ Φ (t, y)) x) = 0) :
    -(∫ t in Ioo a b, ∫ x, ⟪(toLpL E 2 μ (u t) : Lp E 2 μ) x, fderiv ℝ Φ (t, x) (1, 0)⟫_ℝ ∂μ) +
        ν * (∫ t in Ioo a b, ∫ x, (weakFDerivL E 2 μ (u t) x).hilbertSchmidtInner
          (fderiv ℝ (fun y ↦ Φ (t, y)) x) ∂μ) -
        ∫ t in Ioo a b, ∫ x, ⟪(toLpL E 2 μ (u t) : Lp E 2 μ) x,
          fderiv ℝ (fun y ↦ Φ (t, y)) x ((toLpL E 2 μ (u t) : Lp E 2 μ) x)⟫_ℝ ∂μ =
      ∫ x, ⟪(u₀ : Lp E 2 μ) x, Φ (a, x)⟫_ℝ ∂μ + ∫ t in Ioo a b, ∫ x, ⟪f t x, Φ (t, x)⟫_ℝ ∂μ

section SpaceTime

variable {V : Type*} [NormedAddCommGroup V]

/-- If `‖Θ y z‖ ≤ m y ‖z‖`, `m ∘ y` is integrable on `[a, b]` and `z` is continuous there, then
`(t, s) ↦ Θ (y s) (z t)` is integrable on the square `[a, b]²`, and `t ↦ Θ (y t) (z t)` on
`[a, b]`. -/
private theorem integrableOn_prod_and_integrableOn {Z : Type*} [NormedAddCommGroup Z]
    {Θ : V → Z → ℝ} (hΘ : Continuous (Function.uncurry Θ)) {m : V → ℝ}
    (hm₀ : ∀ y, 0 ≤ m y) (hm : ∀ y z, ‖Θ y z‖ ≤ m y * ‖z‖) {a b : ℝ} {y : ℝ → V} {z : ℝ → Z}
    (hy : AEStronglyMeasurable y (volume.restrict (Ioo a b)))
    (hmy : IntegrableOn (fun t ↦ m (y t)) (Ioo a b)) (hz : ContinuousOn z (Icc a b)) :
    IntegrableOn (fun p : ℝ × ℝ ↦ Θ (y p.2) (z p.1)) (Icc a b ×ˢ Icc a b) ∧
      IntegrableOn (fun t ↦ Θ (y t) (z t)) (Icc a b) := by
  rw [Measure.restrict_congr_set Ioo_ae_eq_Icc] at hy
  rw [← integrableOn_Icc_iff_integrableOn_Ioo] at hmy
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hz
  have hz' : AEStronglyMeasurable z (volume.restrict (Icc a b)) :=
    hz.aestronglyMeasurable measurableSet_Icc
  constructor
  · rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    refine ((integrable_const C).mul_prod hmy).mono' (hΘ.comp_aestronglyMeasurable
      ((hy.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).prodMk
        (hz'.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst))) ?_
    have hae : ∀ᵐ p ∂(volume.restrict (Icc a b)).prod (volume.restrict (Icc a b)),
        p ∈ Icc a b ×ˢ Icc a b := by
      rw [Measure.prod_restrict]
      exact ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)
    filter_upwards [hae] with p hp
    rw [mul_comm]
    exact (hm _ _).trans (mul_le_mul_of_nonneg_left (hC _ hp.1) (hm₀ _))
  · refine (hmy.mul_const C).mono' (hΘ.comp_aestronglyMeasurable (hy.prodMk hz'))
      ((ae_restrict_mem measurableSet_Icc).mono fun t ht ↦ ?_)
    exact (hm _ _).trans (mul_le_mul_of_nonneg_left (hC t ht) (hm₀ _))

end SpaceTime

section SpaceTimeForm

variable (μ) in
/-- The time derivative `∫ ⟪f, φ⟫ - ν ∫ ⟪∇u, ∇φ⟫ + ∫ ⟪u, (u·∇)φ⟫` of `t ↦ ∫ ⟪u t, φ⟫` in the weak
formulation, at time `r`. -/
private noncomputable def weakDeriv (ν : ℝ) (f : ℝ → Lp E 2 μ) (u : ℝ → SolenoidalW1p E 2 μ)
    (r : ℝ) (φ : 𝓓((⊤ : Opens E), E)) : ℝ :=
  ∫ x, ⟪f r x, φ x⟫_ℝ ∂μ -
    ν * ∫ x, (weakFDerivL E 2 μ (u r) x).hilbertSchmidtInner (fderiv ℝ (φ : E → E) x) ∂μ +
    ∫ x, ⟪(toLpL E 2 μ (u r) : Lp E 2 μ) x,
      fderiv ℝ (φ : E → E) x ((toLpL E 2 μ (u r) : Lp E 2 μ) x)⟫_ℝ ∂μ

/-- The time slice `x ↦ Φ (t, x)` of a test field on space-time. -/
private noncomputable def slice (Φ : 𝓓((⊤ : Opens (ℝ × E)), E)) (t : ℝ) :
    𝓓((⊤ : Opens E), E) :=
  TestFunction.sliceRight (fun _ _ ↦ trivial) Φ t

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem slice_apply (Φ : 𝓓((⊤ : Opens (ℝ × E)), E)) (t : ℝ) (x : E) :
    slice Φ t x = Φ (t, x) :=
  TestFunction.sliceRight_apply _ _ _

variable {ν : ℝ} {f : ℝ → Lp E 2 μ} {u : ℝ → SolenoidalW1p E 2 μ}

omit [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
/-- The pairing of a locally integrable field with a test field is integrable. -/
private theorem integrable_inner_testFunction {w : E → E}
    (hw : LocallyIntegrable w μ) (ψ : 𝓓((⊤ : Opens E), E)) :
    Integrable (fun x ↦ ⟪w x, ψ x⟫_ℝ) μ := by
  simpa only [real_inner_comm] using
    (hw.locallyIntegrableOn univ).integrable_inner_left_of_hasCompactSupport
    (𝕜 := ℝ) ψ.continuous.continuousOn ψ.hasCompactSupport (subset_univ _)

omit [BorelSpace E] in
/-- The columns `x ↦ G x (b i)` of a square integrable field of operators are locally integrable. -/
private theorem locallyIntegrable_apply {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) {G : E → E →L[ℝ] E} (hG : MemLp G 2 μ) (i : ι) :
    LocallyIntegrable (fun x ↦ G x (b i)) μ := by
  refine (hG.of_le (hG.aestronglyMeasurable.apply_continuousLinearMap (b i))
    (ae_of_all _ fun x ↦ ?_)).locallyIntegrable one_le_two
  simpa [b.norm_eq_one] using (G x).le_opNorm (b i)

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- For a square integrable field `U`, the fields `x ↦ ⟪b i, U x⟫ U x` are locally integrable. -/
private theorem locallyIntegrable_inner_smul {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) {U : E → E} (hU : MemLp U 2 μ) (i : ι) :
    LocallyIntegrable (fun x ↦ ⟪b i, U x⟫_ℝ • U x) μ := by
  refine (Integrable.mono' ((memLp_two_iff_integrable_sq_norm hU.aestronglyMeasurable).1 hU)
    ((AEStronglyMeasurable.inner (𝕜 := ℝ) aestronglyMeasurable_const
      hU.aestronglyMeasurable).smul hU.aestronglyMeasurable)
    (ae_of_all _ fun x ↦ ?_)).locallyIntegrable
  rw [Pi.smul_apply', norm_smul, sq]
  gcongr
  simpa [b.norm_eq_one] using norm_inner_le_norm (𝕜 := ℝ) (b i) (U x)

/-- The weak-formulation derivative in an orthonormal basis `b`: the viscous and the convective
terms are sums of pairings of locally integrable fields with the directional derivatives
`∂_{b i} φ`. -/
private theorem weakDeriv_eq_sum {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) (r : ℝ)
    (φ : 𝓓((⊤ : Opens E), E)) :
    weakDeriv μ ν f u r φ = ∫ x, ⟪f r x, φ x⟫_ℝ ∂μ -
      ν * ∑ i, ∫ x, ⟪weakFDerivL E 2 μ (u r) x (b i), ∂_{b i} φ x⟫_ℝ ∂μ +
      ∑ i, ∫ x, ⟪⟪b i, (toLpL E 2 μ (u r) : Lp E 2 μ) x⟫_ℝ • (toLpL E 2 μ (u r) : Lp E 2 μ) x,
        ∂_{b i} φ x⟫_ℝ ∂μ := by
  set U : Lp E 2 μ := (toLpL E 2 μ (u r) : Lp E 2 μ)
  set G := weakFDerivL E 2 μ (u r)
  have hG := locallyIntegrable_apply b (Lp.memLp G)
  have hW := locallyIntegrable_inner_smul b (Lp.memLp U)
  rw [weakDeriv, ← integral_finsetSum _ fun i _ ↦ integrable_inner_testFunction (hG i) (∂_{b i} φ),
    ← integral_finsetSum _ fun i _ ↦ integrable_inner_testFunction (hW i) (∂_{b i} φ)]
  simp only [TestFunction.lineDerivOp_apply_eq_fderiv]
  congr 3
  · refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    exact hilbertSchmidtInner_eq_sum _ _ b
  · funext x
    calc _ = ⟪U x, fderiv ℝ (φ : E → E) x (∑ i, ⟪b i, U x⟫_ℝ • b i)⟫_ℝ := by rw [b.sum_repr']
      _ = _ := by simp only [map_sum, map_smul, inner_sum, inner_smul_right, real_inner_smul_left]

omit [μ.IsAddHaarMeasure] [FiniteDimensional ℝ E] in
/-- Pairing a locally integrable field with the time slices of a space-time test field is
differentiable in time, with derivative the pairing with the slices of `∂ₜΨ`. -/
private theorem hasDerivAt_integral_inner_slice {w : E → E} (hw : LocallyIntegrable w μ)
    (Ψ : 𝓓((⊤ : Opens (ℝ × E)), E)) (τ : ℝ) :
    HasDerivAt (fun τ ↦ ∫ x, ⟪w x, slice Ψ τ x⟫_ℝ ∂μ)
      (∫ x, ⟪w x, slice (∂_{((1 : ℝ), (0 : E))} Ψ) τ x⟫_ℝ ∂μ) τ := by
  simp only [slice_apply, TestFunction.lineDerivOp_apply_eq_fderiv]
  exact hasDerivAt_integral_inner_of_locallyIntegrable (Ψ.contDiff.of_le (by simp))
    Ψ.hasCompactSupport hw τ

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Differentiating a slice in a spatial direction `v` is slicing the derivative along `(0, v)`. -/
private theorem lineDerivOp_slice (Ψ : 𝓓((⊤ : Opens (ℝ × E)), E)) (v : E) (τ : ℝ) :
    ∂_{v} (slice Ψ τ) = slice (∂_{((0 : ℝ), v)} Ψ) τ :=
  (TestFunction.sliceRight_lineDerivOp_zero_prod Ψ v τ).symm

/-- The weak-formulation derivative at time `r` of the slices of a space-time test field is
differentiable in the slicing time, with derivative its value on the slices of `∂ₜΦ`. -/
private theorem hasDerivAt_weakDeriv_slice (r : ℝ) (Φ : 𝓓((⊤ : Opens (ℝ × E)), E)) (τ : ℝ) :
    HasDerivAt (fun τ ↦ weakDeriv μ ν f u r (slice Φ τ))
      (weakDeriv μ ν f u r (slice (∂_{((1 : ℝ), (0 : E))} Φ) τ)) τ := by
  set b := stdOrthonormalBasis ℝ E
  have hc (i : Fin (finrank ℝ E)) : ∂_{((0 : ℝ), b i)} (∂_{((1 : ℝ), (0 : E))} Φ) =
      ∂_{((1 : ℝ), (0 : E))} (∂_{((0 : ℝ), b i)} Φ) :=
    TestFunction.lineDerivOp_comm _ _ _
  simp only [weakDeriv_eq_sum b, lineDerivOp_slice, hc]
  exact ((hasDerivAt_integral_inner_slice ((Lp.memLp (f r)).locallyIntegrable one_le_two) Φ τ).sub
    ((HasDerivAt.fun_sum fun i _ ↦ hasDerivAt_integral_inner_slice
      (locallyIntegrable_apply b (Lp.memLp _) i) _ τ).const_mul ν)).add
    (HasDerivAt.fun_sum fun i _ ↦ hasDerivAt_integral_inner_slice
      (locallyIntegrable_inner_smul b (Lp.memLp _) i) _ τ)

omit [MeasurableSpace E] [BorelSpace E] in
/-- If every time slice of a space-time test field is solenoidal, so is every time slice of its
time derivative. -/
private theorem slice_lineDerivOp_mem_solenoidalSubmodule {Φ : 𝓓((⊤ : Opens (ℝ × E)), E)}
    (hΦ : ∀ t, slice Φ t ∈ TestFunction.solenoidalSubmodule ⊤) (t : ℝ) :
    slice (∂_{((1 : ℝ), (0 : E))} Φ) t ∈ TestFunction.solenoidalSubmodule ⊤ := by
  set b := stdOrthonormalBasis ℝ E
  rw [TestFunction.mem_solenoidalSubmodule_iff]
  ext x
  have hc (i : Fin (finrank ℝ E)) : ∂_{((0 : ℝ), b i)} (∂_{((1 : ℝ), (0 : E))} Φ) =
      ∂_{((1 : ℝ), (0 : E))} (∂_{((0 : ℝ), b i)} Φ) :=
    TestFunction.lineDerivOp_comm _ _ _
  simp only [TestFunction.divergenceCLM_apply_eq_sum_inner b, lineDerivOp_slice, hc, slice_apply,
    TestFunction.lineDerivOp_apply_eq_fderiv]
  -- `∑ i, ⟪b i, ∂_{(0, b i)} Φ (τ, x)⟫` is the divergence of the slice at time `τ`, hence zero,
  -- and the sum above is its derivative at `t`.
  have hd : HasDerivAt (fun τ ↦ ∑ i, ⟪b i, ∂_{((0 : ℝ), b i)} Φ (τ, x)⟫_ℝ)
      (∑ i, ⟪b i, fderiv ℝ ((∂_{((0 : ℝ), b i)} Φ : 𝓓((⊤ : Opens (ℝ × E)), E)) : ℝ × E → E)
        (t, x) (1, 0)⟫_ℝ) t :=
    HasDerivAt.fun_sum fun i _ ↦ (innerSL ℝ (b i)).hasFDerivAt.comp_hasDerivAt t
      (((∂_{((0 : ℝ), b i)} Φ).contDiff.differentiable (by simp) (t, x)).hasFDerivAt.comp_hasDerivAt
        t ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x)))
  have h₀ : (fun τ ↦ ∑ i, ⟪b i, ∂_{((0 : ℝ), b i)} Φ (τ, x)⟫_ℝ) = fun _ ↦ 0 := by
    funext τ
    have := congrArg (fun φ : 𝓓((⊤ : Opens E), ℝ) ↦ φ x)
      (TestFunction.mem_solenoidalSubmodule_iff.1 (hΦ τ))
    simpa [TestFunction.divergenceCLM_apply_eq_sum_inner b, lineDerivOp_slice, slice_apply]
      using this
  rw [h₀] at hd
  exact hd.unique (hasDerivAt_const t 0)

omit [FiniteDimensional ℝ E] in
/-- Pairings `∫ ⟪y s, Ψ t⟫` of an integrable path `y` in `L²` with the time slices of a space-time
test field are integrable on the square `[a, b]²` and on the diagonal. -/
private theorem integrableOn_inner_slice {a b : ℝ} {y : ℝ → Lp E 2 μ}
    (hy : AEStronglyMeasurable y (volume.restrict (Ioo a b)))
    (hmy : IntegrableOn (fun t ↦ ‖y t‖) (Ioo a b)) (Ψ : 𝓓((⊤ : Opens (ℝ × E)), E)) :
    IntegrableOn (fun p : ℝ × ℝ ↦ ∫ x, ⟪y p.2 x, slice Ψ p.1 x⟫_ℝ ∂μ) (Icc a b ×ˢ Icc a b) ∧
      IntegrableOn (fun t ↦ ∫ x, ⟪y t x, slice Ψ t x⟫_ℝ ∂μ) (Icc a b) := by
  simp_rw [← TestFunction.inner_ambientToLp]
  exact integrableOn_prod_and_integrableOn (Θ := fun y z : Lp E 2 μ ↦ ⟪y, z⟫_ℝ) continuous_inner
    (fun _ ↦ norm_nonneg _) norm_inner_le_norm hy hmy
    ((TestFunction.ambientToLp ℝ 2 μ).continuous.comp
      (TestFunction.continuous_sliceRight Ψ)).continuousOn

variable {a b : ℝ} {u₀ : (solenoidalLp E 2 μ).toSubmodule}

/-- Green's formula for a field of `H¹_σ(E)` against a test field:
`∫ ⟪∇w, ∇φ⟫ = -∫ ⟪w, ∑ᵢ ∂_{b i} ∂_{b i} φ⟫` in an orthonormal basis `b`. -/
private theorem integral_hilbertSchmidtInner_eq_neg_integral_inner (w : SolenoidalW1p E 2 μ)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) (φ : 𝓓((⊤ : Opens E), E)) :
    ∫ x, (weakFDerivL E 2 μ w x).hilbertSchmidtInner (fderiv ℝ (φ : E → E) x) ∂μ =
      -∫ x, ⟪(toLpL E 2 μ w : Lp E 2 μ) x, (∑ i, ∂_{b i} (∂_{b i} φ)) x⟫_ℝ ∂μ := by
  simp_rw [hilbertSchmidtInner_comm (weakFDerivL E 2 μ w _)]
  rw [(hasWeakFDerivOn w).integral_hilbertSchmidtInner_eq_neg_integral_inner_sum_fderiv
    (φ.contDiff.fderiv_right (m := 1) (by simp)) (φ.hasCompactSupport.fderiv ℝ) (by simp) b]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  have hD : Differentiable ℝ (fderiv ℝ (φ : E → E)) :=
    (φ.contDiff.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero
  beta_reduce
  rw [real_inner_comm]
  congr 1
  simp only [_root_.sum_apply, TestFunction.lineDerivOp_apply_eq_fderiv,
    TestFunction.coe_lineDerivOp_eq_fderiv]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [fderiv_clm_apply (hD x) (differentiableAt_const _), fderiv_fun_const]
  simp

/-- A weak solution is an integrable path in `L²(E; E)` on `(a, b)`. -/
private theorem integrableOn_norm_toLpL (h : IsNavierStokesWeakSolution ν f u₀ a b u) :
    AEStronglyMeasurable (fun t ↦ (toLpL E 2 μ (u t) : Lp E 2 μ)) (volume.restrict (Ioo a b)) ∧
      IntegrableOn (fun t ↦ ‖(toLpL E 2 μ (u t) : Lp E 2 μ)‖) (Ioo a b) := by
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
    isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  obtain ⟨C, hC⟩ := h.exists_ae_norm_le
  have hU : AEStronglyMeasurable (fun t ↦ (toLpL E 2 μ (u t) : Lp E 2 μ))
      (volume.restrict (Ioo a b)) :=
    (continuous_subtypeVal.comp (toLpL E 2 μ).continuous).comp_aestronglyMeasurable
      h.memLp.aestronglyMeasurable
  exact ⟨hU, (integrable_const C).mono' hU.norm (hC.mono fun t ht ↦ by simpa using ht)⟩

/-- For a weak solution, the convective pairings `∫ ⟪u s, (u s·∇) Ψ t⟫` with the time slices of a
space-time test field are integrable on the square `[a, b]²` and on the diagonal. -/
private theorem integrableOn_inner_fderiv_slice
    (h : IsNavierStokesWeakSolution ν f u₀ a b u) (Ψ : 𝓓((⊤ : Opens (ℝ × E)), E)) :
    IntegrableOn (fun p : ℝ × ℝ ↦ ∫ x, ⟪(toLpL E 2 μ (u p.2) : Lp E 2 μ) x,
      fderiv ℝ (slice Ψ p.1 : E → E) x ((toLpL E 2 μ (u p.2) : Lp E 2 μ) x)⟫_ℝ ∂μ)
        (Icc a b ×ˢ Icc a b) ∧
    IntegrableOn (fun t ↦ ∫ x, ⟪(toLpL E 2 μ (u t) : Lp E 2 μ) x,
      fderiv ℝ (slice Ψ t : E → E) x ((toLpL E 2 μ (u t) : Lp E 2 μ) x)⟫_ℝ ∂μ) (Icc a b) := by
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
    isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  set M := (ContinuousLinearMap.id ℝ (E →L[ℝ] E)).holderL μ ∞ 2 2
  -- Hölder's inequality `‖A v‖₂ ≤ ‖A‖_∞ ‖v‖₂` for the pointwise application `M`.
  have hM : ∀ z y, ‖M z y‖ ≤ ‖z‖ * ‖y‖ := fun z y ↦ by
    rw [holderL_apply_apply]
    refine ((ContinuousLinearMap.id ℝ (E →L[ℝ] E)).norm_holder_apply_apply_le z y).trans ?_
    have h₁ := ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := E →L[ℝ] E)
    gcongr
    exact (mul_le_of_le_one_left (norm_nonneg _) h₁)
  obtain ⟨C, hC⟩ := h.exists_ae_norm_le
  simp_rw [TestFunction.integral_inner_fderiv_apply_eq_inner_holderL]
  have hz : ContinuousOn (fun t ↦ TestFunction.ambientToLp ℝ ∞ μ
      (TestFunction.fderivCLM ℝ ⊤ ⊤ (slice Ψ t))) (Icc a b) :=
    ((TestFunction.ambientToLp ℝ ∞ μ).continuous.comp
      ((TestFunction.fderivCLM ℝ ⊤ ⊤).continuous.comp
        (TestFunction.continuous_sliceRight Ψ))).continuousOn
  have hc : Continuous (Function.uncurry fun (y : Lp E 2 μ) (z : Lp (E →L[ℝ] E) ∞ μ) ↦
      ⟪y, M z y⟫_ℝ) :=
    continuous_fst.inner (M.continuous₂.comp (continuous_snd.prodMk continuous_fst))
  obtain ⟨hU, -⟩ := integrableOn_norm_toLpL h
  have key := integrableOn_prod_and_integrableOn
    (Θ := fun (y : Lp E 2 μ) (z : Lp (E →L[ℝ] E) ∞ μ) ↦ ⟪y, M z y⟫_ℝ)
    (m := fun y ↦ ‖y‖ ^ 2) hc (fun _ ↦ by positivity) (fun y z ↦ ?_) hU ?_ hz
  · exact key
  · calc ‖⟪y, M z y⟫_ℝ‖ ≤ ‖y‖ * (‖z‖ * ‖y‖) :=
          (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hM z y) (norm_nonneg _))
      _ = ‖y‖ ^ 2 * ‖z‖ := by ring
  · refine (integrable_const (C ^ 2)).mono' (hU.norm.pow 2) (hC.mono fun t ht ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (norm_nonneg _) ht 2

omit [μ.IsAddHaarMeasure] [FiniteDimensional ℝ E] in
/-- The fundamental theorem of calculus for the pairing of a locally integrable field with the
time slices of a space-time test field. -/
private theorem integral_integral_inner_slice_lineDerivOp {w : E → E}
    (hw : LocallyIntegrable w μ) (Ψ : 𝓓((⊤ : Opens (ℝ × E)), E)) (s t : ℝ) :
    ∫ τ in s..t, ∫ x, ⟪w x, slice (∂_{((1 : ℝ), (0 : E))} Ψ) τ x⟫_ℝ ∂μ =
      ∫ x, ⟪w x, slice Ψ t x⟫_ℝ ∂μ - ∫ x, ⟪w x, slice Ψ s x⟫_ℝ ∂μ :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun τ _ ↦ hasDerivAt_integral_inner_slice hw Ψ τ)
    ((continuous_iff_continuousAt.2 fun τ ↦
      (hasDerivAt_integral_inner_slice hw _ τ).continuousAt).intervalIntegrable s t)

/-- The fundamental theorem of calculus for the weak-formulation derivative at time `r` along the
time slices of a space-time test field. -/
private theorem integral_weakDeriv_slice_lineDerivOp (r : ℝ) (Φ : 𝓓((⊤ : Opens (ℝ × E)), E))
    (s t : ℝ) :
    ∫ τ in s..t, weakDeriv μ ν f u r (slice (∂_{((1 : ℝ), (0 : E))} Φ) τ) =
      weakDeriv μ ν f u r (slice Φ t) - weakDeriv μ ν f u r (slice Φ s) :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hasDerivAt_weakDeriv_slice r Φ τ)
    ((continuous_iff_continuousAt.2 fun τ ↦
      (hasDerivAt_weakDeriv_slice r _ τ).continuousAt).intervalIntegrable s t)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The vector Laplacian `∑ᵢ ∂_{b i} ∂_{b i}` of a time slice is the time slice of the spatial
vector Laplacian. -/
private theorem sum_lineDerivOp_slice_apply {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (Ψ : 𝓓((⊤ : Opens (ℝ × E)), E)) (t : ℝ) (x : E) :
    (∑ i, ∂_{b i} (∂_{b i} (slice Ψ t))) x =
      slice (∑ i, ∂_{((0 : ℝ), b i)} (∂_{((0 : ℝ), b i)} Ψ)) t x := by
  simp only [_root_.sum_apply, lineDerivOp_slice, slice_apply]

/-- The weak-formulation derivative with the viscous term integrated by parts:
`∫ ⟪f, φ⟫ + ν ∫ ⟪u, ∑ᵢ ∂_{b i} ∂_{b i} φ⟫ + ∫ ⟪u, (u·∇)φ⟫`. -/
private theorem weakDeriv_eq_add {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) (r : ℝ)
    (φ : 𝓓((⊤ : Opens E), E)) :
    weakDeriv μ ν f u r φ = ∫ x, ⟪f r x, φ x⟫_ℝ ∂μ +
      ν * ∫ x, ⟪(toLpL E 2 μ (u r) : Lp E 2 μ) x, (∑ i, ∂_{b i} (∂_{b i} φ)) x⟫_ℝ ∂μ +
      ∫ x, ⟪(toLpL E 2 μ (u r) : Lp E 2 μ) x,
        fderiv ℝ (φ : E → E) x ((toLpL E 2 μ (u r) : Lp E 2 μ) x)⟫_ℝ ∂μ := by
  rw [weakDeriv, integral_hilbertSchmidtInner_eq_neg_integral_inner _ b]
  ring

/-- For a weak solution with `f ∈ L¹(a, b; L²)`, the weak-formulation derivative at time `s` of the
time slice at time `t` of a space-time test field is integrable on the square `[a, b]²`, and on
the diagonal. -/
private theorem integrableOn_weakDeriv_slice (h : IsNavierStokesWeakSolution ν f u₀ a b u)
    (hf : IntegrableOn f (Ioo a b)) (Ψ : 𝓓((⊤ : Opens (ℝ × E)), E)) :
    IntegrableOn (fun p : ℝ × ℝ ↦ weakDeriv μ ν f u p.2 (slice Ψ p.1)) (Icc a b ×ˢ Icc a b) ∧
      IntegrableOn (fun t ↦ weakDeriv μ ν f u t (slice Ψ t)) (Icc a b) := by
  set b' := stdOrthonormalBasis ℝ E
  obtain ⟨hU, hUi⟩ := integrableOn_norm_toLpL h
  have h₁ := integrableOn_inner_slice hf.aestronglyMeasurable hf.norm Ψ (μ := μ)
  have h₂ := integrableOn_inner_slice hU hUi
    (∑ i, ∂_{((0 : ℝ), b' i)} (∂_{((0 : ℝ), b' i)} Ψ))
  have h₃ := integrableOn_inner_fderiv_slice h Ψ
  simp only [weakDeriv_eq_add b', sum_lineDerivOp_slice_apply]
  exact ⟨(h₁.1.add (h₂.1.const_mul ν)).add h₃.1, (h₁.2.add (h₂.2.const_mul ν)).add h₃.2⟩

/-- **The weak formulation integrated in time.** Along a weakly continuous representative `w` of a
weak solution with `w a = u₀`, for every solenoidal test field `φ` and every `t ∈ [a, b]`,
`∫ ⟪w t, φ⟫ = ∫ ⟪u₀, φ⟫ + ∫ₐᵗ (∫ ⟪f, φ⟫ - ν ∫ ⟪∇u, ∇φ⟫ + ∫ ⟪u, (u·∇)φ⟫)`. -/
private theorem integral_inner_eq_add_integral_weakDeriv
    (h : IsNavierStokesWeakSolution ν f u₀ a b u) (hf : IntegrableOn f (Ioo a b))
    {w : ℝ → (solenoidalLp E 2 μ).toSubmodule}
    (hw : ∀ g : Lp E 2 μ, ContinuousOn (fun t ↦ ⟪(w t : Lp E 2 μ), g⟫_ℝ) (Icc a b))
    (hwu : (fun t ↦ toLpL E 2 μ (u t)) =ᵐ[volume.restrict (Ioo a b)] w) (hwa : w a = u₀)
    {φ : 𝓓((⊤ : Opens E), E)} (hφ : φ ∈ TestFunction.solenoidalSubmodule ⊤) {t : ℝ}
    (ht : t ∈ Icc a b) :
    ∫ x, ⟪(w t : Lp E 2 μ) x, φ x⟫_ℝ ∂μ =
      ∫ x, ⟪(u₀ : Lp E 2 μ) x, φ x⟫_ℝ ∂μ + ∫ r in a..t, weakDeriv μ ν f u r φ := by
  have hv := hw (TestFunction.ambientToLp ℝ 2 μ φ)
  simp only [TestFunction.inner_ambientToLp] at hv
  have key := (h.hasWeakLineDerivOn φ hφ).integral_eq_sub (h.integrableOn_deriv hf φ) hv
    (hwu.mono fun t ht ↦ by simp only [ht]) (left_mem_Icc.2 (ht.1.trans ht.2)) ht
  rw [hwa] at key
  simp only [weakDeriv]
  linarith

/-- **The space-time weak formulation, for test fields on `ℝ × E`.** For a weak solution with
`f ∈ L¹(a, b; L²)` and a space-time test field `Φ` with solenoidal time slices vanishing at time
`b`, `∫ₐᵇ ∫ ⟪u, ∂ₜΦ⟫ = -∫ ⟪u₀, Φ a⟫ - ∫ₐᵇ (∫ ⟪f, Φ⟫ - ν ∫ ⟪∇u, ∇Φ⟫ + ∫ ⟪u, (u·∇)Φ⟫)`. -/
private theorem integral_integral_inner_slice_lineDerivOp_eq
    (h : IsNavierStokesWeakSolution ν f u₀ a b u) (hf : IntegrableOn f (Ioo a b)) (hab : a ≤ b)
    {Φ : 𝓓((⊤ : Opens (ℝ × E)), E)} (hΦ : ∀ t, slice Φ t ∈ TestFunction.solenoidalSubmodule ⊤)
    (hΦb : slice Φ b = 0) :
    ∫ t in a..b, ∫ x, ⟪(toLpL E 2 μ (u t) : Lp E 2 μ) x,
        slice (∂_{((1 : ℝ), (0 : E))} Φ) t x⟫_ℝ ∂μ =
      -∫ x, ⟪(u₀ : Lp E 2 μ) x, slice Φ a x⟫_ℝ ∂μ -
        ∫ t in a..b, weakDeriv μ ν f u t (slice Φ t) := by
  set Ψ := ∂_{((1 : ℝ), (0 : E))} Φ
  obtain ⟨w, hw, hwu, hwa⟩ := h.exists_ae_eq_forall_continuousOn_inner hf
  have hu₀ : LocallyIntegrable (u₀ : Lp E 2 μ) μ := (Lp.memLp _).locallyIntegrable one_le_two
  -- Pass from `u` to its weakly continuous representative `w`.
  set W : ℝ → ℝ := fun t ↦ ∫ x, ⟪(w t : Lp E 2 μ) x, slice Ψ t x⟫_ℝ ∂μ
  have hUW : ∫ t in a..b, ∫ x, ⟪(toLpL E 2 μ (u t) : Lp E 2 μ) x, slice Ψ t x⟫_ℝ ∂μ =
      ∫ t in a..b, W t := by
    rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact integral_congr_ae (hwu.mono fun t ht ↦ by simp only [W, ht])
  have hWi : IntervalIntegrable W volume a b := by
    obtain ⟨hU, hUi⟩ := integrableOn_norm_toLpL h
    refine (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).2 ?_
    refine ((integrableOn_inner_slice hU hUi Ψ (μ := μ)).2.mono_set Ioo_subset_Icc_self).congr ?_
    exact (hwu.mono fun t ht ↦ by simp only [W, ht])
  -- On `[a, b]`, `W t = A t + B t` with `A t = ∫ ⟪u₀, Ψ t⟫` and `B t = ∫ₐᵗ weakDeriv r (Ψ t)`.
  set A : ℝ → ℝ := fun t ↦ ∫ x, ⟪(u₀ : Lp E 2 μ) x, slice Ψ t x⟫_ℝ ∂μ
  set B : ℝ → ℝ := fun t ↦ ∫ r in a..t, weakDeriv μ ν f u r (slice Ψ t)
  have hWAB : ∀ t ∈ uIcc a b, W t = A t + B t := fun t ht ↦
    integral_inner_eq_add_integral_weakDeriv h hf hw hwu hwa
      (slice_lineDerivOp_mem_solenoidalSubmodule hΦ t) (uIcc_of_le hab ▸ ht)
  have hAi : IntervalIntegrable A volume a b :=
    (continuous_iff_continuousAt.2 fun τ ↦
      (hasDerivAt_integral_inner_slice hu₀ Ψ τ).continuousAt).intervalIntegrable a b
  have hBi : IntervalIntegrable B volume a b :=
    (hWi.sub hAi).congr (fun t ht ↦ by
      rw [hWAB t (uIoc_subset_uIcc ht), add_sub_cancel_left])
  -- The two pieces: the fundamental theorem of calculus, and Fubini's theorem on a triangle.
  have hA : ∫ t in a..b, A t = -∫ x, ⟪(u₀ : Lp E 2 μ) x, slice Φ a x⟫_ℝ ∂μ := by
    simp [A, Ψ, integral_integral_inner_slice_lineDerivOp hu₀ Φ a b, hΦb]
  have hB : ∫ t in a..b, B t = -∫ t in a..b, weakDeriv μ ν f u t (slice Φ t) := by
    rw [intervalIntegral.integral_integral_swap_triangle (g := fun t r ↦
      weakDeriv μ ν f u r (slice Ψ t)) (by
        rw [uIcc_of_le hab]
        exact (integrableOn_weakDeriv_slice h hf Ψ).1), ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun r _ ↦ ?_
    rw [integral_weakDeriv_slice_lineDerivOp, hΦb]
    simp [weakDeriv]
  rw [hUW, intervalIntegral.integral_congr hWAB, intervalIntegral.integral_add hAi hBi, hA, hB]
  ring

end SpaceTimeForm

namespace IsNavierStokesWeakSolution

variable {ν a b : ℝ} {f : ℝ → Lp E 2 μ} {u₀ : (solenoidalLp E 2 μ).toSubmodule}
  {u : ℝ → SolenoidalW1p E 2 μ}

/-- **The space-time weak formulation of the Navier–Stokes equations.** Let `u` be a weak solution
on `(a, b)` with force `f ∈ L¹(a, b; L²)` and initial value `u₀`. Then for every smooth compactly
supported field `Φ` on `ℝ × E` whose time slices `Φ (t, ·)` are divergence-free and which vanishes
at time `b`,

`-∫ₐᵇ ∫ ⟪u, ∂ₜΦ⟫ + ν ∫ₐᵇ ∫ ⟪∇u, ∇Φ⟫ - ∫ₐᵇ ∫ ⟪u, (u·∇)Φ⟫ = ∫ ⟪u₀, Φ (a, ·)⟫ + ∫ₐᵇ ∫ ⟪f, Φ⟫`,

where `∂ₜΦ (t, x) = DΦ (t, x) (1, 0)` and `∇Φ`, `(u·∇)Φ` are the spatial derivative of
`y ↦ Φ (t, y)` and its value at `u`. For `u` divergence-free, `-∫ ⟪u, (u·∇)Φ⟫` is the convective
term `∫ ⟪(u·∇)u, Φ⟫`. -/
theorem neg_integral_integral_inner_add_eq (h : IsNavierStokesWeakSolution ν f u₀ a b u)
    (hf : IntegrableOn f (Ioo a b)) (hab : a ≤ b) {Φ : ℝ × E → E}
    (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ) (hΦc : HasCompactSupport Φ)
    (hdiv : ∀ t x, LinearMap.trace ℝ E (fderiv ℝ (fun y ↦ Φ (t, y)) x) = 0)
    (hΦb : ∀ x, Φ (b, x) = 0) :
    -(∫ t in Ioo a b, ∫ x, ⟪(toLpL E 2 μ (u t) : Lp E 2 μ) x, fderiv ℝ Φ (t, x) (1, 0)⟫_ℝ ∂μ) +
        ν * (∫ t in Ioo a b, ∫ x, (weakFDerivL E 2 μ (u t) x).hilbertSchmidtInner
          (fderiv ℝ (fun y ↦ Φ (t, y)) x) ∂μ) -
        ∫ t in Ioo a b, ∫ x, ⟪(toLpL E 2 μ (u t) : Lp E 2 μ) x,
          fderiv ℝ (fun y ↦ Φ (t, y)) x ((toLpL E 2 μ (u t) : Lp E 2 μ) x)⟫_ℝ ∂μ =
      ∫ x, ⟪(u₀ : Lp E 2 μ) x, Φ (a, x)⟫_ℝ ∂μ + ∫ t in Ioo a b, ∫ x, ⟪f t x, Φ (t, x)⟫_ℝ ∂μ := by
  set Ψ : 𝓓((⊤ : Opens (ℝ × E)), E) := ⟨Φ, hΦ, hΦc, by simp⟩
  have hsl (t : ℝ) : (slice Ψ t : E → E) = fun y ↦ Φ (t, y) := funext (slice_apply Ψ t)
  have hsol (t : ℝ) : slice Ψ t ∈ TestFunction.solenoidalSubmodule ⊤ := by
    rw [TestFunction.mem_solenoidalSubmodule_iff]
    ext x
    simp [hsl, hdiv]
  have hb : slice Ψ b = 0 := by
    ext x
    simp [slice_apply, Ψ, hΦb]
  have core := integral_integral_inner_slice_lineDerivOp_eq h hf hab hsol hb
  -- Split the weak-formulation derivative into its three integrable terms.
  set b' := stdOrthonormalBasis ℝ E
  obtain ⟨hU, hUi⟩ := integrableOn_norm_toLpL h
  have hF := ((integrableOn_inner_slice hf.aestronglyMeasurable hf.norm Ψ (μ := μ)).2).mono_set
    Ioo_subset_Icc_self
  have hC := ((integrableOn_inner_fderiv_slice h Ψ).2).mono_set
    Ioo_subset_Icc_self
  have hH : IntegrableOn (fun t ↦ ∫ x, (weakFDerivL E 2 μ (u t) x).hilbertSchmidtInner
      (fderiv ℝ (slice Ψ t : E → E) x) ∂μ) (Ioo a b) := by
    refine (((integrableOn_inner_slice hU hUi
      (∑ i, ∂_{((0 : ℝ), b' i)} (∂_{((0 : ℝ), b' i)} Ψ))).2.mono_set Ioo_subset_Icc_self).neg).congr
      (ae_of_all _ fun t ↦ ?_)
    simp only [Pi.neg_apply, integral_hilbertSchmidtInner_eq_neg_integral_inner _ b',
      sum_lineDerivOp_slice_apply]
  have hsplit : ∫ t in Ioo a b, weakDeriv μ ν f u t (slice Ψ t) =
      (∫ t in Ioo a b, ∫ x, ⟪f t x, slice Ψ t x⟫_ℝ ∂μ) -
        ν * (∫ t in Ioo a b, ∫ x, (weakFDerivL E 2 μ (u t) x).hilbertSchmidtInner
          (fderiv ℝ (slice Ψ t : E → E) x) ∂μ) +
        ∫ t in Ioo a b, ∫ x, ⟪(toLpL E 2 μ (u t) : Lp E 2 μ) x,
          fderiv ℝ (slice Ψ t : E → E) x ((toLpL E 2 μ (u t) : Lp E 2 μ) x)⟫_ℝ ∂μ := by
    have e₁ := integral_add (hF.sub (hH.const_mul ν)) hC
    have e₂ := integral_sub hF (hH.const_mul ν)
    simp only [Pi.sub_apply] at e₁ e₂
    rw [integral_const_mul] at e₂
    simp only [weakDeriv]
    linarith
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo, hsplit] at core
  have hΨ : (Ψ : ℝ × E → E) = Φ := rfl
  simp only [slice_apply, TestFunction.lineDerivOp_apply_eq_fderiv, hsl, hΨ] at core
  linarith

/-- **A weak solution satisfies the space-time weak formulation.** For `f ∈ L¹(a, b; L²)`, a weak
solution is a solution of the space-time weak formulation. -/
theorem isNavierStokesSpaceTimeWeakSolution (h : IsNavierStokesWeakSolution ν f u₀ a b u)
    (hf : IntegrableOn f (Ioo a b)) : IsNavierStokesSpaceTimeWeakSolution ν f u₀ a b u where
  memLp := h.memLp
  memLp_top := h.memLp_top
  neg_integral_integral_inner_add_eq Φ hΦ hΦc hΦs hdiv := by
    have hΦb {t : ℝ} (ht : b ≤ t) (x : E) : Φ (t, x) = 0 :=
      image_eq_zero_of_notMem_tsupport fun hx ↦ (hΦs hx).1.not_ge ht
    rcases le_or_gt a b with hab | hab
    · exact h.neg_integral_integral_inner_add_eq hf hab hΦ hΦc hdiv (hΦb le_rfl)
    · -- On an empty time interval only the initial term remains, and it vanishes.
      simp [Ioo_eq_empty_of_le hab.le, hΦb hab.le]

end IsNavierStokesWeakSolution


section Converse

variable {ν a b : ℝ} {f : ℝ → Lp E 2 μ} {u₀ : (solenoidalLp E 2 μ).toSubmodule}
  {u : ℝ → SolenoidalW1p E 2 μ}

/-- The terms `∫ ⟪f, φ⟫`, `∫ ⟪∇u, ∇φ⟫` and `∫ ⟪u, (u·∇)φ⟫` of the weak formulation are integrable on
`(a, b)` for `u` in the energy class and `f ∈ L¹(a, b; L²)`. -/
private theorem integrableOn_weakDeriv_terms
    (hu' : MemLp (fun t ↦ (toLpL E 2 μ (u t) : Lp E 2 μ)) ∞ (volume.restrict (Ioo a b)))
    (hf : IntegrableOn f (Ioo a b)) (φ : 𝓓((⊤ : Opens E), E)) :
    IntegrableOn (fun t ↦ ∫ x, ⟪f t x, φ x⟫_ℝ ∂μ) (Ioo a b) ∧
      IntegrableOn (fun t ↦ ∫ x, (weakFDerivL E 2 μ (u t) x).hilbertSchmidtInner
        (fderiv ℝ (φ : E → E) x) ∂μ) (Ioo a b) ∧
      IntegrableOn (fun t ↦ ∫ x, ⟪(toLpL E 2 μ (u t) : Lp E 2 μ) x,
        fderiv ℝ (φ : E → E) x ((toLpL E 2 μ (u t) : Lp E 2 μ) x)⟫_ℝ ∂μ) (Ioo a b) := by
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
    isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  set M := (ContinuousLinearMap.id ℝ (E →L[ℝ] E)).holderL μ ∞ 2 2
    (TestFunction.ambientToLp ℝ ∞ μ (TestFunction.fderivCLM ℝ ⊤ ⊤ φ))
  refine ⟨?_, ?_, ?_⟩
  · simp_rw [← TestFunction.inner_ambientToLp]
    exact ((innerSL ℝ).flip (TestFunction.ambientToLp ℝ 2 μ φ)).integrable_comp hf
  · simp_rw [integral_hilbertSchmidtInner_eq_neg_integral_inner _ (stdOrthonormalBasis ℝ E) φ,
      ← TestFunction.inner_ambientToLp]
    exact (((innerSL ℝ).flip (TestFunction.ambientToLp ℝ 2 μ
      (∑ i, ∂_{stdOrthonormalBasis ℝ E i} (∂_{stdOrthonormalBasis ℝ E i} φ)))).integrable_comp
        (hu'.integrable le_top)).neg
  · simp_rw [TestFunction.integral_inner_fderiv_apply_eq_inner_holderL]
    exact ((innerSL ℝ).memLp_of_bilin ∞ hu' (M.comp_memLp' hu')).integrable le_top

omit [MeasurableSpace E] [BorelSpace E] in
/-- The product `(t, x) ↦ ψ t • φ x` of a smooth compactly supported function of time and a
solenoidal test field is a space-time test field with divergence-free time slices. -/
private theorem smul_testFunction_props {φ : 𝓓((⊤ : Opens E), E)}
    (hφ : φ ∈ TestFunction.solenoidalSubmodule ⊤) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψc : HasCompactSupport ψ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × E ↦ ψ p.1 • φ p.2) ∧
      HasCompactSupport (fun p : ℝ × E ↦ ψ p.1 • φ p.2) ∧
      tsupport (fun p : ℝ × E ↦ ψ p.1 • φ p.2) ⊆ tsupport ψ ×ˢ univ ∧
      ∀ t x, LinearMap.trace ℝ E (fderiv ℝ (fun y ↦ ψ (t, y).1 • φ (t, y).2) x) = 0 := by
  have hsupp : Function.support (fun p : ℝ × E ↦ ψ p.1 • φ p.2) ⊆
      tsupport ψ ×ˢ tsupport φ := fun p hp ↦ by
    by_contra hK
    rcases not_and_or.1 (mem_prod.not.1 hK) with h | h <;> apply hp <;>
      simp [image_eq_zero_of_notMem_tsupport h]
  have hts : tsupport (fun p : ℝ × E ↦ ψ p.1 • φ p.2) ⊆ tsupport ψ ×ˢ tsupport φ :=
    closure_minimal hsupp ((isClosed_tsupport _).prod (isClosed_tsupport _))
  refine ⟨(hψ.comp contDiff_fst).smul (φ.contDiff.comp contDiff_snd),
    (hψc.isCompact.prod φ.hasCompactSupport.isCompact).of_isClosed_subset (isClosed_tsupport _)
      hts, hts.trans (prod_mono subset_rfl (subset_univ _)), fun t x ↦ ?_⟩
  have hdiv := congrArg (fun φ : 𝓓((⊤ : Opens E), ℝ) ↦ φ x)
    (TestFunction.mem_solenoidalSubmodule_iff.1 hφ)
  simp only [TestFunction.divergenceCLM_apply, FunLike.coe_zero, Pi.zero_apply] at hdiv
  have hfd : fderiv ℝ (fun y ↦ ψ (t, y).1 • φ (t, y).2) x = ψ t • fderiv ℝ φ x :=
    fderiv_fun_const_smul (φ.contDiff.differentiable (by simp) x) (ψ t)
  rw [hfd, ContinuousLinearMap.toLinearMap_smul, map_smul, hdiv, smul_zero]

/-- **The space-time weak formulation tested with products.** If `u` satisfies the space-time weak
formulation, then for every solenoidal test field `φ` and every smooth compactly supported `ψ`
vanishing near time `b`, `∫ₐᵇ ψ' ∫ ⟪u, φ⟫ = -ψ a ∫ ⟪u₀, φ⟫ - ∫ₐᵇ ψ (∫ ⟪f, φ⟫ - ν ∫ ⟪∇u, ∇φ⟫ +
∫ ⟪u, (u·∇)φ⟫)`. -/
private theorem integral_deriv_mul_eq (h : IsNavierStokesSpaceTimeWeakSolution ν f u₀ a b u)
    (hf : IntegrableOn f (Ioo a b))
    {φ : 𝓓((⊤ : Opens E), E)} (hφ : φ ∈ TestFunction.solenoidalSubmodule ⊤) {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψc : HasCompactSupport ψ) (hψb : tsupport ψ ⊆ Iio b) :
    ∫ t in Ioo a b, deriv ψ t * ∫ x, ⟪(toLpL E 2 μ (u t) : Lp E 2 μ) x, φ x⟫_ℝ ∂μ =
      -(ψ a * ∫ x, ⟪(u₀ : Lp E 2 μ) x, φ x⟫_ℝ ∂μ) -
        ∫ t in Ioo a b, ψ t * weakDeriv μ ν f u t φ := by
  obtain ⟨hΦ, hΦc, hΦs, hdiv⟩ := smul_testFunction_props hφ hψ hψc
  have key := h.neg_integral_integral_inner_add_eq hΦ hΦc
    (hΦs.trans (prod_mono hψb subset_rfl)) hdiv
  have hψd : Differentiable ℝ ψ := hψ.differentiable (by simp)
  have hφd : Differentiable ℝ (φ : E → E) := φ.contDiff.differentiable (by simp)
  have hdt (t : ℝ) (x : E) : fderiv ℝ (fun p : ℝ × E ↦ ψ p.1 • φ p.2) (t, x) (1, 0) =
      deriv ψ t • φ x := by
    have hd : HasFDerivAt (fun p : ℝ × E ↦ ψ p.1 • φ p.2) _ (t, x) :=
      ((hψd t).hasFDerivAt.comp (t, x) hasFDerivAt_fst).smul
        ((hφd x).hasFDerivAt.comp (t, x) hasFDerivAt_snd)
    simp [hd.fderiv]
  have hdx (t : ℝ) (x : E) : fderiv ℝ (fun y ↦ ψ (t, y).1 • φ (t, y).2) x = ψ t • fderiv ℝ φ x :=
    fderiv_fun_const_smul (hφd x) (ψ t)
  simp only [hdt, hdx, inner_smul_right, integral_const_mul, smul_apply,
    hilbertSchmidtInner_smul_right] at key
  -- Split `∫ ψ weakDeriv` into its three terms, each integrable since `ψ` is bounded.
  obtain ⟨h₁, h₂, h₃⟩ := integrableOn_weakDeriv_terms h.memLp_top hf φ
  obtain ⟨C, hC⟩ := hψ.continuous.bounded_above_of_compact_support hψc
  have hb {g : ℝ → ℝ} (hg : IntegrableOn g (Ioo a b) volume) :
      IntegrableOn (fun t ↦ ψ t * g t) (Ioo a b) volume :=
    Integrable.bdd_mul (μ := volume.restrict (Ioo a b)) hg hψ.continuous.aestronglyMeasurable
      (ae_of_all _ hC)
  have e₁ := integral_add ((hb h₁).sub ((hb h₂).const_mul ν)) (hb h₃)
  have e₂ := integral_sub (hb h₁) ((hb h₂).const_mul ν)
  simp only [Pi.sub_apply] at e₁ e₂
  rw [integral_const_mul] at e₂
  have e₃ : ∫ t in Ioo a b, ψ t * weakDeriv μ ν f u t φ =
      ∫ t in Ioo a b, (ψ t * ∫ x, ⟪f t x, φ x⟫_ℝ ∂μ - ν * (ψ t *
        ∫ x, (weakFDerivL E 2 μ (u t) x).hilbertSchmidtInner (fderiv ℝ (φ : E → E) x) ∂μ) +
        ψ t * ∫ x, ⟪(toLpL E 2 μ (u t) : Lp E 2 μ) x,
          fderiv ℝ (φ : E → E) x ((toLpL E 2 μ (u t) : Lp E 2 μ) x)⟫_ℝ ∂μ) :=
    integral_congr_ae (ae_of_all _ fun t ↦ by simp only [weakDeriv]; ring)
  rw [e₃, e₁, e₂]
  linarith

/-- For a solution of the space-time weak formulation with `f ∈ L¹(a, b; L²)`, the
weak-formulation derivative is integrable on `(a, b)`. -/
private theorem integrableOn_weakDeriv (h : IsNavierStokesSpaceTimeWeakSolution ν f u₀ a b u)
    (hf : IntegrableOn f (Ioo a b)) (φ : 𝓓((⊤ : Opens E), E)) :
    IntegrableOn (fun t ↦ weakDeriv μ ν f u t φ) (Ioo a b) := by
  obtain ⟨h₁, h₂, h₃⟩ := integrableOn_weakDeriv_terms h.memLp_top hf φ
  exact (h₁.sub (h₂.const_mul ν)).add h₃

/-- For a solution of the space-time weak formulation with `f ∈ L¹(a, b; L²)` and `a < b`, the
pairing `t ↦ ∫ ⟪u t, φ⟫` with a solenoidal test field has the weak derivative of the weak
formulation on `(a, b)`. -/
private theorem hasWeakLineDerivOn_integral_inner
    (h : IsNavierStokesSpaceTimeWeakSolution ν f u₀ a b u) (hab : a < b)
    (hf : IntegrableOn f (Ioo a b)) {φ : 𝓓((⊤ : Opens E), E)}
    (hφ : φ ∈ TestFunction.solenoidalSubmodule ⊤) :
    HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (fun t ↦ ∫ x, ⟪(toLpL E 2 μ (u t) : Lp E 2 μ) x, φ x⟫_ℝ ∂μ)
      (fun t ↦ weakDeriv μ ν f u t φ) 1 := by
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
    isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  have hg : IntegrableOn (fun t ↦ ∫ x, ⟪(toLpL E 2 μ (u t) : Lp E 2 μ) x, φ x⟫_ℝ ∂μ)
      (Ioo a b) := by
    simp_rw [← TestFunction.inner_ambientToLp]
    exact ((innerSL ℝ).flip (TestFunction.ambientToLp ℝ 2 μ φ)).integrable_comp
      (h.memLp_top.integrable le_top)
  refine hasWeakLineDerivOn_of_intervalIntegral_test hab.le _ _
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).2 hg)
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).2 (integrableOn_weakDeriv h hf φ))
    fun ψ hψ hψs ↦ ?_
  -- Test with `ψ t φ x`, where `ψ` vanishes at `a`.
  have hψc : HasCompactSupport ψ :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport ψ) (hψs.trans Ioo_subset_Icc_self)
  have hψa : ψ a = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ (hψs h).1.false
  have key := integral_deriv_mul_eq h hf hφ hψ hψc (hψs.trans Ioo_subset_Iio_self)
  rw [hψa, zero_mul, neg_zero, zero_sub] at key
  rw [intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le hab.le,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  simpa only [smul_eq_mul] using key

/-- **The space-time weak formulation implies the weak formulation.** For `a < b` and
`f ∈ L¹(a, b; L²)`, a solution of the space-time weak formulation is a weak solution. Only the
products `Φ (t, x) = ψ t • φ x` of a function of time and a solenoidal test field are used. -/
theorem IsNavierStokesSpaceTimeWeakSolution.isNavierStokesWeakSolution
    (h : IsNavierStokesSpaceTimeWeakSolution ν f u₀ a b u) (hab : a < b)
    (hf : IntegrableOn f (Ioo a b)) :
    IsNavierStokesWeakSolution ν f u₀ a b u := by
  refine ⟨h.memLp, h.memLp_top, fun φ hφ ↦ hasWeakLineDerivOn_integral_inner h hab hf hφ,
    fun φ hφ ↦ ?_⟩
  -- The initial value: test with `ψ t φ x` for `ψ` equal to one at `a` and vanishing at `b`, and
  -- integrate by parts against the continuous representative `v` of `t ↦ ∫ ⟪u t, φ⟫`.
  have hw := hasWeakLineDerivOn_integral_inner h hab hf hφ
  obtain ⟨v, hv, hgv⟩ := hw.exists_continuousOn_ae_eq (integrableOn_weakDeriv h hf φ)
  obtain ⟨ψ, hψs, hψc, hψ, -, hψa⟩ :=
    exists_contDiff_tsupport_subset (n := ⊤) (Iio_mem_nhds hab)
  have hψb : ψ b = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ lt_irrefl b (hψs h)
  have key := integral_deriv_mul_eq h hf hφ hψ hψc hψs
  have hibp := hw.integral_deriv_smul_eq_sub (integrableOn_weakDeriv h hf φ) hv hgv hab.le
    (hψ.of_le (by simp))
  rw [intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le hab.le,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo, hψa, hψb] at hibp
  have e : ∫ t in Ioo a b, deriv ψ t * ∫ x, ⟪(toLpL E 2 μ (u t) : Lp E 2 μ) x, φ x⟫_ℝ ∂μ =
      ∫ t in Ioo a b, deriv ψ t * v t :=
    integral_congr_ae (hgv.mono fun t ht ↦ by simp only [ht])
  rw [hψa, e] at key
  simp only [smul_eq_mul, one_mul, zero_mul, zero_sub] at hibp key
  have hva : v a = ∫ x, ⟪(u₀ : Lp E 2 μ) x, φ x⟫_ℝ ∂μ := by linarith
  -- `v` is continuous at `a` from the right and equals `∫ ⟪u t, φ⟫` for almost every `t`.
  rw [← hva]
  refine ((hv a (left_mem_Icc.2 hab.le)).mono_of_mem_nhdsWithin
    (Icc_mem_nhdsGT hab)).tendsto.mono_left inf_le_left |>.congr' ?_
  filter_upwards [hgv.filter_mono (nhdsGT_inf_ae_le_ae_restrict_Ioo hab)] with t ht
  exact ht.symm

/-- **The two weak formulations of the Navier–Stokes equations are equivalent.** For `a < b` and
`f ∈ L¹(a, b; L²)`, `u` is a weak solution, tested with time-independent solenoidal test fields
in the sense of distributions on `(a, b)`, exactly when it solves the space-time weak
formulation. -/
theorem isNavierStokesWeakSolution_iff_isNavierStokesSpaceTimeWeakSolution (hab : a < b)
    (hf : IntegrableOn f (Ioo a b)) :
    IsNavierStokesWeakSolution ν f u₀ a b u ↔ IsNavierStokesSpaceTimeWeakSolution ν f u₀ a b u :=
  ⟨fun h ↦ h.isNavierStokesSpaceTimeWeakSolution hf,
    fun h ↦ h.isNavierStokesWeakSolution hab hf⟩

end Converse

end TauCeti
