/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Constructions.BorelSpace.OrbitQuotient
public import TauCeti.MeasureTheory.Function.Lp.Operator.Integral.Kernel.Feature
public import TauCeti.RepresentationTheory.Automorphic.Kernel
public import TauCeti.RepresentationTheory.Automorphic.RightTranslation.Basic
public import TauCeti.RepresentationTheory.Continuous.Unitary.DiscreteDecomposition
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import TauCeti.MeasureTheory.Group.FundamentalDomain.Discrete
import TauCeti.MeasureTheory.Group.QuotientMeasure.Discrete
import TauCeti.MeasureTheory.Integral.Bochner.Orbit

/-!
# `L²(Γ \ G)` for a cocompact discrete subgroup

Let `Γ` be a discrete subgroup of a second countable locally compact Hausdorff group `G` with
compact quotient `Γ \ G`, and let `ν` be a finite right invariant measure on `Γ \ G`. Then
`L²(Γ \ G, ν)`, with `G` acting by right translation, is a Hilbert direct sum of closed irreducible
subrepresentations, each isomorphism class occurring with finite multiplicity.

For `f` continuous of compact support on `G`, the operator `R(f) = ∫ g, f g • R(g) ∂μ` is the
integral operator whose kernel is the automorphic kernel `K_f(x, y) = ∑ γ : Γ, f (x⁻¹ γ y)`. As this
kernel is continuous on the compact space `(Γ \ G) × (Γ \ G)`, the operator `R(f)` is compact, and
the Gelfand–Piatetski-Shapiro criterion
(`ContRepresentation.IsUnitary.isDiscretelyDecomposable`) applies.

When `Γ \ G` is not compact, `L²(Γ \ G)` has in general a continuous part as well, and the
criterion applies to the subspace of cusp forms instead.

## Main results

* `Subgroup.coeFn_integral_smul_lpRightTranslation`: `R(f)` is the integral operator of the
  automorphic kernel of `f`.
* `Subgroup.isCompactOperator_integral_smul_lpRightTranslation`: the operators `R(f)` are compact.
* `Subgroup.isDiscretelyDecomposable_lpRightTranslation`: `L²(Γ \ G)` is a Hilbert direct sum of
  closed irreducible subrepresentations.
* `Subgroup.finiteDimensional_contIntertwiningMap_lpRightTranslation`: every irreducible unitary
  representation occurs in `L²(Γ \ G)` with finite multiplicity.

## References

* I. M. Gelfand, M. I. Graev and I. I. Piatetski-Shapiro, *Representation Theory and Automorphic
  Functions*, Chapter 1.
* A. Deitmar and S. Echterhoff, *Principles of Harmonic Analysis*, 2nd ed., Springer (2014),
  Theorem 9.2.2.
-/

public section

open ComplexConjugate MeasureTheory MulAction TauCeti
open scoped ContRepresentation InnerProductSpace

namespace Subgroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G] (Γ : Subgroup G)
  [DiscreteTopology Γ] [CompactSpace (orbitRel.Quotient Γ G)]

section Kernel

variable {μ : Measure G} [μ.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μ]
  {ν : Measure (orbitRel.Quotient Γ G)} [SMulInvariantMeasure Gᵐᵒᵖ (orbitRel.Quotient Γ G) ν]
  [IsFiniteMeasure ν] [QuotientMeasureEqMeasurePreimage μ ν]

/-- The operator `R(f) u = ∫ g, f g • R(g) u ∂μ` sends `u` to `x ↦ ⟪Φ x, u⟫`, where
`Φ x = conj (K_f(x, ·)) ∈ L²(Γ \ G)` depends continuously on `x`. -/
private theorem exists_integral_smul_lpRightTranslation_eq_featureToLp {f : G → ℂ}
    (hf : Continuous f) (hc : HasCompactSupport f) :
    ∃ Φ : C(orbitRel.Quotient Γ G, Lp ℂ 2 ν),
      (∀ x, Φ x =ᵐ[ν] fun y ↦ conj (Γ.automorphicKernel f x y)) ∧
      ∀ u : Lp ℂ 2 ν, ∫ g, f g • Γ.lpRightTranslation ℂ ℂ 2 ν g u ∂μ = Φ.featureToLp ℂ ν u := by
  have : Countable Γ := Γ.countable_of_discreteTopology
  have := Γ.hasFundamentalDomain_mul_left μ
  let K : C(orbitRel.Quotient Γ G × orbitRel.Quotient Γ G, ℂ) :=
    ⟨fun p ↦ conj (Γ.automorphicKernel f p.1 p.2),
      Complex.continuous_conj.comp (Γ.continuous_automorphicKernel hf hc)⟩
  let Φ : C(orbitRel.Quotient Γ G, Lp ℂ 2 ν) :=
    ⟨fun x ↦ ContinuousMap.toLp 2 ν ℂ (K.curry x), by fun_prop⟩
  have hΦ (x) : Φ x =ᵐ[ν] fun y ↦ conj (Γ.automorphicKernel f x y) :=
    ContinuousMap.coeFn_toLp ν (K.curry x)
  have hint (u : Lp ℂ 2 ν) :
      Integrable (fun g ↦ (f g • Γ.lpRightTranslation ℂ ℂ 2 ν g) u) μ :=
    (hf.smul (Γ.continuous_lpRightTranslation_apply ENNReal.ofNat_ne_top u))
      |>.integrable_of_hasCompactSupport hc.smul_right
  refine ⟨Φ, hΦ, fun u ↦ ?_⟩
  suffices h : orbitIntegralCLM _ hint = Φ.featureToLp ℂ ν by
    simpa only [orbitIntegralCLM_apply, smul_apply] using congr($h u)
  -- Both sides are continuous in `u`, so it suffices to compare them on continuous functions.
  refine ContinuousLinearMap.coeFn_injective ((ContinuousMap.toLp_denseRange (p := 2) ℂ ν ℂ
    ENNReal.ofNat_ne_top).equalizer (ContinuousLinearMap.continuous _)
    (ContinuousLinearMap.continuous _) (funext fun u ↦ ?_))
  let φ : C(G × orbitRel.Quotient Γ G, orbitRel.Quotient Γ G) :=
    ⟨fun q ↦ MulOpposite.op q.1 • q.2, by fun_prop⟩
  let F (g : G) : C(orbitRel.Quotient Γ G, ℂ) := f g • u.comp (φ.curry g)
  have hF : Integrable F μ := by
    refine Continuous.integrable_of_hasCompactSupport ?_ hc.smul_right
    exact hf.smul (u.continuous_postcomp.comp φ.curry.continuous)
  have h1 (g : G) : (f g • Γ.lpRightTranslation ℂ ℂ 2 ν g) (ContinuousMap.toLp 2 ν ℂ u) =
      ContinuousMap.toLp 2 ν ℂ (F g) := by
    have hcomp : u.comp ⟨(MulOpposite.op g • ·), continuous_const_smul _⟩ = u.comp (φ.curry g) := by
      ext x
      simp [φ]
    simp only [F, smul_apply, lpRightTranslation_toLp, map_smul, hcomp]
  -- On `Γ \ G` the action of `op g` is right multiplication by `g`.
  have hFx (x g : G) : F g ⟦x⟧ = f g * u ⟦x * g⟧ := by
    simp [F, φ, orbitRel.Quotient.smul_mk]
  simp only [Function.comp_apply, orbitIntegralCLM_apply, h1, ContinuousMap.featureToLp_apply]
  rw [ContinuousLinearMap.integral_comp_comm _ hF]
  congr 1
  ext x
  rw [ContinuousMap.integral_apply hF, ContinuousMap.featureToContinuousMap_apply, L2.inner_def]
  induction x using Quotient.inductionOn with | _ x
  simp only [hFx]
  rw [Γ.integral_mul_eq_integral_automorphicKernel ν hf hc u.continuous x]
  refine integral_congr_ae ?_
  filter_upwards [hΦ ⟦x⟧, ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) ν u] with y h2 h3
  rw [h2, h3]
  simp [mul_comm]

/-- **Right convolution is an integral operator.** On `L²(Γ \ G)`, for `Γ \ G` compact and `f`
continuous of compact support, the operator `R(f) u = ∫ g, f g • R(g) u ∂μ` is the integral operator
of the automorphic kernel of `f`, for the quotient `ν` of the measure `μ`. -/
theorem coeFn_integral_smul_lpRightTranslation {f : G → ℂ} (hf : Continuous f)
    (hc : HasCompactSupport f) (u : Lp ℂ 2 ν) :
    ∫ g, f g • Γ.lpRightTranslation ℂ ℂ 2 ν g u ∂μ =ᵐ[ν]
      fun x ↦ ∫ y, Γ.automorphicKernel f x y * u y ∂ν := by
  obtain ⟨Φ, hΦ, h⟩ :=
    Γ.exists_integral_smul_lpRightTranslation_eq_featureToLp (μ := μ) (ν := ν) hf hc
  rw [h]
  filter_upwards [Φ.coeFn_featureToLp ℂ ν u] with x hx
  rw [hx, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hΦ x] with y hy
  rw [hy]
  simp [mul_comm]

/-- For `Γ \ G` compact, the operators `R(f) = ∫ g, f g • R(g) ∂μ` on `L²(Γ \ G)` attached to
continuous functions `f` of compact support are compact. -/
theorem isCompactOperator_integral_smul_lpRightTranslation {f : G → ℂ} (hf : Continuous f)
    (hc : HasCompactSupport f) :
    IsCompactOperator fun u : Lp ℂ 2 ν ↦ ∫ g, f g • Γ.lpRightTranslation ℂ ℂ 2 ν g u ∂μ := by
  obtain ⟨Φ, -, hΦ⟩ :=
    Γ.exists_integral_smul_lpRightTranslation_eq_featureToLp (μ := μ) (ν := ν) hf hc
  simpa only [hΦ] using Φ.isCompactOperator_featureToLp ℂ ν

end Kernel

section Main

variable {ν : Measure (orbitRel.Quotient Γ G)} [SMulInvariantMeasure Gᵐᵒᵖ (orbitRel.Quotient Γ G) ν]
  [IsFiniteMeasure ν]

/-- For a cocompact discrete subgroup `Γ`, the von Neumann algebra generated by the right
translations on `L²(Γ \ G)` has enough compact operators: none of the nonzero vectors is killed by
all of them. -/
theorem exists_isCompactOperator_apply_ne_zero_lpRightTranslation {u : Lp ℂ 2 ν} (hu : u ≠ 0) :
    ∃ T ∈ VonNeumannAlgebra.adjoin (Set.range (Γ.lpRightTranslation ℂ ℂ 2 ν)),
      IsCompactOperator T ∧ T u ≠ 0 := by
  have : NeZero ν := ⟨by
    rintro rfl
    exact hu (Lp.ext (by simp [Filter.EventuallyEq]))⟩
  obtain ⟨μ, hμ, hμν⟩ := Γ.exists_isHaarMeasure_quotientMeasureEqMeasurePreimage ν
  refine ContRepresentation.exists_isCompactOperator_apply_ne_zero_of_integral
    (Γ.continuous_lpRightTranslation_apply (p := 2) ENNReal.ofNat_ne_top) μ (fun U hU ↦ ?_) hu
  -- A bump function at `1` supported in `U`.
  obtain ⟨f, hf1, hf0, hfc, hf⟩ := exists_continuous_one_zero_of_isCompact
    (isCompact_singleton (x := (1 : G))) isOpen_interior.isClosed_compl
    (Set.disjoint_singleton_left.2 fun h ↦ h (mem_interior_iff_mem_nhds.2 hU))
  refine ⟨f, f.continuous, hfc, fun g ↦ (hf g).1, fun h0 ↦ ?_, fun g hg ↦ ?_,
    Γ.isCompactOperator_integral_smul_lpRightTranslation
      (Complex.continuous_ofReal.comp f.continuous) (hfc.comp_left Complex.ofReal_zero)⟩
  · simpa [h0] using hf1 (Set.mem_singleton 1)
  · by_contra hgU
    exact hg (hf0 fun h ↦ hgU (interior_subset h))

/-- **Discrete decomposition of `L²(Γ \ G)`** (Gelfand, Graev and Piatetski-Shapiro). Let `Γ` be a
discrete subgroup of a second countable locally compact Hausdorff group `G` with `Γ \ G` compact,
and let `ν` be a finite right invariant measure on `Γ \ G`. Then `L²(Γ \ G, ν)` is a Hilbert direct
sum of closed irreducible subrepresentations for right translation. -/
theorem isDiscretelyDecomposable_lpRightTranslation :
    (Γ.lpRightTranslation ℂ ℂ 2 ν).IsDiscretelyDecomposable :=
  Γ.isUnitary_lpRightTranslation.isDiscretelyDecomposable fun _ ↦
    Γ.exists_isCompactOperator_apply_ne_zero_lpRightTranslation

/-- **Finite multiplicities in `L²(Γ \ G)`** (Gelfand, Graev and Piatetski-Shapiro). For `Γ`
discrete with `Γ \ G` compact, every irreducible unitary representation `σ` of `G` has finite
multiplicity in `L²(Γ \ G, ν)`: the space of continuous intertwining maps is finite dimensional. -/
theorem finiteDimensional_contIntertwiningMap_lpRightTranslation {W : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
    {σ : ContRepresentation ℂ G W} (hσ : σ.IsUnitary) (hirr : σ.IsTopologicallyIrreducible) :
    FiniteDimensional ℂ (σ →ⁱL Γ.lpRightTranslation ℂ ℂ 2 ν) :=
  Γ.isUnitary_lpRightTranslation.finiteDimensional_contIntertwiningMap (fun _ ↦
    Γ.exists_isCompactOperator_apply_ne_zero_lpRightTranslation) hσ hirr

end Main

end Subgroup
