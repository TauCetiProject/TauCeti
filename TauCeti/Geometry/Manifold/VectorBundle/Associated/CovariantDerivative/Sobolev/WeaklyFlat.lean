/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.CoulombGauge
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Sobolev.CoulombSlice
import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Sobolev.GaugeInvariance.Coulomb
import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Sobolev.GaugeInvariance.Curvature
import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Sobolev.SobolevCoefficient
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Existence

/-!
# Weakly flat connections of Sobolev class are gauge equivalent to smooth ones

Let `P` be a principal `G`-bundle over a compact manifold `M` of dimension `n`, with an
`Ad`-invariant inner product on the Lie algebra of `G`, let `Θ` be a smooth connection form on `P`
and `n < 2 s`. The connections of class `H^s` on `P` are the `Θ + a` for `a` in the `H^s` one-forms
with values in `ad P`. If the curvature `F_Θ + d_Θ a + ½ [a ∧ a]` of such a connection vanishes in
the weak sense, then there are arbitrarily small infinitesimal gauge transformations
`ξ ∈ H^(s + 1)(ad P)` such that `Θ + exp(ξ) · a` is a smooth flat connection form. The same is
proved for connections whose curvature is a given smooth form with central values, as for the
projectively flat connections on a surface.

It follows that the smooth solutions of the curvature equation are dense in the solutions of class
`H^s`. These are the facts needed to compare the moduli space of flat connections defined with
Sobolev connections with the one defined with smooth connections.

## Main results

* `TauCeti.AssociatedBundle.exists_sobolevGaugeExp_eq_ofContMDiffSection`: a connection of class
  `H^s` with smooth central curvature is gauge equivalent to a smooth one.
* `exists_sobolevGaugeExp_eq_ofContMDiffSection_of_sobolevCurvature_eq_zero`, in the namespace
  `TauCeti.AssociatedBundle`: a weakly flat connection is gauge equivalent to a smooth flat one.
* `TauCeti.AssociatedBundle.closure_ofContMDiffSection_gaugeCurvature_eq`: the connections of class
  `H^s` with given central curvature are the closure of the smooth ones.
* `TauCeti.AssociatedBundle.exists_sobolevFormalAdjointCLM_sobolevGaugeExp_sub_eq_zero`: every
  connection of class `H^s` is in Coulomb gauge relative to a nearby smooth connection, after a
  small gauge transformation.

## Implementation notes

The regularity theorem for the Coulomb gauge
(`CovariantDerivative.exists_ofContMDiffSection_eq_of_sobolevCurvature_eq`) needs a smooth reference
connection, while the slice theorem at a smooth reference connection only covers a neighbourhood of
unspecified size, which need not contain the given connection `a`. So the slice theorem is applied
at `a` itself. It puts a smooth connection `c` near `a` in Coulomb gauge relative to `a`, by some
`exp(ξ)`. By symmetry and gauge invariance of relative Coulomb gauge, `exp(-ξ) · a` is then in
Coulomb gauge relative to the smooth connection `c`. Its curvature is that of `a` by gauge
invariance, and the regularity theorem applies.

The statements do not involve a metric on `M`. The proofs choose one.

## References

* S. K. Donaldson and P. B. Kronheimer, *The Geometry of Four-Manifolds*, Oxford University Press,
  1990, §2.3 and §4.2 (regularity in Coulomb gauge, Sobolev spaces of connections).
* J. Huebschmann, *The singularities of Yang–Mills connections for bundles on a surface. I. The
  local model*, Math. Z. 220 (1995), 595–609, §2.
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Module TauCeti
open scoped Manifold ContDiff Topology
open TauCeti.Lie (AdjointModule)

namespace TauCeti.AssociatedBundle

open PrincipalBundle SmoothBundleForm

variable {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν]
  {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  {EG : Type*} [NormedAddCommGroup EG] [InnerProductSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  [IsIsometricSMul G (AdjointModule IG G)]
  {P : M → Type*} [TopologicalSpace (TotalSpace G P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle G P] [∀ x, MulAction Gᵐᵒᵖ (P x)] [PrincipalBundle G P]
  [ContMDiffFiberBundle ∞ G P 𝓘(ℝ, CoordinateSpace n) IG]
  [ContMDiffVectorBundle ∞ (AdjointModule IG G) (AdjointBundle IG G P) 𝓘(ℝ, CoordinateSpace n)]
  {β : EG →L[ℝ] EG →L[ℝ] EG} (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
  {Θ : SmoothForm (𝓘(ℝ, CoordinateSpace n).prod IG) (ManifoldTotalSpace G P) EG 1}
  (hΘ : IsConnectionForm Θ)
  (A : SquareChartPartition ι 𝓘(ℝ, CoordinateSpace n) (AdjointModule IG G →L[ℝ] ℝ)
    (fun x ↦ AdjointBundle IG G P x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  (B : SquareChartPartition κ 𝓘(ℝ, CoordinateSpace n)
    ((CoordinateSpace n →L[ℝ] AdjointModule IG G) →L[ℝ] ℝ)
    (fun x : M ↦ (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] AdjointBundle IG G P x) →L[ℝ]
      DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  (C : SquareChartPartition ν 𝓘(ℝ, CoordinateSpace n)
    ((CoordinateSpace n [⋀^Fin 2]→L[ℝ] AdjointModule IG G) →L[ℝ] ℝ)
    (fun x : M ↦ (TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin 2]→L[ℝ] AdjointBundle IG G P x)
      →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  {s t : ℝ}

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)

local instance instIsContMDiffRiemannianBundleOneTangentSpaceWeaklyFlat
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)] :
    IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) 1 (CoordinateSpace n)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) :=
  IsContMDiffRiemannianBundle.of_le (n := ∞) (by exact_mod_cast le_top)

/-! ### Coulomb gauge relative to a nearby smooth connection -/

section Metric

variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]

/-- **Change of the base point for `d*`.** For a smooth tensorial one-form `η₀`, the operator
`d_{Θ + η₀}*` on `ad P`-valued one-forms of class `H^s`, obtained from the connection `Θ` and the
coefficient `η₀`, is the formal adjoint of the covariant derivative of the smooth connection form
`Θ + η₀`. -/
theorem sobolevFormalAdjointAddCLM_ofContMDiffSection_eq_covariantDerivative
    (hs : finrank ℝ (CoordinateSpace n) < 2 * s) (η₀ : adTensorialForms G P I₀ IG 1) :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G)
      (hΘ.add_isAdTensorialForm (mem_adTensorialForms.1 η₀.property)) ⊤
    (covariantDerivative (F := AdjointModule IG G) Θ).sobolevFormalAdjointAddCLM A B B
        (oneFormAction I₀ IG P (AdjointModule IG G)) (sub_add_cancel s 1).le hs le_rfl
        (sub_one_lt s).le (B.ofContMDiffSection s (adTensorialOneFormsEquivSection η₀)) =
      (covariantDerivative (F := AdjointModule IG G)
        (Θ + (η₀ : SmoothForm _ _ EG 1))).sobolevFormalAdjointCLM A B
          (CovariantDerivative.leviCivitaConnection I₀ M) (sub_add_cancel s 1).le := by
  have hΘ' := hΘ.add_isAdTensorialForm (mem_adTensorialForms.1 η₀.property)
  have := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
  have := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ' ⊤
  let : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  have h₂ : 0 ≤ s + s := by
    have : (0 : ℝ) ≤ finrank ℝ (CoordinateSpace n) := Nat.cast_nonneg _
    linarith
  have h₁ : 0 ≤ s - 1 + (s + 1) := by linarith
  rw [← CovariantDerivative.sobolevFormalAdjointAddCLM_zero _ A B B
    (oneFormAction I₀ IG P (AdjointModule IG G)) (sub_add_cancel s 1).le hs le_rfl
      (sub_one_lt s).le]
  refine ContinuousLinearMap.ext fun b ↦ sub_eq_zero.1 <|
    A.eq_zero_of_forall_sobolevMetricPairing_eq_zero A
      (ContMDiffRiemannianMetric.ofInnerProductSpace I₀ ∞ (AdjointModule IG G)
        (AdjointBundle IG G P)) h₁ fun σ ↦ ?_
  rw [map_sub, sub_apply, sub_eq_zero]
  refine ((isMetricCompatible_covariantDerivative (F := AdjointModule IG G)
    hΘ).sobolevMetricPairing_sobolevFormalAdjointAddCLM A B B _ hs _ (le_refl (s + 1))
      (lt_add_one s).le le_rfl _ le_rfl (sub_one_lt s).le h₁ h₂ b _).trans <| Eq.trans ?_
    ((isMetricCompatible_covariantDerivative (F := AdjointModule IG G)
      hΘ').sobolevMetricPairing_sobolevFormalAdjointAddCLM A B B _ hs _ (le_refl (s + 1))
        (lt_add_one s).le le_rfl _ le_rfl (sub_one_lt s).le h₁ h₂ b _).symm
  congr 1
  rw [sobolevCovariantDerivativeAddCLM_ofContMDiffSection_eq_covariantDerivative A B B hΘ hΘ' _
      (fun x X ↦ by rw [adTensorialOneFormsEquivSection_apply_apply, add_sub_cancel_left,
        coe_adTensorialFormsEquivAdjointBundleForms]),
    CovariantDerivative.sobolevCovariantDerivativeAddCLM_zero,
    CovariantDerivative.sobolevCovariantDerivativeCLM_ofContMDiffSection]

/-- The slice at `a`: connections `c` near `a` are put in Coulomb gauge relative to `a` by small
gauge transformations. -/
private theorem exists_tendsto_sobolevGaugeExp_sub_mem_ker
    (hs : finrank ℝ (CoordinateSpace n) < 2 * s) (a : B.sobolevSpace s) :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
    ∃ ξ : B.sobolevSpace s → A.sobolevSpace (s + 1), Tendsto ξ (𝓝 a) (𝓝 0) ∧
      ∀ᶠ c in 𝓝 a,
        (covariantDerivative (F := AdjointModule IG G) Θ).sobolevFormalAdjointAddCLM A B B
        (oneFormAction I₀ IG P (AdjointModule IG G)) (sub_add_cancel s 1).le hs le_rfl
        (sub_one_lt s).le a ((covariantDerivative (F := AdjointModule IG G) Θ).sobolevGaugeExp A B
          (oneFormAction I₀ IG P (AdjointModule IG G)) hs (ξ c) c - a) = 0 := by
  have := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
  obtain ⟨N, hN⟩ := (isMetricCompatible_covariantDerivative (F := AdjointModule IG G)
    hΘ).exists_isTopCompl_ker_sobolevCovariantDerivativeAddCLM A B
      (oneFormAction I₀ IG P (AdjointModule IG G)) hs a
  obtain ⟨ξ, hξ₀, hξ, hslice, -⟩ := exists_contDiffAt_sobolevGaugeExp_sub_mem_ker A B hΘ hs a hN
  refine ⟨fun c ↦ (ξ c).val, ?_, hslice⟩
  have h := (continuous_subtypeVal.tendsto (ξ a)).comp hξ.continuousAt.tendsto
  rwa [hξ₀, Submodule.coe_zero] at h

/-- If `exp(ξ) · c` is in Coulomb gauge relative to `a`, then `exp(-ξ) · a` is so relative to
`c`. -/
private theorem sobolevFormalAdjointAddCLM_sobolevGaugeExp_neg_sub
    (hs : finrank ℝ (CoordinateSpace n) < 2 * s) {ξ : A.sobolevSpace (s + 1)}
    {a c : B.sobolevSpace s}
    (h :
      haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
      (covariantDerivative (F := AdjointModule IG G) Θ).sobolevFormalAdjointAddCLM A B B
        (oneFormAction I₀ IG P (AdjointModule IG G)) (sub_add_cancel s 1).le hs le_rfl
        (sub_one_lt s).le a ((covariantDerivative (F := AdjointModule IG G) Θ).sobolevGaugeExp A B
          (oneFormAction I₀ IG P (AdjointModule IG G)) hs ξ c - a) = 0) :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
    (covariantDerivative (F := AdjointModule IG G) Θ).sobolevFormalAdjointAddCLM A B B
        (oneFormAction I₀ IG P (AdjointModule IG G)) (sub_add_cancel s 1).le hs le_rfl
        (sub_one_lt s).le c ((covariantDerivative (F := AdjointModule IG G) Θ).sobolevGaugeExp A B
          (oneFormAction I₀ IG P (AdjointModule IG G)) hs (-ξ) a - c) = 0 := by
  have := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
  have key := (sobolevFormalAdjointAddCLM_sobolevGaugeExp_sub_eq_zero_iff A B hΘ hs ξ
    ((covariantDerivative (F := AdjointModule IG G) Θ).sobolevGaugeExp A B
      (oneFormAction I₀ IG P (AdjointModule IG G)) hs (-ξ) a) c).1
  rw [CovariantDerivative.sobolevGaugeExp_sobolevGaugeExp_neg] at key
  exact key ((sobolevFormalAdjointAddCLM_sub_eq_zero_comm A B hΘ hs a _).1 h)

private theorem exists_sobolevFormalAdjointAddCLM_sobolevGaugeExp_sub_eq_zero
    (hs : finrank ℝ (CoordinateSpace n) < 2 * s) (a : B.sobolevSpace s)
    {U : Set (A.sobolevSpace (s + 1))} (hU : U ∈ 𝓝 0) {V : Set (B.sobolevSpace s)} (hV : V ∈ 𝓝 a) :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
    ∃ ξ ∈ U, ∃ α, B.ofContMDiffSection s α ∈ V ∧
      (covariantDerivative (F := AdjointModule IG G) Θ).sobolevFormalAdjointAddCLM A B B
        (oneFormAction I₀ IG P (AdjointModule IG G)) (sub_add_cancel s 1).le hs le_rfl
        (sub_one_lt s).le (B.ofContMDiffSection s α)
        ((covariantDerivative (F := AdjointModule IG G) Θ).sobolevGaugeExp A B
          (oneFormAction I₀ IG P (AdjointModule IG G)) hs ξ a - B.ofContMDiffSection s α) = 0 := by
  obtain ⟨ξ, hξ, hslice⟩ := exists_tendsto_sobolevGaugeExp_sub_mem_ker hΘ A B hs a
  have hU' : ∀ᶠ c in 𝓝 a, -ξ c ∈ U := by
    refine hξ.neg.eventually_mem ?_
    rwa [neg_zero]
  obtain ⟨W, hW, hWo, haW⟩ := mem_nhds_iff.1 (hslice.and (hU'.and hV))
  obtain ⟨α, hα⟩ := (B.denseRange_ofContMDiffSection s).exists_mem_open hWo ⟨a, haW⟩
  obtain ⟨h₁, h₂, h₃⟩ := hW hα
  exact ⟨-ξ _, h₂, α, h₃, sobolevFormalAdjointAddCLM_sobolevGaugeExp_neg_sub hΘ A B hs h₁⟩

/-- Near every connection `Θ + a` of class `H^s` there is a smooth connection form `Θ + η₀` such
that a small infinitesimal gauge transformation `ξ` puts `Θ + a` in Coulomb gauge relative to
`Θ + η₀`. -/
theorem exists_sobolevFormalAdjointCLM_sobolevGaugeExp_sub_eq_zero
    (hs : finrank ℝ (CoordinateSpace n) < 2 * s) (a : B.sobolevSpace s)
    {U : Set (A.sobolevSpace (s + 1))} (hU : U ∈ 𝓝 0) {V : Set (B.sobolevSpace s)} (hV : V ∈ 𝓝 a) :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
    ∃ ξ ∈ U, ∃ η₀ : adTensorialForms G P I₀ IG 1,
      haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G)
        (hΘ.add_isAdTensorialForm (mem_adTensorialForms.1 η₀.property)) ⊤
      B.ofContMDiffSection s (adTensorialOneFormsEquivSection η₀) ∈ V ∧
      (covariantDerivative (F := AdjointModule IG G)
        (Θ + (η₀ : SmoothForm _ _ EG 1))).sobolevFormalAdjointCLM A B
          (CovariantDerivative.leviCivitaConnection I₀ M) (sub_add_cancel s 1).le
          ((covariantDerivative (F := AdjointModule IG G) Θ).sobolevGaugeExp A B
            (oneFormAction I₀ IG P (AdjointModule IG G)) hs ξ a -
              B.ofContMDiffSection s (adTensorialOneFormsEquivSection η₀)) = 0 := by
  obtain ⟨ξ, hξ, α, hα, h⟩ :=
    exists_sobolevFormalAdjointAddCLM_sobolevGaugeExp_sub_eq_zero hΘ A B hs a hU hV
  obtain ⟨η₀, rfl⟩ := adTensorialOneFormsEquivSection.surjective α
  rw [sobolevFormalAdjointAddCLM_ofContMDiffSection_eq_covariantDerivative hΘ A B hs] at h
  exact ⟨ξ, hξ, η₀, hα, h⟩

end Metric

/-! ### Smoothness up to gauge -/

variable [IG.Boundaryless]

omit [IsIsometricSMul G (AdjointModule IG G)] in
/-- A connection of class `H^s` with smooth curvature, in Coulomb gauge relative to a smooth one, is
smooth. -/
private theorem exists_ofContMDiffSection_eq_of_sobolevFormalAdjointCLM_eq_zero
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
    (hs : finrank ℝ (CoordinateSpace n) < 2 * s) (ht : t + 1 ≤ s)
    {ζ : adTensorialForms G P 𝓘(ℝ, CoordinateSpace n) IG 2} {a : B.sobolevSpace s}
    (ha : sobolevCurvature hβ hΘ B C hs ht a = C.ofContMDiffSection t
      (adTensorialFormsEquivAdjointBundleForms G P I₀ IG 2 ζ).toContMDiffSection)
    (η₀ : adTensorialForms G P 𝓘(ℝ, CoordinateSpace n) IG 1)
    (hη₀ :
      haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G)
        (hΘ.add_isAdTensorialForm (mem_adTensorialForms.1 η₀.property)) ⊤
      (covariantDerivative (F := AdjointModule IG G)
        (Θ + (η₀ : SmoothForm _ _ EG 1))).sobolevFormalAdjointCLM A B
          (CovariantDerivative.leviCivitaConnection I₀ M) (sub_add_cancel s 1).le
          (a - B.ofContMDiffSection s (adTensorialOneFormsEquivSection η₀)) = 0) :
    ∃ η : adTensorialForms G P I₀ IG 1,
      a = B.ofContMDiffSection s (adTensorialOneFormsEquivSection η) := by
  have hΘ' := hΘ.add_isAdTensorialForm (mem_adTensorialForms.1 η₀.property)
  have := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ' ⊤
  have hts : t ≤ s - 1 := by linarith
  have hadj := congrArg (A.inclusion hts) hη₀
  rw [CovariantDerivative.inclusion_sobolevFormalAdjointCLM, map_zero] at hadj
  have hcurv := (sobolevCurvature_sub_ofContMDiffSection hβ hΘ B C hs ht η₀ a).trans ha
  rw [sobolevCurvature_def] at hcurv
  obtain ⟨α, hα⟩ := CovariantDerivative.exists_ofContMDiffSection_eq_of_sobolevCurvature_eq _ A B C
    (CovariantDerivative.leviCivitaConnection I₀ M) hs ht hcurv
    (hadj.trans (LinearMap.map_zero _).symm)
  obtain ⟨η₁, rfl⟩ := adTensorialOneFormsEquivSection.surjective α
  refine ⟨η₁ + η₀, ?_⟩
  rw [LinearEquiv.map_add, LinearMap.map_add, hα, sub_add_cancel]

/-- **Sobolev connections with central curvature are gauge equivalent to smooth ones.** Let `P` be a
principal `G`-bundle over a compact manifold `M`, with an `Ad`-invariant inner product on the Lie
algebra of `G`, let `Θ` be a smooth connection form on `P` and `dim M < 2 s`. Let `Θ + a` be a
connection of class `H^s` whose curvature is a smooth tensorial two-form `ζ` with central values.
Then arbitrarily small `ξ ∈ H^(s + 1)(ad P)` transform `Θ + a` into a smooth connection form
`Θ + η`, of curvature `ζ`. -/
theorem exists_sobolevGaugeExp_eq_ofContMDiffSection
    (hs : finrank ℝ (CoordinateSpace n) < 2 * s) (ht : t + 1 ≤ s)
    {ζ : adTensorialForms G P 𝓘(ℝ, CoordinateSpace n) IG 2}
    (hζ : ∀ x v z,
      β ((ζ : SmoothForm (𝓘(ℝ, CoordinateSpace n).prod IG) (ManifoldTotalSpace G P) EG 2).val
        x v) z = 0) {a : B.sobolevSpace s}
    (ha : sobolevCurvature hβ hΘ B C hs ht a = C.ofContMDiffSection t
      (adTensorialFormsEquivAdjointBundleForms G P I₀ IG 2 ζ).toContMDiffSection)
    {U : Set (A.sobolevSpace (s + 1))} (hU : U ∈ 𝓝 0) :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
    ∃ ξ ∈ U, ∃ η : adTensorialForms G P I₀ IG 1,
      (covariantDerivative (F := AdjointModule IG G) Θ).sobolevGaugeExp A B
          (oneFormAction I₀ IG P (AdjointModule IG G)) hs ξ a =
        B.ofContMDiffSection s (adTensorialOneFormsEquivSection η) ∧
      gaugeCurvature β (Θ + (η : SmoothForm _ _ EG 1)) = ζ := by
  have := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
  refine of_forall_riemannianBundle (I := I₀) (M := M) fun {_ _} ↦ ?_
  obtain ⟨ξ, hξ, η₀, -, hη₀⟩ :=
    exists_sobolevFormalAdjointCLM_sobolevGaugeExp_sub_eq_zero hΘ A B hs a hU univ_mem
  have hcurv := (sobolevCurvature_sobolevGaugeExp_eq_iff hβ hΘ A B C hs ht hζ ξ a).2 ha
  obtain ⟨η, hη⟩ := exists_ofContMDiffSection_eq_of_sobolevFormalAdjointCLM_eq_zero hβ hΘ A B C hs
    ht hcurv η₀ hη₀
  rw [hη] at hcurv
  exact ⟨ξ, hξ, η, hη, (sobolevCurvature_ofContMDiffSection_eq_iff hβ hΘ B C hs ht η ζ).1 hcurv⟩

/-- **Weakly flat connections are gauge equivalent to smooth flat ones.** Let `P` be a principal
`G`-bundle over a compact manifold `M`, with an `Ad`-invariant inner product on the Lie algebra of
`G`, let `Θ` be a smooth connection form on `P` and `dim M < 2 s`. If the connection `Θ + a` of
class `H^s` is weakly flat, then arbitrarily small `ξ ∈ H^(s + 1)(ad P)` transform it into a smooth
flat connection form `Θ + η`. -/
theorem exists_sobolevGaugeExp_eq_ofContMDiffSection_of_sobolevCurvature_eq_zero
    (hs : finrank ℝ (CoordinateSpace n) < 2 * s) (ht : t + 1 ≤ s) {a : B.sobolevSpace s}
    (ha : sobolevCurvature hβ hΘ B C hs ht a = 0)
    {U : Set (A.sobolevSpace (s + 1))} (hU : U ∈ 𝓝 0) :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
    ∃ ξ ∈ U, ∃ η : adTensorialForms G P I₀ IG 1,
      (covariantDerivative (F := AdjointModule IG G) Θ).sobolevGaugeExp A B
          (oneFormAction I₀ IG P (AdjointModule IG G)) hs ξ a =
        B.ofContMDiffSection s (adTensorialOneFormsEquivSection η) ∧
      gaugeCurvature β (Θ + (η : SmoothForm _ _ EG 1)) = 0 := by
  refine exists_sobolevGaugeExp_eq_ofContMDiffSection hβ hΘ A B C hs ht (ζ := 0)
    (fun x v z ↦ by change β 0 z = 0; rw [map_zero, zero_apply]) (ha.trans ?_) hU
  rw [LinearEquiv.map_zero, zero_toContMDiffSection, LinearMap.map_zero]

/-- **Density of smooth connections among those with central curvature.** For a smooth tensorial
two-form `ζ` with central values, the connections of class `H^s`, `dim M < 2 s`, with curvature `ζ`
are the closure in `H^s` of the smooth ones. -/
theorem closure_ofContMDiffSection_gaugeCurvature_eq
    (hs : finrank ℝ (CoordinateSpace n) < 2 * s) (ht : t + 1 ≤ s)
    {ζ : adTensorialForms G P 𝓘(ℝ, CoordinateSpace n) IG 2}
    (hζ : ∀ x v z,
      β ((ζ : SmoothForm (𝓘(ℝ, CoordinateSpace n).prod IG) (ManifoldTotalSpace G P) EG 2).val
        x v) z = 0) :
    closure ((fun η ↦ B.ofContMDiffSection s (adTensorialOneFormsEquivSection η)) ''
        {η : adTensorialForms G P I₀ IG 1 |
          gaugeCurvature β (Θ + (η : SmoothForm _ _ EG 1)) = ζ}) =
      {a | sobolevCurvature hβ hΘ B C hs ht a = C.ofContMDiffSection t
        (adTensorialFormsEquivAdjointBundleForms G P I₀ IG 2 ζ).toContMDiffSection} := by
  have := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
  obtain ⟨_, ⟨A⟩⟩ := exists_squareChartPartition (I := I₀) (F := AdjointModule IG G →L[ℝ] ℝ)
    (V := fun x ↦ AdjointBundle IG G P x →L[ℝ] DensityBundle I₀ M x)
  refine (closure_minimal ?_ (isClosed_eq (continuous_sobolevCurvature hβ hΘ B C hs ht)
    continuous_const)).antisymm fun a ha ↦ mem_closure_iff_nhds.2 fun V hV ↦ ?_
  · rintro _ ⟨η, hη, rfl⟩
    exact (sobolevCurvature_ofContMDiffSection_eq_iff hβ hΘ B C hs ht η ζ).2 hη
  · -- The orbit map `ξ ↦ exp(ξ) · a` is continuous with value `a` at `0`.
    have hcont : Continuous fun ξ ↦ (covariantDerivative (F := AdjointModule IG G)
        Θ).sobolevGaugeExp A B (oneFormAction I₀ IG P (AdjointModule IG G)) hs ξ a :=
      (CovariantDerivative.contDiff_sobolevGaugeExp (n := 0) _ A B _ hs).continuous.comp
        (Continuous.prodMk_left a)
    obtain ⟨ξ, hξ, η, hη, hF⟩ := exists_sobolevGaugeExp_eq_ofContMDiffSection hβ hΘ A B C hs ht hζ
      ha (hcont.continuousAt.preimage_mem_nhds
        (by rwa [CovariantDerivative.sobolevGaugeExp_zero]))
    exact ⟨_, hξ, η, hF, hη.symm⟩

end TauCeti.AssociatedBundle
