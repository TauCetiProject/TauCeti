/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Metric
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Smooth
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.InfinitesimalAction
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.Metric
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CovariantDerivative.SobolevCoefficient

/-!
# The linear Coulomb slice at a principal connection of Sobolev class

Let `M` be a compact Riemannian manifold modelled on `ℝⁿ`, `P → M` a principal `G`-bundle and `F` a
representation of `G` by linear isometries of an inner product space. Connections of class `H^s` on
`P`, `n < 2 s`, are the `Θ + a` for a smooth connection form `Θ` and `a ∈ H^s(T*M ⊗ ad P)`. The
covariant derivative on `P ×_G F` induced by `Θ + a` is

`d_{Θ + a} u = d_Θ u + a · u`,

where `a · u` is the infinitesimal action of the adjoint bundle on `P ×_G F`
(`TauCeti.AssociatedBundle.oneFormAction`). For smooth `a` this is the covariant derivative induced
by the connection form with difference `a` from `Θ`
(`AssociatedBundle.sobolevCovariantDerivativeAddCLM_ofContMDiffSection_eq_covariantDerivative`). By
`CovariantDerivative.IsMetricCompatible.isTopCompl_range_ker_sobolevCovariantDerivativeAddCLM`,

`H^s(T*M ⊗ P ×_G F) = d_{Θ + a} H^(s + 1)(P ×_G F) ⊕ ker d_{Θ + a}*`

as a topological direct sum
(`TauCeti.AssociatedBundle.isTopCompl_range_ker_sobolevCovariantDerivativeAddCLM`).
For the adjoint representation, on the Lie algebra of `G` with an `Ad`-invariant inner product, the
sections `ξ` of `H^(s + 1)(ad P)` are the infinitesimal gauge transformations, the range of
`d_{Θ + a}` is the tangent space to the gauge orbit of `Θ + a`, and `Θ + a + ker d_{Θ + a}*` is the
affine Coulomb slice at `Θ + a`.

## Main results

* `AssociatedBundle.sobolevCovariantDerivativeAddCLM_ofContMDiffSection_eq_covariantDerivative`:
  for a smooth coefficient the operator is the covariant derivative induced by a smooth connection
  form.
* `AssociatedBundle.sobolevCovariantDerivativeAddCLM_eq_sobolevCovariantDerivativeCLM`: so it is
  that covariant derivative on all sections of Sobolev class.
* `TauCeti.AssociatedBundle.isTopCompl_range_ker_sobolevCovariantDerivativeAddCLM`: the splitting
  at a connection of class `H^s`.
* `AssociatedBundle.sobolevFormalAdjointAddCLM_ofContMDiffSection_eq_covariantDerivative`: for a
  smooth coefficient the formal adjoint is that of the covariant derivative induced by a smooth
  connection form.

## References

* J. Huebschmann, *The singularities of Yang–Mills connections for bundles on a surface. I. The
  local model*, Math. Z. 220 (1995), 595–609, §2 (the slice `A + ker d_A*` and the splitting
  `Ω¹(Σ, ad P) = im d_A ⊕ ker d_A*`).
* S. K. Donaldson and P. B. Kronheimer, *The Geometry of Four-Manifolds*, Oxford University Press,
  1990, §4.2 (Coulomb slices for the action of the gauge group on Sobolev spaces of connections).
-/

public section

noncomputable section

open Bundle MeasureTheory Module TauCeti
open scoped Manifold ContDiff

namespace TauCeti.AssociatedBundle

open Lie

/-- The operator norm on bilinear maps `F × E → F`, the instance that is found by unification.
Instance search does not reach it inside the space of trilinear maps below. -/
local instance instNormedAddCommGroupBilinearCLM {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] :
    NormedAddCommGroup (F →L[ℝ] E →L[ℝ] F) :=
  ContinuousLinearMap.toNormedAddCommGroup

/-- The companion of `TauCeti.AssociatedBundle.instNormedAddCommGroupBilinearCLM` for scalar
multiplication. -/
local instance instNormedSpaceBilinearCLM {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] :
    NormedSpace ℝ (F →L[ℝ] E →L[ℝ] F) :=
  ContinuousLinearMap.toNormedSpace

section SmoothCoefficient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  {P : M → Type*} [TopologicalSpace (TotalSpace G P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle G P] [∀ x, MulAction Gᵐᵒᵖ (P x)] [PrincipalBundle G P]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [DistribMulAction G F] [SMulCommClass G ℝ F] [ContinuousSMul G F]
  [ContMDiffSMul IG 𝓘(ℝ, F) 1 G F]

variable {ι κ η : Type*} [Fintype ι] [Fintype κ] [Fintype η] [T2Space M] [CompactSpace M]
  [ContMDiffFiberBundle ∞ G P 𝓘(ℝ, E) IG]
  [ContMDiffSMul IG 𝓘(ℝ, F) ∞ G F]
  [ContMDiffVectorBundle ∞ F (AssociatedBundle G P F) 𝓘(ℝ, E)]
  [ContMDiffVectorBundle ∞ (AdjointModule IG G) (AdjointBundle IG G P) 𝓘(ℝ, E)]
  {Θ : SmoothForm (𝓘(ℝ, E).prod IG) (ManifoldTotalSpace G P) EG 1}
  (A : SquareChartPartition ι 𝓘(ℝ, E) (F →L[ℝ] ℝ)
    (fun x ↦ AssociatedBundle G P F x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x))
  (B : SquareChartPartition κ 𝓘(ℝ, E) ((E →L[ℝ] F) →L[ℝ] ℝ)
    (fun x : M ↦ (TangentSpace 𝓘(ℝ, E) x →L[ℝ] AssociatedBundle G P F x) →L[ℝ]
      DensityBundle 𝓘(ℝ, E) M x))
  (C : SquareChartPartition η 𝓘(ℝ, E)
    ((E →L[ℝ] AdjointModule IG G) →L[ℝ] ℝ)
    (fun x : M ↦ (TangentSpace 𝓘(ℝ, E) x →L[ℝ] AdjointBundle IG G P x) →L[ℝ]
      DensityBundle 𝓘(ℝ, E) M x)) {s : ℝ}

/-- **Smooth coefficients.** Let `Θ` and `Θ'` be connection forms on `P` and `a` the smooth one-form
with values in `ad P` given by the tensorial form `Θ' - Θ`. On smooth sections, the operator
`d_Θ + a · ` is the covariant derivative induced by `Θ'`, for every finite-dimensional smooth
representation `F` of `G` and all Sobolev orders. -/
theorem sobolevCovariantDerivativeAddCLM_ofContMDiffSection_eq_covariantDerivative
    (hΘ : PrincipalBundle.IsConnectionForm Θ)
    {Θ' : SmoothForm (𝓘(ℝ, E).prod IG) (ManifoldTotalSpace G P) EG 1}
    (hΘ' : PrincipalBundle.IsConnectionForm Θ')
    (a : Cₛ^∞⟮𝓘(ℝ, E); E →L[ℝ] AdjointModule IG G,
      fun x : M ↦ TangentSpace 𝓘(ℝ, E) x →L[ℝ] AdjointBundle IG G P x⟯)
    (ha : ∀ x X, a x X = PrincipalBundle.adjointBundleForm 𝓘(ℝ, E) (Θ' - Θ) x ![X])
    {r t : ℝ} (h : t + 1 ≤ r) (hs : finrank ℝ E < 2 * s) (hsr : s ≤ r) (hts : t ≤ s)
    (σ : Cₛ^∞⟮𝓘(ℝ, E); F, AssociatedBundle G P F⟯) :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := F) hΘ ⊤
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := F) hΘ' ⊤
    (covariantDerivative (F := F) Θ).sobolevCovariantDerivativeAddCLM A B C
        (oneFormAction 𝓘(ℝ, E) IG P F) h hs hsr hts (C.ofContMDiffSection s a)
        (A.ofContMDiffSection r σ) =
      B.ofContMDiffSection t ((covariantDerivative (F := F) Θ').smoothCovariantDerivative σ) := by
  have := contMDiffCovariantDerivative_covariantDerivative (F := F) hΘ ⊤
  have := contMDiffCovariantDerivative_covariantDerivative (F := F) hΘ' ⊤
  rw [CovariantDerivative.sobolevCovariantDerivativeAddCLM_ofContMDiffSection]
  congr 1
  ext x X
  simp [ha, covariantDerivative_apply_eq_add_infinitesimalAction hΘ hΘ' σ.mdifferentiableAt]

/-- **Smooth coefficients, on all sections of class `H^r`.** Let `Θ` and `Θ'` be connection forms on
`P` and `a` the smooth one-form with values in `ad P` given by the tensorial form `Θ' - Θ`. Then the
operator `d_Θ + a · ` from `H^r` to `H^t` is the covariant derivative induced by `Θ'`. -/
theorem sobolevCovariantDerivativeAddCLM_eq_sobolevCovariantDerivativeCLM
    (hΘ : PrincipalBundle.IsConnectionForm Θ)
    {Θ' : SmoothForm (𝓘(ℝ, E).prod IG) (ManifoldTotalSpace G P) EG 1}
    (hΘ' : PrincipalBundle.IsConnectionForm Θ')
    (a : Cₛ^∞⟮𝓘(ℝ, E); E →L[ℝ] AdjointModule IG G,
      fun x : M ↦ TangentSpace 𝓘(ℝ, E) x →L[ℝ] AdjointBundle IG G P x⟯)
    (ha : ∀ x X, a x X = PrincipalBundle.adjointBundleForm 𝓘(ℝ, E) (Θ' - Θ) x ![X])
    {r t : ℝ} (h : t + 1 ≤ r) (hs : finrank ℝ E < 2 * s) (hsr : s ≤ r) (hts : t ≤ s) :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := F) hΘ ⊤
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := F) hΘ' ⊤
    (covariantDerivative (F := F) Θ).sobolevCovariantDerivativeAddCLM A B C
        (oneFormAction 𝓘(ℝ, E) IG P F) h hs hsr hts (C.ofContMDiffSection s a) =
      (covariantDerivative (F := F) Θ').sobolevCovariantDerivativeCLM A B h := by
  have := contMDiffCovariantDerivative_covariantDerivative (F := F) hΘ ⊤
  have := contMDiffCovariantDerivative_covariantDerivative (F := F) hΘ' ⊤
  refine ContinuousLinearMap.ext (congrFun ((A.denseRange_ofContMDiffSection r).equalizer
    (ContinuousLinearMap.continuous _) (ContinuousLinearMap.continuous _) (funext fun σ ↦ ?_)))
  rw [Function.comp_apply, Function.comp_apply,
    sobolevCovariantDerivativeAddCLM_ofContMDiffSection_eq_covariantDerivative A B C hΘ hΘ' a ha,
    CovariantDerivative.sobolevCovariantDerivativeCLM_ofContMDiffSection]

end SmoothCoefficient

section Splitting

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  {P : M → Type*} [TopologicalSpace (TotalSpace G P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle G P] [∀ x, MulAction Gᵐᵒᵖ (P x)] [PrincipalBundle G P]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [DistribMulAction G F] [SMulCommClass G ℝ F] [ContinuousSMul G F]
  [ContMDiffSMul IG 𝓘(ℝ, F) 1 G F]

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)

variable {ι κ η : Type*} [Fintype ι] [Fintype κ] [Fintype η] [T2Space M] [CompactSpace M]
  [ContMDiffFiberBundle ∞ G P 𝓘(ℝ, CoordinateSpace n) IG]
  [IsIsometricSMul G F] [ContMDiffSMul IG 𝓘(ℝ, F) ∞ G F]
  [ContMDiffVectorBundle ∞ F (AssociatedBundle G P F) 𝓘(ℝ, CoordinateSpace n)]
  [ContMDiffVectorBundle ∞ (AdjointModule IG G) (AdjointBundle IG G P) 𝓘(ℝ, CoordinateSpace n)]
  {Θ : SmoothForm (𝓘(ℝ, CoordinateSpace n).prod IG) (ManifoldTotalSpace G P) EG 1}
  (A : SquareChartPartition ι 𝓘(ℝ, CoordinateSpace n) (F →L[ℝ] ℝ)
    (fun x ↦ AssociatedBundle G P F x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  (B : SquareChartPartition κ 𝓘(ℝ, CoordinateSpace n) ((CoordinateSpace n →L[ℝ] F) →L[ℝ] ℝ)
    (fun x : M ↦ (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] AssociatedBundle G P F x) →L[ℝ]
      DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  (C : SquareChartPartition η 𝓘(ℝ, CoordinateSpace n)
    ((CoordinateSpace n →L[ℝ] AdjointModule IG G) →L[ℝ] ℝ)
    (fun x : M ↦ (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] AdjointBundle IG G P x) →L[ℝ]
      DensityBundle 𝓘(ℝ, CoordinateSpace n) M x)) {s : ℝ}

variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]

/-- **The linear Coulomb slice at a principal connection of class `H^s`.** Let `Θ` be a smooth
connection form on a principal `G`-bundle `P` over a compact Riemannian manifold `M`, `F` a
representation of `G` by isometries and `a ∈ H^s(T*M ⊗ ad P)`, with `dim M < 2 s`. For the covariant
derivative `d_{Θ + a} = d_Θ + a ·` induced on `P ×_G F`,
`H^s(T*M ⊗ P ×_G F) = d_{Θ + a} H^(s + 1)(P ×_G F) ⊕ ker d_{Θ + a}*` as a topological direct sum.
For the adjoint representation, `TauCeti.Lie.AdjointModule`, with an `Ad`-invariant inner product,
this splits the `ad P`-valued one-forms of class `H^s` into the variations of `Θ + a` under the
infinitesimal gauge transformations `ξ ∈ H^(s + 1)(ad P)` and the direction of the Coulomb slice
`Θ + a + ker d_{Θ + a}*`. The smooth vector bundle structures are supplied by
`TauCeti.AssociatedBundle.contMDiffVectorBundle`. -/
theorem isTopCompl_range_ker_sobolevCovariantDerivativeAddCLM
    (hΘ : PrincipalBundle.IsConnectionForm Θ) (hs : finrank ℝ (CoordinateSpace n) < 2 * s)
    (a : C.sobolevSpace s) :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := F) hΘ ⊤
    ((covariantDerivative (F := F) Θ).sobolevCovariantDerivativeAddCLM A B C
        (oneFormAction I₀ IG P F) (le_refl (s + 1)) hs (lt_add_one s).le le_rfl a).range.IsTopCompl
      ((covariantDerivative (F := F) Θ).sobolevFormalAdjointAddCLM A B C (oneFormAction I₀ IG P F)
        (sub_add_cancel s 1).le hs le_rfl (sub_one_lt s).le a).ker := by
  have := contMDiffCovariantDerivative_covariantDerivative (F := F) hΘ ⊤
  exact (isMetricCompatible_covariantDerivative
    hΘ).isTopCompl_range_ker_sobolevCovariantDerivativeAddCLM A B C _ hs a

local instance instIsContMDiffRiemannianBundleOneTangentSpaceAssociatedSobolevCoefficient :
    IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) 1 (CoordinateSpace n)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) :=
  IsContMDiffRiemannianBundle.of_le (n := ∞) (by exact_mod_cast le_top)

/-- **Smooth coefficients for `d*`.** Let `Θ` and `Θ'` be connection forms on `P` and `a` the smooth
one-form with values in `ad P` given by the tensorial form `Θ' - Θ`. The operator `d_{Θ + a}*` on
one-forms of class `H^s` with values in `P ×_G F`, obtained from `Θ` and the coefficient `a`, is the
formal adjoint of the covariant derivative induced by the smooth connection form `Θ'`. -/
theorem sobolevFormalAdjointAddCLM_ofContMDiffSection_eq_covariantDerivative
    (hΘ : PrincipalBundle.IsConnectionForm Θ)
    {Θ' : SmoothForm (𝓘(ℝ, CoordinateSpace n).prod IG) (ManifoldTotalSpace G P) EG 1}
    (hΘ' : PrincipalBundle.IsConnectionForm Θ') (hs : finrank ℝ (CoordinateSpace n) < 2 * s)
    (a : Cₛ^∞⟮I₀; CoordinateSpace n →L[ℝ] AdjointModule IG G,
      fun x : M ↦ TangentSpace I₀ x →L[ℝ] AdjointBundle IG G P x⟯)
    (ha : ∀ x X, a x X = PrincipalBundle.adjointBundleForm I₀ (Θ' - Θ) x ![X]) :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := F) hΘ ⊤
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := F) hΘ' ⊤
    (covariantDerivative (F := F) Θ).sobolevFormalAdjointAddCLM A B C (oneFormAction I₀ IG P F)
        (sub_add_cancel s 1).le hs le_rfl (sub_one_lt s).le (C.ofContMDiffSection s a) =
      (covariantDerivative (F := F) Θ').sobolevFormalAdjointCLM A B
        (CovariantDerivative.leviCivitaConnection I₀ M) (sub_add_cancel s 1).le := by
  have := contMDiffCovariantDerivative_covariantDerivative (F := F) hΘ ⊤
  have := contMDiffCovariantDerivative_covariantDerivative (F := F) hΘ' ⊤
  let : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  have h₂ : 0 ≤ s + s := by
    have : (0 : ℝ) ≤ finrank ℝ (CoordinateSpace n) := Nat.cast_nonneg _
    linarith
  have h₁ : 0 ≤ s - 1 + (s + 1) := by linarith
  rw [← CovariantDerivative.sobolevFormalAdjointAddCLM_zero _ A B C (oneFormAction I₀ IG P F)
    (sub_add_cancel s 1).le hs le_rfl (sub_one_lt s).le]
  refine ContinuousLinearMap.ext fun b ↦ sub_eq_zero.1 <|
    A.eq_zero_of_forall_sobolevMetricPairing_eq_zero A
      (ContMDiffRiemannianMetric.ofInnerProductSpace I₀ ∞ F (AssociatedBundle G P F)) h₁
        fun σ ↦ ?_
  rw [map_sub, sub_apply, sub_eq_zero]
  refine ((isMetricCompatible_covariantDerivative (F := F)
    hΘ).sobolevMetricPairing_sobolevFormalAdjointAddCLM A B C _ hs _ (le_refl (s + 1))
      (lt_add_one s).le le_rfl _ le_rfl (sub_one_lt s).le h₁ h₂ b _).trans <| Eq.trans ?_
    ((isMetricCompatible_covariantDerivative (F := F)
      hΘ').sobolevMetricPairing_sobolevFormalAdjointAddCLM A B C _ hs _ (le_refl (s + 1))
        (lt_add_one s).le le_rfl _ le_rfl (sub_one_lt s).le h₁ h₂ b _).symm
  congr 1
  rw [sobolevCovariantDerivativeAddCLM_ofContMDiffSection_eq_covariantDerivative A B C hΘ hΘ' a ha,
    CovariantDerivative.sobolevCovariantDerivativeAddCLM_zero,
    CovariantDerivative.sobolevCovariantDerivativeCLM_ofContMDiffSection]

end Splitting

end TauCeti.AssociatedBundle
