/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Gauge.FormalAdjoint
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Sobolev.CoulombSlice
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge.Stabilizer
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Basic
import TauCeti.Geometry.Lie.Tangent.Bracket
import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne.WeakWhitney
import TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge.Stabilizer.LieAlgebra
import TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge.Compactness
import TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge.Logarithm
import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Gauge.Slice.Estimate
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.RoughLaplacian.Poincare

/-!
# The Coulomb slice meets gauge orbits in orbits of the stabilizer

Let `P → M` be a principal bundle with compact structure group over a compact Riemannian manifold,
with an `Ad`-invariant inner product on the Lie algebra, and let `Θ` be a connection form on `P`.
The one-forms `η` with values in the adjoint bundle and `d_Θ^* η = 0` form a slice through `Θ` for
the action of the gauge group on connections. This file shows that near `Θ` the slice meets each
orbit of the gauge group in a single orbit of the stabilizer of `Θ`: if `η` and `η'` are uniformly
small, are in Coulomb gauge relative to `Θ`, and `u • (Θ + η) = Θ + η'` for a gauge transformation
`u`, then `u` fixes `Θ`. The gauge transformation `u` is not assumed to be close to the identity.

The proof has a global and a local part. If the statement fails there are `ηᵢ → 0`, `ηᵢ' → 0` and
`uᵢ` not fixing `Θ` with `uᵢ • (Θ + ηᵢ) = Θ + ηᵢ'`. Since the action is proper, a subsequence of the
`uᵢ⁻¹` converges to some `w` fixing `Θ`, and `uᵢ⁻¹ w⁻¹` is the exponential of a small section `ζ` of
the adjoint bundle. If `ρ` is the parallel part of `ζ`, the difference of the transforms of `Θ + ηᵢ`
by `exp ζ` and `exp ρ` is coclosed and is `d_Θ ζ` up to a small error, so the Poincaré inequality
for `ζ - ρ` gives `d_Θ ζ = 0`. Hence `exp ζ`, and so `uᵢ`, fixes `Θ`.

## Main results

* `TauCeti.AssociatedBundle.smoothFormalAdjoint_gaugePullback_eq_zero_iff_of_mem_gaugeStabilizer`:
  the stabilizer of `Θ` acts on the slice.
* `TauCeti.AssociatedBundle.exists_forall_mem_gaugeStabilizer_of_smul_add_eq`: gauge
  transformations between small elements of the slice are in the stabilizer.

## References

* S. K. Donaldson and P. B. Kronheimer, *The Geometry of Four-Manifolds*, Oxford University Press,
  1990, §4.2.1 (slices for the action of the gauge group on connections).
* J. Huebschmann, *The singularities of Yang–Mills connections for bundles on a surface. I. The
  local model*, Math. Z. 220 (1995), 595–609, arXiv:dg-ga/9411006, §2.
-/

public section

noncomputable section

open Bundle Filter Function Manifold MeasureTheory TauCeti
open scoped ContDiff Manifold Topology
open TauCeti.Lie (AdjointModule)
open CovariantDerivative (leviCivitaConnection)

namespace TauCeti.AssociatedBundle

open PrincipalBundle PrincipalBundle.IsConnectionForm

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

section Stabilizer

variable {B G : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B] [T2Space B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG]
  [ContMDiffVectorBundle ∞ (AdjointModule IG G) (AdjointBundle IG G P) IB]
  [RiemannianBundle (fun x : B ↦ TangentSpace IB x)]
  [IsContMDiffRiemannianBundle IB ∞ EB (fun x : B ↦ TangentSpace IB x)]
  (covT : _root_.CovariantDerivative IB EB (TangentSpace IB : B → Type _))
  [covT.ContMDiffCovariantDerivative ∞]
  {Θ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1} (hΘ : IsConnectionForm Θ)

/-- **The stabilizer preserves the Coulomb condition**: if `Φ_u^* Θ = Θ`, then `d_Θ^* (Φ_u^* η) = 0`
if and only if `d_Θ^* η = 0`. -/
theorem smoothFormalAdjoint_gaugePullback_eq_zero_iff_of_mem_gaugeStabilizer
    {u : gaugeGroup G P IB IG} (hu : u ∈ gaugeStabilizer Θ) (η : adTensorialForms G P IB IG 1) :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
    (covariantDerivative (F := AdjointModule IG G) Θ).smoothFormalAdjoint covT
        (adTensorialOneFormsEquivSection (gaugePullback u η)) = 0 ↔
      (covariantDerivative (F := AdjointModule IG G) Θ).smoothFormalAdjoint covT
        (adTensorialOneFormsEquivSection η) = 0 := by
  have := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
  have h := smoothFormalAdjoint_gaugePullback_apply covT hΘ u η
  simp only [mem_gaugeStabilizer_iff.1 hu] at h
  simp only [ContMDiffSection.ext_iff, h, ContMDiffSection.coe_zero, Pi.zero_apply,
    EmbeddingLike.map_eq_zero_iff]

end Stabilizer

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  {EG : Type*} [NormedAddCommGroup EG] [InnerProductSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG} [IG.Boundaryless]
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  {P : M → Type*} [TopologicalSpace (TotalSpace G P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle G P] [∀ x, MulAction Gᵐᵒᵖ (P x)] [PrincipalBundle G P]
  [ContMDiffFiberBundle ∞ G P 𝓘(ℝ, CoordinateSpace n) IG]
  [IsIsometricSMul G (AdjointModule IG G)]
  [ContMDiffVectorBundle ∞ (AdjointModule IG G) (AdjointBundle IG G P) 𝓘(ℝ, CoordinateSpace n)]
  {Θ : SmoothForm (𝓘(ℝ, CoordinateSpace n).prod IG) (ManifoldTotalSpace G P) EG 1}
  (hΘ : IsConnectionForm Θ)

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty
  IsContMDiffRiemannianBundle.tangentOneOfInfty

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)

/-- An operator norm bound for the difference of two linear maps from a bound at every vector. -/
private theorem norm_sub_le_of_forall_norm_apply_le {T V : Type*} [NormedAddCommGroup T]
    [NormedSpace ℝ T] [NormedAddCommGroup V] [NormedSpace ℝ V] (α S : T →L[ℝ] V) {C k ε c : ℝ}
    (hC : 0 ≤ C) (hk : 0 ≤ k) (hc : 0 ≤ c) (hε : C * k ≤ ε)
    (h : ∀ w, ‖α w - S w‖ ≤ C * (c * (k * ‖w‖) + k * ‖S w‖)) : ‖α - S‖ ≤ ε * (c + ‖S‖) := by
  have hε₀ : 0 ≤ ε := (mul_nonneg hC hk).trans hε
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ (h w).trans ?_
  calc C * (c * (k * ‖w‖) + k * ‖S w‖)
      ≤ C * (c * (k * ‖w‖) + k * (‖S‖ * ‖w‖)) := by gcongr; exact S.le_opNorm w
    _ = C * k * ((c + ‖S‖) * ‖w‖) := by ring
    _ ≤ ε * ((c + ‖S‖) * ‖w‖) := by gcongr
    _ = ε * (c + ‖S‖) * ‖w‖ := by ring

omit [T2Space M] [CompactSpace M] [IsIsometricSMul G (AdjointModule IG G)]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [ContMDiffVectorBundle ∞ (AdjointModule IG G) (AdjointBundle IG G P) 𝓘(ℝ, CoordinateSpace n)] in
/-- For a parallel section `ρ`, the gauge function `exp ρ` fixes `Θ`. -/
private theorem mulInvariantExp_mem_gaugeStabilizer (ρ : adTensorialForms G P I₀ IG 0)
    (hρ : adCovariantDeriv (GroupLieAlgebra.bracketCLM_apply IG G) hΘ ρ = 0) :
    haveI : T2Space G := IG.t2Space_of_lieGroup ∞
    (⟨_, mulInvariantExp_mem_gaugeGroup (mem_adTensorialForms.1 ρ.property)⟩ :
      gaugeGroup G P I₀ IG) ∈ gaugeStabilizer Θ := by
  have : T2Space G := IG.t2Space_of_lieGroup ∞
  have h := (forall_mulInvariantExp_smul_mem_gaugeStabilizer_iff_mem_ker_adCovariantDeriv
    (GroupLieAlgebra.bracketCLM_apply IG G) hΘ ρ).2 hρ 1
  simp only [one_smul] at h
  exact h

omit [T2Space M] [CompactSpace M] [IsIsometricSMul G (AdjointModule IG G)]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [ContMDiffVectorBundle ∞ (AdjointModule IG G) (AdjointBundle IG G P) 𝓘(ℝ, CoordinateSpace n)] in
/-- For a parallel section `ρ`, the transform by `exp ρ` relative to `Θ` is linear. -/
private theorem expGaugeTransform_eq_gaugePullback (ρ : adTensorialForms G P I₀ IG 0)
    (hρ : adCovariantDeriv (GroupLieAlgebra.bracketCLM_apply IG G) hΘ ρ = 0)
    (η : adTensorialForms G P I₀ IG 1) :
    haveI : T2Space G := IG.t2Space_of_lieGroup ∞
    expGaugeTransform hΘ ρ η =
      gaugePullback ⟨_, mulInvariantExp_mem_gaugeGroup (mem_adTensorialForms.1 ρ.property)⟩ η := by
  have h := mem_gaugeStabilizer_iff.1 (mulInvariantExp_mem_gaugeStabilizer hΘ ρ hρ)
  refine Subtype.ext ?_
  rw [coe_expGaugeTransform, coe_gaugePullback, map_add, h, add_sub_cancel_left]

omit [CompactSpace M] [IsIsometricSMul G (AdjointModule IG G)] in
/-- For a parallel section `ρ`, the transform by `exp ρ` relative to `Θ` preserves the Coulomb
condition, because `exp ρ` fixes `Θ`. -/
private theorem smoothFormalAdjoint_expGaugeTransform_eq_zero (ρ : adTensorialForms G P I₀ IG 0)
    (hρ : adCovariantDeriv (GroupLieAlgebra.bracketCLM_apply IG G) hΘ ρ = 0)
    {η : adTensorialForms G P I₀ IG 1} :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
    (covariantDerivative (F := AdjointModule IG G) Θ).smoothFormalAdjoint
        (leviCivitaConnection I₀ M) (adTensorialOneFormsEquivSection η) = 0 →
      (covariantDerivative (F := AdjointModule IG G) Θ).smoothFormalAdjoint
        (leviCivitaConnection I₀ M)
        (adTensorialOneFormsEquivSection (expGaugeTransform hΘ ρ η)) = 0 := by
  rw [expGaugeTransform_eq_gaugePullback hΘ ρ hρ]
  exact (smoothFormalAdjoint_gaugePullback_eq_zero_iff_of_mem_gaugeStabilizer _ hΘ
    (mulInvariantExp_mem_gaugeStabilizer hΘ ρ hρ) η).2

omit [T2Space M] [CompactSpace M] [IG.Boundaryless] [IsIsometricSMul G (AdjointModule IG G)]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [ContMDiffVectorBundle ∞ (AdjointModule IG G) (AdjointBundle IG G P) 𝓘(ℝ, CoordinateSpace n)] in
/-- The equivalence between tensorial one-forms and sections commutes with subtraction. -/
-- `map_sub` is stated here at these types because its instances are slow to find at the uses.
private theorem adTensorialOneFormsEquivSection_sub (a b : adTensorialForms G P I₀ IG 1) :
    adTensorialOneFormsEquivSection (a - b) =
      adTensorialOneFormsEquivSection a - adTensorialOneFormsEquivSection b :=
  LinearMap.map_sub (adTensorialOneFormsEquivSection (G := G) (P := P) (IB := I₀)
    (IG := IG)).toLinearMap a b

omit [T2Space M] [CompactSpace M] [IsIsometricSMul G (AdjointModule IG G)]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [ContMDiffVectorBundle ∞ (AdjointModule IG G) (AdjointBundle IG G P) 𝓘(ℝ, CoordinateSpace n)] in
/-- The covariant derivative of the section of a tensorial zero-form `ξ` is the section of
`d_Θ ξ`. -/
private theorem covariantDerivative_adTensorialZeroFormsEquivSection_apply
    {β : EG →L[ℝ] EG →L[ℝ] EG} (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
    (ξ : adTensorialForms G P I₀ IG 0) (x : M) :
    covariantDerivative (F := AdjointModule IG G) Θ (adTensorialZeroFormsEquivSection ξ) x =
      adTensorialOneFormsEquivSection (adCovariantDeriv hβ hΘ ξ) x := by
  have := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
  rw [← smoothCovariantDerivative_adTensorialZeroFormsEquivSection hβ hΘ,
    CovariantDerivative.smoothCovariantDerivative_apply]

omit [T2Space M] [CompactSpace M] [IsIsometricSMul G (AdjointModule IG G)]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [ContMDiffVectorBundle ∞ (AdjointModule IG G) (AdjointBundle IG G P) 𝓘(ℝ, CoordinateSpace n)] in
/-- The parallel sections of the adjoint bundle are the sections killed by `d_Θ`. -/
private theorem covariantDerivative_adTensorialZeroFormsEquivSection_eq_zero_iff
    {β : EG →L[ℝ] EG →L[ℝ] EG} (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
    (ξ : adTensorialForms G P I₀ IG 0) :
    covariantDerivative (F := AdjointModule IG G) Θ (adTensorialZeroFormsEquivSection ξ) = 0 ↔
      adCovariantDeriv hβ hΘ ξ = 0 := by
  rw [← adTensorialOneFormsEquivSection.map_eq_zero_iff, ContMDiffSection.ext_iff, funext_iff]
  simp only [covariantDerivative_adTensorialZeroFormsEquivSection_apply hΘ hβ]
  rfl

/-- **Rigidity of small gauge transformations in the slice.** If `η` is a small one-form in Coulomb
gauge relative to `Θ` and the transform of `Θ + η` by `exp ζ`, for a small section `ζ`, is again in
Coulomb gauge relative to `Θ`, then `ζ` is parallel. -/
private theorem exists_forall_adCovariantDeriv_eq_zero :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
    ∃ r δ : ℝ, 0 < r ∧ 0 < δ ∧ ∀ (ζ : adTensorialForms G P I₀ IG 0)
      (η : adTensorialForms G P I₀ IG 1),
      (∀ x, ‖adTensorialZeroFormsEquivSection ζ x‖ < r) →
      (∀ x w, ‖adTensorialOneFormsEquivSection η x w‖ ≤ δ * ‖w‖) →
      (covariantDerivative (F := AdjointModule IG G) Θ).smoothFormalAdjoint
        (leviCivitaConnection I₀ M) (adTensorialOneFormsEquivSection η) = 0 →
      (covariantDerivative (F := AdjointModule IG G) Θ).smoothFormalAdjoint
        (leviCivitaConnection I₀ M)
        (adTensorialOneFormsEquivSection (expGaugeTransform hΘ ζ η)) = 0 →
      adCovariantDeriv (GroupLieAlgebra.bracketCLM_apply IG G) hΘ ζ = 0 := by
  have := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I₀) (n := ∞)
    (F := AdjointModule IG G) (V := fun x : M ↦ AdjointBundle IG G P x)
  have hcov := isMetricCompatible_covariantDerivative (F := AdjointModule IG G) hΘ
  let _ : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  have hβ := GroupLieAlgebra.bracketCLM_apply IG G
  obtain ⟨Q, C', hC', hQp, hQb, hQ⟩ := hcov.exists_linearMap_parallel_integral_norm_sub_sq_le
  obtain ⟨C, r, hC, hr, hest⟩ := exists_forall_norm_expGaugeTransform_sub_sub_le (P := P) hβ hΘ
  have hpar := covariantDerivative_adTensorialZeroFormsEquivSection_eq_zero_iff (P := P) hΘ hβ
  let ε : ℝ := 1 / ((n + 1) * (C' + 3))
  have hε : 0 < ε := by positivity
  refine ⟨min (r / (C' + 1)) (ε / (C + 1)), ε / (C + 1), by positivity, by positivity,
    fun ζ η hζ hη hcη hcζ ↦ (hpar ζ).1 ?_⟩
  let ρ : adTensorialForms G P I₀ IG 0 :=
    adTensorialZeroFormsEquivSection.symm (Q (adTensorialZeroFormsEquivSection ζ))
  have hρ : adTensorialZeroFormsEquivSection ρ = Q (adTensorialZeroFormsEquivSection ζ) :=
    LinearEquiv.apply_symm_apply _ _
  have hρp : adCovariantDeriv hβ hΘ ρ = 0 := (hpar ρ).1 (by rw [hρ]; exact hQp _)
  have hζr x : ‖adTensorialZeroFormsEquivSection ζ x‖ < r := (hζ x).trans_le <|
    (min_le_left _ _).trans (div_le_self hr.le (by linarith))
  have hρr x : ‖adTensorialZeroFormsEquivSection ρ x‖ < r := by
    rw [hρ]
    refine (hQb _ _ (fun y ↦ ((hζ y).trans_le (min_le_left _ _)).le) x).trans_lt ?_
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  have hcρ := smoothFormalAdjoint_expGaugeTransform_eq_zero hΘ ρ hρp hcη
  refine hcov.apply_eq_zero_of_forall_norm_sub_le (ρ := Q (adTensorialZeroFormsEquivSection ζ))
    (α := adTensorialOneFormsEquivSection (expGaugeTransform hΘ ζ η - expGaugeTransform hΘ ρ η))
    (hQ _) ?_ hε.le ?_ fun x ↦ ?_
  · rw [adTensorialOneFormsEquivSection_sub, LinearMap.map_sub, hcζ, hcρ]
    exact sub_self _
  · rw [show n * ε * (C' + 3) = n / (n + 1) by simp only [ε]; field_simp,
      div_lt_iff₀ (by positivity)]
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  rw [covariantDerivative_adTensorialZeroFormsEquivSection_apply hΘ hβ]
  refine norm_sub_le_of_forall_norm_apply_le _ _ hC (k := ε / (C + 1)) (by positivity)
    (by positivity) (by rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith) fun w ↦ ?_
  have h := hest ζ ρ η x w hρp (hζr x) (hρr x)
  rw [adTensorialOneFormsEquivSection_sub (_ - _), show adTensorialZeroFormsEquivSection (ζ - ρ) =
      adTensorialZeroFormsEquivSection ζ - Q (adTensorialZeroFormsEquivSection ζ) by
    rw [← hρ]
    exact LinearMap.map_sub (adTensorialZeroFormsEquivSection (G := G) (P := P) (IB := I₀)
      (IG := IG)).toLinearMap ζ ρ] at h
  refine h.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hC)
  · exact mul_le_mul_of_nonneg_left (hη x w) (by positivity)
  · exact mul_le_mul_of_nonneg_right ((hζ x).le.trans (min_le_right _ _)) (by positivity)

omit [T2Space M] [CompactSpace M] [IG.Boundaryless]
  [ContMDiffVectorBundle ∞ (AdjointModule IG G) (AdjointBundle IG G P) 𝓘(ℝ, CoordinateSpace n)] in
/-- One-forms `η i` with values in the adjoint bundle which tend to zero uniformly, tend to zero
locally uniformly on the tangent bundle of the total space, so the connection forms `Θ + η i`
converge to `Θ` there. -/
private theorem tendsto_add_apply_of_forall_norm_le {η : ℕ → adTensorialForms G P I₀ IG 1}
    {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    (hη : ∀ i x w, ‖adTensorialOneFormsEquivSection (η i) x w‖ ≤ δ i * ‖w‖)
    (v : TangentBundle (𝓘(ℝ, CoordinateSpace n).prod IG) (ManifoldTotalSpace G P)) :
    Tendsto (fun p : ℕ × TangentBundle (𝓘(ℝ, CoordinateSpace n).prod IG)
      (ManifoldTotalSpace G P) ↦ (Θ + (η p.1).val).val p.2.proj ![p.2.snd])
        (atTop ×ˢ 𝓝 v) (𝓝 (Θ.val v.proj ![v.snd])) := by
  let t : TangentBundle (𝓘(ℝ, CoordinateSpace n).prod IG) (ManifoldTotalSpace G P) →
      TangentBundle I₀ M :=
    tangentMap (𝓘(ℝ, CoordinateSpace n).prod IG) I₀ (ManifoldTotalSpace.proj G P)
  have ht : Continuous t := (ManifoldTotalSpace.contMDiff_proj ∞ G P I₀ IG).continuous_tangentMap
    (by simp)
  have hn : Continuous fun q ↦ ‖(t q).snd‖ := by
    simp only [norm_eq_sqrt_real_inner]
    exact (ht.inner_bundle ht).sqrt
  have h₀ : Tendsto (fun p : ℕ × TangentBundle (𝓘(ℝ, CoordinateSpace n).prod IG)
      (ManifoldTotalSpace G P) ↦ (η p.1).val.val p.2.proj ![p.2.snd]) (atTop ×ˢ 𝓝 v) (𝓝 0) := by
    refine squeeze_zero_norm (a := fun p ↦ δ p.1 * ‖(t p.2).snd‖) (fun p ↦ ?_) ?_
    · exact (norm_adTensorialOneFormsEquivSection_proj_apply_mfderiv (η p.1) p.2.proj
        p.2.snd).symm.trans_le (hη p.1 _ _)
    · simpa using (hδ.comp tendsto_fst).mul ((hn.tendsto v).comp tendsto_snd)
  have h₁ := (Θ.tangentBundleMap.contMDiff.continuous.tendsto v).comp
    (tendsto_snd (f := (atTop : Filter ℕ)))
  simpa [SmoothForm.tangentBundleMap_apply, comp_def] using h₁.add h₀

/-- **The Coulomb slice meets gauge orbits in orbits of the stabilizer.** Let `Θ` be a connection
form on a principal bundle with compact structure group over a compact Riemannian manifold, with an
`Ad`-invariant inner product on the Lie algebra. There is `δ > 0` such that every gauge
transformation `u` with `u • (Θ + η) = Θ + η'`, for smooth one-forms `η` and `η'` with `|η| ≤ δ`,
`|η'| ≤ δ` and `d_Θ^* η = d_Θ^* η' = 0`, lies in the stabilizer of `Θ`. -/
theorem exists_forall_mem_gaugeStabilizer_of_smul_add_eq [CompactSpace G] :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
    ∃ δ : ℝ, 0 < δ ∧ ∀ η η' : adTensorialForms G P I₀ IG 1,
      (∀ x w, ‖adTensorialOneFormsEquivSection η x w‖ ≤ δ * ‖w‖) →
      (∀ x w, ‖adTensorialOneFormsEquivSection η' x w‖ ≤ δ * ‖w‖) →
      (covariantDerivative (F := AdjointModule IG G) Θ).smoothFormalAdjoint
        (leviCivitaConnection I₀ M) (adTensorialOneFormsEquivSection η) = 0 →
      (covariantDerivative (F := AdjointModule IG G) Θ).smoothFormalAdjoint
        (leviCivitaConnection I₀ M) (adTensorialOneFormsEquivSection η') = 0 →
      ∀ u : gaugeGroup G P I₀ IG, u • (Θ + η.val) = Θ + η'.val → u ∈ gaugeStabilizer Θ := by
  have := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
  have : T2Space G := IG.t2Space_of_lieGroup ∞
  have : CompactSpace (ManifoldTotalSpace G P) :=
    (ManifoldTotalSpace.homeomorph G P).compactSpace
  obtain ⟨r, δ, hr, hδ, hrig⟩ := exists_forall_adCovariantDeriv_eq_zero (P := P) hΘ
  obtain ⟨W, hWo, hW1, hWc, hW⟩ := exists_isOpen_forall_exists_eq_mulInvariantExp G P I₀ IG hr
  by_contra! hcon
  choose η η' hη hη' hcη hcη' u hu huΘ using fun i : ℕ ↦ hcon (1 / ((i : ℝ) + 1)) (by positivity)
  have hlim₀ := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  -- A subsequence of the inverses `(u i)⁻¹` converges to a gauge transformation `w` fixing `Θ`.
  obtain ⟨φ, w, hφ, hw, hlim⟩ := hΘ.exists_strictMono_tendsto_gaugeGroup (A' := Θ)
    (a := fun i ↦ Θ + (η i).val) (a' := fun i ↦ Θ + (η' i).val)
    (fun i ↦ hΘ.add_isAdTensorialForm (mem_adTensorialForms.1 (η i).property))
    (tendsto_add_apply_of_forall_norm_le hlim₀ hη) (tendsto_add_apply_of_forall_norm_le hlim₀ hη')
    (u := fun i ↦ ((u i)⁻¹ : gaugeGroup G P I₀ IG)) (fun i ↦ (u i)⁻¹.property)
    fun i ↦ (gaugeGroup_smul_def (u i) _).symm.trans (hu i)
  have hwΘ : w ∈ gaugeStabilizer Θ := mem_gaugeStabilizer_iff.2 hw
  have hWev := eventually_forall_mul_inv_mem_of_tendsto (u := fun i ↦ (u (φ i))⁻¹) hlim
    (hWo.mem_nhds hW1) hWc
  have hδev := (hlim₀.comp hφ.tendsto_atTop).eventually (ge_mem_nhds hδ)
  obtain ⟨i, hWi, hδi⟩ := (hWev.and hδev).exists
  -- So `(u i)⁻¹ w⁻¹` is the exponential of a small section `ζ`.
  obtain ⟨ζ, hζ, hζu⟩ := hW _ ((u (φ i))⁻¹ * w⁻¹).property hWi
  have hz : (⟨_, mulInvariantExp_mem_gaugeGroup (mem_adTensorialForms.1 ζ.property)⟩ :
      gaugeGroup G P I₀ IG) = (u (φ i))⁻¹ * w⁻¹ := Subtype.ext hζu.symm
  have hwΘ' : w • Θ = Θ := by
    rwa [← MulAction.mem_stabilizer_iff, stabilizer_eq_gaugeStabilizer]
  -- The transform by `exp ζ` differs from `η' (φ i)` by an element of the stabilizer.
  have hT : expGaugeTransform hΘ ζ (η (φ i)) = gaugePullback w⁻¹ (η' (φ i)) := by
    refine Subtype.ext (add_left_cancel (a := Θ) ?_)
    rw [add_coe_expGaugeTransform_eq_inv_smul, hz, mul_inv_rev, inv_inv, inv_inv, mul_smul, hu,
      smul_add, hwΘ', coe_gaugePullback, ← gaugeGroup_smul_def]
  have hd := hrig ζ (η (φ i)) (fun x ↦ ?_)
    (fun x v ↦ (hη _ x v).trans (mul_le_mul_of_nonneg_right hδi (norm_nonneg v))) (hcη _) (by
      rw [hT]
      exact (smoothFormalAdjoint_gaugePullback_eq_zero_iff_of_mem_gaugeStabilizer _ hΘ
        (inv_mem hwΘ) _).2 (hcη' _))
  · have h := mulInvariantExp_mem_gaugeStabilizer hΘ ζ hd
    rw [hz] at h
    exact huΘ (φ i) (inv_mem_iff.1 ((Subgroup.mul_mem_cancel_right _ (inv_mem hwΘ)).1 h))
  · obtain ⟨p⟩ := nonempty_fiber_of_nonempty G P x
    rw [adTensorialZeroFormsEquivSection_apply_eq_mk ζ p, norm_mk]
    exact hζ _

end TauCeti.AssociatedBundle
