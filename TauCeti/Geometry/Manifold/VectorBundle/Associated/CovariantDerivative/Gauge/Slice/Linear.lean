/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.DeformationComplex.Stabilizer
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.AdjointSection
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Gauge.FormalAdjoint
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Harmonic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Basic
import TauCeti.Algebra.Order.Field.Basic
import TauCeti.Geometry.Lie.Tangent.Bracket
import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Bracket
import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Gauge.Slice.Injectivity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.FormalAdjoint.Parallel
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.RoughLaplacian.Hodge
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.RoughLaplacian.TwoConnections

/-!
# The linearized Coulomb slice at a nearby connection

Let `P → M` be a principal `G`-bundle over a closed Riemannian manifold, with an `Ad`-invariant
inner product on the Lie algebra, and let `Θ` be a connection form on `P` with central curvature,
for instance a flat one. In Coulomb gauge relative to `Θ`, the connections with the curvature of `Θ`
are the `Θ + η` with `d_Θ^* η = 0` and `F_{Θ + η} = F_Θ`. The linearization of these equations at a
solution `η` has as solutions the one-forms `a` with

`d_Θ^* a = 0`,  `d_{Θ + η} a = 0`,

which form the linearized slice `W_η`. This file compares `W_η` with the first cohomology
`H¹_{Θ + η}(M; ad P) = ker d_{Θ + η} / im d_{Θ + η}`, the first-order deformations of `Θ + η` modulo
infinitesimal gauge transformations. At `η = 0` this is Hodge theory: `W_0` is the space of harmonic
one-forms, and it is isomorphic to `H¹_Θ`. At `η ≠ 0` the operators `d_Θ^*` and `d_{Θ + η}` belong
to different connections, and `W_η → H¹_{Θ + η}` is not injective in general.

Suppose that `η` is uniformly small. The description of the kernel holds for every connection form
`Θ`. Surjectivity and the statement on fixed vectors use that `Θ + η` has central curvature, which
follows from that of `Θ` when `F_{Θ + η} = F_Θ`.

* **Kernel.** If `d_Θ ρ = 0`, then `d_Θ^* (d_{Θ + η} ρ) = 0`, since `d_{Θ + η} ρ = [η, ρ]` and the
  bracket with a parallel section commutes with `d_Θ^*`. Conversely, by the Poincaré inequality,
  `d_Θ^* (d_{Θ + η} ξ) = 0` implies `d_Θ ξ = 0`. So the kernel of `W_η → H¹_{Θ + η}` is the space
  of the `d_{Θ + η} ρ` with `d_Θ ρ = 0`, the tangent space at `η` of the orbit of the stabilizer of
  `Θ`.
* **Surjectivity.** By the Fredholm alternative for `d_Θ^* d_{Θ + η}`, every one-form `a` can be
  moved by some `d_{Θ + η} ξ` into the kernel of `d_Θ^*`. If `d_{Θ + η} a = 0`, this preserves
  the equation, since `d_{Θ + η} d_{Θ + η} ξ = 0` for central curvature.
* **Symmetries.** The section `ξ` is unique if it is taken in the range of `d_Θ^* d_Θ`, a complement
  of the parallel sections. So it is fixed by the gauge transformations which fix `Θ`, `Θ + η` and
  `a`. For compact `G` the stabilizer of `Θ + η` is contained in that of `Θ`, and it follows that
  the vectors of `W_η` which it fixes map onto those of `H¹_{Θ + η}`.

## Main definitions

* `TauCeti.AssociatedBundle.linearizedSlice`: the space `W_η`.
* `TauCeti.AssociatedBundle.linearizedSliceToCohomology`: the map `W_η → H¹_{Θ + η}`.

## Main results

In the namespace `TauCeti.AssociatedBundle`:

* `exists_forall_smoothFormalAdjoint_adCovariantDeriv_add_eq_zero_iff`: the sections `ξ` with
  `d_Θ^* (d_{Θ + η} ξ) = 0`.
* `exists_forall_exists_smoothFormalAdjoint_add_eq_zero_and_gaugePullback_eq`: the linearized
  Coulomb gauge exists and can be chosen equivariantly.
* `linearizedSliceToCohomology_gaugePullback`: the map `W_η → H¹_{Θ + η}` commutes with the gauge
  transformations which fix `Θ` and `Θ + η`.
* `exists_forall_linearizedSliceToCohomology_eq_zero_iff`: the kernel of `W_η → H¹_{Θ + η}`.
* `exists_forall_linearizedSliceToCohomology_surjective`: this map is surjective.
* `exists_forall_linearizedSliceToCohomology_eq_zero_iff_and_surjective`: for compact `G`, the
  kernel and the image of this map, and the fixed vectors of the stabilizer.

## References

* S. K. Donaldson and P. B. Kronheimer, *The Geometry of Four-Manifolds*, Oxford University Press,
  1990, §4.2.1 (slices for the action of the gauge group and their linearization).
* J. Huebschmann, *The singularities of Yang–Mills connections for bundles on a surface. I. The
  local model*, Math. Z. 220 (1995), 595–609, arXiv:dg-ga/9411006, §2.
-/

public section

noncomputable section

open Bundle Function Manifold MeasureTheory TauCeti
open scoped ContDiff Manifold
open TauCeti.Lie (AdjointModule)
open CovariantDerivative (leviCivitaConnection)

namespace TauCeti.AssociatedBundle

open PrincipalBundle SmoothBundleForm PrincipalBundle.IsConnectionForm

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-! ### The Coulomb condition along the stabilizer -/

section FormalAdjoint

variable {M : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace M] [ChartedSpace HB M] [IsManifold IB ∞ M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace IB x)]
  [IsContMDiffRiemannianBundle IB ∞ EB (fun x : M ↦ TangentSpace IB x)]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG} [IG.Boundaryless]
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  {P : M → Type*} [TopologicalSpace (TotalSpace G P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle G P] [∀ x, MulAction Gᵐᵒᵖ (P x)] [PrincipalBundle G P]
  [ContMDiffFiberBundle ∞ G P IB IG]
  [ContMDiffVectorBundle ∞ (AdjointModule IG G) (AdjointBundle IG G P) IB]
  (covT : _root_.CovariantDerivative IB EB (TangentSpace IB : M → Type _))
  [covT.ContMDiffCovariantDerivative ∞]
  {β : EG →L[ℝ] EG →L[ℝ] EG} (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
  {Θ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1} (hΘ : IsConnectionForm Θ)

/-- **The Coulomb condition along the stabilizer.** Let `η` be a one-form with `d_Θ^* η = 0` and `ρ`
a section of `ad(P)` with `d_Θ ρ = 0`. Then `d_Θ^* (d_{Θ + η} ρ) = 0`: the infinitesimal action of
the stabilizer of `Θ` at `η` is tangent to the Coulomb slice. -/
theorem smoothFormalAdjoint_adCovariantDeriv_add_eq_zero {η : adTensorialForms G P IB IG 1}
    {ρ : adTensorialForms G P IB IG 0} (hρ : adCovariantDeriv hβ hΘ ρ = 0) :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
    (covariantDerivative (F := AdjointModule IG G) Θ).smoothFormalAdjoint covT
      (adTensorialOneFormsEquivSection η) = 0 →
    (covariantDerivative (F := AdjointModule IG G) Θ).smoothFormalAdjoint covT
      (adTensorialOneFormsEquivSection (adCovariantDeriv hβ
        (hΘ.add_isAdTensorialForm (mem_adTensorialForms.1 η.property)) ρ)) = 0 := by
  have := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
  intro hη
  set σ := adTensorialZeroFormsEquivSection ρ
  -- The endomorphism `z ↦ ⁅σ, z⁆` of `ad(P)` is parallel, since `σ` is.
  let L : ∀ y : M, AdjointBundle IG G P y →L[ℝ] AdjointBundle IG G P y :=
    fun y ↦ AdjointBundle.lieSection IG G P IB y (σ y)
  have hL : ContMDiff IB (IB.prod 𝓘(ℝ, AdjointModule IG G →L[ℝ] AdjointModule IG G)) ∞
      (fun y ↦ TotalSpace.mk' (AdjointModule IG G →L[ℝ] AdjointModule IG G)
        (E := fun z ↦ AdjointBundle IG G P z →L[ℝ] AdjointBundle IG G P z) y (L y)) :=
    (AdjointBundle.lieSection IG G P IB).contMDiff.clm_bundle_apply σ.contMDiff
  have hσ : covariantDerivative (F := AdjointModule IG G) Θ σ = 0 :=
    (covariantDerivative_adTensorialZeroFormsEquivSection_eq_zero_iff hβ hΘ ρ).2 hρ
  have hpar (x : M) : (covariantDerivative (F := AdjointModule IG G) Θ).hom
      (covariantDerivative (F := AdjointModule IG G) Θ) L x = 0 := by
    ext v w
    rw [CovariantDerivative.hom_apply_eq_extend _ _ (hL.mdifferentiableAt (by simp))]
    have h := covariantDerivative_lie Θ (σ.mdifferentiableAt (x := x))
      (FiberBundle.mdifferentiableAt_extend IB (AdjointModule IG G) w) v
    -- `∇⁅σ, w⁆ = ⁅∇σ, w⁆ + ⁅σ, ∇w⁆`, and `∇σ = 0`.
    simp only [L, AdjointBundle.lieSection_apply_apply, hσ, Pi.zero_apply, zero_apply,
      FiberBundle.extend_apply_self, zero_lie, zero_add] at h ⊢
    rw [h, sub_self]
  -- `d_{Θ + η} ρ = -⁅σ, η⁆`, and `d_Θ^*` commutes with the parallel endomorphism `⁅σ, ·⁆`.
  have hneg : (covariantDerivative (F := AdjointModule IG G) Θ).smoothFormalAdjoint covT
      (-adTensorialOneFormsEquivSection (adCovariantDeriv hβ
        (hΘ.add_isAdTensorialForm (mem_adTensorialForms.1 η.property)) ρ)) = 0 := by
    refine ContMDiffSection.ext fun x ↦ ?_
    have h := CovariantDerivative.formalAdjoint_comp_of_hom_eq_zero _ _ covT
      (hL.mdifferentiableAt (by simp)) (hpar x)
      (adTensorialOneFormsEquivSection η).mdifferentiableAt
    rw [← CovariantDerivative.smoothFormalAdjoint_apply, hη, ContMDiffSection.coe_zero,
      Pi.zero_apply, map_zero] at h
    rw [CovariantDerivative.smoothFormalAdjoint_apply, ContMDiffSection.coe_zero, Pi.zero_apply]
    refine Eq.trans (congrArg (fun α ↦ CovariantDerivative.formalAdjoint _ covT α x) ?_) h
    ext y w
    rw [ContMDiffSection.coe_neg, Pi.neg_apply, neg_apply,
      adTensorialOneFormsEquivSection_adCovariantDeriv_add_apply hβ hΘ, hρ, LinearEquiv.map_zero,
      ContMDiffSection.coe_zero, Pi.zero_apply, zero_apply, zero_add, lie_skew]
    exact (AdjointBundle.lieSection_apply_apply _ _ _).symm
  rwa [map_neg, neg_eq_zero] at hneg

include hβ in
/-- The stabilizer of `Θ` preserves the range of the rough Laplacian `d_Θ^* d_Θ` on sections of
`ad(P)`. -/
private theorem gaugePullback_mem_range_smoothRoughLaplacian {u : gaugeGroup G P IB IG}
    (hu : u ∈ gaugeStabilizer Θ) {ξ : adTensorialForms G P IB IG 0} :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
    adTensorialZeroFormsEquivSection ξ ∈ LinearMap.range
      ((covariantDerivative (F := AdjointModule IG G) Θ).smoothRoughLaplacian covT) →
    adTensorialZeroFormsEquivSection (gaugePullback u ξ) ∈ LinearMap.range
      ((covariantDerivative (F := AdjointModule IG G) Θ).smoothRoughLaplacian covT) := by
  have := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
  rintro ⟨τ, hτ⟩
  obtain ⟨ζ, rfl⟩ := adTensorialZeroFormsEquivSection.surjective τ
  refine ⟨adTensorialZeroFormsEquivSection (gaugePullback u ζ), ContMDiffSection.ext fun x ↦ ?_⟩
  rw [CovariantDerivative.smoothRoughLaplacian_eq_smoothFormalAdjoint_comp, LinearMap.comp_apply,
    smoothCovariantDerivative_adTensorialZeroFormsEquivSection hβ hΘ] at hτ ⊢
  rw [← gaugePullback_adCovariantDeriv_of_mem_gaugeStabilizer hβ hΘ hu,
    smoothFormalAdjoint_gaugePullback_apply_of_mem_gaugeStabilizer covT hΘ hu, hτ,
    adTensorialZeroFormsEquivSection_gaugePullback_apply]

end FormalAdjoint

/-! ### The linearized slice -/

section LinearizedSlice

variable {M : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} [IB.Boundaryless]
  [TopologicalSpace M] [ChartedSpace HB M] [IsManifold IB ∞ M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace IB x)]
  [IsContMDiffRiemannianBundle IB ∞ EB (fun x : M ↦ TangentSpace IB x)]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG} [IG.Boundaryless]
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  {P : M → Type*} [TopologicalSpace (TotalSpace G P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle G P] [∀ x, MulAction Gᵐᵒᵖ (P x)] [PrincipalBundle G P]
  [ContMDiffFiberBundle ∞ G P IB IG]
  [ContMDiffVectorBundle ∞ (AdjointModule IG G) (AdjointBundle IG G P) IB]
  {β : EG →L[ℝ] EG →L[ℝ] EG} (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
  {Θ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1} (hΘ : IsConnectionForm Θ)
  (covT : _root_.CovariantDerivative IB EB (TangentSpace IB : M → Type _))
  [covT.ContMDiffCovariantDerivative ∞] (η : adTensorialForms G P IB IG 1)

/-- The **linearized slice** at `η`, relative to a connection form `Θ`: the space of the tensorial
one-forms `a` with `d_Θ^* a = 0` and `d_{Θ + η} a = 0`
(`TauCeti.AssociatedBundle.mem_linearizedSlice_iff`). These are the solutions of the linearization
at `η` of the equations `d_Θ^* η = 0` and `F_{Θ + η} = F_Θ` for a connection in Coulomb gauge with
the curvature of `Θ`. At `η = 0` it is the space of harmonic one-forms of `Θ`. -/
def linearizedSlice : Submodule ℝ (adTensorialForms G P IB IG 1) :=
  haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
  LinearMap.ker ((covariantDerivative (F := AdjointModule IG G) Θ).smoothFormalAdjoint covT ∘ₗ
      adTensorialOneFormsEquivSection.toLinearMap) ⊓
    LinearMap.ker (adCovariantExtDeriv hβ
      (hΘ.add_isAdTensorialForm (mem_adTensorialForms.1 η.property)))

variable {η} {a : adTensorialForms G P IB IG 1}

/-- A tensorial one-form `a` is in the linearized slice at `η` if and only if `d_Θ^* a = 0` and
`d_{Θ + η} a = 0`. -/
theorem mem_linearizedSlice_iff :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
    a ∈ linearizedSlice hβ hΘ covT η ↔
      (covariantDerivative (F := AdjointModule IG G) Θ).smoothFormalAdjoint covT
          (adTensorialOneFormsEquivSection a) = 0 ∧
        adCovariantExtDeriv hβ (hΘ.add_isAdTensorialForm (mem_adTensorialForms.1 η.property)) a =
          0 :=
  .rfl

/-- At `η = 0`, the linearized slice is the space of harmonic one-forms of `Θ`. -/
@[simp]
theorem linearizedSlice_zero :
    linearizedSlice hβ hΘ covT 0 = adHarmonicOneForms hΘ covT := by
  ext a
  rw [mem_linearizedSlice_iff, mem_adHarmonicOneForms_iff hΘ covT hβ, ← Subtype.val_inj,
    ← Subtype.val_inj (b := (0 : adTensorialForms G P IB IG 2)), coe_adCovariantExtDeriv,
    coe_adCovariantExtDeriv, Submodule.coe_zero, add_zero]

/-- The elements of the gauge group which fix `Θ` and `Θ + η` preserve the linearized slice at
`η`. -/
theorem gaugePullback_mem_linearizedSlice {u : gaugeGroup G P IB IG} (hu : u ∈ gaugeStabilizer Θ)
    (hu' : u ∈ gaugeStabilizer (Θ + η.val)) (ha : a ∈ linearizedSlice hβ hΘ covT η) :
    gaugePullback u a ∈ linearizedSlice hβ hΘ covT η := by
  rw [mem_linearizedSlice_iff] at ha ⊢
  refine ⟨(smoothFormalAdjoint_gaugePullback_eq_zero_iff_of_mem_gaugeStabilizer covT hΘ hu a).2
    ha.1, ?_⟩
  rw [← gaugePullback_adCovariantExtDeriv_of_mem_gaugeStabilizer hβ _ hu', ha.2, map_zero]

variable (η) in
/-- The class in `H¹_{Θ + η}` of a one-form in the linearized slice at `η`. -/
def linearizedSliceToCohomology : linearizedSlice hβ hΘ covT η →ₗ[ℝ]
    adCohomologyOne hβ (hΘ.add_isAdTensorialForm (mem_adTensorialForms.1 η.property)) :=
  adCohomologyOne.mk hβ _ ∘ₗ Submodule.inclusion inf_le_right

@[simp]
theorem linearizedSliceToCohomology_apply (a : linearizedSlice hβ hΘ covT η) :
    linearizedSliceToCohomology hβ hΘ covT η a =
      adCohomologyOne.mk hβ (hΘ.add_isAdTensorialForm (mem_adTensorialForms.1 η.property))
        ⟨a, LinearMap.mem_ker.2 ((mem_linearizedSlice_iff hβ hΘ covT).1 a.property).2⟩ :=
  (rfl)

/-- **The map from the linearized slice to the first cohomology is equivariant**: for `u` in the
stabilizers of `Θ` and of `Θ + η`, the class of `Φ_{u⁻¹}^* a` is `u · [a]`, for the action
`TauCeti.PrincipalBundle.adCohomologyOne.stabilizerRep` of the stabilizer of `Θ + η` on
`H¹_{Θ + η}`. -/
theorem linearizedSliceToCohomology_gaugePullback {u : gaugeGroup G P IB IG}
    (hu : u ∈ gaugeStabilizer Θ) (hu' : u ∈ gaugeStabilizer (Θ + η.val))
    (a : linearizedSlice hβ hΘ covT η) :
    linearizedSliceToCohomology hβ hΘ covT η ⟨gaugePullback u⁻¹ a.val,
        gaugePullback_mem_linearizedSlice hβ hΘ covT (inv_mem hu) (inv_mem hu') a.property⟩ =
      adCohomologyOne.stabilizerRep hβ
        (hΘ.add_isAdTensorialForm (mem_adTensorialForms.1 η.property)) ⟨u, hu'⟩
          (linearizedSliceToCohomology hβ hΘ covT η a) := by
  rw [linearizedSliceToCohomology_apply, linearizedSliceToCohomology_apply,
    adCohomologyOne.stabilizerRep_mk]

/-- Let `Θ + η` have central curvature. If `d_{Θ + η} b = 0` and `d_Θ^* (b + d_{Θ + η} ξ) = 0`, then
`b + d_{Θ + η} ξ` is an element of the linearized slice at `η` with the class of `b`. -/
private theorem exists_linearizedSliceToCohomology_add_adCovariantDeriv_eq_mk
    (hF : ∀ p v z, β ((gaugeCurvature β (Θ + η.val)).val p v) z = 0)
    (b : LinearMap.ker (adCovariantExtDeriv hβ
      (hΘ.add_isAdTensorialForm (mem_adTensorialForms.1 η.property))))
    {ξ : adTensorialForms G P IB IG 0} :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
    (covariantDerivative (F := AdjointModule IG G) Θ).smoothFormalAdjoint covT
      (adTensorialOneFormsEquivSection (b + adCovariantDeriv hβ
        (hΘ.add_isAdTensorialForm (mem_adTensorialForms.1 η.property)) ξ)) = 0 →
    ∃ h : b + adCovariantDeriv hβ
        (hΘ.add_isAdTensorialForm (mem_adTensorialForms.1 η.property)) ξ ∈
          linearizedSlice hβ hΘ covT η,
      linearizedSliceToCohomology hβ hΘ covT η ⟨_, h⟩ = adCohomologyOne.mk hβ _ b := by
  intro hξ
  refine ⟨(mem_linearizedSlice_iff hβ hΘ _).2 ⟨hξ, add_mem b.property
    (adCovariantDeriv_mem_ker_adCovariantExtDeriv hβ _ hF ξ)⟩, ?_⟩
  rw [linearizedSliceToCohomology_apply, adCohomologyOne.mk_eq_mk_iff]
  exact ⟨ξ, (add_sub_cancel_left _ _).symm⟩

end LinearizedSlice

/-! ### Nearby connections over a closed manifold -/

section Closed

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
  {β : EG →L[ℝ] EG →L[ℝ] EG} (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
  {Θ : SmoothForm (𝓘(ℝ, CoordinateSpace n).prod IG) (ManifoldTotalSpace G P) EG 1}
  (hΘ : IsConnectionForm Θ)

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty
  IsContMDiffRiemannianBundle.tangentOneOfInfty

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)

include hΘ in
omit [T2Space M] [CompactSpace M]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [ContMDiffVectorBundle ∞ (AdjointModule IG G) (AdjointBundle IG G P) 𝓘(ℝ, CoordinateSpace n)] in
/-- The covariant derivatives on `ad(P)` induced by `Θ` and by `Θ + η` are uniformly close if `η` is
uniformly small. -/
private theorem norm_covariantDerivative_add_sub_le {ε : ℝ} (hε : 0 ≤ ε)
    {η : adTensorialForms G P I₀ IG 1} (hη : ∀ x w, ‖adTensorialOneFormsEquivSection η x w‖ ≤
      ε / (‖GroupLieAlgebra.bracketCLM IG G‖ + 1) * ‖w‖)
    (σ : Cₛ^∞⟮I₀; AdjointModule IG G, AdjointBundle IG G P⟯) (x : M)
    (w : TangentSpace I₀ x) :
    ‖covariantDerivative (F := AdjointModule IG G) (Θ + η.val) σ x w -
        covariantDerivative (F := AdjointModule IG G) Θ σ x w‖ ≤
      ε * ‖σ x‖ * ‖w‖ := by
  have hβ := GroupLieAlgebra.bracketCLM_apply IG G
  obtain ⟨ξ, rfl⟩ := adTensorialZeroFormsEquivSection.surjective σ
  rw [covariantDerivative_adTensorialZeroFormsEquivSection_apply hβ hΘ,
    covariantDerivative_adTensorialZeroFormsEquivSection_apply hβ
      (hΘ.add_isAdTensorialForm (mem_adTensorialForms.1 η.property)),
    adTensorialOneFormsEquivSection_adCovariantDeriv_add_apply hβ hΘ, add_sub_cancel_left]
  have hK : 0 ≤ ‖GroupLieAlgebra.bracketCLM IG G‖ := ContinuousLinearMap.opNorm_nonneg _
  set K := ‖GroupLieAlgebra.bracketCLM IG G‖
  calc _ ≤ K * ‖adTensorialOneFormsEquivSection η x w‖ * ‖adTensorialZeroFormsEquivSection ξ x‖ :=
        AdjointBundle.norm_lie_le _ _
    _ ≤ K * (ε / (K + 1) * ‖w‖) * ‖adTensorialZeroFormsEquivSection ξ x‖ := by
        gcongr
        exact hη x w
    _ = K * (ε / (K + 1)) * ‖adTensorialZeroFormsEquivSection ξ x‖ * ‖w‖ := by ring
    _ ≤ _ := by
        gcongr
        exact mul_div_add_one_le hε hK

omit [T2Space M] [CompactSpace M] [IG.Boundaryless] [IsIsometricSMul G (AdjointModule IG G)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [ContMDiffVectorBundle ∞ (AdjointModule IG G) (AdjointBundle IG G P) 𝓘(ℝ, CoordinateSpace n)] in
/-- A uniform bound on a one-form can be weakened. -/
private theorem norm_apply_le_of_le {δ δ' : ℝ} (hδ : δ ≤ δ') {η : adTensorialForms G P I₀ IG 1}
    (hη : ∀ x w, ‖adTensorialOneFormsEquivSection η x w‖ ≤ δ * ‖w‖) (x : M)
    (w : TangentSpace I₀ x) : ‖adTensorialOneFormsEquivSection η x w‖ ≤ δ' * ‖w‖ :=
  (hη x w).trans (mul_le_mul_of_nonneg_right hδ (norm_nonneg w))

/-- **Rigidity of the linearized Coulomb gauge.** Let `Θ` be a connection form on a principal bundle
over a closed Riemannian manifold, with an `Ad`-invariant inner product on the Lie algebra. For
every sufficiently small one-form `η` with `d_Θ^* η = 0`, the sections `ξ` of `ad(P)` with
`d_Θ^* (d_{Θ + η} ξ) = 0` are those with `d_Θ ξ = 0`, the elements of the Lie algebra of the
stabilizer of `Θ`. -/
theorem exists_forall_smoothFormalAdjoint_adCovariantDeriv_add_eq_zero_iff :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
    ∃ δ : ℝ, 0 < δ ∧ ∀ η : adTensorialForms G P I₀ IG 1,
      (∀ x w, ‖adTensorialOneFormsEquivSection η x w‖ ≤ δ * ‖w‖) →
      (covariantDerivative (F := AdjointModule IG G) Θ).smoothFormalAdjoint
        (leviCivitaConnection I₀ M) (adTensorialOneFormsEquivSection η) = 0 →
      ∀ ξ : adTensorialForms G P I₀ IG 0,
        (covariantDerivative (F := AdjointModule IG G) Θ).smoothFormalAdjoint
            (leviCivitaConnection I₀ M) (adTensorialOneFormsEquivSection (adCovariantDeriv hβ
              (hΘ.add_isAdTensorialForm (mem_adTensorialForms.1 η.property)) ξ)) = 0 ↔
          adCovariantDeriv hβ hΘ ξ = 0 := by
  have := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
  obtain ⟨ε, hε, h⟩ := (isMetricCompatible_covariantDerivative (F := AdjointModule IG G) (P := P)
    hΘ).exists_forall_apply_eq_zero_of_smoothFormalAdjoint_eq_zero
  refine ⟨ε / (‖GroupLieAlgebra.bracketCLM IG G‖ + 1), by positivity, fun η hη hcη ξ ↦
    ⟨fun hξ ↦ ?_, fun hξ ↦ smoothFormalAdjoint_adCovariantDeriv_add_eq_zero _ hβ hΘ hξ hcη⟩⟩
  have hA := hΘ.add_isAdTensorialForm (mem_adTensorialForms.1 η.property)
  have := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hA ⊤
  refine (covariantDerivative_adTensorialZeroFormsEquivSection_eq_zero_iff hβ hΘ ξ).1 <|
    h (covariantDerivative (F := AdjointModule IG G) (Θ + η.val))
      (fun σ x ↦ ContinuousLinearMap.opNorm_le_bound _ (by positivity)
        (norm_covariantDerivative_add_sub_le hΘ hε.le hη σ x)) (fun σ hσ ↦ ?_) _ ?_
  · obtain ⟨ρ, rfl⟩ := adTensorialZeroFormsEquivSection.surjective σ
    rw [smoothCovariantDerivative_adTensorialZeroFormsEquivSection hβ hA]
    exact smoothFormalAdjoint_adCovariantDeriv_add_eq_zero _ hβ hΘ
      ((covariantDerivative_adTensorialZeroFormsEquivSection_eq_zero_iff hβ hΘ ρ).1 hσ) hcη
  · rwa [smoothCovariantDerivative_adTensorialZeroFormsEquivSection hβ hA]

/-- **Existence of the linearized Coulomb gauge.** Let `Θ` be a connection form on a principal
bundle over a closed Riemannian manifold, with an `Ad`-invariant inner product on the Lie algebra.
For every sufficiently small one-form `η` and every one-form `a` there is a section `ξ` of `ad(P)`
with `d_Θ^* (a + d_{Θ + η} ξ) = 0`. -/
theorem exists_forall_exists_smoothFormalAdjoint_add_adCovariantDeriv_add_eq_zero :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
    ∃ δ : ℝ, 0 < δ ∧ ∀ η : adTensorialForms G P I₀ IG 1,
      (∀ x w, ‖adTensorialOneFormsEquivSection η x w‖ ≤ δ * ‖w‖) →
      ∀ a : adTensorialForms G P I₀ IG 1, ∃ ξ : adTensorialForms G P I₀ IG 0,
        (covariantDerivative (F := AdjointModule IG G) Θ).smoothFormalAdjoint
          (leviCivitaConnection I₀ M) (adTensorialOneFormsEquivSection (a + adCovariantDeriv hβ
            (hΘ.add_isAdTensorialForm (mem_adTensorialForms.1 η.property)) ξ)) = 0 := by
  have := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
  obtain ⟨ε, hε, h⟩ := (isMetricCompatible_covariantDerivative (F := AdjointModule IG G) (P := P)
    hΘ).exists_forall_exists_smoothFormalAdjoint_add_eq_zero
  refine ⟨ε / (‖GroupLieAlgebra.bracketCLM IG G‖ + 1), by positivity, fun η hη a ↦ ?_⟩
  have hA := hΘ.add_isAdTensorialForm (mem_adTensorialForms.1 η.property)
  have := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hA ⊤
  obtain ⟨σ, hσ⟩ := h (covariantDerivative (F := AdjointModule IG G) (Θ + η.val))
    (isMetricCompatible_covariantDerivative hA)
    (fun σ x ↦ ContinuousLinearMap.opNorm_le_bound _ (by positivity)
      (norm_covariantDerivative_add_sub_le hΘ hε.le hη σ x))
    (adTensorialOneFormsEquivSection a)
  obtain ⟨ξ, rfl⟩ := adTensorialZeroFormsEquivSection.surjective σ
  exact ⟨ξ, by rwa [LinearEquiv.map_add,
    ← smoothCovariantDerivative_adTensorialZeroFormsEquivSection hβ hA]⟩

/-- **The linearized Coulomb gauge can be chosen equivariantly.** For every sufficiently small
one-form `η` with `d_Θ^* η = 0` and every one-form `a`, there is a section `ξ` of `ad(P)` with
`d_Θ^* (a + d_{Θ + η} ξ) = 0` which is fixed by every gauge transformation fixing `Θ`, `Θ + η`
and `a`. -/
theorem exists_forall_exists_smoothFormalAdjoint_add_eq_zero_and_gaugePullback_eq :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
    ∃ δ : ℝ, 0 < δ ∧ ∀ η : adTensorialForms G P I₀ IG 1,
      (∀ x w, ‖adTensorialOneFormsEquivSection η x w‖ ≤ δ * ‖w‖) →
      (covariantDerivative (F := AdjointModule IG G) Θ).smoothFormalAdjoint
        (leviCivitaConnection I₀ M) (adTensorialOneFormsEquivSection η) = 0 →
      ∀ a : adTensorialForms G P I₀ IG 1, ∃ ξ : adTensorialForms G P I₀ IG 0,
        (covariantDerivative (F := AdjointModule IG G) Θ).smoothFormalAdjoint
          (leviCivitaConnection I₀ M) (adTensorialOneFormsEquivSection (a + adCovariantDeriv hβ
            (hΘ.add_isAdTensorialForm (mem_adTensorialForms.1 η.property)) ξ)) = 0 ∧
        ∀ u ∈ gaugeStabilizer Θ, u ∈ gaugeStabilizer (Θ + η.val) →
          gaugePullback u a = a → gaugePullback u ξ = ξ := by
  have := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
  obtain ⟨δ₁, hδ₁, h₁⟩ := exists_forall_smoothFormalAdjoint_adCovariantDeriv_add_eq_zero_iff
    (P := P) hβ hΘ
  obtain ⟨δ₂, hδ₂, h₂⟩ :=
    exists_forall_exists_smoothFormalAdjoint_add_adCovariantDeriv_add_eq_zero (P := P) hβ hΘ
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun η hη hcη a ↦ ?_⟩
  obtain ⟨ξ₀, hξ₀⟩ := h₂ η (norm_apply_le_of_le (min_le_right _ _) hη) a
  have hcompl := (isMetricCompatible_covariantDerivative (F := AdjointModule IG G) (P := P)
    hΘ).isCompl_range_smoothRoughLaplacian_ker_smoothCovariantDerivative
  -- Split off the parallel part of a solution `ξ₀`; the remaining part `ξ` is in the range of the
  -- rough Laplacian.
  obtain ⟨r, hr, k, hk, hrk⟩ := Submodule.mem_sup.1
    (hcompl.sup_eq_top.ge (Submodule.mem_top (x := adTensorialZeroFormsEquivSection ξ₀)))
  obtain ⟨ξ, rfl⟩ := adTensorialZeroFormsEquivSection.surjective r
  obtain ⟨ρ, rfl⟩ := adTensorialZeroFormsEquivSection.surjective k
  have hρ : adCovariantDeriv hβ hΘ ρ = 0 := by
    rwa [LinearMap.mem_ker, smoothCovariantDerivative_adTensorialZeroFormsEquivSection hβ hΘ,
      LinearEquiv.map_eq_zero_iff] at hk
  rw [← LinearEquiv.map_add, EmbeddingLike.apply_eq_iff_eq] at hrk
  -- The space of the one-forms `b` with `d_Θ^* b = 0`.
  let K := LinearMap.ker ((covariantDerivative (F := AdjointModule IG G) Θ).smoothFormalAdjoint
    (leviCivitaConnection I₀ M) ∘ₗ (adTensorialOneFormsEquivSection (G := G) (P := P)).toLinearMap)
  have hξ : a + adCovariantDeriv hβ
      (hΘ.add_isAdTensorialForm (mem_adTensorialForms.1 η.property)) ξ ∈ K := by
    rw [← hrk, LinearMap.map_add, ← add_assoc] at hξ₀
    exact (K.add_mem_iff_left
      (smoothFormalAdjoint_adCovariantDeriv_add_eq_zero _ hβ hΘ hρ hcη)).1 hξ₀
  refine ⟨ξ, hξ, fun u hu hu' hua ↦ ?_⟩
  -- The section `Φ_u^* ξ - ξ` is parallel and in the range of the rough Laplacian.
  refine sub_eq_zero.1 ((LinearEquiv.map_eq_zero_iff adTensorialZeroFormsEquivSection).1
    (Submodule.disjoint_def.1 hcompl.disjoint _ ?_ ?_))
  · rw [← LinearEquiv.coe_toLinearMap, LinearMap.map_sub]
    exact sub_mem (gaugePullback_mem_range_smoothRoughLaplacian _ hβ hΘ hu hr) hr
  · have hA := hΘ.add_isAdTensorialForm (mem_adTensorialForms.1 η.property)
    -- `Φ_u^*` fixes `a` and commutes with `d_{Θ + η}`.
    have hsub : adCovariantDeriv hβ hA (gaugePullback u ξ - ξ) =
        gaugePullback u (a + adCovariantDeriv hβ hA ξ) - (a + adCovariantDeriv hβ hA ξ) := by
      rw [LinearMap.map_sub, LinearMap.map_add, hua,
        gaugePullback_adCovariantDeriv_of_mem_gaugeStabilizer hβ hA hu', add_sub_add_left_eq_sub]
    rw [LinearMap.mem_ker, smoothCovariantDerivative_adTensorialZeroFormsEquivSection hβ hΘ,
      LinearEquiv.map_eq_zero_iff, ← h₁ η (norm_apply_le_of_le (min_le_left _ _) hη) hcη, hsub]
    exact K.sub_mem
      ((smoothFormalAdjoint_gaugePullback_eq_zero_iff_of_mem_gaugeStabilizer _ hΘ hu _).2 hξ) hξ

/-- **The kernel of the map from the linearized slice to the first cohomology.** Let `Θ` be a
connection form on a principal bundle over a closed Riemannian manifold, with an `Ad`-invariant
inner product on the Lie algebra. For every sufficiently small one-form `η` with `d_Θ^* η = 0`, an
element of the linearized slice at `η` has zero class in `H¹_{Θ + η}` if and only if it is
`d_{Θ + η} ρ` for some `ρ` with `d_Θ ρ = 0`, that is, if it is tangent at `η` to the orbit of the
stabilizer of `Θ`. -/
theorem exists_forall_linearizedSliceToCohomology_eq_zero_iff :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
    ∃ δ : ℝ, 0 < δ ∧ ∀ η : adTensorialForms G P I₀ IG 1,
      (∀ x w, ‖adTensorialOneFormsEquivSection η x w‖ ≤ δ * ‖w‖) →
      (covariantDerivative (F := AdjointModule IG G) Θ).smoothFormalAdjoint
        (leviCivitaConnection I₀ M) (adTensorialOneFormsEquivSection η) = 0 →
      ∀ a, linearizedSliceToCohomology hβ hΘ (leviCivitaConnection I₀ M) η a = 0 ↔
        ∃ ρ, adCovariantDeriv hβ hΘ ρ = 0 ∧ adCovariantDeriv hβ
          (hΘ.add_isAdTensorialForm (mem_adTensorialForms.1 η.property)) ρ = a := by
  have := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
  obtain ⟨δ, hδ, h⟩ := exists_forall_smoothFormalAdjoint_adCovariantDeriv_add_eq_zero_iff
    (P := P) hβ hΘ
  refine ⟨δ, hδ, fun η hη hcη a ↦ ?_⟩
  rw [linearizedSliceToCohomology_apply, adCohomologyOne.mk_eq_zero_iff]
  refine exists_congr fun ρ ↦ ⟨fun hρ ↦ ⟨(h η hη hcη ρ).1 ?_, hρ⟩, And.right⟩
  exact (congrArg _ (congrArg _ hρ)).trans ((mem_linearizedSlice_iff hβ hΘ _).1 a.property).1

/-- **The linearized slice maps onto the first cohomology.** Let `Θ` be a connection form on a
principal bundle over a closed Riemannian manifold, with an `Ad`-invariant inner product on the Lie
algebra. For every sufficiently small one-form `η` such that `Θ + η` has central curvature, every
class in `H¹_{Θ + η}` is the class of an element of the linearized slice at `η`. -/
theorem exists_forall_linearizedSliceToCohomology_surjective :
    ∃ δ : ℝ, 0 < δ ∧ ∀ η : adTensorialForms G P I₀ IG 1,
      (∀ x w, ‖adTensorialOneFormsEquivSection η x w‖ ≤ δ * ‖w‖) →
      (∀ p v z, β ((gaugeCurvature β (Θ + η.val)).val p v) z = 0) →
      Surjective (linearizedSliceToCohomology hβ hΘ (leviCivitaConnection I₀ M) η) := by
  have := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
  obtain ⟨δ, hδ, h⟩ :=
    exists_forall_exists_smoothFormalAdjoint_add_adCovariantDeriv_add_eq_zero (P := P) hβ hΘ
  refine ⟨δ, hδ, fun η hη hF c ↦ ?_⟩
  have hA := hΘ.add_isAdTensorialForm (mem_adTensorialForms.1 η.property)
  obtain ⟨b, rfl⟩ := adCohomologyOne.mk_surjective hβ hA c
  obtain ⟨ξ, hξ⟩ := h η hη b
  obtain ⟨hmem, hmk⟩ :=
    exists_linearizedSliceToCohomology_add_adCovariantDeriv_eq_mk hβ hΘ _ hF b hξ
  exact ⟨⟨_, hmem⟩, hmk⟩

/-- **Closed one-forms can be moved into the linearized slice.** For every sufficiently small
one-form `η` with `d_Θ^* η = 0` such that `Θ + η` has central curvature, every one-form `b` with
`d_{Θ + η} b = 0` has the class in `H¹_{Θ + η}` of an element `a` of the linearized slice at `η`
which is fixed by the stabilizer of `Θ + η` if `b` is. -/
private theorem exists_forall_exists_linearizedSliceToCohomology_eq_mk [CompactSpace G] :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
    ∃ δ : ℝ, 0 < δ ∧ ∀ η : adTensorialForms G P I₀ IG 1,
      (∀ x w, ‖adTensorialOneFormsEquivSection η x w‖ ≤ δ * ‖w‖) →
      (covariantDerivative (F := AdjointModule IG G) Θ).smoothFormalAdjoint
        (leviCivitaConnection I₀ M) (adTensorialOneFormsEquivSection η) = 0 →
      (∀ p v z, β ((gaugeCurvature β (Θ + η.val)).val p v) z = 0) →
      ∀ b : LinearMap.ker (adCovariantExtDeriv hβ
        (hΘ.add_isAdTensorialForm (mem_adTensorialForms.1 η.property))),
        ∃ a : linearizedSlice hβ hΘ (leviCivitaConnection I₀ M) η,
          ((∀ u ∈ gaugeStabilizer (Θ + η.val), gaugePullback u b.val = b) →
            ∀ u ∈ gaugeStabilizer (Θ + η.val), gaugePullback u a.val = a) ∧
          linearizedSliceToCohomology hβ hΘ (leviCivitaConnection I₀ M) η a =
            adCohomologyOne.mk hβ _ b := by
  have := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
  obtain ⟨δ₁, hδ₁, h₁⟩ :=
    exists_forall_exists_smoothFormalAdjoint_add_eq_zero_and_gaugePullback_eq (P := P) hβ hΘ
  obtain ⟨δ₂, hδ₂, h₂⟩ := exists_forall_mem_gaugeStabilizer_of_smul_add_eq (P := P) hΘ
  refine ⟨min δ₁ δ₂, by positivity, fun η hη hcη hF b ↦ ?_⟩
  have hη₁ := norm_apply_le_of_le (min_le_left _ _) hη
  have hη₂ := norm_apply_le_of_le (min_le_right _ _) hη
  have hA := hΘ.add_isAdTensorialForm (mem_adTensorialForms.1 η.property)
  obtain ⟨ξ, hξ, hinv⟩ := h₁ η hη₁ hcη b
  obtain ⟨hmem, hmk⟩ :=
    exists_linearizedSliceToCohomology_add_adCovariantDeriv_eq_mk hβ hΘ _ hF b hξ
  refine ⟨⟨_, hmem⟩, fun hb u hu ↦ ?_, hmk⟩
  have huΘ : u ∈ gaugeStabilizer Θ := h₂ η η hη₂ hη₂ hcη hcη u <| by
    rw [gaugeGroup_smul_def]
    exact mem_gaugeStabilizer_iff.1 (inv_mem hu)
  rw [LinearMap.map_add, gaugePullback_adCovariantDeriv_of_mem_gaugeStabilizer hβ hA hu, hb u hu,
    hinv u huΘ hu (hb u hu)]

/-- **The linearized slice and the first cohomology of a nearby connection.** Let `Θ` be a
connection form on a principal bundle with compact structure group over a closed Riemannian
manifold, with an `Ad`-invariant inner product on the Lie algebra. For every sufficiently small
one-form `η` with `d_Θ^* η = 0` such that `Θ + η` has central curvature, consider the map
`a ↦ [a]` from the linearized slice at `η`, the space of the `a` with `d_Θ^* a = 0` and
`d_{Θ + η} a = 0`, to `H¹_{Θ + η}`.

* Its kernel consists of the `d_{Θ + η} ρ` with `d_Θ ρ = 0`, the tangent space at `η` of the orbit
  of the stabilizer of `Θ`.
* It is surjective.
* A class in `H¹_{Θ + η}` is fixed by the stabilizer of `Θ + η` if and only if it is the class of an
  element of the linearized slice which is fixed by this stabilizer. -/
theorem exists_forall_linearizedSliceToCohomology_eq_zero_iff_and_surjective [CompactSpace G] :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
    ∃ δ : ℝ, 0 < δ ∧ ∀ η : adTensorialForms G P I₀ IG 1,
      (∀ x w, ‖adTensorialOneFormsEquivSection η x w‖ ≤ δ * ‖w‖) →
      (covariantDerivative (F := AdjointModule IG G) Θ).smoothFormalAdjoint
        (leviCivitaConnection I₀ M) (adTensorialOneFormsEquivSection η) = 0 →
      (∀ p v z, β ((gaugeCurvature β (Θ + η.val)).val p v) z = 0) →
      (∀ a, linearizedSliceToCohomology hβ hΘ (leviCivitaConnection I₀ M) η a = 0 ↔
        ∃ ρ, adCovariantDeriv hβ hΘ ρ = 0 ∧ adCovariantDeriv hβ
          (hΘ.add_isAdTensorialForm (mem_adTensorialForms.1 η.property)) ρ = a) ∧
      Surjective (linearizedSliceToCohomology hβ hΘ (leviCivitaConnection I₀ M) η) ∧
      ∀ c, c ∈ (adCohomologyOne.stabilizerRep hβ
          (hΘ.add_isAdTensorialForm (mem_adTensorialForms.1 η.property))).invariants ↔
        ∃ a : linearizedSlice hβ hΘ (leviCivitaConnection I₀ M) η,
          (∀ u ∈ gaugeStabilizer (Θ + η.val), gaugePullback u a.val = a) ∧
            linearizedSliceToCohomology hβ hΘ (leviCivitaConnection I₀ M) η a = c := by
  have := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
  obtain ⟨δ₁, hδ₁, h₁⟩ := exists_forall_linearizedSliceToCohomology_eq_zero_iff (P := P) hβ hΘ
  obtain ⟨δ₂, hδ₂, h₂⟩ := exists_forall_linearizedSliceToCohomology_surjective (P := P) hβ hΘ
  obtain ⟨δ₃, hδ₃, h₃⟩ := exists_forall_exists_linearizedSliceToCohomology_eq_mk (P := P) hβ hΘ
  refine ⟨min δ₁ (min δ₂ δ₃), by positivity, fun η hη hcη hF ↦ ?_⟩
  have hη' := norm_apply_le_of_le (min_le_right _ _) hη
  have hA := hΘ.add_isAdTensorialForm (mem_adTensorialForms.1 η.property)
  refine ⟨h₁ η (norm_apply_le_of_le (min_le_left _ _) hη) hcη,
    h₂ η (norm_apply_le_of_le (min_le_left _ _) hη') hF, fun c ↦ ⟨fun hc ↦ ?_, ?_⟩⟩
  · obtain ⟨a, ha, hac⟩ := h₃ η (norm_apply_le_of_le (min_le_right _ _) hη') hcη hF
      ⟨(adHarmonicOneFormsEquiv hβ hA hF).symm c, LinearMap.mem_ker.2
        ((mem_adHarmonicOneForms_iff hA _ hβ).1 (Subtype.property _)).2⟩
    exact ⟨a, ha fun u hu ↦ gaugePullback_adHarmonicOneFormsEquiv_symm_of_mem_invariants
      hβ hA hF hc hu, hac.trans (mk_adHarmonicOneFormsEquiv_symm hβ hA hF c)⟩
  · rintro ⟨a, ha, rfl⟩
    rw [linearizedSliceToCohomology_apply, adCohomologyOne.mk_mem_invariants_stabilizerRep_iff]
    exact fun u hu ↦ congrArg (adCohomologyOne.mk hβ hA) (Subtype.ext (ha u hu))

end Closed

end TauCeti.AssociatedBundle
