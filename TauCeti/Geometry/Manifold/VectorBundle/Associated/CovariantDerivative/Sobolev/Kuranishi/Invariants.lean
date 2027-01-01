/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Sobolev.Kuranishi
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Sobolev.StabilizerAction.Invariants

/-!
# Harmonic one-forms fixed by the stabilizer of a connection

Let `P` be a principal `G`-bundle over a compact Riemannian manifold `M` and `Θ` a smooth connection
form on `P`. The harmonic `ad(P)`-valued one-forms `ℋ¹_Θ` are the tangent space at `0` of
Kuranishi's thickening at `Θ`. This file defines the subspace `(ℋ¹_Θ)^{Z_Θ}` of the harmonic
one-forms fixed by the stabilizer `Z_Θ` of `Θ` in the gauge group, inside the space
`H^s(T^*M ⊗ ad P)`. If `Θ` has central curvature and the inner product of the Lie algebra is
`Ad`-invariant, Hodge theory identifies it with the space `H¹_Θ(M; ad P)^{Z_Θ}` of invariant
cohomology classes.

## Main definitions

* `TauCeti.AssociatedBundle.sobolevInvariantHarmonicOneForms`: the harmonic one-forms fixed by the
  stabilizer of `Θ`, as a subspace of `H^s`.
* `TauCeti.AssociatedBundle.invariantsEquivSobolevInvariantHarmonicOneForms`: its identification
  with the invariants of `H¹_Θ(ad P)`.

## Main results

* `ofContMDiffSection_adHarmonicOneFormsEquiv_symm_mem_sobolevStabilizerInvariants_iff`, in the
  namespace `TauCeti.AssociatedBundle`: a class in `H¹_Θ(ad P)` is invariant if and only if its
  harmonic representative is fixed by the stabilizer.

## References

* J. Huebschmann, *The singularities of Yang–Mills connections for bundles on a surface. I. The
  local model*, Math. Z. 220 (1995), 595–609, arXiv:dg-ga/9411006, §2.
-/

public section

noncomputable section

open Bundle Function
open scoped Manifold ContDiff
open TauCeti.Lie (AdjointModule)

namespace TauCeti.AssociatedBundle

open PrincipalBundle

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
  [ContMDiffVectorBundle ∞ (AdjointModule IG G) (AdjointBundle IG G P) 𝓘(ℝ, CoordinateSpace n)]
  {Θ : SmoothForm (𝓘(ℝ, CoordinateSpace n).prod IG) (ManifoldTotalSpace G P) EG 1}
  (hΘ : IsConnectionForm Θ)
  {ι : Type*} [Fintype ι]
  (B : SquareChartPartition ι 𝓘(ℝ, CoordinateSpace n)
    ((CoordinateSpace n →L[ℝ] AdjointModule IG G) →L[ℝ] ℝ)
    (fun x : M ↦ (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] AdjointBundle IG G P x) →L[ℝ]
      DensityBundle 𝓘(ℝ, CoordinateSpace n) M x)) {s : ℝ}

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty
  IsContMDiffRiemannianBundle.tangentOneOfInfty

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)

variable (s) in
/-- **The invariant harmonic one-forms** `(ℋ¹_Θ)^{Z_Θ}`: the harmonic `ad(P)`-valued one-forms fixed
by the stabilizer of `Θ` in the gauge group, as a subspace of `H^s(T^*M ⊗ ad P)`. -/
def sobolevInvariantHarmonicOneForms : Submodule ℝ (B.sobolevSpace s) :=
  sobolevHarmonicOneForms hΘ B s ⊓ sobolevStabilizerInvariants hΘ B s

omit [IG.Boundaryless] in
/-- A one-form of class `H^s` is an invariant harmonic one-form if and only if it is harmonic and
fixed by the stabilizer of `Θ`. -/
theorem mem_sobolevInvariantHarmonicOneForms {a : B.sobolevSpace s} :
    a ∈ sobolevInvariantHarmonicOneForms hΘ B s ↔
      a ∈ sobolevHarmonicOneForms hΘ B s ∧ a ∈ sobolevStabilizerInvariants hΘ B s :=
  .rfl

instance : FiniteDimensional ℝ (sobolevInvariantHarmonicOneForms hΘ B s) :=
  Submodule.finiteDimensional_inf_left _ _

/-! ### The invariant classes in `H¹_Θ(ad P)` -/

variable {β : EG →L[ℝ] EG →L[ℝ] EG} (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
  [IsIsometricSMul G (AdjointModule IG G)]
  (hF : ∀ p v z, β ((gaugeCurvature β Θ).val p v) z = 0)

/-- A class in `H¹_Θ(ad P)` is invariant under the stabilizer of `Θ` if and only if its harmonic
representative is fixed by the stabilizer of `Θ` in `H^s`. -/
theorem ofContMDiffSection_adHarmonicOneFormsEquiv_symm_mem_sobolevStabilizerInvariants_iff
    {c : adCohomologyOne hβ hΘ} :
    B.ofContMDiffSection s (adTensorialOneFormsEquivSection
        ((adHarmonicOneFormsEquiv hβ hΘ hF).symm c : adTensorialForms G P I₀ IG 1)) ∈
      sobolevStabilizerInvariants hΘ B s ↔
        c ∈ (adCohomologyOne.stabilizerRep hβ hΘ).invariants := by
  rw [ofContMDiffSection_mem_sobolevStabilizerInvariants_iff]
  refine ⟨fun h ↦ ?_, fun hc u hu ↦
    gaugePullback_adHarmonicOneFormsEquiv_symm_of_mem_invariants hβ hΘ hF hc hu⟩
  rw [← mk_adHarmonicOneFormsEquiv_symm hβ hΘ hF c,
    adCohomologyOne.mk_mem_invariants_stabilizerRep_iff]
  exact fun u hu ↦ congrArg (adCohomologyOne.mk hβ hΘ) (Subtype.ext (h u hu))

variable (s) in
/-- The map from `H¹_Θ(ad P)` to `H^s` which sends a class to its harmonic representative. -/
private def harmonicRepresentative : adCohomologyOne hβ hΘ →ₗ[ℝ] B.sobolevSpace s :=
  B.ofContMDiffSection s ∘ₗ adTensorialOneFormsEquivSection.toLinearMap ∘ₗ
    Submodule.subtype _ ∘ₗ (adHarmonicOneFormsEquiv hβ hΘ hF).symm.toLinearMap

/-- The harmonic representative of a class in `H¹_Θ(ad P)`, as a one-form of class `H^s`. -/
private theorem harmonicRepresentative_apply (c : adCohomologyOne hβ hΘ) :
    harmonicRepresentative hΘ B s hβ hF c = B.ofContMDiffSection s (adTensorialOneFormsEquivSection
      ((adHarmonicOneFormsEquiv hβ hΘ hF).symm c : adTensorialForms G P I₀ IG 1)) :=
  rfl

/-- A class is determined by its harmonic representative in `H^s`. -/
private theorem harmonicRepresentative_injective :
    Injective (harmonicRepresentative hΘ B s hβ hF) := fun c c' h ↦ by
  rw [harmonicRepresentative_apply, harmonicRepresentative_apply,
    (B.ofContMDiffSection_injective s).eq_iff, adTensorialOneFormsEquivSection.injective.eq_iff,
    Subtype.coe_inj] at h
  exact (adHarmonicOneFormsEquiv hβ hΘ hF).symm.injective h

/-- The harmonic representatives of the invariant classes are the invariant harmonic one-forms. -/
private theorem map_harmonicRepresentative_invariants :
    (adCohomologyOne.stabilizerRep hβ hΘ).invariants.map (harmonicRepresentative hΘ B s hβ hF) =
      sobolevInvariantHarmonicOneForms hΘ B s := by
  have hiff (c : adCohomologyOne hβ hΘ) :=
    ofContMDiffSection_adHarmonicOneFormsEquiv_symm_mem_sobolevStabilizerInvariants_iff
      (s := s) hΘ B hβ hF (c := c)
  ext a
  simp_rw [Submodule.mem_map, harmonicRepresentative_apply]
  rw [mem_sobolevInvariantHarmonicOneForms, mem_sobolevHarmonicOneForms]
  constructor
  · rintro ⟨c, hc, rfl⟩
    exact ⟨⟨_, ((adHarmonicOneFormsEquiv hβ hΘ hF).symm c).property, rfl⟩, (hiff c).2 hc⟩
  · rintro ⟨⟨η, hη, rfl⟩, h⟩
    obtain ⟨c, hc⟩ := (adHarmonicOneFormsEquiv hβ hΘ hF).symm.surjective ⟨η, hη⟩
    obtain rfl : ((adHarmonicOneFormsEquiv hβ hΘ hF).symm c).val = η := congrArg Subtype.val hc
    exact ⟨c, (hiff c).1 h, rfl⟩

variable (s) in
/-- **The invariant classes are the invariant harmonic one-forms.** If `Θ` has central curvature,
taking the harmonic representative identifies the classes in `H¹_Θ(ad P)` which the stabilizer of
`Θ` fixes with the harmonic one-forms which it fixes. -/
def invariantsEquivSobolevInvariantHarmonicOneForms :
    (adCohomologyOne.stabilizerRep hβ hΘ).invariants ≃ₗ[ℝ]
      sobolevInvariantHarmonicOneForms hΘ B s :=
  (Submodule.equivMapOfInjective _ (harmonicRepresentative_injective hΘ B hβ hF) _).trans
    (.ofEq _ _ (map_harmonicRepresentative_invariants hΘ B hβ hF))

/-- The identification sends a class to its harmonic representative. -/
@[simp]
theorem coe_invariantsEquivSobolevInvariantHarmonicOneForms_apply
    (c : (adCohomologyOne.stabilizerRep hβ hΘ).invariants) :
    (invariantsEquivSobolevInvariantHarmonicOneForms hΘ B s hβ hF c : B.sobolevSpace s) =
      B.ofContMDiffSection s (adTensorialOneFormsEquivSection
        ((adHarmonicOneFormsEquiv hβ hΘ hF).symm c.val : adTensorialForms G P I₀ IG 1)) := by
  rw [invariantsEquivSobolevInvariantHarmonicOneForms, LinearEquiv.trans_apply,
    LinearEquiv.coe_ofEq_apply, Submodule.coe_equivMapOfInjective_apply,
    harmonicRepresentative_apply]

end TauCeti.AssociatedBundle
