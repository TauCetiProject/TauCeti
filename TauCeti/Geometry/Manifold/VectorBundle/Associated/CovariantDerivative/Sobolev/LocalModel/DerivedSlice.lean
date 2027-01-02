/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Harmonic
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Sobolev.LocalModel
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Sobolev.StabilizerAction
import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Gauge.FormalAdjoint
import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Sobolev.LocalModel.CentralPart
import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Sobolev.SliceQuotient

/-!
# The slice of connections with fixed curvature and fixed central part

Let `P → M` be a principal bundle over a compact Riemannian manifold whose structure group is
compact with Lie algebra `𝔨 = 𝔷 ⊕ 𝔨_ss`, and let `Θ` be a connection form on `P`. This file
considers the one-forms `η` with values in `𝔨_ss`, that is with central part `p_𝔷 η = 0`, such that
`Θ + η` is in Coulomb gauge relative to `Θ` and has the curvature of `Θ`. For a unitary bundle the
condition `p_𝔷 η = 0` says that `Θ` and `Θ + η` induce the same connection on the determinant
bundle. The set of these one-forms, the *derived curvature slice*, and its linear model, the space
of harmonic one-forms with values in `𝔨_ss`, are defined here as subsets of the Sobolev space
`H^s(T^*M ⊗ ad P)`.

The main result, for which `M` is assumed to be connected, compares gauge equivalence on the slice
near `Θ` with the action of the stabilizer of `Θ`. A gauge transformation carries a connection
`Θ + η` of the slice near `Θ` to a connection `Θ + η'` of the slice near `Θ` exactly when it fixes
`Θ` and carries `η` to `η'`. This holds on arbitrarily small open neighbourhoods of `0` in
`H^s(T^*M ⊗ ad P)` whose intersections with the slice are invariant under the stabilizer of `Θ`.

## Main definitions

* `TauCeti.AssociatedBundle.sobolevDerivedHarmonicOneForms`: the harmonic one-forms with values in
  `𝔨_ss`, in `H^s`.
* `TauCeti.AssociatedBundle.sobolevDerivedCurvatureSlice`: the derived curvature slice, in `H^s`.

## Main results

* `TauCeti.AssociatedBundle.sobolevGaugeTransform_mem_sobolevDerivedCurvatureSlice`: the stabilizer
  of `Θ` preserves the derived curvature slice.
* `TauCeti.AssociatedBundle.exists_isOpen_subset_forall_mem_sobolevDerivedCurvatureSlice_smul_add_eq_iff`:
  over a connected base, the comparison of gauge equivalence on the slice with the action of the
  stabilizer of `Θ`.
* `eventually_exists_mem_sobolevDerivedCurvatureSlice_and_mpullback_gaugeMap_eq`, in the namespace
  `TauCeti.AssociatedBundle`: the slice is complete, up to gauge transformations `exp ξ` for
  sections `ξ` with values in `𝔨_ss`. The base need not be connected.

## References

* J. Huebschmann, *The singularities of Yang–Mills connections for bundles on a surface. I. The
  local model*, Math. Z. 220 (1995), 595–609, arXiv:dg-ga/9411006, §2.
* S. K. Donaldson and P. B. Kronheimer, *The Geometry of Four-Manifolds*, Oxford University Press,
  1990, §4.2.1 (slices for the action of the gauge group on connections).
-/

public section

noncomputable section

open Bundle Filter Module Set TauCeti
open scoped Manifold ContDiff Topology
open TauCeti.Lie (AdjointModule)
open CovariantDerivative (leviCivitaConnection)

namespace TauCeti.AssociatedBundle

open PrincipalBundle SmoothBundleForm

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty
  IsContMDiffRiemannianBundle.tangentOneOfInfty

variable {ι : Type*} [Fintype ι]
  {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  {EG : Type*} [NormedAddCommGroup EG] [InnerProductSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  [CompactSpace G]
  {P : M → Type*} [TopologicalSpace (TotalSpace G P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle G P] [∀ x, MulAction Gᵐᵒᵖ (P x)] [PrincipalBundle G P]
  [ContMDiffFiberBundle ∞ G P 𝓘(ℝ, CoordinateSpace n) IG]
  [ContMDiffVectorBundle ∞ (AdjointModule IG G) (AdjointBundle IG G P) 𝓘(ℝ, CoordinateSpace n)]
  (β : EG →L[ℝ] EG →L[ℝ] EG)
  {Θ : SmoothForm (𝓘(ℝ, CoordinateSpace n).prod IG) (ManifoldTotalSpace G P) EG 1}
  (hΘ : IsConnectionForm Θ)
  (B : SquareChartPartition ι 𝓘(ℝ, CoordinateSpace n)
    ((CoordinateSpace n →L[ℝ] AdjointModule IG G) →L[ℝ] ℝ)
    (fun x : M ↦ (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] AdjointBundle IG G P x) →L[ℝ]
      DensityBundle 𝓘(ℝ, CoordinateSpace n) M x)) {s : ℝ}

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)

/-! ### The linear model -/

variable (s) in
/-- The space of harmonic `ad(P)`-valued one-forms without central part, that is with values in the
derived algebra `𝔨_ss`, as a subspace of the Sobolev space `H^s(T^*M ⊗ ad P)`. -/
def sobolevDerivedHarmonicOneForms : Submodule ℝ (B.sobolevSpace s) :=
  (adHarmonicOneForms hΘ (leviCivitaConnection I₀ M) ⊓
    LinearMap.ker (adCenterProjection G P I₀ IG 1)).map
      (B.ofContMDiffSection s ∘ₗ adTensorialOneFormsEquivSection.toLinearMap)

/-- The elements of the linear model are the classes of the harmonic one-forms without central
part. -/
theorem mem_sobolevDerivedHarmonicOneForms {a : B.sobolevSpace s} :
    a ∈ sobolevDerivedHarmonicOneForms hΘ B s ↔
      ∃ η ∈ adHarmonicOneForms hΘ (leviCivitaConnection I₀ M),
        adCenterProjection G P I₀ IG 1 η = 0 ∧
          B.ofContMDiffSection s (adTensorialOneFormsEquivSection η) = a :=
  Submodule.mem_map.trans (exists_congr fun _ ↦ and_assoc)

/-- The class of a tensorial one-form is in the linear model if and only if the form is harmonic
without central part. -/
@[simp]
theorem ofContMDiffSection_mem_sobolevDerivedHarmonicOneForms_iff
    {η : adTensorialForms G P I₀ IG 1} :
    B.ofContMDiffSection s (adTensorialOneFormsEquivSection η) ∈
        sobolevDerivedHarmonicOneForms hΘ B s ↔
      η ∈ adHarmonicOneForms hΘ (leviCivitaConnection I₀ M) ∧
        adCenterProjection G P I₀ IG 1 η = 0 := by
  rw [mem_sobolevDerivedHarmonicOneForms]
  refine ⟨?_, fun h ↦ ⟨η, h.1, h.2, rfl⟩⟩
  rintro ⟨η', hη', hp, h⟩
  rw [← adTensorialOneFormsEquivSection.injective (B.ofContMDiffSection_injective s h)]
  exact ⟨hη', hp⟩

instance : FiniteDimensional ℝ (sobolevDerivedHarmonicOneForms hΘ B s) :=
  have := finiteDimensional_adHarmonicOneForms hΘ (leviCivitaConnection I₀ M)
  have := Submodule.finiteDimensional_inf_left (adHarmonicOneForms hΘ (leviCivitaConnection I₀ M))
    (LinearMap.ker (adCenterProjection G P I₀ IG 1))
  Module.Finite.map _ _

/-- The dimension of the linear model is that of the space of harmonic one-forms without central
part. -/
theorem finrank_sobolevDerivedHarmonicOneForms :
    finrank ℝ (sobolevDerivedHarmonicOneForms hΘ B s) =
      finrank ℝ (adHarmonicOneForms hΘ (leviCivitaConnection I₀ M) ⊓
        LinearMap.ker (adCenterProjection G P I₀ IG 1) :) := by
  have hinj : Function.Injective
      (B.ofContMDiffSection s ∘ₗ (adTensorialOneFormsEquivSection (P := P)).toLinearMap) :=
    (B.ofContMDiffSection_injective s).comp (LinearEquiv.injective _)
  exact (Submodule.equivMapOfInjective _ hinj _).finrank_eq.symm

/-! ### The slice -/

variable (s) in
/-- The **derived curvature slice** at `Θ`: the smooth one-forms `η` such that `Θ + η` is in Coulomb
gauge relative to `Θ`, has the curvature of `Θ` and has the central part of `Θ`, `p_𝔷 η = 0`, as a
subset of the Sobolev space `H^s(T^*M ⊗ ad P)`. -/
def sobolevDerivedCurvatureSlice : Set (B.sobolevSpace s) :=
  haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
  (fun η : adTensorialForms G P I₀ IG 1 ↦
      B.ofContMDiffSection s (adTensorialOneFormsEquivSection η)) ''
    {η | (covariantDerivative (F := AdjointModule IG G) Θ).smoothFormalAdjoint
        (leviCivitaConnection I₀ M) (adTensorialOneFormsEquivSection η) = 0 ∧
      gaugeCurvature β (Θ + η.val) = gaugeCurvature β Θ ∧ adCenterProjection G P I₀ IG 1 η = 0}

/-- The elements of the slice are the classes of the smooth one-forms in the slice. -/
theorem mem_sobolevDerivedCurvatureSlice {a : B.sobolevSpace s} :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
    a ∈ sobolevDerivedCurvatureSlice β hΘ B s ↔ ∃ η : adTensorialForms G P I₀ IG 1,
      ((covariantDerivative (F := AdjointModule IG G) Θ).smoothFormalAdjoint
          (leviCivitaConnection I₀ M) (adTensorialOneFormsEquivSection η) = 0 ∧
        gaugeCurvature β (Θ + η.val) = gaugeCurvature β Θ ∧
          adCenterProjection G P I₀ IG 1 η = 0) ∧
      B.ofContMDiffSection s (adTensorialOneFormsEquivSection η) = a :=
  .rfl

/-- The class of a smooth one-form `η` is in the slice if and only if `Θ + η` is in Coulomb gauge
relative to `Θ`, with the curvature and the central part of `Θ`. -/
@[simp]
theorem ofContMDiffSection_mem_sobolevDerivedCurvatureSlice_iff {η : adTensorialForms G P I₀ IG 1} :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
    B.ofContMDiffSection s (adTensorialOneFormsEquivSection η) ∈
        sobolevDerivedCurvatureSlice β hΘ B s ↔
      (covariantDerivative (F := AdjointModule IG G) Θ).smoothFormalAdjoint
          (leviCivitaConnection I₀ M) (adTensorialOneFormsEquivSection η) = 0 ∧
        gaugeCurvature β (Θ + η.val) = gaugeCurvature β Θ ∧ adCenterProjection G P I₀ IG 1 η = 0 :=
  ((B.ofContMDiffSection_injective s).comp
    adTensorialOneFormsEquivSection.injective).mem_set_image

/-- The stabilizer of `Θ` preserves the derived curvature slice. -/
theorem sobolevGaugeTransform_mem_sobolevDerivedCurvatureSlice {u : gaugeGroup G P I₀ IG}
    (hu : u ∈ gaugeStabilizer Θ) {a : B.sobolevSpace s}
    (ha : a ∈ sobolevDerivedCurvatureSlice β hΘ B s) :
    sobolevGaugeTransform hΘ B s u a ∈ sobolevDerivedCurvatureSlice β hΘ B s := by
  obtain ⟨η, ⟨hη, hηF, hηp⟩, rfl⟩ := ha
  have hu' := inv_mem hu
  rw [sobolevGaugeTransform_ofContMDiffSection_of_mem_gaugeStabilizer hΘ B s hu,
    ofContMDiffSection_mem_sobolevDerivedCurvatureSlice_iff]
  refine ⟨(smoothFormalAdjoint_gaugePullback_eq_zero_iff_of_mem_gaugeStabilizer _ hΘ hu' η).2 hη,
    ?_, by rw [adCenterProjection_gaugePullback, hηp, map_zero]⟩
  -- The curvature is natural, and `Θ + Φ_u^* η` is the transform of `Θ + η`.
  have h := congrArg (SmoothForm.mpullback _ (contMDiff_gaugeMap
    (contMDiff_of_mem_gaugeGroup (u⁻¹).property))) hηF
  rwa [mpullback_gaugeCurvature, mpullback_gaugeCurvature, map_add, mem_gaugeStabilizer_iff.1 hu',
    ← coe_gaugePullback] at h

/-! ### Gauge equivalence on the slice -/

variable [PreconnectedSpace M] [IsIsometricSMul G (AdjointModule IG G)] [IG.Boundaryless]

/-- **Gauge equivalence on the derived curvature slice.** Let `Θ` be a connection form on a
principal bundle with compact structure group over a connected compact Riemannian manifold `M`, with
an `Ad`-invariant inner product on the Lie algebra, and let `dim M < 2 s`. Every neighbourhood `N`
of `0` in `H^s` contains an open neighbourhood `W` of `0` with the following properties.

* The stabilizer of `Θ` preserves the part of the slice in `W`.
* For `η` and `η'` in the slice and in `W`, a gauge transformation carries `Θ + η` to `Θ + η'` if
  and only if it fixes `Θ` and carries `η` to `η'`. For `η' = η` this describes the stabilizer of
  `Θ + η`. -/
theorem exists_isOpen_subset_forall_mem_sobolevDerivedCurvatureSlice_smul_add_eq_iff
    (hs : finrank ℝ (CoordinateSpace n) < 2 * s) {N : Set (B.sobolevSpace s)} (hN : N ∈ 𝓝 0) :
    ∃ W ⊆ N, IsOpen W ∧ 0 ∈ W ∧
      (∀ u ∈ gaugeStabilizer Θ, ∀ a ∈ W ∩ sobolevDerivedCurvatureSlice β hΘ B s,
        sobolevGaugeTransform hΘ B s u a ∈ W ∩ sobolevDerivedCurvatureSlice β hΘ B s) ∧
      ∀ η η' : adTensorialForms G P I₀ IG 1,
        B.ofContMDiffSection s (adTensorialOneFormsEquivSection η) ∈
          W ∩ sobolevDerivedCurvatureSlice β hΘ B s →
        B.ofContMDiffSection s (adTensorialOneFormsEquivSection η') ∈
          W ∩ sobolevDerivedCurvatureSlice β hΘ B s →
        ∀ u : gaugeGroup G P I₀ IG, u • (Θ + η.val) = Θ + η'.val ↔
          u ∈ gaugeStabilizer Θ ∧ u • η.val = η'.val := by
  have := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
  obtain ⟨U, hU, h, -⟩ :=
    exists_mem_nhds_forall_gaugeStabilizer_add_eq_and_mem_orbit_iff (P := P) hΘ B hs
  obtain ⟨W, hW, hW0, hWinv, hWU⟩ :=
    exists_isOpen_forall_sobolevGaugeTransform_mem_subset hΘ B s (inter_mem hU hN)
  refine ⟨W, fun a ha ↦ (hWU ha).2, hW, hW0, fun u hu a ha ↦ ⟨hWinv u hu a ha.1,
    sobolevGaugeTransform_mem_sobolevDerivedCurvatureSlice β hΘ B hu ha.2⟩, fun η η' hη hη' u ↦ ?_⟩
  have hcη := ((ofContMDiffSection_mem_sobolevDerivedCurvatureSlice_iff β hΘ B).1 hη.2).1
  have hcη' := ((ofContMDiffSection_mem_sobolevDerivedCurvatureSlice_iff β hΘ B).1 hη'.2).1
  have hfix (hu : u ∈ gaugeStabilizer Θ) :
      u • (Θ + η.val) = Θ + η'.val ↔ u • η.val = η'.val := by
    rw [← stabilizer_eq_gaugeStabilizer, MulAction.mem_stabilizer_iff] at hu
    rw [smul_add, hu, add_right_inj]
  exact ⟨fun hu ↦ have huΘ := ((h η (hWU hη.1).1 hcη).2 η' (hWU hη'.1).1 hcη').2 u hu
    ⟨huΘ, (hfix huΘ).1 hu⟩, fun hu ↦ (hfix hu.1).2 hu.2⟩

variable {β} in
omit [PreconnectedSpace M] in
/-- **Completeness of the derived curvature slice.** Let `Θ` be a connection form with central
curvature and `dim M < 2 s`. Every smooth connection `Θ + ζ` with the curvature of `Θ`, with
`p_𝔷 ζ = 0` and with `ζ` small in `H^s` is moved to a connection `Θ + η` with `η` in the slice and
small in `H^s` by `exp ξ`, for a section `ξ` of `ad P` with values in `𝔨_ss`. This is
`TauCeti.AssociatedBundle.eventually_exists_adCenterProjection_eq_zero_and_mpullback_gaugeMap_eq`
for the slice as a subset of `H^s`. -/
theorem eventually_exists_mem_sobolevDerivedCurvatureSlice_and_mpullback_gaugeMap_eq
    (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
    (hF : ∀ x v z, β ((gaugeCurvature β Θ).val x v) z = 0)
    (hs : finrank ℝ (CoordinateSpace n) < 2 * s) {V : Set (B.sobolevSpace s)} (hV : V ∈ 𝓝 0) :
    haveI : T2Space G := IG.t2Space_of_lieGroup ∞
    ∀ᶠ a in 𝓝 (0 : B.sobolevSpace s), ∀ ζ : adTensorialForms G P I₀ IG 1,
      B.ofContMDiffSection s (adTensorialOneFormsEquivSection ζ) = a →
      gaugeCurvature β (Θ + ζ.val) = gaugeCurvature β Θ → adCenterProjection G P I₀ IG 1 ζ = 0 →
      ∃ (ξ : adTensorialForms G P I₀ IG 0) (η : adTensorialForms G P I₀ IG 1),
        B.ofContMDiffSection s (adTensorialOneFormsEquivSection η) ∈
          V ∩ sobolevDerivedCurvatureSlice β hΘ B s ∧
        adCenterProjection G P I₀ IG 0 ξ = 0 ∧
        SmoothForm.mpullback
          (gaugeMap fun y ↦
            mulInvariantExp (I := IG) (G := G) (ξ.val.val y 0 : GroupLieAlgebra IG G))
          (contMDiff_gaugeMap ξ.val.contMDiff_apply_zero.mulInvariantExp)
          (Θ + ζ.val) = Θ + η.val := by
  have : T2Space G := IG.t2Space_of_lieGroup ∞
  filter_upwards [eventually_exists_adCenterProjection_eq_zero_and_mpullback_gaugeMap_eq hβ hΘ hF B
    hs hV] with a ha ζ hζa hζ hζp
  obtain ⟨ξ, η, hηV, hη, hηF, hξ, hηζ, hexp⟩ := ha ζ hζa hζ (by rw [hζp]; exact zero_mem _)
  exact ⟨ξ, η, ⟨hηV, (ofContMDiffSection_mem_sobolevDerivedCurvatureSlice_iff β hΘ B).2
    ⟨hη, hηF, hηζ.trans hζp⟩⟩, hξ, hexp⟩

end TauCeti.AssociatedBundle
