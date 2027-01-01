/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne.WeakWhitney
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge.FlatModuli
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Sobolev.SliceQuotient.OpenEmbedding
import TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge.InvariantForm
import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Sobolev.CurvatureLevel
import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Sobolev.SmoothTopology

/-!
# The Coulomb slice as a local model of the moduli space of connections with fixed curvature

Let `P → M` be a principal bundle with compact structure group over a compact Riemannian manifold,
with an `Ad`-invariant inner product on the Lie algebra, and let `ζ` be a tensorial two-form fixed
by all gauge transformations, for instance `0` or, over a surface, the harmonic representative of
the central curvature class of `P`. Let `Θ` be a smooth connection form with curvature `ζ`. The
smooth one-forms `η` with `d_Θ^* η = 0` for which `Θ + η` has curvature `ζ` and `η` is small in
`H^s`, `dim M < 2 s`, form a set `Z` with an action of the stabilizer of `Θ`. This file shows that
its quotient, with the topology of `H^s`, is homeomorphic to an open neighbourhood of the class of
`Θ` in the moduli space of smooth connections with curvature `ζ` modulo smooth gauge
transformations, with the `C^∞` topology. The connection `Θ` can be reducible, and the moduli space
need not be a manifold near its class.

The set `Z` is a slice in the space `T` of connections of class `H^s` with curvature `ζ`, so
`Z / Stab Θ` is open in the quotient of `T` by Sobolev gauge transformations. This embedding factors
through the moduli space of smooth connections, which maps continuously and injectively to the
quotient of `T`. The first factor is continuous because on `Z` the `H^s` topology is the `C^∞`
topology, by the elliptic bootstrap. No comparison of holonomies is needed, so the argument also
applies when `ζ ≠ 0` and when `M` is not connected.

## Main results

* `exists_isOpenEmbedding_curvatureModuli_smoothFormalAdjoint_eq_zero`, in the namespace
  `TauCeti.AssociatedBundle`: the local model.

## References

* S. K. Donaldson and P. B. Kronheimer, *The Geometry of Four-Manifolds*, Oxford University Press,
  1990, §4.2.1 and §4.2.2 (slices for the action of the gauge group and local models of moduli
  spaces).
* J. Huebschmann, *The singularities of Yang–Mills connections for bundles on a surface. I. The
  local model*, Math. Z. 220 (1995), 595–609, arXiv:dg-ga/9411006, §2.
-/

public section

noncomputable section

open Bundle Module Set TauCeti Topology
open scoped Manifold ContDiff TauCeti.ManifoldWeakWhitney
open TauCeti.Lie (AdjointModule)
open CovariantDerivative (leviCivitaConnection)

namespace TauCeti.AssociatedBundle

open PrincipalBundle SmoothBundleForm

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν]
  {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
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
  (A : SquareChartPartition ι 𝓘(ℝ, CoordinateSpace n) (AdjointModule IG G →L[ℝ] ℝ)
    (fun x ↦ AdjointBundle IG G P x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  (B : SquareChartPartition κ 𝓘(ℝ, CoordinateSpace n)
    ((CoordinateSpace n →L[ℝ] AdjointModule IG G) →L[ℝ] ℝ)
    (fun x : M ↦ (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] AdjointBundle IG G P x) →L[ℝ]
      DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  {s t : ℝ}

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty
  IsContMDiffRiemannianBundle.tangentOneOfInfty

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)


omit [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsIsometricSMul G (AdjointModule IG G)] in
/-- The smooth connections `Θ + η` and `Θ + η'` are related by a Sobolev gauge transformation if and
only if they are related by a smooth gauge transformation. -/
private theorem ofContMDiffSection_mem_orbit_iff (hs : finrank ℝ (CoordinateSpace n) < 2 * s)
    {η η' : adTensorialForms G P I₀ IG 1} :
    B.ofContMDiffSection s (adTensorialOneFormsEquivSection η) ∈
        MulAction.orbit (sobolevGaugeTransformationGroup hΘ A B hs)
          (B.ofContMDiffSection s (adTensorialOneFormsEquivSection η')) ↔
      Θ + η.val ∈ MulAction.orbit (gaugeGroup G P I₀ IG) (Θ + η'.val) := by
  constructor
  · rintro ⟨g, hg⟩
    exact mem_orbit_gaugeGroup_of_mem_sobolevGaugeTransformationGroup hΘ A B g.property hg
  · rintro ⟨u, hu⟩
    have h := (sobolevGaugeAction_apply_ofContMDiffSection_eq_iff hΘ A B (hs := hs)
      (u := ⟨u.val, gaugeGroup_le_sobolevGaugeGroup A _ u.property⟩)).2 ⟨u.property,
        Subtype.ext ((coe_gaugeTransform hΘ _ _).trans (sub_eq_of_eq_add' hu))⟩
    exact ⟨_, h⟩

/-- A smooth connection form `α` with curvature `ζ` as a connection of class `H^s` with curvature
`ζ`: the class in `H^s` of the one-form `α - Θ` with values in `ad P`. -/
private def sobolevCurvatureLevelOfSmooth
    (C : SquareChartPartition ν I₀ ((CoordinateSpace n [⋀^Fin 2]→L[ℝ] AdjointModule IG G) →L[ℝ] ℝ)
      (fun x : M ↦ (TangentSpace I₀ x [⋀^Fin 2]→L[ℝ] AdjointBundle IG G P x) →L[ℝ]
        DensityBundle I₀ M x))
    (hs : finrank ℝ (CoordinateSpace n) < 2 * s) (ht : t + 1 ≤ s)
    {ζ : adTensorialForms G P I₀ IG 2} (hζ : ∀ u : gaugeGroup G P I₀ IG, u • ζ.val = ζ.val)
    (α : curvatureLevel G P I₀ IG β hζ) : sobolevCurvatureLevel hβ hΘ A B C hs ht
      (forall_smul_eq_self_iff_forall_gaugePullback_eq_self.1 hζ) :=
  ⟨B.ofContMDiffSection s (adTensorialOneFormsEquivSection ⟨α.val - Θ, mem_adTensorialForms.2
      (((mem_curvatureLevel_iff hζ).1 α.property).1.isAdTensorialForm_sub hΘ)⟩),
    (mem_sobolevCurvatureLevel_iff hβ hΘ A B C hs ht _).2 <|
      (sobolevCurvature_ofContMDiffSection_eq_iff hβ hΘ B C hs ht _ _).2 <| by
        rw [add_sub_cancel, ((mem_curvatureLevel_iff hζ).1 α.property).2]⟩

omit [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)] in
/-- The connection of class `H^s` defined by `α = Θ + η` is the class of `η`. -/
private theorem coe_sobolevCurvatureLevelOfSmooth
    (C : SquareChartPartition ν I₀ ((CoordinateSpace n [⋀^Fin 2]→L[ℝ] AdjointModule IG G) →L[ℝ] ℝ)
      (fun x : M ↦ (TangentSpace I₀ x [⋀^Fin 2]→L[ℝ] AdjointBundle IG G P x) →L[ℝ]
        DensityBundle I₀ M x))
    (hs : finrank ℝ (CoordinateSpace n) < 2 * s) (ht : t + 1 ≤ s)
    {ζ : adTensorialForms G P I₀ IG 2} (hζ : ∀ u : gaugeGroup G P I₀ IG, u • ζ.val = ζ.val)
    {α : curvatureLevel G P I₀ IG β hζ} {η : adTensorialForms G P I₀ IG 1}
    (h : α.val = Θ + η.val) :
    (sobolevCurvatureLevelOfSmooth hβ hΘ A B C hs ht hζ α).val =
      B.ofContMDiffSection s (adTensorialOneFormsEquivSection η) :=
  congrArg (fun η ↦ B.ofContMDiffSection s (adTensorialOneFormsEquivSection η))
    (Subtype.ext (sub_eq_of_eq_add' h))

omit [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)] in
/-- The map from smooth connections to connections of class `H^s` is continuous. -/
private theorem continuous_sobolevCurvatureLevelOfSmooth
    (C : SquareChartPartition ν I₀ ((CoordinateSpace n [⋀^Fin 2]→L[ℝ] AdjointModule IG G) →L[ℝ] ℝ)
      (fun x : M ↦ (TangentSpace I₀ x [⋀^Fin 2]→L[ℝ] AdjointBundle IG G P x) →L[ℝ]
        DensityBundle I₀ M x))
    (hs : finrank ℝ (CoordinateSpace n) < 2 * s) (ht : t + 1 ≤ s)
    {ζ : adTensorialForms G P I₀ IG 2} (hζ : ∀ u : gaugeGroup G P I₀ IG, u • ζ.val = ζ.val) :
    Continuous (sobolevCurvatureLevelOfSmooth hβ hΘ A B C hs ht hζ) :=
  ((continuous_ofContMDiffSection_adTensorialOneFormsEquivSection B s).comp
    ((SmoothForm.continuous_sub_weakWhitney.comp
      (continuous_subtypeVal.prodMk continuous_const)).subtype_mk _)).subtype_mk _

omit [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)] in
/-- Smooth connections are related by a Sobolev gauge transformation if and only if they are related
by a smooth gauge transformation. -/
private theorem sobolevCurvatureLevelOfSmooth_mem_orbit_iff
    (C : SquareChartPartition ν I₀ ((CoordinateSpace n [⋀^Fin 2]→L[ℝ] AdjointModule IG G) →L[ℝ] ℝ)
      (fun x : M ↦ (TangentSpace I₀ x [⋀^Fin 2]→L[ℝ] AdjointBundle IG G P x) →L[ℝ]
        DensityBundle I₀ M x))
    (hs : finrank ℝ (CoordinateSpace n) < 2 * s) (ht : t + 1 ≤ s)
    {ζ : adTensorialForms G P I₀ IG 2} (hζ : ∀ u : gaugeGroup G P I₀ IG, u • ζ.val = ζ.val)
    (α α' : curvatureLevel G P I₀ IG β hζ) :
    sobolevCurvatureLevelOfSmooth hβ hΘ A B C hs ht hζ α ∈
        MulAction.orbit (sobolevGaugeTransformationGroup hΘ A B hs)
          (sobolevCurvatureLevelOfSmooth hβ hΘ A B C hs ht hζ α') ↔
      α ∈ MulAction.orbit (gaugeGroup G P I₀ IG) α' := by
  rw [SubMulAction.mem_orbit_subMul_iff, SubMulAction.mem_orbit_subMul_iff]
  exact (ofContMDiffSection_mem_orbit_iff hΘ A B hs).trans (by
    rw [add_sub_cancel, add_sub_cancel])

/-- A slice, for the stabilizer of `Θ`, in the connections of class `H^s` with the curvature `ζ` of
`Θ` is a local model of the moduli space of smooth connections with curvature `ζ`, if it consists
of smooth connections in Coulomb gauge relative to `Θ`. -/
private theorem exists_isOpenEmbedding_curvatureModuli_of_isSliceIn [SecondCountableTopology G]
    (C : SquareChartPartition ν I₀ ((CoordinateSpace n [⋀^Fin 2]→L[ℝ] AdjointModule IG G) →L[ℝ] ℝ)
      (fun x : M ↦ (TangentSpace I₀ x [⋀^Fin 2]→L[ℝ] AdjointBundle IG G P x) →L[ℝ]
        DensityBundle I₀ M x))
    (hs : finrank ℝ (CoordinateSpace n) < 2 * s) (ht : t + 1 ≤ s)
    {ζ : adTensorialForms G P I₀ IG 2} (hζ : ∀ u : gaugeGroup G P I₀ IG, u • ζ.val = ζ.val)
    {Z : SubMulAction (MulAction.stabilizer (sobolevGaugeTransformationGroup hΘ A B hs)
      (0 : B.sobolevSpace s)) (B.sobolevSpace s)}
    (hslice : Z.IsSliceIn (sobolevCurvatureLevel hβ hΘ A B C hs ht
      (forall_smul_eq_self_iff_forall_gaugePullback_eq_self.1 hζ)))
    {η : Z → adTensorialForms G P I₀ IG 1}
    (hη : haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
      ∀ a, (covariantDerivative (F := AdjointModule IG G) Θ).smoothFormalAdjoint
        (leviCivitaConnection I₀ M) (adTensorialOneFormsEquivSection (η a)) = 0)
    (hηF : ∀ a, gaugeCurvature β (Θ + (η a).val) = ζ)
    (hηa : ∀ a, B.ofContMDiffSection s (adTensorialOneFormsEquivSection (η a)) = a) :
    ∃ φ : MulAction.orbitRel.Quotient (MulAction.stabilizer
        (sobolevGaugeTransformationGroup hΘ A B hs) (0 : B.sobolevSpace s)) Z →
          curvatureModuli G P I₀ IG β hζ,
      IsOpenEmbedding φ ∧ ∀ (a : Z) (α : curvatureLevel G P I₀ IG β hζ)
        (η : adTensorialForms G P I₀ IG 1), α.val = Θ + η.val →
        B.ofContMDiffSection s (adTensorialOneFormsEquivSection η) = a →
        φ (Quotient.mk'' a) = Quotient.mk'' α := by
  -- The smooth connection `σ a = Θ + η a` representing a point `a` of the slice.
  let σ (a : Z) : curvatureLevel G P I₀ IG β hζ := ⟨Θ + (η a).val, (mem_curvatureLevel_iff hζ).2
    ⟨hΘ.add_isAdTensorialForm (mem_adTensorialForms.1 (η a).property), hηF a⟩⟩
  have hηc : Continuous η := continuous_of_continuous_ofContMDiffSection_of_gaugeCurvature_eq hβ hΘ
    B hs hη hηF (continuous_subtypeVal.congr fun a ↦ (hηa a).symm)
  have hσ : Continuous σ := ((SmoothForm.continuous_sub_weakWhitney.comp
    ((continuous_subtypeVal.comp hηc).prodMk (continuous_const (y := -Θ)))).congr fun a ↦
      (sub_neg_eq_add _ _).trans (add_comm _ _)).subtype_mk _
  refine (hslice.exists_isOpenEmbedding_of_continuous_lift
    (continuous_sobolevCurvatureLevelOfSmooth hβ hΘ A B C hs ht hζ)
    (sobolevCurvatureLevelOfSmooth_mem_orbit_iff hβ hΘ A B C hs ht hζ) hσ fun a ↦
      (coe_sobolevCurvatureLevelOfSmooth hβ hΘ A B C hs ht hζ rfl).trans (hηa a)).imp fun φ h ↦
    ⟨h.1, fun a α η hα ha ↦ h.2 a α ?_⟩
  exact (coe_sobolevCurvatureLevelOfSmooth hβ hΘ A B C hs ht hζ hα).trans ha

include hβ in
/-- **The Coulomb slice is a local model of the moduli space of connections with fixed curvature.**
Let `ζ` be a two-form fixed by all gauge transformations and `Θ` a connection form with curvature
`ζ` on a principal bundle with compact structure group over a compact Riemannian manifold `M`, and
`dim M < 2 s`. There is an open neighbourhood `U` of `0` in `H^s` such that the set `Z` of the
smooth `η` in `U` with `d_Θ^* η = 0` for which `Θ + η` has curvature `ζ` is invariant under the
stabilizer of `Θ`, only elements of this stabilizer carry points of `Z` into `Z`, and `η ↦ [Θ + η]`
induces an open embedding of its quotient, with the topology of `H^s`, into the moduli space of
smooth connections with curvature `ζ`, with the `C^∞` topology. Since `0 ∈ Z`, the image is an open
neighbourhood of the class of `Θ`. -/
theorem exists_isOpenEmbedding_curvatureModuli_smoothFormalAdjoint_eq_zero [CompactSpace G]
    (hs : finrank ℝ (CoordinateSpace n) < 2 * s)
    {ζ : SmoothForm ((𝓘(ℝ, CoordinateSpace n)).prod IG) (ManifoldTotalSpace G P) EG 2}
    (hζ : ∀ u : gaugeGroup G P I₀ IG, u • ζ = ζ) (hF : gaugeCurvature β Θ = ζ) :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
    ∃ U : Set (B.sobolevSpace s), IsOpen U ∧ 0 ∈ U ∧
      ∃ Z : SubMulAction (MulAction.stabilizer (sobolevGaugeTransformationGroup hΘ A B hs)
          (0 : B.sobolevSpace s)) (B.sobolevSpace s),
        (Z : Set (B.sobolevSpace s)) = U ∩ (fun η : adTensorialForms G P I₀ IG 1 ↦
          B.ofContMDiffSection s (adTensorialOneFormsEquivSection η)) ''
            {η | (covariantDerivative (F := AdjointModule IG G) Θ).smoothFormalAdjoint
                (leviCivitaConnection I₀ M) (adTensorialOneFormsEquivSection η) = 0 ∧
              gaugeCurvature β (Θ + η.val) = ζ} ∧
        (∀ g : sobolevGaugeTransformationGroup hΘ A B hs, ∀ y ∈ Z, g • y ∈ Z →
          g ∈ MulAction.stabilizer (sobolevGaugeTransformationGroup hΘ A B hs)
            (0 : B.sobolevSpace s)) ∧
        ∃ φ : MulAction.orbitRel.Quotient (MulAction.stabilizer
            (sobolevGaugeTransformationGroup hΘ A B hs) (0 : B.sobolevSpace s)) Z →
              curvatureModuli G P I₀ IG β hζ,
          IsOpenEmbedding φ ∧ ∀ (a : Z) (α : curvatureLevel G P I₀ IG β hζ)
            (η : adTensorialForms G P I₀ IG 1), α.val = Θ + η.val →
            B.ofContMDiffSection s (adTensorialOneFormsEquivSection η) = a →
            φ (Quotient.mk'' a) = Quotient.mk'' α := by
  have := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
  have := IG.secondCountableTopology
  have : SecondCountableTopology G := ChartedSpace.secondCountable_of_sigmaCompact HG G
  obtain ⟨_, ⟨C⟩⟩ := exists_squareChartPartition (I := I₀)
    (F := (CoordinateSpace n [⋀^Fin 2]→L[ℝ] AdjointModule IG G) →L[ℝ] ℝ)
    (V := fun x : M ↦ (TangentSpace I₀ x [⋀^Fin 2]→L[ℝ] AdjointBundle IG G P x) →L[ℝ]
      DensityBundle I₀ M x)
  have ht : s - 1 + 1 ≤ s := (sub_add_cancel s 1).le
  obtain rfl : (adCurvature hβ hΘ).val = ζ := (coe_adCurvature hβ hΘ).trans hF
  obtain ⟨U, hU, h0U, Z, hZ, hslice⟩ :=
    exists_isSliceIn_smoothFormalAdjoint_eq_zero_and_gaugeCurvature_eq hβ hΘ A B C hs ht fun a ↦
      mem_sobolevCurvatureLevel_iff hβ hΘ A B C hs ht
        (forall_smul_eq_self_iff_forall_gaugePullback_eq_self.1 hζ)
  rw [hF] at hZ
  choose η hη hηa using fun a : Z ↦ (hZ.subset a.property).2
  exact ⟨U, hU, h0U, Z, hZ, hslice.mem_of_smul_mem,
    exists_isOpenEmbedding_curvatureModuli_of_isSliceIn hβ hΘ A B C hs ht hζ hslice
      (fun a ↦ (hη a).1) (fun a ↦ (hη a).2) hηa⟩

end TauCeti.AssociatedBundle
