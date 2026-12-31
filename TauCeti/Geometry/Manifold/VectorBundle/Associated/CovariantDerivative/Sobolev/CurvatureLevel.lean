/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Sobolev.TransformationGroup
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Sobolev.WeaklyFlat
import TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge.InvariantForm
import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Sobolev.Gauge.Invariance.Curvature

/-!
# Connections of Sobolev class with prescribed gauge-invariant curvature

Let `P` be a principal `G`-bundle over a compact manifold `M`, with an `Ad`-invariant inner product
on the Lie algebra of `G`, let `Θ` be a smooth connection form on `P` and `dim M < 2 s`. For a
smooth tensorial two-form `ζ` which is fixed by all smooth gauge transformations, this file defines
the set of connections `Θ + a` of class `H^s` with curvature `ζ`, with the action of the group
`TauCeti.AssociatedBundle.sobolevGaugeTransformationGroup`. For `ζ = 0` these are the weakly flat
connections (`TauCeti.AssociatedBundle.sobolevCurvatureLevel_eq_weaklyFlatConnections`). The
quotient is the moduli space of connections of class `H^s` with curvature `ζ`.

The values of `ζ` are then central in the Lie algebra
(`TauCeti.PrincipalBundle.apply_mem_center_of_forall_gaugePullback_eq_self`). Conversely, if `G` is
connected, every `ζ` with central values is allowed
(`TauCeti.PrincipalBundle.forall_gaugePullback_eq_self_iff_forall_apply_mem_center`). If `G` is not
connected, its adjoint action on the centre of the Lie algebra can be nontrivial, as for `O(2)`, and
then a gauge transformation can change a central curvature form. Over a closed oriented surface, the
harmonic representative of the central curvature class is gauge invariant for every `G`
(`TauCeti.PrincipalBundle.gaugePullback_eq_self_of_baseFormSMul_mem_adCenterCurvatureLevel`).

## Main definitions

* `TauCeti.AssociatedBundle.sobolevCurvatureLevel`: the connections of class `H^s` with curvature
  `ζ`, as an invariant subset.

## Main results

* `TauCeti.AssociatedBundle.sobolevCurvature_sobolevGaugeTransform_eq`: smooth gauge transformations
  preserve the connections of class `H^s` with curvature `ζ`.

## References

* M. F. Atiyah and R. Bott, *The Yang–Mills equations over Riemann surfaces*, Philos. Trans.
  Roy. Soc. London Ser. A 308 (1983), 523–615, Sections 6 and 14.
-/

public section

noncomputable section

open Bundle Module Set TauCeti
open scoped Manifold ContDiff Topology
open TauCeti.Lie (AdjointModule)

namespace TauCeti.AssociatedBundle

open PrincipalBundle SmoothBundleForm

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν]
  {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  {EG : Type*} [NormedAddCommGroup EG] [InnerProductSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  [IsIsometricSMul G (AdjointModule IG G)] [IG.Boundaryless]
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

/-- **Smooth gauge transformations preserve the connections of class `H^s` with curvature `ζ`**, for
a smooth tensorial two-form `ζ` fixed by all smooth gauge transformations. -/
theorem sobolevCurvature_sobolevGaugeTransform_eq
    (hs : finrank ℝ (CoordinateSpace n) < 2 * s) (ht : t + 1 ≤ s)
    {ζ : adTensorialForms G P I₀ IG 2} (hζ : ∀ u : gaugeGroup G P I₀ IG, gaugePullback u ζ = ζ)
    (u : gaugeGroup G P I₀ IG) {a : B.sobolevSpace s}
    (ha : sobolevCurvature hβ hΘ B C hs ht a = C.ofContMDiffSection t
      (adTensorialFormsEquivAdjointBundleForms G P I₀ IG 2 ζ).toContMDiffSection) :
    sobolevCurvature hβ hΘ B C hs ht (sobolevGaugeTransform hΘ B s u a) = C.ofContMDiffSection t
      (adTensorialFormsEquivAdjointBundleForms G P I₀ IG 2 ζ).toContMDiffSection := by
  -- The smooth connections with curvature `ζ` are dense in those of class `H^s`.
  have hcl := closure_ofContMDiffSection_gaugeCurvature_eq hβ hΘ B C hs ht
    fun x v ↦ (Lie.mem_center_iff_of_eq_lie hβ).1
      (apply_mem_center_of_forall_gaugePullback_eq_self hζ x v)
  refine hcl.subset (map_mem_closure (continuous_sobolevGaugeTransform hΘ B s u) (hcl.superset ha)
    ?_)
  rintro _ ⟨η, hη, rfl⟩
  refine ⟨gaugeTransform hΘ u η, ?_, (sobolevGaugeTransform_ofContMDiffSection hΘ B s u η).symm⟩
  rw [mem_ofPred_eq] at hη ⊢
  rw [add_coe_gaugeTransform, gaugeGroup_smul_def, ← mpullback_gaugeCurvature, hη,
    ← coe_gaugePullback, hζ]

/-- **The connections of class `H^s` with curvature `ζ`**, `dim M < 2 s`: the one-forms `a` of class
`H^s` with values in `ad P` for which the curvature of `Θ + a`, in a Sobolev space of order
`t ≤ s - 1`, is a given smooth tensorial two-form `ζ` fixed by all smooth gauge transformations.
They are preserved by the action of `sobolevGaugeTransformationGroup`. -/
def sobolevCurvatureLevel (hs : finrank ℝ (CoordinateSpace n) < 2 * s) (ht : t + 1 ≤ s)
    {ζ : adTensorialForms G P I₀ IG 2} (hζ : ∀ u : gaugeGroup G P I₀ IG, gaugePullback u ζ = ζ) :
    SubMulAction (sobolevGaugeTransformationGroup hΘ A B hs) (B.sobolevSpace s) where
  carrier := {a | sobolevCurvature hβ hΘ B C hs ht a = C.ofContMDiffSection t
    (adTensorialFormsEquivAdjointBundleForms G P I₀ IG 2 ζ).toContMDiffSection}
  smul_mem' g := by
    refine sobolevGaugeTransformationGroup_induction hΘ A B hs (p := fun g ↦ ∀ {a},
      sobolevCurvature hβ hΘ B C hs ht a = C.ofContMDiffSection t
        (adTensorialFormsEquivAdjointBundleForms G P I₀ IG 2 ζ).toContMDiffSection →
      sobolevCurvature hβ hΘ B C hs ht (g a) = C.ofContMDiffSection t
        (adTensorialFormsEquivAdjointBundleForms G P I₀ IG 2 ζ).toContMDiffSection)
      (fun ξ a ha ↦ ?_) (fun u a ha ↦ ?_) (fun _ _ hg hh _ ha ↦ hg (hh ha)) g.property
    · rw [CovariantDerivative.sobolevGaugeExpHomeomorph_apply]
      exact (sobolevCurvature_sobolevGaugeExp_eq_iff hβ hΘ A B C hs ht
        (fun x v ↦ (Lie.mem_center_iff_of_eq_lie hβ).1
          (apply_mem_center_of_forall_gaugePullback_eq_self hζ x v)) ξ a).2 ha
    · rw [sobolevGaugeHomeomorph_apply]
      exact sobolevCurvature_sobolevGaugeTransform_eq hβ hΘ B C hs ht hζ u ha

/-- `Θ + a` belongs to the level of `ζ` if and only if its curvature is `ζ`. -/
@[simp]
theorem mem_sobolevCurvatureLevel_iff (hs : finrank ℝ (CoordinateSpace n) < 2 * s) (ht : t + 1 ≤ s)
    {ζ : adTensorialForms G P I₀ IG 2} (hζ : ∀ u : gaugeGroup G P I₀ IG, gaugePullback u ζ = ζ)
    {a : B.sobolevSpace s} :
    a ∈ sobolevCurvatureLevel hβ hΘ A B C hs ht hζ ↔
      sobolevCurvature hβ hΘ B C hs ht a = C.ofContMDiffSection t
        (adTensorialFormsEquivAdjointBundleForms G P I₀ IG 2 ζ).toContMDiffSection :=
  Iff.rfl

variable (hs : finrank ℝ (CoordinateSpace n) < 2 * s) (ht : t + 1 ≤ s)
  {ζ : adTensorialForms G P 𝓘(ℝ, CoordinateSpace n) IG 2}
  (hζ : ∀ u : gaugeGroup G P 𝓘(ℝ, CoordinateSpace n) IG, gaugePullback u ζ = ζ)

/-- The action of `sobolevGaugeTransformationGroup` on the level of `ζ`, stated separately because
its search is slow for Sobolev spaces. It is reducible, so that it agrees with
`SubMulAction.mulAction` in instance search. -/
@[reducible]
instance instMulActionSobolevCurvatureLevel :
    MulAction (sobolevGaugeTransformationGroup hΘ A B hs)
      (sobolevCurvatureLevel hβ hΘ A B C hs ht hζ) :=
  SubMulAction.mulAction _

/-- The scalar multiplication underlying `instMulActionSobolevCurvatureLevel`, as a shortcut for
instance search. -/
@[reducible]
instance instSMulSobolevCurvatureLevel :
    SMul (sobolevGaugeTransformationGroup hΘ A B hs)
      (sobolevCurvatureLevel hβ hΘ A B C hs ht hζ) :=
  (instMulActionSobolevCurvatureLevel hβ hΘ A B C hs ht hζ).toSMul

/-- Each element of `sobolevGaugeTransformationGroup` acts continuously on the level of `ζ`. -/
instance instContinuousConstSMulSobolevCurvatureLevel :
    ContinuousConstSMul (sobolevGaugeTransformationGroup hΘ A B hs)
      (sobolevCurvatureLevel hβ hΘ A B C hs ht hζ) :=
  ⟨fun g ↦ (g.val.continuous.comp continuous_subtypeVal).subtype_mk _⟩

end TauCeti.AssociatedBundle
