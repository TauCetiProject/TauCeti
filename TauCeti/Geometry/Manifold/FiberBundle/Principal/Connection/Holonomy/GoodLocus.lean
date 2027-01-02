/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.RepresentationSpace.GoodLocus.Quotient
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Holonomy.Homeomorph
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge.IneffectiveKernel
import TauCeti.AlgebraicTopology.UniversalCover.FiniteGeneration
import TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge.Stabilizer.Finite
import TauCeti.Geometry.Manifold.Instances.Comap.Basic

/-!
# The smooth moduli space of flat connections over a surface

Let `P → B` be a smooth principal `G`-bundle over a compact connected manifold without boundary, let
`𝔤` be the Lie algebra of `G`, and let `y₀` be a point of `P` over `b₀`. The moduli
space `TauCeti.PrincipalBundle.flatModuli` of flat connections on `P` modulo gauge transformations
is homeomorphic, by the holonomy, to an open subset of `Hom(π₁(B, b₀), G) / G`. Its **good locus**
(`TauCeti.PrincipalBundle.flatGoodLocus`) is the set of the classes whose holonomy representation
has centralizer the centre `Z(G)`.

For connected `G` the constant gauge transformations with values in `Z(G)` fix every connection.
Over a base of positive dimension they are the only ones which do, and the good locus consists of
the classes of the flat connections `A` which are fixed by no other gauge transformation
(`TauCeti.PrincipalBundle.mk_mem_flatGoodLocus_iff`). So the stabilizer of `A` in the gauge group,
modulo the gauge transformations acting trivially, is trivial. In particular, over a base of
positive dimension, the good locus does not depend on `y₀`.

Let `G` be compact, connected or not. Then the good locus is open in the moduli space
(`TauCeti.PrincipalBundle.isOpen_flatGoodLocus`). Let moreover the fundamental group of `B` be that
of the closed orientable surface of genus `g`, given by an isomorphism
`TauCeti.SurfaceGroup.Orientable g 0 ≃* π₁(B, b₀)`. Then the good locus is a smooth manifold
(`TauCeti.PrincipalBundle.flatGoodLocusChartedSpace`,
`TauCeti.PrincipalBundle.isManifold_flatGoodLocus`). For `g ≠ 0` and a nonempty good locus its
dimension is

`(2g - 2) dim 𝔤 + 2 dim 𝔤^G`,

where `𝔤^G` is the space of the vectors fixed by the adjoint action, which is the centre of `𝔤` if
`G` is connected
(`TauCeti.PrincipalBundle.finrank_homGoodModuliModelSpace_of_nonempty_flatGoodLocus`). Its tangent
space at the class of a connection with holonomy `ρ` is the first cohomology `H¹(π₁(B, b₀); 𝔤_Ad ρ)`
(`TauCeti.PrincipalBundle.flatGoodLocusTangentEquiv`). The smooth structure is that of the moduli
space of good representations (`TauCeti.Lie.homGoodModuliChartedSpace`), pulled back along the
holonomy map.

The topology of the moduli space is the quotient of the weak Whitney topology on flat connection
forms.

## Main definitions

* `TauCeti.PrincipalBundle.flatGoodLocus`: the good locus.
* `TauCeti.PrincipalBundle.flatGoodLocusHolonomy`: the holonomy map to the moduli space of good
  representations.
* `TauCeti.PrincipalBundle.flatGoodLocusChartedSpace`: the smooth atlas.
* `TauCeti.PrincipalBundle.flatGoodLocusTangentEquiv`: the tangent spaces as first cohomology
  groups.

## Main results

* `TauCeti.PrincipalBundle.mk_mem_flatGoodLocus_iff`: over a base of positive dimension, the good
  locus in terms of stabilizers in the gauge group.
* `TauCeti.PrincipalBundle.isOpen_flatGoodLocus`: the good locus is open in the moduli space.
* `TauCeti.PrincipalBundle.isManifold_flatGoodLocus`: the good locus is a smooth manifold.
* `TauCeti.PrincipalBundle.isLocalDiffeomorph_flatGoodLocusHolonomy`: the holonomy map is a local
  diffeomorphism.
* `TauCeti.PrincipalBundle.finrank_homGoodModuliModelSpace_of_nonempty_flatGoodLocus`: the dimension
  of the good locus, for `g ≠ 0` and a nonempty good locus.

## References

* M. F. Atiyah and R. Bott, *The Yang–Mills equations over Riemann surfaces*, Philos. Trans.
  Roy. Soc. London Ser. A 308 (1983), 523–615, Section 6.
* W. M. Goldman, *The symplectic nature of fundamental groups of surfaces*, Advances in
  Mathematics 54 (1984), 200–225, §1.
* J. Huebschmann, *The singularities of Yang–Mills connections for bundles on a surface. I. The
  local model*, Math. Z. 220 (1995), 595–609, arXiv:dg-ga/9411006, §2 (Theorem 2.33, the local
  model at a connection as a quotient by its stabilizer).
-/

public section

noncomputable section

open Bundle Function Manifold Module Set Topology
open scoped ContDiff Manifold TauCeti.ManifoldWeakWhitney TauCeti.PointwiseTopology

namespace TauCeti.PrincipalBundle

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {B G : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG]
  {b₀ : B} [FiniteDimensional ℝ EB]
  [FiniteDimensional ℝ EG] [IB.Boundaryless] [IG.Boundaryless]
  {β : EG →L[ℝ] EG →L[ℝ] EG} (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
  {y₀ : ManifoldTotalSpace G P} (hy₀ : ManifoldTotalSpace.proj G P y₀ = b₀)

/-! ### The good locus -/

variable (IB IG y₀) in
/-- The **good locus** of the moduli space of flat connections: the classes whose holonomy
representation has centralizer the centre of `G`. -/
def flatGoodLocus : Set (flatModuli G P IB IG hβ) :=
  flatModuliHolonomy IB IG hβ y₀ hy₀ ⁻¹'
    range (homGoodLocus G (FundamentalGroup B b₀)).toConjugacyClass

/-- The class of a flat connection is in the good locus exactly when its holonomy representation is
in the good locus of the representations. -/
@[simp]
theorem mk_mem_flatGoodLocus_iff_flatHolonomy_mem {A : flatConnectionForms G P IB IG hβ} :
    (Quotient.mk'' A : flatModuli G P IB IG hβ) ∈ flatGoodLocus IB IG hβ y₀ hy₀ ↔
      flatHolonomy hβ y₀ hy₀ A ∈ homGoodLocus G (FundamentalGroup B b₀) := by
  rw [flatGoodLocus, mem_preimage, flatModuliHolonomy_mk,
    SubMulAction.conjugacyClass_mem_range_toConjugacyClass_iff]

/-- **The good locus consists of the classes of the flat connections with the smallest possible
stabilizer**, that is, fixed only by the gauge transformations which fix every connection. The
structure group is connected, and the base has positive dimension. -/
theorem mk_mem_flatGoodLocus_iff [PreconnectedSpace G] [PathConnectedSpace B] [T2Space B]
    [SigmaCompactSpace B] [Nontrivial EB] {A : flatConnectionForms G P IB IG hβ} :
    (Quotient.mk'' A : flatModuli G P IB IG hβ) ∈ flatGoodLocus IB IG hβ y₀ hy₀ ↔
      gaugeStabilizer (A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1) =
        gaugeIneffectiveKernel G P IB IG := by
  obtain ⟨hA, hF⟩ := (mem_flatConnectionForms_iff hβ).1 A.property
  have hp := WithHorizontalLeafTopology.isQuotientCoveringMap_proj hA hF
  rw [mk_mem_flatGoodLocus_iff_flatHolonomy_mem, mem_homGoodLocus_iff,
    flatHolonomy_eq_holonomy hβ hy₀ A hp,
    ← hA.range_evalGaugeStabilizer_eq_centralizer_range_holonomy hp hy₀]
  constructor
  · refine fun h ↦ le_antisymm (fun u hu ↦ ?_) (gaugeIneffectiveKernel_le_gaugeStabilizer hA)
    -- An element of the stabilizer is in the ineffective kernel as soon as its value at `y₀` is
    -- central.
    exact (hA.mem_gaugeIneffectiveKernel_iff_apply_mem_centralizer hu y₀).2
      (Subgroup.center_le_centralizer _ (h ⟨⟨u, hu⟩, evalGaugeStabilizer_apply _ _ _⟩))
  · rintro h _ ⟨u, rfl⟩
    obtain ⟨c, hc, hu⟩ := mem_gaugeIneffectiveKernel_iff_exists_mem_center.1 (h.le u.property)
    rw [evalGaugeStabilizer_apply, hu]
    exact hc

variable (IB IG y₀) in
/-- The holonomy map from the good locus of the moduli space of flat connections to the moduli space
of good representations. -/
def flatGoodLocusHolonomy (c : flatGoodLocus IB IG hβ y₀ hy₀) :
    Lie.homGoodModuli G (FundamentalGroup B b₀) :=
  (Equiv.ofInjective _ (homGoodLocus G _).toConjugacyClass_injective).symm
    ⟨flatModuliHolonomy IB IG hβ y₀ hy₀ c, c.property⟩

@[simp]
theorem toConjugacyClass_flatGoodLocusHolonomy (c : flatGoodLocus IB IG hβ y₀ hy₀) :
    (homGoodLocus G _).toConjugacyClass (flatGoodLocusHolonomy IB IG hβ y₀ hy₀ c) =
      flatModuliHolonomy IB IG hβ y₀ hy₀ c :=
  congrArg Subtype.val ((Equiv.ofInjective _
    (homGoodLocus G _).toConjugacyClass_injective).apply_symm_apply ⟨_, c.property⟩)

/-- The holonomy map sends the class of `A` to the class of the holonomy representation of `A`. -/
@[simp]
theorem flatGoodLocusHolonomy_mk {A : flatConnectionForms G P IB IG hβ}
    (hA : (Quotient.mk'' A : flatModuli G P IB IG hβ) ∈ flatGoodLocus IB IG hβ y₀ hy₀) :
    flatGoodLocusHolonomy IB IG hβ y₀ hy₀ ⟨Quotient.mk'' A, hA⟩ = Quotient.mk _
      ⟨flatHolonomy hβ y₀ hy₀ A, (mk_mem_flatGoodLocus_iff_flatHolonomy_mem hβ hy₀).1 hA⟩ :=
  (homGoodLocus G _).toConjugacyClass_injective <| by
    rw [toConjugacyClass_flatGoodLocusHolonomy, flatModuliHolonomy_mk,
      SubMulAction.toConjugacyClass_mk]

/-! ### The good locus is open -/

variable [LocallyPathConnectedSpace B] [SemilocallySimplyConnectedSpace B] [PathConnectedSpace B]
  [T2Space B] [CompactSpace B] [CompactSpace G]

/-- **The good locus is open in the moduli space of flat connections**, for a compact structure
group, connected or not. -/
theorem isOpen_flatGoodLocus : IsOpen (flatGoodLocus IB IG hβ y₀ hy₀) :=
  have := UniversalCover.fg_fundamentalGroup_of_compactSpace b₀
  (Lie.isOpenEmbedding_toConjugacyClass_homGoodLocus IG G _).isOpen_range.preimage
    (isOpenEmbedding_flatModuliHolonomy hβ hy₀).continuous

/-- **The holonomy map embeds the good locus of the moduli space of flat connections as an open
subset of the moduli space of good representations.** -/
theorem isOpenEmbedding_flatGoodLocusHolonomy :
    IsOpenEmbedding (flatGoodLocusHolonomy IB IG hβ y₀ hy₀) := by
  have := UniversalCover.fg_fundamentalGroup_of_compactSpace b₀
  have h := Lie.isOpenEmbedding_toConjugacyClass_homGoodLocus IG G (FundamentalGroup B b₀)
  rw [← IsOpenEmbedding.of_comp_iff _ h,
    funext (f := _ ∘ _) (toConjugacyClass_flatGoodLocusHolonomy hβ hy₀)]
  exact (isOpenEmbedding_flatModuliHolonomy hβ hy₀).comp
    (isOpen_flatGoodLocus hβ hy₀).isOpenEmbedding_subtypeVal

/-! ### The smooth structure over a surface -/

variable {g : ℕ} {Φ : LinearMap.BilinForm ℝ (GroupLieAlgebra IG G)}
  (hΦ : Representation.IsInvariantForm (Lie.adjointRepresentation ℝ IG G) Φ)
  (hΦ' : Φ.Nondegenerate) (e : SurfaceGroup.Orientable g 0 ≃* FundamentalGroup B b₀)

variable (IB IG y₀) in
/-- **The smooth atlas of the good locus of the moduli space of flat connections** over a closed
surface of genus `g`: the atlas for which the holonomy map to the moduli space of good
representations is a local diffeomorphism. The atlas is not a global instance. -/
@[instance_reducible]
def flatGoodLocusChartedSpace :
    ChartedSpace (Lie.homGoodModuliModelSpace IG G (FundamentalGroup B b₀) g)
      (flatGoodLocus IB IG hβ y₀ hy₀) :=
  letI := Lie.homGoodModuliChartedSpace hΦ hΦ' e
  (isOpenEmbedding_flatGoodLocusHolonomy hβ hy₀).isLocalHomeomorph.chartedSpaceComap

/-- **The good locus of the moduli space of flat connections over a closed surface is a smooth
manifold.** -/
theorem isManifold_flatGoodLocus :
    letI := flatGoodLocusChartedSpace IB IG hβ y₀ hy₀ hΦ hΦ' e
    IsManifold 𝓘(ℝ, Lie.homGoodModuliModelSpace IG G (FundamentalGroup B b₀) g) ∞
      (flatGoodLocus IB IG hβ y₀ hy₀) :=
  letI := Lie.homGoodModuliChartedSpace hΦ hΦ' e
  haveI := Lie.isManifold_homGoodModuli hΦ hΦ' e
  (isOpenEmbedding_flatGoodLocusHolonomy hβ hy₀).isLocalHomeomorph
    |>.isManifold_chartedSpaceComap

/-- **The holonomy map is a local diffeomorphism** from the good locus of the moduli space of flat
connections to the moduli space of good representations. -/
theorem isLocalDiffeomorph_flatGoodLocusHolonomy :
    letI := Lie.homGoodModuliChartedSpace hΦ hΦ' e
    letI := flatGoodLocusChartedSpace IB IG hβ y₀ hy₀ hΦ hΦ' e
    IsLocalDiffeomorph 𝓘(ℝ, Lie.homGoodModuliModelSpace IG G (FundamentalGroup B b₀) g)
      𝓘(ℝ, Lie.homGoodModuliModelSpace IG G (FundamentalGroup B b₀) g) ∞
      (flatGoodLocusHolonomy IB IG hβ y₀ hy₀) :=
  letI := Lie.homGoodModuliChartedSpace hΦ hΦ' e
  (isOpenEmbedding_flatGoodLocusHolonomy hβ hy₀).isLocalHomeomorph
    |>.isLocalDiffeomorph_chartedSpaceComap

/-- **Smooth maps into the good locus**: a map into the good locus is smooth exactly when its
composite with the holonomy map to the moduli space of good representations is. -/
theorem contMDiff_flatGoodLocus_iff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K} {M : Type*} [TopologicalSpace M]
    [ChartedSpace K M] {f : M → flatGoodLocus IB IG hβ y₀ hy₀} :
    letI := Lie.homGoodModuliChartedSpace hΦ hΦ' e
    letI := flatGoodLocusChartedSpace IB IG hβ y₀ hy₀ hΦ hΦ' e
    ContMDiff J 𝓘(ℝ, Lie.homGoodModuliModelSpace IG G (FundamentalGroup B b₀) g) ∞ f ↔
      ContMDiff J 𝓘(ℝ, Lie.homGoodModuliModelSpace IG G (FundamentalGroup B b₀) g) ∞
        (flatGoodLocusHolonomy IB IG hβ y₀ hy₀ ∘ f) := by
  let := Lie.homGoodModuliChartedSpace hΦ hΦ' e
  let := flatGoodLocusChartedSpace IB IG hβ y₀ hy₀ hΦ hΦ' e
  have h := isOpenEmbedding_flatGoodLocusHolonomy (IB := IB) hβ hy₀
  exact h.isLocalHomeomorph.contMDiff_chartedSpaceComap_iff.trans
    ⟨And.right, fun hf ↦ ⟨h.isInducing.continuous_iff.2 hf.continuous, hf⟩⟩

omit [LocallyPathConnectedSpace B] [SemilocallySimplyConnectedSpace B] [PathConnectedSpace B]
  [T2Space B] [CompactSpace B] in
include hy₀ hβ hΦ hΦ' e in
/-- **The dimension of the good locus of the moduli space of flat connections** over a closed
surface of genus `g ≠ 0` is `(2g - 2) dim 𝔤 + 2 dim 𝔤^G`, where `𝔤^G` is the space of the vectors
fixed by the adjoint action, which is the centre of `𝔤` if `G` is connected
(`TauCeti.Lie.invariants_adjointRepresentation_eq_center`). -/
theorem finrank_homGoodModuliModelSpace_of_nonempty_flatGoodLocus
    [hne : Nonempty (flatGoodLocus IB IG hβ y₀ hy₀)] (hg : g ≠ 0) :
    finrank ℝ (Lie.homGoodModuliModelSpace IG G (FundamentalGroup B b₀) g) =
      (2 * g - 2) * finrank ℝ EG +
        2 * finrank ℝ (Lie.adjointRepresentation ℝ IG G).invariants := by
  have : Nonempty (homGoodLocus G (FundamentalGroup B b₀)) :=
    let ⟨c⟩ := hne
    Quotient.inductionOn (flatGoodLocusHolonomy IB IG hβ y₀ hy₀ c) fun ρ ↦ ⟨ρ⟩
  exact Lie.finrank_homGoodModuliModelSpace hΦ hΦ' e hg

/-! ### The tangent spaces -/

section Tangent

-- Mathlib defines `groupCohomology.H1` when the group and the coefficients are in one universe.
variable {B : Type} [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type} [NormedAddCommGroup EG] [NormedSpace ℝ EG] {IG : ModelWithCorners ℝ EG HG}
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG]
  [FiniteDimensional ℝ EG] [IG.Boundaryless]
  [LocallyPathConnectedSpace B] [SemilocallySimplyConnectedSpace B] [PathConnectedSpace B]
  [T2Space B] [CompactSpace B] {b₀ : B}
  {β : EG →L[ℝ] EG →L[ℝ] EG} (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
  {y₀ : ManifoldTotalSpace G P} (hy₀ : ManifoldTotalSpace.proj G P y₀ = b₀)
  {Φ : LinearMap.BilinForm ℝ (GroupLieAlgebra IG G)}
  (hΦ : Representation.IsInvariantForm (Lie.adjointRepresentation ℝ IG G) Φ)
  (hΦ' : Φ.Nondegenerate) (e : SurfaceGroup.Orientable g 0 ≃* FundamentalGroup B b₀)
  {A : flatConnectionForms G P IB IG hβ}
  (hA : (Quotient.mk'' A : flatModuli G P IB IG hβ) ∈ flatGoodLocus IB IG hβ y₀ hy₀)

/-- **The tangent spaces of the good locus of the moduli space of flat connections are the first
cohomology groups** `H¹(π₁(B, b₀); 𝔤_Ad ρ)`, at the class of a connection with holonomy `ρ`: the
derivative of the holonomy map, followed by the isomorphism `TauCeti.Lie.homGoodModuliTangentEquiv`
for the moduli space of good representations. -/
def flatGoodLocusTangentEquiv :
    letI := flatGoodLocusChartedSpace IB IG hβ y₀ hy₀ hΦ hΦ' e
    TangentSpace 𝓘(ℝ, Lie.homGoodModuliModelSpace IG G (FundamentalGroup B b₀) g)
        (⟨Quotient.mk'' A, hA⟩ : flatGoodLocus IB IG hβ y₀ hy₀) ≃ₗ[ℝ]
      groupCohomology.H1 (Rep.of ((Lie.adjointRepresentation ℝ IG G).comp
        (flatHolonomy hβ y₀ hy₀ A))) :=
  letI := Lie.homGoodModuliChartedSpace hΦ hΦ' e
  letI := flatGoodLocusChartedSpace IB IG hβ y₀ hy₀ hΦ hΦ' e
  letI ρ : homGoodLocus G (FundamentalGroup B b₀) :=
    ⟨flatHolonomy hβ y₀ hy₀ A, (mk_mem_flatGoodLocus_iff_flatHolonomy_mem hβ hy₀).1 hA⟩
  -- The derivative has values in the tangent space at the image of the class of `A`, which is the
  -- class of `ρ` by `flatGoodLocusHolonomy_mk`. Both tangent spaces are by definition the model
  -- space.
  letI L : Lie.homGoodModuliModelSpace IG G (FundamentalGroup B b₀) g ≃ₗ[ℝ]
      groupCohomology.H1 (Rep.of ((Lie.adjointRepresentation ℝ IG G).comp ρ.val)) :=
    Lie.homGoodModuliTangentEquiv hΦ hΦ' e ρ
  ((isLocalDiffeomorph_flatGoodLocusHolonomy hβ hy₀ hΦ hΦ' e
    ).mfderivToContinuousLinearEquiv (by simp) ⟨Quotient.mk'' A, hA⟩).toLinearEquiv.trans L

/-- The cohomology class of a tangent vector of the good locus is that of its image under the
derivative of the holonomy map. -/
theorem flatGoodLocusTangentEquiv_apply :
    letI := Lie.homGoodModuliChartedSpace hΦ hΦ' e
    letI := flatGoodLocusChartedSpace IB IG hβ y₀ hy₀ hΦ hΦ' e
    ∀ v : TangentSpace 𝓘(ℝ, Lie.homGoodModuliModelSpace IG G (FundamentalGroup B b₀) g)
        (⟨Quotient.mk'' A, hA⟩ : flatGoodLocus IB IG hβ y₀ hy₀),
      -- The image of `v` is a tangent vector at the image of the class of `A`, which is the class
      -- of the holonomy of `A` by `flatGoodLocusHolonomy_mk`. Tangent spaces are by definition the
      -- model space.
      letI w : Lie.homGoodModuliModelSpace IG G (FundamentalGroup B b₀) g :=
        mfderiv 𝓘(ℝ, Lie.homGoodModuliModelSpace IG G (FundamentalGroup B b₀) g)
          𝓘(ℝ, Lie.homGoodModuliModelSpace IG G (FundamentalGroup B b₀) g)
          (flatGoodLocusHolonomy IB IG hβ y₀ hy₀) ⟨Quotient.mk'' A, hA⟩ v
      flatGoodLocusTangentEquiv hβ hy₀ hΦ hΦ' e hA v = Lie.homGoodModuliTangentEquiv hΦ hΦ' e
        ⟨flatHolonomy hβ y₀ hy₀ A, (mk_mem_flatGoodLocus_iff_flatHolonomy_mem hβ hy₀).1 hA⟩ w := by
  let := Lie.homGoodModuliChartedSpace hΦ hΦ' e
  let := flatGoodLocusChartedSpace IB IG hβ y₀ hy₀ hΦ hΦ' e
  intro v
  have hv := DFunLike.congr_fun
    ((isLocalDiffeomorph_flatGoodLocusHolonomy (IB := IB) hβ hy₀ hΦ hΦ' e
      ).mfderivToContinuousLinearEquiv_coe (by simp) ⟨Quotient.mk'' A, hA⟩) v
  -- By definition the composite equivalence applies its two factors in turn.
  exact congrArg (Lie.homGoodModuliTangentEquiv hΦ hΦ' e
    ⟨flatHolonomy hβ y₀ hy₀ A, (mk_mem_flatGoodLocus_iff_flatHolonomy_mem hβ hy₀).1 hA⟩ :
      Lie.homGoodModuliModelSpace IG G (FundamentalGroup B b₀) g → _) hv

end Tangent

end TauCeti.PrincipalBundle
