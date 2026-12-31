/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.RepresentationSpace.Stabilizer
public import TauCeti.Geometry.Lie.RepresentationSpace.SurfaceGroup
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Holonomy.Homeomorph
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge.Stabilizer.Residual
import TauCeti.Geometry.Manifold.FiberBundle.Principal.CovariantDerivative.Parallel.Flat
import TauCeti.Geometry.Manifold.Instances.Comap.Basic

/-!
# The regular loci of the moduli spaces of flat connections

Let `P → B` be a smooth principal `G`-bundle over a compact connected manifold without boundary, let
`𝔤` be the Lie algebra of `G`, with centre `𝔷`, and let `y₀` be a point of `P` over `b₀`. The framed
moduli space `ℱ` of flat connections on `P` modulo the gauge transformations fixing `y₀`
(`TauCeti.PrincipalBundle.framedFlatModuli`) is homeomorphic, by the holonomy at `y₀`, to an open
subset of `Hom(π₁(B, b₀), G)`. The **regular locus** of `ℱ`
(`TauCeti.PrincipalBundle.framedFlatRegularLocus`) is the set of the classes whose holonomy `ρ` is
in the regular locus of `Hom(π₁(B, b₀), G)`: every vector of `𝔤` fixed by `Ad ∘ ρ` is central. For
every `G` it is open in `ℱ` (`TauCeti.PrincipalBundle.isOpen_framedFlatRegularLocus`). For
compact `G` it is the locus on which `H⁰_A([𝔤, 𝔤]) = 0`, that is, on which the zero section is the
only parallel section of the adjoint bundle with values in the derived algebra
(`TauCeti.PrincipalBundle.mk_mem_framedFlatRegularLocus_iff`).

The regular locus of `ℱ` is invariant under the residual action of the gauge group. Its image in the
moduli space of flat connections modulo the full gauge group is the **regular locus** of that space
(`TauCeti.PrincipalBundle.flatRegularLocus`), the set of the classes whose holonomy is the conjugacy
class of a representation in the regular locus. The same statements hold for it: it is open for
every `G` (`TauCeti.PrincipalBundle.isOpen_flatRegularLocus`) and given by `H⁰_A([𝔤, 𝔤]) = 0`
for compact `G` (`TauCeti.PrincipalBundle.mk_mem_flatRegularLocus_iff`).

Let the fundamental group of `B` be that of the closed orientable surface of genus `g`, given by an
isomorphism `TauCeti.SurfaceGroup.Orientable g 0 ≃* π₁(B, b₀)`. Let `G` be connected, and let `𝔤`
have a nondegenerate `Ad`-invariant bilinear form, as it does if `G` is compact. Then the regular
locus of `ℱ` is a smooth manifold of dimension

`(2g - 1) dim 𝔤 + dim 𝔷`

(`TauCeti.PrincipalBundle.framedFlatRegularLocusChartedSpace`,
`TauCeti.PrincipalBundle.isManifold_framedFlatRegularLocus`). A map into it is smooth exactly when
the holonomies along all elements of `π₁(B, b₀)` are smooth
(`TauCeti.PrincipalBundle.contMDiff_framedFlatRegularLocus_iff`), and its tangent space at a class
with holonomy `ρ` is the space of one-cocycles `Z¹(π₁(B, b₀); 𝔤_Ad ρ)`
(`TauCeti.PrincipalBundle.framedFlatRegularLocusTangentEquiv`). The smooth structure is that of the
regular locus of the representations (`TauCeti.Lie.homRegularLocusChartedSpace`), pulled back along
the holonomy map.

The topology of `ℱ` is the quotient of the weak Whitney topology on flat connection forms.

## Main definitions

* `TauCeti.PrincipalBundle.framedFlatRegularLocus`: the regular locus of the framed moduli space.
* `TauCeti.PrincipalBundle.flatRegularLocus`: the regular locus of the moduli space.
* `TauCeti.PrincipalBundle.framedFlatRegularLocusHolonomy`: the holonomy map to the regular locus of
  the representations.
* `TauCeti.PrincipalBundle.framedFlatRegularLocusChartedSpace`: the smooth atlas.
* `TauCeti.PrincipalBundle.framedFlatRegularLocusTangentEquiv`: the tangent spaces as spaces of
  one-cocycles.

## Main results

* `TauCeti.PrincipalBundle.smul_mem_framedFlatRegularLocus_iff`: the regular locus is invariant
  under the residual action of the gauge group.
* `TauCeti.PrincipalBundle.mk_mem_framedFlatRegularLocus_iff`: the regular locus in terms of
  parallel sections, for compact `G`.
* `TauCeti.PrincipalBundle.framedFlatModuliQuotientEquiv_mk_mem_flatRegularLocus_iff`: the regular
  locus of the moduli space is the image of that of the framed moduli space.
* `TauCeti.PrincipalBundle.isOpen_framedFlatRegularLocus`,
  `TauCeti.PrincipalBundle.isOpen_flatRegularLocus`: the regular loci are open.
* `TauCeti.PrincipalBundle.isManifold_framedFlatRegularLocus`: the regular locus is a smooth
  manifold.
* `TauCeti.PrincipalBundle.isLocalDiffeomorph_framedFlatRegularLocusHolonomy`: the holonomy map is a
  local diffeomorphism.
* `TauCeti.PrincipalBundle.contMDiff_framedFlatRegularLocus_iff`: smooth maps into the regular
  locus.

## References

* M. F. Atiyah and R. Bott, *The Yang–Mills equations over Riemann surfaces*, Philos. Trans.
  Roy. Soc. London Ser. A 308 (1983), 523–615, Section 6.
* W. M. Goldman, *The symplectic nature of fundamental groups of surfaces*, Advances in
  Mathematics 54 (1984), 200–225, §1.
* J. Huebschmann, *Symplectic and Poisson structures of certain moduli spaces*, Duke Mathematical
  Journal 80 (1995), 737–756, §2 (the based gauge group and the framed moduli space).
-/

public section

noncomputable section

open Bundle Function LieAlgebra Manifold Module Set Topology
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

/-! ### The regular locus of the framed moduli space -/

variable (IB IG y₀) in
/-- The **regular locus** of the framed moduli space of flat connections: the classes whose holonomy
representation `ρ` at `y₀` is in the regular locus `TauCeti.Lie.homRegularLocus`, that is, such that
every vector fixed by `Ad ∘ ρ` is central. -/
def framedFlatRegularLocus : Set (framedFlatModuli IB IG hβ y₀) :=
  framedFlatModuliHolonomy IB IG hβ y₀ hy₀ ⁻¹' Lie.homRegularLocus IG G (FundamentalGroup B b₀)

@[simp]
theorem mem_framedFlatRegularLocus_iff {c : framedFlatModuli IB IG hβ y₀} :
    c ∈ framedFlatRegularLocus IB IG hβ y₀ hy₀ ↔
      framedFlatModuliHolonomy IB IG hβ y₀ hy₀ c ∈
        Lie.homRegularLocus IG G (FundamentalGroup B b₀) :=
  Iff.rfl

/-- **The regular locus is invariant under the residual action** of the gauge group modulo the based
gauge group, which changes the holonomy by conjugation. Not `@[simp]`:
`mem_framedFlatRegularLocus_iff` rewrites the left-hand side. -/
theorem smul_mem_framedFlatRegularLocus_iff (q : gaugeGroup G P IB IG ⧸ basedGaugeGroup IB IG y₀)
    {c : framedFlatModuli IB IG hβ y₀} :
    q • c ∈ framedFlatRegularLocus IB IG hβ y₀ hy₀ ↔
      c ∈ framedFlatRegularLocus IB IG hβ y₀ hy₀ := by
  rw [mem_framedFlatRegularLocus_iff, mem_framedFlatRegularLocus_iff,
    framedFlatModuliHolonomy_smul, SubMulAction.smul_mem_iff']

variable (IB IG y₀) in
/-- The holonomy map from the regular locus of the framed moduli space of flat connections to the
regular locus of the space of representations. -/
def framedFlatRegularLocusHolonomy (c : framedFlatRegularLocus IB IG hβ y₀ hy₀) :
    Lie.homRegularLocus IG G (FundamentalGroup B b₀) :=
  ⟨framedFlatModuliHolonomy IB IG hβ y₀ hy₀ c, c.property⟩

@[simp]
theorem coe_framedFlatRegularLocusHolonomy (c : framedFlatRegularLocus IB IG hβ y₀ hy₀) :
    (framedFlatRegularLocusHolonomy IB IG hβ y₀ hy₀ c : FundamentalGroup B b₀ →* G) =
      framedFlatModuliHolonomy IB IG hβ y₀ hy₀ c :=
  (rfl)

/-- **For a compact group the regular locus is given by `H⁰_A([𝔤, 𝔤]) = 0`**: the class of a flat
connection `A` is in the regular locus exactly when zero is the only parallel section of the adjoint
bundle with values in the derived algebra. -/
theorem mk_mem_framedFlatRegularLocus_iff [PathConnectedSpace B] [CompactSpace G]
    (A : flatConnectionForms G P IB IG hβ) :
    (Quotient.mk'' A : framedFlatModuli IB IG hβ y₀) ∈ framedFlatRegularLocus IB IG hβ y₀ hy₀ ↔
      adDerivedCohomologyZero hβ ((mem_flatConnectionForms_iff hβ).1 A.property).1 = ⊥ := by
  obtain ⟨hA, hF⟩ := (mem_flatConnectionForms_iff hβ).1 A.property
  have hp := WithHorizontalLeafTopology.isQuotientCoveringMap_proj hA hF
  have hinj := hA.evalKerAdCovariantDeriv_injective hβ y₀
  rw [mem_framedFlatRegularLocus_iff, framedFlatModuliHolonomy_mk,
    Lie.mem_homRegularLocus_iff_inf_derivedSeries_eq_bot, flatHolonomy_eq_holonomy hβ hy₀ A hp,
    ← hA.range_evalKerAdCovariantDeriv_eq_invariants hβ hF hp y₀ hy₀]
  simp only [Submodule.eq_bot_iff, Submodule.mem_inf]
  refine ⟨fun h ξ hξ ↦ ?_, ?_⟩
  · obtain ⟨hd, hss⟩ := (mem_adDerivedCohomologyZero_iff_mem_derivedSeries hβ hA).1 hξ
    -- The value of `ξ` at `y₀` is fixed by the holonomy and in the derived algebra, so it is zero.
    have h₀ := h _ ⟨LinearMap.mem_range_self (evalKerAdCovariantDeriv hβ hA y₀) ⟨ξ, hd⟩, by
      rw [evalKerAdCovariantDeriv_apply]
      exact hss y₀⟩
    exact congrArg Subtype.val (hinj (h₀.trans (map_zero _).symm))
  · rintro h _ ⟨⟨ξ, rfl⟩, hss⟩
    rw [evalKerAdCovariantDeriv_apply] at hss
    -- The central part of `ξ` is parallel and vanishes at `y₀`, so it is zero.
    have hz := adCenterClosedForms_zero_le_ker_adCovariantDeriv hβ hA
      (adCenterProjection_mem_adCenterClosedForms_zero_of_mem_ker hβ hA ξ.property)
    have h₀ : evalKerAdCovariantDeriv hβ hA y₀ ⟨_, hz⟩ = 0 := by
      rw [evalKerAdCovariantDeriv_apply, adCenterProjection_val_apply]
      exact Lie.centerProjection_apply_eq_zero_iff.2 hss
    have hξ : ξ = 0 := Subtype.ext <| h ξ ((mem_adDerivedCohomologyZero hβ hA).2 ⟨ξ.property,
      congrArg Subtype.val (hinj (h₀.trans (map_zero _).symm))⟩)
    rw [hξ, map_zero]

/-! ### The regular locus of the moduli space -/

variable (IB IG y₀) in
/-- The **regular locus** of the moduli space of flat connections: the classes whose holonomy at
`y₀` is the conjugacy class of a representation in the regular locus `TauCeti.Lie.homRegularLocus`.
For compact `G` and path-connected `B` it does not depend on `y₀`, by
`TauCeti.PrincipalBundle.mk_mem_flatRegularLocus_iff`. -/
def flatRegularLocus : Set (flatModuli G P IB IG hβ) :=
  flatModuliHolonomy IB IG hβ y₀ hy₀ ⁻¹'
    range (Lie.homRegularLocus IG G (FundamentalGroup B b₀)).toConjugacyClass

/-- A class is in the regular locus exactly when its holonomy at `y₀` is the conjugacy class of a
representation in the regular locus `TauCeti.Lie.homRegularLocus`. Not `@[simp]`: simp would unfold
the right-hand side to an existential statement by `Set.mem_range`. -/
theorem mem_flatRegularLocus_iff {c : flatModuli G P IB IG hβ} :
    c ∈ flatRegularLocus IB IG hβ y₀ hy₀ ↔
      flatModuliHolonomy IB IG hβ y₀ hy₀ c ∈
        range (Lie.homRegularLocus IG G (FundamentalGroup B b₀)).toConjugacyClass :=
  Iff.rfl

/-- The class of a flat connection `A` is in the regular locus exactly when the holonomy
representation of `A` at `y₀` is in the regular locus `TauCeti.Lie.homRegularLocus`. -/
@[simp]
theorem mk_mem_flatRegularLocus_iff_flatHolonomy_mem (A : flatConnectionForms G P IB IG hβ) :
    (Quotient.mk'' A : flatModuli G P IB IG hβ) ∈ flatRegularLocus IB IG hβ y₀ hy₀ ↔
      flatHolonomy hβ y₀ hy₀ A ∈ Lie.homRegularLocus IG G (FundamentalGroup B b₀) := by
  rw [mem_flatRegularLocus_iff, flatModuliHolonomy_mk,
    SubMulAction.conjugacyClass_mem_range_toConjugacyClass_iff]

/-- **The regular loci correspond under the quotient map** from the framed moduli space at `y₀` to
the moduli space: the image of a framed class `c` is in the regular locus exactly when `c` is. -/
@[simp]
theorem framedFlatModuliQuotientEquiv_mk_mem_flatRegularLocus_iff
    {c : framedFlatModuli IB IG hβ y₀} :
    framedFlatModuliQuotientEquiv IB IG hβ y₀ (Quotient.mk'' c) ∈
        flatRegularLocus IB IG hβ y₀ hy₀ ↔
      c ∈ framedFlatRegularLocus IB IG hβ y₀ hy₀ := by
  rw [mem_flatRegularLocus_iff, flatModuliHolonomy_framedFlatModuliQuotientEquiv,
    SubMulAction.conjugacyClass_mem_range_toConjugacyClass_iff,
    mem_framedFlatRegularLocus_iff]

/-- **For a compact group the regular locus is given by `H⁰_A([𝔤, 𝔤]) = 0`**: the class of a flat
connection `A` is in the regular locus exactly when zero is the only parallel section of the adjoint
bundle with values in the derived algebra. -/
theorem mk_mem_flatRegularLocus_iff [PathConnectedSpace B] [CompactSpace G]
    (A : flatConnectionForms G P IB IG hβ) :
    (Quotient.mk'' A : flatModuli G P IB IG hβ) ∈ flatRegularLocus IB IG hβ y₀ hy₀ ↔
      adDerivedCohomologyZero hβ ((mem_flatConnectionForms_iff hβ).1 A.property).1 = ⊥ := by
  rw [mk_mem_flatRegularLocus_iff_flatHolonomy_mem, ← mk_mem_framedFlatRegularLocus_iff hβ hy₀,
    mem_framedFlatRegularLocus_iff, framedFlatModuliHolonomy_mk]

/-! ### Openness -/

/-- **The regular locus is open in the framed moduli space.** -/
theorem isOpen_framedFlatRegularLocus : IsOpen (framedFlatRegularLocus IB IG hβ y₀ hy₀) :=
  (Lie.isOpen_homRegularLocus IG G _).preimage
    (continuous_framedFlatModuliHolonomy_weakWhitney hβ hy₀)

/-- **The regular locus is open in the moduli space of flat connections.** -/
theorem isOpen_flatRegularLocus : IsOpen (flatRegularLocus IB IG hβ y₀ hy₀) :=
  Lie.isOpenEmbedding_toConjugacyClass_homRegularLocus.isOpen_range.preimage
    (continuous_flatModuliHolonomy_weakWhitney hβ hy₀)

variable [LocallyPathConnectedSpace B] [SemilocallySimplyConnectedSpace B] [PathConnectedSpace B]
  [T2Space B] [CompactSpace B]

/-- **The holonomy map embeds the regular locus of the framed moduli space as an open subset of the
regular locus of the representations.** -/
theorem isOpenEmbedding_framedFlatRegularLocusHolonomy :
    IsOpenEmbedding (framedFlatRegularLocusHolonomy IB IG hβ y₀ hy₀) :=
  (isOpenEmbedding_framedFlatModuliHolonomy hβ hy₀).restrictPreimage _

/-! ### The smooth structure over a surface -/

variable [PreconnectedSpace G] {g : ℕ} {Φ : LinearMap.BilinForm ℝ (GroupLieAlgebra IG G)}
  (hΦ : Representation.IsInvariantForm (Lie.adjointRepresentation ℝ IG G) Φ)
  (hΦ' : Φ.Nondegenerate) (e : SurfaceGroup.Orientable g 0 ≃* FundamentalGroup B b₀)

variable (IB IG y₀) in
/-- **The smooth atlas of the regular locus of the framed moduli space of flat connections** over a
closed surface of genus `g`, modelled on `ℝ^d` with `d = (2g - 1) dim 𝔤 + dim 𝔷`. It is the atlas
for which the holonomy map to the regular locus of the representations is a local diffeomorphism.
The atlas is not a global instance. -/
@[instance_reducible]
def framedFlatRegularLocusChartedSpace :
    ChartedSpace (Fin (Lie.homRegularLocusDim IG G g) → ℝ)
      (framedFlatRegularLocus IB IG hβ y₀ hy₀) :=
  letI := Lie.homRegularLocusChartedSpace hΦ hΦ' e
  (isOpenEmbedding_framedFlatRegularLocusHolonomy hβ hy₀).isLocalHomeomorph.chartedSpaceComap

local notation "𝓚" => 𝓘(ℝ, Fin (Lie.homRegularLocusDim IG G g) → ℝ)

/-- **The regular locus of the framed moduli space of flat connections is a smooth manifold.** -/
theorem isManifold_framedFlatRegularLocus :
    letI := framedFlatRegularLocusChartedSpace IB IG hβ y₀ hy₀ hΦ hΦ' e
    IsManifold 𝓚 ∞ (framedFlatRegularLocus IB IG hβ y₀ hy₀) :=
  letI := Lie.homRegularLocusChartedSpace hΦ hΦ' e
  haveI := Lie.isManifold_homRegularLocus hΦ hΦ' e
  (isOpenEmbedding_framedFlatRegularLocusHolonomy hβ hy₀).isLocalHomeomorph
    |>.isManifold_chartedSpaceComap

/-- **The holonomy map is a local diffeomorphism** from the regular locus of the framed moduli space
to the regular locus of the representations. -/
theorem isLocalDiffeomorph_framedFlatRegularLocusHolonomy :
    letI := Lie.homRegularLocusChartedSpace hΦ hΦ' e
    letI := framedFlatRegularLocusChartedSpace IB IG hβ y₀ hy₀ hΦ hΦ' e
    IsLocalDiffeomorph 𝓚 𝓚 ∞ (framedFlatRegularLocusHolonomy IB IG hβ y₀ hy₀) :=
  letI := Lie.homRegularLocusChartedSpace hΦ hΦ' e
  (isOpenEmbedding_framedFlatRegularLocusHolonomy hβ hy₀).isLocalHomeomorph
    |>.isLocalDiffeomorph_chartedSpaceComap

section Smooth

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Type*} [TopologicalSpace K]
  {J : ModelWithCorners ℝ F K} {M : Type*} [TopologicalSpace M] [ChartedSpace K M]

/-- **The universal property of the smooth structure**: a map into the regular locus of the framed
moduli space is smooth exactly when the holonomies along all elements of the fundamental group are
smooth. In particular the smooth structure does not depend on the presentation of the fundamental
group or on the invariant form. -/
theorem contMDiff_framedFlatRegularLocus_iff {f : M → framedFlatRegularLocus IB IG hβ y₀ hy₀} :
    letI := framedFlatRegularLocusChartedSpace IB IG hβ y₀ hy₀ hΦ hΦ' e
    ContMDiff J 𝓚 ∞ f ↔
      ∀ γ, ContMDiff J IG ∞ fun y ↦ framedFlatModuliHolonomy IB IG hβ y₀ hy₀ (f y) γ := by
  let := Lie.homRegularLocusChartedSpace hΦ hΦ' e
  let := framedFlatRegularLocusChartedSpace IB IG hβ y₀ hy₀ hΦ hΦ' e
  have h := isOpenEmbedding_framedFlatRegularLocusHolonomy (IB := IB) hβ hy₀
  have hiff := Lie.contMDiff_homRegularLocus_iff hΦ hΦ' e (J := J)
    (f := framedFlatRegularLocusHolonomy IB IG hβ y₀ hy₀ ∘ f)
  -- A map is continuous as soon as its composite with the open embedding `h` is.
  exact h.isLocalHomeomorph.contMDiff_chartedSpaceComap_iff.trans
    ⟨fun hf ↦ hiff.1 hf.2, fun hf ↦
      ⟨h.isInducing.continuous_iff.2 (hiff.2 hf).continuous, hiff.2 hf⟩⟩

end Smooth

/-- **The holonomy along every element of the fundamental group is smooth** on the regular locus. -/
theorem contMDiff_framedFlatModuliHolonomy_apply_framedFlatRegularLocus
    (γ : FundamentalGroup B b₀) :
    letI := framedFlatRegularLocusChartedSpace IB IG hβ y₀ hy₀ hΦ hΦ' e
    ContMDiff 𝓚 IG ∞ fun c : framedFlatRegularLocus IB IG hβ y₀ hy₀ ↦
      framedFlatModuliHolonomy IB IG hβ y₀ hy₀ c γ :=
  letI := framedFlatRegularLocusChartedSpace IB IG hβ y₀ hy₀ hΦ hΦ' e
  (contMDiff_framedFlatRegularLocus_iff hβ hy₀ hΦ hΦ' e).1 contMDiff_id γ

/-! ### The tangent spaces -/

section Tangent

variable {B : Type} [TopologicalSpace B] [ChartedSpace HB B]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [IsManifold IB ∞ B] [ContMDiffFiberBundle ∞ G P IB IG]
  [LocallyPathConnectedSpace B] [SemilocallySimplyConnectedSpace B] [PathConnectedSpace B]
  [T2Space B] [CompactSpace B] {b₀ : B}
  {y₀ : ManifoldTotalSpace G P} (hy₀ : ManifoldTotalSpace.proj G P y₀ = b₀)
  (hΦ : Representation.IsInvariantForm (Lie.adjointRepresentation ℝ IG G) Φ)
  (hΦ' : Φ.Nondegenerate) (e : SurfaceGroup.Orientable g 0 ≃* FundamentalGroup B b₀)
  (c : framedFlatRegularLocus IB IG hβ y₀ hy₀)

/-- **The tangent spaces of the regular locus of the framed moduli space are the spaces of
one-cocycles** of the fundamental group with values in the Lie algebra, twisted by the holonomy: the
derivative of the holonomy map, followed by the isomorphism
`TauCeti.Lie.homRegularLocusTangentEquiv` for the regular locus of the representations. -/
def framedFlatRegularLocusTangentEquiv :
    letI := framedFlatRegularLocusChartedSpace IB IG hβ y₀ hy₀ hΦ hΦ' e
    TangentSpace 𝓚 c ≃ₗ[ℝ] groupCohomology.cocycles₁
      (Rep.of ((Lie.adjointRepresentation ℝ IG G).comp
        (framedFlatModuliHolonomy IB IG hβ y₀ hy₀ c))) :=
  letI := Lie.homRegularLocusChartedSpace hΦ hΦ' e
  letI := framedFlatRegularLocusChartedSpace IB IG hβ y₀ hy₀ hΦ hΦ' e
  ((isLocalDiffeomorph_framedFlatRegularLocusHolonomy hβ hy₀ hΦ hΦ' e
    ).mfderivToContinuousLinearEquiv (by simp) c).toLinearEquiv.trans
      (Lie.homRegularLocusTangentEquiv hΦ hΦ' e (framedFlatRegularLocusHolonomy IB IG hβ y₀ hy₀ c))

/-- The cocycle of a tangent vector `v` at the class `c` with holonomy `ρ` takes at `γ` the value
`d(hol_γ)_c(v) · ρ(γ)⁻¹`, where `hol_γ` is the holonomy along `γ`. -/
theorem framedFlatRegularLocusTangentEquiv_apply (γ : FundamentalGroup B b₀) :
    letI := framedFlatRegularLocusChartedSpace IB IG hβ y₀ hy₀ hΦ hΦ' e
    ∀ v : TangentSpace 𝓚 c, framedFlatRegularLocusTangentEquiv hβ hy₀ hΦ hΦ' e c v γ =
      (mulRightInvariantVectorFieldEquiv IG (framedFlatModuliHolonomy IB IG hβ y₀ hy₀ c γ)).symm
        (mfderiv 𝓚 IG (fun c : framedFlatRegularLocus IB IG hβ y₀ hy₀ ↦
          framedFlatModuliHolonomy IB IG hβ y₀ hy₀ c γ) c v) := by
  let := Lie.homRegularLocusChartedSpace hΦ hΦ' e
  let := framedFlatRegularLocusChartedSpace IB IG hβ y₀ hy₀ hΦ hΦ' e
  intro v
  have hd := isLocalDiffeomorph_framedFlatRegularLocusHolonomy (IB := IB) hβ hy₀ hΦ hΦ' e
  have h := mfderiv_comp_apply c
    ((Lie.contMDiff_eval_homRegularLocus hΦ hΦ' e γ).mdifferentiableAt (by simp))
    (hd.contMDiff.mdifferentiableAt (x := c) (by simp)) v
  have hv : hd.mfderivToContinuousLinearEquiv (by simp) c v =
      mfderiv 𝓚 𝓚 (framedFlatRegularLocusHolonomy IB IG hβ y₀ hy₀) c v :=
    DFunLike.congr_fun (hd.mfderivToContinuousLinearEquiv_coe (by simp) c) v
  rw [← hv] at h
  rw [framedFlatRegularLocusTangentEquiv]
  -- By definition the composite equivalence applies its two factors in turn, and the point
  -- `framedFlatRegularLocusHolonomy c` is the representation `framedFlatModuliHolonomy c`. The
  -- types of the cocycles agree only through this second identity, so `LinearEquiv.trans_apply`
  -- does not rewrite here.
  exact (Lie.homRegularLocusTangentEquiv_apply hΦ hΦ' e
    (framedFlatRegularLocusHolonomy IB IG hβ y₀ hy₀ c) γ
    (hd.mfderivToContinuousLinearEquiv (by simp) c v)).trans
      (congrArg (mulRightInvariantVectorFieldEquiv IG
        (framedFlatModuliHolonomy IB IG hβ y₀ hy₀ c γ)).symm h.symm)

end Tangent

end TauCeti.PrincipalBundle
