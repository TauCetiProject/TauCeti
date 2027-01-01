/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Curvature.Center.Projection
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge.Stabilizer.Residual
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Sobolev.Kuranishi
public import TauCeti.Geometry.Symplectic.AtiyahBott.Sobolev
public import TauCeti.Geometry.Symplectic.Manifold.SubspaceChart
import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.CenterProjection
import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Sobolev.LocalModel.CentralPart
import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Sobolev.SliceQuotient
import TauCeti.Geometry.Symplectic.AtiyahBott.Harmonic
import TauCeti.Geometry.Symplectic.AtiyahBott.RegularLevel

/-!
# The symplectic local model with fixed central part

Let `P → Σ` be a principal bundle over a closed oriented Riemannian surface whose structure group is
compact with Lie algebra `𝔨 = 𝔷 ⊕ 𝔨_ss`, and let `Θ` be a connection form on `P` with central
curvature on the regular semisimple locus, `H⁰_Θ(𝔨_ss, P) = 0`. Consider the connections `Θ + η`
near `Θ` with the curvature of `Θ`, in Coulomb gauge relative to `Θ`, and *without central part*,
`p_𝔷 η = 0`. For the unitary group the last condition says that `Θ + η` has the determinant
connection of `Θ`; see `TauCeti.Geometry.Symplectic.AtiyahBott.LocalModel.Unitary.Symplectic`.

This file shows that the Atiyah–Bott form `Ω(a, b) = ∫_Σ κ(a ∧ b)` restricts to a symplectic form on
this space of connections, near `Θ`. The space is a submanifold of the one-forms of class `H^s`,
`s > 1`, tangent at `Θ` to the harmonic one-forms with values in `𝔨_ss`, by
`exists_openPartialHomeomorph_adCenterProjection_of_range_adCovariantExtDeriv_eq`, in the namespace
`TauCeti.AssociatedBundle`. It remains to see that `Ω` is nondegenerate on these. It is
nondegenerate on all harmonic one-forms, the central and the `𝔨_ss`-valued one-forms are orthogonal
for `Ω` by the invariance of `κ`, and the central part of a harmonic one-form is harmonic. So the
space `ℋ¹_Θ` is the orthogonal sum of its central part and its `𝔨_ss`-valued part, and each is a
symplectic subspace.

## Main definitions

* `TauCeti.AssociatedBundle.sobolevDerivedHarmonicOneForms`: the harmonic one-forms with values in
  `𝔨_ss`, in `H^s`.
* `TauCeti.AssociatedBundle.sobolevDerivedLevelSlice`: the one-forms `η` without central part for
  which `Θ + η` is in Coulomb gauge relative to `Θ` and has the curvature of `Θ`, in `H^s`.

## Main results

* `TauCeti.PrincipalBundle.atiyahBottForm_adCenterProjection_left_eq_zero`: the central one-forms
  are orthogonal to the `𝔨_ss`-valued ones.
* `eq_zero_of_forall_sobolevDerivedHarmonicOneForms_sobolevAtiyahBottForm_eq_zero`, in the
  namespace `TauCeti.AssociatedBundle`: the Atiyah–Bott form is nondegenerate on the harmonic
  one-forms with values in `𝔨_ss`.
* `TauCeti.AssociatedBundle.exists_symplecticSubspaceChart_sobolevDerivedLevelSlice`: the
  symplectic charts of the slice with fixed central part.
* `exists_symplecticSubspaceChart_forall_subgroup_exists_mem_smul_add_eq_iff`, in the namespace
  `TauCeti.AssociatedBundle`: in a small chart, the equivalence under a group of gauge
  transformations is the equivalence under the stabilizer of `Θ` in this group.

## References

* J. Huebschmann, *The singularities of Yang–Mills connections for bundles on a surface. I. The
  local model*, Math. Z. 220 (1995), 595–609, arXiv:dg-ga/9411006, §2.
* M. F. Atiyah and R. Bott, *The Yang–Mills equations over Riemann surfaces*, Philos. Trans.
  Roy. Soc. London Ser. A 308 (1983), 523–615, §§6 and 9.
-/

public section

noncomputable section

open Bundle Module Set TauCeti
open scoped Manifold ContDiff Topology
open TauCeti.Lie (AdjointModule)
open CovariantDerivative (leviCivitaConnection)

/-! ### Orthogonality of the central part -/

namespace TauCeti.PrincipalBundle

variable {B G : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} [IB.Boundaryless]
  [TopologicalSpace B] [ChartedSpace HB B] [CompactSpace B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG} [IG.Boundaryless]
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [CompactSpace G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG] [PrincipalBundle G P]
  {κ : EG →L[ℝ] EG →L[ℝ] ℝ}
  (hκ : ∀ (g : G) (u v : EG), κ (Lie.adjointContinuousLinearMap (I := IG) g u)
    (Lie.adjointContinuousLinearMap (I := IG) g v) = κ u v)
  (o : Manifold.Orientation IB B (Fin 2))

/-- **The central one-forms are orthogonal to the `𝔨_ss`-valued ones** for the Atiyah–Bott form of
any invariant form `κ` on the Lie algebra `𝔨 = 𝔷 ⊕ 𝔨_ss` of a compact group. -/
theorem atiyahBottForm_adCenterProjection_left_eq_zero (η : adTensorialForms G P IB IG 1)
    {ξ : adTensorialForms G P IB IG 1} (hξ : adCenterProjection G P IB IG 1 ξ = 0) :
    atiyahBottForm hκ o (adCenterProjection G P IB IG 1 η) ξ = 0 := by
  rw [atiyahBottForm_apply, adPairing_adCenterProjection_left_eq_zero η hξ]
  exact (SmoothForm.integralTopFormₗ_apply o 0).symm.trans (map_zero _)

end TauCeti.PrincipalBundle

/-! ### The slice with fixed central part -/

namespace TauCeti.AssociatedBundle

open PrincipalBundle SmoothBundleForm

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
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
  {ι : Type*} [Fintype ι]
  (B : SquareChartPartition ι 𝓘(ℝ, CoordinateSpace n)
    ((CoordinateSpace n →L[ℝ] AdjointModule IG G) →L[ℝ] ℝ)
    (fun x : M ↦ (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] AdjointBundle IG G P x) →L[ℝ]
      DensityBundle 𝓘(ℝ, CoordinateSpace n) M x)) (s : ℝ)

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty
  IsContMDiffRiemannianBundle.tangentOneOfInfty LieGroup.minSmoothness_of_isRCLikeNormedField

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)

/-- The space of harmonic `ad(P)`-valued one-forms without central part, that is, with values in the
derived algebra `𝔨_ss`, as a subspace of the Sobolev space `H^s(T^*M ⊗ ad P)`. -/
def sobolevDerivedHarmonicOneForms : Submodule ℝ (B.sobolevSpace s) :=
  (adHarmonicOneForms hΘ (leviCivitaConnection I₀ M) ⊓
    LinearMap.ker (adCenterProjection G P I₀ IG 1)).map
      (B.ofContMDiffSection s ∘ₗ adTensorialOneFormsEquivSection.toLinearMap)

/-- The set of smooth one-forms `η` without central part for which `Θ + η` is in Coulomb gauge
relative to `Θ` and has the curvature of `Θ`, as a subset of the Sobolev space
`H^s(T^*M ⊗ ad P)`. -/
def sobolevDerivedLevelSlice : Set (B.sobolevSpace s) :=
  haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
  {a | ∃ η : adTensorialForms G P I₀ IG 1,
    (covariantDerivative (F := AdjointModule IG G) Θ).smoothFormalAdjoint
      (leviCivitaConnection I₀ M) (adTensorialOneFormsEquivSection η) = 0 ∧
    gaugeCurvature β (Θ + (η : SmoothForm _ _ EG 1)) = gaugeCurvature β Θ ∧
    adCenterProjection G P I₀ IG 1 η = 0 ∧
      B.ofContMDiffSection s (adTensorialOneFormsEquivSection η) = a}

variable {s}

/-- The elements of `sobolevDerivedHarmonicOneForms` are the classes of the harmonic one-forms
without central part. -/
theorem mem_sobolevDerivedHarmonicOneForms {a : B.sobolevSpace s} :
    a ∈ sobolevDerivedHarmonicOneForms hΘ B s ↔
      ∃ η ∈ adHarmonicOneForms hΘ (leviCivitaConnection I₀ M),
        adCenterProjection G P I₀ IG 1 η = 0 ∧
          B.ofContMDiffSection s (adTensorialOneFormsEquivSection η) = a :=
  Submodule.mem_map.trans <| exists_congr fun _ ↦ and_assoc

/-- The elements of the slice with fixed central part are the classes of the smooth one-forms `η`
without central part for which `Θ + η` is in Coulomb gauge relative to `Θ` and has the curvature of
`Θ`. -/
theorem mem_sobolevDerivedLevelSlice {a : B.sobolevSpace s} :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
    a ∈ sobolevDerivedLevelSlice β hΘ B s ↔ ∃ η : adTensorialForms G P I₀ IG 1,
      (covariantDerivative (F := AdjointModule IG G) Θ).smoothFormalAdjoint
        (leviCivitaConnection I₀ M) (adTensorialOneFormsEquivSection η) = 0 ∧
      gaugeCurvature β (Θ + (η : SmoothForm _ _ EG 1)) = gaugeCurvature β Θ ∧
      adCenterProjection G P I₀ IG 1 η = 0 ∧
        B.ofContMDiffSection s (adTensorialOneFormsEquivSection η) = a :=
  Iff.rfl

/-- The class of a smooth one-form `η` is in the slice with fixed central part if and only if
`Θ + η` is in Coulomb gauge relative to `Θ`, has the curvature of `Θ`, and `η` has no central
part. -/
@[simp]
theorem ofContMDiffSection_mem_sobolevDerivedLevelSlice_iff {η : adTensorialForms G P I₀ IG 1} :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
    B.ofContMDiffSection s (adTensorialOneFormsEquivSection η) ∈
        sobolevDerivedLevelSlice β hΘ B s ↔
      (covariantDerivative (F := AdjointModule IG G) Θ).smoothFormalAdjoint
        (leviCivitaConnection I₀ M) (adTensorialOneFormsEquivSection η) = 0 ∧
      gaugeCurvature β (Θ + (η : SmoothForm _ _ EG 1)) = gaugeCurvature β Θ ∧
      adCenterProjection G P I₀ IG 1 η = 0 := by
  refine ⟨?_, fun ⟨h₁, h₂, h₃⟩ ↦ ⟨η, h₁, h₂, h₃, rfl⟩⟩
  rintro ⟨η', h₁, h₂, h₃, h⟩
  obtain rfl := adTensorialOneFormsEquivSection.injective (B.ofContMDiffSection_injective s h)
  exact ⟨h₁, h₂, h₃⟩

/-- The class of a smooth one-form is in `sobolevDerivedHarmonicOneForms` if and only if the form is
harmonic and has no central part. -/
@[simp]
theorem ofContMDiffSection_mem_sobolevDerivedHarmonicOneForms_iff
    {η : adTensorialForms G P I₀ IG 1} :
    B.ofContMDiffSection s (adTensorialOneFormsEquivSection η) ∈
        sobolevDerivedHarmonicOneForms hΘ B s ↔
      η ∈ adHarmonicOneForms hΘ (leviCivitaConnection I₀ M) ∧
        adCenterProjection G P I₀ IG 1 η = 0 := by
  rw [mem_sobolevDerivedHarmonicOneForms]
  refine ⟨?_, fun ⟨h₁, h₂⟩ ↦ ⟨η, h₁, h₂, rfl⟩⟩
  rintro ⟨η', h₁, h₂, h⟩
  obtain rfl := adTensorialOneFormsEquivSection.injective (B.ofContMDiffSection_injective s h)
  exact ⟨h₁, h₂⟩

instance : FiniteDimensional ℝ (sobolevDerivedHarmonicOneForms hΘ B s) :=
  have := finiteDimensional_adHarmonicOneForms hΘ (leviCivitaConnection I₀ M)
  have := Submodule.finiteDimensional_inf_left (adHarmonicOneForms hΘ (leviCivitaConnection I₀ M))
    (LinearMap.ker (adCenterProjection G P I₀ IG 1))
  Module.Finite.map _ _

/-- The harmonic one-forms without central part have the same dimension in `H^s` as on the total
space. -/
theorem finrank_sobolevDerivedHarmonicOneForms :
    finrank ℝ (sobolevDerivedHarmonicOneForms hΘ B s) =
      finrank ℝ (adHarmonicOneForms hΘ (leviCivitaConnection I₀ M) ⊓
        LinearMap.ker (adCenterProjection G P I₀ IG 1) :) :=
  (Submodule.equivMapOfInjective (B.ofContMDiffSection s ∘ₗ
    adTensorialOneFormsEquivSection.toLinearMap) (fun _ _ h ↦
      adTensorialOneFormsEquivSection.injective (B.ofContMDiffSection_injective s h))
    _).finrank_eq.symm

/-! ### The symplectic form -/

/-- The norm of `H^s` on the harmonic one-forms without central part; instance search is slow to
find it. -/
local instance : NormedAddCommGroup (sobolevDerivedHarmonicOneForms hΘ B s) :=
  Submodule.normedAddCommGroup _

/-- The companion for scalar multiplication. -/
local instance : NormedSpace ℝ (sobolevDerivedHarmonicOneForms hΘ B s) :=
  Submodule.normedSpace _

variable [IG.Boundaryless] [IsIsometricSMul G (AdjointModule IG G)]
  {κ : EG →L[ℝ] EG →L[ℝ] ℝ}
  (hκ : ∀ (g : G) (u v : EG), κ (Lie.adjointContinuousLinearMap (I := IG) g u)
    (Lie.adjointContinuousLinearMap (I := IG) g v) = κ u v)
  (o : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) M (Fin 2)) (hκs : ∀ u v, κ u v = κ v u)

include hκs in
/-- **The harmonic one-forms without central part are a symplectic vector space**: if `κ` is
symmetric and nondegenerate, then the Atiyah–Bott form is nondegenerate on them. For the
Atiyah–Bott form is nondegenerate on all harmonic one-forms, and they are orthogonal to the central
ones. -/
theorem eq_zero_of_forall_sobolevDerivedHarmonicOneForms_sobolevAtiyahBottForm_eq_zero
    (hs : finrank ℝ (CoordinateSpace n) < 2 * s) (hκ' : ∀ u, (∀ z, κ u z = 0) → u = 0)
    {v : B.sobolevSpace s} (hv : v ∈ sobolevDerivedHarmonicOneForms hΘ B s)
    (h : ∀ w ∈ sobolevDerivedHarmonicOneForms hΘ B s, sobolevAtiyahBottForm hκ o B hs v w = 0) :
    v = 0 := by
  obtain ⟨η, hη, hη0, rfl⟩ := (mem_sobolevDerivedHarmonicOneForms hΘ B).1 hv
  have h0 := (nondegenerate_restrict_atiyahBottForm_adHarmonicOneForms (P := P) o hΘ hκ hκs
    hκ').1 ⟨η, hη⟩ fun ⟨ζ, hζ⟩ ↦ by
      -- Split `ζ` into `ζ - p_𝔷 ζ` and its central part.
      have hp := adCenterProjection_mem_adHarmonicOneForms hΘ (leviCivitaConnection I₀ M) hζ
      have h₁ := h _ ((ofContMDiffSection_mem_sobolevDerivedHarmonicOneForms_iff hΘ B).2
        ⟨sub_mem hζ hp, by rw [map_sub, adCenterProjection_adCenterProjection, sub_self]⟩)
      rw [sobolevAtiyahBottForm_ofContMDiffSection, map_sub, atiyahBottForm_swap hκ o hκs
        (adCenterProjection G P I₀ IG 1 ζ) η, atiyahBottForm_adCenterProjection_left_eq_zero hκ o ζ
        hη0, neg_zero, sub_zero] at h₁
      exact h₁
  rw [show η = 0 from congrArg Subtype.val h0, LinearEquiv.map_zero, LinearMap.map_zero]

variable {β} (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)

include hβ hκs in
/-- **The symplectic local model with fixed central part.** Let `Θ` be a connection form with
central curvature, for instance a flat one, on a principal bundle over a closed oriented surface
whose structure group is compact, with `H⁰_Θ(𝔨_ss, P) = 0`. Let `κ` be a symmetric nondegenerate
`Ad`-invariant bilinear form on the Lie algebra, and let the inner product of the Lie algebra, which
defines the Coulomb gauge, be `Ad`-invariant; it need not be related to `κ`. Then the connections
`Θ + η` near `Θ` in Coulomb gauge relative to `Θ`, with the curvature of `Θ` and with `p_𝔷 η = 0`,
have a chart by harmonic one-forms without central part, on which the Atiyah–Bott form is
symplectic. The chart can be taken in any given neighbourhood `V` of `Θ` in the topology of `H^s`.

At `0` the symplectic form is the Atiyah–Bott form on the harmonic one-forms without central part
(`TauCeti.SymplecticSubspaceChart.eval₂_form_zero`). -/
theorem exists_symplecticSubspaceChart_sobolevDerivedLevelSlice
    (hs : finrank ℝ (CoordinateSpace n) < 2 * s) (hκ' : ∀ u, (∀ z, κ u z = 0) → u = 0)
    (hF : ∀ x v z, β ((gaugeCurvature β Θ).val x v) z = 0)
    (hss : adDerivedCohomologyZero hβ hΘ = ⊥) {V : Set (B.sobolevSpace s)} (hV : V ∈ 𝓝 0) :
    ∃ D : SymplecticSubspaceChart (sobolevAtiyahBottForm (P := P) hκ o B hs)
      (sobolevDerivedHarmonicOneForms hΘ B s) (sobolevDerivedLevelSlice β hΘ B s), range D ⊆ V := by
  obtain ⟨φ, h0, hφ0, hφ', hφ, hφs, hφS, -⟩ :=
    exists_openPartialHomeomorph_adCenterProjection_of_range_adCovariantExtDeriv_eq hβ hΘ hF
      ((range_adCovariantExtDeriv_eq_comap_adCenterExactForms_iff hβ o hΘ hF).2 hss) B hs
  exact SymplecticSubspaceChart.exists_range_subset_of_openPartialHomeomorph _ φ
    (fun a ha ↦ (mem_sobolevDerivedLevelSlice β hΘ B).trans <| (hφS 0 a ha).symm.trans
      (mem_sobolevDerivedHarmonicOneForms hΘ B).symm)
    (sobolevAtiyahBottForm_self hκ o B hs hκs)
    (fun v hv ↦ Subtype.ext <|
      eq_zero_of_forall_sobolevDerivedHarmonicOneForms_sobolevAtiyahBottForm_eq_zero hΘ B hκ o hκs
        hs hκ' v.property fun w hw ↦ hv ⟨w, hw⟩)
    h0 hφ0 hφ'.hasFDerivAt (hφ.of_le le_top).contDiffOn (hφs.of_le le_top) hV

include hβ hκs in
/-- **The symplectic local model with fixed central part, and its residual symmetry.** In the
setting of `exists_symplecticSubspaceChart_sobolevDerivedLevelSlice`, the symplectic chart can be
chosen such that, for every subgroup `H` of the gauge group and for connections `Θ + η` and
`Θ + η'` of the chart:

* an element of `H` fixes `Θ + η` if and only if it fixes `Θ` and `η`;
* `Θ + η` and `Θ + η'` are equivalent under `H` if and only if `η` and `η'` are related by an
  element of `H` which fixes `Θ`. -/
theorem exists_symplecticSubspaceChart_forall_subgroup_exists_mem_smul_add_eq_iff
    (hs : finrank ℝ (CoordinateSpace n) < 2 * s) (hκ' : ∀ u, (∀ z, κ u z = 0) → u = 0)
    (hF : ∀ x v z, β ((gaugeCurvature β Θ).val x v) z = 0)
    (hss : adDerivedCohomologyZero hβ hΘ = ⊥) :
    ∃ D : SymplecticSubspaceChart (sobolevAtiyahBottForm (P := P) hκ o B hs)
        (sobolevDerivedHarmonicOneForms hΘ B s) (sobolevDerivedLevelSlice β hΘ B s),
      ∀ (H : Subgroup (gaugeGroup G P I₀ IG)) (η : adTensorialForms G P I₀ IG 1),
        B.ofContMDiffSection s (adTensorialOneFormsEquivSection η) ∈ range D →
        gaugeStabilizer (Θ + η.val) ⊓ H = gaugeStabilizer Θ ⊓ H ⊓ gaugeStabilizer η.val ∧
        ∀ η' : adTensorialForms G P I₀ IG 1,
          B.ofContMDiffSection s (adTensorialOneFormsEquivSection η') ∈ range D →
          ((∃ u ∈ H, u • (Θ + η.val) = Θ + η'.val) ↔
            ∃ u ∈ gaugeStabilizer Θ ⊓ H, u • η.val = η'.val) := by
  obtain ⟨V, hV, hVS⟩ :=
    exists_mem_nhds_forall_gaugeStabilizer_add_inf_eq_and_exists_mem_smul_add_eq_iff (P := P) hΘ B
      hs
  obtain ⟨D, hDV⟩ :=
    exists_symplecticSubspaceChart_sobolevDerivedLevelSlice hΘ B hκ o hκs hβ hs hκ' hF hss hV
  -- The one-forms of the chart are in `V` and in Coulomb gauge.
  have hC (η : adTensorialForms G P I₀ IG 1)
      (hη : B.ofContMDiffSection s (adTensorialOneFormsEquivSection η) ∈ range D) :=
    ((ofContMDiffSection_mem_sobolevDerivedLevelSlice_iff β hΘ B).1
      (range_subset_iff.2 D.apply_mem hη)).1
  refine ⟨D, fun H η hη ↦ ?_⟩
  have h := hVS H η (hDV hη) (hC η hη)
  exact ⟨h.1, fun η' hη' ↦ h.2 η' (hDV hη') (hC η' hη')⟩

end TauCeti.AssociatedBundle
