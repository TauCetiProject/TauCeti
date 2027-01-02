/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge.Stabilizer.Residual
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Sobolev.LocalModel.DerivedSlice
public import TauCeti.Geometry.Symplectic.AtiyahBott.Sobolev
public import TauCeti.Geometry.Symplectic.Manifold.SubspaceChart
import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.CenterProjection
import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Sobolev.LocalModel.CentralPart
import TauCeti.Geometry.Symplectic.AtiyahBott.CentralLevel
import TauCeti.Geometry.Symplectic.AtiyahBott.Harmonic
import TauCeti.Geometry.Symplectic.AtiyahBott.RegularLevel

/-!
# The symplectic local model with fixed central part

Let `P → Σ` be a principal bundle over a closed oriented Riemannian surface whose structure group is
compact with Lie algebra `𝔨 = 𝔷 ⊕ 𝔨_ss`, and let `Θ` be a connection form on `P` with central
curvature and `H⁰_Θ(𝔨_ss, P) = 0`. This file shows that the connections `Θ + η` near `Θ` with the
curvature and the central part of `Θ`, `p_𝔷 η = 0`, in Coulomb gauge relative to `Θ`, form a
symplectic manifold. Its model is the space of harmonic one-forms with values in `𝔨_ss`, and its
symplectic form is the restriction of the Atiyah–Bott form `Ω(a, b) = ∫_Σ κ(a ∧ b)`.

Indeed `Ω` is block diagonal for the splitting of `𝔨`, so it is nondegenerate on the harmonic
one-forms with values in `𝔨_ss`, and a local homeomorphism tangent to the identity maps the slice
to this space (`exists_openPartialHomeomorph_adCenterProjection_of_range_adCovariantExtDeriv_eq`, in
the namespace `TauCeti.AssociatedBundle`).

The chart describes gauge equivalence near `Θ`. On an open part of it, two connections `Θ + η` and
`Θ + η'` are related by a gauge transformation exactly when it fixes `Θ` and carries `η` to `η'`.
Every connection near `Θ` with the curvature and the central part of `Θ` is moved into this part by
`exp ξ` for a section `ξ` with values in `𝔨_ss`. If only the ineffective kernel of the gauge action
fixes `Θ`, then distinct points of the chart near `Θ` are not gauge equivalent.

For a unitary bundle this is the local model with fixed determinant connection; see
`TauCeti.Geometry.Symplectic.AtiyahBott.LocalModel.FixedDeterminant`.

## Main definitions

* `TauCeti.AssociatedBundle.DerivedSymplecticChart`: the symplectic charts of the slice.

## Main results

All in the namespace `TauCeti.AssociatedBundle`.

* `nondegenerate_restrict_atiyahBottForm_adHarmonicOneForms_inf_ker_adCenterProjection`: the
  Atiyah–Bott form is nondegenerate on the harmonic one-forms with values in `𝔨_ss`.
* `nonempty_derivedSymplecticChart`: existence of symplectic charts.
* `DerivedSymplecticChart.exists_isOpen_forall_smul_add_eq_iff`: gauge equivalence in a chart, and
  completeness of the chart.
* `DerivedSymplecticChart.exists_isOpen_forall_eq_of_mem_orbit`: at a connection with the smallest
  possible stabilizer, distinct points of a chart near `0` are not gauge equivalent.

## References

* J. Huebschmann, *The singularities of Yang–Mills connections for bundles on a surface. I. The
  local model*, Math. Z. 220 (1995), 595–609, arXiv:dg-ga/9411006, §2.
* M. F. Atiyah and R. Bott, *The Yang–Mills equations over Riemann surfaces*, Philos. Trans.
  Roy. Soc. London Ser. A 308 (1983), 523–615, §§6 and 9.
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
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG} [IG.Boundaryless]
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  [CompactSpace G]
  {P : M → Type*} [TopologicalSpace (TotalSpace G P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle G P] [∀ x, MulAction Gᵐᵒᵖ (P x)] [PrincipalBundle G P]
  [ContMDiffFiberBundle ∞ G P 𝓘(ℝ, CoordinateSpace n) IG]
  [IsIsometricSMul G (AdjointModule IG G)]
  [ContMDiffVectorBundle ∞ (AdjointModule IG G) (AdjointBundle IG G P) 𝓘(ℝ, CoordinateSpace n)]
  {β : EG →L[ℝ] EG →L[ℝ] EG} (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
  {Θ : SmoothForm (𝓘(ℝ, CoordinateSpace n).prod IG) (ManifoldTotalSpace G P) EG 1}
  (hΘ : IsConnectionForm Θ)
  {κ : EG →L[ℝ] EG →L[ℝ] ℝ}
  (hκ : ∀ (g : G) (u v : EG), κ (Lie.adjointContinuousLinearMap (I := IG) g u)
    (Lie.adjointContinuousLinearMap (I := IG) g v) = κ u v)
  (o : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) M (Fin 2)) (hκs : ∀ u v, κ u v = κ v u)

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)

/-! ### The symplectic vector space -/

include hκs in
/-- **The harmonic one-forms with values in `𝔨_ss` are a symplectic vector space.** For a connection
form `Θ` on a principal bundle with compact structure group over a closed oriented surface, and a
symmetric nondegenerate `κ`, the restriction of the Atiyah–Bott form to the harmonic one-forms
without central part is nondegenerate. -/
theorem nondegenerate_restrict_atiyahBottForm_adHarmonicOneForms_inf_ker_adCenterProjection
    (hκ' : ∀ u, (∀ z, κ u z = 0) → u = 0) :
    ((atiyahBottForm (P := P) hκ o).restrict
      (adHarmonicOneForms hΘ (leviCivitaConnection I₀ M) ⊓
        LinearMap.ker (adCenterProjection G P I₀ IG 1))).Nondegenerate := by
  refine ((atiyahBottForm_isAlt hκ o
    hκs).isRefl.domRestrict _).nondegenerate_iff_separatingLeft.2 fun ⟨a, ha, hap⟩ h ↦ ?_
  have h0 := (nondegenerate_restrict_atiyahBottForm_adHarmonicOneForms (P := P) o hΘ hκ hκs
    hκ').1 ⟨a, ha⟩ fun ⟨b, hb⟩ ↦ ?_
  · have ha0 : a = 0 := congrArg Subtype.val h0
    exact Subtype.ext ha0
  -- The central part of `b` is orthogonal to `a`, and the rest of `b` has values in `𝔨_ss`.
  have h₁ : atiyahBottForm hκ o a (adCenterProjection G P I₀ IG 1 b) = 0 := by
    rw [atiyahBottForm_swap hκ o hκs, atiyahBottForm_adCenterProjection_left_eq_zero hκ o b hap,
      neg_zero]
  have h₂ : atiyahBottForm hκ o a (b - adCenterProjection G P I₀ IG 1 b) = 0 :=
    h ⟨_, sub_mem hb (adCenterProjection_mem_adHarmonicOneForms hΘ _ hb), LinearMap.mem_ker.2 <| by
      rw [map_sub, adCenterProjection_adCenterProjection, sub_self]⟩
  rwa [map_sub, h₁, sub_zero] at h₂

/-! ### The charts -/

variable (B : SquareChartPartition ι 𝓘(ℝ, CoordinateSpace n)
    ((CoordinateSpace n →L[ℝ] AdjointModule IG G) →L[ℝ] ℝ)
    (fun x : M ↦ (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] AdjointBundle IG G P x) →L[ℝ]
      DensityBundle 𝓘(ℝ, CoordinateSpace n) M x)) {s : ℝ}

/-- The norm of `H^s` on the linear model; instance search is slow to find it. -/
local instance : NormedAddCommGroup (sobolevDerivedHarmonicOneForms hΘ B s) :=
  Submodule.normedAddCommGroup _

/-- The companion for scalar multiplication. -/
local instance : NormedSpace ℝ (sobolevDerivedHarmonicOneForms hΘ B s) :=
  Submodule.normedSpace _

variable (β) in
/-- A **symplectic chart with fixed central part** at a connection form `Θ`: a smooth embedding of
an open neighbourhood of `0` in the space of harmonic one-forms with values in `𝔨_ss` in the space
`H^s(T^*Σ ⊗ ad P)`, tangent to the inclusion at `0`, whose range is the derived curvature slice
near `0`, together with the symplectic form that is the restriction of the Atiyah–Bott form. -/
abbrev DerivedSymplecticChart (hs : finrank ℝ (CoordinateSpace n) < 2 * s) :=
  SymplecticSubspaceChart (sobolevAtiyahBottForm (P := P) hκ o B hs)
    (sobolevDerivedHarmonicOneForms hΘ B s) (sobolevDerivedCurvatureSlice β hΘ B s)

include hβ hκs in
/-- **The symplectic local model with fixed central part.** Let `Θ` be a connection form with
central curvature on a principal bundle over a closed oriented Riemannian surface, whose structure
group is compact with an `Ad`-invariant inner product on its Lie algebra, and suppose that
`H⁰_Θ(𝔨_ss, P) = 0`. Let `κ` be a symmetric nondegenerate `Ad`-invariant bilinear form, which need
not be related to the inner product. For `s > 1`, the connections `Θ + η` in Coulomb gauge relative
to `Θ`, with the curvature of `Θ` and with `p_𝔷 η = 0`, have a chart at `Θ` by harmonic one-forms
with values in `𝔨_ss` on which the Atiyah–Bott form is symplectic. -/
theorem nonempty_derivedSymplecticChart (hs : finrank ℝ (CoordinateSpace n) < 2 * s)
    (hκ' : ∀ u, (∀ z, κ u z = 0) → u = 0)
    (hF : ∀ x v z, β ((gaugeCurvature β Θ).val x v) z = 0)
    (hss : adDerivedCohomologyZero hβ hΘ = ⊥) :
    Nonempty (DerivedSymplecticChart β hΘ hκ o B hs) := by
  have := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
  obtain ⟨φ, h0, hφ0, hφ', hφ, hφs, hφc, -⟩ :=
    exists_openPartialHomeomorph_adCenterProjection_of_range_adCovariantExtDeriv_eq hβ hΘ hF
      ((range_adCovariantExtDeriv_eq_comap_adCenterExactForms_iff hβ o hΘ hF).2 hss) B hs
  refine SymplecticSubspaceChart.nonempty_of_openPartialHomeomorph _ φ (fun a ha ↦ ?_)
    (sobolevAtiyahBottForm_self hκ o B hs hκs)
    (eq_zero_of_forall_mem_sobolevAtiyahBottForm_eq_zero hκ o B hs
      (nondegenerate_restrict_atiyahBottForm_adHarmonicOneForms_inf_ker_adCenterProjection hΘ hκ o
        hκs hκ') fun _ ↦ (mem_sobolevDerivedHarmonicOneForms hΘ B).trans
          (exists_congr fun _ ↦ and_assoc.symm)) h0 hφ0
    hφ'.hasFDerivAt (hφ.of_le le_top).contDiffOn (hφs.of_le le_top)
  rw [mem_sobolevDerivedCurvatureSlice, mem_sobolevDerivedHarmonicOneForms]
  exact (exists_congr fun η ↦ by simp only [and_assoc]).trans (hφc 0 a ha).symm

namespace DerivedSymplecticChart

variable {hΘ hκ o B} {hs : finrank ℝ (CoordinateSpace n) < 2 * s}
  (D : DerivedSymplecticChart β hΘ hκ o B hs) [PreconnectedSpace M]

include hβ in
/-- **Gauge equivalence in a symplectic chart with fixed central part.** Let `D` be a symplectic
chart at a connection form `Θ` with central curvature. There is an open neighbourhood `W` of `0` in
`H^s` with the following properties.

* The points of the slice in `W` are in the range of the chart `D`, and the stabilizer of `Θ`
  preserves them.
* For `η` and `η'` in the slice and in `W`, a gauge transformation carries `Θ + η` to `Θ + η'` if
  and only if it fixes `Θ` and carries `η` to `η'`. For `η' = η` this describes the stabilizer of
  `Θ + η`.
* Every smooth connection `Θ + ζ` with the curvature of `Θ`, with `p_𝔷 ζ = 0` and with `ζ` small in
  `H^s` is moved to a connection `Θ + η` with `η` in the slice and in `W` by `exp ξ`, for a section
  `ξ` of `ad P` with values in `𝔨_ss`. -/
theorem exists_isOpen_forall_smul_add_eq_iff
    (hF : ∀ x v z, β ((gaugeCurvature β Θ).val x v) z = 0) :
    haveI : T2Space G := IG.t2Space_of_lieGroup ∞
    ∃ W : Set (B.sobolevSpace s), IsOpen W ∧ 0 ∈ W ∧
      W ∩ sobolevDerivedCurvatureSlice β hΘ B s ⊆ range D ∧
      (∀ u ∈ gaugeStabilizer Θ, ∀ a ∈ W ∩ sobolevDerivedCurvatureSlice β hΘ B s,
        sobolevGaugeTransform hΘ B s u a ∈ W ∩ sobolevDerivedCurvatureSlice β hΘ B s) ∧
      (∀ η η' : adTensorialForms G P I₀ IG 1,
        B.ofContMDiffSection s (adTensorialOneFormsEquivSection η) ∈
          W ∩ sobolevDerivedCurvatureSlice β hΘ B s →
        B.ofContMDiffSection s (adTensorialOneFormsEquivSection η') ∈
          W ∩ sobolevDerivedCurvatureSlice β hΘ B s →
        ∀ u : gaugeGroup G P I₀ IG, u • (Θ + η.val) = Θ + η'.val ↔
          u ∈ gaugeStabilizer Θ ∧ u • η.val = η'.val) ∧
      ∀ᶠ a in 𝓝 (0 : B.sobolevSpace s), ∀ ζ : adTensorialForms G P I₀ IG 1,
        B.ofContMDiffSection s (adTensorialOneFormsEquivSection ζ) = a →
        gaugeCurvature β (Θ + ζ.val) = gaugeCurvature β Θ →
        adCenterProjection G P I₀ IG 1 ζ = 0 →
        ∃ (ξ : adTensorialForms G P I₀ IG 0) (η : adTensorialForms G P I₀ IG 1),
          B.ofContMDiffSection s (adTensorialOneFormsEquivSection η) ∈
            W ∩ sobolevDerivedCurvatureSlice β hΘ B s ∧
          adCenterProjection G P I₀ IG 0 ξ = 0 ∧
          SmoothForm.mpullback
            (gaugeMap fun y ↦
              mulInvariantExp (I := IG) (G := G) (ξ.val.val y 0 : GroupLieAlgebra IG G))
            (contMDiff_gaugeMap ξ.val.contMDiff_apply_zero.mulInvariantExp)
            (Θ + ζ.val) = Θ + η.val := by
  have : T2Space G := IG.t2Space_of_lieGroup ∞
  obtain ⟨N, hN, hND⟩ := D.exists_range_eq
  obtain ⟨W, hWN, hW, hW0, hWinv, h⟩ :=
    exists_isOpen_subset_forall_mem_sobolevDerivedCurvatureSlice_smul_add_eq_iff β hΘ B hs hN
  exact ⟨W, hW, hW0, fun a ha ↦ hND.ge ⟨hWN ha.1, ha.2⟩, hWinv, h,
    eventually_exists_mem_sobolevDerivedCurvatureSlice_and_mpullback_gaugeMap_eq hΘ B hβ hF hs
      (hW.mem_nhds hW0)⟩

/-- **At a connection with the smallest possible stabilizer, the chart is injective into gauge
classes near `Θ`.** Suppose that the stabilizer of `Θ` consists of the ineffective kernel, the gauge
transformations that fix every connection, as at an irreducible unitary connection. Then distinct
points of the slice near `Θ` are not gauge equivalent. So the map from a neighbourhood of `0` in the
symplectic chart to the set of gauge equivalence classes is injective. -/
theorem exists_isOpen_forall_eq_of_mem_orbit
    (hΘI : gaugeStabilizer Θ ≤ gaugeIneffectiveKernel G P I₀ IG) :
    ∃ W : Set (B.sobolevSpace s), IsOpen W ∧ 0 ∈ W ∧
      W ∩ sobolevDerivedCurvatureSlice β hΘ B s ⊆ range D ∧
      ∀ η η' : adTensorialForms G P I₀ IG 1,
        B.ofContMDiffSection s (adTensorialOneFormsEquivSection η) ∈
          W ∩ sobolevDerivedCurvatureSlice β hΘ B s →
        B.ofContMDiffSection s (adTensorialOneFormsEquivSection η') ∈
          W ∩ sobolevDerivedCurvatureSlice β hΘ B s →
        Θ + η'.val ∈ MulAction.orbit (gaugeGroup G P I₀ IG) (Θ + η.val) → η = η' := by
  obtain ⟨N, hN, hND⟩ := D.exists_range_eq
  obtain ⟨W, hWN, hW, hW0, -, h⟩ :=
    exists_isOpen_subset_forall_mem_sobolevDerivedCurvatureSlice_smul_add_eq_iff β hΘ B hs hN
  refine ⟨W, hW, hW0, fun a ha ↦ hND.ge ⟨hWN ha.1, ha.2⟩, fun η η' hη hη' ⟨u, hu⟩ ↦ ?_⟩
  have huΘ := ((h η η' hη hη' u).1 hu).1
  -- The gauge transformation `u` fixes every connection, in particular `Θ + η`.
  have huη := gaugeIneffectiveKernel_le_gaugeStabilizer
    (hΘ.add_isAdTensorialForm (mem_adTensorialForms.1 η.property)) (hΘI huΘ)
  rw [← stabilizer_eq_gaugeStabilizer, MulAction.mem_stabilizer_iff] at huη
  exact Subtype.ext (add_left_cancel (huη.symm.trans hu))

end DerivedSymplecticChart

end TauCeti.AssociatedBundle
