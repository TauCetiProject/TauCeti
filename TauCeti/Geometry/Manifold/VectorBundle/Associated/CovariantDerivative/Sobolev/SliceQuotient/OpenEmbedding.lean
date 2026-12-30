/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Sobolev.CurvatureLevel
public import TauCeti.Topology.Algebra.GroupAction.Quotient.Subset
import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Sobolev.SliceQuotient

/-!
# The Coulomb slice as a local model of the moduli space of connections

Let `P → M` be a principal bundle with compact structure group over a compact Riemannian manifold,
with an `Ad`-invariant inner product on the Lie algebra, let `Θ` be a smooth connection form on `P`
and `dim M < 2 s`. The Coulomb slice at `Θ` consists of the one-forms `η` with values in `ad P` with
`d_Θ^* η = 0`. The file `Sobolev.SliceQuotient` shows that the map `η ↦ [Θ + η]` from the small part
of the slice to gauge equivalence classes is injective modulo the stabilizer of `Θ`. This file
compares the topologies, on the connections with the curvature of `Θ`.

Suppose that a set `T` of connections of class `H^s`, invariant under the group `𝒢` of Sobolev gauge
transformations (`TauCeti.AssociatedBundle.sobolevGaugeTransformationGroup`), consists of the
connections with the curvature `F_Θ` of `Θ`. Let `Z` be the part of the Coulomb slice in `T` and in
a suitable neighbourhood of `Θ` in `H^s`. Then `Z` is a slice in `T` (`SubMulAction.IsSliceIn`): the
map from the quotient of `Z` by the stabilizer of `Θ` to `T / 𝒢` is an open embedding, and the
stabilizers of the points of `Z` in `𝒢` are their stabilizers in the stabilizer of `Θ`. The points
of `Z` are smooth, by elliptic regularity.

The set `T` need not be a manifold near `Θ`, and the stabilizer of `Θ` can be larger than that of
nearby connections.

## Main results

* `exists_isSliceIn_smoothFormalAdjoint_eq_zero_and_gaugeCurvature_eq`, in the namespace
  `TauCeti.AssociatedBundle`: the part `Z` of the Coulomb slice is a slice in `T`.
* `image_ofContMDiffSection_smoothFormalAdjoint_eq_zero_and_gaugeCurvature_eq`, in the namespace
  `TauCeti.AssociatedBundle`: the connections of class `H^s` in Coulomb gauge with a given smooth
  curvature are smooth.
* `TauCeti.AssociatedBundle.mem_stabilizer_sobolevGaugeTransformationGroup_zero_iff`: the stabilizer
  of `Θ` in `𝒢` consists of smooth gauge transformations.

## Implementation notes

The gauge fixing `a ↦ exp(ξ(a)) · a` into the slice is continuous near `Θ`, and `ξ` vanishes on the
slice. So a connection near a point `b` of the slice has a gauge transform in the slice near `b`.
This makes the map of quotients open.

## References

* S. K. Donaldson and P. B. Kronheimer, *The Geometry of Four-Manifolds*, Oxford University Press,
  1990, §4.2.1 and §4.2.2 (slices for the action of the gauge group and local models of moduli
  spaces).
* J. Huebschmann, *The singularities of Yang–Mills connections for bundles on a surface. I. The
  local model*, Math. Z. 220 (1995), 595–609, §2.
-/

public section

noncomputable section

open Bundle Filter Module Set TauCeti Topology
open scoped Manifold ContDiff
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
  (C : SquareChartPartition ν 𝓘(ℝ, CoordinateSpace n)
    ((CoordinateSpace n [⋀^Fin 2]→L[ℝ] AdjointModule IG G) →L[ℝ] ℝ)
    (fun x : M ↦ (TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin 2]→L[ℝ] AdjointBundle IG G P x)
      →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  {s t : ℝ}

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty
  IsContMDiffRiemannianBundle.tangentOneOfInfty

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)

/-- The action of the stabilizer of a connection in `sobolevGaugeTransformationGroup` on the space
of `H^s` connections, stated separately because its search is slow for Sobolev spaces. It is
reducible, so that it agrees with the action of a subgroup in instance search. -/
@[reducible]
instance instMulActionStabilizerSobolevGaugeTransformationGroup
    (hs : finrank ℝ (CoordinateSpace n) < 2 * s) (a : B.sobolevSpace s) :
    MulAction (MulAction.stabilizer (sobolevGaugeTransformationGroup hΘ A B hs) a)
      (B.sobolevSpace s) :=
  Subgroup.instMulActionSubtypeMem

/-- The scalar multiplication underlying `instMulActionStabilizerSobolevGaugeTransformationGroup`,
as a shortcut for instance search. -/
@[reducible]
instance instSMulStabilizerSobolevGaugeTransformationGroup
    (hs : finrank ℝ (CoordinateSpace n) < 2 * s) (a : B.sobolevSpace s) :
    SMul (MulAction.stabilizer (sobolevGaugeTransformationGroup hΘ A B hs) a) (B.sobolevSpace s) :=
  (instMulActionStabilizerSobolevGaugeTransformationGroup hΘ A B hs a).toSMul

/-- The action of the stabilizer of a connection in `sobolevGaugeTransformationGroup` on an
invariant subset of the space of `H^s` connections, as a shortcut for instance search. -/
@[reducible]
instance instMulActionStabilizerSobolevGaugeTransformationGroupSubMulAction
    (hs : finrank ℝ (CoordinateSpace n) < 2 * s) (a : B.sobolevSpace s)
    (Z : SubMulAction (MulAction.stabilizer (sobolevGaugeTransformationGroup hΘ A B hs) a)
      (B.sobolevSpace s)) :
    MulAction (MulAction.stabilizer (sobolevGaugeTransformationGroup hΘ A B hs) a) Z :=
  Z.mulAction

omit [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsIsometricSMul G (AdjointModule IG G)] in
/-- **The stabilizer of `Θ` in the group of Sobolev gauge transformations** of the space of
connections of class `H^s` consists of the smooth gauge transformations which fix `Θ`. -/
theorem mem_stabilizer_sobolevGaugeTransformationGroup_zero_iff
    (hs : finrank ℝ (CoordinateSpace n) < 2 * s)
    {g : sobolevGaugeTransformationGroup hΘ A B hs} :
    g ∈ MulAction.stabilizer (sobolevGaugeTransformationGroup hΘ A B hs) (0 : B.sobolevSpace s) ↔
      ∃ u ∈ gaugeStabilizer Θ, sobolevGaugeHomeomorph hΘ B s u = g.val := by
  rw [MulAction.mem_stabilizer_iff, sobolevGaugeTransformationGroup_smul_def]
  constructor
  · intro hg
    obtain ⟨u, rfl⟩ := sobolevGaugeAction_surjective hΘ A B hs g
    have h0 : B.ofContMDiffSection s (adTensorialOneFormsEquivSection
        (0 : adTensorialForms G P I₀ IG 1)) = 0 := by
      rw [LinearEquiv.map_zero, LinearMap.map_zero]
    rw [← h0, sobolevGaugeAction_apply_ofContMDiffSection_eq_iff] at hg
    obtain ⟨hu, h⟩ := hg
    exact ⟨⟨u.val, hu⟩, (gaugeTransform_zero_eq_zero_iff hΘ).1 h,
      (congrArg Subtype.val (sobolevGaugeAction_of_mem_gaugeGroup hΘ A B hs hu)).symm⟩
  · rintro ⟨u, hu, hg⟩
    rw [← hg, sobolevGaugeHomeomorph_apply,
      sobolevGaugeTransform_eq_sobolevMapCLM_of_mem_gaugeStabilizer hΘ B s hu, map_zero]

omit [IG.Boundaryless] in
/-- **Gauge fixing near a point of the slice.** Near `0` in `H^s`, there is a map `ξ` to
`H^(s + 1)(ad P)` which is continuous, puts `Θ + a` in Coulomb gauge relative to `Θ` by `exp(ξ(a))`,
and vanishes at those `a` which are already in Coulomb gauge. -/
private theorem exists_continuousAt_sobolevGaugeExp_mem_ker
    (hs : finrank ℝ (CoordinateSpace n) < 2 * s) :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
    ∃ ξ : B.sobolevSpace s → A.sobolevSpace (s + 1), ∀ᶠ a in 𝓝 (0 : B.sobolevSpace s),
      ContinuousAt ξ a ∧
      (covariantDerivative (F := AdjointModule IG G) Θ).sobolevFormalAdjointCLM A B
        (leviCivitaConnection I₀ M) (sub_add_cancel s 1).le
          ((covariantDerivative (F := AdjointModule IG G) Θ).sobolevGaugeExp A B
            (oneFormAction I₀ IG P (AdjointModule IG G)) hs (ξ a) a) = 0 ∧
      ((covariantDerivative (F := AdjointModule IG G) Θ).sobolevFormalAdjointCLM A B
        (leviCivitaConnection I₀ M) (sub_add_cancel s 1).le a = 0 → ξ a = 0) := by
  have := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
  obtain ⟨N, hN⟩ := (isMetricCompatible_covariantDerivative (F := AdjointModule IG G)
    hΘ).exists_isTopCompl_ker_sobolevCovariantDerivativeAddCLM A B
      (oneFormAction I₀ IG P (AdjointModule IG G)) hs 0
  obtain ⟨ξ, -, hξ, hslice, huniq⟩ := exists_contDiffAt_sobolevGaugeExp_sub_mem_ker A B hΘ hs 0 hN
  simp only [sub_zero, CovariantDerivative.sobolevFormalAdjointAddCLM_zero] at hslice huniq
  have hcont : ∀ᶠ a in 𝓝 (0 : B.sobolevSpace s), ContinuousAt ξ a :=
    ((hξ.of_le (m := 1) le_top).eventually (by simp)).mono fun a ha ↦ ha.continuousAt
  have hpair : Tendsto (fun a : B.sobolevSpace s ↦ ((0 : N), a)) (𝓝 0) (𝓝 (0, 0)) :=
    (Continuous.prodMk_right (0 : N)).tendsto 0
  refine ⟨fun a ↦ (ξ a).val, ?_⟩
  filter_upwards [hcont, hslice, hpair.eventually huniq] with a h₁ h₂ h₃
  refine ⟨continuous_subtypeVal.continuousAt.comp h₁, h₂, fun ha ↦ ?_⟩
  rw [← h₃ (by rwa [Submodule.coe_zero, CovariantDerivative.sobolevGaugeExp_zero]),
    Submodule.coe_zero]

omit [IG.Boundaryless] in
/-- **Points near the slice have translates in the slice nearby.** For `b` near `0` in `H^s` in
Coulomb gauge relative to `Θ`, every connection `Θ + y` close to `Θ + b` is gauge equivalent to one
in Coulomb gauge relative to `Θ` and close to `Θ + b`. -/
private theorem eventually_forall_eventually_exists_smul_mem_ker
    (hs : finrank ℝ (CoordinateSpace n) < 2 * s) :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
    ∀ᶠ b in 𝓝 (0 : B.sobolevSpace s),
      (covariantDerivative (F := AdjointModule IG G) Θ).sobolevFormalAdjointCLM A B
        (leviCivitaConnection I₀ M) (sub_add_cancel s 1).le b = 0 →
      ∀ O ∈ 𝓝 b, ∀ᶠ y in 𝓝 b, ∃ g : sobolevGaugeTransformationGroup hΘ A B hs,
        (covariantDerivative (F := AdjointModule IG G) Θ).sobolevFormalAdjointCLM A B
          (leviCivitaConnection I₀ M) (sub_add_cancel s 1).le (g • y) = 0 ∧ g • y ∈ O := by
  have := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
  obtain ⟨ξ, hξ⟩ := exists_continuousAt_sobolevGaugeExp_mem_ker (P := P) hΘ A B hs
  filter_upwards [hξ.eventually_nhds] with b hb hb' O hO
  -- The map `y ↦ exp(ξ(y)) · y` is continuous at `b` and fixes `b`, since `ξ(b) = 0`.
  have hξb := hb.self_of_nhds.2.2 hb'
  have hcont : Tendsto (fun y ↦ (covariantDerivative (F := AdjointModule IG G)
      Θ).sobolevGaugeExp A B (oneFormAction I₀ IG P (AdjointModule IG G)) hs (ξ y) y)
      (𝓝 b) (𝓝 b) := by
    have h := ((CovariantDerivative.contDiff_sobolevGaugeExp (n := 0)
      (covariantDerivative (F := AdjointModule IG G) Θ) A B
      (oneFormAction I₀ IG P (AdjointModule IG G)) hs).continuous.tendsto (ξ b, b)).comp
        (hb.self_of_nhds.1.tendsto.prodMk_nhds tendsto_id)
    rwa [hξb, CovariantDerivative.sobolevGaugeExp_zero] at h
  filter_upwards [hb, hcont.eventually_mem hO] with y hy hyO
  refine ⟨⟨_, sobolevGaugeExpHomeomorph_mem_sobolevGaugeTransformationGroup hΘ A B hs (ξ y)⟩, ?_⟩
  rw [sobolevGaugeTransformationGroup_smul_def, CovariantDerivative.sobolevGaugeExpHomeomorph_apply]
  exact ⟨hy.2.1, hyO⟩

omit [IsIsometricSMul G (AdjointModule IG G)] in
/-- **Connections of class `H^s` in Coulomb gauge with smooth curvature are smooth**: for
`dim M < 2 s` and a smooth tensorial two-form `ζ`, the connections `Θ + a` of
class `H^s` with curvature `ζ` and `d_Θ^* a = 0` are the smooth connections with these
properties. -/
theorem image_ofContMDiffSection_smoothFormalAdjoint_eq_zero_and_gaugeCurvature_eq
    (hs : finrank ℝ (CoordinateSpace n) < 2 * s) (ht : t + 1 ≤ s)
    (ζ : adTensorialForms G P I₀ IG 2) :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
    (fun η : adTensorialForms G P I₀ IG 1 ↦
        B.ofContMDiffSection s (adTensorialOneFormsEquivSection η)) ''
      {η | (covariantDerivative (F := AdjointModule IG G) Θ).smoothFormalAdjoint
          (leviCivitaConnection I₀ M) (adTensorialOneFormsEquivSection η) = 0 ∧
        gaugeCurvature β (Θ + η.val) = ζ.val} =
      {a | (covariantDerivative (F := AdjointModule IG G) Θ).sobolevFormalAdjointCLM A B
          (leviCivitaConnection I₀ M) (sub_add_cancel s 1).le a = 0 ∧
        sobolevCurvature hβ hΘ B C hs ht a = C.ofContMDiffSection t
          (adTensorialFormsEquivAdjointBundleForms G P I₀ IG 2 ζ).toContMDiffSection} := by
  have := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
  ext a
  constructor
  · rintro ⟨η, ⟨hη, hF⟩, rfl⟩
    refine ⟨?_, (sobolevCurvature_ofContMDiffSection_eq_iff hβ hΘ B C hs ht η ζ).2 hF⟩
    rw [CovariantDerivative.sobolevFormalAdjointCLM_ofContMDiffSection, hη, map_zero]
  · rintro ⟨ha, hF⟩
    have hadj := congrArg (A.inclusion (show t ≤ s - 1 by linarith)) ha
    rw [CovariantDerivative.inclusion_sobolevFormalAdjointCLM, map_zero] at hadj
    obtain ⟨η, hη, hη', hηF⟩ := exists_ofContMDiffSection_eq_and_smoothFormalAdjoint_eq_zero
      hβ hΘ A B C hs ht hF hadj
    exact ⟨η, ⟨hη', hηF⟩, hη⟩

omit [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsIsometricSMul G (AdjointModule IG G)] [IG.Boundaryless] in
/-- An element `u` of the stabilizer of `Θ` acts on smooth one-forms by `Φ_{u⁻¹}^*`. -/
private theorem sobolevGaugeTransform_eq_ofContMDiffSection_gaugePullback
    {u : gaugeGroup G P I₀ IG} (hu : u ∈ gaugeStabilizer Θ) (η : adTensorialForms G P I₀ IG 1) :
    sobolevGaugeTransform hΘ B s u (B.ofContMDiffSection s (adTensorialOneFormsEquivSection η)) =
      B.ofContMDiffSection s (adTensorialOneFormsEquivSection (gaugePullback u⁻¹ η)) := by
  rw [sobolevGaugeTransform_ofContMDiffSection, gaugeTransform_eq_gaugePullback_inv_add,
    (gaugeTransform_zero_eq_zero_iff hΘ).2 hu, add_zero]

omit [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsIsometricSMul G (AdjointModule IG G)] in
/-- An element of the stabilizer of `Θ` acts on smooth one-forms by `Φ_{u⁻¹}^*` for some smooth `u`
which fixes `Θ`. -/
private theorem exists_gaugeStabilizer_smul_eq (hs : finrank ℝ (CoordinateSpace n) < 2 * s)
    {g : sobolevGaugeTransformationGroup hΘ A B hs}
    (hg : g ∈ MulAction.stabilizer (sobolevGaugeTransformationGroup hΘ A B hs)
      (0 : B.sobolevSpace s)) :
    ∃ u ∈ gaugeStabilizer Θ, ∀ η : adTensorialForms G P I₀ IG 1,
      g • B.ofContMDiffSection s (adTensorialOneFormsEquivSection η) =
        B.ofContMDiffSection s (adTensorialOneFormsEquivSection (gaugePullback u⁻¹ η)) := by
  obtain ⟨u, hu, hk⟩ := (mem_stabilizer_sobolevGaugeTransformationGroup_zero_iff hΘ A B hs).1 hg
  refine ⟨u, hu, fun η ↦ ?_⟩
  rw [sobolevGaugeTransformationGroup_smul_def, ← hk, sobolevGaugeHomeomorph_apply,
    sobolevGaugeTransform_eq_ofContMDiffSection_gaugePullback hΘ B hu]

omit [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsIsometricSMul G (AdjointModule IG G)] in
/-- Let `Θ + η` have the stabilizer `Z_Θ ∩ Z_η`, and suppose that `Θ + η'` is in its gauge orbit
only if `η'` is in the orbit of `η` under `Z_Θ`. Then a Sobolev gauge transformation carrying
`Θ + η` to `Θ + η'` fixes `Θ`. -/
private theorem mem_stabilizer_zero_of_smul_eq (hs : finrank ℝ (CoordinateSpace n) < 2 * s)
    {η η' : adTensorialForms G P I₀ IG 1}
    (hstab : gaugeStabilizer (Θ + η.val) = gaugeStabilizer Θ ⊓ gaugeStabilizer η.val)
    (horb : Θ + η'.val ∈ MulAction.orbit (gaugeGroup G P I₀ IG) (Θ + η.val) →
      η'.val ∈ MulAction.orbit (gaugeStabilizer Θ) η.val)
    {g : sobolevGaugeTransformationGroup hΘ A B hs}
    (hg : g • B.ofContMDiffSection s (adTensorialOneFormsEquivSection η) =
      B.ofContMDiffSection s (adTensorialOneFormsEquivSection η')) :
    g ∈ MulAction.stabilizer (sobolevGaugeTransformationGroup hΘ A B hs)
      (0 : B.sobolevSpace s) := by
  -- The transformation `g` is given by a smooth gauge function `w`.
  obtain ⟨w, rfl⟩ := sobolevGaugeAction_surjective hΘ A B hs g
  rw [sobolevGaugeTransformationGroup_smul_def,
    sobolevGaugeAction_apply_ofContMDiffSection_eq_iff] at hg
  obtain ⟨hw, hg⟩ := hg
  have hwη : (⟨w.val, hw⟩ : gaugeGroup G P I₀ IG) • (Θ + η.val) = Θ + η'.val := by
    rw [← add_coe_gaugeTransform hΘ, hg]
  -- Some `v` in the stabilizer of `Θ` has the same effect on `Θ + η`, and `v⁻¹ w` fixes `Θ + η`.
  obtain ⟨v, hv⟩ := horb ⟨_, hwη⟩
  have hvΘ : v.val • Θ = Θ :=
    MulAction.mem_stabilizer_iff.1 ((stabilizer_eq_gaugeStabilizer Θ).ge v.property)
  have hvw : v.val⁻¹ * ⟨w.val, hw⟩ ∈ gaugeStabilizer (Θ + η.val) := by
    rw [← stabilizer_eq_gaugeStabilizer, MulAction.mem_stabilizer_iff, mul_smul, hwη,
      inv_smul_eq_iff, smul_add, hvΘ, ← hv]
    rfl
  rw [hstab] at hvw
  refine (mem_stabilizer_sobolevGaugeTransformationGroup_zero_iff hΘ A B hs).2 ⟨⟨w.val, hw⟩, ?_, ?_⟩
  · simpa using mul_mem v.property hvw.1
  · exact (congrArg Subtype.val (sobolevGaugeAction_of_mem_gaugeGroup hΘ A B hs hw)).symm

/-- **Only the stabilizer of `Θ` carries points of the small slice into the small slice.** There is
a neighbourhood `W` of `0` in `H^s` such that for every set `S` of smooth one-forms in Coulomb
gauge, the points of `S` with a translate under the stabilizer of `Θ` in `W` lie in `W`, and a
Sobolev gauge transformation carrying a point of `S ∩ W` into `S ∩ W` fixes `Θ`. -/
private theorem exists_mem_nhds_forall_mem_stabilizer_zero [CompactSpace G]
    (hs : finrank ℝ (CoordinateSpace n) < 2 * s) :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
    ∃ W ∈ 𝓝 (0 : B.sobolevSpace s), ∀ S ⊆ (fun η : adTensorialForms G P I₀ IG 1 ↦
          B.ofContMDiffSection s (adTensorialOneFormsEquivSection η)) ''
        {η | (covariantDerivative (F := AdjointModule IG G) Θ).smoothFormalAdjoint
          (leviCivitaConnection I₀ M) (adTensorialOneFormsEquivSection η) = 0},
      ∀ g : sobolevGaugeTransformationGroup hΘ A B hs, ∀ a ∈ S,
        (g ∈ MulAction.stabilizer (sobolevGaugeTransformationGroup hΘ A B hs)
          (0 : B.sobolevSpace s) → g • a ∈ W → a ∈ W) ∧
        (a ∈ W → g • a ∈ S → g • a ∈ W →
          g ∈ MulAction.stabilizer (sobolevGaugeTransformationGroup hΘ A B hs)
            (0 : B.sobolevSpace s)) := by
  have := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
  obtain ⟨W, hW, h, hWinv⟩ :=
    exists_mem_nhds_forall_gaugeStabilizer_add_eq_and_mem_orbit_iff (P := P) hΘ B hs
  refine ⟨W, hW, fun S hS g a ha ↦ ?_⟩
  obtain ⟨η, hη, rfl⟩ := hS ha
  refine ⟨fun hg hη' ↦ ?_, fun hηW hga hη'W ↦ ?_⟩
  · obtain ⟨u, hu, hgu⟩ := exists_gaugeStabilizer_smul_eq hΘ A B hs hg
    have h' := hWinv u hu _ (hgu η ▸ hη')
    rwa [← LinearMap.comp_apply, ← gaugePullback_mul, inv_mul_cancel, gaugePullback_one,
      LinearMap.id_apply] at h'
  · obtain ⟨η', hη', hg⟩ := hS hga
    exact mem_stabilizer_zero_of_smul_eq hΘ A B hs (h η hηW hη).1
      ((h η hηW hη).2 η' (Set.mem_of_eq_of_mem hg hη'W) hη').1 hg.symm

omit [IsIsometricSMul G (AdjointModule IG G)] in
/-- The part of the slice in a level of the curvature, with the action of the stabilizer of `Θ`. -/
private theorem exists_subMulAction_coe_eq_image
    (hs : finrank ℝ (CoordinateSpace n) < 2 * s) (ht : t + 1 ≤ s)
    {T : SubMulAction (sobolevGaugeTransformationGroup hΘ A B hs) (B.sobolevSpace s)}
    (hT : ∀ a, a ∈ T ↔ sobolevCurvature hβ hΘ B C hs ht a = C.ofContMDiffSection t
      (adTensorialFormsEquivAdjointBundleForms G P I₀ IG 2
        (adCurvature hβ hΘ)).toContMDiffSection) :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
    ∃ S : SubMulAction (MulAction.stabilizer (sobolevGaugeTransformationGroup hΘ A B hs)
        (0 : B.sobolevSpace s)) (B.sobolevSpace s),
      (S : Set (B.sobolevSpace s)) = (fun η : adTensorialForms G P I₀ IG 1 ↦
          B.ofContMDiffSection s (adTensorialOneFormsEquivSection η)) ''
        {η | (covariantDerivative (F := AdjointModule IG G) Θ).smoothFormalAdjoint
            (leviCivitaConnection I₀ M) (adTensorialOneFormsEquivSection η) = 0 ∧
          gaugeCurvature β (Θ + η.val) = gaugeCurvature β Θ} ∧
      ∀ a, a ∈ S ↔ (covariantDerivative (F := AdjointModule IG G) Θ).sobolevFormalAdjointCLM A B
        (leviCivitaConnection I₀ M) (sub_add_cancel s 1).le a = 0 ∧ a ∈ T := by
  have := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
  have h := image_ofContMDiffSection_smoothFormalAdjoint_eq_zero_and_gaugeCurvature_eq
    (P := P) hβ hΘ A B C hs ht (adCurvature hβ hΘ)
  rw [coe_adCurvature] at h
  simp only [← hT] at h
  refine ⟨⟨_, fun k a ha ↦ ?_⟩, rfl, fun a ↦ Set.ext_iff.1 h a⟩
  obtain ⟨u, hu, hk⟩ := exists_gaugeStabilizer_smul_eq hΘ A B hs k.property
  refine h.ge ⟨?_, T.smul_mem k.val (h.le ha).2⟩
  obtain ⟨η, hη, rfl⟩ := ha
  exact (congrArg _ (hk η)).trans <| by
    rw [CovariantDerivative.sobolevFormalAdjointCLM_ofContMDiffSection,
      (smoothFormalAdjoint_gaugePullback_eq_zero_iff_of_mem_gaugeStabilizer _ hΘ (inv_mem hu)
        η).2 hη.1, map_zero]

/-- **The Coulomb slice is a local model of the quotient of a level of the curvature.** Let `T` be a
`𝒢`-invariant set which consists of the connections `Θ + a` of class `H^s` with the curvature of
`Θ`, for the group `𝒢` of Sobolev gauge transformations. There is an open neighbourhood `U` of `0`
in `H^s` such that the smooth `η` in `U` with `d_Θ^* η = 0` and `F_{Θ + η} = F_Θ` form a slice in
`T` for the stabilizer of `Θ`. In particular the quotient of this set by the stabilizer of `Θ` is
homeomorphic, by `η ↦ [Θ + η]`, to an open neighbourhood of the class of `Θ` in `T / 𝒢`. -/
theorem exists_isSliceIn_smoothFormalAdjoint_eq_zero_and_gaugeCurvature_eq [CompactSpace G]
    (hs : finrank ℝ (CoordinateSpace n) < 2 * s) (ht : t + 1 ≤ s)
    {T : SubMulAction (sobolevGaugeTransformationGroup hΘ A B hs) (B.sobolevSpace s)}
    (hT : ∀ a, a ∈ T ↔ sobolevCurvature hβ hΘ B C hs ht a = C.ofContMDiffSection t
      (adTensorialFormsEquivAdjointBundleForms G P I₀ IG 2
        (adCurvature hβ hΘ)).toContMDiffSection) :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
    ∃ U : Set (B.sobolevSpace s), IsOpen U ∧ 0 ∈ U ∧
      ∃ Z : SubMulAction (MulAction.stabilizer (sobolevGaugeTransformationGroup hΘ A B hs)
          (0 : B.sobolevSpace s)) (B.sobolevSpace s),
        (Z : Set (B.sobolevSpace s)) = U ∩ (fun η : adTensorialForms G P I₀ IG 1 ↦
          B.ofContMDiffSection s (adTensorialOneFormsEquivSection η)) ''
            {η | (covariantDerivative (F := AdjointModule IG G) Θ).smoothFormalAdjoint
                (leviCivitaConnection I₀ M) (adTensorialOneFormsEquivSection η) = 0 ∧
              gaugeCurvature β (Θ + η.val) = gaugeCurvature β Θ} ∧
        Z.IsSliceIn T := by
  have := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
  obtain ⟨S, hS, hST⟩ := exists_subMulAction_coe_eq_image (P := P) hβ hΘ A B C hs ht hT
  obtain ⟨W, hW, h⟩ := exists_mem_nhds_forall_mem_stabilizer_zero (P := P) hΘ A B hs
  replace h := h S (by rw [hS]; exact image_mono fun _ hη ↦ hη.1)
  rw [← hS]
  refine S.exists_isOpen_inter_eq_and_isSliceIn (fun a ha ↦ ((hST a).1 ha).2) hW
    (fun g hg a ha ↦ (h g a ha).1 hg) (fun g a ha ↦ (h g a ha).2) ?_
  filter_upwards [eventually_forall_eventually_exists_smul_mem_ker (P := P) hΘ A B hs]
    with a h ha O hO
  filter_upwards [(h ((hST a).1 ha).1 O hO).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with y h hy
  exact h.imp fun g hg ↦ ⟨(hST _).2 ⟨hg.1, T.smul_mem g hy⟩, hg.2⟩

end TauCeti.AssociatedBundle
