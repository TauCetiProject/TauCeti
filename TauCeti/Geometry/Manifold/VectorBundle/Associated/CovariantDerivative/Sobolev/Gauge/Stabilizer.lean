/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge.IneffectiveKernel
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge.Stabilizer.Evaluation
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Sobolev.TransformationGroup
import TauCeti.Algebra.Group.Subgroup.Map
import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.SectionTopology

/-!
# Stabilizers of Sobolev connections in the Sobolev gauge group

Let `P` be a principal `G`-bundle over a compact manifold `M` with a smooth connection form `Θ`,
and let `dim M < 2 s`. The gauge functions of class `H^(s + 1)`, the elements of
`TauCeti.AssociatedBundle.sobolevGaugeGroup`, act on the connections `Θ + a` of class `H^s` by
`TauCeti.AssociatedBundle.sobolevGaugeAction`. This file defines the stabilizer
`TauCeti.AssociatedBundle.sobolevGaugeStabilizer` of such a connection, as a group of gauge
functions, and compares it with the stabilizer of a smooth connection in the smooth gauge group
(`TauCeti.PrincipalBundle.gaugeStabilizer`).

The two stabilizers of a smooth connection are equal: a gauge function of class `H^(s + 1)` which
fixes a smooth connection is smooth. In particular the gauge functions of class `H^(s + 1)` which
fix all connections of class `H^s` are the elements of the ineffective kernel
`TauCeti.PrincipalBundle.gaugeIneffectiveKernel` of the smooth gauge group. So passing to Sobolev
completions changes neither the isotropy groups of smooth connections nor the subgroup which acts
trivially.

## Main definitions

* `TauCeti.AssociatedBundle.sobolevGaugeStabilizer`: the gauge functions of class `H^(s + 1)` which
  fix a connection of class `H^s`.
* `TauCeti.AssociatedBundle.gaugeStabilizerEquivSobolevGaugeStabilizer`: the isomorphism between the
  smooth and the Sobolev stabilizer of a smooth connection.

## Main results

* `TauCeti.AssociatedBundle.sobolevGaugeStabilizer_sobolevGaugeAction_apply`: stabilizers along an
  orbit are conjugate.
* `TauCeti.AssociatedBundle.map_sobolevGaugeAction_sobolevGaugeStabilizer`: the image in the group
  of transformations of the space of connections is the stabilizer there.
* `TauCeti.AssociatedBundle.sobolevGaugeStabilizer_ofContMDiffSection`: the Sobolev stabilizer of a
  smooth connection is its stabilizer in the smooth gauge group.
* `TauCeti.AssociatedBundle.stabilizer_ofContMDiffSection_le_stabilizer_iff`: inclusions between
  stabilizers of smooth connections may be tested in the smooth gauge group.
* `TauCeti.AssociatedBundle.mem_stabilizer_sobolevGaugeTransformationGroup_zero_iff`: the stabilizer
  of `Θ` in `sobolevGaugeTransformationGroup` consists of smooth gauge transformations.
* `TauCeti.AssociatedBundle.exists_gaugeStabilizer_smul_ofContMDiffSection_eq`: this stabilizer acts
  on smooth one-forms by pullback along smooth gauge transformations which fix `Θ`.
* `TauCeti.AssociatedBundle.ker_sobolevGaugeAction`: the gauge functions which act trivially are the
  smooth ones which do.

## References

* S. K. Donaldson and P. B. Kronheimer, *The Geometry of Four-Manifolds*, Oxford University Press,
  1990, §4.2 (Sobolev gauge transformations and isotropy groups of connections).
* J. Huebschmann, *The singularities of Yang–Mills connections for bundles on a surface. I. The
  local model*, Math. Z. 220 (1995), 595–609, arXiv:dg-ga/9411006v1, §1.2 and §2 (stabilizers of
  connections).
-/

public section

noncomputable section

open Bundle Module
open scoped Manifold ContDiff
open TauCeti.Lie (AdjointModule)

namespace TauCeti.AssociatedBundle

open PrincipalBundle

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [CompactSpace M]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG} [IG.Boundaryless]
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  {P : M → Type*} [TopologicalSpace (TotalSpace G P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle G P] [∀ x, MulAction Gᵐᵒᵖ (P x)] [PrincipalBundle G P]
  [ContMDiffFiberBundle ∞ G P 𝓘(ℝ, E) IG]
  [ContMDiffVectorBundle ∞ (AdjointModule IG G) (AdjointBundle IG G P) 𝓘(ℝ, E)]
  {Θ : SmoothForm (𝓘(ℝ, E).prod IG) (ManifoldTotalSpace G P) EG 1} (hΘ : IsConnectionForm Θ)
  (A : SquareChartPartition ι 𝓘(ℝ, E) (AdjointModule IG G →L[ℝ] ℝ)
    (fun x ↦ AdjointBundle IG G P x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x))
  (B : SquareChartPartition κ 𝓘(ℝ, E) ((E →L[ℝ] AdjointModule IG G) →L[ℝ] ℝ)
    (fun x : M ↦ (TangentSpace 𝓘(ℝ, E) x →L[ℝ] AdjointBundle IG G P x) →L[ℝ]
      DensityBundle 𝓘(ℝ, E) M x)) {s : ℝ} (hs : finrank ℝ E < 2 * s)

local notation "I₀" => 𝓘(ℝ, E)

/-! ### The stabilizer -/

/-- **The stabilizer of the connection `Θ + a` of class `H^s`** in the group `sobolevGaugeGroup` of
gauge functions of class `H^(s + 1)`, `dim M < 2 s`. -/
def sobolevGaugeStabilizer (a : B.sobolevSpace s) :
    Subgroup (sobolevGaugeGroup (P := P) A (hs.trans (by linarith) : _ < 2 * (s + 1))) :=
  (MulAction.stabilizer (sobolevGaugeTransformationGroup hΘ A B hs) a).comap
    (sobolevGaugeAction hΘ A B hs)

/-- A gauge function lies in the stabilizer of `Θ + a` if and only if its action fixes `a`. -/
@[simp]
theorem mem_sobolevGaugeStabilizer_iff {a : B.sobolevSpace s}
    {u : sobolevGaugeGroup (P := P) A (hs.trans (by linarith) : _ < 2 * (s + 1))} :
    u ∈ sobolevGaugeStabilizer hΘ A B hs a ↔ (sobolevGaugeAction hΘ A B hs u).val a = a := by
  rw [sobolevGaugeStabilizer, Subgroup.mem_comap, MulAction.mem_stabilizer_iff,
    sobolevGaugeTransformationGroup_smul_def]

/-- **Stabilizers along an orbit are conjugate**: the stabilizer of `u • (Θ + a)` is the conjugate
by `u` of the stabilizer of `Θ + a`. -/
theorem sobolevGaugeStabilizer_sobolevGaugeAction_apply (a : B.sobolevSpace s)
    (u : sobolevGaugeGroup (P := P) A (hs.trans (by linarith) : _ < 2 * (s + 1))) :
    sobolevGaugeStabilizer hΘ A B hs ((sobolevGaugeAction hΘ A B hs u).val a) =
      (sobolevGaugeStabilizer hΘ A B hs a).map (MulAut.conj u).toMonoidHom := by
  rw [sobolevGaugeStabilizer, sobolevGaugeStabilizer, ← sobolevGaugeTransformationGroup_smul_def,
    MulAction.stabilizer_smul_eq_stabilizer_map_conj]
  exact Subgroup.comap_map_conj _ (sobolevGaugeAction hΘ A B hs) u

/-- The image of the stabilizer of `Θ + a` in the group `sobolevGaugeTransformationGroup` of
transformations of the space of connections is the stabilizer of `a` in that group. -/
theorem map_sobolevGaugeAction_sobolevGaugeStabilizer (a : B.sobolevSpace s) :
    (sobolevGaugeStabilizer hΘ A B hs a).map (sobolevGaugeAction hΘ A B hs) =
      MulAction.stabilizer (sobolevGaugeTransformationGroup hΘ A B hs) a :=
  Subgroup.map_comap_eq_self_of_surjective (sobolevGaugeAction_surjective hΘ A B hs) _

/-! ### Smooth connections -/

/-- **A gauge function of class `H^(s + 1)` which fixes a smooth connection is smooth**: an element
of `sobolevGaugeGroup` lies in the stabilizer of the smooth connection `Θ + η` if and only if it is
a smooth gauge function in the stabilizer of the connection form `Θ + η`. -/
theorem mem_sobolevGaugeStabilizer_ofContMDiffSection_iff {η : adTensorialForms G P I₀ IG 1}
    {u : sobolevGaugeGroup (P := P) A (hs.trans (by linarith) : _ < 2 * (s + 1))} :
    u ∈ sobolevGaugeStabilizer hΘ A B hs
        (B.ofContMDiffSection s (adTensorialOneFormsEquivSection η)) ↔
      ∃ hu : u.val ∈ gaugeGroup G P I₀ IG, ⟨u.val, hu⟩ ∈ gaugeStabilizer (Θ + η.val) := by
  rw [mem_sobolevGaugeStabilizer_iff, sobolevGaugeAction_apply_ofContMDiffSection_eq_iff]
  refine exists_congr fun hu ↦ ?_
  rw [← stabilizer_eq_gaugeStabilizer, MulAction.mem_stabilizer_iff, ← add_coe_gaugeTransform hΘ,
    add_right_inj, Subtype.coe_inj]

/-- **The Sobolev and the smooth stabilizer of a smooth connection are equal**, as groups of gauge
functions. -/
theorem sobolevGaugeStabilizer_ofContMDiffSection (η : adTensorialForms G P I₀ IG 1) :
    sobolevGaugeStabilizer hΘ A B hs (B.ofContMDiffSection s (adTensorialOneFormsEquivSection η)) =
      (gaugeStabilizer (Θ + η.val)).map
        (Subgroup.inclusion (gaugeGroup_le_sobolevGaugeGroup A _)) := by
  ext u
  rw [mem_sobolevGaugeStabilizer_ofContMDiffSection_iff, Subgroup.mem_map]
  exact ⟨fun ⟨hu, h⟩ ↦ ⟨⟨u.val, hu⟩, h, rfl⟩, by rintro ⟨v, hv, rfl⟩; exact ⟨v.property, hv⟩⟩

/-- **The isomorphism between the smooth and the Sobolev stabilizer of a smooth connection**, given
by the inclusion of the smooth gauge functions into those of class `H^(s + 1)`. -/
def gaugeStabilizerEquivSobolevGaugeStabilizer (η : adTensorialForms G P I₀ IG 1) :
    gaugeStabilizer (Θ + η.val) ≃* sobolevGaugeStabilizer hΘ A B hs
      (B.ofContMDiffSection s (adTensorialOneFormsEquivSection η)) :=
  ((gaugeStabilizer (Θ + η.val)).equivMapOfInjective _
    (Subgroup.inclusion_injective (gaugeGroup_le_sobolevGaugeGroup A _))).trans
      (MulEquiv.subgroupCongr (sobolevGaugeStabilizer_ofContMDiffSection hΘ A B hs η).symm)

/-- The isomorphism does not change the gauge function. -/
@[simp]
theorem coe_gaugeStabilizerEquivSobolevGaugeStabilizer_apply (η : adTensorialForms G P I₀ IG 1)
    (u : gaugeStabilizer (Θ + η.val)) :
    ((gaugeStabilizerEquivSobolevGaugeStabilizer hΘ A B hs η u).val :
      ManifoldTotalSpace G P → G) = u.val.val :=
  (rfl)

/-- The inverse isomorphism does not change the gauge function. -/
@[simp]
theorem coe_gaugeStabilizerEquivSobolevGaugeStabilizer_symm_apply (η : adTensorialForms G P I₀ IG 1)
    (u : sobolevGaugeStabilizer hΘ A B hs
      (B.ofContMDiffSection s (adTensorialOneFormsEquivSection η))) :
    ((((gaugeStabilizerEquivSobolevGaugeStabilizer hΘ A B hs η).symm u : gaugeStabilizer _) :
      gaugeGroup G P I₀ IG) : ManifoldTotalSpace G P → G) = u.val.val := by
  rw [← coe_gaugeStabilizerEquivSobolevGaugeStabilizer_apply hΘ A B hs η, MulEquiv.apply_symm_apply]

/-- The values at a point of the elements of the Sobolev stabilizer of a smooth connection are those
of the elements of its smooth stabilizer. -/
theorem map_evalSobolevGauge_sobolevGaugeStabilizer_ofContMDiffSection
    (η : adTensorialForms G P I₀ IG 1) (y₀ : ManifoldTotalSpace G P) :
    (sobolevGaugeStabilizer hΘ A B hs
      (B.ofContMDiffSection s (adTensorialOneFormsEquivSection η))).map (evalSobolevGauge A _ y₀) =
        (evalGaugeStabilizer (Θ + η.val) y₀).range := by
  rw [sobolevGaugeStabilizer_ofContMDiffSection, Subgroup.map_map]
  ext g
  simp [Subgroup.mem_map]

/-- Inclusions between the stabilizers of smooth connections in the group of Sobolev gauge
transformations are inclusions between their stabilizers in the smooth gauge group. -/
theorem stabilizer_ofContMDiffSection_le_stabilizer_iff {η η' : adTensorialForms G P I₀ IG 1} :
    MulAction.stabilizer (sobolevGaugeTransformationGroup hΘ A B hs)
          (B.ofContMDiffSection s (adTensorialOneFormsEquivSection η)) ≤
        MulAction.stabilizer (sobolevGaugeTransformationGroup hΘ A B hs)
          (B.ofContMDiffSection s (adTensorialOneFormsEquivSection η')) ↔
      gaugeStabilizer (Θ + η.val) ≤ gaugeStabilizer (Θ + η'.val) := by
  have h (ζ : adTensorialForms G P I₀ IG 1) :
      (MulAction.stabilizer (sobolevGaugeTransformationGroup hΘ A B hs)
        (B.ofContMDiffSection s (adTensorialOneFormsEquivSection ζ))).comap
          (sobolevGaugeAction hΘ A B hs) = (gaugeStabilizer (Θ + ζ.val)).map
            (Subgroup.inclusion (gaugeGroup_le_sobolevGaugeGroup A _)) :=
    (Subgroup.ext fun _ ↦ (mem_sobolevGaugeStabilizer_iff hΘ A B hs).symm).trans
      (sobolevGaugeStabilizer_ofContMDiffSection hΘ A B hs ζ)
  rw [← Subgroup.comap_le_comap_of_surjective (sobolevGaugeAction_surjective hΘ A B hs), h, h,
    Subgroup.map_le_map_iff_of_injective (Subgroup.inclusion_injective _)]

/-! ### The stabilizer of the reference connection -/

/-- The action of the stabilizer of a connection in `sobolevGaugeTransformationGroup` on the space
of `H^s` connections, stated separately because its search is slow for Sobolev spaces. It is
reducible, so that it agrees with the action of a subgroup in instance search. -/
@[reducible]
instance instMulActionStabilizerSobolevGaugeTransformationGroup (a : B.sobolevSpace s) :
    MulAction (MulAction.stabilizer (sobolevGaugeTransformationGroup hΘ A B hs) a)
      (B.sobolevSpace s) :=
  Subgroup.instMulActionSubtypeMem

/-- The scalar multiplication underlying `instMulActionStabilizerSobolevGaugeTransformationGroup`,
as a shortcut for instance search. -/
@[reducible]
instance instSMulStabilizerSobolevGaugeTransformationGroup (a : B.sobolevSpace s) :
    SMul (MulAction.stabilizer (sobolevGaugeTransformationGroup hΘ A B hs) a) (B.sobolevSpace s) :=
  (instMulActionStabilizerSobolevGaugeTransformationGroup hΘ A B hs a).toSMul

/-- The action of the stabilizer of a connection in `sobolevGaugeTransformationGroup` on an
invariant subset of the space of `H^s` connections, as a shortcut for instance search. -/
@[reducible]
instance instMulActionStabilizerSobolevGaugeTransformationGroupSubMulAction
    (a : B.sobolevSpace s)
    (Z : SubMulAction (MulAction.stabilizer (sobolevGaugeTransformationGroup hΘ A B hs) a)
      (B.sobolevSpace s)) :
    MulAction (MulAction.stabilizer (sobolevGaugeTransformationGroup hΘ A B hs) a) Z :=
  Z.mulAction

/-- **The stabilizer of `Θ` in the group of Sobolev gauge transformations** of the space of
connections of class `H^s` consists of the smooth gauge transformations which fix `Θ`. -/
theorem mem_stabilizer_sobolevGaugeTransformationGroup_zero_iff
    {g : sobolevGaugeTransformationGroup hΘ A B hs} :
    g ∈ MulAction.stabilizer (sobolevGaugeTransformationGroup hΘ A B hs) (0 : B.sobolevSpace s) ↔
      ∃ u ∈ gaugeStabilizer Θ, sobolevGaugeHomeomorph hΘ B s u = g.val := by
  have h0 : B.ofContMDiffSection s (adTensorialOneFormsEquivSection
      (0 : adTensorialForms G P I₀ IG 1)) = 0 := by
    rw [LinearEquiv.map_zero, LinearMap.map_zero]
  rw [← map_sobolevGaugeAction_sobolevGaugeStabilizer, ← h0,
    sobolevGaugeStabilizer_ofContMDiffSection, ZeroMemClass.coe_zero, add_zero, Subgroup.map_map,
    Subgroup.mem_map]
  refine exists_congr fun u ↦ and_congr_right fun _ ↦ ?_
  rw [Subtype.ext_iff]
  exact Eq.congr_left (congrArg Subtype.val (sobolevGaugeAction_of_mem_gaugeGroup hΘ A B hs
    u.property))

/-- An element of the stabilizer of `Θ` in the group of Sobolev gauge transformations acts on smooth
one-forms by `Φ_{u⁻¹}^*` for some smooth `u` which fixes `Θ`. -/
theorem exists_gaugeStabilizer_smul_ofContMDiffSection_eq
    {g : sobolevGaugeTransformationGroup hΘ A B hs}
    (hg : g ∈ MulAction.stabilizer (sobolevGaugeTransformationGroup hΘ A B hs)
      (0 : B.sobolevSpace s)) :
    ∃ u ∈ gaugeStabilizer Θ, ∀ η : adTensorialForms G P I₀ IG 1,
      g • B.ofContMDiffSection s (adTensorialOneFormsEquivSection η) =
        B.ofContMDiffSection s (adTensorialOneFormsEquivSection (gaugePullback u⁻¹ η)) := by
  obtain ⟨u, hu, hk⟩ := (mem_stabilizer_sobolevGaugeTransformationGroup_zero_iff hΘ A B hs).1 hg
  refine ⟨u, hu, fun η ↦ ?_⟩
  rw [sobolevGaugeTransformationGroup_smul_def, ← hk, sobolevGaugeHomeomorph_apply,
    sobolevGaugeTransform_ofContMDiffSection_of_mem_gaugeStabilizer hΘ B s hu]

/-! ### Gauge functions which act trivially -/

/-- **The gauge functions of class `H^(s + 1)` which fix all connections of class `H^s`** are the
smooth gauge functions which fix all smooth connections. So `sobolevGaugeTransformationGroup` is the
quotient of `sobolevGaugeGroup` by the ineffective kernel of the smooth gauge group. -/
theorem ker_sobolevGaugeAction :
    (sobolevGaugeAction (P := P) hΘ A B hs).ker = (gaugeIneffectiveKernel G P I₀ IG).map
      (Subgroup.inclusion (gaugeGroup_le_sobolevGaugeGroup A _)) := by
  have key {u : sobolevGaugeGroup (P := P) A (hs.trans (by linarith) : _ < 2 * (s + 1))} :
      u ∈ (sobolevGaugeAction (P := P) hΘ A B hs).ker ↔
        ∀ η, u ∈ sobolevGaugeStabilizer hΘ A B hs
          (B.ofContMDiffSection s (adTensorialOneFormsEquivSection η)) := by
    simp only [mem_sobolevGaugeStabilizer_iff, MonoidHom.mem_ker]
    refine ⟨fun h η ↦ by rw [h, Subgroup.coe_one, Homeomorph.one_apply],
      fun h ↦ Subtype.ext (Homeomorph.ext fun a ↦ ?_)⟩
    rw [Subgroup.coe_one, Homeomorph.one_apply]
    exact congrFun ((denseRange_ofContMDiffSection_adTensorialOneFormsEquivSection B s).equalizer
      (sobolevGaugeAction hΘ A B hs u).val.continuous continuous_id (funext h)) a
  ext u
  simp only [key, mem_sobolevGaugeStabilizer_ofContMDiffSection_iff, Subgroup.mem_map]
  constructor
  · intro h
    obtain ⟨hu, -⟩ := h 0
    refine ⟨⟨u.val, hu⟩, mem_gaugeIneffectiveKernel_iff.2 fun A' hA' ↦ ?_, rfl⟩
    obtain ⟨_, h'⟩ := h ⟨A' - Θ, mem_adTensorialForms.2 (hA'.isAdTensorialForm_sub hΘ)⟩
    rw [add_sub_cancel] at h'
    exact mem_gaugeStabilizer_iff.1 h'
  · rintro ⟨v, hv, rfl⟩ η
    exact ⟨v.property, gaugeIneffectiveKernel_le_gaugeStabilizer
      (hΘ.add_isAdTensorialForm (mem_adTensorialForms.1 η.property)) hv⟩

end TauCeti.AssociatedBundle
