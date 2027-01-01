/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.UnitaryGroup.Basic
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge.Stabilizer.Residual
public import TauCeti.Topology.Algebra.UnitaryGroup
import TauCeti.Analysis.Matrix.UnitaryGroup.Center
import TauCeti.Analysis.Matrix.UnitaryGroup.Connected
import TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge.Stabilizer.RegularSemisimple

/-!
# Gauge transformations of determinant one

Let `P → B` be a principal `U(n)`-bundle. The gauge transformations of determinant `1` are those
which act trivially on the determinant bundle of `P`, so they preserve the determinant connection
of every connection on `P`. They form a normal subgroup `𝒢₁` of the gauge group.

The gauge group never acts effectively on connections, since the constant unit scalars act
trivially; they form the ineffective kernel `I_P`. In `𝒢₁` only those of determinant `1` are left,
the `n`-th roots of unity. So the finiteness of the residual stabilizer `Stab(A) / I_P` on the
regular semisimple locus `H⁰_A(𝔰𝔲(n), P) = 0` becomes the finiteness of the stabilizer
`Stab(A) ∩ 𝒢₁` of `A` in `𝒢₁`, with no quotient.

## Main definitions

* `TauCeti.PrincipalBundle.detOneGaugeGroup`: the gauge transformations of determinant `1`.

## Main results

* `TauCeti.PrincipalBundle.mem_gaugeIneffectiveKernel_inf_detOneGaugeGroup_iff`: those which act
  trivially on all connections are the constant central elements of determinant `1`.
* `TauCeti.PrincipalBundle.finite_gaugeStabilizer_inf_detOneGaugeGroup`: on the regular semisimple
  locus, the stabilizer of a connection in `𝒢₁` is finite.

## References

* M. F. Atiyah and R. Bott, *The Yang–Mills equations over Riemann surfaces*, Philos. Trans.
  Roy. Soc. London Ser. A 308 (1983), 523–615, §§6 and 9.
* J. Huebschmann, *The singularities of Yang–Mills connections for bundles on a surface. I. The
  local model*, Math. Z. 220 (1995), 595–609, arXiv:dg-ga/9411006, §1.2.
-/

public section

noncomputable section

open Bundle Manifold
open Matrix.UnitaryGroup (detCircle)
open scoped ContDiff Manifold

namespace TauCeti.PrincipalBundle

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {n : Type*} [Fintype n] [DecidableEq n]
  {B : Type*} {P : B → Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  {EU : Type*} [NormedAddCommGroup EU] [NormedSpace ℝ EU]
  {HU : Type*} [TopologicalSpace HU] {IU : ModelWithCorners ℝ EU HU}
  [ChartedSpace HU (Matrix.unitaryGroup n ℂ)] [LieGroup IU ∞ (Matrix.unitaryGroup n ℂ)]
  [TopologicalSpace (TotalSpace (Matrix.unitaryGroup n ℂ) P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle (Matrix.unitaryGroup n ℂ) P] [∀ b, MulAction (Matrix.unitaryGroup n ℂ)ᵐᵒᵖ (P b)]

local notation "U" => Matrix.unitaryGroup n ℂ

variable (n P IB IU) in
/-- The **gauge transformations of determinant `1`** of a principal `U(n)`-bundle: the gauge
functions `u` with `det u(x) = 1` for every point `x` of the total space. -/
def detOneGaugeGroup : Subgroup (gaugeGroup U P IB IU) :=
  ⨅ x, (detCircle.comp (evalGauge U P IB IU x)).ker

/-- A gauge function is in `detOneGaugeGroup` exactly when its values have determinant `1`. -/
@[simp]
theorem mem_detOneGaugeGroup_iff {u : gaugeGroup U P IB IU} :
    u ∈ detOneGaugeGroup n P IB IU ↔
      ∀ x, detCircle ((u : ManifoldTotalSpace U P → U) x) = 1 := by
  simp only [detOneGaugeGroup, Subgroup.mem_iInf, MonoidHom.mem_ker, MonoidHom.comp_apply,
    evalGauge_apply]

/-- The gauge transformations of determinant `1` form a normal subgroup. -/
instance normal_detOneGaugeGroup : (detOneGaugeGroup n P IB IU).Normal :=
  Subgroup.normal_iInf_normal fun _ ↦ MonoidHom.normal_ker _

variable [PrincipalBundle (Matrix.unitaryGroup n ℂ) P] [IsManifold IB ∞ B]
  [ContMDiffFiberBundle ∞ (Matrix.unitaryGroup n ℂ) P IB IU]
  [FiniteDimensional ℝ EU] [Nontrivial EB] [FiniteDimensional ℝ EB] [T2Space B]
  [SigmaCompactSpace B] [PreconnectedSpace B]

/-- **The gauge transformations of determinant `1` which act trivially on all connections** are the
constant ones with a central value of determinant `1`, that is, with value a scalar matrix `c • 1`
with `cⁿ = 1` (`Matrix.UnitaryGroup.mem_center_inf_ker_detCircle_iff`). -/
theorem mem_gaugeIneffectiveKernel_inf_detOneGaugeGroup_iff {u : gaugeGroup U P IB IU} :
    u ∈ gaugeIneffectiveKernel U P IB IU ⊓ detOneGaugeGroup n P IB IU ↔
      ∃ c ∈ Subgroup.center U ⊓ (detCircle : U →* Circle).ker,
        (u : ManifoldTotalSpace U P → U) = fun _ ↦ c := by
  rw [Subgroup.mem_inf, mem_gaugeIneffectiveKernel_iff_exists_mem_center, mem_detOneGaugeGroup_iff]
  constructor
  · rintro ⟨⟨c, hc, hu⟩, hd⟩
    rcases isEmpty_or_nonempty (ManifoldTotalSpace U P) with hP | ⟨⟨x⟩⟩
    · exact ⟨1, one_mem _, funext fun x ↦ isEmptyElim x⟩
    · exact ⟨c, ⟨hc, MonoidHom.mem_ker.2 (by simpa only [hu] using hd x)⟩, hu⟩
  · rintro ⟨c, ⟨hc, hd⟩, hu⟩
    exact ⟨⟨c, hc, hu⟩, fun x ↦ by simpa only [hu] using MonoidHom.mem_ker.1 hd⟩

/-- Only finitely many gauge transformations of determinant `1` act trivially on all connections. -/
instance finite_gaugeIneffectiveKernel_inf_detOneGaugeGroup :
    Finite (gaugeIneffectiveKernel U P IB IU ⊓ detOneGaugeGroup n P IB IU :
      Subgroup (gaugeGroup U P IB IU)) := by
  have h (u : (gaugeIneffectiveKernel U P IB IU ⊓ detOneGaugeGroup n P IB IU :
      Subgroup (gaugeGroup U P IB IU))) :=
    mem_gaugeIneffectiveKernel_inf_detOneGaugeGroup_iff.1 u.property
  choose c hc hu using h
  refine Finite.of_injective (fun u ↦ (⟨c u, hc u⟩ :
    (Subgroup.center U ⊓ (detCircle : U →* Circle).ker : Subgroup U))) fun u v huv ↦ ?_
  have hcuv : c u = c v := congrArg Subtype.val huv
  exact Subtype.ext <| Subtype.ext <| by rw [hu, hu, hcuv]

/-- **The stabilizer in the gauge transformations of determinant `1` is finite on the regular
semisimple locus.** Let `A` be a connection form on a principal `U(n)`-bundle over a connected base.
If `H⁰_A(𝔰𝔲(n), P) = 0`, then only finitely many gauge transformations of determinant `1` fix `A`.
They include the constant ones with value an `n`-th root of unity. -/
theorem finite_gaugeStabilizer_inf_detOneGaugeGroup [IB.Boundaryless] [IU.Boundaryless]
    {β : EU →L[ℝ] EU →L[ℝ] EU} (hβ : ∀ a b : GroupLieAlgebra IU U, β a b = ⁅a, b⁆)
    {A : SmoothForm (IB.prod IU) (ManifoldTotalSpace U P) EU 1} (hA : IsConnectionForm A)
    (h : adDerivedCohomologyZero hβ hA = ⊥) :
    Finite (gaugeStabilizer A ⊓ detOneGaugeGroup n P IB IU : Subgroup (gaugeGroup U P IB IU)) := by
  -- The ineffective kernel has finite index in the stabilizer, and meets `𝒢₁` in a finite group.
  have hi := finiteIndex_gaugeIneffectiveKernel_subgroupOf_gaugeStabilizer hβ hA h
  refine (Subgroup.finite_iff_finite_and_finiteIndex
    (H := (gaugeIneffectiveKernel U P IB IU).subgroupOf
      (gaugeStabilizer A ⊓ detOneGaugeGroup n P IB IU))).2 ⟨?_, ⟨fun h0 ↦ hi.index_ne_zero
        (Subgroup.relIndex_eq_zero_of_le_right inf_le_left h0)⟩⟩
  refine Finite.of_injective (β := (gaugeIneffectiveKernel U P IB IU ⊓ detOneGaugeGroup n P IB IU :
    Subgroup (gaugeGroup U P IB IU)))
    (fun u ↦ ⟨u.val.val, Subgroup.mem_subgroupOf.1 u.property, u.val.property.2⟩) fun u v huv ↦ ?_
  exact Subtype.ext <| Subtype.ext <| Subtype.mk.inj huv

end TauCeti.PrincipalBundle
