/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.UnitaryGroup.Basic
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge.Stabilizer.RegularSemisimple
public import TauCeti.Topology.Algebra.UnitaryGroup
import Mathlib.GroupTheory.QuotientGroup.Finite
import TauCeti.Analysis.Matrix.UnitaryGroup.Center
import TauCeti.Analysis.Matrix.UnitaryGroup.Connected

/-!
# Gauge transformations of determinant one

The gauge transformations `u` of a principal `U(n)`-bundle `P` with `det u = 1` induce the identity
on the determinant bundle of `P`. They form a subgroup of the gauge group, which acts on the
connections with a fixed determinant connection.

The stabilizer of a connection `A` in the whole gauge group always contains the constant unit
scalars, and on the regular semisimple locus `H⁰_A(𝔰𝔲(n), P) = 0` over a connected base these have
finite index in it. Only the finitely many scalars `c • 1` with `c ^ n = 1` have determinant `1`. So
the stabilizer of `A` in the group of gauge transformations of determinant `1` is finite, not just
finite modulo the ineffective kernel of the action.

## Main definitions

* `TauCeti.PrincipalBundle.detOneGaugeGroup`: the group of gauge transformations of determinant
  `1`.

## Main results

* `TauCeti.PrincipalBundle.finite_gaugeStabilizer_inf_detOneGaugeGroup`: on the regular semisimple
  locus, finitely many gauge transformations of determinant `1` fix the connection.

## References

* M. F. Atiyah and R. Bott, *The Yang–Mills equations over Riemann surfaces*, Philos. Trans.
  Roy. Soc. London Ser. A 308 (1983), 523–615, §9.
-/

public section

noncomputable section

open Bundle Matrix
open Matrix.UnitaryGroup (detCircle)
open scoped ContDiff Manifold

namespace TauCeti.PrincipalBundle

variable {n : Type*} [Fintype n] [DecidableEq n]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {EU : Type*} [NormedAddCommGroup EU] [NormedSpace ℝ EU]
  {HU : Type*} [TopologicalSpace HU] {IU : ModelWithCorners ℝ EU HU}
  [ChartedSpace HU (unitaryGroup n ℂ)]
  {P : B → Type*} [TopologicalSpace (TotalSpace (unitaryGroup n ℂ) P)]
  [∀ b, TopologicalSpace (P b)] [FiberBundle (unitaryGroup n ℂ) P]
  [∀ b, MulAction (unitaryGroup n ℂ)ᵐᵒᵖ (P b)]
  [LieGroup IU ∞ (unitaryGroup n ℂ)]

variable (IB IU P) in
/-- The group of **gauge transformations of determinant `1`** of a principal `U(n)`-bundle. -/
def detOneGaugeGroup : Subgroup (gaugeGroup (unitaryGroup n ℂ) P IB IU) :=
  ((detCircle.compLeft (ManifoldTotalSpace (unitaryGroup n ℂ) P)).comp
    (gaugeGroup (unitaryGroup n ℂ) P IB IU).subtype).ker

/-- A gauge transformation has determinant `1` when its values do. -/
@[simp]
theorem mem_detOneGaugeGroup {u : gaugeGroup (unitaryGroup n ℂ) P IB IU} :
    u ∈ detOneGaugeGroup IB IU P ↔
      ∀ x, detCircle ((u : ManifoldTotalSpace (unitaryGroup n ℂ) P → unitaryGroup n ℂ) x) = 1 :=
  MonoidHom.mem_ker.trans funext_iff

variable [IsManifold IB ∞ B] [ContMDiffFiberBundle ∞ (unitaryGroup n ℂ) P IB IU]
  [PrincipalBundle (unitaryGroup n ℂ) P] [FiniteDimensional ℝ EU]
  [Nontrivial EB] [FiniteDimensional ℝ EB] [T2Space B] [SigmaCompactSpace B] [PreconnectedSpace B]

/-- Finitely many elements of the ineffective kernel have determinant `1`: they are constant unit
scalars `c • 1` with `c ^ n = 1`. -/
theorem finite_gaugeIneffectiveKernel_inf_detOneGaugeGroup :
    Finite (gaugeIneffectiveKernel (unitaryGroup n ℂ) P IB IU ⊓ detOneGaugeGroup IB IU P :
      Subgroup (gaugeGroup (unitaryGroup n ℂ) P IB IU)) := by
  rcases isEmpty_or_nonempty (ManifoldTotalSpace (unitaryGroup n ℂ) P) with hP | ⟨⟨x₀⟩⟩
  · have : Subsingleton (gaugeGroup (unitaryGroup n ℂ) P IB IU) :=
      ⟨fun _ _ ↦ Subtype.ext (funext isEmptyElim)⟩
    infer_instance
  have := Matrix.UnitaryGroup.finite_ker_detCircle_inf_center n
  -- Evaluation at `x₀` is injective, with values in the central elements of determinant `1`.
  refine Finite.of_injective (β := (detCircle.ker ⊓ Subgroup.center (unitaryGroup n ℂ) :
    Subgroup (unitaryGroup n ℂ))) (fun u ↦ ⟨u.val.val x₀, ?_⟩) fun u v huv ↦ ?_
  · obtain ⟨c, hc, hu⟩ := mem_gaugeIneffectiveKernel_iff_exists_mem_center.1 u.property.1
    exact ⟨mem_detOneGaugeGroup.1 u.property.2 x₀, by rw [hu]; exact hc⟩
  · exact Subtype.ext (eq_of_mem_gaugeIneffectiveKernel_of_apply_eq u.property.1 v.property.1
      (congrArg Subtype.val huv))

variable [IB.Boundaryless] [IU.Boundaryless]
  {β : EU →L[ℝ] EU →L[ℝ] EU}
  (hβ : ∀ a b : GroupLieAlgebra IU (unitaryGroup n ℂ), β a b = ⁅a, b⁆)
  {A : SmoothForm (IB.prod IU) (ManifoldTotalSpace (unitaryGroup n ℂ) P) EU 1}
  (hA : IsConnectionForm A)

/-- **The residual stabilizer with fixed determinant is finite.** Let `A` be a connection form on a
principal `U(n)`-bundle over a connected base of positive dimension, with `H⁰_A(𝔰𝔲(n), P) = 0`. Then
finitely many gauge transformations of determinant `1` fix `A`. -/
theorem finite_gaugeStabilizer_inf_detOneGaugeGroup (h : adDerivedCohomologyZero hβ hA = ⊥) :
    Finite (gaugeStabilizer A ⊓ detOneGaugeGroup IB IU P :
      Subgroup (gaugeGroup (unitaryGroup n ℂ) P IB IU)) := by
  set I := gaugeIneffectiveKernel (unitaryGroup n ℂ) P IB IU
  set H := gaugeStabilizer A ⊓ detOneGaugeGroup IB IU P
  -- The ineffective kernel has finite index in the stabilizer, hence in its subgroup `H`.
  have hfin := finiteIndex_gaugeIneffectiveKernel_subgroupOf_gaugeStabilizer hβ hA h
  have := Subgroup.isFiniteRelIndex_iff_finiteIndex.2 hfin
  have : (I.subgroupOf H).FiniteIndex := Subgroup.isFiniteRelIndex_iff_finiteIndex.1
    (Subgroup.isFiniteRelIndex_of_le_right I (inf_le_left : H ≤ gaugeStabilizer A))
  have hI := finite_gaugeIneffectiveKernel_inf_detOneGaugeGroup (n := n) (P := P) (IB := IB)
    (IU := IU)
  have : Finite (I.subgroupOf H) := by
    refine Finite.of_injective (β := (I ⊓ detOneGaugeGroup IB IU P : Subgroup _))
      (fun u ↦ ⟨u.val.val, u.property, u.val.property.2⟩) fun u v huv ↦ ?_
    have h' : u.val.val = v.val.val :=
      congrArg (fun w : (I ⊓ detOneGaugeGroup IB IU P : Subgroup _) ↦ w.val) huv
    exact Subtype.ext (Subtype.ext h')
  exact Finite.of_subgroup_quotient (I.subgroupOf H)

end TauCeti.PrincipalBundle
