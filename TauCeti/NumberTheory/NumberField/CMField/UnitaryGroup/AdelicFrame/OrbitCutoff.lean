/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.OrbitCutoff.Basic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame
import TauCeti.MeasureTheory.Group.OrbitCutoff.Conj
import TauCeti.MeasureTheory.Group.OrbitCutoff.Discrete
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Compact
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Discrete
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Haar

/-!
# Quotients by the rational points of moved spaces

Let `T` be a hermitian space over a CM field `E` with an adelic frame of signs `t`
(`TauCeti.FramedHermitianSpace`) and `k ∈ G(t)`. Moving the frame by `k` conjugates the rational
points, `Γ_{op k • T} = k⁻¹ Γ_T k` (`TauCeti.FramedHermitianSpace.rationalPoints_smul`), so left
translation by `k` identifies `[op k • T]` with `[T]`. For a left invariant measure on `G(t)` and a
measurable `Γ_T`-invariant function `F`, the function `h ↦ F (k h)` over `[op k • T]` has the
distribution of `F` over `[T]`
(`TauCeti.FramedHermitianSpace.identDistrib_cutoffMeasure_mul_left_smul`). The rational points are
discrete, so their actions have orbit cutoffs
(`TauCeti.FramedHermitianSpace.hasOrbitCutoff_rationalPoints`) and no cutoff needs to be supplied.
-/

public section

open MeasureTheory MulOpposite NumberField ProbabilityTheory

namespace TauCeti.FramedHermitianSpace

/-- The rational points `Γ_T`, a discrete subgroup, act on `G(t)` with an orbit cutoff. -/
instance hasOrbitCutoff_rationalPoints {E ι : Type*} [Field E] [NumberField E] [IsCMField E]
    [Fintype ι] [DecidableEq ι] {t : ι → ℤˣ} (T : FramedHermitianSpace E t)
    [MeasurableSpace (adelicUnitaryGroup E t)] [BorelSpace (adelicUnitaryGroup E t)] :
    HasOrbitCutoff (Measure.count : Measure T.rationalPoints) (adelicUnitaryGroup E t) := by
  have : IsClosed (T.rationalPoints : Set (adelicUnitaryGroup E t)) :=
    T.rationalPoints.isClosed_of_discreteTopology
  exact Subgroup.hasOrbitCutoff_of_isClosed _

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {t : ι → ℤˣ} (T : FramedHermitianSpace E t)
  [MeasurableSpace (adelicUnitaryGroup E t)] [BorelSpace (adelicUnitaryGroup E t)]

/-- **Integration over `[op k′ • T]` and `[T]`.** For a left invariant s-finite measure `μ` on
`G(t)`, `k′ ∈ G(t)` and a measurable `F` on `G(t)` invariant under left multiplication by the
rational points `Γ_T`, the function `h ↦ F(k′ h)` for the quotient measure of `μ` by the rational
points of the moved space `op k′ • T` has the same distribution as `F` for the quotient measure of
`μ` by `Γ_T`. -/
theorem identDistrib_cutoffMeasure_mul_left_smul (k : adelicUnitaryGroup E t)
    {μ : Measure (adelicUnitaryGroup E t)} [SFinite μ] [μ.IsMulLeftInvariant]
    {Z : Type*} [MeasurableSpace Z] {F : adelicUnitaryGroup E t → Z} (hF : Measurable F)
    (hF_inv : ∀ γ ∈ T.rationalPoints, ∀ g, F (γ * g) = F g) :
    IdentDistrib (fun g ↦ F (k * g)) F ((op k • T).rationalPoints.cutoffMeasure μ)
      (T.rationalPoints.cutoffMeasure μ) := by
  rw [rationalPoints_smul, unop_op]
  exact T.rationalPoints.identDistrib_cutoffMeasure_map_conj k hF hF_inv

end TauCeti.FramedHermitianSpace
