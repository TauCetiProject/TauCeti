/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import TauCeti.MeasureTheory.Constructions.Polish.Units
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Basic
public import TauCeti.NumberTheory.NumberField.Countable
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.BorelSpace
public import TauCeti.Topology.MetricSpace.Polish.Matrix
import TauCeti.MeasureTheory.Group.Measure

/-!
# The Haar measure of the finite adelic unitary group

Let `E` be a CM field and `G_f = U(1_n)(𝔸_f)` its finite adelic unitary group
(`TauCeti.finiteAdelicUnitaryGroup`), with the open compact subgroup `K₀ = G_f ∩ GL_n(Ô)`
(`TauCeti.integralAdelicUnitaryGroup`). The group `G_f` is locally compact, and it carries the
Borel σ-algebra: the finite adeles are Polish, so are the matrices over them and their units
`GL_n(𝔸_f)`, whose σ-algebra pulled back along `Units.val` is Borel (`Units.borelSpace`), and
`G_f` is a subspace.

This file defines the left Haar measure `TauCeti.finiteAdelicUnitaryGroup.haar E ι` of `G_f`
normalised by `vol(K₀) = 1`, and computes the volume of every level `K` (an open subgroup of
`K₀`, `TauCeti.IsUnitaryLevel`): `vol(K) = [K₀ : K]⁻¹`. The measure is a named measure rather
than a `MeasureSpace` instance, so that it cannot clash with a `volume` that a future
`MeasureSpace` instance on `GL_n(𝔸_f)` would induce on the subtype `G_f`.

## Main definitions

* `TauCeti.integralAdelicUnitaryGroup.positiveCompacts E ι`: `K₀` as a compact set with nonempty
  interior, on which the Haar measure is normalised.
* `TauCeti.finiteAdelicUnitaryGroup.haar E ι`: the left Haar measure on `G_f` with
  `vol(K₀) = 1`.

## Main results

* `TauCeti.finiteAdelicUnitaryGroup.haar_integralAdelicUnitaryGroup`: `vol(K₀) = 1`.
* `TauCeti.finiteAdelicUnitaryGroup.eq_smul_haar`: every σ-finite left-invariant measure `μ` on
  `G_f` is `μ(K₀) • haar`.
* `TauCeti.IsUnitaryLevel.haar_eq_inv_relIndex`: `vol(K) = [K₀ : K]⁻¹` for every level `K`, with
  the real-valued form `TauCeti.IsUnitaryLevel.haar_real_eq_inv_relIndex`.

## Attribution

The normalisation and the volume of a level follow the `MeasureSpace` instance on `New.Gf`,
`New.volume_stdLevel` (`src/Lib/Adelic/Unitary/Defs.lean`) and
`New.measureReal_eq_inv_stdLevelIndex` (`src/Lib/Adelic/Reduction/DefiniteClassSums.lean`) of
grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC,
commit `72fead1`) [ShortProof]. The formalization here is independent of that code.

## References

* A. Borel, *Some finiteness properties of adele groups over number fields*, Publ. Math. IHÉS 16
  (1963), §§4–5.
-/

public section
noncomputable section

open MeasureTheory Measure NumberField
open scoped ENNReal

namespace TauCeti

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι]

variable (E ι) in
/-- `K₀ = G_f ∩ GL_n(Ô)` as a compact subset of `G_f` with nonempty interior: it is compact and
open. -/
def integralAdelicUnitaryGroup.positiveCompacts :
    TopologicalSpace.PositiveCompacts (finiteAdelicUnitaryGroup E ι) where
  carrier := integralAdelicUnitaryGroup E ι
  isCompact' := isCompact_integralAdelicUnitaryGroup E ι
  interior_nonempty' := by
    rw [(isOpen_integralAdelicUnitaryGroup E ι).interior_eq]
    exact ⟨1, one_mem _⟩

variable (E ι) in
@[simp]
theorem integralAdelicUnitaryGroup.coe_positiveCompacts :
    (integralAdelicUnitaryGroup.positiveCompacts E ι : Set (finiteAdelicUnitaryGroup E ι)) =
      integralAdelicUnitaryGroup E ι :=
  (rfl)

namespace finiteAdelicUnitaryGroup

variable (E ι) in
/-- The **Haar measure of `G_f`**: the left Haar measure of the finite adelic unitary group
`G_f = U(1_n)(𝔸_f)` normalised so that its open compact subgroup `K₀ = G_f ∩ GL_n(Ô)` has mass
one. -/
def haar : Measure (finiteAdelicUnitaryGroup E ι) :=
  haarMeasure (integralAdelicUnitaryGroup.positiveCompacts E ι)

variable (E ι) in
/-- The Haar measure of `G_f` is Mathlib's Haar measure normalised on the positive compact set
`K₀`. -/
theorem haar_def : haar E ι = haarMeasure (integralAdelicUnitaryGroup.positiveCompacts E ι) :=
  (rfl)

instance : (haar E ι).IsHaarMeasure :=
  isHaarMeasure_haarMeasure _

variable (E ι) in
/-- **The normalisation of the Haar measure of `G_f`**: `vol(K₀) = 1`. -/
@[simp]
theorem haar_integralAdelicUnitaryGroup :
    haar E ι (integralAdelicUnitaryGroup E ι) = 1 := by
  have h := haarMeasure_self (K₀ := integralAdelicUnitaryGroup.positiveCompacts E ι)
  rwa [integralAdelicUnitaryGroup.coe_positiveCompacts, ← haar_def] at h

/-- **Uniqueness of the Haar measure of `G_f`.** Every σ-finite left-invariant measure `μ` on
`G_f` is `μ(K₀)` times the Haar measure normalised by `vol(K₀) = 1`. -/
theorem eq_smul_haar (μ : Measure (finiteAdelicUnitaryGroup E ι)) [SigmaFinite μ]
    [μ.IsMulLeftInvariant] : μ = μ (integralAdelicUnitaryGroup E ι) • haar E ι := by
  -- `G_f` is a subspace of the Polish group `GL_n(𝔸_f)`, hence second countable.
  have : SecondCountableTopology (finiteAdelicUnitaryGroup E ι) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  have h := haarMeasure_unique μ (integralAdelicUnitaryGroup.positiveCompacts E ι)
  rwa [integralAdelicUnitaryGroup.coe_positiveCompacts, ← haar_def] at h

end finiteAdelicUnitaryGroup

namespace IsUnitaryLevel

open finiteAdelicUnitaryGroup

variable {K : Subgroup (finiteAdelicUnitaryGroup E ι)}

/-- **The volume of a level**: for a level `K`, an open subgroup of `K₀`, the Haar measure of
`G_f` with `vol(K₀) = 1` gives `vol(K) = [K₀ : K]⁻¹`. -/
theorem haar_eq_inv_relIndex (hK : IsUnitaryLevel K) :
    haar E ι K = (K.relIndex (integralAdelicUnitaryGroup E ι) : ℝ≥0∞)⁻¹ := by
  -- `K = K ⊓ K₀`, whose volume is computed for every left-invariant `μ` with `μ(K₀) = 1`.
  have h := Subgroup.measure_inf_eq_inv_relIndex (isCompact_integralAdelicUnitaryGroup E ι)
    hK.isOpen (haar E ι) (haar_integralAdelicUnitaryGroup E ι)
  rwa [inf_eq_left.mpr hK.le_integralAdelicUnitaryGroup] at h

/-- **The volume of a level, as a real number**: `vol(K) = [K₀ : K]⁻¹` for a level `K`. -/
theorem haar_real_eq_inv_relIndex (hK : IsUnitaryLevel K) :
    (haar E ι).real K = (K.relIndex (integralAdelicUnitaryGroup E ι) : ℝ)⁻¹ := by
  rw [measureReal_def, hK.haar_eq_inv_relIndex, ENNReal.toReal_inv, ENNReal.toReal_natCast]

end IsUnitaryLevel

end TauCeti
