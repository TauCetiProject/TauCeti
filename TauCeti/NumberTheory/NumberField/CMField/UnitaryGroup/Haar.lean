/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.PrincipalLevel
public import TauCeti.NumberTheory.NumberField.Global.Adeles.BorelSpace
import TauCeti.MeasureTheory.Group.Measure

/-!
# The Haar measure of the finite adelic unitary group

Let `E` be a CM field and `G_f = U(1_n)(𝔸_f)` its finite adelic unitary group
(`TauCeti.finiteAdelicUnitaryGroup`), with the open compact subgroup `K₀ = G_f ∩ GL_n(Ô)`
(`TauCeti.integralAdelicUnitaryGroup`). The group `G_f` is locally compact, and it carries the
Borel σ-algebra: the finite adeles are Polish, so are the matrices over them and their units
`GL_n(𝔸_f)`, whose σ-algebra pulled back along `Units.val` is Borel (`Units.borelSpace`), and
`G_f` is a second-countable subspace, so its Haar measure is σ-finite.

This file defines the left Haar measure `TauCeti.finiteAdelicUnitaryGroup.haar E ι` of `G_f`
normalised by `vol(K₀) = 1`, and computes the volume of every level `K` (an open subgroup of
`K₀`, `TauCeti.IsUnitaryLevel`): `vol(K) = [K₀ : K]⁻¹`. Callers pass `haar E ι` explicitly rather
than installing a default `MeasureSpace` instance, and the level volume supplies the `[K₀ : K]⁻¹`
coefficient in quotient integrals expressed as class sums.

## Main definitions

* `TauCeti.integralAdelicUnitaryGroup.positiveCompacts E ι`: `K₀` as a compact set with nonempty
  interior, on which the Haar measure is normalised.
* `TauCeti.finiteAdelicUnitaryGroup.haar E ι`: the left Haar measure on `G_f` with
  `vol(K₀) = 1`.

## Main results

* `TauCeti.finiteAdelicUnitaryGroup.haar_integralAdelicUnitaryGroup`: `vol(K₀) = 1`.
* `TauCeti.IsUnitaryLevel.haar_eq_inv_relIndex`: `vol(K) = [K₀ : K]⁻¹` for every level `K`, with
  the real-valued form `TauCeti.IsUnitaryLevel.haar_real_eq_inv_relIndex`.
* Instances: `G_∞(s)` (`TauCeti.infiniteAdelicUnitaryGroup`), `G_f` and `G(s) = G_∞(s) × G_f`
  (`TauCeti.adelicUnitaryGroup`) are second countable, `G(s)` is a Borel space, and multiplication
  on `G(s)` is measurable. As `G_f` is also locally compact, it is σ-compact, so its Haar measure is
  σ-finite (`MeasureTheory.Measure.IsHaarMeasure.sigmaFinite`).

* `TauCeti.infiniteAdelicUnitaryGroup.measurableEmbedding_negEquiv`,
  `TauCeti.adelicUnitaryGroup.measurableEmbedding_negEquiv`: the isomorphisms `G_∞(s) ≃ G_∞(-s)`
  and `G(s) ≃ G(-s)` keeping the matrices are measurable embeddings.

## Attribution

The normalisation and the volume of a level follow the `MeasureSpace` instance on `New.Gf`,
`New.volume_stdLevel` (`src/Lib/Adelic/Unitary/Defs.lean`) and
`New.measureReal_eq_inv_stdLevelIndex` (`src/Lib/Adelic/Reduction/DefiniteClassSums.lean`) of
grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC,
commit `72fead1`) [ShortProof]. The formalization here is independent of that code.

The measurability of `g ↦ g⁻` is used in `New.Exchange.isForm_neg_iff_and_integral_neg`,
`src/New/Determinant/Exchange/RemovingPlanes.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from grh-lean).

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

@[simp, grind =]
theorem integralAdelicUnitaryGroup.mem_positiveCompacts_iff
    (g : finiteAdelicUnitaryGroup E ι) :
    g ∈ integralAdelicUnitaryGroup.positiveCompacts E ι ↔ g ∈ integralAdelicUnitaryGroup E ι := by
  rw [← SetLike.mem_coe, coe_positiveCompacts, SetLike.mem_coe]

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

instance : (haar E ι).IsHaarMeasure := by
  rw [haar_def]
  infer_instance

/-- `G_f` is second countable, as a subspace of `GL_n(𝔸_f)`. -/
instance : SecondCountableTopology (finiteAdelicUnitaryGroup E ι) :=
  TopologicalSpace.Subtype.secondCountableTopology _

variable (E ι) in
/-- **The normalisation of the Haar measure of `G_f`**: `vol(K₀) = 1`. -/
@[simp]
theorem haar_integralAdelicUnitaryGroup :
    haar E ι (integralAdelicUnitaryGroup E ι) = 1 := by
  have h := haarMeasure_self (K₀ := integralAdelicUnitaryGroup.positiveCompacts E ι)
  rwa [integralAdelicUnitaryGroup.coe_positiveCompacts, ← haar_def] at h

variable (E ι) in
/-- **The real-valued normalisation of the Haar measure of `G_f`**: `vol_ℝ(K₀) = 1`. -/
@[simp]
theorem haar_real_integralAdelicUnitaryGroup :
    (haar E ι).real (integralAdelicUnitaryGroup E ι) = 1 := by
  simp [measureReal_def]

end finiteAdelicUnitaryGroup

/-- `G_∞(s)` is second countable, as a subspace of `GL_n(E_∞)`. -/
instance {s : ι → ℤˣ} : SecondCountableTopology (infiniteAdelicUnitaryGroup E s) :=
  TopologicalSpace.Subtype.secondCountableTopology _

namespace adelicUnitaryGroup

variable {s : ι → ℤˣ}

/-- `G(s)` is second countable, as a subspace of `GL_n(E_∞) × GL_n(𝔸_f)`. -/
instance : SecondCountableTopology (adelicUnitaryGroup E s) :=
  TopologicalSpace.Subtype.secondCountableTopology _

/-- `G(s)`, with the σ-algebra of `GL_n(E_∞) × GL_n(𝔸_f)`, is a Borel space. As an instance at
every index type it is also found when the index type is a sum `ι ⊕ κ`, where instance search does
not find the Borel structure of `GL_n(E_∞) × GL_n(𝔸_f)`. -/
instance : BorelSpace (adelicUnitaryGroup E s) :=
  Subtype.borelSpace _

/-- Multiplication on `G(s)` is measurable for its Borel σ-algebra. -/
instance : MeasurableMul (adelicUnitaryGroup E s) :=
  ContinuousMul.measurableMul

end adelicUnitaryGroup

/-- The isomorphism `G_∞(s) ≃ₜ* G_∞(-s)` is a measurable embedding. -/
theorem infiniteAdelicUnitaryGroup.measurableEmbedding_negEquiv {s : ι → ℤˣ}
    [MeasurableSpace (infiniteAdelicUnitaryGroup E s)] [BorelSpace (infiniteAdelicUnitaryGroup E s)]
    [MeasurableSpace (infiniteAdelicUnitaryGroup E (-s))]
    [BorelSpace (infiniteAdelicUnitaryGroup E (-s))] :
    MeasurableEmbedding (infiniteAdelicUnitaryGroup.negEquiv E s) :=
  (infiniteAdelicUnitaryGroup.negEquiv E s).toHomeomorph.measurableEmbedding

/-- The isomorphism `G(s) ≃ₜ* G(-s)` is a measurable embedding. -/
theorem adelicUnitaryGroup.measurableEmbedding_negEquiv {s : ι → ℤˣ}
    [MeasurableSpace (adelicUnitaryGroup E s)] [BorelSpace (adelicUnitaryGroup E s)]
    [MeasurableSpace (adelicUnitaryGroup E (-s))] [BorelSpace (adelicUnitaryGroup E (-s))] :
    MeasurableEmbedding (adelicUnitaryGroup.negEquiv E s) :=
  (adelicUnitaryGroup.negEquiv E s).toHomeomorph.measurableEmbedding

/-- When open sets are measurable, every principal level is measurable, including the
trivial level of the zero ideal. -/
theorem measurableSet_principalUnitaryLevel [MeasurableSpace (finiteAdelicUnitaryGroup E ι)]
    [OpensMeasurableSpace (finiteAdelicUnitaryGroup E ι)] (N : Ideal (𝓞 E)) :
    MeasurableSet (principalUnitaryLevel E ι N : Set (finiteAdelicUnitaryGroup E ι)) := by
  rcases eq_or_ne N ⊥ with rfl | hN
  · rw [principalUnitaryLevel_bot, Subgroup.coe_bot]
    exact measurableSet_singleton _
  · exact (isOpen_principalUnitaryLevel hN).measurableSet

/-- A principal level has finite measure for any measure finite on compact sets,
in particular for the normalised Haar measure. -/
theorem measure_principalUnitaryLevel_lt_top {μ : Measure (finiteAdelicUnitaryGroup E ι)}
    [IsFiniteMeasureOnCompacts μ] (N : Ideal (𝓞 E)) : μ (principalUnitaryLevel E ι N) < ⊤ :=
  measure_lt_top_of_subset (principalUnitaryLevel_le_integralAdelicUnitaryGroup E ι N)
    (isCompact_integralAdelicUnitaryGroup E ι).measure_lt_top.ne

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
  simp [measureReal_def, hK.haar_eq_inv_relIndex]

end IsUnitaryLevel

end TauCeti
