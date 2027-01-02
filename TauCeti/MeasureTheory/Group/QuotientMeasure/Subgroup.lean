/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Haar.MulEquivHaarChar
public import TauCeti.Algebra.GroupAction.OrbitRelQuotient.Normalizer
public import TauCeti.MeasureTheory.Group.OrbitCutoff.Discrete
public import TauCeti.MeasureTheory.Group.QuotientMeasure.Proper
public import TauCeti.Topology.Algebra.Group.Conjugacy
import TauCeti.Algebra.GroupAction.OrbitRelQuotient.InvariantFunction
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp
import TauCeti.MeasureTheory.Group.Action
import TauCeti.MeasureTheory.Group.Arithmetic
import TauCeti.MeasureTheory.Group.OrbitCutoff.ModularCharacter
import TauCeti.MeasureTheory.Group.OrbitCutoff.Scaling
import TauCeti.MeasureTheory.Measure.Haar.MulEquivHaarChar
import TauCeti.MeasureTheory.Measure.Haar.Unique
import TauCeti.Topology.Algebra.Group.Subgroup
import TauCeti.Topology.Compactness.LocallyCompact

/-!
# Weil's quotient measure on `H \ G`

Let `G` be a second countable locally compact Hausdorff group with a right Haar measure `μ`, and
`H` a closed subgroup with a right Haar measure `ν`. The orbit space `H \ G` of the action of `H`
on `G` by left multiplication is `MulAction.orbitRel.Quotient H G`, and `G` acts on it by right
translation, `H x ↦ H (x g)`. Suppose that the modular characters of `G` and of `H` agree on `H`.
Then `ν.quotientMeasure μ` (`TauCeti/MeasureTheory/Group/QuotientMeasure/Basic.lean`) is the unique
Radon measure on `H \ G` with Weil's integration formula
`∫_G f(g) dμ = ∫_{H \ G} ∫_H f(h g) dν(h)`, and it is invariant under right translation.

The integration formula extends from compactly supported continuous functions to measurable
functions with values in `[0, ∞]` and to integrable functions. For `0 < c < ∞`, replacing `ν` by
`c • ν` replaces the quotient measure by its multiple by `c⁻¹`
(`MeasureTheory.Measure.quotientMeasure_smul_left`).

The hypothesis on the modular characters is necessary: if `H \ G` has any nonzero right invariant
measure that is finite on compact sets, then the modular characters agree on `H`
(`Subgroup.modularCharacter_coe_eq_of_smulInvariantMeasure`). When they agree, every such measure is
a multiple of the quotient measure (`Subgroup.exists_eq_smul_quotientMeasure`).

A right Haar measure is a measure that is right invariant, finite on compact sets and positive on
nonempty open sets. Since `G` is second countable, a measure on `H \ G` that is finite on compact
sets is regular, that is a Radon measure
(`MeasureTheory.Measure.regular_of_isFiniteMeasureOnCompacts_orbitRel_quotient`). A coset is written
`q`, with representative `q.out`. Right translation by `g` is `q ↦ MulOpposite.op g • q`, for the
action of `Gᵐᵒᵖ` on `H \ G` (`MulAction.orbitRel.Quotient.instMulActionOfSMulCommClass`), and right
invariance of a measure `ρ` on `H \ G` is
`MeasureTheory.SMulInvariantMeasure Gᵐᵒᵖ (MulAction.orbitRel.Quotient H G) ρ`.

## Main results

* `Subgroup.exists_unique_quotientMeasure`: existence and uniqueness of the quotient measure.
* `Subgroup.lintegral_quotientMeasure_lintegral`, `Subgroup.integral_quotientMeasure_integral`:
  Weil's integration formula for nonnegative measurable and for integrable functions.
* `Subgroup.ae_integrable_smul_out`, `Subgroup.integrable_integral_smul_out`: for an integrable
  function, the inner integral of the formula exists almost everywhere and is integrable.
* `Subgroup.smulInvariantMeasure_quotientMeasure`: right invariance.
* `Subgroup.integral_out_mul_eq_self`: for a right invariant measure on `H \ G`, integrals over
  `H \ G` of left `H`-invariant functions are invariant under right translation of the function.
* `Subgroup.isMulRightInvariant_orbitUnfold`: conversely, a right invariant measure on `H \ G`
  unfolds to a right invariant measure on `G`, for any group with a measurable multiplication.
* `Subgroup.exists_smulInvariantMeasure`: existence of a nonzero right invariant measure on `H \ G`.
* `Subgroup.map_normalizerOrbitRelQuotientEquiv_eq_smul`: for `t` in the normalizer of `H`, left
  translation by `t` multiplies a right invariant measure on `H \ G` that is finite on compact sets
  by `Δ(t)⁻¹ δ(t)`, for the modular character `Δ` of `G` and the factor `δ(t)` by which conjugation
  by `t` scales the Haar measures of `H`.
* `Subgroup.measure_image_mk_smul_eq_mul`: for such a measure, the image of `t S` in `H \ G` has
  measure `Δ(t) δ(t)⁻¹` times that of the image of `S`.
* `Subgroup.modularCharacter_coe_eq_of_smulInvariantMeasure`,
  `Subgroup.exists_eq_smul_quotientMeasure`, `Subgroup.exists_eq_smul_of_smulInvariantMeasure`: the
  condition on the modular characters is necessary, and the invariant measure is unique up to
  scaling.
* `Subgroup.exists_setLIntegral_comp_mk_le`, `Subgroup.exists_map_mk_restrict_le_smul`,
  `Subgroup.quasiMeasurePreserving_quotient_mk_of_isHaarMeasure`,
  `Subgroup.locallyIntegrable_comp_mk`: for a nonzero right invariant measure on `H \ G` and a Haar
  measure on `G`, the pullback of functions from `H \ G` to `G` is bounded in `L¹` over compact
  sets, respects almost everywhere equality, and preserves local integrability.
* `Subgroup.exists_forall_map_mk_restrict_le_measure_inv_mul_smul`: over an arbitrary set the
  bound in `L¹` is a multiple of the volume of a neighbourhood of the set.
* `Subgroup.comp_mk_ae_eq_of_ae_eq_out`: if a left `H`-invariant function on `G` represents a
  function on `H \ G` almost everywhere, then it is the pullback of that function almost everywhere.
  Hence it is determined by this function if it is continuous
  (`Subgroup.eq_of_continuous_of_ae_eq_out`).
* `Subgroup.stronglyMeasurable_coeFn_Lp_comp_mk`, `Subgroup.locallyIntegrable_coeFn_Lp_comp_mk`:
  the pullbacks of classes in `Lᵖ(H \ G)` are strongly measurable and locally integrable.
* `Subgroup.exists_measurePreserving_quotient_mk`: every measure on `H \ G` that is finite on
  compact sets is the image of an s-finite measure on `G`.
* `Subgroup.exists_eLpNorm_comp_mk_mul_le`: the pullbacks of functions on `H \ G` and their
  translates by elements of a compact set are bounded in `Lᵖ` over compact sets.
* `Subgroup.exists_enorm_integral_smul_apply_mul_le`: right convolution with a continuous function
  of compact support is bounded, over a compact subset of `H \ G`, by a multiple of the `Lᵖ` norm.

For commutative groups the modular characters are trivial, and the integration formulas with an
invariant measure on `G` are those of `TauCeti/MeasureTheory/Group/QuotientMeasure/Basic.lean`, with
`MeasureTheory.measurePreserving_cutoffMeasure` for their hypothesis. These have additive versions.

## References

* G. B. Folland, *A Course in Abstract Harmonic Analysis*, CRC Press, 1995, §2.6.
* N. Bourbaki, *Intégration*, chapitre VII, Hermann, 1963.
-/

public section

open MeasureTheory Measure MulAction Set

open scoped ENNReal NNReal Pointwise Topology

namespace Subgroup

/-- A right invariant measure on `H \ G` unfolds to a right invariant measure on `G`. -/
@[to_additive isAddRightInvariant_addOrbitUnfold /-- A right invariant measure on `H \ G` unfolds to
a right invariant measure on `G`. -/]
instance isMulRightInvariant_orbitUnfold {G : Type*} [Group G] [MeasurableSpace G]
    [MeasurableMul₂ G] (H : Subgroup G) {ν : Measure H} [ν.IsMulRightInvariant] [SFinite ν]
    {ρ : Measure (orbitRel.Quotient H G)} [SMulInvariantMeasure Gᵐᵒᵖ (orbitRel.Quotient H G) ρ] :
    (ν.orbitUnfold ρ).IsMulRightInvariant := by
  refine ⟨fun g ↦ ?_⟩
  simpa only [op_smul_eq_mul] using
    (measurePreserving_smul (MulOpposite.op g) (ν.orbitUnfold ρ)).map_eq

/-- **Right translation of an integral over `H \ G`**: for a right invariant measure on `H \ G` and
a left `H`-invariant function `f` on `G`, the integral over `H \ G` of a right translate of `f` is
that of `f`. No measurability or integrability of `f` is needed. -/
@[to_additive /-- **Right translation of an integral over `H \ G`**: for a right invariant measure
on `H \ G` and a left `H`-invariant function `f` on `G`, the integral over `H \ G` of a right
translate of `f` is that of `f`. No measurability or integrability of `f` is needed. -/]
theorem integral_out_mul_eq_self {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]
    (H : Subgroup G) (ρ : Measure (orbitRel.Quotient H G))
    [SMulInvariantMeasure Gᵐᵒᵖ (orbitRel.Quotient H G) ρ] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : G → E} (hf : ∀ (h : H) (g : G), f (h * g) = f g) (k : G) :
    ∫ q, f (q.out * k) ∂ρ = ∫ q, f q.out ∂ρ := by
  simpa only [op_smul_eq_mul] using integral_smul_out_eq_self ρ
    (fun h g ↦ by rw [Subgroup.smul_def, smul_eq_mul, hf]) (MulOpposite.op k)

/-- The pullback to `G` of a class in `Lᵖ(H \ G)` is strongly measurable. -/
theorem stronglyMeasurable_coeFn_Lp_comp_mk {G E : Type*} [Group G] [MeasurableSpace G]
    (H : Subgroup G) [NormedAddCommGroup E] {p : ℝ≥0∞} {ρ : Measure (orbitRel.Quotient H G)}
    (u : Lp E p ρ) : StronglyMeasurable fun x ↦ u (Quotient.mk (orbitRel H G) x) :=
  (Lp.stronglyMeasurable u).comp_measurable measurable_quotient_mk''

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G]
  [BorelSpace G] (H : Subgroup G) [IsClosed (H : Set G)] [LocallyCompactSpace H]
  {μ : Measure G} [μ.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μ]
  {ν : Measure H} [ν.IsMulRightInvariant] [IsFiniteMeasureOnCompacts ν] [ν.IsOpenPosMeasure]

section Matching

/-- **Unfolding.** If the modular characters of `G` and of the closed subgroup `H` agree on `H`,
then `(x, h) ↦ h x` carries `ν.cutoffMeasure μ × ν` to `μ`, for right Haar measures `μ` on `G` and
`ν` on `H`. This is the hypothesis of the results of
`TauCeti/MeasureTheory/Group/QuotientMeasure/Basic.lean`. -/
theorem measurePreserving_smul_cutoffMeasure
    (hmod : ∀ h : H, modularCharacter (h : G) = modularCharacter h) :
    MeasurePreserving (fun p : G × H ↦ p.2 • p.1) ((ν.cutoffMeasure μ).prod ν) μ := by
  rw [cutoffMeasure_def]
  refine (isOrbitCutoff_orbitCutoff ν).measurePreserving_smul_of_map_smul_eq fun h ↦ ?_
  rw [← hmod, coe_inv]
  simpa only [Subgroup.smul_def, smul_eq_mul] using
    map_left_mul_eq_modularCharacter_inv_smul (h : G)

/-- **Weil's integration formula for nonnegative functions**:
`∫_{H \ G} ∫_H f(h g) dν(h) = ∫_G f dμ` for almost everywhere measurable `f` with
values in `[0, ∞]`. -/
theorem lintegral_quotientMeasure_lintegral
    (hmod : ∀ h : H, modularCharacter (h : G) = modularCharacter h)
    {f : G → ℝ≥0∞} (hf : AEMeasurable f μ) :
    ∫⁻ q, ∫⁻ h : H, f (h * q.out) ∂ν ∂ν.quotientMeasure μ = ∫⁻ g, f g ∂μ := by
  simpa only [Subgroup.smul_def, smul_eq_mul] using
    Measure.lintegral_quotientMeasure_lintegral (H.measurePreserving_smul_cutoffMeasure hmod) hf

/-- For `f` integrable on `G`, the function `h ↦ f(h g)` is integrable on `H` for almost every coset
`H g`. -/
theorem ae_integrable_smul_out
    (hmod : ∀ h : H, modularCharacter (h : G) = modularCharacter h)
    {E : Type*} [NormedAddCommGroup E] {f : G → E} (hf : Integrable f μ) :
    ∀ᵐ q ∂ν.quotientMeasure μ, Integrable (fun h : H ↦ f (h * q.out)) ν := by
  simpa only [Subgroup.smul_def, smul_eq_mul] using
    Measure.ae_integrable_smul_out (H.measurePreserving_smul_cutoffMeasure hmod) hf

/-- For `f` integrable on `G`, the integral `∫_H f(h g) dν(h)` is integrable over `H \ G`. -/
theorem integrable_integral_smul_out
    (hmod : ∀ h : H, modularCharacter (h : G) = modularCharacter h)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : G → E} (hf : Integrable f μ) :
    Integrable (fun q ↦ ∫ h : H, f (h * q.out) ∂ν) (ν.quotientMeasure μ) := by
  simpa only [Subgroup.smul_def, smul_eq_mul] using
    Measure.integrable_integral_smul_out (H.measurePreserving_smul_cutoffMeasure hmod) hf

/-- **Weil's integration formula for integrable functions**:
`∫_{H \ G} ∫_H f(h g) dν(h) = ∫_G f dμ` for `f` integrable on `G`. The inner integral exists for
almost every coset (`Subgroup.ae_integrable_smul_out`) and is integrable over `H \ G`
(`Subgroup.integrable_integral_smul_out`). -/
theorem integral_quotientMeasure_integral
    (hmod : ∀ h : H, modularCharacter (h : G) = modularCharacter h)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : G → E} (hf : Integrable f μ) :
    ∫ q, ∫ h : H, f (h * q.out) ∂ν ∂ν.quotientMeasure μ = ∫ g, f g ∂μ := by
  simpa only [Subgroup.smul_def, smul_eq_mul] using
    Measure.integral_quotientMeasure_integral (H.measurePreserving_smul_cutoffMeasure hmod) hf

/-- **Right invariance of the quotient measure**: the right translations `H x ↦ H (x g)`, that is
the action of `Gᵐᵒᵖ` on `H \ G`, preserve it. -/
theorem smulInvariantMeasure_quotientMeasure
    (hmod : ∀ h : H, modularCharacter (h : G) = modularCharacter h) :
    SMulInvariantMeasure Gᵐᵒᵖ (orbitRel.Quotient H G) (ν.quotientMeasure μ) := by
  exact Measure.smulInvariantMeasure_quotientMeasure (H.measurePreserving_smul_cutoffMeasure hmod) _

variable (μ ν) in
/-- **Weil's quotient measure.** Let `H` be a closed subgroup of a second countable locally compact
Hausdorff group `G` such that the modular characters of `G` and `H` agree on `H`, and let `μ` and
`ν` be right Haar measures on `G` and `H`. There is exactly one right invariant measure `ρ` on
`H \ G`, finite on compact sets, with `∫_G f dμ = ∫_{H \ G} ∫_H f(h g) dν(h) dρ` for every
compactly supported continuous `f`. It is `ν.quotientMeasure μ`. Right invariance is invariance
under the action of `Gᵐᵒᵖ`, in which `g` sends `H x` to `H (x g)`
(`MulAction.orbitRel.Quotient.smul_mk`). -/
theorem exists_unique_quotientMeasure
    (hmod : ∀ h : H, modularCharacter (h : G) = modularCharacter h) :
    ∃! ρ : Measure (orbitRel.Quotient H G), IsFiniteMeasureOnCompacts ρ ∧
      SMulInvariantMeasure Gᵐᵒᵖ (orbitRel.Quotient H G) ρ ∧
      ∀ f : G → ℝ, Continuous f → HasCompactSupport f →
        ∫ g, f g ∂μ = ∫ q, ∫ h : H, f (h * q.out) ∂ν ∂ρ := by
  refine ⟨ν.quotientMeasure μ, ⟨?_, H.smulInvariantMeasure_quotientMeasure hmod,
    fun f hf hfc ↦ ?_⟩, fun ρ ⟨_, _, hρ⟩ ↦ ?_⟩
  · exact isFiniteMeasureOnCompacts_quotientMeasure (H.measurePreserving_smul_cutoffMeasure hmod)
  · exact (H.integral_quotientMeasure_integral hmod (hf.integrable_of_hasCompactSupport hfc)).symm
  · refine eq_quotientMeasure_of_integral_eq fun f hf hfc ↦ ?_
    simpa only [Subgroup.smul_def, smul_eq_mul] using (hρ f hf hfc).symm

/-- **Existence of an invariant measure on `H \ G`.** If the modular characters of `G` and `H` agree
on the closed subgroup `H`, then `H \ G` has a nonzero right invariant measure that is finite on
compact sets. -/
theorem exists_smulInvariantMeasure
    (hmod : ∀ h : H, modularCharacter (h : G) = modularCharacter h) :
    ∃ ρ : Measure (orbitRel.Quotient H G), ρ ≠ 0 ∧ IsFiniteMeasureOnCompacts ρ ∧
      SMulInvariantMeasure Gᵐᵒᵖ (orbitRel.Quotient H G) ρ := by
  let μ : Measure G := (haar : Measure G).inv
  let ν : Measure H := (haar : Measure H).inv
  obtain ⟨ρ, ⟨hfin, hinv, hρ⟩, -⟩ := H.exists_unique_quotientMeasure μ ν hmod
  refine ⟨ρ, ?_, hfin, hinv⟩
  rintro rfl
  obtain ⟨f, hfc, hfn, hf1⟩ := exists_continuous_nonneg_pos (1 : G)
  refine (f.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero (μ := μ) hfc hfn hf1).ne' ?_
  rw [hρ f f.continuous hfc, integral_zero_measure]

end Matching

omit [LocallyCompactSpace H] in
/-- Every measure `ρ` on `H \ G`, for `H` a closed subgroup, that is finite on compact sets is the
image of an s-finite measure on `G`. -/
theorem exists_measurePreserving_quotient_mk (ρ : Measure (orbitRel.Quotient H G))
    [IsFiniteMeasureOnCompacts ρ] :
    ∃ m : Measure G, SFinite m ∧ MeasurePreserving (Quotient.mk (orbitRel H G)) m ρ := by
  have : LocallyCompactSpace H := IsClosed.locallyCompactSpace (s := (H : Set G)) inferInstance
  let ν : Measure H := (haar : Measure H).inv
  have : HasOrbitCutoff ν G := MeasureTheory.Subgroup.hasOrbitCutoff_of_isClosed ν
  have hm := measurePreserving_quotient_mk_quotientMeasure ν (ν.orbitUnfold ρ)
  rw [quotientMeasure_orbitUnfold] at hm
  exact ⟨_, inferInstance, hm⟩

/-! ### Invariant measures on `H \ G` -/

section Invariant

variable {ρ : Measure (orbitRel.Quotient H G)} [IsFiniteMeasureOnCompacts ρ]

/-- **The condition on the modular characters is necessary.** If `H \ G` has a nonzero right
invariant measure that is finite on compact sets, then the modular characters of `G` and of `H`
agree on `H`. -/
theorem modularCharacter_coe_eq_of_smulInvariantMeasure [NeZero ρ]
    [SMulInvariantMeasure Gᵐᵒᵖ (orbitRel.Quotient H G) ρ] (h : H) :
    modularCharacter (h : G) = modularCharacter h := by
  -- The unfolding `m` of `ρ` along a right Haar measure `ν` of `H` is a right Haar measure of `G`.
  -- Left translation by `h` scales `ν`, hence `m`, by `Δ_H(h⁻¹)`, and `m` by `Δ_G(h⁻¹)`.
  let ν : Measure H := (haar : Measure H).inv
  have : ν.IsMulRightInvariant := inferInstance
  have : IsFiniteMeasureOnCompacts ν := inferInstance
  have : ν.IsOpenPosMeasure := inferInstance
  let m : Measure G := ν.orbitUnfold ρ
  have hm : m ≠ 0 := fun h0 ↦ NeZero.ne ρ <| by
    rw [← quotientMeasure_orbitUnfold (ν := ν) ρ, show ν.orbitUnfold ρ = 0 from h0,
      quotientMeasure_zero]
  have h_left (a : H) : (modularCharacter (a⁻¹ : G) : ℝ≥0) • m = modularCharacter a⁻¹ • m := by
    rw [← map_left_mul_eq_modularCharacter_inv_smul (a : G),
      ← map_smul_orbitUnfold_eq_modularCharacter_inv_smul]
    simp only [Subgroup.smul_def, smul_eq_mul, m]
  obtain ⟨s, -, -, hs_pos, hs_fin⟩ :=
    m.exists_subset_measure_lt_top .univ (measure_univ_pos.2 hm)
  -- Evaluate at a set `s` of positive finite measure, and cancel `m s`.
  have h_s : (modularCharacter (h : G) : ℝ≥0∞) * m s = modularCharacter h * m s := by
    rw [← coe_nnreal_smul_apply, ← coe_nnreal_smul_apply]
    simpa only [coe_inv, inv_inv] using congrArg (fun m' : Measure G ↦ m' s) (h_left h⁻¹)
  exact ENNReal.coe_inj.1 ((ENNReal.mul_left_inj hs_pos.ne' hs_fin.ne).1 h_s)

omit [LocallyCompactSpace H] in
/-- **Uniqueness of the invariant measure on `H \ G`.** Every right invariant measure on `H \ G`
that is finite on compact sets is a scalar multiple of the quotient measure. This needs no
hypothesis on the modular characters: if they do not agree on `H`, such a measure is zero
(`Subgroup.modularCharacter_coe_eq_of_smulInvariantMeasure`). -/
@[to_additive exists_eq_smul_addQuotientMeasure /-- **Uniqueness of the invariant measure on
`H \ G`.** Every right invariant measure on `H \ G` that is finite on compact sets is a scalar
multiple of the quotient measure. -/]
theorem exists_eq_smul_quotientMeasure [μ.IsOpenPosMeasure]
    [SMulInvariantMeasure Gᵐᵒᵖ (orbitRel.Quotient H G) ρ] :
    ∃ c : ℝ≥0, ρ = c • ν.quotientMeasure μ := by
  have : LocallyCompactSpace H := IsClosed.locallyCompactSpace (s := (H : Set G)) inferInstance
  obtain ⟨c, hc⟩ := exists_eq_nnreal_smul_of_isMulRightInvariant (ν.orbitUnfold ρ) μ
  exact ⟨c, by rw [← quotientMeasure_orbitUnfold (ν := ν) ρ, hc, quotientMeasure_smul_right]⟩

omit [LocallyCompactSpace H] in
/-- **Uniqueness of the invariant measure on `H \ G`**, without reference to the quotient measure:
if `ρ'` is a nonzero right invariant measure on `H \ G` that is finite on compact sets, then every
other such measure is a scalar multiple of `ρ'`. -/
theorem exists_eq_smul_of_smulInvariantMeasure
    [SMulInvariantMeasure Gᵐᵒᵖ (orbitRel.Quotient H G) ρ]
    {ρ' : Measure (orbitRel.Quotient H G)} [IsFiniteMeasureOnCompacts ρ'] [NeZero ρ']
    [SMulInvariantMeasure Gᵐᵒᵖ (orbitRel.Quotient H G) ρ'] : ∃ c : ℝ≥0, ρ = c • ρ' := by
  have : LocallyCompactSpace H := IsClosed.locallyCompactSpace (s := (H : Set G)) inferInstance
  let μ : Measure G := (haar : Measure G).inv
  let ν : Measure H := (haar : Measure H).inv
  obtain ⟨c, hc⟩ := H.exists_eq_smul_quotientMeasure (μ := μ) (ν := ν) (ρ := ρ)
  obtain ⟨c', hc'⟩ := H.exists_eq_smul_quotientMeasure (μ := μ) (ν := ν) (ρ := ρ')
  have h0 : c' ≠ 0 := by
    rintro rfl
    exact NeZero.ne ρ' (by rw [hc', zero_smul])
  exact ⟨c * c'⁻¹, by rw [hc', smul_smul, inv_mul_cancel_right₀ h0, hc]⟩

omit [IsClosed (H : Set G)] in
/-- **Left translation by the normalizer** scales a right invariant measure on `H \ G` that is
finite on compact sets: for `t` in the normalizer of `H`, the image of the measure under
`H x ↦ H (t x)` is its multiple by `Δ(t)⁻¹ δ(t)`, where `Δ` is the modular character of `G` and
`δ(t)` is the factor by which `h ↦ t h t⁻¹` scales the Haar measures of `H`. -/
theorem map_normalizerOrbitRelQuotientEquiv_eq_smul
    [SMulInvariantMeasure Gᵐᵒᵖ (orbitRel.Quotient H G) ρ] (t : normalizer (H : Set G)) :
    ρ.map (TauCeti.MulAction.normalizerOrbitRelQuotientEquiv H t) =
      ((modularCharacter (t : G))⁻¹ * mulEquivHaarChar (H.normalizerConj t)) • ρ := by
  have : IsClosed (H : Set G) := H.isClosed_of_weaklyLocallyCompactSpace
  let ν : Measure H := (haar : Measure H).inv
  have : ν.IsMulRightInvariant := inferInstance
  have : IsFiniteMeasureOnCompacts ν := inferInstance
  have : ν.IsOpenPosMeasure := inferInstance
  let σ := H.normalizerConj t
  let c : ℝ≥0∞ := mulEquivHaarChar σ
  have hc : c ≠ 0 := by simpa [c] using (mulEquivHaarChar_pos σ).ne'
  -- Conjugation by `t` carries `ν` to `c⁻¹ • ν`.
  have hσ : MeasurePreserving σ ν (c⁻¹ • ν) := ⟨σ.continuous.measurable, by
    have h : c • ν.map σ = ν :=
      (Measure.coe_nnreal_smul _ _).trans (mulEquivHaarChar_smul_map_inv haar σ)
    conv_rhs => rw [← h]
    rw [smul_smul, ENNReal.inv_mul_cancel hc ENNReal.coe_ne_top, one_smul]⟩
  have : HasOrbitCutoff (c⁻¹ • ν) G :=
    ((isOrbitCutoff_orbitCutoff ν).inv_smul (ENNReal.isUnit_iff.2
      ⟨ENNReal.inv_ne_zero.2 ENNReal.coe_ne_top, ENNReal.inv_ne_top.2 hc⟩).unit).hasOrbitCutoff
  -- Left translation by `t` is equivariant along this conjugation, and scales the unfolding of `ρ`.
  let φ : G →ₑ[σ] G := ⟨fun g ↦ t * g, fun h g ↦ by simp [σ, Subgroup.smul_def, mul_assoc]⟩
  -- The coercion of an equivariant map given by its fields is its underlying function.
  have hφt : ⇑φ = fun g ↦ (t : G) * g := rfl
  have hφ : MeasurePreserving φ (ν.orbitUnfold ρ)
      ((modularCharacter (t : G))⁻¹ • ν.orbitUnfold ρ) := by
    rw [hφt, ← map_inv]
    exact ⟨measurable_const_mul _, map_left_mul_eq_modularCharacter_inv_smul (t : G)⟩
  have hq : φ.orbitRelQuotientMap = TauCeti.MulAction.normalizerOrbitRelQuotientEquiv H t :=
    funext fun q ↦ q.inductionOn fun g ↦ by
      simpa only [φ.orbitRelQuotientMap_mk, hφt, smul_eq_mul] using
        (TauCeti.MulAction.normalizerOrbitRelQuotientEquiv_apply H t g).symm
  have h := (measurePreserving_orbitRelQuotientMap_quotientMeasure hσ
    (measurePreserving_smul_orbitUnfold ρ) φ hφ).map_eq
  rw [quotientMeasure_orbitUnfold, hq, quotientMeasure_smul_right,
    quotientMeasure_smul_left (measurePreserving_smul_orbitUnfold ρ)
      (ENNReal.inv_ne_zero.2 ENNReal.coe_ne_top) (ENNReal.inv_ne_top.2 hc),
    quotientMeasure_orbitUnfold, inv_inv] at h
  rw [h, mul_smul, Measure.coe_nnreal_smul]

variable (ρ) in
omit [IsClosed (H : Set G)] in
/-- **Left translation by the normalizer on `H \ G`.** Let `ρ` be a right invariant measure on
`H \ G` that is finite on compact sets, for a locally compact subgroup `H`. For `t` in the
normalizer of `H` and any set `S` in `G`, the measure of the image of `t S` in `H \ G` is
`Δ(t) δ(t)⁻¹` times that of the image of `S`, where `Δ` is the modular character of `G` and `δ(t)`
is the factor by which `h ↦ t h t⁻¹` scales the Haar measures of `H`. -/
theorem measure_image_mk_smul_eq_mul
    [SMulInvariantMeasure Gᵐᵒᵖ (orbitRel.Quotient H G) ρ] (t : normalizer (H : Set G))
    (S : Set G) :
    ρ (Quotient.mk (orbitRel H G) '' ((t : G) • S)) =
      (modularCharacter (t : G) * (mulEquivHaarChar (H.normalizerConj t))⁻¹ : ℝ≥0) *
        ρ (Quotient.mk (orbitRel H G) '' S) := by
  let e := H.normalizerOrbitRelQuotientMeasurableEquiv (X := G) t
  have he : ⇑e = TauCeti.MulAction.normalizerOrbitRelQuotientEquiv H t :=
    H.coe_normalizerOrbitRelQuotientMeasurableEquiv t
  have himage : Quotient.mk (orbitRel H G) '' ((t : G) • S) =
      e '' (Quotient.mk (orbitRel H G) '' S) := by
    simp only [← Set.image_smul, Set.image_image, he]
    exact Set.image_congr fun g _ ↦
      (TauCeti.MulAction.normalizerOrbitRelQuotientEquiv_apply H t g).symm
  have h := congrArg (fun m : Measure _ ↦ m (e '' (Quotient.mk (orbitRel H G) '' S)))
    (H.map_normalizerOrbitRelQuotientEquiv_eq_smul (ρ := ρ) t)
  have hc : (modularCharacter (t : G))⁻¹ * mulEquivHaarChar (H.normalizerConj t) ≠ 0 :=
    mul_ne_zero (inv_ne_zero ((Group.isUnit (t : G)).map modularCharacter).ne_zero)
      (mulEquivHaarChar_pos _).ne'
  rw [← he, e.map_apply, e.injective.preimage_image, coe_nnreal_smul_apply] at h
  rw [himage, h, ← mul_assoc, ← ENNReal.coe_mul,
    show modularCharacter (t : G) * (mulEquivHaarChar (H.normalizerConj t))⁻¹ =
      ((modularCharacter (t : G))⁻¹ * mulEquivHaarChar (H.normalizerConj t))⁻¹ by
      rw [mul_inv, inv_inv],
    inv_mul_cancel₀ hc, ENNReal.coe_one, one_mul]

end Invariant

section Pullback

variable (μ : Measure G) [μ.IsHaarMeasure] (ρ : Measure (orbitRel.Quotient H G))
  [IsFiniteMeasureOnCompacts ρ] [NeZero ρ] [SMulInvariantMeasure Gᵐᵒᵖ (orbitRel.Quotient H G) ρ]

omit [LocallyCompactSpace H] in
/-- Let `ρ` be a nonzero right invariant measure on `H \ G`, finite on compact sets, and let `μ` be
a Haar measure on `G`. For a compact set `K` in `G` there is a constant `c` such that the integral
over `K` of the pullback of a measurable function `F ≥ 0` on `H \ G` is at most `c` times the
integral of `F` over the image of `K`. -/
theorem exists_setLIntegral_comp_mk_le {K : Set G} (hK : IsCompact K) :
    ∃ c : ℝ≥0, ∀ {F : orbitRel.Quotient H G → ℝ≥0∞}, Measurable F →
      ∫⁻ x in K, F (Quotient.mk (orbitRel H G) x) ∂μ ≤
        c * ∫⁻ q in Quotient.mk (orbitRel H G) '' K, F q ∂ρ := by
  have : LocallyCompactSpace H := IsClosed.locallyCompactSpace (s := (H : Set G)) inferInstance
  -- The unfolding `m` of `ρ` along a right Haar measure of `H` is a right Haar measure of `G`.
  let ν : Measure H := (haar : Measure H).inv
  have : ν.IsMulRightInvariant := inferInstance
  have : IsFiniteMeasureOnCompacts ν := inferInstance
  have : ν.IsOpenPosMeasure := inferInstance
  obtain ⟨a, ha⟩ := exists_eq_nnreal_smul_of_isMulRightInvariant (ν.orbitUnfold ρ) μ.inv
  have ha0 : a ≠ 0 := by
    rintro rfl
    refine NeZero.ne ρ ?_
    rw [← quotientMeasure_orbitUnfold (ν := ν) ρ, ha, zero_smul, quotientMeasure_zero]
  -- It has a continuous positive density with respect to `μ`, which is bounded below on `K`.
  have h0 (x : G) : modularCharacter x ≠ 0 := ((Group.isUnit x).map modularCharacter).ne_zero
  obtain ⟨M, hM⟩ : ∃ M : ℝ≥0, ∀ x ∈ K, (modularCharacter x)⁻¹ ≤ M := by
    obtain ⟨M, hM⟩ := (hK.image_of_continuousOn (f := fun x : G ↦ (modularCharacter x)⁻¹)
      (TauCeti.continuous_modularCharacter.continuousOn.inv₀ fun x _ ↦ h0 x)).bddAbove
    exact ⟨M, fun x hx ↦ hM (mem_image_of_mem _ hx)⟩
  obtain ⟨c, hc⟩ := exists_setLIntegral_orbitUnfold_comp_mk_le (ν := ν) hK
  refine ⟨M * a⁻¹ * c, fun {F} hF ↦ ?_⟩
  have hF' : Measurable fun x ↦ F (Quotient.mk (orbitRel H G) x) := hF.comp measurable_quotient_mk''
  have hΔ : Measurable fun x : G ↦ (modularCharacter x : ℝ≥0∞) :=
    TauCeti.continuous_modularCharacter.measurable.coe_nnreal_ennreal
  calc ∫⁻ x in K, F (Quotient.mk (orbitRel H G) x) ∂μ
      ≤ ∫⁻ x in K, M * (modularCharacter x * F (Quotient.mk (orbitRel H G) x)) ∂μ := by
        refine setLIntegral_mono (by fun_prop) fun x hx ↦ ?_
        rw [← mul_assoc]
        refine le_mul_of_one_le_left zero_le ?_
        exact_mod_cast (inv_le_iff_one_le_mul₀ (pos_iff_ne_zero.2 (h0 x))).1 (hM x hx)
    _ = M * ∫⁻ x in K, F (Quotient.mk (orbitRel H G) x) ∂μ.inv := by
        rw [lintegral_const_mul (M : ℝ≥0∞) (f := fun x ↦ _ * _) (hΔ.mul hF'),
          inv_eq_withDensity_modularCharacter,
          setLIntegral_withDensity_eq_setLIntegral_mul _ hΔ hF' hK.measurableSet]
        simp only [Pi.mul_apply]
    _ = M * ((a : ℝ≥0∞)⁻¹ * ∫⁻ x in K, F (Quotient.mk (orbitRel H G) x) ∂ν.orbitUnfold ρ) := by
        rw [ha, Measure.restrict_smul, lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul,
          ENNReal.inv_mul_cancel_left (by simpa) (by simp)]
    _ ≤ M * ((a : ℝ≥0∞)⁻¹ * (c * ∫⁻ q in Quotient.mk (orbitRel H G) '' K, F q ∂ρ)) := by
        gcongr
        exact hc ρ hF
    _ = _ := by simp only [ENNReal.coe_mul, ENNReal.coe_inv ha0, mul_assoc]

omit [LocallyCompactSpace H] in
/-- For a compact set `K` in `G`, the image in `H \ G` of the restriction to `K` of a Haar measure
on `G` is at most a multiple of any nonzero right invariant measure on `H \ G` that is finite on
compact sets. -/
theorem exists_map_mk_restrict_le_smul {K : Set G} (hK : IsCompact K) :
    ∃ c : ℝ≥0, (μ.restrict K).map (Quotient.mk (orbitRel H G)) ≤ (c : ℝ≥0∞) • ρ := by
  obtain ⟨c, hc⟩ := H.exists_setLIntegral_comp_mk_le μ ρ hK
  refine ⟨c, Measure.le_iff.2 fun s hs ↦ ?_⟩
  calc (μ.restrict K).map (Quotient.mk (orbitRel H G)) s
      = ∫⁻ x in K, s.indicator 1 (Quotient.mk (orbitRel H G) x) ∂μ := by
        rw [map_apply measurable_quotient_mk'' hs,
          ← lintegral_indicator_one (measurable_quotient_mk'' hs)]
        simp only [← indicator_comp_right, Function.comp_def, Pi.one_def]
    _ ≤ c * ∫⁻ q in Quotient.mk (orbitRel H G) '' K, s.indicator 1 q ∂ρ :=
        hc (measurable_one.indicator hs)
    _ ≤ c * ∫⁻ q, s.indicator 1 q ∂ρ := by
        gcongr
        exact Measure.restrict_le_self
    _ = ((c : ℝ≥0∞) • ρ) s := by
        rw [lintegral_indicator_one hs, smul_apply, smul_eq_mul]

omit [LocallyCompactSpace H] in
/-- The special case of `Subgroup.exists_forall_map_mk_restrict_le_measure_inv_mul_smul` in which
the neighbourhood `V` is compact and the sets `T` are measurable. -/
private theorem exists_forall_map_mk_restrict_le_of_isCompact {V : Set G} (hV : IsCompact V)
    (hV1 : V ∈ 𝓝 1) :
    ∃ c : ℝ≥0, ∀ T : Set G, MeasurableSet T →
      (μ.restrict T).map (Quotient.mk (orbitRel H G)) ≤ (c * μ (V⁻¹ * T)) • ρ := by
  obtain ⟨c, hc⟩ := H.exists_setLIntegral_comp_mk_le μ ρ hV
  have h0 : μ V ≠ 0 := (measure_pos_of_mem_nhds μ hV1).ne'
  have hinv : (μ V)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 h0
  refine ⟨(μ V)⁻¹.toNNReal * c, fun T hT ↦ Measure.le_iff.2 fun s hs ↦ ?_⟩
  rw [← lintegral_indicator_one hs, ← lintegral_indicator_one hs]
  generalize hF' : s.indicator (1 : orbitRel.Quotient H G → ℝ≥0∞) = F
  have hF : Measurable F := hF' ▸ measurable_one.indicator hs
  clear hF'
  let F' : G → ℝ≥0∞ := fun x ↦ F (Quotient.mk (orbitRel H G) x)
  have hF' : Measurable F' := hF.comp measurable_quotient_mk''
  -- The integral of `F` over the orbit of `z` under `V` is bounded independently of `z`.
  have hz (z : G) : ∫⁻ h in V, F' (h * z) ∂μ ≤ c * ∫⁻ q, F q ∂ρ := by
    have h := hc (hF.comp (measurable_const_smul (MulOpposite.op z)))
    exact h.trans <| mul_le_mul_right ((setLIntegral_le_lintegral _ _).trans_eq <|
      (measurePreserving_smul (MulOpposite.op z) ρ).lintegral_comp hF) _
  rw [lintegral_map hF measurable_quotient_mk'', lintegral_smul_measure, smul_eq_mul,
    ENNReal.coe_mul, ENNReal.coe_toNNReal hinv]
  calc ∫⁻ x in T, F' x ∂μ
      = (μ V)⁻¹ * ∫⁻ h in V, (∫⁻ z, T.indicator F' (h * z) ∂μ) ∂μ := by
        simp only [lintegral_mul_left_eq_self, lintegral_indicator hT, setLIntegral_const]
        rw [mul_comm _ (μ V), ENNReal.inv_mul_cancel_left h0 hV.measure_ne_top]
    _ = (μ V)⁻¹ * ∫⁻ z, (∫⁻ h in V, T.indicator F' (h * z) ∂μ) ∂μ := by
        rw [lintegral_lintegral_swap]
        exact ((hF'.indicator hT).comp measurable_mul).aemeasurable
    _ ≤ (μ V)⁻¹ * ∫⁻ z, (V⁻¹ * T).indicator (fun _ ↦ c * ∫⁻ q, F q ∂ρ) z ∂μ := by
        gcongr with z
        by_cases h : z ∈ V⁻¹ * T
        · rw [indicator_of_mem h]
          exact (lintegral_mono fun _ ↦ indicator_le_self _ _ _).trans (hz z)
        · rw [indicator_of_notMem h, nonpos_iff_eq_zero]
          refine (setLIntegral_congr_fun hV.measurableSet fun x hx ↦ indicator_of_notMem
            (fun hxz ↦ h ?_) _).trans lintegral_zero
          simpa using mul_mem_mul (inv_mem_inv.2 hx) hxz
    _ ≤ (μ V)⁻¹ * (c * (∫⁻ q, F q ∂ρ) * μ (V⁻¹ * T)) := by
        gcongr
        exact (lintegral_indicator_le _ _).trans_eq (setLIntegral_const _ _)
    _ = _ := by ring

omit [LocallyCompactSpace H] in
/-- **The pullback is bounded in `L¹` over a set by the volume of a neighbourhood of the set.** Let
`μ` be a Haar measure on `G`, `ρ` a nonzero right invariant measure on `H \ G`, finite on compact
sets, and `V` a neighbourhood of `1` in `G`. There is a constant `c` such that for every set `T` the
image in `H \ G` of the restriction of `μ` to `T` is at most `c * μ (V⁻¹ * T)` times `ρ`. -/
theorem exists_forall_map_mk_restrict_le_measure_inv_mul_smul {V : Set G} (hV : V ∈ 𝓝 1) :
    ∃ c : ℝ≥0, ∀ T : Set G,
      (μ.restrict T).map (Quotient.mk (orbitRel H G)) ≤ (c * μ (V⁻¹ * T)) • ρ := by
  obtain ⟨W, hW, hW1, hWV⟩ := exists_open_nhds_one_mul_subset hV
  obtain ⟨K, hK, hKW, hKc⟩ := local_compact_nhds (hW.mem_nhds hW1)
  obtain ⟨c, hc⟩ := H.exists_forall_map_mk_restrict_le_of_isCompact μ ρ hKc hK
  -- Replace `T` by the open set `W⁻¹ * T`.
  refine ⟨c, fun T ↦ ?_⟩
  have hT : T ⊆ W⁻¹ * T := fun x hx ↦ ⟨1, by simpa using hW1, x, hx, one_mul x⟩
  have hKT : K⁻¹ * (W⁻¹ * T) ⊆ V⁻¹ * T := by
    rw [← mul_assoc, ← mul_inv_rev]
    exact mul_subset_mul_right (inv_subset_inv.2 ((mul_subset_mul_left hKW).trans hWV))
  refine (Measure.map_mono (Measure.restrict_mono hT le_rfl) measurable_quotient_mk'').trans
    ((hc _ (hW.inv.mul_right).measurableSet).trans ?_)
  gcongr

omit [LocallyCompactSpace H] in
/-- The quotient map `G → H \ G` is quasi-measure-preserving for a Haar measure on `G` and any
nonzero right invariant measure on `H \ G` that is finite on compact sets. -/
theorem quasiMeasurePreserving_quotient_mk_of_isHaarMeasure :
    QuasiMeasurePreserving (Quotient.mk (orbitRel H G)) μ ρ := by
  refine ⟨measurable_quotient_mk''.aemeasurable, AbsolutelyContinuous.mk fun s hs h0 ↦ ?_⟩
  have hs' : MeasurableSet (Quotient.mk (orbitRel H G) ⁻¹' s) := measurable_quotient_mk'' hs
  rw [map_apply measurable_quotient_mk'' hs]
  refine measure_null_of_locally_null _ fun x _ ↦ ?_
  obtain ⟨K, hK, hKx⟩ := exists_compact_mem_nhds x
  obtain ⟨c, hc⟩ := H.exists_map_mk_restrict_le_smul μ ρ hK
  refine ⟨_, inter_mem_nhdsWithin _ hKx, nonpos_iff_eq_zero.1 ?_⟩
  rw [← Measure.restrict_apply hs', ← map_apply measurable_quotient_mk'' hs]
  exact (hc s).trans (by simp [h0])

omit [LocallyCompactSpace H] in
variable {ρ} in
/-- If a left `H`-invariant function `F` on `G` represents the function `u` on `H \ G` almost
everywhere, then the pullback of `u` to `G` is almost everywhere equal to `F`. -/
theorem comp_mk_ae_eq_of_ae_eq_out {X : Type*} {F : G → X} (hF : ∀ (h : H) (g : G), F (h * g) = F g)
    {u : orbitRel.Quotient H G → X} (hu : u =ᵐ[ρ] fun q ↦ F q.out) :
    (fun x ↦ u (Quotient.mk (orbitRel H G) x)) =ᵐ[μ] F :=
  ((H.quasiMeasurePreserving_quotient_mk_of_isHaarMeasure μ ρ).ae_eq_comp hu).trans
    (.of_forall (TauCeti.MulAction.apply_out_mk_of_smul_invariant hF))

omit [LocallyCompactSpace H] in
variable {ρ} in
/-- Two continuous left `H`-invariant functions on `G` that agree almost everywhere on `H \ G` are
equal. -/
theorem eq_of_continuous_of_ae_eq_out {X : Type*} [TopologicalSpace X] [T2Space X] {F F' : G → X}
    (hFc : Continuous F) (hFc' : Continuous F') (hF : ∀ (h : H) (g : G), F (h * g) = F g)
    (hF' : ∀ (h : H) (g : G), F' (h * g) = F' g)
    (h : (fun q : orbitRel.Quotient H G ↦ F q.out) =ᵐ[ρ] fun q ↦ F' q.out) : F = F' :=
  (hFc.ae_eq_iff_eq haar hFc').1 <|
    (H.comp_mk_ae_eq_of_ae_eq_out (ρ := ρ) haar hF .rfl).symm.trans
      (H.comp_mk_ae_eq_of_ae_eq_out haar hF' h)

omit [LocallyCompactSpace H] in
variable {ρ} in
/-- The pullback to `G` of a locally integrable function on `H \ G` is locally integrable, for a
Haar measure on `G` and a nonzero right invariant measure on `H \ G` that is finite on compact
sets. -/
theorem locallyIntegrable_comp_mk {E : Type*} [NormedAddCommGroup E]
    {u : orbitRel.Quotient H G → E} (hu : LocallyIntegrable u ρ) :
    LocallyIntegrable (fun x ↦ u (Quotient.mk (orbitRel H G) x)) μ := by
  refine locallyIntegrable_iff.2 fun K hK ↦ ?_
  obtain ⟨c, hc⟩ := H.exists_map_mk_restrict_le_smul μ ρ hK
  have h := (hu.comp_of_map_le isOpenQuotientMap_quotientMk.continuous hc
    ENNReal.coe_ne_top).integrableOn_isCompact hK
  rwa [IntegrableOn, Measure.restrict_restrict_of_subset Subset.rfl] at h

omit [LocallyCompactSpace H] in
variable {ρ} in
/-- The pullback to `G` of a class in `Lᵖ(H \ G)`, `1 ≤ p`, is locally integrable, for a Haar
measure on `G` and a nonzero right invariant measure on `H \ G` that is finite on compact sets. -/
theorem locallyIntegrable_coeFn_Lp_comp_mk {E : Type*} [NormedAddCommGroup E] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (u : Lp E p ρ) :
    LocallyIntegrable (fun x ↦ u (Quotient.mk (orbitRel H G) x)) μ :=
  have : LocallyCompactSpace (orbitRel.Quotient H G) :=
    isOpenQuotientMap_quotientMk.locallyCompactSpace
  H.locallyIntegrable_comp_mk μ ((Lp.memLp u).locallyIntegrable Fact.out)

omit [LocallyCompactSpace H] in
/-- For a function `u` on `H \ G` and compact sets `L` and `S` in `G`, the `Lᵖ` norm over `S` of
`x ↦ u (y x)` is bounded by a multiple of the `Lᵖ` norm of `u`, uniformly for `y ∈ L`. -/
theorem exists_eLpNorm_comp_mk_mul_le {E : Type*} [NormedAddCommGroup E] (p : ℝ≥0∞) {L S : Set G}
    (hL : IsCompact L) (hS : IsCompact S) :
    ∃ c : ℝ≥0, ∀ u : orbitRel.Quotient H G → E, ∀ y ∈ L,
      eLpNorm (fun x ↦ u (Quotient.mk (orbitRel H G) (y * x))) p (μ.restrict S) ≤
        c * eLpNorm u p ρ := by
  obtain ⟨c, hc⟩ := H.exists_map_mk_restrict_le_smul μ ρ (hL.mul hS)
  refine ⟨c ^ (1 / p).toReal, fun u y hy ↦ ?_⟩
  rw [ENNReal.coe_rpow_of_nonneg _ ENNReal.toReal_nonneg]
  exact ((measurePreserving_mul_left μ y).eLpNorm_comp_restrict_le_of_mapsTo
    (hL.mul hS).measurableSet (fun x hx ↦ mul_mem_mul hy hx)
    (fun x ↦ u (Quotient.mk (orbitRel H G) x)) p).trans
      (eLpNorm_comp_le_of_map_le_smul measurable_quotient_mk''.aemeasurable hc p)

end Pullback

omit [LocallyCompactSpace H] in
/-- **Right convolution is locally bounded.** Let `μ` be a left invariant measure on `G` and `ρ` a
nonzero right invariant measure on `H \ G`, both finite on compact sets. Let `φ` be continuous of
compact support on `G`, let `Ω` be a compact subset of `H \ G`, and let `1 ≤ p`. For strongly
measurable functions `f` on `G` whose norm is left `H`-invariant, the values of
`x ↦ ∫ g, φ g • f (x g) ∂μ` over `Ω` are bounded by a multiple of the `Lᵖ` norm of `‖f‖` for `ρ`. -/
theorem exists_enorm_integral_smul_apply_mul_le (μ : Measure G) [μ.IsMulLeftInvariant]
    [IsFiniteMeasureOnCompacts μ] (ρ : Measure (orbitRel.Quotient H G))
    [IsFiniteMeasureOnCompacts ρ] [NeZero ρ] [SMulInvariantMeasure Gᵐᵒᵖ (orbitRel.Quotient H G) ρ]
    {R E : Type*} [NormedRing R] [NormedAddCommGroup E] [Module R E] [IsBoundedSMul R E]
    [NormedSpace ℝ E] {p : ℝ≥0∞} (hp : 1 ≤ p) {φ : G → R} (hφ : Continuous φ)
    (hc : HasCompactSupport φ) {Ω : Set (orbitRel.Quotient H G)} (hΩ : IsCompact Ω) :
    ∃ C : ℝ≥0, ∀ {f : G → E}, StronglyMeasurable f → (∀ (h : H) x, ‖f (h • x)‖ = ‖f x‖) →
      ∀ x, Quotient.mk (orbitRel H G) x ∈ Ω →
        ‖∫ g, φ g • f (x * g) ∂μ‖ₑ ≤ C * eLpNorm (fun q ↦ ‖f q.out‖) p ρ := by
  obtain rfl | _ := eq_zero_or_neZero μ
  · exact ⟨0, by simp⟩
  have : μ.IsOpenPosMeasure := isOpenPosMeasure_of_mulLeftInvariant_of_regular
  have : μ.IsHaarMeasure := { }
  have hq := isOpenQuotientMap_quotientMk (Γ := H) (T := G)
  obtain ⟨L, hL, hΩL⟩ := hq.isOpenMap.exists_isCompact_subset_image hΩ
    (hq.surjective.range_eq ▸ subset_univ Ω)
  have := (ENNReal.HolderConjugate.conjExponent hp).symm
  let q := ENNReal.conjExponent p
  obtain ⟨c, hcL⟩ := H.exists_eLpNorm_comp_mk_mul_le (E := ℝ) μ ρ p hL hc
  have hφq : eLpNorm φ q (μ.restrict (tsupport φ)) ≠ ∞ :=
    ((hφ.memLp_of_hasCompactSupport hc).restrict _).eLpNorm_ne_top
  refine ⟨(eLpNorm φ q (μ.restrict (tsupport φ))).toNNReal * c, fun {f} hf hinv x hx ↦ ?_⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := tsupport φ) fun g hg ↦ by
    rw [image_eq_zero_of_notMem_tsupport hg, zero_smul]]
  refine (TauCeti.enorm_integral_smul_le (p := q) (q := p)).trans ?_
  rw [ENNReal.coe_mul, ENNReal.coe_toNNReal hφq, mul_assoc]
  gcongr
  -- Move `x` into the compact set `L` of representatives. This does not change `‖f (x g)‖`.
  obtain ⟨y, hy, hxy⟩ := hΩL hx
  obtain ⟨h, rfl : h • y = x⟩ := Quotient.exact hxy.symm
  have hy' := hcL (fun q ↦ ‖f q.out‖) y hy
  simp only [TauCeti.MulAction.apply_out_mk_of_smul_invariant (F := fun x ↦ ‖f x‖) hinv] at hy'
  rw [← eLpNorm_norm (fun g ↦ f (h • y * g))
    (hf.comp_measurable (measurable_const_mul (h • y))).aestronglyMeasurable]
  simpa only [smul_mul_assoc, hinv] using hy'

end Subgroup
