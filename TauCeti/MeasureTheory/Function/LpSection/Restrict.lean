/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import TauCeti.MeasureTheory.Function.LpSection.LpSMul
import TauCeti.Topology.FiberBundle.Countable
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Restriction and extension by zero of `Lᵖ` sections

Let `E → B` be a vector bundle over `𝕜 = ℝ` or `ℂ` whose fibres carry norms varying continuously
over the total space, let `μ` be a measure on the base and let `U` be a subset of the base. A
section in `Lᵖ(E, μ)` restricts to a section in `Lᵖ(E, μ|_U)`, and this is an operator of norm at
most `1` (`TauCeti.LpSection.restrictL`). When `U` is null-measurable, a section in `Lᵖ(E, μ|_U)`
extends by zero to a section in `Lᵖ(E, μ)` of the same norm
(`TauCeti.LpSection.extendByZeroₗᵢ`), and

* restricting an extension gives back the section
  (`TauCeti.LpSection.restrictL_extendByZeroₗᵢ`);
* extending a restriction is multiplication by the indicator function `1_U`
  (`TauCeti.LpSection.extendByZeroₗᵢ_restrictL`);
* the extensions are exactly the sections vanishing almost everywhere off `U`
  (`TauCeti.LpSection.exists_extendByZeroₗᵢ_eq_iff`).

A section is therefore the same thing as its two restrictions to `U` and to the complement of `U`,
and `Lᵖ(E, μ)` is the `ℓᵖ` product of `Lᵖ(E, μ|_U)` and `Lᵖ(E, μ|_{Uᶜ})`
(`TauCeti.LpSection.restrictSplitEquiv`), for every `1 ≤ p ≤ ∞`.

For `p = 2` and fibres with inner products this is an orthogonal splitting: restriction is the
adjoint of extension by zero (`TauCeti.LpSection.adjoint_extendByZeroₗᵢ`), extensions from `U` and
from its complement are orthogonal, and multiplication by `1_U` is the orthogonal projection onto
the sections vanishing almost everywhere off `U`
(`TauCeti.LpSection.isStarProjection_lpSMulL_linftyIndicator`).

Multiplication by `1_U` has norm `1` when `Lᵖ(E, μ|_U)` is nonzero and norm `0` otherwise, for an
arbitrary measure (`TauCeti.LpSection.norm_lpSMulL_linftyIndicator_eq_one_iff`,
`TauCeti.LpSection.norm_lpSMulL_linftyIndicator_eq_zero_iff`). In particular the norm is `1` when
the model fibre is nonzero, `μ` is σ-finite and `μ U ≠ 0`
(`TauCeti.LpSection.norm_lpSMulL_linftyIndicator_eq_one`). A measure all of whose nonzero values are
infinite shows that `μ U ≠ 0` alone is not enough for finite `p`.

These are the counterparts for sections of a vector bundle of Mathlib's
`MeasureTheory.LpToLpRestrictCLM` and of `TauCeti.extendByZeroRestrict`, for functions.

## Main definitions

* `TauCeti.LpSection.restrictL`: restriction to a set, as a bounded operator.
* `TauCeti.LpSection.extendByZeroₗᵢ`: extension by zero, as a linear isometry.
* `TauCeti.LpSection.restrictSplitEquiv`: the isometric splitting of `Lᵖ(E, μ)` over a
  null-measurable set and its complement.

## References

* L. I. Nicolaescu, *Lectures on the Geometry of Manifolds*, 3rd ed., §10.2.3, for the `L²` spaces
  of sections.
* M. Reed, B. Simon, *Methods of Modern Mathematical Physics I: Functional Analysis*, §VIII.3
  (multiplication by characteristic functions as projections).
-/

public section

noncomputable section

open Bundle MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace

variable {𝕜 B F : Type*} [RCLike 𝕜] [TopologicalSpace B] [MeasurableSpace B]
  [OpensMeasurableSpace B] [SecondCountableTopology B] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)] {p : ℝ≥0∞} {μ : Measure B} {U V : Set B}

namespace TauCeti

section Normed

variable [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace 𝕜 (E x)] [FiberBundle F E]
  [VectorBundle 𝕜 F E] [ContinuousFiberNorm F E]

/-! ### Extension of a section by zero -/

section Section

variable {s : ∀ x, E x} [DecidablePred (· ∈ U)]

omit [TopologicalSpace B] [MeasurableSpace B] [OpensMeasurableSpace B]
  [SecondCountableTopology B] in
/-- The fibre norm of the extension by zero of a section off `U` is the extension by zero of its
fibre norm. -/
theorem norm_piecewise_zero (s : ∀ x, E x) :
    (fun x ↦ ‖U.piecewise s 0 x‖) = U.indicator fun x ↦ ‖s x‖ := by
  funext x
  by_cases hx : x ∈ U
  · rw [piecewise_eq_of_mem _ _ _ hx, indicator_of_mem hx]
  · rw [piecewise_eq_of_notMem _ _ _ hx, indicator_of_notMem hx, Pi.zero_apply, norm_zero]

omit [SecondCountableTopology B] [ContinuousFiberNorm F E] in
/-- The extension by zero of a section off a null-measurable set `U` is a.e.-strongly measurable
for `μ` exactly when the section is so for `μ` restricted to `U`. -/
theorem aestronglyMeasurableSection_piecewise_zero_iff (hU : NullMeasurableSet U μ) :
    AEStronglyMeasurableSection 𝕜 F μ (U.piecewise s 0) ↔
      AEStronglyMeasurableSection 𝕜 F (μ.restrict U) s :=
  (aestronglyMeasurableSection_piecewise_iff hU).trans
    (and_iff_left (AEStronglyMeasurableSection.zero 𝕜 F E _))

omit [TopologicalSpace B] [OpensMeasurableSpace B] [SecondCountableTopology B] in
/-- The fibre norm of the extension by zero of a section off a null-measurable set `U` is
`p`-integrable for `μ` exactly when that of the section is so for `μ` restricted to `U`. -/
theorem memLp_norm_piecewise_zero_iff (hU : NullMeasurableSet U μ) :
    MemLp (fun x ↦ ‖U.piecewise s 0 x‖) p μ ↔ MemLp (fun x ↦ ‖s x‖) p (μ.restrict U) := by
  rw [norm_piecewise_zero, memLp_indicator_iff_restrict hU]

end Section

namespace LpSection

/-! ### Restriction and extension by zero as linear maps -/

/-- Restriction of `Lᵖ` sections to a set, as a linear map. -/
private def restrictₗ (U : Set B) :
    LpSection 𝕜 F E p μ →ₗ[𝕜] LpSection 𝕜 F E p (μ.restrict U) where
  toFun f := mk f (f.aestronglyMeasurableSection.restrict U) (f.memLp_norm.restrict U)
  map_add' f g := by
    rw [mk_add, mk_eq_mk_iff]
    exact ae_restrict_of_ae (coeFn_add f g)
  map_smul' c f := by
    rw [RingHom.id_apply, mk_smul, mk_eq_mk_iff]
    exact ae_restrict_of_ae (coeFn_smul f c)

private theorem restrictₗ_apply (f : LpSection 𝕜 F E p μ) :
    restrictₗ U f =
      mk f (f.aestronglyMeasurableSection.restrict U) (f.memLp_norm.restrict U) :=
  rfl

private theorem norm_restrictₗ_le (f : LpSection 𝕜 F E p μ) : ‖restrictₗ U f‖ ≤ 1 * ‖f‖ := by
  rw [restrictₗ_apply, norm_mk, norm_def, one_mul]
  exact ENNReal.toReal_mono f.memLp_norm.eLpNorm_ne_top
    (eLpNorm_mono_measure _ Measure.restrict_le_self)

open Classical in
/-- Extension by zero of `Lᵖ` sections off a null-measurable set, as a linear map. -/
private def extendByZeroₗ (hU : NullMeasurableSet U μ) :
    LpSection 𝕜 F E p (μ.restrict U) →ₗ[𝕜] LpSection 𝕜 F E p μ where
  toFun g := mk (U.piecewise g 0)
    ((aestronglyMeasurableSection_piecewise_zero_iff hU).2 g.aestronglyMeasurableSection)
    ((memLp_norm_piecewise_zero_iff hU).2 g.memLp_norm)
  map_add' f g := by
    rw [mk_add, mk_eq_mk_iff]
    filter_upwards [(ae_restrict_iff'₀ hU).1 (coeFn_add f g)] with x hx
    by_cases h : x ∈ U
    · rw [piecewise_eq_of_mem _ _ _ h, piecewise_eq_of_mem _ _ _ h, piecewise_eq_of_mem _ _ _ h,
        hx h]
    · rw [piecewise_eq_of_notMem _ _ _ h, piecewise_eq_of_notMem _ _ _ h,
        piecewise_eq_of_notMem _ _ _ h, Pi.zero_apply, add_zero]
  map_smul' c f := by
    rw [RingHom.id_apply, mk_smul, mk_eq_mk_iff]
    filter_upwards [(ae_restrict_iff'₀ hU).1 (coeFn_smul f c)] with x hx
    by_cases h : x ∈ U
    · rw [piecewise_eq_of_mem _ _ _ h, piecewise_eq_of_mem _ _ _ h, hx h]
    · rw [piecewise_eq_of_notMem _ _ _ h, piecewise_eq_of_notMem _ _ _ h, Pi.zero_apply,
        smul_zero]

open Classical in
private theorem extendByZeroₗ_apply (hU : NullMeasurableSet U μ)
    (g : LpSection 𝕜 F E p (μ.restrict U)) :
    extendByZeroₗ hU g = mk (U.piecewise g 0)
      ((aestronglyMeasurableSection_piecewise_zero_iff hU).2 g.aestronglyMeasurableSection)
      ((memLp_norm_piecewise_zero_iff hU).2 g.memLp_norm) :=
  rfl

variable [Fact (1 ≤ p)]

/-! ### Restriction -/

variable (𝕜 F E p μ) in
/-- **Restriction of `Lᵖ` sections** to a subset `U` of the base, as a bounded operator
`Lᵖ(E, μ) → Lᵖ(E, μ|_U)`. It does not change representatives
(`TauCeti.LpSection.coeFn_restrictL`) and has norm at most `1`
(`TauCeti.LpSection.norm_restrictL_le`). -/
def restrictL (U : Set B) : LpSection 𝕜 F E p μ →L[𝕜] LpSection 𝕜 F E p (μ.restrict U) :=
  -- As for `compBundleMap`, the bound is supplied by a tactic to keep unification from unfolding
  -- the normed group structure of `LpSection`.
  (restrictₗ U).mkContinuous 1 fun f ↦ by exact norm_restrictₗ_le f

private theorem restrictL_apply (f : LpSection 𝕜 F E p μ) :
    restrictL 𝕜 F E p μ U f =
      mk f (f.aestronglyMeasurableSection.restrict U) (f.memLp_norm.restrict U) :=
  (rfl)

/-- The restriction of `f` to `U` agrees with `f` almost everywhere on `U`. -/
theorem coeFn_restrictL (f : LpSection 𝕜 F E p μ) :
    ∀ᵐ x ∂μ.restrict U, restrictL 𝕜 F E p μ U f x = f x := by
  rw [restrictL_apply]
  exact coeFn_mk _ _

/-- The restriction of the class of a section is the class of the same section. -/
@[simp]
theorem restrictL_mk {s : ∀ x, E x} (hs : AEStronglyMeasurableSection 𝕜 F μ s)
    (hsp : MemLp (fun x ↦ ‖s x‖) p μ) :
    restrictL 𝕜 F E p μ U (mk s hs hsp) = mk s (hs.restrict U) (hsp.restrict U) := by
  rw [restrictL_apply, mk_eq_mk_iff]
  exact ae_restrict_of_ae (coeFn_mk hs hsp)

/-- Restriction to a set does not increase the norm of a section. -/
theorem norm_restrictL_apply_le (f : LpSection 𝕜 F E p μ) :
    ‖restrictL 𝕜 F E p μ U f‖ ≤ ‖f‖ := by
  have h := norm_restrictₗ_le (U := U) f
  rw [one_mul] at h
  exact h

/-- Restriction to a set has norm at most `1`. -/
theorem norm_restrictL_le : ‖restrictL 𝕜 F E p μ U‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by
    rw [one_mul]
    exact norm_restrictL_apply_le f

/-- The restriction of a section to `U` vanishes exactly when the section vanishes almost
everywhere on `U`. -/
theorem restrictL_eq_zero_iff (f : LpSection 𝕜 F E p μ) :
    restrictL 𝕜 F E p μ U f = 0 ↔ ∀ᵐ x ∂μ.restrict U, f x = 0 := by
  rw [ext_iff]
  refine eventually_congr ?_
  filter_upwards [coeFn_restrictL (U := U) f,
    coeFn_zero (𝕜 := 𝕜) (F := F) (E := E) (p := p) (μ := μ.restrict U)] with x h₁ h₂
  rw [h₁, h₂]

/-! ### Extension by zero -/

variable (𝕜 F E p) in
/-- **Extension by zero of `Lᵖ` sections** off a null-measurable subset `U` of the base, as a
linear isometry `Lᵖ(E, μ|_U) → Lᵖ(E, μ)`. The extension of `g` is `g` almost everywhere on `U`
(`TauCeti.LpSection.ae_extendByZeroₗᵢ_eq_of_mem`) and zero almost everywhere off `U`
(`TauCeti.LpSection.ae_extendByZeroₗᵢ_eq_zero_of_notMem`). -/
def extendByZeroₗᵢ (hU : NullMeasurableSet U μ) :
    LpSection 𝕜 F E p (μ.restrict U) →ₗᵢ[𝕜] LpSection 𝕜 F E p μ where
  toLinearMap := extendByZeroₗ hU
  norm_map' g := by
    rw [extendByZeroₗ_apply, norm_mk, norm_piecewise_zero,
      eLpNorm_indicator_eq_eLpNorm_restrict hU, norm_def]

open Classical in
private theorem extendByZeroₗᵢ_apply (hU : NullMeasurableSet U μ)
    (g : LpSection 𝕜 F E p (μ.restrict U)) :
    extendByZeroₗᵢ 𝕜 F E p hU g = mk (U.piecewise g 0)
      ((aestronglyMeasurableSection_piecewise_zero_iff hU).2 g.aestronglyMeasurableSection)
      ((memLp_norm_piecewise_zero_iff hU).2 g.memLp_norm) :=
  (rfl)

/-- The extension by zero of `g` agrees with `g` almost everywhere on `U`. -/
theorem ae_extendByZeroₗᵢ_eq_of_mem (hU : NullMeasurableSet U μ)
    (g : LpSection 𝕜 F E p (μ.restrict U)) :
    ∀ᵐ x ∂μ, x ∈ U → extendByZeroₗᵢ 𝕜 F E p hU g x = g x := by
  classical
  rw [extendByZeroₗᵢ_apply]
  filter_upwards [coeFn_mk
    ((aestronglyMeasurableSection_piecewise_zero_iff hU).2 g.aestronglyMeasurableSection)
    ((memLp_norm_piecewise_zero_iff hU).2 g.memLp_norm)] with x hx h
  -- CHECK: the decidability instances in `hx` and in the goal are both `Classical.propDecidable`.
  rw [hx, piecewise_eq_of_mem _ _ _ h]

/-- The extension by zero of `g` vanishes almost everywhere off `U`. -/
theorem ae_extendByZeroₗᵢ_eq_zero_of_notMem (hU : NullMeasurableSet U μ)
    (g : LpSection 𝕜 F E p (μ.restrict U)) :
    ∀ᵐ x ∂μ, x ∉ U → extendByZeroₗᵢ 𝕜 F E p hU g x = 0 := by
  classical
  rw [extendByZeroₗᵢ_apply]
  filter_upwards [coeFn_mk
    ((aestronglyMeasurableSection_piecewise_zero_iff hU).2 g.aestronglyMeasurableSection)
    ((memLp_norm_piecewise_zero_iff hU).2 g.memLp_norm)] with x hx h
  rw [hx, piecewise_eq_of_notMem _ _ _ h, Pi.zero_apply]

/-- The extension by zero of the class of a section is the class of its extension by zero. -/
@[simp]
theorem extendByZeroₗᵢ_mk [DecidablePred (· ∈ U)] (hU : NullMeasurableSet U μ) {s : ∀ x, E x}
    (hs : AEStronglyMeasurableSection 𝕜 F (μ.restrict U) s)
    (hsp : MemLp (fun x ↦ ‖s x‖) p (μ.restrict U)) :
    extendByZeroₗᵢ 𝕜 F E p hU (mk s hs hsp) =
      mk (U.piecewise s 0) ((aestronglyMeasurableSection_piecewise_zero_iff hU).2 hs)
        ((memLp_norm_piecewise_zero_iff hU).2 hsp) := by
  refine ext _ _ ?_
  filter_upwards [ae_extendByZeroₗᵢ_eq_of_mem hU (mk s hs hsp),
    ae_extendByZeroₗᵢ_eq_zero_of_notMem hU (mk s hs hsp),
    (ae_restrict_iff'₀ hU).1 (coeFn_mk hs hsp),
    coeFn_mk ((aestronglyMeasurableSection_piecewise_zero_iff hU).2 hs)
      ((memLp_norm_piecewise_zero_iff hU).2 hsp)] with x h₁ h₂ h₃ h₄
  by_cases h : x ∈ U
  · rw [h₁ h, h₃ h, h₄, piecewise_eq_of_mem _ _ _ h]
  · rw [h₂ h, h₄, piecewise_eq_of_notMem _ _ _ h, Pi.zero_apply]

/-! ### Restriction and extension undo each other -/

/-- Restricting the extension by zero of a section gives back the section. -/
@[simp]
theorem restrictL_extendByZeroₗᵢ (hU : NullMeasurableSet U μ)
    (g : LpSection 𝕜 F E p (μ.restrict U)) :
    restrictL 𝕜 F E p μ U (extendByZeroₗᵢ 𝕜 F E p hU g) = g := by
  refine ext _ _ ?_
  filter_upwards [coeFn_restrictL (U := U) (extendByZeroₗᵢ 𝕜 F E p hU g),
    (ae_restrict_iff'₀ hU).2 (ae_extendByZeroₗᵢ_eq_of_mem hU g)] with x h₁ h₂
  rw [h₁, h₂]

/-- The restriction to `V` of the extension by zero of a section over a set `U` disjoint from `V`
vanishes. The set `V` need not be measurable. -/
theorem restrictL_extendByZeroₗᵢ_of_disjoint (hU : NullMeasurableSet U μ)
    (hVU : Disjoint V U) (g : LpSection 𝕜 F E p (μ.restrict U)) :
    restrictL 𝕜 F E p μ V (extendByZeroₗᵢ 𝕜 F E p hU g) = 0 := by
  rw [restrictL_eq_zero_iff]
  exact ae_restrict_of_ae_restrict_of_subset (subset_compl_iff_disjoint_right.2 hVU)
    ((ae_restrict_iff'₀ hU.compl).2 (ae_extendByZeroₗᵢ_eq_zero_of_notMem hU g))

/-- Extending by zero the restriction of a section to a measurable set `U` is multiplying the
section by the indicator function of `U`. -/
theorem extendByZeroₗᵢ_restrictL (hU : MeasurableSet U) (f : LpSection 𝕜 F E p μ) :
    extendByZeroₗᵢ 𝕜 F E p hU.nullMeasurableSet (restrictL 𝕜 F E p μ U f) =
      linftyIndicator μ 𝕜 U hU • f := by
  refine ext _ _ ?_
  filter_upwards [
    ae_extendByZeroₗᵢ_eq_of_mem hU.nullMeasurableSet (restrictL 𝕜 F E p μ U f),
    ae_extendByZeroₗᵢ_eq_zero_of_notMem hU.nullMeasurableSet (restrictL 𝕜 F E p μ U f),
    (ae_restrict_iff' hU).1 (coeFn_restrictL (U := U) f),
    coeFn_lpSMul (linftyIndicator μ 𝕜 U hU) f,
    coeFn_linftyIndicator (μ := μ) (R := 𝕜) hU] with x h₁ h₂ h₃ h₄ h₅
  by_cases h : x ∈ U
  · rw [h₁ h, h₃ h, h₄, h₅, indicator_of_mem h, Pi.one_apply, one_smul]
  · rw [h₂ h, h₄, h₅, indicator_of_notMem h, zero_smul]

/-- A section is the sum of the extensions by zero of its restrictions to a null-measurable set
and to the complement. -/
theorem extendByZeroₗᵢ_restrictL_add_compl (hU : NullMeasurableSet U μ)
    (f : LpSection 𝕜 F E p μ) :
    extendByZeroₗᵢ 𝕜 F E p hU (restrictL 𝕜 F E p μ U f) +
      extendByZeroₗᵢ 𝕜 F E p hU.compl (restrictL 𝕜 F E p μ Uᶜ f) = f := by
  refine ext _ _ ?_
  filter_upwards [
    coeFn_add (extendByZeroₗᵢ 𝕜 F E p hU (restrictL 𝕜 F E p μ U f))
      (extendByZeroₗᵢ 𝕜 F E p hU.compl (restrictL 𝕜 F E p μ Uᶜ f)),
    ae_extendByZeroₗᵢ_eq_of_mem hU (restrictL 𝕜 F E p μ U f),
    ae_extendByZeroₗᵢ_eq_zero_of_notMem hU (restrictL 𝕜 F E p μ U f),
    ae_extendByZeroₗᵢ_eq_of_mem hU.compl (restrictL 𝕜 F E p μ Uᶜ f),
    ae_extendByZeroₗᵢ_eq_zero_of_notMem hU.compl (restrictL 𝕜 F E p μ Uᶜ f),
    (ae_restrict_iff'₀ hU).1 (coeFn_restrictL (U := U) f),
    (ae_restrict_iff'₀ hU.compl).1 (coeFn_restrictL (U := Uᶜ) f)]
    with x h₀ h₁ h₂ h₃ h₄ h₅ h₆
  by_cases h : x ∈ U
  · rw [h₀, h₁ h, h₅ h, h₄ (notMem_compl_iff.2 h), add_zero]
  · rw [h₀, h₂ h, h₃ h, h₆ h, zero_add]

/-- Extending by zero the restriction of a section to `U` gives back the section exactly when it
vanishes almost everywhere off `U`. -/
theorem extendByZeroₗᵢ_restrictL_eq_self_iff (hU : NullMeasurableSet U μ)
    (f : LpSection 𝕜 F E p μ) :
    extendByZeroₗᵢ 𝕜 F E p hU (restrictL 𝕜 F E p μ U f) = f ↔ ∀ᵐ x ∂μ, x ∉ U → f x = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · filter_upwards [ae_extendByZeroₗᵢ_eq_zero_of_notMem hU (restrictL 𝕜 F E p μ U f)] with x hx
    rwa [h] at hx
  · have h₀ : restrictL 𝕜 F E p μ Uᶜ f = 0 :=
      (restrictL_eq_zero_iff f).2 ((ae_restrict_iff'₀ hU.compl).2 h)
    have := extendByZeroₗᵢ_restrictL_add_compl hU f
    rwa [h₀, map_zero, add_zero] at this

/-- **The range of extension by zero**: a section is the extension by zero of a section over `U`
exactly when it vanishes almost everywhere off `U`. -/
theorem exists_extendByZeroₗᵢ_eq_iff (hU : NullMeasurableSet U μ) (f : LpSection 𝕜 F E p μ) :
    (∃ g, extendByZeroₗᵢ 𝕜 F E p hU g = f) ↔ ∀ᵐ x ∂μ, x ∉ U → f x = 0 := by
  refine ⟨?_, fun h ↦ ⟨_, (extendByZeroₗᵢ_restrictL_eq_self_iff hU f).2 h⟩⟩
  rintro ⟨g, rfl⟩
  exact ae_extendByZeroₗᵢ_eq_zero_of_notMem hU g

/-! ### Multiplication by an indicator function -/

/-- Multiplication by the indicator function of `U` fixes exactly the sections vanishing almost
everywhere off `U`. -/
theorem linftyIndicator_lpSMul_eq_self_iff (hU : MeasurableSet U) (f : LpSection 𝕜 F E p μ) :
    linftyIndicator μ 𝕜 U hU • f = f ↔ ∀ᵐ x ∂μ, x ∉ U → f x = 0 := by
  rw [← extendByZeroₗᵢ_restrictL hU f, extendByZeroₗᵢ_restrictL_eq_self_iff]

/-- The range of multiplication by the indicator function of `U` consists of the sections vanishing
almost everywhere off `U`. -/
theorem exists_linftyIndicator_lpSMul_eq_iff (hU : MeasurableSet U) (f : LpSection 𝕜 F E p μ) :
    (∃ g : LpSection 𝕜 F E p μ, linftyIndicator μ 𝕜 U hU • g = f) ↔
      ∀ᵐ x ∂μ, x ∉ U → f x = 0 := by
  rw [← linftyIndicator_lpSMul_eq_self_iff hU]
  refine ⟨?_, fun h ↦ ⟨f, h⟩⟩
  rintro ⟨g, rfl⟩
  rw [← mul_smul, (isIdempotentElem_linftyIndicator hU).eq]

/-- Multiplication by the indicator function of a measurable set has norm at most `1`. -/
theorem norm_lpSMulL_linftyIndicator_le (hU : MeasurableSet U) :
    ‖lpSMulL 𝕜 F E p μ (linftyIndicator μ 𝕜 U hU)‖ ≤ 1 :=
  (ContinuousLinearMap.opNorm_lsmul_apply_le _).trans
    ((norm_linftyIndicator_le hU).trans_eq norm_one)

/-- Multiplication by the indicator function of `U` has norm `1` exactly when `Lᵖ(E, μ|_U)` is
nonzero. This holds for an arbitrary measure. -/
theorem norm_lpSMulL_linftyIndicator_eq_one_iff (hU : MeasurableSet U) :
    ‖lpSMulL 𝕜 F E p μ (linftyIndicator μ 𝕜 U hU)‖ = 1 ↔
      Nontrivial (LpSection 𝕜 F E p (μ.restrict U)) := by
  refine ⟨fun h ↦ ?_, fun _ ↦ le_antisymm (norm_lpSMulL_linftyIndicator_le hU) ?_⟩
  · by_contra hn
    rw [not_nontrivial_iff_subsingleton] at hn
    have h₀ : lpSMulL 𝕜 F E p μ (linftyIndicator μ 𝕜 U hU) = 0 := by
      refine ContinuousLinearMap.ext fun f ↦ ?_
      rw [ContinuousLinearMap.lsmul_apply, ← extendByZeroₗᵢ_restrictL,
        Subsingleton.elim (restrictL 𝕜 F E p μ U f) 0, map_zero, _root_.zero_apply]
    rw [h₀, norm_zero] at h
    exact zero_ne_one h
  · obtain ⟨g, hg⟩ := exists_ne (0 : LpSection 𝕜 F E p (μ.restrict U))
    -- The operator fixes the extension by zero `f` of a nonzero section `g` over `U`.
    obtain ⟨f, hfg⟩ : ∃ f, f = extendByZeroₗᵢ 𝕜 F E p hU.nullMeasurableSet g := ⟨_, rfl⟩
    have hf : linftyIndicator μ 𝕜 U hU • f = f := by
      rw [linftyIndicator_lpSMul_eq_self_iff, hfg]
      exact ae_extendByZeroₗᵢ_eq_zero_of_notMem hU.nullMeasurableSet g
    have hf₀ : 0 < ‖f‖ := by
      rw [hfg, LinearIsometry.norm_map]
      exact norm_pos_iff.2 hg
    have hle := (lpSMulL 𝕜 F E p μ (linftyIndicator μ 𝕜 U hU)).le_opNorm f
    rw [ContinuousLinearMap.lsmul_apply, hf] at hle
    exact le_of_mul_le_mul_right (by rwa [one_mul]) hf₀

/-- Multiplication by the indicator function of `U` has norm `0` exactly when `Lᵖ(E, μ|_U)` is
zero, for instance when `U` is a null set or the bundle has rank zero. -/
theorem norm_lpSMulL_linftyIndicator_eq_zero_iff (hU : MeasurableSet U) :
    ‖lpSMulL 𝕜 F E p μ (linftyIndicator μ 𝕜 U hU)‖ = 0 ↔
      Subsingleton (LpSection 𝕜 F E p (μ.restrict U)) := by
  refine ⟨fun h ↦ ?_, fun _ ↦ ?_⟩
  · rw [← not_nontrivial_iff_subsingleton, ← norm_lpSMulL_linftyIndicator_eq_one_iff hU, h]
    exact zero_ne_one
  · rw [norm_eq_zero]
    refine ContinuousLinearMap.ext fun f ↦ ?_
    rw [ContinuousLinearMap.lsmul_apply, ← extendByZeroₗᵢ_restrictL,
      Subsingleton.elim (restrictL 𝕜 F E p μ U f) 0, map_zero, _root_.zero_apply]

/-- `Lᵖ(E, μ)` is nonzero for a bundle with nonzero model fibre and a nonzero σ-finite measure.
The rank may be infinite and the fibre norms need not come from inner products. -/
theorem nontrivial_of_sigmaFinite [Nontrivial F] [SigmaFinite μ] [NeZero μ] :
    Nontrivial (LpSection 𝕜 F E p μ) := by
  have : Nonempty B := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact NeZero.ne μ (Measure.eq_zero_of_isEmpty μ)
  -- Some chart `e` has a base set of nonzero measure. Take the section `s` with constant nonzero
  -- coordinates `v` in it, and a set of nonzero measure in that base set on which `‖s‖ ≤ k`.
  obtain ⟨b, hb⟩ := FiberBundle.exists_iUnion_baseSet_trivializationAt_eq_univ F E (B := B)
  obtain ⟨v, hv⟩ := exists_ne (0 : F)
  let T (q : ℕ × ℕ) : Set B := (trivializationAt F E (b q.1)).baseSet ∩
    {x | ‖(trivializationAt F E (b q.1)).symmL 𝕜 x v‖ ≤ q.2}
  have hT : ∃ q, μ (T q) ≠ 0 := by
    by_contra! h
    refine (Measure.measure_univ_pos.2 (NeZero.ne μ)).ne' (measure_mono_null (fun x _ ↦ ?_)
      (measure_iUnion_null h))
    have hx : x ∈ ⋃ n, (trivializationAt F E (b n)).baseSet := by rw [hb]; exact mem_univ x
    obtain ⟨n, hn⟩ := mem_iUnion.1 hx
    obtain ⟨k, hk⟩ := exists_nat_ge ‖(trivializationAt F E (b n)).symmL 𝕜 x v‖
    exact mem_iUnion.2 ⟨(n, k), hn, hk⟩
  obtain ⟨⟨n, k⟩, hnk⟩ := hT
  set e := trivializationAt F E (b n)
  have hs : AEStronglyMeasurableSection 𝕜 F μ (fun x ↦ e.symmL 𝕜 x v) :=
    e.aestronglyMeasurableSection_symmL v
  -- Shrink that set to a measurable set `t` of finite nonzero measure.
  obtain ⟨t₀, ht₀, ht₀m, ht₀ae⟩ := (e.open_baseSet.measurableSet.nullMeasurableSet.inter
    (hs.aestronglyMeasurable_norm.nullMeasurableSet_le
      (aestronglyMeasurable_const (b := (k : ℝ))))).exists_measurable_subset_ae_eq
  obtain ⟨t, ht, htt₀, htpos, httop⟩ := Measure.exists_subset_measure_lt_top (μ := μ) (r := 0) ht₀m
    (by rw [measure_congr ht₀ae]; exact pos_iff_ne_zero.2 hnk)
  have : IsFiniteMeasure (μ.restrict t) := isFiniteMeasure_restrict.2 httop.ne
  have hsp : MemLp (fun x ↦ ‖e.symmL 𝕜 x v‖) p (μ.restrict t) := by
    refine .of_bound hs.aestronglyMeasurable_norm.restrict k ?_
    filter_upwards [ae_restrict_mem ht] with x hx
    rw [norm_norm]
    exact (ht₀ (htt₀ hx)).2
  -- The extension by zero of `s` off `t` vanishes at no point of `t`.
  refine ⟨⟨extendByZeroₗᵢ 𝕜 F E p ht.nullMeasurableSet (mk _ (hs.restrict t) hsp), 0,
    fun h ↦ htpos.ne' ?_⟩⟩
  have h₀ := (map_eq_zero_iff _ (LinearIsometry.injective _)).1 h
  rw [← mk_zero, mk_eq_mk_iff, ae_restrict_iff' ht] at h₀
  refine measure_eq_zero_iff_ae_notMem.2 (h₀.mono fun x hx hxt ↦ hv ?_)
  rw [← e.continuousLinearMapAt_symmL (R := 𝕜) (ht₀ (htt₀ hxt)).1 v, hx hxt, Pi.zero_apply,
    map_zero]

/-- On a bundle with nonzero model fibre, multiplication by the indicator function of a set of
nonzero measure has norm `1` for a σ-finite measure, in particular for a locally finite one. -/
theorem norm_lpSMulL_linftyIndicator_eq_one [Nontrivial F] [SigmaFinite μ] (hU : MeasurableSet U)
    (hμU : μ U ≠ 0) : ‖lpSMulL 𝕜 F E p μ (linftyIndicator μ 𝕜 U hU)‖ = 1 := by
  have : NeZero (μ.restrict U) := ⟨mt Measure.restrict_eq_zero.1 hμU⟩
  exact (norm_lpSMulL_linftyIndicator_eq_one_iff hU).2 nontrivial_of_sigmaFinite

/-! ### The splitting over a set and its complement -/

/-- **The norm splits over a set and its complement**: for finite `p`,
`‖f|_U‖ ^ p + ‖f|_{Uᶜ}‖ ^ p = ‖f‖ ^ p`. -/
theorem norm_restrictL_rpow_add_compl (hp : p ≠ ∞) (hU : NullMeasurableSet U μ)
    (f : LpSection 𝕜 F E p μ) :
    ‖restrictL 𝕜 F E p μ U f‖ ^ p.toReal + ‖restrictL 𝕜 F E p μ Uᶜ f‖ ^ p.toReal =
      ‖f‖ ^ p.toReal := by
  have hp₀ : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hint : Integrable (fun x ↦ ‖f x‖ ^ p.toReal) μ := by
    simpa only [norm_norm] using f.memLp_norm.integrable_norm_rpow hp₀ hp
  have key (V : Set B) :
      ‖restrictL 𝕜 F E p μ V f‖ ^ p.toReal = ∫ x in V, ‖f x‖ ^ p.toReal ∂μ := by
    rw [norm_rpow_eq_integral _ hp₀ hp]
    exact integral_congr_ae ((coeFn_restrictL (U := V) f).mono fun x hx ↦ by simp only [hx])
  rw [key, key, integral_add_compl₀ hU hint, norm_rpow_eq_integral _ hp₀ hp]

/-- The pair of restrictions of a section to a null-measurable set and to its complement has the
norm of the section in the `ℓᵖ` product. -/
private theorem norm_toLp_restrictL (hU : NullMeasurableSet U μ) (f : LpSection 𝕜 F E p μ) :
    ‖WithLp.toLp p (restrictL 𝕜 F E p μ U f, restrictL 𝕜 F E p μ Uᶜ f)‖ = ‖f‖ := by
  classical
  rcases eq_or_ne p ∞ with rfl | hp
  · have key (V : Set B) :
        ‖restrictL 𝕜 F E ∞ μ V f‖ = (eLpNorm (fun x ↦ ‖f x‖) ∞ (μ.restrict V)).toReal := by
      rw [restrictL_apply, norm_mk]
    have hmax : eLpNorm (fun x ↦ ‖f x‖) ∞ μ =
        max (eLpNorm (fun x ↦ ‖f x‖) ∞ (μ.restrict U))
          (eLpNorm (fun x ↦ ‖f x‖) ∞ (μ.restrict Uᶜ)) := by
      simpa only [piecewise_same] using
        eLpNorm_top_piecewise (fun x ↦ ‖f x‖) (fun x ↦ ‖f x‖) hU
    rw [WithLp.prod_norm_eq_sup, WithLp.toLp_fst, WithLp.toLp_snd, key, key, norm_def, hmax]
    exact (ENNReal.toReal_max (f.memLp_norm.restrict U).eLpNorm_ne_top
      (f.memLp_norm.restrict Uᶜ).eLpNorm_ne_top).symm
  · have hp₀ : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp
    rw [WithLp.prod_norm_eq_add hp₀, WithLp.toLp_fst, WithLp.toLp_snd,
      norm_restrictL_rpow_add_compl hp hU, one_div, Real.rpow_rpow_inv (norm_nonneg _) hp₀.ne']

variable (𝕜 F E p) in
/-- **The splitting of `Lᵖ` sections over a set and its complement.** For a null-measurable subset
`U` of the base, sending a section to its restrictions to `U` and to the complement of `U` is a
linear isometric equivalence from `Lᵖ(E, μ)` onto the `ℓᵖ` product of `Lᵖ(E, μ|_U)` and
`Lᵖ(E, μ|_{Uᶜ})`. The inverse sends a pair to the sum of its extensions by zero. For `p = 2` the
product is the orthogonal direct sum of Hilbert spaces. -/
def restrictSplitEquiv (hU : NullMeasurableSet U μ) :
    LpSection 𝕜 F E p μ ≃ₗᵢ[𝕜]
      WithLp p (LpSection 𝕜 F E p (μ.restrict U) × LpSection 𝕜 F E p (μ.restrict Uᶜ)) where
  toFun f := WithLp.toLp p (restrictL 𝕜 F E p μ U f, restrictL 𝕜 F E p μ Uᶜ f)
  invFun g := extendByZeroₗᵢ 𝕜 F E p hU g.fst + extendByZeroₗᵢ 𝕜 F E p hU.compl g.snd
  map_add' f g := by
    rw [map_add, map_add, ← WithLp.toLp_add, Prod.mk_add_mk]
  map_smul' c f := by
    rw [map_smul, map_smul, RingHom.id_apply, ← WithLp.toLp_smul, Prod.smul_mk]
  left_inv f := by
    simpa only [WithLp.toLp_fst, WithLp.toLp_snd] using extendByZeroₗᵢ_restrictL_add_compl hU f
  right_inv g := by
    refine WithLp.ofLp_injective p (Prod.ext ?_ ?_)
    · simp only [WithLp.ofLp_fst, WithLp.toLp_fst, map_add, restrictL_extendByZeroₗᵢ,
        restrictL_extendByZeroₗᵢ_of_disjoint hU.compl disjoint_compl_right, add_zero]
    · simp only [WithLp.ofLp_snd, WithLp.toLp_snd, map_add, restrictL_extendByZeroₗᵢ,
        restrictL_extendByZeroₗᵢ_of_disjoint hU disjoint_compl_left, zero_add]
  norm_map' := norm_toLp_restrictL hU

/-- The splitting sends a section to the pair of its restrictions. -/
@[simp]
theorem restrictSplitEquiv_apply (hU : NullMeasurableSet U μ) (f : LpSection 𝕜 F E p μ) :
    restrictSplitEquiv 𝕜 F E p hU f =
      WithLp.toLp p (restrictL 𝕜 F E p μ U f, restrictL 𝕜 F E p μ Uᶜ f) :=
  (rfl)

/-- The inverse of the splitting sends a pair of sections to the sum of their extensions by
zero. -/
@[simp]
theorem restrictSplitEquiv_symm_apply (hU : NullMeasurableSet U μ)
    (g : WithLp p (LpSection 𝕜 F E p (μ.restrict U) × LpSection 𝕜 F E p (μ.restrict Uᶜ))) :
    (restrictSplitEquiv 𝕜 F E p hU).symm g =
      extendByZeroₗᵢ 𝕜 F E p hU g.fst + extendByZeroₗᵢ 𝕜 F E p hU.compl g.snd :=
  (rfl)

end LpSection

end Normed

/-! ### Orthogonality for `p = 2` -/

section Inner

variable [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace 𝕜 (E x)] [FiberBundle F E]
  [VectorBundle 𝕜 F E] [ContinuousFiberNorm F E]

namespace LpSection

/-- For `L²` sections, `⟪f, g⟫` with `g` extended by zero off `U` is the inner product of the
restriction of `f` with `g` over `U`. -/
theorem inner_extendByZeroₗᵢ_right (hU : NullMeasurableSet U μ) (f : LpSection 𝕜 F E 2 μ)
    (g : LpSection 𝕜 F E 2 (μ.restrict U)) :
    ⟪f, extendByZeroₗᵢ 𝕜 F E 2 hU g⟫_𝕜 = ⟪restrictL 𝕜 F E 2 μ U f, g⟫_𝕜 := by
  calc ⟪f, extendByZeroₗᵢ 𝕜 F E 2 hU g⟫_𝕜
      = ∫ x, U.indicator (fun x ↦ ⟪f x, g x⟫_𝕜) x ∂μ := by
        rw [inner_def]
        refine integral_congr_ae ?_
        filter_upwards [ae_extendByZeroₗᵢ_eq_of_mem hU g,
          ae_extendByZeroₗᵢ_eq_zero_of_notMem hU g] with x h₁ h₂
        by_cases h : x ∈ U
        · rw [h₁ h, indicator_of_mem h]
        · rw [h₂ h, indicator_of_notMem h, inner_zero_right]
    _ = ∫ x in U, ⟪f x, g x⟫_𝕜 ∂μ := integral_indicator₀ hU
    _ = ⟪restrictL 𝕜 F E 2 μ U f, g⟫_𝕜 := by
        rw [inner_def]
        exact integral_congr_ae ((coeFn_restrictL (U := U) f).mono fun x hx ↦ by simp only [hx])

/-- For `L²` sections, `⟪g, f⟫` with `g` extended by zero off `U` is the inner product of `g` with
the restriction of `f` over `U`. -/
theorem inner_extendByZeroₗᵢ_left (hU : NullMeasurableSet U μ)
    (g : LpSection 𝕜 F E 2 (μ.restrict U)) (f : LpSection 𝕜 F E 2 μ) :
    ⟪extendByZeroₗᵢ 𝕜 F E 2 hU g, f⟫_𝕜 = ⟪g, restrictL 𝕜 F E 2 μ U f⟫_𝕜 := by
  rw [← inner_conj_symm, inner_extendByZeroₗᵢ_right, inner_conj_symm]

/-- The extensions by zero of `L²` sections over disjoint sets are orthogonal. -/
theorem inner_extendByZeroₗᵢ_of_disjoint (hU : NullMeasurableSet U μ)
    (hV : NullMeasurableSet V μ) (hUV : Disjoint U V) (g : LpSection 𝕜 F E 2 (μ.restrict U))
    (h : LpSection 𝕜 F E 2 (μ.restrict V)) :
    ⟪extendByZeroₗᵢ 𝕜 F E 2 hU g, extendByZeroₗᵢ 𝕜 F E 2 hV h⟫_𝕜 = 0 := by
  rw [inner_extendByZeroₗᵢ_left, restrictL_extendByZeroₗᵢ_of_disjoint hV hUV, inner_zero_right]

/-- **Pythagoras' theorem** for the splitting of an `L²` section over a set and its complement:
`‖f|_U‖² + ‖f|_{Uᶜ}‖² = ‖f‖²`. -/
theorem norm_restrictL_sq_add_compl (hU : NullMeasurableSet U μ) (f : LpSection 𝕜 F E 2 μ) :
    ‖restrictL 𝕜 F E 2 μ U f‖ ^ 2 + ‖restrictL 𝕜 F E 2 μ Uᶜ f‖ ^ 2 = ‖f‖ ^ 2 := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    norm_restrictL_rpow_add_compl ENNReal.ofNat_ne_top hU f

/-- **The adjoint of extension by zero** of `L²` sections is restriction. -/
theorem adjoint_extendByZeroₗᵢ [CompleteSpace (LpSection 𝕜 F E 2 μ)]
    [CompleteSpace (LpSection 𝕜 F E 2 (μ.restrict U))] (hU : NullMeasurableSet U μ) :
    ContinuousLinearMap.adjoint (extendByZeroₗᵢ 𝕜 F E 2 hU).toContinuousLinearMap =
      restrictL 𝕜 F E 2 μ U :=
  ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun f g ↦ by
    rw [LinearIsometry.coe_toContinuousLinearMap, inner_extendByZeroₗᵢ_right]).symm

/-- **The adjoint of restriction** of `L²` sections is extension by zero. -/
theorem adjoint_restrictL [CompleteSpace (LpSection 𝕜 F E 2 μ)]
    [CompleteSpace (LpSection 𝕜 F E 2 (μ.restrict U))] (hU : NullMeasurableSet U μ) :
    ContinuousLinearMap.adjoint (restrictL 𝕜 F E 2 μ U) =
      (extendByZeroₗᵢ 𝕜 F E 2 hU).toContinuousLinearMap := by
  rw [← adjoint_extendByZeroₗᵢ hU, ContinuousLinearMap.adjoint_adjoint]

/-- **Multiplication by an indicator function is an orthogonal projection** on `L²` sections. Its
range consists of the sections vanishing almost everywhere off the set
(`TauCeti.LpSection.exists_linftyIndicator_lpSMul_eq_iff`). -/
theorem isStarProjection_lpSMulL_linftyIndicator [CompleteSpace (LpSection 𝕜 F E 2 μ)]
    (hU : MeasurableSet U) :
    IsStarProjection (lpSMulL 𝕜 F E 2 μ (linftyIndicator μ 𝕜 U hU)) where
  isIdempotentElem := by
    rw [isIdempotentElem_iff, ContinuousLinearMap.mul_def, ← lpSMulL_mul,
      (isIdempotentElem_linftyIndicator hU).eq]
  isSelfAdjoint := isSelfAdjoint_lpSMulL _ (star_linftyIndicator hU)

end LpSection

end Inner

end TauCeti
