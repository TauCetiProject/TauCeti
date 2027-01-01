/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lp
public import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.Lp.Duality.Norming
public import TauCeti.MeasureTheory.Function.Lp.Linfty.Sigma
import TauCeti.MeasureTheory.Function.Lp.Operator.LpMultiplication
import TauCeti.MeasureTheory.Function.LpSeminorm.OperatorField.Basic
import TauCeti.MeasureTheory.Function.StronglyMeasurable.FiniteSupport

/-!
# The integral pairing between Bochner spaces

For Hölder conjugate exponents `1 ≤ p, q ≤ ∞` and a normed space `X`, the integral pairing
`⟨f, g⟩ = ∫ g s (f s) dμ` of `f ∈ Lᵖ(μ; X)` with `g ∈ L^q(μ; X⋆)` gives the canonical contraction

`TauCeti.bochnerDualMap 𝕜 X μ p q : L^q(μ; X⋆) →L[𝕜] (Lᵖ(μ; X))⋆`,

defined with its evaluation and naturality lemmas in `TauCeti.MeasureTheory.Function.Holder`.
This file computes norms through this pairing, for `𝕜 = ℝ` or `ℂ`.

* `TauCeti.norm_bochnerDualMap_of_ne_top` and `TauCeti.norm_bochnerDualMap`: the map is an
  isometry when `q < ∞`, on an arbitrary measure space, and for all conjugate exponents on a
  σ-finite measure space. In particular its range is closed.
* `TauCeti.norm_bochnerDualMap_one`, `TauCeti.isometry_bochnerDualMap_one` and
  `TauCeti.isClosed_range_bochnerDualMap_one`: at `p = 1`, `q = ∞`, the map is isometric, with
  closed range, on the whole native space `L∞(μ; X⋆)` when `μ` is semifinite: every measurable
  set of nonzero measure contains a measurable subset of finite nonzero measure.
* `TauCeti.norm_bochnerDualMap_of_ne_one_or_semifinite` and
  `TauCeti.isometry_bochnerDualMap_of_ne_one_or_semifinite`: the map is isometric if `p ≠ 1` or `μ`
  is semifinite. `TauCeti.norm_bochnerDualMap_of_ne_one_or_sigmaFinite` is the special case of the
  hypothesis `p ≠ 1 ∨ SigmaFinite μ`.
* `TauCeti.norm_bochnerDualMap_linftySigma`,
  `TauCeti.isometry_bochnerDualMap_comp_subtypeL_linftySigma` and
  `TauCeti.isClosed_range_bochnerDualMap_comp_subtypeL_linftySigma`: at `p = 1`, `q = ∞`, the map
  is isometric, with closed range, on an arbitrary measure space when restricted to the
  support-restricted space `TauCeti.linftySigma`.
* `TauCeti.norm_le_of_dual_pairing_bound_of_ne_top`,
  `TauCeti.norm_le_of_dual_pairing_bound_of_semifinite` and `TauCeti.norm_le_of_dual_pairing_bound`:
  conversely, the functions in `L^q(μ; X⋆)` norm `Lᵖ(μ; X)`, when `p < ∞` on an arbitrary measure
  space and for all conjugate exponents on a semifinite, in particular on a σ-finite, measure
  space.
* `TauCeti.norm_le_of_dual_pairing_bound_linftySigma` and
  `TauCeti.norm_le_of_linftySigma_pairing_bound`: on an arbitrary measure space, `L¹(μ; X⋆)`
  norms `TauCeti.linftySigma 𝕜 X μ`, and `TauCeti.linftySigma 𝕜 X⋆ μ` norms `L¹(μ; X)`.
* `MeasureTheory.AEStronglyMeasurable.eLpNorm_le_of_forall_enorm_integral_apply_simpleFunc_le`:
  on a σ-finite measure space the integrable simple functions with values in `X` norm
  `L^q(μ; X⋆)`, for all conjugate exponents, also for functions not known to lie in `L^q`.
* `TauCeti.bochnerDualMap_inclusionInDoubleDual_compLp_apply`: pairing `g` with `f` is pairing
  the bidual image of `f` with `g`.

## Implementation notes

The isometry theorems reduce to the scalar norming theorems for `Lᵖ(μ)` against simple test
functions, such as `MeasureTheory.MemLp.eLpNorm_le_of_forall_enorm_integral_mul_le`. The strongly
measurable almost norming vectors of
`MeasureTheory.AEStronglyMeasurable.exists_stronglyMeasurable_almost_norming` turn `g` into the
scalar function `s ↦ g s (x s)`, whose `L^q` norm is almost that of `g` and is normed by the scalar
test functions `φ` through the vector test functions `φ • x`. The norming statements are the
isometry theorems for `X⋆` with the exponents exchanged, applied to the image of `f` in
`Lᵖ(μ; X⋆⋆)` under the isometric embedding into the bidual
(`TauCeti.bochnerDualMap_inclusionInDoubleDual_compLp_apply`). To test `f ∈ L¹(μ; X)` against
`TauCeti.linftySigma`, a test function in `L∞(μ; X⋆)` is cut down, by
`MeasureTheory.Lp.indicatorMultiplication`, to a measurable set on which `μ` is σ-finite and off
which `f` vanishes.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Proposition 1.3.1.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace TauCeti

section Pairing

variable {𝕜 S X : Type*} [NontriviallyNormedField 𝕜] [NormedSpace ℝ 𝕜]
  [SMulCommClass ℝ 𝕜 𝕜] [CompleteSpace 𝕜] [MeasurableSpace S] {μ : Measure S}
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
  [q.HolderConjugate p]

/-- Pairing `g ∈ L^q(μ; X⋆)` with `f ∈ Lᵖ(μ; X)` is pairing the image of `f` in `Lᵖ(μ; X⋆⋆)`
under the embedding into the bidual with `g`. (The named arguments of `compLp` only help the
elaborator to unify the instances on the bidual.) -/
theorem bochnerDualMap_inclusionInDoubleDual_compLp_apply (f : Lp X p μ)
    (g : Lp (StrongDual 𝕜 X) q μ) :
    bochnerDualMap 𝕜 (StrongDual 𝕜 X) μ q p (ContinuousLinearMap.compLp (𝕜' := 𝕜)
        (F := StrongDual 𝕜 (StrongDual 𝕜 X)) (NormedSpace.inclusionInDoubleDual 𝕜 X) f) g =
      bochnerDualMap 𝕜 X μ p q g f := by
  simp only [bochnerDualMap_apply]
  refine integral_congr_ae ?_
  filter_upwards [ContinuousLinearMap.coeFn_compLp (𝕜' := 𝕜) (F := StrongDual 𝕜 (StrongDual 𝕜 X))
    (NormedSpace.inclusionInDoubleDual 𝕜 X) f] with s hs
  rw [hs, NormedSpace.dual_def]

end Pairing

section Norm

variable {𝕜 S X : Type*} [RCLike 𝕜] [MeasurableSpace S] {μ : Measure S}
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
  [q.HolderConjugate p]

/-- The scalar norming principle for `h ∈ L^r(μ)` against simple test functions in the conjugate
`L^{r'}(μ)`, in the form supplied by
`MeasureTheory.MemLp.eLpNorm_le_of_forall_enorm_integral_mul_le` and its variants. -/
private def ScalarNorming (μ : Measure S) (r r' : ℝ≥0∞) (h : S → 𝕜) : Prop :=
  ∀ C : ℝ≥0∞, (∀ φ : SimpleFunc S 𝕜, MemLp φ r' μ → ‖∫ s, h s * φ s ∂μ‖ₑ ≤ C * eLpNorm φ r' μ) →
    eLpNorm h r μ ≤ C

/-- The core of the isometry theorems for `bochnerDualMap`: if the scalar norming principle for
`L^q(μ)` holds for scalar functions dominated by `‖g‖`, then the functional
`f ↦ ∫ g s (f s) dμ` has norm `‖g‖_q`. -/
private theorem norm_bochnerDualMap_of_scalarNorming (g : Lp (StrongDual 𝕜 X) q μ)
    (hnorm : ∀ h : S → 𝕜, MemLp h q μ → (∀ᵐ s ∂μ, ‖h s‖ ≤ ‖g s‖) → ScalarNorming μ q p h) :
    ‖bochnerDualMap 𝕜 X μ p q g‖ = ‖g‖ := by
  set Λ := bochnerDualMap 𝕜 X μ p q g
  refine le_antisymm (norm_bochnerDualMap_apply_le g) ?_
  rw [Lp.norm_def, ← toReal_eNorm Λ]
  refine ENNReal.toReal_mono eNorm_ne_top ?_
  -- Test `g` against strongly measurable fields `x` of vectors of norm at most one.
  refine (Lp.aestronglyMeasurable g).eLpNorm_le_of_forall_eLpNorm_apply_le fun x hx _ hx1 ↦ ?_
  have hle : ∀ s, ‖g s (x s)‖ ≤ ‖g s‖ := fun s ↦ (g s).unit_le_opNorm _ (hx1 s)
  have hh : MemLp (fun s ↦ g s (x s)) q μ :=
    (Lp.memLp g).of_le ((continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable₂
      (Lp.aestronglyMeasurable g) hx.aestronglyMeasurable) (ae_of_all _ hle)
  refine hnorm _ hh (ae_of_all _ hle) _ fun φ hφ ↦ ?_
  -- The scalar test function `φ` pairs with `s ↦ g s (x s)` as `φ • x` pairs with `g`.
  have hφx : ∀ s, ‖φ s • x s‖ ≤ ‖φ s‖ := fun s ↦ by
    rw [norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hx1 s)
  have hm : AEStronglyMeasurable (fun s ↦ φ s • x s) μ :=
    hφ.aestronglyMeasurable.smul hx.aestronglyMeasurable
  have hf : MemLp (fun s ↦ φ s • x s) p μ := hφ.of_le hm (ae_of_all _ hφx)
  calc ‖∫ s, g s (x s) * φ s ∂μ‖ₑ = ‖Λ (hf.toLp fun s ↦ φ s • x s)‖ₑ := by
        rw [bochnerDualMap_apply]
        congr 1
        refine integral_congr_ae (hf.coeFn_toLp.mono fun s hs ↦ ?_)
        simp [hs, mul_comm]
    _ ≤ ‖Λ‖ₑ * ‖hf.toLp fun s ↦ φ s • x s‖ₑ := Λ.le_opENorm _
    _ ≤ ‖Λ‖ₑ * eLpNorm φ p μ := by rw [Lp.eNorm_toLp hf]; gcongr; exact eLpNorm_mono hm hφx

/-- **The Bochner integral pairing is an isometry for `q < ∞`.** On an arbitrary measure space, for
Hölder conjugate exponents `p` and `q` with `q < ∞`, the functional `f ↦ ∫ g s (f s) dμ` on
`Lᵖ(μ; X)` has norm `‖g‖_q` for every `g ∈ L^q(μ; X⋆)`. -/
@[simp]
theorem norm_bochnerDualMap_of_ne_top (hq : q ≠ ∞) (g : Lp (StrongDual 𝕜 X) q μ) :
    ‖bochnerDualMap 𝕜 X μ p q g‖ = ‖g‖ :=
  norm_bochnerDualMap_of_scalarNorming g fun _ hh _ _ htest ↦
    hh.eLpNorm_le_of_forall_enorm_integral_mul_le_of_ne_top hq htest

/-- **The Bochner integral pairing is an isometry.** On a σ-finite measure space, for all Hölder
conjugate exponents `p` and `q`, the functional `f ↦ ∫ g s (f s) dμ` on `Lᵖ(μ; X)` has norm
`‖g‖_q` for every `g ∈ L^q(μ; X⋆)`. -/
@[simp]
theorem norm_bochnerDualMap [SigmaFinite μ] (g : Lp (StrongDual 𝕜 X) q μ) :
    ‖bochnerDualMap 𝕜 X μ p q g‖ = ‖g‖ :=
  norm_bochnerDualMap_of_scalarNorming g fun _ hh _ _ htest ↦
    hh.eLpNorm_le_of_forall_enorm_integral_mul_le htest

/-- **The integral pairing on the support-restricted infinity space.** On an arbitrary measure
space, the functional `f ↦ ∫ g s (f s) dμ` on `L¹(μ; X)` has norm `‖g‖_∞` for every `g` in the
support-restricted space `L∞_σ(μ; X⋆) = TauCeti.linftySigma 𝕜 X⋆ μ`. For the whole native space
`L∞(μ; X⋆)` this fails when `X⋆` is nontrivial and `μ` has a measurable set `t` of infinite
measure with no measurable subset of finite positive measure: every integrable function vanishes
almost everywhere on `t`, so the class of `1_t x'` for a nonzero constant `x' ∈ X⋆` is a nonzero
element of the kernel. -/
@[simp]
theorem norm_bochnerDualMap_linftySigma (g : linftySigma 𝕜 (StrongDual 𝕜 X) μ) :
    ‖bochnerDualMap 𝕜 X μ 1 ∞ (g : Lp (StrongDual 𝕜 X) ∞ μ)‖ = ‖g‖ := by
  -- `g` vanishes almost everywhere off a measurable set on which `μ` is σ-finite.
  obtain ⟨t, ht, hvan, hσ⟩ := (mem_linftySigma_iff.1 g.property).exists_set_sigmaFinite
  rw [← Submodule.norm_coe]
  refine norm_bochnerDualMap_of_scalarNorming _ fun h hh hle _ htest ↦ ?_
  have hm := hh.aestronglyMeasurable
  refine hm.eLpNorm_top_le_of_forall_enorm_integral_mul_le_of_restrict_compl_ae_eq_zero ht ?_ htest
  filter_upwards [ae_restrict_of_ae hle, hvan] with s h1 h2
  simpa [h2] using h1

/-- **The integral pairing at `p = 1` on a semifinite measure space.** Let `μ` be semifinite, in
the sense that every measurable set of nonzero measure contains a measurable subset of finite
nonzero measure. Then the functional `f ↦ ∫ g s (f s) dμ` on `L¹(μ; X)` has norm `‖g‖_∞` for every
`g` in the whole native space `L∞(μ; X⋆)`.

Semifiniteness is what is needed here: if a measurable set `t` of infinite measure has no
measurable subset of finite positive measure, the class of `1_t x'` for a nonzero `x' ∈ X⋆` pairs
to zero with all of `L¹(μ; X)`. -/
theorem norm_bochnerDualMap_one
    (hμ : ∀ s, MeasurableSet s → μ s ≠ 0 → ∃ t ⊆ s, MeasurableSet t ∧ μ t ≠ 0 ∧ μ t < ∞)
    (g : Lp (StrongDual 𝕜 X) ∞ μ) :
    ‖bochnerDualMap 𝕜 X μ 1 ∞ g‖ = ‖g‖ :=
  norm_bochnerDualMap_of_scalarNorming g fun _ hh _ _ htest ↦
    hh.aestronglyMeasurable.eLpNorm_top_le_of_forall_enorm_integral_mul_le_of_semifinite hμ htest

/-- **The Bochner integral pairing is an isometry if `p ≠ 1` or `μ` is semifinite.** This combines
`TauCeti.norm_bochnerDualMap_of_ne_top` (for `p ≠ 1`, that is, `q < ∞`) and
`TauCeti.norm_bochnerDualMap_one`. Semifinite means that every measurable set of nonzero measure
contains a measurable subset of finite nonzero measure. -/
theorem norm_bochnerDualMap_of_ne_one_or_semifinite
    (hμ : p ≠ 1 ∨ ∀ s, MeasurableSet s → μ s ≠ 0 → ∃ t ⊆ s, MeasurableSet t ∧ μ t ≠ 0 ∧ μ t < ∞)
    (g : Lp (StrongDual 𝕜 X) q μ) : ‖bochnerDualMap 𝕜 X μ p q g‖ = ‖g‖ := by
  rcases eq_or_ne p 1 with rfl | hp
  · obtain rfl : q = ∞ := (ENNReal.HolderConjugate.eq_top_iff_eq_one q 1).2 rfl
    exact norm_bochnerDualMap_one (hμ.resolve_left (not_not.2 rfl)) g
  · exact norm_bochnerDualMap_of_ne_top ((ENNReal.HolderConjugate.ne_top_iff_ne_one q p).2 hp) g

/-- **The Bochner integral pairing is an isometry if `p ≠ 1` or `μ` is σ-finite.** This is the
special case of `TauCeti.norm_bochnerDualMap_of_ne_one_or_semifinite` for σ-finite measures. -/
theorem norm_bochnerDualMap_of_ne_one_or_sigmaFinite (hμ : p ≠ 1 ∨ SigmaFinite μ)
    (g : Lp (StrongDual 𝕜 X) q μ) : ‖bochnerDualMap 𝕜 X μ p q g‖ = ‖g‖ :=
  norm_bochnerDualMap_of_ne_one_or_semifinite (hμ.imp_right fun (_ : SigmaFinite μ) _ hs hs₀ ↦
    have ⟨t, ht, hts, ht₀, ht_top⟩ :=
      Measure.exists_subset_measure_lt_top hs (pos_iff_ne_zero.2 hs₀)
    ⟨t, hts, ht, ht₀.ne', ht_top⟩) g

/-- On an arbitrary measure space, the integral pairing is an isometry for `q < ∞`. -/
theorem isometry_bochnerDualMap_of_ne_top (hq : q ≠ ∞) :
    Isometry (bochnerDualMap 𝕜 X μ p q) :=
  AddMonoidHomClass.isometry_of_norm _ (norm_bochnerDualMap_of_ne_top hq)

/-- On a σ-finite measure space, the integral pairing is an isometry. -/
theorem isometry_bochnerDualMap [SigmaFinite μ] : Isometry (bochnerDualMap 𝕜 X μ p q) :=
  AddMonoidHomClass.isometry_of_norm _ norm_bochnerDualMap

/-- If `p ≠ 1` or `μ` is semifinite, the integral pairing is an isometry. Semifinite means that
every measurable set of nonzero measure contains a measurable subset of finite nonzero measure. -/
theorem isometry_bochnerDualMap_of_ne_one_or_semifinite
    (hμ : p ≠ 1 ∨ ∀ s, MeasurableSet s → μ s ≠ 0 → ∃ t ⊆ s, MeasurableSet t ∧ μ t ≠ 0 ∧ μ t < ∞) :
    Isometry (bochnerDualMap 𝕜 X μ p q) :=
  AddMonoidHomClass.isometry_of_norm _ (norm_bochnerDualMap_of_ne_one_or_semifinite hμ)

/-- On a semifinite measure space, the integral pairing `L∞(μ; X⋆) → (L¹(μ; X))⋆` is an
isometry. -/
theorem isometry_bochnerDualMap_one
    (hμ : ∀ s, MeasurableSet s → μ s ≠ 0 → ∃ t ⊆ s, MeasurableSet t ∧ μ t ≠ 0 ∧ μ t < ∞) :
    Isometry (bochnerDualMap 𝕜 X μ 1 ∞) :=
  AddMonoidHomClass.isometry_of_norm _ (norm_bochnerDualMap_one hμ)

/-- On an arbitrary measure space, the integral pairing `L∞(μ; X⋆) → (L¹(μ; X))⋆` restricted to
the support-restricted space `TauCeti.linftySigma 𝕜 X⋆ μ` is an isometry. -/
theorem isometry_bochnerDualMap_comp_subtypeL_linftySigma :
    Isometry ((bochnerDualMap 𝕜 X μ 1 ∞).comp (linftySigma 𝕜 (StrongDual 𝕜 X) μ).subtypeL) :=
  AddMonoidHomClass.isometry_of_norm _ fun g ↦ by
    rw [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply]
    exact norm_bochnerDualMap_linftySigma g

/-- On an arbitrary measure space, the integral pairing has closed range for `q < ∞`. -/
theorem isClosed_range_bochnerDualMap_of_ne_top (hq : q ≠ ∞) :
    IsClosed (Set.range (bochnerDualMap 𝕜 X μ p q)) :=
  (isometry_bochnerDualMap_of_ne_top hq).isClosedEmbedding.isClosed_range

/-- On a σ-finite measure space, the integral pairing has closed range. -/
theorem isClosed_range_bochnerDualMap [SigmaFinite μ] :
    IsClosed (Set.range (bochnerDualMap 𝕜 X μ p q)) :=
  isometry_bochnerDualMap.isClosedEmbedding.isClosed_range

/-- On a semifinite measure space, the integral pairing `L∞(μ; X⋆) → (L¹(μ; X))⋆` has closed
range. -/
theorem isClosed_range_bochnerDualMap_one
    (hμ : ∀ s, MeasurableSet s → μ s ≠ 0 → ∃ t ⊆ s, MeasurableSet t ∧ μ t ≠ 0 ∧ μ t < ∞) :
    IsClosed (Set.range (bochnerDualMap 𝕜 X μ 1 ∞)) :=
  (isometry_bochnerDualMap_one hμ).isClosedEmbedding.isClosed_range

/-- On an arbitrary measure space, the integral pairing `L∞(μ; X⋆) → (L¹(μ; X))⋆` restricted to
the support-restricted space `TauCeti.linftySigma 𝕜 X⋆ μ` has closed range. -/
theorem isClosed_range_bochnerDualMap_comp_subtypeL_linftySigma :
    IsClosed (Set.range
      ((bochnerDualMap 𝕜 X μ 1 ∞).comp (linftySigma 𝕜 (StrongDual 𝕜 X) μ).subtypeL)) :=
  isometry_bochnerDualMap_comp_subtypeL_linftySigma.isClosedEmbedding.isClosed_range

/-- The core of the norming theorems: if the integral pairing for `X⋆` with the exponents
exchanged is isometric at the image of `f ∈ Lᵖ(μ; X)` in `Lᵖ(μ; X⋆⋆)`, then a bound on the
pairings of `f` with the `g ∈ L^q(μ; X⋆)` bounds `‖f‖_p`. -/
private theorem norm_le_of_dual_pairing_bound_of_norm_eq (f : Lp X p μ) {C : ℝ} (hC : 0 ≤ C)
    (hnorm : ‖bochnerDualMap 𝕜 (StrongDual 𝕜 X) μ q p (ContinuousLinearMap.compLp (𝕜' := 𝕜)
        (F := StrongDual 𝕜 (StrongDual 𝕜 X)) (NormedSpace.inclusionInDoubleDual 𝕜 X) f)‖ =
      ‖ContinuousLinearMap.compLp (𝕜' := 𝕜) (F := StrongDual 𝕜 (StrongDual 𝕜 X))
        (NormedSpace.inclusionInDoubleDual 𝕜 X) f‖)
    (hbound : ∀ g : Lp (StrongDual 𝕜 X) q μ, ‖bochnerDualMap 𝕜 X μ p q g f‖ ≤ C * ‖g‖) :
    ‖f‖ ≤ C := by
  -- `inclusionInDoubleDualLi` is `inclusionInDoubleDual` bundled as a linear isometry.
  have hLi : ⇑(NormedSpace.inclusionInDoubleDualLi 𝕜 (E := X)) =
      NormedSpace.inclusionInDoubleDual 𝕜 X := rfl
  have hJ : Isometry (NormedSpace.inclusionInDoubleDual 𝕜 X) :=
    hLi ▸ (NormedSpace.inclusionInDoubleDualLi 𝕜).isometry
  rw [← ContinuousLinearMap.norm_compLp_of_isometry (𝕜' := 𝕜) (F := StrongDual 𝕜 (StrongDual 𝕜 X))
    (L := NormedSpace.inclusionInDoubleDual 𝕜 X) hJ, ← hnorm]
  exact ContinuousLinearMap.opNorm_le_bound _ hC fun g ↦ by
    simpa only [bochnerDualMap_inclusionInDoubleDual_compLp_apply] using hbound g

/-- **`L^q(μ; X⋆)` norms `Lᵖ(μ; X)` for `p < ∞`.** On an arbitrary measure space, for Hölder
conjugate exponents `p` and `q` with `p < ∞` and a constant `C ≥ 0`, if
`‖∫ g s (f s) dμ‖ ≤ C ‖g‖_q` for every `g ∈ L^q(μ; X⋆)`, then `‖f‖_p ≤ C`. -/
theorem norm_le_of_dual_pairing_bound_of_ne_top (hp : p ≠ ∞) (f : Lp X p μ) {C : ℝ}
    (hC : 0 ≤ C)
    (hbound : ∀ g : Lp (StrongDual 𝕜 X) q μ, ‖bochnerDualMap 𝕜 X μ p q g f‖ ≤ C * ‖g‖) :
    ‖f‖ ≤ C :=
  norm_le_of_dual_pairing_bound_of_norm_eq f hC (norm_bochnerDualMap_of_ne_top hp _) hbound

/-- **`L^q(μ; X⋆)` norms `Lᵖ(μ; X)`.** On a σ-finite measure space, for all Hölder conjugate
exponents `p` and `q` and a constant `C ≥ 0`, if `‖∫ g s (f s) dμ‖ ≤ C ‖g‖_q` for every
`g ∈ L^q(μ; X⋆)`, then `‖f‖_p ≤ C`. -/
theorem norm_le_of_dual_pairing_bound [SigmaFinite μ] (f : Lp X p μ) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ g : Lp (StrongDual 𝕜 X) q μ, ‖bochnerDualMap 𝕜 X μ p q g f‖ ≤ C * ‖g‖) :
    ‖f‖ ≤ C :=
  norm_le_of_dual_pairing_bound_of_norm_eq f hC (norm_bochnerDualMap _) hbound

/-- **`L^q(μ; X⋆)` norms `Lᵖ(μ; X)` on a semifinite measure space.** Let `μ` be semifinite, in
the sense that every measurable set of nonzero measure contains a measurable subset of finite
nonzero measure. For all Hölder conjugate exponents `p` and `q` and a constant `C ≥ 0`, if
`‖∫ g s (f s) dμ‖ ≤ C ‖g‖_q` for every `g ∈ L^q(μ; X⋆)`, then `‖f‖_p ≤ C`. For `p < ∞` this holds
on every measure space (`TauCeti.norm_le_of_dual_pairing_bound_of_ne_top`); semifiniteness is used
at `p = ∞`, where `L¹(μ; X⋆)` norms the whole native space `L∞(μ; X)`. -/
theorem norm_le_of_dual_pairing_bound_of_semifinite
    (hμ : ∀ s, MeasurableSet s → μ s ≠ 0 → ∃ t ⊆ s, MeasurableSet t ∧ μ t ≠ 0 ∧ μ t < ∞)
    (f : Lp X p μ) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ g : Lp (StrongDual 𝕜 X) q μ, ‖bochnerDualMap 𝕜 X μ p q g f‖ ≤ C * ‖g‖) :
    ‖f‖ ≤ C := by
  rcases eq_or_ne p ∞ with rfl | hp
  · obtain rfl : q = 1 := (ENNReal.HolderConjugate.eq_top_iff_eq_one ∞ q).1 rfl
    exact norm_le_of_dual_pairing_bound_of_norm_eq f hC (norm_bochnerDualMap_one hμ _) hbound
  · exact norm_le_of_dual_pairing_bound_of_ne_top hp f hC hbound

/-- **`L¹(μ; X⋆)` norms the support-restricted infinity space.** On an arbitrary measure space,
for `f` in `L∞_σ(μ; X) = TauCeti.linftySigma 𝕜 X μ` and a constant `C ≥ 0`, if
`‖∫ g s (f s) dμ‖ ≤ C ‖g‖₁` for every `g ∈ L¹(μ; X⋆)`, then `‖f‖_∞ ≤ C`. -/
theorem norm_le_of_dual_pairing_bound_linftySigma (f : linftySigma 𝕜 X μ) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ g : Lp (StrongDual 𝕜 X) 1 μ,
      ‖bochnerDualMap 𝕜 X μ ∞ 1 g (f : Lp X ∞ μ)‖ ≤ C * ‖g‖) :
    ‖f‖ ≤ C := by
  rw [← Submodule.norm_coe]
  exact norm_le_of_dual_pairing_bound_of_norm_eq _ hC
    ((norm_bochnerDualMap_linftySigma
      ⟨_, ContinuousLinearMap.compLp_mem_linftySigma _ f.property⟩).trans
        (Submodule.norm_coe _).symm) hbound

/-- **The support-restricted infinity space norms `L¹(μ; X)`.** On an arbitrary measure space,
for `f ∈ L¹(μ; X)` and a constant `C ≥ 0`, if `‖∫ g s (f s) dμ‖ ≤ C ‖g‖_∞` for every `g` in
`L∞_σ(μ; X⋆) = TauCeti.linftySigma 𝕜 X⋆ μ`, then `‖f‖₁ ≤ C`. -/
theorem norm_le_of_linftySigma_pairing_bound (f : Lp X 1 μ) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ g : linftySigma 𝕜 (StrongDual 𝕜 X) μ,
      ‖bochnerDualMap 𝕜 X μ 1 ∞ (g : Lp (StrongDual 𝕜 X) ∞ μ) f‖ ≤ C * ‖g‖) :
    ‖f‖ ≤ C := by
  -- `f` vanishes almost everywhere off a measurable set `t` on which `μ` is σ-finite, so a test
  -- function `g ∈ L∞(μ; X⋆)` pairs with `f` as its restriction `1_t g ∈ L∞_σ(μ; X⋆)` does.
  obtain ⟨t, ht, hvan, hσ⟩ :=
    ((Lp.memLp f).aefinStronglyMeasurable ENNReal.one_ne_top).exists_set_sigmaFinite
  refine norm_le_of_dual_pairing_bound_of_ne_top (𝕜 := 𝕜) (q := ∞) ENNReal.one_ne_top f hC
    fun g ↦ ?_
  -- The cut-down `1_t g` lies in `L∞_σ(μ; X⋆)` and pairs with `f` as `g` does.
  have hmem : Lp.indicatorMultiplication 𝕜 ∞ ht g ∈ linftySigma 𝕜 (StrongDual 𝕜 X) μ := by
    rw [mem_linftySigma_iff_of_ae_eq (Lp.indicatorMultiplication_ae ht g),
      aefinStronglyMeasurable_iff_aestronglyMeasurable_and_exists_set_sigmaFinite]
    exact ⟨(Lp.aestronglyMeasurable g).indicator ht, t, ht,
      ae_restrict_of_forall_mem ht.compl fun s hs ↦ Set.indicator_of_notMem hs _, hσ⟩
  set gₜ : linftySigma 𝕜 (StrongDual 𝕜 X) μ := ⟨_, hmem⟩
  have hpair : bochnerDualMap 𝕜 X μ 1 ∞ g f =
      bochnerDualMap 𝕜 X μ 1 ∞ (gₜ : Lp (StrongDual 𝕜 X) ∞ μ) f := by
    rw [Submodule.coe_mk, bochnerDualMap_apply,
      bochnerDualMap_apply_of_ae_eq (Lp.indicatorMultiplication_ae ht g) .rfl]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_iff' ht.compl |>.1 hvan] with s hfs
    by_cases hst : s ∈ t
    · simp [hst]
    · simp [hst, hfs hst]
  calc ‖bochnerDualMap 𝕜 X μ 1 ∞ g f‖ = ‖bochnerDualMap 𝕜 X μ 1 ∞ (gₜ : Lp _ ∞ μ) f‖ := by
        rw [hpair]
    _ ≤ C * ‖gₜ‖ := hbound gₜ
    _ ≤ C * ‖g‖ := by
        rw [← Submodule.norm_coe, Submodule.coe_mk]
        exact mul_le_mul_of_nonneg_left (Lp.norm_indicatorMultiplication_apply_le ht g) hC

/-- On an arbitrary measure space, the support-restricted space `TauCeti.linftySigma 𝕜 X⋆ μ`
separates the points of `L¹(μ; X)`: the flip of the restricted integral pairing, from `L¹(μ; X)`
to the dual of the support-restricted space, is injective. -/
theorem injective_flip_bochnerDualMap_comp_subtypeL_linftySigma :
    Function.Injective
      ((bochnerDualMap 𝕜 X μ 1 ∞).comp (linftySigma 𝕜 (StrongDual 𝕜 X) μ).subtypeL).flip := by
  refine (injective_iff_map_eq_zero _).2 fun f hf ↦ norm_le_zero_iff.mp ?_
  refine norm_le_of_linftySigma_pairing_bound (𝕜 := 𝕜) f le_rfl fun g ↦ ?_
  have hz : bochnerDualMap 𝕜 X μ 1 ∞ (g : Lp (StrongDual 𝕜 X) ∞ μ) f = 0 := by
    simpa only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply,
      Submodule.subtypeL_apply, zero_apply] using DFunLike.congr_fun hf g
  rw [hz, norm_zero, zero_mul]

end Norm

end TauCeti

namespace MeasureTheory

variable {𝕜 S X : Type*} [RCLike 𝕜] [MeasurableSpace S] {μ : Measure S}
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] {p q : ℝ≥0∞}

/-- **Simple functions with values in `X` norm `L^q(μ; X⋆)`.** On a σ-finite measure space, let
`p` and `q` be Hölder conjugate. If an almost everywhere strongly measurable `h : S → X⋆`
satisfies `‖∫ h s (g s) dμ‖ ≤ C ‖g‖_p` for every integrable simple function `g : S → X`, then
`‖h‖_q ≤ C`. The function `h` is not assumed to lie in `L^q`. -/
theorem AEStronglyMeasurable.eLpNorm_le_of_forall_enorm_integral_apply_simpleFunc_le
    [SigmaFinite μ] [q.HolderConjugate p] {h : S → StrongDual 𝕜 X}
    (hh : AEStronglyMeasurable h μ) {C : ℝ≥0∞}
    (hC : ∀ g : SimpleFunc S X, Integrable g μ → ‖∫ s, h s (g s) ∂μ‖ₑ ≤ C * eLpNorm g p μ) :
    eLpNorm h q μ ≤ C := by
  set ι := NormedSpace.inclusionInDoubleDual 𝕜 X
  have hι (x : X) : ‖ι x‖ = ‖x‖ := (NormedSpace.inclusionInDoubleDualLi 𝕜).norm_map x
  -- The image of `X` in its bidual norms `X⋆`, so the `X⋆⋆`-valued test functions of
  -- `AEStronglyMeasurable.eLpNorm_le_of_forall_enorm_integral_apply_le` may be taken in it.
  refine hh.eLpNorm_le_of_forall_enorm_integral_apply_le (Y := LinearMap.range ι.toLinearMap)
    (fun φ r hr ↦ ?_) (q' := p) fun G hGY hG ↦ ?_
  · obtain ⟨x, hx, hrx⟩ := φ.exists_lt_apply_of_lt_opNorm hr
    exact ⟨ι x, ⟨x, rfl⟩, (hι x).trans_le hx.le, by simpa [ι] using hrx⟩
  -- Such a test function is the image of the `X`-valued simple function `g`.
  set g : SimpleFunc S X := G.map (Function.invFun ι)
  have hg (s : S) : ι (g s) = G s := Function.invFun_eq (LinearMap.mem_range.1 (hGY s))
  have hnorm (s : S) : ‖g s‖ = ‖G s‖ := by rw [← hg, hι]
  calc ‖∫ s, G s (h s) ∂μ‖ₑ = ‖∫ s, h s (g s) ∂μ‖ₑ := by
        congr 1
        refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
        simp only [← hg s, ι, NormedSpace.dual_def]
    _ ≤ C * eLpNorm g p μ :=
        hC g (hG.norm.mono' g.aestronglyMeasurable (ae_of_all _ fun s ↦ (hnorm s).le))
    _ = C * eLpNorm G p μ := by
        rw [eLpNorm_congr_norm_ae g.aestronglyMeasurable G.aestronglyMeasurable
          (ae_of_all _ hnorm)]

end MeasureTheory
