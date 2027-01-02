/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Measure.Haar.Quotient
public import TauCeti.MeasureTheory.Measure.Haar.Basic
public import TauCeti.Topology.Algebra.Group.Quotient.Periodic
public import TauCeti.Topology.Algebra.InfiniteSum.Automorphize
-- Proof-only: uniqueness of Haar measures on a compact group.
import Mathlib.MeasureTheory.Group.Integral
import TauCeti.MeasureTheory.Measure.Haar.Unique
-- Proof-only: fundamental domains have finite measure when the quotient is compact.
import TauCeti.MeasureTheory.Group.FundamentalDomain.Compact
-- Proof-only: continuity of parametric integrals over a compact space.
import TauCeti.MeasureTheory.Integral.ContinuousMap
-- Proof-only: a group with a finite Haar measure is compact.
import TauCeti.MeasureTheory.Group.Measure
import TauCeti.Topology.Algebra.Group.Quotient.Basic

/-!
# Weil's formula

Let `μ` be a right-invariant measure on a group `G`, let the right action of a countable
subgroup `Γ` on `G` have a fundamental domain, and let `ν` be the quotient measure on `G ⧸ Γ`.
**Weil's formula** unfolds an integral over `G` into an integral over `G ⧸ Γ` of the sum over
each coset: `∫ f dμ = ∫_{G ⧸ Γ} ∑_{γ ∈ Γ} f (g γ) dν(g Γ)`.

Mathlib proves this for integrable functions with values in a normed space
(`QuotientGroup.integral_eq_integral_automorphize`). This file gives the companion statement
for nonnegative measurable functions with values in `ℝ≥0∞`, which needs no integrability
hypothesis.

It then normalises the formula when `G ⧸ Γ` is a compact group. Let `Γ` be a countable normal
subgroup of a locally compact group `G`, let `μ` be left invariant, invariant under right
multiplication by `Γ` and finite on compact sets, and let `𝓕` be a fundamental domain for the
right action of `Γ`. The image of `μ` restricted to `𝓕` is left invariant on `G ⧸ Γ`, and when
`G ⧸ Γ` carries a Haar probability measure `ν` it is `μ 𝓕 • ν`. So, for `μ` also right invariant,
the mean over `G ⧸ Γ` of the sum of an integrable function `f` over the cosets is
`(μ 𝓕)⁻¹ ∫ f dμ`. For an abelian group `G` this is the formula for the mean of the periodic
function `x ↦ ∑_{γ ∈ Γ} f (x + γ)`, which turns Fourier coefficients of periodisations on `G ⧸ Γ`
into integrals over `G`.

Finally, for a normal subgroup `H` of a topological group `G` with compact quotient, the mean of
a function on `G` over `G ⧸ H` is defined with the Haar probability measure of `G ⧸ H`, at chosen
coset representatives; for a function invariant under `H` it is the mean of the induced function.

## Main definitions

* `Subgroup.quotientMean`: the mean of a function on `G` over a compact quotient `G ⧸ H`, with
  additive version `AddSubgroup.quotientMean`.

## Main results

* `MeasureTheory.IsFundamentalDomain.isHaarMeasure_quotientMeasure`: for a Haar measure `μ` the
  image of `μ` restricted to `𝓕` is a Haar measure on `G ⧸ Γ`, also when `G ⧸ Γ` is not compact.
* `MulAction.lintegral_eq_lintegral_automorphize`: Weil's formula for nonnegative measurable
  functions, for an invariant measure under a countable group action with a fundamental domain.
* `QuotientGroup.lintegral_eq_lintegral_automorphize`: Weil's formula for nonnegative measurable
  functions on a group and its quotient `G ⧸ Γ`.
* `MeasureTheory.IsFundamentalDomain.isMulLeftInvariant_quotientMeasure`: for a normal subgroup
  and a left invariant measure invariant under right multiplication by `Γ`, the quotient measure
  of a fundamental domain is left invariant.
* `MeasureTheory.IsFundamentalDomain.quotientMeasure_eq_smul`: it is `μ 𝓕` times any Haar
  probability measure on `G ⧸ Γ`.
* `MeasureTheory.IsFundamentalDomain.integral_eq_measureReal_smul_integral_automorphize`:
  `∫ f dμ = μ 𝓕 • ∫_{G ⧸ Γ} ∑_{γ ∈ Γ} f (g γ) dν`.
* `MeasureTheory.IsFundamentalDomain.integral_eq_inv_measureReal_smul_integral_of_hasSum`: the
  mean of `Φ (g Γ) = ∑_{γ ∈ Γ} f (g γ)` over `G ⧸ Γ` is `(μ 𝓕)⁻¹ • ∫ f dμ`.

Each of the last four has an additive version (`IsAddFundamentalDomain.addQuotientMeasure_eq_smul`
and so on).

* `Subgroup.quotientMean_eq_integral_out`: the mean over `G ⧸ H` is the integral at the coset
  representatives against any Haar probability measure of `G ⧸ H`.
* `Subgroup.quotientMean_eq_integral_lift`: for a function invariant under `H` it is the integral
  of the induced function; `Subgroup.quotientMean_comp_mk` is the case of a function `F ∘ mk`.
* `Subgroup.quotientMean_smul`, `Subgroup.quotientMean_const_mul`, `Subgroup.quotientMean_neg`,
  and, for functions integrable at the coset representatives, `Subgroup.quotientMean_add` and
  `Subgroup.quotientMean_sub`: linearity; `Subgroup.quotientMean_add_of_continuous` and
  `Subgroup.quotientMean_sub_of_continuous` for continuous invariant functions.
* `Subgroup.quotientMean_eq_setAverage`: for a continuous function invariant under a countable
  subgroup `H`, the mean over `G ⧸ H` is the average over any fundamental domain for right
  multiplication by `H`.
* `Subgroup.norm_quotientMean_le`: a mean of a function bounded in norm by `C` is bounded by `C`.
* `Subgroup.quotientMean_comp_mul_left`: for `F` invariant under `H`, the mean of `x ↦ F (a x)` is
  the mean of `F`; `Subgroup.quotientMean_comp_mul_right` is the same for `x ↦ F (x a)`.
* `Subgroup.quotientMean_comp_monoidHom`: for a continuous homomorphism `φ` that maps `H`
  into `H'` and is onto `G' ⧸ H'`, and `F` continuous and right-invariant under `H'`, the mean over
  `G ⧸ H` of `x ↦ F (φ x)` is the mean of `F` over `G' ⧸ H'`.
* `Subgroup.continuous_quotientMean`: for `F` continuous on `X × G` and invariant under `H` in its
  second variable, `x ↦ mean of F x` is continuous.
* `Subgroup.quotientMean_of_not_completeSpace`: the mean is `0` in a space that is not complete.
* `Subgroup.hasSum_quotientMean`: means of continuous invariant functions dominated by a summable
  family can be taken term by term.
* `Subgroup.quotientMean_integral`: the mean of the integral of a continuous invariant function
  dominated by an integrable function of the integration variable is the integral of its means
  (Fubini).

## Provenance

The mean over a compact quotient is adapted from `New.quotMean_tsum_eq_integral` and
`New.average_quotMeasure_eq_quotMean` (file `src/Lib/Adelic/QuotientMeasure/Basic.lean`) in
grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC). There
the group is abelian and the quotient integral is taken against a cutoff weight; here `Γ` is a
normal subgroup with a fundamental domain, and the proofs, through Mathlib's unfolding
`QuotientGroup.integral_eq_integral_automorphize` and uniqueness of Haar measure on the compact
group `G ⧸ Γ`, are new. `AddSubgroup.quotientMean` is `New.quotMean` of the same file.
Translation invariance and continuity in a parameter follow `New.quotMean_translate` in
`src/Lib/Adelic/QuotientMeasure/Basic.lean` and the private `continuous_quotMean` in
`src/Lib/SiegelWeil/SingularForms/CentreCoefficients.lean`, both of
leanprover-community/riemann-hypothesis at revision `bc0e48a9c6` (Apache 2.0), which descends
from grh-lean. The mean along a surjective homomorphism is `New.quotMean_comp` of
`src/Lib/Adelic/QuotientMeasure/Basic.lean`, for abelian groups. The term-by-term mean follows the
dominated-convergence step of
`New.Exchange.hasSum_constTermAt`, and the exchange of a mean with an integral
(`Subgroup.quotientMean_integral`) the Fubini step of
`New.Exchange.integral_thetaIntegral_lineRadical`, both in
`src/Lib/SiegelWeil/Tower/ConstantTerm.lean` of the same repository and revision.

## References

* N. Bourbaki, *Intégration*, chapitre VII, §2, Hermann, 1963.
* A. Deitmar, S. Echterhoff, *Principles of Harmonic Analysis*, 2nd ed., Springer, 2014, §1.5.
-/

public section

open MeasureTheory

open scoped ENNReal

/-- **Weil's formula** for nonnegative measurable functions on a space with a group action. Let `μ`
be a measure on `α` invariant under a countable group `G` whose action has a fundamental domain,
and let `ν` be the quotient measure on the orbit space. Then the integral of `f` over `α` is the
integral over the orbit space of the sum of `f` over each orbit, `MulAction.automorphize f`. -/
@[to_additive /-- **Weil's formula** for nonnegative measurable functions on a space with an
additive group action. Let `μ` be a measure on `α` invariant under a countable additive group `G`
whose action has a fundamental domain, and let `ν` be the quotient measure on the orbit space.
Then the integral of `f` over `α` is the integral over the orbit space of the sum of `f` over each
orbit, `AddAction.automorphize f`. -/]
theorem MulAction.lintegral_eq_lintegral_automorphize {G α : Type*} [Group G] [MulAction G α]
    [MeasurableSpace α] [Countable G] [MeasurableConstSMul G α] {μ : Measure α}
    [SMulInvariantMeasure G α μ] [HasFundamentalDomain G α μ]
    (ν : Measure (Quotient (orbitRel G α))) [QuotientMeasureEqMeasurePreimage μ ν]
    {f : α → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ a, f a ∂μ = ∫⁻ x, automorphize f x ∂ν := by
  obtain ⟨s, hs⟩ := ‹HasFundamentalDomain G α μ›.ExistsIsFundamentalDomain
  have hmeas : Measurable (automorphize f : Quotient (orbitRel G α) → ℝ≥0∞) := by
    refine measurable_from_quotient.mpr ?_
    simp only [Function.comp_def, Quotient.mk''_eq_mk, automorphize_mk]
    exact Measurable.tsum fun g ↦ hf.comp (measurable_const_smul g)
  rw [← (hs.measurePreserving_quotient_mk ν).lintegral_comp hmeas, hs.lintegral_eq_tsum'' f]
  simp only [automorphize_mk]
  exact (lintegral_tsum fun g ↦ (hf.comp (measurable_const_smul g)).aemeasurable).symm

/-- **Weil's formula** for nonnegative measurable functions. Let `μ` be a right-invariant measure
on `G`, let the right action of a countable subgroup `Γ` on `G` have a fundamental domain, and let
`ν` be the quotient measure on `G ⧸ Γ`. Then `∫ f dμ = ∫_{G ⧸ Γ} ∑_{γ ∈ Γ} f (g γ) dν(g Γ)`; the
inner sum is `QuotientGroup.automorphize f`, which is constant on each left coset `g Γ`. This is
the nonnegative companion of Mathlib's `QuotientGroup.integral_eq_integral_automorphize`. -/
@[to_additive /-- **Weil's formula** for nonnegative measurable functions on an additive group.
Let `μ` be a right-invariant measure on `G`, let the action of a countable subgroup `Γ` on `G` by
right addition have a fundamental domain, and let `ν` be the quotient measure on `G ⧸ Γ`. Then the
integral of `f` over `G` is the integral over `G ⧸ Γ` of `QuotientAddGroup.automorphize f`. This
is the nonnegative companion of Mathlib's `QuotientAddGroup.integral_eq_integral_automorphize`. -/]
theorem QuotientGroup.lintegral_eq_lintegral_automorphize {G : Type*} [Group G]
    [MeasurableSpace G] [MeasurableConstSMul Gᵐᵒᵖ G] {Γ : Subgroup G} [Countable Γ]
    {μ : Measure G} [μ.IsMulRightInvariant] [HasFundamentalDomain Γ.op G μ]
    (ν : Measure (G ⧸ Γ)) [QuotientMeasureEqMeasurePreimage μ ν] {f : G → ℝ≥0∞}
    (hf : Measurable f) : ∫⁻ g, f g ∂μ = ∫⁻ x, automorphize f x ∂ν := by
  -- `QuotientGroup.automorphize` is by definition `MulAction.automorphize` for the right action
  -- of `Γ.op`, and `G ⧸ Γ` is by definition the orbit quotient of that action.
  exact MulAction.lintegral_eq_lintegral_automorphize (G := Γ.op) ν hf

/-! ### The mean over a compact quotient -/

section CompactQuotient

open Set MeasureTheory.Measure

open scoped Pointwise

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G]
  [BorelSpace G] {Γ : Subgroup G} [Γ.Normal] [Countable Γ] [MeasurableSpace (G ⧸ Γ)]
  [BorelSpace (G ⧸ Γ)] {μ : Measure G} [μ.IsMulLeftInvariant] {𝓕 : Set G}

namespace MeasureTheory.IsFundamentalDomain

/-- Let `Γ` be a countable normal subgroup of `G`, let `μ` be a left invariant measure that is
invariant under right multiplication by `Γ`, and let `𝓕` be a fundamental domain for the right
action of `Γ`. The image of `μ` restricted to `𝓕` under the projection `G → G ⧸ Γ` is a left
invariant measure on the group `G ⧸ Γ`. -/
@[to_additive /-- Let `Γ` be a countable normal subgroup of `G`, let `μ` be a left invariant
measure that is invariant under right addition of `Γ`, and let `𝓕` be a fundamental domain for the
action of `Γ` by right addition. The image of `μ` restricted to `𝓕` under the projection
`G → G ⧸ Γ` is a left invariant measure on the additive group `G ⧸ Γ`. -/]
theorem isMulLeftInvariant_quotientMeasure [SMulInvariantMeasure Γ.op G μ]
    (h𝓕 : IsFundamentalDomain Γ.op 𝓕 μ) :
    ((μ.restrict 𝓕).map (QuotientGroup.mk : G → G ⧸ Γ)).IsMulLeftInvariant := by
  have hmk : Measurable (QuotientGroup.mk : G → G ⧸ Γ) := continuous_quotient_mk'.measurable
  refine ⟨QuotientGroup.mk_surjective.forall.2 fun g ↦ ?_⟩
  ext U hU
  set A := (QuotientGroup.mk : G → G ⧸ Γ) ⁻¹' U
  -- the preimage of `U` is invariant under right multiplication by `Γ`
  have hA : ∀ γ : Γ.op, (fun x ↦ γ • x) ⁻¹' A = A := fun γ ↦ by
    ext x
    simp [A, Subgroup.smul_def, MulOpposite.smul_eq_mul_unop,
      QuotientGroup.mk_mul_of_mem x (Subgroup.mem_op.1 γ.property)]
  -- left multiplication by `g` moves `𝓕` to another fundamental domain `g • 𝓕`
  have hpre : (QuotientGroup.mk : G → G ⧸ Γ) ⁻¹' ((↑g * ·) ⁻¹' U) ∩ 𝓕 =
      (g * ·) ⁻¹' (A ∩ g • 𝓕) := by
    ext x
    simp [A, mem_smul_set_iff_inv_smul_mem]
  have hU' : MeasurableSet (((g : G ⧸ Γ) * ·) ⁻¹' U) := measurable_const_mul _ hU
  have hleft : ((μ.restrict 𝓕).map QuotientGroup.mk).map ((g : G ⧸ Γ) * ·) U =
      μ ((QuotientGroup.mk : G → G ⧸ Γ) ⁻¹' (((g : G ⧸ Γ) * ·) ⁻¹' U) ∩ 𝓕) := by
    rw [map_apply (measurable_const_mul _) hU, map_apply hmk hU', restrict_apply (hmk hU')]
  have hright : (μ.restrict 𝓕).map QuotientGroup.mk U = μ (A ∩ 𝓕) := by
    rw [map_apply hmk hU, restrict_apply (hmk hU)]
  rw [hleft, hright, hpre, measure_preimage_mul]
  exact (h𝓕.smul_of_comm g).measure_set_eq h𝓕 (hmk hU) hA

variable [LocallyCompactSpace G]

omit [μ.IsMulLeftInvariant] in
/-- **The quotient measure of a Haar measure is a Haar measure.** Let `Γ` be a countable normal
subgroup of a locally compact group `G`, let `μ` be a Haar measure on `G` that is invariant under
right multiplication by `Γ`, and let `𝓕` be a fundamental domain for the right action of `Γ`. The
image of `μ` restricted to `𝓕` under the projection is a Haar measure on `G ⧸ Γ`; no finiteness of
`μ 𝓕` is needed. -/
@[to_additive /-- **The quotient measure of an additive Haar measure is an additive Haar measure.**
Let `Γ` be a countable normal subgroup of a locally compact additive group `G`, let `μ` be an
additive Haar measure on `G` that is invariant under right addition of `Γ`, and let `𝓕` be a
fundamental domain for the action of `Γ` by right addition. The image of `μ` restricted to `𝓕`
under the projection is an additive Haar measure on `G ⧸ Γ`; no finiteness of `μ 𝓕` is needed. -/]
theorem isHaarMeasure_quotientMeasure [μ.IsHaarMeasure] [SMulInvariantMeasure Γ.op G μ]
    (h𝓕 : IsFundamentalDomain Γ.op 𝓕 μ) :
    ((μ.restrict 𝓕).map (QuotientGroup.mk : G → G ⧸ Γ)).IsHaarMeasure := by
  have hmk : Measurable (QuotientGroup.mk : G → G ⧸ Γ) := continuous_quotient_mk'.measurable
  have := h𝓕.isMulLeftInvariant_quotientMeasure
  set ν := (μ.restrict 𝓕).map (QuotientGroup.mk : G → G ⧸ Γ)
  have hν {V : Set (G ⧸ Γ)} (hV : IsOpen V) : ν V = μ (QuotientGroup.mk ⁻¹' V ∩ 𝓕) := by
    rw [map_apply hmk hV.measurableSet, restrict_apply (hmk hV.measurableSet)]
  -- the image of a relatively compact open neighbourhood `U` of `1` has measure at most `μ U`
  obtain ⟨K, hK, hK1⟩ := exists_compact_mem_nhds (1 : G)
  have hUo : IsOpen ((QuotientGroup.mk : G → G ⧸ Γ) '' interior K) :=
    QuotientGroup.isOpenMap_coe _ isOpen_interior
  have hU : ν (QuotientGroup.mk '' interior K) < ⊤ := calc
    ν (QuotientGroup.mk '' interior K) ≤ ∑' γ : Γ.op, μ (γ • interior K ∩ 𝓕) := by
      rw [hν hUo]
      refine (measure_mono fun x hx ↦ ?_).trans (measure_iUnion_le _)
      obtain ⟨⟨y, hy, hyx⟩, hx𝓕⟩ := hx
      refine mem_iUnion.2 ⟨⟨.op (y⁻¹ * x), Subgroup.mem_op.2 (QuotientGroup.eq.1 hyx)⟩,
        mem_smul_set.2 ⟨y, hy, ?_⟩, hx𝓕⟩
      rw [Subgroup.smul_def, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op,
        mul_inv_cancel_left]
    _ = μ (interior K) := (h𝓕.measure_eq_tsum _).symm
    _ < ⊤ := (measure_mono interior_subset).trans_lt hK.measure_lt_top
  obtain ⟨L, hL1, hLU, hL⟩ := local_compact_nhds (hUo.mem_nhds
    (mem_image_of_mem _ (mem_interior_iff_mem_nhds.2 hK1)))
  have hL' : (interior L).Nonempty := ⟨_, mem_interior_iff_mem_nhds.2 hL1⟩
  refine isHaarMeasure_of_isCompact_nonempty_interior ν L hL hL' (fun h ↦ ?_)
    ((measure_mono hLU).trans_lt hU).ne
  -- a nonempty open subset of `G ⧸ Γ` is not null, since its preimage is `Γ`-invariant
  have h0 := measure_mono_null interior_subset h
  rw [hν isOpen_interior] at h0
  refine ((isOpen_interior.preimage QuotientGroup.continuous_mk).measure_ne_zero μ
    (hL'.preimage QuotientGroup.mk_surjective)) (h𝓕.measure_zero_of_invariant _ (fun γ ↦ ?_) h0)
  simpa only [QuotientGroup.coe_mk'] using QuotientGroup.sound Γ (interior L) γ

variable [IsFiniteMeasureOnCompacts μ]

/-- Let `Γ` be a countable normal subgroup of a locally compact group `G`, let `μ` be a left
invariant measure on `G`, finite on compact sets and invariant under right multiplication by `Γ`,
and let `𝓕` be a fundamental domain for the right action of `Γ`. If `ν` is a Haar probability
measure on `G ⧸ Γ`, then the image of `μ` restricted to `𝓕` under the projection is `μ 𝓕 • ν`. -/
@[to_additive addQuotientMeasure_eq_smul /-- Let `Γ` be a countable normal subgroup of a locally
compact additive group `G`, let `μ` be a left invariant measure on `G`, finite on compact sets and
invariant under right addition of `Γ`, and let `𝓕` be a fundamental domain for the action of `Γ`
by right addition. If `ν` is an additive Haar probability measure on `G ⧸ Γ`, then the image of
`μ` restricted to `𝓕` under the projection is `μ 𝓕 • ν`. -/]
theorem quotientMeasure_eq_smul [SMulInvariantMeasure Γ.op G μ]
    (h𝓕 : IsFundamentalDomain Γ.op 𝓕 μ) (ν : Measure (G ⧸ Γ)) [ν.IsHaarMeasure]
    [IsProbabilityMeasure ν] :
    (μ.restrict 𝓕).map (QuotientGroup.mk : G → G ⧸ Γ) = μ 𝓕 • ν := by
  have hmk : Measurable (QuotientGroup.mk : G → G ⧸ Γ) := continuous_quotient_mk'.measurable
  have : CompactSpace (G ⧸ Γ) := ν.compactSpace_of_isMulLeftInvariant_of_isFiniteMeasure
  have : IsFiniteMeasure (μ.restrict 𝓕) :=
    isFiniteMeasure_restrict.mpr h𝓕.measure_lt_top_of_compactSpace_quotientGroup.ne
  have := h𝓕.isMulLeftInvariant_quotientMeasure
  have h := isMulInvariant_eq_smul_of_compactSpace ((μ.restrict 𝓕).map QuotientGroup.mk) ν
  have huniv := congrArg (fun m : Measure (G ⧸ Γ) ↦ m univ) h
  rw [map_apply hmk MeasurableSet.univ, preimage_univ, restrict_apply_univ] at huniv
  rw [h, huniv]
  simp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Weil's formula over a compact quotient.** Let `μ` be a left and right invariant measure on
a locally compact group `G`, finite on compact sets, let `Γ` be a countable normal subgroup and
`𝓕` a fundamental domain for the right action of `Γ`, and let `ν` be a Haar probability measure on
`G ⧸ Γ`. For integrable `f`, `∫ f dμ = μ 𝓕 • ∫_{G ⧸ Γ} ∑_{γ ∈ Γ} f (g γ) dν(g Γ)`. -/
@[to_additive integral_eq_measureReal_smul_integral_automorphize /-- **Weil's formula over a
compact quotient.** Let `μ` be a left and right invariant measure on a locally compact additive
group `G`, finite on compact sets, let `Γ` be a countable normal subgroup and `𝓕` a fundamental
domain for the action of `Γ` by right addition, and let `ν` be an additive Haar probability measure
on `G ⧸ Γ`. For integrable `f`, the integral of `f` is `μ 𝓕` times the integral of
`QuotientAddGroup.automorphize f` against `ν`. -/]
theorem integral_eq_measureReal_smul_integral_automorphize [μ.IsMulRightInvariant]
    (h𝓕 : IsFundamentalDomain Γ.op 𝓕 μ) (ν : Measure (G ⧸ Γ)) [ν.IsHaarMeasure]
    [IsProbabilityMeasure ν] {f : G → E} (hf : Integrable f μ)
    (hf' : AEStronglyMeasurable (QuotientGroup.automorphize f) ν) :
    ∫ x, f x ∂μ = μ.real 𝓕 • ∫ q, QuotientGroup.automorphize f q ∂ν := by
  have hν := h𝓕.quotientMeasure_eq_smul ν
  rw [QuotientGroup.integral_eq_integral_automorphize h𝓕 hf (hν ▸ hf'.smul_measure _), hν,
    integral_smul_measure, measureReal_def]

/-- **The mean of a periodic function over a compact quotient.** Let `μ` be a nonzero left and
right invariant measure on a locally compact group `G`, finite on compact sets, let `Γ` be a
countable normal subgroup and `𝓕` a fundamental domain for the right action of `Γ`, and let `ν`
be the Haar probability measure on `G ⧸ Γ`. If `f` is integrable and `Φ` is an a.e. strongly
measurable function on `G ⧸ Γ` with `Φ (g Γ) = ∑_{γ ∈ Γ} f (g γ)` for every `g`, then the mean of
`Φ` is `(μ 𝓕)⁻¹ • ∫ f dμ`. -/
@[to_additive integral_eq_inv_measureReal_smul_integral_of_hasSum /-- **The mean of a periodic
function over a compact quotient.** Let `μ` be a nonzero left and right invariant measure on a
locally compact additive group `G`, finite on compact sets, let `Γ` be a countable normal subgroup
and `𝓕` a fundamental domain for the action of `Γ` by right addition, and let `ν` be the additive
Haar probability measure on `G ⧸ Γ`. If `f` is integrable and `Φ` is an a.e. strongly measurable
function on `G ⧸ Γ` with `Φ (g + Γ) = ∑_{γ ∈ Γ} f (g + γ)` for every `g`, then the mean of `Φ`
is `(μ 𝓕)⁻¹ • ∫ f dμ`. -/]
theorem integral_eq_inv_measureReal_smul_integral_of_hasSum [μ.IsMulRightInvariant]
    (h𝓕 : IsFundamentalDomain Γ.op 𝓕 μ) (hμ : μ ≠ 0) (ν : Measure (G ⧸ Γ)) [ν.IsHaarMeasure]
    [IsProbabilityMeasure ν] {f : G → E} (hf : Integrable f μ) {Φ : G ⧸ Γ → E}
    (hΦ : AEStronglyMeasurable Φ ν) (hsum : ∀ g : G, HasSum (fun γ : Γ ↦ f (g * γ)) (Φ g)) :
    ∫ q, Φ q ∂ν = (μ.real 𝓕)⁻¹ • ∫ x, f x ∂μ := by
  -- `Φ` is the automorphization of `f`
  have hΦf : QuotientGroup.automorphize f = Φ := funext <| QuotientGroup.mk_surjective.forall.2
    fun g ↦ by
      -- `Subgroup.equivOp Γ` sends `γ : Γ` to `op γ : Γ.op`, which acts on `g` as `g * γ`
      have h : HasSum (fun γ : Γ.op ↦ f (γ • g)) (Φ g) :=
        (Subgroup.equivOp Γ).symm.hasSum_iff.mpr (hsum g)
      rw [QuotientGroup.automorphize_mk, h.tsum_eq]
  have : CompactSpace (G ⧸ Γ) := ν.compactSpace_of_isMulLeftInvariant_of_isFiniteMeasure
  have h𝓕₀ : μ.real 𝓕 ≠ 0 := ENNReal.toReal_ne_zero.mpr
    ⟨h𝓕.measure_ne_zero hμ, h𝓕.measure_lt_top_of_compactSpace_quotientGroup.ne⟩
  rw [h𝓕.integral_eq_measureReal_smul_integral_automorphize ν hf (hΦf ▸ hΦ), hΦf,
    inv_smul_smul₀ h𝓕₀]

end MeasureTheory.IsFundamentalDomain

end CompactQuotient

/-! ### The mean over a compact quotient -/

namespace Subgroup

open MeasureTheory.Measure TopologicalSpace

variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (H : Subgroup G) [H.Normal] [CompactSpace (G ⧸ H)] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The **mean over the compact quotient** `G ⧸ H` of a function `F` on `G`: the integral of `F`
at chosen coset representatives against the Haar probability measure of `G ⧸ H`, for its Borel
sets. For `F` invariant under `H` it is the mean of the induced function on `G ⧸ H`
(`Subgroup.quotientMean_eq_integral_lift`), so it does not depend on the representatives. -/
@[to_additive /-- The **mean over the compact quotient** `G ⧸ H` of a function `F` on `G`: the
integral of `F` at chosen coset representatives against the Haar probability measure of `G ⧸ H`,
for its Borel sets. For `F` invariant under `H` it is the mean of the induced function on `G ⧸ H`
(`AddSubgroup.quotientMean_eq_integral_lift`), so it does not depend on the representatives. -/]
noncomputable def quotientMean (F : G → E) : E :=
  letI : MeasurableSpace (G ⧸ H) := borel _
  haveI : BorelSpace (G ⧸ H) := ⟨rfl⟩
  ∫ q : G ⧸ H, F q.out ∂haarMeasure ⊤

/-- The definition of the mean over `G ⧸ H`. -/
@[to_additive /-- The definition of the mean over `G ⧸ H`. -/]
theorem quotientMean_def (F : G → E) :
    H.quotientMean F =
      letI : MeasurableSpace (G ⧸ H) := borel _
      haveI : BorelSpace (G ⧸ H) := ⟨rfl⟩
      ∫ q : G ⧸ H, F q.out ∂haarMeasure ⊤ :=
  (rfl)

variable [MeasurableSpace (G ⧸ H)] [BorelSpace (G ⧸ H)] (ν : Measure (G ⧸ H)) [ν.IsHaarMeasure]
  [IsProbabilityMeasure ν]

/-- The mean over `G ⧸ H` is the integral at the chosen coset representatives against any Haar
probability measure of `G ⧸ H`. -/
@[to_additive /-- The mean over `G ⧸ H` is the integral at the chosen coset representatives
against any additive Haar probability measure of `G ⧸ H`. -/]
theorem quotientMean_eq_integral_out (F : G → E) : H.quotientMean F = ∫ q, F q.out ∂ν := by
  obtain ⟨rfl⟩ := ‹BorelSpace (G ⧸ H)›
  let : MeasurableSpace (G ⧸ H) := borel _
  rw [quotientMean_def, isHaarMeasure_eq_of_isProbabilityMeasure ν (haarMeasure ⊤)]

/-- The mean over `G ⧸ H` of a function `F` invariant under right multiplication by `H` is the
integral of the induced function on `G ⧸ H` against any Haar probability measure. -/
@[to_additive /-- The mean over `G ⧸ H` of a function `F` invariant under addition of elements
of `H` is the integral of the induced function on `G ⧸ H` against any additive Haar probability
measure. -/]
theorem quotientMean_eq_integral_lift {F : G → E} (hF : ∀ x, ∀ h ∈ H, F (x * h) = F x) :
    H.quotientMean F = ∫ q, QuotientGroup.liftPeriodic H F hF q ∂ν := by
  rw [quotientMean_eq_integral_out H ν]
  congr with q
  induction q using QuotientGroup.induction_on with | H x => ?_
  obtain ⟨h, hx⟩ := QuotientGroup.mk_out_eq_mul H x
  rw [hx, hF x h h.property, QuotientGroup.liftPeriodic_mk]

/-- The mean over `G ⧸ H` of a function `F ∘ mk` induced from `G ⧸ H` is its integral against any
Haar probability measure of `G ⧸ H`. -/
@[to_additive /-- The mean over `G ⧸ H` of a function `F ∘ mk` induced from `G ⧸ H` is its
integral against any additive Haar probability measure of `G ⧸ H`. -/]
theorem quotientMean_comp_mk (F : G ⧸ H → E) : H.quotientMean (F ∘ (↑)) = ∫ q, F q ∂ν := by
  simp only [quotientMean_eq_integral_out H ν, Function.comp_apply, QuotientGroup.out_eq']

/-- The mean over `G ⧸ H` is additive on functions integrable at the coset representatives. -/
@[to_additive /-- The mean over `G ⧸ H` is additive on functions integrable at the coset
representatives. -/]
theorem quotientMean_add {F₁ F₂ : G → E} (h₁ : Integrable (fun q ↦ F₁ q.out) ν)
    (h₂ : Integrable (fun q ↦ F₂ q.out) ν) :
    H.quotientMean (F₁ + F₂) = H.quotientMean F₁ + H.quotientMean F₂ := by
  simp only [quotientMean_eq_integral_out H ν, Pi.add_apply, integral_add h₁ h₂]

/-- The mean over `G ⧸ H` commutes with subtraction of functions integrable at the coset
representatives. -/
@[to_additive /-- The mean over `G ⧸ H` commutes with subtraction of functions integrable at the
coset representatives. -/]
theorem quotientMean_sub {F₁ F₂ : G → E} (h₁ : Integrable (fun q ↦ F₁ q.out) ν)
    (h₂ : Integrable (fun q ↦ F₂ q.out) ν) :
    H.quotientMean (F₁ - F₂) = H.quotientMean F₁ - H.quotientMean F₂ := by
  simp only [quotientMean_eq_integral_out H ν, Pi.sub_apply, integral_sub h₁ h₂]

omit [MeasurableSpace (G ⧸ H)] [BorelSpace (G ⧸ H)] in
/-- The mean over `G ⧸ H` of a function with values in a space that is not complete is `0`, since
the Bochner integral is `0` there. -/
@[to_additive /-- The mean over `G ⧸ H` of a function with values in a space that is not complete
is `0`, since the Bochner integral is `0` there. -/]
theorem quotientMean_of_not_completeSpace (hE : ¬CompleteSpace E) (F : G → E) :
    H.quotientMean F = 0 := by
  rw [quotientMean_def, integral_of_not_completeSpace hE]

omit [MeasurableSpace (G ⧸ H)] [BorelSpace (G ⧸ H)] in
/-- The mean of a constant function is its value. -/
@[to_additive (attr := simp) /-- The mean of a constant function is its value. -/]
theorem quotientMean_const [CompleteSpace E] (c : E) : H.quotientMean (fun _ ↦ c) = c := by
  let : MeasurableSpace (G ⧸ H) := borel _
  have : BorelSpace (G ⧸ H) := ⟨rfl⟩
  rw [quotientMean_eq_integral_out H (haarMeasure ⊤), integral_const, probReal_univ, one_smul]

omit [MeasurableSpace (G ⧸ H)] [BorelSpace (G ⧸ H)] in
/-- The mean over `G ⧸ H` commutes with scalar multiplication. -/
@[to_additive (dont_translate := 𝕜) quotientMean_smul /-- The mean over `G ⧸ H` commutes with
scalar multiplication. -/]
theorem quotientMean_smul {𝕜 : Type*} [NormedDivisionRing 𝕜] [Module 𝕜 E] [NormSMulClass 𝕜 E]
    [SMulCommClass ℝ 𝕜 E] (c : 𝕜) (F : G → E) :
    H.quotientMean (c • F) = c • H.quotientMean F := by
  let : MeasurableSpace (G ⧸ H) := borel _
  have : BorelSpace (G ⧸ H) := ⟨rfl⟩
  simp only [quotientMean_eq_integral_out H (haarMeasure ⊤), Pi.smul_apply, integral_smul]

omit [MeasurableSpace (G ⧸ H)] [BorelSpace (G ⧸ H)] in
/-- A constant factor can be taken out of a mean over `G ⧸ H`: this is `quotientMean_smul` for
scalar-valued functions. -/
@[to_additive (dont_translate := 𝕜) quotientMean_const_mul /-- A constant factor can be taken out
of a mean over `G ⧸ H`: this is `quotientMean_smul` for scalar-valued functions. -/]
theorem quotientMean_const_mul {𝕜 : Type*} [NormedDivisionRing 𝕜] [NormedSpace ℝ 𝕜]
    [SMulCommClass ℝ 𝕜 𝕜] (c : 𝕜) (F : G → 𝕜) :
    H.quotientMean (fun x ↦ c * F x) = c * H.quotientMean F :=
  H.quotientMean_smul c F

omit [MeasurableSpace (G ⧸ H)] [BorelSpace (G ⧸ H)] in
/-- A mean over `G ⧸ H` of a function bounded in norm by `C` is bounded in norm by `C`. -/
@[to_additive /-- A mean over `G ⧸ H` of a function bounded in norm by `C` is bounded in norm by
`C`. -/]
theorem norm_quotientMean_le {F : G → E} {C : ℝ} (h : ∀ x, ‖F x‖ ≤ C) :
    ‖H.quotientMean F‖ ≤ C := by
  let : MeasurableSpace (G ⧸ H) := borel _
  have : BorelSpace (G ⧸ H) := ⟨rfl⟩
  rw [quotientMean_eq_integral_out H (haarMeasure ⊤)]
  simpa only [probReal_univ, mul_one] using
    norm_integral_le_of_norm_le_const (μ := haarMeasure ⊤) (.of_forall fun q : G ⧸ H ↦ h q.out)

omit [MeasurableSpace (G ⧸ H)] [BorelSpace (G ⧸ H)] in
/-- The mean over `G ⧸ H` commutes with negation. -/
@[to_additive /-- The mean over `G ⧸ H` commutes with negation. -/]
theorem quotientMean_neg (F : G → E) : H.quotientMean (-F) = -H.quotientMean F := by
  let : MeasurableSpace (G ⧸ H) := borel _
  have : BorelSpace (G ⧸ H) := ⟨rfl⟩
  simp only [quotientMean_eq_integral_out H (haarMeasure ⊤), Pi.neg_apply, integral_neg]

omit [MeasurableSpace (G ⧸ H)] [BorelSpace (G ⧸ H)] in
/-- **Translation invariance of the mean.** For `F` invariant under right multiplication by `H`,
the mean over `G ⧸ H` of `x ↦ F (a * x)` is the mean of `F`. -/
@[to_additive /-- **Translation invariance of the mean.** For `F` invariant under addition of
elements of `H`, the mean over `G ⧸ H` of `x ↦ F (a + x)` is the mean of `F`. -/]
theorem quotientMean_comp_mul_left {F : G → E} (hF : ∀ x, ∀ h ∈ H, F (x * h) = F x) (a : G) :
    H.quotientMean (fun x ↦ F (a * x)) = H.quotientMean F := by
  let : MeasurableSpace (G ⧸ H) := borel _
  have : BorelSpace (G ⧸ H) := ⟨rfl⟩
  have hF' (x : G) (h : G) (hh : h ∈ H) : F (a * (x * h)) = F (a * x) := by
    rw [← mul_assoc, hF _ h hh]
  rw [quotientMean_eq_integral_lift H (haarMeasure ⊤) hF',
    quotientMean_eq_integral_lift H (haarMeasure ⊤) hF]
  conv_rhs => rw [← integral_mul_left_eq_self _ (a : G ⧸ H)]
  congr with q
  induction q using QuotientGroup.induction_on with | H x => ?_
  rw [QuotientGroup.liftPeriodic_mk, ← QuotientGroup.mk_mul, QuotientGroup.liftPeriodic_mk]

omit [MeasurableSpace (G ⧸ H)] [BorelSpace (G ⧸ H)] in
/-- **Right translation invariance of the mean.** For `F` invariant under right multiplication by
`H`, the mean over `G ⧸ H` of `x ↦ F (x * a)` is the mean of `F`. -/
@[to_additive /-- **Right translation invariance of the mean.** For `F` invariant under addition of
elements of `H`, the mean over `G ⧸ H` of `x ↦ F (x + a)` is the mean of `F`. -/]
theorem quotientMean_comp_mul_right {F : G → E} (hF : ∀ x, ∀ h ∈ H, F (x * h) = F x) (a : G) :
    H.quotientMean (fun x ↦ F (x * a)) = H.quotientMean F := by
  let : MeasurableSpace (G ⧸ H) := borel _
  have : BorelSpace (G ⧸ H) := ⟨rfl⟩
  have := isMulRightInvariant_of_isHaarMeasure_of_isFiniteMeasure (haarMeasure ⊤ : Measure (G ⧸ H))
  rw [quotientMean_eq_integral_lift H (haarMeasure ⊤)
      (QuotientGroup.apply_mul_mul_right_of_normal hF a),
    quotientMean_eq_integral_lift H (haarMeasure ⊤) hF]
  conv_rhs => rw [← integral_mul_right_eq_self _ (a : G ⧸ H)]
  congr with q
  induction q using QuotientGroup.induction_on with | H x => ?_
  rw [QuotientGroup.liftPeriodic_mk, ← QuotientGroup.mk_mul, QuotientGroup.liftPeriodic_mk]

omit [MeasurableSpace (G ⧸ H)] [BorelSpace (G ⧸ H)] in
/-- **The mean is preserved by homomorphisms onto the quotient.** Let `φ : G → G'` be a continuous
homomorphism that maps `H` into `H'` and whose image meets every coset of `H'`. For `F` continuous
and invariant under right multiplication by `H'`, the mean over `G ⧸ H` of `x ↦ F (φ x)` is the mean
of `F` over `G' ⧸ H'`. -/
@[to_additive /-- **The mean is preserved by homomorphisms onto the quotient.** Let `φ : G → G'` be
a continuous homomorphism that maps `H` into `H'` and whose image meets every coset of `H'`. For `F`
continuous and invariant under addition of elements of `H'`, the mean over `G ⧸ H` of `x ↦ F (φ x)`
is the mean of `F` over `G' ⧸ H'`. -/]
theorem quotientMean_comp_monoidHom {G' : Type*} [Group G'] [TopologicalSpace G']
    [IsTopologicalGroup G'] (H' : Subgroup G') [H'.Normal] [CompactSpace (G' ⧸ H')]
    {φ : G →* G'} (hφ : Continuous φ)
    (hφ_surj : Function.Surjective (QuotientGroup.mk ∘ φ : G → G' ⧸ H'))
    (hφH : ∀ h ∈ H, φ h ∈ H') {F : G' → E} (hF : ∀ x, ∀ h ∈ H', F (x * h) = F x)
    (hF_cont : Continuous F) :
    H.quotientMean (fun x ↦ F (φ x)) = H'.quotientMean F := by
  let : MeasurableSpace (G ⧸ H) := borel _
  have : BorelSpace (G ⧸ H) := ⟨rfl⟩
  let : MeasurableSpace (G' ⧸ H') := borel _
  have : BorelSpace (G' ⧸ H') := ⟨rfl⟩
  -- `φ` induces a continuous surjective homomorphism of the compact quotients.
  let ψ : G ⧸ H →* G' ⧸ H' := QuotientGroup.map H H' φ hφH
  have hψ : MeasurePreserving ψ (haarMeasure ⊤) (haarMeasure ⊤) :=
    ψ.measurePreserving (QuotientGroup.continuous_map H H' φ hφ hφH)
      (QuotientGroup.map_surjective_of_surjective H H' φ hφ_surj hφH)
      (by simp only [← PositiveCompacts.coe_top, haarMeasure_self])
  have hψ_mk (x : G) : ψ x = φ x := QuotientGroup.map_mk H H' φ hφH x
  have h_comp : (fun x ↦ F (φ x)) = (QuotientGroup.liftPeriodic H' F hF ∘ ψ) ∘ (↑) := by
    ext x
    rw [Function.comp_apply, Function.comp_apply, hψ_mk, QuotientGroup.liftPeriodic_mk]
  rw [h_comp, quotientMean_comp_mk H (haarMeasure ⊤),
    quotientMean_eq_integral_lift H' (haarMeasure ⊤) hF, ← hψ.map_eq,
    integral_map hψ.aemeasurable
      ((QuotientGroup.continuous_liftPeriodic hF_cont hF).stronglyMeasurable_of_hasCompactSupport
        (.of_compactSpace _)).aestronglyMeasurable]
  rfl

omit [MeasurableSpace (G ⧸ H)] [BorelSpace (G ⧸ H)] in
/-- **Continuity of a mean depending on a parameter.** If `F` is continuous on `X × G` and each
`F x` is invariant under right multiplication by `H`, then the mean over `G ⧸ H` of `F x` is
continuous in `x`. -/
@[to_additive /-- **Continuity of a mean depending on a parameter.** If `F` is continuous on
`X × G` and each `F x` is invariant under addition of elements of `H`, then the mean over `G ⧸ H`
of `F x` is continuous in `x`. -/]
theorem continuous_quotientMean {X : Type*} [TopologicalSpace X] {F : X → G → E}
    (hF : ∀ x g, ∀ h ∈ H, F x (g * h) = F x g) (hc : Continuous (Function.uncurry F)) :
    Continuous fun x ↦ H.quotientMean (F x) := by
  let : MeasurableSpace (G ⧸ H) := borel _
  have : BorelSpace (G ⧸ H) := ⟨rfl⟩
  simp only [quotientMean_eq_integral_out H (haarMeasure ⊤)]
  exact TauCeti.continuous_parametric_integral_of_compactSpace (haarMeasure ⊤)
    (f := fun x (q : G ⧸ H) ↦ F x q.out) (QuotientGroup.continuous_uncurry_apply_out hF hc)

omit [MeasurableSpace (G ⧸ H)] [BorelSpace (G ⧸ H)] in
/-- The mean over `G ⧸ H` commutes with addition of continuous functions invariant under
right multiplication by `H`. -/
@[to_additive /-- The mean over `G ⧸ H` commutes with addition of continuous functions
invariant under addition of elements of `H`. -/]
theorem quotientMean_add_of_continuous {F₁ F₂ : G → E} (hF₁ : ∀ x, ∀ h ∈ H, F₁ (x * h) = F₁ x)
    (hF₂ : ∀ x, ∀ h ∈ H, F₂ (x * h) = F₂ x) (hc₁ : Continuous F₁) (hc₂ : Continuous F₂) :
    H.quotientMean (F₁ + F₂) = H.quotientMean F₁ + H.quotientMean F₂ := by
  let : MeasurableSpace (G ⧸ H) := borel _
  have : BorelSpace (G ⧸ H) := ⟨rfl⟩
  exact quotientMean_add H (haarMeasure ⊤)
    (QuotientGroup.continuous_apply_out hc₁ hF₁).integrable_of_compactSpace
    (QuotientGroup.continuous_apply_out hc₂ hF₂).integrable_of_compactSpace

omit [MeasurableSpace (G ⧸ H)] [BorelSpace (G ⧸ H)] in
/-- The mean over `G ⧸ H` commutes with subtraction of continuous functions invariant under
right multiplication by `H`. -/
@[to_additive /-- The mean over `G ⧸ H` commutes with subtraction of continuous functions
invariant under addition of elements of `H`. -/]
theorem quotientMean_sub_of_continuous {F₁ F₂ : G → E} (hF₁ : ∀ x, ∀ h ∈ H, F₁ (x * h) = F₁ x)
    (hF₂ : ∀ x, ∀ h ∈ H, F₂ (x * h) = F₂ x) (hc₁ : Continuous F₁) (hc₂ : Continuous F₂) :
    H.quotientMean (F₁ - F₂) = H.quotientMean F₁ - H.quotientMean F₂ := by
  let : MeasurableSpace (G ⧸ H) := borel _
  have : BorelSpace (G ⧸ H) := ⟨rfl⟩
  exact quotientMean_sub H (haarMeasure ⊤)
    (QuotientGroup.continuous_apply_out hc₁ hF₁).integrable_of_compactSpace
    (QuotientGroup.continuous_apply_out hc₂ hF₂).integrable_of_compactSpace

omit [MeasurableSpace (G ⧸ H)] [BorelSpace (G ⧸ H)] in
/-- **Term-by-term mean over a compact quotient.** Let `(A i)` be a family of continuous functions
on `G` invariant under right multiplication by `H`, with `‖A i x‖ ≤ b i` for a summable family
`b`. Then the means over `G ⧸ H` of the `A i` sum to the mean of `∑ i, A i`. -/
@[to_additive /-- **Term-by-term mean over a compact quotient.** Let `(A i)` be a family of
continuous functions on `G` invariant under addition of elements of `H`, with `‖A i x‖ ≤ b i` for a
summable family `b`. Then the means over `G ⧸ H` of the `A i` sum to the mean of `∑ i, A i`. -/]
theorem hasSum_quotientMean [CompleteSpace E] {ι : Type*} {A : ι → G → E}
    {b : ι → ℝ} (h_cont : ∀ i, Continuous (A i)) (h_per : ∀ i, ∀ x, ∀ h ∈ H, A i (x * h) = A i x)
    (h_le : ∀ i x, ‖A i x‖ ≤ b i) (h_sum : Summable b) :
    HasSum (fun i ↦ H.quotientMean (A i)) (H.quotientMean fun x ↦ ∑' i, A i x) := by
  let : MeasurableSpace (G ⧸ H) := borel _
  have : BorelSpace (G ⧸ H) := ⟨rfl⟩
  -- Only the countably many `i` with `b i ≠ 0` contribute, since `A i = 0` when `b i = 0`.
  let S := Function.support b
  have : Countable S := h_sum.countable_support.to_subtype
  have h_zero (i : ι) (hi : i ∉ S) (x : G) : A i x = 0 :=
    norm_le_zero_iff.mp ((h_le i x).trans_eq (Function.notMem_support.mp hi))
  have h_tsum (x : G) : ∑' i, A i x = ∑' i : S, A i x :=
    (tsum_subtype_eq_of_support_subset (Function.support_subset_iff'.2 fun i hi ↦
      h_zero i hi x)).symm
  refine (hasSum_subtype_iff_of_support_subset (s := S) (Function.support_subset_iff'.2
    fun i hi ↦ ?_)).mp ?_
  · rw [show A i = fun _ ↦ 0 from funext (h_zero i hi), quotientMean_const]
  simp only [h_tsum, Function.comp_def]
  have h_sum_per (x : G) (h : G) (hh : h ∈ H) : ∑' i : S, A i (x * h) = ∑' i : S, A i x :=
    tsum_congr fun i ↦ h_per i x h hh
  -- Dominated convergence for the induced functions on the compact quotient.
  have h_int := hasSum_integral_of_dominated_convergence (μ := haarMeasure ⊤)
    (F := fun (i : S) q ↦ QuotientGroup.liftPeriodic H (A i) (h_per i) q)
    (f := QuotientGroup.liftPeriodic H (fun x ↦ ∑' i : S, A i x) h_sum_per) (fun i _ ↦ b i)
    (fun i ↦ (QuotientGroup.continuous_liftPeriodic (h_cont i)
      (h_per i)).integrable_of_compactSpace.aestronglyMeasurable)
    (fun i ↦ .of_forall fun q ↦ by
      induction q using QuotientGroup.induction_on with
      | H x => rw [QuotientGroup.liftPeriodic_mk]; exact h_le i x)
    (.of_forall fun _ ↦ h_sum.subtype (· ∈ S)) (integrable_const _)
    (.of_forall fun q ↦ by
      induction q using QuotientGroup.induction_on with
      | H x =>
        simp only [QuotientGroup.liftPeriodic_mk]
        exact (Summable.of_norm_bounded (h_sum.subtype (· ∈ S)) fun i ↦ h_le i x).hasSum)
  rw [← quotientMean_eq_integral_lift H (haarMeasure ⊤)] at h_int
  simpa only [← quotientMean_eq_integral_lift H (haarMeasure ⊤) (h_per _)] using h_int

omit [MeasurableSpace (G ⧸ H)] [BorelSpace (G ⧸ H)] in
/-- **Fubini for a mean over a compact quotient.** Let `F` be a continuous function on `G × Y`,
invariant under right multiplication by `H` in its first variable, and `ν` an s-finite measure on
`Y`. If `‖F x y‖ ≤ b y` for an integrable function `b`, then the mean over `G ⧸ H` of
`x ↦ ∫ F x y dν` is the integral of the means over `G ⧸ H` of the functions `F · y`. -/
@[to_additive /-- **Fubini for a mean over a compact quotient.** Let `F` be a continuous function on
`G × Y`, invariant under addition of elements of `H` in its first variable, and `ν` an s-finite
measure on `Y`. If `‖F x y‖ ≤ b y` for an integrable function `b`, then the mean over `G ⧸ H` of
`x ↦ ∫ F x y dν` is the integral of the means over `G ⧸ H` of the functions `F · y`. -/]
theorem quotientMean_integral {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] [SecondCountableTopologyEither (G ⧸ H) Y]
    [SecondCountableTopologyEither ((G ⧸ H) × Y) E] (ν : Measure Y) [SFinite ν]
    {F : G → Y → E} (hc : Continuous (Function.uncurry F))
    (h_per : ∀ x y, ∀ h ∈ H, F (x * h) y = F x y) {b : Y → ℝ} (hb : Integrable b ν)
    (h_le : ∀ x y, ‖F x y‖ ≤ b y) :
    H.quotientMean (fun x ↦ ∫ y, F x y ∂ν) = ∫ y, H.quotientMean (fun x ↦ F x y) ∂ν := by
  let : MeasurableSpace (G ⧸ H) := borel _
  have : BorelSpace (G ⧸ H) := ⟨rfl⟩
  -- At the representatives, the integrand is a continuous function on `G ⧸ H × Y`.
  have hcont : Continuous fun p : (G ⧸ H) × Y ↦ F p.1.out p.2 :=
    (QuotientGroup.continuous_uncurry_apply_out (F := fun y x ↦ F x y)
      (fun y x h hh ↦ h_per x y h hh)
      (hc.comp continuous_swap)).comp continuous_swap
  rw [quotientMean_eq_integral_out H (haarMeasure ⊤),
    integral_congr_ae (.of_forall fun y ↦ quotientMean_eq_integral_out H (haarMeasure ⊤) _)]
  exact integral_integral_swap (f := fun (q : G ⧸ H) y ↦ F q.out y)
    ((hb.comp_snd _).mono' hcont.aestronglyMeasurable (.of_forall fun _ ↦ h_le _ _))

end Subgroup

namespace Subgroup

open MeasureTheory.Measure

variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  (H : Subgroup G) [H.Normal] [Countable H] [CompactSpace (G ⧸ H)]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The mean over a compact quotient is an average over a fundamental domain.** Let `H` be a
countable normal subgroup of `G` with compact quotient, and `μ` a Haar measure of `G` invariant
under right multiplication by `H`. The mean over `G ⧸ H` of a continuous function invariant under
`H` is its average over any fundamental domain for right multiplication by `H`. -/
@[to_additive /-- **The mean over a compact quotient is an average over a fundamental domain.** Let
`H` be a countable normal subgroup of an additive group `G` with compact quotient, and `μ` an
additive Haar measure of `G` invariant under right addition of `H`. The mean over `G ⧸ H` of a
continuous function invariant under `H` is its average over any fundamental domain for right
addition of `H`. -/]
theorem quotientMean_eq_setAverage (μ : Measure G) [μ.IsHaarMeasure] [SMulInvariantMeasure H.op G μ]
    {𝓕 : Set G} (h𝓕 : IsFundamentalDomain H.op 𝓕 μ) {F : G → E}
    (hF : ∀ x, ∀ h ∈ H, F (x * h) = F x) (hc : Continuous F) :
    H.quotientMean F = ⨍ x in 𝓕, F x ∂μ := by
  let : MeasurableSpace (G ⧸ H) := borel _
  have : BorelSpace (G ⧸ H) := ⟨rfl⟩
  have hfin : μ 𝓕 ≠ ∞ := h𝓕.measure_lt_top_of_compactSpace_quotientGroup.ne
  have hunfold : ∫ x in 𝓕, F x ∂μ = ∫ q, QuotientGroup.liftPeriodic H F hF q
      ∂((μ.restrict 𝓕).map (QuotientGroup.mk : G → G ⧸ H)) := by
    rw [integral_map QuotientGroup.continuous_mk.measurable.aemeasurable
      ((QuotientGroup.continuous_liftPeriodic hc hF).stronglyMeasurable_of_hasCompactSupport
        (.of_compactSpace _)).aestronglyMeasurable]
    simp only [QuotientGroup.liftPeriodic_mk]
  rw [setAverage_eq, quotientMean_eq_integral_lift H (haarMeasure ⊤) hF, hunfold,
    h𝓕.quotientMeasure_eq_smul (haarMeasure ⊤), integral_smul_measure, measureReal_def, smul_smul,
    inv_mul_cancel₀ (ENNReal.toReal_ne_zero.2 ⟨h𝓕.measure_ne_zero (NeZero.ne μ), hfin⟩), one_smul]

end Subgroup
