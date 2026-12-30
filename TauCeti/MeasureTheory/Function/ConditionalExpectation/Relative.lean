/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Function.ConditionalLExpectation
public import Mathlib.MeasureTheory.Integral.Average
public import TauCeti.MeasureTheory.Function.ConditionalExpectation.L1Projection
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Normed.Group.NullSequence
import TauCeti.MeasureTheory.Function.AEStronglyMeasurable
import TauCeti.MeasureTheory.Function.ConditionalExpectation
import TauCeti.MeasureTheory.Function.ConditionalLExpectation
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Function.LpSeminorm.AddMeasure
import TauCeti.MeasureTheory.Function.StronglyMeasurable.FiniteSupport
import TauCeti.MeasureTheory.Function.StronglyMeasurable.OperatorField
import TauCeti.MeasureTheory.Integral.IntegrableOn
import TauCeti.MeasureTheory.MeasurableSpace.Comap
import TauCeti.MeasureTheory.Measure.Typeclasses.SFinite
import TauCeti.Order.ConditionallyCompleteLattice.Indexed
import TauCeti.Topology.Algebra.InfiniteSum.Basic

/-!
# Relative σ-integrability and relative conditional expectations

Mathlib's conditional expectation `MeasureTheory.condExp` is defined for integrable functions and
a sub-σ-algebra `m` whose trimmed measure `μ.trim hm` is σ-finite. This file sets up the notions
needed to condition functions that are only integrable *locally* with respect to `m`, on a
general measure space: for instance a function in `Lᵖ(μ)` for `1 < p < ∞` on an infinite measure
space when `m` is the full σ-algebra, or a constant function when `μ.trim hm` is σ-finite.

A function `f` is *σ-integrable with respect to `m`* (`TauCeti.SigmaIntegrable m f μ`) if the
space is covered by countably many `m`-measurable sets on each of which `f` is integrable. For the
full σ-algebra this holds for every almost everywhere finitely strongly measurable function
(`MeasureTheory.AEFinStronglyMeasurable.sigmaIntegrable`), in particular for every function in
`Lᵖ(μ)` with `1 ≤ p < ∞`. More generally it holds with respect to `m` for every function that is
almost everywhere finitely strongly measurable for `μ.trim hm`
(`TauCeti.sigmaIntegrable_of_aefinStronglyMeasurable_trim`). Conversely, a strongly `m`-measurable
function that is σ-integrable with respect to `m` is finitely strongly measurable for `μ.trim hm`
(`TauCeti.SigmaIntegrable.finStronglyMeasurable_trim`). σ-integrability can be checked separately
on the sets of a countable `m`-measurable cover (`TauCeti.sigmaIntegrable_of_iUnion_eq_univ`).

A function `g` is a *relative conditional expectation* of `f` with respect to `m`
(`TauCeti.IsRelativeCondExp hm μ f g`) if `g` is `μ`-almost everywhere equal to a function that
is finitely strongly measurable for `μ.trim hm`, that is, strongly `m`-measurable with σ-finite
support, and `∫_s g = ∫_s f` for every `m`-measurable set `s` on which both `f` and `g` are
integrable. No σ-finiteness of `μ.trim hm` is assumed.

**Standing assumptions.** The values of `f` are in a real normed space `E`; for the definition
`TauCeti.SigmaIntegrable` a normed group is enough. Completeness of `E` is not assumed in the
section `SigmaIntegrable`, nor in the section `IsRelativeCondExp` up to
`TauCeti.isRelativeCondExp_iff_forall_subset_setIntegral_eq`, except in
`MeasureTheory.Integrable.isRelativeCondExp_condExp`; nor in `MeasureTheory.condExp_smul_measure`,
`TauCeti.sigmaIntegrable_comap_iff`, and the definition, values and measurability of
`TauCeti.condExpOnCover`. It is assumed in all other results for functions with values in `E`, which
includes the sections `IndicatorIdentities`, `Partition`, `Order` and `Tower`.
The trimmed measure `μ.trim hm` is assumed σ-finite for the existence of relative conditional
expectations, for comparing them with Mathlib's `MeasureTheory.condExp` and
`MeasureTheory.condLExp`, and for the indicator identities, the `Lᵖ` contraction, closedness under
`Lᵖ` limits, the norm bound by an `m`-measurable function, and the conditional Fatou, dominated
convergence and Jensen theorems. It is not assumed for the inheritance of integrability, uniqueness,
linearity, countable partitions, order preservation, the norm inequality, monotone convergence and
the tower property.

In the rest of this summary `E` is complete. On every `m`-measurable set on which `f` is integrable,
so is `g` (`TauCeti.IsRelativeCondExp.integrableOn`), and their integrals agree. If `f` is
σ-integrable with respect to `m`, then:

* `g` satisfies `∫⁻_s ‖g‖ₑ ≤ ∫⁻_s ‖f‖ₑ` on every `m`-measurable set `s`
  (`TauCeti.IsRelativeCondExp.setLIntegral_eNorm_le`);
* any two relative conditional expectations of `f` agree almost everywhere
  (`TauCeti.IsRelativeCondExp.ae_eq`).

For integrable `f` and σ-finite `μ.trim hm`, Mathlib's `μ[f | m]` is a relative conditional
expectation (`MeasureTheory.Integrable.isRelativeCondExp_condExp`), so every relative conditional
expectation of `f` agrees with it almost everywhere (`TauCeti.IsRelativeCondExp.ae_eq_condExp`).

On a piece where both `f` and `g` are integrable, `g` is identified with the conditional
expectation `TauCeti.condExpL1Proj` on `L¹(μ)`, which exists for an arbitrary measure; the
global statements follow by summing over a common disjoint `m`-measurable cover.

Relative conditional expectations commute with restriction to `m`-measurable sets
(`TauCeti.IsRelativeCondExp.indicator`), are linear on σ-integrable functions
(`TauCeti.IsRelativeCondExp.add`, `TauCeti.IsRelativeCondExp.smul`), and may be tested on the
`m`-measurable subsets of the pieces of a single cover
(`TauCeti.isRelativeCondExp_iff_forall_subset_setIntegral_eq`).

If `μ.trim hm` is σ-finite, they exist for every σ-integrable `f`
(`TauCeti.SigmaIntegrable.exists_isRelativeCondExp`): on the disjoint differences of an
`m`-measurable cover `A n` on whose sets `f` is integrable, take Mathlib's conditional expectations
of `(A n).indicator f` and glue them (`TauCeti.condExpOnCover`,
`TauCeti.isRelativeCondExp_condExpOnCover`). Any two such functions agree almost everywhere by
uniqueness. On every `m`-measurable set `s` on which `f` is integrable, `s.indicator g` is Mathlib's
`μ[s.indicator f | m]` (`TauCeti.IsRelativeCondExp.indicator_ae_eq_condExp`). Still for σ-finite
`μ.trim hm`, every function in `Lᵖ(μ)`, `1 ≤ p ≤ ∞`, is σ-integrable
(`MeasureTheory.MemLp.sigmaIntegrable`), and the relative conditional expectation contracts the `Lᵖ`
seminorm (`TauCeti.IsRelativeCondExp.eLpNorm_le`), also on an infinite ambient measure. Consequently
a function that is a relative conditional expectation of every term of a sequence converging in `Lᵖ`
is one of its limit (`TauCeti.IsRelativeCondExp.of_tendsto_eLpNorm`). When `μ.trim hm` is σ-finite,
every almost everywhere strongly `m`-measurable function is σ-integrable with respect to `m`
(`MeasureTheory.AEStronglyMeasurable.sigmaIntegrable`), so for `f` almost everywhere strongly
measurable a bound `‖f‖ ≤ r` by such a real function `r` passes to the relative conditional
expectation (`TauCeti.IsRelativeCondExp.ae_norm_le_of_ae_norm_le`).

Conversely, these indicator identities along a single cover characterize relative conditional
expectations. Let `μ.trim hm` be σ-finite and let `A n` be `m`-measurable sets, whose union has
null complement, on each of which `f` is integrable. Then `g` is a relative conditional expectation
of `f` exactly when `(A n).indicator g = μ[(A n).indicator f | m]` almost everywhere for every `n`
(`TauCeti.isRelativeCondExp_iff_forall_indicator_ae_eq_condExp`); no measurability of `g` is
assumed. So the strongly `m`-measurable function `TauCeti.condExpOnCover m μ A f` solves these
identities, and solutions along any two such covers agree almost everywhere
(`TauCeti.ae_eq_of_forall_indicator_ae_eq_condExp`).

Without σ-finiteness a relative conditional expectation need not exist. For the σ-algebra of a
countable partition into the fibres of a map `cell`, σ-integrability means integrability on each
fibre (`TauCeti.sigmaIntegrable_comap_iff`). For such `f` a relative conditional expectation
exists exactly when `f` has integral zero on every fibre of infinite measure, and it is then the
average of `f` over each fibre (`TauCeti.isRelativeCondExp_comap_iff`).

Order and limits are also tested on a common cover. A real function that is a.e. strongly
`m`-measurable and integrable on the pieces of a countable `m`-measurable cover is a.e.
nonnegative as soon as its integrals over the `m`-measurable subsets of the pieces are
(`TauCeti.ae_nonneg_of_forall_subset_setIntegral_nonneg`). Without any σ-finiteness of
`μ.trim hm`, relative conditional expectations of σ-integrable functions satisfy:

* order preservation and positivity for values in an ordered Banach space
  (`TauCeti.IsRelativeCondExp.ae_le`, `TauCeti.IsRelativeCondExp.ae_nonneg`);
* the norm inequality `‖g‖ ≤ k` when `k` is a relative conditional expectation of `‖f‖`
  (`TauCeti.IsRelativeCondExp.ae_norm_le`), by the modulus inequality for the conditional
  expectation on `L¹(μ)` (`TauCeti.normLp_condExpL1Proj_le`) on each piece;
* conditional monotone convergence
  (`TauCeti.IsRelativeCondExp.ae_monotone_and_tendsto_of_monotone`).

If `μ.trim hm` is σ-finite, the tail infima of a nonnegative sequence and the tail suprema
`⨆ j, ‖f (n + j) - F‖` of a dominated sequence have relative conditional expectations, and
monotone convergence applied to them gives the conditional Fatou lemma
(`TauCeti.IsRelativeCondExp.ae_ofReal_le_liminf`) and conditional dominated convergence
(`TauCeti.IsRelativeCondExp.ae_tendsto_of_dominated_convergence`). The dominating function need
only be σ-integrable with respect to `m` (`TauCeti.SigmaIntegrable.mono'`). For values in an
ordered Banach space, an upper bound `f n ≤ μ[g n | m]` by Mathlib's conditional expectation passes
to the limit under dominated convergence of `g n`
(`MeasureTheory.ae_le_condExp_of_dominated_convergence`).

When `μ.trim hm` is σ-finite, conditional Jensen holds for convex lower semicontinuous functions
(`TauCeti.IsRelativeCondExp.ae_comp_le_of_convexOn`): on each piece of a common cover, `g` and
`k` agree with Mathlib's conditional expectations of `f` and `φ ∘ f` for the restricted measure,
and Mathlib's conditional Jensen inequality compares `φ ∘ g` with `k`.

For nested σ-algebras `m₁ ≤ m` and `f` σ-integrable with respect to `m₁`, conditioning on `m` and
then on `m₁` is conditioning on `m₁` (`TauCeti.IsRelativeCondExp.isRelativeCondExp_of_le`).

## Main definitions

* `TauCeti.SigmaIntegrable m f μ`: `f` is integrable on each set of a countable `m`-measurable
  cover of the space.
* `TauCeti.IsRelativeCondExp hm μ f g`: `g` is a relative conditional expectation of `f` with
  respect to `m`.
* `TauCeti.condExpOnCover m μ A f`: on `disjointed A n`, the conditional expectation
  `μ[(A n).indicator f | m]`; zero off `⋃ n, A n`.

## Main results

* `TauCeti.sigmaIntegrable_iff_exists_pairwise_disjoint`: the cover may be taken pairwise disjoint
  and covering the space up to a null set.
* `TauCeti.SigmaIntegrable.exists_pairwise_disjoint_integrableOn`: two σ-integrable functions
  have a common disjoint `m`-measurable cover.
* `TauCeti.IsRelativeCondExp.setLIntegral_eNorm_le`, `TauCeti.IsRelativeCondExp.integrableOn`:
  inheritance of integrability.
* `TauCeti.IsRelativeCondExp.ae_eq`: uniqueness, for functions with values in a Banach space.
* `TauCeti.isRelativeCondExp_condExpOnCover`, `TauCeti.SigmaIntegrable.exists_isRelativeCondExp`:
  existence when `μ.trim hm` is σ-finite.
* `TauCeti.IsRelativeCondExp.indicator_ae_eq_condExp`: agreement with Mathlib's conditional
  expectation on sets where `f` is integrable.
* `MeasureTheory.condExp_smul_measure`: Mathlib's conditional expectation is unchanged when the
  measure is scaled by a finite constant.
* `TauCeti.IsRelativeCondExp.ofReal_ae_eq_condLExp`: agreement with Mathlib's nonnegative
  conditional expectation `MeasureTheory.condLExp` for nonnegative real functions.
* `TauCeti.isRelativeCondExp_iff_forall_indicator_ae_eq_condExp`: the indicator identities along
  one cover characterize relative conditional expectations.
* `TauCeti.IsRelativeCondExp.add`, `TauCeti.IsRelativeCondExp.smul`: linearity.
* `TauCeti.IsRelativeCondExp.eLpNorm_le`: `Lᵖ` contraction, and its localized form
  `TauCeti.IsRelativeCondExp.setLIntegral_eNorm_rpow_le` for `p`-th powers on `m`-measurable sets.
* `TauCeti.isRelativeCondExp_comap_iff`: countable partitions.
* `TauCeti.IsRelativeCondExp.ae_le`, `TauCeti.IsRelativeCondExp.ae_norm_le`: order preservation
  and the norm inequality.
* `TauCeti.IsRelativeCondExp.ae_norm_le_of_ae_norm_le`: a norm bound by an `m`-measurable function
  is preserved.
* `TauCeti.IsRelativeCondExp.ae_eNorm_rpow_le_condLExp`: conditional Jensen for `‖·‖ ^ p`,
  `1 ≤ p`, against Mathlib's nonnegative conditional expectation.
* `TauCeti.IsRelativeCondExp.ae_monotone_and_tendsto_of_monotone`: conditional monotone
  convergence.
* `TauCeti.IsRelativeCondExp.ae_ofReal_le_liminf`: conditional Fatou lemma.
* `TauCeti.IsRelativeCondExp.ae_tendsto_of_dominated_convergence`: conditional dominated
  convergence.
* `MeasureTheory.ae_le_condExp_of_dominated_convergence`: an upper bound by conditional
  expectations passes to a dominated limit.
* `TauCeti.IsRelativeCondExp.ae_comp_le_of_convexOn`: conditional Jensen inequality.
* `TauCeti.IsRelativeCondExp.isRelativeCondExp_of_le`: the tower property.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Springer, 2016, §2.6 (σ-integrability and conditional expectations on general measure spaces).
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace TauCeti

variable {α E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

section SigmaIntegrable

/-- A function `f` is **σ-integrable with respect to a σ-algebra `m`** if the space is covered by
countably many `m`-measurable sets on each of which `f` is integrable. -/
def SigmaIntegrable (m : MeasurableSpace α) {m0 : MeasurableSpace α} (f : α → E)
    (μ : Measure[m0] α) : Prop :=
  ∃ A : ℕ → Set α, (∀ n, MeasurableSet[m] (A n)) ∧ ⋃ n, A n = univ ∧ ∀ n, IntegrableOn f (A n) μ

variable {m m0 : MeasurableSpace α} {μ : Measure α} {f g : α → E}

theorem sigmaIntegrable_def : SigmaIntegrable m f μ ↔ ∃ A : ℕ → Set α,
    (∀ n, MeasurableSet[m] (A n)) ∧ ⋃ n, A n = univ ∧ ∀ n, IntegrableOn f (A n) μ :=
  Iff.rfl

/-- An integrable function is σ-integrable with respect to every σ-algebra. -/
theorem _root_.MeasureTheory.Integrable.sigmaIntegrable (hf : Integrable f μ) :
    SigmaIntegrable m f μ :=
  ⟨fun _ ↦ univ, fun _ ↦ MeasurableSet.univ, iUnion_const _, fun _ ↦ hf.integrableOn⟩

/-- σ-integrability is invariant under almost everywhere equality. -/
theorem SigmaIntegrable.congr (hf : SigmaIntegrable m f μ) (hfg : f =ᵐ[μ] g) :
    SigmaIntegrable m g μ := by
  obtain ⟨A, hA, hAU, hfA⟩ := hf
  exact ⟨A, hA, hAU, fun n ↦ (hfA n).congr_fun_ae (ae_restrict_of_ae hfg)⟩

theorem sigmaIntegrable_congr (hfg : f =ᵐ[μ] g) : SigmaIntegrable m f μ ↔ SigmaIntegrable m g μ :=
  ⟨fun hf ↦ hf.congr hfg, fun hg ↦ hg.congr hfg.symm⟩

/-- Enlarging the conditioning σ-algebra preserves σ-integrability. -/
theorem SigmaIntegrable.mono_measurableSpace {m' : MeasurableSpace α}
    (hf : SigmaIntegrable m f μ) (hmm' : m ≤ m') : SigmaIntegrable m' f μ := by
  obtain ⟨A, hA, hAU, hfA⟩ := hf
  exact ⟨A, fun n ↦ hmm' _ (hA n), hAU, hfA⟩

/-- A function that is integrable on each set of a sequence of `m`-measurable sets whose union has
null complement is σ-integrable with respect to `m`. -/
theorem sigmaIntegrable_of_measure_compl_iUnion_eq_zero {A : ℕ → Set α}
    (hA : ∀ n, MeasurableSet[m] (A n)) (hA0 : μ (⋃ n, A n)ᶜ = 0)
    (hfA : ∀ n, IntegrableOn f (A n) μ) : SigmaIntegrable m f μ :=
  -- The null complement of the union is `m`-measurable; add it to every set of the cover.
  ⟨fun n ↦ A n ∪ (⋃ k, A k)ᶜ, fun n ↦ (hA n).union (MeasurableSet.iUnion hA).compl,
    by rw [← iUnion_union, union_compl_self],
    fun n ↦ (hfA n).union (IntegrableOn.of_measure_zero hA0)⟩

/-- σ-integrability is local on a countable `m`-measurable cover: a function that agrees on each
set of the cover with a function σ-integrable with respect to `m` is σ-integrable with respect to
`m`. -/
theorem sigmaIntegrable_of_iUnion_eq_univ (hm : m ≤ m0) {κ : Type*} [Countable κ]
    {s : κ → Set α} {g : κ → α → E} (hs : ∀ k, MeasurableSet[m] (s k)) (hsU : ⋃ k, s k = univ)
    (hg : ∀ k, SigmaIntegrable m (g k) μ) (hfg : ∀ k, EqOn f (g k) (s k)) :
    SigmaIntegrable m f μ := by
  choose A hA hAU hgA using hg
  -- The sets `s k ∩ A k n` form a countable `m`-measurable cover on which `f` is integrable.
  set B : κ × ℕ → Set α := fun q ↦ s q.1 ∩ A q.1 q.2
  have hBU : ⋃ q, B q = univ := by
    refine eq_univ_of_forall fun x ↦ ?_
    obtain ⟨k, hk⟩ := mem_iUnion.1 (hsU ▸ mem_univ x)
    obtain ⟨n, hn⟩ := mem_iUnion.1 (hAU k ▸ mem_univ x)
    exact mem_iUnion.2 ⟨(k, n), hk, hn⟩
  have hBm (q : κ × ℕ) : MeasurableSet[m] (B q) := (hs q.1).inter (hA q.1 q.2)
  have hfB (q : κ × ℕ) : IntegrableOn f (B q) μ :=
    ((hgA q.1 q.2).mono_set inter_subset_right).congr_fun
      ((hfg q.1).mono inter_subset_left).symm (hm _ (hBm q))
  rcases isEmpty_or_nonempty (κ × ℕ) with hκ | hκ
  · have huniv : (univ : Set α) = ∅ := hBU.symm.trans (iUnion_of_empty B)
    exact ⟨fun _ ↦ ∅, fun _ ↦ @MeasurableSet.empty α m, by simp [huniv], fun _ ↦ integrableOn_empty⟩
  · obtain ⟨e, he⟩ := exists_surjective_nat (κ × ℕ)
    exact ⟨B ∘ e, fun n ↦ hBm (e n), (he.iUnion_comp B).trans hBU, fun n ↦ hfB (e n)⟩

/-- A function is σ-integrable with respect to `m` if and only if it is integrable on each set of
a pairwise disjoint sequence of `m`-measurable sets whose union has null complement. -/
theorem sigmaIntegrable_iff_exists_pairwise_disjoint :
    SigmaIntegrable m f μ ↔ ∃ A : ℕ → Set α, (∀ n, MeasurableSet[m] (A n)) ∧
      Pairwise (Disjoint on A) ∧ μ (⋃ n, A n)ᶜ = 0 ∧ ∀ n, IntegrableOn f (A n) μ :=
  ⟨fun ⟨A, hA, hAU, hfA⟩ ↦ ⟨disjointed A, MeasurableSet.disjointed hA,
    disjoint_disjointed A, by simp [iUnion_disjointed, hAU],
    fun n ↦ (hfA n).mono_set (disjointed_subset A n)⟩,
    fun ⟨_, hA, _, hA0, hfA⟩ ↦ sigmaIntegrable_of_measure_compl_iUnion_eq_zero hA hA0 hfA⟩

/-- **Common refinement.** Two functions that are σ-integrable with respect to `m` are both
integrable on each set of a single pairwise disjoint `m`-measurable cover of the space. -/
theorem SigmaIntegrable.exists_pairwise_disjoint_integrableOn {g : α → F}
    (hf : SigmaIntegrable m f μ) (hg : SigmaIntegrable m g μ) :
    ∃ C : ℕ → Set α, (∀ n, MeasurableSet[m] (C n)) ∧ Pairwise (Disjoint on C) ∧
      ⋃ n, C n = univ ∧ ∀ n, IntegrableOn f (C n) μ ∧ IntegrableOn g (C n) μ := by
  obtain ⟨A, hA, hAU, hfA⟩ := hf
  obtain ⟨B, hB, hBU, hgB⟩ := hg
  -- The intersections `A i ∩ B j`, enumerated through `Nat.unpair`, and then disjointed.
  set D : ℕ → Set α := fun n ↦ A n.unpair.1 ∩ B n.unpair.2
  have hDU : ⋃ n, D n = univ := by
    refine eq_univ_of_forall fun x ↦ ?_
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hAU ▸ mem_univ x)
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hBU ▸ mem_univ x)
    exact mem_iUnion.2 ⟨Nat.pair i j, by simp [D, hi, hj]⟩
  exact ⟨disjointed D, MeasurableSet.disjointed fun n ↦ (hA _).inter (hB _),
    disjoint_disjointed D, by rw [iUnion_disjointed, hDU], fun n ↦
      ⟨(hfA _).mono_set ((disjointed_subset D n).trans inter_subset_left),
        (hgB _).mono_set ((disjointed_subset D n).trans inter_subset_right)⟩⟩

theorem SigmaIntegrable.add (hf : SigmaIntegrable m f μ) (hg : SigmaIntegrable m g μ) :
    SigmaIntegrable m (f + g) μ := by
  obtain ⟨C, hC, -, hCU, hfgC⟩ := hf.exists_pairwise_disjoint_integrableOn hg
  exact ⟨C, hC, hCU, fun n ↦ (hfgC n).1.add (hfgC n).2⟩

/-- The supremum of two σ-integrable functions with values in a Banach lattice is σ-integrable. -/
protected theorem SigmaIntegrable.sup [Lattice E] [HasSolidNorm E] [IsOrderedAddMonoid E]
    (hf : SigmaIntegrable m f μ) (hg : SigmaIntegrable m g μ) : SigmaIntegrable m (f ⊔ g) μ := by
  obtain ⟨C, hC, -, hCU, hfgC⟩ := hf.exists_pairwise_disjoint_integrableOn hg
  exact ⟨C, hC, hCU, fun n ↦ (hfgC n).1.sup (hfgC n).2⟩

theorem SigmaIntegrable.neg (hf : SigmaIntegrable m f μ) : SigmaIntegrable m (-f) μ := by
  obtain ⟨A, hA, hAU, hfA⟩ := hf
  exact ⟨A, hA, hAU, fun n ↦ (hfA n).neg⟩

theorem SigmaIntegrable.sub (hf : SigmaIntegrable m f μ) (hg : SigmaIntegrable m g μ) :
    SigmaIntegrable m (f - g) μ := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem SigmaIntegrable.smul {𝕜 : Type*} [NormedAddCommGroup 𝕜] [SMulZeroClass 𝕜 E]
    [IsBoundedSMul 𝕜 E] (c : 𝕜) (hf : SigmaIntegrable m f μ) : SigmaIntegrable m (c • f) μ := by
  obtain ⟨A, hA, hAU, hfA⟩ := hf
  exact ⟨A, hA, hAU, fun n ↦ Integrable.smul c (hfA n)⟩

theorem SigmaIntegrable.norm (hf : SigmaIntegrable m f μ) :
    SigmaIntegrable m (fun x ↦ ‖f x‖) μ := by
  obtain ⟨A, hA, hAU, hfA⟩ := hf
  exact ⟨A, hA, hAU, fun n ↦ (hfA n).norm⟩

/-- Multiplying by the indicator of a measurable set preserves σ-integrability. -/
theorem SigmaIntegrable.indicator (hf : SigmaIntegrable m f μ) {s : Set α} (hs : MeasurableSet s) :
    SigmaIntegrable m (s.indicator f) μ := by
  obtain ⟨A, hA, hAU, hfA⟩ := hf
  exact ⟨A, hA, hAU, fun n ↦ (hfA n).indicator hs⟩

/-- σ-integrability passes to restrictions of the measure. -/
theorem SigmaIntegrable.restrict (hf : SigmaIntegrable m f μ) (s : Set α) :
    SigmaIntegrable m f (μ.restrict s) := by
  obtain ⟨A, hA, hAU, hfA⟩ := hf
  exact ⟨A, hA, hAU, fun n ↦ (hfA n).restrict⟩

/-- σ-integrability is preserved by scaling the measure by a finite constant. -/
theorem SigmaIntegrable.smul_measure (hf : SigmaIntegrable m f μ) {c : ℝ≥0∞} (hc : c ≠ ∞) :
    SigmaIntegrable m f (c • μ) := by
  obtain ⟨A, hA, hAU, hfA⟩ := hf
  exact ⟨A, hA, hAU, fun n ↦ by
    rw [IntegrableOn, Measure.restrict_smul]
    exact Integrable.smul_measure (hfA n) hc⟩

/-- A σ-integrable function is almost everywhere strongly measurable. -/
theorem SigmaIntegrable.aestronglyMeasurable (hf : SigmaIntegrable m f μ) :
    AEStronglyMeasurable f μ := by
  obtain ⟨A, -, hAU, hfA⟩ := hf
  rw [← Measure.restrict_univ (μ := μ), ← hAU]
  exact aestronglyMeasurable_iUnion_iff.2 fun n ↦ (hfA n).aestronglyMeasurable

/-- An almost everywhere strongly measurable function whose norm is almost everywhere bounded by a
real function σ-integrable with respect to `m` is σ-integrable with respect to `m`. -/
theorem SigmaIntegrable.mono' {b : α → ℝ} (hb : SigmaIntegrable m b μ)
    (hf : AEStronglyMeasurable f μ) (hfb : ∀ᵐ x ∂μ, ‖f x‖ ≤ b x) : SigmaIntegrable m f μ := by
  obtain ⟨A, hA, hAU, hbA⟩ := hb
  exact ⟨A, hA, hAU, fun n ↦ (hbA n).mono' hf.restrict (ae_restrict_of_ae hfb)⟩

/-- A function that is almost everywhere finitely strongly measurable for the trimmed measure
`μ.trim hm`, that is, equal outside an `m`-measurable `μ`-null set (i.e. `μ.trim hm`-a.e.) to a
strongly `m`-measurable function supported on a countable union of `m`-measurable sets of finite
measure, is σ-integrable with respect to `m`. -/
theorem sigmaIntegrable_of_aefinStronglyMeasurable_trim (hm : m ≤ m0)
    (hf : AEFinStronglyMeasurable f (μ.trim hm)) : SigmaIntegrable m f μ := by
  -- `letI := m` makes instance synthesis use `m`, the σ-algebra of the trimmed measure, not `m0`.
  obtain ⟨D, hD, -, hf0, hfD⟩ := letI := m; hf.exists_pairwise_disjoint_integrableOn
  have hDc : MeasurableSet[m] (⋃ n, D n)ᶜ := (MeasurableSet.iUnion hD).compl
  -- `f` vanishes almost everywhere off `⋃ n, D n`; add that set to every `D n`.
  refine ⟨fun n ↦ D n ∪ (⋃ k, D k)ᶜ, fun n ↦ (hD n).union hDc,
    by rw [← iUnion_union, union_compl_self], fun n ↦ IntegrableOn.union ?_ ?_⟩
  · have := hfD n
    rw [IntegrableOn, restrict_trim hm μ (hD n)] at this
    exact integrable_of_integrable_trim hm this
  · rw [restrict_trim hm μ hDc] at hf0
    exact integrableOn_zero.congr_fun_ae (ae_eq_of_ae_eq_trim hf0).symm

/-- A strongly `m`-measurable function that is σ-integrable with respect to `m` is finitely
strongly measurable for the trimmed measure `μ.trim hm`. This is the converse of
`TauCeti.sigmaIntegrable_of_aefinStronglyMeasurable_trim`. -/
theorem SigmaIntegrable.finStronglyMeasurable_trim (hm : m ≤ m0) (hf : SigmaIntegrable m f μ)
    (hfm : StronglyMeasurable[m] f) : FinStronglyMeasurable f (μ.trim hm) := by
  obtain ⟨A, hA, hAU, hfA⟩ := hf
  -- On each piece the restriction of `f` is integrable, also for the trimmed measure, so `f`
  -- vanishes outside a countable union of sets with σ-finite trimmed measure.
  have hfin (n : ℕ) : FinStronglyMeasurable ((A n).indicator f) (μ.trim hm) :=
    (memLp_one_iff_integrable.2 (((hfA n).integrable_indicator (hm _ (hA n))).trim hm
      (hfm.indicator (hA n)))).finStronglyMeasurable_of_stronglyMeasurable
        (hfm.indicator (hA n)) ENNReal.one_ne_top
  choose t ht htf hσ using fun n ↦ (hfin n).exists_set_sigmaFinite
  refine hfm.finStronglyMeasurable_of_set_sigmaFinite (t := ⋃ n, t n ∩ A n)
    (.iUnion fun n ↦ (ht n).inter (hA n)) (fun x hx ↦ ?_) ?_
  · -- A point outside every `t n ∩ A n` lies in some `A n` but not in `t n`.
    obtain ⟨n, hn⟩ := mem_iUnion.1 (hAU.symm ▸ mem_univ x : x ∈ ⋃ n, A n)
    have hxt : x ∉ t n := fun h ↦ (mem_compl_iff _ _).1 hx (mem_iUnion.2 ⟨n, h, hn⟩)
    simpa [indicator_of_mem hn] using htf n x hxt
  · -- `letI := m` makes instance synthesis use the σ-algebra of the trimmed measure.
    let := m
    have := hσ
    infer_instance

/-- An almost everywhere finitely strongly measurable function, such as a function in `Lᵖ` for
`1 ≤ p < ∞`, is σ-integrable with respect to the full σ-algebra. The measure is arbitrary. -/
theorem _root_.MeasureTheory.AEFinStronglyMeasurable.sigmaIntegrable
    (hf : AEFinStronglyMeasurable f μ) : SigmaIntegrable m0 f μ :=
  sigmaIntegrable_of_aefinStronglyMeasurable_trim le_rfl (by rwa [trim_eq_self])

/-- If the trimmed measure `μ.trim hm` is σ-finite, then every function in `Lᵖ(μ)` with
`1 ≤ p ≤ ∞` is σ-integrable with respect to `m`: it is integrable on each of the spanning sets of
`μ.trim hm`, which have finite measure. -/
theorem _root_.MeasureTheory.MemLp.sigmaIntegrable (hm : m ≤ m0) [SigmaFinite (μ.trim hm)]
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hf : MemLp f p μ) : SigmaIntegrable m f μ := by
  refine ⟨spanningSets (μ.trim hm), measurableSet_spanningSets _, iUnion_spanningSets _,
    fun n ↦ ?_⟩
  have : IsFiniteMeasure (μ.restrict (spanningSets (μ.trim hm) n)) := by
    rw [isFiniteMeasure_restrict, ← trim_measurableSet_eq hm (measurableSet_spanningSets _ n)]
    exact (measure_spanningSets_lt_top _ n).ne
  exact (hf.restrict _).integrable hp

/-- If the trimmed measure `μ.trim hm` is σ-finite, then every function that is almost everywhere
equal to a strongly `m`-measurable function is σ-integrable with respect to `m`. -/
theorem _root_.MeasureTheory.AEStronglyMeasurable.sigmaIntegrable (hm : m ≤ m0)
    [SigmaFinite (μ.trim hm)] (hf : AEStronglyMeasurable[m] f μ) : SigmaIntegrable m f μ := by
  obtain ⟨f₀, hf₀, hff₀⟩ := hf
  exact (sigmaIntegrable_of_aefinStronglyMeasurable_trim hm
    (hf₀.finStronglyMeasurable (μ.trim hm)).aefinStronglyMeasurable).congr hff₀.symm

/-- If `f` is σ-integrable with respect to `m` and `a` is strongly `m`-measurable, then the space
is covered by countably many `m`-measurable sets `A n` on each of which `f` is integrable and
`‖a‖ ≤ n`. -/
theorem SigmaIntegrable.exists_integrableOn_and_norm_le (hf : SigmaIntegrable m f μ)
    {a : α → F} (ha : StronglyMeasurable[m] a) :
    ∃ A : ℕ → Set α, (∀ n, MeasurableSet[m] (A n)) ∧ ⋃ n, A n = univ ∧
      ∀ n, IntegrableOn f (A n) μ ∧ ∀ x ∈ A n, ‖a x‖ ≤ n := by
  obtain ⟨A, hA, hAU, hfA⟩ := hf
  -- Intersect the cover with the sublevel sets of `‖a‖`, enumerated through `Nat.unpair`.
  refine ⟨fun n ↦ A n.unpair.1 ∩ {x | ‖a x‖ ≤ n.unpair.2},
    fun n ↦ (hA _).inter (ha.norm.measurable measurableSet_Iic), eq_univ_of_forall fun x ↦ ?_,
    fun n ↦ ⟨(hfA _).mono_set inter_subset_left,
      fun x hx ↦ hx.2.trans (by exact_mod_cast Nat.unpair_right_le n)⟩⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hAU ▸ mem_univ x)
  exact mem_iUnion.2 ⟨Nat.pair i ⌈‖a x‖⌉₊, by simp [hi, Nat.le_ceil]⟩

section Bilinear

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedSpace ℝ E]
  [NormedSpace ℝ F] {a : α → F}

/-- If `f` is σ-integrable with respect to `m` and `a` is almost everywhere strongly
`m`-measurable, then `x ↦ B (a x) (f x)` is σ-integrable with respect to `m` for every continuous
bilinear map `B`. -/
theorem SigmaIntegrable.bilin_of_aestronglyMeasurable_left (hm : m ≤ m0)
    (B : F →L[ℝ] E →L[ℝ] G) (hf : SigmaIntegrable m f μ) (ha : AEStronglyMeasurable[m] a μ) :
    SigmaIntegrable m (fun x ↦ B (a x) (f x)) μ := by
  obtain ⟨A, hA, hAU, hfA⟩ := hf.exists_integrableOn_and_norm_le ha.stronglyMeasurable_mk
  refine ⟨A, hA, hAU, fun n ↦ B.integrable_of_bilin_of_bdd_left n (ha.mono hm).restrict ?_
    (hfA n).1⟩
  filter_upwards [ae_restrict_mem (hm _ (hA n)), ae_restrict_of_ae ha.ae_eq_mk] with x hx hax
  exact hax ▸ (hfA n).2 x hx

/-- If `f` is σ-integrable with respect to `m` and `a` is almost everywhere strongly
`m`-measurable, then `x ↦ B (f x) (a x)` is σ-integrable with respect to `m` for every continuous
bilinear map `B`. -/
theorem SigmaIntegrable.bilin_of_aestronglyMeasurable_right (hm : m ≤ m0)
    (B : E →L[ℝ] F →L[ℝ] G) (hf : SigmaIntegrable m f μ) (ha : AEStronglyMeasurable[m] a μ) :
    SigmaIntegrable m (fun x ↦ B (f x) (a x)) μ := by
  simpa only [ContinuousLinearMap.flip_apply] using
    hf.bilin_of_aestronglyMeasurable_left hm B.flip ha

end Bilinear

end SigmaIntegrable

section IsRelativeCondExp

variable [NormedSpace ℝ E] {m m0 : MeasurableSpace α}

/-- A function `g` is a **relative conditional expectation** of `f` with respect to a
sub-σ-algebra `m` if `g` is `μ`-almost everywhere equal to a strongly `m`-measurable function
supported on a countable union of `m`-measurable sets of finite measure, and `∫_s g = ∫_s f` for
every `m`-measurable set `s` on which both `f` and `g` are integrable. The trimmed measure need not
be σ-finite, and `f` need not be integrable. -/
structure IsRelativeCondExp (hm : m ≤ m0) (μ : Measure α) (f g : α → E) : Prop where
  /-- The candidate is `μ`-a.e. equal to a strongly `m`-measurable function with σ-finite support
  for the trimmed measure. -/
  exists_finStronglyMeasurable_trim_ae_eq :
    ∃ g₀ : α → E, FinStronglyMeasurable g₀ (μ.trim hm) ∧ g =ᵐ[μ] g₀
  /-- The candidate has the same integral as `f` over every `m`-measurable set on which both are
  integrable. -/
  setIntegral_eq ⦃s : Set α⦄ : MeasurableSet[m] s → IntegrableOn f s μ → IntegrableOn g s μ →
    ∫ x in s, g x ∂μ = ∫ x in s, f x ∂μ

variable {hm : m ≤ m0} {μ : Measure α} {f f' g g' : α → E}

/-- A function that is almost everywhere finitely strongly measurable for the trimmed measure
`μ.trim hm` is its own relative conditional expectation. -/
theorem _root_.MeasureTheory.AEFinStronglyMeasurable.isRelativeCondExp_self
    (hf : AEFinStronglyMeasurable f (μ.trim hm)) :
    IsRelativeCondExp hm μ f f :=
  ⟨⟨hf.mk f, hf.finStronglyMeasurable_mk, ae_eq_of_ae_eq_trim hf.ae_eq_mk⟩, fun _ _ _ _ ↦ rfl⟩

/-- A σ-integrable function that is almost everywhere equal to a strongly `m`-measurable function
is its own relative conditional expectation. The trimmed measure need not be σ-finite. -/
theorem SigmaIntegrable.isRelativeCondExp_self (hf : SigmaIntegrable m f μ)
    (hfm : AEStronglyMeasurable[m] f μ) : IsRelativeCondExp hm μ f f := by
  obtain ⟨f₀, hf₀, hff₀⟩ := hfm
  exact ⟨⟨f₀, (hf.congr hff₀).finStronglyMeasurable_trim hm hf₀, hff₀⟩, fun _ _ _ _ ↦ rfl⟩

/-- For an integrable function and a σ-algebra on which the trimmed measure is σ-finite, Mathlib's
conditional expectation is a relative conditional expectation. Here `E` is complete. -/
theorem _root_.MeasureTheory.Integrable.isRelativeCondExp_condExp [CompleteSpace E]
    [SigmaFinite (μ.trim hm)] (hf : Integrable f μ) : IsRelativeCondExp hm μ f (μ[f | m]) :=
  ⟨⟨_, stronglyMeasurable_condExp.finStronglyMeasurable _, .rfl⟩,
    fun _ hs _ _ ↦ setIntegral_condExp hm hf hs⟩

namespace IsRelativeCondExp

/-- A relative conditional expectation is almost everywhere equal to a strongly `m`-measurable
function. -/
theorem aestronglyMeasurable (h : IsRelativeCondExp hm μ f g) : AEStronglyMeasurable[m] g μ :=
  have ⟨g₀, hg₀, hgg₀⟩ := h.exists_finStronglyMeasurable_trim_ae_eq
  ⟨g₀, hg₀.stronglyMeasurable, hgg₀⟩

/-- A relative conditional expectation is σ-integrable with respect to `m`. -/
theorem sigmaIntegrable (h : IsRelativeCondExp hm μ f g) : SigmaIntegrable m g μ :=
  have ⟨_, hg₀, hgg₀⟩ := h.exists_finStronglyMeasurable_trim_ae_eq
  (sigmaIntegrable_of_aefinStronglyMeasurable_trim hm hg₀.aefinStronglyMeasurable).congr hgg₀.symm

/-- Relative conditional expectations are unchanged when `f` is changed on a null set. -/
theorem congr_left (h : IsRelativeCondExp hm μ f g) (hff' : f =ᵐ[μ] f') :
    IsRelativeCondExp hm μ f' g :=
  ⟨h.exists_finStronglyMeasurable_trim_ae_eq, fun s hs hf's hgs ↦ by
    rw [h.setIntegral_eq hs (hf's.congr_fun_ae (ae_restrict_of_ae hff'.symm)) hgs,
      integral_congr_ae (ae_restrict_of_ae hff')]⟩

/-- A relative conditional expectation may be changed on a null set. -/
theorem congr_right (h : IsRelativeCondExp hm μ f g) (hgg' : g =ᵐ[μ] g') :
    IsRelativeCondExp hm μ f g' :=
  have ⟨g₀, hg₀, hgg₀⟩ := h.exists_finStronglyMeasurable_trim_ae_eq
  ⟨⟨g₀, hg₀, hgg'.symm.trans hgg₀⟩, fun s hs hfs hg's ↦ by
    rw [← h.setIntegral_eq hs hfs (hg's.congr_fun_ae (ae_restrict_of_ae hgg'.symm)),
      integral_congr_ae (ae_restrict_of_ae hgg')]⟩

/-- A relative conditional expectation for `μ` is also one for the restriction of `μ` to an
`m`-measurable set. -/
theorem restrict (h : IsRelativeCondExp hm μ f g) {s : Set α} (hs : MeasurableSet[m] s) :
    IsRelativeCondExp hm (μ.restrict s) f g := by
  obtain ⟨g₀, hg₀, hgg₀⟩ := h.exists_finStronglyMeasurable_trim_ae_eq
  -- The trim of the restriction is the restriction of the trim, which is smaller.
  have hle : (μ.restrict s).trim hm ≤ μ.trim hm := by
    rw [← restrict_trim hm μ hs]
    exact Measure.restrict_le_self
  -- The measurable space of the trimmed measures is `m`, not the ambient instance `m0`.
  refine ⟨⟨g₀, @FinStronglyMeasurable.mono_measure _ _ m _ _ _ _ _ hg₀ hle,
    ae_restrict_of_ae hgg₀⟩, fun t ht hft hgt ↦ ?_⟩
  rw [IntegrableOn, Measure.restrict_restrict (hm _ ht)] at hft hgt
  rw [Measure.restrict_restrict (hm _ ht)]
  exact h.setIntegral_eq (ht.inter hs) hft hgt

/-- A relative conditional expectation for `μ` is also one for `c • μ` when the constant `c` is
finite. -/
theorem smul_measure (h : IsRelativeCondExp hm μ f g) {c : ℝ≥0∞} (hc : c ≠ ∞) :
    IsRelativeCondExp hm (c • μ) f g := by
  obtain ⟨g₀, ⟨fs, hfs, hlim⟩, hgg₀⟩ := h.exists_finStronglyMeasurable_trim_ae_eq
  refine ⟨⟨g₀, ⟨fs, fun n ↦ ?_, hlim⟩, Measure.smul_absolutelyContinuous.ae_le hgg₀⟩,
    fun s hs hfs' hgs ↦ ?_⟩
  · rw [trim_smul, smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top hc.lt_top (hfs n)
  rcases eq_or_ne c 0 with rfl | hc0
  · simp
  rw [IntegrableOn, Measure.restrict_smul, integrable_smul_measure hc0 hc] at hfs' hgs
  rw [Measure.restrict_smul, integral_smul_measure, integral_smul_measure,
    h.setIntegral_eq hs hfs' hgs]

/-- Restricting to an `m`-measurable set commutes with relative conditional expectations: if `g`
is a relative conditional expectation of `f`, then `s.indicator g` is one of `s.indicator f`. -/
theorem indicator (h : IsRelativeCondExp hm μ f g) {s : Set α} (hs : MeasurableSet[m] s) :
    IsRelativeCondExp hm μ (s.indicator f) (s.indicator g) := by
  obtain ⟨g₀, hg₀, hgg₀⟩ := h.exists_finStronglyMeasurable_trim_ae_eq
  refine ⟨⟨s.indicator g₀, hg₀.indicator hs, hgg₀.mono fun x hx ↦ by simp only [Set.indicator, hx]⟩,
    fun t ht hft hgt ↦ ?_⟩
  rw [integrableOn_indicator_iff (hm s hs).nullMeasurableSet, inter_comm] at hft hgt
  rw [setIntegral_indicator (hm s hs), setIntegral_indicator (hm s hs)]
  exact h.setIntegral_eq (ht.inter hs) hft hgt

/-- The negative of a relative conditional expectation of `f` is one of `-f`. -/
theorem neg (h : IsRelativeCondExp hm μ f g) : IsRelativeCondExp hm μ (-f) (-g) := by
  obtain ⟨g₀, hg₀, hgg₀⟩ := h.exists_finStronglyMeasurable_trim_ae_eq
  refine ⟨⟨-g₀, hg₀.neg, hgg₀.neg⟩, fun s hs hfs hgs ↦ ?_⟩
  simp only [Pi.neg_apply, integral_neg,
    h.setIntegral_eq hs (by simpa using hfs.neg) (by simpa using hgs.neg)]

/-- A scalar multiple of a relative conditional expectation of `f` is one of the same multiple
of `f`. -/
theorem smul {𝕜 : Type*} [NormedDivisionRing 𝕜] [Module 𝕜 E] [NormSMulClass 𝕜 E]
    [SMulCommClass ℝ 𝕜 E] (c : 𝕜) (h : IsRelativeCondExp hm μ f g) :
    IsRelativeCondExp hm μ (c • f) (c • g) := by
  obtain ⟨g₀, hg₀, hgg₀⟩ := h.exists_finStronglyMeasurable_trim_ae_eq
  refine ⟨⟨c • g₀, hg₀.const_smul c, hgg₀.const_smul c⟩, fun s hs hfs hgs ↦ ?_⟩
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  rw [IntegrableOn, integrable_smul_iff hc] at hfs hgs
  simp only [Pi.smul_apply, integral_smul, h.setIntegral_eq hs hfs hgs]

end IsRelativeCondExp

/-- The zero function is its own relative conditional expectation. -/
@[simp]
theorem isRelativeCondExp_zero : IsRelativeCondExp hm μ (0 : α → E) 0 :=
  ⟨⟨0, finStronglyMeasurable_zero, .rfl⟩, fun _ _ _ _ ↦ rfl⟩

/-- **Testing on a cover.** Let `g` be `μ`-a.e. equal to a function that is finitely strongly
measurable for `μ.trim hm`, and let `A n` be `m`-measurable sets covering the space on each of
which `f` and `g` are integrable. Then `g` is a relative conditional expectation of `f` if and only
if `∫_s g = ∫_s f` for every `m`-measurable subset `s` of some `A n`. -/
theorem isRelativeCondExp_iff_forall_subset_setIntegral_eq
    (hg : ∃ g₀ : α → E, FinStronglyMeasurable g₀ (μ.trim hm) ∧ g =ᵐ[μ] g₀)
    {A : ℕ → Set α} (hA : ∀ n, MeasurableSet[m] (A n)) (hAU : ⋃ n, A n = univ)
    (hfA : ∀ n, IntegrableOn f (A n) μ) (hgA : ∀ n, IntegrableOn g (A n) μ) :
    IsRelativeCondExp hm μ f g ↔ ∀ n ⦃s : Set α⦄, MeasurableSet[m] s → s ⊆ A n →
      ∫ x in s, g x ∂μ = ∫ x in s, f x ∂μ := by
  refine ⟨fun h n s hs hsA ↦ h.setIntegral_eq hs ((hfA n).mono_set hsA) ((hgA n).mono_set hsA),
    fun H ↦ ⟨hg, fun s hs hfs hgs ↦ ?_⟩⟩
  -- Split `s` along the disjointed cover; each piece lies in some `A n`.
  have hD : ∀ n, MeasurableSet[m] (disjointed A n) := MeasurableSet.disjointed hA
  have hsD : s = ⋃ n, s ∩ disjointed A n := by
    rw [← inter_iUnion, iUnion_disjointed, hAU, inter_univ]
  have hsplit (u : α → E) (hu : IntegrableOn u s μ) :
      ∫ x in s, u x ∂μ = ∑' n, ∫ x in s ∩ disjointed A n, u x ∂μ := by
    conv_lhs => rw [hsD]
    exact integral_iUnion (fun n ↦ hm _ (hs.inter (hD n)))
      ((disjoint_disjointed A).mono fun _ _ hij ↦ hij.mono inter_subset_right inter_subset_right)
      (hsD ▸ hu)
  rw [hsplit g hgs, hsplit f hfs]
  exact tsum_congr fun n ↦
    H n (hs.inter (hD n)) (inter_subset_right.trans (disjointed_subset A n))

namespace IsRelativeCondExp

variable [CompleteSpace E]

/-- On an `m`-measurable set `s` on which `f` and `g` are both integrable, the restriction of `g` to
`s` is the conditional expectation on `L¹(μ)` of the restriction of `f` to `s`. Here `E` is
complete. -/
private theorem toL1_indicator_eq_condExpL1Proj (h : IsRelativeCondExp hm μ f g) {s : Set α}
    (hs : MeasurableSet[m] s) (hfs : IntegrableOn f s μ) (hgs : IntegrableOn g s μ) :
    (hgs.integrable_indicator (hm s hs)).toL1 _ =
      condExpL1Proj E hm μ ((hfs.integrable_indicator (hm s hs)).toL1 _) := by
  have hgm : AEStronglyMeasurable[m] (s.indicator g) μ := h.aestronglyMeasurable.indicator' hs
  refine (condExpL1Proj_eq_iff.2 ⟨hgm.congr (Integrable.coeFn_toL1 _).symm,
    fun t ht _ ↦ ?_⟩).symm
  rw [integral_congr_ae (ae_restrict_of_ae (Integrable.coeFn_toL1 _)),
    integral_congr_ae (ae_restrict_of_ae (Integrable.coeFn_toL1 _)),
    setIntegral_indicator (hm s hs), setIntegral_indicator (hm s hs)]
  exact h.setIntegral_eq (ht.inter hs) (hfs.mono_set inter_subset_right)
    (hgs.mono_set inter_subset_right)

/-- **Inheritance of integrability, quantitatively.** Let `s` be an `m`-measurable set such that
`f` is σ-integrable with respect to `m` for the restriction of `μ` to `s`; for instance `f` is
σ-integrable (`TauCeti.SigmaIntegrable.restrict`) or integrable on `s`. If `E` is complete, then a
relative conditional expectation `g` of `f` satisfies `∫⁻_s ‖g‖ₑ ≤ ∫⁻_s ‖f‖ₑ`. -/
theorem setLIntegral_eNorm_le (h : IsRelativeCondExp hm μ f g) {s : Set α}
    (hs : MeasurableSet[m] s) (hf : SigmaIntegrable m f (μ.restrict s)) :
    ∫⁻ x in s, ‖g x‖ₑ ∂μ ≤ ∫⁻ x in s, ‖f x‖ₑ ∂μ := by
  obtain ⟨C, hC, hCd, hCU, hfgC⟩ :=
    hf.exists_pairwise_disjoint_integrableOn (h.sigmaIntegrable.restrict s)
  -- The bound on each piece `C n ∩ s`, where both functions are integrable, is the contractivity
  -- of the conditional expectation on `L¹(μ)`.
  have hpiece : ∀ n, ∫⁻ x in C n ∩ s, ‖g x‖ₑ ∂μ ≤ ∫⁻ x in C n ∩ s, ‖f x‖ₑ ∂μ := fun n ↦ by
    have hCs := (hC n).inter hs
    have hfC : IntegrableOn f (C n ∩ s) μ := by
      rw [IntegrableOn, ← Measure.restrict_restrict (hm _ (hC n))]
      exact (hfgC n).1
    have hgC : IntegrableOn g (C n ∩ s) μ := by
      rw [IntegrableOn, ← Measure.restrict_restrict (hm _ (hC n))]
      exact (hfgC n).2
    have hle := norm_condExpL1Proj_apply_le (hm := hm)
      ((hfC.integrable_indicator (hm _ hCs)).toL1 _)
    rw [← h.toL1_indicator_eq_condExpL1Proj hCs hfC hgC] at hle
    have hle' := ENNReal.ofReal_le_ofReal hle
    rw [ofReal_norm, ofReal_norm, Integrable.eNorm_toL1, Integrable.eNorm_toL1] at hle'
    simpa only [eNorm_indicator_eq_indicator_eNorm, lintegral_indicator (hm _ hCs)] using hle'
  have hd : Pairwise (Disjoint on fun n ↦ C n ∩ s) :=
    hCd.mono fun _ _ hij ↦ hij.mono inter_subset_left inter_subset_left
  rw [← univ_inter s, ← hCU, iUnion_inter, lintegral_iUnion (fun n ↦ hm _ ((hC n).inter hs)) hd,
    lintegral_iUnion (fun n ↦ hm _ ((hC n).inter hs)) hd]
  exact tsum_le_tsum hpiece

/-- **Inheritance of integrability.** A relative conditional expectation of `f` is integrable on
every `m`-measurable set on which `f` is integrable. Here `E` is complete. -/
theorem integrableOn (h : IsRelativeCondExp hm μ f g) {s : Set α} (hs : MeasurableSet[m] s)
    (hfs : IntegrableOn f s μ) : IntegrableOn g s μ :=
  ⟨(h.aestronglyMeasurable.mono hm).restrict,
    (h.setLIntegral_eNorm_le hs hfs.sigmaIntegrable).trans_lt hfs.hasFiniteIntegral⟩

/-- A relative conditional expectation of an integrable function is integrable. Here `E` is
complete. -/
theorem integrable (h : IsRelativeCondExp hm μ f g) (hf : Integrable f μ) : Integrable g μ := by
  simpa only [integrableOn_univ] using h.integrableOn MeasurableSet.univ hf.integrableOn

/-- **Conditional Jensen inequality for powers of the norm.** Let `μ.trim hm` be σ-finite, let `f`
be almost everywhere strongly measurable and let `g` be a relative conditional expectation of `f`.
For `1 ≤ p` we have `‖g‖ ^ p ≤ E[‖f‖ ^ p | m]` almost everywhere, with Mathlib's nonnegative
conditional expectation `MeasureTheory.condLExp` on the right. Neither `f` nor `‖f‖ ^ p` needs to be
σ-integrable. Here `E` is complete. -/
theorem ae_eNorm_rpow_le_condLExp [SigmaFinite (μ.trim hm)] (h : IsRelativeCondExp hm μ f g)
    (hf : AEStronglyMeasurable f μ) {p : ℝ} (hp : 1 ≤ p) :
    ∀ᵐ x ∂μ, ‖g x‖ₑ ^ p ≤ μ⁻[fun x ↦ ‖f x‖ₑ ^ p | m] x := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  -- On each conditioning set of finite measure, Hölder's inequality bounds the average of `‖g‖`.
  have hset : ∀ A, MeasurableSet[m] A → μ A < ∞ → ∫⁻ x in A, ‖g x‖ₑ ∂μ ≤
      ((1 : ℝ≥0) : ℝ≥0∞) * (∫⁻ x in A, ‖f x‖ₑ ^ p ∂μ) ^ (1 / p) * μ A ^ (1 - 1 / p) := by
    intro A hA _
    have hHolder := rpow_lintegral_le_measure_univ_rpow_mul (μ := μ.restrict A)
      (u := fun x ↦ ‖f x‖ₑ) hp
    rw [Measure.restrict_apply_univ] at hHolder
    -- When `∫_A ‖f‖` is finite, `f` is integrable on `A`, where conditioning contracts it.
    have hgf : ∫⁻ x in A, ‖g x‖ₑ ∂μ ≤ ∫⁻ x in A, ‖f x‖ₑ ∂μ := by
      rcases eq_top_or_lt_top (∫⁻ x in A, ‖f x‖ₑ ∂μ) with hfA | hfA
      · exact hfA ▸ le_top
      exact h.setLIntegral_eNorm_le hA (Integrable.sigmaIntegrable ⟨hf.restrict, hfA⟩)
    calc ∫⁻ x in A, ‖g x‖ₑ ∂μ ≤ ∫⁻ x in A, ‖f x‖ₑ ∂μ := hgf
      _ = ((∫⁻ x in A, ‖f x‖ₑ ∂μ) ^ p) ^ (1 / p) := by
        rw [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
      _ ≤ (μ A ^ (p - 1) * ∫⁻ x in A, ‖f x‖ₑ ^ p ∂μ) ^ (1 / p) := by gcongr
      _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, ENNReal.coe_one,
          one_mul, mul_comm, sub_mul, one_mul, mul_one_div_cancel hp0.ne']
  -- Since `‖g‖` is `m`-measurable up to a null set, it is its own conditional expectation.
  obtain ⟨g₀, hg₀, hgg₀⟩ := h.aestronglyMeasurable
  have hself : μ⁻[fun x ↦ ‖g x‖ₑ | m] =ᵐ[μ] fun x ↦ ‖g x‖ₑ := by
    have hgg₀' : (fun x ↦ ‖g x‖ₑ) =ᵐ[μ] fun x ↦ ‖g₀ x‖ₑ := hgg₀.fun_comp _
    filter_upwards [condLExp_congr_ae (mΩ := m) hgg₀', hgg₀'] with x hx hx'
    rw [hx, condLExp_eq_self hm μ hg₀.eNorm, hx']
  filter_upwards [hself, MeasureTheory.condLExp_le_mul_condLExp_rpow_of_setLIntegral_le
    (one_div_nonneg.2 hp0.le) 1 hset] with x hx hle
  rw [hx, ENNReal.coe_one, one_mul] at hle
  calc ‖g x‖ₑ ^ p ≤ ((μ⁻[fun x ↦ ‖f x‖ₑ ^ p | m] x) ^ (1 / p)) ^ p := by gcongr
    _ = μ⁻[fun x ↦ ‖f x‖ₑ ^ p | m] x := by
      rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]

/-- A relative conditional expectation of `f` has the same integral as `f` over every `m`-measurable
set on which `f` is integrable. Here `E` is complete. -/
theorem setIntegral_eq_of_integrableOn (h : IsRelativeCondExp hm μ f g) {s : Set α}
    (hs : MeasurableSet[m] s) (hfs : IntegrableOn f s μ) :
    ∫ x in s, g x ∂μ = ∫ x in s, f x ∂μ :=
  h.setIntegral_eq hs hfs (h.integrableOn hs hfs)

/-- **Uniqueness of relative conditional expectations.** If `f` has values in a Banach space and is
σ-integrable with respect to `m`, then any two relative conditional expectations of `f` agree almost
everywhere. -/
theorem ae_eq (h : IsRelativeCondExp hm μ f g) (h' : IsRelativeCondExp hm μ f g')
    (hf : SigmaIntegrable m f μ) : g =ᵐ[μ] g' := by
  obtain ⟨A, hA, hAU, hfA⟩ := hf
  -- On each set `A n` both candidates are integrable, and their restrictions to `A n` are the
  -- conditional expectation on `L¹(μ)` of the restriction of `f`.
  have hpiece : ∀ n, g =ᵐ[μ.restrict (A n)] g' := fun n ↦ by
    have he := (h.toL1_indicator_eq_condExpL1Proj (hA n) (hfA n)
      (h.integrableOn (hA n) (hfA n))).trans
      (h'.toL1_indicator_eq_condExpL1Proj (hA n) (hfA n) (h'.integrableOn (hA n) (hfA n))).symm
    rw [Integrable.toL1_eq_toL1_iff] at he
    exact (ae_eq_restrict_iff_indicator_ae_eq (hm _ (hA n))).2 he
  rw [← Measure.restrict_univ (μ := μ), ← hAU]
  exact (ae_restrict_iUnion_iff _ _).2 hpiece

/-- For an integrable function and a σ-algebra on which the trimmed measure is σ-finite, every
relative conditional expectation agrees almost everywhere with Mathlib's conditional expectation.
Here `E` is complete. -/
theorem ae_eq_condExp [SigmaFinite (μ.trim hm)] (h : IsRelativeCondExp hm μ f g)
    (hf : Integrable f μ) : g =ᵐ[μ] μ[f | m] :=
  h.ae_eq hf.isRelativeCondExp_condExp hf.sigmaIntegrable

/-- For a σ-algebra `m` on which the trimmed measure is σ-finite and an `m`-measurable set `s` on
which `f` is integrable, the restriction of a relative conditional expectation of `f` to `s` agrees
almost everywhere with Mathlib's conditional expectation of the restriction of `f` to `s`. Here `E`
is complete. -/
theorem indicator_ae_eq_condExp [SigmaFinite (μ.trim hm)] (h : IsRelativeCondExp hm μ f g)
    {s : Set α} (hs : MeasurableSet[m] s) (hfs : IntegrableOn f s μ) :
    s.indicator g =ᵐ[μ] μ[s.indicator f | m] :=
  (h.indicator hs).ae_eq_condExp (hfs.integrable_indicator (hm s hs))

/-- **Additivity.** For `f` and `f'` σ-integrable with respect to `m`, the sum of relative
conditional expectations of `f` and `f'` is a relative conditional expectation of `f + f'`. The sets
on which `f + f'` is integrable need not make `f` or `f'` integrable. Here `E` is complete. -/
theorem add (h : IsRelativeCondExp hm μ f g) (h' : IsRelativeCondExp hm μ f' g')
    (hf : SigmaIntegrable m f μ) (hf' : SigmaIntegrable m f' μ) :
    IsRelativeCondExp hm μ (f + f') (g + g') := by
  obtain ⟨g₀, hg₀, hgg₀⟩ := h.exists_finStronglyMeasurable_trim_ae_eq
  obtain ⟨g₀', hg₀', hgg₀'⟩ := h'.exists_finStronglyMeasurable_trim_ae_eq
  obtain ⟨C, hC, -, hCU, hfC⟩ := hf.exists_pairwise_disjoint_integrableOn hf'
  have hgC n := h.integrableOn (hC n) (hfC n).1
  have hg'C n := h'.integrableOn (hC n) (hfC n).2
  refine (isRelativeCondExp_iff_forall_subset_setIntegral_eq
    ⟨g₀ + g₀', hg₀.add hg₀', hgg₀.add hgg₀'⟩ hC hCU (fun n ↦ (hfC n).1.add (hfC n).2)
    fun n ↦ (hgC n).add (hg'C n)).2 fun n s hs hsC ↦ ?_
  simp only [Pi.add_apply]
  rw [integral_add ((hgC n).mono_set hsC) ((hg'C n).mono_set hsC),
    integral_add ((hfC n).1.mono_set hsC) ((hfC n).2.mono_set hsC),
    h.setIntegral_eq_of_integrableOn hs ((hfC n).1.mono_set hsC),
    h'.setIntegral_eq_of_integrableOn hs ((hfC n).2.mono_set hsC)]

/-- For `f` and `f'` σ-integrable with respect to `m`, the difference of relative conditional
expectations of `f` and `f'` is a relative conditional expectation of `f - f'`. Here `E` is
complete. -/
theorem sub (h : IsRelativeCondExp hm μ f g) (h' : IsRelativeCondExp hm μ f' g')
    (hf : SigmaIntegrable m f μ) (hf' : SigmaIntegrable m f' μ) :
    IsRelativeCondExp hm μ (f - f') (g - g') := by
  simpa only [sub_eq_add_neg] using h.add h'.neg hf hf'.neg

/-- **`Lᵖ` contraction.** If `E` is complete, the trimmed measure is σ-finite and `1 ≤ p ≤ ∞`, a
relative conditional expectation of `f` has `Lᵖ` seminorm at most that of `f`. The ambient measure
may be infinite, and `f` need not be integrable. -/
theorem eLpNorm_le [SigmaFinite (μ.trim hm)] {p : ℝ≥0∞} (hp : 1 ≤ p)
    (h : IsRelativeCondExp hm μ f g) : eLpNorm g p μ ≤ eLpNorm f p μ := by
  rcases eq_top_or_lt_top (eLpNorm f p μ) with hfp | hfp
  · simp [hfp]
  obtain ⟨A, hA, hAU, hfA⟩ := MemLp.sigmaIntegrable hm hp
    ((memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le hp).ne').2 hfp)
  -- On each piece of a disjoint cover on which `f` is integrable, `g` is Mathlib's conditional
  -- expectation of the restriction of `f`, which contracts `Lᵖ`.
  have hD : ∀ n, MeasurableSet[m] (disjointed A n) := MeasurableSet.disjointed hA
  have hpiece (n : ℕ) : eLpNorm g p (μ.restrict (disjointed A n)) ≤
      1 * eLpNorm f p (μ.restrict (disjointed A n)) := by
    rw [one_mul, ← eLpNorm_indicator_eq_eLpNorm_restrict (hm _ (hD n)).nullMeasurableSet,
      ← eLpNorm_indicator_eq_eLpNorm_restrict (hm _ (hD n)).nullMeasurableSet,
      eLpNorm_congr_ae (h.indicator_ae_eq_condExp (hD n)
        ((hfA n).mono_set (disjointed_subset A n)))]
    exact eLpNorm_condExp_le_eLpNorm _ hp
  have hsum : Measure.sum (fun n ↦ μ.restrict (disjointed A n)) = μ := by
    rw [← Measure.restrict_iUnion (disjoint_disjointed A) fun n ↦ hm _ (hD n),
      iUnion_disjointed, hAU, Measure.restrict_univ]
  simpa only [hsum, one_mul] using eLpNorm_sum_measure_le_mul_of_forall_le _ hpiece

/-- If the trimmed measure is σ-finite and `1 ≤ p ≤ ∞`, a relative conditional expectation of a
function in `Lᵖ` is in `Lᵖ`. Here `E` is complete. -/
theorem memLp [SigmaFinite (μ.trim hm)] {p : ℝ≥0∞} (hp : 1 ≤ p) (h : IsRelativeCondExp hm μ f g)
    (hf : MemLp f p μ) : MemLp g p μ :=
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  (memLp_iff_eLpNorm_of_ne_zero hp0).2
    ((h.eLpNorm_le hp).trans_lt ((memLp_iff_eLpNorm_of_ne_zero hp0).1 hf))

/-- **Set-integral contraction of `p`-th powers.** If the trimmed measure is σ-finite and
`1 ≤ p`, a relative conditional expectation `g` of an a.e. strongly measurable `f` satisfies
`∫⁻_s ‖g‖ₑ ^ p ≤ ∫⁻_s ‖f‖ₑ ^ p` on every `m`-measurable set `s`, so `‖g‖ₑ ^ p` is dominated by
`‖f‖ₑ ^ p` in the sense of set integrals at the level `m`. Here `E` is complete. -/
theorem setLIntegral_eNorm_rpow_le [SigmaFinite (μ.trim hm)] (h : IsRelativeCondExp hm μ f g)
    (hf : AEStronglyMeasurable f μ) {s : Set α} (hs : MeasurableSet[m] s) {p : ℝ} (hp : 1 ≤ p) :
    ∫⁻ x in s, ‖g x‖ₑ ^ p ∂μ ≤ ∫⁻ x in s, ‖f x‖ₑ ^ p ∂μ := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hle := (h.indicator hs).eLpNorm_le (p := ENNReal.ofReal p) (by simpa using hp)
  rw [eLpNorm_indicator_eq_eLpNorm_restrict (hm s hs).nullMeasurableSet,
    eLpNorm_indicator_eq_eLpNorm_restrict (hm s hs).nullMeasurableSet,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hp0) ENNReal.ofReal_ne_top
      (h.aestronglyMeasurable.mono hm).restrict,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hp0) ENNReal.ofReal_ne_top hf.restrict,
    ENNReal.toReal_ofReal hp0.le, ENNReal.rpow_le_rpow_iff (by positivity)] at hle
  exact hle

end IsRelativeCondExp

/-- Scaling the measure by a finite constant `c` does not change Mathlib's conditional expectation,
up to a null set for the scaled measure. No integrability, σ-finiteness or completeness is needed:
the two sides then take the same conventional values, and for `c = 0` every set is null. For `c = ∞`
the conditional expectation for `c • μ` is `0` by convention as soon as `μ ≠ 0`. -/
theorem _root_.MeasureTheory.condExp_smul_measure {c : ℝ≥0∞} (hc : c ≠ ∞) (f : α → E)
    (m : MeasurableSpace α) : (c • μ)[f | m] =ᵐ[c • μ] μ[f | m] := by
  rcases eq_or_ne c 0 with rfl | hc0
  · simp [Filter.EventuallyEq]
  by_cases hm : m ≤ m0
  swap
  · rw [condExp_of_not_le hm, condExp_of_not_le hm]
  by_cases hf : Integrable f μ
  swap
  · rw [condExp_of_not_integrable hf,
      condExp_of_not_integrable (mt (integrable_smul_measure hc0 hc).1 hf)]
  have hσ : SigmaFinite ((c • μ).trim hm) ↔ SigmaFinite (μ.trim hm) := by
    lift c to ℝ≥0 using hc
    rw [trim_smul, ← ENNReal.smul_def]
    refine ⟨fun h ↦ ?_, fun h ↦ inferInstance⟩
    rw [← inv_smul_smul₀ (ENNReal.coe_ne_zero.1 hc0) (μ.trim hm)]
    infer_instance
  by_cases hμ : SigmaFinite (μ.trim hm)
  swap
  · rw [condExp_of_not_sigmaFinite hm hμ, condExp_of_not_sigmaFinite hm (mt hσ.1 hμ)]
  have := hσ.2 hμ
  have hfc := hf.smul_measure hc
  by_cases hfm : StronglyMeasurable[m] f
  · rw [condExp_of_stronglyMeasurable hm hfm hf, condExp_of_stronglyMeasurable hm hfm hfc]
  by_cases hE : CompleteSpace E
  · exact ((hf.isRelativeCondExp_condExp (hm := hm)).smul_measure hc |>.ae_eq_condExp hfc).symm
  · exact (condExp_ae_eq_zero_of_not_completeSpace hE hfm).trans
      (Measure.smul_absolutelyContinuous.ae_eq
        (condExp_ae_eq_zero_of_not_completeSpace hE hfm).symm)

/-- The **conditional expectation of `f` glued along the cover `A`**: on the disjoint difference
`disjointed A n`, it is Mathlib's conditional expectation `μ[(A n).indicator f | m]`, and it
vanishes off `⋃ n, A n`. When `m ≤ m0`, the trimmed measure `μ.trim hm` is σ-finite, the sets `A n`
are `m`-measurable and cover the space up to a null set, and `f` is integrable on each of them, this
is a relative conditional expectation of `f` (`TauCeti.isRelativeCondExp_condExpOnCover`). It is
zero if either of the first two conditions fails. -/
noncomputable def condExpOnCover (m : MeasurableSpace α) {m0 : MeasurableSpace α}
    (μ : Measure[m0] α) (A : ℕ → Set α) (f : α → E) : α → E :=
  fun x ↦ ∑' n, (disjointed A n).indicator (μ[(A n).indicator f | m]) x

/-- On the `n`-th disjoint difference of the cover, the glued function is the conditional
expectation of the restriction of `f` to `A n`. -/
theorem condExpOnCover_eqOn_disjointed {A : ℕ → Set α} (n : ℕ) :
    EqOn (condExpOnCover m μ A f) (μ[(A n).indicator f | m]) (disjointed A n) := fun _ hx ↦
  (disjoint_disjointed A).tsum_indicator_apply_of_mem _ hx

/-- Off the union of the cover, the glued function vanishes. -/
theorem condExpOnCover_of_notMem {A : ℕ → Set α} {x : α} (hx : x ∉ ⋃ n, A n) :
    condExpOnCover m μ A f x = 0 := by
  rw [← iUnion_disjointed, mem_iUnion, not_exists] at hx
  simp [condExpOnCover, indicator_of_notMem (hx _)]

/-- The glued function is strongly `m`-measurable as soon as the sets of the cover are
`m`-measurable. -/
theorem stronglyMeasurable_condExpOnCover {A : ℕ → Set α} (hA : ∀ n, MeasurableSet[m] (A n)) :
    StronglyMeasurable[m] (condExpOnCover m μ A f) :=
  -- The measurable space is given explicitly, since instance synthesis would find `m0`.
  @StronglyMeasurable.hasSum _ _ _ m _ _ _ _ _ _ _ _ _
    (fun n ↦ stronglyMeasurable_condExp.indicator (MeasurableSet.disjointed hA n))
    fun x ↦ (disjoint_disjointed A).hasSum_indicator_apply _ x

/-- **Existence by gluing.** Let `μ.trim hm` be σ-finite and let `A n` be `m`-measurable sets, whose
union has null complement, on each of which `f` is integrable. Then the conditional expectation of
`f` glued along `A` is a relative conditional expectation of `f`. Here `E` is complete. -/
theorem isRelativeCondExp_condExpOnCover [CompleteSpace E] (hm : m ≤ m0) [SigmaFinite (μ.trim hm)]
    {A : ℕ → Set α} (hA : ∀ n, MeasurableSet[m] (A n)) (hA0 : μ (⋃ n, A n)ᶜ = 0)
    (hfA : ∀ n, IntegrableOn f (A n) μ) : IsRelativeCondExp hm μ f (condExpOnCover m μ A f) := by
  have hD := MeasurableSet.disjointed hA
  have hN := IntegrableOn.of_measure_zero (f := f) hA0
  -- Test on the sets `disjointed A n`, each enlarged by the null complement of the union.
  refine (isRelativeCondExp_iff_forall_subset_setIntegral_eq (A := fun n ↦
      disjointed A n ∪ (⋃ k, A k)ᶜ)
    ⟨_, (stronglyMeasurable_condExpOnCover hA).finStronglyMeasurable _, .rfl⟩
    (fun n ↦ (hD n).union (MeasurableSet.iUnion hA).compl)
    (by rw [← iUnion_union, iUnion_disjointed, union_compl_self])
    (fun n ↦ ((hfA n).mono_set (disjointed_subset A n)).union hN)
    fun n ↦ (integrable_condExp.integrableOn.congr_fun (condExpOnCover_eqOn_disjointed n).symm
      (hm _ (hD n))).union (.of_measure_zero hA0)).2 fun n s hs hsA ↦ ?_
  have hsD : (s ∩ disjointed A n : Set α) =ᵐ[μ] s := by
    filter_upwards [mem_ae_iff.2 hA0] with x hx
    exact ⟨And.left, fun h ↦ ⟨h, (hsA h).resolve_right (not_not.2 hx)⟩⟩
  have hs' := hs.inter (hD n)
  rw [← setIntegral_congr_set hsD, ← setIntegral_congr_set hsD, setIntegral_congr_fun (hm _ hs')
    ((condExpOnCover_eqOn_disjointed n).mono inter_subset_right),
    setIntegral_condExp hm ((hfA n).integrable_indicator (hm _ (hA n))) hs']
  exact setIntegral_congr_fun (hm _ hs') fun x hx ↦
    indicator_of_mem (disjointed_subset A n hx.2) f

/-- **Existence of relative conditional expectations.** If the trimmed measure `μ.trim hm` is
σ-finite, then every function that is σ-integrable with respect to `m` has a relative conditional
expectation. Here `E` is complete. -/
theorem SigmaIntegrable.exists_isRelativeCondExp [CompleteSpace E] (hm : m ≤ m0)
    [SigmaFinite (μ.trim hm)] (hf : SigmaIntegrable m f μ) : ∃ g, IsRelativeCondExp hm μ f g := by
  obtain ⟨A, hA, hAU, hfA⟩ := hf
  exact ⟨_, isRelativeCondExp_condExpOnCover hm hA (by simp [hAU]) hfA⟩

section IndicatorIdentities

variable [CompleteSpace E] {A B : ℕ → Set α}

/-- **Relative conditional expectations through indicator identities.** Let `μ.trim hm` be
σ-finite and let `A n` be `m`-measurable sets, whose union has null complement, on each of which
`f` is integrable. Then `g` is a relative conditional expectation of `f` if and only if, for every
`n`, the indicator of `g` on `A n` agrees almost everywhere with Mathlib's conditional
expectation of the indicator of `f` on `A n`. No measurability of `g` is assumed: the identities
force `g` to be `μ`-a.e. equal to a strongly `m`-measurable function. Here `E` is complete. -/
theorem isRelativeCondExp_iff_forall_indicator_ae_eq_condExp [SigmaFinite (μ.trim hm)]
    (hA : ∀ n, MeasurableSet[m] (A n)) (hA0 : μ (⋃ n, A n)ᶜ = 0)
    (hfA : ∀ n, IntegrableOn f (A n) μ) :
    IsRelativeCondExp hm μ f g ↔ ∀ n, (A n).indicator g =ᵐ[μ] μ[(A n).indicator f | m] := by
  refine ⟨fun h n ↦ h.indicator_ae_eq_condExp (hA n) (hfA n), fun hg ↦ ?_⟩
  -- Compare `g` with a relative conditional expectation `g'`, which exists, on each `A n`.
  obtain ⟨g', hg'⟩ :=
    (sigmaIntegrable_of_measure_compl_iUnion_eq_zero hA hA0 hfA).exists_isRelativeCondExp hm
  have hpiece (n : ℕ) : g' =ᵐ[μ.restrict (A n)] g :=
    (ae_eq_restrict_iff_indicator_ae_eq (hm _ (hA n))).2
      ((hg'.indicator_ae_eq_condExp (hA n) (hfA n)).trans (hg n).symm)
  have hμ : μ.restrict (⋃ n, A n) = μ := Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.2 hA0)
  refine hg'.congr_right ?_
  rw [← hμ]
  exact (ae_restrict_iUnion_iff _ _).2 hpiece

/-- **Uniqueness of solutions of the indicator identities, for any two covers.** Let `μ.trim hm` be
σ-finite and let `A n` and `B n` be two sequences of `m`-measurable sets, each with union of null
complement, on whose sets `f` is integrable. If `g` satisfies the indicator identities
`(A n).indicator g = μ[(A n).indicator f | m]` along `A` and `g'` the corresponding identities along
`B`, then `g` and `g'` agree almost everywhere. Here `E` is complete. -/
theorem ae_eq_of_forall_indicator_ae_eq_condExp (hm : m ≤ m0) [SigmaFinite (μ.trim hm)]
    (hA : ∀ n, MeasurableSet[m] (A n)) (hA0 : μ (⋃ n, A n)ᶜ = 0)
    (hfA : ∀ n, IntegrableOn f (A n) μ) (hB : ∀ n, MeasurableSet[m] (B n))
    (hB0 : μ (⋃ n, B n)ᶜ = 0) (hfB : ∀ n, IntegrableOn f (B n) μ)
    (hg : ∀ n, (A n).indicator g =ᵐ[μ] μ[(A n).indicator f | m])
    (hg' : ∀ n, (B n).indicator g' =ᵐ[μ] μ[(B n).indicator f | m]) : g =ᵐ[μ] g' :=
  ((isRelativeCondExp_iff_forall_indicator_ae_eq_condExp hA hA0 hfA).2 hg).ae_eq
    ((isRelativeCondExp_iff_forall_indicator_ae_eq_condExp hB hB0 hfB).2 hg')
    (sigmaIntegrable_of_measure_compl_iUnion_eq_zero hA hA0 hfA)

end IndicatorIdentities

/-- **Closedness under `Lᵖ` limits.** Let the trimmed measure `μ.trim hm` be σ-finite and
`1 ≤ p ≤ ∞`. If `g` is a relative conditional expectation of every `u n`, and the functions
`u n ∈ Lᵖ` converge in `Lᵖ` to `f ∈ Lᵖ`, then `g` is a relative conditional expectation of `f`. Here
`E` is complete. -/
theorem IsRelativeCondExp.of_tendsto_eLpNorm [CompleteSpace E] [SigmaFinite (μ.trim hm)]
    {p : ℝ≥0∞} (hp : 1 ≤ p) {u : ℕ → α → E} (h : ∀ n, IsRelativeCondExp hm μ (u n) g)
    (hu : ∀ n, MemLp (u n) p μ) (hf : MemLp f p μ)
    (hlim : Tendsto (fun n ↦ eLpNorm (u n - f) p μ) atTop (𝓝 0)) :
    IsRelativeCondExp hm μ f g := by
  obtain ⟨g', hg'⟩ := (hf.sigmaIntegrable hm hp).exists_isRelativeCondExp hm
  refine hg'.congr_right ?_
  -- `g - g'` is a relative conditional expectation of `u n - f`, so its `Lᵖ` seminorm is at most
  -- that of `u n - f`, which tends to zero.
  have hle (n : ℕ) : eLpNorm (g - g') p μ ≤ eLpNorm (u n - f) p μ :=
    ((h n).sub hg' ((hu n).sigmaIntegrable hm hp) (hf.sigmaIntegrable hm hp)).eLpNorm_le hp
  have h0 : eLpNorm (g - g') p μ = 0 := le_antisymm (ge_of_tendsto' hlim hle) bot_le
  rw [eLpNorm_eq_zero_iff (zero_lt_one.trans_le hp).ne'] at h0
  filter_upwards [h0] with x hx using (sub_eq_zero.1 hx).symm

section Partition

variable [CompleteSpace E] {ι : Type*} [Countable ι] {cell : α → ι}

omit [NormedSpace ℝ E] [CompleteSpace E] in
/-- For the σ-algebra of a countable partition into the fibres of `cell`, a function is σ-integrable
exactly when it is integrable on each fibre. -/
theorem sigmaIntegrable_comap_iff :
    SigmaIntegrable (MeasurableSpace.comap cell ⊤) f μ ↔ ∀ i, IntegrableOn f (cell ⁻¹' {i}) μ := by
  refine ⟨fun ⟨A, hA, hAU, hfA⟩ i ↦ ?_, fun hf ↦ ?_⟩
  · -- A cover set meeting a fibre is a union of fibres, so it contains the whole fibre.
    rcases (cell ⁻¹' {i}).eq_empty_or_nonempty with he | ⟨x, rfl : cell x = i⟩
    · simp [he]
    obtain ⟨n, hn⟩ := mem_iUnion.1 (hAU ▸ mem_univ x)
    exact (hfA n).mono_set ((hA n).preimage_singleton_subset_of_comap hn)
  · -- Enumerate the fibres through an injection `ι → ℕ`.
    obtain ⟨e, he⟩ := Countable.exists_injective_nat ι
    refine ⟨fun n ↦ cell ⁻¹' (e ⁻¹' {n}), fun n ↦ ⟨_, trivial, rfl⟩,
      eq_univ_of_forall fun x ↦ mem_iUnion.2 ⟨e (cell x), rfl⟩, fun n ↦ ?_⟩
    rcases (subsingleton_singleton (a := n)).preimage he |>.eq_empty_or_singleton with h | ⟨i, h⟩
    · simp [h]
    · simpa only [h] using hf i

/-- The average of `f` over the fibre of each point is a relative conditional expectation of `f` for
the σ-algebra of the fibres of `cell`, if `f` has integral zero on every fibre of infinite measure.
Here there are countably many fibres and `E` is complete. -/
private theorem isRelativeCondExp_setAverage_fiber (hm : MeasurableSpace.comap cell ⊤ ≤ m0)
    (hzero : ∀ i, μ (cell ⁻¹' {i}) = ∞ → ∫ x in cell ⁻¹' {i}, f x ∂μ = 0) :
    IsRelativeCondExp hm μ f fun x ↦ ⨍ y in cell ⁻¹' {cell x}, f y ∂μ := by
  set F : ι → E := fun i ↦ ⨍ y in cell ⁻¹' {i}, f y ∂μ
  have hA (i : ι) : MeasurableSet[MeasurableSpace.comap cell ⊤] (cell ⁻¹' {i}) :=
    ⟨{i}, trivial, rfl⟩
  have hAU : ⋃ i, cell ⁻¹' {i} = univ := by ext; simp
  have hF (i : ι) (hi : μ (cell ⁻¹' {i}) = ∞) : F i = 0 := by
    simp [F, setAverage_eq, measureReal_def, hi]
  refine ⟨⟨_, finStronglyMeasurable_comp_of_forall_measure_fiber_eq_top hm hF, .rfl⟩,
    fun s hs hfs hFs ↦ ?_⟩
  obtain ⟨S, -, rfl⟩ := id hs
  -- Split the integrals over `cell ⁻¹' S` along the fibres.
  have hsplit (u : α → E) (hu : IntegrableOn u (cell ⁻¹' S) μ) :
      ∫ x in cell ⁻¹' S, u x ∂μ = ∑' i, ∫ x in cell ⁻¹' S ∩ cell ⁻¹' {i}, u x ∂μ := by
    have hSU : cell ⁻¹' S = ⋃ i, cell ⁻¹' S ∩ cell ⁻¹' {i} := by
      rw [← inter_iUnion, hAU, inter_univ]
    conv_lhs => rw [hSU]
    exact integral_iUnion (fun i ↦ hm _ (hs.inter (hA i)))
      (fun i j hij ↦ ((disjoint_singleton.2 hij).preimage cell).mono inter_subset_right
        inter_subset_right) (hSU ▸ hu)
  rw [hsplit _ hFs, hsplit f hfs]
  refine tsum_congr fun i ↦ ?_
  by_cases hiS : i ∈ S
  · rw [inter_eq_right.2 fun x hx ↦ by simp_all, setIntegral_congr_fun (hm _ (hA i))
      (fun x hx ↦ by simp_all : EqOn (fun x ↦ F (cell x)) (fun _ ↦ F i) _), setIntegral_const]
    -- The average over a fibre, times its measure, is the integral over it.
    rcases eq_or_ne (μ (cell ⁻¹' {i})) ∞ with hi | hi
    · rw [hF i hi, smul_zero, hzero i hi]
    · exact measure_smul_setAverage f hi
  · have hsub : cell ⁻¹' S ∩ cell ⁻¹' {i} = ∅ :=
      eq_empty_of_forall_notMem fun x ⟨hxS, hxi⟩ ↦ hiS (mem_singleton_iff.1 hxi ▸ hxS)
    simp [hsub]

/-- **Relative conditional expectations for a countable partition.** Let the sub-σ-algebra be
generated by the countable partition of the space into the fibres of `cell`, and let `f` be
integrable on each fibre. Then `f` has a relative conditional expectation `g` exactly when `f` has
integral zero on every fibre of infinite measure, and then `g` is almost everywhere the average of
`f` over the fibre of each point. This average is zero on the fibres of infinite measure. Here `E`
is complete. -/
theorem isRelativeCondExp_comap_iff (hm : MeasurableSpace.comap cell ⊤ ≤ m0)
    (hf : ∀ i, IntegrableOn f (cell ⁻¹' {i}) μ) :
    IsRelativeCondExp hm μ f g ↔
      (∀ i, μ (cell ⁻¹' {i}) = ∞ → ∫ x in cell ⁻¹' {i}, f x ∂μ = 0) ∧
        g =ᵐ[μ] fun x ↦ ⨍ y in cell ⁻¹' {cell x}, f y ∂μ := by
  refine ⟨fun h ↦ ?_, fun ⟨hzero, hgF⟩ ↦
    (isRelativeCondExp_setAverage_fiber hm hzero).congr_right hgF.symm⟩
  obtain ⟨g₀, hg₀, hgg₀⟩ := h.exists_finStronglyMeasurable_trim_ae_eq
  -- On a fibre of infinite measure `g` vanishes, so the integral of `f` over it is zero.
  have hzero (i : ι) (hi : μ (cell ⁻¹' {i}) = ∞) : ∫ x in cell ⁻¹' {i}, f x ∂μ = 0 := by
    rw [← h.setIntegral_eq_of_integrableOn ⟨{i}, trivial, rfl⟩ (hf i),
      integral_congr_ae ((hgg₀.filter_mono ae_restrict_le).trans
        (ae_eq_zero_restrict_fiber_of_measure_eq_top hm hg₀ hi)), Pi.zero_def, integral_zero]
  exact ⟨hzero, h.ae_eq (isRelativeCondExp_setAverage_fiber hm hzero)
    (sigmaIntegrable_comap_iff.2 hf)⟩

end Partition

end IsRelativeCondExp

section Order

variable {m m0 : MeasurableSpace α} {μ : Measure α} [NormedSpace ℝ E] [CompleteSpace E]
  {hm : m ≤ m0}

namespace IsRelativeCondExp

/-- **Order preservation.** Let `E` be an ordered Banach space with closed positive cone. If
`f ≤ h` almost everywhere, both functions are σ-integrable with respect to `m` and `g` and `k` are
relative conditional expectations of `f` and `h`, then `g ≤ k` almost everywhere. The trimmed
measure `μ.trim hm` need not be σ-finite. -/
theorem ae_le [PartialOrder E] [ClosedIciTopology E] [IsOrderedAddMonoid E] [IsOrderedModule ℝ E]
    {f h g k : α → E} (hg : IsRelativeCondExp hm μ f g) (hk : IsRelativeCondExp hm μ h k)
    (hf : SigmaIntegrable m f μ) (hh : SigmaIntegrable m h μ) (hfh : f ≤ᵐ[μ] h) : g ≤ᵐ[μ] k := by
  obtain ⟨C, hC, -, hCU, hfhC⟩ := hf.exists_pairwise_disjoint_integrableOn hh
  -- On each piece `C n`, `g` and `k` are conditional expectations on `L¹(μ)`, which is monotone.
  have H (n : ℕ) : ∀ᵐ x ∂μ, x ∈ C n → g x ≤ k x := by
    have hfC := (hfhC n).1.integrable_indicator (hm _ (hC n))
    have hhC := (hfhC n).2.integrable_indicator (hm _ (hC n))
    have hgC := hg.integrableOn (hC n) (hfhC n).1
    have hkC := hk.integrableOn (hC n) (hfhC n).2
    have hle : hfC.toL1 _ ≤ hhC.toL1 _ := (Lp.coeFn_le _ _).1 <|
      EventuallyLE.congr (hfh.mono fun _ hx ↦ indicator_le_indicator hx)
        hfC.coeFn_toL1.symm hhC.coeFn_toL1.symm
    replace hle := condExpL1Proj_mono (hm := hm) hle
    rw [← hg.toL1_indicator_eq_condExpL1Proj (hC n) (hfhC n).1 hgC,
      ← hk.toL1_indicator_eq_condExpL1Proj (hC n) (hfhC n).2 hkC, ← Lp.coeFn_le] at hle
    filter_upwards [hle, (hgC.integrable_indicator (hm _ (hC n))).coeFn_toL1,
      (hkC.integrable_indicator (hm _ (hC n))).coeFn_toL1] with x h₁ h₂ h₃ hx
    rwa [h₂, h₃, indicator_of_mem hx, indicator_of_mem hx] at h₁
  filter_upwards [ae_all_iff.2 H] with x hx
  obtain ⟨n, hn⟩ := mem_iUnion.1 (hCU ▸ mem_univ x)
  exact hx n hn

/-- **Positivity.** A relative conditional expectation of an almost everywhere nonnegative function
with values in an ordered Banach space with closed positive cone that is σ-integrable with respect
to `m` is almost everywhere nonnegative. -/
theorem ae_nonneg [PartialOrder E] [ClosedIciTopology E] [IsOrderedAddMonoid E]
    [IsOrderedModule ℝ E] {f g : α → E} (hg : IsRelativeCondExp hm μ f g)
    (hf : SigmaIntegrable m f μ) (hf0 : 0 ≤ᵐ[μ] f) : 0 ≤ᵐ[μ] g :=
  isRelativeCondExp_zero.ae_le hg (integrable_zero α E μ).sigmaIntegrable hf hf0

/-- **Agreement with the nonnegative conditional expectation.** If `μ.trim hm` is σ-finite, a
relative conditional expectation `g` of an almost everywhere nonnegative real function `f` that is
σ-integrable with respect to `m` agrees almost everywhere, read in `ℝ≥0∞`, with Mathlib's
conditional expectation `MeasureTheory.condLExp` of `f`. -/
theorem ofReal_ae_eq_condLExp [SigmaFinite (μ.trim hm)] {f g : α → ℝ}
    (hg : IsRelativeCondExp hm μ f g) (hf : SigmaIntegrable m f μ) (hf0 : 0 ≤ᵐ[μ] f) :
    (fun x ↦ ENNReal.ofReal (g x)) =ᵐ[μ] μ⁻[fun x ↦ ENNReal.ofReal (f x) | m] := by
  obtain ⟨g₀, hg₀, hgg₀⟩ := hg.exists_finStronglyMeasurable_trim_ae_eq
  have hg0 : 0 ≤ᵐ[μ] g := hg.ae_nonneg hf hf0
  obtain ⟨C, hC, hCd, hCU, hfgC⟩ := hf.exists_pairwise_disjoint_integrableOn hg.sigmaIntegrable
  refine (hgg₀.fun_comp ENNReal.ofReal).trans <| ae_eq_condLExp hm μ _
    (ENNReal.measurable_ofReal.comp hg₀.stronglyMeasurable.measurable) fun s hs ↦ ?_
  -- Both set integrals split over the disjoint cover, on whose pieces `f` and `g` are integrable.
  have hsC : ∀ n, MeasurableSet (s ∩ C n) := fun n ↦ hm _ (hs.inter (hC n))
  have hdisj : Pairwise (Disjoint on fun n ↦ s ∩ C n) := fun i j hij ↦
    (hCd hij).mono inter_subset_right inter_subset_right
  have hsU : s = ⋃ n, s ∩ C n := by rw [← inter_iUnion, hCU, inter_univ]
  have hg₀s : ∫⁻ x in s, (ENNReal.ofReal ∘ g₀) x ∂μ = ∫⁻ x in s, ENNReal.ofReal (g x) ∂μ :=
    lintegral_congr_ae (ae_restrict_of_ae (hgg₀.mono fun x hx ↦ by simp [hx]))
  rw [hg₀s, hsU, lintegral_iUnion hsC hdisj, lintegral_iUnion hsC hdisj]
  refine tsum_congr fun n ↦ ?_
  have hfs := (hfgC n).1.mono_set (inter_subset_right (s := s))
  have hgs := (hfgC n).2.mono_set (inter_subset_right (s := s))
  rw [← ofReal_integral_eq_lintegral_ofReal hgs (ae_restrict_of_ae hg0),
    ← ofReal_integral_eq_lintegral_ofReal hfs (ae_restrict_of_ae hf0),
    hg.setIntegral_eq (hs.inter (hC n)) hfs hgs]

/-- **Norm inequality.** If `f` is σ-integrable with respect to `m`, `g` is a relative conditional
expectation of `f` and `k` one of `‖f‖`, then `‖g‖ ≤ k` almost everywhere. The trimmed measure
`μ.trim hm` need not be σ-finite. Here `E` is complete. -/
theorem ae_norm_le {f g : α → E} {k : α → ℝ} (hg : IsRelativeCondExp hm μ f g)
    (hk : IsRelativeCondExp hm μ (fun x ↦ ‖f x‖) k) (hf : SigmaIntegrable m f μ) :
    ∀ᵐ x ∂μ, ‖g x‖ ≤ k x := by
  obtain ⟨A, hA, hAU, hfA⟩ := hf
  -- On a piece `A n` where `f` is integrable, `g` and `k` are the conditional expectations of `f`
  -- and `‖f‖` on `L¹(μ)`, so this is the modulus inequality there.
  have h (n : ℕ) : ∀ᵐ x ∂μ, x ∈ A n → ‖g x‖ ≤ k x := by
    have hfA' : IntegrableOn (fun x ↦ ‖f x‖) (A n) μ := (hfA n).norm
    have hgA := hg.integrableOn (hA n) (hfA n)
    have hkA := hk.integrableOn (hA n) hfA'
    have hle := normLp_condExpL1Proj_le (hm := hm)
      (((hfA n).integrable_indicator (hm _ (hA n))).toL1 _)
    have hnorm : Lp.normLp (((hfA n).integrable_indicator (hm _ (hA n))).toL1 _) =
        (hfA'.integrable_indicator (hm _ (hA n))).toL1 _ := by
      rw [Lp.normLp_toL1, Integrable.toL1_eq_toL1_iff]
      exact ae_of_all _ fun x ↦ norm_indicator_eq_indicator_norm _ _
    rw [hnorm, ← hg.toL1_indicator_eq_condExpL1Proj (hA n) (hfA n) hgA,
      ← hk.toL1_indicator_eq_condExpL1Proj (hA n) hfA' hkA, Lp.normLp_toL1,
      ← Lp.coeFn_le] at hle
    filter_upwards [hle, Integrable.coeFn_toL1 (hgA.integrable_indicator (hm _ (hA n))).norm,
      Integrable.coeFn_toL1 (hkA.integrable_indicator (hm _ (hA n)))] with x h₁ h₂ h₃ hx
    rwa [h₂, h₃, indicator_of_mem hx, indicator_of_mem hx] at h₁
  filter_upwards [ae_all_iff.2 h] with x hx
  obtain ⟨n, hn⟩ := mem_iUnion.1 (hAU ▸ mem_univ x)
  exact hx n hn

/-- **Measurable norm bounds.** Let `μ.trim hm` be σ-finite. If `f` is almost everywhere strongly
measurable and `‖f‖ ≤ r` almost everywhere for a real function `r` that is almost everywhere
strongly `m`-measurable, then every relative conditional expectation `g` of `f` satisfies `‖g‖ ≤ r`
almost everywhere. Here `E` is complete. -/
theorem ae_norm_le_of_ae_norm_le [SigmaFinite (μ.trim hm)] {f g : α → E} {r : α → ℝ}
    (h : IsRelativeCondExp hm μ f g) (hf : AEStronglyMeasurable f μ)
    (hr : AEStronglyMeasurable[m] r μ) (hfr : ∀ᵐ x ∂μ, ‖f x‖ ≤ r x) :
    ∀ᵐ x ∂μ, ‖g x‖ ≤ r x := by
  have hrσ := hr.sigmaIntegrable hm
  have hfσ := hrσ.mono' hf hfr
  -- Compare `g` with a relative conditional expectation `k` of `‖f‖`, and `k` with `r`.
  obtain ⟨k, hk⟩ := SigmaIntegrable.exists_isRelativeCondExp (E := ℝ) hm hfσ.norm
  filter_upwards [h.ae_norm_le hk hfσ,
    hk.ae_le (hrσ.isRelativeCondExp_self hr) hfσ.norm hrσ hfr] with x h₁ h₂
  exact h₁.trans h₂

/-- **Conditional monotone convergence.** Let `f n` be an almost everywhere increasing sequence of
almost everywhere strongly measurable real functions converging almost everywhere to `F`, where
`f 0` and `F` are σ-integrable with respect to `m`. If `g n` is a relative conditional expectation
of `f n` and `G` one of `F`, then almost everywhere `g n` increases to `G`. The trimmed measure
`μ.trim hm` need not be σ-finite. -/
theorem ae_monotone_and_tendsto_of_monotone {f g : ℕ → α → ℝ} {F G : α → ℝ}
    (hG : IsRelativeCondExp hm μ F G) (hg : ∀ n, IsRelativeCondExp hm μ (f n) (g n))
    (hfm : ∀ n, AEStronglyMeasurable (f n) μ) (hf0 : SigmaIntegrable m (f 0) μ)
    (hF : SigmaIntegrable m F μ) (hmono : ∀ᵐ x ∂μ, Monotone fun n ↦ f n x)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ f n x) atTop (𝓝 (F x))) :
    ∀ᵐ x ∂μ, Monotone (fun n ↦ g n x) ∧ Tendsto (fun n ↦ g n x) atTop (𝓝 (G x)) := by
  obtain ⟨C, hC, -, hCU, hC0⟩ := hf0.exists_pairwise_disjoint_integrableOn hF
  have hfle (n : ℕ) : f 0 ≤ᵐ[μ] f n ∧ f n ≤ᵐ[μ] F :=
    ⟨hmono.mono fun x hx ↦ hx (Nat.zero_le n),
      (hmono.and hlim).mono fun x hx ↦ hx.1.ge_of_tendsto hx.2 n⟩
  -- Every `f n` is integrable on each piece of the common cover of `f 0` and `F`.
  have hfC (n j : ℕ) : IntegrableOn (f n) (C j) μ :=
    integrable_of_le_of_le (hfm n).restrict (ae_restrict_of_ae (hfle n).1)
      (ae_restrict_of_ae (hfle n).2) (hC0 j).1 (hC0 j).2
  have hfσ (n : ℕ) : SigmaIntegrable m (f n) μ := ⟨C, hC, hCU, hfC n⟩
  -- By order preservation, `g n` increases and stays below `G`.
  have hgmono : ∀ᵐ x ∂μ, Monotone fun n ↦ g n x := by
    have : ∀ᵐ x ∂μ, ∀ n, g n x ≤ g (n + 1) x := ae_all_iff.2 fun n ↦
      (hg n).ae_le (hg (n + 1)) (hfσ n) (hfσ (n + 1)) (hmono.mono fun x hx ↦ hx n.le_succ)
    filter_upwards [this] with x hx using monotone_nat_of_le_succ hx
  have hgG : ∀ᵐ x ∂μ, ∀ n, g n x ≤ G x :=
    ae_all_iff.2 fun n ↦ (hg n).ae_le hG (hfσ n) hF (hfle n).2
  -- So `g n` converges almost everywhere to its supremum `L ≤ G`.
  set L : α → ℝ := fun x ↦ ⨆ n, g n x
  have hgL : ∀ᵐ x ∂μ, Tendsto (fun n ↦ g n x) atTop (𝓝 (L x)) := by
    filter_upwards [hgmono, hgG] with x hx hxG
    exact tendsto_atTop_ciSup hx ⟨G x, forall_mem_range.2 hxG⟩
  have hLG : L ≤ᵐ[μ] G := by
    filter_upwards [hgG] with x hxG using ciSup_le hxG
  -- On each piece, `L` and `G` have the same integral, the limit of `∫ g n = ∫ f n`.
  have hGL (j : ℕ) : G =ᵐ[μ.restrict (C j)] L := by
    have hgC (n : ℕ) := (hg n).integrableOn (hC j) (hfC n j)
    have hGC := hG.integrableOn (hC j) (hC0 j).2
    have hLC : IntegrableOn L (C j) μ := integrable_of_le_of_le
      (aestronglyMeasurable_of_tendsto_ae _ (fun n ↦ (hgC n).1) (ae_restrict_of_ae hgL))
      (ae_restrict_of_ae ((hgmono.and hgL).mono fun x hx ↦ hx.1.ge_of_tendsto hx.2 0))
      (ae_restrict_of_ae hLG) (hgC 0) hGC
    have hfg : (fun n ↦ ∫ x in C j, g n x ∂μ) = fun n ↦ ∫ x in C j, f n x ∂μ :=
      funext fun n ↦ (hg n).setIntegral_eq_of_integrableOn (hC j) (hfC n j)
    have hint : ∫ x in C j, L x ∂μ = ∫ x in C j, G x ∂μ := by
      refine tendsto_nhds_unique (integral_tendsto_of_tendsto_of_monotone hgC hLC
        (ae_restrict_of_ae hgmono) (ae_restrict_of_ae hgL)) ?_
      rw [hfg, hG.setIntegral_eq_of_integrableOn (hC j) (hC0 j).2]
      exact integral_tendsto_of_tendsto_of_monotone (fun n ↦ hfC n j) (hC0 j).2
        (ae_restrict_of_ae hmono) (ae_restrict_of_ae hlim)
    exact ((integral_eq_iff_of_ae_le hLC hGC (ae_restrict_of_ae hLG)).1 hint).symm
  have hGL' : G =ᵐ[μ] L := by
    rw [← Measure.restrict_univ (μ := μ), ← hCU]
    exact (ae_restrict_iUnion_iff _ _).2 hGL
  filter_upwards [hgmono, hgL, hGL'] with x hx hxL hxG
  exact ⟨hx, hxG ▸ hxL⟩

/-- **Conditional Jensen inequality.** Let `μ.trim hm` be σ-finite and let `φ : E → ℝ` be convex
and lower semicontinuous on a closed set `s` containing almost every value of `f`. If `f` and
`φ ∘ f` are σ-integrable with respect to `m`, `g` is a relative conditional expectation of `f` and
`k` one of `φ ∘ f`, then `φ ∘ g ≤ k` almost everywhere. Here `E` is complete. -/
theorem ae_comp_le_of_convexOn [SigmaFinite (μ.trim hm)] {f g : α → E} {k : α → ℝ} {φ : E → ℝ}
    {s : Set E} (hg : IsRelativeCondExp hm μ f g) (hk : IsRelativeCondExp hm μ (φ ∘ f) k)
    (hφ_cvx : ConvexOn ℝ s φ) (hφ_cont : LowerSemicontinuousOn φ s) (hfs : ∀ᵐ x ∂μ, f x ∈ s)
    (hs : IsClosed s) (hf : SigmaIntegrable m f μ) (hφf : SigmaIntegrable m (φ ∘ f) μ) :
    φ ∘ g ≤ᵐ[μ] k := by
  obtain ⟨C, hC, -, hCU, hfC⟩ := hf.exists_pairwise_disjoint_integrableOn hφf
  rw [← Measure.restrict_univ (μ := μ), ← hCU, EventuallyLE, ae_restrict_iUnion_iff]
  intro n
  -- On `C n`, both relative expectations are conditional expectations for the restricted measure.
  have : SigmaFinite ((μ.restrict (C n)).trim hm) := by
    rw [← restrict_trim hm μ (hC n)]
    infer_instance
  filter_upwards [(hg.restrict (hC n)).ae_eq_condExp (hfC n).1,
    (hk.restrict (hC n)).ae_eq_condExp (hfC n).2,
    hφ_cvx.map_condExp_le hm hφ_cont (ae_restrict_of_ae hfs) hs (hfC n).1 (hfC n).2]
    with x h₁ h₂ h₃
  simpa only [Function.comp_apply, h₁, h₂] using h₃

/-- **Conditional Fatou lemma.** Let `μ.trim hm` be σ-finite and let `f n` be almost everywhere
nonnegative real functions, σ-integrable with respect to `m`, with relative conditional
expectations `g n`. If `F` is σ-integrable with respect to `m` with relative conditional expectation
`G`, and `F ≤ liminf f n` almost everywhere in `ℝ≥0∞`, then `G ≤ liminf g n` almost everywhere in
`ℝ≥0∞`. -/
theorem ae_ofReal_le_liminf [SigmaFinite (μ.trim hm)] {f g : ℕ → α → ℝ} {F G : α → ℝ}
    (hG : IsRelativeCondExp hm μ F G) (hg : ∀ n, IsRelativeCondExp hm μ (f n) (g n))
    (hf : ∀ n, SigmaIntegrable m (f n) μ) (hF : SigmaIntegrable m F μ) (hf0 : ∀ n, 0 ≤ᵐ[μ] f n)
    (hFf : ∀ᵐ x ∂μ, ENNReal.ofReal (F x) ≤ liminf (fun n ↦ ENNReal.ofReal (f n x)) atTop) :
    ∀ᵐ x ∂μ, ENNReal.ofReal (G x) ≤ liminf (fun n ↦ ENNReal.ofReal (g n x)) atTop := by
  -- The tail infima `h n` of `f`, capped by the positive part `F'` of `F`, increase to `F'`.
  set F' : α → ℝ := fun x ↦ max (F x) 0
  set h : ℕ → α → ℝ := fun n x ↦ min (F' x) (⨅ k, f (n + k) x)
  have hf0' : ∀ᵐ x ∂μ, ∀ n, 0 ≤ f n x := ae_all_iff.2 hf0
  have hbdd {x : α} (hx : ∀ n, 0 ≤ f n x) : BddBelow (range fun n ↦ f n x) :=
    ⟨0, forall_mem_range.2 hx⟩
  have hF'σ : SigmaIntegrable m F' μ := hF.norm.mono'
    (hF.aestronglyMeasurable.aemeasurable.max aemeasurable_const).aestronglyMeasurable
    (ae_of_all _ fun x ↦ (Real.norm_of_nonneg (le_max_right _ _)).trans_le
      (max_le (Real.le_norm_self _) (norm_nonneg _)))
  have hh0 : ∀ᵐ x ∂μ, ∀ n, 0 ≤ h n x := hf0'.mono fun x hx n ↦
    le_min (le_max_right _ _) (Real.iInf_nonneg fun k ↦ hx (n + k))
  have hhσ (n : ℕ) : SigmaIntegrable m (h n) μ := hF'σ.mono'
    (hF'σ.aestronglyMeasurable.aemeasurable.min (AEMeasurable.iInf fun k ↦
      (hf (n + k)).aestronglyMeasurable.aemeasurable)).aestronglyMeasurable
    (hh0.mono fun x hx ↦ (Real.norm_of_nonneg (hx n)).trans_le (min_le_left _ _))
  have hhf : ∀ᵐ x ∂μ, ∀ n k, h n x ≤ f (n + k) x := hf0'.mono fun x hx n k ↦
    (min_le_right _ _).trans (ciInf_le ((hbdd hx).mono (range_comp_subset_range _ _)) k)
  have hmono : ∀ᵐ x ∂μ, Monotone fun n ↦ h n x := hf0'.mono fun x hx _ _ hmn ↦
    min_le_min le_rfl ((hbdd hx).monotone_ciInf_add hmn)
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ h n x) atTop (𝓝 (F' x)) := by
    filter_upwards [hFf, hh0] with x hxF hx0
    -- In `ℝ≥0∞`, the tail infima increase to `liminf f n ≥ F'`.
    have hmono' := (OrderBot.bddBelow (range fun n ↦ ENNReal.ofReal (f n x))).monotone_ciInf_add
    have hF'le : ENNReal.ofReal (F' x) ≤ ⨆ n, ⨅ k, ENNReal.ofReal (f (n + k) x) := by
      rw [liminf_eq_iSup_iInf_of_nat' (u := fun n ↦ ENNReal.ofReal (f n x))] at hxF
      simpa [F', ENNReal.ofReal_max, add_comm] using hxF
    have hten : Tendsto (fun n ↦ ENNReal.ofReal (h n x)) atTop (𝓝 (ENNReal.ofReal (F' x))) := by
      have := (tendsto_const_nhds (x := ENNReal.ofReal (F' x))).min (tendsto_atTop_iSup hmono')
      rw [min_eq_left hF'le] at this
      exact this.congr fun n ↦ by rw [ENNReal.ofReal_min, ENNReal.ofReal_iInf]
    have := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp hten
    rw [ENNReal.toReal_ofReal (le_max_right _ _)] at this
    exact this.congr fun n ↦ ENNReal.toReal_ofReal (hx0 n)
  -- By conditional monotone convergence, the expectations `H n` of `h n` increase to an
  -- expectation `G'` of `F'`, and `H n ≤ g (k + n)` by order preservation.
  obtain ⟨G', hG'⟩ := hF'σ.exists_isRelativeCondExp hm
  choose H hH using fun n ↦ (hhσ n).exists_isRelativeCondExp hm
  have hHG' := ae_monotone_and_tendsto_of_monotone hG' hH (fun n ↦ (hhσ n).aestronglyMeasurable)
    (hhσ 0) hF'σ hmono hlim
  have hHg : ∀ᵐ x ∂μ, ∀ n k, H n x ≤ g (n + k) x := ae_all_iff.2 fun n ↦ ae_all_iff.2 fun k ↦
    (hH n).ae_le (hg (n + k)) (hhσ n) (hf (n + k)) (hhf.mono fun x hx ↦ hx n k)
  have hGG' : G ≤ᵐ[μ] G' := hG.ae_le hG' hF hF'σ (ae_of_all _ fun x ↦ le_max_left _ _)
  filter_upwards [hHG', hHg, hGG'] with x hx hxg hxG
  rw [liminf_eq_iSup_iInf_of_nat' (u := fun n ↦ ENNReal.ofReal (g n x))]
  exact (ENNReal.ofReal_le_ofReal hxG).trans <| le_of_tendsto'
    ((ENNReal.continuous_ofReal.tendsto _).comp hx.2) fun n ↦
      le_iSup_of_le n <| le_iInf fun k ↦
        ENNReal.ofReal_le_ofReal ((hxg n k).trans_eq (by rw [add_comm]))

/-- **Conditional dominated convergence.** Let `μ.trim hm` be σ-finite and let `f n` be almost
everywhere strongly measurable functions converging almost everywhere to `F`, with
`‖f n‖ ≤ bound` almost everywhere for a real function `bound` that is σ-integrable with respect to
`m`. If `g n` is a relative conditional expectation of `f n` and `G` one of `F`, then `g n`
converges almost everywhere to `G`. Here `E` is complete. -/
theorem ae_tendsto_of_dominated_convergence [SigmaFinite (μ.trim hm)] {f g : ℕ → α → E}
    {F G : α → E} {bound : α → ℝ} (hG : IsRelativeCondExp hm μ F G)
    (hg : ∀ n, IsRelativeCondExp hm μ (f n) (g n)) (hfm : ∀ n, AEStronglyMeasurable (f n) μ)
    (hbound : SigmaIntegrable m bound μ) (hfb : ∀ n, ∀ᵐ x ∂μ, ‖f n x‖ ≤ bound x)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ f n x) atTop (𝓝 (F x))) :
    ∀ᵐ x ∂μ, Tendsto (fun n ↦ g n x) atTop (𝓝 (G x)) := by
  -- the good set, where the domination and the convergence hold
  set P : α → Prop := fun x ↦ (∀ n, ‖f n x‖ ≤ bound x) ∧ Tendsto (fun n ↦ f n x) atTop (𝓝 (F x))
  have hP : ∀ᵐ x ∂μ, P x := (ae_all_iff.2 hfb).and hlim
  have hFb {x : α} (hx : P x) : ‖F x‖ ≤ bound x := le_of_tendsto' hx.2.norm hx.1
  have hFm : AEStronglyMeasurable F μ := aestronglyMeasurable_of_tendsto_ae _ hfm hlim
  have hfF {x : α} (hx : P x) (n : ℕ) : ‖f n x - F x‖ ≤ 2 * bound x := by
    linarith [norm_sub_le (f n x) (F x), hx.1 n, hFb hx]
  have h2b : SigmaIntegrable m (fun x ↦ 2 * bound x) μ := hbound.smul (2 : ℝ)
  -- The tail suprema `D N` of `‖f n - F‖` decrease to `0` and are dominated by `2 * bound`.
  set D : ℕ → α → ℝ := fun N x ↦ ⨆ j, ‖f (N + j) x - F x‖
  have hD0 (N : ℕ) (x : α) : 0 ≤ D N x := Real.iSup_nonneg fun _ ↦ norm_nonneg _
  have hbdd {x : α} (hx : P x) : BddAbove (range fun n ↦ ‖f n x - F x‖) :=
    ⟨2 * bound x, forall_mem_range.2 (hfF hx)⟩
  have hDσ (N : ℕ) : SigmaIntegrable m (-D N) μ := h2b.mono'
    (AEMeasurable.iSup fun j ↦ ((hfm (N + j)).sub hFm).norm.aemeasurable).aestronglyMeasurable.neg
    (hP.mono fun x hx ↦ by
      rw [Pi.neg_apply, norm_neg, Real.norm_of_nonneg (hD0 N x)]
      exact ciSup_le fun j ↦ hfF hx (N + j))
  have hmono : ∀ᵐ x ∂μ, Monotone fun N ↦ (-D N) x := hP.mono fun x hx _ _ hmn ↦
    neg_le_neg ((hbdd hx).antitone_ciSup_add hmn)
  have hDlim : ∀ᵐ x ∂μ, Tendsto (fun N ↦ (-D N) x) atTop (𝓝 ((0 : α → ℝ) x)) :=
    hP.mono fun x hx ↦ by simpa using hx.2.tendsto_iSup_norm_add_sub.neg
  -- By conditional monotone convergence, the expectations `-K N` of `D N` decrease to `0`.
  choose K hK using fun N ↦ (hDσ N).exists_isRelativeCondExp hm
  have hKlim := ae_monotone_and_tendsto_of_monotone isRelativeCondExp_zero hK
    (fun N ↦ (hDσ N).aestronglyMeasurable) (hDσ 0) (integrable_zero α ℝ μ).sigmaIntegrable
    hmono hDlim
  -- The norm inequality and order preservation give `‖g N - G‖ ≤ -K N`.
  have hgG (N : ℕ) : ∀ᵐ x ∂μ, ‖g N x - G x‖ ≤ -K N x := by
    have hσ : SigmaIntegrable m (f N - F) μ :=
      h2b.mono' ((hfm N).sub hFm) (hP.mono fun x hx ↦ hfF hx N)
    obtain ⟨L, hL⟩ := hσ.norm.exists_isRelativeCondExp hm
    have hfσ (n : ℕ) : SigmaIntegrable m (f n) μ := hbound.mono' (hfm n) (hfb n)
    have hFσ : SigmaIntegrable m F μ := hbound.mono' hFm (hP.mono fun x hx ↦ hFb hx)
    have hfD : (fun x ↦ ‖(f N - F) x‖) ≤ᵐ[μ] -(-D N) := hP.mono fun x hx ↦ by
      simpa [D] using le_ciSup (f := fun j ↦ ‖f (N + j) x - F x‖)
        ((hbdd hx).mono (range_comp_subset_range (N + ·) fun n ↦ ‖f n x - F x‖)) 0
    filter_upwards [((hg N).sub hG (hfσ N) hFσ).ae_norm_le hL hσ,
      hL.ae_le (hK N).neg hσ.norm (hDσ N).neg hfD] with x h₁ h₂
    exact h₁.trans h₂
  filter_upwards [hKlim, ae_all_iff.2 hgG] with x hx hxg
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun N ↦ norm_nonneg _) hxg (by simpa using hx.2.neg)

end IsRelativeCondExp

/-- Let `E` be a Banach space with a preorder for which addition is monotone and the sets
`{b | a ≤ b}` are closed. An almost everywhere upper bound of `f n` by the conditional expectation
of `g n` passes to the limit when `f n` converges to `f₀` almost everywhere and the `g n` are almost
everywhere strongly measurable, converge to `g₀` almost everywhere, and have norms bounded almost
everywhere by one integrable function. -/
theorem _root_.MeasureTheory.ae_le_condExp_of_dominated_convergence [Preorder E] [AddLeftMono E]
    [ClosedIciTopology E] {f g : ℕ → α → E} {f₀ g₀ : α → E} (bound : α → ℝ)
    (hg : ∀ n, AEStronglyMeasurable (g n) μ) (hbound : Integrable bound μ)
    (hg_bound : ∀ n, ∀ᵐ x ∂μ, ‖g n x‖ ≤ bound x)
    (hf_lim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ f n x) atTop (𝓝 (f₀ x)))
    (hg_lim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ g n x) atTop (𝓝 (g₀ x)))
    (hle : ∀ n, f n ≤ᵐ[μ] μ[g n | m]) : f₀ ≤ᵐ[μ] μ[g₀ | m] := by
  suffices h : ∀ᵐ x ∂μ, Tendsto (fun n ↦ μ[g n | m] x) atTop (𝓝 (μ[g₀ | m] x)) by
    filter_upwards [hf_lim, h, ae_all_iff.2 hle] with x hfx hgx hlex
    exact sub_nonneg.1 (ge_of_tendsto' (hgx.sub hfx) fun n ↦ sub_nonneg.2 (hlex n))
  by_cases hm : m ≤ m0
  swap; · simp [condExp_of_not_le hm]
  by_cases hμm : SigmaFinite (μ.trim hm)
  swap; · simp [condExp_of_not_sigmaFinite hm hμm]
  have hg₀ : Integrable g₀ μ := hbound.mono' (aestronglyMeasurable_of_tendsto_ae _ hg hg_lim) <| by
    filter_upwards [hg_lim, ae_all_iff.2 hg_bound] with x hx hx'
    exact le_of_tendsto' hx.norm hx'
  exact (hg₀.isRelativeCondExp_condExp (hm := hm)).ae_tendsto_of_dominated_convergence
    (fun n ↦ (hbound.mono' (hg n) (hg_bound n)).isRelativeCondExp_condExp) hg
    hbound.sigmaIntegrable hg_bound hg_lim

end Order

section Tower

variable {m m₁ m0 : MeasurableSpace α} {μ : Measure α} [NormedSpace ℝ E] [CompleteSpace E]
  {hm : m ≤ m0} {f g : α → E}

namespace IsRelativeCondExp

/-- Conditioning first on `m` and then on a coarser σ-algebra `m₁` gives a relative conditional
expectation on `m₁` of the original function. Here `E` is complete. -/
theorem trans {hm₁₀ : m₁ ≤ m0} {k : α → E}
    (h : IsRelativeCondExp hm μ f g) (hk : IsRelativeCondExp hm₁₀ μ g k) (hm₁ : m₁ ≤ m) :
    IsRelativeCondExp hm₁₀ μ f k := by
  refine ⟨hk.exists_finStronglyMeasurable_trim_ae_eq, fun s hs hfs hks ↦ ?_⟩
  have hs' := hm₁ s hs
  exact (hk.setIntegral_eq hs (h.integrableOn hs' hfs) hks).trans
    (h.setIntegral_eq_of_integrableOn hs' hfs)

/-- A relative conditional expectation of `f` with respect to `m` is σ-integrable with respect to
every `m₁ ≤ m` with respect to which `f` is σ-integrable. Here `E` is complete. -/
theorem sigmaIntegrable_of_le (h : IsRelativeCondExp hm μ f g) (hm₁ : m₁ ≤ m)
    (hf : SigmaIntegrable m₁ f μ) : SigmaIntegrable m₁ g μ := by
  obtain ⟨A, hA, hAU, hfA⟩ := hf
  exact ⟨A, hA, hAU, fun n ↦ h.integrableOn (hm₁ _ (hA n)) (hfA n)⟩

/-- **Tower property.** Let `m₁ ≤ m` and let `f` be σ-integrable with respect to `m₁`. If `g` is a
relative conditional expectation of `f` with respect to `m` and `k` is one with respect to `m₁`,
then `k` is a relative conditional expectation of `g` with respect to `m₁`. Neither trimmed measure
needs to be σ-finite. Here `E` is complete. -/
theorem isRelativeCondExp_of_le {hm₁₀ : m₁ ≤ m0} {k : α → E}
    (h : IsRelativeCondExp hm μ f g) (hk : IsRelativeCondExp hm₁₀ μ f k) (hm₁ : m₁ ≤ m)
    (hf : SigmaIntegrable m₁ f μ) : IsRelativeCondExp hm₁₀ μ g k := by
  obtain ⟨A, hA, hAU, hfA⟩ := hf
  refine (isRelativeCondExp_iff_forall_subset_setIntegral_eq
    hk.exists_finStronglyMeasurable_trim_ae_eq hA hAU
    (fun n ↦ h.integrableOn (hm₁ _ (hA n)) (hfA n)) fun n ↦ hk.integrableOn (hA n) (hfA n)).2
    fun n s hs hsA ↦ ?_
  rw [hk.setIntegral_eq_of_integrableOn hs ((hfA n).mono_set hsA),
    h.setIntegral_eq_of_integrableOn (hm₁ _ hs) ((hfA n).mono_set hsA)]

end IsRelativeCondExp

end Tower

end TauCeti
