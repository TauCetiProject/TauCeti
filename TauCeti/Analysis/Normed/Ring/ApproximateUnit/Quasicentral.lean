/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Star.Basic
public import Mathlib.Analysis.Normed.Group.Continuity
public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.Analysis.Normed.Ring.Lemmas
public import Mathlib.RingTheory.TwoSidedIdeal.Instances
public import TauCeti.Topology.Algebra.Ring.TwoSidedIdeal.Basic
public import TauCeti.Topology.ApproximateUnit
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Analysis.Normed.Ring.ApproximateUnit
import TauCeti.Analysis.Normed.Ring.Lipschitz
import TauCeti.Topology.MetricSpace.Equicontinuity

/-!
# Quasicentral approximate units in seminormed rings

Let `A` be a (possibly nonunital) seminormed ring equipped with a partial order and
`I : TwoSidedIdeal A` a two-sided ideal. A proper filter `l : Filter A` eventually supported in
`{e ∈ I | 0 ≤ e ∧ ‖e‖ ≤ 1}` is a *quasicentral approximate unit* of `I` in `A`
(`TwoSidedIdeal.IsQuasicentralApproximateUnit`) if `e * x → x` and `x * e → x` for every `x ∈ I`,
and ambient commutators `e * a - a * e → 0` for every `a : A`.

## Main declarations

* `TwoSidedIdeal.IsQuasicentralApproximateUnit`: predicate that a filter `l : Filter A` on a
  seminormed ring `A` with a partial order is a proper filter eventually supported in
  `{e ∈ I | 0 ≤ e ∧ ‖e‖ ≤ 1}` along which left and right multiplications fix elements of `I` and
  commutators with elements of `A` tend to `0`.
* `TwoSidedIdeal.IsQuasicentralApproximateUnit.of_tendsto_mul_right_of_dense`,
  `of_tendsto_mul_left_of_dense`, and `of_norm_mul_sub_le_of_dense`: check quasicentrality on a
  subset `sI` whose closure contains `I` and a dense subset `sA` of `A` (including via a vanishing
  norm majorant `r → 0`).
* `TwoSidedIdeal.IsQuasicentralApproximateUnit.tendstoUniformlyOn_mul_right`,
  `tendstoUniformlyOn_commutator`, `tendstoUniformlyOn_mul_left`: uniform convergence of ideal
  multiplications on totally bounded subsets of `I.topologicalClosure` and of commutators on
  arbitrary totally bounded subsets of `A`.
* `TwoSidedIdeal.IsQuasicentralApproximateUnit.isApproximateUnit_comap_subtypeVal`,
  `TwoSidedIdeal.isQuasicentralApproximateUnit_map_subtypeVal_iff`, and
  `Filter.IsApproximateUnit.isQuasicentralApproximateUnit_map_subtypeVal`: subtype pullback and
  pushforward characterizations for an arbitrary two-sided ideal `I` of a seminormed ring.
* `TwoSidedIdeal.IsQuasicentralApproximateUnit.top_pure_one`: `pure 1` is a quasicentral
  approximate unit for `⊤` in any unital seminormed ring with `0 ≤ 1` and `‖1‖ ≤ 1`.
* `TwoSidedIdeal.IsQuasicentralApproximateUnit.map_of_continuous`: pushforward along
  continuous, dense-range, nonnegativity-preserving homomorphisms that send contractions to
  contractions.
* `TwoSidedIdeal.quasicentralSet`, `TwoSidedIdeal.hasBasis_iInf_quasicentralSet`,
  `TwoSidedIdeal.isQuasicentralApproximateUnit_iInf_quasicentralSet`, and
  `TwoSidedIdeal.exists_isQuasicentralApproximateUnit_iff_forall_finset`: finite-set quasicentral
  approximation neighborhoods, projection accessors, their infimum filter basis, and the
  finite-set criterion.
* `TwoSidedIdeal.exists_isQuasicentralApproximateUnit_iff_exists_seq`: characterization of the
  existence of a sequential quasicentral approximate unit in separable spaces.

## References

* William Arveson, *Notes on extensions of C*-algebras*, Duke Math. J. 44 (1977), 329–355.
* Bruce Blackadar, *Operator Algebras: Theory of C*-Algebras and von Neumann Algebras*,
  Section II.4.3.
-/

public section

noncomputable section

open Filter Topology

namespace TwoSidedIdeal

section Basic

variable {A : Type*} [NonUnitalSeminormedRing A] [PartialOrder A]

/-- A *quasicentral approximate unit* for a two-sided ideal `I` of a seminormed ring `A` with a
partial order is a proper filter `l` on `A` eventually supported in `{e ∈ I | 0 ≤ e ∧ ‖e‖ ≤ 1}`
such that `e * x → x` and `x * e → x` for every `x ∈ I`, and `e * a - a * e → 0` for every
`a : A`. -/
structure IsQuasicentralApproximateUnit (I : TwoSidedIdeal A) (l : Filter A) : Prop where
  /-- The filter is proper (`l ≠ ⊥`). -/
  protected [neBot : l.NeBot]
  /-- Elements along `l` eventually lie in `I`. -/
  eventually_mem : ∀ᶠ e in l, e ∈ I
  /-- Elements along `l` are eventually nonnegative. -/
  eventually_nonneg : ∀ᶠ e in l, 0 ≤ e
  /-- Elements along `l` are eventually contractions (`‖e‖ ≤ 1`). -/
  eventually_norm : ∀ᶠ e in l, ‖e‖ ≤ 1
  /-- Left multiplication along `l` approximates every element of `I`. -/
  tendsto_mul_right {x : A} (hx : x ∈ I) : Tendsto (· * x) l (𝓝 x)
  /-- Right multiplication along `l` approximates every element of `I`. -/
  tendsto_mul_left {x : A} (hx : x ∈ I) : Tendsto (x * ·) l (𝓝 x)
  /-- Commutators with every element of the ambient ring `A` tend to `0` along `l`. -/
  tendsto_commutator (a : A) : Tendsto (fun e => e * a - a * e) l (𝓝 0)

/-- Explicit conjunction characterization of `TwoSidedIdeal.IsQuasicentralApproximateUnit`. -/
theorem isQuasicentralApproximateUnit_iff {I : TwoSidedIdeal A} {l : Filter A} :
    I.IsQuasicentralApproximateUnit l ↔
      l.NeBot ∧ (∀ᶠ e in l, e ∈ I ∧ 0 ≤ e ∧ ‖e‖ ≤ 1) ∧
        (∀ x ∈ I, Tendsto (· * x) l (𝓝 x)) ∧
        (∀ x ∈ I, Tendsto (x * ·) l (𝓝 x)) ∧
        (∀ a : A, Tendsto (fun e => e * a - a * e) l (𝓝 0)) := by
  simp only [eventually_and]
  exact ⟨fun h => ⟨h.neBot, ⟨h.eventually_mem, h.eventually_nonneg, h.eventually_norm⟩,
      fun _ hx => h.tendsto_mul_right hx, fun _ hx => h.tendsto_mul_left hx, h.tendsto_commutator⟩,
    fun ⟨hne, ⟨hm, hn, hno⟩, hmr, hml, hc⟩ =>
      { neBot := hne, eventually_mem := hm, eventually_nonneg := hn, eventually_norm := hno,
        tendsto_mul_right := fun hx => hmr _ hx, tendsto_mul_left := fun hx => hml _ hx,
        tendsto_commutator := hc }⟩

namespace IsQuasicentralApproximateUnit

variable {I : TwoSidedIdeal A} {l : Filter A}

/-- For a proper filter `l` eventually supported on nonnegative contractions in `I`, commutator
convergence upgrades left approximation `e * x → x` (`x ∈ I`) to a two-sided quasicentral
approximate unit, since `x * e = e * x - (e * x - x * e)`. -/
theorem of_tendsto_mul_right [l.NeBot] (hmem : ∀ᶠ e in l, e ∈ I)
    (hnonneg : ∀ᶠ e in l, 0 ≤ e) (hnorm : ∀ᶠ e in l, ‖e‖ ≤ 1)
    (hmul : ∀ x ∈ I, Tendsto (· * x) l (𝓝 x))
    (hcomm : ∀ a : A, Tendsto (fun e => e * a - a * e) l (𝓝 0)) :
    I.IsQuasicentralApproximateUnit l where
  eventually_mem := hmem
  eventually_nonneg := hnonneg
  eventually_norm := hnorm
  tendsto_mul_right hx := hmul _ hx
  tendsto_mul_left {x} hx := by
    simpa only [sub_zero, sub_sub_cancel] using (hmul x hx).sub (hcomm x)
  tendsto_commutator := hcomm

/-- For a proper filter `l` eventually supported on nonnegative contractions in `I`, commutator
convergence upgrades right approximation `x * e → x` (`x ∈ I`) to a two-sided quasicentral
approximate unit, since `e * x = (e * x - x * e) + x * e`. -/
theorem of_tendsto_mul_left [l.NeBot] (hmem : ∀ᶠ e in l, e ∈ I)
    (hnonneg : ∀ᶠ e in l, 0 ≤ e) (hnorm : ∀ᶠ e in l, ‖e‖ ≤ 1)
    (hmul : ∀ x ∈ I, Tendsto (x * ·) l (𝓝 x))
    (hcomm : ∀ a : A, Tendsto (fun e => e * a - a * e) l (𝓝 0)) :
    I.IsQuasicentralApproximateUnit l where
  eventually_mem := hmem
  eventually_nonneg := hnonneg
  eventually_norm := hnorm
  tendsto_mul_right {x} hx := by
    simpa only [zero_add, sub_add_cancel] using (hcomm x).add (hmul x hx)
  tendsto_mul_left hx := hmul _ hx
  tendsto_commutator := hcomm

/-- Dense-subset criterion for `IsQuasicentralApproximateUnit`: for a proper filter `l` eventually
in `{e ∈ I | 0 ≤ e ∧ ‖e‖ ≤ 1}`, checking `e * x → x` on a subset `sI` with
`(I : Set A) ⊆ closure sI` and `e * a - a * e → 0` on a dense subset `sA` of `A` suffices for
`I.IsQuasicentralApproximateUnit l`. -/
theorem of_tendsto_mul_right_of_dense [l.NeBot] (hmem : ∀ᶠ e in l, e ∈ I)
    (hnonneg : ∀ᶠ e in l, 0 ≤ e) (hnorm : ∀ᶠ e in l, ‖e‖ ≤ 1)
    {sI sA : Set A} (hsI : (I : Set A) ⊆ closure sI) (hsA : Dense sA)
    (hmul : ∀ x ∈ sI, Tendsto (· * x) l (𝓝 x))
    (hcomm : ∀ a ∈ sA, Tendsto (fun e => e * a - a * e) l (𝓝 0)) :
    I.IsQuasicentralApproximateUnit l :=
  of_tendsto_mul_right hmem hnonneg hnorm
    (fun _ hx => TauCeti.tendsto_of_mem_closure_of_lipschitzWith
      (TauCeti.eventually_lipschitzWith_mul_left (K := 1)
        (hnorm.mono fun _ he => by exact_mod_cast he))
      continuousWithinAt_id hmul (hsI hx))
    (fun a => TauCeti.tendsto_commutator_of_mem_closure (K := 1)
      (hnorm.mono fun _ he => by exact_mod_cast he) hcomm (hsA a))

/-- Dense-subset criterion for `IsQuasicentralApproximateUnit`: for a proper filter `l` eventually
in `{e ∈ I | 0 ≤ e ∧ ‖e‖ ≤ 1}`, checking `x * e → x` on a subset `sI` with
`(I : Set A) ⊆ closure sI` and `e * a - a * e → 0` on a dense subset `sA` of `A` suffices for
`I.IsQuasicentralApproximateUnit l`. -/
theorem of_tendsto_mul_left_of_dense [l.NeBot] (hmem : ∀ᶠ e in l, e ∈ I)
    (hnonneg : ∀ᶠ e in l, 0 ≤ e) (hnorm : ∀ᶠ e in l, ‖e‖ ≤ 1)
    {sI sA : Set A} (hsI : (I : Set A) ⊆ closure sI) (hsA : Dense sA)
    (hmul : ∀ x ∈ sI, Tendsto (x * ·) l (𝓝 x))
    (hcomm : ∀ a ∈ sA, Tendsto (fun e => e * a - a * e) l (𝓝 0)) :
    I.IsQuasicentralApproximateUnit l :=
  of_tendsto_mul_left hmem hnonneg hnorm
    (fun _ hx => TauCeti.tendsto_of_mem_closure_of_lipschitzWith
      (TauCeti.eventually_lipschitzWith_mul_right (K := 1)
        (hnorm.mono fun _ he => by exact_mod_cast he))
      continuousWithinAt_id hmul (hsI hx))
    (fun a => TauCeti.tendsto_commutator_of_mem_closure (K := 1)
      (hnorm.mono fun _ he => by exact_mod_cast he) hcomm (hsA a))

/-- Quantitative dense-subset criterion for `IsQuasicentralApproximateUnit`: along a proper filter
`l` on `ι`, if `u : ι → A` is eventually in `{e ∈ I | 0 ≤ e ∧ ‖e‖ ≤ 1}` and both
`‖u i * x - x‖` on a subset `sI` with `(I : Set A) ⊆ closure sI` and `‖u i * a - a * u i‖` on a
dense subset `sA` are eventually bounded by a function `r : ι → ℝ` tending to `0`, then `l.map u`
is a quasicentral approximate unit for `I`. -/
theorem of_norm_mul_sub_le_of_dense {ι : Type*} {l : Filter ι} [l.NeBot] {u : ι → A}
    (hmem : ∀ᶠ i in l, u i ∈ I) (hnonneg : ∀ᶠ i in l, 0 ≤ u i) (hnorm : ∀ᶠ i in l, ‖u i‖ ≤ 1)
    {sI sA : Set A} (hsI : (I : Set A) ⊆ closure sI) (hsA : Dense sA)
    {r : ι → ℝ} (hr : Tendsto r l (𝓝 0))
    (hmul : ∀ x ∈ sI, ∀ᶠ i in l, ‖u i * x - x‖ ≤ r i)
    (hcomm : ∀ a ∈ sA, ∀ᶠ i in l, ‖u i * a - a * u i‖ ≤ r i) :
    I.IsQuasicentralApproximateUnit (l.map u) := by
  have : (l.map u).NeBot := ‹l.NeBot›.map u
  refine of_tendsto_mul_right_of_dense (eventually_map.mpr hmem) (eventually_map.mpr hnonneg)
    (eventually_map.mpr hnorm) hsI hsA ?_ ?_
  · intro x hx
    rw [tendsto_map'_iff]
    exact tendsto_sub_nhds_zero_iff.mp (squeeze_zero_norm' (hmul x hx) hr)
  · intro a ha
    rw [tendsto_map'_iff]
    exact squeeze_zero_norm' (hcomm a ha) hr

/-- Elements along a quasicentral approximate unit are eventually contractions in `nnNorm`. -/
theorem eventually_nnNorm (hl : I.IsQuasicentralApproximateUnit l) : ∀ᶠ e in l, ‖e‖₊ ≤ 1 :=
  hl.eventually_norm.mono fun _ he => by exact_mod_cast he

/-- The closed unit ball belongs to any quasicentral approximate unit. -/
theorem closedBall_mem (hl : I.IsQuasicentralApproximateUnit l) : Metric.closedBall 0 1 ∈ l :=
  hl.eventually_norm.mono fun _ h => mem_closedBall_zero_iff.mpr h

/-- Reversed commutators `a * e - e * a` also tend to `0` along a quasicentral approximate unit. -/
theorem tendsto_commutator_rev (hl : I.IsQuasicentralApproximateUnit l) (a : A) :
    Tendsto (fun e => a * e - e * a) l (𝓝 0) := by
  simpa only [neg_sub, neg_zero] using (hl.tendsto_commutator a).neg

/-- Every proper subfilter of a quasicentral approximate unit is again a quasicentral approximate
unit (passing to subnets). -/
theorem mono (hl : I.IsQuasicentralApproximateUnit l) {l' : Filter A} (hle : l' ≤ l) [l'.NeBot] :
    I.IsQuasicentralApproximateUnit l' where
  eventually_mem := hl.eventually_mem.filter_mono hle
  eventually_nonneg := hl.eventually_nonneg.filter_mono hle
  eventually_norm := hl.eventually_norm.filter_mono hle
  tendsto_mul_right hx := (hl.tendsto_mul_right hx).mono_left hle
  tendsto_mul_left hx := (hl.tendsto_mul_left hx).mono_left hle
  tendsto_commutator a := (hl.tendsto_commutator a).mono_left hle

/-- A quasicentral approximate unit for `I` is also a quasicentral approximate unit for its
topological closure `I.topologicalClosure`. -/
theorem topologicalClosure (hl : I.IsQuasicentralApproximateUnit l) :
    I.topologicalClosure.IsQuasicentralApproximateUnit l := by
  have := hl.neBot
  exact of_tendsto_mul_right_of_dense
    (hl.eventually_mem.mono fun _ he => I.le_topologicalClosure he)
    hl.eventually_nonneg hl.eventually_norm (sI := I) (sA := Set.univ)
    (fun _ hx => I.mem_topologicalClosure.mp hx) dense_univ
    (fun _ hx => hl.tendsto_mul_right hx) (fun a _ => hl.tendsto_commutator a)

/-- Along a quasicentral approximate unit of `I`, `e * x → x` uniformly on totally bounded
subsets of `I.topologicalClosure`. -/
theorem tendstoUniformlyOn_mul_right (hl : I.IsQuasicentralApproximateUnit l) {K : Set A}
    (hK : TotallyBounded K) (hKI : K ⊆ I.topologicalClosure) :
    TendstoUniformlyOn (fun e x => e * x) id l K :=
  TauCeti.tendstoUniformlyOn_of_lipschitzWith
    (TauCeti.eventually_lipschitzWith_mul_left hl.eventually_nnNorm)
    hK fun _ hx => hl.topologicalClosure.tendsto_mul_right (hKI hx)

/-- Along a quasicentral approximate unit, commutators `e * a - a * e` tend to `0` uniformly on
every totally bounded subset `K` of `A`. -/
theorem tendstoUniformlyOn_commutator (hl : I.IsQuasicentralApproximateUnit l) {K : Set A}
    (hK : TotallyBounded K) : TendstoUniformlyOn (fun e a => e * a - a * e) 0 l K :=
  TauCeti.tendstoUniformlyOn_of_lipschitzWith
    (TauCeti.eventually_lipschitzWith_commutator_left hl.eventually_nnNorm)
    hK fun a _ => hl.tendsto_commutator a

/-- Along a quasicentral approximate unit of `I`, `x * e → x` uniformly on totally bounded
subsets of `I.topologicalClosure`. -/
theorem tendstoUniformlyOn_mul_left (hl : I.IsQuasicentralApproximateUnit l) {K : Set A}
    (hK : TotallyBounded K) (hKI : K ⊆ I.topologicalClosure) :
    TendstoUniformlyOn (fun e x => x * e) id l K := by
  simpa only [Pi.sub_def, id_eq, Pi.zero_apply, sub_zero, sub_sub_cancel] using
    (hl.tendstoUniformlyOn_mul_right hK hKI).sub (hl.tendstoUniformlyOn_commutator hK)

/-- Pulling a quasicentral approximate unit of `I` back along `Subtype.val : I → A` produces an
approximate unit of `I`. -/
theorem isApproximateUnit_comap_subtypeVal (hl : I.IsQuasicentralApproximateUnit l) :
    (l.comap (Subtype.val : I → A)).IsApproximateUnit where
  neBot := hl.neBot.comap_of_range_mem (by rw [Subtype.range_coe]; exact hl.eventually_mem)
  tendsto_mul_left x := by
    rw [IsInducing.subtypeVal.tendsto_nhds_iff]
    simpa only [Function.comp_def, MulMemClass.coe_mul] using
      (hl.tendsto_mul_left x.property).comp tendsto_comap
  tendsto_mul_right x := by
    rw [IsInducing.subtypeVal.tendsto_nhds_iff]
    simpa only [Function.comp_def, MulMemClass.coe_mul] using
      (hl.tendsto_mul_right x.property).comp tendsto_comap

/-- Pulling a quasicentral approximate unit of `I` back along `Subtype.val : I → A` preserves
eventual nonnegativity. -/
theorem eventually_nonneg_comap_subtypeVal (hl : I.IsQuasicentralApproximateUnit l) :
    ∀ᶠ e : I in l.comap Subtype.val, 0 ≤ e :=
  (hl.eventually_nonneg.comap _).mono fun _ h => Subtype.coe_le_coe.mp h

/-- Pulling a quasicentral approximate unit of `I` back along `Subtype.val : I → A` preserves
eventual contractivity (`‖e‖ ≤ 1`). -/
theorem eventually_norm_comap_subtypeVal (hl : I.IsQuasicentralApproximateUnit l) :
    ∀ᶠ e : I in l.comap Subtype.val, ‖e‖ ≤ 1 :=
  (hl.eventually_norm.comap _).mono fun _ h => by rwa [AddSubgroupClass.coe_norm]

/-- Pushing `l.comap (Subtype.val : I → A)` forward to `A` recovers `l`. -/
theorem map_subtypeVal_comap_subtypeVal (hl : I.IsQuasicentralApproximateUnit l) :
    (l.comap (Subtype.val : I → A)).map Subtype.val = l :=
  map_comap_of_mem (by rw [Subtype.range_coe]; exact hl.eventually_mem)

/-- Elements along a quasicentral approximate unit in a star-ordered ring are eventually
self-adjoint. -/
theorem eventually_isSelfAdjoint [StarRing A] [StarOrderedRing A]
    (hl : I.IsQuasicentralApproximateUnit l) : ∀ᶠ e in l, IsSelfAdjoint e :=
  hl.eventually_nonneg.mono fun _ => IsSelfAdjoint.of_nonneg

/-- Elements along a quasicentral approximate unit in a star-ordered ring are eventually
fixed by `star`. -/
theorem eventually_star_eq [StarRing A] [StarOrderedRing A]
    (hl : I.IsQuasicentralApproximateUnit l) : ∀ᶠ e in l, star e = e :=
  hl.eventually_isSelfAdjoint.mono fun _ => IsSelfAdjoint.star_eq

end IsQuasicentralApproximateUnit

/-- `pure 0` is a quasicentral approximate unit for the zero ideal `⊥`. -/
theorem IsQuasicentralApproximateUnit.bot_pure_zero :
    (⊥ : TwoSidedIdeal A).IsQuasicentralApproximateUnit (pure 0) where
  eventually_mem := by simp
  eventually_nonneg := by simp
  eventually_norm := by simp
  tendsto_mul_right hx := by
    rw [TwoSidedIdeal.mem_bot] at hx
    subst hx
    simp only [mul_zero]
    exact tendsto_const_nhds
  tendsto_mul_left hx := by
    rw [TwoSidedIdeal.mem_bot] at hx
    subst hx
    simp only [zero_mul]
    exact tendsto_const_nhds
  tendsto_commutator a := by
    simpa only [zero_mul, mul_zero, sub_self] using
      tendsto_pure_nhds (fun e : A => e * a - a * e) 0

/-- The only quasicentral approximate unit for the zero ideal `⊥` is `pure 0`. -/
@[simp]
theorem isQuasicentralApproximateUnit_bot_iff {l : Filter A} :
    (⊥ : TwoSidedIdeal A).IsQuasicentralApproximateUnit l ↔ l = pure 0 :=
  ⟨fun hl => hl.neBot.eq_pure_iff.mpr (hl.eventually_mem.mono fun _ h => by simpa using h),
   fun h => h ▸ IsQuasicentralApproximateUnit.bot_pure_zero⟩

/-- Pushing a filter `l : Filter I` on a two-sided ideal `I` forward along `Subtype.val` yields a
quasicentral approximate unit of `I` if and only if `l` is an eventually nonnegative contractive
approximate unit of `I` along which ambient commutators tend to `0`. -/
theorem isQuasicentralApproximateUnit_map_subtypeVal_iff {I : TwoSidedIdeal A} {l : Filter I} :
    I.IsQuasicentralApproximateUnit (l.map (Subtype.val : I → A)) ↔
      l.IsApproximateUnit ∧ (∀ᶠ e : I in l, 0 ≤ e) ∧ (∀ᶠ e : I in l, ‖e‖ ≤ 1) ∧
        ∀ a : A, Tendsto (fun e : I => (e : A) * a - a * (e : A)) l (𝓝 0) := by
  refine ⟨fun hl => ⟨?_, ?_, ?_, fun a => tendsto_map'_iff.mp (hl.tendsto_commutator a)⟩,
    fun ⟨hl, hnonneg, hnorm, hc⟩ => ?_⟩
  · simpa only [comap_map Subtype.coe_injective] using hl.isApproximateUnit_comap_subtypeVal
  · simpa only [comap_map Subtype.coe_injective] using hl.eventually_nonneg_comap_subtypeVal
  · simpa only [comap_map Subtype.coe_injective] using hl.eventually_norm_comap_subtypeVal
  · have := hl.neBot
    exact .of_tendsto_mul_right
      (eventually_map.mpr (Eventually.of_forall fun e => e.property))
      (eventually_map.mpr <| hnonneg.mono fun _ h => Subtype.coe_le_coe.mpr h)
      (eventually_map.mpr <| hnorm.mono fun _ h => by rwa [← AddSubgroupClass.coe_norm])
      (fun x hx => tendsto_map'_iff.mpr <| by
        have hmul := hl.tendsto_mul_right ⟨x, hx⟩
        rw [IsInducing.subtypeVal.tendsto_nhds_iff] at hmul
        simpa only [Function.comp_def, MulMemClass.coe_mul] using hmul)
      (fun a => tendsto_map'_iff.mpr (hc a))

/-- In a commutative seminormed ring, pushing an eventually nonnegative contractive approximate unit
of a two-sided ideal forward along `Subtype.val` automatically yields a quasicentral approximate
unit. -/
theorem _root_.Filter.IsApproximateUnit.isQuasicentralApproximateUnit_map_subtypeVal
    {A : Type*} [NonUnitalSeminormedCommRing A] [PartialOrder A] {I : TwoSidedIdeal A}
    {l : Filter I} (hl : l.IsApproximateUnit) (hnonneg : ∀ᶠ e : I in l, 0 ≤ e)
    (hnorm : ∀ᶠ e : I in l, ‖e‖ ≤ 1) :
    I.IsQuasicentralApproximateUnit (l.map (Subtype.val : I → A)) :=
  isQuasicentralApproximateUnit_map_subtypeVal_iff.mpr ⟨hl, hnonneg, hnorm, fun a => by
    simp only [mul_comm _ a, sub_self]
    exact tendsto_const_nhds⟩

/-- The image of a quasicentral approximate unit of `I` under a continuous,
nonnegativity-preserving, unit-ball-contractive dense-range nonunital ring homomorphism `f`
between partially ordered seminormed rings is a quasicentral approximate unit of `I.map f`. -/
theorem IsQuasicentralApproximateUnit.map_of_continuous {B F : Type*} [NonUnitalSeminormedRing B]
    [PartialOrder B] [FunLike F A B] [NonUnitalRingHomClass F A B] {I : TwoSidedIdeal A}
    {l : Filter A} (hl : I.IsQuasicentralApproximateUnit l) (f : F) (hfc : Continuous f)
    (hfn : ∀ a, 0 ≤ a → 0 ≤ f a) (hf1 : ∀ a, ‖a‖ ≤ 1 → ‖f a‖ ≤ 1)
    (hf : DenseRange f) : (I.map f).IsQuasicentralApproximateUnit (l.map f) := by
  have := hl.neBot
  refine .of_tendsto_mul_right_of_dense
    (eventually_map.mpr <| hl.eventually_mem.mono fun e he =>
      TwoSidedIdeal.subset_span (Set.mem_image_of_mem f he))
    (eventually_map.mpr <| hl.eventually_nonneg.mono fun _ hx => hfn _ hx)
    (eventually_map.mpr <| hl.eventually_norm.mono fun _ he => hf1 _ he)
    (TwoSidedIdeal.coe_map_subset_closure_image hf I) hf
    (fun _ hy => ?_)
    (fun _ hb => ?_)
  · obtain ⟨x, hx, rfl⟩ := hy
    rw [tendsto_map'_iff]
    simpa only [Function.comp_def, map_mul] using
      (hfc.tendsto x).comp (hl.tendsto_mul_right hx)
  · obtain ⟨a, rfl⟩ := hb
    rw [tendsto_map'_iff]
    simpa only [Function.comp_def, map_sub, map_mul, map_zero] using
      (hfc.tendsto 0).comp (hl.tendsto_commutator a)

end Basic

/-- In a unital seminormed ring with `0 ≤ 1` and `‖1‖ ≤ 1`, `pure 1` is a quasicentral
approximate unit for `⊤`. -/
theorem IsQuasicentralApproximateUnit.top_pure_one {A : Type*} [SeminormedRing A] [PartialOrder A]
    [ZeroLEOneClass A] (hnorm : ‖(1 : A)‖ ≤ 1 := by nontriviality A; simp) :
    (⊤ : TwoSidedIdeal A).IsQuasicentralApproximateUnit (pure 1) where
  eventually_mem := by simp
  eventually_nonneg := by simp
  eventually_norm := by simp [hnorm]
  tendsto_mul_right {x} _ := by simpa only [one_mul] using tendsto_pure_nhds (· * x) 1
  tendsto_mul_left {x} _ := by simpa only [mul_one] using tendsto_pure_nhds (x * ·) 1
  tendsto_commutator a := by
    simpa only [one_mul, mul_one, sub_self] using
      tendsto_pure_nhds (fun e : A => e * a - a * e) 1

section QuasicentralSet

variable {A : Type*} [NonUnitalSeminormedRing A] [PartialOrder A]

/-- Finite-set quasicentral approximation neighborhood of a two-sided ideal `I`: the set of
contractions `e ∈ I` satisfying `0 ≤ e` in the supplied order that fix `G ⊆ I` on both sides
within `ε` and commute with `F ⊆ A` within `ε`. -/
def quasicentralSet (I : TwoSidedIdeal A) (G : Finset I) (F : Finset A) (ε : ℝ) : Set A :=
  {e : A | e ∈ I ∧ 0 ≤ e ∧ ‖e‖ ≤ 1 ∧
    (∀ x ∈ G, ‖e * (x : A) - x‖ < ε ∧ ‖(x : A) * e - x‖ < ε) ∧
    (∀ a ∈ F, ‖e * a - a * e‖ < ε)}

/-- Explicit membership characterization of `TwoSidedIdeal.quasicentralSet`. -/
@[simp]
theorem mem_quasicentralSet_iff {I : TwoSidedIdeal A} {G : Finset I} {F : Finset A}
    {ε : ℝ} {e : A} :
    e ∈ I.quasicentralSet G F ε ↔
      e ∈ I ∧ 0 ≤ e ∧ ‖e‖ ≤ 1 ∧
        (∀ x ∈ G, ‖e * (x : A) - x‖ < ε ∧ ‖(x : A) * e - x‖ < ε) ∧
        (∀ a ∈ F, ‖e * a - a * e‖ < ε) :=
  Iff.rfl

/-- An element of `I.quasicentralSet G F ε` lies in `I`. -/
theorem mem_of_mem_quasicentralSet {I : TwoSidedIdeal A} {G : Finset I} {F : Finset A}
    {ε : ℝ} {e : A} (he : e ∈ I.quasicentralSet G F ε) : e ∈ I := by
  obtain ⟨hI, _, _, _, _⟩ := mem_quasicentralSet_iff.mp he
  exact hI

/-- An element of `I.quasicentralSet G F ε` satisfies `0 ≤ e`. -/
theorem nonneg_of_mem_quasicentralSet {I : TwoSidedIdeal A} {G : Finset I} {F : Finset A}
    {ε : ℝ} {e : A} (he : e ∈ I.quasicentralSet G F ε) : 0 ≤ e := by
  obtain ⟨_, h₀, _, _, _⟩ := mem_quasicentralSet_iff.mp he
  exact h₀

/-- An element of `I.quasicentralSet G F ε` is a contraction (`‖e‖ ≤ 1`). -/
theorem norm_le_one_of_mem_quasicentralSet {I : TwoSidedIdeal A} {G : Finset I}
    {F : Finset A} {ε : ℝ} {e : A} (he : e ∈ I.quasicentralSet G F ε) : ‖e‖ ≤ 1 := by
  obtain ⟨_, _, h₁, _, _⟩ := mem_quasicentralSet_iff.mp he
  exact h₁

/-- An element of `I.quasicentralSet G F ε` fixes elements `x ∈ G` on the left within `ε`
(`‖e * x - x‖ < ε`, right-multiplication by `x`). -/
theorem norm_mul_sub_lt_right_of_mem_quasicentralSet {I : TwoSidedIdeal A} {G : Finset I}
    {F : Finset A} {ε : ℝ} {e : A} (he : e ∈ I.quasicentralSet G F ε) {x : I} (hx : x ∈ G) :
    ‖e * (x : A) - x‖ < ε := by
  obtain ⟨_, _, _, hG, _⟩ := mem_quasicentralSet_iff.mp he
  obtain ⟨hright, _⟩ := hG x hx
  exact hright

/-- An element of `I.quasicentralSet G F ε` fixes elements `x ∈ G` on the right within `ε`
(`‖x * e - x‖ < ε`, left-multiplication by `x`). -/
theorem norm_mul_sub_lt_left_of_mem_quasicentralSet {I : TwoSidedIdeal A} {G : Finset I}
    {F : Finset A} {ε : ℝ} {e : A} (he : e ∈ I.quasicentralSet G F ε) {x : I} (hx : x ∈ G) :
    ‖(x : A) * e - x‖ < ε := by
  obtain ⟨_, _, _, hG, _⟩ := mem_quasicentralSet_iff.mp he
  obtain ⟨_, hleft⟩ := hG x hx
  exact hleft

/-- An element of `I.quasicentralSet G F ε` commutes with elements `a ∈ F` within `ε`
(`‖e * a - a * e‖ < ε`). -/
theorem norm_commutator_lt_of_mem_quasicentralSet {I : TwoSidedIdeal A} {G : Finset I}
    {F : Finset A} {ε : ℝ} {e : A} (he : e ∈ I.quasicentralSet G F ε) {a : A} (ha : a ∈ F) :
    ‖e * a - a * e‖ < ε := by
  obtain ⟨_, _, _, _, hF⟩ := mem_quasicentralSet_iff.mp he
  exact hF a ha

/-- `I.quasicentralSet G F ε` is antitone in `(G, F)` and monotone in `ε`. -/
theorem quasicentralSet_subset_quasicentralSet (I : TwoSidedIdeal A) {G₁ G₂ : Finset I}
    (hG : G₁ ⊆ G₂) {F₁ F₂ : Finset A} (hF : F₁ ⊆ F₂) {ε₁ ε₂ : ℝ} (hε : ε₂ ≤ ε₁) :
    I.quasicentralSet G₂ F₂ ε₂ ⊆ I.quasicentralSet G₁ F₁ ε₁ := by
  intro _ he
  obtain ⟨h1, h2, h3, h4, h5⟩ := mem_quasicentralSet_iff.mp he
  exact mem_quasicentralSet_iff.mpr ⟨h1, h2, h3,
    fun x hx => ⟨(h4 x (hG hx)).1.trans_le hε, (h4 x (hG hx)).2.trans_le hε⟩,
    fun a ha => (h5 a (hF ha)).trans_le hε⟩

/-- Filter basis for the intersection of principal filters of finite-set quasicentral
approximation neighborhoods `I.quasicentralSet G F ε` (`ε > 0`). -/
theorem hasBasis_iInf_quasicentralSet (I : TwoSidedIdeal A) :
    (⨅ (p : Finset I × Finset A × ℝ) (_ : 0 < p.2.2),
        𝓟 (I.quasicentralSet p.1 p.2.1 p.2.2)).HasBasis
      (fun p : Finset I × Finset A × ℝ => 0 < p.2.2)
      (fun p => I.quasicentralSet p.1 p.2.1 p.2.2) := by
  classical
  refine hasBasis_biInf_principal' ?_ ⟨(∅, ∅, 1), zero_lt_one⟩
  rintro ⟨G₁, F₁, ε₁⟩ hε₁ ⟨G₂, F₂, ε₂⟩ hε₂
  exact ⟨(G₁ ∪ G₂, F₁ ∪ F₂, min ε₁ ε₂), lt_min hε₁ hε₂,
    quasicentralSet_subset_quasicentralSet I Finset.subset_union_left
      Finset.subset_union_left (min_le_left _ _),
    quasicentralSet_subset_quasicentralSet I Finset.subset_union_right
      Finset.subset_union_right (min_le_right _ _)⟩

/-- If every finite-set quasicentral approximation neighborhood `I.quasicentralSet G F ε`
(`ε > 0`) is nonempty, then their infimum filter is a quasicentral approximate unit of `I`. -/
theorem isQuasicentralApproximateUnit_iInf_quasicentralSet (I : TwoSidedIdeal A)
    (h : ∀ (G : Finset I) (F : Finset A), ∀ ε > 0, (I.quasicentralSet G F ε).Nonempty) :
    I.IsQuasicentralApproximateUnit
      (⨅ (p : Finset I × Finset A × ℝ) (_ : 0 < p.2.2),
        𝓟 (I.quasicentralSet p.1 p.2.1 p.2.2)) := by
  have hbasis := I.hasBasis_iInf_quasicentralSet
  have hne : (⨅ (p : Finset I × Finset A × ℝ) (_ : 0 < p.2.2),
      𝓟 (I.quasicentralSet p.1 p.2.1 p.2.2)).NeBot :=
    hbasis.neBot_iff.mpr fun {p} hp => h p.1 p.2.1 p.2.2 hp
  have hmem (G : Finset I) (F : Finset A) {ε : ℝ} (hε : 0 < ε) :
      ∀ᶠ e in ⨅ (p : Finset I × Finset A × ℝ) (_ : 0 < p.2.2),
        𝓟 (I.quasicentralSet p.1 p.2.1 p.2.2), e ∈ I.quasicentralSet G F ε :=
    hbasis.mem_of_mem (i := (G, F, ε)) hε
  exact
    { neBot := hne
      eventually_mem := (hmem ∅ ∅ zero_lt_one).mono fun _ he => mem_of_mem_quasicentralSet he
      eventually_nonneg :=
        (hmem ∅ ∅ zero_lt_one).mono fun _ he => nonneg_of_mem_quasicentralSet he
      eventually_norm :=
        (hmem ∅ ∅ zero_lt_one).mono fun _ he => norm_le_one_of_mem_quasicentralSet he
      tendsto_mul_right := fun {x} hx => Metric.tendsto_nhds.mpr fun _ hε =>
        (hmem {⟨x, hx⟩} ∅ hε).mono fun _ he => by
          rw [dist_eq_norm]
          exact norm_mul_sub_lt_right_of_mem_quasicentralSet he (Finset.mem_singleton_self _)
      tendsto_mul_left := fun {x} hx => Metric.tendsto_nhds.mpr fun _ hε =>
        (hmem {⟨x, hx⟩} ∅ hε).mono fun _ he => by
          rw [dist_eq_norm]
          exact norm_mul_sub_lt_left_of_mem_quasicentralSet he (Finset.mem_singleton_self _)
      tendsto_commutator := fun a => Metric.tendsto_nhds.mpr fun _ hε =>
        (hmem ∅ {a} hε).mono fun _ he => by
          simpa only [dist_zero_right] using
            norm_commutator_lt_of_mem_quasicentralSet he (Finset.mem_singleton_self a) }

/-- Finite-set criterion: `I` admits a quasicentral approximate unit iff for every finite subset
`G` of `I`, every finite subset `F` of `A`, and every `ε > 0`, the finite-set quasicentral
approximation neighborhood `I.quasicentralSet G F ε` is nonempty (there exists `e ∈ I` with
`0 ≤ e` and `‖e‖ ≤ 1` fixing `G` on both sides and commuting with `F` with errors strictly less
than `ε`). -/
theorem exists_isQuasicentralApproximateUnit_iff_forall_finset (I : TwoSidedIdeal A) :
    (∃ l : Filter A, I.IsQuasicentralApproximateUnit l) ↔
      ∀ (G : Finset I) (F : Finset A), ∀ ε > 0, (I.quasicentralSet G F ε).Nonempty := by
  classical
  constructor
  · rintro ⟨l, hl⟩ G F ε hε
    have := hl.neBot
    have hG : ∀ᶠ e in l, ∀ x ∈ G, ‖e * (x : A) - x‖ < ε ∧ ‖(x : A) * e - x‖ < ε :=
      (TauCeti.eventually_forall_mem_norm_mul_sub_lt (φ := id) (G.image Subtype.val) hε
        (fun _ hx => by
          rcases Finset.mem_image.mp hx with ⟨x, _, rfl⟩
          exact hl.tendsto_mul_right x.property)
        (fun _ hx => by
          rcases Finset.mem_image.mp hx with ⟨x, _, rfl⟩
          exact hl.tendsto_mul_left x.property)).mono
        fun _ he x hx => he (x : A) (Finset.mem_image_of_mem Subtype.val hx)
    have hF : ∀ᶠ e in l, ∀ a ∈ F, ‖e * a - a * e‖ < ε :=
      F.eventually_all.mpr fun a _ =>
        (Metric.tendsto_nhds.mp (hl.tendsto_commutator a) ε hε).mono fun _ ha => by
          simpa only [dist_zero_right] using ha
    obtain ⟨e, heI, he₀, he₁, heG, heF⟩ :=
      (hl.eventually_mem.and (hl.eventually_nonneg.and
        (hl.eventually_norm.and (hG.and hF)))).exists
    exact ⟨e, mem_quasicentralSet_iff.mpr ⟨heI, he₀, he₁, heG, heF⟩⟩
  · exact fun h => ⟨_, I.isQuasicentralApproximateUnit_iInf_quasicentralSet h⟩

end QuasicentralSet

section Sequential

/-- On a separable seminormed ring `A` with a partial order, a two-sided ideal `I` admits a
quasicentral approximate unit filter if and only if it admits a sequential quasicentral approximate
unit `u : ℕ → A` with `u n ∈ I`, `0 ≤ u n`, and `‖u n‖ ≤ 1` for every `n`. -/
theorem exists_isQuasicentralApproximateUnit_iff_exists_seq {A : Type*} [NonUnitalSeminormedRing A]
    [PartialOrder A] [TopologicalSpace.SeparableSpace A] (I : TwoSidedIdeal A) :
    (∃ l : Filter A, I.IsQuasicentralApproximateUnit l) ↔
      ∃ u : ℕ → A, (∀ n, u n ∈ I ∧ 0 ≤ u n ∧ ‖u n‖ ≤ 1) ∧
        I.IsQuasicentralApproximateUnit (atTop.map u) := by
  refine ⟨fun h => ?_, fun ⟨u, _, hu⟩ => ⟨atTop.map u, hu⟩⟩
  classical
  have hfin := (exists_isQuasicentralApproximateUnit_iff_forall_finset I).mp h
  have : TopologicalSpace.SeparableSpace I :=
    (TopologicalSpace.IsSeparable.of_separableSpace (I : Set A)).separableSpace
  have : Nonempty I := ⟨⟨0, I.zero_mem⟩⟩
  let dI := TopologicalSpace.denseSeq I
  let dA := TopologicalSpace.denseSeq A
  choose u hu using fun n : ℕ =>
    hfin ((Finset.range n).image dI) ((Finset.range n).image dA) (1 / ((n : ℝ) + 1)) (by positivity)
  refine ⟨u, fun n => ⟨mem_of_mem_quasicentralSet (hu n), nonneg_of_mem_quasicentralSet (hu n),
    norm_le_one_of_mem_quasicentralSet (hu n)⟩, ?_⟩
  refine IsQuasicentralApproximateUnit.of_norm_mul_sub_le_of_dense
    (Eventually.of_forall fun n => mem_of_mem_quasicentralSet (hu n))
    (Eventually.of_forall fun n => nonneg_of_mem_quasicentralSet (hu n))
    (Eventually.of_forall fun n => norm_le_one_of_mem_quasicentralSet (hu n))
    (by simpa only [← Set.range_comp] using
      Subtype.dense_iff.mp (TopologicalSpace.denseRange_denseSeq I))
    (TopologicalSpace.denseRange_denseSeq A)
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)) ?_ ?_
  · rintro _ ⟨k, rfl⟩
    exact (eventually_gt_atTop k).mono fun n hkn =>
      (norm_mul_sub_lt_right_of_mem_quasicentralSet (hu n)
        (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hkn, rfl⟩)).le
  · rintro _ ⟨k, rfl⟩
    exact (eventually_gt_atTop k).mono fun n hkn =>
      (norm_commutator_lt_of_mem_quasicentralSet (hu n)
        (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hkn, rfl⟩)).le

end Sequential

end TwoSidedIdeal

end
