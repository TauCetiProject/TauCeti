/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.ApproximateUnit
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
public import TauCeti.Analysis.CStarAlgebra.Ideal
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Analysis.CStarAlgebra.ApproximateUnit.Basic
import TauCeti.Analysis.CStarAlgebra.GNS.Unitization.Basic
import TauCeti.Analysis.CStarAlgebra.PositiveLinearFunctional.Decomposition
import TauCeti.Analysis.CStarAlgebra.Representation.Ideal
import TauCeti.Analysis.LocallyConvex.Mazur
import TauCeti.Analysis.Normed.Group.Basic
import TauCeti.Analysis.Normed.Ring.ApproximateUnit
import TauCeti.Analysis.Normed.Ring.Lipschitz
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic
import TauCeti.Topology.Algebra.Monoid
import TauCeti.Topology.MetricSpace.Equicontinuity

/-!
# Quasicentral approximate units for closed two-sided ideals

Let `A` be a (possibly nonunital) complex C⋆-algebra and `I : TwoSidedIdeal A` a closed two-sided
ideal. A positive contractive approximate unit of `I` is *quasicentral* in `A` if
`e * a - a * e → 0` in norm for every `a : A`. Arveson's theorem asserts that every closed
two-sided ideal admits a quasicentral approximate unit, and when `A` is separable it admits a
monotone increasing sequence of positive strict contractions forming a quasicentral approximate
unit.

This module provides both the general predicate `TwoSidedIdeal.IsQuasicentralApproximateUnit`
on a partially ordered seminormed ring `A` (together with dense-subset criteria, uniform
convergence on totally bounded sets, subtype pullback/pushforward equivalences, dense-range
homomorphism pushforwards, finite-set criteria via `TwoSidedIdeal.quasicentralSet`, and a
sequential characterization in separable spaces) and Arveson's Hahn–Banach / Mazur construction of
the canonical increasing quasicentral approximate unit filter
`TwoSidedIdeal.quasicentralApproximateUnit`:

1. Along any eventually norm-bounded left approximate unit `l` of `I` (and in particular along any
   increasing approximate unit of `I`), the commutators `e * a - a * e` converge weakly to `0` in
   `A` (`TwoSidedIdeal.tendsto_toWeakSpace_commutator` and
   `TwoSidedIdeal.tendsto_toWeakSpace_commutator_of_isIncreasingApproximateUnit`).
2. Applying Mazur's lemma (`TauCeti.mem_closure_convexHull_range_of_tendsto_weak`) in the finite
   product `F → A` produces positive strict contractions in `I` above any given positive strict
   contraction `e₀ ∈ I` whose commutators with all elements of `F` have norm `< ε`
   (`TwoSidedIdeal.exists_ge_norm_lt_one_commutator_lt`).
3. These sections form a filter basis for `TwoSidedIdeal.quasicentralApproximateUnit I : Filter A`,
   whose pullback to `I.toNonUnitalStarSubalgebra` refines the canonical approximate unit of `I`,
   yielding `TwoSidedIdeal.isQuasicentralApproximateUnit_quasicentralApproximateUnit`,
   `TwoSidedIdeal.exists_isQuasicentralApproximateUnit`,
   `TwoSidedIdeal.exists_quasicentral_approximateUnit`, `TwoSidedIdeal.quasicentralSet_nonempty`,
   and, in the separable case, `TwoSidedIdeal.exists_seq_quasicentral_approximateUnit` and
   `TwoSidedIdeal.exists_seq_isQuasicentralApproximateUnit`.

## Main declarations

* `TwoSidedIdeal.IsQuasicentralApproximateUnit`: predicate that a filter `l : Filter A` on a
  seminormed ring `A` with a partial order is a proper filter eventually supported in
  `{e ∈ I | 0 ≤ e ∧ ‖e‖ ≤ 1}` along which left and right multiplications fix elements of `I` and
  commutators with elements of `A` tend to `0`.
* `TwoSidedIdeal.IsQuasicentralApproximateUnit.of_tendsto_mul_right_of_dense` and
  `of_tendsto_mul_left_of_dense`: check quasicentrality on a subset `sI` whose closure contains `I`
  and a dense subset `sA` of `A`.
* `TwoSidedIdeal.IsQuasicentralApproximateUnit.tendstoUniformlyOn_mul_right`,
  `tendstoUniformlyOn_commutator`, `tendstoUniformlyOn_mul_left`: uniform convergence of ideal
  multiplications on totally bounded subsets of `I.topologicalClosure` and of commutators on
  arbitrary totally bounded subsets of `A`.
* `TwoSidedIdeal.IsQuasicentralApproximateUnit.isApproximateUnit_comap_subtypeVal`,
  `TwoSidedIdeal.isQuasicentralApproximateUnit_map_subtypeVal_iff`, and
  `Filter.IsApproximateUnit.isQuasicentralApproximateUnit_map_subtypeVal`: subtype pullback and
  pushforward characterizations for an arbitrary two-sided ideal `I` of a seminormed ring.
* `TwoSidedIdeal.IsQuasicentralApproximateUnit.isIncreasingApproximateUnit_comap_subtypeVal`,
  `TwoSidedIdeal.isQuasicentralApproximateUnit_map_subtypeVal_iff_isIncreasingApproximateUnit`, and
  `Filter.IsIncreasingApproximateUnit.isQuasicentralApproximateUnit_map_subtypeVal`: C⋆-ideal
  subtype pullback and pushforward characterizations, automatic in commutative C⋆-algebras.
* `TwoSidedIdeal.IsQuasicentralApproximateUnit.map_of_continuous` and `map`: pushforward along
  dense-range homomorphisms.
* `TwoSidedIdeal.quasicentralSet` and
  `TwoSidedIdeal.exists_isQuasicentralApproximateUnit_iff_forall_finset`: finite-set quasicentral
  approximation neighborhoods and the finite-set criterion.
* `TwoSidedIdeal.tendsto_toWeakSpace_commutator` and
  `TwoSidedIdeal.tendsto_toWeakSpace_commutator_of_isIncreasingApproximateUnit`: weak convergence of
  commutators along any eventually norm-bounded left approximate unit of a closed two-sided ideal.
* `TwoSidedIdeal.exists_ge_norm_lt_one_commutator_lt`: finite-set commutator approximation by a
  positive strict contraction above a given positive strict contraction in a closed two-sided ideal.
* `TwoSidedIdeal.quasicentralApproximateUnit`: the canonical quasicentral approximate unit filter
  of a closed two-sided ideal, with basis `TwoSidedIdeal.hasBasis_quasicentralApproximateUnit`,
  membership characterization `TwoSidedIdeal.mem_quasicentralApproximateUnit_iff`, and universal
  property `TwoSidedIdeal.le_quasicentralApproximateUnit_iff`.
* `TwoSidedIdeal.isQuasicentralApproximateUnit_quasicentralApproximateUnit`,
  `TwoSidedIdeal.exists_isQuasicentralApproximateUnit`,
  `TwoSidedIdeal.exists_quasicentral_approximateUnit`, and `TwoSidedIdeal.quasicentralSet_nonempty`:
  Arveson's existence theorems.
* `TwoSidedIdeal.exists_isQuasicentralApproximateUnit_iff_exists_seq`,
  `TwoSidedIdeal.exists_seq_quasicentral_approximateUnit`, and
  `TwoSidedIdeal.exists_seq_isQuasicentralApproximateUnit`: sequential quasicentral approximate
  units in separable spaces.

## References

* William Arveson, *Notes on extensions of C*-algebras*, Duke Math. J. 44 (1977), 329–355,
  Theorem 1.
* Bruce Blackadar, *Operator Algebras: Theory of C*-Algebras and von Neumann Algebras*,
  Section II.4.3, Proposition II.4.3.2.
-/

public section

noncomputable section

open Filter Topology
open scoped CStarAlgebra ComplexOrder InnerProductSpace BigOperators

namespace TwoSidedIdeal

private theorem eventually_forall_mem_mul_sub_lt {α A : Type*} [NonUnitalSeminormedRing A]
    {I : TwoSidedIdeal A} {l : Filter α} {φ : α → A} (G : Finset I) {ε : ℝ} (hε : 0 < ε)
    (hmr : ∀ x ∈ G, Tendsto (fun a => φ a * (x : A)) l (𝓝 (x : A)))
    (hml : ∀ x ∈ G, Tendsto (fun a => (x : A) * φ a) l (𝓝 (x : A))) :
    ∀ᶠ a in l, ∀ x ∈ G, ‖φ a * (x : A) - x‖ < ε ∧ ‖(x : A) * φ a - x‖ < ε :=
  G.eventually_all.mpr fun x hx =>
    (TauCeti.tendsto_nhds_iff_norm_sub_lt.mp (hmr x hx) ε hε).and
      (TauCeti.tendsto_nhds_iff_norm_sub_lt.mp (hml x hx) ε hε)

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
  tendsto_mul_left x :=
    TauCeti.tendsto_mul_left_subtypeVal_iff.mp ((hl.tendsto_mul_left x.property).comp tendsto_comap)
  tendsto_mul_right x :=
    TauCeti.tendsto_mul_right_subtypeVal_iff.mp
      ((hl.tendsto_mul_right x.property).comp tendsto_comap)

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
      (fun x hx => tendsto_map'_iff.mpr <|
        TauCeti.tendsto_mul_right_subtypeVal_iff.mpr (hl.tendsto_mul_right ⟨x, hx⟩))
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

section CStarAlgebra

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]

/-- A quasicentral approximate unit for `⊤` is precisely an increasing approximate unit of `A`. -/
@[simp]
theorem isQuasicentralApproximateUnit_top_iff {l : Filter A} :
    (⊤ : TwoSidedIdeal A).IsQuasicentralApproximateUnit l ↔ l.IsIncreasingApproximateUnit :=
  ⟨fun hl => { neBot := hl.neBot
               tendsto_mul_left := fun _ => hl.tendsto_mul_left (TwoSidedIdeal.mem_top A)
               tendsto_mul_right := fun _ => hl.tendsto_mul_right (TwoSidedIdeal.mem_top A)
               eventually_nonneg := hl.eventually_nonneg
               eventually_norm := hl.eventually_norm },
   fun hl => { neBot := hl.neBot
               eventually_mem := Eventually.of_forall fun _ => TwoSidedIdeal.mem_top A
               eventually_nonneg := hl.eventually_nonneg
               eventually_norm := hl.eventually_norm
               tendsto_mul_right := fun _ => hl.tendsto_mul_right _
               tendsto_mul_left := fun _ => hl.tendsto_mul_left _
               tendsto_commutator := fun a => by
                 simpa only [sub_self] using (hl.tendsto_mul_right a).sub (hl.tendsto_mul_left a) }⟩

/-- Pulling a quasicentral approximate unit of a closed two-sided ideal `I` back along
`Subtype.val : I → A` produces an increasing approximate unit of the C⋆-algebra `I`. -/
theorem IsQuasicentralApproximateUnit.isIncreasingApproximateUnit_comap_subtypeVal
    {I : TwoSidedIdeal A} [IsClosed (I : Set A)] {l : Filter A}
    (hl : I.IsQuasicentralApproximateUnit l) :
    (l.comap (Subtype.val : I → A)).IsIncreasingApproximateUnit where
  toIsApproximateUnit := hl.isApproximateUnit_comap_subtypeVal
  eventually_nonneg := hl.eventually_nonneg_comap_subtypeVal
  eventually_norm := hl.eventually_norm_comap_subtypeVal

/-- Pushing a filter `l : Filter I` on a closed two-sided ideal `I` forward along `Subtype.val`
yields a quasicentral approximate unit of `I` if and only if `l` is an increasing approximate unit
of `I` along which ambient commutators tend to `0`. -/
theorem isQuasicentralApproximateUnit_map_subtypeVal_iff_isIncreasingApproximateUnit
    {I : TwoSidedIdeal A} [IsClosed (I : Set A)] {l : Filter I} :
    I.IsQuasicentralApproximateUnit (l.map (Subtype.val : I → A)) ↔
      l.IsIncreasingApproximateUnit ∧
        ∀ a : A, Tendsto (fun e : I => (e : A) * a - a * (e : A)) l (𝓝 0) := by
  rw [isQuasicentralApproximateUnit_map_subtypeVal_iff]
  exact ⟨fun ⟨hl, hn, hno, hc⟩ => ⟨⟨hl, hn, hno⟩, hc⟩,
    fun ⟨hl, hc⟩ => ⟨hl.toIsApproximateUnit, hl.eventually_nonneg, hl.eventually_norm, hc⟩⟩

/-- In a star-ordered unital C⋆-algebra, `pure 1` is a quasicentral approximate unit for `⊤`. -/
theorem IsQuasicentralApproximateUnit.top_pure_one {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] : (⊤ : TwoSidedIdeal A).IsQuasicentralApproximateUnit (pure 1) :=
  isQuasicentralApproximateUnit_top_iff.mpr (.pure_one A)

/-- In a commutative C⋆-algebra, every increasing approximate unit of a closed two-sided ideal
pushed forward along `Subtype.val` to the ambient algebra is automatically quasicentral. -/
theorem _root_.Filter.IsIncreasingApproximateUnit.isQuasicentralApproximateUnit_map_subtypeVal
    {A : Type*} [NonUnitalCommCStarAlgebra A] [PartialOrder A] {I : TwoSidedIdeal A}
    [IsClosed (I : Set A)] {l : Filter I} (hl : l.IsIncreasingApproximateUnit) :
    I.IsQuasicentralApproximateUnit (l.map (Subtype.val : I → A)) :=
  hl.toIsApproximateUnit.isQuasicentralApproximateUnit_map_subtypeVal
    hl.eventually_nonneg hl.eventually_norm

end CStarAlgebra

section Map

variable {A B F : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [FunLike F A B] [NonUnitalAlgHomClass F ℂ A B] [StarHomClass F A B]

/-- The image of a quasicentral approximate unit of `I` under a dense-range `⋆`-algebra
homomorphism `f` between star-ordered C⋆-algebras is a quasicentral approximate unit of
`I.map f`. -/
theorem IsQuasicentralApproximateUnit.map {I : TwoSidedIdeal A} {l : Filter A}
    (hl : I.IsQuasicentralApproximateUnit l) (f : F) (hf : DenseRange f) :
    (I.map f).IsQuasicentralApproximateUnit (l.map f) :=
  hl.map_of_continuous f (map_continuous f) (fun _ => map_nonneg f)
    (fun e he => (NonUnitalStarAlgHom.norm_apply_le f e).trans he) hf

end Map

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

/-- `I.quasicentralSet G F ε` is antitone in `(G, F)` and monotone in `ε`. -/
theorem quasicentralSet_subset_quasicentralSet (I : TwoSidedIdeal A) {G₁ G₂ : Finset I}
    (hG : G₁ ⊆ G₂) {F₁ F₂ : Finset A} (hF : F₁ ⊆ F₂) {ε₁ ε₂ : ℝ} (hε : ε₂ ≤ ε₁) :
    I.quasicentralSet G₂ F₂ ε₂ ⊆ I.quasicentralSet G₁ F₁ ε₁ := by
  intro _ he
  obtain ⟨h1, h2, h3, h4, h5⟩ := mem_quasicentralSet_iff.mp he
  exact mem_quasicentralSet_iff.mpr ⟨h1, h2, h3,
    fun x hx => ⟨(h4 x (hG hx)).1.trans_le hε, (h4 x (hG hx)).2.trans_le hε⟩,
    fun a ha => (h5 a (hF ha)).trans_le hε⟩

/-- Finite-set criterion: `I` admits a quasicentral approximate unit iff for every finite subset
`G` of `I`, every finite subset `F` of `A`, and every `ε > 0`, there exists a single contraction
`e ∈ I` satisfying `0 ≤ e` in the supplied order that fixes `G` on both sides and commutes with
`F` with errors strictly less than `ε`. -/
theorem exists_isQuasicentralApproximateUnit_iff_forall_finset (I : TwoSidedIdeal A) :
    (∃ l : Filter A, I.IsQuasicentralApproximateUnit l) ↔
      ∀ G : Finset I, ∀ F : Finset A, ∀ ε > 0,
        ∃ e ∈ I, 0 ≤ e ∧ ‖e‖ ≤ 1 ∧
          (∀ x ∈ G, ‖e * (x : A) - x‖ < ε ∧ ‖(x : A) * e - x‖ < ε) ∧
          (∀ a ∈ F, ‖e * a - a * e‖ < ε) := by
  classical
  constructor
  · rintro ⟨l, hl⟩ G F ε hε
    have := hl.neBot
    have hG := eventually_forall_mem_mul_sub_lt (I := I) (φ := id) G hε
      (fun x _ => hl.tendsto_mul_right x.property) (fun x _ => hl.tendsto_mul_left x.property)
    have hF : ∀ᶠ e in l, ∀ a ∈ F, ‖e * a - a * e‖ < ε :=
      F.eventually_all.mpr fun a _ =>
        (TauCeti.tendsto_nhds_iff_norm_sub_lt.mp (hl.tendsto_commutator a) ε hε).mono fun _ ha =>
          by simpa only [sub_zero] using ha
    exact (hl.eventually_mem.and (hl.eventually_nonneg.and
      (hl.eventually_norm.and (hG.and hF)))).exists
  · intro h
    let l : Filter A :=
      ⨅ (p : Finset I × Finset A × ℝ) (_ : 0 < p.2.2), 𝓟 (I.quasicentralSet p.1 p.2.1 p.2.2)
    have hbasis : l.HasBasis (fun p : Finset I × Finset A × ℝ => 0 < p.2.2)
        (fun p => I.quasicentralSet p.1 p.2.1 p.2.2) := by
      refine hasBasis_biInf_principal' ?_ ⟨(∅, ∅, 1), zero_lt_one⟩
      rintro ⟨G₁, F₁, ε₁⟩ hε₁ ⟨G₂, F₂, ε₂⟩ hε₂
      exact ⟨(G₁ ∪ G₂, F₁ ∪ F₂, min ε₁ ε₂), lt_min hε₁ hε₂,
        quasicentralSet_subset_quasicentralSet I Finset.subset_union_left
          Finset.subset_union_left (min_le_left _ _),
        quasicentralSet_subset_quasicentralSet I Finset.subset_union_right
          Finset.subset_union_right (min_le_right _ _)⟩
    have hne : l.NeBot := hbasis.neBot_iff.mpr fun {p} hp => h p.1 p.2.1 p.2.2 hp
    have hmem_set (G : Finset I) (F : Finset A) {ε : ℝ} (hε : 0 < ε) :
        ∀ᶠ e in l, e ∈ I.quasicentralSet G F ε :=
      hbasis.mem_of_mem (i := (G, F, ε)) hε
    refine ⟨l, {
      neBot := hne
      eventually_mem := (hmem_set ∅ ∅ zero_lt_one).mono fun _ he => he.1
      eventually_nonneg := (hmem_set ∅ ∅ zero_lt_one).mono fun _ he => he.2.1
      eventually_norm := (hmem_set ∅ ∅ zero_lt_one).mono fun _ he => he.2.2.1
      tendsto_mul_right := fun {x} hx => TauCeti.tendsto_nhds_iff_norm_sub_lt.mpr fun _ hε =>
        (hmem_set {⟨x, hx⟩} ∅ hε).mono fun _ he =>
          (he.2.2.2.1 ⟨x, hx⟩ (Finset.mem_singleton_self _)).1
      tendsto_mul_left := fun {x} hx => TauCeti.tendsto_nhds_iff_norm_sub_lt.mpr fun _ hε =>
        (hmem_set {⟨x, hx⟩} ∅ hε).mono fun _ he =>
          (he.2.2.2.1 ⟨x, hx⟩ (Finset.mem_singleton_self _)).2
      tendsto_commutator := fun a => TauCeti.tendsto_nhds_iff_norm_sub_lt.mpr fun _ hε =>
        (hmem_set ∅ {a} hε).mono fun _ he => by
          simpa only [sub_zero] using he.2.2.2.2 a (Finset.mem_singleton_self a) }⟩

end QuasicentralSet

section WeakConvergence

variable {A : Type*} [NonUnitalCStarAlgebra A] (I : TwoSidedIdeal A) [hI : IsClosed (I : Set A)]

/-- Along any eventually norm-bounded left approximate unit of a closed two-sided ideal `I`, the
commutators `e * a - a * e` converge weakly to `0` in `A` for every `a : A`. -/
theorem tendsto_toWeakSpace_commutator {l : Filter I.toNonUnitalStarSubalgebra} [l.NeBot] {C : ℝ}
    (hC : ∀ᶠ e in l, ‖e‖ ≤ C)
    (hl : ∀ x : I.toNonUnitalStarSubalgebra, Tendsto (· * x) l (𝓝 x)) (a : A) :
    Tendsto (fun e : I.toNonUnitalStarSubalgebra =>
        toWeakSpace ℂ A ((e : A) * a - a * (e : A)))
      l (𝓝 (toWeakSpace ℂ A 0)) := by
  let := CStarAlgebra.spectralOrder A
  have := CStarAlgebra.spectralOrderedRing A
  let S := I.toNonUnitalStarSubalgebra
  rw [TauCeti.CStarAlgebra.tendsto_toWeakSpace_iff_forall_positiveContinuousLinearMap]
  intro ω
  rw [map_zero]
  let π := ω.gnsNonUnitalStarAlgHom
  let ξ := ω.gnsNonUnitalVector
  let πS : S →⋆ₙₐ[ℂ] (ω.GNS →L[ℂ] ω.GNS) :=
    π.comp (NonUnitalStarSubalgebraClass.subtype S)
  let P : ω.GNS →L[ℂ] ω.GNS := πS.nonUnitalMultiplierExtension 1
  let T : ω.GNS →L[ℂ] ω.GNS := π a
  have hPT : P * T = T * P :=
    (π.commute_nonUnitalMultiplierExtension_one I.mul_mem_toNonUnitalStarSubalgebra a).eq
  -- In the GNS representation `π`, `πS e → P` strongly along `l`.
  have hstrong : ∀ v : ω.GNS, Tendsto (fun e : S => πS e v) l (𝓝 (P v)) := fun v => by
    simpa only [DoubleCentralizer.one_fst, one_apply_eq_self] using
      πS.tendsto_nonUnitalMultiplierExtension_apply hC hl 1 v
  -- Evaluate `ω (e * a - a * e)` as a difference of inner products and pass to the limit.
  have hvec : ∀ b : A, ⟪ξ, π b ξ⟫_ℂ = ω b := fun b => by
    simp [π, ξ]
  have hterm : ∀ e : S, ω ((e : A) * a - a * (e : A)) =
      ⟪ξ, πS e (T ξ)⟫_ℂ - ⟪ξ, T (πS e ξ)⟫_ℂ := fun e => by
    simp only [πS, T, NonUnitalStarAlgHom.comp_apply, NonUnitalStarSubalgebraClass.coe_subtype]
    rw [map_sub, ← hvec ((e : A) * a), ← hvec (a * (e : A)), map_mul, map_mul,
      mul_apply_eq_comp, mul_apply_eq_comp]
  have hinner₁ : Tendsto (fun e : S => ⟪ξ, πS e (T ξ)⟫_ℂ) l (𝓝 ⟪ξ, P (T ξ)⟫_ℂ) :=
    ((continuous_const.inner continuous_id).tendsto _).comp (hstrong (T ξ))
  have hinner₂ : Tendsto (fun e : S => ⟪ξ, T (πS e ξ)⟫_ℂ) l (𝓝 ⟪ξ, T (P ξ)⟫_ℂ) :=
    ((continuous_const.inner continuous_id).tendsto _).comp
      ((T.continuous.tendsto _).comp (hstrong ξ))
  have hdiff := hinner₁.sub hinner₂
  have hzero : ⟪ξ, P (T ξ)⟫_ℂ - ⟪ξ, T (P ξ)⟫_ℂ = 0 := by
    have hEq : P (T ξ) = T (P ξ) := by
      simpa only [mul_apply_eq_comp] using congrArg (fun op : ω.GNS →L[ℂ] ω.GNS => op ξ) hPT
    rw [hEq, sub_self]
  rw [hzero] at hdiff
  exact hdiff.congr fun e => (hterm e).symm

/-- Along any increasing approximate unit of a closed two-sided ideal `I`, the commutators
`e * a - a * e` converge weakly to `0` in `A` for every `a : A`. -/
theorem tendsto_toWeakSpace_commutator_of_isIncreasingApproximateUnit [PartialOrder A]
    {l : Filter I.toNonUnitalStarSubalgebra} (hl : l.IsIncreasingApproximateUnit) (a : A) :
    Tendsto (fun e : I.toNonUnitalStarSubalgebra =>
        toWeakSpace ℂ A ((e : A) * a - a * (e : A)))
      l (𝓝 (toWeakSpace ℂ A 0)) :=
  have := hl.neBot
  I.tendsto_toWeakSpace_commutator hl.eventually_norm hl.tendsto_mul_right a

end WeakConvergence

section Quasicentral

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  (I : TwoSidedIdeal A) [hI : IsClosed (I : Set A)]

/-- Given a positive strict contraction `e₀` in a closed two-sided ideal `I`, a finite set `F` of
elements of `A`, and `ε > 0`, there exists a positive contraction `e ∈ I` above `e₀` whose
commutator with every element of `F` has norm strictly less than `ε`. -/
private theorem exists_ge_norm_le_one_commutator_lt {e₀ : A} (he₀I : e₀ ∈ I) (he₀₀ : 0 ≤ e₀)
    (he₀₁ : ‖e₀‖ < 1) (F : Finset A) {ε : ℝ} (hε : 0 < ε) :
    ∃ e ∈ I, e₀ ≤ e ∧ ‖e‖ ≤ 1 ∧ ∀ a ∈ F, ‖e * a - a * e‖ < ε := by
  classical
  -- 1. Weak convergence of commutators along the approximate-unit tail `U = {e ≥ e₀ | ‖e‖ ≤ 1}`.
  let S := I.toNonUnitalStarSubalgebra
  let s₀ : S := ⟨e₀, I.mem_toNonUnitalStarSubalgebra.mpr he₀I⟩
  let U : Set S := {e : S | s₀ ≤ e ∧ ‖e‖ ≤ 1}
  have hU_mem : U ∈ CStarAlgebra.approximateUnit S := by
    have hU_eq : U = {x : S | s₀ ≤ x} ∩ Metric.closedBall 0 1 := by
      ext x
      simp [U, Metric.mem_closedBall]
    rw [hU_eq]
    exact (CStarAlgebra.hasBasis_approximateUnit S).mem_of_mem ⟨he₀₀, he₀₁⟩
  let lU : Filter U := (CStarAlgebra.approximateUnit S).comap ((↑) : U → S)
  have hlU_neBot : lU.NeBot :=
    Filter.comap_coe_neBot_of_le_principal (le_principal_iff.mpr hU_mem)
  let φ : U → (F → A) := fun e a => ((e.val : A) * a.val - a.val * (e.val : A))
  have hweak : Tendsto (fun e : U => toWeakSpace ℂ (F → A) (φ e)) lU
      (𝓝 (toWeakSpace ℂ (F → A) 0)) :=
    TauCeti.tendsto_toWeakSpace_pi_iff.mpr fun a =>
      (I.tendsto_toWeakSpace_commutator_of_isIncreasingApproximateUnit
        (CStarAlgebra.increasingApproximateUnit S) a.val).comp tendsto_comap
  -- 2. Apply Mazur's lemma to find a convex combination with small commutator norms on `F`.
  have h0_mem : (0 : F → A) ∈ closure (convexHull ℝ (Set.range φ)) :=
    TauCeti.mem_closure_convexHull_range_of_tendsto_weak hweak
  obtain ⟨y, hy_ball, hy_hull⟩ :=
    mem_closure_iff_nhds.mp h0_mem (Metric.ball 0 ε) (Metric.ball_mem_nhds 0 hε)
  rw [convexHull_range_eq_exists_affineCombination] at hy_hull
  obtain ⟨s, w, hw, hsum, rfl⟩ := hy_hull
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hsum] at hy_ball
  -- 3. Verify that the convex combination lies in `I`, dominates `e₀`, and is a contraction.
  let e : S := ∑ i ∈ s, w i • i.val
  have he_ge : s₀ ≤ e := by
    have h1 : s₀ = ∑ i ∈ s, w i • s₀ := by rw [← Finset.sum_smul, hsum, one_smul]
    rw [h1]
    exact Finset.sum_le_sum fun i hi => smul_le_smul_of_nonneg_left i.property.1 (hw i hi)
  have he_coe : (e : A) = ∑ i ∈ s, w i • (i.val : A) := by simp [e]
  have he_norm : ‖(e : A)‖ ≤ 1 := by
    calc ‖(e : A)‖ = ‖∑ i ∈ s, w i • (i.val : A)‖ := by rw [he_coe]
      _ ≤ ∑ i ∈ s, ‖w i • (i.val : A)‖ := norm_sum_le s _
      _ = ∑ i ∈ s, w i * ‖(i.val : A)‖ := Finset.sum_congr rfl fun i hi => by
          rw [norm_smul, Real.norm_of_nonneg (hw i hi)]
      _ ≤ ∑ i ∈ s, w i * 1 := Finset.sum_le_sum fun i hi =>
          mul_le_mul_of_nonneg_left i.property.2 (hw i hi)
      _ = 1 := by simp [hsum]
  refine ⟨(e : A), I.mem_toNonUnitalStarSubalgebra.mp e.property, he_ge, he_norm, fun a ha => ?_⟩
  have hcomm : (e : A) * a - a * (e : A) = (∑ i ∈ s, w i • φ i) ⟨a, ha⟩ := by
    simp only [he_coe, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib,
      Finset.sum_apply, Pi.smul_apply, φ, smul_mul_assoc, mul_smul_comm, smul_sub]
  rw [hcomm]
  have hy_lt : ‖∑ i ∈ s, w i • φ i‖ < ε := by simpa [Metric.mem_ball] using hy_ball
  exact (norm_le_pi_norm (∑ i ∈ s, w i • φ i) ⟨a, ha⟩).trans_lt hy_lt

/-- Given a positive strict contraction `e₀` in a closed two-sided ideal `I`, a finite set `F` of
elements of `A`, and `ε > 0`, there exists a positive strict contraction `e ∈ I` above `e₀` whose
commutator with every element of `F` has norm strictly less than `ε`. -/
theorem exists_ge_norm_lt_one_commutator_lt {e₀ : A} (he₀I : e₀ ∈ I) (he₀₀ : 0 ≤ e₀)
    (he₀₁ : ‖e₀‖ < 1) (F : Finset A) {ε : ℝ} (hε : 0 < ε) :
    ∃ e ∈ I, e₀ ≤ e ∧ ‖e‖ < 1 ∧ ∀ a ∈ F, ‖e * a - a * e‖ < ε := by
  let t : ℝ := (1 + ‖e₀‖) / 2
  have ht_pos : 0 < t := by
    have := norm_nonneg e₀
    positivity
  have ht_lt : t < 1 := by
    dsimp [t]
    linarith
  have he₀'_mem : t⁻¹ • e₀ ∈ I := by
    rw [← Complex.coe_smul]
    exact I.smul_mem_of_isClosed _ he₀I
  have he₀'_nonneg : 0 ≤ t⁻¹ • e₀ := smul_nonneg (inv_nonneg.mpr ht_pos.le) he₀₀
  have he₀'_norm : ‖t⁻¹ • e₀‖ < 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht_pos.le), inv_mul_lt_iff₀ ht_pos, mul_one]
    dsimp [t]
    linarith
  obtain ⟨e, heI, he_ge, he_norm, he_comm⟩ :=
    I.exists_ge_norm_le_one_commutator_lt he₀'_mem he₀'_nonneg he₀'_norm F hε
  refine ⟨t • e, ?_, ?_, ?_, fun a ha => ?_⟩
  · rw [← Complex.coe_smul]
    exact I.smul_mem_of_isClosed _ heI
  · simpa [smul_smul, mul_inv_cancel₀ ht_pos.ne'] using
      smul_le_smul_of_nonneg_left he_ge ht_pos.le
  · rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
    exact (mul_le_of_le_one_right ht_pos.le he_norm).trans_lt ht_lt
  · have hEq : (t • e) * a - a * (t • e) = t • (e * a - a * e) := by
      rw [smul_mul_assoc, mul_smul_comm, smul_sub]
    rw [hEq, norm_smul, Real.norm_of_nonneg ht_pos.le]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht_lt.le).trans_lt (he_comm a ha)

/-- Filter basis generating the canonical quasicentral approximate unit of a closed two-sided
ideal `I`. -/
private lemma isBasis_quasicentralApproximateUnit :
    IsBasis (fun p : {e₀ : A // e₀ ∈ I ∧ 0 ≤ e₀ ∧ ‖e₀‖ < 1} × Finset A × ℝ => 0 < p.snd.snd)
      (fun p => {e : A | e ∈ I ∧ (p.fst : A) ≤ e ∧ ‖e‖ ≤ 1 ∧
        ∀ a ∈ p.snd.fst, ‖e * a - a * e‖ < p.snd.snd}) where
  nonempty := ⟨(⟨0, I.zero_mem, le_rfl, by simp⟩, ∅, 1), zero_lt_one⟩
  inter {p q} hp hq := by
    classical
    let S := I.toNonUnitalStarSubalgebra
    let x : S := ⟨p.fst.val, I.mem_toNonUnitalStarSubalgebra.mpr p.fst.property.1⟩
    let y : S := ⟨q.fst.val, I.mem_toNonUnitalStarSubalgebra.mpr q.fst.property.1⟩
    have hx : x ∈ {z : S | 0 ≤ z} ∩ Metric.ball 0 1 :=
      ⟨p.fst.property.2.1, by simpa [x] using p.fst.property.2.2⟩
    have hy : y ∈ {z : S | 0 ≤ z} ∩ Metric.ball 0 1 :=
      ⟨q.fst.property.2.1, by simpa [y] using q.fst.property.2.2⟩
    obtain ⟨z, ⟨hz₀, hz₁⟩, hxz, hyz⟩ := CStarAlgebra.directedOn_nonneg_ball x hx y hy
    have hxz' : (p.fst : A) ≤ (z : A) := hxz
    have hyz' : (q.fst : A) ≤ (z : A) := hyz
    refine ⟨(⟨z.val, I.mem_toNonUnitalStarSubalgebra.mp z.property, hz₀, by simpa using hz₁⟩,
      p.snd.fst ∪ q.snd.fst, min p.snd.snd q.snd.snd), lt_min hp hq, fun e he => ?_⟩
    exact ⟨⟨he.1, hxz'.trans he.2.1, he.2.2.1, fun a ha =>
        (he.2.2.2 a (Finset.mem_union_left _ ha)).trans_le (min_le_left _ _)⟩,
      ⟨he.1, hyz'.trans he.2.1, he.2.2.1, fun a ha =>
        (he.2.2.2 a (Finset.mem_union_right _ ha)).trans_le (min_le_right _ _)⟩⟩

/-- The canonical quasicentral approximate unit filter of a closed two-sided ideal `I` in `A`,
generated by sections `{e ∈ I | e₀ ≤ e ∧ ‖e‖ ≤ 1 ∧ ∀ a ∈ F, ‖e * a - a * e‖ < ε}` where `e₀ ∈ I`
is a positive strict contraction, `F` is a finite subset of `A`, and `ε > 0`. -/
def quasicentralApproximateUnit : Filter A :=
  I.isBasis_quasicentralApproximateUnit.filter

/-- Basis characterization of `I.quasicentralApproximateUnit`. -/
theorem hasBasis_quasicentralApproximateUnit :
    I.quasicentralApproximateUnit.HasBasis
      (fun p : {e₀ : A // e₀ ∈ I ∧ 0 ≤ e₀ ∧ ‖e₀‖ < 1} × Finset A × ℝ => 0 < p.snd.snd)
      (fun p => {e : A | e ∈ I ∧ (p.fst : A) ≤ e ∧ ‖e‖ ≤ 1 ∧
        ∀ a ∈ p.snd.fst, ‖e * a - a * e‖ < p.snd.snd}) :=
  I.isBasis_quasicentralApproximateUnit.hasBasis

/-- Membership in `I.quasicentralApproximateUnit` expressed with separate witnesses: a positive
strict contraction `e₀ ∈ I`, a finite subset `F` of `A`, and a tolerance `ε > 0` whose
corresponding section lies in `s`. -/
theorem mem_quasicentralApproximateUnit_iff {s : Set A} :
    s ∈ I.quasicentralApproximateUnit ↔
      ∃ e₀ ∈ I, 0 ≤ e₀ ∧ ‖e₀‖ < 1 ∧ ∃ F : Finset A, ∃ ε > 0,
        {e : A | e ∈ I ∧ e₀ ≤ e ∧ ‖e‖ ≤ 1 ∧ ∀ a ∈ F, ‖e * a - a * e‖ < ε} ⊆ s := by
  rw [I.hasBasis_quasicentralApproximateUnit.mem_iff]
  constructor
  · rintro ⟨⟨⟨e₀, he₀I, he₀₀, he₀₁⟩, F, ε⟩, hε, hs⟩
    exact ⟨e₀, he₀I, he₀₀, he₀₁, F, ε, hε, hs⟩
  · rintro ⟨e₀, he₀I, he₀₀, he₀₁, F, ε, hε, hs⟩
    exact ⟨(⟨e₀, he₀I, he₀₀, he₀₁⟩, F, ε), hε, hs⟩

instance neBot_quasicentralApproximateUnit : I.quasicentralApproximateUnit.NeBot :=
  I.hasBasis_quasicentralApproximateUnit.neBot_iff.mpr fun {p} hp => by
    obtain ⟨e, heI, he_ge, he_norm, he_comm⟩ :=
      I.exists_ge_norm_lt_one_commutator_lt p.fst.property.1 p.fst.property.2.1
        p.fst.property.2.2 p.snd.fst hp
    exact ⟨e, heI, he_ge, he_norm.le, he_comm⟩

/-- Elements of `I.quasicentralApproximateUnit` eventually lie in `I` and are positive
contractions. -/
theorem eventually_mem_quasicentralApproximateUnit :
    ∀ᶠ e in I.quasicentralApproximateUnit, e ∈ I ∧ 0 ≤ e ∧ ‖e‖ ≤ 1 := by
  refine Filter.mem_of_superset
    (I.hasBasis_quasicentralApproximateUnit.mem_of_mem (i := (⟨0, I.zero_mem, le_rfl, by simp⟩,
      ∅, 1)) zero_lt_one) ?_
  intro e he
  exact ⟨he.1, he.2.1, he.2.2.1⟩

/-- The pullback of `I.quasicentralApproximateUnit` to `I.toNonUnitalStarSubalgebra` refines
`CStarAlgebra.approximateUnit I.toNonUnitalStarSubalgebra`. -/
theorem comap_quasicentralApproximateUnit_le :
    I.quasicentralApproximateUnit.comap ((↑) : I.toNonUnitalStarSubalgebra → A) ≤
      CStarAlgebra.approximateUnit I.toNonUnitalStarSubalgebra := by
  let S := I.toNonUnitalStarSubalgebra
  refine (CStarAlgebra.hasBasis_approximateUnit S).ge_iff.mpr fun s₀ hs₀ => ?_
  rw [Filter.mem_comap]
  refine ⟨{e : A | e ∈ I ∧ (s₀ : A) ≤ e ∧ ‖e‖ ≤ 1 ∧ ∀ a ∈ (∅ : Finset A), ‖e * a - a * e‖ < 1},
    I.hasBasis_quasicentralApproximateUnit.mem_of_mem
      (i := (⟨s₀.val, I.mem_toNonUnitalStarSubalgebra.mp s₀.property, hs₀.1, hs₀.2⟩, ∅, 1))
      zero_lt_one, ?_⟩
  intro x hx
  exact ⟨hx.2.1, by simpa [Metric.mem_closedBall] using hx.2.2.1⟩

/-- The pullback of `I.quasicentralApproximateUnit` to `I.toNonUnitalStarSubalgebra` is an
increasing approximate unit of `I.toNonUnitalStarSubalgebra`. -/
theorem isIncreasingApproximateUnit_comap_quasicentralApproximateUnit :
    (I.quasicentralApproximateUnit.comap
      ((↑) : I.toNonUnitalStarSubalgebra → A)).IsIncreasingApproximateUnit := by
  have hmem : (I.toNonUnitalStarSubalgebra : Set A) ∈ I.quasicentralApproximateUnit :=
    I.eventually_mem_quasicentralApproximateUnit.mono fun _ he =>
      I.mem_toNonUnitalStarSubalgebra.mpr he.1
  have : (I.quasicentralApproximateUnit.comap ((↑) : I.toNonUnitalStarSubalgebra → A)).NeBot :=
    Filter.comap_coe_neBot_of_le_principal (le_principal_iff.mpr hmem)
  exact (CStarAlgebra.increasingApproximateUnit I.toNonUnitalStarSubalgebra).mono
    I.comap_quasicentralApproximateUnit_le

/-- Pushing forward the pullback of `I.quasicentralApproximateUnit` to
`I.toNonUnitalStarSubalgebra` recovers `I.quasicentralApproximateUnit`. -/
@[simp]
theorem map_comap_quasicentralApproximateUnit :
    (I.quasicentralApproximateUnit.comap ((↑) : I.toNonUnitalStarSubalgebra → A)).map
      ((↑) : I.toNonUnitalStarSubalgebra → A) = I.quasicentralApproximateUnit := by
  have hmem : (I.toNonUnitalStarSubalgebra : Set A) ∈ I.quasicentralApproximateUnit :=
    I.eventually_mem_quasicentralApproximateUnit.mono fun _ he =>
      I.mem_toNonUnitalStarSubalgebra.mpr he.1
  rw [Filter.map_comap, Subtype.range_coe, inf_eq_left.mpr (le_principal_iff.mpr hmem)]

/-- `I.quasicentralApproximateUnit` is a left approximate unit for `I`. -/
theorem tendsto_mul_right_quasicentralApproximateUnit {a : A} (ha : a ∈ I) :
    Tendsto (fun e => e * a) I.quasicentralApproximateUnit (𝓝 a) := by
  have hS := I.isIncreasingApproximateUnit_comap_quasicentralApproximateUnit.tendsto_mul_right
    ⟨a, I.mem_toNonUnitalStarSubalgebra.mpr ha⟩
  rw [← I.map_comap_quasicentralApproximateUnit, Filter.tendsto_map'_iff]
  exact ((continuous_subtypeVal.tendsto _).comp hS).congr fun x => by
    simp only [Function.comp_apply, MulMemClass.coe_mul]

/-- `I.quasicentralApproximateUnit` is a right approximate unit for `I`. -/
theorem tendsto_mul_left_quasicentralApproximateUnit {a : A} (ha : a ∈ I) :
    Tendsto (fun e => a * e) I.quasicentralApproximateUnit (𝓝 a) := by
  have hS := I.isIncreasingApproximateUnit_comap_quasicentralApproximateUnit.tendsto_mul_left
    ⟨a, I.mem_toNonUnitalStarSubalgebra.mpr ha⟩
  rw [← I.map_comap_quasicentralApproximateUnit, Filter.tendsto_map'_iff]
  exact ((continuous_subtypeVal.tendsto _).comp hS).congr fun x => by
    simp only [Function.comp_apply, MulMemClass.coe_mul]

/-- `I.quasicentralApproximateUnit` is quasicentral in `A`: `e * a - a * e → 0` for every
`a : A`. -/
theorem tendsto_commutator_quasicentralApproximateUnit (a : A) :
    Tendsto (fun e => e * a - a * e) I.quasicentralApproximateUnit (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  refine Filter.mem_of_superset
    (I.hasBasis_quasicentralApproximateUnit.mem_of_mem
      (i := (⟨0, I.zero_mem, le_rfl, by simp⟩, {a}, ε)) hε) ?_
  intro e he
  simpa [dist_zero_right] using he.2.2.2 a (Finset.mem_singleton_self a)

/-- A filter `l` on `A` refines `I.quasicentralApproximateUnit` if and only if it refines the image
of `CStarAlgebra.approximateUnit I.toNonUnitalStarSubalgebra` under coercion and every ambient
commutator `e * a - a * e` tends to `0` along `l`. -/
theorem le_quasicentralApproximateUnit_iff {l : Filter A} :
    l ≤ I.quasicentralApproximateUnit ↔
      l ≤ (CStarAlgebra.approximateUnit I.toNonUnitalStarSubalgebra).map
          ((↑) : I.toNonUnitalStarSubalgebra → A) ∧
        ∀ a : A, Tendsto (fun e => e * a - a * e) l (𝓝 0) := by
  refine ⟨fun hle => ⟨hle.trans ?_,
      fun a => (I.tendsto_commutator_quasicentralApproximateUnit a).mono_left hle⟩, ?_⟩
  · exact I.map_comap_quasicentralApproximateUnit ▸
      Filter.map_mono I.comap_quasicentralApproximateUnit_le
  · rintro ⟨hle, hcomm⟩
    refine I.hasBasis_quasicentralApproximateUnit.ge_iff.mpr
      fun ⟨⟨e₀, he₀I, he₀₀, he₀₁⟩, F, ε⟩ hε => ?_
    let S := I.toNonUnitalStarSubalgebra
    let s₀ : S := ⟨e₀, I.mem_toNonUnitalStarSubalgebra.mpr he₀I⟩
    have hs₀_mem : ((↑) '' ({x : S | s₀ ≤ x} ∩ Metric.closedBall 0 1) : Set A) ∈ l :=
      hle (Filter.image_mem_map ((CStarAlgebra.hasBasis_approximateUnit S).mem_of_mem ⟨he₀₀, he₀₁⟩))
    have hcomm_mem : ∀ᶠ e in l, ∀ a ∈ F, ‖e * a - a * e‖ < ε := by
      rw [Filter.eventually_all_finset]
      intro a _
      simpa [dist_zero_right] using Metric.tendsto_nhds.mp (hcomm a) ε hε
    filter_upwards [hs₀_mem, hcomm_mem] with e he₁ he₂
    rcases he₁ with ⟨x, hx, rfl⟩
    exact ⟨I.mem_toNonUnitalStarSubalgebra.mp x.property, hx.1,
      by simpa [Metric.mem_closedBall] using hx.2, he₂⟩

/-- **Arveson's theorem.** For every closed two-sided ideal `I` of a star-ordered C⋆-algebra `A`,
`I.quasicentralApproximateUnit` is a quasicentral approximate unit of `I` in `A`. -/
theorem isQuasicentralApproximateUnit_quasicentralApproximateUnit :
    I.IsQuasicentralApproximateUnit I.quasicentralApproximateUnit where
  neBot := I.neBot_quasicentralApproximateUnit
  eventually_mem := I.eventually_mem_quasicentralApproximateUnit.mono fun _ h => h.1
  eventually_nonneg := I.eventually_mem_quasicentralApproximateUnit.mono fun _ h => h.2.1
  eventually_norm := I.eventually_mem_quasicentralApproximateUnit.mono fun _ h => h.2.2
  tendsto_mul_right hx := I.tendsto_mul_right_quasicentralApproximateUnit hx
  tendsto_mul_left hx := I.tendsto_mul_left_quasicentralApproximateUnit hx
  tendsto_commutator := I.tendsto_commutator_quasicentralApproximateUnit

/-- **Arveson's theorem** (bundled predicate form): every closed two-sided ideal `I` of a
star-ordered C⋆-algebra `A` admits a positive contractive approximate unit that is quasicentral in
`A`. -/
theorem exists_isQuasicentralApproximateUnit :
    ∃ l : Filter A, I.IsQuasicentralApproximateUnit l :=
  ⟨I.quasicentralApproximateUnit, I.isQuasicentralApproximateUnit_quasicentralApproximateUnit⟩

/-- **Finite-set Arveson–Akemann–Pedersen theorem.** Every finite-set quasicentral approximation
neighborhood `I.quasicentralSet G F ε` (`ε > 0`) of a closed two-sided ideal `I` in a star-ordered
C⋆-algebra is nonempty; see `TwoSidedIdeal.mem_quasicentralSet_iff` for the expanded clauses. -/
theorem quasicentralSet_nonempty (G : Finset I) (F : Finset A) {ε : ℝ} (hε : 0 < ε) :
    (I.quasicentralSet G F ε).Nonempty :=
  (exists_isQuasicentralApproximateUnit_iff_forall_finset I).mp
    I.exists_isQuasicentralApproximateUnit G F ε hε

/-- **Arveson's theorem**: every closed two-sided ideal of a (possibly nonunital) C⋆-algebra
admits a positive contractive approximate unit that is quasicentral in the ambient algebra. -/
theorem exists_quasicentral_approximateUnit :
    ∃ l : Filter A, l.NeBot ∧ (∀ᶠ e in l, e ∈ I ∧ 0 ≤ e ∧ ‖e‖ ≤ 1) ∧
      (∀ a ∈ I, Tendsto (fun e ↦ e * a) l (𝓝 a)) ∧
      (∀ a ∈ I, Tendsto (fun e ↦ a * e) l (𝓝 a)) ∧
      (∀ a : A, Tendsto (fun e ↦ e * a - a * e) l (𝓝 0)) :=
  ⟨I.quasicentralApproximateUnit, inferInstance,
    I.eventually_mem_quasicentralApproximateUnit,
    fun _ ha => I.tendsto_mul_right_quasicentralApproximateUnit ha,
    fun _ ha => I.tendsto_mul_left_quasicentralApproximateUnit ha,
    I.tendsto_commutator_quasicentralApproximateUnit⟩

/-- Inductive step for building a monotone sequential quasicentral approximate unit. -/
private theorem exists_seq_step (dA : ℕ → A) (dI : ℕ → I.toNonUnitalStarSubalgebra)
    (n : ℕ) (x : I.toNonUnitalStarSubalgebra) (hx₀ : 0 ≤ x) (hx₁ : ‖x‖ < 1) :
    ∃ y : I.toNonUnitalStarSubalgebra, x ≤ y ∧ 0 ≤ y ∧ ‖y‖ < 1 ∧
      (∀ k ≤ n, ‖y * dI k - dI k‖ < ((n + 1 : ℕ) : ℝ)⁻¹) ∧
      (∀ k ≤ n, ‖(y : A) * dA k - dA k * (y : A)‖ < ((n + 1 : ℕ) : ℝ)⁻¹) := by
  classical
  let S := I.toNonUnitalStarSubalgebra
  have hε : (0 : ℝ) < ((n + 1 : ℕ) : ℝ)⁻¹ := by positivity
  have hev : ∀ᶠ z in CStarAlgebra.approximateUnit S,
      x ≤ z ∧ ∀ k ≤ n, ‖z * dI k - dI k‖ < ((n + 1 : ℕ) : ℝ)⁻¹ := by
    have hge : ∀ᶠ z in CStarAlgebra.approximateUnit S, x ≤ z :=
      Filter.mem_of_superset
        ((CStarAlgebra.hasBasis_approximateUnit S).mem_of_mem ⟨hx₀, hx₁⟩) fun _ hz => hz.1
    have hfin : ∀ᶠ z in CStarAlgebra.approximateUnit S,
        ∀ k ∈ Finset.range (n + 1), ‖z * dI k - dI k‖ < ((n + 1 : ℕ) : ℝ)⁻¹ := by
      rw [Filter.eventually_all_finset]
      intro k _
      have hlim := (CStarAlgebra.increasingApproximateUnit S).tendsto_mul_right (dI k)
      simpa [dist_eq_norm] using Metric.tendsto_nhds.mp hlim _ hε
    filter_upwards [hge, hfin] with z hz₁ hz₂
    exact ⟨hz₁, fun k hk => hz₂ k (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))⟩
  obtain ⟨v, ⟨hv₀, hv₁⟩, hv⟩ := (CStarAlgebra.hasBasis_approximateUnit S).eventually_iff.mp hev
  have hxv : x ≤ v := (hv ⟨le_rfl, by simpa [Metric.mem_closedBall] using hv₁.le⟩).1
  obtain ⟨e, heI, hve, he_norm, he_comm⟩ :=
    I.exists_ge_norm_lt_one_commutator_lt (I.mem_toNonUnitalStarSubalgebra.mp v.property) hv₀
      hv₁ ((Finset.range (n + 1)).image dA) hε
  let y : S := ⟨e, I.mem_toNonUnitalStarSubalgebra.mpr heI⟩
  have hy_in_v : y ∈ {z : S | v ≤ z} ∩ Metric.closedBall 0 1 :=
    ⟨hve, by simpa [Metric.mem_closedBall] using he_norm.le⟩
  refine ⟨y, hxv.trans hve, hx₀.trans (hxv.trans hve), he_norm, (hv hy_in_v).2, fun k hk => ?_⟩
  exact he_comm (dA k) (Finset.mem_image_of_mem dA (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))

/-- In a separable C⋆-algebra, every closed two-sided ideal admits a monotone increasing sequence
of positive strict contractions forming a quasicentral approximate unit. -/
theorem exists_seq_quasicentral_approximateUnit [TopologicalSpace.SeparableSpace A] :
    ∃ u : ℕ → A, Monotone u ∧ (∀ n, u n ∈ I ∧ 0 ≤ u n ∧ ‖u n‖ < 1) ∧
      (∀ a ∈ I, Tendsto (fun n => u n * a) atTop (𝓝 a)) ∧
      (∀ a ∈ I, Tendsto (fun n => a * u n) atTop (𝓝 a)) ∧
      (∀ a : A, Tendsto (fun n => u n * a - a * u n) atTop (𝓝 0)) := by
  -- Construct the monotone sequence recursively from dense sequences in `A` and `I`.
  let S := I.toNonUnitalStarSubalgebra
  have : SecondCountableTopology A := UniformSpace.secondCountable_of_separable A
  have : TopologicalSpace.SeparableSpace S := inferInstance
  obtain ⟨dA, hdA⟩ := TopologicalSpace.exists_dense_seq A
  obtain ⟨dI, hdI⟩ := TopologicalSpace.exists_dense_seq S
  choose f hf_ge hf_nonneg hf_norm hf_approx hf_comm using I.exists_seq_step dA dI
  let seq : ℕ → {x : S // 0 ≤ x ∧ ‖x‖ < 1} :=
    Nat.rec ⟨0, le_rfl, by simp⟩ fun n prev =>
      ⟨f n prev.val prev.property.1 prev.property.2,
        hf_nonneg n prev.val prev.property.1 prev.property.2,
        hf_norm n prev.val prev.property.1 prev.property.2⟩
  let u : ℕ → A := fun n => (seq n).val.val
  have hu_mono : Monotone u :=
    monotone_nat_of_le_succ fun n =>
      hf_ge n (seq n).val (seq n).property.1 (seq n).property.2
  have hu_prop : ∀ n, u n ∈ I ∧ 0 ≤ u n ∧ ‖u n‖ < 1 := fun n =>
    ⟨I.mem_toNonUnitalStarSubalgebra.mp (seq n).val.property,
      (seq n).property.1, (seq n).property.2⟩
  -- Extend left and right approximate-unit convergence from `dI` to all of `I`.
  have hS_lim : ∀ x : S, Tendsto (fun n => (seq n).val * x) atTop (𝓝 x) :=
    TauCeti.tendsto_mul_right_of_dense hdI (C := 1)
      (.of_forall fun n => (seq n).property.2.le) <| by
      rintro _ ⟨k, rfl⟩
      refine tendsto_sub_nhds_zero_iff.mp <| (tendsto_add_atTop_iff_nat 1).mp <|
        squeeze_zero_norm' ?_
          (by simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      filter_upwards [Filter.eventually_ge_atTop k] with m hm
      simpa only [Nat.cast_add, Nat.cast_one] using
        (hf_approx m (seq m).val (seq m).property.1 (seq m).property.2 k hm).le
  have hu_mul_right : ∀ a ∈ I, Tendsto (fun n => u n * a) atTop (𝓝 a) := fun a ha =>
    ((continuous_subtypeVal.tendsto _).comp
      (hS_lim ⟨a, I.mem_toNonUnitalStarSubalgebra.mpr ha⟩)).congr fun n => by
        simp only [Function.comp_apply, MulMemClass.coe_mul, u]
  have hS_approx : (atTop.map (fun n => (seq n).val)).IsIncreasingApproximateUnit :=
    .of_tendsto_mul_right
      (eventually_map.mpr (Eventually.of_forall fun n => (seq n).property.1))
      (eventually_map.mpr (Eventually.of_forall fun n => (seq n).property.2.le))
      (fun x => tendsto_map'_iff.mpr (hS_lim x))
  have hu_mul_left : ∀ a ∈ I, Tendsto (fun n => a * u n) atTop (𝓝 a) := fun a ha =>
    ((continuous_subtypeVal.tendsto _).comp
      (tendsto_map'_iff.mp
        (hS_approx.tendsto_mul_left ⟨a, I.mem_toNonUnitalStarSubalgebra.mpr ha⟩))).congr
      fun n => by simp only [Function.comp_apply, MulMemClass.coe_mul, u]
  -- Extend commutator convergence from `dA` to all of `A`.
  have hu_comm : ∀ a : A, Tendsto (fun n => u n * a - a * u n) atTop (𝓝 0) :=
    TauCeti.tendsto_commutator_of_dense hdA (C := 1)
      (.of_forall fun n => (hu_prop n).2.2.le) <| by
      rintro _ ⟨k, rfl⟩
      refine (tendsto_add_atTop_iff_nat 1).mp <|
        squeeze_zero_norm' ?_
          (by simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      filter_upwards [Filter.eventually_ge_atTop k] with m hm
      simpa only [Nat.cast_add, Nat.cast_one] using
        (hf_comm m (seq m).val (seq m).property.1 (seq m).property.2 k hm).le
  exact ⟨u, hu_mono, hu_prop, hu_mul_right, hu_mul_left, hu_comm⟩

end Quasicentral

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
  choose u huI hu₀ hu₁ huG huF using fun n : ℕ =>
    hfin ((Finset.range n).image dI) ((Finset.range n).image dA) (1 / ((n : ℝ) + 1)) (by positivity)
  have hsI : (I : Set A) ⊆ closure (Set.range fun k => (dI k : A)) := by
    intro x hx
    have hx' : (⟨x, hx⟩ : I) ∈ closure (Set.range dI) :=
      TopologicalSpace.denseRange_denseSeq I ⟨x, hx⟩
    have himg := image_closure_subset_closure_image continuous_subtypeVal ⟨⟨x, hx⟩, hx', rfl⟩
    rwa [← Set.range_comp] at himg
  have hdiag (k : ℕ) {f : ℕ → A} {y : A}
      (hf : ∀ n, k < n → ‖f n - y‖ < 1 / ((n : ℝ) + 1)) :
      Tendsto f atTop (𝓝 y) :=
    tendsto_sub_nhds_zero_iff.mp <|
      squeeze_zero_norm' ((eventually_gt_atTop k).mono fun n hn => (hf n hn).le)
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine ⟨u, fun n => ⟨huI n, hu₀ n, hu₁ n⟩, ?_⟩
  have : (atTop.map u).NeBot := atTop_neBot.map u
  refine IsQuasicentralApproximateUnit.of_tendsto_mul_right_of_dense
    (eventually_map.mpr (Eventually.of_forall huI))
    (eventually_map.mpr (Eventually.of_forall hu₀))
    (eventually_map.mpr (Eventually.of_forall hu₁))
    hsI (TopologicalSpace.denseRange_denseSeq A) ?_ ?_
  · rintro _ ⟨k, rfl⟩
    rw [tendsto_map'_iff]
    exact hdiag k fun n hkn =>
      (huG n (dI k) (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hkn, rfl⟩)).1
  · rintro _ ⟨k, rfl⟩
    rw [tendsto_map'_iff]
    exact hdiag k fun n hkn => by
      simpa only [Function.comp_def, sub_zero] using
        huF n (dA k) (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hkn, rfl⟩)

/-- Every closed two-sided ideal `I` of a separable star-ordered C⋆-algebra `A` admits a
sequential quasicentral approximate unit `u : ℕ → A` in the nonnegative closed unit ball of `I`. -/
theorem exists_seq_isQuasicentralApproximateUnit {A : Type*} [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] [TopologicalSpace.SeparableSpace A] (I : TwoSidedIdeal A)
    [IsClosed (I : Set A)] :
    ∃ u : ℕ → A, (∀ n, u n ∈ I ∧ 0 ≤ u n ∧ ‖u n‖ ≤ 1) ∧
      I.IsQuasicentralApproximateUnit (atTop.map u) :=
  (exists_isQuasicentralApproximateUnit_iff_exists_seq I).mp
    (exists_isQuasicentralApproximateUnit I)

end Sequential

end TwoSidedIdeal

end
