/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Ideal
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Analysis.CStarAlgebra.Basic
import TauCeti.Analysis.Convex.Combination
import TauCeti.Analysis.Normed.Group.Basic
import TauCeti.Analysis.Normed.Ring.Basic
import TauCeti.Analysis.Normed.Ring.Lipschitz
import TauCeti.Topology.Algebra.Monoid
import TauCeti.Topology.MetricSpace.Equicontinuity

/-!
# Quasicentral approximate units in C⋆-algebras

An ordinary increasing approximate unit of a closed two-sided ideal `I` in a C⋆-algebra `A` need
not commute asymptotically with elements of the ambient algebra: for the compact operators
`K(ℓ²) ⊆ B(ℓ²)`, the finite-rank coordinate projections `P_n` form an increasing approximate unit
of `K(ℓ²)`, yet `‖P_n S - S P_n‖ = 1` for every `n` when `S` is the unilateral shift.

Arveson (1977) and Akemann–Pedersen (1977) proved that every closed two-sided ideal `I` of a
C⋆-algebra `A` nevertheless admits a positive contractive approximate unit along which all
commutators `e * a - a * e` (`a ∈ A`) tend to `0` in norm. Following Akemann–Pedersen and Pedersen
(*C*-Algebras and their Automorphism Groups*, Proposition 3.12.14; see also Davidson, *C*-Algebras
by Example*, Theorem I.9.15), one fixes finite sets `G ⊆ I` and `F ⊆ A` and chooses elements
`u_0, …, u_{n-1} ∈ I` inductively along the canonical increasing approximate unit of `I` so that
each `u_j` nearly fixes the ideal elements `d_i^*` and `d_i^* a` (`d_i = u_i a - a u_i`) on the
right for all `i < j`. Since
`d_i^* d_j = (d_i^* u_j - d_i^*) a - (d_i^* a u_j - d_i^* a)`,
the off-diagonal products `d_i^* d_j` (`i ≠ j`) are uniformly small, whereas the `n` diagonal norms
`‖d_i^* d_i‖ ≤ 4 ‖a‖^2` are damped by `1 / n` in the Cesàro average
`e = n⁻¹ • ∑_{i < n} u_i` via the C⋆-identity estimate
`TauCeti.CStarAlgebra.norm_sum_sq_le` (`TauCeti.CStarAlgebra.norm_average_sq_le`).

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
  pushforward characterizations for an arbitrary two-sided ideal `I` of a seminormed ring. The
  pullback unconditionally gives an approximate unit on `I` with `0 ≤ e` and `‖e‖ ≤ 1` eventually;
  conversely, the pushforward of a filter on `I` is quasicentral iff it is an eventually
  nonnegative contractive approximate unit of `I` **and** ambient commutators with elements of `A`
  tend to `0` (automatic when `A` is commutative).
* `TwoSidedIdeal.IsQuasicentralApproximateUnit.isIncreasingApproximateUnit_comap_subtypeVal`,
  `TwoSidedIdeal.isQuasicentralApproximateUnit_map_subtypeVal_iff_isIncreasingApproximateUnit`, and
  `Filter.IsIncreasingApproximateUnit.isQuasicentralApproximateUnit_map_subtypeVal`: for a closed
  two-sided ideal `I` of a C⋆-algebra `A`, the pullback of a quasicentral approximate unit is an
  increasing approximate unit of `I`, and the pushforward of an increasing approximate unit of `I`
  is quasicentral iff ambient commutators with elements of `A` tend to `0`; the pushforward is
  automatically quasicentral when `A` is commutative (`NonUnitalCommCStarAlgebra A`).
* `TwoSidedIdeal.IsQuasicentralApproximateUnit.map_of_continuous`: a continuous,
  nonnegativity-preserving, unit-ball-contractive dense-range nonunital ring homomorphism between
  partially ordered seminormed rings carries a quasicentral approximate unit of `I` to one of
  `I.map f`.
* `TwoSidedIdeal.IsQuasicentralApproximateUnit.map`: specialization to a dense-range `⋆`-algebra
  homomorphism between star-ordered C⋆-algebras, carrying a quasicentral approximate unit of `I`
  to one of `I.map f` (and hence of its closure).
* `TwoSidedIdeal.quasicentralSet`, `TwoSidedIdeal.mem_quasicentralSet_iff`,
  `TwoSidedIdeal.quasicentralSet_subset_quasicentralSet`,
  `TwoSidedIdeal.quasicentralApproximateUnit`, and
  `TwoSidedIdeal.map_subtypeVal_comap_subtypeVal_quasicentralApproximateUnit`: the finite-set
  quasicentral approximation neighborhoods of `I` and the canonical filter they generate,
  characterized by `hasBasis_quasicentralApproximateUnit`,
  `mem_quasicentralApproximateUnit_iff`, and the universal property
  `isQuasicentralApproximateUnit_iff_neBot_and_le`.
* `TwoSidedIdeal.quasicentralSet_nonempty`,
  `TwoSidedIdeal.quasicentralApproximateUnit_neBot`,
  `TwoSidedIdeal.isQuasicentralApproximateUnit_quasicentralApproximateUnit`, and
  `TwoSidedIdeal.exists_isQuasicentralApproximateUnit`: Arveson's existence theorem for closed
  two-sided ideals of a star-ordered C⋆-algebra.
* `TwoSidedIdeal.exists_isQuasicentralApproximateUnit_iff_exists_seq`: equivalence with sequential
  quasicentral approximate units on a separable partially ordered seminormed ring.
* `TwoSidedIdeal.exists_seq_isQuasicentralApproximateUnit`: sequential quasicentral approximate
  units for closed two-sided ideals of a separable star-ordered C⋆-algebra.

## References

* William Arveson, *Notes on extensions of C*-algebras*, Duke Math. J. 44 (1977), 329–355,
  Theorem 1.
* Charles A. Akemann and Gert K. Pedersen, *Ideal perturbations of elements in C*-algebras*,
  Math. Scand. 41 (1977), 117–139, Theorem 3.1.
* Gert K. Pedersen, *C*-Algebras and their Automorphism Groups*, Academic Press, 1979,
  Proposition 3.12.14.
* Bruce Blackadar, *Operator Algebras: Theory of C*-Algebras and von Neumann Algebras*,
  Encyclopaedia of Mathematical Sciences 122, Springer, 2006, §II.4.3.
* Kenneth R. Davidson, *C*-Algebras by Example*, Fields Institute Monographs 6, AMS, 1996,
  Theorem I.9.15.
-/

public section

open Filter Topology
open scoped CStarAlgebra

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
    (TauCeti.tendsto_commutator_of_dense (K := 1)
      (hnorm.mono fun _ he => by exact_mod_cast he) hsA hcomm)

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
    (TauCeti.tendsto_commutator_of_dense (K := 1)
      (hnorm.mono fun _ he => by exact_mod_cast he) hsA hcomm)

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

omit [PartialOrder A] in
private theorem coe_map_subset_closure_image {B F : Type*} [NonUnitalSeminormedRing B]
    [FunLike F A B] [NonUnitalRingHomClass F A B] {f : F} (hf : DenseRange f)
    (I : TwoSidedIdeal A) :
    (I.map f : Set B) ⊆ closure (f '' (I : Set A)) := by
  let K : TwoSidedIdeal B := TwoSidedIdeal.mk' (closure (f '' (I : Set A)))
    (subset_closure ⟨0, I.zero_mem, map_zero f⟩)
    (fun hx hy => map_mem_closure₂ continuous_add hx hy
      (by rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩; exact ⟨a + b, I.add_mem ha hb, map_add f a b⟩))
    (fun hx => map_mem_closure continuous_neg hx
      (by rintro _ ⟨a, ha, rfl⟩; exact ⟨-a, I.neg_mem ha, map_neg f a⟩))
    (fun {b _} hy => map_mem_closure₂ continuous_mul (hf b) hy
      (by rintro _ ⟨a, rfl⟩ _ ⟨x, hx, rfl⟩; exact ⟨a * x, I.mul_mem_left a x hx, map_mul f a x⟩))
    (fun {_ b} hx => map_mem_closure₂ continuous_mul hx (hf b)
      (by rintro _ ⟨x, hx, rfl⟩ _ ⟨a, rfl⟩; exact ⟨x * a, I.mul_mem_right x a hx, map_mul f x a⟩))
  have hle : I.map f ≤ K := TwoSidedIdeal.span_le.mpr fun _ hb =>
    (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _).mpr (subset_closure hb)
  exact fun b hb => (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ b).mp (hle hb)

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
    (coe_map_subset_closure_image hf I) hf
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

section CanonicalFilter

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

/-- The canonical filter generated by the finite-set quasicentral approximation neighborhoods of a
two-sided ideal `I` of `A` (see `TwoSidedIdeal.hasBasis_quasicentralApproximateUnit`). Whenever `I`
admits a quasicentral approximate unit—in particular, when `I` is closed in a star-ordered
C⋆-algebra (`TwoSidedIdeal.isQuasicentralApproximateUnit_quasicentralApproximateUnit`)—this is the
coarsest quasicentral approximate unit of `I`. -/
def quasicentralApproximateUnit (I : TwoSidedIdeal A) : Filter A :=
  ⨅ (p : Finset I × Finset A × ℝ) (_ : 0 < p.2.2), 𝓟 (I.quasicentralSet p.1 p.2.1 p.2.2)

/-- Explicit filter basis of `I.quasicentralApproximateUnit` indexed by `(G, F, ε)` with `G` a
finite subset of `I`, `F` a finite subset of `A`, and `0 < ε`. -/
theorem hasBasis_quasicentralApproximateUnit (I : TwoSidedIdeal A) :
    I.quasicentralApproximateUnit.HasBasis (fun p : Finset I × Finset A × ℝ => 0 < p.2.2)
      (fun p => I.quasicentralSet p.1 p.2.1 p.2.2) := by
  classical
  refine hasBasis_biInf_principal' ?_ ⟨(∅, ∅, 1), zero_lt_one⟩
  rintro ⟨G₁, F₁, ε₁⟩ hε₁ ⟨G₂, F₂, ε₂⟩ hε₂
  refine ⟨(G₁ ∪ G₂, F₁ ∪ F₂, min ε₁ ε₂), lt_min hε₁ hε₂,
    quasicentralSet_subset_quasicentralSet I Finset.subset_union_left Finset.subset_union_left
      (min_le_left _ _),
    quasicentralSet_subset_quasicentralSet I Finset.subset_union_right Finset.subset_union_right
      (min_le_right _ _)⟩

/-- Membership in `I.quasicentralApproximateUnit` in terms of the finite-set neighborhoods
`I.quasicentralSet G F ε` (`G ⊆ I`, `F ⊆ A`, `ε > 0`); see `TwoSidedIdeal.mem_quasicentralSet_iff`
for the expanded conditions. -/
theorem mem_quasicentralApproximateUnit_iff {I : TwoSidedIdeal A} {s : Set A} :
    s ∈ I.quasicentralApproximateUnit ↔
      ∃ G : Finset I, ∃ F : Finset A, ∃ ε > 0, I.quasicentralSet G F ε ⊆ s := by
  rw [(hasBasis_quasicentralApproximateUnit I).mem_iff]
  simp only [Prod.exists]

/-- Pushing `I.quasicentralApproximateUnit.comap (Subtype.val : I → A)` forward to `A` recovers
`I.quasicentralApproximateUnit`. -/
@[simp]
theorem map_subtypeVal_comap_subtypeVal_quasicentralApproximateUnit (I : TwoSidedIdeal A) :
    (I.quasicentralApproximateUnit.comap (Subtype.val : I → A)).map Subtype.val =
      I.quasicentralApproximateUnit :=
  map_comap_of_mem <| by
    rw [Subtype.range_coe]
    refine mem_quasicentralApproximateUnit_iff.mpr ⟨∅, ∅, 1, zero_lt_one, fun _ h => ?_⟩
    obtain ⟨heI, _⟩ := mem_quasicentralSet_iff.mp h
    exact heI

/-- Universal property of `I.quasicentralApproximateUnit`: a filter `l` is finer than
`I.quasicentralApproximateUnit` precisely when it satisfies all eventual bounds and convergence
clauses of a quasicentral approximate unit. -/
theorem le_quasicentralApproximateUnit_iff {I : TwoSidedIdeal A} {l : Filter A} :
    l ≤ I.quasicentralApproximateUnit ↔
      (∀ᶠ e in l, e ∈ I ∧ 0 ≤ e ∧ ‖e‖ ≤ 1) ∧
        (∀ x ∈ I, Tendsto (· * x) l (𝓝 x)) ∧
        (∀ x ∈ I, Tendsto (x * ·) l (𝓝 x)) ∧
        (∀ a : A, Tendsto (fun e => e * a - a * e) l (𝓝 0)) := by
  rw [(hasBasis_quasicentralApproximateUnit I).ge_iff]
  constructor
  · intro h
    have hmem_basis {G : Finset I} {F : Finset A} {ε : ℝ} (hε : 0 < ε) :
        ∀ᶠ e in l, e ∈ I.quasicentralSet G F ε :=
      h (G, F, ε) hε
    have hmul_singleton {x : A} (hx : x ∈ I) {ε : ℝ} (hε : 0 < ε) :
        ∀ᶠ e in l, ‖e * x - x‖ < ε ∧ ‖x * e - x‖ < ε :=
      (hmem_basis (G := {⟨x, hx⟩}) (F := ∅) hε).mono fun _ he => by
        obtain ⟨_, _, _, heG, _⟩ := mem_quasicentralSet_iff.mp he
        exact heG ⟨x, hx⟩ (Finset.mem_singleton_self _)
    refine ⟨(hmem_basis (G := ∅) (F := ∅) zero_lt_one).mono fun _ he => by
        obtain ⟨heI, he₀, he₁, _, _⟩ := mem_quasicentralSet_iff.mp he
        exact ⟨heI, he₀, he₁⟩,
      fun x hx => TauCeti.tendsto_nhds_iff_norm_sub_lt.mpr fun _ hε =>
        (hmul_singleton hx hε).mono fun _ h => h.1,
      fun x hx => TauCeti.tendsto_nhds_iff_norm_sub_lt.mpr fun _ hε =>
        (hmul_singleton hx hε).mono fun _ h => h.2,
      fun a => TauCeti.tendsto_nhds_iff_norm_sub_lt.mpr fun _ hε =>
        (hmem_basis (G := ∅) (F := {a}) hε).mono fun _ he => by
          obtain ⟨_, _, _, _, heF⟩ := mem_quasicentralSet_iff.mp he
          simpa only [sub_zero] using heF a (Finset.mem_singleton_self a)⟩
  · rintro ⟨hmem, hmr, hml, hc⟩ ⟨G, F, ε⟩ (hε : 0 < ε)
    have hG := eventually_forall_mem_mul_sub_lt (I := I) (φ := id) G hε
      (fun x _ => hmr x x.property) (fun x _ => hml x x.property)
    have hF : ∀ᶠ e in l, ∀ a ∈ F, ‖e * a - a * e‖ < ε :=
      F.eventually_all.mpr fun a _ =>
        (TauCeti.tendsto_nhds_iff_norm_sub_lt.mp (hc a) ε hε).mono fun _ ha => by
          simpa only [sub_zero] using ha
    exact (hmem.and (hG.and hF)).mono fun _ ⟨⟨h1, h2, h3⟩, h4, h5⟩ =>
      mem_quasicentralSet_iff.mpr ⟨h1, h2, h3, h4, h5⟩

/-- Every quasicentral approximate unit of `I` is finer than `I.quasicentralApproximateUnit`: a
filter `l` is a quasicentral approximate unit of `I` if and only if `l` is proper (`l.NeBot`) and
`l ≤ I.quasicentralApproximateUnit` (so `I.quasicentralApproximateUnit` is the largest quasicentral
approximate unit of `I` whenever one exists). -/
theorem isQuasicentralApproximateUnit_iff_neBot_and_le {I : TwoSidedIdeal A} {l : Filter A} :
    I.IsQuasicentralApproximateUnit l ↔ l.NeBot ∧ l ≤ I.quasicentralApproximateUnit := by
  rw [isQuasicentralApproximateUnit_iff, le_quasicentralApproximateUnit_iff]

/-- When `l` is proper, `I.IsQuasicentralApproximateUnit l` is equivalent to
`l ≤ I.quasicentralApproximateUnit`. -/
theorem isQuasicentralApproximateUnit_iff_le {I : TwoSidedIdeal A} {l : Filter A} [hl : l.NeBot] :
    I.IsQuasicentralApproximateUnit l ↔ l ≤ I.quasicentralApproximateUnit := by
  simp [isQuasicentralApproximateUnit_iff_neBot_and_le, hl]

/-- `I` admits a quasicentral approximate unit filter iff `I.quasicentralApproximateUnit` is
proper. -/
theorem exists_isQuasicentralApproximateUnit_iff_neBot (I : TwoSidedIdeal A) :
    (∃ l : Filter A, I.IsQuasicentralApproximateUnit l) ↔ I.quasicentralApproximateUnit.NeBot :=
  ⟨fun ⟨_, hl⟩ => (isQuasicentralApproximateUnit_iff_neBot_and_le.mp hl).1.mono
    (isQuasicentralApproximateUnit_iff_neBot_and_le.mp hl).2,
   fun h => ⟨I.quasicentralApproximateUnit,
    isQuasicentralApproximateUnit_iff_neBot_and_le.mpr ⟨h, le_rfl⟩⟩⟩

/-- Finite-set criterion: `I` admits a quasicentral approximate unit iff every finite subset `G` of
`I` and finite subset `F` of `A` admit a single contraction `e ∈ I` satisfying `0 ≤ e` in the
supplied order that fixes `G` and commutes with `F` up to `ε`. -/
theorem exists_isQuasicentralApproximateUnit_iff_forall_finset (I : TwoSidedIdeal A) :
    (∃ l : Filter A, I.IsQuasicentralApproximateUnit l) ↔
      ∀ G : Finset I, ∀ F : Finset A, ∀ ε > 0,
        ∃ e ∈ I, 0 ≤ e ∧ ‖e‖ ≤ 1 ∧
          (∀ x ∈ G, ‖e * (x : A) - x‖ < ε ∧ ‖(x : A) * e - x‖ < ε) ∧
          (∀ a ∈ F, ‖e * a - a * e‖ < ε) := by
  rw [exists_isQuasicentralApproximateUnit_iff_neBot,
    (hasBasis_quasicentralApproximateUnit I).neBot_iff]
  simp only [Prod.forall, Set.Nonempty, mem_quasicentralSet_iff]

/-- The canonical quasicentral approximate unit of the zero ideal `⊥` is `pure 0`. -/
@[simp]
theorem quasicentralApproximateUnit_bot :
    (⊥ : TwoSidedIdeal A).quasicentralApproximateUnit = pure 0 := by
  have hpure : pure 0 ≤ (⊥ : TwoSidedIdeal A).quasicentralApproximateUnit :=
    (isQuasicentralApproximateUnit_iff_neBot_and_le.mp
      IsQuasicentralApproximateUnit.bot_pure_zero).2
  have hne : (⊥ : TwoSidedIdeal A).quasicentralApproximateUnit.NeBot :=
    (pure_neBot (a := (0 : A))).mono hpure
  exact isQuasicentralApproximateUnit_bot_iff.mp
    (isQuasicentralApproximateUnit_iff_neBot_and_le.mpr ⟨hne, le_rfl⟩)

end CanonicalFilter

section Existence

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

omit [PartialOrder A] [StarOrderedRing A] in
private theorem norm_mul_commutator_le (d v a : A) :
    ‖d * (v * a - a * v)‖ ≤ ‖d * v - d‖ * ‖a‖ + ‖d * a * v - d * a‖ := by
  have hid : d * (v * a - a * v) = (d * v - d) * a - (d * a * v - d * a) := by noncomm_ring
  rw [hid]
  exact (norm_sub_le _ _).trans (add_le_add (norm_mul_le _ _) le_rfl)

/-- Single inductive step along `CStarAlgebra.approximateUnit`: given `u_0, …, u_{n-1} ∈ I`, find a
positive contraction `v ∈ I` that approximates `G` within `ε` and satisfies
`‖star (u_i * a - a * u_i) * (v * a - a * v)‖ ≤ δ * (‖a‖ + 1)` for all `i < n` and `a ∈ F`. -/
private theorem exists_mem_with_commutator_products_le (I : TwoSidedIdeal A) [IsClosed (I : Set A)]
    {n : ℕ} {u : ℕ → A} (hu : ∀ i < n, u i ∈ I)
    (G : Finset I) (F : Finset A) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ v ∈ I, 0 ≤ v ∧ ‖v‖ ≤ 1 ∧
      (∀ x ∈ G, ‖v * (x : A) - x‖ < ε ∧ ‖(x : A) * v - x‖ < ε) ∧
      (∀ i < n, ∀ a ∈ F,
        ‖star (u i * a - a * u i) * (v * a - a * v)‖ ≤ δ * (‖a‖ + 1)) := by
  let l₀ : Filter I := CStarAlgebra.approximateUnit I
  have hl₀ : l₀.IsIncreasingApproximateUnit := CStarAlgebra.increasingApproximateUnit I
  have := hl₀.neBot
  have hmul_l {y : A} (hy : y ∈ I) : Tendsto (fun v : I => y * (v : A)) l₀ (𝓝 y) :=
    TauCeti.tendsto_mul_left_subtypeVal_iff.mpr (hl₀.tendsto_mul_left ⟨y, hy⟩)
  have hmul_r {y : A} (hy : y ∈ I) : Tendsto (fun v : I => (v : A) * y) l₀ (𝓝 y) :=
    TauCeti.tendsto_mul_right_subtypeVal_iff.mpr (hl₀.tendsto_mul_right ⟨y, hy⟩)
  have hG : ∀ᶠ v : I in l₀, ∀ x ∈ G,
      ‖(v : A) * (x : A) - x‖ < ε ∧ ‖(x : A) * (v : A) - x‖ < ε :=
    eventually_forall_mem_mul_sub_lt (I := I) (φ := ((↑) : I → A)) G hε
      (fun x _ => hmul_r x.property) (fun x _ => hmul_l x.property)
  have hF : ∀ᶠ v : I in l₀, ∀ i ∈ Finset.range n, ∀ a ∈ F,
      ‖star (u i * a - a * u i) * ((v : A) * a - a * (v : A))‖ ≤ δ * (‖a‖ + 1) := by
    refine (Finset.range n).eventually_all.mpr fun i hi => F.eventually_all.mpr fun a _ => ?_
    have hui : u i ∈ I := hu i (Finset.mem_range.mp hi)
    let d : A := star (u i * a - a * u i)
    have hsd : d ∈ I :=
      I.star_mem_of_isClosed (I.sub_mem (I.mul_mem_right _ _ hui) (I.mul_mem_left _ _ hui))
    filter_upwards [TauCeti.tendsto_nhds_iff_norm_sub_lt.mp (hmul_l hsd) δ hδ,
      TauCeti.tendsto_nhds_iff_norm_sub_lt.mp (hmul_l (I.mul_mem_right _ _ hsd)) δ hδ] with
      v hv₁ hv₂
    calc ‖d * ((v : A) * a - a * (v : A))‖
        ≤ ‖d * (v : A) - d‖ * ‖a‖ + ‖d * a * (v : A) - d * a‖ :=
          norm_mul_commutator_le d (v : A) a
      _ ≤ δ * ‖a‖ + δ := add_le_add (mul_le_mul_of_nonneg_right hv₁.le (norm_nonneg a)) hv₂.le
      _ = δ * (‖a‖ + 1) := by ring
  obtain ⟨v, ⟨hv₀, hv₁⟩, hvG, hvF⟩ :=
    ((hl₀.eventually_nonneg.and hl₀.eventually_norm).and (hG.and hF)).exists
  exact ⟨v.val, v.property, Subtype.coe_le_coe.mpr hv₀,
    by rwa [AddSubgroupClass.coe_norm] at hv₁, hvG,
    fun i hi a ha => hvF i (Finset.mem_range.mpr hi) a ha⟩

/-- Iterated choice of `n` positive contractions `u_0, …, u_{n-1} ∈ I` with off-diagonal
commutator products bounded by `δ * (‖a‖ + 1)`. -/
private theorem exists_family_with_offDiagonal_commutator_products_le (I : TwoSidedIdeal A)
    [IsClosed (I : Set A)] (G : Finset I) (F : Finset A) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (n : ℕ) :
    ∃ u : ℕ → A,
      (∀ k < n, u k ∈ I.quasicentralSet G ∅ ε) ∧
      (∀ i j, i < j → j < n → ∀ a ∈ F,
        ‖star (u i * a - a * u i) * (u j * a - a * u j)‖ ≤ δ * (‖a‖ + 1)) := by
  induction n with
  | zero => exact ⟨fun _ => 0, by simp, by simp⟩
  | succ n ih =>
    classical
    obtain ⟨u, hu, hoff⟩ := ih
    obtain ⟨v, hvI, hv₀, hv₁, hvG, hvF⟩ :=
      exists_mem_with_commutator_products_le I (fun i hi => mem_of_mem_quasicentralSet (hu i hi))
        G F hε hδ
    have hv : v ∈ I.quasicentralSet G ∅ ε :=
      mem_quasicentralSet_iff.mpr ⟨hvI, hv₀, hv₁, hvG, by simp⟩
    refine ⟨Function.update u n v, fun k hk => ?_, fun i j hij hjn a ha => ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hkn | rfl
      · simpa only [Function.update_of_ne hkn.ne] using hu k hkn
      · simpa only [Function.update_self] using hv
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hjn with hjn' | rfl
      · rw [Function.update_of_ne (hij.trans hjn').ne, Function.update_of_ne hjn'.ne]
        exact hoff i j hij hjn' a ha
      · rw [Function.update_of_ne hij.ne, Function.update_self]
        exact hvF i hij a ha

/-- Convexity properties of the Cesàro average `(n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, u k`: it remains
a positive contraction in `I` and preserves strict `ε`-approximation on `G`. -/
private theorem cesaro_mem_and_mul_lt (I : TwoSidedIdeal A) [IsClosed (I : Set A)]
    {G : Finset I} {ε : ℝ} {n : ℕ} (hn_pos : 0 < n) {u : ℕ → A}
    (hu : ∀ k < n, u k ∈ I.quasicentralSet G ∅ ε) :
    ((n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, u k) ∈ I ∧
      0 ≤ (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, u k ∧
      ‖(n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, u k‖ ≤ 1 ∧
      ∀ x ∈ G,
        ‖((n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, u k) * (x : A) - x‖ < ε ∧
        ‖(x : A) * ((n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, u k) - x‖ < ε := by
  have hne : (Finset.range n).Nonempty := Finset.nonempty_range_iff.mpr hn_pos.ne'
  have heI : ((n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, u k) ∈ I := by
    let c : ℝ := (n : ℝ)⁻¹
    have hec : ((n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, u k) = (c : ℂ) • ∑ k ∈ Finset.range n, u k :=
      (Complex.coe_smul c (∑ k ∈ Finset.range n, u k)).symm
    rw [hec]
    exact I.smul_mem_of_isClosed _ <| I.mem_toSubmodule.mp <|
      Submodule.sum_mem I.toSubmodule fun k hk =>
        I.mem_toSubmodule.mpr (mem_of_mem_quasicentralSet (hu k (Finset.mem_range.mp hk)))
  have he₀ : 0 ≤ (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, u k := smul_nonneg (by positivity)
    (Finset.sum_nonneg fun k hk => nonneg_of_mem_quasicentralSet (hu k (Finset.mem_range.mp hk)))
  have he₁ : ‖(n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, u k‖ ≤ 1 := by
    rw [← mem_closedBall_zero_iff]
    simpa only [Finset.card_range] using
      (convex_closedBall (0 : A) 1).inv_card_smul_sum_mem hne fun k hk =>
        mem_closedBall_zero_iff.mpr
          (norm_le_one_of_mem_quasicentralSet (hu k (Finset.mem_range.mp hk)))
  have havg (f : ℕ → A) (y : A) (hf : ∀ k < n, ‖f k - y‖ < ε) :
      ‖((n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, f k) - y‖ < ε := by
    rw [← mem_ball_iff_norm]
    simpa only [Finset.card_range] using
      (convex_ball y ε).inv_card_smul_sum_mem hne fun k hk =>
        mem_ball_iff_norm.mpr (hf k (Finset.mem_range.mp hk))
  refine ⟨heI, he₀, he₁, fun x hx => ⟨?_, ?_⟩⟩
  · simpa only [smul_mul_assoc, Finset.sum_mul] using
      havg (fun k => u k * (x : A)) x
        (fun k hk => norm_mul_sub_lt_right_of_mem_quasicentralSet (hu k hk) hx)
  · simpa only [mul_smul_comm, Finset.mul_sum] using
      havg (fun k => (x : A) * u k) x
        (fun k hk => norm_mul_sub_lt_left_of_mem_quasicentralSet (hu k hk) hx)

omit [PartialOrder A] [StarOrderedRing A] in
private theorem norm_commutator_average_sq_le {n : ℕ} {u : ℕ → A} {a : A}
    {η : ℝ} (hη : 0 ≤ η) (hu : ∀ k < n, ‖u k‖ ≤ 1)
    (hoff : ∀ i j, i < j → j < n → ‖star (u i * a - a * u i) * (u j * a - a * u j)‖ ≤ η) :
    ‖((n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, u k) * a -
      a * ((n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, u k)‖ ^ 2 ≤ 4 * ‖a‖ ^ 2 / n + η := by
  have hcomm :
      ((n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, u k) * a - a * ((n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, u k) =
        (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, (u k * a - a * u k) := by
    simp [Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum, smul_sub, smul_mul_assoc,
      mul_smul_comm]
  have havg_sq : ‖(n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, (u k * a - a * u k)‖ ^ 2 ≤
      (2 * ‖a‖) ^ 2 / n + η := by
    simpa only [Finset.card_range] using
      TauCeti.CStarAlgebra.norm_average_sq_le (C := 2 * ‖a‖) hη
        (fun k hk => (TauCeti.norm_commutator_le (u k) a).trans
          (mul_le_mul_of_nonneg_right
            (mul_le_of_le_one_right zero_le_two (hu k (Finset.mem_range.mp hk)))
            (norm_nonneg a)))
        (fun i hi j hj hij => by
          rcases lt_or_gt_of_ne hij with h | h
          · exact hoff i j h (Finset.mem_range.mp hj)
          · rw [← norm_star, star_mul, star_star]
            exact hoff j i h (Finset.mem_range.mp hi))
  rw [hcomm]
  calc ‖(n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, (u k * a - a * u k)‖ ^ 2
      ≤ (2 * ‖a‖) ^ 2 / n + η := havg_sq
    _ = 4 * ‖a‖ ^ 2 / n + η := by ring

/-- **Finite-set Arveson–Akemann–Pedersen theorem.** Every finite-set quasicentral approximation
neighborhood `I.quasicentralSet G F ε` (`ε > 0`) of a closed two-sided ideal `I` in a star-ordered
C⋆-algebra is nonempty; see `TwoSidedIdeal.mem_quasicentralSet_iff` for the expanded clauses. -/
theorem quasicentralSet_nonempty (I : TwoSidedIdeal A) [IsClosed (I : Set A)]
    (G : Finset I) (F : Finset A) {ε : ℝ} (hε : 0 < ε) :
    (I.quasicentralSet G F ε).Nonempty := by
  let M : ℝ := ∑ a ∈ F, ‖a‖ + 1
  have hM : 0 < M := add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun b _ => norm_nonneg b) one_pos
  obtain ⟨m, hm⟩ := exists_nat_gt (8 * M ^ 2 / ε ^ 2)
  let n : ℕ := m + 1
  have hn_pos : 0 < n := Nat.succ_pos m
  have hnR : (0 : ℝ) < n := by positivity
  let δ : ℝ := ε ^ 2 / (4 * (M + 1))
  obtain ⟨u, hu, hoff⟩ :=
    exists_family_with_offDiagonal_commutator_products_le I G F hε (δ := δ) (by positivity) n
  let e : A := (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, u k
  obtain ⟨heI, he₀, he₁, heG⟩ := cesaro_mem_and_mul_lt I hn_pos hu
  refine ⟨e, mem_quasicentralSet_iff.mpr ⟨heI, he₀, he₁, heG, fun a ha => ?_⟩⟩
  have haM : ‖a‖ ≤ M :=
    (Finset.single_le_sum (fun b _ => norm_nonneg b) ha).trans (le_add_of_nonneg_right zero_le_one)
  have havg_sq : ‖e * a - a * e‖ ^ 2 ≤ 4 * ‖a‖ ^ 2 / (n : ℝ) + ε ^ 2 / 4 :=
    norm_commutator_average_sq_le (by positivity)
      (fun k hk => norm_le_one_of_mem_quasicentralSet (hu k hk))
      (fun i j hij hjn => (hoff i j hij hjn a ha).trans <| by
        calc δ * (‖a‖ + 1) ≤ δ * (M + 1) := by gcongr
          _ = ε ^ 2 / 4 := by dsimp [δ]; field_simp)
  have hterm1 : 4 * ‖a‖ ^ 2 / (n : ℝ) < ε ^ 2 / 2 := by
    have hmn : 8 * M ^ 2 / ε ^ 2 < (n : ℝ) := hm.trans (by exact_mod_cast Nat.lt_succ_self m)
    rw [div_lt_iff₀ (by positivity)] at hmn
    rw [div_lt_div_iff₀ hnR two_pos]
    have ha2 : ‖a‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg a) haM 2
    nlinarith
  have hlt : ‖e * a - a * e‖ ^ 2 < ε ^ 2 := by
    calc ‖e * a - a * e‖ ^ 2
        ≤ 4 * ‖a‖ ^ 2 / (n : ℝ) + ε ^ 2 / 4 := havg_sq
      _ < ε ^ 2 / 2 + ε ^ 2 / 2 := add_lt_add hterm1
          (div_lt_div_of_pos_left (sq_pos_of_pos hε) two_pos (by norm_num))
      _ = ε ^ 2 := add_halves _
  exact lt_of_pow_lt_pow_left₀ 2 hε.le hlt

/-- For every closed two-sided ideal `I` of a star-ordered C⋆-algebra `A`, the canonical filter
`I.quasicentralApproximateUnit` is proper (`NeBot`). -/
instance quasicentralApproximateUnit_neBot (I : TwoSidedIdeal A) [IsClosed (I : Set A)] :
    I.quasicentralApproximateUnit.NeBot :=
  (hasBasis_quasicentralApproximateUnit I).neBot_iff.mpr fun {p} hε =>
    I.quasicentralSet_nonempty p.1 p.2.1 hε

/-- **Arveson's theorem.** For every closed two-sided ideal `I` of a star-ordered C⋆-algebra `A`,
`I.quasicentralApproximateUnit` is a quasicentral approximate unit of `I` in `A`. -/
theorem isQuasicentralApproximateUnit_quasicentralApproximateUnit (I : TwoSidedIdeal A)
    [IsClosed (I : Set A)] :
    I.IsQuasicentralApproximateUnit I.quasicentralApproximateUnit :=
  isQuasicentralApproximateUnit_iff_neBot_and_le.mpr ⟨inferInstance, le_rfl⟩

/-- **Arveson's theorem** (existential form): every closed two-sided ideal `I` of a star-ordered
C⋆-algebra `A` admits a positive contractive approximate unit that is quasicentral in `A`. -/
theorem exists_isQuasicentralApproximateUnit (I : TwoSidedIdeal A) [IsClosed (I : Set A)] :
    ∃ l : Filter A, I.IsQuasicentralApproximateUnit l :=
  ⟨I.quasicentralApproximateUnit, I.isQuasicentralApproximateUnit_quasicentralApproximateUnit⟩

end Existence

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
