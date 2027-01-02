/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Quotient
public import Mathlib.Analysis.Normed.Group.Ultra

import Mathlib.Topology.Algebra.Group.Neighborhood
import Mathlib.Topology.MetricSpace.HausdorffDistance
import TauCeti.Analysis.Normed.Group.BallSphere

/-!
# Quotients of seminormed and ultrametric groups

For a subgroup `S` of a seminormed commutative group `M`, an element `s ∈ S` minimises `‖m / s'‖`
over `s' ∈ S` if and only if `‖m / s‖` attains the quotient seminorm `‖(m : M ⧸ S)‖`
(`QuotientGroup.norm_div_eq_norm_mk_iff`), so every coset has a least-norm element precisely when
every class in `M ⧸ S` has a representative of the same norm
(`QuotientGroup.exists_mk_eq_and_norm_eq_iff`). The additive, submodule and ideal counterparts
give the corresponding characterisations of strict closedness for submodules and for two-sided
ideals of possibly noncommutative seminormed rings.

If every element of `S` of positive seminorm has seminorm at least twice that of `m`, then `m`
attains the quotient seminorm of its class (`QuotientGroup.norm_mk_eq_norm`); elements of seminorm
zero impose no condition. So the projection `M → M ⧸ S` preserves the distance between two points
whose distance is at most half the seminorm of every element of `S` of positive seminorm
(`QuotientGroup.dist_mk_eq_dist`); for a lattice in a normed space this says that the projection to
the torus is an isometry on small sets.

The projection `M → M ⧸ S` is `1`-Lipschitz (`QuotientGroup.lipschitzWith_mk`), and a function on
`M ⧸ S` is `C`-Lipschitz exactly when its composition with the projection is
(`QuotientGroup.lipschitzWith_comp_mk_iff`).

For any subgroup of a seminormed group, a lower bound `2 * r` on the norms of nonidentity
elements gives injectivity of the projection to left cosets on every open ball of radius `r`
(`QuotientGroup.injOn_mk_ball`).

For a proper seminormed commutative group `M`, every quotient `M ⧸ S` is proper
(`QuotientGroup.instProperSpace`).
For a closed additive subgroup of a proper seminormed commutative group, every class has a
representative attaining its quotient seminorm. If the nonzero subgroup elements have norm at
least `r > 0`, the projection is a homeomorphism on the open ball of radius `r / 2` about zero
and an isometry on the open ball of radius `r / 4`.

When `M` is ultrametric, the quotient seminorm on `M ⧸ S` is again ultrametric: each class has
representatives whose norms approximate its quotient norm, and the ultrametric inequality for a
product of such representatives descends to the quotient. The additive form covers quotients of
modules by submodules and of commutative seminormed rings by ideals, so residue norms of
nonarchimedean Banach algebras are again nonarchimedean.

This file also develops characterizations and operator-norm invariance for Mathlib's normed
quotient maps (`NormedAddGroupHom.IsQuotient`, also called metric surjections):
* contractivity plus arbitrarily close norm lifts (`NormedAddGroupHom.isQuotient_iff_norm_lift`);
* mapping every open ball centered at `0` onto the open ball of the same radius
  (`NormedAddGroupHom.isQuotient_iff_image_ball`);
* expressing target seminorms as infima over preimages (`NormedAddGroupHom.isQuotient_iff_iInf`);
* closure under identities, surjective isometries, and composition;
* preservation of operator norms under precomposition (`NormedAddGroupHom.IsQuotient.norm_comp`,
  `NormedAddGroupHom.IsQuotient.nnnorm_comp`) and unit norm onto spaces with nontrivial topology
  (`NormedAddGroupHom.IsQuotient.norm_eq_one`).

Finally, `TauCeti.isInducing_of_openQuotient_isometry` gives a topological-inducing criterion for
an additive group homomorphism between open quotients of seminormed additive groups intertwined by
an isometry whose image of the source kernel is dense in the target kernel.

## References

* A. Pietsch, *Operator Ideals*, North-Holland (1980), §B.3.2 and §C.3.2.
* A. Pietsch, *Eigenvalues and s-Numbers*, Cambridge University Press (1987), §2.2.
-/

public section

open scoped NNReal

namespace QuotientGroup

/-- The projection of a seminormed commutative group onto a quotient is `1`-Lipschitz. -/
@[to_additive
/-- The projection of a seminormed commutative additive group onto a quotient is `1`-Lipschitz. -/]
theorem lipschitzWith_mk {M : Type*} [SeminormedCommGroup M] {S : Subgroup M} :
    LipschitzWith 1 ((↑) : M → M ⧸ S) :=
  LipschitzWith.mk_one fun x y ↦ by
    rw [dist_eq_norm_div, dist_eq_norm_div, ← mk_div]
    exact norm_mk_le_norm

/-- A function on a quotient of a seminormed commutative group is `C`-Lipschitz for the quotient
seminorm exactly when its composition with the projection is `C`-Lipschitz. -/
@[to_additive
/-- A function on a quotient of a seminormed commutative additive group is `C`-Lipschitz for the
quotient seminorm exactly when its composition with the projection is `C`-Lipschitz. -/]
theorem lipschitzWith_comp_mk_iff {M X : Type*} [SeminormedCommGroup M] [PseudoEMetricSpace X]
    {S : Subgroup M} {φ : M ⧸ S → X} {C : ℝ≥0} :
    LipschitzWith C (fun m : M ↦ φ m) ↔ LipschitzWith C φ := by
  refine ⟨fun h x y ↦ ?_, fun h ↦ mul_one C ▸ h.comp lipschitzWith_mk⟩
  obtain ⟨y, rfl⟩ := mk_surjective y
  have hlim : Filter.Tendsto (fun r : ℝ ↦ (C : ENNReal) * ENNReal.ofReal r)
      (nhdsWithin (dist x y) (Set.Ioi (dist x y))) (nhds (C * edist x y)) := by
    rw [edist_dist]
    exact ENNReal.Tendsto.const_mul (ENNReal.continuous_ofReal.continuousWithinAt)
      (.inr ENNReal.coe_ne_top)
  refine ge_of_tendsto hlim (eventually_mem_nhdsWithin.mono fun r hr ↦ ?_)
  -- Lift the quotient `x / y` to an element of norm less than `r`.
  obtain ⟨m, hm, hmr⟩ := norm_lt_iff.1 ((dist_eq_norm_div x y).symm.trans_lt hr)
  have hx : ((m * y : M) : M ⧸ S) = x := by rw [mk_mul, hm, div_mul_cancel]
  calc edist (φ x) (φ y) = edist (φ (m * y : M)) (φ y) := by rw [hx]
    _ ≤ C * edist (m * y) y := h (m * y) y
    _ ≤ C * ENNReal.ofReal r := by
      rw [edist_dist, dist_eq_norm_div, mul_div_cancel_right]
      gcongr

section LeastNorm

variable {M : Type*} [SeminormedCommGroup M] {S : Subgroup M}

/-- For `s ∈ S`, the element `m / s` attains the quotient seminorm of `m` modulo `S` if and only
if `s` minimises `‖m / s'‖` over `S`. -/
@[to_additive /-- For `s ∈ S`, the element `m - s` attains the quotient seminorm of `m` modulo `S`
if and only if `s` minimises `‖m - s'‖` over `S`. -/]
theorem norm_div_eq_norm_mk_iff {m s : M} (hs : s ∈ S) :
    ‖m / s‖ = ‖(m : M ⧸ S)‖ ↔ ∀ s' ∈ S, ‖m / s‖ ≤ ‖m / s'‖ := by
  constructor
  · intro h s' hs'
    have hmk : ((m / s' : M) : M ⧸ S) = m :=
      QuotientGroup.eq.mpr (by simpa [div_eq_mul_inv, mul_comm, mul_left_comm] using hs')
    exact h.trans_le (hmk ▸ norm_mk_le_norm)
  · intro h
    apply le_antisymm
    · refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
      obtain ⟨n, hn, hn'⟩ := exists_norm_mk_lt (m : M ⧸ S) hε
      have hmn : m / n ∈ S := by
        have := QuotientGroup.eq.mp hn.symm
        simpa [div_eq_mul_inv, mul_comm] using S.inv_mem this
      exact (h (m / n) hmn).trans_lt (by simpa [div_div_cancel] using hn')
    · have hmk : ((m / s : M) : M ⧸ S) = m :=
        QuotientGroup.eq.mpr (by simpa [div_eq_mul_inv, mul_comm, mul_left_comm] using hs)
      exact hmk ▸ norm_mk_le_norm

/-- Every class in `M ⧸ S` has a representative attaining its quotient seminorm if and only if
every coset of `S` has an element of least seminorm. -/
@[to_additive /-- Every class in `M ⧸ S` has a representative attaining its quotient seminorm if
and only if every coset of `S` has an element of least seminorm. -/]
theorem exists_mk_eq_and_norm_eq_iff :
    (∀ x : M ⧸ S, ∃ m : M, (m : M ⧸ S) = x ∧ ‖m‖ = ‖x‖) ↔
      ∀ m : M, ∃ s ∈ S, ∀ s' ∈ S, ‖m / s‖ ≤ ‖m / s'‖ := by
  constructor
  · intro h m
    obtain ⟨n, hn, hnorm⟩ := h (m : M ⧸ S)
    have hmn : m / n ∈ S := by
      have := QuotientGroup.eq.mp hn.symm
      simpa [div_eq_mul_inv, mul_comm] using S.inv_mem this
    refine ⟨m / n, hmn, (norm_div_eq_norm_mk_iff hmn).mp ?_⟩
    simpa [div_div_cancel] using hnorm
  · intro h x
    obtain ⟨m, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨s, hs, hle⟩ := h m
    have hmk : ((m / s : M) : M ⧸ S) = m :=
      QuotientGroup.eq.mpr (by simpa [div_eq_mul_inv, mul_comm, mul_left_comm] using hs)
    exact ⟨m / s, hmk, (norm_div_eq_norm_mk_iff hs).mpr hle⟩

end LeastNorm

open Metric Set in
/-- If the nonidentity elements of a subgroup have norm at least `2 * r`, the projection to
left cosets is injective on every open ball of radius `r`. -/
@[to_additive /-- If the nonzero elements of an additive subgroup have norm at least `2 * r`,
the projection to left cosets is injective on every open ball of radius `r`. -/]
theorem injOn_mk_ball {M : Type*} [SeminormedGroup M] {S : Subgroup M} (c : M) {r : ℝ}
    (hsep : ∀ a ∈ S, a ≠ 1 → 2 * r ≤ ‖a‖) :
    InjOn ((↑) : M → M ⧸ S) (ball c r) := by
  intro a ha b hb h
  by_contra hab
  have hle := hsep (a⁻¹ * b) (QuotientGroup.eq.mp h) (mt inv_mul_eq_one.mp hab)
  rw [← dist_eq_norm_inv_mul, two_mul] at hle
  exact hle.not_gt ((dist_triangle_right a b c).trans_lt (add_lt_add ha hb))

section Small

variable {M : Type*} [SeminormedCommGroup M] {S : Subgroup M}

/-- If every element of `S` of positive seminorm has at least twice the seminorm of `m`, then the
quotient seminorm of `m` modulo `S` is the seminorm of `m`. -/
@[to_additive /-- If every element of `S` of positive seminorm has at least twice the seminorm of
`m`, then the quotient seminorm of `m` modulo `S` is the seminorm of `m`. -/]
theorem norm_mk_eq_norm {m : M} (h : ∀ s ∈ S, 0 < ‖s‖ → 2 * ‖m‖ ≤ ‖s‖) :
    ‖(m : M ⧸ S)‖ = ‖m‖ := by
  refine le_antisymm norm_mk_le_norm (le_norm_iff.2 fun m' hm' ↦ ?_)
  have hs : m' / m ∈ S := inv_mul_eq_div m m' ▸ QuotientGroup.eq.1 hm'.symm
  rcases (norm_nonneg' (m' / m)).eq_or_lt with h0 | hpos
  · -- `m` and `m'` are at distance zero, so they have the same seminorm
    have := norm_le_norm_add_norm_div' m m'
    rwa [norm_div_rev, ← h0, add_zero] at this
  · linarith [h _ hs hpos, norm_div_le m' m]

/-- The projection to `M ⧸ S` preserves the distance between `x` and `y` when every element of `S`
of positive seminorm has at least twice that distance as seminorm. -/
@[to_additive /-- The projection to `M ⧸ S` preserves the distance between `x` and `y` when every
element of `S` of positive seminorm has at least twice that distance as seminorm. -/]
theorem dist_mk_eq_dist {x y : M} (h : ∀ s ∈ S, 0 < ‖s‖ → 2 * dist x y ≤ ‖s‖) :
    dist (x : M ⧸ S) y = dist x y := by
  rw [dist_eq_norm_div, dist_eq_norm_div, ← QuotientGroup.mk_div]
  exact norm_mk_eq_norm fun s hs hs0 ↦ (dist_eq_norm_div x y) ▸ h s hs hs0

end Small

open Metric in
/-- The quotient of a proper seminormed commutative group by any subgroup is proper. -/
@[to_additive /-- The quotient of a proper seminormed additive commutative group by any additive
subgroup is proper. -/]
instance instProperSpace {M : Type*} [SeminormedCommGroup M] [ProperSpace M] (S : Subgroup M) :
    ProperSpace (M ⧸ S) := by
  refine ProperSpace.of_seq_closedBall (x := 1) Filter.tendsto_id ?_
  refine Filter.Eventually.of_forall fun r ↦ ?_
  -- Lifts in the slightly larger ball suffice even when the infimum is not attained.
  refine ((isCompact_closedBall (1 : M) (r + 1)).image (continuous_mk (N := S))).of_isClosed_subset
    isClosed_closedBall ?_
  intro x hx
  obtain ⟨a, ha, hnorm⟩ := norm_lt_iff.mp ((mem_closedBall_one_iff.mp hx).trans_lt (lt_add_one r))
  exact ⟨a, mem_closedBall_one_iff.mpr hnorm.le, ha⟩

section Ultrametric

variable {M : Type*} [SeminormedCommGroup M] [IsUltrametricDist M]

/-- The quotient of an ultrametric seminormed commutative group by a subgroup is ultrametric. -/
@[to_additive /-- The quotient of an ultrametric seminormed additive commutative group by an
additive subgroup is ultrametric. -/]
instance instIsUltrametricDist (S : Subgroup M) : IsUltrametricDist (M ⧸ S) :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_mul_le_max_norm fun x y ↦ by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨a, rfl, ha⟩ := exists_norm_mk_lt x hε
    obtain ⟨b, rfl, hb⟩ := exists_norm_mk_lt y hε
    rw [← QuotientGroup.mk_mul]
    calc ‖((a * b : M) : M ⧸ S)‖ ≤ ‖a * b‖ := norm_mk_le_norm
      _ ≤ max ‖a‖ ‖b‖ := IsUltrametricDist.norm_mul_le_max a b
      _ ≤ max ‖(a : M ⧸ S)‖ ‖(b : M ⧸ S)‖ + ε :=
        (max_le_max ha.le hb.le).trans (max_add_add_right _ _ _).le

end Ultrametric

end QuotientGroup

section Submodule

variable {R M : Type*} [Ring R] [SeminormedAddCommGroup M] [Module R M]

/-- For `s ∈ S`, the vector `m - s` attains the quotient seminorm of `m` modulo the submodule `S`
if and only if `s` minimises `‖m - s'‖` over `S`. -/
theorem Submodule.Quotient.norm_sub_eq_norm_mk_iff {S : Submodule R M} {m s : M} (hs : s ∈ S) :
    ‖m - s‖ = ‖(Submodule.Quotient.mk m : M ⧸ S)‖ ↔ ∀ s' ∈ S, ‖m - s‖ ≤ ‖m - s'‖ :=
  QuotientAddGroup.norm_sub_eq_norm_mk_iff (S := S.toAddSubgroup) hs

/-- Every class in `M ⧸ S` has a representative attaining its quotient seminorm if and only if
every coset of the submodule `S` has a vector of least seminorm. -/
theorem Submodule.Quotient.exists_mk_eq_and_norm_eq_iff {S : Submodule R M} :
    (∀ x : M ⧸ S, ∃ m : M, Submodule.Quotient.mk m = x ∧ ‖m‖ = ‖x‖) ↔
      ∀ m : M, ∃ s ∈ S, ∀ s' ∈ S, ‖m - s‖ ≤ ‖m - s'‖ :=
  QuotientAddGroup.exists_mk_eq_and_norm_eq_iff (S := S.toAddSubgroup)

/-- The quotient of an ultrametric seminormed module by a submodule is ultrametric. -/
instance Submodule.Quotient.instIsUltrametricDist [IsUltrametricDist M] (S : Submodule R M) :
    IsUltrametricDist (M ⧸ S) :=
  inferInstanceAs <| IsUltrametricDist (M ⧸ S.toAddSubgroup)

end Submodule

section Ideal

variable {R : Type*} [SeminormedRing R] {I : Ideal R} [I.IsTwoSided]

/-- For `s ∈ I`, the element `r - s` attains the quotient seminorm of `r` modulo the two-sided
ideal `I` if and only if `s` minimises `‖r - s'‖` over `I`. -/
theorem Ideal.Quotient.norm_sub_eq_norm_mk_iff {r s : R} (hs : s ∈ I) :
    ‖r - s‖ = ‖Ideal.Quotient.mk I r‖ ↔ ∀ s' ∈ I, ‖r - s‖ ≤ ‖r - s'‖ :=
  Submodule.Quotient.norm_sub_eq_norm_mk_iff (S := I) hs

/-- Every residue class in `R ⧸ I` has a representative attaining its quotient seminorm if and only
if every coset of the two-sided ideal `I` has an element of least seminorm. -/
theorem Ideal.Quotient.exists_mk_eq_and_norm_eq_iff :
    (∀ x : R ⧸ I, ∃ r : R, Ideal.Quotient.mk I r = x ∧ ‖r‖ = ‖x‖) ↔
      ∀ r : R, ∃ s ∈ I, ∀ s' ∈ I, ‖r - s‖ ≤ ‖r - s'‖ :=
  Submodule.Quotient.exists_mk_eq_and_norm_eq_iff (S := I)

end Ideal

namespace TauCeti

/-- A nonnegative norm bound on a composite descends along a function with arbitrarily
close norm lifts. -/
theorem norm_apply_le_mul_of_norm_lift {X Y Z : Type*} [Norm X] [Norm Y] [Norm Z]
    {q : X → Y} {T : Y → Z} {c : ℝ}
    (hq : ∀ {ε : ℝ}, 0 < ε → ∀ y, ∃ x, q x = y ∧ ‖x‖ < ‖y‖ + ε)
    (hc : 0 ≤ c) (h : ∀ x, ‖T (q x)‖ ≤ c * ‖x‖) (y : Y) : ‖T y‖ ≤ c * ‖y‖ := by
  refine le_of_forall_pos_lt_add fun δ hδ ↦ ?_
  obtain ⟨x, hx, hlt⟩ := hq (div_pos hδ (by positivity : 0 < c + 1)) y
  calc
    ‖T y‖ = ‖T (q x)‖ := by rw [hx]
    _ ≤ c * ‖x‖ := h x
    _ ≤ c * (‖y‖ + δ / (c + 1)) := by gcongr
    _ = c * ‖y‖ + c * (δ / (c + 1)) := mul_add ..
    _ < c * ‖y‖ + δ := by
      gcongr
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      linarith

open Filter Topology

/-- If `q : G ↠ Q` and `q' : G' ↠ Q'` are open quotient homomorphisms from seminormed additive
groups intertwined by an isometry `f : G → G'` and a homomorphism `ι : Q → Q'`, and `f (ker q)` is
dense in `ker q'`, then `ι` is topologically inducing. -/
theorem isInducing_of_openQuotient_isometry {G G' Q Q' Fq Fq' Fι : Type*}
    [SeminormedAddGroup G] [SeminormedAddGroup G']
    [AddGroup Q] [TopologicalSpace Q] [IsTopologicalAddGroup Q]
    [AddGroup Q'] [TopologicalSpace Q'] [IsTopologicalAddGroup Q']
    [FunLike Fq G Q] [AddMonoidHomClass Fq G Q]
    [FunLike Fq' G' Q'] [AddMonoidHomClass Fq' G' Q']
    [FunLike Fι Q Q'] [AddMonoidHomClass Fι Q Q']
    (q : Fq) (hq : IsOpenQuotientMap q) (q' : Fq') (hq' : IsOpenQuotientMap q')
    (f : G → G') (hf : Isometry f) (ι : Fι) (hcomm : ∀ g, q' (f g) = ι (q g))
    (hker : {x | q' x = 0} ⊆ closure (f '' {x | q x = 0})) :
    Topology.IsInducing ι := by
  have hcont : Continuous ι :=
    hq.isQuotientMap.continuous_iff.mpr
      (by simpa [Function.comp_def, ← hcomm] using hq'.continuous.comp hf.continuous)
  rw [IsTopologicalAddGroup.isInducing_iff_nhds_zero]
  refine le_antisymm (by simpa only [map_zero] using (hcont.tendsto 0).le_comap) fun U hU ↦ ?_
  have hqU : q ⁻¹' U ∈ 𝓝 (0 : G) := hq.continuous.tendsto 0 (map_zero q ▸ hU)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hqU
  refine ⟨q' '' Metric.ball 0 (ε / 2),
    (hq'.isOpenMap _ Metric.isOpen_ball).mem_nhds
      ⟨0, Metric.mem_ball_self (half_pos hε), map_zero q'⟩, ?_⟩
  rintro m ⟨w, hw, hwm⟩
  obtain ⟨v, rfl⟩ := hq.surjective m
  have hmem : f v - w ∈ closure (f '' {x | q x = 0}) :=
    hker (by rw [Set.mem_ofPred_eq, map_sub, hcomm, hwm, sub_self])
  obtain ⟨_, ⟨k, hk, rfl⟩, hdist⟩ := Metric.mem_closure_iff.mp hmem (ε / 2) (half_pos hε)
  have hkv : -k + v ∈ Metric.ball (0 : G) ε := by
    rw [Metric.mem_ball, dist_zero_right, ← dist_eq_norm_neg_add, ← hf.dist_eq, dist_comm]
    rw [Metric.mem_ball, dist_zero_right] at hw
    calc dist (f v) (f k) ≤ dist (f v) (f v - w) + dist (f v - w) (f k) := dist_triangle _ _ _
      _ = ‖w‖ + dist (f v - w) (f k) := by
        rw [dist_eq_norm_neg_add, sub_eq_add_neg, neg_add_cancel_left, norm_neg]
      _ < ε / 2 + ε / 2 := add_lt_add hw hdist
      _ = ε := add_halves ε
  have hqv := hball hkv
  rwa [Set.mem_preimage, map_add, map_neg, Set.mem_ofPred_eq.mp hk, neg_zero, zero_add] at hqv

end TauCeti

namespace NormedAddGroupHom

section IsQuotient

variable {M N : Type*} [SeminormedAddCommGroup M] [SeminormedAddCommGroup N]

/-- A normed quotient map has operator norm at most one. -/
theorem IsQuotient.norm_le_one {f : NormedAddGroupHom M N} (hf : f.IsQuotient) : ‖f‖ ≤ 1 :=
  NormNoninc.normNoninc_iff_norm_le_one.mp hf.norm_le

/-- A normed quotient map has nonnegative operator norm at most one. -/
theorem IsQuotient.nnnorm_le_one {f : NormedAddGroupHom M N} (hf : f.IsQuotient) : ‖f‖₊ ≤ 1 := by
  exact_mod_cast hf.norm_le_one

/-- Construct `NormedAddGroupHom.IsQuotient` from contractivity and arbitrarily close norm lifts. -/
theorem IsQuotient.of_norm_lift {f : NormedAddGroupHom M N} (h₁ : ‖f‖ ≤ 1)
    (h₂ : ∀ {ε : ℝ}, 0 < ε → ∀ y : N, ∃ x : M, f x = y ∧ ‖x‖ < ‖y‖ + ε) : f.IsQuotient where
  surjective y := by
    obtain ⟨x, hx, -⟩ := h₂ zero_lt_one y
    exact ⟨x, hx⟩
  norm x := by
    have hbdd : BddBelow ((fun m ↦ ‖x + m‖) '' f.ker) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨m, -, rfl⟩
      exact norm_nonneg _
    refine le_antisymm (le_csInf ⟨‖x + 0‖, 0, f.ker.zero_mem, rfl⟩ ?_) ?_
    · rintro _ ⟨m, hm, rfl⟩
      have hfm : f (x + m) = f x := by simp [(f.mem_ker m).mp hm]
      simpa [hfm] using f.le_of_opNorm_le h₁ (x + m)
    · refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
      obtain ⟨x', hx', hlt⟩ := h₂ hε (f x)
      have hker : x' - x ∈ f.ker := by simp [f.mem_ker, map_sub, hx']
      exact (csInf_le hbdd ⟨x' - x, hker, congrArg norm (add_sub_cancel x x')⟩).trans_lt hlt

/-- **Norm-lifting characterization.** A bounded additive homomorphism is a normed quotient map if
and only if it has operator norm at most one and lifts every target element to preimages of norm
arbitrarily close to its norm. -/
theorem isQuotient_iff_norm_lift {f : NormedAddGroupHom M N} :
    f.IsQuotient ↔
      ‖f‖ ≤ 1 ∧ ∀ {ε : ℝ}, 0 < ε → ∀ y : N, ∃ x : M, f x = y ∧ ‖x‖ < ‖y‖ + ε :=
  ⟨fun hf ↦ ⟨hf.norm_le_one, hf.norm_lift⟩, fun ⟨h₁, h₂⟩ ↦ .of_norm_lift h₁ h₂⟩

/-- Every open ball centered at `0` in the codomain is contained in the image of the open ball of
the same radius under a normed quotient map. -/
theorem IsQuotient.ball_subset_image_ball {f : NormedAddGroupHom M N} (hf : f.IsQuotient)
    (r : ℝ) : Metric.ball (0 : N) r ⊆ f '' Metric.ball 0 r := fun y hy ↦ by
  have hy' : ‖y‖ < r := mem_ball_zero_iff.mp hy
  obtain ⟨x, hx, hlt⟩ := hf.norm_lift (sub_pos.mpr hy') y
  exact ⟨x, mem_ball_zero_iff.mpr (hlt.trans_eq (add_sub_cancel ‖y‖ r)), hx⟩

/-- A normed quotient map sends each open ball centered at `0` onto the open ball of the same
radius. -/
theorem IsQuotient.image_ball {f : NormedAddGroupHom M N} (hf : f.IsQuotient) (r : ℝ) :
    f '' Metric.ball 0 r = Metric.ball 0 r := by
  refine subset_antisymm ?_ (hf.ball_subset_image_ball r)
  simpa using ((f.lipschitzWith.weaken hf.nnnorm_le_one).mapsTo_ball one_ne_zero 0 r).image_subset

/-- Construct `NormedAddGroupHom.IsQuotient` from contractivity and open-ball lifting. -/
theorem IsQuotient.of_ball_subset_image_ball {f : NormedAddGroupHom M N} (h₁ : ‖f‖ ≤ 1)
    (h₂ : ∀ r : ℝ, Metric.ball (0 : N) r ⊆ f '' Metric.ball 0 r) : f.IsQuotient :=
  .of_norm_lift h₁ fun hε y ↦ TauCeti.exists_apply_eq_norm_lt_add h₂ y hε

/-- **Open-ball characterization.** A bounded additive homomorphism is a normed quotient map if and
only if it maps each open ball centered at `0` onto the open ball of the same radius. -/
theorem isQuotient_iff_image_ball {f : NormedAddGroupHom M N} :
    f.IsQuotient ↔ ∀ r : ℝ, f '' Metric.ball 0 r = Metric.ball 0 r := by
  refine ⟨fun hf ↦ hf.image_ball, fun h ↦ .of_ball_subset_image_ball ?_ fun r ↦ (h r).ge⟩
  refine f.opNorm_le_bound zero_le_one fun x ↦ ?_
  rw [one_mul]
  refine le_of_forall_pos_lt_add fun ε hε ↦ mem_ball_zero_iff.mp ?_
  rw [← h (‖x‖ + ε)]
  exact ⟨x, mem_ball_zero_iff.mpr (lt_add_of_pos_right ‖x‖ hε), rfl⟩

/-- A normed quotient map expresses the seminorm of every `y` as the infimum of the seminorms of
its preimages. -/
theorem IsQuotient.norm_eq_iInf {f : NormedAddGroupHom M N} (hf : f.IsQuotient) (y : N) :
    ‖y‖ = ⨅ x : {x : M // f x = y}, ‖x.val‖ := by
  have : Nonempty {x : M // f x = y} := nonempty_subtype.mpr (hf.surjective y)
  have hbdd : BddBelow (Set.range fun x : {x : M // f x = y} ↦ ‖x.val‖) :=
    ⟨0, Set.forall_mem_range.mpr fun x ↦ norm_nonneg x.val⟩
  refine le_antisymm (le_ciInf fun x ↦ by simpa [x.property] using hf.norm_le x.val) ?_
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  obtain ⟨x, hx, hlt⟩ := hf.norm_lift hε y
  exact (ciInf_le hbdd ⟨x, hx⟩).trans_lt hlt

/-- **Preimage-infimum characterization.** A bounded additive homomorphism is a normed quotient map
if and only if it has norm at most one, is surjective, and expresses every target seminorm as the
infimum over preimages. -/
theorem isQuotient_iff_iInf {f : NormedAddGroupHom M N} :
    f.IsQuotient ↔
      ‖f‖ ≤ 1 ∧ Function.Surjective f ∧ ∀ y : N, ‖y‖ = ⨅ x : {x : M // f x = y}, ‖x.val‖ := by
  refine ⟨fun hf ↦ ⟨hf.norm_le_one, hf.surjective, hf.norm_eq_iInf⟩, ?_⟩
  rintro ⟨h₁, hsurj, hiInf⟩
  refine .of_norm_lift h₁ fun {ε} hε y ↦ ?_
  have : Nonempty {x : M // f x = y} := nonempty_subtype.mpr (hsurj y)
  have hlt : (⨅ x : {x : M // f x = y}, ‖x.val‖) < ‖y‖ + ε := by
    rw [← hiInf y]
    exact lt_add_of_pos_right ‖y‖ hε
  obtain ⟨⟨x, hx⟩, hxlt⟩ := exists_lt_of_ciInf_lt hlt
  exact ⟨x, hx, hxlt⟩

/-- Every surjective isometric bounded additive homomorphism is a normed quotient map. -/
theorem IsQuotient.of_surjective_isometry {f : NormedAddGroupHom M N}
    (hsurj : Function.Surjective f) (hiso : Isometry f) : f.IsQuotient := by
  refine .of_norm_lift (NormNoninc.normNoninc_iff_norm_le_one.mp (normNoninc_of_isometry hiso))
    fun hε y ↦ ?_
  obtain ⟨x, rfl⟩ := hsurj y
  exact ⟨x, rfl, by simpa only [norm_eq_of_isometry hiso] using lt_add_of_pos_right ‖x‖ hε⟩

/-- The identity bounded additive homomorphism on any seminormed group is a normed quotient map. -/
@[simp]
theorem IsQuotient.id : (NormedAddGroupHom.id M).IsQuotient :=
  .of_surjective_isometry Function.surjective_id isometry_id

section Composition

variable {P : Type*} [SeminormedAddCommGroup P]

/-- Normed quotient maps are closed under composition. -/
theorem IsQuotient.comp {g : NormedAddGroupHom N P} {f : NormedAddGroupHom M N}
    (hg : g.IsQuotient) (hf : f.IsQuotient) : (g.comp f).IsQuotient := by
  refine .of_norm_lift (((g.norm_comp_le f).trans
      (mul_le_of_le_one_right (opNorm_nonneg g) hf.norm_le_one)).trans hg.norm_le_one)
    fun hε z ↦ ?_
  obtain ⟨y, rfl, hy⟩ := hg.norm_lift (half_pos hε) z
  obtain ⟨x, rfl, hx⟩ := hf.norm_lift (half_pos hε) y
  exact ⟨x, rfl, by linarith⟩

/-- If `q` lifts every element `y` to preimages of norm arbitrarily close to `‖y‖`, then
precomposition with `q` cannot decrease operator norms. -/
theorem le_norm_comp_of_forall_exists_lt {q : NormedAddGroupHom M N}
    (hq : ∀ {ε : ℝ}, 0 < ε → ∀ y : N, ∃ x : M, q x = y ∧ ‖x‖ < ‖y‖ + ε)
    (T : NormedAddGroupHom N P) : ‖T‖ ≤ ‖T.comp q‖ :=
  T.opNorm_le_bound (opNorm_nonneg (T.comp q))
    (TauCeti.norm_apply_le_mul_of_norm_lift hq (opNorm_nonneg (T.comp q)) (fun x ↦
      by simpa only [comp_apply] using (T.comp q).le_opNorm x))

/-- Precomposition with a normed quotient map preserves the operator norm. -/
theorem IsQuotient.norm_comp {q : NormedAddGroupHom M N} (hq : q.IsQuotient)
    (T : NormedAddGroupHom N P) : ‖T.comp q‖ = ‖T‖ :=
  le_antisymm
    ((T.norm_comp_le q).trans (mul_le_of_le_one_right (opNorm_nonneg T) hq.norm_le_one))
    (le_norm_comp_of_forall_exists_lt hq.norm_lift T)

/-- Precomposition with a normed quotient map preserves the nonnegative operator norm. -/
theorem IsQuotient.nnnorm_comp {q : NormedAddGroupHom M N} (hq : q.IsQuotient)
    (T : NormedAddGroupHom N P) : ‖T.comp q‖₊ = ‖T‖₊ :=
  NNReal.eq (hq.norm_comp T)

end Composition

/-- A normed quotient map onto a seminormed group with nontrivial topology has operator norm one. -/
theorem IsQuotient.norm_eq_one [NontrivialTopology N] {q : NormedAddGroupHom M N}
    (hq : q.IsQuotient) : ‖q‖ = 1 := by
  have hcomp : (NormedAddGroupHom.id N).comp q = q := ext fun _ ↦ rfl
  simpa [hcomp, NormedAddGroupHom.norm_id] using hq.norm_comp (NormedAddGroupHom.id N)

/-- A normed quotient map onto a seminormed group with nontrivial topology has nonnegative operator
norm one. -/
theorem IsQuotient.nnnorm_eq_one [NontrivialTopology N] {q : NormedAddGroupHom M N}
    (hq : q.IsQuotient) : ‖q‖₊ = 1 :=
  NNReal.eq hq.norm_eq_one

end IsQuotient

end NormedAddGroupHom

namespace QuotientAddGroup

open Metric Set

variable {M : Type*} [SeminormedAddCommGroup M] {S : AddSubgroup M}

/-- In a proper seminormed group, every coset of a closed subgroup has a least-norm lift. -/
theorem exists_mk_eq_norm_eq [ProperSpace M] [IsClosed (S : Set M)] (x : M ⧸ S) :
    ∃ a : M, (a : M ⧸ S) = x ∧ ‖a‖ = ‖x‖ := by
  have hf : IsClosed {a : M | (a : M ⧸ S) = x} := isClosed_eq continuous_mk continuous_const
  obtain ⟨a, ha, hdist⟩ := hf.exists_infDist_eq_dist (mk_surjective x) 0
  exact ⟨a, ha, by rw [norm_eq_infDist, hdist, dist_zero_left]⟩

/-- A class of norm strictly less than half the subgroup separation has a unique lift in the
corresponding open ball. -/
theorem existsUnique_mk_eq_mem_ball_zero {r : ℝ}
    (hsep : ∀ a ∈ S, a ≠ 0 → 2 * r ≤ ‖a‖) (x : M ⧸ S) (hx : ‖x‖ < r) :
    ∃! a : M, (a : M ⧸ S) = x ∧ a ∈ ball 0 r := by
  obtain ⟨a, ha, hnorm⟩ := norm_lt_iff.mp hx
  have har := mem_ball_zero_iff.mpr hnorm
  exact ⟨a, ⟨ha, har⟩, fun b hb ↦ injOn_mk_ball 0 hsep hb.2 har (hb.1.trans ha.symm)⟩

/-- The quotient map preserves the norm on the open ball of half the subgroup separation. -/
theorem norm_mk_eq_norm_of_mem_ball_zero {r : ℝ}
    (hsep : ∀ a ∈ S, a ≠ 0 → 2 * r ≤ ‖a‖) {a : M} (ha : a ∈ ball 0 r) :
    ‖(a : M ⧸ S)‖ = ‖a‖ := by
  rw [mem_ball, dist_zero_right] at ha
  exact norm_mk_eq_norm fun s hs hpos ↦
    (mul_le_mul_of_nonneg_left ha.le (by norm_num)).trans (hsep s hs (fun h ↦ by simp [h] at hpos))

/-- The short-lift chart of an additive quotient. Its forward map is the quotient projection
and its inverse chooses the unique representative of norm less than the chart radius. -/
noncomputable def ballZeroHomeomorph {r : ℝ}
    (hsep : ∀ a ∈ S, a ≠ 0 → 2 * r ≤ ‖a‖) :
    ball (0 : M) r ≃ₜ ball (0 : M ⧸ S) r := by
  let f (a : ball (0 : M) r) : M ⧸ S := a.val
  have hf (a : ball (0 : M) r) : f a ∈ ball 0 r := by
    simpa only [f, mem_ball, dist_zero_right, norm_mk_eq_norm_of_mem_ball_zero hsep a.property]
      using a.property
  let e := Equiv.ofBijective (Set.codRestrict f _ hf) ⟨fun a b hab ↦
    Subtype.ext (injOn_mk_ball 0 hsep a.property b.property (congrArg Subtype.val hab)),
    fun b ↦ by
      obtain ⟨a, ha, _⟩ :=
        existsUnique_mk_eq_mem_ball_zero hsep b.val (mem_ball_zero_iff.mp b.property)
      exact ⟨⟨a, ha.2⟩, Subtype.ext ha.1⟩⟩
  exact e.toHomeomorphOfContinuousOpen
    ((continuous_mk.comp continuous_subtypeVal).codRestrict hf)
    ((isOpenMap_coe.comp isOpen_ball.isOpenMap_subtypeVal).codRestrict hf)

/-- The short-lift chart maps each point to its quotient class. -/
@[simp]
theorem coe_ballZeroHomeomorph_apply {r : ℝ}
    (hsep : ∀ a ∈ S, a ≠ 0 → 2 * r ≤ ‖a‖) (a : ball (0 : M) r) :
    (ballZeroHomeomorph hsep a).val = (a.val : M ⧸ S) := by
  unfold ballZeroHomeomorph
  rfl

/-- The inverse chart is a section of the quotient map on the open ball. -/
@[simp]
theorem mk_ballZeroHomeomorph_symm_apply {r : ℝ}
    (hsep : ∀ a ∈ S, a ≠ 0 → 2 * r ≤ ‖a‖) (x : ball (0 : M ⧸ S) r) :
    (((ballZeroHomeomorph hsep).symm x).val : M ⧸ S) = x.val := by
  rw [← coe_ballZeroHomeomorph_apply hsep, Homeomorph.apply_symm_apply]

/-- On the ball of quarter the subgroup separation, the quotient map preserves pairwise
distances. The larger short-lift chart only has the local isometry property. -/
theorem isometry_mk_ball_zero_half {r : ℝ}
    (hsep : ∀ a ∈ S, a ≠ 0 → 2 * r ≤ ‖a‖) :
    Isometry (fun a : ball (0 : M) (r / 2) ↦ (a.val : M ⧸ S)) := by
  apply Isometry.of_dist_eq
  intro a b
  have ha : ‖a.val‖ < r / 2 := by simpa only [mem_ball, dist_zero_right] using a.property
  have hb : ‖b.val‖ < r / 2 := by simpa only [mem_ball, dist_zero_right] using b.property
  have hab : dist a.val b.val < r := by
    rw [dist_eq_norm_sub]
    linarith [norm_sub_le a.val b.val]
  exact dist_mk_eq_dist fun s hs hpos ↦
    (mul_le_mul_of_nonneg_left hab.le (by norm_num)).trans (hsep s hs (fun h ↦ by simp [h] at hpos))

end QuotientAddGroup
