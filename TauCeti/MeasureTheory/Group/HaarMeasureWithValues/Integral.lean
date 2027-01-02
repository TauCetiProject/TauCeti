/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.HaarMeasureWithValues.Basic
public import TauCeti.MeasureTheory.Measure.CompactOpensAddContent.Integral
public import TauCeti.Topology.Algebra.Group.LocallyConstant.CompactSupport
public import TauCeti.Topology.Algebra.Group.Quotient.Basic
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Module.BigOperators
import TauCeti.GroupTheory.Coset.Basic
import TauCeti.Topology.Algebra.Group.OpenSubgroup.Basic

/-!
# Integration against a Haar measure with values in a ring

Let `G` be a topological group, `A` a commutative semiring, `μ` an `A`-valued Haar measure on `G`
(`TauCeti.HaarMeasureWithValues A G`, with no normalisation) and `M` an `A`-module. A locally
constant function `f : G → M` with compact support, an element of `C_c^∞(G, M)`, is a finite sum
`f = ∑ 1_{K_i} • m_i` of indicators of compact open sets, and its integral is
`∫ f dμ = ∑ μ(K_i) • m_i`. No topology or completeness is needed on `M`, and taking `M = A` gives
the scalar integral on `C_c^∞(G, A)`.

The integral only uses finite additivity of `μ`: it is the integral `μ.integral` against the
underlying finitely additive function `μ.toCompactOpensAddContent` on compact open sets
(`TauCeti.CompactOpensAddContent.integral`), where its independence of the chosen expansion, its
linearity and its naturality are proved. This file adds what left invariance gives: on a finite
discrete group the integral is `μ({1})` times the sum of the values, and a test function invariant
under a compact open subgroup `U` integrates to `μ(U)` times its sum over the cosets of `U`.

## Main results

* `TauCeti.HaarMeasureWithValues.integral_eq_smul_sum_of_discrete`: on a finite discrete group,
  `∫ f dμ = μ({1}) • ∑_g f(g)`.
* `TauCeti.HaarMeasureWithValues.integral_eq_smul_sum`: for a compact open subgroup `U` and a
  right `U`-invariant test function, the integral is the coset sum `μ(U) • ∑_{gU} f(g)`.
* `TauCeti.HaarMeasureWithValues.integral_eq_smul_finsum_of_mul_right_invariant`: the integral of
  a right `U`-invariant test function is `μ(U)` times the sum over the cosets `G ⧸ U` of its
  values at the chosen representatives.
* `TauCeti.HaarMeasureWithValues.integral_quotient_eq_smul_finsum`: the same for an integral over a
  quotient group `G ⧸ N`, as a sum over the cosets of an open subgroup of `G` that contains `N`.
* `TauCeti.HaarMeasureWithValues.exists_forall_integral_eq_smul_sum`: for the test functions
  supported in one compact set and right invariant under one open subgroup, the integral is a fixed
  multiple of the sum of the values at finitely many fixed points.

## References

* C. J. Bushnell and G. Henniart, *The Local Langlands Conjecture for GL(2)*, Grundlehren der
  mathematischen Wissenschaften 335, Springer, 2006, §3.2, pp. 28–29.
-/

public section

open Set TopologicalSpace LocallyConstant
open scoped Pointwise

namespace TauCeti.HaarMeasureWithValues

variable {A G M : Type*} [Group G] [TopologicalSpace G]

section CommSemiring

variable [ContinuousConstSMul G G] [CommSemiring A] [AddCommMonoid M] [Module A M]
  (μ : HaarMeasureWithValues A G)

/-- **Coset sums.** For a compact open subgroup `U` and a test function `f` invariant under right
translation by `U`, the integral is the sum over the cosets `gU` of `μ(U) • f(g)`, written through
the finitely supported function on `G ⧸ U` attached to `f`. -/
theorem integral_eq_smul_sum [IsTopologicalGroup G] (U : OpenSubgroup G)
    (hU : IsCompact (U : Set G)) (f : compactlySupportedRightInvariant A M (U : Subgroup G)) :
    μ.integral ⟨f, compactlySupportedRightInvariant_le_compactlySupported _ f.property⟩ =
      μ (U.toCompactOpens hU) •
        (compactlySupportedRightInvariantEquiv U hU f).sum fun _ m ↦ m := by
  classical
  set φ := compactlySupportedRightInvariantEquiv U hU f
  rw [μ.integral_eq_sum _ (s := φ.support) (K := fun q ↦ q.out • U.toCompactOpens hU)
      (v := fun q ↦ φ q) (U.pairwiseDisjoint_out_smul_toCompactOpens hU _)
      (fun q _ x hx ↦ by simp [φ, ← (U.mem_out_smul_toCompactOpens_iff hU q x).1 hx])
      fun x hx ↦ ⟨x, by simpa [φ] using hx, (U.mem_out_smul_toCompactOpens_iff hU _ x).2 rfl⟩,
    Finsupp.sum, Finset.smul_sum]
  simp

end CommSemiring

section Discrete

variable [DiscreteTopology G] [CommSemiring A] [AddCommMonoid M] [Module A M]
  (μ : HaarMeasureWithValues A G)

/-- On a discrete group it suffices to sum over any finite set containing the support,
weighting each value by the common volume of a point. -/
theorem integral_eq_smul_sum_of_support_subset
    (f : compactlySupported A G M) {s : Finset G}
    (hs : Function.support (f : LocallyConstant G M) ⊆ s) :
    μ.integral f = μ ⟨⟨{1}, isCompact_singleton⟩, isOpen_discrete _⟩ •
      ∑ g ∈ s, (f : LocallyConstant G M) g := by
  classical
  let K : G → CompactOpens G := fun g ↦ ⟨⟨{g}, isCompact_singleton⟩, isOpen_discrete _⟩
  have hKcoe (g : G) : (K g : Set G) = {g} := rfl
  have hKmem (g x : G) : x ∈ K g ↔ x = g := by
    rw [← SetLike.mem_coe, hKcoe, mem_singleton_iff]
  -- Each point is a translate of the identity, so all points have the same volume.
  have hK (g : G) : μ (K g) = μ (K 1) := by
    rw [← μ.apply_smul g (K 1)]
    congr 1
    exact CompactOpens.ext (by simp [hKcoe, CompactOpens.coe_smul])
  rw [μ.integral_eq_sum f (s := s) (K := K) (v := fun g ↦ (f : LocallyConstant G M) g)
      (Set.pairwiseDisjoint_singleton' (s : Set G))
      (fun g _ x hx ↦ by rw [(hKmem g x).1 hx]) fun x hx ↦
        ⟨x, hs hx, (hKmem x x).2 rfl⟩,
    Finset.smul_sum]
  exact Finset.sum_congr rfl fun g _ ↦ by rw [hK]

/-- **Finite discrete groups.** On a finite discrete group the integral is the volume of a point
times the sum of the values: `∫ f dμ = μ({1}) • ∑_g f(g)`. -/
theorem integral_eq_smul_sum_of_discrete [Fintype G]
    (f : compactlySupported A G M) :
    μ.integral f = μ ⟨⟨{1}, isCompact_singleton⟩, isOpen_discrete _⟩ •
      ∑ g, (f : LocallyConstant G M) g := by
  exact μ.integral_eq_smul_sum_of_support_subset f fun x _ ↦ Finset.mem_univ x

end Discrete

section Finsum

variable [ContinuousConstSMul G G] [CommSemiring A] [AddCommMonoid M] [Module A M]
  (μ : HaarMeasureWithValues A G)

/-- **Integration is a coset sum.** For a compact open subgroup `U` and a test function `F`
invariant under right translation by `U`, the integral of `F` against `μ` is `μ(U)` times
the sum of its values at the chosen coset representatives:
`∫ F dμ = μ(U) • ∑ᶠ q : G ⧸ U, F q.out`. At volume one (`μ(U) = 1`) this is the coset sum
itself. -/
theorem integral_eq_smul_finsum_of_mul_right_invariant [IsTopologicalGroup G] (U : OpenSubgroup G)
    (hU : IsCompact (U : Set G))
    (F : compactlySupported A G M)
    (hF : ∀ u ∈ U, ∀ y, (F : LocallyConstant G M) (y * u) = (F : LocallyConstant G M) y) :
    μ.integral F =
      μ (U.toCompactOpens hU) • ∑ᶠ q : G ⧸ (U : Subgroup G), (F : LocallyConstant G M) q.out := by
  classical
  let F' : compactlySupportedRightInvariant A M (U : Subgroup G) :=
    ⟨(F : LocallyConstant G M), by
      rw [LocallyConstant.mem_compactlySupportedRightInvariant]
      exact ⟨LocallyConstant.mem_compactlySupported.1 F.property,
        fun u hu y ↦ hF u hu y⟩⟩
  have hFF : (⟨F', compactlySupportedRightInvariant_le_compactlySupported _ F'.property⟩ :
      compactlySupported A G M) = F :=
    Subtype.ext rfl
  have hφ : ∀ q : G ⧸ (U : Subgroup G),
      (compactlySupportedRightInvariantEquiv U hU F') q =
        (F : LocallyConstant G M) q.out := by
    intro q
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    rw [compactlySupportedRightInvariantEquiv_apply_mk]
    exact (QuotientGroup.apply_out_mk (fun g k hk ↦ hF k hk g) x).symm
  have key := μ.integral_eq_smul_sum U hU F'
  rw [hFF] at key
  have hsum : (compactlySupportedRightInvariantEquiv U hU F').sum (fun _ m ↦ m) =
      ∑ q ∈ (compactlySupportedRightInvariantEquiv U hU F').support,
        (F : LocallyConstant G M) q.out := by
    rw [Finsupp.sum]
    exact Finset.sum_congr rfl fun q _ ↦ hφ q
  rw [key, hsum]
  exact congrArg (μ (U.toCompactOpens hU) • ·) (finsum_eq_sum_of_support_subset _
    (fun q hq ↦ by
      rw [Finset.mem_coe, Finsupp.mem_support_iff, hφ]
      exact Function.mem_support.1 hq)).symm

omit [ContinuousConstSMul G G] in
/-- **Integration over a quotient group is a coset sum.** Let `H` be an open subgroup of `G` that
contains the normal subgroup `N` and has compact image in `G ⧸ N`. If a test function `F` on `G ⧸ N`
is invariant under right translation by `H`, then its integral against `μ` is the volume of the
image of `H` times the sum of its values at the chosen representatives of the cosets in `G ⧸ H`. -/
theorem integral_quotient_eq_smul_finsum [IsTopologicalGroup G] {N : Subgroup G} [N.Normal]
    (μ : HaarMeasureWithValues A (G ⧸ N)) (H : OpenSubgroup G) (hN : N ≤ H)
    (hH : IsCompact (Subgroup.quotientOpenSubgroup N H : Set (G ⧸ N)))
    (F : compactlySupported A (G ⧸ N) M)
    (hF : ∀ h ∈ H, ∀ x : G,
      (F : LocallyConstant (G ⧸ N) M) (x * h : G) = (F : LocallyConstant (G ⧸ N) M) x) :
    μ.integral F = μ ((Subgroup.quotientOpenSubgroup N H).toCompactOpens hH) •
      ∑ᶠ x : G ⧸ (H : Subgroup G), (F : LocallyConstant (G ⧸ N) M) (x.out : G) := by
  let U := Subgroup.quotientOpenSubgroup N H
  have hU (x y : G) : ((x : G ⧸ N) : (G ⧸ N) ⧸ (U : Subgroup (G ⧸ N))) = (y : G ⧸ N) ↔
      (x : G ⧸ (H : Subgroup G)) = y := by
    rw [QuotientGroup.eq, QuotientGroup.eq, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul]
    exact Subgroup.mem_quotientOpenSubgroup_mk_iff N H hN _
  have hFU : ∀ u ∈ U, ∀ y, (F : LocallyConstant (G ⧸ N) M) (y * u) =
      (F : LocallyConstant (G ⧸ N) M) y := by
    intro u hu y
    obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective u
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
    exact hF h ((Subgroup.mem_quotientOpenSubgroup_mk_iff N H hN h).1 hu) x
  rw [μ.integral_eq_smul_finsum_of_mul_right_invariant U hH F hFU]
  congr 1
  refine (finsum_eq_of_bijective (fun x : G ⧸ (H : Subgroup G) ↦
    ((x.out : G ⧸ N) : (G ⧸ N) ⧸ (U : Subgroup (G ⧸ N))))
    ⟨fun x y h ↦ by simpa using (hU _ _).1 h, fun q ↦ ?_⟩ fun x ↦ ?_).symm
  · obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective y
    exact ⟨y, (hU _ _).2 (by simp)⟩
  · exact (QuotientGroup.apply_out_mk (fun y u hu ↦ hFU u hu y) _).symm

/-- **Finitely many points suffice for all functions of one support and one level.** Let `C` be
compact and `U` an open subgroup, not necessarily compact. There are finitely many points and a
scalar `c` such that `∫ F dμ = c • ∑ s ∈ t, F s` for every test function `F` that vanishes outside
`C` and is invariant under right translation by `U`. -/
theorem exists_forall_integral_eq_smul_sum [IsTopologicalGroup G] {C : Set G} (hC : IsCompact C)
    (U : OpenSubgroup G) :
    ∃ (t : Finset G) (c : A), ∀ F : compactlySupported A G M,
      (∀ y ∉ C, (F : LocallyConstant G M) y = 0) →
      (∀ u ∈ U, ∀ y, (F : LocallyConstant G M) (y * u) = (F : LocallyConstant G M) y) →
      μ.integral F = c • ∑ s ∈ t, (F : LocallyConstant G M) s := by
  classical
  by_cases hU : IsCompact (U : Set G)
  · have hfin := hC.finite_image_mk U
    refine ⟨hfin.toFinset.image Quotient.out, μ (U.toCompactOpens hU), fun F hF hFU ↦ ?_⟩
    rw [μ.integral_eq_smul_finsum_of_mul_right_invariant U hU F hFU,
      Finset.sum_image Quotient.out_injective.injOn]
    refine congrArg _ (finsum_eq_sum_of_support_subset _ fun q hq ↦ ?_)
    exact hfin.mem_toFinset.2 ⟨q.out, not_imp_comm.1 (hF _) hq, QuotientGroup.out_eq' q⟩
  · -- If `F y ≠ 0`, then `y U ⊆ C`, so that `U` is compact.
    refine ⟨∅, 0, fun F hF hFU ↦ ?_⟩
    have h0 : F = 0 := compactlySupported.ext fun y ↦ by
      by_contra hy
      refine hU (((Homeomorph.mulLeft y).isCompact_preimage.2 hC).of_isClosed_subset U.isClosed
        fun u hu ↦ not_imp_comm.1 (hF _) ?_)
      rwa [Homeomorph.coe_mulLeft, hFU u hu]
    simp [h0]

end Finsum

end TauCeti.HaarMeasureWithValues
