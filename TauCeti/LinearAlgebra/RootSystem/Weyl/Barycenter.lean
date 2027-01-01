/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Combination
public import Mathlib.LinearAlgebra.RootSystem.Irreducible
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Group
import TauCeti.LinearAlgebra.RootSystem.FundamentalDomain
import TauCeti.RingTheory.Invariant.Basic

/-!
# Weyl-fixed weights and the barycentre of a Weyl orbit

In a root system the coroots span the coweight space, so a weight killed by every coroot is `0`.
A weight fixed by a reflection `s_α` is killed by the coroot `α^∨`, so the only weight fixed by
the whole Weyl group `W` is `0`. Applied to the sum of a Weyl orbit, counted with multiplicity,
this says that every orbit has barycentre `0`:

`∑_{w ∈ W} w x = 0`.

Over a linearly ordered field it follows that `0` lies in the convex hull of every Weyl orbit
`W x`. This is the premise under which the convexity of Lakshmibai–Seshadri paths,
`π(t) ∈ t · Conv(W λ)`, gives the unscaled containment `π(t) ∈ Conv(W λ)` for `0 ≤ t ≤ 1`; see
`TauCeti/RepresentationTheory/LSPath/ConvexHull.lean`.

Without the spanning hypothesis, a nonzero weight killed by every coroot has a singleton
orbit whose convex hull misses zero. For a root, the sum over the Weyl group still vanishes
when the weight module has no 2-torsion, since the root and its negative have the same sum.

## Main results

* `RootPairing.eq_zero_of_forall_reflection_apply_eq_self`: a weight of a root system fixed by
  every reflection is `0`.
* `RootPairing.eq_zero_of_forall_weylGroup_smul_eq_self`: a weight of a root system fixed by the
  Weyl group is `0`.
* `RootPairing.sum_weylGroup_smul_root_eq_zero` gives vanishing for roots without a spanning
  hypothesis.
* `RootPairing.sum_weylGroup_smul_mem_corootKer`: for a root pairing with finite Weyl group over a
  ring without zero divisors in which `2 ≠ 0`, the sum of the Weyl translates of a weight is killed
  by every coroot.
* `RootPairing.sum_weylGroup_smul_eq_zero`: the Weyl translates of a weight sum to `0`.
* `RootPairing.zero_mem_convexHull_orbit_weylGroup`: `0` lies in the convex hull of every Weyl
  orbit of a root system with a finite Weyl group over a linearly ordered field. The Weyl group
  of a root system with finitely many roots is finite, by `RootPairing.finite_weylGroup`.

## References

* N. Bourbaki, *Lie groups and Lie algebras*, Chapters 4–6, Chapter VI, §1.
* P. Littelmann, *Paths and root operators in representation theory*, Ann. of Math. 142 (1995),
  499--525, §4.
-/

public section

open Function Set

namespace RootPairing

variable {ι R M N : Type*}

/-- For a root pairing with finite Weyl group over a ring without zero divisors in which `2 ≠ 0`,
the Weyl translates of a weight, counted with multiplicity, have a sum that every coroot kills: the
sum is fixed by every reflection. Here the coroots need not span. -/
theorem sum_weylGroup_smul_mem_corootKer [CommRing R] [NeZero (2 : R)] [NoZeroDivisors R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (P : RootPairing ι R M N)
    [Fintype P.weylGroup] (x : M) : ∑ w : P.weylGroup, w • x ∈ P.corootKer :=
  mem_corootKer.mpr fun i ↦
    TauCeti.ofIdx_smul_eq_self_iff.mp (TauCeti.smul_sum_smul (weylGroup.ofIdx P i) x)

/-- For a finite Weyl group and a weight module without 2-torsion, the sum of the Weyl
translates of a root, counted with multiplicity, is zero. The coroots need not span. -/
theorem sum_weylGroup_smul_root_eq_zero [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (P : RootPairing ι R M N)
    [Fintype P.weylGroup] (h₂ : IsSMulRegular M (2 : R)) (i : ι) :
    ∑ w : P.weylGroup, w • P.root i = 0 := by
  have h := P.weylGroupRootRep.norm_self_apply (weylGroup.ofIdx P i) (P.root i)
  rw [weylGroupRootRep_ofIdx_apply, reflection_apply_self, map_neg, neg_eq_iff_add_eq_zero,
    weylGroupRootRep, Representation.norm_ofDistribMulAction_eq] at h
  apply h₂
  simpa only [two_smul R, add_zero] using h

section CommRing

variable [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N) [P.IsRootSystem] [NeZero (2 : R)] [IsDomain R]
  [Module.IsTorsionFree R M] {x : M}

/-- A weight of a root system fixed by every reflection `s_α` is `0`: it is killed by every
coroot `α^∨`, and the coroots span. -/
theorem eq_zero_of_forall_reflection_apply_eq_self (h : ∀ i, P.reflection i x = x) : x = 0 := by
  refine P.eq_zero_iff_forall_coroot'_eq_zero.2 fun i ↦ ?_
  have hi := h i
  rw [reflection_apply, sub_eq_self] at hi
  exact (smul_eq_zero.1 hi).resolve_right (P.ne_zero i)

/-- A weight of a root system fixed by the Weyl group is `0`. -/
theorem eq_zero_of_forall_weylGroup_smul_eq_self (h : ∀ w : P.weylGroup, w • x = x) : x = 0 :=
  P.eq_zero_of_forall_reflection_apply_eq_self fun i ↦ by
    simpa using h (weylGroup.ofIdx P i)

omit [Module.IsTorsionFree R M] in
/-- The Weyl translates of a weight of a root system, counted with multiplicity, sum to `0`: the
sum is killed by every coroot. -/
theorem sum_weylGroup_smul_eq_zero [Fintype P.weylGroup] (x : M) :
    ∑ w : P.weylGroup, w • x = 0 :=
  P.eq_zero_iff_forall_coroot'_eq_zero.mpr
    (mem_corootKer.mp (P.sum_weylGroup_smul_mem_corootKer x))

end CommRing

section LinearOrderedField

variable {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  [AddCommGroup M] [Module 𝕜 M] [AddCommGroup N] [Module 𝕜 N]
  (P : RootPairing ι 𝕜 M N) [P.IsRootSystem] [Finite P.weylGroup]

/-- **The barycentre of a Weyl orbit is `0`.** For a root system with a finite Weyl group over a
linearly ordered field, `0` lies in the convex hull of the Weyl orbit `W x` of every weight `x`:
it is the average of the Weyl translates of `x`. -/
theorem zero_mem_convexHull_orbit_weylGroup (x : M) :
    (0 : M) ∈ convexHull 𝕜 (MulAction.orbit P.weylGroup x) := by
  let := Fintype.ofFinite P.weylGroup
  have hmem := (convex_convexHull 𝕜 (MulAction.orbit P.weylGroup x)).sum_mem
    (t := Finset.univ) (w := fun _ ↦ (Fintype.card P.weylGroup : 𝕜)⁻¹) (z := fun w ↦ w • x)
    (fun _ _ ↦ by positivity)
    (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)])
    fun w _ ↦ subset_convexHull 𝕜 _ (MulAction.mem_orbit x w)
  rwa [← Finset.smul_sum, P.sum_weylGroup_smul_eq_zero, smul_zero] at hmem

end LinearOrderedField

end RootPairing
