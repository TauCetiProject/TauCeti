/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Positive
import Mathlib.LinearAlgebra.RootSystem.Finite.Nondegenerate
import TauCeti.LinearAlgebra.RootSystem.Finite.CanonicalBilinear

/-!
# Coordinates of roots in the simple roots

Let `b` be a base of a root system `P` over an ordered commutative ring. This file records the
signs of the coordinates of a root in the basis `b.toWeightBasis` of simple roots, how these
coordinates change when a simple root is added, and that a nonzero element of the positive root
cone `Q⁺` pairs positively with some simple coroot.

## Main results

* `TauCeti.toWeightBasis_repr_root_nonneg`, `TauCeti.toWeightBasis_repr_root_nonpos`: the
  coordinates of a positive root are nonnegative, and those of a negative root are nonpositive.
* `TauCeti.toWeightBasis_repr_root_add`: if `αₖ = αₜ + αⱼ` with `αⱼ` simple, the coordinates of
  `αₖ` and `αₜ` differ by `1` at `j` and agree elsewhere.
* `RootPairing.exists_mem_support_zero_lt_coroot'_of_mem_posRootCone`: a nonzero element of `Q⁺`
  pairs positively with some simple coroot.
-/

public section

namespace TauCeti

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] {P : RootPairing ι R M N} [P.IsRootSystem] {b : P.Base}

/-- If `αₖ = αₜ + αⱼ` with `αⱼ` simple, the coordinates of `αₖ` and of `αₜ` in the simple roots
differ by `1` at `j` and agree elsewhere. -/
theorem toWeightBasis_repr_root_add [DecidableEq ι] {t j k : ι} (hj : j ∈ b.support)
    (hk : P.root k = P.root t + P.root j) (m : b.support) :
    b.toWeightBasis.repr (P.root k) m =
      b.toWeightBasis.repr (P.root t) m + if (m : ι) = j then 1 else 0 := by
  rw [hk, map_add, Finsupp.add_apply, ← b.toWeightBasis_apply ⟨j, hj⟩, Module.Basis.repr_self,
    Finsupp.single_apply]
  exact congrArg _ (if_congr ⟨fun h ↦ congrArg Subtype.val h.symm, fun h ↦ Subtype.ext h.symm⟩
    rfl rfl)

variable [LinearOrder R] [IsStrictOrderedRing R]

/-- The coordinates of a positive root in the simple roots are nonnegative. -/
theorem toWeightBasis_repr_root_nonneg {t : ι} (ht : b.IsPos t) (j : b.support) :
    0 ≤ b.toWeightBasis.repr (P.root t) j :=
  toWeightBasis_repr_nonneg_of_mem_posRootCone (root_mem_posRootCone_of_mem_posRoots P b
    ((mem_posRoots P b t).mpr ht)) j

/-- The coordinates of a negative root in the simple roots are nonpositive. -/
theorem toWeightBasis_repr_root_nonpos {t : ι} (ht : ¬ b.IsPos t) (j : b.support) :
    b.toWeightBasis.repr (P.root t) j ≤ 0 := by
  have h := toWeightBasis_repr_nonneg_of_mem_posRootCone (neg_root_mem_posRootCone_iff.mpr ht) j
  rwa [map_neg, Finsupp.neg_apply, neg_nonneg] at h

end TauCeti

namespace RootPairing

variable {ι R M N : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] [AddCommGroup M]
  [Module R M] [AddCommGroup N] [Module R N] {P : RootPairing ι R M N} [Finite ι]

/-- A nonzero natural combination of the simple roots pairs positively with some simple coroot. -/
theorem exists_mem_support_zero_lt_coroot'_of_mem_posRootCone {b : P.Base} {x : M}
    (hx : x ∈ TauCeti.posRootCone P b) (h0 : x ≠ 0) : ∃ j ∈ b.support, 0 < P.coroot' j x := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  by_contra! hle
  obtain ⟨f, hf⟩ := (TauCeti.mem_posRootCone P b).mp hx
  have hpos : 0 < P.RootForm x x := P.rootForm_pos_of_ne_zero
    (hf ▸ Submodule.sum_mem _ fun k _ ↦ Submodule.smul_of_tower_mem _ _
      (Submodule.subset_span ⟨k, rfl⟩)) h0
  -- Each `(αₖ, x)` has the sign of `⟨x, αₖ∨⟩`, so `(x, x) = ∑ₖ fₖ (αₖ, x) ≤ 0`.
  refine hpos.not_ge ?_
  rw [congrArg (fun y ↦ P.RootForm y x) hf, map_sum, LinearMap.sum_apply]
  refine Finset.sum_nonpos fun k hk ↦ ?_
  rw [map_nsmul, LinearMap.smul_apply]
  refine nsmul_nonpos ?_ _
  have hlen : 0 < P.RootForm (P.root k) (P.root k) :=
    P.rootForm_pos_of_ne_zero (Submodule.subset_span ⟨k, rfl⟩) (P.ne_zero k)
  nlinarith [hle k hk, P.rootForm_root_self_mul_coroot' k x]

end RootPairing
