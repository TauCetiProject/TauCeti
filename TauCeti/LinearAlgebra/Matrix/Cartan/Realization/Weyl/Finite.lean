/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Cartan.Realization.Weyl.RealCoroot
import TauCeti.LinearAlgebra.LinearIndependent.Extend

/-!
# When the Tits cone fills the weight space

For a generalized Cartan matrix, the Weyl group is finite exactly when there are only
finitely many positive real roots. Indeed, the latter condition bounds both the number
of generators and the lengths of all elements.

Over a linearly ordered field, the Tits cone is then the entire dual space. Conversely,
it suffices that the cone contain a single strictly antidominant weight. Such a weight
is negative on every positive real coroot, so the assertion follows from Kac's
description of the Tits cone (`CartanRealization.mem_titsCone_iff_finite`).

## References

* V. G. Kac, *Infinite-dimensional Lie algebras*, third edition, Proposition 3.12.
-/

public section

open Module

namespace TauCeti.CartanRealization

variable {I K H : Type*} [Field K] [AddCommGroup H] [Module K H]

variable [LinearOrder K] [IsStrictOrderedRing K]

/-- For a finite Weyl group, every weight has a dominant translate. -/
theorem titsCone_eq_univ_of_finite_weylGroup {B : Matrix I I K} (R : CartanRealization B H)
    (hB : ∀ i, B i i = 2) [Finite (R.weylGroup hB)] : R.titsCone hB = Set.univ := by
  obtain ⟨f, hf⟩ := R.root_linearIndependent.exists_linearMap_forall_apply_eq fun _ ↦ (1 : K)
  refine Set.eq_univ_of_forall fun μ ↦ ?_
  obtain ⟨w, hw⟩ := Finite.exists_max fun w : R.weylGroup hB ↦ f (w • μ)
  refine (R.mem_titsCone_iff _).mpr ⟨w, R.isDominant_iff.mpr fun i ↦ ?_⟩
  have hi := hw (R.weylSimple hB i * w)
  rwa [mul_smul, weylSimple_smul, map_sub, map_smul f _ (R.root i), hf, smul_eq_mul, mul_one,
    sub_le_self_iff] at hi

variable {A : Matrix I I ℤ} (R : CartanRealization (A.map (Int.cast : ℤ → K)) H)
  (hdiag : ∀ i, A i i = 2) (hoff : ∀ i j, i ≠ j → A i j ≤ 0)
  (hzero : ∀ i j, A i j = 0 ↔ A j i = 0)

local notation "W" => R.weylGroup (diag_map_intCast hdiag)

include hoff hzero

/-- The negative of a strictly dominant weight belongs to the Tits cone exactly when the
Weyl group is finite. -/
theorem neg_mem_titsCone_iff_finite_weylGroup {μ : Dual K H} (hμ : ∀ i, 0 < μ (R.coroot i)) :
    -μ ∈ R.titsCone (diag_map_intCast hdiag) ↔ Finite W := by
  constructor
  · rw [R.mem_titsCone_iff_finite hdiag hoff hzero,
      R.finite_weylGroup_iff_finite_pos_realRoots hdiag hoff hzero]
    exact fun h ↦ h.subset fun β ⟨hβ, hp⟩ ↦ ⟨hβ, hp, by
      rw [LinearMap.neg_apply, neg_lt_zero]
      exact R.apply_realCoroot_pos hdiag hoff hzero hμ hβ hp⟩
  · intro h
    rw [R.titsCone_eq_univ_of_finite_weylGroup _]
    trivial

/-- The Tits cone fills the whole weight space exactly when the Weyl group is finite. -/
theorem titsCone_eq_univ_iff_finite_weylGroup :
    R.titsCone (diag_map_intCast hdiag) = Set.univ ↔ Finite W := by
  constructor
  · intro h
    obtain ⟨ρ, hρ⟩ := R.coroot_linearIndependent.exists_linearMap_forall_apply_eq fun _ ↦ (1 : K)
    have hp : ∀ i, 0 < ρ (R.coroot i) := fun i ↦ by rw [hρ]; exact zero_lt_one
    exact (R.neg_mem_titsCone_iff_finite_weylGroup hdiag hoff hzero hp).mp (by rw [h]; trivial)
  · exact fun _ ↦ R.titsCone_eq_univ_of_finite_weylGroup _

end TauCeti.CartanRealization
