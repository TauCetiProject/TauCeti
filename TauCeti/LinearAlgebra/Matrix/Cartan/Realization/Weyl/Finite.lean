/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Cartan.Realization.Weyl.RealCoroot
import TauCeti.LinearAlgebra.LinearIndependent.Extend
import TauCeti.GroupTheory.Coxeter.Length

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

/-- A finite Weyl group has finitely many real roots, even without a finiteness assumption
on the index set. -/
theorem finite_realRoots_of_finite_weylGroup {B : Matrix I I K} (R : CartanRealization B H)
    (hB : ∀ i, B i i = 2) [Finite (R.weylGroup hB)] : (R.realRoots hB).Finite := by
  have : Finite I := Finite.of_injective _ (R.weylSimple_injective hB)
  refine (Set.finite_range fun p : R.weylGroup hB × I ↦ p.1 • R.root p.2).subset ?_
  intro β hβ
  obtain ⟨w, i, rfl⟩ := mem_realRoots_iff.mp hβ
  exact ⟨(w, i), rfl⟩

variable {A : Matrix I I ℤ} (R : CartanRealization (A.map (Int.cast : ℤ → K)) H)
  (hdiag : ∀ i, A i i = 2) (hoff : ∀ i j, i ≠ j → A i j ≤ 0)
  (hzero : ∀ i j, A i j = 0 ↔ A j i = 0)

local notation "W" => R.weylGroup (diag_map_intCast hdiag)
local notation "Φ" => R.realRoots (diag_map_intCast hdiag)
local notation "ν" => R.realCoroot (diag_map_intCast hdiag)

include hoff hzero

/-- The Weyl group is finite exactly when the positive real roots form a finite set. -/
theorem finite_weylGroup_iff_finite_pos_realRoots [CharZero K] :
    Finite W ↔ {β | β ∈ Φ ∧ β ∈ R.posRootCone}.Finite := by
  classical
  refine ⟨fun _ ↦ (R.finite_realRoots_of_finite_weylGroup _).subset fun _ h ↦ h.1, fun h ↦ ?_⟩
  have : Finite I := (Set.finite_range_iff R.root_linearIndependent.injective).mp <|
    h.subset <| Set.range_subset_iff.mpr fun i ↦
      ⟨R.root_mem_realRoots _ i, R.root_mem_posRootCone i⟩
  let cs := R.weylCoxeterSystem hdiag hoff hzero
  apply Finite.of_finite_univ
  refine (cs.finite_setOf_length_le {β | β ∈ Φ ∧ β ∈ R.posRootCone}.ncard).subset fun w _ ↦ ?_
  rw [Set.mem_ofPred_eq, weylCoxeterSystem_length, ← R.ncard_inversionSet hdiag hoff hzero]
  exact Set.ncard_le_ncard (fun β hβ ↦
    ⟨(mem_inversionSet_iff.mp hβ).1, (mem_inversionSet_iff.mp hβ).2.1⟩) h

variable [LinearOrder K] [IsStrictOrderedRing K]

/-- A strictly dominant weight pairs strictly positively with every positive real coroot. -/
theorem apply_realCoroot_pos {μ : Dual K H} (hμ : ∀ i, 0 < μ (R.coroot i))
    {β : Dual K H} (hβ : β ∈ Φ) (hp : β ∈ R.posRootCone) : 0 < μ (ν β) := by
  classical
  have hd := R.isDominant_iff.mpr fun i ↦ (hμ i).le
  refine (R.apply_realCoroot_nonneg hdiag hoff hzero hd hp).lt_of_ne fun he ↦ ?_
  have hs : R.realReflection hβ ∈ MulAction.stabilizer W μ :=
    MulAction.mem_stabilizer_iff.mpr ((R.realReflection_smul_eq_self_iff hβ μ).mpr he.symm)
  have hempty : {i | μ (R.coroot i) = 0} = ∅ := Set.eq_empty_of_forall_notMem fun i ↦ (hμ i).ne'
  rw [← R.parabolic_eq_stabilizer hdiag hoff hzero hd, hempty,
    CoxeterSystem.parabolic_empty, Subgroup.mem_bot] at hs
  exact R.neg_notMem_posRootCone_of_mem_realRoots _ hβ hp
    (by rw [← R.realReflection_smul_self hβ, hs, one_smul]; exact hp)

/-- The negative of a strictly dominant weight belongs to the Tits cone exactly when the
Weyl group is finite. -/
theorem neg_mem_titsCone_iff_finite_weylGroup {μ : Dual K H} (hμ : ∀ i, 0 < μ (R.coroot i)) :
    -μ ∈ R.titsCone (diag_map_intCast hdiag) ↔ Finite W := by
  rw [R.mem_titsCone_iff_finite hdiag hoff hzero,
    R.finite_weylGroup_iff_finite_pos_realRoots hdiag hoff hzero]
  exact ⟨fun h ↦ h.subset fun β ⟨hβ, hp⟩ ↦ ⟨hβ, hp, by
    rw [LinearMap.neg_apply, neg_lt_zero]
    exact R.apply_realCoroot_pos hdiag hoff hzero hμ hβ hp⟩,
    fun h ↦ h.subset fun _ hβ ↦ ⟨hβ.1, hβ.2.1⟩⟩

/-- The Tits cone fills the whole weight space exactly when the Weyl group is finite. -/
theorem titsCone_eq_univ_iff_finite_weylGroup :
    R.titsCone (diag_map_intCast hdiag) = Set.univ ↔ Finite W := by
  constructor
  · intro h
    obtain ⟨ρ, hρ⟩ := R.coroot_linearIndependent.exists_linearMap_forall_apply_eq fun _ ↦ (1 : K)
    have hp : ∀ i, 0 < ρ (R.coroot i) := fun i ↦ by rw [hρ]; exact zero_lt_one
    exact (R.neg_mem_titsCone_iff_finite_weylGroup hdiag hoff hzero hp).mp (by rw [h]; trivial)
  · intro h
    refine Set.eq_univ_of_forall fun μ ↦ (R.mem_titsCone_iff_finite hdiag hoff hzero).mpr ?_
    exact (R.finite_realRoots_of_finite_weylGroup _).subset fun _ hβ ↦ hβ.1

end TauCeti.CartanRealization
