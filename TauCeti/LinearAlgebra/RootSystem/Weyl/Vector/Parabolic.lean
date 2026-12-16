/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.LongestElement
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Levi
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Vector
import TauCeti.GroupTheory.Coxeter.LongestElement
import TauCeti.LinearAlgebra.RootSystem.Weyl.Group

/-!
# The Weyl vector of a standard parabolic subgroup

Let `b` be a base of a finite reduced crystallographic root system and let `J` be a set of simple
roots, with standard parabolic subgroup `P_J`, Levi Weyl group
`W_J = (weylCoxeterSystem P b).parabolic J` and unipotent-radical roots `TauCeti.unipotentRoots`
(see `TauCeti.LinearAlgebra.RootSystem.Weyl.Levi`). This file studies the
**parabolic Weyl vector** `2ρ_J^u = ∑_{α ∈ Φ_u} α` (`TauCeti.twoParabolicWeylVector`), the sum of
the roots of the unipotent radical.
The main points are:

* `W_J` permutes the roots of the unipotent radical, hence fixes `2ρ_J^u`
  (`TauCeti.smul_twoParabolicWeylVector`).
* The longest element `w₀,J` of `W_J` inverts exactly the positive roots of `M_J`, so it moves the
  Weyl vector to `w₀,J ρ = 2ρ_J^u - ρ`
  (`TauCeti.smul_weylVector_eq_twoParabolicWeylVector_sub`).

The last identity is what makes the weight shift `κ ↦ -w₀,J κ - 2ρ_J^u` of coherent Serre duality
on a flag variety, or on a Shimura variety with Hodge parabolic `P_J`, an involution compatible
with the `ρ`-shifted Weyl action: `(-w₀,J κ - 2ρ_J^u) + ρ = -w₀,J (κ + ρ)`.

## Main definitions

* `TauCeti.twoParabolicWeylVector`: the sum `2ρ_J^u` of the roots of the unipotent radical.

## References

* J. E. Humphreys, *Reflection Groups and Coxeter Groups*, CUP (1990), Section 1.10.
* G. Boxer and V. Pilloni, *Higher Coleman theory*, §1.1 and §5.11.
-/

public section

namespace TauCeti

open RootPairing Set

universe u v w x

variable {ι : Type u} {R : Type v} {M : Type w} {N : Type x}
  [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N)

section Weyl

variable [Finite ι] [CharZero R] (b : P.Base) (J : Set b.support)

/-- The roots of the unipotent radical, as a finset. -/
noncomputable def unipotentRootsFinset : Finset ι := (Set.toFinite (unipotentRoots P b J)).toFinset

variable {P b J} in
@[simp]
lemma mem_unipotentRootsFinset {i : ι} :
    i ∈ unipotentRootsFinset P b J ↔ i ∈ unipotentRoots P b J :=
  Set.Finite.mem_toFinset _

/-- **Twice the parabolic Weyl vector**: the sum `2ρ_J^u` of the roots of the unipotent radical of
the standard parabolic subgroup of `J`. For `J = ∅` it is `2ρ`
(`TauCeti.twoParabolicWeylVector_empty`), and for `J` all the simple roots it is `0`
(`TauCeti.twoParabolicWeylVector_univ`). -/
noncomputable def twoParabolicWeylVector : M := ∑ i ∈ unipotentRootsFinset P b J, P.root i

lemma twoParabolicWeylVector_def :
    twoParabolicWeylVector P b J = ∑ i ∈ unipotentRootsFinset P b J, P.root i :=
  (rfl)

/-- For the Borel subgroup, `J = ∅`, the parabolic Weyl vector is the Weyl vector: every positive
root is a root of the unipotent radical. -/
@[simp]
theorem twoParabolicWeylVector_empty : twoParabolicWeylVector P b ∅ = twoWeylVector P b := by
  rw [twoParabolicWeylVector_def, twoWeylVector_def]
  refine Finset.sum_congr (Finset.ext fun i ↦ ?_) fun _ _ ↦ rfl
  simp [P.ne_zero]

/-- For the whole group, `J` all the simple roots, the parabolic Weyl vector vanishes: every root
lies in the span of the simple roots. -/
@[simp]
theorem twoParabolicWeylVector_univ : twoParabolicWeylVector P b Set.univ = 0 := by
  rw [twoParabolicWeylVector_def]
  refine Finset.sum_eq_zero fun i hi ↦ absurd hi ?_
  rw [mem_unipotentRootsFinset, mem_unipotentRoots, not_and, not_not, mem_leviRoots,
    Set.image_univ, Subtype.range_coe]
  rcases b.root_mem_or_neg_mem i with h | h
  · exact fun _ ↦ Submodule.closure_le_toAddSubmonoid_span (R := R) h
  · exact fun _ ↦ neg_neg (P.root i) ▸
      neg_mem (Submodule.closure_le_toAddSubmonoid_span (R := R) h)

variable [IsDomain R] [P.IsCrystallographic] [P.IsReduced]

/-- **The Weyl group of the Levi subgroup fixes the parabolic Weyl vector.** -/
theorem smul_twoParabolicWeylVector {w : P.weylGroup}
    (hw : w ∈ (weylCoxeterSystem P b).parabolic J) :
    w • twoParabolicWeylVector P b J = twoParabolicWeylVector P b J := by
  rw [twoParabolicWeylVector_def, Finset.smul_sum]
  simp_rw [weylGroup_apply_root]
  exact Finset.sum_equiv (P.weylGroupToPerm w) (fun i ↦ by
    rw [mem_unipotentRootsFinset, mem_unipotentRootsFinset,
      weylGroupToPerm_mem_unipotentRoots_iff P b J hw]) fun _ _ ↦ rfl

/-! ### The longest element of the Levi Weyl group -/

variable {P b J} {w₀ : P.weylGroup} (hw₀ : w₀ ∈ (weylCoxeterSystem P b).parabolic J)
  (hmax : ∀ v ∈ (weylCoxeterSystem P b).parabolic J,
    (weylCoxeterSystem P b).length v ≤ (weylCoxeterSystem P b).length w₀)

include hw₀ hmax in
/-- **The longest element of the Levi Weyl group moves `2ρ` to `2 (2ρ_J^u) - 2ρ`.** -/
theorem smul_twoWeylVector_eq_two_smul_twoParabolicWeylVector_sub :
    w₀ • twoWeylVector P b = (2 : R) • twoParabolicWeylVector P b J - twoWeylVector P b := by
  classical
  have hsub : unipotentRootsFinset P b J ⊆ posRootsFinset P b := fun i hi ↦
    (mem_posRootsFinset P b i).mpr
      ((mem_posRoots P b i).mpr (mem_unipotentRoots.mp (mem_unipotentRootsFinset.mp hi)).1)
  have hinv : inversionsFinset P b w₀⁻¹ = posRootsFinset P b \ unipotentRootsFinset P b J := by
    ext i
    rw [(weylCoxeterSystem P b).inv_eq_of_forall_length_le hw₀ hmax, mem_inversionsFinset,
      inversions_eq_posRoots_inter_leviRoots hw₀ hmax]
    simp +contextual [mem_posRoots]
  have h := smul_twoWeylVector_sub_twoWeylVector P b w₀
  rw [hinv, Finset.sum_sdiff_eq_sub hsub, ← twoWeylVector_def, ← twoParabolicWeylVector_def]
    at h
  rw [← sub_add_cancel (w₀ • twoWeylVector P b) (twoWeylVector P b), h]
  module

include hw₀ hmax in
/-- **The longest element of the Levi Weyl group moves the Weyl vector to `2ρ_J^u - ρ`**:
`w₀,J ρ = 2ρ_J^u - ρ`. -/
theorem smul_weylVector_eq_twoParabolicWeylVector_sub [Invertible (2 : R)] :
    w₀ • weylVector P b = twoParabolicWeylVector P b J - weylVector P b := by
  rw [weylVector_def, smul_comm,
    smul_twoWeylVector_eq_two_smul_twoParabolicWeylVector_sub hw₀ hmax, smul_sub, smul_smul,
    invOf_mul_self, one_smul]

end Weyl

end TauCeti

namespace RootPairing

open TauCeti

universe u v w x

variable {ι : Type u} {R : Type v} {M : Type w} {N : Type x}
  [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N)

section LongestElement

variable [Finite ι] [CharZero R] [IsDomain R] [P.IsCrystallographic] [P.IsReduced]
  [Invertible (2 : R)] (b : P.Base)

/-- **The longest element negates the Weyl vector**: `w₀ ρ = -ρ`. This is
`TauCeti.smul_weylVector_eq_twoParabolicWeylVector_sub` for `J = Set.univ`, whose standard
parabolic is the whole group, so its unipotent radical has no roots and `2ρ_J^u = 0`. -/
@[simp]
theorem longestElement_smul_weylVector :
    longestElement P b • weylVector P b = -weylVector P b := by
  have h := smul_weylVector_eq_twoParabolicWeylVector_sub (J := Set.univ)
    (w₀ := longestElement P b)
    (by rw [CoxeterSystem.parabolic_univ]; exact Subgroup.mem_top _) fun v _ ↦ by
      simpa only [length_weylCoxeterSystem_eq] using
        ncard_inversions_le_ncard_inversions_longestElement P b v
  rwa [twoParabolicWeylVector_univ, zero_sub] at h

end LongestElement

end RootPairing
