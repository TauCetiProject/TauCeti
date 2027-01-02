/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.LongestElement
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Levi.Basic
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Vector
import TauCeti.GroupTheory.Coxeter.LongestElement
import TauCeti.LinearAlgebra.RootSystem.InvariantForm.Basic
import TauCeti.LinearAlgebra.RootSystem.Weyl.Group

/-!
# The Weyl vector of a standard parabolic subgroup

Let `b` be a base of a finite reduced crystallographic root system and let `J` be a set of simple
roots, with standard parabolic subgroup `P_J`, Levi Weyl group
`W_J = (weylCoxeterSystem P b).parabolic J` and unipotent-radical roots `TauCeti.unipotentRoots`
(see `TauCeti.LinearAlgebra.RootSystem.Weyl.Levi.Basic`). This file studies the
**parabolic Weyl vector** `2ρ_J^u = ∑_{α ∈ Φ_u} α` (`TauCeti.twoParabolicWeylVector`), the sum of
the roots of the unipotent radical.
The main points are:

* `W_J` permutes the roots of the unipotent radical, hence fixes `2ρ_J^u`
  (`TauCeti.smul_twoParabolicWeylVector`).
* The coroots of `M_J` pair to `0` with `2ρ_J^u`
  (`TauCeti.coroot'_twoParabolicWeylVector`), so the reflections in the roots of `M_J` fix it
  (`TauCeti.reflection_twoParabolicWeylVector`). For the dual root pairing this says that the
  cocharacter `2ρ^∨ - 2ρ_J^∨` is central in the Levi subgroup.
* If `J ⊆ J'`, then `2ρ_J^u` is the sum of `2ρ_{J'}^u` and of the unipotent-radical roots of `P_J`
  which are roots of `M_{J'}` (`TauCeti.twoParabolicWeylVector_add_sum_leviRoots`). In particular
  `2ρ = 2ρ_J^u + 2ρ_J`, where `2ρ_J` is the sum of the positive roots of `M_J`
  (`TauCeti.twoParabolicWeylVector_add_sum_posRoots_leviRoots`).
* The longest element `w₀,J` of `W_J` inverts exactly the positive roots of `M_J`, so it moves the
  Weyl vector to `w₀,J ρ = 2ρ_J^u - ρ`
  (`TauCeti.smul_weylVector_eq_twoParabolicWeylVector_sub`).
* For a minimal representative `w` of its coset `W_J w`, the positive roots that `w` carries into
  the unipotent radical sum to `w⁻¹ 2ρ_J^u + ∑_{α > 0, w α < 0} α`
  (`TauCeti.inv_smul_twoParabolicWeylVector_add_sum_inversionsFinset`), with no invertibility of
  `2`. When `2` is invertible this sum is `w⁻¹ w₀,J ρ + ρ`
  (`TauCeti.inv_mul_smul_weylVector_add_weylVector`). In higher Hida theory it is the trace factor
  of the Hecke operators on the stratum of `w`.

The identity `w₀,J ρ = 2ρ_J^u - ρ` is what makes the weight shift `κ ↦ -w₀,J κ - 2ρ_J^u` of
coherent Serre duality on a flag variety, or on a Shimura variety with Hodge parabolic `P_J`, an
involution compatible with the `ρ`-shifted Weyl action: `(-w₀,J κ - 2ρ_J^u) + ρ = -w₀,J (κ + ρ)`.

## Main definitions

* `TauCeti.twoParabolicWeylVector`: the sum `2ρ_J^u` of the roots of the unipotent radical.

## References

* J. E. Humphreys, *Reflection Groups and Coxeter Groups*, CUP (1990), Section 1.10.
* G. Boxer and V. Pilloni, *Higher Coleman theory*, §1.1 and §5.11.
* G. Boxer and V. Pilloni, *Higher Hida theory for Siegel modular forms*, §4.3.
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
  rw [mem_unipotentRootsFinset, unipotentRoots_univ]
  exact notMem_empty i

open scoped Classical in
variable {J} in
/-- **Transitivity of the parabolic Weyl vector.** For `J ⊆ J'`, the parabolic Weyl vector of `J` is
that of `J'` plus the sum of the roots of the Levi subgroup of `J'` in the unipotent radical of the
parabolic subgroup of `J`. -/
theorem twoParabolicWeylVector_add_sum_leviRoots {J' : Set b.support} (h : J ⊆ J') :
    twoParabolicWeylVector P b J' +
        ∑ i ∈ (unipotentRootsFinset P b J).filter (· ∈ leviRoots P b J'), P.root i =
      twoParabolicWeylVector P b J := by
  rw [twoParabolicWeylVector_def, twoParabolicWeylVector_def, add_comm,
    ← Finset.sum_filter_add_sum_filter_not (unipotentRootsFinset P b J) (· ∈ leviRoots P b J')]
  congr 1
  refine Finset.sum_congr (Finset.ext fun i ↦ ?_) fun _ _ ↦ rfl
  simp only [Finset.mem_filter, mem_unipotentRootsFinset, mem_unipotentRoots]
  exact ⟨fun hi ↦ ⟨⟨hi.1, fun hJ ↦ hi.2 (leviRoots_mono b h hJ)⟩, hi.2⟩, fun hi ↦ ⟨hi.1.1, hi.2⟩⟩

open scoped Classical in
/-- The sum of all positive roots is the parabolic Weyl vector plus the sum of the positive roots
of the Levi subgroup: `2ρ = 2ρ_J^u + 2ρ_J`. -/
theorem twoParabolicWeylVector_add_sum_posRoots_leviRoots :
    twoParabolicWeylVector P b J +
        ∑ i ∈ (posRootsFinset P b).filter (· ∈ leviRoots P b J), P.root i =
      twoWeylVector P b := by
  rw [← twoParabolicWeylVector_empty,
    ← twoParabolicWeylVector_add_sum_leviRoots P b (empty_subset J)]
  congr 2
  ext i
  simp [P.ne_zero]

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

variable {J} in
/-- **The coroots of the Levi subgroup vanish on the parabolic Weyl vector.** For a simple root of
`J`, apply this to `TauCeti.coe_mem_leviRoots`.

Not `@[simp]`, for the same reason as `TauCeti.coroot'_twoWeylVector`. The `simp`-usable form is
`TauCeti.reflection_twoParabolicWeylVector` below. -/
theorem coroot'_twoParabolicWeylVector {i : ι} (hi : i ∈ leviRoots P b J) :
    P.coroot' i (twoParabolicWeylVector P b J) = 0 := by
  have := Fintype.ofFinite ι
  -- For an invariant form, a coroot vanishes on `x` exactly when its root is orthogonal to `x`,
  -- and the roots of the Levi subgroup are linear combinations of the simple roots of `J`.
  let B := P.toInvariantForm
  have hker : Submodule.span R (P.root '' (Subtype.val '' J)) ≤
      LinearMap.ker (B.form (twoParabolicWeylVector P b J)) := by
    rw [Submodule.span_le]
    rintro _ ⟨_, ⟨j, hj, rfl⟩, rfl⟩
    have hfix := ofIdx_smul_eq_self_iff.mp <| weylCoxeterSystem_simple P b j ▸
      smul_twoParabolicWeylVector P b J ((weylCoxeterSystem P b).simple_mem_parabolic hj)
    simpa [hfix] using B.two_mul_apply_root (twoParabolicWeylVector P b J) j
  simpa [LinearMap.mem_ker.mp (hker (mem_leviRoots.mp hi)), B.ne_zero i] using
    B.two_mul_apply_root (twoParabolicWeylVector P b J) i

variable {J} in
/-- **The reflections in the roots of the Levi subgroup fix the parabolic Weyl vector.** -/
@[simp]
theorem reflection_twoParabolicWeylVector {i : ι} (hi : i ∈ leviRoots P b J) :
    P.reflection i (twoParabolicWeylVector P b J) = twoParabolicWeylVector P b J :=
  P.reflection_apply_eq_self_iff.mpr (coroot'_twoParabolicWeylVector P b hi)

open scoped Classical in
variable {P b J} in
/-- **The positive roots carried into the unipotent radical by a minimal coset representative.**
If `w` is the minimal representative of its coset `W_J w`, the positive roots `α` with `w α` in the
unipotent radical sum to `w⁻¹ 2ρ_J^u + ∑_{α > 0, w α < 0} α`. The roots of the unipotent radical
that `w⁻¹` makes negative are the inversions of `w⁻¹`, and `w⁻¹` carries them to the negatives of
the inversions of `w`; it sends the others onto the positive roots `α` with `w α` in the unipotent
radical. The hypothesis on `w` is needed: for `J` the simple root `α` of `A₁` and `w` its
reflection, the left side is `α` and the right side `0`. -/
theorem inv_smul_twoParabolicWeylVector_add_sum_inversionsFinset {w : P.weylGroup}
    (hw : (weylCoxeterSystem P b).IsMinimalCosetRep J w⁻¹) :
    w⁻¹ • twoParabolicWeylVector P b J + ∑ i ∈ inversionsFinset P b w, P.root i =
      ∑ i ∈ (posRootsFinset P b).filter (fun i ↦ P.weylGroupToPerm w i ∈ unipotentRoots P b J),
        P.root i := by
  let := P.indexNeg
  have hsub : inversionsFinset P b w⁻¹ ⊆ unipotentRootsFinset P b J := fun i hi ↦
    mem_unipotentRootsFinset.mpr
      (inversions_subset_unipotentRoots hw ((mem_inversionsFinset P b w⁻¹ i).mp hi))
  have hkeep : ∑ i ∈ unipotentRootsFinset P b J \ inversionsFinset P b w⁻¹,
      P.root (P.weylGroupToPerm w⁻¹ i) = ∑ i ∈ (posRootsFinset P b).filter
        (fun i ↦ P.weylGroupToPerm w i ∈ unipotentRoots P b J), P.root i := by
    refine Finset.sum_equiv (P.weylGroupToPerm w⁻¹) (fun i ↦ ?_) fun _ _ ↦ rfl
    have h : P.weylGroupToPerm w (P.weylGroupToPerm w⁻¹ i) = i := by
      rw [map_inv, Equiv.Perm.coe_inv, Equiv.apply_symm_apply]
    simp only [Finset.mem_sdiff, Finset.mem_filter, mem_unipotentRootsFinset, mem_unipotentRoots,
      mem_inversionsFinset, mem_inversions, mem_posRootsFinset, mem_posRoots, h]
    tauto
  have hflip := sum_inversionsFinset_comp_neg_weylGroupToPerm P b w⁻¹ P.root
  simp only [root_neg_index, Finset.sum_neg_distrib, inv_inv] at hflip
  rw [twoParabolicWeylVector_def, Finset.smul_sum]
  simp_rw [weylGroup_apply_root]
  rw [← Finset.sum_sdiff hsub, hkeep, ← hflip]
  abel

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

open scoped Classical in
include hw₀ hmax in
/-- **`w⁻¹ w₀,J ρ + ρ` for a minimal coset representative.** If `w` is the minimal representative
of its coset `W_J w`, then `w⁻¹ w₀,J ρ + ρ` is the sum of the positive roots that `w` carries into
the unipotent radical; for `w = 1` it is `2ρ_J^u`. Since `w₀,J ρ = 2ρ_J^u - ρ` and
`ρ - w⁻¹ ρ = ∑_{α > 0, w α < 0} α`, this is
`TauCeti.inv_smul_twoParabolicWeylVector_add_sum_inversionsFinset`. -/
theorem inv_mul_smul_weylVector_add_weylVector [Invertible (2 : R)] {w : P.weylGroup}
    (hw : (weylCoxeterSystem P b).IsMinimalCosetRep J w⁻¹) :
    (w⁻¹ * w₀) • weylVector P b + weylVector P b =
      ∑ i ∈ (posRootsFinset P b).filter (fun i ↦ P.weylGroupToPerm w i ∈ unipotentRoots P b J),
        P.root i := by
  have hρ := smul_weylVector_sub_weylVector P b w⁻¹
  rw [inv_inv] at hρ
  rw [← inv_smul_twoParabolicWeylVector_add_sum_inversionsFinset hw, mul_smul,
    smul_weylVector_eq_twoParabolicWeylVector_sub hw₀ hmax, smul_sub, sub_add, hρ,
    sub_neg_eq_add]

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
