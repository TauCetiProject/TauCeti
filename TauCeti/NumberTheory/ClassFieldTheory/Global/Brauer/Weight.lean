/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Brauer.CentralSimple.Period
public import TauCeti.NumberTheory.ClassFieldTheory.Global.Brauer.PlaceInvariant
public import TauCeti.NumberTheory.NumberField.Global.Places.Weight.Reduction
import TauCeti.Algebra.Module.Torsion.Basic
import TauCeti.NumberTheory.ClassFieldTheory.Global.Brauer.Exactness
import TauCeti.NumberTheory.ClassFieldTheory.Global.Brauer.Index

/-!
# The Brauer class of a global weight

A global weight of a number field `F` is a finitely supported family of rational slopes at the
places of `F` with sum zero, half-integral at the real places and integral at the complex places.
Its residues modulo the integers are the local invariants of exactly one class in `Br F`. This gives
a homomorphism from the global weights to `Br F`. Its kernel consists of the integral weights. The
order of the class of a weight, and so the index of its division algebra, is the least common
multiple of the denominators of the slopes.

## Main definitions

* `TauCeti.ClassFieldTheory.weightBrauerClass`: the homomorphism from the global weights to `Br F`.

## Main results

* `TauCeti.ClassFieldTheory.invAt_weightBrauerClass`: the local invariants are the residues of the
  slopes.
* `TauCeti.ClassFieldTheory.exact_integralWeight_weightBrauerClass`: the kernel is the group of
  integral weights of degree zero.
* `TauCeti.ClassFieldTheory.index_weightBrauerClass`: the index is the least common multiple of the
  denominators of the slopes.

## References

* R. Kottwitz, *B(G) for all local and global fields* (2014), (7.6), p. 32 and §10.6, pp. 47–48.
-/

public section

open IsDedekindDomain NumberField TauCeti.GlobalNumberFields

namespace TauCeti.ClassFieldTheory

variable (F : Type) [Field F] [NumberField F]

/-- The residues of a global weight are the local invariants of a Brauer class. -/
private theorem exists_forall_invAt_eq_weightResidue (l : globalWeight F) :
    ∃ c : Br F, ∀ u, invAt F u c = weightResidue F l u := by
  classical
  let r := weightResidue F l
  have hr (w : InfinitePlace F) : ∃ n : ℤ, r (.inr w) = ((n / 2 : ℚ) : AddCircle (1 : ℚ)) ∧
      (w.IsComplex → Even n) := by
    obtain ⟨n, hn, he⟩ := ((mem_globalWeight F _).mp l.property).2 w
    exact ⟨n, by rw [weightResidue_apply, hn], he⟩
  have hsum : ∑ v ∈ r.support.toLeft, r (.inl v) + ∑ w, r (.inr w) = 0 := by
    have hd : r.degree = 0 := degree_weightResidue F l
    rwa [Finsupp.degree_apply, Finset.sum_subset (s₂ := r.support.toLeft.disjSum Finset.univ)
      (by
        rintro (v | w) hu
        · simpa using hu
        · simp) fun u _ hu ↦ Finsupp.notMem_support_iff.mp hu,
      Finset.sum_disjSum] at hd
  obtain ⟨c, hc, hc'⟩ := exists_br_of_sum_eq_zero F r.support.toLeft (fun v ↦ r (.inl v))
    (fun v hv ↦ by simpa using hv) (fun w ↦ r (.inr w))
    (fun w _ ↦ by
      obtain ⟨n, hn, -⟩ := hr w
      rw [AddSubgroup.mem_torsionBy_two_iff, hn, ← AddCircle.coe_add, add_halves,
        AddCircle.coe_eq_zero_iff]
      exact ⟨n, zsmul_one n⟩)
    (fun w hw ↦ by
      obtain ⟨n, hn, he⟩ := hr w
      obtain ⟨m, rfl⟩ := he hw
      rw [hn, AddCircle.coe_eq_zero_iff]
      exact ⟨m, by rw [zsmul_one]; push_cast; ring⟩) hsum
  refine ⟨c, ?_⟩
  rintro (v | w)
  · rw [invAt_inl, hc]
  · rw [invAt_inr, hc']

/-- **The Brauer class of a global weight.** Its local invariants are the residues of the weight
(`TauCeti.ClassFieldTheory.invAt_weightBrauerClass`). -/
noncomputable def weightBrauerClass : globalWeight F →+ Br F :=
  AddMonoidHom.mk' (fun l ↦ (exists_forall_invAt_eq_weightResidue F l).choose) fun l m ↦
    br_ext_of_forall_invAt F fun u ↦ by
      refine ((exists_forall_invAt_eq_weightResidue F (l + m)).choose_spec u).trans ?_
      rw [map_add (weightResidue F), add_apply, map_add (invAt F u),
        (exists_forall_invAt_eq_weightResidue F l).choose_spec,
        (exists_forall_invAt_eq_weightResidue F m).choose_spec]

/-- The local invariants of the Brauer class of a global weight are the residues of its slopes. -/
-- `simp↓`, so that it applies before `invAt_inl` and `invAt_inr` at a given place.
@[simp↓]
theorem invAt_weightBrauerClass (l : globalWeight F) (u : Place F) :
    invAt F u (weightBrauerClass F l) = (l.val u : AddCircle (1 : ℚ)) :=
  ((exists_forall_invAt_eq_weightResidue F l).choose_spec u).trans (weightResidue_apply F l u)

/-- The Brauer class of a global weight is trivial exactly when its residues are zero. -/
theorem weightBrauerClass_eq_zero_iff {l : globalWeight F} :
    weightBrauerClass F l = 0 ↔ weightResidue F l = 0 := by
  constructor <;> intro h
  · ext u
    rw [weightResidue_apply, ← invAt_weightBrauerClass, h, map_zero, zero_apply]
  · refine br_ext_of_forall_invAt F fun u ↦ ?_
    rw [invAt_weightBrauerClass, ← weightResidue_apply, h, map_zero, zero_apply]

/-- **The kernel of the map from the global weights to the Brauer group** is the group of integral
weights of degree zero. -/
theorem exact_integralWeight_weightBrauerClass :
    Function.Exact (integralWeight F) (weightBrauerClass F) := fun l ↦
  (weightBrauerClass_eq_zero_iff F).trans (exact_integralWeight_weightResidue F l)

/-- The order of the Brauer class of a global weight is the least common multiple of the
denominators of its slopes. -/
theorem addOrderOf_weightBrauerClass (l : globalWeight F) :
    addOrderOf (weightBrauerClass F l) = l.val.support.lcm fun u ↦ (l.val u).den := by
  rw [← addOrderOf_weightResidue, addOrderOf_eq_addOrderOf_iff]
  intro n
  rw [← map_nsmul, ← map_nsmul, weightBrauerClass_eq_zero_iff]

/-- **The index of the Brauer class of a global weight** is the least common multiple of the
denominators of its slopes. -/
theorem index_weightBrauerClass (l : globalWeight F) :
    ((brauerGroupEquivBr F).symm (weightBrauerClass F l)).toMul.index =
      l.val.support.lcm fun u ↦ (l.val u).den := by
  rw [← BrauerGroup.orderOf_eq_index, ← addOrderOf_ofMul_eq_orderOf, ofMul_toMul,
    AddEquiv.addOrderOf_eq, addOrderOf_weightBrauerClass]

end TauCeti.ClassFieldTheory
