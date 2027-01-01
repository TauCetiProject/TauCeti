/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Brauer.CentralSimple.Basic
public import TauCeti.NumberTheory.ClassFieldTheory.Brauer.CentralSimple.Period
public import TauCeti.NumberTheory.ClassFieldTheory.Global.Brauer.PlaceInvariant
public import TauCeti.NumberTheory.NumberField.Global.Places.Weight.Reduction
import TauCeti.Data.DFinsupp.Basic
import TauCeti.NumberTheory.ClassFieldTheory.Global.Brauer.Exactness
import TauCeti.NumberTheory.ClassFieldTheory.Global.Brauer.Index

/-!
# The Brauer class of a global weight

A global weight of a number field `F` is a family of rational slopes at the places of `F` with sum
zero, half-integral at the real places and integral at the complex places. Its residues modulo the
integers are the local invariants of exactly one class in `Br F`. This gives a homomorphism from the
global weights to `Br F`. Its kernel consists of the integral weights. The order of the class of a
weight, and so the index of its division algebra, is the least common multiple of the denominators
of the slopes.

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

omit [NumberField F] in
/-- At an infinite place, the residue of a global weight is the invariant of a Brauer class of the
completion. -/
private theorem exists_infiniteInvMap_eq_weightResidue (l : globalWeight F) (w : InfinitePlace F) :
    ∃ y : Br w.Completion, infiniteInvMap w y = weightResidue F l (.inr w) := by
  obtain ⟨n, hn, he⟩ := ((mem_globalWeight F _).mp l.property).2 w
  have hr : weightResidue F l (.inr w) = ((n / 2 : ℚ) : AddCircle (1 : ℚ)) := by
    rw [weightResidue_apply, hn]
  rw [hr]
  rcases w.isReal_or_isComplex with hw | hw
  · rw [← Set.mem_range, range_infiniteInvMap_of_isReal w hw]
    -- The range is the kernel of multiplication by `2`; this is membership in it.
    change (2 : ℤ) • ((n / 2 : ℚ) : AddCircle (1 : ℚ)) = 0
    rw [← AddCircle.coe_zsmul, AddCircle.coe_eq_zero_iff]
    exact ⟨n, by rw [zsmul_one, zsmul_eq_mul]; push_cast; ring⟩
  · obtain ⟨m, rfl⟩ := he hw
    refine ⟨0, ?_⟩
    rw [map_zero, eq_comm, AddCircle.coe_eq_zero_iff]
    exact ⟨m, by rw [zsmul_one]; push_cast; ring⟩

/-- The residues of a global weight are the local invariants of a Brauer class. -/
private theorem exists_forall_invAt_eq_weightResidue (l : globalWeight F) :
    ∃ c : Br F, ∀ u, invAt F u c = weightResidue F l u := by
  classical
  let r := weightResidue F l
  have hfin : {v : HeightOneSpectrum (𝓞 F) | r (.inl v) ≠ 0}.Finite :=
    Set.Finite.preimage Sum.inl_injective.injOn
      (show (Function.support r).Finite from r.hasFiniteSupport)
  choose y hy using exists_infiniteInvMap_eq_weightResidue F l
  let z : (Π₀ v : HeightOneSpectrum (𝓞 F), Br (v.adicCompletion F)) ×
      ((w : InfinitePlace F) → Br w.Completion) :=
    (DFinsupp.ofSupportFinite (fun v ↦ (invMap (v.adicCompletion F)).symm (r (.inl v)))
      (hfin.subset fun v hv h ↦ hv (by rw [h, map_zero])), y)
  have hz₁ (v : HeightOneSpectrum (𝓞 F)) :
      z.fst v = (invMap (v.adicCompletion F)).symm (r (.inl v)) :=
    DFinsupp.ofSupportFinite_apply _ _ v
  -- The family `z` of local classes has invariant sum zero, so it is the family of a global class.
  have hz : z ∈ (sumLocalInv F).ker := by
    rw [AddMonoidHom.mem_ker, sumLocalInv_eq_sum F z (S := hfin.toFinset) fun v hv ↦ by
      rw [hz₁, not_not.mp fun h ↦ hv (hfin.mem_toFinset.mpr h), map_zero]]
    have hd : r.degree = 0 := degree_weightResidue F l
    rw [Finsupp.degree_apply, Finset.sum_subset
      (s₂ := hfin.toFinset.disjSum (Finset.univ : Finset (InfinitePlace F))) ?_ fun u _ hu ↦
        Finsupp.notMem_support_iff.mp hu, Finset.sum_disjSum] at hd
    · refine Eq.trans (congrArg₂ _ ?_ ?_) hd
      · exact Finset.sum_congr rfl fun v _ ↦ by rw [hz₁, AddEquiv.apply_symm_apply]
      · exact Finset.sum_congr rfl fun w _ ↦ hy w
    · rintro (v | w) hu
      · exact Finset.inl_mem_disjSum.mpr (hfin.mem_toFinset.mpr (Finsupp.mem_support_iff.mp hu))
      · exact Finset.inr_mem_disjSum.mpr (Finset.mem_univ w)
  rw [← range_brLocalization] at hz
  obtain ⟨c, hc⟩ := hz
  refine ⟨c, ?_⟩
  rintro (v | w)
  · rw [invAt_inl, finiteInvAt_apply, ← brLocalization_fst_apply, hc, hz₁,
      AddEquiv.apply_symm_apply]
  · rw [invAt_inr, infiniteInvAt_apply, ← brLocalization_snd_apply, hc, hy]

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
@[simp]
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
