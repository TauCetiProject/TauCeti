/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Places.Weight.Pullback

/-!
# Kottwitz pullback on families supported above a set of places

For a field extension `K/F`, `degreeZeroSupported K S` consists of the integral families
of degree zero supported above a set `S` of places of `F`. For a tower `F ⊆ K ⊆ L`
with `L` a number field, `degreeZeroPullback_mem_degreeZeroSupported_iff` says that
pullback preserves and reflects this support condition. For `S ⊆ T` the injective
homomorphism `degreeZeroPullbackSupported` gives the transition on character groups.

## References

* R. Kottwitz, *B(G) for all local and global fields* (2014), §8.3, p. 37 and §10.3, p. 47.
-/

public section

namespace TauCeti.GlobalNumberFields.Place

variable {F : Type*} (K L : Type*) [Field F] [Field K] [Field L] [Algebra F K]

/-- Integral families of degree zero on `K` supported above the places in `S`. -/
noncomputable def degreeZeroSupported (S : Set (Place F)) :
    AddSubgroup (Finsupp.degree : (Place K →₀ ℤ) →+ ℤ).ker :=
  (Finsupp.supported ℤ ℤ (under F ⁻¹' S : Set (Place K))).toAddSubgroup.addSubgroupOf _

variable {S T : Set (Place F)}

/-- Membership means that every coefficient outside the places over `S` vanishes. -/
-- This expands membership into a quantified condition, so it is not a simp lemma.
theorem mem_degreeZeroSupported {x : (Finsupp.degree : (Place K →₀ ℤ) →+ ℤ).ker} :
    x ∈ degreeZeroSupported K S ↔ ∀ v, under F v ∉ S → x.val v = 0 := by
  simp only [degreeZeroSupported, AddSubgroup.mem_addSubgroupOf, Submodule.mem_toAddSubgroup,
    Finsupp.mem_supported', Set.mem_preimage]

variable [Algebra K L] [Algebra F L] [IsScalarTower F K L] [NumberField L]

/-- In a tower ending in a number field, pullback preserves and reflects support over `S`. -/
@[simp] theorem degreeZeroPullback_mem_degreeZeroSupported_iff
    (x : (Finsupp.degree : (Place K →₀ ℤ) →+ ℤ).ker) :
    degreeZeroPullback K L x ∈ degreeZeroSupported L S ↔ x ∈ degreeZeroSupported K S := by
  rw [mem_degreeZeroSupported, mem_degreeZeroSupported]
  constructor
  · intro h v hv
    have : CharZero K := (algebraMap K L).charZero
    have : NumberField K := NumberField.of_tower ℚ L K
    have hsum := mapDomain_localDegree K L v
    rw [Filter.TendstoCofinite.mapDomain_apply] at hsum
    obtain ⟨w, hw, hd⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (hsum.trans_ne Module.finrank_pos.ne')
    simp only [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff] at hw
    have he := h w (by rwa [← under_under F K w, hw])
    rw [degreeZeroPullback_apply, hw] at he
    exact (mul_eq_zero.mp he).resolve_left (Int.natCast_ne_zero.mpr hd)
  · intro h w hw
    rw [degreeZeroPullback_apply, h _ (by rwa [under_under]), mul_zero]

variable (h : S ⊆ T)

/-- In a tower ending in a number field, pull back integral families of degree zero
supported above `S` to families supported above a larger set `T`. -/
noncomputable def degreeZeroPullbackSupported :
    degreeZeroSupported K S →+ degreeZeroSupported L T :=
  AddMonoidHom.restrict
    (M' := (degreeZeroSupported K S).toAddSubmonoid)
    (N' := (degreeZeroSupported L T).toAddSubmonoid)
    (f := degreeZeroPullback K L) fun x hx ↦ by
      simp only [SetLike.mem_coe, AddSubgroup.mem_toAddSubmonoid,
        degreeZeroPullback_mem_degreeZeroSupported_iff] at hx ⊢
      rw [mem_degreeZeroSupported] at hx ⊢
      exact fun v hv ↦ hx v (mt (@h _) hv)

/-- Forgetting the support condition recovers pullback by local degrees. -/
@[simp] theorem degreeZeroPullbackSupported_apply (x : degreeZeroSupported K S) :
    (degreeZeroPullbackSupported K L h x).val = degreeZeroPullback K L x.val := (rfl)

/-- Pullback between the groups supported above nested sets of places is injective. -/
theorem degreeZeroPullbackSupported_injective :
    Function.Injective (degreeZeroPullbackSupported K L h) := by
  unfold degreeZeroPullbackSupported
  exact AddMonoidHom.restrict_injective _ (degreeZeroPullback_injective K L)

end TauCeti.GlobalNumberFields.Place
