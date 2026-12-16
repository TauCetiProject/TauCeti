/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Torsion
public import TauCeti.NumberTheory.Padics.LocalGlobalLattice
import TauCeti.Algebra.Group.Primary.Basic
import TauCeti.Algebra.Group.Primary.Card
import TauCeti.NumberTheory.Padics.PadicInt.Basic

/-!
# Relative indices of localized lattices

For a full integer lattice `L` and a finitely generated `ℤ`-submodule `M` of the same
rational vector space, the map
`x ↦ 1 ⊗ x` identifies the `p`-primary component of `M / (L ∩ M)` with the quotient
of `Mₚ` by `Lₚ ∩ Mₚ` inside the completed space. In particular the local relative
index is exactly the `p`-part of the global one. Taking `M` to be a dual lattice
then detects self-duality at each prime.
-/

public section

open scoped TensorProduct

namespace Submodule

variable {V : Type*} [AddCommGroup V] [Module ℚ V]
variable (L M : Submodule ℤ V) (p : ℕ) [Fact p.Prime]

/-- The map on relative quotients induced by the rational vectors in the completion. -/
noncomputable def padicLocalizationQuotientMap :
    (M ⧸ (L.submoduleOf M).toAddSubgroup) →+
      (M.padicLocalization p ⧸
        ((L.padicLocalization p).submoduleOf (M.padicLocalization p)).toAddSubgroup) :=
  QuotientAddGroup.map _ _
    (((TensorProduct.mk ℚ ℚ_[p] V 1).toAddMonoidHom.comp M.subtype.toAddMonoidHom).codRestrict
      (M.padicLocalization p).toAddSubgroup (fun x ↦ one_tmul_mem_padicLocalization x.property))
    (fun _ hx ↦ one_tmul_mem_padicLocalization (N := L) hx)

/-- The class of a rational vector maps to the class of its image in the completion. -/
@[simp]
theorem padicLocalizationQuotientMap_mk (x : M) :
    L.padicLocalizationQuotientMap M p (QuotientAddGroup.mk x) =
      QuotientAddGroup.mk (⟨(1 : ℚ_[p]) ⊗ₜ[ℚ] (x : V),
        one_tmul_mem_padicLocalization x.property⟩ : M.padicLocalization p) :=
  QuotientAddGroup.map_mk _ _ _ _ _

variable [L.IsFullLattice ℚ]

/-- A vector whose `p`-power multiple belongs to the lattice is integral globally
if it is integral at `p`. -/
theorem mem_of_one_tmul_mem_padicLocalization_of_pow_smul_mem {x : V} {k : ℕ}
    (hx : (1 : ℚ_[p]) ⊗ₜ[ℚ] x ∈ L.padicLocalization p) (hk : p ^ k • x ∈ L) :
    x ∈ L := by
  refine (mem_iff_forall_one_tmul_mem_padicLocalization x).mpr fun q ↦ ?_
  by_cases h : (q : ℕ) = p
  · subst p
    exact hx
  have hu : IsUnit (p : ℤ_[q]) :=
    PadicInt.isUnit_natCast_iff.mpr (mt (Nat.prime_dvd_prime_iff_eq q.prop Fact.out).mp h)
  have hq := one_tmul_mem_padicLocalization (p := q) hk
  rw [TensorProduct.tmul_smul, ← Nat.cast_smul_eq_nsmul ℤ_[q], Nat.cast_pow] at hq
  exact (smul_mem_iff_of_isUnit _ (hu.pow k)).mp hq

/-- Localization is injective on the `p`-primary component of the relative quotient. -/
theorem padicLocalizationQuotientMap_comp_primaryComponent_injective :
    Function.Injective ((L.padicLocalizationQuotientMap M p).comp
      (AddCommGroup.primaryComponent _ p).subtype) := by
  refine (injective_iff_map_eq_zero _).mpr ?_
  rintro ⟨u, hu⟩
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective u
  obtain ⟨k, hk⟩ := AddCommGroup.mem_primaryComponent.mp hu
  intro hx
  suffices (x : V) ∈ L by simpa using this
  apply L.mem_of_one_tmul_mem_padicLocalization_of_pow_smul_mem p (k := k)
  · simpa using hx
  · simpa [← QuotientAddGroup.mk_nsmul] using hk

variable [M.IsLattice ℚ]

-- The sum is full even when M has smaller rank. Its localization contains Mₚ.
local instance : (L ⊔ M).IsFullLattice ℚ :=
  IsFullLattice.of_le ℚ le_sup_left

local instance : L.toAddSubgroup.IsFiniteRelIndex M.toAddSubgroup where
  relIndex_ne_zero := by
    rw [← AddSubgroup.relIndex_sup_left, ← sup_toAddSubgroup]
    exact IsFullLattice.relIndex_ne_zero

-- Use the relative index for finiteness both when lifting primary classes and when counting them.
local instance : Finite (M ⧸ (L.submoduleOf M).toAddSubgroup) :=
  Nat.finite_of_card_ne_zero ((L.natCard_quotient_submoduleOf M).trans_ne
    AddSubgroup.relIndex_ne_zero)

/-- Every local quotient class lifts to a global `p`-primary class. -/
theorem padicLocalizationQuotientMap_comp_primaryComponent_surjective :
    Function.Surjective ((L.padicLocalizationQuotientMap M p).comp
      (AddCommGroup.primaryComponent _ p).subtype) := by
  -- Approximate a local representative to a precision that kills the quotient.
  obtain ⟨k, hk⟩ := IsFullLattice.exists_forall_pow_smul_mem p (L.padicLocalization p)
    ((IsLattice.fg ℚ_[p] ((L ⊔ M).padicLocalization p)).of_le
      (padicLocalization_mono le_sup_right))
  intro u
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective u
  obtain ⟨x, hx, t, ht, hy⟩ := exists_eq_one_tmul_add_pow_smul y.property k
  let z : M ⧸ (L.submoduleOf M).toAddSubgroup := QuotientAddGroup.mk (⟨x, hx⟩ : M)
  have hz : L.padicLocalizationQuotientMap M p z = QuotientAddGroup.mk y := by
    symm
    simp [z, QuotientAddGroup.eq_iff_sub_mem, hy, hk t ht]
  obtain ⟨z', hz', heq⟩ := TauCeti.exists_mem_primaryComponent_apply_eq (p := p)
    (L.padicLocalizationQuotientMap M p) (isOfFinAddOrder_of_finite z) (by
      rw [hz]
      refine ⟨k, ?_⟩
      simpa [← QuotientAddGroup.mk_nsmul, ← Nat.cast_smul_eq_nsmul ℤ_[p]]
        using hk y y.property)
  exact ⟨⟨z', hz'⟩, heq.trans hz⟩

/-- Restricting the map to the `p`-primary component gives an isomorphism onto the
entire local quotient. Neither lattice has to contain the other. -/
noncomputable def primaryComponentEquivPadicLocalizationQuotient :
    AddCommGroup.primaryComponent (M ⧸ (L.submoduleOf M).toAddSubgroup) p ≃+
      (M.padicLocalization p ⧸
        ((L.padicLocalization p).submoduleOf (M.padicLocalization p)).toAddSubgroup) :=
  AddEquiv.ofBijective _ ⟨L.padicLocalizationQuotientMap_comp_primaryComponent_injective M p,
    L.padicLocalizationQuotientMap_comp_primaryComponent_surjective M p⟩

/-- The equivalence on the primary component is induced by localization. -/
@[simp]
theorem primaryComponentEquivPadicLocalizationQuotient_apply
    (x : AddCommGroup.primaryComponent (M ⧸ (L.submoduleOf M).toAddSubgroup) p) :
    L.primaryComponentEquivPadicLocalizationQuotient M p x =
      L.padicLocalizationQuotientMap M p x.val :=
  AddEquiv.ofBijective_apply _ _ _

/-- The relative index in the completion is the `p`-part of the relative index over `ℤ`. -/
theorem relIndex_padicLocalization :
    (L.padicLocalization p).toAddSubgroup.relIndex (M.padicLocalization p).toAddSubgroup =
      p ^ (L.toAddSubgroup.relIndex M.toAddSubgroup).factorization p := by
  rw [← natCard_quotient_submoduleOf,
    ← Nat.card_congr (L.primaryComponentEquivPadicLocalizationQuotient M p).toEquiv,
    TauCeti.AddCommGroup.natCard_primaryComponent _ (Fact.out : p.Prime),
    natCard_quotient_submoduleOf]

/-- Local containment is equivalent to the relative index being prime to `p`. -/
theorem padicLocalization_le_iff_not_dvd_relIndex :
    M.padicLocalization p ≤ L.padicLocalization p ↔
      ¬p ∣ L.toAddSubgroup.relIndex M.toAddSubgroup := by
  rw [← toAddSubgroup_le, ← AddSubgroup.relIndex_eq_one, relIndex_padicLocalization]
  have hp : p.Prime := Fact.out
  simp [hp.ne_one, hp, AddSubgroup.relIndex_ne_zero]

end Submodule
