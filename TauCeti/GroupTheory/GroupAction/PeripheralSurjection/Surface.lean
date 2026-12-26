/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Commutator.Product
public import TauCeti.GroupTheory.FreeGroup.Basis
public import TauCeti.GroupTheory.GroupAction.PeripheralSurjection.Basic
import TauCeti.Algebra.Group.Conj

/-!
# Peripheral surjections in a surface basis

In a free basis of the fundamental group of a once-punctured oriented surface, paired so
that the peripheral loop is the ordered commutator product, ramified monodromies are
exactly generating tuples with nonidentity commutator product. The equivalence
`FreeGroupBasis.peripheralSurjectionEquiv` uses the full conjugacy class of that word,
so choosing a path to the puncture does not enter the count.

See B. Lawrence and A. Venkatesh, *Diophantine problems and p-adic period mappings*,
§5, proof of Theorem 5.4, and §7.3, Lemma 7.4.
-/

public section

open TauCeti

namespace FreeGroupBasis

variable {Γ G : Type*} [Group Γ] [Group G] {g : ℕ} (b : FreeGroupBasis (Fin g ⊕ Fin g) Γ)

/-- The conjugacy class of the ordered product of commutators of corresponding basis elements.
The convention is `[a,b] = aba⁻¹b⁻¹`. -/
def surfacePeripheralSet : Set Γ :=
  (ConjClasses.mk (commutatorProduct g fun i ↦ (b (.inl i), b (.inr i)))).carrier

/-- Membership in the peripheral set is conjugacy to the surface word. -/
theorem mem_surfacePeripheralSet_iff {γ : Γ} :
    γ ∈ b.surfacePeripheralSet ↔
      IsConj γ (commutatorProduct g fun i ↦ (b (.inl i), b (.inr i))) := by
  rw [surfacePeripheralSet, ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj]

/-- The peripheral condition on a homomorphism is a single test on its basis values. -/
theorem forall_surfacePeripheralSet_map_ne_one_iff (f : Γ →* G) :
    (∀ γ ∈ b.surfacePeripheralSet, f γ ≠ 1) ↔
      commutatorProduct g (fun i ↦ (f (b (.inl i)), f (b (.inr i)))) ≠ 1 := by
  rw [surfacePeripheralSet, f.forall_mem_conjClasses_mk_map_ne_one_iff, map_commutatorProduct]

/-- Evaluating on the pairs of a free basis identifies peripheral surjections with generating
families of pairs having nontrivial commutator product. -/
def peripheralSurjectionEquiv (G : Type*) [Group G] :
    PeripheralSurjection b.surfacePeripheralSet G ≃
      {x : Fin g → G × G // commutatorProduct g x ≠ 1 ∧ pairedSubgroup x = ⊤} := by
  let e : PeripheralSurjection b.surfacePeripheralSet G ≃
      {f : Γ →* G // (∀ γ ∈ b.surfacePeripheralSet, f γ ≠ 1) ∧ Function.Surjective f} :=
    { toFun := fun φ ↦ ⟨φ.hom, φ.map_ne_one, φ.surjective⟩
      invFun := fun f ↦ ⟨f.val, f.property.2, f.property.1⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  refine e.trans ((b.lift.symm.trans (Equiv.sumArrowEquivArrowProd _ G)).subtypeEquiv fun f ↦ ?_)
  -- `lift_symm_apply` spells out `b i` as `b.repr.symm (FreeGroup.of i)`.
  have hf : b.lift.symm f = f ∘ b := funext (b.lift_symm_apply f)
  rw [Equiv.trans_apply, hf, pairedSubgroup_sumArrowEquivArrowProd]
  apply and_congr
  · simpa only [funext (Equiv.sumArrowEquivArrowProd_apply (f ∘ b)), Function.comp_apply] using
      b.forall_surfacePeripheralSet_map_ne_one_iff f
  · exact b.surjective_iff_closure_range_eq_top f

/-- The two entries at index `i` are the images of the corresponding generators. -/
@[simp]
theorem peripheralSurjectionEquiv_apply (φ : PeripheralSurjection b.surfacePeripheralSet G)
    (i : Fin g) : (b.peripheralSurjectionEquiv G φ).val i =
      (φ.hom (b (.inl i)), φ.hom (b (.inr i))) := by
  simp only [peripheralSurjectionEquiv, Equiv.trans_apply, Equiv.subtypeEquiv_apply,
    Equiv.sumArrowEquivArrowProd_apply, Equiv.coe_fn_mk, lift_symm_apply,
    ← b.repr_apply_coe, MulEquiv.symm_apply_apply]

/-- Changing the marking conjugates every basis image by the inverse of the marking element. -/
@[simp]
theorem peripheralSurjectionEquiv_op_smul_val (a : Gᵐᵒᵖ)
    (φ : PeripheralSurjection b.surfacePeripheralSet G) :
    (b.peripheralSurjectionEquiv G (a • φ)).val =
      ConjAct.toConjAct a.unop⁻¹ • (b.peripheralSurjectionEquiv G φ).val := by
  funext i
  simp only [Pi.smul_apply, peripheralSurjectionEquiv_apply, Prod.smul_mk,
    ConjAct.toConjAct_inv_smul, PeripheralSurjection.hom_op_smul_apply]

variable (x : {x : Fin g → G × G // commutatorProduct g x ≠ 1 ∧ pairedSubgroup x = ⊤})

/-- The first generator of a pair maps to its prescribed first entry. -/
@[simp]
theorem peripheralSurjectionEquiv_symm_apply_inl (i : Fin g) :
    ((b.peripheralSurjectionEquiv G).symm x).hom (b (.inl i)) = (x.val i).1 := by
  have h := b.peripheralSurjectionEquiv_apply ((b.peripheralSurjectionEquiv G).symm x) i
  rw [Equiv.apply_symm_apply] at h
  exact congrArg Prod.fst h.symm

/-- The second generator of a pair maps to its prescribed second entry. -/
@[simp]
theorem peripheralSurjectionEquiv_symm_apply_inr (i : Fin g) :
    ((b.peripheralSurjectionEquiv G).symm x).hom (b (.inr i)) = (x.val i).2 := by
  have h := b.peripheralSurjectionEquiv_apply ((b.peripheralSurjectionEquiv G).symm x) i
  rw [Equiv.apply_symm_apply] at h
  exact congrArg Prod.snd h.symm

end FreeGroupBasis
