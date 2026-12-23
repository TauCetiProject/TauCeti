/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GroupAction.PeripheralSurjection.Surface
public import TauCeti.GroupTheory.SpecificGroups.Affine.CommutatorProduct
public import TauCeti.GroupTheory.SpecificGroups.Cyclic.GeneratingTuples
import Mathlib.RingTheory.IntegralDomain
import TauCeti.GroupTheory.GroupAction.Free
import TauCeti.GroupTheory.SpecificGroups.Affine.Permutation
import TauCeti.SetTheory.Cardinal.Finite

/-!
# Counting affine monodromy classes over a fixed multiplier tuple

For a once-punctured surface of genus `g`, the multipliers of an affine monodromy over a
finite field give a cyclic quotient unramified at the puncture. For fields of order greater
than two the possible multipliers in paired free generators are exactly the generating
tuples of the multiplicative group.

Over a finite field of order `q > 2`, `FreeGroupBasis.natCard_fiber_affineMultipliers`
counts `q^(2g-2)` conjugacy classes of peripheral surjections over each such tuple.
The distinction between marked surjections and classes accounts for the factor `q(q-1)`:
each class has one marked representative for each affine change of coordinates. We use
`TauCeti.AffineGroup.card_generating_lifts` to prove the marked count
`FreeGroupBasis.natCard_fiber_affineMultipliers_mk` and
`TauCeti.PeripheralSurjection.isCancelSMul` for freeness of the marking action.

Summing gives `FreeGroupBasis.natCard_orbitRel_quotient_peripheralSurjection_affineGroup`.
For example, in genus two and order three there are `J₄(2) = 15` multiplier tuples, each with
`54` marked lifts and `9` conjugacy classes, hence `810` marked lifts and `135` classes in total.

## References

* B. Lawrence and A. Venkatesh, *Diophantine problems and p-adic period mappings*,
  Lemma 2.11 and §5, equation (5.5) and the proof of Theorem 5.4.
-/

public section

open TauCeti MulAction ArithmeticFunction

namespace FreeGroupBasis

variable {Γ : Type*} [Group Γ] {g : ℕ} (b : FreeGroupBasis (Fin g ⊕ Fin g) Γ)

section CommRing

variable (F : Type*) [CommRing F]

/-- The multiplier tuple of a peripheral affine surjection, independent of the marking. -/
def affineMultipliers :
    orbitRel.Quotient (AffineGroup F)ᵐᵒᵖ
      (PeripheralSurjection b.surfacePeripheralSet (AffineGroup F)) →
        {u : Fin g → Fˣ × Fˣ // pairedSubgroup u = ⊤} :=
  Quotient.lift (fun φ ↦
    let x := b.peripheralSurjectionEquiv (AffineGroup F) φ
    ⟨AffineGroup.linearParts x.val, by
      rw [← AffineGroup.map_pairedSubgroup_rightHom, x.property.2]
      exact Subgroup.map_top_of_surjective _ SemidirectProduct.rightHom_surjective⟩) (by
        intro φ ψ h
        obtain ⟨a, rfl⟩ := mem_orbit_iff.mp h
        apply Subtype.ext
        funext i
        simp only [AffineGroup.linearParts_apply, peripheralSurjectionEquiv_apply,
          PeripheralSurjection.hom_op_smul_apply]
        simpa only [inv_inv] using Prod.ext
          (AffineGroup.mul_mul_inv_right a.unop⁻¹ (ψ.hom (b (.inl i))))
          (AffineGroup.mul_mul_inv_right a.unop⁻¹ (ψ.hom (b (.inr i)))))

variable {F}

/-- Evaluation on a representative takes the linear parts of its basis images. -/
@[simp]
theorem affineMultipliers_mk_val (φ : PeripheralSurjection b.surfacePeripheralSet (AffineGroup F)) :
    (b.affineMultipliers F ⟦φ⟧).val =
      AffineGroup.linearParts (b.peripheralSurjectionEquiv (AffineGroup F) φ).val := (rfl)

end CommRing

variable (F : Type*) [Field F] [Nontrivial Fˣ]

/-- Every generating tuple of multipliers occurs, even in genus one. -/
theorem affineMultipliers_surjective : Function.Surjective (b.affineMultipliers F) := by
  intro u
  obtain ⟨x, hx, he⟩ := (Set.ext_iff.mp AffineGroup.image_linearParts_generating u.val).mpr
    ⟨ne_one_of_pairedSubgroup_eq_top u.property, u.property⟩
  refine ⟨⟦(b.peripheralSurjectionEquiv (AffineGroup F)).symm ⟨x, hx⟩⟧, ?_⟩
  rw [Subtype.ext_iff, affineMultipliers_mk_val, Equiv.apply_symm_apply]
  exact he

variable {F} [Finite F]

/-- Over a field of order `q > 2`, each generating multiplier tuple lifts to exactly
`q^(2g-1) (q-1)` marked peripheral surjections. -/
theorem natCard_fiber_affineMultipliers_mk (u : {u : Fin g → Fˣ × Fˣ // pairedSubgroup u = ⊤}) :
    Nat.card {φ : PeripheralSurjection b.surfacePeripheralSet (AffineGroup F) //
      b.affineMultipliers F ⟦φ⟧ = u} = Nat.card F ^ (2 * g - 1) * (Nat.card F - 1) := by
  have hu := ne_one_of_pairedSubgroup_eq_top u.property
  let _ := Fintype.ofFinite F
  rw [Nat.card_eq_fintype_card (α := F), ← AffineGroup.card_generating_lifts hu u.property]
  apply Nat.card_congr
  refine ((b.peripheralSurjectionEquiv (AffineGroup F)).subtypeEquiv
    (q := fun x ↦ AffineGroup.linearParts x.val = u.val) fun φ ↦ ?_).trans ?_
  · rw [Subtype.ext_iff, affineMultipliers_mk_val]
  · exact (Equiv.subtypeSubtypeEquivSubtypeInter
      (fun x ↦ commutatorProduct g x ≠ 1 ∧ pairedSubgroup x = ⊤)
      (fun x ↦ AffineGroup.linearParts x = u.val)).trans
      (Equiv.subtypeEquivRight fun _ ↦ and_comm)

/-- **Affine monodromy fibre count.** Forgetting the marking leaves `q^(2g-2)` classes
above each generating tuple of multipliers, where `q` is the order of the field. -/
theorem natCard_fiber_affineMultipliers (u : {u : Fin g → Fˣ × Fˣ // pairedSubgroup u = ⊤}) :
    Nat.card {c // b.affineMultipliers F c = u} = Nat.card F ^ (2 * g - 2) := by
  have hg : g ≠ 0 := by
    rintro rfl
    exact ne_one_of_pairedSubgroup_eq_top u.property (Subsingleton.elim _ _)
  have : IsCancelSMul (AffineGroup F)ᵐᵒᵖ
      (PeripheralSurjection b.surfacePeripheralSet (AffineGroup F)) :=
    PeripheralSurjection.isCancelSMul AffineGroup.center_eq_bot
  have hcard : 0 < Nat.card (AffineGroup F)ᵐᵒᵖ := by
    rw [Nat.card_congr MulOpposite.opEquiv.symm]
    exact Nat.card_pos
  -- Restrict the free action decomposition to the fibre before cancelling the group order.
  apply Nat.eq_of_mul_eq_mul_right hcard
  calc
    _ = Nat.card {φ : PeripheralSurjection b.surfacePeripheralSet (AffineGroup F) //
        b.affineMultipliers F ⟦φ⟧ = u} := by
      rw [← Nat.card_prod]
      apply Nat.card_congr
      refine Equiv.prodSubtypeFstEquivSubtypeProd.symm.trans
        ((selfEquivOrbitsQuotientProd IsCancelSMul.stabilizer_eq_bot).symm.subtypeEquiv ?_)
      rintro ⟨c, a⟩
      rw [selfEquivOrbitsQuotientProd_symm_apply, orbitRel.Quotient.quotient_smul_eq,
        Quotient.out_eq]
    _ = _ := by
      rw [natCard_fiber_affineMultipliers_mk, Nat.card_congr MulOpposite.opEquiv.symm,
        card_affineGroup, ← mul_assoc, ← pow_succ]
      congr 2
      omega

variable (F)

/-- Over a finite field of order `q > 2`, the total number of conjugacy classes of peripheral
affine surjections is `q^(2g-2) J_{2g}(q-1)`, where `J` denotes Jordan's totient. -/
theorem natCard_orbitRel_quotient_peripheralSurjection_affineGroup :
    (Nat.card (orbitRel.Quotient (AffineGroup F)ᵐᵒᵖ
      (PeripheralSurjection b.surfacePeripheralSet (AffineGroup F))) : ℤ) =
      (Nat.card F : ℤ) ^ (2 * g - 2) * jordanTotient (2 * g) (Nat.card F - 1) := by
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv (b.affineMultipliers F)),
    Nat.card_sigma_of_forall_card_eq (b.natCard_fiber_affineMultipliers (F := F)),
    Nat.cast_mul, Nat.cast_pow]
  congr 1
  have h := IsCyclic.natCard_closure_range_eq_top_eq_jordanTotient
    (G := Fˣ) (Fin g ⊕ Fin g)
  rw [Nat.card_sum, Nat.card_fin, ← two_mul, Nat.card_units] at h
  rw [← h]
  congr 1
  symm
  apply Nat.card_congr
  exact (Equiv.sumArrowEquivArrowProd _ Fˣ).subtypeEquiv fun u ↦ by
    rw [pairedSubgroup_sumArrowEquivArrowProd]

end FreeGroupBasis
