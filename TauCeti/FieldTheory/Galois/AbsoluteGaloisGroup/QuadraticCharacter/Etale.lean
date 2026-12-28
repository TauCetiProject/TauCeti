/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.QuadraticCharacter.Basic
import TauCeti.Algebra.Algebra.Prod
import TauCeti.Algebra.Ring.Int.Units.MonoidHom
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.ConjugateSubgroups
import TauCeti.FieldTheory.Normal.Embeddings
import TauCeti.GroupTheory.GroupAction.Effective
import TauCeti.GroupTheory.SpecificGroups.Alternating.Basic
import TauCeti.LinearAlgebra.Dimension.IsQuadraticExtension

/-!
# Galois characters of quadratic étale algebras

The absolute Galois group acts on the two geometric points of a quadratic étale algebra.
The sign of this action gives a continuous character without choosing an embedding or
ordering the points. It is trivial on the split algebra and agrees with
`AlgHom.quadraticGaloisCharacter` for every embedding of a quadratic field.

The construction works for any finite-dimensional algebra. The field action supplies additive
inverses even when the algebra is given as a semiring. In degree two there are at most two
maps to the separable closure by `card_algHom_le_finrank`, so even without étaleness the sign
detects whether every such map is fixed. With fewer than two maps the character is trivial.
-/

public noncomputable section

namespace TauCeti

open Algebra.IsQuadraticExtension

section Algebra

variable (K : Type*) [Field K] (A : Type*) [Semiring A] [Algebra K A]

section Finite

variable [Module.Finite K A]

/-- The continuous sign character of the action on the points of a finite-dimensional
algebra over the separable closure. -/
def etaleGaloisCharacter : AbsoluteGaloisGroup K →ₜ* ℤˣ :=
  let := Fintype.ofFinite (A →ₐ[K] SeparableClosure K)
  let := Classical.decEq (A →ₐ[K] SeparableClosure K)
  let χ := Equiv.Perm.sign.comp
    (MulAction.toPermHom (AbsoluteGaloisGroup K) (A →ₐ[K] SeparableClosure K))
  ⟨χ, χ.continuous_of_isOpen_ker <| by
    rw [← MonoidHom.comap_ker]
    apply Subgroup.isOpen_mono (MonoidHom.ker_le_comap _ _)
    exact AlgHom.isOpen_ker_toPermHom⟩

/-- The character evaluates to the sign of the permutation given by postcomposition,
independently of the finite enumeration of the points. -/
theorem etaleGaloisCharacter_apply [Fintype (A →ₐ[K] SeparableClosure K)]
    [DecidableEq (A →ₐ[K] SeparableClosure K)] (σ : AbsoluteGaloisGroup K) :
    etaleGaloisCharacter K A σ =
      Equiv.Perm.sign (MulAction.toPermHom (AbsoluteGaloisGroup K)
        (A →ₐ[K] SeparableClosure K) σ) := by
  rw [etaleGaloisCharacter, ContinuousMonoidHom.coe_mk, MonoidHom.comp_apply]
  -- Both choices of decidable equality and of enumeration give the same sign homomorphism.
  exact DFunLike.congr_fun (congrArg₂ (@Equiv.Perm.sign _) (Subsingleton.elim _ _)
    (Subsingleton.elim _ _)) _

variable {K A}

/-- Isomorphic finite-dimensional algebras give the same character. -/
theorem _root_.AlgEquiv.etaleGaloisCharacter_eq {B : Type*} [Semiring B] [Algebra K B]
    [Module.Finite K B] (e : A ≃ₐ[K] B) :
    etaleGaloisCharacter K A = etaleGaloisCharacter K B := by
  classical
  let := Fintype.ofFinite (A →ₐ[K] SeparableClosure K)
  let := Fintype.ofFinite (B →ₐ[K] SeparableClosure K)
  ext σ : 1
  rw [etaleGaloisCharacter_apply, etaleGaloisCharacter_apply]
  refine Equiv.Perm.sign_eq_sign_of_equiv _ _ (e.arrowCongr AlgEquiv.refl) fun ι ↦ ?_
  ext x
  simp

end Finite

variable [Algebra.IsQuadraticExtension K A]

/-- In degree two the character and the permutation action on points have the same kernel. -/
theorem ker_etaleGaloisCharacter :
    (etaleGaloisCharacter K A).ker =
      (MulAction.toPermHom (AbsoluteGaloisGroup K) (A →ₐ[K] SeparableClosure K)).ker := by
  classical
  let := Fintype.ofFinite (A →ₐ[K] SeparableClosure K)
  ext σ
  rw [MonoidHom.mem_ker, ContinuousMonoidHom.coe_toMonoidHom, MonoidHom.coe_ofClass,
    etaleGaloisCharacter_apply, MonoidHom.mem_ker]
  let := Algebra.semiringToRing K (A := A)
  exact Equiv.Perm.sign_eq_one_iff_of_card_le_two
    ((card_algHom_le_finrank K A _).trans_eq (finrank_eq_two K A))

/-- In degree two the character is positive exactly when the automorphism fixes every point. -/
@[simp]
theorem etaleGaloisCharacter_eq_one_iff (σ : AbsoluteGaloisGroup K) :
    etaleGaloisCharacter K A σ = 1 ↔
      ∀ (ι : A →ₐ[K] SeparableClosure K) (x : A), σ (ι x) = ι x := by
  rw [← MonoidHom.coe_ofClass (etaleGaloisCharacter K A), ← ContinuousMonoidHom.coe_toMonoidHom,
    ← MonoidHom.mem_ker, ker_etaleGaloisCharacter, MulAction.mem_ker_toPermHom_iff]
  simp only [AlgEquiv.smul_algHom_eq_self_iff]

/-- In degree two the character is negative exactly when the automorphism moves some point. -/
@[simp]
theorem etaleGaloisCharacter_eq_neg_one_iff (σ : AbsoluteGaloisGroup K) :
    etaleGaloisCharacter K A σ = -1 ↔
      ∃ (ι : A →ₐ[K] SeparableClosure K) (x : A), σ (ι x) ≠ ι x := by
  simp only [← Int.units_ne_iff_eq_neg, ne_eq, etaleGaloisCharacter_eq_one_iff, not_forall]

/-- The split quadratic algebra has trivial character. -/
@[simp]
theorem etaleGaloisCharacter_prod_self : etaleGaloisCharacter K (K × K) = 1 := by
  ext σ : 1
  rw [one_apply, etaleGaloisCharacter_eq_one_iff]
  intro ι x
  rcases ι.eq_ofId_comp_fst_or_snd with rfl | rfl <;> simp

end Algebra

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [Algebra.IsQuadraticExtension K L]
  (ι : L →ₐ[K] SeparableClosure K)

/-- For a quadratic field the kernel fixes the image of any one embedding pointwise. -/
theorem _root_.AlgHom.ker_etaleGaloisCharacter :
    (etaleGaloisCharacter K L).ker = (galoisSubgroup K L ι).toSubgroup := by
  have : Nonempty (L →ₐ[K] SeparableClosure K) := ⟨ι⟩
  rw [TauCeti.ker_etaleGaloisCharacter]
  apply ker_toPermHom_eq_of_forall_stabilizer_eq
  intro τ
  rw [galoisSubgroup_eq_of_finrank_eq_two K L ι τ (finrank_eq_two K L),
    galoisSubgroup_toSubgroup, FieldTheory.stabilizer_algHom_eq_fixingSubgroup]

/-- For a quadratic field every embedding gives the character of the algebra. -/
theorem _root_.AlgHom.etaleGaloisCharacter_eq :
    etaleGaloisCharacter K L = ι.quadraticGaloisCharacter := by
  apply ContinuousMonoidHom.toMonoidHom_injective
  apply MonoidHom.intUnits_eq_of_mker_eq
  rw [← MonoidHom.ker_toSubmonoid, ← MonoidHom.ker_toSubmonoid,
    ι.ker_etaleGaloisCharacter, ι.ker_quadraticGaloisCharacter]

end TauCeti
