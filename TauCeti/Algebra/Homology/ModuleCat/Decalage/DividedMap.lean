/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.Decalage.Basic

/-!
# Maps into principal décalage

Maps into the normalized décalage of a termwise regular complex correspond to
graded maps `u` satisfying `d u = f u d`. This gives a construction of divided
Frobenius maps without dividing arbitrary elements of the coefficient ring.
-/

public section

noncomputable section

open CategoryTheory

universe v u

namespace CochainComplex

variable {R : Type u} [CommRing R] {C D : CochainComplex (ModuleCat.{v} R) ℤ}
  {f : R} (hD : ∀ n, IsSMulRegular (D.X n) f)
  (u : ∀ n, C.X n →ₗ[R] D.X n)
  (hu : ∀ n x, f • u (n + 1) (C.d n (n + 1) x) = D.d n (n + 1) (u n x))

/-- Lift a graded map intertwining the differentials up to a factor of `f`. -/
def principalDecalageLift : C ⟶ D.principalDecalage f hD :=
  CochainComplex.ofHom (fun n ↦ ModuleCat.ofHom ((u n).codRestrict _ fun x ↦
    mem_decalageSubmodule_of_smul_eq (hu n x))) fun n ↦ by
      ext x
      apply hD (n + 1)
      beta_reduce
      rw [ModuleCat.comp_apply, ModuleCat.comp_apply, smul_principalDecalage_d]
      exact hu n x

@[simp]
lemma principalDecalageLift_f_apply (n : ℤ) (x : C.X n) :
    Subtype.val ((principalDecalageLift hD u hu).f n x) = u n x :=
  (rfl)

/-- Characterization of morphisms into principal décalage by the scaled chain equation. -/
def principalDecalageHomEquiv :
    (C ⟶ D.principalDecalage f hD) ≃
      { v : ∀ n, C.X n →ₗ[R] D.X n //
        ∀ n x, f • v (n + 1) (C.d n (n + 1) x) = D.d n (n + 1) (v n x) } where
  toFun φ := ⟨fun n ↦ (D.decalageSubmodule f n).subtype ∘ₗ (φ.f n).hom, by
    intro n x
    change f • Subtype.val (φ.f (n + 1) (C.d n (n + 1) x)) = _
    rw [← HomologicalComplex.Hom.comm_apply, smul_principalDecalage_d]
    rfl⟩
  invFun v := principalDecalageLift hD v.val v.property
  left_inv φ := by ext n x; rfl
  right_inv v := by ext n x; rfl

end CochainComplex
