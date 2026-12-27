/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Linear.Conj
public import TauCeti.RingTheory.MvPolynomial.OrderedEval

/-!
# Ordered polynomial evaluation in linear categories

Ordered evaluation at endomorphisms commutes with linear functors and conjugation by
isomorphisms.
-/

public section

namespace CategoryTheory.Functor

open TauCeti

variable {A B : Type*} [Category* A] [Category* B] [Preadditive A] [Preadditive B]

/-- Ordered evaluation at endomorphisms commutes with a linear functor followed by transport
along an isomorphism in the target category. -/
theorem asHom_orderedProdEval_conj (F : A ⥤ B) (k : Type*) [CommSemiring k]
    [CategoryTheory.Linear k A] [CategoryTheory.Linear k B] [F.Additive] [F.Linear k]
    {m : ℕ} {X : A} {Y : B} (i : F.obj X ≅ Y) (x : Fin m → End X) (x' : Fin m → End Y)
    (hx : ∀ r, (x' r).asHom = i.inv ≫ F.map (x r).asHom ≫ i.hom) (p : MvPolynomial (Fin m) k) :
    (orderedProdEval x' p).asHom = i.inv ≫ F.map (orderedProdEval x p).asHom ≫ i.hom := by
  let ψ : End X →ₐ[k] End Y := (i.conjAlgEquiv k).toAlgHom.comp (F.mapEndAlgHom k X)
  have hψ (y : End X) : (ψ y).asHom = i.inv ≫ F.map y.asHom ≫ i.hom := by
    simp only [ψ, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, Iso.conjAlgEquiv_apply,
      Iso.conj_apply_asHom, F.mapEndAlgHom_asHom]
  have : x' = ψ ∘ x := funext fun r ↦ End.ext ((hx r).trans (hψ (x r)).symm)
  rw [this, ← ψ.map_orderedProdEval, hψ]

end CategoryTheory.Functor
