/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.GradedModuleCat.RestrictedDual.Transpose

/-!
# Contravariant adjunction for the two restricted duals

For mutually inverse graded anti-homomorphisms, transposition is a natural bijection
on morphisms. This identifies the two restricted dual functors as adjoints.

Adapted from the unpublished `RestrictedDualAdjunction.lean` by The Tau Ceti contributors
(Git tree `573d8309e28d3a0ca0d0391df45a313c71f59df3`).
-/

public noncomputable section

namespace AlgHom

open TauCeti TauCeti.GradedModuleCat CategoryTheory
universe u v
variable {k : Type u} {A B : Type*} [CommRing k] [Ring A] [Ring B] [Algebra k A] [Algebra k B]
    {𝒜 : ℤ → Submodule k A} {ℬ : ℤ → Submodule k B}
    (e : B →ₐ[k] Aᵐᵒᵖ) (he : ∀ i (b : B), b ∈ ℬ i → (e b).unop ∈ 𝒜 i)
    (hℬ : ⨆ i, ℬ i = ⊤)
    (d : A →ₐ[k] Bᵐᵒᵖ) (hd : ∀ i (a : A), a ∈ 𝒜 i → (d a).unop ∈ ℬ i)
    (h𝒜 : ⨆ i, 𝒜 i = ⊤)
    (hA : ∀ a, (e (d a).unop).unop = a) (hB : ∀ b, (d (e b).unop).unop = b)

/-- Transposing a degree-preserving pairing twice recovers it on all vectors. -/
def restrictedDualHomEquiv (M : GradedModuleCat.{max u v} 𝒜) (N : (GradedModuleCat.{max u v} ℬ)ᵒᵖ) :
    (Opposite.op (restrictedDual e he hℬ M) ⟶ N) ≃
      (M ⟶ restrictedDual d hd h𝒜 N.unop) where
  toFun g := restrictedTranspose e he hℬ d hd h𝒜 hA g.unop
  invFun g := (restrictedTranspose d hd h𝒜 e he hℬ hB g).op
  left_inv g := Quiver.Hom.unop_inj <|
    restrictedTranspose_restrictedTranspose e he hℬ d hd h𝒜 hA hB g.unop
  right_inv g := restrictedTranspose_restrictedTranspose d hd h𝒜 e he hℬ hB hA g

/-- The forward map is transposition against the original variables. -/
@[simp↓] theorem restrictedDualHomEquiv_apply (M : GradedModuleCat.{max u v} 𝒜)
    (N : (GradedModuleCat.{max u v} ℬ)ᵒᵖ) (f : Opposite.op (restrictedDual e he hℬ M) ⟶ N) :
    restrictedDualHomEquiv e he hℬ d hd h𝒜 hA hB M N f =
      restrictedTranspose e he hℬ d hd h𝒜 hA f.unop := (rfl)

/-- The inverse map is transposition against the other coefficient action. -/
@[simp↓] theorem restrictedDualHomEquiv_symm_apply (M : GradedModuleCat.{max u v} 𝒜)
    (N : (GradedModuleCat.{max u v} ℬ)ᵒᵖ) (f : M ⟶ restrictedDual d hd h𝒜 N.unop) :
    (restrictedDualHomEquiv e he hℬ d hd h𝒜 hA hB M N).symm f =
      (restrictedTranspose d hd h𝒜 e he hℬ hB f).op := (rfl)

/-- The two restricted dual functors are adjoint across the opposite module category. -/
def restrictedDualAdjunction :
    (restrictedDualFunctor.{u, max u v} e he hℬ).rightOp ⊣
      restrictedDualFunctor.{u, max u v} d hd h𝒜 := Adjunction.mkOfHomEquiv {
  homEquiv := restrictedDualHomEquiv e he hℬ d hd h𝒜 hA hB
  homEquiv_naturality_left_symm := fun f g ↦ Quiver.Hom.unop_inj <|
    restrictedTranspose_comp d hd h𝒜 e he hℬ hB f g
  homEquiv_naturality_right := fun f g ↦ restrictedTranspose_comp e he hℬ d hd h𝒜 hA g.unop f.unop }

/-- The adjunction acts by the transposition equivalence on hom sets. -/
@[simp] theorem restrictedDualAdjunction_homEquiv (M : GradedModuleCat.{max u v} 𝒜)
    (N : (GradedModuleCat.{max u v} ℬ)ᵒᵖ) :
    (restrictedDualAdjunction e he hℬ d hd h𝒜 hA hB).homEquiv M N =
      restrictedDualHomEquiv e he hℬ d hd h𝒜 hA hB M N := by
  rw [restrictedDualAdjunction, Adjunction.mkOfHomEquiv_homEquiv]

-- Compute applications before rewriting the bundled equivalence. Its source and target
-- involve functor projections that the simplifier need not identify with the duals.
/-- The adjunction transposes an opposite morphism into a pairing on the original module. -/
@[simp↓] theorem restrictedDualAdjunction_homEquiv_apply (M : GradedModuleCat.{max u v} 𝒜)
    (N : (GradedModuleCat.{max u v} ℬ)ᵒᵖ) (f : (restrictedDualFunctor e he hℬ).rightOp.obj M ⟶ N) :
    (restrictedDualAdjunction e he hℬ d hd h𝒜 hA hB).homEquiv M N f =
      restrictedTranspose e he hℬ d hd h𝒜 hA f.unop := by
  rw [restrictedDualAdjunction_homEquiv, restrictedDualHomEquiv_apply]

/-- The inverse adjunction map transposes in the other variable. -/
@[simp↓] theorem restrictedDualAdjunction_homEquiv_symm_apply (M : GradedModuleCat.{max u v} 𝒜)
    (N : (GradedModuleCat.{max u v} ℬ)ᵒᵖ) (g : M ⟶ (restrictedDualFunctor d hd h𝒜).obj N) :
    ((restrictedDualAdjunction e he hℬ d hd h𝒜 hA hB).homEquiv M N).symm g =
      (restrictedTranspose d hd h𝒜 e he hℬ hB g).op := by
  rw [restrictedDualAdjunction_homEquiv, restrictedDualHomEquiv_symm_apply]

end AlgHom
