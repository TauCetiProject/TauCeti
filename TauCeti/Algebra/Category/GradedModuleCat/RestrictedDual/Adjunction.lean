/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.GradedModuleCat.RestrictedDual.Transpose
public import Mathlib.CategoryTheory.Adjunction.Basic

/-!
# Contravariant adjunction for the two restricted duals

For mutually inverse graded anti-homomorphisms, transposition is a natural bijection
on morphisms. This identifies the two restricted dual functors as adjoints.

Adapted from the unpublished `RestrictedDualAdjunction.lean` by The Tau Ceti contributors
(Git tree `573d8309e28d3a0ca0d0391df45a313c71f59df3`).
-/

public noncomputable section

namespace TauCeti.GradedModuleCat

open CategoryTheory MulOpposite
universe u v
variable {k : Type u} {A B : Type*} [CommRing k] [Ring A] [Ring B] [Algebra k A] [Algebra k B]
    {𝒜 : ℤ → Submodule k A} {ℬ : ℤ → Submodule k B}
    [DirectSum.Decomposition 𝒜] [DirectSum.Decomposition ℬ]
    (e : B →ₐ[k] Aᵐᵒᵖ) (he : ∀ i (b : B), b ∈ ℬ i → (e b).unop ∈ 𝒜 i)
    (d : A →ₐ[k] Bᵐᵒᵖ) (hd : ∀ i (a : A), a ∈ 𝒜 i → (d a).unop ∈ ℬ i)
    (hA : ∀ a, (e (d a).unop).unop = a) (hB : ∀ b, (d (e b).unop).unop = b)

/-- Transposing a degree-preserving pairing twice recovers it on all vectors. -/
def restrictedDualHomEquiv (M : GradedModuleCat.{max u v} 𝒜) (N : (GradedModuleCat.{max u v} ℬ)ᵒᵖ) :
    ((restrictedDualFunctor e he).rightOp.obj M ⟶ N) ≃
      (M ⟶ (restrictedDualFunctor d hd).obj N) where
  toFun g := restrictedTranspose e he d hd hA g.unop
  invFun g := (restrictedTranspose d hd e he hB g).op
  left_inv g := Quiver.Hom.unop_inj <| hom_ext <| LinearMap.ext fun x =>
    restrictedDualEval_injective e he _ (LinearMap.ext fun y =>
      (restrictedDualEval_transpose d hd e he hB _ x y).trans
        (restrictedDualEval_transpose e he d hd hA g.unop y x))
  right_inv g := hom_ext <| LinearMap.ext fun x =>
    restrictedDualEval_injective d hd _ (LinearMap.ext fun y =>
      (restrictedDualEval_transpose e he d hd hA _ x y).trans
        (restrictedDualEval_transpose d hd e he hB g y x))

/-- The two restricted dual functors are adjoint across the opposite module category. -/
def restrictedDualAdjunction :
    (restrictedDualFunctor.{u, max u v} e he).rightOp ⊣
      restrictedDualFunctor.{u, max u v} d hd := Adjunction.mkOfHomEquiv {
  homEquiv := restrictedDualHomEquiv e he d hd hA hB
  homEquiv_naturality_left_symm := fun {X' X Y} f g => by
    apply Quiver.Hom.unop_inj
    apply hom_ext
    apply LinearMap.ext
    intro y
    apply restrictedDualEval_injective e he X'
    apply LinearMap.ext
    intro x
    -- Unpack the hom equivalence so evaluation can use the transpose formula.
    change restrictedDualEval e he X' ((restrictedTranspose d hd e he hB (f ≫ g)).hom y) x =
      restrictedDualEval e he X' ((restrictedDualMap e he f).hom
        ((restrictedTranspose d hd e he hB g).hom y)) x
    rw [restrictedDualEval_transpose, restrictedDualEval_map]
    exact (restrictedDualEval_transpose d hd e he hB g y (f.hom x)).symm
  homEquiv_naturality_right := fun {X Y Y'} f g => by
    apply hom_ext
    apply LinearMap.ext
    intro x
    apply restrictedDualEval_injective d hd Y'.unop
    apply LinearMap.ext
    intro y
    -- Unpack the hom equivalence so evaluation can use the transpose formula.
    change restrictedDualEval d hd Y'.unop ((restrictedTranspose e he d hd hA
      (g.unop ≫ f.unop)).hom x) y =
      restrictedDualEval d hd Y'.unop ((restrictedDualMap d hd g.unop).hom
        ((restrictedTranspose e he d hd hA f.unop).hom x)) y
    rw [restrictedDualEval_transpose, restrictedDualEval_map]
    exact (restrictedDualEval_transpose e he d hd hA f.unop x (g.unop.hom y)).symm }

/-- The forward map is transposition against the original variables. -/
theorem restrictedDualHomEquiv_apply (M : GradedModuleCat.{max u v} 𝒜)
    (N : (GradedModuleCat.{max u v} ℬ)ᵒᵖ) (f : (restrictedDualFunctor e he).rightOp.obj M ⟶ N) :
    restrictedDualHomEquiv e he d hd hA hB M N f =
      restrictedTranspose e he d hd hA f.unop := (rfl)

/-- The inverse map is transposition against the other coefficient action. -/
theorem restrictedDualHomEquiv_symm_apply (M : GradedModuleCat.{max u v} 𝒜)
    (N : (GradedModuleCat.{max u v} ℬ)ᵒᵖ) (f : M ⟶ (restrictedDualFunctor d hd).obj N) :
    (restrictedDualHomEquiv e he d hd hA hB M N).symm f =
      (restrictedTranspose d hd e he hB f).op := (rfl)

/-- The adjunction acts by the transposition equivalence on hom sets. -/
@[simp] theorem restrictedDualAdjunction_homEquiv (M : GradedModuleCat.{max u v} 𝒜)
    (N : (GradedModuleCat.{max u v} ℬ)ᵒᵖ) :
    (restrictedDualAdjunction e he d hd hA hB).homEquiv M N =
      restrictedDualHomEquiv e he d hd hA hB M N := by
  rw [restrictedDualAdjunction, Adjunction.mkOfHomEquiv_homEquiv]

end TauCeti.GradedModuleCat
