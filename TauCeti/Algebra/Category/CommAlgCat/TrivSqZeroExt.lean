/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.Algebra.TrivSqZeroExt.Basic

/-!
# Trivial square-zero extensions in `CommAlgCat`

For a commutative `R`-algebra `A` and an `A`-module `M` (with the compatible right action and
`R`-module structure that make `TrivSqZeroExt A M` a commutative `R`-algebra), this file packages
the trivial square-zero extension `A ⊕ M` as an object of `CommAlgCat R`, together with the
projection `A ⊕ M → A`, the inclusion `A → A ⊕ M` and the morphism `A ⊕ M → A ⊕ N` induced by an
`A`-linear map `M → N`. For `M = A` the object is the dual numbers `DualNumber A`.

## Main declarations

* `CommAlgCat.sqZeroExt A M`: the object `A ⊕ M`.
* `CommAlgCat.sqZeroExtFst`, `CommAlgCat.sqZeroExtInl`: the projection and the
  inclusion.
* `CommAlgCat.sqZeroExtMap`: functoriality in `M`, with `sqZeroExtMap_id` and
  `sqZeroExtMap_comp`.
* `CommAlgCat.sqZeroExtBaseChange`: functoriality in the pair `(A, M)`, for an algebra map
  `φ : A ⟶ A'` and an additive map `M → M'` compatible with `φ`.
-/

public section

open CategoryTheory TrivSqZeroExt

namespace CommAlgCat

universe u

variable {R : Type u} [CommRing R]

variable (A : CommAlgCat.{u} R) (M N P : Type u)
  [AddCommGroup M] [Module A M] [Module Aᵐᵒᵖ M] [IsCentralScalar A M] [Module R M]
  [IsScalarTower R A M] [IsScalarTower R Aᵐᵒᵖ M]
  [AddCommGroup N] [Module A N] [Module Aᵐᵒᵖ N] [IsCentralScalar A N] [Module R N]
  [IsScalarTower R A N] [IsScalarTower R Aᵐᵒᵖ N]
  [AddCommGroup P] [Module A P] [Module Aᵐᵒᵖ P] [IsCentralScalar A P] [Module R P]
  [IsScalarTower R A P] [IsScalarTower R Aᵐᵒᵖ P]

/-- The trivial square-zero extension `A ⊕ M` as an object of `CommAlgCat R`. -/
abbrev sqZeroExt : CommAlgCat.{u} R :=
  CommAlgCat.of R (TrivSqZeroExt A M)

/-- The projection `A ⊕ M → A`, as a morphism of `CommAlgCat R`. -/
abbrev sqZeroExtFst : sqZeroExt A M ⟶ A :=
  CommAlgCat.ofHom (fstHom R A M)

/-- The inclusion `A → A ⊕ M`, as a morphism of `CommAlgCat R`. -/
abbrev sqZeroExtInl : A ⟶ sqZeroExt A M :=
  CommAlgCat.ofHom (inlAlgHom R A M)

variable {A M N P}

/-- The morphism `A ⊕ M → A ⊕ N` induced by an `A`-linear map `M → N`. -/
abbrev sqZeroExtMap (f : M →ₗ[A] N) : sqZeroExt A M ⟶ sqZeroExt A N :=
  CommAlgCat.ofHom ((TrivSqZeroExt.map f).restrictScalars R)

/-- The identity of `M` induces the identity of `A ⊕ M`. -/
@[simp]
lemma sqZeroExtMap_id : sqZeroExtMap (LinearMap.id : M →ₗ[A] M) = 𝟙 _ := by
  refine CommAlgCat.hom_ext (AlgHom.ext fun z ↦ TrivSqZeroExt.ext ?_ ?_) <;> simp

/-- `sqZeroExtMap` is compatible with composition of linear maps. -/
@[simp]
lemma sqZeroExtMap_comp (f : M →ₗ[A] N) (g : N →ₗ[A] P) :
    sqZeroExtMap f ≫ sqZeroExtMap g = sqZeroExtMap (g ∘ₗ f) := by
  refine CommAlgCat.hom_ext (AlgHom.ext fun z ↦ TrivSqZeroExt.ext ?_ ?_) <;> simp

/-- The morphism induced by a linear map lies over `A`. -/
@[simp]
lemma sqZeroExtMap_fst (f : M →ₗ[A] N) :
    sqZeroExtMap f ≫ sqZeroExtFst A N = sqZeroExtFst A M := by
  refine CommAlgCat.hom_ext (AlgHom.ext fun z ↦ ?_)
  simp

/-- The morphism induced by a linear map fixes the copy of `A`. -/
@[simp]
lemma sqZeroExtInl_map (f : M →ₗ[A] N) :
    sqZeroExtInl A M ≫ sqZeroExtMap f = sqZeroExtInl A N := by
  refine CommAlgCat.hom_ext (AlgHom.ext fun z ↦ TrivSqZeroExt.ext ?_ ?_) <;> simp

/-- The inclusion `A → A ⊕ M` is a section of the projection. -/
@[simp]
lemma sqZeroExtInl_fst : sqZeroExtInl A M ≫ sqZeroExtFst A M = 𝟙 A := by
  refine CommAlgCat.hom_ext (AlgHom.ext fun z ↦ ?_)
  simp

/-- The zero map `M → N` induces `A ⊕ M → A → A ⊕ N`. -/
lemma sqZeroExtMap_zero :
    sqZeroExtMap (0 : M →ₗ[A] N) = sqZeroExtFst A M ≫ sqZeroExtInl A N := by
  refine CommAlgCat.hom_ext (AlgHom.ext fun z ↦ TrivSqZeroExt.ext ?_ ?_) <;> simp


section BaseChange

variable {A A' A'' : CommAlgCat.{u} R} {M M' M'' N N' : Type u}
  [AddCommGroup M] [Module A M] [Module Aᵐᵒᵖ M] [IsCentralScalar A M] [Module R M]
  [IsScalarTower R A M] [IsScalarTower R Aᵐᵒᵖ M]
  [AddCommGroup N] [Module A N] [Module Aᵐᵒᵖ N] [IsCentralScalar A N] [Module R N]
  [IsScalarTower R A N] [IsScalarTower R Aᵐᵒᵖ N]
  [AddCommGroup M'] [Module A' M'] [Module A'ᵐᵒᵖ M'] [IsCentralScalar A' M'] [Module R M']
  [IsScalarTower R A' M'] [IsScalarTower R A'ᵐᵒᵖ M']
  [AddCommGroup N'] [Module A' N'] [Module A'ᵐᵒᵖ N'] [IsCentralScalar A' N'] [Module R N']
  [IsScalarTower R A' N'] [IsScalarTower R A'ᵐᵒᵖ N']
  [AddCommGroup M''] [Module A'' M''] [Module A''ᵐᵒᵖ M''] [IsCentralScalar A'' M'']
  [Module R M''] [IsScalarTower R A'' M''] [IsScalarTower R A''ᵐᵒᵖ M'']

/-- The morphism `A ⊕ M → A' ⊕ M'`, `(a, m) ↦ (φ a, g m)`, induced by an algebra map
`φ : A ⟶ A'` and an additive map `g : M → M'` with `g (a • m) = φ a • g m`. -/
def sqZeroExtBaseChange (φ : A ⟶ A') (g : M →+ M') (hg : ∀ (a : A) (m : M), g (a • m) = φ a • g m) :
    sqZeroExt A M ⟶ sqZeroExt A' M' :=
  CommAlgCat.ofHom
    { toFun z := inl (φ z.fst) + inr (g z.snd)
      map_one' := by ext <;> simp
      map_mul' z w := by ext <;> simp [hg, add_comm]
      map_zero' := by ext <;> simp
      map_add' z w := by ext <;> simp [add_add_add_comm]
      commutes' r := by ext <;> simp [algebraMap_eq_inl'] }

@[simp]
lemma sqZeroExtBaseChange_apply (φ : A ⟶ A') (g : M →+ M')
    (hg : ∀ (a : A) (m : M), g (a • m) = φ a • g m) (z : sqZeroExt A M) :
    (sqZeroExtBaseChange φ g hg).hom z = inl (φ.hom (fst z)) + inr (g (snd z)) := by
  rw [sqZeroExtBaseChange, CommAlgCat.hom_ofHom]
  rfl

/-- Base change lies over `φ`. -/
@[simp]
lemma sqZeroExtBaseChange_fst (φ : A ⟶ A') (g : M →+ M')
    (hg : ∀ (a : A) (m : M), g (a • m) = φ a • g m) :
    sqZeroExtBaseChange φ g hg ≫ sqZeroExtFst A' M' = sqZeroExtFst A M ≫ φ := by
  refine CommAlgCat.hom_ext (AlgHom.ext fun z ↦ ?_)
  simp only [hom_comp, AlgHom.comp_apply]
  rw [sqZeroExtBaseChange_apply]
  simp

/-- Base change restricts to `φ` on the copies of `A` and `A'`. -/
@[simp]
lemma sqZeroExtInl_baseChange (φ : A ⟶ A') (g : M →+ M')
    (hg : ∀ (a : A) (m : M), g (a • m) = φ a • g m) :
    sqZeroExtInl A M ≫ sqZeroExtBaseChange φ g hg = φ ≫ sqZeroExtInl A' M' := by
  refine CommAlgCat.hom_ext (AlgHom.ext fun z ↦ ?_)
  simp only [hom_comp, AlgHom.comp_apply]
  repeat rw [sqZeroExtBaseChange_apply]
  ext <;> simp

/-- Base change commutes with the morphisms induced by compatible linear maps. -/
lemma sqZeroExtMap_baseChange (φ : A ⟶ A') {f : M →ₗ[A] N} {f' : M' →ₗ[A'] N'}
    (g : M →+ M') (hg : ∀ (a : A) (m : M), g (a • m) = φ a • g m)
    (g' : N →+ N') (hg' : ∀ (a : A) (n : N), g' (a • n) = φ a • g' n)
    (h : ∀ m, g' (f m) = f' (g m)) :
    sqZeroExtMap f ≫ sqZeroExtBaseChange φ g' hg' =
      sqZeroExtBaseChange φ g hg ≫ sqZeroExtMap f' := by
  refine CommAlgCat.hom_ext (AlgHom.ext fun z ↦ ?_)
  simp only [hom_comp, AlgHom.comp_apply]
  repeat rw [sqZeroExtBaseChange_apply]
  ext <;> simp [h]

/-- Base change along the identity is the identity. -/
@[simp]
lemma sqZeroExtBaseChange_id :
    sqZeroExtBaseChange (𝟙 A) (AddMonoidHom.id M) (fun _ _ ↦ by simp) = 𝟙 _ := by
  refine CommAlgCat.hom_ext (AlgHom.ext fun z ↦ ?_)
  rw [sqZeroExtBaseChange_apply]
  ext <;> simp

/-- Base change is compatible with composition. -/
lemma sqZeroExtBaseChange_comp (φ : A ⟶ A') (ψ : A' ⟶ A'') (g : M →+ M') (g' : M' →+ M'')
    (hg : ∀ (a : A) (m : M), g (a • m) = φ a • g m)
    (hg' : ∀ (a : A') (m : M'), g' (a • m) = ψ a • g' m) :
    sqZeroExtBaseChange φ g hg ≫ sqZeroExtBaseChange ψ g' hg' =
      sqZeroExtBaseChange (φ ≫ ψ) (g'.comp g) (fun a m ↦ by simp [hg, hg']) := by
  refine CommAlgCat.hom_ext (AlgHom.ext fun z ↦ ?_)
  simp only [hom_comp, AlgHom.comp_apply]
  repeat rw [sqZeroExtBaseChange_apply]
  ext <;> simp

end BaseChange

end CommAlgCat
