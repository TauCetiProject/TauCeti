/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import TauCeti.Algebra.DualNumber.Map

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
* `CommAlgCat.sqZeroExtMapₛₗ`: functoriality in the pair `(A, M)`, for an algebra map
  `φ : A ⟶ A'` and an additive map `M → M'` compatible with `φ`.
* `CommAlgCat.dualNumberBaseChange`, `CommAlgCat.dualNumber₂BaseChange`: the induced morphisms
  `A[ε] ⟶ A'[ε]` and `A[ε₁, ε₂] ⟶ A'[ε₁, ε₂]`, with their commutation with the projections, the
  fold map and multiplication of `ε` by a scalar.
* `CommAlgCat.dualNumberFunctor`, `CommAlgCat.dualNumberFunctorFst`: the dual-number functor
  `A ↦ A[ε]` and its natural projection to the identity.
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


section MapSemilinear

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

/-- An additive map `g : M → M'` with `g (a • m) = φ a • g m` is `R`-linear. -/
def sqZeroExtMapₛₗLinear (φ : A ⟶ A') (g : M →+ M')
    (hg : ∀ (a : A) (m : M), g (a • m) = φ a • g m) : M →ₗ[R] M' where
  __ := g
  map_smul' r m := by
    simp only [AddMonoidHom.toFun_eq_coe, RingHom.id_apply]
    rw [← algebraMap_smul A r m, hg, AlgHom.commutes, algebraMap_smul]

omit [Module Aᵐᵒᵖ M] [IsCentralScalar A M] [IsScalarTower R Aᵐᵒᵖ M] [Module A'ᵐᵒᵖ M']
  [IsCentralScalar A' M'] [IsScalarTower R A'ᵐᵒᵖ M'] in
/-- `sqZeroExtMapₛₗLinear φ g hg` is `g` on elements. -/
@[simp]
lemma sqZeroExtMapₛₗLinear_apply (φ : A ⟶ A') (g : M →+ M')
    (hg : ∀ (a : A) (m : M), g (a • m) = φ a • g m) (m : M) :
    sqZeroExtMapₛₗLinear φ g hg m = g m :=
  (rfl)

/-- The morphism `A ⊕ M → A' ⊕ M'`, `(a, m) ↦ (φ a, g m)`, induced by an algebra map
`φ : A ⟶ A'` and an additive map `g : M → M'` with `g (a • m) = φ a • g m`: Mathlib's
`TrivSqZeroExt.lift` of `inl ∘ φ` and `inr ∘ g`. -/
noncomputable def sqZeroExtMapₛₗ (φ : A ⟶ A') (g : M →+ M')
    (hg : ∀ (a : A) (m : M), g (a • m) = φ a • g m) : sqZeroExt A M ⟶ sqZeroExt A' M' :=
  CommAlgCat.ofHom <| TrivSqZeroExt.lift ((inlAlgHom R A' M').comp φ.hom)
    ((inrHom A' M').restrictScalars R ∘ₗ sqZeroExtMapₛₗLinear φ g hg)
    (fun _ _ ↦ inr_mul_inr A' _ _)
    (fun a m ↦ by simp [hg, inl_mul_inr])
    (fun a m ↦ by simp [hg, inr_mul_inl, op_smul_eq_smul])

-- `simp` does not fire this lemma in goals produced by `CommAlgCat.hom_ext`, where the argument
-- has type `↑(sqZeroExt A M)` and the morphism's domain is elaborated through a different path;
-- the lemmas below therefore rewrite with it explicitly before finishing with `ext <;> simp`.
/-- The value of `sqZeroExtMapₛₗ` on an element: `(a, m) ↦ (φ a, g m)`. -/
@[simp]
lemma sqZeroExtMapₛₗ_apply (φ : A ⟶ A') (g : M →+ M')
    (hg : ∀ (a : A) (m : M), g (a • m) = φ a • g m) (z : sqZeroExt A M) :
    (sqZeroExtMapₛₗ φ g hg).hom z = inl (φ.hom (fst z)) + inr (g (snd z)) := by
  rw [sqZeroExtMapₛₗ, CommAlgCat.hom_ofHom]
  exact lift_def _ _ _ _ _ z

/-- `sqZeroExtMapₛₗ φ g` lies over `φ`. -/
@[simp]
lemma sqZeroExtMapₛₗ_fst (φ : A ⟶ A') (g : M →+ M')
    (hg : ∀ (a : A) (m : M), g (a • m) = φ a • g m) :
    sqZeroExtMapₛₗ φ g hg ≫ sqZeroExtFst A' M' = sqZeroExtFst A M ≫ φ := by
  refine CommAlgCat.hom_ext (AlgHom.ext fun z ↦ ?_)
  simp only [hom_comp, AlgHom.comp_apply]
  rw [sqZeroExtMapₛₗ_apply]
  simp

/-- `sqZeroExtMapₛₗ φ g` restricts to `φ` on the copies of `A` and `A'`. -/
@[simp]
lemma sqZeroExtInl_mapₛₗ (φ : A ⟶ A') (g : M →+ M')
    (hg : ∀ (a : A) (m : M), g (a • m) = φ a • g m) :
    sqZeroExtInl A M ≫ sqZeroExtMapₛₗ φ g hg = φ ≫ sqZeroExtInl A' M' := by
  refine CommAlgCat.hom_ext (AlgHom.ext fun z ↦ ?_)
  simp only [hom_comp, AlgHom.comp_apply]
  rw [sqZeroExtMapₛₗ_apply]
  ext <;> simp

/-- `sqZeroExtMapₛₗ` commutes with the morphisms induced by compatible linear maps. -/
lemma sqZeroExtMap_comp_mapₛₗ (φ : A ⟶ A') {f : M →ₗ[A] N} {f' : M' →ₗ[A'] N'}
    (g : M →+ M') (hg : ∀ (a : A) (m : M), g (a • m) = φ a • g m)
    (g' : N →+ N') (hg' : ∀ (a : A) (n : N), g' (a • n) = φ a • g' n)
    (h : ∀ m, g' (f m) = f' (g m)) :
    sqZeroExtMap f ≫ sqZeroExtMapₛₗ φ g' hg' =
      sqZeroExtMapₛₗ φ g hg ≫ sqZeroExtMap f' := by
  refine CommAlgCat.hom_ext (AlgHom.ext fun z ↦ ?_)
  simp only [hom_comp, AlgHom.comp_apply]
  rw [sqZeroExtMapₛₗ_apply, sqZeroExtMapₛₗ_apply]
  ext <;> simp [h]

/-- `sqZeroExtMapₛₗ` along the identities is the identity. -/
@[simp]
lemma sqZeroExtMapₛₗ_id :
    sqZeroExtMapₛₗ (𝟙 A) (AddMonoidHom.id M) (fun _ _ ↦ by simp) = 𝟙 _ := by
  refine CommAlgCat.hom_ext (AlgHom.ext fun z ↦ ?_)
  rw [sqZeroExtMapₛₗ_apply]
  ext <;> simp

/-- `sqZeroExtMapₛₗ` is compatible with composition. -/
@[simp]
lemma sqZeroExtMapₛₗ_comp (φ : A ⟶ A') (ψ : A' ⟶ A'') (g : M →+ M') (g' : M' →+ M'')
    (hg : ∀ (a : A) (m : M), g (a • m) = φ a • g m)
    (hg' : ∀ (a : A') (m : M'), g' (a • m) = ψ a • g' m) :
    sqZeroExtMapₛₗ φ g hg ≫ sqZeroExtMapₛₗ ψ g' hg' =
      sqZeroExtMapₛₗ (φ ≫ ψ) (g'.comp g) (fun a m ↦ by simp [hg, hg']) := by
  refine CommAlgCat.hom_ext (AlgHom.ext fun z ↦ ?_)
  simp only [hom_comp, AlgHom.comp_apply]
  rw [sqZeroExtMapₛₗ_apply, sqZeroExtMapₛₗ_apply, sqZeroExtMapₛₗ_apply]
  ext <;> simp

end MapSemilinear

section DualNumber

variable {A A' A'' : CommAlgCat.{u} R}

/-- The morphism `A[ε] ⟶ A'[ε]`, `a + bε ↦ φ a + φ b ε`, induced by `φ : A ⟶ A'`: Tau Ceti's
`AlgHom.dualNumberMap` as a morphism of `CommAlgCat R`. -/
noncomputable abbrev dualNumberBaseChange (φ : A ⟶ A') : sqZeroExt A A ⟶ sqZeroExt A' A' :=
  CommAlgCat.ofHom φ.hom.dualNumberMap

/-- `dualNumberBaseChange φ` is `sqZeroExtMapₛₗ` along `φ` on both components. -/
lemma dualNumberBaseChange_eq_sqZeroExtMapₛₗ (φ : A ⟶ A') :
    dualNumberBaseChange φ =
      sqZeroExtMapₛₗ φ φ.hom.toRingHom.toAddMonoidHom fun a m ↦ by simp := by
  refine CommAlgCat.hom_ext (AlgHom.ext fun z ↦ ?_)
  rw [sqZeroExtMapₛₗ_apply]
  refine TrivSqZeroExt.ext ?_ ?_
  · simp [AlgHom.dualNumberMap_fst]
  · simp [AlgHom.dualNumberMap_snd]

/-- The morphism `A[ε₁, ε₂] ⟶ A'[ε₁, ε₂]` induced by `φ : A ⟶ A'`. -/
noncomputable abbrev dualNumber₂BaseChange (φ : A ⟶ A') :
    sqZeroExt A (A × A) ⟶ sqZeroExt A' (A' × A') :=
  sqZeroExtMapₛₗ φ
    (φ.hom.toRingHom.toAddMonoidHom.prodMap φ.hom.toRingHom.toAddMonoidHom) fun a m ↦ by
      ext <;> simp

/-- Base change of dual numbers along the identity is the identity. -/
@[simp]
lemma dualNumberBaseChange_id : dualNumberBaseChange (𝟙 A) = 𝟙 _ :=
  CommAlgCat.hom_ext AlgHom.dualNumberMap_id

/-- Base change of dual numbers is compatible with composition. -/
@[simp]
lemma dualNumberBaseChange_comp (φ : A ⟶ A') (ψ : A' ⟶ A'') :
    dualNumberBaseChange φ ≫ dualNumberBaseChange ψ = dualNumberBaseChange (φ ≫ ψ) :=
  CommAlgCat.hom_ext (AlgHom.dualNumberMap_comp φ.hom ψ.hom).symm

/-- Base change of dual numbers lies over `φ`. -/
@[simp]
lemma dualNumberBaseChange_fst (φ : A ⟶ A') :
    dualNumberBaseChange φ ≫ sqZeroExtFst A' A' = sqZeroExtFst A A ≫ φ := by
  rw [dualNumberBaseChange_eq_sqZeroExtMapₛₗ, sqZeroExtMapₛₗ_fst]

/-- Base change of dual numbers restricts to `φ` on the copies of `A` and `A'`. -/
@[simp]
lemma sqZeroExtInl_dualNumberBaseChange (φ : A ⟶ A') :
    sqZeroExtInl A A ≫ dualNumberBaseChange φ = φ ≫ sqZeroExtInl A' A' := by
  rw [dualNumberBaseChange_eq_sqZeroExtMapₛₗ, sqZeroExtInl_mapₛₗ]

/-- Base change of dual numbers commutes with multiplication of `ε` by a scalar. -/
lemma sqZeroExtMap_smul_dualNumberBaseChange (φ : A ⟶ A') (c : A) :
    sqZeroExtMap (c • LinearMap.id : A →ₗ[A] A) ≫ dualNumberBaseChange φ =
      dualNumberBaseChange φ ≫ sqZeroExtMap (φ c • LinearMap.id : A' →ₗ[A'] A') := by
  rw [dualNumberBaseChange_eq_sqZeroExtMapₛₗ]
  exact sqZeroExtMap_comp_mapₛₗ φ _ _ _ _ fun m ↦ by simp

/-- Base change commutes with the first projection `A[ε₁, ε₂] → A[ε]`. -/
lemma sqZeroExtMap_linearMapFst_dualNumberBaseChange (φ : A ⟶ A') :
    sqZeroExtMap (LinearMap.fst A A A) ≫ dualNumberBaseChange φ =
      dualNumber₂BaseChange φ ≫ sqZeroExtMap (LinearMap.fst A' A' A') := by
  rw [dualNumberBaseChange_eq_sqZeroExtMapₛₗ]
  exact sqZeroExtMap_comp_mapₛₗ φ _ _ _ _ fun _ ↦ rfl

/-- Base change commutes with the second projection `A[ε₁, ε₂] → A[ε]`. -/
lemma sqZeroExtMap_linearMapSnd_dualNumberBaseChange (φ : A ⟶ A') :
    sqZeroExtMap (LinearMap.snd A A A) ≫ dualNumberBaseChange φ =
      dualNumber₂BaseChange φ ≫ sqZeroExtMap (LinearMap.snd A' A' A') := by
  rw [dualNumberBaseChange_eq_sqZeroExtMapₛₗ]
  exact sqZeroExtMap_comp_mapₛₗ φ _ _ _ _ fun _ ↦ rfl

/-- Base change commutes with the fold map `A[ε₁, ε₂] → A[ε]`, `εᵢ ↦ ε`. -/
lemma sqZeroExtMap_fold_dualNumberBaseChange (φ : A ⟶ A') :
    sqZeroExtMap (LinearMap.coprod LinearMap.id LinearMap.id : A × A →ₗ[A] A) ≫
        dualNumberBaseChange φ =
      dualNumber₂BaseChange φ ≫
        sqZeroExtMap (LinearMap.coprod LinearMap.id LinearMap.id : A' × A' →ₗ[A'] A') := by
  rw [dualNumberBaseChange_eq_sqZeroExtMapₛₗ]
  exact sqZeroExtMap_comp_mapₛₗ φ _ _ _ _ fun m ↦ by simp

variable (R) in
/-- The dual-number functor `A ↦ A[ε]` on commutative `R`-algebras. Exposed so that its values
are `sqZeroExt A A` and `dualNumberBaseChange φ` definitionally. -/
@[expose, simps]
noncomputable def dualNumberFunctor : CommAlgCat.{u} R ⥤ CommAlgCat.{u} R where
  obj A := sqZeroExt A A
  map φ := dualNumberBaseChange φ
  map_id _ := dualNumberBaseChange_id
  map_comp φ ψ := (dualNumberBaseChange_comp φ ψ).symm

variable (R) in
/-- The projections `π_A : A[ε] → A`, natural in `A`. -/
@[expose, simps]
noncomputable def dualNumberFunctorFst : dualNumberFunctor R ⟶ 𝟭 (CommAlgCat.{u} R) where
  app A := sqZeroExtFst A A
  naturality _ _ φ := dualNumberBaseChange_fst φ

end DualNumber

end CommAlgCat
