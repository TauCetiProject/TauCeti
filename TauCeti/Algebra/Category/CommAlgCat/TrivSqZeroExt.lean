/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import TauCeti.Algebra.DualNumber.Map
import Mathlib.RingTheory.DualNumber
import TauCeti.Algebra.DualNumber.Basic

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
  `φ : A ⟶ A'` and a `φ`-semilinear map `M →ₛₗ[φ.hom.toRingHom] M'`
  (via `AlgHom.trivSqZeroExtMapAlgHom`).
* `CommAlgCat.dualNumberBaseChange`, `CommAlgCat.dualNumber₂BaseChange`: the induced morphisms
  `A[ε] ⟶ A'[ε]` and `A[ε₁, ε₂] ⟶ A'[ε₁, ε₂]`, with their commutation with the projections, the
  fold map and multiplication of `ε` by a scalar.
* `CommAlgCat.dualNumber A`: the object `A[ε]` as a separate definition, not reducible, with the
  isomorphism `CommAlgCat.dualNumberEquiv` to `DualNumber A`, the morphisms
  `CommAlgCat.dualNumberInl` and `CommAlgCat.dualNumberFst`, the element
  `CommAlgCat.dualNumberEps`, and the morphisms `CommAlgCat.dualNumberMap φ`.
* `CommAlgCat.dualNumberFunctor`, `CommAlgCat.dualNumberFunctorFst`: the dual-number functor
  `A ↦ dualNumber A` and its natural projection `dualNumberFst` to the identity.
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

/-- The morphism `A ⊕ M → A' ⊕ M'`, `(a, m) ↦ (φ a, g m)`, induced by an algebra map
`φ : A ⟶ A'` and a `φ`-semilinear map `g : M →ₛₗ[φ.hom.toRingHom] M'`. -/
noncomputable def sqZeroExtMapₛₗ (φ : A ⟶ A') (g : M →ₛₗ[φ.hom.toRingHom] M') :
    sqZeroExt A M ⟶ sqZeroExt A' M' :=
  CommAlgCat.ofHom (φ.hom.trivSqZeroExtMapAlgHom g)

/-- The value of `sqZeroExtMapₛₗ` on an element: `(a, m) ↦ (φ a, g m)`. -/
@[simp]
lemma sqZeroExtMapₛₗ_apply (φ : A ⟶ A') (g : M →ₛₗ[φ.hom.toRingHom] M') (z : sqZeroExt A M) :
    (sqZeroExtMapₛₗ φ g).hom z = inl (φ.hom (fst z)) + inr (g (snd z)) :=
  AlgHom.trivSqZeroExtMapAlgHom_apply φ.hom g z

/-- `sqZeroExtMapₛₗ φ g` lies over `φ`. -/
@[simp]
lemma sqZeroExtMapₛₗ_fst (φ : A ⟶ A') (g : M →ₛₗ[φ.hom.toRingHom] M') :
    sqZeroExtMapₛₗ φ g ≫ sqZeroExtFst A' M' = sqZeroExtFst A M ≫ φ :=
  CommAlgCat.hom_ext (AlgHom.fstHom_comp_trivSqZeroExtMapAlgHom φ.hom g)

/-- `sqZeroExtMapₛₗ φ g` restricts to `φ` on the copies of `A` and `A'`. -/
@[simp]
lemma sqZeroExtInl_mapₛₗ (φ : A ⟶ A') (g : M →ₛₗ[φ.hom.toRingHom] M') :
    sqZeroExtInl A M ≫ sqZeroExtMapₛₗ φ g = φ ≫ sqZeroExtInl A' M' :=
  CommAlgCat.hom_ext (AlgHom.trivSqZeroExtMapAlgHom_comp_inlAlgHom φ.hom g)

/-- `sqZeroExtMapₛₗ` commutes with the morphisms induced by compatible linear maps. -/
lemma sqZeroExtMap_comp_mapₛₗ (φ : A ⟶ A') {f : M →ₗ[A] N} {f' : M' →ₗ[A'] N'}
    (g : M →ₛₗ[φ.hom.toRingHom] M') (g' : N →ₛₗ[φ.hom.toRingHom] N')
    (h : ∀ m, g' (f m) = f' (g m)) :
    sqZeroExtMap f ≫ sqZeroExtMapₛₗ φ g' =
      sqZeroExtMapₛₗ φ g ≫ sqZeroExtMap f' :=
  CommAlgCat.hom_ext <| AlgHom.ext fun z ↦ by
    simp only [CommAlgCat.hom_comp, AlgHom.comp_apply, sqZeroExtMap, CommAlgCat.hom_ofHom]
    -- `sqZeroExtMapₛₗ_apply` is applied via `rw` because `(map f) z` has type `TrivSqZeroExt A N`
    -- rather than `sqZeroExt A N`.
    rw [sqZeroExtMapₛₗ_apply, sqZeroExtMapₛₗ_apply]
    ext
    · simp
    · simpa using h _

/-- `sqZeroExtMapₛₗ` along the identities is the identity. -/
-- Uses the intended definitional equalities `(𝟙 A).hom = AlgHom.id R A` and `CommAlgCat.hom_ofHom`.
@[simp]
lemma sqZeroExtMapₛₗ_id :
    sqZeroExtMapₛₗ (𝟙 A) (LinearMap.id : M →ₗ[A] M) = 𝟙 _ :=
  CommAlgCat.hom_ext AlgHom.trivSqZeroExtMapAlgHom_id

/-- `sqZeroExtMapₛₗ` is compatible with composition. -/
-- Uses the intended definitional equalities `(φ ≫ ψ).hom = ψ.hom.comp φ.hom` and
-- `CommAlgCat.hom_ofHom`.
@[simp]
lemma sqZeroExtMapₛₗ_comp (φ : A ⟶ A') (ψ : A' ⟶ A'') (g : M →ₛₗ[φ.hom.toRingHom] M')
    (g' : M' →ₛₗ[ψ.hom.toRingHom] M'') :
    sqZeroExtMapₛₗ φ g ≫ sqZeroExtMapₛₗ ψ g' = sqZeroExtMapₛₗ (φ ≫ ψ) (g'.comp g) :=
  CommAlgCat.hom_ext (AlgHom.trivSqZeroExtMapAlgHom_comp φ.hom ψ.hom g' g).symm

end MapSemilinear

section DualNumber

variable {A A' A'' : CommAlgCat.{u} R}

/-- The morphism `A[ε] ⟶ A'[ε]`, `a + bε ↦ φ a + φ b ε`, induced by `φ : A ⟶ A'`: Tau Ceti's
`AlgHom.dualNumberMap` as a morphism of `CommAlgCat R`. -/
noncomputable abbrev dualNumberBaseChange (φ : A ⟶ A') : sqZeroExt A A ⟶ sqZeroExt A' A' :=
  CommAlgCat.ofHom φ.hom.dualNumberMap

/-- `dualNumberBaseChange φ` is `sqZeroExtMapₛₗ` along `φ` on both components. -/
lemma dualNumberBaseChange_eq_sqZeroExtMapₛₗ (φ : A ⟶ A') :
    dualNumberBaseChange φ = sqZeroExtMapₛₗ φ φ.hom.toRingHom.toSemilinearMap :=
  CommAlgCat.hom_ext (AlgHom.dualNumberMap_eq_trivSqZeroExtMapAlgHom φ.hom)

/-- The diagonal `φ`-semilinear map `A × A →ₛₗ[φ] A' × A'` acting as `φ` on both coordinates. -/
def dualNumber₂BaseChangeLinearMap (φ : A ⟶ A') :
    A × A →ₛₗ[φ.hom.toRingHom] A' × A' where
  toFun := Prod.map φ.hom φ.hom
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

/-- `dualNumber₂BaseChangeLinearMap φ` applies `φ.hom` to each coordinate. -/
@[simp]
lemma dualNumber₂BaseChangeLinearMap_apply (φ : A ⟶ A') (m : A × A) :
    dualNumber₂BaseChangeLinearMap φ m = (φ.hom m.1, φ.hom m.2) :=
  (rfl)

/-- The morphism `A[ε₁, ε₂] ⟶ A'[ε₁, ε₂]` induced by `φ : A ⟶ A'`. -/
noncomputable abbrev dualNumber₂BaseChange (φ : A ⟶ A') :
    sqZeroExt A (A × A) ⟶ sqZeroExt A' (A' × A') :=
  sqZeroExtMapₛₗ φ (dualNumber₂BaseChangeLinearMap φ)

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
  exact sqZeroExtMap_comp_mapₛₗ φ _ _ fun _ ↦ by
    -- `simp` does not reduce `RingHom.toSemilinearMap` or `dualNumber₂BaseChangeLinearMap`
    -- inside `LinearMap.comp`/coercions without explicit rewrites first.
    rw [RingHom.coe_toSemilinearMap]; simp

/-- Base change commutes with the first projection `A[ε₁, ε₂] → A[ε]`. -/
lemma sqZeroExtMap_linearMapFst_dualNumberBaseChange (φ : A ⟶ A') :
    sqZeroExtMap (LinearMap.fst A A A) ≫ dualNumberBaseChange φ =
      dualNumber₂BaseChange φ ≫ sqZeroExtMap (LinearMap.fst A' A' A') := by
  rw [dualNumberBaseChange_eq_sqZeroExtMapₛₗ]
  exact sqZeroExtMap_comp_mapₛₗ φ _ _ fun _ ↦ by
    rw [RingHom.coe_toSemilinearMap, dualNumber₂BaseChangeLinearMap_apply]; simp

/-- Base change commutes with the second projection `A[ε₁, ε₂] → A[ε]`. -/
lemma sqZeroExtMap_linearMapSnd_dualNumberBaseChange (φ : A ⟶ A') :
    sqZeroExtMap (LinearMap.snd A A A) ≫ dualNumberBaseChange φ =
      dualNumber₂BaseChange φ ≫ sqZeroExtMap (LinearMap.snd A' A' A') := by
  rw [dualNumberBaseChange_eq_sqZeroExtMapₛₗ]
  exact sqZeroExtMap_comp_mapₛₗ φ _ _ fun _ ↦ by
    rw [RingHom.coe_toSemilinearMap, dualNumber₂BaseChangeLinearMap_apply]; simp

/-- Base change commutes with the fold map `A[ε₁, ε₂] → A[ε]`, `εᵢ ↦ ε`. -/
lemma sqZeroExtMap_fold_dualNumberBaseChange (φ : A ⟶ A') :
    sqZeroExtMap (LinearMap.coprod LinearMap.id LinearMap.id : A × A →ₗ[A] A) ≫
        dualNumberBaseChange φ =
      dualNumber₂BaseChange φ ≫
        sqZeroExtMap (LinearMap.coprod LinearMap.id LinearMap.id : A' × A' →ₗ[A'] A') := by
  rw [dualNumberBaseChange_eq_sqZeroExtMapₛₗ]
  exact sqZeroExtMap_comp_mapₛₗ φ _ _ fun _ ↦ by
    rw [RingHom.coe_toSemilinearMap, dualNumber₂BaseChangeLinearMap_apply]; simp

/-- The dual numbers `A[ε]` over a commutative `R`-algebra `A`, as an object of the category of
commutative `R`-algebras. This is `CommAlgCat.sqZeroExt A A`, but it is not reducible, so that
constructions over a general commutative algebra apply to `A[ε]` without instance search unfolding
the dual numbers. The isomorphism with `DualNumber A` is `CommAlgCat.dualNumberEquiv`.
Exposed, like `CommAlgCat.dualNumberFunctor`, whose values are these objects. -/
@[expose]
noncomputable def dualNumber (A : CommAlgCat.{u} R) : CommAlgCat.{u} R :=
  sqZeroExt A A

variable (A) in
/-- The reduction of the dual numbers modulo `ε`, as a morphism of algebras. Exposed, like
`CommAlgCat.dualNumberFunctorFst`, whose components are these morphisms. -/
@[expose]
noncomputable def dualNumberFst : dualNumber A ⟶ A :=
  sqZeroExtFst A A

/-- The morphism `a + bε ↦ φ a + φ b ε` between the objects `CommAlgCat.dualNumber`: this is
`CommAlgCat.dualNumberBaseChange φ`. These are the values of `CommAlgCat.dualNumberFunctor` on
morphisms (`CommAlgCat.dualNumberFunctor_map`), so the identity and composition laws are
`Functor.map_id` and `Functor.map_comp` for that functor. Exposed, like the functor. -/
@[expose]
noncomputable def dualNumberMap (φ : A ⟶ A') : dualNumber A ⟶ dualNumber A' :=
  dualNumberBaseChange φ

variable (R) in
/-- The dual-number functor `A ↦ dualNumber A` on commutative `R`-algebras. Exposed so that its
values are `dualNumber A` and `dualNumberMap φ` definitionally. The lemma `dualNumberFunctor_map` is
not a `simp` lemma, so that `simp` can use the functor laws. -/
@[expose, simps obj, simps -isSimp map]
noncomputable def dualNumberFunctor : CommAlgCat.{u} R ⥤ CommAlgCat.{u} R where
  obj A := dualNumber A
  map φ := dualNumberMap φ
  map_id _ := dualNumberBaseChange_id
  map_comp φ ψ := (dualNumberBaseChange_comp φ ψ).symm

variable (R) in
/-- The projections `π_A : A[ε] → A`, natural in `A`. -/
@[expose, simps]
noncomputable def dualNumberFunctorFst : dualNumberFunctor R ⟶ 𝟭 (CommAlgCat.{u} R) where
  app A := dualNumberFst A
  naturality _ _ φ := dualNumberBaseChange_fst φ

/-! ### The dual numbers as a separate object -/

variable (A) in
/-- The isomorphism of the object `CommAlgCat.dualNumber A` with the algebra of dual numbers. -/
noncomputable def dualNumberEquiv : dualNumber A ≃ₐ[R] DualNumber A :=
  AlgEquiv.refl

variable (A) in
/-- The inclusion of `A` in its dual numbers, as a morphism of algebras. -/
noncomputable def dualNumberInl : A ⟶ dualNumber A :=
  sqZeroExtInl A A

/-- The element `ε` of the object `CommAlgCat.dualNumber A`. -/
noncomputable def dualNumberEps (A : CommAlgCat.{u} R) : dualNumber A :=
  (dualNumberEquiv A).symm DualNumber.eps

-- The next eight lemmas are proved from the definitions above. The remaining ones are deduced from
-- these eight and from the fact that `dualNumberEquiv A` is an isomorphism of algebras.

/-- An element of `A` corresponds to a dual number without `ε`-coefficient. -/
@[simp]
lemma dualNumberEquiv_dualNumberInl (a : A) :
    dualNumberEquiv A ((dualNumberInl A).hom a) = inl a := (rfl)

/-- The element `ε` corresponds to `DualNumber.eps`. -/
@[simp]
lemma dualNumberEquiv_dualNumberEps : dualNumberEquiv A (dualNumberEps A) = DualNumber.eps :=
  (dualNumberEquiv A).apply_symm_apply _

/-- The reduction modulo `ε` is the first component. -/
@[simp]
lemma fst_dualNumberEquiv (z : dualNumber A) :
    (dualNumberEquiv A z).fst = (dualNumberFst A).hom z := (rfl)

/-- The inclusion of `A` in its dual numbers is a section of the reduction modulo `ε`. -/
@[reassoc (attr := simp)]
lemma dualNumberInl_comp_dualNumberFst : dualNumberInl A ≫ dualNumberFst A = 𝟙 A :=
  sqZeroExtInl_fst

/-- `dualNumberMap φ` restricts to `φ` on the copies of `A` and `A'`. -/
@[reassoc (attr := simp)]
lemma dualNumberInl_comp_dualNumberMap (φ : A ⟶ A') :
    dualNumberInl A ≫ dualNumberMap φ = φ ≫ dualNumberInl A' :=
  sqZeroExtInl_dualNumberBaseChange φ

/-- `dualNumberMap φ` lies over `φ`. -/
@[reassoc (attr := simp)]
lemma dualNumberMap_comp_dualNumberFst (φ : A ⟶ A') :
    dualNumberMap φ ≫ dualNumberFst A' = dualNumberFst A ≫ φ :=
  dualNumberBaseChange_fst φ

/-- `dualNumberMap φ` maps `ε` to `ε`. -/
@[simp]
lemma dualNumberMap_dualNumberEps (φ : A ⟶ A') :
    (dualNumberMap φ).hom (dualNumberEps A) = dualNumberEps A' :=
  AlgHom.dualNumberMap_eps φ.hom

variable (R) in
/-- Over the base ring itself, the inclusion in the dual numbers is the structure map. -/
lemma dualNumberInl_hom_toRingHom_eq_algebraMap :
    (dualNumberInl (.of R R)).hom.toRingHom = algebraMap R (dualNumber (.of R R)) := (rfl)

/-- `dualNumberMap φ` maps an element `a` of `A` to `φ a`. -/
@[simp]
lemma dualNumberMap_dualNumberInl (φ : A ⟶ A') (a : A) :
    (dualNumberMap φ).hom ((dualNumberInl A).hom a) = (dualNumberInl A').hom (φ.hom a) :=
  ConcreteCategory.congr_hom (dualNumberInl_comp_dualNumberMap φ) a

/-- `ε` has square zero. -/
@[simp]
lemma dualNumberEps_mul_dualNumberEps : dualNumberEps A * dualNumberEps A = 0 :=
  (dualNumberEquiv A).injective (by simp)

/-- The reduction modulo `ε` of an element of `A` is this element. -/
@[simp]
lemma dualNumberFst_dualNumberInl (a : A) :
    (dualNumberFst A).hom ((dualNumberInl A).hom a) = a := by
  rw [← fst_dualNumberEquiv, dualNumberEquiv_dualNumberInl, fst_inl]

/-- The reduction modulo `ε` kills `ε`. -/
@[simp]
lemma dualNumberFst_dualNumberEps : (dualNumberFst A).hom (dualNumberEps A) = 0 := by
  rw [← fst_dualNumberEquiv, dualNumberEquiv_dualNumberEps, DualNumber.fst_eps]

/-- A dual number is the sum of its reduction and `ε` times its coefficient of `ε`. -/
lemma dualNumberInl_dualNumberFst_add (z : dualNumber A) :
    (dualNumberInl A).hom ((dualNumberFst A).hom z) +
      dualNumberEps A * (dualNumberInl A).hom (dualNumberEquiv A z).snd = z :=
  (dualNumberEquiv A).injective (by ext <;> simp)

/-- The elements `a` and `b` of `A` are determined by the dual number `a + ε b`. -/
@[simp]
lemma dualNumberInl_add_dualNumberEps_mul_inj {a b a' b' : A} :
    (dualNumberInl A).hom a + dualNumberEps A * (dualNumberInl A).hom b =
      (dualNumberInl A).hom a' + dualNumberEps A * (dualNumberInl A).hom b' ↔ a = a' ∧ b = b' := by
  simp [← (dualNumberEquiv A).injective.eq_iff, TrivSqZeroExt.ext_iff]

/-- A dual number reduces to zero exactly when it is a multiple of `ε`. -/
lemma dualNumberFst_eq_zero_iff {z : dualNumber A} :
    (dualNumberFst A).hom z = 0 ↔ dualNumberEps A ∣ z := by
  rw [← map_dvd_iff (dualNumberEquiv A), dualNumberEquiv_dualNumberEps,
    ← DualNumber.fst_eq_zero_iff_eps_dvd, fst_dualNumberEquiv]

/-- A dual number is killed by `ε` exactly when it is a multiple of `ε`. -/
lemma dualNumberEps_mul_eq_zero_iff {z : dualNumber A} :
    dualNumberEps A * z = 0 ↔ dualNumberEps A ∣ z := by
  rw [← map_dvd_iff (dualNumberEquiv A), dualNumberEquiv_dualNumberEps,
    ← DualNumber.eps_mul_eq_zero_iff_eps_dvd, ← (dualNumberEquiv A).injective.eq_iff]
  simp

end DualNumber

end CommAlgCat
