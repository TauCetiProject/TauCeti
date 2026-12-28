/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Adjunction
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
public import TauCeti.CategoryTheory.Monoidal.Braided.Adjunction

import Mathlib.CategoryTheory.Adjunction.FullyFaithful

/-!
# Change of rings and tensor products of modules

Extension and restriction of scalars along a morphism of commutative rings are compatible with the
symmetric braiding on module categories (`TauCeti.ModuleCat.restrictScalarsLaxBraided`,
`TauCeti.ModuleCat.extendScalarsBraided`).

For a morphism `f : A →+* P` and a `P`-module `M`, tensoring an extension of scalars with `M`
over `P` is tensoring with `M` over `A`: `M ⊗[P] (P ⊗[A] X) ≅ M ⊗[A] X`, naturally in the
`A`-module `X` (`ModuleCat.extendScalarsCompTensorLeftIso`). This computes `Tor` over `A` by a
projective resolution over `P` after a flat extension of scalars. With the factors swapped, it is
natural in both modules (`ModuleCat.extendScalarsTensorIso`). Specializing to
`M = 𝟙_ (ModuleCat P)` identifies extension followed by restriction of scalars with tensoring by
`P` over `A` (`ModuleCat.extendScalarsCompRestrictScalarsIso`). When restriction of scalars along
`f` is full, the counit `P ⊗[A] M₂ ⟶ M₂` is an isomorphism, so restriction of scalars preserves
binary tensor products (`ModuleCat.isIso_laxMonoidal_μ_restrictScalars`).

For a morphism `f : R →+* S` of commutative rings, `ModuleCat.extendScalars_ε_apply` and
`ModuleCat.extendScalars_μ_tmul` record the elementwise action of the monoidal unit and tensorator
of `ModuleCat.extendScalars f`.
-/

public section

open CategoryTheory MonoidalCategory

namespace TauCeti.ModuleCat

universe u

noncomputable section

variable {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)

/-- Restriction of scalars between module categories preserves the symmetric braiding. -/
instance restrictScalarsLaxBraided : (_root_.ModuleCat.restrictScalars f).LaxBraided where
  braided _ _ := _root_.ModuleCat.MonoidalCategory.tensor_ext fun _ _ ↦ rfl

/-- Extension of scalars between module categories preserves the symmetric braiding. -/
instance extendScalarsBraided : (_root_.ModuleCat.extendScalars f).Braided :=
  (_root_.ModuleCat.extendRestrictScalarsAdj f).leftAdjointBraided

end

end TauCeti.ModuleCat

namespace ModuleCat

open scoped TensorProduct ChangeOfRings

universe u

variable {A P : Type u} [CommRing A] [CommRing P] (f : A →+* P)

/-- The `A`-linear equivalence `M ⊗[P] (P ⊗[A] X) ≃ M ⊗[A] X`, `m ⊗ (s ⊗ x) ↦ (s • m) ⊗ x`,
where `A` acts through `f`. -/
private noncomputable def tensorExtendScalarsLinearEquiv (M : ModuleCat.{u} P)
    (X : ModuleCat.{u} A) :
    (restrictScalars f).obj (M ⊗ (extendScalars f).obj X) ≃ₗ[A]
      ((restrictScalars f).obj M ⊗ X : ModuleCat A) :=
  letI := f.toAlgebra
  letI : Module A M := Module.compHom M f
  haveI : IsScalarTower A P M := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  (TensorProduct.AlgebraTensorModule.cancelBaseChange A P P M X).restrictScalars A

/-- **Projection formula for extension of scalars.** For `f : A →+* P` and a `P`-module `M`,
`M ⊗[P] (P ⊗[A] X) ≅ M ⊗[A] X` as `A`-modules, naturally in the `A`-module `X`; it sends
`m ⊗ (s ⊗ x)` to `(s • m) ⊗ x`. -/
noncomputable def extendScalarsCompTensorLeftIso (M : ModuleCat.{u} P) :
    extendScalars.{u, u, u} f ⋙ tensorLeft M ⋙ restrictScalars.{u} f ≅
      tensorLeft ((restrictScalars f).obj M) :=
  (NatIso.ofComponents (fun X ↦ (tensorExtendScalarsLinearEquiv f M X).toModuleIso.symm)
    fun _ ↦ by apply MonoidalCategory.tensor_ext; intros; rfl).symm

/-- The forward map of `extendScalarsCompTensorLeftIso` sends `m ⊗ (s ⊗ x)` to `(s • m) ⊗ x`. -/
@[simp]
theorem extendScalarsCompTensorLeftIso_hom_app_tmul (M : ModuleCat.{u} P) (X : ModuleCat.{u} A)
    (m : M) (s : P) (x : X) :
    (Hom.hom : ((restrictScalars f).obj (M ⊗ (extendScalars f).obj X) ⟶
        (restrictScalars f).obj M ⊗ X) → _) ((extendScalarsCompTensorLeftIso f M).hom.app X)
        (TensorProduct.tmul P (M := M) (N := (extendScalars f).obj X) m (s ⊗ₜ[A, f] x)) =
      TensorProduct.tmul A (M := (restrictScalars f).obj M) (N := X) (s • m) x :=
  (rfl)

/-- The inverse of `extendScalarsCompTensorLeftIso` sends `m ⊗ x` to `m ⊗ (1 ⊗ x)`. -/
@[simp]
theorem extendScalarsCompTensorLeftIso_inv_app_tmul (M : ModuleCat.{u} P) (X : ModuleCat.{u} A)
    (m : (restrictScalars f).obj M) (x : X) :
    (Hom.hom : ((restrictScalars f).obj M ⊗ X ⟶
        (restrictScalars f).obj (M ⊗ (extendScalars f).obj X)) → _)
        ((extendScalarsCompTensorLeftIso f M).inv.app X)
        (TensorProduct.tmul A (M := (restrictScalars f).obj M) (N := X) m x) =
      TensorProduct.tmul P (M := M) (N := (extendScalars f).obj X) m ((1 : P) ⊗ₜ[A, f] x) :=
  (rfl)

/-- The inverse of `extendScalarsCompTensorLeftIso` is natural in the `P`-module. -/
@[reassoc]
theorem extendScalarsCompTensorLeftIso_inv_app_naturality {M M' : ModuleCat.{u} P} (g : M ⟶ M')
    (X : ModuleCat.{u} A) :
    (restrictScalars f).map g ▷ X ≫ (extendScalarsCompTensorLeftIso f M').inv.app X =
      (extendScalarsCompTensorLeftIso f M).inv.app X ≫
        (restrictScalars f).map (g ▷ (extendScalars f).obj X) := by
  -- both composites send `m ⊗ x` to `g m ⊗ (1 ⊗ x)`
  apply MonoidalCategory.tensor_ext
  intros
  rfl

/-- The isomorphism `extendScalarsCompTensorLeftIso` is natural in the `P`-module. -/
@[reassoc]
theorem extendScalarsCompTensorLeftIso_hom_app_naturality {M M' : ModuleCat.{u} P} (g : M ⟶ M')
    (X : ModuleCat.{u} A) :
    (extendScalarsCompTensorLeftIso f M).hom.app X ≫ (restrictScalars f).map g ▷ X =
      (restrictScalars f).map (g ▷ (extendScalars f).obj X) ≫
        (extendScalarsCompTensorLeftIso f M').hom.app X := by
  -- `e` is the component of the isomorphism at `X`, with the composite functor in its source
  -- written out, so that `Iso.inv_comp_eq` and `Iso.eq_comp_inv` apply
  let e (M : ModuleCat.{u} P) : (restrictScalars f).obj (M ⊗ (extendScalars f).obj X) ≅
      (restrictScalars f).obj M ⊗ X := (extendScalarsCompTensorLeftIso f M).app X
  have h : (restrictScalars f).map g ▷ X ≫ (e M').inv =
      (e M).inv ≫ (restrictScalars f).map (g ▷ (extendScalars f).obj X) :=
    extendScalarsCompTensorLeftIso_inv_app_naturality f g X
  have h' := (Iso.inv_comp_eq _).1 h.symm
  rw [← Category.assoc, Iso.eq_comp_inv] at h'
  exact h'.symm

/-- The isomorphism `X ⊗[A] N ≅ (P ⊗[A] X) ⊗[P] N` for fixed `X` and `N`: the inverse of
`extendScalarsCompTensorLeftIso`, with the factors swapped by the braidings. -/
private noncomputable def tensorIsoExtendScalarsTensor (X : ModuleCat.{u} A) (N : ModuleCat.{u} P) :
    X ⊗ (restrictScalars f).obj N ≅ (restrictScalars f).obj ((extendScalars f).obj X ⊗ N) :=
  -- the component at `X`, with the composite functor in its source written out
  let e : (restrictScalars f).obj (N ⊗ (extendScalars f).obj X) ≅ (restrictScalars f).obj N ⊗ X :=
    (extendScalarsCompTensorLeftIso f N).app X
  β_ _ _ ≪≫ e.symm ≪≫ (restrictScalars f).mapIso (β_ _ _)

/-- **Projection formula for extension of scalars**, natural in both modules. For `f : A →+* P`, an
`A`-module `X` and a `P`-module `N`, there is an isomorphism `(P ⊗[A] X) ⊗[P] N ≅ X ⊗[A] N` of
`A`-modules, sending `(s ⊗ x) ⊗ n` to `x ⊗ (s • n)`. It is `extendScalarsCompTensorLeftIso` with the
factors swapped by the braidings. -/
noncomputable def extendScalarsTensorIso :
    (extendScalars.{u, u, u} f).prod (𝟭 (ModuleCat.{u} P)) ⋙ tensor _ ⋙ restrictScalars.{u} f ≅
      (𝟭 (ModuleCat.{u} A)).prod (restrictScalars.{u} f) ⋙ tensor _ :=
  (NatIso.ofComponents (fun X ↦ tensorIsoExtendScalarsTensor f X.1 X.2)
    -- for `g : X ⟶ X'` and `h : N ⟶ N'`, both composites send `x ⊗ n` to `(1 ⊗ g x) ⊗ h n`
    fun _ ↦ by apply MonoidalCategory.tensor_ext; intros; rfl).symm

/-- The inverse of `extendScalarsTensorIso` sends `x ⊗ n` to `(1 ⊗ x) ⊗ n`. -/
@[simp]
theorem extendScalarsTensorIso_inv_app_tmul (X : ModuleCat.{u} A) (N : ModuleCat.{u} P) (x : X)
    (n : (restrictScalars f).obj N) :
    (Hom.hom : (X ⊗ (restrictScalars f).obj N ⟶
        (restrictScalars f).obj ((extendScalars f).obj X ⊗ N)) → _)
        ((extendScalarsTensorIso f).inv.app (X, N))
        (TensorProduct.tmul A (M := X) (N := (restrictScalars f).obj N) x n) =
      TensorProduct.tmul P (M := (extendScalars f).obj X) (N := N) ((1 : P) ⊗ₜ[A, f] x) n :=
  (rfl)

/-- The isomorphism `extendScalarsTensorIso` sends `(s ⊗ x) ⊗ n` to `x ⊗ (s • n)`. -/
@[simp]
theorem extendScalarsTensorIso_hom_app_tmul (X : ModuleCat.{u} A) (N : ModuleCat.{u} P) (s : P)
    (x : X) (n : N) :
    (Hom.hom : ((restrictScalars f).obj ((extendScalars f).obj X ⊗ N) ⟶
        X ⊗ (restrictScalars f).obj N) → _) ((extendScalarsTensorIso f).hom.app (X, N))
        (TensorProduct.tmul P (M := (extendScalars f).obj X) (N := N) (s ⊗ₜ[A, f] x) n) =
      TensorProduct.tmul A (M := X) (N := (restrictScalars f).obj N) x (s • n) :=
  (rfl)

/-- **Extension followed by restriction of scalars is tensoring with the target ring.** For
`f : A →+* P`, `extendScalars f ⋙ restrictScalars f` is naturally isomorphic to left tensoring
with `(restrictScalars f).obj (𝟙_ (ModuleCat P))`, sending `s ⊗ x` to `s ⊗ x`. -/
noncomputable def extendScalarsCompRestrictScalarsIso :
    extendScalars.{u, u, u} f ⋙ restrictScalars.{u} f ≅
      tensorLeft ((restrictScalars f).obj (𝟙_ (ModuleCat.{u} P))) :=
  Functor.isoWhiskerLeft (extendScalars f)
    ((Functor.leftUnitor (restrictScalars f)).symm ≪≫
      Functor.isoWhiskerRight (MonoidalCategory.leftUnitorNatIso (ModuleCat.{u} P)).symm
        (restrictScalars f)) ≪≫
    extendScalarsCompTensorLeftIso f (𝟙_ (ModuleCat.{u} P))

-- The carrier of `(restrictScalars f).obj (𝟙_ (ModuleCat.{u} P))` is definitionally `P`
-- (`𝟙_ (ModuleCat.{u} P)` is `ModuleCat.of P P` and `restrictScalars` leaves the carrier
-- unchanged), with `P`-action given by multiplication on `P`.
private lemma smul_one_unit (s : P) :
    (s • (1 : P) : (restrictScalars f).obj (𝟙_ (ModuleCat.{u} P))) =
      (s : (restrictScalars f).obj (𝟙_ (ModuleCat.{u} P))) :=
  mul_one s

/-- The forward map of `extendScalarsCompRestrictScalarsIso` sends `s ⊗ x` to `s ⊗ x`. -/
@[simp]
theorem extendScalarsCompRestrictScalarsIso_hom_app_tmul (X : ModuleCat.{u} A)
    (s : P) (x : X) :
    (Hom.hom : ((restrictScalars f).obj ((extendScalars f).obj X) ⟶
        (restrictScalars f).obj (𝟙_ (ModuleCat.{u} P)) ⊗ X) → _)
        ((extendScalarsCompRestrictScalarsIso f).hom.app X) (s ⊗ₜ[A, f] x) =
      TensorProduct.tmul A (M := (restrictScalars f).obj (𝟙_ (ModuleCat.{u} P))) (N := X)
        (s : (restrictScalars f).obj (𝟙_ (ModuleCat.{u} P))) x := by
  have hhom : ((extendScalarsCompRestrictScalarsIso f).hom.app X :
      (restrictScalars f).obj ((extendScalars f).obj X) ⟶
        (restrictScalars f).obj (𝟙_ (ModuleCat.{u} P)) ⊗ X) =
      (restrictScalars f).map (λ_ ((extendScalars f).obj X)).inv ≫
        (extendScalarsCompTensorLeftIso f (𝟙_ (ModuleCat.{u} P))).hom.app X := by
    dsimp [extendScalarsCompRestrictScalarsIso]
    rw [Category.id_comp, MonoidalCategory.leftUnitorNatIso_inv_app]
  calc
    (Hom.hom : ((restrictScalars f).obj ((extendScalars f).obj X) ⟶
        (restrictScalars f).obj (𝟙_ (ModuleCat.{u} P)) ⊗ X) → _)
        ((extendScalarsCompRestrictScalarsIso f).hom.app X) (s ⊗ₜ[A, f] x)
      = ((extendScalarsCompTensorLeftIso f (𝟙_ (ModuleCat.{u} P))).hom.app X)
          (((restrictScalars f).map (λ_ ((extendScalars f).obj X)).inv) (s ⊗ₜ[A, f] x)) :=
        (congrArg (fun g ↦ g.hom (s ⊗ₜ[A, f] x)) hhom).trans (ModuleCat.comp_apply _ _ _)
    _ = ((extendScalarsCompTensorLeftIso f (𝟙_ (ModuleCat.{u} P))).hom.app X)
          (TensorProduct.tmul P (M := 𝟙_ (ModuleCat.{u} P)) (N := (extendScalars f).obj X)
            (1 : P) (s ⊗ₜ[A, f] x)) :=
        congrArg ((extendScalarsCompTensorLeftIso f (𝟙_ (ModuleCat.{u} P))).hom.app X)
          ((restrictScalars.map_apply f (λ_ ((extendScalars f).obj X)).inv (s ⊗ₜ[A, f] x)).trans
            (MonoidalCategory.leftUnitor_inv_apply (M := (extendScalars f).obj X) (s ⊗ₜ[A, f] x)))
    _ = TensorProduct.tmul A (M := (restrictScalars f).obj (𝟙_ (ModuleCat.{u} P))) (N := X)
          (s • (1 : P)) x :=
        extendScalarsCompTensorLeftIso_hom_app_tmul f (𝟙_ (ModuleCat.{u} P)) X (1 : P) s x
    _ = TensorProduct.tmul A (M := (restrictScalars f).obj (𝟙_ (ModuleCat.{u} P))) (N := X)
          (s : (restrictScalars f).obj (𝟙_ (ModuleCat.{u} P))) x := by
        rw [smul_one_unit]

/-- The inverse of `extendScalarsCompRestrictScalarsIso` sends `s ⊗ x` to `s ⊗ x`. -/
@[simp]
theorem extendScalarsCompRestrictScalarsIso_inv_app_tmul (X : ModuleCat.{u} A)
    (s : (restrictScalars f).obj (𝟙_ (ModuleCat.{u} P))) (x : X) :
    (Hom.hom : ((restrictScalars f).obj (𝟙_ (ModuleCat.{u} P)) ⊗ X ⟶
        (restrictScalars f).obj ((extendScalars f).obj X)) → _)
        ((extendScalarsCompRestrictScalarsIso f).inv.app X)
        (TensorProduct.tmul A (M := (restrictScalars f).obj (𝟙_ (ModuleCat.{u} P))) (N := X) s x) =
      (s : P) ⊗ₜ[A, f] x := by
  have hinv : ((extendScalarsCompRestrictScalarsIso f).inv.app X :
      (restrictScalars f).obj (𝟙_ (ModuleCat.{u} P)) ⊗ X ⟶
        (restrictScalars f).obj ((extendScalars f).obj X)) =
      (extendScalarsCompTensorLeftIso f (𝟙_ (ModuleCat.{u} P))).inv.app X ≫
        (restrictScalars f).map (λ_ ((extendScalars f).obj X)).hom := by
    dsimp [extendScalarsCompRestrictScalarsIso]
    rw [Category.comp_id, MonoidalCategory.leftUnitorNatIso_hom_app]
  -- View `s` in the definitionally equal carrier `P` of
  -- `(restrictScalars f).obj (𝟙_ (ModuleCat P))`.
  let s' : P := s
  have hstep₁ :
      ((extendScalarsCompRestrictScalarsIso f).inv.app X :
          (restrictScalars f).obj (𝟙_ (ModuleCat.{u} P)) ⊗ X ⟶
            (restrictScalars f).obj ((extendScalars f).obj X))
        (TensorProduct.tmul A (M := (restrictScalars f).obj (𝟙_ (ModuleCat.{u} P))) (N := X) s x) =
      ((restrictScalars f).map (λ_ ((extendScalars f).obj X)).hom)
        (TensorProduct.tmul P (M := 𝟙_ (ModuleCat.{u} P)) (N := (extendScalars f).obj X)
          s ((1 : P) ⊗ₜ[A, f] x)) :=
    (congrArg (fun g ↦ g.hom (TensorProduct.tmul A
      (M := (restrictScalars f).obj (𝟙_ (ModuleCat.{u} P))) (N := X) s x)) hinv).trans
      ((ModuleCat.comp_apply _ _ _).trans
        (congrArg ((restrictScalars f).map (λ_ ((extendScalars f).obj X)).hom)
          (extendScalarsCompTensorLeftIso_inv_app_tmul f (𝟙_ (ModuleCat.{u} P)) X s x)))
  have hstep₂ :
      ((restrictScalars f).map (λ_ ((extendScalars f).obj X)).hom)
        (TensorProduct.tmul P (M := 𝟙_ (ModuleCat.{u} P)) (N := (extendScalars f).obj X)
          s ((1 : P) ⊗ₜ[A, f] x)) =
      s' ⊗ₜ[A, f] x :=
    (restrictScalars.map_apply f (λ_ ((extendScalars f).obj X)).hom _).trans
      ((MonoidalCategory.leftUnitor_hom_apply (M := (extendScalars f).obj X) s'
          ((1 : P) ⊗ₜ[A, f] x)).trans
        ((ExtendScalars.smul_tmul f s' 1 x).trans (by rw [mul_one])))
  exact hstep₁.trans hstep₂

/-- When restriction of scalars along `f : A →+* P` is full, for instance when `f` is surjective or
a localization, it preserves binary tensor products: the lax monoidal comparison
`M₁ ⊗[A] M₂ ⟶ M₁ ⊗[P] M₂` is an isomorphism. -/
instance isIso_laxMonoidal_μ_restrictScalars [(restrictScalars.{u} f).Full]
    (M₁ M₂ : ModuleCat.{u} P) :
    IsIso (Functor.LaxMonoidal.μ (restrictScalars.{u} f) M₁ M₂) := by
  have h : Functor.LaxMonoidal.μ (restrictScalars.{u} f) M₁ M₂ =
      (extendScalarsCompTensorLeftIso f M₁).inv.app ((restrictScalars f).obj M₂) ≫
        (restrictScalars.{u} f).map (M₁ ◁ (extendRestrictScalarsAdj f).counit.app M₂) := by
    refine MonoidalCategory.tensor_ext fun m₁ m₂ ↦ ?_
    simp only [hom_comp, LinearMap.comp_apply]
    -- `tensor_ext` exposes `ModuleCat` tensor products; `erw` evaluates `restrictScalars.map` and
    -- the counit on `1 ⊗ₜ m₂`, after which both sides reduce definitionally to `m₁ ⊗ₜ m₂`.
    erw [restrictScalars.map_apply, MonoidalCategory.whiskerLeft_apply,
      extendRestrictScalarsAdj_counit_app_apply_one_tmul]
    rfl
  rw [h]
  infer_instance

section Monoidal

variable {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)

/-- The monoidal unit `Functor.LaxMonoidal.ε (extendScalars f)` sends `s : S` to `s ⊗ₜ 1`. -/
@[simp]
theorem extendScalars_ε_apply (s : S) :
    Functor.LaxMonoidal.ε (extendScalars.{u, u, u} f) s = s ⊗ₜ[R, f] (1 : R) :=
  letI := f.toAlgebra
  (ConcreteCategory.congr_hom (extendScalars_ε f) s).trans
    (TensorProduct.AlgebraTensorModule.rid_symm_apply R S s)

/-- On pure tensors, the tensorator `Functor.LaxMonoidal.μ (extendScalars f)` sends
`(s₁ ⊗ₜ m₁) ⊗ₜ (s₂ ⊗ₜ m₂)` to `(s₁ * s₂) ⊗ₜ (m₁ ⊗ₜ m₂)`. -/
@[simp]
theorem extendScalars_μ_tmul (M₁ M₂ : ModuleCat.{u} R) (s₁ s₂ : S) (m₁ : M₁) (m₂ : M₂) :
    Functor.LaxMonoidal.μ (extendScalars.{u, u, u} f) M₁ M₂
        (TensorProduct.tmul S (M := (extendScalars f).obj M₁) (N := (extendScalars f).obj M₂)
          (s₁ ⊗ₜ[R, f] m₁) (s₂ ⊗ₜ[R, f] m₂)) =
      (s₁ * s₂) ⊗ₜ[R, f] (TensorProduct.tmul R (M := M₁) (N := M₂) m₁ m₂ : ↑(M₁ ⊗ M₂)) :=
  letI := f.toAlgebra
  (ConcreteCategory.congr_hom (extendScalars_μ f M₁ M₂) _).trans
    (TensorProduct.AlgebraTensorModule.distribBaseChange_symm_tmul R S m₁ m₂ s₁ s₂)

end Monoidal

end ModuleCat
