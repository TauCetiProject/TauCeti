/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FiniteEtale.Basic
import TauCeti.AlgebraicGeometry.FiniteEtale.Limits

/-!
# Rational points of finite étale schemes over a separably closed field

By full faithfulness of the sections functor, closed immersions correspond to injections
(`isClosedImmersion_iff_postcomp_injective`). Testing multiplication on the product gives
`closedImmersionEquiv`, the corresponding bijection for monoid schemes, including group schemes.
-/

public section

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open scoped MonObj

universe u

namespace TauCeti.FiniteEtaleScheme

variable {K : Type u} [Field K] [IsSepClosed K]

variable (X Y : FiniteEtaleScheme (Spec (.of K)))

/-- For finite étale schemes over a separably closed field, a map
is a closed immersion exactly when it is injective on rational points. -/
theorem isClosedImmersion_iff_postcomp_injective (f : X.obj ⟶ Y.obj) :
    IsClosedImmersion f.left ↔
      Function.Injective (fun x : 𝟙_ (Over (Spec (.of K))) ⟶ X.obj ↦ x ≫ f) := by
  constructor
  · intro h x y he
    exact (Over.mono_of_mono_left f).right_cancellation _ _ he
  · intro h
    let i : X ⟶ Y := ObjectProperty.homMk f
    let F := (finiteEtaleSchemeProperty (Spec (.of K))).ι ⋙
      coyoneda.obj (Opposite.op (𝟙_ (Over (Spec (.of K)))))
    have : F.Faithful := (fullyFaithfulSections K).faithful
    -- F.map i postcomposes sections with the underlying map f.
    have : Mono i := F.mono_of_mono_map ((CategoryTheory.mono_iff_injective (F.map i)).mpr h)
    exact isClosedImmersion_hom_left i

variable [MonObj X.obj] [MonObj Y.obj]

/-- A morphism of finite étale schemes with monoid structures over a separably closed
field is a monoid morphism if it preserves the operations on rational points. -/
theorem isMonHom_of_postcomp (f : X.obj ⟶ Y.obj)
    (φ : (𝟙_ (Over (Spec (.of K))) ⟶ X.obj) →* (𝟙_ (Over (Spec (.of K))) ⟶ Y.obj))
    (h : ∀ x : 𝟙_ (Over (Spec (.of K))) ⟶ X.obj, x ≫ f = φ x) :
    IsMonHom f where
  one_hom := by rw [one_eq_one, one_eq_one, h, map_one]
  mul_hom := by
    -- The full subcategory uses the product in Over as its tensor product.
    apply (postcomp_bijective (X ⊗ X) Y).injective
    funext z
    simp [mul_eq_mul, ← Category.assoc, comp_mul, h]

/-- Closed immersions of finite étale monoid schemes over a separably closed field
correspond to injective monoid homomorphisms on rational points. -/
noncomputable def closedImmersionEquiv :
    {f : X.obj ⟶ Y.obj // IsMonHom f ∧ IsClosedImmersion f.left} ≃
      {φ : (𝟙_ (Over (Spec (.of K))) ⟶ X.obj) →* (𝟙_ (Over (Spec (.of K))) ⟶ Y.obj) //
        Function.Injective φ} :=
  Equiv.ofBijective (fun f ↦
    have := f.property.1
    ⟨IsMonHom.monoidHom f.val _, by
      simpa only [Function.Injective, IsMonHom.monoidHom_apply] using
        (isClosedImmersion_iff_postcomp_injective X Y f.val).mp f.property.2⟩) <| by
    constructor
    · intro f g e
      apply Subtype.ext
      apply (postcomp_bijective X Y).injective
      funext x
      simpa only [IsMonHom.monoidHom_apply] using DFunLike.congr_fun (congrArg Subtype.val e) x
    · rintro ⟨φ, hφ⟩
      obtain ⟨f, hf⟩ := (postcomp_bijective X Y).surjective φ
      refine ⟨⟨f, isMonHom_of_postcomp X Y f φ (congrFun hf),
        (isClosedImmersion_iff_postcomp_injective X Y f).mpr
          ((congrArg Function.Injective hf).mpr hφ)⟩, Subtype.ext (MonoidHom.ext ?_)⟩
      intro x
      rw [IsMonHom.monoidHom_apply]
      exact congrFun hf x

/-- The homomorphism on points acts by postcomposition. -/
@[simp]
theorem closedImmersionEquiv_apply
    (f : {f : X.obj ⟶ Y.obj // IsMonHom f ∧ IsClosedImmersion f.left})
    (x : 𝟙_ (Over (Spec (.of K))) ⟶ X.obj) :
    (closedImmersionEquiv X Y f).val x = x ≫ f.val := by
  have := f.property.1
  exact IsMonHom.monoidHom_apply f.val _ x

/-- The closed immersion lifting an injection induces that injection on points. -/
@[simp]
theorem comp_closedImmersionEquiv_symm_val
    (φ : {φ : (𝟙_ (Over (Spec (.of K))) ⟶ X.obj) →* (𝟙_ (Over (Spec (.of K))) ⟶ Y.obj) //
      Function.Injective φ}) (x : 𝟙_ (Over (Spec (.of K))) ⟶ X.obj) :
    x ≫ ((closedImmersionEquiv X Y).symm φ).val = φ.val x := by
  rw [← closedImmersionEquiv_apply X Y, Equiv.apply_symm_apply]

end TauCeti.FiniteEtaleScheme
