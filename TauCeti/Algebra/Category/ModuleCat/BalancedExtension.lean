/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.RestrictScalars
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Extension
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.CategoryTheory.Adjunction.Unique

import TauCeti.Algebra.Module.LinearMap.CompHom
import TauCeti.Algebra.Ring.Prod
import TauCeti.RingTheory.Idempotents.Module

/-!
# Extension of scalars along a ring homomorphism of noncommutative rings, as a functor

For a ring homomorphism `f : R →+* S` of possibly noncommutative rings, the balanced extension of
scalars `P ↦ S ⊗_R P` of `TauCeti.BalancedExtension` is an additive functor
`ModuleCat R ⥤ ModuleCat S`, left adjoint to Mathlib's restriction of scalars
`ModuleCat.restrictScalars f`. When `R` and `S` are commutative it is therefore isomorphic to
Mathlib's `ModuleCat.extendScalars f`, by `s ⊗ p ↦ s ⊗ₜ p`.

## Main definitions

* `TauCeti.BalancedExtension.functor f`: the functor `ModuleCat R ⥤ ModuleCat S`.
* `TauCeti.BalancedExtension.adjunction f`: extension of scalars is left adjoint to
  restriction of scalars.
* `TauCeti.BalancedExtension.functorCongr h`: extension along equal ring homomorphisms.
* `TauCeti.BalancedExtension.functorId`: extension along the identity ring homomorphism.
* `TauCeti.BalancedExtension.functorComp f g`: extension along `g ∘ f` is extension along `f`
  followed by extension along `g`.
* `TauCeti.BalancedExtension.functorCompCongr`: coherence across a commutative square.
* `TauCeti.BalancedExtension.functorRingEquivIso`: extension along a ring equivalence agrees with
  restriction of scalars along its inverse.
* `TauCeti.BalancedExtension.extendScalarsIso f`: for commutative rings, the identification with
  `ModuleCat.extendScalars f`.
* `TauCeti.BalancedExtension.restrictScalarsTensorIso f Q P`: for commutative rings, the
  projection formula `Q ⊗_S (S ⊗_R P) ≅ Q ⊗_R P` of `R`-modules, with the scalars of the left side
  restricted along `f`.
* `TauCeti.BalancedExtension` vanishing under annihilators
  (`subsingleton_extendScalars_restrictScalars_of_map_eq_one_of_map_eq_zero`) and `(R × S)`-module
  decomposition (`prodModuleLinearEquiv`).

## Main results

* `TauCeti.BalancedExtension.functor_map_surjective`: along a surjective ring homomorphism,
  every `S`-linear map `S ⊗_R P → S ⊗_R N` with `P` projective is the extension of an `R`-linear
  map `P → N`.

## References

* C. A. Weibel, *The K-book*, Chapter I, §2, pp. 7–8, and Chapter II, §2.8, pp. 12–13.
* Mathlib's `ModuleCat.extendScalars{Id,Comp}` and `ModuleCat.extendScalars_{assoc,id_comp,comp_id}`
  in `Mathlib/Algebra/Category/ModuleCat/ChangeOfRings.lean` (commutative coherence counterpart).
-/

public section

namespace TauCeti.BalancedExtension

open CategoryTheory

universe u u₁ u₂ u₃ u₄ u₅ v

section Ring

variable {R : Type u₁} {S : Type u₂} [Ring R] [Ring S] (f : R →+* S)

/-- Extension of scalars `P ↦ S ⊗_R P` along a ring homomorphism `f : R →+* S`, as a functor
`ModuleCat R ⥤ ModuleCat S`. -/
-- Exposed so that elements of `(functor f).obj P` can be written as tensors in `S ⊗_R P`.
@[expose]
noncomputable def functor : ModuleCat.{v} R ⥤ ModuleCat.{max v u₂} S where
  obj P := ModuleCat.of S (BalancedExtension f P)
  map g := ModuleCat.ofHom (map f g.hom)
  map_id _ := ModuleCat.hom_ext map_id
  map_comp g g' := ModuleCat.hom_ext (map_comp g.hom g'.hom)

@[simp]
theorem functor_obj (P : ModuleCat.{v} R) :
    (functor f).obj P = ModuleCat.of S (BalancedExtension f P) := (rfl)

@[simp]
theorem functor_map_hom {P P' : ModuleCat.{v} R} (g : P ⟶ P') :
    ((functor f).map g).hom = map f g.hom := (rfl)

theorem functor_map_tmul {P P' : ModuleCat.{v} R} (g : P ⟶ P') (s : S) (p : P) :
    (functor f).map g (tmul f s p) = tmul f s (g p) :=
  map_tmul g.hom s p

instance : (functor.{u₁, u₂, v} f).Additive where
  map_add {_ _ g g'} := ModuleCat.hom_ext (map_add g.hom g'.hom)

/-- Morphisms out of an extension of scalars are morphisms into a restriction of scalars: the
categorical form of `TauCeti.BalancedExtension.liftEquiv`. -/
private noncomputable def adjunctionHomEquiv (M : ModuleCat.{max v u₂} R)
    (N : ModuleCat.{max v u₂} S) :
    (ModuleCat.of S (BalancedExtension f M) ⟶ N) ≃ (M ⟶ (ModuleCat.restrictScalars f).obj N) where
  toFun φ := ModuleCat.semilinearMapAddEquiv f M N (φ.hom.comp (includeRight f M))
  invFun ψ := ModuleCat.ofHom (lift ((ModuleCat.semilinearMapAddEquiv f M N).symm ψ))
  left_inv φ := ModuleCat.hom_ext (hom_ext fun p ↦ by
    simp [-ModuleCat.semilinearMapAddEquiv_apply])
  right_inv ψ := by
    ext p
    simp [-ModuleCat.semilinearMapAddEquiv_apply]

private theorem adjunctionHomEquiv_apply {M : ModuleCat.{max v u₂} R}
    {N : ModuleCat.{max v u₂} S} (φ : ModuleCat.of S (BalancedExtension f M) ⟶ N) (m : M) :
    adjunctionHomEquiv f M N φ m = φ (tmul f 1 m) :=
  congrArg φ.hom (includeRight_apply m)

private theorem adjunctionHomEquiv_symm_apply {M : ModuleCat.{max v u₂} R}
    {N : ModuleCat.{max v u₂} S} (ψ : M ⟶ (ModuleCat.restrictScalars f).obj N) (s : S) (m : M) :
    (adjunctionHomEquiv f M N).symm ψ (tmul f s m) = s • ψ m :=
  lift_tmul _ s m

/-- **The universal property of extension of scalars**, as an adjunction: extension of scalars
along `f` is left adjoint to restriction of scalars along `f`. -/
noncomputable def adjunction :
    functor.{u₁, u₂, max v u₂} f ⊣ ModuleCat.restrictScalars.{max v u₂} f :=
  Adjunction.mkOfHomEquiv
    { homEquiv := adjunctionHomEquiv f
      homEquiv_naturality_left_symm g h := ModuleCat.hom_ext (hom_ext fun p ↦
        (adjunctionHomEquiv_symm_apply f (g ≫ h) 1 p).trans
          ((adjunctionHomEquiv_symm_apply f h 1 (g p)).symm.trans
            (congrArg _ (map_tmul g.hom 1 p).symm)))
      homEquiv_naturality_right g h := by
        ext p
        exact (adjunctionHomEquiv_apply f (g ≫ h) p).trans
          (congrArg h (adjunctionHomEquiv_apply f g p).symm) }

@[simp]
theorem adjunction_homEquiv_apply {M : ModuleCat.{max v u₂} R} {N : ModuleCat.{max v u₂} S}
    (φ : (functor f).obj M ⟶ N) (m : M) :
    (adjunction f).homEquiv M N φ m = φ (tmul f 1 m) :=
  adjunctionHomEquiv_apply f φ m

/-- The unit of the adjunction is `m ↦ 1 ⊗ m`. Not `@[simp]`: its left-hand side mentions the
composite functor, which `simp` unfolds. -/
theorem adjunction_unit_app_apply (M : ModuleCat.{max v u₂} R) (m : M) :
    (adjunction f).unit.app M m = tmul f 1 m :=
  adjunctionHomEquiv_apply f (𝟙 _) m

/-- The counit of the adjunction is `s ⊗ n ↦ s • n`. Not `@[simp]`: its left-hand side mentions
the composite functor, which `simp` unfolds. The carrier of `restrictScalars f N` is `N` itself,
but only `R` acts on it, so `n` is read back in `N` to apply the `S`-action. -/
theorem adjunction_counit_app_tmul (N : ModuleCat.{max v u₂} S) (s : S)
    (n : (ModuleCat.restrictScalars f).obj N) :
    (adjunction f).counit.app N (tmul f s n) = s • (show N from n) :=
  adjunctionHomEquiv_symm_apply f (𝟙 _) s n

@[simp]
theorem adjunction_homEquiv_symm_apply_tmul {M : ModuleCat.{max v u₂} R}
    {N : ModuleCat.{max v u₂} S} (ψ : M ⟶ (ModuleCat.restrictScalars f).obj N) (s : S) (m : M) :
    ((adjunction f).homEquiv M N).symm ψ (tmul f s m) = s • ψ m := by
  rw [Adjunction.homEquiv_counit]
  exact (congrArg ((adjunction f).counit.app N) (map_tmul (f := f) ψ.hom s m)).trans
    (adjunction_counit_app_tmul f N s (ψ m))

/-- **Extension of scalars along a surjection is full on projective sources.** If `f` is
surjective and `P` is projective, every `S`-linear map `S ⊗_R P → S ⊗_R N` is `S ⊗_R g` for an
`R`-linear map `g : P → N`. Without surjectivity this fails: along `ℤ → ℚ`, multiplication by `1/2`
on `ℚ ⊗_ℤ ℤ ≅ ℚ` is not `ℚ ⊗_ℤ g` for any `g : ℤ → ℤ`. -/
theorem functor_map_surjective (hf : Function.Surjective f) {P N : ModuleCat.{max v u₂} R}
    [Module.Projective R P] :
    Function.Surjective ((functor.{u₁, u₂, max v u₂} f).map :
      (P ⟶ N) → ((functor f).obj P ⟶ (functor f).obj N)) := by
  intro φ
  -- The adjoint `P → S ⊗_R N` of `φ` lifts along the unit `n ↦ 1 ⊗ n`, which is onto.
  obtain ⟨g, hg⟩ := Module.projective_lifting_property ((adjunction f).unit.app N).hom
    ((adjunction f).homEquiv P _ φ).hom fun x ↦
      (includeRight_surjective hf x).imp fun n hn ↦
        (adjunction_unit_app_apply f N n).trans ((includeRight_apply n).symm.trans hn)
  refine ⟨ModuleCat.ofHom g, ((adjunction f).homEquiv _ _).injective ?_⟩
  rw [Adjunction.homEquiv_unit, Adjunction.unit_naturality]
  exact ModuleCat.hom_ext hg

end Ring

section Coherence

/-- **Extension of scalars along the identity ring homomorphism** is naturally isomorphic to the
identity functor, sending `r ⊗ m` to `r • m` (`TauCeti.BalancedExtension.lid`). -/
noncomputable def functorId (R : Type u₁) [Ring R] :
    functor.{u₁, u₁, max v u₁} (RingHom.id R) ≅ 𝟭 (ModuleCat.{max v u₁} R) :=
  NatIso.ofComponents (fun M ↦ ((lid R M).toModuleIso :
      (functor (RingHom.id R)).obj M ≅ (𝟭 (ModuleCat R)).obj M)) fun {_ _} φ ↦ by
    dsimp only [Functor.id_obj, functor]
    exact ModuleCat.hom_ext <| hom_ext fun m ↦ by simp

theorem functorId_hom_app_tmul (R : Type u₁) [Ring R] (M : ModuleCat.{max v u₁} R) (r : R) (m : M) :
    (functorId R).hom.app M (tmul (RingHom.id R) r m) = r • m := lid_tmul r m

theorem functorId_inv_app_apply (R : Type u₁) [Ring R] (M : ModuleCat.{max v u₁} R) (m : M) :
    (functorId R).inv.app M m = tmul (RingHom.id R) 1 m := lid_symm_apply m

@[simp] theorem functorId_hom_app_hom (R : Type u₁) [Ring R] (M : ModuleCat.{max v u₁} R) :
    ((functorId R).hom.app M).hom = (lid R M).toLinearMap := (rfl)

@[simp] theorem functorId_inv_app_hom (R : Type u₁) [Ring R] (M : ModuleCat.{max v u₁} R) :
    ((functorId R).inv.app M).hom = (lid R M).symm.toLinearMap := (rfl)

section Congr

variable {R : Type u₁} {S : Type u₂} [Ring R] [Ring S]

/-- Extension of scalars along equal ring homomorphisms gives isomorphic functors: the natural
isomorphism whose components are `TauCeti.BalancedExtension.congrRingHom`, `s ⊗ p ↦ s ⊗ p`. -/
noncomputable def functorCongr {f f' : R →+* S} (h : f = f') :
    functor.{u₁, u₂, v} f ≅ functor.{u₁, u₂, v} f' :=
  NatIso.ofComponents (fun P ↦ (congrRingHom (P := P) h).toModuleIso) fun φ ↦
    ModuleCat.hom_ext (congrRingHom_comp_map h (ModuleCat.Hom.hom φ))

@[simp]
theorem functorCongr_hom_app_tmul {f f' : R →+* S} (h : f = f') (P : ModuleCat.{v} R)
    (s : S) (p : P) :
    (functorCongr h).hom.app P (tmul f s p) = tmul f' s p :=
  congrRingHom_tmul h s p

@[simp]
theorem functorCongr_inv_app_tmul {f f' : R →+* S} (h : f = f') (P : ModuleCat.{v} R)
    (s : S) (p : P) :
    (functorCongr h).inv.app P (tmul f' s p) = tmul f s p :=
  (LinearEquiv.symm_apply_eq _).2 (congrRingHom_tmul h s p).symm

/-- The component of `TauCeti.BalancedExtension.functorCongr h` is
`TauCeti.BalancedExtension.congrRingHom h` on every element, not only on pure tensors. -/
theorem functorCongr_hom_app_apply {f f' : R →+* S} (h : f = f') (P : ModuleCat.{v} R)
    (x : BalancedExtension f P) :
    (functorCongr h).hom.app P x = congrRingHom h x :=
  (rfl)

/-- Extension of scalars along a ring homomorphism and itself: the identity. -/
@[simp]
theorem functorCongr_refl (f : R →+* S) :
    functorCongr.{u₁, u₂, v} (rfl : f = f) = Iso.refl _ :=
  Iso.ext (NatTrans.ext (funext fun P ↦ ModuleCat.hom_ext (hom_ext fun p ↦
    functorCongr_hom_app_tmul rfl P 1 p)))

@[simp]
theorem functorCongr_symm {f₁ f₂ : R →+* S} (h : f₁ = f₂) :
    (functorCongr.{u₁, u₂, v} h).symm = functorCongr h.symm := by
  subst h
  rw [functorCongr_refl, Iso.refl_symm]

@[simp]
theorem functorCongr_trans {f₁ f₂ f₃ : R →+* S} (h₁₂ : f₁ = f₂) (h₂₃ : f₂ = f₃) :
    functorCongr.{u₁, u₂, v} h₁₂ ≪≫ functorCongr h₂₃ = functorCongr (h₁₂.trans h₂₃) := by
  subst h₁₂; subst h₂₃
  rw [functorCongr_refl, Iso.refl_trans]

end Congr

section Composition

variable {R S T : Type u₁} [Ring R] [Ring S] [Ring T]

variable (f : R →+* S) (g : S →+* T)

/-- **Extension of scalars along a composite**, as a natural isomorphism: extending along `g ∘ f`
is extending along `f` and then along `g`. Its component at `P` is the inverse of
`TauCeti.BalancedExtension.cancelBaseChange`, `t ⊗ p ↦ t ⊗ (1 ⊗ p)`. This is the form of Mathlib's
`ModuleCat.extendScalarsComp` for possibly noncommutative rings. -/
noncomputable def functorComp :
    functor.{u₁, u₁, max v u₁} (g.comp f) ≅
      functor.{u₁, u₁, max v u₁} f ⋙ functor.{u₁, u₁, max v u₁} g :=
  (NatIso.ofComponents (fun P ↦ (cancelBaseChange f g (P := P)).toModuleIso) fun φ ↦
    ModuleCat.hom_ext (cancelBaseChange_comp_map f g (ModuleCat.Hom.hom φ))).symm

/-- The component of `TauCeti.BalancedExtension.functorComp` sends `t ⊗ p` to `t ⊗ (1 ⊗ p)`. Not
`@[simp]`: its left-hand side mentions the composite functor, which `simp` unfolds. -/
theorem functorComp_hom_app_tmul (P : ModuleCat.{max v u₁} R) (t : T) (p : P) :
    (functorComp f g).hom.app P (tmul (g.comp f) t p) = tmul g t (tmul f 1 p) :=
  cancelBaseChange_symm_tmul f g t p

/-- The inverse component of `TauCeti.BalancedExtension.functorComp` sends `t ⊗ (s ⊗ p)` to
`(t * g s) ⊗ p`. Not `@[simp]`: its left-hand side mentions the composite functor, which `simp`
unfolds. -/
theorem functorComp_inv_app_tmul (P : ModuleCat.{max v u₁} R) (t : T) (s : S) (p : P) :
    (functorComp f g).inv.app P (tmul g t (tmul f s p)) = tmul (g.comp f) (t * g s) p :=
  cancelBaseChange_tmul f g t s p

/-- The component of `TauCeti.BalancedExtension.functorComp` is the inverse of
`TauCeti.BalancedExtension.cancelBaseChange` on every element, not only on pure tensors. Not
`@[simp]`: its left-hand side mentions the composite functor, which `simp` unfolds. -/
theorem functorComp_hom_app_apply (P : ModuleCat.{max v u₁} R)
    (x : BalancedExtension (g.comp f) P) :
    (functorComp f g).hom.app P x = (cancelBaseChange f g).symm x :=
  (rfl)

/-- The inverse component of `TauCeti.BalancedExtension.functorComp` is
`TauCeti.BalancedExtension.cancelBaseChange` on every element, not only on pure tensors. Not
`@[simp]`: its left-hand side mentions the composite functor, which `simp` unfolds. -/
theorem functorComp_inv_app_apply (P : ModuleCat.{max v u₁} R)
    (x : BalancedExtension g (BalancedExtension f P)) :
    (functorComp f g).inv.app P x = cancelBaseChange f g x :=
  (rfl)

end Composition

private theorem whiskerRight_functorComp_hom_app_tmul {R₁ R₂ R₃ R₄ : Type u₁}
    [Ring R₁] [Ring R₂] [Ring R₃] [Ring R₄] (f : R₁ →+* R₂) (g : R₂ →+* R₃) (h : R₃ →+* R₄)
    (M : ModuleCat.{max v u₁} R₁) (r : R₄) (s : R₃) (m : M) :
    (Functor.whiskerRight (functorComp.{u₁, v} f g).hom (functor.{u₁, u₁, max v u₁} h)).app M
        (tmul h r (tmul (g.comp f) s m)) =
      tmul h r (tmul g s (tmul f 1 m)) :=
  (functor_map_tmul h _ r _).trans (congrArg (tmul h r) (functorComp_hom_app_tmul f g M s m))

private theorem whiskerLeft_functorComp_hom_app_tmul {R₁ R₂ R₃ R₄ : Type u₁}
    [Ring R₁] [Ring R₂] [Ring R₃] [Ring R₄] (f : R₁ →+* R₂) (g : R₂ →+* R₃) (h : R₃ →+* R₄)
    (M : ModuleCat.{max v u₁} R₁) (r : R₄) (s : R₂) (m : M) :
    (Functor.whiskerLeft (functor.{u₁, u₁, max v u₁} f) (functorComp.{u₁, v} g h).hom).app M
        (tmul (h.comp g) r (tmul f s m)) =
      tmul h r (tmul g 1 (tmul f s m)) :=
  functorComp_hom_app_tmul g h ((functor f).obj M) r (tmul f s m)

private theorem whiskerRight_functorId_hom_app_tmul {R S : Type u₁} [Ring R] [Ring S]
    (f : R →+* S) (M : ModuleCat.{max v u₁} R) (s : S) (r : R) (m : M) :
    (Functor.whiskerRight (functorId.{u₁, v} R).hom (functor.{u₁, u₁, max v u₁} f)).app M
        (tmul f s (tmul (RingHom.id R) r m)) =
      tmul f s (r • m) :=
  (functor_map_tmul f _ s _).trans (congrArg (tmul f s) (functorId_hom_app_tmul R M r m))

private theorem whiskerLeft_functorId_hom_app_tmul {R S : Type u₁} [Ring R] [Ring S]
    (f : R →+* S) (M : ModuleCat.{max v u₁} R) (s₁ s₂ : S) (m : M) :
    (Functor.whiskerLeft (functor.{u₁, u₁, max v u₁} f) (functorId.{u₁, v} S).hom).app M
        (tmul (RingHom.id S) s₁ (tmul f s₂ m)) =
      s₁ • tmul f s₂ m :=
  functorId_hom_app_tmul S ((functor f).obj M) s₁ (tmul f s₂ m)

private theorem functor_natTrans_ext {R : Type u₁} {S : Type u₂} [Ring R] [Ring S] {f : R →+* S}
    {F : ModuleCat.{max v u₂} R ⥤ ModuleCat.{max v u₂} S}
    {α β : functor.{u₁, u₂, max v u₂} f ⟶ F}
    (h : ∀ (M : ModuleCat.{max v u₂} R) (m : M),
      α.app M (tmul f 1 m) = β.app M (tmul f 1 m)) :
    α = β :=
  NatTrans.ext <| funext fun M ↦ ModuleCat.hom_ext <| hom_ext fun m ↦ h M m

/-- **Pentagon coherence** for `TauCeti.BalancedExtension.functorComp` along three composable ring
homomorphisms. -/
@[reassoc] theorem functorComp_assoc {R₁ R₂ R₃ R₄ : Type u₁}
    [Ring R₁] [Ring R₂] [Ring R₃] [Ring R₄] (f₁₂ : R₁ →+* R₂) (f₂₃ : R₂ →+* R₃) (f₃₄ : R₃ →+* R₄) :
    (functorComp.{u₁, v} (f₂₃.comp f₁₂) f₃₄).hom ≫
      Functor.whiskerRight (functorComp.{u₁, v} f₁₂ f₂₃).hom
        (functor.{u₁, u₁, max v u₁} f₃₄) =
    (functorComp.{u₁, v} f₁₂ (f₃₄.comp f₂₃)).hom ≫
      Functor.whiskerLeft (functor.{u₁, u₁, max v u₁} f₁₂)
        (functorComp.{u₁, v} f₂₃ f₃₄).hom ≫
      (Functor.associator _ _ _).inv := by
  refine functor_natTrans_ext fun M m ↦ ?_
  refine (ConcreteCategory.comp_apply _ _ _).trans ?_
  refine (congrArg _ (functorComp_hom_app_tmul (f₂₃.comp f₁₂) f₃₄ M 1 m)).trans ?_
  refine (whiskerRight_functorComp_hom_app_tmul f₁₂ f₂₃ f₃₄ M 1 1 m).trans ?_
  symm
  refine (ConcreteCategory.comp_apply _ _ _).trans ?_
  refine (congrArg _ (functorComp_hom_app_tmul f₁₂ (f₃₄.comp f₂₃) M 1 m)).trans ?_
  refine (ConcreteCategory.comp_apply _ _ _).trans ?_
  refine (congrArg _ (whiskerLeft_functorComp_hom_app_tmul f₁₂ f₂₃ f₃₄ M 1 1 m)).trans ?_
  -- `Functor.associator.inv` and `RingHom.comp` associativity act as `rfl` on pure tensors.
  rfl

/-- Component form of `TauCeti.BalancedExtension.functorComp_assoc`. -/
@[reassoc] theorem functorComp_assoc_app {R₁ R₂ R₃ R₄ : Type u₁}
    [Ring R₁] [Ring R₂] [Ring R₃] [Ring R₄] (f₁₂ : R₁ →+* R₂) (f₂₃ : R₂ →+* R₃) (f₃₄ : R₃ →+* R₄)
    (M : ModuleCat.{max v u₁} R₁) :
    (functorComp.{u₁, v} (f₂₃.comp f₁₂) f₃₄).hom.app M ≫
      (functor.{u₁, u₁, max v u₁} f₃₄).map ((functorComp.{u₁, v} f₁₂ f₂₃).hom.app M) =
    (functorComp.{u₁, v} f₁₂ (f₃₄.comp f₂₃)).hom.app M ≫
      (functorComp.{u₁, v} f₂₃ f₃₄).hom.app ((functor.{u₁, u₁, max v u₁} f₁₂).obj M) := by
  have h := congrArg (fun α ↦ α.app M) (functorComp_assoc.{u₁, v} f₁₂ f₂₃ f₃₄)
  simpa only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.associator_inv_app, Functor.comp_obj, Functor.comp_map, Category.comp_id] using h

/-- **Left-unit coherence** for `TauCeti.BalancedExtension.functorId` and
`TauCeti.BalancedExtension.functorComp`. -/
@[reassoc] theorem functorComp_id_comp {R S : Type u₁} [Ring R] [Ring S] (f : R →+* S) :
    (functorComp.{u₁, v} (RingHom.id R) f).hom ≫
      Functor.whiskerRight (functorId.{u₁, v} R).hom (functor.{u₁, u₁, max v u₁} f) ≫
      (Functor.leftUnitor (functor.{u₁, u₁, max v u₁} f)).hom = 𝟙 _ := by
  refine functor_natTrans_ext fun M m ↦ ?_
  refine (ConcreteCategory.comp_apply _ _ _).trans ?_
  refine (congrArg _ (functorComp_hom_app_tmul (RingHom.id R) f M 1 m)).trans ?_
  refine (ConcreteCategory.comp_apply _ _ _).trans ?_
  refine (congrArg _ (whiskerRight_functorId_hom_app_tmul f M 1 1 m)).trans ?_
  refine (congrArg _ (congrArg (tmul f 1) (one_smul R m))).trans ?_
  -- `Functor.leftUnitor.hom` and `f ∘ id = f` act as `rfl` on pure tensors.
  rfl

/-- Component form of `TauCeti.BalancedExtension.functorComp_id_comp`. -/
@[reassoc] theorem functorComp_id_comp_app {R S : Type u₁} [Ring R] [Ring S] (f : R →+* S)
    (M : ModuleCat.{max v u₁} R) :
    (functorComp.{u₁, v} (RingHom.id R) f).hom.app M ≫
      (functor.{u₁, u₁, max v u₁} f).map ((functorId.{u₁, v} R).hom.app M) =
    𝟙 ((functor.{u₁, u₁, max v u₁} (f.comp (RingHom.id R))).obj M) := by
  have h := congrArg (fun α ↦ α.app M) (functorComp_id_comp.{u₁, v} f)
  simpa only [NatTrans.comp_app, NatTrans.id_app, Functor.whiskerRight_app,
    Functor.leftUnitor_hom_app, Functor.comp_obj, Functor.id_obj, Category.comp_id] using h

/-- **Right-unit coherence** for `TauCeti.BalancedExtension.functorId` and
`TauCeti.BalancedExtension.functorComp`. -/
@[reassoc] theorem functorComp_comp_id {R S : Type u₁} [Ring R] [Ring S] (f : R →+* S) :
    (functorComp.{u₁, v} f (RingHom.id S)).hom ≫
      Functor.whiskerLeft (functor.{u₁, u₁, max v u₁} f) (functorId.{u₁, v} S).hom ≫
      (Functor.rightUnitor (functor.{u₁, u₁, max v u₁} f)).hom = 𝟙 _ := by
  refine functor_natTrans_ext fun M m ↦ ?_
  refine (ConcreteCategory.comp_apply _ _ _).trans ?_
  refine (congrArg _ (functorComp_hom_app_tmul f (RingHom.id S) M 1 m)).trans ?_
  refine (ConcreteCategory.comp_apply _ _ _).trans ?_
  refine (congrArg _ (whiskerLeft_functorId_hom_app_tmul f M 1 1 m)).trans ?_
  refine (congrArg _ (one_smul S (tmul f 1 m))).trans ?_
  -- `Functor.rightUnitor.hom` and `id ∘ f = f` act as `rfl` on pure tensors.
  rfl

/-- Component form of `TauCeti.BalancedExtension.functorComp_comp_id`. -/
@[reassoc] theorem functorComp_comp_id_app {R S : Type u₁} [Ring R] [Ring S] (f : R →+* S)
    (M : ModuleCat.{max v u₁} R) :
    (functorComp.{u₁, v} f (RingHom.id S)).hom.app M ≫
      (functorId.{u₁, v} S).hom.app ((functor.{u₁, u₁, max v u₁} f).obj M) =
    𝟙 ((functor.{u₁, u₁, max v u₁} ((RingHom.id S).comp f)).obj M) := by
  have h := congrArg (fun α ↦ α.app M) (functorComp_comp_id.{u₁, v} f)
  simpa only [NatTrans.comp_app, NatTrans.id_app, Functor.whiskerLeft_app,
    Functor.rightUnitor_hom_app, Functor.comp_obj, Functor.id_obj, Category.comp_id] using h

section Square

variable {A B C D : Type u₁} [Ring A] [Ring B] [Ring C] [Ring D]

/-- **Coherence of balanced extension of scalars across a commutative square.** Given
`g₁.comp f₁ = g₂.comp f₂`, the two composite extension-of-scalars functors are naturally
isomorphic by `d ⊗ (b ⊗ m) ↦ (d * g₁ b) ⊗ (1 ⊗ m)`. -/
noncomputable def functorCompCongr (f₁ : A →+* B) (g₁ : B →+* D) (f₂ : A →+* C) (g₂ : C →+* D)
    (h : g₁.comp f₁ = g₂.comp f₂) :
    functor.{u₁, u₁, max v u₁} f₁ ⋙ functor.{u₁, u₁, max v u₁} g₁ ≅
      functor.{u₁, u₁, max v u₁} f₂ ⋙ functor.{u₁, u₁, max v u₁} g₂ :=
  (functorComp.{u₁, v} f₁ g₁).symm ≪≫
    functorCongr.{u₁, u₁, max v u₁} h ≪≫
    functorComp.{u₁, v} f₂ g₂

theorem functorCompCongr_def (f₁ : A →+* B) (g₁ : B →+* D) (f₂ : A →+* C) (g₂ : C →+* D)
    (h : g₁.comp f₁ = g₂.comp f₂) :
    functorCompCongr.{u₁, v} f₁ g₁ f₂ g₂ h =
      (functorComp.{u₁, v} f₁ g₁).symm ≪≫
        functorCongr.{u₁, u₁, max v u₁} h ≪≫
        functorComp.{u₁, v} f₂ g₂ := (rfl)

-- Not `@[simp]`: its left-hand side mentions the composite functor, which `Functor.comp_obj`
-- simplifies inside the coercion type parameter.
/-- The forward component of `functorCompCongr` on an arbitrary element of `D ⊗_B (B ⊗_A M)` is
`cancelBaseChange f₁ g₁`, followed by `congrRingHom h`, followed by `(cancelBaseChange f₂ g₂).symm`.
-/
theorem functorCompCongr_hom_app_apply (f₁ : A →+* B) (g₁ : B →+* D) (f₂ : A →+* C)
    (g₂ : C →+* D) (h : g₁.comp f₁ = g₂.comp f₂) (M : ModuleCat.{max v u₁} A)
    (x : BalancedExtension g₁ (BalancedExtension f₁ M)) :
    (functorCompCongr.{u₁, v} f₁ g₁ f₂ g₂ h).hom.app M x =
      (cancelBaseChange f₂ g₂).symm (congrRingHom h (cancelBaseChange f₁ g₁ x)) := by
  rw [functorCompCongr_def, Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
    NatTrans.comp_app]
  refine (ConcreteCategory.comp_apply _ _ _).trans <| (ConcreteCategory.comp_apply _ _ _).trans ?_
  rw [functorComp_inv_app_apply, functorCongr_hom_app_apply, functorComp_hom_app_apply]

-- Not `@[simp]`: its left-hand side mentions the composite functor, which `Functor.comp_obj`
-- simplifies inside the coercion type parameter.
/-- The forward component of `functorCompCongr` sends `d ⊗ (b ⊗ m)` to `(d * g₁ b) ⊗ (1 ⊗ m)`. -/
theorem functorCompCongr_hom_app_tmul_tmul (f₁ : A →+* B) (g₁ : B →+* D) (f₂ : A →+* C)
    (g₂ : C →+* D) (h : g₁.comp f₁ = g₂.comp f₂) (M : ModuleCat.{max v u₁} A)
    (d : D) (b : B) (m : M) :
    (functorCompCongr.{u₁, v} f₁ g₁ f₂ g₂ h).hom.app M (tmul g₁ d (tmul f₁ b m)) =
      tmul g₂ (d * g₁ b) (tmul f₂ 1 m) :=
  (functorCompCongr_hom_app_apply f₁ g₁ f₂ g₂ h M (tmul g₁ d (tmul f₁ b m))).trans
    (by rw [cancelBaseChange_tmul, congrRingHom_tmul, cancelBaseChange_symm_tmul])

@[simp] theorem functorCompCongr_self (f : A →+* B) (g : B →+* D) :
    functorCompCongr.{u₁, v} f g f g rfl =
      Iso.refl (functor.{u₁, u₁, max v u₁} f ⋙ functor.{u₁, u₁, max v u₁} g) := by
  simp [functorCompCongr_def]

@[simp] theorem functorCompCongr_symm (f₁ : A →+* B) (g₁ : B →+* D) (f₂ : A →+* C) (g₂ : C →+* D)
    (h : g₁.comp f₁ = g₂.comp f₂) :
    (functorCompCongr.{u₁, v} f₁ g₁ f₂ g₂ h).symm =
      functorCompCongr f₂ g₂ f₁ g₁ h.symm := by simp [functorCompCongr_def]

-- Not `@[simp]`: its left-hand side mentions the composite functor, which `Functor.comp_obj`
-- simplifies inside the coercion type parameter.
/-- The inverse component of `functorCompCongr` sends `d ⊗ (c ⊗ m)` to `(d * g₂ c) ⊗ (1 ⊗ m)`. -/
theorem functorCompCongr_inv_app_tmul_tmul (f₁ : A →+* B) (g₁ : B →+* D) (f₂ : A →+* C)
    (g₂ : C →+* D) (h : g₁.comp f₁ = g₂.comp f₂) (M : ModuleCat.{max v u₁} A)
    (d : D) (c : C) (m : M) :
    (functorCompCongr.{u₁, v} f₁ g₁ f₂ g₂ h).inv.app M (tmul g₂ d (tmul f₂ c m)) =
      tmul g₁ (d * g₂ c) (tmul f₁ 1 m) := by
  rw [← Iso.symm_hom, functorCompCongr_symm]
  exact functorCompCongr_hom_app_tmul_tmul f₂ g₂ f₁ g₁ h.symm M d c m

end Square

/-- Composing the coherence isomorphisms of two commutative squares sharing the intermediate path
`A → B₂ → D` yields the coherence isomorphism of the outer square. -/
theorem functorCompCongr_trans {A B₁ B₂ B₃ D : Type u₁}
    [Ring A] [Ring B₁] [Ring B₂] [Ring B₃] [Ring D]
    (f₁ : A →+* B₁) (g₁ : B₁ →+* D) (f₂ : A →+* B₂) (g₂ : B₂ →+* D)
    (f₃ : A →+* B₃) (g₃ : B₃ →+* D)
    (h₁₂ : g₁.comp f₁ = g₂.comp f₂) (h₂₃ : g₂.comp f₂ = g₃.comp f₃) :
    functorCompCongr.{u₁, v} f₁ g₁ f₂ g₂ h₁₂ ≪≫
        functorCompCongr.{u₁, v} f₂ g₂ f₃ g₃ h₂₃ =
      functorCompCongr.{u₁, v} f₁ g₁ f₃ g₃ (h₁₂.trans h₂₃) := by
  simp only [functorCompCongr_def, Iso.trans_assoc, Iso.self_symm_id_assoc]
  rw [← Iso.trans_assoc (functorCongr h₁₂), functorCongr_trans]

section RingEquiv

variable {R : Type u₁} {S : Type u₂} [Ring R] [Ring S]

/-- The unit of `(ModuleCat.restrictScalarsEquivalenceOfRingEquiv e).symm.toAdjunction` keeps
each element on the shared underlying carrier. -/
private theorem restrictScalarsEquivalenceOfRingEquiv_symm_toAdjunction_unit_app_apply
    (e : R ≃+* S) (M : ModuleCat.{v} R) (m : M) :
    (ModuleCat.restrictScalarsEquivalenceOfRingEquiv e).symm.toAdjunction.unit.app M m = m := by
  -- `e.symm.toAdjunction.unit` is `e.symm.unit = e.counitInv = e.counitIso.inv`, which keeps `m`.
  rw [Equivalence.toAdjunction_unit, Equivalence.symm_unit]
  exact ModuleCat.restrictScalarsEquivalenceOfRingEquiv_counitIso_inv_app_apply e M m

/-- Along a ring isomorphism `e : R ≃+* S`, balanced extension of scalars along `e.toRingHom` is
naturally isomorphic to restriction of scalars along `e.symm`, since both functors are left adjoint
to restriction of scalars along `e.toRingHom`. -/
noncomputable def functorRingEquivIso (e : R ≃+* S) :
    functor.{u₁, u₂, max v u₂} (e : R →+* S) ≅
      ModuleCat.restrictScalars.{max v u₂} (e.symm : S →+* R) :=
  (adjunction (e : R →+* S)).leftAdjointUniq
    (ModuleCat.restrictScalarsEquivalenceOfRingEquiv e).symm.toAdjunction

/-- On pure tensors `1 ⊗ m`, `functorRingEquivIso` sends `1 ⊗ m` to `m` in the restricted module. -/
theorem functorRingEquivIso_hom_app_tmul_one (e : R ≃+* S) (M : ModuleCat.{max v u₂} R)
    (m : M) :
    (functorRingEquivIso e).hom.app M (tmul (e : R →+* S) 1 m) =
      ModuleCat.restrictScalarsAddEquiv (e.symm : S →+* R) M m := by
  let adj₂ : ModuleCat.restrictScalars.{max v u₂} (e.symm : S →+* R) ⊣
      ModuleCat.restrictScalars.{max v u₂} (e : R →+* S) :=
    (ModuleCat.restrictScalarsEquivalenceOfRingEquiv e).symm.toAdjunction
  have h := congrArg (ModuleCat.restrictScalarsAddEquiv (e : R →+* S)
      ((ModuleCat.restrictScalars (e.symm : S →+* R)).obj M)).symm
    (ConcreteCategory.congr_hom
      (Adjunction.unit_leftAdjointUniq_hom_app (adjunction (e : R →+* S)) adj₂ M) m)
  rw [ConcreteCategory.comp_apply, ModuleCat.restrictScalarsAddEquiv_symm_map_apply,
    ModuleCat.restrictScalarsAddEquiv_symm_apply, adjunction_unit_app_apply,
    ModuleCat.restrictScalarsAddEquiv_symm_apply] at h
  rw [ModuleCat.restrictScalarsAddEquiv_apply]
  exact h.trans (restrictScalarsEquivalenceOfRingEquiv_symm_toAdjunction_unit_app_apply e M m)

@[simp] theorem functorRingEquivIso_hom_app_tmul (e : R ≃+* S) (M : ModuleCat.{max v u₂} R)
    (s : S) (m : M) :
    (functorRingEquivIso e).hom.app M (tmul (e : R →+* S) s m) =
      ModuleCat.restrictScalarsAddEquiv (e.symm : S →+* R) M (e.symm s • m) := by
  rw [tmul_eq_smul_one_tmul]
  refine (((functorRingEquivIso e).hom.app M).hom.map_smul s _).trans ?_
  rw [functorRingEquivIso_hom_app_tmul_one, ModuleCat.smul_restrictScalarsAddEquiv,
    RingEquiv.coe_toRingHom]

@[simp] theorem functorRingEquivIso_inv_app_apply (e : R ≃+* S) (M : ModuleCat.{max v u₂} R)
    (m : (ModuleCat.restrictScalars (e.symm : S →+* R)).obj M) :
    (functorRingEquivIso e).inv.app M m =
      tmul (e : R →+* S) 1
        ((ModuleCat.restrictScalarsAddEquiv (e.symm : S →+* R) M).symm m) := by
  have h : (functorRingEquivIso e).hom.app M (tmul (e : R →+* S) 1
      ((ModuleCat.restrictScalarsAddEquiv (e.symm : S →+* R) M).symm m)) = m := by simp
  exact (congrArg _ h.symm).trans (ModuleCat.inv_hom_apply ((functorRingEquivIso e).app M) _)

end RingEquiv

end Coherence

section CommRing

variable {R : Type u₁} {S : Type u₂} [CommRing R] [CommRing S] (f : R →+* S)

open scoped ChangeOfRings

/-- For commutative rings, the balanced extension of scalars along `f` is Mathlib's extension of
scalars `ModuleCat.extendScalars f`, by `s ⊗ p ↦ s ⊗ₜ p`
(`TauCeti.BalancedExtension.extendScalarsIso_hom_app_tmul`). -/
noncomputable def extendScalarsIso :
    functor.{u₁, u₂, max v u₂} f ≅ ModuleCat.extendScalars.{u₁, u₂, max v u₂} f :=
  (adjunction f).leftAdjointUniq (ModuleCat.extendRestrictScalarsAdj f)

@[simp]
theorem extendScalarsIso_hom_app_tmul (M : ModuleCat.{max v u₂} R) (s : S) (m : M) :
    (extendScalarsIso f).hom.app M (tmul f s m) = s ⊗ₜ[R,f] m := by
  -- Both adjunctions have unit `m ↦ 1 ⊗ m`, and the comparison of left adjoints respects units.
  have h : (extendScalarsIso f).hom.app M (tmul f 1 m) = (1 : S) ⊗ₜ[R,f] m := by
    have := congr($(Adjunction.unit_leftAdjointUniq_hom_app (adjunction f)
      (ModuleCat.extendRestrictScalarsAdj f) M) m)
    rw [ConcreteCategory.comp_apply, adjunction_unit_app_apply] at this
    exact this
  rw [tmul_eq_smul_one_tmul]
  refine (((extendScalarsIso f).hom.app M).hom.map_smul s (tmul f 1 m)).trans ?_
  refine (congrArg (s • ·) h).trans ?_
  exact (ModuleCat.ExtendScalars.smul_tmul (f := f) s 1 m).trans
    (congrArg (· ⊗ₜ[R,f] m) (mul_one s))

@[simp]
theorem extendScalarsIso_inv_app_tmul (M : ModuleCat.{max v u₂} R) (s : S) (m : M) :
    (extendScalarsIso f).inv.app M (s ⊗ₜ[R,f] m) = tmul f s m :=
  (congrArg _ (extendScalarsIso_hom_app_tmul f M s m).symm).trans
    (ModuleCat.inv_hom_apply ((extendScalarsIso f).app M) (tmul f s m))

end CommRing

section Split

variable {E : Type u₁} {A : Type u₂} {B : Type u₃} [Ring E] [Ring A] [Ring B]

/-- If `p : E →+* A` and `p' : E →+* B` admit an element `e : E` with `p e = 1` and `p' e = 0`,
then extending along `p` any `B`-module restricted along `p'` yields a subsingleton module. -/
theorem subsingleton_extendScalars_restrictScalars_of_map_eq_one_of_map_eq_zero (p : E →+* A)
    (p' : E →+* B) (e : E) (hp : p e = 1) (hp' : p' e = 0) (N : ModuleCat.{v} B) :
    Subsingleton (BalancedExtension p ((ModuleCat.restrictScalars.{v} p').obj N)) :=
  subsingleton_of_isUnit_of_smul_eq_zero p e (by rw [hp]; exact isUnit_one) fun n ↦
    (ModuleCat.restrictScalarsAddEquiv p' N).symm.injective
      (by rw [ModuleCat.restrictScalarsAddEquiv_symm_smul, hp', zero_smul, _root_.map_zero])

private noncomputable def splitInclude (p : E →+* A) (P : ModuleCat.{v} E) :
    P →ₗ[E] (ModuleCat.restrictScalars p).obj (ModuleCat.of A (BalancedExtension p P)) :=
  letI : Module E (BalancedExtension p P) := Module.compHom _ p
  (includeRight p P).toLinearMapOfCompHom (fun _ _ ↦ rfl)

private theorem splitInclude_apply (p : E →+* A) (P : ModuleCat.{v} E) (x : P) :
    splitInclude p P x = ModuleCat.restrictScalarsAddEquiv p _ (tmul p 1 x) :=
  -- `ModuleCat.restrictScalars` keeps the carrier `BalancedExtension p P` with action
  -- `Module.compHom _ p`.
  letI : Module E (BalancedExtension p P) := Module.compHom _ p
  (congrFun (LinearMap.coe_toLinearMapOfCompHom (includeRight p P) fun _ _ ↦ rfl) x).trans <|
    (includeRight_apply (f := p) (P := P) x).trans
      (ModuleCat.restrictScalarsAddEquiv_apply p (ModuleCat.of A (BalancedExtension p P))
        (tmul p 1 x)).symm

section SplitLift

variable (p : E →+* A) (j : A →+ E) (hL : ∀ e a, e * j a = j (p e * a))
  (hR : ∀ a e, j a * e = j (a * p e)) (P : ModuleCat.{v} E)

private noncomputable def splitLift :
    (ModuleCat.restrictScalars p).obj (ModuleCat.of A (BalancedExtension p P)) →ₗ[E] P :=
  let aux := BalancedTensorProduct.lift
    (LinearMap.mk₂ ℤ (fun a x ↦ j ((Scalars.of p).symm a) • x)
      (fun _ _ _ ↦ by rw [_root_.map_add, _root_.map_add, add_smul])
      (fun _ _ _ ↦ by rw [map_zsmul, map_zsmul, smul_assoc])
      (fun _ _ _ ↦ smul_add _ _ _) (fun _ _ _ ↦ smul_comm _ _ _))
    fun e a x ↦ by
      obtain ⟨a, rfl⟩ := (Scalars.of p).surjective a
      simp only [LinearMap.mk₂_apply, Scalars.op_smul_of, AddEquiv.symm_apply_apply, ← mul_smul, hR]
  { toFun q := aux ((ModuleCat.restrictScalarsAddEquiv p _).symm q)
    map_add' _ _ := by rw [_root_.map_add, _root_.map_add]
    map_smul' e q := by
      rw [ModuleCat.restrictScalarsAddEquiv_symm_smul, RingHom.id_apply]
      induction (ModuleCat.restrictScalarsAddEquiv p _).symm q using induction_on with
      | tmul a x =>
        dsimp only [aux]
        rw [smul_tmul, tmul_def, tmul_def, BalancedTensorProduct.lift_tmul,
          BalancedTensorProduct.lift_tmul]
        simp [← hL, mul_smul]
      | add _ _ hx hy => rw [smul_add, _root_.map_add, hx, hy, _root_.map_add, smul_add] }

private theorem splitLift_tmul (a : A) (x : P) :
    splitLift p j hL hR P (ModuleCat.restrictScalarsAddEquiv p
      (ModuleCat.of A (BalancedExtension p P)) (tmul p a x)) = j a • x := by
  dsimp only [splitLift, LinearMap.coe_mk, AddHom.coe_mk]
  rw [AddEquiv.symm_apply_apply, tmul_def, BalancedTensorProduct.lift_tmul]; simp

end SplitLift

private theorem tmul_splitLift_self {p : E →+* A} {j : A →+ E} (hpj : ∀ a, p (j a) = a)
    {hL : ∀ e a, e * j a = j (p e * a)} {hR : ∀ a e, j a * e = j (a * p e)} {P : ModuleCat.{v} E}
    (q : (ModuleCat.restrictScalars p).obj (ModuleCat.of A (BalancedExtension p P))) :
    tmul p 1 (splitLift p j hL hR P q) =
      (ModuleCat.restrictScalarsAddEquiv p (ModuleCat.of A (BalancedExtension p P))).symm q := by
  obtain ⟨q, rfl⟩ := (ModuleCat.restrictScalarsAddEquiv p _).surjective q
  simp only [AddEquiv.symm_apply_apply]
  induction q using induction_on with
  | tmul a x => rw [splitLift_tmul, tmul_smul, one_mul, hpj]
  | add _ _ hx hy => rw [_root_.map_add, _root_.map_add, tmul_add, hx, hy]

end Split

section Prod

open scoped Pointwise

private noncomputable def splitSummandEquiv {E : Type u₁} {A : Type u₂} [Ring E] [Ring A]
    (p : E →+* A) (j : A →+ E) (hpj : ∀ a, p (j a) = a)
    (hL : ∀ e a, e * j a = j (p e * a)) (hR : ∀ a e, j a * e = j (a * p e))
    (c : Subring.center E) (hc : (c : E) = j 1) (hc_idem : IsIdempotentElem c)
    (P : ModuleCat.{v} E) :
    ↥(c • (⊤ : Submodule E P)) ≃ₗ[E]
      (ModuleCat.restrictScalars p).obj (ModuleCat.of A (BalancedExtension p P)) :=
  LinearEquiv.ofLinearMap
    ((splitInclude p P).comp (Submodule.subtype _))
    ((splitLift p j hL hR P).codRestrict _ fun q ↦ by
      have hfix : (c : E) • splitLift p j hL hR P q = splitLift p j hL hR P q := by
        rw [← (splitLift p j hL hR P).map_smul, ModuleCat.restrictScalars.smul_def, hc, hpj,
          one_smul]
      rw [← hfix]
      exact Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top)
    (LinearMap.ext fun q ↦ (ModuleCat.restrictScalarsAddEquiv p _).symm.injective <| by
      simp only [LinearMap.comp_apply, Submodule.coe_subtype, LinearMap.codRestrict_apply,
        LinearMap.id_apply, splitInclude_apply, AddEquiv.symm_apply_apply]
      exact tmul_splitLift_self hpj q)
    (LinearMap.ext fun ⟨x, hx⟩ ↦ Subtype.ext <| by
      simp only [LinearMap.comp_apply, LinearMap.codRestrict_apply, Submodule.coe_subtype,
        LinearMap.id_apply, splitInclude_apply]
      rw [splitLift_tmul, ← hc]
      exact hc_idem.smul_eq_self_of_mem_smul_top hx)

private theorem splitSummandEquiv_apply {E : Type u₁} {A : Type u₂} [Ring E] [Ring A]
    (p : E →+* A) (j : A →+ E) (hpj : ∀ a, p (j a) = a)
    (hL : ∀ e a, e * j a = j (p e * a)) (hR : ∀ a e, j a * e = j (a * p e))
    (c : Subring.center E) (hc : (c : E) = j 1) (hc_idem : IsIdempotentElem c)
    (P : ModuleCat.{v} E) (x : ↥(c • (⊤ : Submodule E P))) :
    splitSummandEquiv p j hpj hL hR c hc hc_idem P x = splitInclude p P (x : P) :=
  rfl

private theorem splitSummandEquiv_symm_apply {E : Type u₁} {A : Type u₂} [Ring E] [Ring A]
    (p : E →+* A) (j : A →+ E) (hpj : ∀ a, p (j a) = a)
    (hL : ∀ e a, e * j a = j (p e * a)) (hR : ∀ a e, j a * e = j (a * p e))
    (c : Subring.center E) (hc : (c : E) = j 1) (hc_idem : IsIdempotentElem c)
    (P : ModuleCat.{v} E)
    (q : (ModuleCat.restrictScalars p).obj (ModuleCat.of A (BalancedExtension p P))) :
    ((splitSummandEquiv p j hpj hL hR c hc hc_idem P).symm q : P) = splitLift p j hL hR P q :=
  rfl

variable (R : Type u₁) (S : Type u₂) [Ring R] [Ring S]

private def prodCenterFst : Subring.center (R × S) :=
  ⟨(1, 0), Subring.mem_center_iff.mpr fun _ ↦ by ext <;> simp⟩

private def prodCenterSnd : Subring.center (R × S) :=
  ⟨(0, 1), Subring.mem_center_iff.mpr fun _ ↦ by ext <;> simp⟩

private theorem isIdempotentElem_prodCenterFst :
    IsIdempotentElem (prodCenterFst R S) :=
  Subtype.ext (by ext <;> simp [prodCenterFst])

private theorem isIdempotentElem_prodCenterSnd :
    IsIdempotentElem (prodCenterSnd R S) :=
  Subtype.ext (by ext <;> simp [prodCenterSnd])

private theorem prodCenterFst_add_prodCenterSnd :
    prodCenterFst R S + prodCenterSnd R S = 1 :=
  Subtype.ext (by ext <;> simp [prodCenterFst, prodCenterSnd])

private theorem fst_inl_apply (a : R) :
    RingHom.fst R S (AddMonoidHom.inl R S a) = a :=
  rfl

private theorem snd_inr_apply (b : S) :
    RingHom.snd R S (AddMonoidHom.inr R S b) = b :=
  rfl

private theorem coe_prodCenterFst :
    (prodCenterFst R S : R × S) = AddMonoidHom.inl R S 1 :=
  rfl

private theorem coe_prodCenterSnd :
    (prodCenterSnd R S : R × S) = AddMonoidHom.inr R S 1 :=
  rfl

/-- **Coordinate decomposition of a module over a product ring `R × S`.** Any `(R × S)`-module `P`
is canonically isomorphic to the product of its extensions of scalars along `RingHom.fst R S` and
`RingHom.snd R S` (viewed back as `(R × S)`-modules by restriction of scalars). -/
noncomputable def prodModuleLinearEquiv (P : ModuleCat.{v} (R × S)) :
    P ≃ₗ[R × S]
      ((ModuleCat.restrictScalars (RingHom.fst R S)).obj
        (ModuleCat.of R (BalancedExtension (RingHom.fst R S) P))) ×
      ((ModuleCat.restrictScalars (RingHom.snd R S)).obj
        (ModuleCat.of S (BalancedExtension (RingHom.snd R S) P))) :=
  ((isIdempotentElem_prodCenterFst R S).smulTopProdEquiv (S := R × S) (f := prodCenterSnd R S)
      (prodCenterFst_add_prodCenterSnd R S)).trans
    ((splitSummandEquiv (RingHom.fst R S) (AddMonoidHom.inl R S) (fst_inl_apply R S)
        (fun e a ↦ by rw [RingHom.coe_fst]; exact TauCeti.mul_inl e a)
        (fun a e ↦ by rw [RingHom.coe_fst]; exact TauCeti.inl_mul a e)
        (prodCenterFst R S) (coe_prodCenterFst R S)
        (isIdempotentElem_prodCenterFst R S) P).prodCongr
      (splitSummandEquiv (RingHom.snd R S) (AddMonoidHom.inr R S) (snd_inr_apply R S)
        (fun e b ↦ by rw [RingHom.coe_snd]; exact TauCeti.mul_inr e b)
        (fun b e ↦ by rw [RingHom.coe_snd]; exact TauCeti.inr_mul b e)
        (prodCenterSnd R S) (coe_prodCenterSnd R S) (isIdempotentElem_prodCenterSnd R S) P))

@[simp] theorem prodModuleLinearEquiv_apply (P : ModuleCat.{v} (R × S)) (p : P) :
    prodModuleLinearEquiv R S P p =
      (ModuleCat.restrictScalarsAddEquiv (RingHom.fst R S)
          (ModuleCat.of R (BalancedExtension (RingHom.fst R S) P)) (tmul (RingHom.fst R S) 1 p),
        ModuleCat.restrictScalarsAddEquiv (RingHom.snd R S)
          (ModuleCat.of S (BalancedExtension (RingHom.snd R S) P))
          (tmul (RingHom.snd R S) 1 p)) := by
  simp only [prodModuleLinearEquiv, LinearEquiv.trans_apply,
    IsIdempotentElem.smulTopProdEquiv_apply, LinearEquiv.prodCongr_apply,
    splitSummandEquiv_apply, TauCeti.coe_smulTopRetraction_apply]
  refine Prod.ext ?_ ?_ <;> dsimp only
  · have h1 : RingHom.fst R S (prodCenterFst R S : R × S) = 1 := rfl
    rw [Submonoid.smul_def, (splitInclude (RingHom.fst R S) P).map_smul,
      ModuleCat.restrictScalars.smul_def, h1, one_smul, splitInclude_apply]
  · have h2 : RingHom.snd R S (prodCenterSnd R S : R × S) = 1 := rfl
    rw [Submonoid.smul_def, (splitInclude (RingHom.snd R S) P).map_smul,
      ModuleCat.restrictScalars.smul_def, h2, one_smul, splitInclude_apply]

@[simp] theorem prodModuleLinearEquiv_symm_tmul (P : ModuleCat.{v} (R × S)) (r : R) (p₁ : P)
    (s : S) (p₂ : P) :
    (prodModuleLinearEquiv R S P).symm
        (ModuleCat.restrictScalarsAddEquiv (RingHom.fst R S)
          (ModuleCat.of R (BalancedExtension (RingHom.fst R S) P)) (tmul (RingHom.fst R S) r p₁),
        ModuleCat.restrictScalarsAddEquiv (RingHom.snd R S)
          (ModuleCat.of S (BalancedExtension (RingHom.snd R S) P)) (tmul (RingHom.snd R S) s p₂)) =
      (r, (0 : S)) • p₁ + ((0 : R), s) • p₂ := by
  simp only [prodModuleLinearEquiv, LinearEquiv.trans_symm, LinearEquiv.prodCongr_symm,
    LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply,
    IsIdempotentElem.smulTopProdEquiv_symm_apply, splitSummandEquiv_symm_apply]
  rw [splitLift_tmul, splitLift_tmul, AddMonoidHom.inl_apply, AddMonoidHom.inr_apply]

end Prod

section Monoidal

open MonoidalCategory

variable {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)

/-- The `S`-linear equivalence `Q ⊗_S (S ⊗_R P) ≃ Q ⊗_R P`, `q ⊗ (s ⊗ p) ↦ s q ⊗ p`, underlying
`TauCeti.BalancedExtension.restrictScalarsTensorIso`: identify `S ⊗_R P` with Mathlib's extension
of scalars and cancel the base change. -/
private noncomputable def restrictScalarsTensorEquiv (Q : ModuleCat.{u} S) (P : ModuleCat.{u} R) :
    letI := f.toAlgebra
    letI : Module R Q := Module.compHom Q f
    haveI : IsScalarTower R S Q := ⟨fun r s q ↦ mul_smul (f r) s q⟩
    TensorProduct S Q (BalancedExtension f P) ≃ₗ[S] TensorProduct R Q P :=
  letI := f.toAlgebra
  letI : Module R Q := Module.compHom Q f
  haveI : IsScalarTower R S Q := ⟨fun r s q ↦ mul_smul (f r) s q⟩
  let e₁ : TensorProduct S Q (BalancedExtension f P) ≃ₗ[S]
      TensorProduct S Q (TensorProduct R S P) :=
    TensorProduct.congr (LinearEquiv.refl S Q) ((extendScalarsIso f).app P).toLinearEquiv
  e₁.trans (TensorProduct.AlgebraTensorModule.cancelBaseChange R S S Q P)

private theorem restrictScalarsTensorEquiv_tmul (Q : ModuleCat.{u} S) (P : ModuleCat.{u} R)
    (q : Q) (s : S) (p : P) :
    letI := f.toAlgebra
    letI : Module R Q := Module.compHom Q f
    haveI : IsScalarTower R S Q := ⟨fun r s q ↦ mul_smul (f r) s q⟩
    restrictScalarsTensorEquiv f Q P (q ⊗ₜ[S] tmul f s p) = (s • q) ⊗ₜ[R] p :=
  -- The instances of the statement.
  letI := f.toAlgebra
  letI : Module R Q := Module.compHom Q f
  haveI : IsScalarTower R S Q := ⟨fun r s q ↦ mul_smul (f r) s q⟩
  -- The comparison with `ModuleCat.extendScalars` sends `tmul f s p` to `s ⊗ₜ p`, which
  -- `cancelBaseChange` sends to `s • q ⊗ₜ p`.
  (congrArg (TensorProduct.AlgebraTensorModule.cancelBaseChange R S S Q P)
    ((TensorProduct.congr_tmul _ _ _ _).trans
      (congrArg (q ⊗ₜ[S] ·) (extendScalarsIso_hom_app_tmul f P s p)))).trans
    (TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul R S S q p s)

/-- **The projection formula for modules.** For commutative rings, an `S`-module `Q` and an
`R`-module `P`, the `R`-module `Q ⊗_S (S ⊗_R P)`, with scalars restricted along `f`, is
`Q ⊗_R P`, by `q ⊗ (s ⊗ p) ↦ s q ⊗ p`
(`TauCeti.BalancedExtension.restrictScalarsTensorIso_hom_tmul`). -/
noncomputable def restrictScalarsTensorIso (Q : ModuleCat.{u} S)
    (P : ModuleCat.{u} R) :
    (ModuleCat.restrictScalars f).obj (Q ⊗ (functor.{u, u, u} f).obj P) ≅
      (ModuleCat.restrictScalars f).obj Q ⊗ P :=
  letI := f.toAlgebra
  letI : Module R Q := Module.compHom Q f
  haveI : IsScalarTower R S Q := ⟨fun r s q ↦ mul_smul (f r) s q⟩
  -- The `S`-linear equivalence is `R`-linear for the restricted scalars, because `f r` acts on
  -- `Q ⊗_R P` as `r` does.
  let e := restrictScalarsTensorEquiv f Q P
  f.restrictScalarsIsoOfAddEquiv e.toAddEquiv fun r x ↦
    (e.map_smul (f r) x).trans (algebraMap_smul S r (e x))

@[simp]
theorem restrictScalarsTensorIso_hom_tmul (Q : ModuleCat.{u} S)
    (P : ModuleCat.{u} R) (q : Q) (s : S) (p : P) :
    (restrictScalarsTensorIso f Q P).hom
        (q ⊗ₜ[S] tmul f s p : TensorProduct S Q (BalancedExtension f P)) =
      ((s • q : Q) ⊗ₜ[R] p : TensorProduct R ((ModuleCat.restrictScalars f).obj Q) P) :=
  (RingHom.restrictScalarsIsoOfAddEquiv_hom_apply f _ _ _).trans
    (restrictScalarsTensorEquiv_tmul f Q P q s p)

@[simp]
theorem restrictScalarsTensorIso_inv_tmul (Q : ModuleCat.{u} S)
    (P : ModuleCat.{u} R) (q : Q) (p : P) :
    (restrictScalarsTensorIso f Q P).inv
        (q ⊗ₜ[R] p : TensorProduct R ((ModuleCat.restrictScalars f).obj Q) P) =
      (q ⊗ₜ[S] tmul f 1 p : TensorProduct S Q (BalancedExtension f P)) := by
  have h := restrictScalarsTensorIso_hom_tmul f Q P q 1 p
  rw [one_smul] at h
  rw [← h]
  exact ModuleCat.inv_hom_apply (restrictScalarsTensorIso f Q P) _

end Monoidal

end TauCeti.BalancedExtension
