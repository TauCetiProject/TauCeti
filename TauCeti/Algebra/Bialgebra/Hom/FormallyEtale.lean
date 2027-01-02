/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Bialgebra.Hom
public import Mathlib.RingTheory.Etale.Basic

/-!
# Lifting bialgebra morphisms out of a formally étale bialgebra

Let `A` be a commutative bialgebra over a commutative ring `R` whose underlying algebra is formally
étale, and let `g : B → C` be a surjective morphism of commutative bialgebras with nilpotent kernel.
Every bialgebra morphism `f : A → C` lifts uniquely along `g` to a bialgebra morphism `A → B`.

The underlying algebra morphism is the unique lift provided by formal étaleness. It commutes with
the comultiplications because the two resulting algebra maps `A → B ⊗ B` agree after composition
with `g ⊗ g`, whose kernel is again nilpotent.

For affine monoid schemes this says that a homomorphism from a closed submonoid `Spec C` of `Spec B`
defined by a nilpotent ideal to a formally étale monoid scheme `Spec A` extends uniquely to a
homomorphism from `Spec B`.

## Main declarations

* `BialgHom.ext_of_formallyUnramified`: uniqueness of lifts out of a formally unramified bialgebra.
* `BialgHom.map_comp_comulAlgHom_of_comp_eq`: an algebra morphism out of a formally unramified
  bialgebra which lifts a bialgebra morphism is compatible with the comultiplications.
* `BialgHom.liftOfFormallyEtale`: the lift of a bialgebra morphism.
* `BialgHom.comp_liftOfFormallyEtale` and `BialgHom.liftOfFormallyEtale_unique`: it is the only
  lift.

## References

* The Stacks Project, tag 00UP.
-/

public section

open scoped TensorProduct

namespace BialgHom

variable {R A B C : Type*} [CommRing R] [CommRing A] [CommRing B] [CommRing C]
  [Bialgebra R A] [Bialgebra R B] [Bialgebra R C]

/-- Two bialgebra morphisms out of a formally unramified bialgebra which agree after composition
with an algebra morphism `g` with nilpotent kernel are equal. -/
theorem ext_of_formallyUnramified [Algebra.FormallyUnramified R A] {D : Type*} [Ring D]
    [Algebra R D] {g : B →ₐ[R] D} (hker : IsNilpotent (RingHom.ker (g : B →+* D)))
    {f₁ f₂ : A →ₐc[R] B} (h : g.comp (f₁ : A →ₐ[R] B) = g.comp (f₂ : A →ₐ[R] B)) : f₁ = f₂ :=
  coe_toAlgHom_injective <|
    Algebra.FormallyUnramified.ext' (g : B →+* D) hker _ _ (DFunLike.congr_fun h)

/-- An algebra morphism `φ : A → B` lifting a bialgebra morphism along a surjective bialgebra
morphism with nilpotent kernel is compatible with the comultiplications if `A` is formally
unramified. -/
theorem map_comp_comulAlgHom_of_comp_eq [Algebra.FormallyUnramified R A] {f : A →ₐc[R] C}
    {g : B →ₐc[R] C} (hg : Function.Surjective g) (hker : IsNilpotent (RingHom.ker (g : B →+* C)))
    {φ : A →ₐ[R] B} (hφ : (g : B →ₐ[R] C).comp φ = f) :
    (Algebra.TensorProduct.map φ φ).comp (Bialgebra.comulAlgHom R A) =
      (Bialgebra.comulAlgHom R B).comp φ := by
  -- The kernel of `g ⊗ g` is nilpotent, so it suffices to compare after applying `g ⊗ g`.
  have hnil : IsNilpotent (RingHom.ker (Algebra.TensorProduct.map (g : B →ₐ[R] C)
      (g : B →ₐ[R] C) : B ⊗[R] B →+* C ⊗[R] C)) := by
    rw [Algebra.TensorProduct.map_ker _ _ hg hg]
    exact (Commute.all _ _).isNilpotent_add (hker.map (Ideal.mapHom _))
      (hker.map (Ideal.mapHom _))
  refine Algebra.FormallyUnramified.lift_unique' _ hnil _ _ ?_
  simp only [← AlgHom.comp_assoc, ← Algebra.TensorProduct.map_comp, hφ, map_comp_comulAlgHom]
  simp only [AlgHom.comp_assoc, hφ]

variable [Algebra.FormallyEtale R A] (f : A →ₐc[R] C) (g : B →ₐc[R] C)
  (hg : Function.Surjective g) (hker : IsNilpotent (RingHom.ker (g : B →+* C)))

/-- The unique lift of a bialgebra morphism `f : A → C` out of a formally étale bialgebra along a
surjective bialgebra morphism `g : B → C` with nilpotent kernel. -/
noncomputable def liftOfFormallyEtale : A →ₐc[R] B :=
  let φ := Algebra.FormallySmooth.liftOfSurjective (f : A →ₐ[R] C) (g : B →ₐ[R] C) hg hker
  have hφ (a : A) : g (φ a) = f a :=
    Algebra.FormallySmooth.liftOfSurjective_apply (f : A →ₐ[R] C) (g : B →ₐ[R] C) hg hker a
  .ofAlgHom φ
    (AlgHom.ext fun a ↦ by
      simpa [hφ] using (CoalgHomClass.counit_comp_apply g (φ a)).symm)
    (map_comp_comulAlgHom_of_comp_eq hg hker (AlgHom.ext hφ))

/-- The underlying algebra morphism of the lift is the lift provided by formal smoothness. -/
@[simp]
theorem liftOfFormallyEtale_toAlgHom :
    (f.liftOfFormallyEtale g hg hker).toAlgHom =
      Algebra.FormallySmooth.liftOfSurjective (f : A →ₐ[R] C) (g : B →ₐ[R] C) hg hker := (rfl)

/-- The lift composed with `g` is the given bialgebra morphism. -/
@[simp]
theorem comp_liftOfFormallyEtale : g.comp (f.liftOfFormallyEtale g hg hker) = f :=
  coe_toAlgHom_injective <| by
    rw [comp_toAlgHom, liftOfFormallyEtale_toAlgHom]
    exact Algebra.FormallySmooth.comp_liftOfSurjective _ _ hg hker

/-- The lift at `a : A` is an element of `B` over `f a`. -/
@[simp]
theorem liftOfFormallyEtale_apply (a : A) : g (f.liftOfFormallyEtale g hg hker a) = f a :=
  DFunLike.congr_fun (f.comp_liftOfFormallyEtale g hg hker) a

/-- The lift is the only bialgebra morphism which composed with `g` is the given one. -/
theorem liftOfFormallyEtale_unique {f' : A →ₐc[R] B} (h : g.comp f' = f) :
    f' = f.liftOfFormallyEtale g hg hker :=
  ext_of_formallyUnramified (g := (g : B →ₐ[R] C)) hker <|
    congrArg toAlgHom (h.trans (f.comp_liftOfFormallyEtale g hg hker).symm)

end BialgHom
