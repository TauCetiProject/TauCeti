/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Basic
public import TauCeti.Algebra.AlgebraicGroup.ConstantGroup.SemidirectProduct
public import TauCeti.Algebra.AlgebraicGroup.Hopf.RestrictTranslation

/-!
# Split extensions of a finite group by an affine group

Let `N` and `L` be affine monoid schemes over `R` with coordinate rings `D` and `C`, let
`f : C → D` be the restriction of functions along a homomorphism `N → L`, and let `s : Γ → L(R)` be
a homomorphism from a finite group. This file defines when these data present `L` as the semidirect
product `N ⋊ Γ`: the map `N × Γ → L`, `(n, γ) ↦ n * γ`, is an isomorphism, and conjugation by `γ` on
`N` is a given automorphism of `D`. Functions on `L` are then families of functions on `N`, indexed
by `Γ`.

The condition refers only to the two maps `f` and `s`. So it can be checked for the coordinate ring
of the categorical semidirect product, and it is stable under every base change, where the
coordinate ring `A ⊗[R] C` is not by definition that of a semidirect product.

## Main definitions

* `TauCeti.ConstantGroup.IsSplitExtension`: the condition above.
* `TauCeti.ConstantGroup.IsSplitExtension.algEquiv`: the coordinate ring of `L` is `Γ → D`.

## Main results

* `TauCeti.ConstantGroup.IsSplitExtension.baseChange`: stability under base change.
* `TauCeti.ConstantGroup.isSplitExtension_semidirectProduct`: the semidirect product of an affine
  group scheme with a finite constant group is a split extension.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, I.2.6 (semidirect products).
-/

public section

open Coalgebra TensorProduct WithConv

namespace TauCeti.ConstantGroup

/-- **Split extensions.** Let `N → L` be a homomorphism with restriction of functions `f : C → D`,
and let `s : Γ → L(R)` be a homomorphism. The condition is that `x ↦ (γ ↦ (n ↦ x (n * γ)))` is a
bijection from the functions on `L` to the families of functions on `N` indexed by `Γ`, and that
`x (n * γ) = (ρ γ y) n` for `y n = x (γ * n)`.

If `Γ` is a finite group, then this says that `L` is the semidirect product `N ⋊ Γ`, where `γ` acts
on functions on `N` by `(ρ γ y) n = y (γ⁻¹ * n * γ)`. For an infinite `Γ` the families of functions
on `N` are in general not the functions on `N × Γ`. -/
structure IsSplitExtension {R C D Γ : Type*} [CommSemiring R] [Semiring C] [Bialgebra R C]
    [CommSemiring D] [Bialgebra R D] [Monoid Γ] (f : C →ₐc[R] D) (s : Γ →* WithConv (C →ₐ[R] R))
    (ρ : Representation R Γ D) : Prop where
  /-- A function `x` on `L` is the same as the family of the functions `n ↦ x (n * γ)` on `N`. For a
  finite `Γ` this says that the map `N × Γ → L`, `(n, γ) ↦ n * γ`, is an isomorphism. -/
  bijective : Function.Bijective fun (x : C) (γ : Γ) ↦ f.restrictMulRight (s γ) x
  /-- The function `n ↦ x (n * γ)` is the image under `ρ γ` of the function `n ↦ x (γ * n)`. For a
  group `Γ` this is the relation `n * γ = γ * (γ⁻¹ * n * γ)`. -/
  restrictMulRight_eq (γ : Γ) (x : C) :
    f.restrictMulRight (s γ) x = ρ γ (f.restrictMulLeft (s γ) x)

namespace IsSplitExtension

section Basic

variable {R C D Γ : Type*} [CommSemiring R] [Semiring C] [Bialgebra R C]
    [CommSemiring D] [Bialgebra R D] [Monoid Γ] {f : C →ₐc[R] D} {s : Γ →* WithConv (C →ₐ[R] R)}
    {ρ : Representation R Γ D} (h : IsSplitExtension f s ρ)

/-- A function on `L` is a family of functions on `N` indexed by `Γ`. -/
noncomputable def algEquiv : C ≃ₐ[R] (Γ → D) :=
  .ofBijective (AlgHom.pi fun γ ↦ f.restrictMulRight (s γ)) h.bijective

/-- The component at `γ` of the function `x` on `L` is `n ↦ x (n * γ)`. -/
@[simp]
theorem algEquiv_apply (x : C) (γ : Γ) : h.algEquiv x γ = f.restrictMulRight (s γ) x :=
  (rfl)

include h in
/-- The coordinate ring of `L` is free if that of `N` is. -/
theorem free [Finite Γ] [Module.Free R D] : Module.Free R C :=
  .of_equiv h.algEquiv.toLinearEquiv.symm

end Basic

section BaseChange

variable {R C D Γ A D' : Type*} [CommSemiring R] [Semiring C] [Bialgebra R C]
    [CommSemiring D] [Bialgebra R D] [Monoid Γ] {f : C →ₐc[R] D} {s : Γ →* WithConv (C →ₐ[R] R)}
    {ρ : Representation R Γ D} [CommSemiring A] [Algebra R A] [CommSemiring D'] [Bialgebra A D']

/-- **Split extensions are stable under base change.** The coordinate ring of the base change of `N`
is allowed to be any bialgebra `D'` over `A` with an isomorphism `e : A ⊗[R] D ≃ₐc[A] D'`. -/
theorem baseChange [Finite Γ] (h : IsSplitExtension f s ρ) (e : A ⊗[R] D ≃ₐc[A] D')
    (ρ' : Representation A Γ D') (he : ∀ γ d, e (1 ⊗ₜ ρ γ d) = ρ' γ (e (1 ⊗ₜ d))) :
    IsSplitExtension
      (e.toBialgHom.comp (Bialgebra.TensorProduct.map (BialgHom.id A A) f))
      ((AlgHom.pointsBaseChange A).comp s) ρ' where
  bijective := by
    classical
    let := Fintype.ofFinite Γ
    let E : A ⊗[R] C ≃ₗ[A] (Γ → D') :=
      (h.algEquiv.toLinearEquiv.baseChange R A C (Γ → D)).trans
        ((TensorProduct.piRight R A A fun _ : Γ ↦ D).trans
          (LinearEquiv.piCongrRight fun _ ↦ e.toLinearEquiv))
    convert E.bijective using 1
    ext t γ
    induction t with
    | add x y hx hy => exact (map_add _ x y).trans <| (congrArg₂ _ hx hy).trans (by simp)
    | tmul a x =>
      refine (BialgHom.restrictMulRight_baseChange e (s γ) a x).trans ?_
      simp [E]
  restrictMulRight_eq γ t := by
    induction t with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a x =>
      have he' (d : D) : e (a ⊗ₜ ρ γ d) = ρ' γ (e (a ⊗ₜ d)) := by
        simpa [← map_smul, TensorProduct.smul_tmul'] using congr(a • $(he γ d))
      refine (BialgHom.restrictMulRight_baseChange e (s γ) a x).trans ?_
      rw [h.restrictMulRight_eq, he']
      exact congr(ρ' γ $(BialgHom.restrictMulLeft_baseChange e (s γ) a x)).symm

end BaseChange

end IsSplitExtension

section SemidirectProduct

open CategoryTheory

universe u

variable {R : Type u} [CommRing R] {Γ : Type u} [Finite Γ] [Group Γ]
  {H : _root_.CommHopfAlgCat.{u} R} (φ : Γ →* Aut H)

/-- The elements of `Γ` as points of `Spec H ⋊ Γ`. -/
noncomputable def semidirectProductPoints :
    Γ →* WithConv ((action φ).coordinateHopfAlgebra →ₐ[R] R) :=
  (BialgHom.mapDomain (action φ).coordinateInr.hom).comp (toPoints R Γ)

/-- The point of `Spec H ⋊ Γ` given by `γ` is the image of the point `γ` of `Γ`. -/
theorem semidirectProductPoints_apply (γ : Γ) :
    semidirectProductPoints φ γ =
      BialgHom.mapDomain (action φ).coordinateInr.hom (toPoints R Γ γ) :=
  (rfl)

private theorem mapDomain_coordinateInr_eval (γ : Γ) :
    BialgHom.mapDomain (action φ).coordinateInr.hom
        (toConv ((Algebra.ofId R H).comp (eval R Γ γ))) =
      AlgHom.mapValue (Algebra.ofId R H) (semidirectProductPoints φ γ) := by
  rw [semidirectProductPoints_apply, ← BialgHom.mapDomain_mapValue_apply, AlgHom.mapValue_apply,
    toPoints_apply]

/-- The function `n ↦ x (n * γ)` on `Spec H` is the `γ`-component of `x`. -/
theorem restrictMulRight_semidirectProductPoints (γ : Γ) (x : (action φ).coordinateHopfAlgebra) :
    (action φ).coordinateInl.hom.restrictMulRight (semidirectProductPoints φ γ) x =
      semidirectProductAlgEquiv φ x γ := by
  have h := (action φ).ofConv_mapDomain_coordinateInl_mul_mapDomain_coordinateInr (.of R H)
    (toConv (AlgHom.id R H)) (toConv ((Algebra.ofId R H).comp (eval R Γ γ)))
  rw [mapDomain_coordinateInr_eval, BialgHom.mapDomain_apply, ofConv_toConv, AlgHom.id_comp] at h
  rw [← ofConv_toConv (BialgHom.restrictMulRight _ _), BialgHom.toConv_restrictMulRight]
  exact (DFunLike.congr_fun h x).trans
    (lift_ofId_comp_eval_coordinateAlgEquiv φ (AlgHom.id R H) γ x)

/-- **The semidirect product with a finite constant group is a split extension.** Here `ρ` is the
action `φ` of `Γ` on `H`, as a representation. -/
theorem isSplitExtension_semidirectProduct (ρ : Representation R Γ H)
    (hρ : ∀ γ x, ρ γ x = (φ γ).asIso.hom.hom x) :
    IsSplitExtension (action φ).coordinateInl.hom (semidirectProductPoints φ) ρ where
  bijective := by
    convert (semidirectProductAlgEquiv φ).bijective using 1
    ext x γ
    exact restrictMulRight_semidirectProductPoints φ γ x
  restrictMulRight_eq γ x := by
    have h := (action φ).mapDomain_coordinateInr_mul_mapDomain_coordinateInl (.of R H)
      (toConv (AlgHom.id R H)) (toConv ((Algebra.ofId R H).comp (eval R Γ γ)))
    rw [action_act_eval, mapDomain_coordinateInr_eval] at h
    simp only [BialgHom.mapDomain_apply, AlgHom.id_comp] at h
    have h' :
        toConv ((action φ).coordinateInl.hom.restrictMulLeft (semidirectProductPoints φ γ)) =
          AlgHom.mapValue ((φ γ⁻¹).asIso.hom.hom : H →ₐ[R] H) (toConv
            ((action φ).coordinateInl.hom.restrictMulRight (semidirectProductPoints φ γ))) := by
      rw [BialgHom.toConv_restrictMulLeft, BialgHom.toConv_restrictMulRight, map_mul,
        AlgHom.mapValue_mapValue_ofId, h]
      simp only [AlgHom.mapValue_apply]
    rw [← ofConv_toConv (BialgHom.restrictMulLeft _ _), h', hρ]
    simp

end SemidirectProduct

end TauCeti.ConstantGroup
