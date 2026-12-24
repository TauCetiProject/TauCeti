/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Basic
public import TauCeti.Algebra.AlgebraicGroup.BaseChange.Basic
public import TauCeti.Algebra.AlgebraicGroup.ConstantGroup.SemidirectProduct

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

* `TauCeti.ConstantGroup.restrictMulRight` and `TauCeti.ConstantGroup.restrictMulLeft`: the
  functions `n ↦ x (n * g)` and `n ↦ x (g * n)` on `N`, for a function `x` on `L` and a point `g`.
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

section Restriction

variable {R C D : Type*} [CommSemiring R] [Semiring C] [Bialgebra R C] [CommSemiring D]
  [Bialgebra R D] (f : C →ₐc[R] D) (g : WithConv (C →ₐ[R] R))

/-- The function `n ↦ x (n * g)` on `N`, for a function `x` on `L` and a point `g` of `L`. Here
`f : C → D` is the restriction of functions along a homomorphism `N → L`. -/
noncomputable def restrictMulRight : C →ₐ[R] D :=
  (toConv (f : C →ₐ[R] D) * AlgHom.mapValue (Algebra.ofId R D) g).ofConv

/-- The function `n ↦ x (g * n)` on `N`, for a function `x` on `L` and a point `g` of `L`. Here
`f : C → D` is the restriction of functions along a homomorphism `N → L`. -/
noncomputable def restrictMulLeft : C →ₐ[R] D :=
  (AlgHom.mapValue (Algebra.ofId R D) g * toConv (f : C →ₐ[R] D)).ofConv

/-- `n ↦ x (n * g)` is the restriction to `N` of the contraction of `comul x` with `g` on the right.
-/
theorem toLinearMap_restrictMulRight :
    (restrictMulRight f g).toLinearMap =
      (f : C →ₐ[R] D).toLinearMap ∘ₗ LinearMap.tensorComponent g.ofConv.toLinearMap ∘ₗ comul := by
  have h : (Algebra.TensorProduct.lift (f : C →ₐ[R] D) ((Algebra.ofId R D).comp g.ofConv)
      fun _ _ ↦ .all _ _).toLinearMap =
      (f : C →ₐ[R] D).toLinearMap ∘ₗ LinearMap.tensorComponent g.ofConv.toLinearMap := by
    ext a b
    simp [Algebra.ofId_apply, Algebra.smul_def, mul_comm, AlgHomClass.commutes]
  ext x
  rw [restrictMulRight, AlgHom.mapValue_apply]
  exact (AlgHom.convMul_apply _ _ x).trans (LinearMap.congr_fun h (comul x))

/-- `n ↦ x (g * n)` is the restriction to `N` of the contraction of `comul x` with `g` on the left.
-/
theorem toLinearMap_restrictMulLeft :
    (restrictMulLeft f g).toLinearMap =
      (f : C →ₐ[R] D).toLinearMap ∘ₗ (TensorProduct.lid R C).toLinearMap ∘ₗ
        g.ofConv.toLinearMap.rTensor C ∘ₗ comul := by
  have h : (Algebra.TensorProduct.lift ((Algebra.ofId R D).comp g.ofConv) (f : C →ₐ[R] D)
      fun _ _ ↦ .all _ _).toLinearMap =
      (f : C →ₐ[R] D).toLinearMap ∘ₗ (TensorProduct.lid R C).toLinearMap ∘ₗ
        g.ofConv.toLinearMap.rTensor C := by
    ext a b
    simp [Algebra.ofId_apply, Algebra.smul_def, AlgHomClass.commutes]
  ext x
  rw [restrictMulLeft, AlgHom.mapValue_apply]
  exact (AlgHom.convMul_apply _ _ x).trans (LinearMap.congr_fun h (comul x))

/-- Translation by the identity does nothing. -/
@[simp]
theorem restrictMulRight_one : restrictMulRight f 1 = (f : C →ₐ[R] D) := by
  rw [restrictMulRight, map_one, mul_one, ofConv_toConv]

/-- The value of `n ↦ x (n * g)` at the identity is `x g`. -/
@[simp]
theorem counit_restrictMulRight (x : C) :
    counit (R := R) (restrictMulRight f g x) = g.ofConv x := by
  have h : (Bialgebra.counitAlgHom R D).comp (restrictMulRight f g) = g.ofConv := by
    rw [restrictMulRight, AlgHom.comp_convMul_distrib, AlgHom.mapValue_apply, ofConv_toConv,
      ofConv_toConv, ← AlgHom.comp_assoc, Algebra.comp_ofId, Algebra.ofId_self, AlgHom.id_comp]
    have h₁ : toConv ((Bialgebra.counitAlgHom R D).comp (f : C →ₐ[R] D)) =
        (1 : WithConv (C →ₐ[R] R)) := by
      ext; simp
    rw [h₁, toConv_ofConv, one_mul]
  exact DFunLike.congr_fun h x

end Restriction

/-- **Split extensions.** The homomorphism `N → L` with restriction of functions `f : C → D` and the
homomorphism `s : Γ → L(R)` present `L` as the semidirect product `N ⋊ Γ`, where `γ` acts on
functions on `N` by `(ρ γ y) n = y (γ⁻¹ * n * γ)`. -/
structure IsSplitExtension {R C D Γ : Type*} [CommSemiring R] [Semiring C] [Bialgebra R C]
    [CommSemiring D] [Bialgebra R D] [Monoid Γ] (f : C →ₐc[R] D) (s : Γ →* WithConv (C →ₐ[R] R))
    (ρ : Representation R Γ D) : Prop where
  /-- The map `N × Γ → L`, `(n, γ) ↦ n * γ`, is an isomorphism. -/
  bijective : Function.Bijective fun (x : C) (γ : Γ) ↦ restrictMulRight f (s γ) x
  /-- The relation `n * γ = γ * (γ⁻¹ * n * γ)`. -/
  restrictMulRight_eq (γ : Γ) (x : C) :
    restrictMulRight f (s γ) x = ρ γ (restrictMulLeft f (s γ) x)

namespace IsSplitExtension

section Basic

variable {R C D Γ : Type*} [CommSemiring R] [Semiring C] [Bialgebra R C]
    [CommSemiring D] [Bialgebra R D] [Monoid Γ] {f : C →ₐc[R] D} {s : Γ →* WithConv (C →ₐ[R] R)}
    {ρ : Representation R Γ D} (h : IsSplitExtension f s ρ)

/-- A function on `L` is a family of functions on `N` indexed by `Γ`. -/
noncomputable def algEquiv : C ≃ₐ[R] (Γ → D) :=
  .ofBijective (AlgHom.pi fun γ ↦ restrictMulRight f (s γ)) h.bijective

/-- The component at `γ` of the function `x` on `L` is `n ↦ x (n * γ)`. -/
@[simp]
theorem algEquiv_apply (x : C) (γ : Γ) : h.algEquiv x γ = restrictMulRight f (s γ) x :=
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

omit [Monoid Γ] in
/-- Right translation by a point commutes with base change. -/
theorem restrictMulRight_baseChange (e : A ⊗[R] D ≃ₐc[A] D') (g : WithConv (C →ₐ[R] R)) (a : A)
    (x : C) :
    restrictMulRight (e.toBialgHom.comp (Bialgebra.TensorProduct.map (BialgHom.id A A) f))
        (AlgHom.baseChangePointsMulEquiv (AlgHom.mapValue (Algebra.ofId R A) g)) (a ⊗ₜ x) =
      e (a ⊗ₜ restrictMulRight f g x) := by
  rw [← AlgHom.toLinearMap_apply, ← AlgHom.toLinearMap_apply, toLinearMap_restrictMulRight,
    toLinearMap_restrictMulRight]
  simp only [LinearMap.comp_apply, TensorProduct.comul_tmul]
  induction comul (R := R) x with
  | add y z hy hz => simp only [tmul_add, map_add, hy, hz]
  | tmul y z => simp [mul_comm a, ← Algebra.smul_def, TensorProduct.smul_tmul']

omit [Monoid Γ] in
/-- Left translation by a point commutes with base change. -/
theorem restrictMulLeft_baseChange (e : A ⊗[R] D ≃ₐc[A] D') (g : WithConv (C →ₐ[R] R)) (a : A)
    (x : C) :
    restrictMulLeft (e.toBialgHom.comp (Bialgebra.TensorProduct.map (BialgHom.id A A) f))
        (AlgHom.baseChangePointsMulEquiv (AlgHom.mapValue (Algebra.ofId R A) g)) (a ⊗ₜ x) =
      e (a ⊗ₜ restrictMulLeft f g x) := by
  rw [← AlgHom.toLinearMap_apply, ← AlgHom.toLinearMap_apply, toLinearMap_restrictMulLeft,
    toLinearMap_restrictMulLeft]
  simp only [LinearMap.comp_apply, TensorProduct.comul_tmul]
  induction comul (R := R) x with
  | add y z hy hz => simp only [tmul_add, map_add, hy, hz]
  | tmul y z => simp

/-- **Split extensions are stable under base change.** The coordinate ring of the base change of `N`
is allowed to be any bialgebra `D'` over `A` with an isomorphism `e : A ⊗[R] D ≃ₐc[A] D'`. -/
theorem baseChange [Finite Γ] (h : IsSplitExtension f s ρ) (e : A ⊗[R] D ≃ₐc[A] D')
    (ρ' : Representation A Γ D') (he : ∀ γ d, e (1 ⊗ₜ ρ γ d) = ρ' γ (e (1 ⊗ₜ d))) :
    IsSplitExtension
      (e.toBialgHom.comp (Bialgebra.TensorProduct.map (BialgHom.id A A) f))
      (AlgHom.baseChangePointsMulEquiv.toMonoidHom.comp
        ((AlgHom.mapValue (Algebra.ofId R A)).comp s)) ρ' where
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
      refine (restrictMulRight_baseChange e (s γ) a x).trans ?_
      simp [E]
  restrictMulRight_eq γ t := by
    induction t with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a x =>
      have he' (d : D) : e (a ⊗ₜ ρ γ d) = ρ' γ (e (a ⊗ₜ d)) := by
        simpa [← map_smul, TensorProduct.smul_tmul'] using congr(a • $(he γ d))
      refine (restrictMulRight_baseChange e (s γ) a x).trans ?_
      rw [h.restrictMulRight_eq, he']
      exact congr(ρ' γ $(restrictMulLeft_baseChange e (s γ) a x)).symm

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

private theorem mapDomain_coordinateInr_eval (γ : Γ) :
    BialgHom.mapDomain (action φ).coordinateInr.hom
        (toConv ((Algebra.ofId R H).comp (eval R Γ γ))) =
      AlgHom.mapValue (Algebra.ofId R H) (semidirectProductPoints φ γ) := by
  rw [semidirectProductPoints, MonoidHom.comp_apply, AlgHom.mapValue_apply,
    BialgHom.mapDomain_apply, BialgHom.mapDomain_apply, toPoints_apply]
  -- Both sides are the composite of the same three algebra maps.
  rfl

/-- The function `n ↦ x (n * γ)` on `Spec H` is the `γ`-component of `x`. -/
theorem restrictMulRight_semidirectProductPoints (γ : Γ) (x : (action φ).coordinateHopfAlgebra) :
    restrictMulRight (action φ).coordinateInl.hom (semidirectProductPoints φ γ) x =
      semidirectProductAlgEquiv φ x γ := by
  have h := (action φ).ofConv_mapDomain_coordinateInl_mul_mapDomain_coordinateInr (.of R H)
    (toConv (AlgHom.id R H)) (toConv ((Algebra.ofId R H).comp (eval R Γ γ)))
  rw [mapDomain_coordinateInr_eval, BialgHom.mapDomain_apply, ofConv_toConv, AlgHom.id_comp] at h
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
    rw [action_act_eval, mapDomain_coordinateInr_eval, BialgHom.mapDomain_apply,
      BialgHom.mapDomain_apply, BialgHom.mapDomain_apply] at h
    have h' : restrictMulLeft (action φ).coordinateInl.hom (semidirectProductPoints φ γ) =
      ((φ γ⁻¹).asIso.hom.hom : H →ₐ[R] H).comp
        (restrictMulRight (action φ).coordinateInl.hom (semidirectProductPoints φ γ)) := by
      rw [restrictMulLeft, restrictMulRight, AlgHom.comp_convMul_distrib, AlgHom.mapValue_apply,
        ofConv_toConv, ofConv_toConv, ← AlgHom.comp_assoc, Algebra.comp_ofId]
      rw [AlgHom.mapValue_apply] at h
      exact congrArg ofConv h
    rw [h', hρ]
    simp

end SemidirectProduct

end TauCeti.ConstantGroup
