/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Basic
public import TauCeti.Algebra.AlgebraicGroup.ConstantGroup.SemidirectProduct.Points
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Automorphism
public import TauCeti.Algebra.AlgebraicGroup.Hopf.RightTransversal

/-!
# Split extensions of a finite group by an affine group

Let `N` and `L` be affine group schemes over `R` with coordinate rings `D` and `C`, let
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

## Main results

* `TauCeti.ConstantGroup.IsSplitExtension.isRightTransversal`: the elements of `Γ` are a right
  transversal of `N` in `L`. So the coordinate ring of `L` is `Γ → D`, by
  `BialgHom.IsRightTransversal.algEquiv`.
* `TauCeti.ConstantGroup.IsSplitExtension.baseChange`: stability under base change.
* `TauCeti.ConstantGroup.isRightTransversal_coordinateInl`: the elements of a finite group acting on
  an affine group scheme are a right transversal of it in the semidirect product.
* `TauCeti.ConstantGroup.isSplitExtension_semidirectProduct`: the semidirect product of an affine
  group scheme with a finite constant group is a split extension.
* `TauCeti.ConstantGroup.isSplitExtension_semidirectProduct_monoidAlgebraAut`: the case of the
  diagonalizable group `D(G)`, for an action of the finite group on `G`.
* `TauCeti.ConstantGroup.isSplitExtension_counitBialgHom`: a finite constant group is a split
  extension of itself by the trivial group.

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
structure IsSplitExtension {R C D Γ : Type*} [CommSemiring R] [CommSemiring C] [HopfAlgebra R C]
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

variable {R C D Γ : Type*} [CommSemiring R] [CommSemiring C] [HopfAlgebra R C]
    [CommSemiring D] [Bialgebra R D] [Monoid Γ] {f : C →ₐc[R] D} {s : Γ →* WithConv (C →ₐ[R] R)}
    {ρ : Representation R Γ D} (h : IsSplitExtension f s ρ)

include h in
/-- The elements of `Γ` are a right transversal of `N` in `L`. -/
theorem isRightTransversal : f.IsRightTransversal s :=
  BialgHom.isRightTransversal_iff.mpr h.bijective

include h in
/-- The coordinate ring of `L` is free if that of `N` is. -/
theorem free [Finite Γ] [Module.Free R D] : Module.Free R C :=
  .of_equiv h.isRightTransversal.algEquiv.toLinearEquiv.symm

/-- Split extensions do not change under an isomorphism `e` of the coordinate ring of `L`. -/
theorem comp_of_bijective (h : IsSplitExtension f s ρ) {C' : Type*} [CommSemiring C']
    [HopfAlgebra R C'] {e : C' →ₐc[R] C} (he : Function.Bijective e) :
    IsSplitExtension (f.comp e) ((BialgHom.mapDomain e).comp s) ρ where
  bijective := by
    simp only [MonoidHom.comp_apply, BialgHom.restrictMulRight_comp]
    exact h.bijective.comp he
  restrictMulRight_eq γ x := by
    rw [MonoidHom.comp_apply, BialgHom.restrictMulRight_comp, BialgHom.restrictMulLeft_comp,
      h.restrictMulRight_eq]

end Basic

section BaseChange

variable {R C D Γ A D' : Type*} [CommSemiring R] [CommSemiring C] [HopfAlgebra R C]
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
      (h.isRightTransversal.algEquiv.toLinearEquiv.baseChange R A C (Γ → D)).trans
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

section TrivialGroup

variable {R Γ : Type*} [CommRing R] [Finite Γ] [Group Γ]

/-- The restriction of a function on the constant group to the translate of the trivial group by an
element is the value at this element. -/
theorem restrictMulRight_counitBialgHom (γ : Γ) (x : coordinateRing R Γ) :
    (Bialgebra.counitBialgHom R (coordinateRing R Γ)).restrictMulRight (toPoints R Γ γ) x =
      eval R Γ γ x :=
  (CommSemiring.counit_apply R _).symm.trans
    ((BialgHom.counit_restrictMulRight (Bialgebra.counitBialgHom R _) (toPoints R Γ γ) x).trans
      (DFunLike.congr_fun (toPoints_apply R Γ γ) x))

variable (R Γ) in
/-- A finite constant group is a split extension of itself by the trivial group. -/
theorem isSplitExtension_counitBialgHom :
    IsSplitExtension (Bialgebra.counitBialgHom R (coordinateRing R Γ)) (toPoints R Γ)
      (Representation.trivial R Γ R) where
  bijective := by
    convert (functionAlgEquiv R Γ).bijective using 1
    ext x y
    exact (restrictMulRight_counitBialgHom y x).trans (eval_apply R Γ y x)
  restrictMulRight_eq y x := by
    rw [Representation.trivial_apply, restrictMulRight_counitBialgHom, ← toPoints_apply,
      ← BialgHom.counit_restrictMulLeft (Bialgebra.counitBialgHom R _)]
    exact CommSemiring.counit_apply R _

end TrivialGroup

section SemidirectProduct

open CategoryTheory

universe u

variable {R : Type u} [CommRing R] {Γ : Type u} [Finite Γ] [Group Γ]
  {H : _root_.CommHopfAlgCat.{u} R} (φ : Γ →* Aut H)

/-- The function `n ↦ x (n * γ)` on `Spec H` is the `γ`-component of `x`. -/
theorem restrictMulRight_semidirectPoint_inr (γ : Γ) (x : (action φ).coordinateHopfAlgebra) :
    (action φ).coordinateInl.hom.restrictMulRight
        (semidirectPoint φ R (SemidirectProduct.inr γ)) x = semidirectProductAlgEquiv φ x γ := by
  rw [← ofConv_toConv (BialgHom.restrictMulRight _ _), BialgHom.toConv_restrictMulRight,
    mapValue_semidirectPoint_inr, ← semidirectPoint_inl_id, ← map_mul, ofConv_semidirectPoint_apply]
  simp

/-- The function `n ↦ x (γ * n)` on `Spec H` is the image under `φ γ⁻¹` of the `γ`-component of `x`.
-/
theorem restrictMulLeft_semidirectPoint_inr (γ : Γ) (x : (action φ).coordinateHopfAlgebra) :
    (action φ).coordinateInl.hom.restrictMulLeft
        (semidirectPoint φ R (SemidirectProduct.inr γ)) x =
      (φ γ⁻¹).asIso.hom.hom (semidirectProductAlgEquiv φ x γ) := by
  rw [← ofConv_toConv (BialgHom.restrictMulLeft _ _), BialgHom.toConv_restrictMulLeft,
    mapValue_semidirectPoint_inr, ← semidirectPoint_inl_id, ← map_mul, ofConv_semidirectPoint_apply]
  simp

/-- The elements of `Γ` are a right transversal of `Spec H` in `Spec H ⋊ Γ`. -/
theorem isRightTransversal_coordinateInl :
    (action φ).coordinateInl.hom.IsRightTransversal
      ((semidirectPoint φ R).comp SemidirectProduct.inr) := by
  rw [BialgHom.isRightTransversal_iff]
  convert (semidirectProductAlgEquiv φ).bijective using 1
  ext x γ
  exact restrictMulRight_semidirectPoint_inr φ γ x

/-- **The semidirect product with a finite constant group is a split extension.** Here `ρ` is the
action `φ` of `Γ` on `H`, as a representation. -/
theorem isSplitExtension_semidirectProduct (ρ : Representation R Γ H)
    (hρ : ∀ γ x, ρ γ x = (φ γ).asIso.hom.hom x) :
    IsSplitExtension (action φ).coordinateInl.hom
      ((semidirectPoint φ R).comp SemidirectProduct.inr) ρ where
  bijective := BialgHom.isRightTransversal_iff.mp (isRightTransversal_coordinateInl φ)
  restrictMulRight_eq γ x := by
    rw [MonoidHom.comp_apply, restrictMulRight_semidirectPoint_inr,
      restrictMulLeft_semidirectPoint_inr, hρ]
    simp

/-- For an action of a finite group `Γ` on a commutative group `G` by automorphisms, `D(G) ⋊ Γ` is a
split extension of `Γ` by `D(G)`. -/
theorem isSplitExtension_semidirectProduct_monoidAlgebraAut (R : Type u) [CommRing R] (Γ : Type u)
    [Group Γ] [Finite Γ] (G : Type u) [CommGroup G] [MulDistribMulAction Γ G] :
    IsSplitExtension (action (DiagonalizableGroup.monoidAlgebraAut R Γ G)).coordinateInl.hom
      ((semidirectPoint _ R).comp SemidirectProduct.inr) (.ofMulAction R Γ G) :=
  isSplitExtension_semidirectProduct _ _ fun γ x ↦ by
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | single g r => simp

end SemidirectProduct

end TauCeti.ConstantGroup
