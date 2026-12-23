/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Algebra.Equiv
public import TauCeti.Algebra.Category.FiniteIsocrystal.Linearization
public import TauCeti.Algebra.Category.FrobeniusModuleCat.GaloisDescent.Equivalence

/-!
# Finite Galois descent of isocrystals

Let `L/K` be a finite Galois extension, and let `σ'` be an automorphism of `L` that extends the
automorphism `σ` of `K`. Finite isocrystals over `(K, σ)` are equivalent to finite-dimensional
`L`-vector spaces with a bijective `σ'`-semilinear operator `Φ'` and a semilinear action `ρ` of
`Gal(L/K)` with `Φ' ∘ ρ g = ρ (σ' g σ'⁻¹) ∘ Φ'`. The descended isocrystal is the space of
invariant vectors with the restriction of `Φ'`.

## References

* L. Fargues and J.-M. Fontaine, *Courbes et fibrés vectoriels en théorie de Hodge p-adique*,
  Astérisque 406 (2018), §8.2.3, Definition 8.2.5.
* K. S. Kedlaya, *Slope filtrations revisited*, Doc. Math. 10 (2005), 4.5.7–4.5.8.
-/

public noncomputable section

open CategoryTheory

universe u

namespace TauCeti.FiniteIsocrystal

variable {E : Type*} {K L : Type u} [CommRing E] [Field K] [Field L] [Algebra E K]
  [Algebra K L] (σ : K ≃ₐ[E] K) (σ' : L ≃+* L)
  (h : ∀ c, σ' (algebraMap K L c) = algebraMap K L (σ.toRingEquiv c))

/-- Finite isocrystals over `(L, σ')` with descent data relative to `K`: finite difference modules
over `(L, σ')` with a semilinear action `ρ` of `Gal(L/K)` such that
`ρ (σ' g σ'⁻¹) ∘ Φ' = Φ' ∘ ρ g`. -/
abbrev GaloisDescentCat :=
  ((FrobeniusModuleCat.isFG (σ' : L →+* L)).inverseImage
    (FrobeniusModuleCat.GaloisDescentCat.forget (L ≃ₐ[K] L) K
      (σ.toRingEquiv.algAutCongr σ' h) σ')).FullSubcategory

variable [FiniteDimensional K L] [IsGalois K L]

/-- **Finite Galois descent of isocrystals.** Scalar extension from `(K, σ)` to `(L, σ')` is an
equivalence of finite isocrystals with finite isocrystals with descent data. -/
-- The functor is exposed: the type of the lemma on morphisms depends on its object map.
@[expose] def galoisDescentEquivalence : FiniteIsocrystal.{u} σ ≌ GaloisDescentCat σ σ' h :=
  (linearizationEquivalence σ).trans
    (FrobeniusModuleCat.finiteGaloisDescentEquivalence (σ := σ.toRingEquiv) (τ := σ')
      (RingHom.ext fun c ↦ (h c).symm)
      fun g a ↦ (RingEquiv.semiconj_algAutCongr _ _ h g a).symm)

/-- The object with descent data of an isocrystal is the scalar extension of its linearization, with
the action on the scalars. -/
@[simp] theorem galoisDescentEquivalence_functor_obj_obj (D : FiniteIsocrystal.{u} σ) :
    ((galoisDescentEquivalence σ σ' h).functor.obj D).obj =
      (FrobeniusModuleCat.GaloisDescentCat.extendScalarsFunctor
        (γ := σ.toRingEquiv.algAutCongr σ' h) (σ := (σ.toRingEquiv : K →+* K))
        (τ := σ') (RingHom.ext fun c ↦ (h c).symm)
        fun g a ↦ (RingEquiv.semiconj_algAutCongr _ _ h g a).symm).obj
          D.toFrobeniusModuleCat := (rfl)

/-- On morphisms, the equivalence is the scalar extension of the linearization. -/
@[simp] theorem galoisDescentEquivalence_functor_map_hom {D D' : FiniteIsocrystal.{u} σ}
    (f : D ⟶ D') :
    ((galoisDescentEquivalence σ σ' h).functor.map f).hom =
      (FrobeniusModuleCat.GaloisDescentCat.extendScalarsFunctor
        (γ := σ.toRingEquiv.algAutCongr σ' h) (σ := (σ.toRingEquiv : K →+* K))
        (τ := σ') (RingHom.ext fun c ↦ (h c).symm)
        fun g a ↦ (RingEquiv.semiconj_algAutCongr _ _ h g a).symm).map
          ((linearizationFunctor σ).map f) := (rfl)

/-- The linearization of the descended isocrystal is the invariant submodule with the restricted
operator. -/
def linearizationGaloisDescentInverseIso (M : GaloisDescentCat σ σ' h) :
    ((galoisDescentEquivalence σ σ' h).inverse.obj M).toFrobeniusModuleCat ≅
      M.obj.data.descend (σ := σ.toRingEquiv) (RingHom.ext fun c ↦ (h c).symm) :=
  let e := FrobeniusModuleCat.finiteGaloisDescentEquivalence (G := L ≃ₐ[K] L)
    (γ := σ.toRingEquiv.algAutCongr σ' h) (σ := σ.toRingEquiv) (τ := σ')
    (RingHom.ext fun c ↦ (h c).symm)
    fun g a ↦ (RingEquiv.semiconj_algAutCongr _ _ h g a).symm
  (ObjectProperty.ι _).mapIso ((linearizationEquivalence σ).counitIso.app (e.inverse.obj M))

/-- The identification of the descended isocrystal with the invariant submodule is natural: the
inverse equivalence restricts an equivariant map to the invariant vectors. -/
@[reassoc]
theorem linearizationGaloisDescentInverseIso_hom_naturality {M N : GaloisDescentCat σ σ' h}
    (f : M ⟶ N) :
    (linearizationFunctor σ).map ((galoisDescentEquivalence σ σ' h).inverse.map f) ≫
        (linearizationGaloisDescentInverseIso σ σ' h N).hom =
      (linearizationGaloisDescentInverseIso σ σ' h M).hom ≫
        M.obj.data.descendMap (σ := σ.toRingEquiv) (RingHom.ext fun c ↦ (h c).symm) N.obj.data
          f.hom.hom f.hom.isEquivariant := by
  let e := FrobeniusModuleCat.finiteGaloisDescentEquivalence (G := L ≃ₐ[K] L)
    (γ := σ.toRingEquiv.algAutCongr σ' h) (σ := σ.toRingEquiv) (τ := σ')
    (RingHom.ext fun c ↦ (h c).symm)
    fun g a ↦ (RingEquiv.semiconj_algAutCongr _ _ h g a).symm
  exact congrArg (ObjectProperty.ι _).map
    ((linearizationEquivalence σ).counitIso.hom.naturality (e.inverse.map f))

/-- The linearization of a descended morphism is the restriction to the invariant vectors, read
through `linearizationGaloisDescentInverseIso`. -/
@[simp] theorem linearizationFunctor_map_galoisDescentEquivalence_inverse_map
    {M N : GaloisDescentCat σ σ' h} (f : M ⟶ N) :
    (linearizationFunctor σ).map ((galoisDescentEquivalence σ σ' h).inverse.map f) =
      (linearizationGaloisDescentInverseIso σ σ' h M).hom ≫
        M.obj.data.descendMap (σ := σ.toRingEquiv) (RingHom.ext fun c ↦ (h c).symm) N.obj.data
            f.hom.hom f.hom.isEquivariant ≫
          (linearizationGaloisDescentInverseIso σ σ' h N).inv :=
  ((Iso.eq_comp_inv _).mpr (linearizationGaloisDescentInverseIso_hom_naturality σ σ' h f)).trans
    (Category.assoc _ _ _)

end TauCeti.FiniteIsocrystal
