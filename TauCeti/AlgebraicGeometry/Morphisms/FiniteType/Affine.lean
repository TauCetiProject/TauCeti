/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import TauCeti.AlgebraicGeometry.Morphisms.FiniteType.Basic
import TauCeti.RingTheory.FiniteType.ULift

/-!
# Affine coordinates for finite type morphisms

An affine finite type morphism over an affine base is represented by a finite type algebra
map on global sections. The coordinate comparison respects its structure morphism.

A scheme locally of finite type over a ring `R`, lifted to a higher universe, is locally of the form
`Spec (R[X₀, …, Xₙ₋₁] ⧸ I)`, compatibly with the structure morphisms
(`AlgebraicGeometry.Scheme.Hom.exists_isOpenImmersion_uliftMvPolynomialQuotient`).
-/

public section

universe v u

open CategoryTheory AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Hom

/-- An affine finite type morphism over an affine base is represented by its finite type
map on global sections, compatibly with both structure maps. -/
theorem exists_finiteType_appTop_model {X Y : Scheme.{u}} [IsAffine X] [IsAffine Y]
    (f : X ⟶ Y) [LocallyOfFiniteType f] (R : CommRingCat.{u}) (q : Y ⟶ Spec R) :
    ∃ (aB : R →+* Γ(Y, ⊤)) (aC : R →+* Γ(X, ⊤)),
      let : Algebra R Γ(Y, ⊤) := aB.toAlgebra
      let : Algebra R Γ(X, ⊤) := aC.toAlgebra
      ∃ φ : Γ(Y, ⊤) →ₐ[R] Γ(X, ⊤), φ.FiniteType ∧
        Y.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom aB) = q ∧
        X.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom φ.toRingHom) =
          f ≫ Y.isoSpec.hom := by
  let aB : R →+* Γ(Y, ⊤) := ((Scheme.ΓSpecIso R).inv ≫ q.appTop).hom
  let aC : R →+* Γ(X, ⊤) := f.appTop.hom.comp aB
  let : Algebra R Γ(Y, ⊤) := aB.toAlgebra
  let : Algebra R Γ(X, ⊤) := aC.toAlgebra
  let φ : Γ(Y, ⊤) →ₐ[R] Γ(X, ⊤) :=
    { f.appTop.hom with commutes' := fun _ ↦ rfl }
  refine ⟨aB, aC, φ, ?_, ?_, ?_⟩
  -- Expose the algebra map chosen from global sections to apply the finite-type criterion.
  · change f.appTop.hom.FiniteType
    simpa [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE] using
      f.finiteType_appLE (isAffineOpen_top Y) (isAffineOpen_top X)
        (by simp)
  -- Expose the Spec comparison chosen from the affine model.
  · change Y.isoSpec.hom ≫ Spec.map ((Scheme.ΓSpecIso R).inv ≫ q.appTop) = q
    rw [Spec.map_comp]
    rw [← Category.assoc, Scheme.isoSpec_hom_naturality]
    simp [Scheme.isoSpec]
  · exact Scheme.isoSpec_hom_naturality f

attribute [local instance] ULift.algebra' in
/-- **Polynomial charts.** Let `f : X ⟶ Spec R` be locally of finite type, the ring `R` being lifted
to the universe of `X`. Every point of `X` lies in the image of an open immersion
`j : Spec (R[X₀, …, Xₙ₋₁] ⧸ I) ⟶ X` over `Spec R`. -/
theorem exists_isOpenImmersion_uliftMvPolynomialQuotient {R : Type v} [CommRing R]
    {X : Scheme.{max v u}} (f : X ⟶ Spec (.of (ULift.{u} R))) [LocallyOfFiniteType f] (x : X) :
    ∃ (n : ℕ) (I : Ideal (MvPolynomial (Fin n) R))
      (j : Spec (.of (ULift.{u} (MvPolynomial (Fin n) R ⧸ I))) ⟶ X),
      IsOpenImmersion j ∧
      j ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial (Fin n) R ⧸ I)).ulift) ∧
      x ∈ Set.range j := by
  obtain ⟨A, g, _, z, φ, hφ, rfl, hfin⟩ := f.exists_isOpenImmersion_finiteType x
  let : Algebra (ULift.{u} R) A := φ.hom.toAlgebra
  have : Algebra.FiniteType (ULift.{u} R) A := hfin
  obtain ⟨n, I, ⟨e⟩⟩ :=
    Algebra.FiniteType.exists_uliftMvPolynomialQuotient_algEquiv.{v, u, u} (R := R) A
  let ψ : CommRingCat.of (ULift.{u} (MvPolynomial (Fin n) R ⧸ I)) ≅ A :=
    e.toRingEquiv.toCommRingCatIso
  have hψ : CommRingCat.ofHom (algebraMap R (MvPolynomial (Fin n) R ⧸ I)).ulift ≫ ψ.hom = φ := by
    ext c
    -- `φ` is the algebra map of `A`, and the lift of `algebraMap R _` is that of the source of `e`,
    -- both by definition.
    exact e.commutes c
  refine ⟨n, I, Spec.map ψ.inv ≫ g, inferInstance, ?_, Spec.map ψ.hom z, ?_⟩
  · rw [Category.assoc, ← hφ, ← Spec.map_comp, ← hψ, Category.assoc, ψ.hom_inv_id, Category.comp_id]
  · rw [← Scheme.Hom.comp_apply, ← Spec.map_comp_assoc, ψ.inv_hom_id, Spec.map_id, Category.id_comp]

end AlgebraicGeometry.Scheme.Hom
