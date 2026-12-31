/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.RingTheory.Ideal.Quotient.Operations

import TauCeti.AlgebraicGeometry.Morphisms.FiniteType.Basic
import TauCeti.RingTheory.FiniteType.ULift

/-!
# Charts by quotients of polynomial rings

A scheme `X` locally of finite type over a commutative ring `R` is covered by open subschemes
`Spec (R[X₀, …, Xₙ₋₁] ⧸ I)`, where `n` and the ideal `I` depend on the chart
(`AlgebraicGeometry.Scheme.Hom.exists_isOpenImmersion_mvPolynomialQuotient`). The base ring may live
in a smaller universe than `X`. Then `X` is a scheme over the spectrum of its universe lift, and the
coordinate rings of the charts are universe lifts of the rings `R[X₀, …, Xₙ₋₁] ⧸ I`.
-/

public section

universe u v

open CategoryTheory

namespace AlgebraicGeometry.Scheme.Hom

attribute [local instance] ULift.algebra' in
/-- Every point of a scheme `X` locally of finite type over a commutative ring `R` lies in the image
of an open immersion `Spec (R[X₀, …, Xₙ₋₁] ⧸ I) ⟶ X` over `R`. -/
theorem exists_isOpenImmersion_mvPolynomialQuotient {R : Type v} [CommRing R]
    {X : Scheme.{max u v}} (f : X ⟶ Spec (.of (ULift.{u} R))) [LocallyOfFiniteType f] (x : X) :
    ∃ (n : ℕ) (I : Ideal (MvPolynomial (Fin n) R))
      (j : Spec (.of (ULift.{u} (MvPolynomial (Fin n) R ⧸ I))) ⟶ X),
      IsOpenImmersion j ∧ x ∈ Set.range j ∧
        j ≫ f = Spec.map (CommRingCat.ofHom
          (algebraMap R (MvPolynomial (Fin n) R ⧸ I)).ulift) := by
  obtain ⟨A, g, _, z, φ, hφ, rfl, hfin⟩ := f.exists_isOpenImmersion_finiteType x
  let : Algebra (ULift.{u} R) A := φ.hom.toAlgebra
  have : Algebra.FiniteType (ULift.{u} R) A := hfin
  obtain ⟨n, I, ⟨e⟩⟩ := Algebra.FiniteType.exists_uliftMvPolynomialQuotient_algEquiv.{v, u, u}
    (R := R) A
  let ψ : CommRingCat.of (ULift.{u} (MvPolynomial (Fin n) R ⧸ I)) ≅ A :=
    e.toRingEquiv.toCommRingCatIso
  have hψ : CommRingCat.ofHom (algebraMap R (MvPolynomial (Fin n) R ⧸ I)).ulift ≫ ψ.hom = φ := by
    ext c
    -- `φ` is the algebra map of `A`, and the lift of `algebraMap R _` is that of the source of `e`,
    -- both by definition.
    exact e.commutes c
  refine ⟨n, I, Spec.map ψ.inv ≫ g, inferInstance, ⟨Spec.map ψ.hom z, ?_⟩, ?_⟩
  · rw [← Scheme.Hom.comp_apply, ← Spec.map_comp_assoc, ψ.inv_hom_id, Spec.map_id,
      Category.id_comp]
  · rw [Category.assoc, ← hφ, ← Spec.map_comp, ← hψ, Category.assoc, ψ.hom_inv_id,
      Category.comp_id]

end AlgebraicGeometry.Scheme.Hom
