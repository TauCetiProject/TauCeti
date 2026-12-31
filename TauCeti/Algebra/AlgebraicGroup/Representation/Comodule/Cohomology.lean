/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.Comodule.EnoughInjectives
public import TauCeti.Algebra.AlgebraicGroup.Representation.Comodule.Invariants.Functor
public import TauCeti.Algebra.Coalgebra.Comodule.Cohomology.Derived
public import TauCeti.CategoryTheory.Abelian.RightDerived

/-!
# Rational cohomology of point representations

Let `H` be a commutative Hopf algebra over a commutative ring `R`, flat as an `R`-module, and let
`G` be the affine group it represents. A natural point representation `V` of `G` has invariants
`V^G`, the vectors fixed by every point of `G` with values in every commutative `R`-algebra, and
`V ↦ V^G` is a left exact functor on the abelian category of point representations. Its right
derived functors are the rational cohomology groups `Hⁿ(G, V)`.

This file constructs them on the representation side of the dictionary between representations
and comodules. The functor of invariants `TauCeti.PointRepresentationCat.invariantsFunctor` is
defined in `TauCeti.Algebra.AlgebraicGroup.Representation.Comodule.Invariants.Functor`. The
functor `Hⁿ(G, -)` is the Hochschild cohomology of the comodule of a representation, the
cohomology of the complex `V → V ⊗ H → V ⊗ H ⊗ H → ⋯` of regular cochains. It is identified in
degree zero with the invariants of the representation, naturally in `V`, and with the `n`-th
right derived functor of the invariants naturally in `V` in every degree. A short exact sequence of
representations gives a long exact sequence with natural connecting maps, and an invariant vector
of the quotient lifts to an invariant vector exactly when its connecting image vanishes.

Neither the representations nor `H` are assumed finite, and the test algebras of the invariants
include the nonreduced ones.

## Main declarations

* `TauCeti.PointRepresentationCat.cohomologyFunctor`: the rational cohomology `V ↦ Hⁿ(G, V)`.
* `TauCeti.PointRepresentationCat.cohomologyFunctorZeroIso`: `H⁰(G, -)` is the functor of
  invariants.
* `TauCeti.PointRepresentationCat.δ`: the connecting map of a short exact sequence, with the
  exactness statements `mapShortComplex₁_exact`, `mapShortComplex₂_exact` and
  `mapShortComplex₃_exact` and its naturality `δ_naturality`.
* `TauCeti.PointRepresentationCat.δ_zero_eq_zero_iff`: an invariant vector lifts to an invariant
  vector exactly when its connecting image in `H¹` vanishes, and
  `TauCeti.PointRepresentationCat.shortExact_map_invariantsFunctor`: invariants are exact on a
  short exact sequence whose first term has no `H¹`.
* `TauCeti.PointRepresentationCat.rightDerivedInvariantsFunctorNatIso`: the natural comparison
  with the right derived functors of invariants, whose component at `V` is
  `TauCeti.PointRepresentationCat.rightDerivedInvariantsFunctorIso`.
* `TauCeti.PointRepresentationCat.rightDerivedInvariantsFunctorIso`: `Hⁿ(G, V)` is the `n`-th
  right derived functor of the invariants, evaluated at `V`. In every degree it is the comparison
  of the derived functors of the two functors of invariants followed by the comparison for the
  comodule of `V` (`TauCeti.PointRepresentationCat.rightDerivedInvariantsFunctorIso_hom`), and
  `TauCeti.PointRepresentationCat.toRightDerivedZero_app_comp_rightDerivedInvariantsFunctorIso_hom`:
  in degree zero it is the identification of `H⁰(G, V)` with the invariants.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed., Part I, §§2.10, 4.2 and
  4.14–4.16.
-/

public section

open CategoryTheory Limits

namespace TauCeti.PointRepresentationCat

universe u v w

variable (R : Type u) [CommRing R] (H : Type v) [CommRing H] [HopfAlgebra R H]

/-! ### Rational cohomology -/

/-- The rational cohomology `V ↦ Hⁿ(G, V)` of the natural point representations of the affine
group `G` represented by `H`: the Hochschild cohomology of the comodule of `V`, that is the
cohomology of the complex `V → V ⊗ H → V ⊗ H ⊗ H → ⋯` of regular cochains. -/
noncomputable abbrev cohomologyFunctor (n : ℕ) :
    PointRepresentationCat.{u, v, max v w} R H ⥤ ModuleCat.{max v w} R :=
  toComodule R H ⋙ Comodule.Cohomology.cohomologyFunctor.{u, v, w} R H n

/-- The rational cohomology in degree zero is the functor of invariants: `H⁰(G, V) = V^G`,
naturally in `V`. -/
noncomputable def cohomologyFunctorZeroIso :
    cohomologyFunctor.{u, v, w} R H 0 ≅ invariantsFunctor R H :=
  Functor.isoWhiskerLeft (toComodule R H) (Comodule.Cohomology.cohomologyFunctorZeroIso R H) ≪≫
    (invariantsFunctorIso R H).symm

/-- In degree zero, the comparison with invariants is the comparison for the comodule of the
representation, followed by the comparison of the two kinds of invariants. -/
@[simp]
theorem cohomologyFunctorZeroIso_hom_app (V : PointRepresentationCat.{u, v, max v w} R H) :
    (cohomologyFunctorZeroIso R H).hom.app V =
      (Comodule.Cohomology.cohomologyZeroIso R H ((toComodule R H).obj V)).hom ≫
        (invariantsFunctorIso R H).inv.app V :=
  congrArg (· ≫ (invariantsFunctorIso R H).inv.app V)
    (Comodule.Cohomology.cohomologyFunctorZeroIso_hom_app ((toComodule R H).obj V))

/-- In degree zero, the inverse comparison with invariants is the comparison of the two kinds of
invariants, followed by the inverse comparison for the comodule of the representation. -/
@[simp]
theorem cohomologyFunctorZeroIso_inv_app (V : PointRepresentationCat.{u, v, max v w} R H) :
    (cohomologyFunctorZeroIso R H).inv.app V =
      (invariantsFunctorIso R H).hom.app V ≫
        (Comodule.Cohomology.cohomologyZeroIso R H ((toComodule R H).obj V)).inv :=
  congrArg ((invariantsFunctorIso R H).hom.app V ≫ ·)
    (Comodule.Cohomology.cohomologyFunctorZeroIso_inv_app ((toComodule R H).obj V))

variable {R H}

/-! ### The long exact sequence -/

section LongExactSequence

variable [Module.Flat R H] {X : ShortComplex (PointRepresentationCat.{u, v, max v w} R H)}
  (hX : X.ShortExact)

include hX

/-- The connecting map `Hⁱ(G, V₃) ⟶ Hʲ(G, V₁)` attached to a short exact sequence
`0 ⟶ V₁ ⟶ V₂ ⟶ V₃ ⟶ 0` of point representations, for `i + 1 = j`. -/
noncomputable abbrev δ (i j : ℕ) (hij : i + 1 = j) :
    (cohomologyFunctor.{u, v, w} R H i).obj X.X₃ ⟶ (cohomologyFunctor.{u, v, w} R H j).obj X.X₁ :=
  Comodule.Cohomology.δ (hX.map_of_exact (toComodule R H)) i j hij

/-- The short complex `Hⁱ(G, V₃) ⟶ Hʲ(G, V₁) ⟶ Hʲ(G, V₂)` attached to a short exact sequence
`0 ⟶ V₁ ⟶ V₂ ⟶ V₃ ⟶ 0` of point representations, for `i + 1 = j`. -/
noncomputable abbrev mapShortComplex₁ {i j : ℕ} (hij : i + 1 = j) :
    ShortComplex (ModuleCat.{max v w} R) :=
  Comodule.Cohomology.mapShortComplex₁ (hX.map_of_exact (toComodule R H)) hij

omit [Module.Flat R H] hX in
variable (X) in
/-- The short complex `Hⁱ(G, V₁) ⟶ Hⁱ(G, V₂) ⟶ Hⁱ(G, V₃)` attached to a short complex
`V₁ ⟶ V₂ ⟶ V₃` of point representations. -/
noncomputable abbrev mapShortComplex₂ (i : ℕ) : ShortComplex (ModuleCat.{max v w} R) :=
  X.map (cohomologyFunctor.{u, v, w} R H i)

/-- The short complex `Hⁱ(G, V₂) ⟶ Hⁱ(G, V₃) ⟶ Hʲ(G, V₁)` attached to a short exact sequence
`0 ⟶ V₁ ⟶ V₂ ⟶ V₃ ⟶ 0` of point representations, for `i + 1 = j`. -/
noncomputable abbrev mapShortComplex₃ {i j : ℕ} (hij : i + 1 = j) :
    ShortComplex (ModuleCat.{max v w} R) :=
  Comodule.Cohomology.mapShortComplex₃ (hX.map_of_exact (toComodule R H)) hij

/-- Exactness of `Hⁱ(G, V₃) ⟶ Hʲ(G, V₁) ⟶ Hʲ(G, V₂)`. -/
theorem mapShortComplex₁_exact {i j : ℕ} (hij : i + 1 = j) :
    (mapShortComplex₁ hX hij).Exact :=
  Comodule.Cohomology.mapShortComplex₁_exact _ hij

/-- Exactness of `Hⁱ(G, V₁) ⟶ Hⁱ(G, V₂) ⟶ Hⁱ(G, V₃)`. -/
theorem mapShortComplex₂_exact (i : ℕ) : (mapShortComplex₂ X i).Exact :=
  Comodule.Cohomology.mapShortComplex₂_exact (hX.map_of_exact (toComodule R H)) i

/-- Exactness of `Hⁱ(G, V₂) ⟶ Hⁱ(G, V₃) ⟶ Hʲ(G, V₁)`. -/
theorem mapShortComplex₃_exact {i j : ℕ} (hij : i + 1 = j) :
    (mapShortComplex₃ hX hij).Exact :=
  Comodule.Cohomology.mapShortComplex₃_exact _ hij

omit hX in
/-- The connecting map is natural in morphisms of short exact sequences of point
representations. -/
theorem δ_naturality {X₁ X₂ : ShortComplex (PointRepresentationCat.{u, v, max v w} R H)}
    (hX₁ : X₁.ShortExact) (hX₂ : X₂.ShortExact) (F : X₁ ⟶ X₂) (i j : ℕ) (hij : i + 1 = j) :
    δ hX₁ i j hij ≫ (cohomologyFunctor.{u, v, w} R H j).map F.τ₁ =
      (cohomologyFunctor.{u, v, w} R H i).map F.τ₃ ≫ δ hX₂ i j hij :=
  Comodule.Cohomology.δ_naturality _ _ ((toComodule R H).mapShortComplex.map F) i j hij

/-- An invariant vector of `V₃` lifts to an invariant vector of `V₂` exactly when its image under
the connecting map `H⁰(G, V₃) ⟶ H¹(G, V₁)` vanishes. -/
theorem δ_zero_eq_zero_iff (z : X.X₃.representation.invariants) :
    (δ hX 0 1 rfl).hom (((cohomologyFunctorZeroIso R H).inv.app X.X₃).hom z) = 0 ↔
      ∃ y ∈ X.X₂.representation.invariants, X.g y = z := by
  have hz : ((cohomologyFunctorZeroIso R H).inv.app X.X₃).hom z =
      (Comodule.Cohomology.cohomologyZeroIso R H ((toComodule R H).obj X.X₃)).inv.hom
        (((invariantsFunctorIso R H).hom.app X.X₃).hom z) :=
    congr(ModuleCat.Hom.hom $(cohomologyFunctorZeroIso_inv_app R H X.X₃) z)
  rw [hz]
  refine (Comodule.Cohomology.δ_zero_eq_zero_iff (hX.map_of_exact (toComodule R H))
    (((invariantsFunctorIso R H).hom.app X.X₃).hom z)).trans ⟨?_, ?_⟩
  · -- Transport an invariant lift for the comodules back along the comparison of invariants.
    rintro ⟨y, hy⟩
    refine ⟨(((invariantsFunctorIso R H).inv.app X.X₂).hom y).val,
      (((invariantsFunctorIso R H).inv.app X.X₂).hom y).property, ?_⟩
    have hnat := congr(ModuleCat.Hom.hom $((invariantsFunctorIso R H).inv.naturality X.g) y)
    refine (coe_invariantsFunctor_map_hom_apply R H X.g _).symm.trans (congrArg Subtype.val ?_)
    -- `hnat` is naturality of the comparison at `X.g`, evaluated at `y`, with its composites
    -- applied (`ModuleCat.hom_comp`, `Functor.comp_map`). The comodule criterion states `hy` with
    -- `fixedMap` of `(X.map (toComodule R H)).g`, which is `(toComodule R H).map X.g`
    -- (`ShortComplex.map_g`), so `fixedFunctor_map_hom_apply` turns it into the action of the
    -- functor of invariants. Rewriting finds no instance, because `y` is typed in the invariants
    -- of `(X.map (toComodule R H)).X₂` and not in the value of the composite functor.
    exact hnat.symm.trans ((congrArg ((invariantsFunctorIso R H).inv.app X.X₃).hom
      ((ComoduleCat.fixedFunctor_map_hom_apply R H ((toComodule R H).map X.g) y).trans hy)).trans
      (((invariantsFunctorIso R H).app X.X₃).hom_inv_id_apply z))
  · -- Transport an invariant lift for the representations along the comparison of invariants.
    rintro ⟨y, hy, hyz⟩
    refine ⟨((invariantsFunctorIso R H).hom.app X.X₂).hom ⟨y, hy⟩, ?_⟩
    have hnat := congr(ModuleCat.Hom.hom
      $((invariantsFunctorIso R H).hom.naturality X.g) ⟨y, hy⟩)
    -- As above: the goal is stated with `fixedMap` of `(X.map (toComodule R H)).g`, which
    -- `fixedFunctor_map_hom_apply` turns into the right-hand side of `hnat`.
    refine (ComoduleCat.fixedFunctor_map_hom_apply R H ((toComodule R H).map X.g) _).symm.trans
      (hnat.symm.trans (congrArg ((invariantsFunctorIso R H).hom.app X.X₃).hom ?_))
    exact Subtype.ext ((coe_invariantsFunctor_map_hom_apply R H X.g ⟨y, hy⟩).trans hyz)

end LongExactSequence

variable (R H) in
/-- The functor of invariants is exact on a short exact sequence `0 ⟶ V₁ ⟶ V₂ ⟶ V₃ ⟶ 0` of point
representations of a flat affine group when `H¹(G, V₁) = 0`. -/
theorem shortExact_map_invariantsFunctor [Module.Flat R H]
    (S : ShortComplex (PointRepresentationCat.{u, v, max v w} R H)) (hS : S.ShortExact)
    (h₁ : IsZero ((cohomologyFunctor.{u, v, w} R H 1).obj S.X₁)) :
    (S.map (invariantsFunctor R H)).ShortExact :=
  ShortComplex.shortExact_of_iso
    ((ShortComplex.mapNatIso S (invariantsFunctorIso R H)).symm)
    (Comodule.Cohomology.shortExact_map_fixedFunctor R H (S.map (toComodule R H))
      (hS.map_of_exact (toComodule R H)) h₁)

/-! ### Cohomology as the derived functors of invariants -/

section Derived

variable (R H) [Module.Flat R H]

/-- **Rational cohomology is the derived functor of invariants.** For a natural point
representation `V` of a flat affine group `G`, the `n`-th right derived functor of the
invariants `V ↦ V^G` is the rational cohomology `Hⁿ(G, V)`, the cohomology of the complex of
regular cochains with values in `V`. -/
noncomputable def rightDerivedInvariantsFunctorIso
    (V : PointRepresentationCat.{u, v, max u v w} R H) (n : ℕ) :
    ((invariantsFunctor R H).rightDerived n).obj V ≅
      (cohomologyFunctor.{u, v, max u v w} R H n).obj V :=
  (Functor.rightDerivedPrecompIso (invariantsFunctor R H) (toComodule R H)
      (ComoduleCat.fixedFunctor R H) (invariantsFunctorIso R H) n).app V ≪≫
    Comodule.Cohomology.rightDerivedFixedFunctorIso R H ((toComodule R H).obj V) n

/-- The calculation of the right derived functors of invariants by rational cohomology
is natural in point representations. -/
noncomputable def rightDerivedInvariantsFunctorNatIso (n : ℕ) :
    (invariantsFunctor.{u, v, max u v w} R H).rightDerived n ≅
      cohomologyFunctor.{u, v, max u v w} R H n :=
  Functor.rightDerivedPrecompIso (invariantsFunctor R H) (toComodule R H)
      (ComoduleCat.fixedFunctor R H) (invariantsFunctorIso R H) n ≪≫
    Functor.isoWhiskerLeft (toComodule R H)
      (Comodule.Cohomology.rightDerivedFixedFunctorNatIso R H n)

/-- The natural isomorphism at a point representation is its derived cohomology comparison. -/
@[simp]
theorem rightDerivedInvariantsFunctorNatIso_app
    (V : PointRepresentationCat.{u, v, max u v w} R H) (n : ℕ) :
    (rightDerivedInvariantsFunctorNatIso R H n).app V =
      rightDerivedInvariantsFunctorIso R H V n := by
  unfold rightDerivedInvariantsFunctorNatIso rightDerivedInvariantsFunctorIso
  rw [NatIso.trans_app]
  -- The whiskered comparison is evaluated on the comodule of the point representation.
  change _ ≪≫ (Comodule.Cohomology.rightDerivedFixedFunctorNatIso R H n).app
    ((toComodule R H).obj V) = _
  rw [Comodule.Cohomology.rightDerivedFixedFunctorNatIso_app]

/-- The component of the natural comparison to rational cohomology is the corresponding
objectwise map. -/
@[simp]
theorem rightDerivedInvariantsFunctorNatIso_hom_app
    (V : PointRepresentationCat.{u, v, max u v w} R H) (n : ℕ) :
    (rightDerivedInvariantsFunctorNatIso R H n).hom.app V =
      (rightDerivedInvariantsFunctorIso R H V n).hom :=
  congrArg Iso.hom (rightDerivedInvariantsFunctorNatIso_app R H V n)

/-- The component of the natural comparison from rational cohomology is the corresponding
objectwise map. -/
@[simp]
theorem rightDerivedInvariantsFunctorNatIso_inv_app
    (V : PointRepresentationCat.{u, v, max u v w} R H) (n : ℕ) :
    (rightDerivedInvariantsFunctorNatIso R H n).inv.app V =
      (rightDerivedInvariantsFunctorIso R H V n).inv :=
  congrArg Iso.inv (rightDerivedInvariantsFunctorNatIso_app R H V n)

/-- In every degree, the derived comparison is the comparison of the right derived functors of
the two functors of invariants, followed by the comparison for the comodule of the
representation. -/
theorem rightDerivedInvariantsFunctorIso_hom
    (V : PointRepresentationCat.{u, v, max u v w} R H) (n : ℕ) :
    (rightDerivedInvariantsFunctorIso R H V n).hom =
      (Functor.rightDerivedPrecompIso (invariantsFunctor R H) (toComodule R H)
          (ComoduleCat.fixedFunctor R H) (invariantsFunctorIso R H) n).hom.app V ≫
        (Comodule.Cohomology.rightDerivedFixedFunctorIso R H ((toComodule R H).obj V) n).hom :=
  (rfl)

/-- In degree zero, the canonical map from invariants to their zeroth right derived functor,
followed by the derived comparison, is the inverse of the identification of the zeroth rational
cohomology with the invariants. -/
@[reassoc (attr := simp)]
theorem toRightDerivedZero_app_comp_rightDerivedInvariantsFunctorIso_hom
    (V : PointRepresentationCat.{u, v, max u v w} R H) :
    (invariantsFunctor R H).toRightDerivedZero.app V ≫
        (rightDerivedInvariantsFunctorIso R H V 0).hom =
      (cohomologyFunctorZeroIso.{u, v, max u v w} R H).inv.app V := by
  have h₁ := Functor.toRightDerivedZero_app_comp_rightDerivedPrecompIso_hom_app
    (invariantsFunctor R H) (toComodule R H) (ComoduleCat.fixedFunctor R H)
    (invariantsFunctorIso R H) V
  open Comodule.Cohomology in
  have h₂ :=
    toRightDerivedZero_comp_rightDerivedFixedFunctorIso_hom_comp_cohomologyZeroIso_hom.{u, v, w}
      R H ((toComodule R H).obj V)
  -- The two factors of `rightDerivedInvariantsFunctorIso` compose only after unfolding the
  -- comodule of `V`, so the composite is first stated with the factors separated.
  have h₃ : (invariantsFunctor R H).toRightDerivedZero.app V ≫
      (Functor.rightDerivedPrecompIso (invariantsFunctor R H) (toComodule R H)
        (ComoduleCat.fixedFunctor R H) (invariantsFunctorIso R H) 0).hom.app V ≫
      (Comodule.Cohomology.rightDerivedFixedFunctorIso R H ((toComodule R H).obj V) 0).hom ≫
      (Comodule.Cohomology.cohomologyZeroIso.{u, v, max u v w} R H
        ((toComodule R H).obj V)).hom ≫
      (invariantsFunctorIso R H).inv.app V = 𝟙 _ :=
    ((reassoc_of% h₁) _).trans ((congrArg ((invariantsFunctorIso R H).hom.app V ≫ ·)
      ((reassoc_of% h₂) _)).trans ((invariantsFunctorIso R H).hom_inv_id_app V))
  rw [← cancel_mono ((cohomologyFunctorZeroIso.{u, v, max u v w} R H).hom.app V), Category.assoc,
    Iso.inv_hom_id_app, cohomologyFunctorZeroIso_hom_app.{u, v, max u v w}]
  exact (congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans h₃

end Derived

end TauCeti.PointRepresentationCat
