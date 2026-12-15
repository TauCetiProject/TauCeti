/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.Comodule.Abelian
public import TauCeti.Algebra.AlgebraicGroup.Representation.Comodule.Invariants
public import TauCeti.Algebra.Coalgebra.Comodule.Cohomology.Derived
import all TauCeti.Algebra.AlgebraicGroup.Representation.Comodule.Equivalence
import TauCeti.CategoryTheory.Abelian.RightDerived

/-!
# Rational cohomology of point representations

Let `H` be a commutative Hopf algebra over a commutative ring `R`, flat as an `R`-module, and let
`G` be the affine group it represents. A natural point representation `V` of `G` has invariants
`V^G`, the vectors fixed by every point of `G` with values in every commutative `R`-algebra, and
`V ↦ V^G` is a left exact functor on the abelian category of point representations. Its right
derived functors are the rational cohomology groups `Hⁿ(G, V)`.

This file constructs them on the representation side of the dictionary between representations
and comodules. The functor `Hⁿ(G, -)` is the Hochschild cohomology of the comodule of a
representation, the cohomology of the complex `V → V ⊗ H → V ⊗ H ⊗ H → ⋯` of regular cochains.
It is identified in degree zero with the invariants of the representation, naturally in `V`, and
with the `n`-th right derived functor of the invariants in every degree. A short exact sequence
of representations gives a long exact sequence with natural connecting maps, and an invariant
vector of the quotient lifts to an invariant vector exactly when its connecting image vanishes.

Neither the representations nor `H` are assumed finite, and the test algebras of the invariants
include the nonreduced ones.

## Main declarations

* `TauCeti.PointRepresentationCat.invariantsFunctor`: the invariants `V ↦ V^G` as a functor, and
  `TauCeti.PointRepresentationCat.invariantsFunctorIso`: its comparison with the invariants of
  comodules.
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
* `TauCeti.PointRepresentationCat.rightDerivedInvariantsFunctorIso`: `Hⁿ(G, V)` is the `n`-th
  right derived functor of the invariants, evaluated at `V`, and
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

/-! ### The functor of invariants -/

/-- The invariants `V ↦ V^G` of the natural point representations of the affine group `G`
represented by `H`, as a functor to `R`-modules. An equivariant map acts by restriction. -/
-- Exposed so that its value on a representation unfolds to the module of invariants in the
-- statements of downstream files.
@[expose, simps obj]
noncomputable def invariantsFunctor : PointRepresentationCat.{u, v, w} R H ⥤ ModuleCat.{w} R where
  obj V := ModuleCat.of R V.representation.invariants
  map f := ModuleCat.ofHom (f.toLinearMap.restrict fun _ hv ↦
    HopfAlgebra.PointRepresentation.apply_mem_invariants f.toLinearMap f.intertwines hv)
  map_id V := ModuleCat.hom_ext (LinearMap.ext fun v ↦ Subtype.ext
    (LinearMap.congr_fun (toLinearMap_id R H V) v))
  map_comp f g := ModuleCat.hom_ext (LinearMap.ext fun v ↦ Subtype.ext
    (LinearMap.congr_fun (toLinearMap_comp R H f g) v))

/-- On invariant vectors, the functor of invariants acts by the original equivariant map. -/
@[simp]
theorem coe_invariantsFunctor_map_hom_apply {V W : PointRepresentationCat.{u, v, w} R H}
    (f : V ⟶ W) (v : (invariantsFunctor R H).obj V) :
    Subtype.val (((invariantsFunctor R H).map f).hom v) = f v.val :=
  -- `(invariantsFunctor R H).map f` is `ModuleCat.ofHom` of the restriction of `f.toLinearMap` by
  -- definition, and a restriction acts as the original map (`LinearMap.coe_restrict_apply`).
  (rfl)

/-- A vector of a point representation is invariant exactly when it is an invariant of the
comodule of the representation. -/
-- Private, as is `invariantsEquivFixed` below: the statement reads a vector of `V` as a vector of
-- the comodule of `V`, which elaborates only where `toComodule` unfolds. The public form is
-- `HopfAlgebra.PointRepresentation.invariants_eq_toSubmodule_fixedSubcomodule`.
private theorem mem_fixedSubcomodule_toComodule_iff (V : PointRepresentationCat.{u, v, w} R H)
    (v : V) :
    v ∈ Comodule.fixedSubcomodule R H ((toComodule R H).obj V) ↔
      v ∈ V.representation.invariants := by
  rw [HopfAlgebra.PointRepresentation.invariants_eq_toSubmodule_fixedSubcomodule,
    Subcomodule.mem_toSubmodule]
  exact Iff.rfl

/-- The invariants of a point representation, as the invariants of its comodule. -/
private noncomputable def invariantsEquivFixed (V : PointRepresentationCat.{u, v, w} R H) :
    V.representation.invariants ≃ₗ[R]
      Comodule.fixedSubcomodule R H ((toComodule R H).obj V) where
  toFun v := ⟨v.val, (mem_fixedSubcomodule_toComodule_iff R H V v.val).2 v.property⟩
  invFun v := ⟨v.val, (mem_fixedSubcomodule_toComodule_iff R H V v.val).1 v.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- The invariants of a point representation are the invariants of its comodule, naturally in
the representation. The comparison is the identity on underlying vectors. -/
noncomputable def invariantsFunctorIso :
    invariantsFunctor.{u, v, w} R H ≅ toComodule R H ⋙ ComoduleCat.fixedFunctor R H :=
  NatIso.ofComponents (fun V ↦ (invariantsEquivFixed R H V).toModuleIso) fun {V W} f ↦ by
    ext v
    apply Subtype.ext
    exact (coe_invariantsFunctor_map_hom_apply R H f v).trans
      (ComoduleCat.coe_fixedFunctor_map_hom_apply R H ((toComodule R H).map f)
        (invariantsEquivFixed R H V v)).symm

/-- The comparison of invariants does not change the underlying vector. -/
-- Stated with `HEq`, as `toComodule_map_toLinearMap` is: `toComodule` is not exposed, so the
-- module of the comodule of `V` does not reduce to `V` in a statement.
theorem coe_invariantsFunctorIso_hom_app_apply (V : PointRepresentationCat.{u, v, w} R H)
    (v : V.representation.invariants) :
    HEq (Subtype.val (((invariantsFunctorIso R H).hom.app V).hom v)) v.val :=
  (HEq.rfl)

/-- The inverse comparison of invariants does not change the underlying vector. -/
-- Stated with `HEq`, for the same reason as `coe_invariantsFunctorIso_hom_app_apply`.
theorem coe_invariantsFunctorIso_inv_app_apply (V : PointRepresentationCat.{u, v, w} R H)
    (v : (toComodule R H ⋙ ComoduleCat.fixedFunctor R H).obj V) :
    HEq (Subtype.val (((invariantsFunctorIso R H).inv.app V).hom v)) v.val :=
  (HEq.rfl)

/-- The functor of invariants is additive. -/
instance : (invariantsFunctor.{u, v, w} R H).Additive where
  map_add {V W f g} := ModuleCat.hom_ext (LinearMap.ext fun v ↦ Subtype.ext (by
    rw [coe_invariantsFunctor_map_hom_apply, ModuleCat.hom_add, LinearMap.add_apply]
    exact (LinearMap.congr_fun (toLinearMap_add f g) v.val).trans (congrArg₂ (· + ·)
      (coe_invariantsFunctor_map_hom_apply R H f v).symm
      (coe_invariantsFunctor_map_hom_apply R H g v).symm)))

/-- Over a flat coordinate algebra, invariants preserve finite limits: the functor of invariants
is left exact. -/
instance [Module.Flat R H] : PreservesFiniteLimits (invariantsFunctor.{u, v, w} R H) :=
  preservesFiniteLimits_of_natIso (invariantsFunctorIso R H).symm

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
theorem cohomologyFunctorZeroIso_hom_app (V : PointRepresentationCat.{u, v, max v w} R H) :
    (cohomologyFunctorZeroIso R H).hom.app V =
      (Comodule.Cohomology.cohomologyZeroIso R H ((toComodule R H).obj V)).hom ≫
        (invariantsFunctorIso R H).inv.app V :=
  congrArg (· ≫ (invariantsFunctorIso R H).inv.app V)
    (Comodule.Cohomology.cohomologyFunctorZeroIso_hom_app ((toComodule R H).obj V))

/-- In degree zero, the inverse comparison with invariants is the comparison of the two kinds of
invariants, followed by the inverse comparison for the comodule of the representation. -/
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
  · rintro ⟨y, hy⟩
    exact ⟨y.val, (mem_fixedSubcomodule_toComodule_iff R H X.X₂ y.val).1 y.property,
      (Comodule.Hom.fixedMap_apply _ y).symm.trans (congrArg Subtype.val hy)⟩
  · rintro ⟨y, hy, hyz⟩
    exact ⟨((invariantsFunctorIso R H).hom.app X.X₂).hom ⟨y, hy⟩,
      Subtype.ext ((Comodule.Hom.fixedMap_apply _ _).trans hyz)⟩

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

/-- Point representations of a flat affine group have enough injectives, as comodules do. -/
instance : EnoughInjectives (PointRepresentationCat.{u, v, max u v w} R H) :=
  EnoughInjectives.of_equivalence (toComodule R H)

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
