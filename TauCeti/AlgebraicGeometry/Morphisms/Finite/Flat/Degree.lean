/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.FieldTheory.Perfect
public import Mathlib.LinearAlgebra.Dimension.Localization
public import TauCeti.AlgebraicGeometry.Morphisms.Affine.Degree
public import TauCeti.AlgebraicGeometry.RationalPoint.Count
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Rank
import TauCeti.RingTheory.Etale.Reduced
import TauCeti.RingTheory.Spectrum.Prime.FreeLocus

/-!
# The rank of a finite flat morphism is the degree of its function-field extension

For a finite flat affine morphism with integral target, the rank at every target point equals
the dimension after passing to compatible fraction rings. When the source is also integral,
these fraction rings are fields, and the dimension is the function-field extension degree.

Globally, let `f : X ⟶ Y` be a finite flat dominant morphism of integral schemes, and
`f^* : K(Y) ⟶ K(X)` its pullback of rational functions
(`AlgebraicGeometry.Scheme.Hom.functionFieldMap`). Then the rank of `f` at every point of `Y` is
the degree `[K(X) : f^* K(Y)]`. In particular the rank is constant, with no noetherian or finite
presentation hypothesis. For instance, a finite dominant morphism from an integral scheme to an
integral curve smooth over a field is flat
(`AlgebraicGeometry.Scheme.Hom.flat_of_isDominant_of_smooth`), so its constant fibre length is
the degree of its function-field extension.

The local rank is Mathlib's `Scheme.Hom.finrank`. Over an affine open `U` of `Y`, whose preimage
is affine because `f` is finite, it is the rank of `Γ(X, f⁻¹ U)` at a prime of the domain
`Γ(Y, U)`, which is its rank over `Γ(Y, U)` (`Module.rankAtStalk_eq_finrank_of_isDomain`). For any
dominant affine morphism of integral schemes, flat or not, that rank is `[K(X) : f^* K(Y)]`
(`AlgebraicGeometry.Scheme.Hom.finrank_appLE_eq_finrank_fieldRange_functionFieldMap`): both
coordinate rings are domains whose fraction fields are the function fields, and `f^*` extends the
map of coordinate rings.

The degree is stated as the dimension of `K(X)` over the subfield `f^* K(Y)`, as for the degree
of an isogeny of Weierstrass curves (`TauCeti.Isogeny.degree`). This avoids putting an algebra
structure on `K(X)` over `K(Y)`, which would clash with `Algebra.id` for an endomorphism.

If the source is only reduced, and the target is the spectrum of a domain whose fraction field is
perfect, then the generic fibre is étale and the rank is the number of its geometric points
(`AlgebraicGeometry.Scheme.Hom.numberOfRationalPoints_eq_finrank`).

## Main results

* `TauCeti.AlgebraicGeometry.finrank_SpecMap_eq_finrank_fractionRing`: the affine statement, for
  any compatible fraction rings.
* `AlgebraicGeometry.Scheme.Hom.finrank_eq_finrank_fieldRange_functionFieldMap`: the rank of a
  finite flat dominant morphism of integral schemes is the degree `[K(X) : f^* K(Y)]` at every
  point.
* `AlgebraicGeometry.Scheme.Hom.numberOfRationalPoints_eq_finrank`: the rank of a finite flat
  morphism from a reduced scheme to the spectrum of a domain `D` with perfect fraction field is the
  number of points with values in a separably closed field containing `D`.

## References

* [Stacks Project, Tag 02KA](https://stacks.math.columbia.edu/tag/02KA).
-/

public section

open AlgebraicGeometry

universe u v w

namespace TauCeti.AlgebraicGeometry

/-- The rank of a finite flat affine morphism with integral target is the dimension after
passing to fraction rings. If `S` is a domain, `K` and `L` are fields and this is the degree
of the induced function-field extension. The scalar towers record compatibility with the
map of coordinate rings. -/
theorem finrank_SpecMap_eq_finrank_fractionRing
    {R S : Type u} {K : Type v} {L : Type w}
    [CommRing R] [IsDomain R] [CommRing S]
    [CommRing K] [CommRing L] [Algebra R S] [Algebra R K] [Algebra S L]
    [Algebra R L] [Module K L] [IsScalarTower R K L] [IsScalarTower R S L]
    [IsFractionRing R K] [IsFractionRing S L] [Module.Flat R S] [Module.Finite R S]
    (p : PrimeSpectrum R) :
    (Spec.map (CommRingCat.ofHom (algebraMap R S))).finrank p = Module.finrank K L := by
  rw [Scheme.Hom.finrank_SpecMap_algebraMap]
  exact (Module.rankAtStalk_eq_finrank_of_isDomain S p).trans
    (IsFractionRing.finrank_eq R K S L).symm

end TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry

open CategoryTheory

variable {X Y : Scheme.{u}}

/-- **The rank of a finite flat morphism is its function-field degree.** For a finite flat
dominant morphism `f : X ⟶ Y` of integral schemes, the rank of `f` at every point of `Y` is the
degree `[K(X) : f^* K(Y)]` of the function field of `X` over the image of the pullback of
rational functions `f^*` (`Scheme.Hom.functionFieldMap`). In particular the rank is constant. -/
theorem Scheme.Hom.finrank_eq_finrank_fieldRange_functionFieldMap (f : X ⟶ Y) [IsIntegral X]
    [IsIntegral Y] [IsFinite f] [Flat f] [IsDominant f] (y : Y) :
    f.finrank y = Module.finrank f.functionFieldMap.hom.fieldRange X.functionField := by
  obtain ⟨U, hU, hyU, -⟩ := exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top y)
  have : Nonempty U := ⟨⟨y, hyU⟩⟩
  have hV : IsAffineOpen (f ⁻¹ᵁ U) := hU.preimage f
  -- Over `U`, the morphism `f` is the spectrum of the finite flat map of coordinate rings `φ`.
  have : (f.appLE U (f ⁻¹ᵁ U) le_rfl).hom.Finite := by
    rw [← f.app_eq_appLE]; exact f.finite_app U hU
  have : (f.appLE U (f ⁻¹ᵁ U) le_rfl).hom.Flat := f.flat_appLE hU hV le_rfl
  set φ := f.appLE U (f ⁻¹ᵁ U) le_rfl
  obtain ⟨p, rfl⟩ : y ∈ Set.range hU.fromSpec := by rwa [hU.range_fromSpec]
  rw [f.finrank_fromSpec_eq_finrank_SpecMap_appLE hU p,
    ← f.finrank_appLE_eq_finrank_fieldRange_functionFieldMap hU]
  algebraize [φ.hom]
  have : p.asIdeal.IsPrime := p.isPrime
  -- `φ` is the `algebraMap` of the algebra structure it defines, so `Spec.map φ` is the morphism
  -- whose rank at `p` is the rank of `Γ(X, f⁻¹ U)` over the domain `Γ(Y, U)`.
  exact (Scheme.Hom.finrank_SpecMap_algebraMap _ _ p).trans
    (Module.rankAtStalk_eq_finrank_of_isDomain _ p)

/-- **The rank of a finite flat morphism is the number of its geometric generic points.** Let `D` be
a domain with perfect fraction field, and `f : X ⟶ Spec D` a finite flat morphism with `X` reduced.
Then the rank of `f` at every point of `Spec D` is the number of points of `X` with values in a
separably closed field `L` containing `D` which lie over `Spec L ⟶ Spec D`. -/
theorem Scheme.Hom.numberOfRationalPoints_eq_finrank {D : Type u} [CommRing D] [IsDomain D]
    [PerfectField (FractionRing D)] {X : Scheme.{u}} [IsReduced X] (f : X ⟶ Spec (.of D))
    [IsFinite f] [Flat f] (L : Type u) [Field L] [IsSepClosed L] [Algebra D L] [FaithfulSMul D L]
    (y : Spec (.of D)) :
    f.numberOfRationalPoints L = f.finrank y := by
  rw [Scheme.Hom.numberOfRationalPoints_def]
  have : IsAffine X := isAffine_of_isAffineHom f
  wlog hX : ∃ A : CommRingCat.{u}, X = Spec A generalizing X
  · rw [← Scheme.Hom.finrank_comp_left_of_isIso X.isoSpec.inv f,
      ← this (X.isoSpec.inv ≫ f) inferInstance ⟨_, rfl⟩]
    exact Nat.card_congr (X.isoSpec.homToEquiv.subtypeEquiv fun x ↦ by simp)
  obtain ⟨A, rfl⟩ := hX
  obtain ⟨φ, rfl⟩ := Spec.map_surjective f
  let _ : Algebra D A := φ.hom.toAlgebra
  have : Module.Finite D A := (IsFinite.SpecMap_iff φ).mp ‹_›
  have : Module.Flat D A :=
    RingHom.flat_algebraMap_iff.mp (Flat.SpecMap_iff.mp ‹Flat (Spec.map φ)›)
  have : _root_.IsReduced A := (affine_isReduced_iff A).mp ‹_›
  refine (Nat.card_congr (Spec.homEquivAlgHom (R := D) (A := A) (B := L))).trans ?_
  rw [TauCeti.card_algHom_eq_finrank_of_isReduced]
  -- `φ` is the algebra map of `A`, by definition of the algebra structure
  exact ((Scheme.Hom.finrank_SpecMap_algebraMap D A y).trans
    (Module.rankAtStalk_eq_finrank_of_isDomain ..)).symm

end AlgebraicGeometry
