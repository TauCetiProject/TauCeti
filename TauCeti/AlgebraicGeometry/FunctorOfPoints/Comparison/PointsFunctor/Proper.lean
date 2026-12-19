/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.ValuativeCriterion
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Proper
import TauCeti.AlgebraicGeometry.AffineScheme.ComparableCover
import TauCeti.AlgebraicGeometry.Morphisms.Separated

/-!
# The functor of points of a proper scheme is proper

For a scheme `X`, the functor of points on rings sends a ring `A` to the set of morphisms
`Spec A ⟶ X`. A morphism `s : X ⟶ Spec R` gives each point `x : Spec A ⟶ X` a structure map
`R ⟶ A`, the ring map whose spectrum is `x ≫ s`. When `s` is proper, the functor of points with
these structure maps is proper over `R` in the sense of `CategoryTheory.Functor.IsProperOver`: two
points agree exactly after the ring maps that kill an ideal, because `X` is separated, and one
point `a ∈ X(T)` is universal for the valuative criterion. For `a` take the disjoint union of a
finite affine open cover of `X`. A point with values in an algebraically closed field `K` whose
structure map sends `R` into a valuation ring `O` of `K` extends to an `O`-point by the valuative
criterion for the universally closed `s`, and every `O`-point factors through `a`, since any two
elements of `O` are comparable for divisibility.

## Main definitions and results

* `AlgebraicGeometry.Scheme.ringPoints X`: the functor of points of `X` on rings.
* `AlgebraicGeometry.Scheme.ringPointsToBase s`: the structure maps `X(A) ⟶ Hom(R, A)` given by a
  morphism `s : X ⟶ Spec R`.
* `AlgebraicGeometry.Scheme.isProperOver_ringPointsToBase`: for a proper morphism `s`, the functor
  of points of `X` is proper over `R`.

## References

* `grh-lean`, https://github.com/lsernau/grh-lean (revision `72fead1`), file
  `src/Lib/General/Geometry/PointsOfProperSchemes.lean` (declaration
  `New.Variety.isProperOver_pointsToBase`), and `src/Lib/Cohomology/Etale/Basic.lean`
  (`New.Variety.pointsToBase`); Apache 2.0, Copyright 2026 Anthropic, PBC.
-/

public section

open CategoryTheory Limits Opposite

universe u

namespace AlgebraicGeometry.Scheme

/-- The functor of points of a scheme `X` on rings: a ring `A` goes to the morphisms
`Spec A ⟶ X`, and a ring map `f : A ⟶ B` acts by precomposition with `Spec.map f`. -/
@[expose] noncomputable def ringPoints (X : Scheme.{u}) : CommRingCat.{u} ⥤ Type u :=
  Scheme.Spec.rightOp ⋙ yoneda.obj X

@[simp]
lemma ringPoints_obj (X : Scheme.{u}) (A : CommRingCat.{u}) :
    X.ringPoints.obj A = (Spec A ⟶ X) :=
  rfl

@[simp]
lemma ringPoints_map_apply (X : Scheme.{u}) {A B : CommRingCat.{u}} (f : A ⟶ B)
    (x : X.ringPoints.obj A) : X.ringPoints.map f x = Spec.map f ≫ x :=
  rfl

variable {X : Scheme.{u}} {R : CommRingCat.{u}} (s : X ⟶ Spec R)

/-- The structure maps of the points of `X` over `R`: a point `x : Spec A ⟶ X` goes to the ring
map `R ⟶ A` whose spectrum is `x ≫ s`. -/
@[expose] noncomputable def ringPointsToBase :
    X.ringPoints ⟶ uliftCoyoneda.{0}.obj (op R) where
  app A := ↾fun x : Spec A ⟶ X ↦ ULift.up (Spec.preimage (x ≫ s))
  naturality A B f := by
    ext x
    refine congrArg ULift.up (Spec.map_injective ?_)
    change Spec.map (Spec.preimage (((Spec.map f ≫ x : Spec B ⟶ X)) ≫ s)) =
      Spec.map (Spec.preimage (x ≫ s) ≫ f)
    rw [Spec.map_preimage, Spec.map_comp, Spec.map_preimage]
    exact Category.assoc (Spec.map f) (x : Spec A ⟶ X) s

/-- The spectrum of the structure map of a point `x` is `x ≫ s`. -/
@[simp]
lemma spec_map_ringPointsToBase_app_down {A : CommRingCat.{u}} (x : Spec A ⟶ X) :
    Spec.map ((ringPointsToBase s).app A x).down = x ≫ s :=
  Spec.map_preimage _

/-- **The functor of points of a proper scheme is proper.** For a proper morphism
`s : X ⟶ Spec R`, the functor of points of `X` on rings, with the structure maps given by `s`,
is proper over `R`. -/
theorem isProperOver_ringPointsToBase [IsProper s] :
    X.ringPoints.IsProperOver (ringPointsToBase s) where
  isSeparated := by
    have : X.IsSeparated := .of_isSeparated s
    exact Functor.isSeparated_iff.2 fun A x y ↦
      Hom.exists_ideal_le_ker_iff_points_eq (X := X) x y |>.imp fun I hI B f ↦ hI B f
  exists_universal_valuative_lift := by
    have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace s
    obtain ⟨T, a, -, ha⟩ := exists_locallyOfFiniteType_forall_factors X
    refine ⟨T, a, fun K _ _ O z hz ↦ ?_⟩
    -- The structure map `R ⟶ K` of `z` lands in `O`, which gives a valuative square for `s`.
    let ρ₀ : R ⟶ CommRingCat.of O :=
      CommRingCat.ofHom (((ringPointsToBase s).app _ z).down.hom.codRestrict O hz)
    have h_comm : z ≫ s = Spec.map (CommRingCat.ofHom (algebraMap O K)) ≫ Spec.map ρ₀ := by
      rw [← spec_map_ringPointsToBase_app_down s z, ← Spec.map_comp]
      rfl
    have h_val : ValuativeCriterion.Existence s :=
      (UniversallyClosed.eq_valuativeCriterion.le X (Spec R) s inferInstance).left
    obtain ⟨⟨lifting⟩⟩ :=
      h_val { R := O, K := K, i₁ := z, i₂ := Spec.map ρ₀, commSq := ⟨h_comm⟩ }
    -- The `O`-point `lifting.l` factors through `a`: in a valuation ring one of any two elements
    -- divides the other.
    have h_comparable (b c : CommRingCat.of O) :
        ∃ e : CommRingCat.of O, IsIdempotentElem e ∧ b ∣ e * c ∧ c ∣ (1 - e) * b := by
      rcases ValuationRing.dvd_total b c with h | h
      · exact ⟨1, .one, by simpa using h, by simp⟩
      · exact ⟨0, .zero, by simp, by simpa using h⟩
    obtain ⟨u, hu⟩ := ha (CommRingCat.of O) h_comparable lifting.l
    refine ⟨u, ?_⟩
    change Spec.map (u ≫ CommRingCat.ofHom O.subtype) ≫ a = z
    rw [Spec.map_comp, Category.assoc, hu]
    exact lifting.fac_left

end AlgebraicGeometry.Scheme
