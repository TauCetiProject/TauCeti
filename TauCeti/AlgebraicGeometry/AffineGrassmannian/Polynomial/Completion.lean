/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Polynomial.FunctorOfLattices
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Quotient.GeneralLinear
import TauCeti.RingTheory.Patching.Lattice
import TauCeti.RingTheory.Patching.Polynomial
import TauCeti.Algebra.Algebra.Hom
import TauCeti.LinearAlgebra.Pi.Map
import TauCeti.LinearAlgebra.Span.ScalarTower

/-!
# Completion of affine-line lattices at the zero section

The polynomial lattice functor with poles allowed at zero is naturally isomorphic to the
Laurent-series lattice functor. The pointwise comparison is Beauville–Laszlo gluing, via
`GlueingPair.latticeEquiv`. Naturality follows because both paths around the base-change square
take the power-series span of the same image. Composing with
`loopGrassmannianIsoLatticeFunctor` gives the affine-line lattice description of the fpqc loop
quotient of `GL_n` on all test algebras.

## References

* [X. Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
  §1.1, Lemma 1.1.5](https://arxiv.org/abs/1603.05593v2).
-/

public section

open CategoryTheory Opposite Polynomial
open scoped PowerSeries LaurentSeries

namespace TauCeti.AffineGrassmannian

universe u

variable {R : Type u} [CommRing R]

local instance : Fact (Monic (X : R[X])) := ⟨monic_X⟩

local instance (A : CommAlgCat.{u} R) :
    IsLocalization.Away (X : A[X]) (AwayRing (X : R[X]) A) := by
  rw [← Polynomial.map_X (algebraMap R A)]
  infer_instance

section Completion

variable (R) (A : CommAlgCat.{u} R)

/-- The map from the coordinate ring of the punctured affine line to Laurent series induced by
completion at the zero section. -/
noncomputable def awayRingXToLaurentSeries : AwayRing (X : R[X]) A →+* A⸨X⸩ :=
  IsLocalization.Away.lift (X : A[X]) (g := algebraMap A[X] A⸨X⸩) (by
    rw [IsScalarTower.algebraMap_apply A[X] A⟦X⟧ A⸨X⸩,
      PowerSeries.algebraMap_polynomial_powerSeries, Polynomial.coe_X]
    exact IsLocalization.Away.algebraMap_isUnit (PowerSeries.X : A⟦X⟧))

/-- On polynomials, the completion map is the usual inclusion into Laurent series. -/
@[simp]
theorem awayRingXToLaurentSeries_algebraMap (p : A[X]) :
    awayRingXToLaurentSeries R A (algebraMap A[X] _ p) = algebraMap A[X] A⸨X⸩ p :=
  IsLocalization.Away.lift_eq _ _ _

/-- Laurent series are an algebra over the coordinate ring of the punctured affine line
via the completion map. -/
noncomputable local instance : Algebra (AwayRing (X : R[X]) A) A⸨X⸩ :=
  (awayRingXToLaurentSeries R A).toAlgebra

local instance : IsScalarTower A[X] (AwayRing (X : R[X]) A) A⸨X⸩ :=
  .of_algebraMap_eq fun p ↦ (awayRingXToLaurentSeries_algebraMap R A p).symm

/-- Completion at zero identifies polynomial lattices with poles allowed at zero and formal
Laurent-series lattices. -/
noncomputable def polynomialLatticeCompletionEquiv (n : ℕ) :
    PolynomialLattice (X : R[X]) n A ≃ ProjectiveLattice A⟦X⟧ A⸨X⸩ (Fin n → A⸨X⸩) :=
  (glueingPair_powerSeries_X A).latticeEquiv (AwayRing (X : R[X]) A) A⸨X⸩ (Fin n)

/-- The completed lattice is the power-series span of its image in the Laurent-series space. -/
@[simp]
theorem toSubmodule_polynomialLatticeCompletionEquiv {n : ℕ}
    (L : PolynomialLattice (X : R[X]) n A) :
    (polynomialLatticeCompletionEquiv R A n L).toSubmodule =
      Submodule.span A⟦X⟧ ((awayRingXToLaurentSeries R A ∘ ·) '' L) := by
  rw [polynomialLatticeCompletionEquiv, GlueingPair.latticeEquiv_apply,
    ProjectiveLattice.toSubmodule_baseChange]
  rfl

/-- A vector on the punctured affine line belongs to the inverse image lattice precisely when
its Laurent-series expansion belongs to the given formal lattice. -/
@[simp]
theorem mem_polynomialLatticeCompletionEquiv_symm_apply {n : ℕ}
    {L : ProjectiveLattice A⟦X⟧ A⸨X⸩ (Fin n → A⸨X⸩)}
    {v : Fin n → AwayRing (X : R[X]) A} :
    v ∈ (polynomialLatticeCompletionEquiv R A n).symm L ↔
      awayRingXToLaurentSeries R A ∘ v ∈ L :=
  (glueingPair_powerSeries_X A).mem_latticeEquiv_symm_apply

end Completion

variable {A B : CommAlgCat.{u} R}

/-- Completion at zero commutes with change of coefficients on the punctured affine line. -/
theorem awayRingXToLaurentSeries_comp_awayPolynomialMap (f : A ⟶ B) :
    (awayRingXToLaurentSeries R B).comp (awayPolynomialMap (X : R[X]) f.hom) =
      (HahnSeries.mapRingHom f.hom.toRingHom).comp (awayRingXToLaurentSeries R A) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (X : A[X]))
  apply RingHom.ext
  intro p
  simp only [RingHom.coe_comp, Function.comp_apply, awayPolynomialMap_algebraMap,
    awayRingXToLaurentSeries_algebraMap]
  rw [IsScalarTower.algebraMap_apply A[X] A⟦X⟧ A⸨X⸩,
    IsScalarTower.algebraMap_apply B[X] B⟦X⟧ B⸨X⸩]
  simp only [PowerSeries.algebraMap_polynomial_powerSeries, Polynomial.polynomial_map_coe]
  exact (DFunLike.congr_fun (LaurentSeries.mapRingHom_comp_algebraMap f.hom.toRingHom) _).symm

/-- Completing a polynomial lattice commutes with arbitrary base change of coefficients. -/
@[simp]
theorem polynomialLatticeCompletionEquiv_polynomialLatticeMap (f : A ⟶ B) {n : ℕ}
    (L : PolynomialLattice (X : R[X]) n A) :
    polynomialLatticeCompletionEquiv R B n (polynomialLatticeMap f.hom L) =
      latticeMap n f (polynomialLatticeCompletionEquiv R A n L) := by
  let complete := ((awayRingXToLaurentSeries R B).toSemilinearMapOfAlgebra
    (fun p : B[X] ↦ (awayRingXToLaurentSeries_algebraMap R B p).trans
      (IsScalarTower.algebraMap_apply B[X] B⟦X⟧ B⸨X⸩ p))).compLeftSemilinear (Fin n)
  let mapSeries : A⸨X⸩ →+* B⸨X⸩ := HahnSeries.mapRingHom f.hom.toRingHom
  let coefficients := LinearMap.compLeftSemilinear
    (mapSeries.toSemilinearMapOfAlgebra (φ := PowerSeries.map f.hom.toRingHom)
      (fun p : A⟦X⟧ ↦
        DFunLike.congr_fun (LaurentSeries.mapRingHom_comp_algebraMap f.hom.toRingHom) p)) (Fin n)
  rw [← ProjectiveLattice.toSubmodule_inj, toSubmodule_polynomialLatticeCompletionEquiv,
    toSubmodule_latticeMap, ← ProjectiveLattice.coe_toSubmodule,
    ← ProjectiveLattice.coe_toSubmodule, toSubmodule_polynomialLatticeMap,
    toSubmodule_polynomialLatticeCompletionEquiv]
  have hcomplete : ⇑complete = (awayRingXToLaurentSeries R B ∘ ·) := by
    funext v i
    simp [complete]
  have hcoefficients : ⇑coefficients = (fun v i ↦ mapSeries (v i)) := by
    funext v i
    simp only [coefficients, LinearMap.compLeftSemilinear_apply,
      RingHom.toSemilinearMapOfAlgebra_apply]
  -- Collapse the iterated spans using the semilinear versions of the coordinate maps.
  rw [← hcomplete, ← hcoefficients, Submodule.span_image_span, Submodule.span_image_span,
    Set.image_image, Set.image_image]
  congr 2
  funext v i
  rw [hcomplete, hcoefficients]
  simpa only [Function.comp_apply, RingHom.coe_comp, mapSeries] using
    DFunLike.congr_fun (awayRingXToLaurentSeries_comp_awayPolynomialMap f) (v i)

/-- Completion gives a natural isomorphism from the polynomial lattice functor with poles at
zero to the formal Laurent-series lattice functor. -/
noncomputable def polynomialLatticeFunctorIsoLatticeFunctor (R : Type u) [CommRing R] (n : ℕ) :
    polynomialLatticeFunctor (X : R[X]) n ≅ latticeFunctor R n :=
  NatIso.ofComponents (fun A ↦ (polynomialLatticeCompletionEquiv R A n).toIso) fun f ↦ by
    apply ConcreteCategory.hom_ext
    intro L
    exact polynomialLatticeCompletionEquiv_polynomialLatticeMap f L

/-- The forward comparison on points is completion at zero. -/
@[simp]
theorem polynomialLatticeFunctorIsoLatticeFunctor_hom_app {n : ℕ}
    (L : PolynomialLattice (X : R[X]) n A) :
    (polynomialLatticeFunctorIsoLatticeFunctor R n).hom.app A L =
      polynomialLatticeCompletionEquiv R A n L :=
  (rfl)

/-- The inverse comparison on points recovers the polynomial lattice by intersection. -/
@[simp]
theorem polynomialLatticeFunctorIsoLatticeFunctor_inv_app {n : ℕ}
    (L : (latticeFunctor R n).obj A) :
    (polynomialLatticeFunctorIsoLatticeFunctor R n).inv.app A L =
      (polynomialLatticeCompletionEquiv R A n).symm L :=
  (rfl)

/-- The fpqc loop quotient of `GL_n` is naturally the functor of affine-line lattices with poles
at zero, lifted to the value universe of the sheafification. -/
noncomputable def loopGrassmannianIsoPolynomialLatticeFunctor
    (R : Type u) [CommRing R] (n : ℕ) :
    (HopfAlgebra.loopGrassmannian R (GeneralLinear.coordinateHopfAlgebra R n)).obj ≅
      (unopUnop (CommAlgCat.{u} R) ⋙ polynomialLatticeFunctor (X : R[X]) n) ⋙
        uliftFunctor.{u + 1} :=
  loopGrassmannianIsoLatticeFunctor R n ≪≫
    Functor.isoWhiskerRight (Functor.isoWhiskerLeft _
      (polynomialLatticeFunctorIsoLatticeFunctor R n).symm) _

/-- The quotient comparison recovers the affine-line lattice by applying inverse completion to
the formal lattice attached to the quotient point. -/
theorem loopGrassmannianIsoPolynomialLatticeFunctor_hom_app_down {n : ℕ}
    (z : (HopfAlgebra.loopGrassmannian R (GeneralLinear.coordinateHopfAlgebra R n)).obj.obj
      (op (op A))) :
    ((loopGrassmannianIsoPolynomialLatticeFunctor R n).hom.app (op (op A)) z).down =
      (polynomialLatticeCompletionEquiv R A n).symm
        ((loopGrassmannianIsoLatticeFunctor R n).hom.app (op (op A)) z).down :=
  (rfl)

end TauCeti.AffineGrassmannian
