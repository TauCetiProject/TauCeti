/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import TauCeti.RingTheory.MvPolynomial.Expand
import TauCeti.RingTheory.Polynomial.ExpandBasis
import TauCeti.RingTheory.Spectrum.Prime.Topology

/-!
# The power map of affine space

For a commutative ring `R`, a set of variables `σ` and `n > 0`, the power map `x_i ↦ x_i ^ n` of
the affine space `Spec R[x_i]` is `Spec` of `MvPolynomial.expand n`. It is dominant, since
`expand n` is injective, and flat. For finitely many variables it is finite, and its rank is
`n ^ |σ|` at every point, `R[x_i]` being free of rank `n ^ |σ|` over `R[x_i ^ n]`
(`TauCeti.MvPolynomial.finrank_expand`).

## Main results

* `AlgebraicGeometry.isDominant_SpecMap_expand`, `AlgebraicGeometry.flat_SpecMap_expand` and
  `AlgebraicGeometry.isFinite_SpecMap_expand`: the power map is dominant and flat, and finite for
  finitely many variables.
* `AlgebraicGeometry.finrank_SpecMap_expand`: its rank is `n ^ |σ|` at every point.
* `AlgebraicGeometry.isFinite_SpecMap_polynomialExpand`,
  `AlgebraicGeometry.flat_SpecMap_polynomialExpand` and
  `AlgebraicGeometry.finrank_SpecMap_polynomialExpand`: the univariate forms.
-/

public section

open CategoryTheory

namespace AlgebraicGeometry

variable (σ R : Type*) [CommRing R] (n : ℕ) [NeZero n]

/-- The power map `x_i ↦ x_i ^ n` of affine space is dominant, `MvPolynomial.expand n` being
injective. -/
instance isDominant_SpecMap_expand :
    IsDominant (Spec.map (CommRingCat.ofHom
      (MvPolynomial.expand n : MvPolynomial σ R →ₐ[R] _).toRingHom)) :=
  ⟨RingHom.denseRange_comap_of_injective _
    (MvPolynomial.expand_injective (Nat.pos_of_neZero n))⟩

/-- The power map `x_i ↦ x_i ^ n` of affine space is flat. -/
instance flat_SpecMap_expand :
    Flat (Spec.map (CommRingCat.ofHom
      (MvPolynomial.expand n : MvPolynomial σ R →ₐ[R] _).toRingHom)) :=
  Flat.SpecMap_iff.2 (TauCeti.MvPolynomial.flat_expand (Nat.pos_of_neZero n))

variable [Finite σ]

/-- The power map `x_i ↦ x_i ^ n` of affine space in finitely many variables is finite. -/
instance isFinite_SpecMap_expand :
    IsFinite (Spec.map (CommRingCat.ofHom
      (MvPolynomial.expand n : MvPolynomial σ R →ₐ[R] _).toRingHom)) :=
  (IsFinite.SpecMap_iff _).2 (TauCeti.MvPolynomial.finite_expand (Nat.pos_of_neZero n))

/-- The power map `x_i ↦ x_i ^ n` of affine space in finitely many variables has rank `n ^ |σ|`
at every point. -/
theorem finrank_SpecMap_expand :
    (Spec.map (CommRingCat.ofHom
      (MvPolynomial.expand n : MvPolynomial σ R →ₐ[R] _).toRingHom)).finrank =
      fun _ ↦ n ^ Nat.card σ := by
  have hn := Nat.pos_of_neZero n
  exact (Scheme.Hom.finrank_SpecMap_eq_finrank (TauCeti.MvPolynomial.finite_expand hn)
    (TauCeti.MvPolynomial.flat_expand hn)).trans (TauCeti.MvPolynomial.finrank_expand hn)

end AlgebraicGeometry

namespace AlgebraicGeometry

universe u

variable (R : Type u) [CommRing R]

/-- The power map of the affine line lies over the base, `Polynomial.expand R n` being an
`R`-algebra map. -/
theorem SpecMap_polynomialExpand_comp_SpecMap_algebraMap (n : ℕ) :
    Spec.map (CommRingCat.ofHom (Polynomial.expand R n).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap R (Polynomial R))) =
      Spec.map (CommRingCat.ofHom (algebraMap R (Polynomial R))) := by
  rw [← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (Polynomial.expand R n).comp_algebraMap)

variable (n : ℕ) [NeZero n]

/-- The positive power map of the affine line, in univariate coordinates, is finite. -/
instance isFinite_SpecMap_polynomialExpand :
    IsFinite (Spec.map (CommRingCat.ofHom (Polynomial.expand R n).toRingHom)) := by
  let : Module (Polynomial R) (Polynomial R) := (Polynomial.expand R n).toRingHom.toAlgebra.toModule
  exact (IsFinite.SpecMap_iff _).2
    (Module.Finite.of_basis (TauCeti.Polynomial.expandBasis R (Nat.pos_of_neZero n)))

/-- The positive power map of the affine line, in univariate coordinates, is flat. -/
instance flat_SpecMap_polynomialExpand :
    Flat (Spec.map (CommRingCat.ofHom (Polynomial.expand R n).toRingHom)) :=
  Flat.SpecMap_iff.2 (TauCeti.Polynomial.flat_expand R (Nat.pos_of_neZero n))

/-- The positive power map of the affine line has rank equal to its exponent at every point. -/
theorem finrank_SpecMap_polynomialExpand
    (q : Spec (CommRingCat.of (Polynomial R))) :
    (Spec.map (CommRingCat.ofHom (Polynomial.expand R n).toRingHom)).finrank q = n := by
  let : Module (Polynomial R) (Polynomial R) := (Polynomial.expand R n).toRingHom.toAlgebra.toModule
  let b := TauCeti.Polynomial.expandBasis R (Nat.pos_of_neZero n)
  have hf : (Polynomial.expand R n).toRingHom.Finite := Module.Finite.of_basis b
  have : Module.Free (Polynomial R) (Polynomial R) := Module.Free.of_basis b
  have : Nontrivial (Polynomial R) := q.nontrivial
  rw [Scheme.Hom.finrank_SpecMap_eq_finrank hf
    (TauCeti.Polynomial.flat_expand R (Nat.pos_of_neZero n)), CommRingCat.hom_ofHom]
  -- The ring-map rank uses the module structure induced by expansion.
  let p : PrimeSpectrum (Polynomial R) := q
  change Module.rankAtStalk (R := Polynomial R) (M := Polynomial R) p = n
  rw [Module.rankAtStalk_eq_finrank_of_free, Pi.natCast_apply, Nat.cast_id,
    Module.finrank_eq_card_basis b, Fintype.card_fin]

end AlgebraicGeometry
