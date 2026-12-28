/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Conjugation
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Gauge.Groupoid
import TauCeti.Algebra.AlgebraicGroup.ProjectiveGeneralLinear.Tangent.SpecialLinear

/-!
# Lifting connections from `PGLₙ` to `SLₙ`

A lift to `SLₙ` of a connection on the trivial `PGLₙ`-torsor is an object of the homotopy fibre of
the change-of-group functor `Derivation.GaugeGroupoid.mapDomain`. If `n` is not a zero divisor, two
lifts whose gauge transformations are the classes of the matrices `g` and `h` are isomorphic exactly
when `det g⁻¹ * det h` is an `n`-th power. So over a local ring all of whose units are `n`-th
powers, a connection has at most one lift up to isomorphism.

## Main results

* `TauCeti.SpecialLinear.isIsomorphic_mapDomainFiber_conjugationMap_iff`: when two lifts of a
  connection from `PGLₙ` to `SLₙ` are isomorphic.
* `TauCeti.SpecialLinear.isIsomorphic_mapDomainFiber_conjugationMap_of_forall_exists_pow_eq`:
  uniqueness of the lift over a local ring all of whose units are `n`-th powers.

## References

* J. S. Milne, *Algebraic Groups* (2017), Examples 5.49 and 21.4, for the isogeny `SLₙ → PGLₙ`.
-/

public section

open CategoryTheory Derivation

namespace TauCeti.SpecialLinear

universe u v

variable {n : ℕ} {R : Type u} [CommRing R] {B : Type v} [CommRing B] [Algebra R B]
  {D : Derivation R B B}
  {c : D.GaugeGroupoid (ProjectiveGeneralLinear.coordinateHopfAlgebra n R)}

/-- **Two lifts to `SLₙ` of a connection on the trivial `PGLₙ`-torsor**, with gauge transformations
the classes of the matrices `g` and `h`, are isomorphic exactly when `det g⁻¹ * det h` is an `n`-th
power, if `n` is not a zero divisor. -/
theorem isIsomorphic_mapDomainFiber_conjugationMap_iff (hn : (n : B) ∈ nonZeroDivisors B)
    {a b : CostructuredArrow (GaugeGroupoid.mapDomain D (conjugationMap n R).hom) c}
    {g h : Matrix.GeneralLinearGroup (Fin n) B}
    (hg : ProjectiveGeneralLinear.pointOfMatrix n g = GaugeGroupoid.gauge a.hom)
    (hh : ProjectiveGeneralLinear.pointOfMatrix n h = GaugeGroupoid.gauge b.hom) :
    IsIsomorphic a b ↔ ∃ z : Bˣ, z ^ n =
      (Matrix.GeneralLinearGroup.det g)⁻¹ * Matrix.GeneralLinearGroup.det h := by
  rw [GaugeGroupoid.isIsomorphic_mapDomainFiber_iff (derivationComp_conjugationMap_injective n hn),
    QuotientGroup.eq, ← hg, ← hh, ← map_inv, ← map_mul,
    pointOfMatrix_mem_range_mapDomain_conjugationMap_iff, map_mul, map_inv]

/-- **Uniqueness of the lift to `SLₙ`**: over a local ring all of whose units are `n`-th powers, and
in which `n` is not a zero divisor, any two lifts to `SLₙ` of a connection on the trivial
`PGLₙ`-torsor are isomorphic. -/
theorem isIsomorphic_mapDomainFiber_conjugationMap_of_forall_exists_pow_eq [IsLocalRing B]
    (hn : (n : B) ∈ nonZeroDivisors B) (hB : ∀ u : Bˣ, ∃ z : Bˣ, z ^ n = u)
    (a b : CostructuredArrow (GaugeGroupoid.mapDomain D (conjugationMap n R).hom) c) :
    IsIsomorphic a b := by
  obtain ⟨g, hg⟩ := ProjectiveGeneralLinear.pointOfMatrix_surjective n (GaugeGroupoid.gauge a.hom)
  obtain ⟨h, hh⟩ := ProjectiveGeneralLinear.pointOfMatrix_surjective n (GaugeGroupoid.gauge b.hom)
  exact (isIsomorphic_mapDomainFiber_conjugationMap_iff hn hg hh).mpr (hB _)

end TauCeti.SpecialLinear
