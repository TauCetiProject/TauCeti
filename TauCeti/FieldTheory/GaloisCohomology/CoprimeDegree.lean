/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Map
public import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologicalDimension.IndexNotDvd
import TauCeti.RepresentationTheory.Homological.ContCohomology.ContinuousMulEquiv
import TauCeti.RepresentationTheory.Homological.ContCohomology.InnerConjugation

/-!
# Restriction to an extension of degree prime to `p`

Let `L/K` be a finite extension of a perfect field and `p` a prime that does not divide `[L : K]`
(the finiteness follows, as `[L : K] = 0` for an infinite extension).
Restriction `Hⁿ(G_K, X) → Hⁿ(G_L, X)` along Mathlib's map
`Field.absoluteGaloisGroup.map (algebraMap K L) : G_L → G_K` is injective, in every degree, for
every discrete `p`-primary torsion representation `X` of `G_K`. This is the field-theoretic form of
the restriction–corestriction argument: a class killed by restriction is killed by `[L : K]` and by
a power of `p`.

The map `G_L → G_K` chooses an embedding of algebraic closures, so it is only determined up to
conjugation, and conjugation does not change the kernel of restriction
(`TauCeti.ContinuousCohomology.map_hom_apply_eq_zero_iff_of_conj`). For the embedding given by
`Field.absoluteGaloisGroup.mapOfAlgebra K L`, the map is injective with image an open subgroup of
index `[L : K]` (`TauCeti.index_range_absoluteGaloisGroup_mapOfAlgebra_eq_finrank`), and restriction
to that subgroup is injective (`TauCeti.ContinuousCohomology.res_injective_of_not_dvd_index`).

Typically `L = K(μ_p)`, whose degree divides `p - 1`: over `L` the Galois modules `ℤ/p` and `μ_p`
are isomorphic, and an injectivity or vanishing statement proved over `L` descends to `K`.

## Main results

* `TauCeti.resMap_absoluteGaloisGroup_map_injective_of_not_dvd_finrank`: restriction from `G_K` to
  `G_L` is injective on the cohomology of a discrete `p`-primary torsion representation when `p`
  does not divide `[L : K]`.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., (1.5.7), the
  identity `cor ∘ res = [G : U]` behind the argument.
-/

public section

namespace TauCeti

open CategoryTheory
open _root_.TauCeti.ContinuousCohomology (resMap_eq_zero_iff_res_range_eq_zero
  res_injective_of_not_dvd_index map_hom_apply_eq_zero_iff_of_conj)

universe u

variable {K L : Type u} [Field K] [Field L] [Algebra K L]

/-- **Restriction to an extension of degree prime to `p` is injective.** Let `L/K` be an extension
of a perfect field and `p` a prime not dividing `[L : K]`, so that `L/K` is finite. For every
discrete `p`-primary torsion representation `X` of `G_K`, over any ring of scalars, restriction
`Hⁿ(G_K, X) → Hⁿ(G_L, X)` along `Field.absoluteGaloisGroup.map (algebraMap K L)` is injective, in
every degree `n`. -/
theorem resMap_absoluteGaloisGroup_map_injective_of_not_dvd_finrank [PerfectField K]
    {p : ℕ} (hp : p.Prime) (hL : ¬ p ∣ Module.finrank K L)
    {k : Type*} [Ring k] [TopologicalSpace k] {X : TopRep k (Field.absoluteGaloisGroup K)}
    [DiscreteTopology X.V] (hX : IsAddPGroup p X.V) (n : ℕ) :
    Function.Injective
      (_root_.ContinuousCohomology.resMap (X := X)
        (Field.absoluteGaloisGroup.map (algebraMap K L)) (𝟙 _) n).hom := by
  -- `[L : K]` is not divisible by `p`, so it is not `0` and `L/K` is finite
  have : FiniteDimensional K L :=
    Module.finite_of_finrank_pos (Nat.pos_of_ne_zero fun h ↦ hL (h ▸ dvd_zero p))
  -- Mathlib's map is conjugate to `mapOfAlgebra K L` for an embedding of algebraic closures.
  let : Algebra (AlgebraicClosure K) (AlgebraicClosure L) :=
    (IsAlgClosed.lift : AlgebraicClosure K →ₐ[K] AlgebraicClosure L).toAlgebra
  obtain ⟨a, ha⟩ := exists_absoluteGaloisGroup_map_eq_conj (algebraMap K L)
    (algebraMap (AlgebraicClosure K) (AlgebraicClosure L))
    (fun c ↦ by rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply])
    (Field.absoluteGaloisGroup.mapOfAlgebra K L) (absoluteGaloisGroup_mapOfAlgebra_commutes K L)
  -- The image of `G_L` under `mapOfAlgebra K L` is an open subgroup of index `[L : K]`.
  let U : OpenSubgroup (Field.absoluteGaloisGroup K) :=
    ⟨(Field.absoluteGaloisGroup.mapOfAlgebra K L : Field.absoluteGaloisGroup L →*
      Field.absoluteGaloisGroup K).range, isOpen_range_absoluteGaloisGroup_mapOfAlgebra K L⟩
  have hU : ¬ p ∣ U.toSubgroup.index := by
    rwa [show U.toSubgroup.index = Module.finrank K L from
      index_range_absoluteGaloisGroup_mapOfAlgebra_eq_finrank K L]
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
  exact (injective_iff_map_eq_zero _).1 (res_injective_of_not_dvd_index hp hX U hU n) x <|
    (resMap_eq_zero_iff_res_range_eq_zero (injective_absoluteGaloisGroup_mapOfAlgebra K L)).1 <|
      (map_hom_apply_eq_zero_iff_of_conj X a _ _ ha x).1 hx

end TauCeti
