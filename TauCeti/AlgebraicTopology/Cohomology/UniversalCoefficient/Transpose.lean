/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Determinant
public import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient

/-!
# Pullback in cohomology as the transpose of pushforward in homology

The Kronecker pairing `⟨g^* α, z⟩ = ⟨α, g_* z⟩` (`TopCat.singularKronecker_naturality`) makes the
pullback `g^*` along a self-map `g : X → X` the transpose of the pushforward `g_*`, as far as the
universal coefficient theorem identifies cohomology with the dual of homology. This file records
two consequences, with coefficients in a commutative ring `k`.

* In degree one the Kronecker map `H¹(X; k) → Hom(H₁(X; k), k)` is an isomorphism for every space
  (`TopCat.singularKroneckerEquivOne`). When `H₁(X; k)` is free of finite rank, `g^*` on `H¹(X; k)`
  and `g_*` on `H₁(X; k)` therefore have the same determinant
  (`TopCat.det_singularCohomologyMap_one`).
* If `g^*` is multiplication by a scalar `c` on `Hⁿ(X; k)`, then `g_*` is multiplication by `c` on
  `Hₙ(X; k)`, provided `Hⱼ(X; k)` is projective for `j < n` (so that every linear form on
  `Hₙ(X; k)` is a Kronecker pairing) and `Hₙ(X; k)` is projective (so that linear forms separate
  its points) (`TopCat.singularHomologyMap_eq_smul_of_singularCohomologyMap_eq_smul`).

These transport statements about cohomology, where the cup product is natural for every continuous
map, to homology: for instance, the degree of a self-map of a torus is computed from the cup product
structure of its cohomology. Over a field every homology module is free and the companion
statements are `TopCat.det_id_sub_singularCohomologyMap` and
`TopCat.singularCohomologyMap_eq_singularCohomologyMap_iff`; here the coefficient ring is an
arbitrary commutative ring, such as `ℤ`, and the freeness of the homology is a hypothesis.

## Main results

* `TopCat.det_singularCohomologyMap_one`: a self-map has the same determinant on `H¹(X; k)` as on
  `H₁(X; k)` when `H₁(X; k)` is free of finite rank.
* `TopCat.singularHomologyMap_eq_smul_of_singularCohomologyMap_eq_smul`: a scalar action on
  `Hⁿ(X; k)` is the same scalar action on `Hₙ(X; k)` when the homology is projective in degrees at
  most `n`.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.1, Theorem 3.2 (the universal coefficient theorem).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicTopology

universe w

namespace TopCat

variable {k : Type w} [CommRing k] (X : TopCat.{w})

/-- **A self-map has the same determinant on `H¹` as on `H₁`.** When `H₁(X; k)` is free of finite
rank, the universal coefficient isomorphism `H¹(X; k) ≅ Hom(H₁(X; k), k)` identifies the pullback
`g^*` on `H¹(X; k)` with the transpose of `g_*` on `H₁(X; k)`, so the two have the same
determinant. -/
theorem det_singularCohomologyMap_one
    [Module.Free k (((singularHomologyFunctor (ModuleCat.{w} k) 1).obj (𝟙_ _)).obj X)]
    [Module.Finite k (((singularHomologyFunctor (ModuleCat.{w} k) 1).obj (𝟙_ _)).obj X)]
    (g : X ⟶ X) :
    LinearMap.det (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{w} k)) (k := k)
        (M := 𝟙_ (ModuleCat.{w} k)) g 1).hom =
      LinearMap.det (((singularHomologyFunctor (ModuleCat.{w} k) 1).obj (𝟙_ _)).map g).hom := by
  -- The universal coefficient isomorphism `H¹(X; k) ≅ Hom(H₁(X; k), k)`.
  let K : X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) 1 ≃ₗ[k]
      Module.Dual k (((singularHomologyFunctor (ModuleCat.{w} k) 1).obj (𝟙_ _)).obj X) :=
    X.singularKroneckerEquivOne (R := 𝟙_ (ModuleCat.{w} k)) (𝟙_ (ModuleCat.{w} k)) ≪≫ₗ
      ModuleCat.homLinearEquiv
  -- It carries the pullback to the transpose of the pushforward.
  have hK : K.toLinearMap ∘ₗ (TopCat.singularCohomologyMap g 1).hom ∘ₗ K.symm.toLinearMap =
      (((singularHomologyFunctor (ModuleCat.{w} k) 1).obj (𝟙_ _)).map g).hom.dualMap := by
    refine LinearMap.ext fun φ ↦ LinearMap.ext fun c ↦ ?_
    obtain ⟨α, rfl⟩ := K.surjective φ
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply,
      LinearMap.dualMap_apply]
    simp only [K, LinearEquiv.trans_apply, singularKroneckerEquivOne_apply,
      singularKronecker_naturality]
    -- `ModuleCat.homLinearEquiv` is `ModuleCat.Hom.hom`, which sends a composite to the composite.
    rfl
  rw [← LinearMap.det_conj _ K, hK, LinearMap.det_dualMap]

/-- **A scalar on cohomology is the same scalar on homology.** If a self-map `g` of `X` pulls back
every class of `Hⁿ(X; k)` to `c` times itself, then it pushes forward every class of `Hₙ(X; k)` to
`c` times itself, provided `Hⱼ(X; k)` is projective for `j < n`, so that every linear form on
`Hₙ(X; k)` is the Kronecker pairing with a class of `Hⁿ(X; k)`, and `Hₙ(X; k)` is projective, so
that these linear forms separate its points. -/
theorem singularHomologyMap_eq_smul_of_singularCohomologyMap_eq_smul {n : ℕ}
    (hX : ∀ j < n, Projective (((singularHomologyFunctor (ModuleCat.{w} k) j).obj (𝟙_ _)).obj X))
    [Module.Projective k (((singularHomologyFunctor (ModuleCat.{w} k) n).obj (𝟙_ _)).obj X)]
    {g : X ⟶ X} {c : k}
    (hg : ∀ x : X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) n,
      TopCat.singularCohomologyMap g n x = c • x)
    (z : ((singularHomologyFunctor (ModuleCat.{w} k) n).obj (𝟙_ _)).obj X) :
    ((singularHomologyFunctor (ModuleCat.{w} k) n).obj (𝟙_ _)).map g z = c • z := by
  rw [← sub_eq_zero]
  refine (Module.forall_dual_apply_eq_zero_iff k _).1 fun φ ↦ ?_
  -- `φ` is the Kronecker pairing with a class `α ∈ Hⁿ(X; k)`.
  obtain ⟨α, hα⟩ := (X.singularKronecker_bijective_of_projective_homology_lt
    (R := 𝟙_ (ModuleCat.{w} k)) (𝟙_ (ModuleCat.{w} k)) n hX).2
      (ModuleCat.ofHom φ : _ ⟶ 𝟙_ (ModuleCat.{w} k))
  -- `ModuleCat.ofHom φ` applies as `φ`.
  have hφ : ∀ y, φ y = X.singularKronecker k n α y := fun y ↦ by rw [hα]; rfl
  rw [map_sub, hφ, hφ, ← ModuleCat.comp_apply, ← singularKronecker_naturality, hg, map_smul,
    map_smul]
  simp

end TopCat
