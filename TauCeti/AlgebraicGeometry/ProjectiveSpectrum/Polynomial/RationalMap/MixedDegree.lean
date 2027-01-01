/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Birational.DynamicalDegree
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.RationalMap.ReducedForms
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.Coordinate.Section
import TauCeti.AlgebraicGeometry.IntersectionNumber.Numerical.ProjectiveSpace
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.KrullDimension
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.RationalMap.Morphism
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Proper

/-!
# Degrees of morphisms of projective space

Let `K` be a field, `ℙ^J` the polynomial projective space over `K` with `d + 1` variables, and `H`
the class of `𝒪(1)`, regarded as a real class. A morphism `φ : ℙ^J ⟶ ℙ^I` of degree `a` (the
common degree of its reduced forms, `AlgebraicGeometry.Scheme.RationalMap.formsDegree`) pulls `H`
back to `aH` (`AlgebraicGeometry.Scheme.Hom.pullback_twistingSheaf_one`). Since the graph of a
morphism is its source and `(H^d) = 1`, its mixed degrees are

`deg(φ; H^p | H^q) = (H^p · (aH)^q)_{ℙ^J} = a^q` for `p + q = d`.

For `q = d` the mixed degree is also `e(φ) (H^d)`, where `e(φ)` is the topological degree, so a
dominant morphism of degree `a` between projective spaces of the same dimension `d` has
topological degree `a^d`. For a dominant self-morphism the iterates are morphisms of degree `a^n`,
so `deg_{k,H}(φ^n) = a^{nk}` and the `k`-th dynamical degree of `φ` is `a^k`.

## Main results

* `AlgebraicGeometry.Scheme.Hom.mixedDegree_toRationalMap_twistingSheaf_one`:
  `deg(φ; H^p | H^q) = a^q` for a morphism `φ : ℙ^J ⟶ ℙ^I` of degree `a` and `p + q = d`.
* `AlgebraicGeometry.Scheme.Hom.topologicalDegree_toRationalMap_eq_formsDegree_pow`:
  `e(φ) = a^d` for a dominant such morphism with `ℙ^I` also of dimension `d`.
* `AlgebraicGeometry.Scheme.Hom.mixedDegree_iterate_toRationalMap_twistingSheaf_one`:
  `deg_{k,H}(φ^n) = a^{nk}` for a dominant self-morphism `φ` of degree `a` and `k ≤ d`.
* `AlgebraicGeometry.Scheme.Hom.dynamicalDegree_toRationalMap_twistingSheaf_one`: its dynamical
  degrees are `λ_k(φ) = a^k`.

## References

* A. Russakovskii and B. Shiffman, *Value distribution for sequences of rational mappings and
  complex dynamics*, Indiana Univ. Math. J. 46 (1997), §4, for `δ_ℓ = (deg φ)^ℓ` on morphisms.
* J. H. Silverman, *Dynamical degree, arithmetic entropy, and canonical heights for dominant
  rational self-maps of projective space*, Ergodic Theory Dynam. Systems 34 (2014), §1.
-/

public section

open CategoryTheory TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass

noncomputable section

namespace AlgebraicGeometry.Scheme.Hom

open Proj RationalMap

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

variable {K I J : Type u} [Field K] [Fintype J]

local notation "𝒜" => MvPolynomial.homogeneousSubmodule J K
local notation "ℬ" => MvPolynomial.homogeneousSubmodule I K

/-- **The mixed degrees of a morphism of projective spaces.** Let `φ : ℙ^J ⟶ ℙ^I` be a morphism over
a field `K` of degree `a`, where `ℙ^J` has dimension `d`, and let `H` be the class of `𝒪(1)`. Then
`deg(φ; H^p | H^q) = a^q` for `p + q = d`. -/
theorem mixedDegree_toRationalMap_twistingSheaf_one [Finite I] {d p q : ℕ}
    (hJ : Fintype.card J = d + 1) (h : p + q = d) (φ : Proj 𝒜 ⟶ Proj ℬ) [φ.IsOver (Spec (.of K))] :
    mixedDegree K φ.toRationalMap
        (.single (LineBundleClass.mk ⟨twistingSheaf 𝒜 1, inferInstance⟩) 1)
        (.single (LineBundleClass.mk ⟨twistingSheaf ℬ 1, inferInstance⟩) 1) p q =
      (φ.toRationalMap.formsDegree : ℝ) ^ q := by
  have : Nonempty J := Fintype.card_pos_iff.mp (by omega)
  have hφ := φ.pullback_twistingSheaf_one
  rw [← zpow_natCast] at hφ
  rw [mixedDegree_toRationalMap_single_of_pullback_eq_zpow K
      (topologicalKrullDim_polynomial hJ).le h φ hφ,
    eulerIntersectionNumber_twistingSheaf_one (by rw [hJ, Fintype.card_fin])]
  simp

/-- **The topological degree of a morphism of projective spaces.** A dominant morphism
`φ : ℙ^J ⟶ ℙ^I` over a field, between projective spaces of the same dimension `d`, has topological
degree `e(φ) = a^d`, where `a` is its degree. -/
theorem topologicalDegree_toRationalMap_eq_formsDegree_pow [Nonempty J] [Fintype I] [Nonempty I]
    {d : ℕ} (hJ : Fintype.card J = d + 1) (hI : Fintype.card I = d + 1) (φ : Proj 𝒜 ⟶ Proj ℬ)
    [φ.IsOver (Spec (.of K))] [IsDominant φ] :
    φ.toRationalMap.topologicalDegree = φ.toRationalMap.formsDegree ^ d := by
  have h := mixedDegree_zero_left K φ.toRationalMap (topologicalKrullDim_polynomial hJ).le
    (.single (LineBundleClass.mk ⟨twistingSheaf 𝒜 1, inferInstance⟩) 1)
    (.single (LineBundleClass.mk ⟨twistingSheaf ℬ 1, inferInstance⟩) 1)
  rw [mixedDegree_toRationalMap_twistingSheaf_one hJ (zero_add d) φ,
    formalEulerIntersectionForm_single, eulerIntersectionNumber_twistingSheaf_one
      (by rw [hI, Fintype.card_fin])] at h
  simp only [Finset.prod_const_one, Int.cast_one, mul_one] at h
  exact_mod_cast h.symm

/-- **The degrees of the iterates of a morphism of projective space.** Let `φ : ℙ^J ⟶ ℙ^J` be a
dominant morphism over a field of degree `a`, where `ℙ^J` has dimension `d`, and `H` the class of
`𝒪(1)`. Then `deg_{k,H}(φ^n) = a^{nk}` for `k ≤ d`. -/
theorem mixedDegree_iterate_toRationalMap_twistingSheaf_one [Nonempty J] {d k : ℕ}
    (hJ : Fintype.card J = d + 1) (hk : k ≤ d) (φ : Proj 𝒜 ⟶ Proj 𝒜) [φ.IsOver (Spec (.of K))]
    [IsDominant φ] (n : ℕ) :
    mixedDegree K (φ.toRationalMap.iterate n)
        (.single (LineBundleClass.mk ⟨twistingSheaf 𝒜 1, inferInstance⟩) 1)
        (.single (LineBundleClass.mk ⟨twistingSheaf 𝒜 1, inferInstance⟩) 1) (d - k) k =
      (φ.toRationalMap.formsDegree : ℝ) ^ (n * k) := by
  have hφ := φ.pullback_twistingSheaf_one
  rw [← zpow_natCast] at hφ
  rw [mixedDegree_iterate_toRationalMap_of_baseChange_eq_smul K
      (topologicalKrullDim_polynomial hJ).le hk φ
      (baseChange_picardPullbackLinearMap_formalToRealPicard_single_of_pullback_eq_zpow hφ) n,
    formalEulerIntersectionForm_single, eulerIntersectionNumber_twistingSheaf_one
      (by rw [hJ, Fintype.card_fin])]
  simp [pow_mul]

/-- **The dynamical degrees of a morphism of projective space.** Let `φ : ℙ^J ⟶ ℙ^J` be a
dominant morphism over a field of degree `a`, where `ℙ^J` has dimension `d`, and `H` the class of
`𝒪(1)`. Then the `k`-th dynamical degree of `φ` is `λ_k(φ) = a^k` for `k ≤ d`. -/
theorem dynamicalDegree_toRationalMap_twistingSheaf_one [Nonempty J] {d k : ℕ}
    (hJ : Fintype.card J = d + 1) (hk : k ≤ d) (φ : Proj 𝒜 ⟶ Proj 𝒜) [φ.IsOver (Spec (.of K))]
    [IsDominant φ] :
    dynamicalDegree K d k φ.toRationalMap
        (.single (LineBundleClass.mk ⟨twistingSheaf 𝒜 1, inferInstance⟩) 1) =
      (φ.toRationalMap.formsDegree : ℝ) ^ k := by
  have hφ := φ.pullback_twistingSheaf_one
  rw [← zpow_natCast] at hφ
  refine dynamicalDegree_toRationalMap_of_baseChange_eq_smul K
    (topologicalKrullDim_polynomial hJ).le hk φ
    (baseChange_picardPullbackLinearMap_formalToRealPicard_single_of_pullback_eq_zpow hφ)
    (by positivity) ?_
  rw [formalEulerIntersectionForm_single, eulerIntersectionNumber_twistingSheaf_one
    (by rw [hJ, Fintype.card_fin])]
  simp

end AlgebraicGeometry.Scheme.Hom
