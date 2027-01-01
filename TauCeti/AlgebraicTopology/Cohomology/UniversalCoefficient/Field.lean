/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient
public import TauCeti.AlgebraicTopology.Singular.BettiNumber
public import TauCeti.LinearAlgebra.Charpoly.Dual
public import TauCeti.LinearAlgebra.Determinant.Basic

/-!
# Universal coefficients over a field

Over a field `k` every module is free, so the singular homology `Hₙ(X; k)` of a space `X` is
projective in every degree and the universal coefficient theorem with projective homology
(`TopCat.singularKroneckerEquivOfProjectiveHomology`) applies with no hypothesis on `X`: the
`Ext¹` term vanishes and the Kronecker map identifies singular cohomology with the dual of singular
homology,

`Hⁿ(X; k) ≃ₗ[k] Module.Dual k (Hₙ(X; k))`.

The identification is the Kronecker pairing, so it is natural in `X`: the pull-back along a
continuous map corresponds to the transpose of the push-forward on homology.  Consequently
`Hⁿ(X; k)` is finite-dimensional exactly when `Hₙ(X; k)` is, and the two have the same `finrank`
(both are zero in the infinite-dimensional case).  The same holds for the relative cohomology and
homology of a topological pair.  For a continuous self-map `g` of `X`, the endomorphisms
`𝟙 - g^*` of `Hⁿ(X; k)` and `𝟙 - g_*` of `Hₙ(X; k)` have the same determinant, and `g^*` and
`g_*` have the same characteristic polynomial when `Hₙ(X; k)` is finite-dimensional.  For an
arbitrary coefficient module `M` the isomorphism `Hⁿ(X; k, M) ≃ₗ[k] (Hₙ(X; k) ⟶ M)` is
`TopCat.singularKroneckerEquivOfProjectiveHomology` itself, whose projectivity hypotheses are found
by instance search over a field.

## Main declarations

* `TopCat.singularCohomologyDualEquiv`: the natural isomorphism
  `Hⁿ(X; k) ≃ₗ[k] Module.Dual k (Hₙ(X; k))`, characterized by
  `TopCat.singularCohomologyDualEquiv_apply` and
  `TopCat.singularKronecker_singularCohomologyDualEquiv_symm`, with naturality
  `TopCat.singularCohomologyDualEquiv_singularCohomologyMap`. Consequently a continuous map is
  surjective on cohomology exactly when it is injective on homology
  (`TopCat.surjective_singularCohomologyMap_iff`).
* `TopCat.finrank_singularCohomology` and `TopCat.finite_singularCohomology_iff`: cohomology and
  homology over a field have the same `finrank` (zero when infinite-dimensional) and are
  finite-dimensional together; `TauCeti.finrank_singularCohomology_eq_bettiNumber` reads this
  `finrank` as a Betti number. `TauCeti.bettiNumber_eq_of_isIso` equates the Betti numbers of
  spaces related by a map inducing an isomorphism on cohomology, and
  `TauCeti.finite_singularHomology_of_isIso` transfers finite-dimensionality of homology along it.
* `TopPair.singularCohomologyDualEquiv`, its naturality
  `TopPair.singularCohomologyDualEquiv_singularCohomologyMap`, `TopPair.finrank_singularCohomology`
  and `TopPair.finite_singularCohomology_iff`: the same for relative cohomology of a pair.
* `TopCat.det_id_sub_singularCohomologyMap`: for a continuous self-map `g`, the endomorphisms
  `𝟙 - g^*` of `Hⁿ(X; k)` and `𝟙 - g_*` of `Hₙ(X; k)` have the same determinant.
* `TopCat.charpoly_singularCohomologyMap`: for a continuous self-map `g`, `g^*` on `Hⁿ(X; k)` and
  `g_*` on `Hₙ(X; k)` have the same characteristic polynomial.
* `TopCat.singularCohomologyMap_eq_singularCohomologyMap_iff`: two continuous maps induce the same
  map on `Hⁿ(·; k)` exactly when they induce the same map on `Hₙ(·; k)`.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.1, Theorem 3.2 and the discussion of field coefficients following it.
-/

public section

noncomputable section

open CategoryTheory Module AlgebraicTopology

universe w

variable {k : Type w} [Field k]

namespace TopCat

variable (X : TopCat.{w})

/-- **The universal coefficient theorem over a field**: singular cohomology with coefficients in
a field `k` is the dual of singular homology, `Hⁿ(X; k) ≃ₗ[k] Module.Dual k (Hₙ(X; k))`.  It sends
a class to the linear form underlying its Kronecker pairing
(`TopCat.singularCohomologyDualEquiv_apply`). -/
def singularCohomologyDualEquiv (n : ℕ) :
    X.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) n ≃ₗ[k]
      Dual k (((singularHomologyFunctor (ModuleCat.{w} k) n).obj (ModuleCat.of k k)).obj X) :=
  X.singularKroneckerLinearEquivOfProjectiveHomology _ _ n

/-- The equivalence `TopCat.singularCohomologyDualEquiv` is the Kronecker map. -/
@[simp]
lemma singularCohomologyDualEquiv_apply (n : ℕ)
    (α : X.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) n) :
    X.singularCohomologyDualEquiv n α = (X.singularKronecker k n α).hom :=
  X.singularKroneckerLinearEquivOfProjectiveHomology_apply _ _ n α

/-- The inverse of `TopCat.singularCohomologyDualEquiv` sends a linear form `φ` to the class whose
Kronecker pairing is `φ`. -/
@[simp]
lemma singularKronecker_singularCohomologyDualEquiv_symm (n : ℕ)
    (φ : Dual k (((singularHomologyFunctor (ModuleCat.{w} k) n).obj (ModuleCat.of k k)).obj X)) :
    X.singularKronecker k n ((X.singularCohomologyDualEquiv n).symm φ) = ModuleCat.ofHom φ := by
  rw [singularCohomologyDualEquiv]
  exact X.singularKronecker_singularKroneckerLinearEquivOfProjectiveHomology_symm
    (ModuleCat.of k k) (ModuleCat.of k k) n φ

variable {X} in
/-- **Naturality of the universal coefficient isomorphism over a field**: for a continuous map
`f : X ⟶ Y`, the linear form of the pull-back `f^*α` is the transpose of
`f_* : Hₙ(X; k) ⟶ Hₙ(Y; k)` applied to the linear form of `α`. -/
lemma singularCohomologyDualEquiv_singularCohomologyMap {Y : TopCat.{w}} (f : X ⟶ Y) (n : ℕ)
    (α : Y.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) n) :
    X.singularCohomologyDualEquiv n (TopCat.singularCohomologyMap f n α) =
      Dual.transpose (((singularHomologyFunctor (ModuleCat.{w} k) n).obj
        (ModuleCat.of k k)).map f).hom (Y.singularCohomologyDualEquiv n α) := by
  simp [singularKronecker_naturality, Dual.transpose_apply]

variable {X} in
/-- **Over a field, a map is surjective on cohomology exactly when it is injective on homology**:
for a continuous map `f : X ⟶ Y`, the pull-back `Hⁿ(Y; k) ⟶ Hⁿ(X; k)` is the transpose of the
push-forward `Hₙ(X; k) ⟶ Hₙ(Y; k)`. -/
theorem surjective_singularCohomologyMap_iff {Y : TopCat.{w}} (f : X ⟶ Y) (n : ℕ) :
    Function.Surjective (TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
        (M := ModuleCat.of k k) f n) ↔
      Function.Injective
        (((singularHomologyFunctor (ModuleCat.{w} k) n).obj (ModuleCat.of k k)).map f) := by
  have h : X.singularCohomologyDualEquiv n ∘ TopCat.singularCohomologyMap (R := ModuleCat.of k k)
      (k := k) (M := ModuleCat.of k k) f n = Dual.transpose (((singularHomologyFunctor
        (ModuleCat.{w} k) n).obj (ModuleCat.of k k)).map f).hom ∘ Y.singularCohomologyDualEquiv n :=
    funext (singularCohomologyDualEquiv_singularCohomologyMap f n)
  rw [← EquivLike.comp_surjective _ (X.singularCohomologyDualEquiv n), h,
    EquivLike.surjective_comp]
  exact LinearMap.dualMap_surjective_iff

/-- Over a field, singular cohomology and singular homology have the same `finrank` in every
degree.  When `Hₙ(X; k)` is infinite-dimensional both sides have `finrank` zero; their cardinal
dimensions then need not agree. -/
@[simp]
theorem finrank_singularCohomology (n : ℕ) :
    finrank k (X.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) n) =
      finrank k (((singularHomologyFunctor (ModuleCat.{w} k) n).obj (ModuleCat.of k k)).obj X) :=
  (X.singularCohomologyDualEquiv n).finrank_eq.trans Subspace.dual_finrank_eq

/-- Over a field, the dimension of singular cohomology `Hⁿ(Y; k)` is the `n`-th Betti number of
`Y` (zero when it is infinite-dimensional). -/
theorem _root_.TauCeti.finrank_singularCohomology_eq_bettiNumber (Y : Type w) [TopologicalSpace Y]
    (n : ℕ) :
    finrank k ((TopCat.of Y).singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) n) =
      TauCeti.bettiNumber k Y n :=
  ((TopCat.of Y).finrank_singularCohomology n).trans (TauCeti.bettiNumber_def k Y n).symm

/-- Over a field, spaces have the same Betti number in a degree in which a continuous map between
them induces an isomorphism on cohomology. -/
theorem _root_.TauCeti.bettiNumber_eq_of_isIso {Y Z : Type w} [TopologicalSpace Y]
    [TopologicalSpace Z] (f : C(Y, Z)) (n : ℕ)
    (hf : IsIso (TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
      (M := ModuleCat.of k k) (TopCat.ofHom f) n)) :
    TauCeti.bettiNumber k Z n = TauCeti.bettiNumber k Y n := by
  rw [← TauCeti.finrank_singularCohomology_eq_bettiNumber,
    ← TauCeti.finrank_singularCohomology_eq_bettiNumber]
  exact (asIso (TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
    (M := ModuleCat.of k k) (TopCat.ofHom f) n)).toLinearEquiv.finrank_eq

/-- Over a field, singular cohomology is finite-dimensional in a given degree exactly when singular
homology is. -/
theorem finite_singularCohomology_iff (n : ℕ) :
    Module.Finite k (X.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) n) ↔
      Module.Finite k
        (((singularHomologyFunctor (ModuleCat.{w} k) n).obj (ModuleCat.of k k)).obj X) :=
  (Module.Finite.equiv_iff (X.singularCohomologyDualEquiv n)).trans (finite_dual_iff k)

/-- Over a field, a continuous map inducing an isomorphism on cohomology in a degree transfers
finite-dimensionality of homology in that degree from its source to its target. This is the
finiteness companion of `TauCeti.bettiNumber_eq_of_isIso`. -/
theorem _root_.TauCeti.finite_singularHomology_of_isIso {Y Z : Type w} [TopologicalSpace Y]
    [TopologicalSpace Z] (f : C(Y, Z)) (n : ℕ)
    (hf : IsIso (TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
      (M := ModuleCat.of k k) (TopCat.ofHom f) n))
    (hY : Module.Finite k (((singularHomologyFunctor (ModuleCat.{w} k) n).obj
      (ModuleCat.of k k)).obj (TopCat.of Y))) :
    Module.Finite k (((singularHomologyFunctor (ModuleCat.{w} k) n).obj (ModuleCat.of k k)).obj
      (TopCat.of Z)) := by
  have := (finite_singularCohomology_iff (TopCat.of Y) n).2 hY
  exact (finite_singularCohomology_iff _ n).1 (Module.Finite.equiv
    (asIso (TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
      (M := ModuleCat.of k k) (TopCat.ofHom f) n)).toLinearEquiv.symm)

variable {X} in
/-- **The determinant of `𝟙 - g^*` is that of `𝟙 - g_*`**: over a field, for a continuous
self-map `g : X ⟶ X`, the determinant of `𝟙 - g^*` on `Hⁿ(X; k)` equals the determinant of
`𝟙 - g_*` on `Hₙ(X; k)`, since the universal coefficient theorem identifies `g^*` with the
transpose of `g_*`. In particular one is invertible exactly when the other is. (When `Hₙ(X; k)`
is infinite-dimensional, so is `Hⁿ(X; k)`, and both determinants are `1` by convention.) -/
theorem det_id_sub_singularCohomologyMap (g : X ⟶ X) (n : ℕ) :
    (LinearMap.id - (TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
        (M := ModuleCat.of k k) g n).hom).det =
      (LinearMap.id -
        (((singularHomologyFunctor (ModuleCat.{w} k) n).obj (ModuleCat.of k k)).map
          g).hom).det := by
  by_cases hfin :
      Module.Finite k (((singularHomologyFunctor (ModuleCat.{w} k) n).obj (ModuleCat.of k k)).obj X)
  · -- Under `Hⁿ(X; k) ≃ Dual k Hₙ(X; k)` the endomorphism `𝟙 - g^*` becomes the transpose of
    -- `𝟙 - g_*`.
    refine (LinearMap.det_eq_of_comp_eq (X.singularCohomologyDualEquiv n)
      (LinearMap.ext fun α ↦ ?_)).trans (LinearMap.det_dualMap _)
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearEquiv.coe_toLinearMap,
      singularCohomologyDualEquiv_singularCohomologyMap, Dual.transpose_apply,
      LinearMap.dualMap_apply', LinearMap.comp_sub, LinearMap.comp_id]
  · rw [LinearMap.det_eq_one_of_not_module_finite hfin, LinearMap.det_eq_one_of_not_module_finite]
    exact fun hc ↦ hfin ((X.finite_singularCohomology_iff n).1 hc)

variable {X} in
/-- **`g^*` and `g_*` have the same characteristic polynomial**: over a field, for a continuous
self-map `g : X ⟶ X` with `Hₙ(X; k)` finite-dimensional, the endomorphisms `g^*` of `Hⁿ(X; k)`
and `g_*` of `Hₙ(X; k)` have the same characteristic polynomial, since the universal coefficient
theorem identifies `g^*` with the transpose of `g_*`. -/
theorem charpoly_singularCohomologyMap (g : X ⟶ X) (n : ℕ)
    [Module.Finite k (X.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) n)]
    [Module.Finite k
      (((singularHomologyFunctor (ModuleCat.{w} k) n).obj (ModuleCat.of k k)).obj X)] :
    (TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k) (M := ModuleCat.of k k) g
        n).hom.charpoly =
      (((singularHomologyFunctor (ModuleCat.{w} k) n).obj (ModuleCat.of k k)).map
        g).hom.charpoly := by
  refine ((X.singularCohomologyDualEquiv n).charpoly_conj _).symm.trans
    (Eq.trans ?_ (LinearMap.charpoly_dualMap _))
  congr 1
  refine LinearMap.ext fun φ ↦ ?_
  rw [LinearEquiv.conj_apply_apply, singularCohomologyDualEquiv_singularCohomologyMap,
    LinearEquiv.apply_symm_apply, LinearMap.dualMap_def]

variable {X} in
/-- **Over a field, maps on cohomology and on homology determine each other**: two continuous maps
`f g : X ⟶ Y` induce the same pull-back `Hⁿ(Y; k) ⟶ Hⁿ(X; k)` exactly when they induce the same
push-forward `Hₙ(X; k) ⟶ Hₙ(Y; k)`, since the universal coefficient theorem identifies each
pull-back with the transpose of the corresponding push-forward, and linear forms separate the
vectors of a vector space. -/
theorem singularCohomologyMap_eq_singularCohomologyMap_iff {Y : TopCat.{w}} (f g : X ⟶ Y)
    (n : ℕ) :
    TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k) (M := ModuleCat.of k k) f n =
        TopCat.singularCohomologyMap g n ↔
      ((singularHomologyFunctor (ModuleCat.{w} k) n).obj (ModuleCat.of k k)).map f =
        ((singularHomologyFunctor (ModuleCat.{w} k) n).obj (ModuleCat.of k k)).map g := by
  -- The linear form of `u^* α` evaluated at `x` is that of `α` evaluated at `u_* x`.
  have key (u : X ⟶ Y) (α : Y.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) n)
      (x : ((singularHomologyFunctor (ModuleCat.{w} k) n).obj (ModuleCat.of k k)).obj X) :
      X.singularCohomologyDualEquiv n (TopCat.singularCohomologyMap u n α) x =
        Y.singularCohomologyDualEquiv n α
          ((((singularHomologyFunctor (ModuleCat.{w} k) n).obj (ModuleCat.of k k)).map u).hom
            x) := by
    rw [singularCohomologyDualEquiv_singularCohomologyMap, Dual.transpose_apply,
      LinearMap.comp_apply]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · ext x
    rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff k]
    intro φ
    obtain ⟨α, rfl⟩ := (Y.singularCohomologyDualEquiv n).surjective φ
    rw [map_sub, ← key, ← key, h, sub_self]
  · ext α : 2
    refine (X.singularCohomologyDualEquiv n).injective (LinearMap.ext fun x ↦ ?_)
    rw [key, key, h]

end TopCat

namespace TopPair

variable (P : TopPair.{w})

/-- **The relative universal coefficient theorem over a field**: the relative singular cohomology
of a pair with coefficients in a field `k` is the dual of its relative singular homology,
`Hⁿ(X, A; k) ≃ₗ[k] Module.Dual k (Hₙ(X, A; k))`.  It sends a class to the linear form underlying
its relative Kronecker pairing (`TopPair.singularCohomologyDualEquiv_apply`). -/
def singularCohomologyDualEquiv (n : ℕ) :
    P.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) n ≃ₗ[k]
      Dual k (P.singularHomology (C := ModuleCat.{w} k) (ModuleCat.of k k) n) :=
  P.singularKroneckerLinearEquivOfProjectiveHomology _ _ n

/-- The equivalence `TopPair.singularCohomologyDualEquiv` is the relative Kronecker map. -/
@[simp]
lemma singularCohomologyDualEquiv_apply (n : ℕ)
    (α : P.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) n) :
    P.singularCohomologyDualEquiv n α = (P.singularKronecker k n α).hom :=
  P.singularKroneckerLinearEquivOfProjectiveHomology_apply _ _ n α

/-- The inverse of `TopPair.singularCohomologyDualEquiv` sends a linear form `φ` to the class whose
Kronecker pairing is `φ`. -/
@[simp]
lemma singularKronecker_singularCohomologyDualEquiv_symm (n : ℕ)
    (φ : Dual k (P.singularHomology (C := ModuleCat.{w} k) (ModuleCat.of k k) n)) :
    P.singularKronecker k n ((P.singularCohomologyDualEquiv n).symm φ) = ModuleCat.ofHom φ := by
  rw [singularCohomologyDualEquiv]
  exact P.singularKronecker_singularKroneckerLinearEquivOfProjectiveHomology_symm
    (ModuleCat.of k k) (ModuleCat.of k k) n φ

variable {P} in
/-- **Naturality of the relative universal coefficient isomorphism over a field**: for a map of
pairs `f : P ⟶ P'`, the linear form of the pull-back `f^*α` is the transpose of
`f_* : Hₙ(X, A; k) ⟶ Hₙ(X', A'; k)` applied to the linear form of `α`. -/
lemma singularCohomologyDualEquiv_singularCohomologyMap {P' : TopPair.{w}} (f : P ⟶ P') (n : ℕ)
    (α : P'.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) n) :
    P.singularCohomologyDualEquiv n (TopPair.singularCohomologyMap f n α) =
      Dual.transpose (TopPair.singularHomologyMap f (ModuleCat.of k k) n).hom
        (P'.singularCohomologyDualEquiv n α) := by
  simp [singularKronecker_naturality, Dual.transpose_apply]

/-- Over a field, relative singular cohomology and relative singular homology of a pair have the
same `finrank` in every degree.  When `Hₙ(X, A; k)` is infinite-dimensional both sides have
`finrank` zero; their cardinal dimensions then need not agree. -/
@[simp]
theorem finrank_singularCohomology (n : ℕ) :
    finrank k (P.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) n) =
      finrank k (P.singularHomology (C := ModuleCat.{w} k) (ModuleCat.of k k) n) :=
  (P.singularCohomologyDualEquiv n).finrank_eq.trans Subspace.dual_finrank_eq

/-- Over a field, relative singular cohomology is finite-dimensional in a given degree exactly when
relative singular homology is. -/
theorem finite_singularCohomology_iff (n : ℕ) :
    Module.Finite k (P.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) n) ↔
      Module.Finite k (P.singularHomology (C := ModuleCat.{w} k) (ModuleCat.of k k) n) :=
  (Module.Finite.equiv_iff (P.singularCohomologyDualEquiv n)).trans (finite_dual_iff k)

end TopPair
