/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Genus
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.EulerCharacteristic
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.FunctionField
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.PrincipalParts.RepartitionCohomology
public import TauCeti.FieldTheory.FunctionField.Differential.CanonicalDivisor

/-!
# Serre duality for divisor sheaves on a curve

Let `X` be an integral separated Noetherian curve over a field `k` whose codimension-one local
rings are discrete valuation rings and whose structure morphism satisfies the existence part of
the valuative criterion (a proper curve, for instance), so that its codimension-one points are the
places of the function field `k(X)`. The cohomology of the sheaves `𝒪_X(D)` is then identified
with the function-field objects of Weil's theory of repartitions and differentials, and this file
deduces, when `k` is integrally closed in `k(X)` (`IsIntegrallyClosedIn k X.functionField`),
**Serre duality** in the form

`H¹(X, 𝒪_X(D))^∨ ≃ H⁰(X, 𝒪_X(K - D))`,

for `K` a canonical divisor, that is, a divisor whose class in the function field is the
canonical class of Weil differentials.

The two halves are:

* `H⁰(X, 𝒪_X(D)) = L(D)` (`SchemeWeilDivisor.globalSectionsEquivRiemannRochSpace`): a global
  section of `𝒪_X(D)` is a rational function whose order at every codimension-one point `x` is at
  least `-D(x)`, which is exactly membership in the Riemann–Roch space of the corresponding
  function-field divisor;
* `H¹(X, 𝒪_X(D))^∨ = Ω(D)` (`SchemeWeilDivisor.cohomologyOneDualEquivWeilDifferentialFiltration`):
  first cohomology is the repartition quotient `A_{k(X)} / (A_{k(X)}(D) + k(X))`, and the Weil
  differentials bounded by `D` are by definition the linear forms on the repartitions that vanish
  on `A_{k(X)}(D) + k(X)`.

Combined with the function-field duality `L(W - D) ≃ Ω(D)`, `x ↦ x · ω`, for `W` the divisor of a
nonzero Weil differential `ω`, this is Serre duality. The pairing is explicit: a section `f` of
`𝒪_X(K - D)` pairs with the class of a repartition `a` to `ω(f · a)`.

For `D ≤ E`, the duality is natural: the dual of the map on `H¹` induced by
`𝒪_X(D) ⟶ 𝒪_X(E)` corresponds to the map on `H⁰` induced by
`𝒪_X(K - E) ⟶ 𝒪_X(K - D)`.

Under the same constant-field hypothesis, taking `D = 0` computes the genus:
`dim_k H¹(X, 𝒪_X)` is the genus of the function field, and a canonical divisor has degree
`2g - 2`. Conversely, a divisor of degree `2g - 2` with at least `g` independent global sections
is canonical, and the canonical divisors are those to which Serre duality applies.

## Main declarations

* `SchemeWeilDivisor.cohomologyOneDualEquivCohomologyZero`: **Serre duality**,
  `H¹(X, 𝒪_X(D))^∨ ≃ H⁰(X, 𝒪_X(K - D))`, with the pairing
  `SchemeWeilDivisor.cohomologyOneDualEquivCohomologyZero_symm_apply_repartitionToCohomologyOne`;
* `SchemeWeilDivisor.cohomologyOneDualEquivCohomologyZero_naturality`: compatibility with
  the sheaf-cohomology maps induced by inclusions of divisors;
* `SchemeWeilDivisor.nonempty_cohomologyOneDualEquivCohomologyZero` and
  `SchemeWeilDivisor.finrank_cohomology_one_sheaf_eq_finrank_cohomology_zero_sheaf_sub`:
  `H¹(X, 𝒪_X(D))^∨ ≃ H⁰(X, 𝒪_X(K - D))` and the equality of dimensions, for every canonical
  divisor `K`;
* `SchemeWeilDivisor.finrank_cohomology_zero_sheaf_zero_eq_one` and
  `SchemeWeilDivisor.finrank_cohomology_zero_trivial_eq_one_of_isIntegrallyClosedIn`:
  `H⁰(X, 𝒪_X)` is one-dimensional;
* `SchemeWeilDivisor.finrank_cohomology_one_sheaf_eq_one_of_divisorClass_eq_canonicalClass`:
  `H¹(X, 𝒪_X(K))` is one-dimensional for every canonical divisor `K`;
* `SchemeWeilDivisor.genus_eq_genus_functionField`: the genus `dim_k H¹(X, 𝒪_X)` of `X` is the
  genus of its function field;
* `SchemeWeilDivisor.divisorClass_equivFunctionFieldDivisor_eq_canonicalClass_iff`: a divisor is
  canonical exactly when it has degree `2g - 2` and at least `g` independent global sections;
* `SchemeWeilDivisor.relativeDegree_eq_two_mul_genus_sub_two`: a canonical divisor has degree
  `2g - 2`.

## References

* J.-P. Serre, *Algebraic Groups and Class Fields*, Chapter II (repartitions and the duality
  theorem).
* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Section I.5, in particular Theorem 1.5.14, and Proposition 1.6.2.
* R. Hartshorne, *Algebraic Geometry*, Chapter III, Corollary 7.7, and Chapter IV, Section 1.
-/

public section

open CategoryTheory AlgebraicGeometry Order
open Module (finrank)

namespace TauCeti

namespace AlgebraicGeometry

universe u

noncomputable section

namespace SchemeWeilDivisor

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsIntegral X]
  [∀ x : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (x : X))]
  [X.IsSeparated]
  (hex : ValuativeCriterion.Existence (X ↘ Spec (.of k)))
  (hdim : ∀ x : X, coheight x ≤ 1)

/-! ### Serre duality -/

section Duality

variable [IsNoetherian X] (hF : IsFunctionField k X.functionField)

variable (hk : IsIntegrallyClosedIn k X.functionField)
  {ω : Module.Dual k (repartitionSpace k X.functionField)} {K : SchemeWeilDivisor X}
  (hK : IsGreatest {E : Divisor k X.functionField | ω ∈ weilDifferentialFiltration E}
    (equivFunctionFieldDivisor hex hdim K))

/-- **Serre duality for divisor sheaves on a curve with `k` integrally closed in `k(X)`.**
Let `ω` be a nonzero Weil differential of the function field and `K` the divisor on `X`
corresponding to its divisor `(ω)`. For every Weil divisor `D`, the dual of `H¹(X, 𝒪_X(D))` is
`H⁰(X, 𝒪_X(K - D))`; a section `f` pairs with the
class of a repartition `a` to `ω(f · a)`
(`SchemeWeilDivisor.cohomologyOneDualEquivCohomologyZero_symm_apply_repartitionToCohomologyOne`).
-/
def cohomologyOneDualEquivCohomologyZero (D : SchemeWeilDivisor X) :
    Module.Dual k (Scheme.Modules.Cohomology (sheaf D) 1) ≃ₗ[k]
      Scheme.Modules.Cohomology (sheaf (K - D)) 0 :=
  (cohomologyOneDualEquivWeilDifferentialFiltration hex hdim hF D).trans <|
    (riemannRochSpaceEquivWeilDifferentialFiltration hF hk hK _).symm.trans <|
      (LinearEquiv.ofEq _ _ (by rw [map_sub])).trans <|
        (globalSectionsEquivRiemannRochSpace hex hdim (K - D)).symm.trans
          (Scheme.Modules.cohomologyZeroBaseLinearEquiv k X (sheaf (K - D))).symm

/-- **The Serre duality pairing.** Under `SchemeWeilDivisor.cohomologyOneDualEquivCohomologyZero`,
a section `s` of `𝒪_X(K - D)`, with underlying rational function `f`, is the linear form on
`H¹(X, 𝒪_X(D))` sending the class of a repartition `a` to `ω(f · a)`.

Not `@[simp]`: `SchemeWeilDivisor.repartitionToCohomologyOne_apply` already rewrites the class of a
repartition on the left-hand side, so this rule would not be in simp-normal form. -/
lemma cohomologyOneDualEquivCohomologyZero_symm_apply_repartitionToCohomologyOne
    (D : SchemeWeilDivisor X) (s : Scheme.Modules.Cohomology (sheaf (K - D)) 0)
    (a : repartitionSpace k X.functionField) :
    (cohomologyOneDualEquivCohomologyZero hex hdim hF hk hK D).symm s
        (repartitionToCohomologyOne hex hdim D a) =
      ω (repartitionMul hF (Scheme.rationalFunctionsEquiv ⊤
        ((sheafι (K - D)).app ⊤ (Scheme.Modules.cohomologyZeroEquiv _ s))) a) := by
  rw [← cohomologyOneDualEquivWeilDifferentialFiltration_apply_apply hex hdim hF]
  simp [cohomologyOneDualEquivCohomologyZero, repartitionDualMul_apply_apply]

/-- The Serre pairing is natural under `D ≤ E`: the cohomology map induced by
`𝒪(D) ⟶ 𝒪(E)` is adjoint to that induced by `𝒪(K - E) ⟶ 𝒪(K - D)`. -/
theorem cohomologyOneDualEquivCohomologyZero_symm_naturality
    {D E : SchemeWeilDivisor X} (h : D ≤ E)
    (s : Scheme.Modules.Cohomology (sheaf (K - E)) 0)
    (x : Scheme.Modules.Cohomology (sheaf D) 1) :
    (cohomologyOneDualEquivCohomologyZero hex hdim hF hk hK D).symm
        (Scheme.Modules.cohomologyMapBaseLinear k X (sheafHomOfLE (sub_le_sub_left h K)) 0 s) x =
      (cohomologyOneDualEquivCohomologyZero hex hdim hF hk hK E).symm s
        (Scheme.Modules.cohomologyMapBaseLinear k X (sheafHomOfLE h) 1 x) := by
  obtain ⟨a, rfl⟩ := repartitionToCohomologyOne_surjective hex hdim D x
  rw [repartitionToCohomologyOne_naturality,
    cohomologyOneDualEquivCohomologyZero_symm_apply_repartitionToCohomologyOne,
    cohomologyOneDualEquivCohomologyZero_symm_apply_repartitionToCohomologyOne]
  congr 3
  rw [← Scheme.Modules.cohomologyZeroBaseLinearEquiv_apply k X,
    Scheme.Modules.cohomologyZeroBaseLinearEquiv_naturality]
  apply congrArg (Scheme.rationalFunctionsEquiv ⊤)
  rw [Scheme.Modules.cohomologyZeroBaseLinearEquiv_apply]
  simpa only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply] using
    ConcreteCategory.congr_hom
      (congrArg (fun f ↦ Scheme.Modules.Hom.app f ⊤)
        (sheafHomOfLE_ι (sub_le_sub_left h K)))
      (Scheme.Modules.cohomologyZeroEquiv _ s)

/-- Serre duality intertwines the dual of the map on `H¹` induced by `D ≤ E` with the
opposite map on `H⁰` induced by `K - E ≤ K - D`. -/
theorem cohomologyOneDualEquivCohomologyZero_naturality
    {D E : SchemeWeilDivisor X} (h : D ≤ E)
    (φ : Module.Dual k (Scheme.Modules.Cohomology (sheaf E) 1)) :
    cohomologyOneDualEquivCohomologyZero hex hdim hF hk hK D
        ((Scheme.Modules.cohomologyMapBaseLinear k X (sheafHomOfLE h) 1).dualMap φ) =
      Scheme.Modules.cohomologyMapBaseLinear k X (sheafHomOfLE (sub_le_sub_left h K)) 0
        (cohomologyOneDualEquivCohomologyZero hex hdim hF hk hK E φ) := by
  apply (cohomologyOneDualEquivCohomologyZero hex hdim hF hk hK D).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  ext x
  rw [cohomologyOneDualEquivCohomologyZero_symm_naturality, LinearEquiv.symm_apply_apply]
  rfl

end Duality

/-! ### Dimensions, the genus and the canonical degree -/

section Dimension

variable [IsNoetherian X] (hF : IsFunctionField k X.functionField)
  (hk : IsIntegrallyClosedIn k X.functionField)

/-- **Serre duality for every canonical divisor.** Assume `k` is integrally closed in `k(X)`. For
every canonical divisor `K` on the curve `X` (a divisor whose function-field divisor represents
the canonical class) and every Weil divisor `D`, the dual of `H¹(X, 𝒪_X(D))` is isomorphic to
`H⁰(X, 𝒪_X(K - D))`. The isomorphism `SchemeWeilDivisor.cohomologyOneDualEquivCohomologyZero`
depends on a Weil differential with divisor `K`, which exists but is not singled out by `K`. -/
theorem nonempty_cohomologyOneDualEquivCohomologyZero {K : SchemeWeilDivisor X}
    (hK : (Place.orderSystem hF).divisorClass (equivFunctionFieldDivisor hex hdim K) =
      canonicalClass hF hk)
    (D : SchemeWeilDivisor X) :
    Nonempty (Module.Dual k (Scheme.Modules.Cohomology (sheaf D) 1) ≃ₗ[k]
      Scheme.Modules.Cohomology (sheaf (K - D)) 0) := by
  obtain ⟨ω, -, -, hW⟩ := exists_isGreatest_of_divisorClass_eq_canonicalClass hF hk hK
  exact ⟨cohomologyOneDualEquivCohomologyZero hex hdim hF hk hW D⟩

/-- **Serre duality, in dimensions.** Assume `k` is integrally closed in `k(X)`. For every
canonical divisor `K` on the curve `X` (a divisor whose function-field divisor represents the
canonical class) and every Weil divisor `D`,
`dim_k H¹(X, 𝒪_X(D)) = dim_k H⁰(X, 𝒪_X(K - D))`. -/
theorem finrank_cohomology_one_sheaf_eq_finrank_cohomology_zero_sheaf_sub
    {K : SchemeWeilDivisor X}
    (hK : (Place.orderSystem hF).divisorClass (equivFunctionFieldDivisor hex hdim K) =
      canonicalClass hF hk)
    (D : SchemeWeilDivisor X) :
    finrank k (Scheme.Modules.Cohomology (sheaf D) 1) =
      finrank k (Scheme.Modules.Cohomology (sheaf (K - D)) 0) := by
  have := finiteDimensional_cohomology_one_sheaf_of_isFunctionField hex hdim hF D
  rw [← Subspace.dual_finrank_eq]
  exact (nonempty_cohomologyOneDualEquivCohomologyZero hex hdim hF hk hK D).some.finrank_eq

include hex hdim hF hk in
/-- When `k` is integrally closed in `k(X)`, the first cohomology of `𝒪_X(0)` has dimension the
genus of the function field: its dual is the space of regular Weil differentials. -/
theorem finrank_cohomology_one_sheaf_zero_eq_genus :
    finrank k (Scheme.Modules.Cohomology (sheaf (0 : SchemeWeilDivisor X)) 1) =
      genus k X.functionField := by
  have := finiteDimensional_cohomology_one_sheaf_of_isFunctionField hex hdim hF 0
  rw [← Subspace.dual_finrank_eq,
    (cohomologyOneDualEquivWeilDifferentialFiltration hex hdim hF 0).finrank_eq, map_zero,
    finrank_weilDifferentialFiltration_zero hF hk]

include hex hdim hF hk in
/-- When `k` is integrally closed in `k(X)`, the global sections of `𝒪_X(0)` are the constants:
`H⁰(X, 𝒪_X(0))` is one-dimensional. No rational point is needed. -/
theorem finrank_cohomology_zero_sheaf_zero_eq_one :
    finrank k (Scheme.Modules.Cohomology (sheaf (0 : SchemeWeilDivisor X)) 0) = 1 := by
  rw [finrank_cohomology_zero_sheaf_eq_dim hex hdim, map_zero,
    Divisor.dim_zero_of_isIntegrallyClosedIn hF hk]

/-- **A canonical divisor has one-dimensional `H¹`.** Assume `k` is integrally closed in `k(X)`.
For every canonical divisor `K` on `X`, `dim_k H¹(X, 𝒪_X(K)) = 1`: by Serre duality it is the
dimension of `H⁰(X, 𝒪_X(K - K)) = H⁰(X, 𝒪_X)`, the constants. -/
theorem finrank_cohomology_one_sheaf_eq_one_of_divisorClass_eq_canonicalClass
    {K : SchemeWeilDivisor X}
    (hK : (Place.orderSystem hF).divisorClass (equivFunctionFieldDivisor hex hdim K) =
      canonicalClass hF hk) :
    finrank k (Scheme.Modules.Cohomology (sheaf K) 1) = 1 := by
  rw [finrank_cohomology_one_sheaf_eq_finrank_cohomology_zero_sheaf_sub hex hdim hF hk hK,
    sub_self]
  exact finrank_cohomology_zero_sheaf_zero_eq_one hex hdim hF hk

include hex hdim hF hk in
/-- **Only constant global functions.** When `k` is integrally closed in `k(X)`,
`H⁰(X, 𝒪_X)` is one-dimensional over `k`. Unlike
`TauCeti.AlgebraicGeometry.finrank_cohomology_zero_trivial_eq_one`, no
rational point is needed. -/
theorem finrank_cohomology_zero_trivial_eq_one_of_isIntegrallyClosedIn :
    finrank k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 0) = 1 := by
  rw [← Scheme.Modules.finrank_cohomology_congr k (sheafZeroIsoTrivial hdim) 0]
  exact finrank_cohomology_zero_sheaf_zero_eq_one hex hdim hF hk

include hex hdim hF hk in
/-- **The genus of a curve is the genus of its function field when `k` is integrally closed in
`k(X)`.** The genus `dim_k H¹(X, 𝒪_X)` of `X` agrees with the genus of `k(X)` defined through
Riemann's theorem. -/
theorem genus_eq_genus_functionField :
    haveI := (Scheme.Modules.finiteDimensional_cohomology_congr k (sheafZeroIsoTrivial hdim) 1).mp
      (finiteDimensional_cohomology_one_sheaf_of_isFunctionField hex hdim hF 0)
    X.genus k = genus k X.functionField := by
  rw [Scheme.genus_def, ← Scheme.Modules.finrank_cohomology_congr k (sheafZeroIsoTrivial hdim) 1]
  exact finrank_cohomology_one_sheaf_zero_eq_genus hex hdim hF hk

/-- **The characterization of canonical divisors on a curve** (Stichtenoth, Proposition 1.6.2).
Assume `k` is integrally closed in `k(X)`. A Weil divisor `K` on `X` is canonical, that is, its
function-field divisor represents the canonical class, exactly when `deg K = 2g - 2` and
`dim_k H⁰(X, 𝒪_X(K)) ≥ g`, where `g = dim_k H¹(X, 𝒪_X)` is the genus of `X`. -/
theorem divisorClass_equivFunctionFieldDivisor_eq_canonicalClass_iff (K : SchemeWeilDivisor X) :
    haveI := (Scheme.Modules.finiteDimensional_cohomology_congr k (sheafZeroIsoTrivial hdim) 1).mp
      (finiteDimensional_cohomology_one_sheaf_of_isFunctionField hex hdim hF 0)
    (Place.orderSystem hF).divisorClass (equivFunctionFieldDivisor hex hdim K) =
        canonicalClass hF hk ↔
      relativeDegree (X ↘ Spec (.of k)) K = 2 * X.genus k - 2 ∧
        X.genus k ≤ finrank k (Scheme.Modules.Cohomology (sheaf K) 0) := by
  rw [genus_eq_genus_functionField hex hdim hF hk, ← degree_equivFunctionFieldDivisor hex hdim,
    finrank_cohomology_zero_sheaf_eq_dim hex hdim]
  exact divisorClass_eq_canonicalClass_iff hF hk _

/-- **A canonical divisor has degree `2g - 2` when `k` is integrally closed in `k(X)`.** Every
divisor `K` on `X` whose function-field divisor represents the canonical class has degree
`2g - 2`, where `g = dim_k H¹(X, 𝒪_X)` is the genus of `X`. -/
theorem relativeDegree_eq_two_mul_genus_sub_two {K : SchemeWeilDivisor X}
    (hK : (Place.orderSystem hF).divisorClass (equivFunctionFieldDivisor hex hdim K) =
      canonicalClass hF hk) :
    haveI := (Scheme.Modules.finiteDimensional_cohomology_congr k (sheafZeroIsoTrivial hdim) 1).mp
      (finiteDimensional_cohomology_one_sheaf_of_isFunctionField hex hdim hF 0)
    relativeDegree (X ↘ Spec (.of k)) K = 2 * X.genus k - 2 :=
  ((divisorClass_equivFunctionFieldDivisor_eq_canonicalClass_iff hex hdim hF hk K).mp hK).1

end Dimension

end SchemeWeilDivisor

end

end AlgebraicGeometry

end TauCeti
