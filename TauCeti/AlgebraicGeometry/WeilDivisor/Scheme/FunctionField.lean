/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Module.Base
public import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra
public import TauCeti.AlgebraicGeometry.Scheme.Place.Proper
public import TauCeti.AlgebraicGeometry.WeilDivisor.Principal.Congr
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Degree.Basic
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Place
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Principal
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Sheaf
public import TauCeti.FieldTheory.FunctionField.Divisor.Equiv
public import TauCeti.FieldTheory.FunctionField.Divisor.Principal
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.Basic

/-!
# Divisors on a scheme of dimension at most one and divisors of its function field

Let `X` be a separated integral scheme over a field `k`, of dimension at most one. If every
codimension-one local ring is a discrete valuation ring and the structure morphism satisfies the
existence part of the valuative criterion, codimension-one points of `X` are equivalent to
normalized places of `k(X)`. Reindexing finite formal sums along this equivalence identifies
scheme-theoretic Weil divisors with divisors of the function field.

This file records the characteristic properties of that identification. It preserves point
divisors, coefficientwise order and effectivity, the residue-degree-weighted degree, and principal
divisors. Consequently it also preserves linear equivalence, and identifies the divisor class
group of `X` with that of `k(X)`. These comparisons allow the scheme-theoretic divisor and
principal-parts constructions to use the function-field divisor API.

On global sections, a section of the divisor sheaf `𝒪_X(D)` is a rational function whose order
at every codimension-one point `x` is at least `-D(x)`, which is exactly membership in the
Riemann–Roch space `L(D)` of the corresponding function-field divisor. Hence
`H⁰(X, 𝒪_X(D)) = L(D)`.

## Main declarations

* `SchemeWeilDivisor.equivFunctionFieldDivisor`: the additive equivalence between divisors on
  `X` and divisors of `k(X)`;
* `SchemeWeilDivisor.degree_equivFunctionFieldDivisor`: compatibility with divisor degree;
* `SchemeWeilDivisor.equivFunctionFieldDivisor_principalDivisor`: compatibility with principal
  divisors;
* `SchemeWeilDivisor.linearlyEquivalent_equivFunctionFieldDivisor_iff`: compatibility with
  linear equivalence;
* `SchemeWeilDivisor.classGroupEquivFunctionField`: the induced isomorphism `Cl(X) ≃+ Cl(k(X))` of
  divisor class groups;
* `SchemeWeilDivisor.equivDivisorOfAlgEquiv`: the same identification with the divisors of a
  function field `F` isomorphic to `k(X)`, with its compatibilities with coefficients, degrees,
  principal divisors and linear equivalence;
* `SchemeWeilDivisor.globalSectionsEquivRiemannRochSpace`: `Γ(X, 𝒪_X(D)) ≃ L(D)`;
* `SchemeWeilDivisor.finrank_cohomology_zero_sheaf_eq_dim`: `dim_k H⁰(X, 𝒪_X(D)) = ℓ(D)`.

## References

* R. Hartshorne, *Algebraic Geometry*, Chapter I, Section 6, and Chapter II, Section 6.
* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Section I.4.
-/

public section

open Order _root_.AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

universe u

noncomputable section

namespace SchemeWeilDivisor

variable {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X] [X.Over (Spec (.of k))]
  [∀ x : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (x : X))]
  [X.IsSeparated]

/-- Reindex scheme-theoretic Weil divisors along the equivalence between codimension-one points
and normalized places of the function field. -/
def equivFunctionFieldDivisor
    (hex : ValuativeCriterion.Existence (X ↘ Spec (.of k)))
    (hdim : ∀ x : X, coheight x ≤ 1) :
    SchemeWeilDivisor X ≃+ Divisor k X.functionField :=
  Finsupp.domCongr (CodimensionOnePoint.equivPlace hex hdim)

/-- `equivFunctionFieldDivisor` is reindexing along `CodimensionOnePoint.equivPlace`. -/
theorem equivFunctionFieldDivisor_eq_domCongr
    (hex : ValuativeCriterion.Existence (X ↘ Spec (.of k)))
    (hdim : ∀ x : X, coheight x ≤ 1) :
    equivFunctionFieldDivisor hex hdim =
      Finsupp.domCongr (CodimensionOnePoint.equivPlace hex hdim) := by
  rw [equivFunctionFieldDivisor]

/-- The coefficient after reindexing is the coefficient at the corresponding codimension-one
point. -/
@[simp]
theorem coeff_equivFunctionFieldDivisor
    (hex : ValuativeCriterion.Existence (X ↘ Spec (.of k)))
    (hdim : ∀ x : X, coheight x ≤ 1) (D : SchemeWeilDivisor X)
    (P : Place k X.functionField) :
    WeilDivisor.coeff (equivFunctionFieldDivisor hex hdim D) P =
      WeilDivisor.coeff D ((CodimensionOnePoint.equivPlace hex hdim).symm P) := by
  rw [equivFunctionFieldDivisor_eq_domCongr, WeilDivisor.coeff_domCongr]

/-- The coefficient at the place attached to `x` is the coefficient at `x`. -/
-- Not `@[simp]`: `coeff_equivFunctionFieldDivisor` first simplifies the left-hand side, so the
-- `simpNF` linter rejects this specialized rule.
theorem coeff_equivFunctionFieldDivisor_toPlace
    (hex : ValuativeCriterion.Existence (X ↘ Spec (.of k)))
    (hdim : ∀ x : X, coheight x ≤ 1) (D : SchemeWeilDivisor X)
    (x : CodimensionOnePoint X) :
    WeilDivisor.coeff (equivFunctionFieldDivisor hex hdim D)
        (X.toPlace (k := k) (x : X)) = WeilDivisor.coeff D x := by
  have hx : CodimensionOnePoint.equivPlace (k := k) hex hdim x =
      X.toPlace (k := k) (x : X) :=
    CodimensionOnePoint.equivPlace_apply (k := k) hex hdim x
  rw [coeff_equivFunctionFieldDivisor, ← hx,
    (CodimensionOnePoint.equivPlace hex hdim).symm_apply_apply]

/-- Pulling a function-field divisor back to the curve preserves the coefficient at each
codimension-one point. -/
@[simp]
theorem coeff_equivFunctionFieldDivisor_symm
    (hex : ValuativeCriterion.Existence (X ↘ Spec (.of k)))
    (hdim : ∀ x : X, coheight x ≤ 1) (D : Divisor k X.functionField)
    (x : CodimensionOnePoint X) :
    WeilDivisor.coeff ((equivFunctionFieldDivisor hex hdim).symm D) x =
      WeilDivisor.coeff D (X.toPlace (k := k) (x : X)) := by
  rw [equivFunctionFieldDivisor_eq_domCongr, Finsupp.domCongr_symm, WeilDivisor.coeff_domCongr,
    Equiv.symm_symm, CodimensionOnePoint.equivPlace_apply]

/-- Reindexing sends the prime divisor at a codimension-one point to the divisor of its place. -/
@[simp]
theorem equivFunctionFieldDivisor_ofPoint
    (hex : ValuativeCriterion.Existence (X ↘ Spec (.of k)))
    (hdim : ∀ x : X, coheight x ≤ 1) (x : CodimensionOnePoint X) :
    equivFunctionFieldDivisor hex hdim (WeilDivisor.ofPoint x) =
      WeilDivisor.ofPoint (X.toPlace (k := k) (x : X)) := by
  rw [equivFunctionFieldDivisor, Finsupp.domCongr_apply,
    Finsupp.equivMapDomain_eq_mapDomain, ← WeilDivisor.pushforward_apply,
    WeilDivisor.pushforward_ofPoint, CodimensionOnePoint.equivPlace_apply]

/-- Pulling back a prime function-field divisor gives the prime divisor at the corresponding
codimension-one point. -/
@[simp]
theorem equivFunctionFieldDivisor_symm_ofPoint
    (hex : ValuativeCriterion.Existence (X ↘ Spec (.of k)))
    (hdim : ∀ x : X, coheight x ≤ 1) (P : Place k X.functionField) :
    (equivFunctionFieldDivisor hex hdim).symm (WeilDivisor.ofPoint P) =
      WeilDivisor.ofPoint ((CodimensionOnePoint.equivPlace hex hdim).symm P) := by
  have hP : X.toPlace (k := k)
      ((CodimensionOnePoint.equivPlace hex hdim).symm P : X) = P := by
    rw [← CodimensionOnePoint.equivPlace_apply (k := k) hex hdim,
      (CodimensionOnePoint.equivPlace hex hdim).apply_symm_apply]
  apply (equivFunctionFieldDivisor hex hdim).injective
  rw [(equivFunctionFieldDivisor hex hdim).apply_symm_apply,
    equivFunctionFieldDivisor_ofPoint, hP]

/-- The divisor equivalence is the formal pushforward along the point-to-place map. -/
theorem equivFunctionFieldDivisor_apply
    (hex : ValuativeCriterion.Existence (X ↘ Spec (.of k)))
    (hdim : ∀ x : X, coheight x ≤ 1) (D : SchemeWeilDivisor X) :
    equivFunctionFieldDivisor hex hdim D =
      WeilDivisor.pushforward (fun x : CodimensionOnePoint X ↦
        X.toPlace (k := k) (x : X)) D := by
  rw [equivFunctionFieldDivisor, Finsupp.domCongr_apply,
    Finsupp.equivMapDomain_eq_mapDomain, WeilDivisor.pushforward_apply]
  congr 2
  funext x
  exact CodimensionOnePoint.equivPlace_apply hex hdim x

/-- Reindexing along the point-to-place equivalence preserves coefficientwise inequalities. -/
@[simp]
theorem equivFunctionFieldDivisor_le_iff
    (hex : ValuativeCriterion.Existence (X ↘ Spec (.of k)))
    (hdim : ∀ x : X, coheight x ≤ 1) {D E : SchemeWeilDivisor X} :
    equivFunctionFieldDivisor hex hdim D ≤ equivFunctionFieldDivisor hex hdim E ↔ D ≤ E := by
  rw [equivFunctionFieldDivisor_eq_domCongr, WeilDivisor.domCongr_le_iff]

/-- Pulling back along the point-to-place equivalence preserves coefficientwise inequalities. -/
@[simp]
theorem equivFunctionFieldDivisor_symm_le_iff
    (hex : ValuativeCriterion.Existence (X ↘ Spec (.of k)))
    (hdim : ∀ x : X, coheight x ≤ 1) {D E : Divisor k X.functionField} :
    (equivFunctionFieldDivisor hex hdim).symm D ≤
        (equivFunctionFieldDivisor hex hdim).symm E ↔ D ≤ E := by
  rw [← equivFunctionFieldDivisor_le_iff (hex := hex) (hdim := hdim),
    (equivFunctionFieldDivisor hex hdim).apply_symm_apply,
    (equivFunctionFieldDivisor hex hdim).apply_symm_apply]

/-- Reindexing along the point-to-place equivalence preserves effectivity. -/
@[simp]
theorem equivFunctionFieldDivisor_nonneg_iff
    (hex : ValuativeCriterion.Existence (X ↘ Spec (.of k)))
    (hdim : ∀ x : X, coheight x ≤ 1) {D : SchemeWeilDivisor X} :
    0 ≤ equivFunctionFieldDivisor hex hdim D ↔ 0 ≤ D := by
  rw [← map_zero (equivFunctionFieldDivisor hex hdim), equivFunctionFieldDivisor_le_iff]

/-- Pulling a function-field divisor back to the curve preserves effectivity. -/
@[simp]
theorem equivFunctionFieldDivisor_symm_nonneg_iff
    (hex : ValuativeCriterion.Existence (X ↘ Spec (.of k)))
    (hdim : ∀ x : X, coheight x ≤ 1) {D : Divisor k X.functionField} :
    0 ≤ (equivFunctionFieldDivisor hex hdim).symm D ↔ 0 ≤ D := by
  rw [← equivFunctionFieldDivisor_nonneg_iff (hex := hex) (hdim := hdim)
    (D := (equivFunctionFieldDivisor hex hdim).symm D),
    (equivFunctionFieldDivisor hex hdim).apply_symm_apply]

/-- The function-field degree of a reindexed divisor is its scheme-theoretic relative degree. -/
@[simp]
theorem degree_equivFunctionFieldDivisor
    (hex : ValuativeCriterion.Existence (X ↘ Spec (.of k)))
    (hdim : ∀ x : X, coheight x ≤ 1) (D : SchemeWeilDivisor X) :
    Divisor.degree (equivFunctionFieldDivisor hex hdim D) =
      relativeDegree (X ↘ Spec (.of k)) D := by
  rw [equivFunctionFieldDivisor_apply, Divisor.degree_eq_weightedDegree,
    WeilDivisor.weightedDegree_pushforward, WeilDivisor.weightedDegree_apply,
    relativeDegree_apply]
  apply Finsupp.sum_congr
  intro x _
  congr 1
  exact congrArg (fun n : ℕ ↦ (n : ℤ))
    (X.toPlace_degree_eq_residueDegree (k := k) (x : X))

/-- The scheme-theoretic degree of a pulled-back function-field divisor is its function-field
degree. -/
@[simp]
theorem relativeDegree_equivFunctionFieldDivisor_symm
    (hex : ValuativeCriterion.Existence (X ↘ Spec (.of k)))
    (hdim : ∀ x : X, coheight x ≤ 1) (D : Divisor k X.functionField) :
    relativeDegree (X ↘ Spec (.of k)) ((equivFunctionFieldDivisor hex hdim).symm D) =
      Divisor.degree D := by
  rw [← degree_equivFunctionFieldDivisor (hex := hex) (hdim := hdim),
    (equivFunctionFieldDivisor hex hdim).apply_symm_apply]

/-! ### Global sections and Riemann–Roch spaces -/

section GlobalSections

variable [IsLocallyNoetherian X] (hex : ValuativeCriterion.Existence (X ↘ Spec (.of k)))
  (hdim : ∀ x : X, coheight x ≤ 1)

/-- A rational function is a global section of `𝒪_X(D)` exactly when it lies in the Riemann–Roch
space of the corresponding function-field divisor.

Not `@[simp]`: the simp lemma `SchemeWeilDivisor.mem_sections` already rewrites the left-hand
side, and `k`, `hex` and `hdim` do not occur in it, so simp could not instantiate them. -/
theorem rationalFunctionsEquiv_symm_mem_sections_top_iff (D : SchemeWeilDivisor X)
    (f : X.functionField) :
    (Scheme.rationalFunctionsEquiv ⊤).symm f ∈ sections D ⊤ ↔
      f ∈ riemannRochSpace (equivFunctionFieldDivisor hex hdim D) := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp only [map_zero, Submodule.zero_mem]
  rw [mem_sections_iff, LinearEquiv.apply_symm_apply, mem_riemannRochSpace_iff_neg_le_ord hf,
    ← (CodimensionOnePoint.equivPlace (k := k) hex hdim).forall_congr_right]
  simp only [hf, false_or, TopologicalSpace.Opens.mem_top, forall_const,
    CodimensionOnePoint.equivPlace_apply, coeff_equivFunctionFieldDivisor_toPlace,
    CodimensionOnePoint.toPlace_ord]

/-- **Global sections of `𝒪_X(D)` form the Riemann–Roch space `L(D)`.** A global section of the
sheaf of a Weil divisor `D` is a rational function `f` with `ord_x f ≥ -D(x)` at every
codimension-one point `x`, and the map to the function field identifies these with the
Riemann–Roch space of the function-field divisor corresponding to `D`. -/
def globalSectionsEquivRiemannRochSpace (D : SchemeWeilDivisor X) :
    Γ(sheaf D, ⊤) ≃ₗ[k] riemannRochSpace (equivFunctionFieldDivisor hex hdim D) :=
  let ι : Γ(sheaf D, ⊤) →ₗ[k] X.functionField :=
    (Scheme.globalRationalFunctionsEquivFunctionField (k := k) (X := X)).toLinearMap ∘ₗ
      { toFun := (sheafι D).app ⊤
        map_add' := map_add _
        map_smul' c s := by
          rw [Scheme.Modules.base_smul_globalSections, Scheme.Modules.Hom.app_smul,
            Scheme.Modules.base_smul_globalSections, RingHom.id_apply] }
  have hι : Function.Injective ι :=
    (Scheme.globalRationalFunctionsEquivFunctionField (k := k) (X := X)).injective.comp
      (sheafι_app_injective D ⊤)
  have hrange : LinearMap.range ι = riemannRochSpace (equivFunctionFieldDivisor hex hdim D) := by
    ext f
    rw [LinearMap.mem_range, ← rationalFunctionsEquiv_symm_mem_sections_top_iff hex hdim,
      ← SetLike.mem_coe, ← range_sheafι_app D ⊤, Set.mem_range]
    refine exists_congr fun s ↦ ?_
    simp only [ι, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk,
      LinearEquiv.coe_toLinearMap, Scheme.globalRationalFunctionsEquivFunctionField_apply,
      LinearEquiv.eq_symm_apply]
  (LinearEquiv.ofInjective ι hι).trans (LinearEquiv.ofEq _ _ hrange)

/-- The Riemann–Roch space element attached to a global section of `𝒪_X(D)` is its underlying
rational function. -/
@[simp]
lemma coe_globalSectionsEquivRiemannRochSpace_apply (D : SchemeWeilDivisor X)
    (s : Γ(sheaf D, ⊤)) :
    (globalSectionsEquivRiemannRochSpace hex hdim D s : X.functionField) =
      Scheme.rationalFunctionsEquiv ⊤ ((sheafι D).app ⊤ s) := by
  simp [globalSectionsEquivRiemannRochSpace]

/-- **`dim_k H⁰(X, 𝒪_X(D)) = ℓ(D)`**: the dimension of the zeroth cohomology of `𝒪_X(D)` is the
dimension of the Riemann–Roch space of the corresponding function-field divisor. -/
theorem finrank_cohomology_zero_sheaf_eq_dim (D : SchemeWeilDivisor X) :
    Module.finrank k (Scheme.Modules.Cohomology (sheaf D) 0) =
      Divisor.dim (equivFunctionFieldDivisor hex hdim D) := by
  rw [Divisor.dim_def]
  exact ((Scheme.Modules.cohomologyZeroBaseLinearEquiv k X (sheaf D)).trans
    (globalSectionsEquivRiemannRochSpace hex hdim D)).finrank_eq

end GlobalSections

/-! ### Transport to an isomorphic function field -/

section AlgEquiv

variable {F : Type*} [Field F] [Algebra k F]

/-- Reindex scheme-theoretic Weil divisors on `X` along the places of a function field `F`
identified with `k(X)` by `e : k(X) ≃ₐ[k] F`: the divisor equivalence
`equivFunctionFieldDivisor`, followed by transport of divisors along `e`. -/
def equivDivisorOfAlgEquiv
    (hex : ValuativeCriterion.Existence (X ↘ Spec (.of k)))
    (hdim : ∀ x : X, coheight x ≤ 1) (e : X.functionField ≃ₐ[k] F) :
    SchemeWeilDivisor X ≃+ Divisor k F :=
  (equivFunctionFieldDivisor hex hdim).trans (Finsupp.domCongr (Place.mapEquiv e))

/-- `equivDivisorOfAlgEquiv` is `equivFunctionFieldDivisor` followed by transport along `e`. -/
theorem equivDivisorOfAlgEquiv_eq_trans
    (hex : ValuativeCriterion.Existence (X ↘ Spec (.of k)))
    (hdim : ∀ x : X, coheight x ≤ 1) (e : X.functionField ≃ₐ[k] F) :
    equivDivisorOfAlgEquiv hex hdim e =
      (equivFunctionFieldDivisor hex hdim).trans (Finsupp.domCongr (Place.mapEquiv e)) := by
  rw [equivDivisorOfAlgEquiv]

/-- `equivDivisorOfAlgEquiv` is reindexing along codimension-one points, places of `k(X)`, and
places of `F`. -/
theorem equivDivisorOfAlgEquiv_eq_domCongr
    (hex : ValuativeCriterion.Existence (X ↘ Spec (.of k)))
    (hdim : ∀ x : X, coheight x ≤ 1) (e : X.functionField ≃ₐ[k] F) :
    equivDivisorOfAlgEquiv hex hdim e =
      Finsupp.domCongr ((CodimensionOnePoint.equivPlace hex hdim).trans (Place.mapEquiv e)) := by
  rw [equivDivisorOfAlgEquiv_eq_trans, equivFunctionFieldDivisor_eq_domCongr,
    Finsupp.domCongr_trans]

/-- The coefficient of the transported divisor at a place `P` of `F` is the coefficient at the
codimension-one point of the corresponding place of `k(X)`. -/
@[simp]
theorem coeff_equivDivisorOfAlgEquiv
    (hex : ValuativeCriterion.Existence (X ↘ Spec (.of k)))
    (hdim : ∀ x : X, coheight x ≤ 1) (e : X.functionField ≃ₐ[k] F) (D : SchemeWeilDivisor X)
    (P : Place k F) :
    WeilDivisor.coeff (equivDivisorOfAlgEquiv hex hdim e D) P =
      WeilDivisor.coeff D ((CodimensionOnePoint.equivPlace hex hdim).symm (P.map e.symm)) := by
  rw [equivDivisorOfAlgEquiv_eq_domCongr, WeilDivisor.coeff_domCongr, Equiv.symm_trans_apply,
    Place.mapEquiv_symm_apply]

/-- The coefficient at the transported place of `x` is the coefficient at `x`.

Not `@[simp]`: `coeff_equivDivisorOfAlgEquiv` already simplifies the left-hand side. -/
theorem coeff_equivDivisorOfAlgEquiv_toPlace_map
    (hex : ValuativeCriterion.Existence (X ↘ Spec (.of k)))
    (hdim : ∀ x : X, coheight x ≤ 1) (e : X.functionField ≃ₐ[k] F) (D : SchemeWeilDivisor X)
    (x : CodimensionOnePoint X) :
    WeilDivisor.coeff (equivDivisorOfAlgEquiv hex hdim e D)
        ((X.toPlace (k := k) (x : X)).map e) = WeilDivisor.coeff D x := by
  rw [coeff_equivDivisorOfAlgEquiv, Place.map_symm_map,
    ← CodimensionOnePoint.equivPlace_apply hex hdim x, Equiv.symm_apply_apply]

/-- Pulling a divisor of `F` back to `X` reads its coefficient at `x` at the place of `x`,
transported along `e`. -/
@[simp]
theorem coeff_equivDivisorOfAlgEquiv_symm
    (hex : ValuativeCriterion.Existence (X ↘ Spec (.of k)))
    (hdim : ∀ x : X, coheight x ≤ 1) (e : X.functionField ≃ₐ[k] F) (D : Divisor k F)
    (x : CodimensionOnePoint X) :
    WeilDivisor.coeff ((equivDivisorOfAlgEquiv hex hdim e).symm D) x =
      WeilDivisor.coeff D ((X.toPlace (k := k) (x : X)).map e) := by
  rw [equivDivisorOfAlgEquiv_eq_domCongr, Finsupp.domCongr_symm, WeilDivisor.coeff_domCongr,
    Equiv.symm_symm, Equiv.trans_apply, CodimensionOnePoint.equivPlace_apply,
    Place.mapEquiv_apply]

/-- The transport sends the prime divisor of a codimension-one point to the prime divisor of its
place, transported along `e`. -/
@[simp]
theorem equivDivisorOfAlgEquiv_ofPoint
    (hex : ValuativeCriterion.Existence (X ↘ Spec (.of k)))
    (hdim : ∀ x : X, coheight x ≤ 1) (e : X.functionField ≃ₐ[k] F) (x : CodimensionOnePoint X) :
    equivDivisorOfAlgEquiv hex hdim e (WeilDivisor.ofPoint x) =
      WeilDivisor.ofPoint ((X.toPlace (k := k) (x : X)).map e) := by
  rw [equivDivisorOfAlgEquiv_eq_domCongr, WeilDivisor.domCongr_ofPoint, Equiv.trans_apply,
    CodimensionOnePoint.equivPlace_apply, Place.mapEquiv_apply]

/-- Pulling back a prime divisor of `F` gives the prime divisor at the codimension-one point of the
corresponding place of `k(X)`. -/
@[simp]
theorem equivDivisorOfAlgEquiv_symm_ofPoint
    (hex : ValuativeCriterion.Existence (X ↘ Spec (.of k)))
    (hdim : ∀ x : X, coheight x ≤ 1) (e : X.functionField ≃ₐ[k] F) (P : Place k F) :
    (equivDivisorOfAlgEquiv hex hdim e).symm (WeilDivisor.ofPoint P) =
      WeilDivisor.ofPoint ((CodimensionOnePoint.equivPlace hex hdim).symm (P.map e.symm)) := by
  rw [equivDivisorOfAlgEquiv_eq_domCongr, Finsupp.domCongr_symm, WeilDivisor.domCongr_ofPoint,
    Equiv.symm_trans_apply, Place.mapEquiv_symm_apply]

/-- The transport preserves coefficientwise inequalities. -/
@[simp]
theorem equivDivisorOfAlgEquiv_le_iff
    (hex : ValuativeCriterion.Existence (X ↘ Spec (.of k)))
    (hdim : ∀ x : X, coheight x ≤ 1) (e : X.functionField ≃ₐ[k] F)
    {D E : SchemeWeilDivisor X} :
    equivDivisorOfAlgEquiv hex hdim e D ≤ equivDivisorOfAlgEquiv hex hdim e E ↔ D ≤ E := by
  rw [equivDivisorOfAlgEquiv_eq_domCongr, WeilDivisor.domCongr_le_iff]

/-- Pulling back along the transport preserves coefficientwise inequalities. -/
@[simp]
theorem equivDivisorOfAlgEquiv_symm_le_iff
    (hex : ValuativeCriterion.Existence (X ↘ Spec (.of k)))
    (hdim : ∀ x : X, coheight x ≤ 1) (e : X.functionField ≃ₐ[k] F) {D E : Divisor k F} :
    (equivDivisorOfAlgEquiv hex hdim e).symm D ≤ (equivDivisorOfAlgEquiv hex hdim e).symm E ↔
      D ≤ E := by
  rw [← equivDivisorOfAlgEquiv_le_iff hex hdim e, AddEquiv.apply_symm_apply,
    AddEquiv.apply_symm_apply]

/-- The transport preserves effectivity. -/
@[simp]
theorem equivDivisorOfAlgEquiv_nonneg_iff
    (hex : ValuativeCriterion.Existence (X ↘ Spec (.of k)))
    (hdim : ∀ x : X, coheight x ≤ 1) (e : X.functionField ≃ₐ[k] F) {D : SchemeWeilDivisor X} :
    0 ≤ equivDivisorOfAlgEquiv hex hdim e D ↔ 0 ≤ D := by
  rw [← map_zero (equivDivisorOfAlgEquiv hex hdim e), equivDivisorOfAlgEquiv_le_iff]

/-- Pulling back along the transport preserves effectivity. -/
@[simp]
theorem equivDivisorOfAlgEquiv_symm_nonneg_iff
    (hex : ValuativeCriterion.Existence (X ↘ Spec (.of k)))
    (hdim : ∀ x : X, coheight x ≤ 1) (e : X.functionField ≃ₐ[k] F) {D : Divisor k F} :
    0 ≤ (equivDivisorOfAlgEquiv hex hdim e).symm D ↔ 0 ≤ D := by
  rw [← equivDivisorOfAlgEquiv_nonneg_iff hex hdim e, AddEquiv.apply_symm_apply]

/-- The degree of the transported divisor, weighting each place by its degree, is the
residue-degree-weighted degree on `X`. -/
@[simp]
theorem degree_equivDivisorOfAlgEquiv
    (hex : ValuativeCriterion.Existence (X ↘ Spec (.of k)))
    (hdim : ∀ x : X, coheight x ≤ 1) (e : X.functionField ≃ₐ[k] F) (D : SchemeWeilDivisor X) :
    Divisor.degree (equivDivisorOfAlgEquiv hex hdim e D) =
      relativeDegree (X ↘ Spec (.of k)) D := by
  rw [equivDivisorOfAlgEquiv_eq_trans, AddEquiv.trans_apply, Place.mapEquiv_eq_equivOfRingEquiv,
    Divisor.degree_domCongr_equivOfRingEquiv, degree_equivFunctionFieldDivisor]

/-- The scheme-theoretic degree of a pulled-back divisor of `F` is its degree. -/
@[simp]
theorem relativeDegree_equivDivisorOfAlgEquiv_symm
    (hex : ValuativeCriterion.Existence (X ↘ Spec (.of k)))
    (hdim : ∀ x : X, coheight x ≤ 1) (e : X.functionField ≃ₐ[k] F) (D : Divisor k F) :
    relativeDegree (X ↘ Spec (.of k)) ((equivDivisorOfAlgEquiv hex hdim e).symm D) =
      Divisor.degree D := by
  rw [← degree_equivDivisorOfAlgEquiv hex hdim e, AddEquiv.apply_symm_apply]

end AlgEquiv

variable [IsNoetherian X]

/-- Scheme-theoretic principal divisors become the corresponding place-order principal divisors
under the point-to-place equivalence. -/
theorem equivFunctionFieldDivisor_principalDivisor
    (hex : ValuativeCriterion.Existence (X ↘ Spec (.of k)))
    (hdim : ∀ x : X, coheight x ≤ 1) (hF : IsFunctionField k X.functionField)
    (g : Additive X.functionFieldˣ) :
    equivFunctionFieldDivisor hex hdim
        ((WeilDivisor.OrderSystem.ofScheme X).principalDivisor g) =
      (Place.orderSystem hF).principalDivisor g := by
  rw [equivFunctionFieldDivisor_eq_domCongr]
  apply WeilDivisor.OrderSystem.domCongr_principalDivisor
    (CodimensionOnePoint.equivPlace hex hdim) (AddMonoidHom.id _)
  intro x f
  rw [CodimensionOnePoint.equivPlace_apply, AddMonoidHom.id_apply,
    WeilDivisor.OrderSystem.ofScheme_ord, ← CodimensionOnePoint.toPlace_ordAddMonoidHom (k := k)]
  rw [← ofMul_toMul f, Place.orderSystem_ord, Place.ordAddMonoidHom_apply]

/-- The point-to-place divisor equivalence intertwines the two order systems. -/
theorem equivFunctionFieldDivisor_comp_principalDivisor
    (hex : ValuativeCriterion.Existence (X ↘ Spec (.of k)))
    (hdim : ∀ x : X, coheight x ≤ 1) (hF : IsFunctionField k X.functionField) :
    (equivFunctionFieldDivisor hex hdim).toAddMonoidHom.comp
        (WeilDivisor.OrderSystem.ofScheme X).principalDivisor =
      (Place.orderSystem hF).principalDivisor :=
  AddMonoidHom.ext (equivFunctionFieldDivisor_principalDivisor hex hdim hF)

/-- Pulling back a place-order principal divisor gives the corresponding scheme-theoretic
principal divisor. -/
@[simp]
theorem equivFunctionFieldDivisor_symm_principalDivisor
    (hex : ValuativeCriterion.Existence (X ↘ Spec (.of k)))
    (hdim : ∀ x : X, coheight x ≤ 1) (hF : IsFunctionField k X.functionField)
    (g : Additive X.functionFieldˣ) :
    (equivFunctionFieldDivisor hex hdim).symm
        ((Place.orderSystem hF).principalDivisor g) =
      (WeilDivisor.OrderSystem.ofScheme X).principalDivisor g := by
  apply (equivFunctionFieldDivisor hex hdim).injective
  rw [(equivFunctionFieldDivisor hex hdim).apply_symm_apply,
    equivFunctionFieldDivisor_principalDivisor]

/-- Scheme-theoretic principal divisors become function-field principal divisors under the
point-to-place equivalence. -/
@[simp]
theorem equivFunctionFieldDivisor_principal
    (hex : ValuativeCriterion.Existence (X ↘ Spec (.of k)))
    (hdim : ∀ x : X, coheight x ≤ 1) (hF : IsFunctionField k X.functionField)
    (z : X.functionFieldˣ) :
    equivFunctionFieldDivisor hex hdim
        ((WeilDivisor.OrderSystem.ofScheme X).principalDivisor (Additive.ofMul z)) =
      Divisor.principal hF z := by
  rw [equivFunctionFieldDivisor_principalDivisor, Divisor.principalDivisor_eq,
    toMul_ofMul]

/-- Pulling back a function-field principal divisor gives the corresponding scheme-theoretic
principal divisor. -/
@[simp]
theorem equivFunctionFieldDivisor_symm_principal
    (hex : ValuativeCriterion.Existence (X ↘ Spec (.of k)))
    (hdim : ∀ x : X, coheight x ≤ 1) (hF : IsFunctionField k X.functionField)
    (z : X.functionFieldˣ) :
    (equivFunctionFieldDivisor hex hdim).symm (Divisor.principal hF z) =
      (WeilDivisor.OrderSystem.ofScheme X).principalDivisor (Additive.ofMul z) := by
  apply (equivFunctionFieldDivisor hex hdim).injective
  rw [(equivFunctionFieldDivisor hex hdim).apply_symm_apply,
    equivFunctionFieldDivisor_principal]

/-- Linear equivalence of scheme divisors is exactly linear equivalence of the corresponding
function-field divisors. -/
@[simp]
theorem linearlyEquivalent_equivFunctionFieldDivisor_iff
    (hex : ValuativeCriterion.Existence (X ↘ Spec (.of k)))
    (hdim : ∀ x : X, coheight x ≤ 1) (hF : IsFunctionField k X.functionField)
    {D E : SchemeWeilDivisor X} :
    (Place.orderSystem hF).LinearlyEquivalent
        (equivFunctionFieldDivisor hex hdim D)
        (equivFunctionFieldDivisor hex hdim E) ↔
      (WeilDivisor.OrderSystem.ofScheme X).LinearlyEquivalent D E :=
  WeilDivisor.OrderSystem.linearlyEquivalent_domCongr_iff _ (AddEquiv.refl _)
    (equivFunctionFieldDivisor_principalDivisor hex hdim hF)

/-- **The divisor class group of `X` is the divisor class group of `k(X)`.** Reindexing along the
equivalence between codimension-one points and places carries principal divisors to principal
divisors, so it induces `Cl(X) ≃+ Cl(k(X))`. -/
def classGroupEquivFunctionField
    (hex : ValuativeCriterion.Existence (X ↘ Spec (.of k)))
    (hdim : ∀ x : X, coheight x ≤ 1) (hF : IsFunctionField k X.functionField) :
    (WeilDivisor.OrderSystem.ofScheme X).ClassGroup ≃+ (Place.orderSystem hF).ClassGroup :=
  WeilDivisor.OrderSystem.classGroupCongr (CodimensionOnePoint.equivPlace hex hdim)
    (AddEquiv.refl _) (equivFunctionFieldDivisor_principalDivisor hex hdim hF)

/-- `classGroupEquivFunctionField` sends the class of a divisor to the class of the corresponding
function-field divisor. -/
@[simp]
theorem classGroupEquivFunctionField_divisorClass
    (hex : ValuativeCriterion.Existence (X ↘ Spec (.of k)))
    (hdim : ∀ x : X, coheight x ≤ 1) (hF : IsFunctionField k X.functionField)
    (D : SchemeWeilDivisor X) :
    classGroupEquivFunctionField hex hdim hF ((WeilDivisor.OrderSystem.ofScheme X).divisorClass D) =
      (Place.orderSystem hF).divisorClass (equivFunctionFieldDivisor hex hdim D) :=
  WeilDivisor.OrderSystem.classGroupCongr_divisorClass _ _ _ D

/-- The inverse of `classGroupEquivFunctionField` sends the class of a function-field divisor to
the class of the corresponding divisor on `X`. -/
@[simp]
theorem classGroupEquivFunctionField_symm_divisorClass
    (hex : ValuativeCriterion.Existence (X ↘ Spec (.of k)))
    (hdim : ∀ x : X, coheight x ≤ 1) (hF : IsFunctionField k X.functionField)
    (E : Divisor k X.functionField) :
    (classGroupEquivFunctionField hex hdim hF).symm ((Place.orderSystem hF).divisorClass E) =
      (WeilDivisor.OrderSystem.ofScheme X).divisorClass
        ((equivFunctionFieldDivisor hex hdim).symm E) :=
  WeilDivisor.OrderSystem.classGroupCongr_symm_divisorClass _ _ _ E

section AlgEquiv

variable {F : Type*} [Field F] [Algebra k F]

/-- **The transport carries principal divisors to principal divisors**: the divisor of a rational
function `z` on `X` goes to the divisor of `e z` in `F`. -/
@[simp]
theorem equivDivisorOfAlgEquiv_principal
    (hex : ValuativeCriterion.Existence (X ↘ Spec (.of k)))
    (hdim : ∀ x : X, coheight x ≤ 1) (hF : IsFunctionField k F) (e : X.functionField ≃ₐ[k] F)
    (z : X.functionFieldˣ) :
    equivDivisorOfAlgEquiv hex hdim e
        ((WeilDivisor.OrderSystem.ofScheme X).principalDivisor (Additive.ofMul z)) =
      Divisor.principal hF (Units.map e z) := by
  rw [equivDivisorOfAlgEquiv_eq_trans, AddEquiv.trans_apply,
    equivFunctionFieldDivisor_principal hex hdim (hF.of_algEquiv e.symm),
    Place.mapEquiv_eq_equivOfRingEquiv,
    Divisor.domCongr_equivOfRingEquiv_principal _ _ _ (hF.of_algEquiv e.symm) hF]
  exact congrArg _ (Units.ext (by simp))

/-- Pulling back the principal divisor of `z ∈ Fˣ` gives the principal divisor on `X` of its
preimage under `e`. -/
@[simp]
theorem equivDivisorOfAlgEquiv_symm_principal
    (hex : ValuativeCriterion.Existence (X ↘ Spec (.of k)))
    (hdim : ∀ x : X, coheight x ≤ 1) (hF : IsFunctionField k F) (e : X.functionField ≃ₐ[k] F)
    (z : Fˣ) :
    (equivDivisorOfAlgEquiv hex hdim e).symm (Divisor.principal hF z) =
      (WeilDivisor.OrderSystem.ofScheme X).principalDivisor
        (Additive.ofMul (Units.map e.symm z)) := by
  rw [AddEquiv.symm_apply_eq, equivDivisorOfAlgEquiv_principal hex hdim hF]
  exact congrArg _ (Units.ext (by simp))

/-- The transport preserves and reflects linear equivalence. -/
@[simp]
theorem linearlyEquivalent_equivDivisorOfAlgEquiv_iff
    (hex : ValuativeCriterion.Existence (X ↘ Spec (.of k)))
    (hdim : ∀ x : X, coheight x ≤ 1) (hF : IsFunctionField k F) (e : X.functionField ≃ₐ[k] F)
    {D E : SchemeWeilDivisor X} :
    (Place.orderSystem hF).LinearlyEquivalent (equivDivisorOfAlgEquiv hex hdim e D)
        (equivDivisorOfAlgEquiv hex hdim e E) ↔
      (WeilDivisor.OrderSystem.ofScheme X).LinearlyEquivalent D E := by
  rw [equivDivisorOfAlgEquiv_eq_domCongr]
  refine WeilDivisor.OrderSystem.linearlyEquivalent_domCongr_iff _
    (Units.mapEquiv (e : X.functionField ≃* F)).toAdditive fun g ↦ ?_
  rw [← equivDivisorOfAlgEquiv_eq_domCongr, ← ofMul_toMul g,
    equivDivisorOfAlgEquiv_principal hex hdim hF, Divisor.principalDivisor_eq]
  exact congrArg _ (Units.ext (by simp))

/-- Pulling back along the transport preserves and reflects linear equivalence. -/
@[simp]
theorem linearlyEquivalent_equivDivisorOfAlgEquiv_symm_iff
    (hex : ValuativeCriterion.Existence (X ↘ Spec (.of k)))
    (hdim : ∀ x : X, coheight x ≤ 1) (hF : IsFunctionField k F) (e : X.functionField ≃ₐ[k] F)
    {D E : Divisor k F} :
    (WeilDivisor.OrderSystem.ofScheme X).LinearlyEquivalent
        ((equivDivisorOfAlgEquiv hex hdim e).symm D) ((equivDivisorOfAlgEquiv hex hdim e).symm E) ↔
      (Place.orderSystem hF).LinearlyEquivalent D E := by
  rw [← linearlyEquivalent_equivDivisorOfAlgEquiv_iff hex hdim hF e, AddEquiv.apply_symm_apply,
    AddEquiv.apply_symm_apply]

end AlgEquiv

end SchemeWeilDivisor

end

end TauCeti.AlgebraicGeometry
