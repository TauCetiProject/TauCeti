/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.Wedge
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.ChernWeil.Transgression
import TauCeti.Geometry.Manifold.DeRham.Cast

/-!
# Chern–Weil forms of products of invariant polynomials

Let `A` be a connection form on a smooth principal `G`-bundle over `B`. The Chern–Weil map is
multiplicative: for invariant polynomials `f` and `g` on the Lie algebra of `G`,

`cw_A(f g) = cw_A(f) ∧ cw_A(g)`

(`TauCeti.PrincipalBundle.IsConnectionForm.chernWeilForm_invariantPolynomialMul`), and hence so is
the Chern–Weil class in de Rham cohomology
(`TauCeti.PrincipalBundle.IsConnectionForm.chernWeilClass_invariantPolynomialMul`). For polynomials
with values in `W₁` and `W₂`, multiplied along a pairing `μ : W₁ × W₂ → W₃`, the wedge product is
the one paired by `μ`
(`TauCeti.PrincipalBundle.IsConnectionForm.chernWeilForm_invariantPolynomialPair`); this includes
complex-valued polynomials.

The degree of `f g` is `k + l`, so the left hand sides have degree `2 * (k + l)` and the right hand
sides `2 * k + 2 * l`; the statements transport along the equality of these degrees.

The proof is on the total space, where `cw_A(f)` is `f(F_A ∧ ⋯ ∧ F_A)`: the polarization of `f g` is
the symmetrization of `(X, Y) ↦ f(X) g(Y)`, and symmetrizing does not change the form because the
curvature has even degree.

## Main results

* `TauCeti.PrincipalBundle.IsConnectionForm.chernWeilForm_invariantPolynomialPair`,
  `TauCeti.PrincipalBundle.IsConnectionForm.chernWeilForm_invariantPolynomialMul`: the product
  formula for Chern–Weil forms.
* `TauCeti.PrincipalBundle.IsConnectionForm.chernWeilClass_invariantPolynomialMul`: the product
  formula for Chern–Weil classes.

## References

* Johan L. Dupont, *Fibre Bundles and Chern–Weil Theory*, Lecture Notes Series 69, Aarhus
  University, 2003, Chapter 9.
-/

public section

noncomputable section

open Bundle Manifold
open scoped ContDiff Manifold

namespace TauCeti.PrincipalBundle.IsConnectionForm

variable {B G : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG]
  [IB.Boundaryless] [IG.Boundaryless] [FiniteDimensional ℝ EG]
  {W W₁ W₂ W₃ : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup W₁]
  [NormedSpace ℝ W₁] [NormedAddCommGroup W₂] [NormedSpace ℝ W₂] [NormedAddCommGroup W₃]
  [NormedSpace ℝ W₃] {k l : ℕ}
  {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1} {β : EG →L[ℝ] EG →L[ℝ] EG}
  {hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆}

/-- The Chern–Weil form commutes with transport along an equality of degrees `k = l`. -/
theorem chernWeilForm_cast (hA : IsConnectionForm A) (h : k = l)
    (f : Lie.invariantPolynomials IG G W k) :
    hA.chernWeilForm hβ (LinearEquiv.cast (R := ℝ)
        (M := fun q : ℕ ↦ Lie.invariantPolynomials IG G W q) h f) =
      LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm IB B W q) (congrArg (2 * ·) h)
        (hA.chernWeilForm hβ f) := by
  subst h
  rfl

/-- **The product formula for Chern–Weil forms, along a pairing.** The Chern–Weil form of the
product of `f` and `g` along `μ : W₁ × W₂ → W₃` is the wedge product, paired by `μ`, of the
Chern–Weil forms of `f` and `g`, with its degree `2 * k + 2 * l` transported to `2 * (k + l)`. -/
theorem chernWeilForm_invariantPolynomialPair (hA : IsConnectionForm A)
    (μ : W₁ →L[ℝ] W₂ →L[ℝ] W₃) (f : Lie.invariantPolynomials IG G W₁ k)
    (g : Lie.invariantPolynomials IG G W₂ l) :
    hA.chernWeilForm hβ (Lie.invariantPolynomialPair μ f g) =
      LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm IB B W₃ q) (Nat.mul_add 2 k l).symm
        (SmoothForm.wedgeWith μ (hA.chernWeilForm hβ f) (hA.chernWeilForm hβ g)) := by
  refine (hA.eq_chernWeilForm_iff.2 ?_).symm
  rw [SmoothForm.mpullback_cast, SmoothForm.mpullback_wedgeWith, hA.mpullback_proj_chernWeilForm,
    hA.mpullback_proj_chernWeilForm, ← SmoothForm.multilinearWedgePow_pairFinAdd,
    Lie.coe_invariantPolynomialPair, SmoothForm.symmetrize_multilinearWedgePow_of_even even_two]

/-- **The product formula for Chern–Weil forms**: `cw_A(f g) = cw_A(f) ∧ cw_A(g)`, with the degree
`2 * k + 2 * l` of the wedge product transported to `2 * (k + l)`. -/
theorem chernWeilForm_invariantPolynomialMul (hA : IsConnectionForm A)
    (f : Lie.invariantPolynomials IG G ℝ k) (g : Lie.invariantPolynomials IG G ℝ l) :
    hA.chernWeilForm hβ (Lie.invariantPolynomialMul f g) =
      LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm IB B ℝ q) (Nat.mul_add 2 k l).symm
        (SmoothForm.wedge (hA.chernWeilForm hβ f) (hA.chernWeilForm hβ g)) := by
  rw [Lie.invariantPolynomialMul_def, chernWeilForm_invariantPolynomialPair, SmoothForm.wedge_def]

/-- **The Chern–Weil map is multiplicative in cohomology**: the class of `f g` is the wedge product
of the classes of `f` and `g`, with its degree `2 * k + 2 * l` transported to `2 * (k + l)`. -/
theorem chernWeilClass_invariantPolynomialMul (hA : IsConnectionForm A)
    (f : Lie.invariantPolynomials IG G ℝ k) (g : Lie.invariantPolynomials IG G ℝ l) :
    hA.chernWeilClass hβ (Lie.invariantPolynomialMul f g) =
      LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ deRhamCohomology IB B q)
        (Nat.mul_add 2 k l).symm (deRhamCohomology.wedge IB B (2 * k) (2 * l)
          (hA.chernWeilClass hβ f) (hA.chernWeilClass hβ g)) := by
  rw [chernWeilClass_apply, chernWeilClass_apply, chernWeilClass_apply, deRhamCohomology.wedge_mk,
    deRhamCohomology.cast_mk]
  exact congrArg _ (Subtype.ext (hA.chernWeilForm_invariantPolynomialMul f g))

end TauCeti.PrincipalBundle.IsConnectionForm
