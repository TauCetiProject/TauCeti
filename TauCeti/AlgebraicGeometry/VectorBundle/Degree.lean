/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Biproduct
public import TauCeti.AlgebraicGeometry.Cohomology.FlatBaseChange
public import TauCeti.AlgebraicGeometry.Curves.Cohomology.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank
public import TauCeti.AlgebraicGeometry.VectorBundle.LineBundleAction
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.EulerCharacteristic
public import TauCeti.AlgebraicGeometry.Cohomology.Skyscraper
public import TauCeti.AlgebraicGeometry.VectorBundle.EulerCharacteristic
public import TauCeti.AlgebraicGeometry.Curves.Degree.Pullback.Basic
public import TauCeti.AlgebraicGeometry.Curves.Finite
public import TauCeti.AlgebraicGeometry.VectorBundle.FreeSubsheaf
public import TauCeti.AlgebraicGeometry.IdealSheaf.Conductor.VectorBundle
public import TauCeti.CategoryTheory.Abelian.CommSq.Basic
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Free.Tensor
import TauCeti.AlgebraicGeometry.VectorBundle.DimensionOne
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.DimensionOne
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Extension.Roof
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Stalk
import TauCeti.AlgebraicGeometry.Modules.Stalk.Exact
import TauCeti.AlgebraicGeometry.Morphisms.Finite.Flat.Degree
import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.Cohomology.PushforwardAcyclic.Affine
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Dominant
import TauCeti.AlgebraicGeometry.Scheme.DiscreteValuationStalk
import TauCeti.AlgebraicGeometry.VectorBundle.Pushforward
import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic
import TauCeti.AlgebraicGeometry.Cohomology.DimensionOne
import TauCeti.AlgebraicGeometry.Cohomology.EulerCharacteristic.FiniteSupport
import TauCeti.AlgebraicGeometry.VectorBundle.ShortExact
import TauCeti.AlgebraicGeometry.Curves.Cohomology.VectorBundle
import TauCeti.AlgebraicGeometry.Birational.TopologicalDegree.Birationality
import TauCeti.AlgebraicGeometry.Curves.Normalization
import TauCeti.AlgebraicGeometry.Normalization.Basic
import TauCeti.AlgebraicGeometry.Normalization.Integral
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import TauCeti.AlgebraicGeometry.LineBundle.TensorProduct
import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Devissage
import TauCeti.AlgebraicGeometry.IdealSheaf.EulerCharacteristic
import TauCeti.AlgebraicGeometry.IdealSheaf.PushforwardSubscheme
import TauCeti.CategoryTheory.Abelian.CommSq.ShortExact

/-!
# The degree of a vector bundle on a curve

Let `X` be a scheme over a field `k` and `E` a finite locally free sheaf of constant rank `r` on
`X`. Its degree is

`deg E := χ(X, E) - r · χ(X, 𝒪_X)`,

where `χ(X, M) = dim H⁰(X, M) - dim H¹(X, M)` is the degree-`2` truncation
`Scheme.Modules.eulerCharBelow k X M 2` of the Euler characteristic. On a proper scheme of
dimension at most one over `k` this is the degree of `E` in the sense of the Stacks Project,
Definition 0AYR: by Grothendieck vanishing `H¹` is the top cohomology there, so the truncation is
the full Euler characteristic. As for `InvertibleSheaf.eulerDegree`, no hypothesis is needed to
form the invariant, which takes junk values when the cohomology is infinite-dimensional or does
not vanish above degree one.

The degree is normalised by the trivial bundle, is additive in short exact sequences of vector
bundles (Stacks, Lemma 0AYS) and is unchanged by extension of the ground field (Stacks,
Lemma 0B59). In rank one it is the Euler-characteristic degree of a line bundle, and hence, on a
proper integral curve whose codimension-one local rings are discrete valuation rings,
`deg 𝒪_X(D) = Σ_y D(y) [κ(y) : k]` for a Weil divisor `D` (Stacks, Lemma 0AYY).

A modification `0 ⟶ E₁ ⟶ E₂ ⟶ T ⟶ 0` of a vector bundle by a subsheaf of the same rank changes
the degree by `χ(X, T)`. For an elementary modification, the kernel of a surjection of `E₂` onto
the skyscraper sheaf `κ(x)ₓ` at a point, this is the residue degree `[κ(x) : k]`. When `T` is
the direct image of a sheaf on an affine scheme with finitely many closed points, for instance a
closed subscheme finite over `k`, tensoring with a vector bundle `V` of rank `s` multiplies
`χ(X, T)` by `s` (`AlgebraicGeometry.Scheme.Hom.eulerCharBelow_tensor_pushforward`), so
`deg (V ⊗ E) - s · deg E` is unchanged by such a modification of `E`. On a scheme locally of
finite type over `k` this applies to every quotient `T` supported on finitely many points, which
is the direct image of a sheaf on its scheme-theoretic support, a closed subscheme finite over `k`
(`AlgebraicGeometry.Scheme.Modules.eulerCharBelow_tensor_of_finite_support`). On a proper scheme of
dimension at most one, the quotient of a vector bundle by a subsheaf that is a vector bundle of the
same rank vanishes at the generic points and so has finite support
(`FiniteLocallyFreeSheaf.finite_setOf_nontrivial_stalk_cokernel`): there the formula holds for every
such modification.

Twisting by an effective Cartier divisor `D` changes the degree by `r · deg D`. The exact sequence
`0 ⟶ E(-D) ⟶ E ⟶ E|_D ⟶ 0` and the triviality of `E|_D` on the finite scheme `D` give
`χ(E(-D)) = χ(E) - r · dim_k Γ(D, 𝒪_D)` (`Scheme.IdealSheafData.eulerCharBelow_tensor_sheaf`).
Applied to `E(D) = E ⊗ 𝒪_X(D)`, whose twist by `𝒪_X(-D)` is `E`, this gives
`deg E(D) = deg E + r · dim_k Γ(D, 𝒪_D)` on any scheme over `k`, for `D` finite over `k` and `E`
with `H⁰(X, E)` and `H¹(X, E)` finite-dimensional. Hence it holds for every effective Cartier
divisor on every proper scheme of dimension at most one, reducible and nonreduced ones included,
where effective Cartier divisors are finite over `k` and cohomology is finite-dimensional.

On a proper scheme of dimension at most one over `k`, reducible and nonreduced ones included, the
cohomology of a vector bundle is finite-dimensional
(`AlgebraicGeometry.Scheme.Modules.finite_cohomology_of_isProper`) and vanishes above degree one
(`Scheme.Modules.subsingleton_cohomology_of_two_le_of_topologicalKrullDim_le_one`),
so the degree is additive in short exact sequences there. On such a scheme the degree of a tensor
product is `deg (V ⊗ E) = r · deg V + s · deg E` for bundles `V` and `E` of ranks `s` and `r`
(Stacks, Lemma 0AYX). More generally, on any scheme proper over `k`, let `M` be a coherent sheaf
with a frame of size `m` over an affine open `D` with finite complement. A roof `M ⟵ G ⟶ 𝒪_X^m`
of coherent sheaves with both morphisms bijective on stalks over `D`
(`AlgebraicGeometry.Scheme.Modules.exists_roof_free_of_basis`) compares `M` with the trivial
bundle. Along such morphisms `χ(V ⊗ M) - s · χ(M)` does not change, as their kernels and cokernels
have finite support (`AlgebraicGeometry.Scheme.Modules.eulerCharBelow_tensor_sub_mul_eq_of_finite`),
so `χ(X, V ⊗ M) = m · deg V + s · χ(X, M)`. On a proper scheme of dimension at most one every
vector bundle `E` of rank `r` has a frame of size `r` over such an open
(`FiniteLocallyFreeSheaf.FixedRank.exists_isAffineOpen_finite_compl_basis`), which gives the
formula for `deg (V ⊗ E)`. For a line bundle `V = L` this is `deg (E ⊗ L) = deg E + r · deg L`. On
an integral such scheme every coherent sheaf `M` has a frame of size `m = dim_{K(X)} M_η` over such
an open, `η` the generic point
(`AlgebraicGeometry.Scheme.Modules.exists_isAffineOpen_finite_compl_basis`), so
`χ(X, V ⊗ M) = m · deg V + s · χ(X, M)` (Stacks, Lemma 0AYV).

On a proper scheme `X` of dimension at most one, possibly reducible or nonreduced, linear relations
between degrees can be checked on the integral closed curves of `X`: if
`deg (V|_C) = c · deg (W|_C)` for every integral closed curve `C ⟶ X`, then `deg V = c · deg W`.
The defect `(χ(V ⊗ F) - s · χ(F)) - c · (χ(W ⊗ F) - t · χ(F))` is additive in short exact
sequences of coherent sheaves `F`, so by coherent dévissage
(`AlgebraicGeometry.Scheme.Modules.induction_isFinitePresentation`) it vanishes on `F = 𝒪_X` once
it vanishes on the direct images `i_* 𝒪_C` of the integral closed subschemes `i : C ⟶ X`. For a
curve `C` the projection formula `V ⊗ i_* 𝒪_C ≅ i_* (i^* V)` identifies the defect at `i_* 𝒪_C`
with `deg (V|_C) - c · deg (W|_C)`, and for a point `C`, which is finite over `k`, the defect
vanishes because `χ(V ⊗ i_* 𝒪_C) = s · χ(i_* 𝒪_C)`. This is the argument of Stacks, Lemma 0AYW,
which writes the degree as the sum of the degrees on the one-dimensional components weighted
by the lengths of the generic stalks of `𝒪_X`.

Pullback along a finite flat morphism `f : X ⟶ Y` of constant rank `d` onto a proper integral curve
multiplies the degree of a vector bundle of rank one by `d`
(`LineBundleClass.eulerDegree_pullback_of_finrank_eq`), and when `X` is integral and `f` dominant,
`d` is the degree `[K(X) : f^* K(Y)]` of the extension of function fields (the rank-one case of
Stacks, Lemma 0AYZ). When `Y` is a proper integral curve, possibly singular, the same holds in every
rank: `f` is affine, so the cohomology of `X` is that of `f_*` on `Y`
(`AlgebraicGeometry.Scheme.Hom.eulerCharBelow_pushforward_of_isAffineHom`), and by the projection
formula `f_* f^* E ≅ E ⊗ f_* 𝒪_X`, where `f_* 𝒪_X` is a vector bundle of rank `d`
(`FiniteLocallyFreeSheaf.rank_pushforward_unit_apply`). The formula for the degree of a tensor
product then gives `deg f^* E = deg (E ⊗ f_* 𝒪_X) - r · deg (f_* 𝒪_X) = d · deg E`. A finite
dominant morphism from an integral scheme onto a curve whose codimension-one local rings are
discrete valuation rings is flat, as the local rings of the curve are valuation rings. A nonconstant
morphism of curves over `k` is dominant and finite
(`AlgebraicGeometry.Scheme.Hom.isFinite_of_isDominant_of_isCurveOver`), so the formula holds for
every nonconstant morphism of curves onto such a curve.

Pullback along a finite modification `f : Y ⟶ X`, such as the normalization of a singular curve,
does not change the degree: tensoring the conductor sequence `0 ⟶ 𝒪_X ⟶ f_* 𝒪_Y ⟶ Q ⟶ 0` with `E`
shows that `χ(Y, f^* E)` and `r · χ(Y, 𝒪_Y)` exceed `χ(X, E)` and `r · χ(X, 𝒪_X)` by the same
amount `r · dim_k Γ(Q, ⊤)`
(`FiniteLocallyFreeSheaf.FixedRank.eulerCharBelow_pullback_eq_add_of_isModification`).

Invariance under finite modifications removes the regularity hypothesis on the target of a
nonconstant morphism `f : X ⟶ Y` of curves. The normalization `X'` of `X` in `K(X)` is also the
normalization of `Y` in `K(X)`, as `f` is finite, so `f` lifts to a morphism `g : X' ⟶ Y'` into
the normalization `Y'` of `Y` in `K(Y)`, which is a regular curve. Both normalizations are finite
modifications, which change neither the degree of a vector bundle nor the degree of the extension
of function fields (`TauCeti.AlgebraicGeometry.IsModification.topologicalDegree_toRationalMap`), so
the formula for `f` follows from the formula for `g`. Thus `deg f^* E = [K(X) : f^* K(Y)] · deg E`
for every nonconstant morphism of proper integral curves over `k`, both possibly singular (Stacks,
Lemma 0AYZ).

## Main declarations

* `FiniteLocallyFreeSheaf.FixedRank.vectorBundleDegree k E`: the degree
  `χ(X, E) - r · χ(X, 𝒪_X)` of a finite locally free sheaf of constant rank `r`;
* `FixedRank.vectorBundleDegree_congr`: the degree is an isomorphism invariant;
* `FixedRank.vectorBundleDegree_pullback_comp`: pulling back along a composite is pulling back
  successively;
* `FixedRank.vectorBundleDegree_free`: the trivial bundle `𝒪_X^r` has degree zero;
* `FixedRank.vectorBundleDegree_eq_eulerDegree_toInvertible` and
  `FixedRank.vectorBundleDegree_toFixedRankOne_obj`: in rank one the degree is
  `InvertibleSheaf.eulerDegree`;
* `FixedRank.vectorBundleDegree_eq_relativeDegree`: the degree of `𝒪_X(D)` is the degree of the
  divisor `D`;
* `FixedRank.vectorBundleDegree_biprod` and `FixedRank.vectorBundleDegree_biprod_of_isProper`:
  `deg (E ⊞ F) = deg E + deg F`, given finite-dimensional cohomology in degrees `0` and `1`, and
  on any proper scheme over `k`;
* `FixedRank.vectorBundleDegree_add_of_shortExact`: additivity in a short exact sequence, given
  finite-dimensionality of the cohomology it reads and vanishing of `H²` of the subbundle, and
  `FixedRank.vectorBundleDegree_add_of_shortExact_of_topologicalKrullDim_le_one`, where these
  hypotheses are discharged on every proper scheme of dimension at most one, reducible and
  nonreduced ones included;
* `FixedRank.vectorBundleDegree_eq_add_eulerCharBelow_of_shortExact`: for a short exact sequence
  `0 ⟶ E₁ ⟶ E₂ ⟶ T ⟶ 0` with `E₁` and `E₂` of the same rank, `deg E₂ = deg E₁ + χ(X, T)`, given
  the finiteness and vanishing of cohomology it reads, and
  `FixedRank.vectorBundleDegree_eq_add_eulerCharBelow_of_shortExact_of_topologicalKrullDim_le_one`,
  where these hypotheses are discharged on every proper scheme of dimension at most one;
* `FixedRank.vectorBundleDegree_eq_add_eulerCharBelow_of_shortExact_of_subsingleton_cohomology_one`:
  the same formula if `H¹(X, T) = 0`, without a condition on `H²(X, E₁)`;
* `FixedRank.vectorBundleDegree_elementaryModification`: its case `T = κ(x)ₓ`, where the degree
  drops by `[κ(x) : k]`, given only finiteness of cohomology since `H¹(X, κ(x)ₓ) = 0`, and
  `FixedRank.vectorBundleDegree_elementaryModification_of_isProper` on every proper scheme;
* `FixedRank.vectorBundleDegree_tensor_eq_add_mul_eulerCharBelow_of_shortExact`: for such a
  sequence whose quotient `T = ι_* G` comes from an affine scheme with finitely many closed points,
  and a vector bundle `V` of rank `s`, `deg (V ⊗ E₂) = deg (V ⊗ E₁) + s · χ(X, T)`;
* `FixedRank.vectorBundleDegree_tensor_eq_add_mul_eulerCharBelow_of_shortExact_of_finite_support`:
  the same formula for a quotient `T` supported on finitely many points of a scheme locally of
  finite type over `k`, and
`vectorBundleDegree_tensor_eq_add_mul_eulerCharBelow_of_shortExact_of_topologicalKrullDim_le_one`
  for every such sequence on a proper scheme of dimension at most one, where `T` has finite
  support;
* `FixedRank.vectorBundleDegree_baseChange`: the degree of the pullback of `E` to `X_K` for a
  field extension `K / k` is the degree of `E`;
* `FixedRank.vectorBundleDegree_twist_toInvertibleSheaf`: `deg E(-D) = deg E - r · deg D` for an
  effective Cartier divisor `D` finite over `k` and `E` with `H⁰(X, E)` and `H¹(X, E)`
  finite-dimensional, on any scheme over `k`;
* `FixedRank.vectorBundleDegree_twist_of_isEffectiveCartier` and
  `FixedRank.vectorBundleDegree_twist_of_isEffectiveCartier_of_topologicalKrullDim_le_one`:
  `deg E(D) = deg E + r · deg D` for an effective Cartier divisor `D` finite over `k` and `E` with
  `H⁰(X, E)` and `H¹(X, E)` finite-dimensional, on any scheme over `k`, and for every effective
  Cartier divisor and every `E` on a proper scheme of dimension at most one;
* `FixedRank.nonempty_twist_twist_iso_twist`: if `[L] = [𝒪_X(D₁)] [𝒪_X(D₂)]⁻¹` with `D₁` and `D₂`
  effective, then `(E ⊗ L)(-D₁) ≅ E(-D₂)`;
* `FixedRank.apply_eq_apply_free_of_forall_mono`: on a Noetherian integral scheme of dimension at
  most one, an invariant of vector bundles of rank `r` unchanged along monomorphisms takes the
  value of `𝒪_X^r` everywhere;
* `FixedRank.vectorBundleDegree_twist_of_isEffective`: `deg E(D) = deg E + r · deg D` for an
  effective Cartier divisor `D` on a proper integral curve;
* `FixedRank.vectorBundleDegree_tensor_free`, `FixedRank.vectorBundleDegree_tensor` and
  `FixedRank.vectorBundleDegree_twist`: `deg (V ⊗ 𝒪_X^r) = r · deg V`, and
  `deg (V ⊗ E) = r · deg V + s · deg E` and `deg (E ⊗ L) = deg E + r · deg L` for a line bundle `L`
  on a proper scheme of dimension at most one, reducible and nonreduced ones included;
* `FixedRank.vectorBundleDegree_actionObj`: the last formula for the action `L ⊙ₗ E` of line bundles
  on vector bundles;
* `FixedRank.vectorBundleDegree_eq_mul_of_forall_isCurveOver`: on a proper scheme of dimension at
  most one, `deg V = c · deg W` as soon as `deg (V|_C) = c · deg (W|_C)` on every integral closed
  curve `C`;
* `FixedRank.eulerCharBelow_tensor_eq_mul_vectorBundleDegree_add_of_basis` and
  `FixedRank.eulerCharBelow_tensor_eq_finrank_mul_vectorBundleDegree_add`:
  `χ(X, E ⊗ M) = m · deg E + r · χ(X, M)` for a coherent sheaf `M` on a proper scheme with a frame
  of size `m` over an affine open with finite complement, and for a coherent sheaf `M` of generic
  rank `m` on an integral proper scheme of dimension at most one;
* `FixedRank.vectorBundleDegree_pullback_of_finrank_eq` and
  `FixedRank.vectorBundleDegree_pullback_eq_finrank_functionField_mul`: for a vector bundle `E` of
  rank one on a proper integral curve `Y` and a finite flat morphism `f : X ⟶ Y` of constant rank
  `d`, `deg f^* E = d · deg E`, with `d = [K(X) : f^* K(Y)]` when `X` is integral and `f` is
  dominant;
* `FixedRank.vectorBundleDegree_pullback_of_finrank_eq_of_isCurveOver` and
  `FixedRank.vectorBundleDegree_pullback_eq_finrank_functionField_mul_of_isCurveOver`: the same
  formulas for vector bundles of every constant rank, on a proper integral curve `Y`, the second
  for a finite dominant morphism from an integral scheme when the codimension-one local rings of
  `Y` are discrete valuation rings;
* `FixedRank.vectorBundleDegree_pullback`: `deg f^* E = [K(X) : f^* K(Y)] · deg E` for a
  nonconstant morphism `f : X ⟶ Y` of proper integral curves over `k`, both possibly singular,
  and a vector bundle `E` of constant rank on `Y`; such a morphism is finite
  (`AlgebraicGeometry.Scheme.Hom.isFinite_of_isDominant_of_isCurveOver`);
* `FixedRank.vectorBundleDegree_pullback_of_isModification` and
  `FixedRank.vectorBundleDegree_pullback_of_isModification_of_isCurveOver`: `deg f^* E = deg E`
  for a finite modification `f : Y ⟶ X` of a proper scheme of dimension at most one, for instance
  the normalization of a curve;
* `FixedRank.vectorBundleDegree_le_of_mono`: `deg E₁ ≤ deg E₂` for a monomorphism `E₁ ⟶ E₂` of
  vector bundles of the same rank on a proper scheme of dimension at most one, reducible and
  nonreduced ones included;
* `FiniteLocallyFreeSheaf.degree`: the degree of a vector bundle on an irreducible scheme, whose
  rank is constant but need not be specified;
* `FiniteLocallyFreeSheaf.degree_biprod` and
  `FiniteLocallyFreeSheaf.degree_add_degree_eq_of_shortExact_shortComplex`: degrees are additive in
  direct sums, and the degrees at opposite corners of a bicartesian square have the same sum.

## References

* [The Stacks Project, Section 33.44, Degrees on curves](https://stacks.math.columbia.edu/tag/0AYR):
  Definition 0AYR and Lemmas 0AYS, 0AYV, 0AYW, 0AYX, 0AYY, 0AYZ.
* [The Stacks Project, Lemma 0B59](https://stacks.math.columbia.edu/tag/0B59): invariance of the
  degree under extension of the ground field.
* M. Maruyama, *Elementary transformations in the theory of algebraic vector bundles*, in
  *Algebraic Geometry (La Rábida, 1981)*, Lecture Notes in Math. 961, Springer, 1982,
  pp. 241–266.
-/

public section

open CategoryTheory Limits AlgebraicGeometry Order Scheme.Modules
open Module (finrank)

namespace TauCeti

namespace AlgebraicGeometry

universe u

noncomputable section

namespace FiniteLocallyFreeSheaf.FixedRank

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))] {r : ℕ}

/-- The degree `χ(X, E) - r · χ(X, 𝒪_X)` of a finite locally free sheaf `E` of constant rank `r`
on a scheme over a field `k`, using the degree-`2` truncation
`χ(X, M) = dim H⁰(X, M) - dim H¹(X, M)` of the Euler characteristic.

On a proper scheme of dimension at most one over `k`, cohomology is finite-dimensional and
vanishes above degree one, and this is the degree of the vector bundle `E`. No hypothesis is
needed to form the invariant; elsewhere it has the junk values of
`Scheme.Modules.eulerCharBelow`. -/
def vectorBundleDegree (E : FixedRank X r) : ℤ :=
  eulerCharBelow k X E.obj.obj 2 - r * eulerCharBelow k X (InvertibleSheaf.trivial X).obj 2

/-- The defining formula of the degree of a vector bundle. -/
lemma vectorBundleDegree_def (E : FixedRank X r) :
    vectorBundleDegree k E =
      eulerCharBelow k X E.obj.obj 2 -
        r * eulerCharBelow k X (InvertibleSheaf.trivial X).obj 2 :=
  (rfl)

/-- The degree of a vector bundle expanded in terms of the dimensions of `H⁰` and `H¹`. -/
lemma vectorBundleDegree_eq_finrank_sub (E : FixedRank X r) :
    vectorBundleDegree k E =
      ((finrank k (Scheme.Modules.Cohomology E.obj.obj 0) : ℤ) -
          (finrank k (Scheme.Modules.Cohomology E.obj.obj 1) : ℤ)) -
        r * ((finrank k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 0) : ℤ) -
          (finrank k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 1) : ℤ)) := by
  rw [vectorBundleDegree_def, eulerCharBelow_two, eulerCharBelow_two]

/-- Vector bundles of the same rank with isomorphic underlying sheaves have the same degree. -/
lemma vectorBundleDegree_congr {E F : FixedRank X r} (e : E.obj.obj ≅ F.obj.obj) :
    vectorBundleDegree k E = vectorBundleDegree k F := by
  rw [vectorBundleDegree_def, vectorBundleDegree_def, eulerCharBelow_congr k e]

/-- The degree of the pullback of a vector bundle along a composite `a ≫ b` is the degree of its
successive pullback along `b` and then `a`. -/
lemma vectorBundleDegree_pullback_comp {Y Z : Scheme.{u}} (a : X ⟶ Y) (b : Y ⟶ Z)
    (E : FixedRank Z r) :
    vectorBundleDegree k ((pullback (a ≫ b)).obj E) =
      vectorBundleDegree k ((pullback a).obj ((pullback b).obj E)) :=
  (vectorBundleDegree_congr k ((ObjectProperty.ι _).mapIso
    ((ObjectProperty.ι _).mapIso ((pullbackComp a b).app E)))).symm

variable (X r) in
/-- **The trivial vector bundle has degree zero**: `deg 𝒪_X^r = 0`. No finiteness hypothesis is
needed, since `χ(X, 𝒪_X^r) = r · χ(X, 𝒪_X)` holds for the truncated Euler characteristic as it
stands. -/
@[simp]
lemma vectorBundleDegree_free : vectorBundleDegree k (FixedRank.free X r) = 0 := by
  simp [vectorBundleDegree_def, free_obj, FiniteLocallyFreeSheaf.free_obj, eulerCharBelow_free]

/-- **The degree in rank one** is the Euler-characteristic degree `χ(L) - χ(𝒪_X)` of the
corresponding line bundle. -/
lemma vectorBundleDegree_eq_eulerDegree_toInvertible (E : FixedRank X 1) :
    vectorBundleDegree k E = ((toInvertible X).obj E).eulerDegree k := by
  rw [vectorBundleDegree_def, InvertibleSheaf.eulerDegree_def, toInvertible_obj_obj, Nat.cast_one,
    one_mul]

/-- The degree of a line bundle regarded as a vector bundle of rank one is its
Euler-characteristic degree. -/
@[simp]
lemma vectorBundleDegree_toFixedRankOne_obj (L : InvertibleSheaf X) :
    vectorBundleDegree k ((InvertibleSheaf.toFixedRankOne X).obj L) = L.eulerDegree k := by
  rw [vectorBundleDegree_def, InvertibleSheaf.eulerDegree_def,
    InvertibleSheaf.toFixedRankOne_obj_obj, ObjectProperty.ιOfLE_obj_obj, Nat.cast_one, one_mul]

/-- **The degree of `𝒪_X(D)`.** On a proper integral curve over `k` whose codimension-one local
rings are discrete valuation rings and with `H¹(X, 𝒪_X)` finite-dimensional, a vector bundle `E`
of rank one with `E ≅ 𝒪_X(D)` has degree `deg D = Σ_y D(y) [κ(y) : k]`. -/
theorem vectorBundleDegree_eq_relativeDegree [IsIntegral X] [IsLocallyNoetherian X]
    [∀ y : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (y : X))]
    [IsProper (X ↘ Spec (.of k))] (hX : ∀ y : X, coheight y ≤ 1)
    [FiniteDimensional k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 1)]
    {E : FixedRank X 1} {D : SchemeWeilDivisor X} (e : E.obj.obj ≅ SchemeWeilDivisor.sheaf D) :
    vectorBundleDegree k E = SchemeWeilDivisor.relativeDegree (X ↘ Spec (.of k)) D := by
  rw [vectorBundleDegree_eq_eulerDegree_toInvertible]
  exact InvertibleSheaf.eulerDegree_eq_relativeDegree k hX (eqToIso (toInvertible_obj_obj X E) ≪≫ e)

section Biprod

/-- The cohomology of the direct sum `E ⊞ F` is finite-dimensional in every degree where the
cohomology of `E` and `F` is. -/
instance finiteDimensional_cohomology_biprod {s : ℕ} (E : FixedRank X r) (F : FixedRank X s)
    (i : ℕ) [FiniteDimensional k (Scheme.Modules.Cohomology E.obj.obj i)]
    [FiniteDimensional k (Scheme.Modules.Cohomology F.obj.obj i)] :
    FiniteDimensional k (Scheme.Modules.Cohomology (E.biprod F).obj.obj i) :=
  (finiteDimensional_cohomology_congr k (biprodObjIso E F) i).mpr inferInstance

/-- **The degree of a direct sum.** For vector bundles `E` and `F` of constant ranks `r` and `s`
whose cohomology in degrees `0` and `1` is finite-dimensional, `deg (E ⊞ F) = deg E + deg F`. No
vanishing of `H²` is needed, since cohomology commutes with direct sums in every degree. -/
theorem vectorBundleDegree_biprod {s : ℕ} (E : FixedRank X r) (F : FixedRank X s)
    [FiniteDimensional k (Scheme.Modules.Cohomology E.obj.obj 0)]
    [FiniteDimensional k (Scheme.Modules.Cohomology E.obj.obj 1)]
    [FiniteDimensional k (Scheme.Modules.Cohomology F.obj.obj 0)]
    [FiniteDimensional k (Scheme.Modules.Cohomology F.obj.obj 1)] :
    vectorBundleDegree k (E.biprod F) = vectorBundleDegree k E + vectorBundleDegree k F := by
  rw [vectorBundleDegree_def, vectorBundleDegree_def, vectorBundleDegree_def,
    eulerCharBelow_congr k (biprodObjIso E F) 2,
    eulerCharBelow_biprod k _ _ 2 (fun i hi ↦ by interval_cases i <;> infer_instance)
      (fun i hi ↦ by interval_cases i <;> infer_instance)]
  push_cast
  ring

/-- **The degree of a direct sum on a proper scheme.** On a proper scheme over `k`, for instance
a proper integral curve, possibly singular, `deg (E ⊞ F) = deg E + deg F` for vector bundles `E`
and `F` of constant ranks. -/
theorem vectorBundleDegree_biprod_of_isProper [IsProper (X ↘ Spec (.of k))] {s : ℕ}
    (E : FixedRank X r) (F : FixedRank X s) :
    vectorBundleDegree k (E.biprod F) = vectorBundleDegree k E + vectorBundleDegree k F := by
  have := finite_cohomology_of_isProper k E.obj.obj 0
  have := finite_cohomology_of_isProper k E.obj.obj 1
  have := finite_cohomology_of_isProper k F.obj.obj 0
  have := finite_cohomology_of_isProper k F.obj.obj 1
  exact vectorBundleDegree_biprod k E F

end Biprod

section ShortExact

variable {r₁ r₂ r₃ : ℕ} {E₁ : FixedRank X r₁} {E₂ : FixedRank X r₂} {E₃ : FixedRank X r₃}
  {f : E₁.obj.obj ⟶ E₂.obj.obj} {g : E₂.obj.obj ⟶ E₃.obj.obj} {w : f ≫ g = 0}

/-- **Additivity of the degree in short exact sequences.** For a short exact sequence
`0 ⟶ E₁ ⟶ E₂ ⟶ E₃ ⟶ 0` of vector bundles of constant ranks `r₁`, `r₂ = r₁ + r₃` and `r₃`, with
`H¹(X, E₁)`, `H⁰(X, E₂)` and `H¹(X, E₂)` finite-dimensional and `H²(X, E₁) = 0`, the degrees add
up: `deg E₂ = deg E₁ + deg E₃`. -/
theorem vectorBundleDegree_add_of_shortExact (hS : (ShortComplex.mk f g w).ShortExact)
    (hr : r₂ = r₁ + r₃) [FiniteDimensional k (Scheme.Modules.Cohomology E₁.obj.obj 1)]
    [FiniteDimensional k (Scheme.Modules.Cohomology E₂.obj.obj 0)]
    [FiniteDimensional k (Scheme.Modules.Cohomology E₂.obj.obj 1)]
    (hvan : Subsingleton (Scheme.Modules.Cohomology E₁.obj.obj 2)) :
    vectorBundleDegree k E₂ = vectorBundleDegree k E₁ + vectorBundleDegree k E₃ := by
  have h := eulerCharBelow_eq_add k hS 2
    (fun i hi hi₀ ↦ by obtain rfl : i = 1 := (by omega); infer_instance)
    (fun i hi ↦ by interval_cases i <;> infer_instance) hvan
  subst hr
  rw [vectorBundleDegree_def, vectorBundleDegree_def, vectorBundleDegree_def]
  push_cast
  linear_combination h

/-- **Additivity of the degree** (Stacks, Lemma 0AYS). On a proper scheme of dimension at most
one over `k`, possibly reducible or nonreduced, the degree is additive in every short exact sequence
`0 ⟶ E₁ ⟶ E₂ ⟶ E₃ ⟶ 0` of vector bundles of constant ranks `r₁`, `r₂ = r₁ + r₃` and `r₃`. -/
theorem vectorBundleDegree_add_of_shortExact_of_topologicalKrullDim_le_one
    [IsProper (X ↘ Spec (.of k))] (hX : topologicalKrullDim X ≤ 1)
    (hS : (ShortComplex.mk f g w).ShortExact) (hr : r₂ = r₁ + r₃) :
    vectorBundleDegree k E₂ = vectorBundleDegree k E₁ + vectorBundleDegree k E₃ := by
  have := finite_cohomology_of_isProper k E₁.obj.obj 1
  have := finite_cohomology_of_isProper k E₂.obj.obj 0
  have := finite_cohomology_of_isProper k E₂.obj.obj 1
  have : IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  have : X.IsSeparated := .of_isSeparated (X ↘ Spec (.of k))
  exact vectorBundleDegree_add_of_shortExact k hS hr
    (Scheme.Modules.subsingleton_cohomology_of_two_le_of_topologicalKrullDim_le_one _ hX 2 le_rfl)

end ShortExact

section Modification

variable {E₁ E₂ : FixedRank X r} {T : X.Modules} {f : E₁.obj.obj ⟶ E₂.obj.obj}

/-- **The degree under a modification.** For a short exact sequence `0 ⟶ E₁ ⟶ E₂ ⟶ T ⟶ 0` of
sheaves of modules in which `E₁` and `E₂` are vector bundles of the same constant rank, with
`H¹(X, E₁)`, `H⁰(X, E₂)` and `H¹(X, E₂)` finite-dimensional and `H²(X, E₁) = 0`, the degrees differ
by the Euler characteristic of the quotient: `deg E₂ = deg E₁ + χ(X, T)`. -/
theorem vectorBundleDegree_eq_add_eulerCharBelow_of_shortExact {g : E₂.obj.obj ⟶ T}
    {w : f ≫ g = 0} (hS : (ShortComplex.mk f g w).ShortExact)
    [FiniteDimensional k (Scheme.Modules.Cohomology E₁.obj.obj 1)]
    [FiniteDimensional k (Scheme.Modules.Cohomology E₂.obj.obj 0)]
    [FiniteDimensional k (Scheme.Modules.Cohomology E₂.obj.obj 1)]
    (hvan : Subsingleton (Scheme.Modules.Cohomology E₁.obj.obj 2)) :
    vectorBundleDegree k E₂ = vectorBundleDegree k E₁ + eulerCharBelow k X T 2 := by
  have h := eulerCharBelow_eq_add k hS 2
    (fun i hi hi₀ ↦ by obtain rfl : i = 1 := (by omega); infer_instance)
    (fun i hi ↦ by interval_cases i <;> infer_instance) hvan
  rw [vectorBundleDegree_def, vectorBundleDegree_def]
  linear_combination h

/-- **The degree under a modification with acyclic quotient.** For a short exact sequence
`0 ⟶ E₁ ⟶ E₂ ⟶ T ⟶ 0` of sheaves of modules in which `E₁` and `E₂` are vector bundles of the same
constant rank, with `H¹(X, E₁)` and `H⁰(X, E₂)` finite-dimensional and `H¹(X, T) = 0`, the degrees
differ by the Euler characteristic of the quotient: `deg E₂ = deg E₁ + χ(X, T)`. No vanishing of
`H²(X, E₁)` is needed. -/
theorem vectorBundleDegree_eq_add_eulerCharBelow_of_shortExact_of_subsingleton_cohomology_one
    {g : E₂.obj.obj ⟶ T} {w : f ≫ g = 0} (hS : (ShortComplex.mk f g w).ShortExact)
    [FiniteDimensional k (Scheme.Modules.Cohomology E₁.obj.obj 1)]
    [FiniteDimensional k (Scheme.Modules.Cohomology E₂.obj.obj 0)]
    (hT : Subsingleton (Scheme.Modules.Cohomology T 1)) :
    vectorBundleDegree k E₂ = vectorBundleDegree k E₁ + eulerCharBelow k X T 2 := by
  -- `H¹(X, E₂)` lies between `H¹(X, E₁)` and `H¹(X, T) = 0`.
  have : FiniteDimensional k (Scheme.Modules.Cohomology E₂.obj.obj 1) :=
    finite_cohomology_X₂ k X hS 1
  -- The connecting map `H¹(X, T) ⟶ H²(X, E₁)`, which the truncation cuts off, vanishes.
  have h := eulerCharBelow_eq_add_of_cohomologyδ_eq_zero k hS 1
    (fun i hi hi₀ ↦ by obtain rfl : i = 1 := (by omega); infer_instance)
    (fun i hi ↦ by interval_cases i <;> infer_instance)
    (LinearMap.ext fun y ↦ by rw [hT.elim y 0, map_zero, LinearMap.zero_apply])
  rw [vectorBundleDegree_def, vectorBundleDegree_def]
  linear_combination h

/-- **The degree of an elementary modification.** If `E₁` is the kernel of a surjection
`E₂ ⟶ κ(x)ₓ` from a vector bundle onto the skyscraper sheaf of the residue field at a point `x`,
and `E₁` is again a vector bundle of the same constant rank, then
`deg E₂ = deg E₁ + [κ(x) : k]`, given finite-dimensional `H¹(X, E₁)` and `H⁰(X, E₂)`. No vanishing
of `H²(X, E₁)` is needed, as `H¹(X, κ(x)ₓ) = 0`. -/
theorem vectorBundleDegree_elementaryModification {x : X}
    {g : E₂.obj.obj ⟶ Scheme.skyscraperResidueField x} {w : f ≫ g = 0}
    (hS : (ShortComplex.mk f g w).ShortExact)
    [FiniteDimensional k (Scheme.Modules.Cohomology E₁.obj.obj 1)]
    [FiniteDimensional k (Scheme.Modules.Cohomology E₂.obj.obj 0)] :
    vectorBundleDegree k E₂ = vectorBundleDegree k E₁ + (X ↘ Spec (.of k)).residueDegree x := by
  rw [← Scheme.eulerCharBelow_skyscraperResidueField k x]
  exact vectorBundleDegree_eq_add_eulerCharBelow_of_shortExact_of_subsingleton_cohomology_one k hS
    inferInstance

/-- **The degree of an elementary modification on a proper scheme.** On a scheme `X` proper over
`k`, of any dimension and possibly reducible or nonreduced, if `E₁` is the kernel of a surjection
`E₂ ⟶ κ(x)ₓ` from a vector bundle onto the skyscraper sheaf of the residue field at a point `x`,
and `E₁` is again a vector bundle of the same constant rank, then
`deg E₂ = deg E₁ + [κ(x) : k]`. -/
theorem vectorBundleDegree_elementaryModification_of_isProper [IsProper (X ↘ Spec (.of k))]
    {x : X} {g : E₂.obj.obj ⟶ Scheme.skyscraperResidueField x} {w : f ≫ g = 0}
    (hS : (ShortComplex.mk f g w).ShortExact) :
    vectorBundleDegree k E₂ = vectorBundleDegree k E₁ + (X ↘ Spec (.of k)).residueDegree x := by
  have := finite_cohomology_of_isProper k E₁.obj.obj 1
  have := finite_cohomology_of_isProper k E₂.obj.obj 0
  exact vectorBundleDegree_elementaryModification k hS

/-- **The degree under a modification** on a proper scheme `X` of dimension at most one over `k`,
possibly reducible or nonreduced. For every short exact sequence `0 ⟶ E₁ ⟶ E₂ ⟶ T ⟶ 0` of sheaves
of modules in which `E₁` and `E₂` are vector bundles of the same constant rank,
`deg E₂ = deg E₁ + χ(X, T)`. -/
theorem vectorBundleDegree_eq_add_eulerCharBelow_of_shortExact_of_topologicalKrullDim_le_one
    [IsProper (X ↘ Spec (.of k))] (hX : topologicalKrullDim X ≤ 1) {g : E₂.obj.obj ⟶ T}
    {w : f ≫ g = 0} (hS : (ShortComplex.mk f g w).ShortExact) :
    vectorBundleDegree k E₂ = vectorBundleDegree k E₁ + eulerCharBelow k X T 2 := by
  have := finite_cohomology_of_isProper k E₁.obj.obj 1
  have := finite_cohomology_of_isProper k E₂.obj.obj 0
  have := finite_cohomology_of_isProper k E₂.obj.obj 1
  have : IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  have : X.IsSeparated := .of_isSeparated (X ↘ Spec (.of k))
  exact vectorBundleDegree_eq_add_eulerCharBelow_of_shortExact k hS
    (subsingleton_cohomology_of_two_le_of_topologicalKrullDim_le_one _ hX 2 le_rfl)

open MonoidalCategory in
/-- Tensoring a modification `0 ⟶ E₁ ⟶ E₂ ⟶ T ⟶ 0` of vector bundles of the same constant rank
with a vector bundle `V` changes the degree by the Euler characteristic of `V ⊗ T`. -/
private theorem vectorBundleDegree_tensor_eq_add_eulerCharBelow_tensor_of_shortExact
    {g : E₂.obj.obj ⟶ T} {w : f ≫ g = 0} (hS : (ShortComplex.mk f g w).ShortExact) {s : ℕ}
    (V : FixedRank X s)
    [FiniteDimensional k (Scheme.Modules.Cohomology (V.tensor E₁).obj.obj 1)]
    [FiniteDimensional k (Scheme.Modules.Cohomology (V.tensor E₂).obj.obj 0)]
    [FiniteDimensional k (Scheme.Modules.Cohomology (V.tensor E₂).obj.obj 1)]
    (hvan : Subsingleton (Scheme.Modules.Cohomology (V.tensor E₁).obj.obj 2)) :
    vectorBundleDegree k (V.tensor E₂) = vectorBundleDegree k (V.tensor E₁) +
      eulerCharBelow k X (V.obj.obj ⊗ T) 2 := by
  -- Tensoring with `V` keeps the sequence exact; identifying its first two terms with the
  -- underlying sheaves of `V.tensor E₁` and `V.tensor E₂` makes it a modification of bundles.
  have hS' := Scheme.Modules.shortExact_map_tensorLeft V.obj.obj hS
  have e₁ := tensor_obj_obj V E₁
  have e₂ := tensor_obj_obj V E₂
  exact vectorBundleDegree_eq_add_eulerCharBelow_of_shortExact k
    (f := eqToHom e₁ ≫ V.obj.obj ◁ f ≫ eqToHom e₂.symm) (g := eqToHom e₂ ≫ V.obj.obj ◁ g)
    (w := by simpa using ((ShortComplex.mk f g w).map (tensorLeft V.obj.obj)).zero)
    (ShortComplex.shortExact_of_iso (ShortComplex.isoMk (eqToIso e₁.symm) (eqToIso e₂.symm)
      (Iso.refl (V.obj.obj ⊗ T))) hS') hvan

/-- **Tensoring a modification with a vector bundle.** Let `0 ⟶ E₁ ⟶ E₂ ⟶ ι_* G ⟶ 0` be a short
exact sequence in which `E₁` and `E₂` are vector bundles of the same constant rank and the quotient
is the direct image of a sheaf `G` along a morphism `ι : Z ⟶ X` from an affine scheme with finitely
many closed points, for instance a closed subscheme finite over `k`. Let `V` be a vector bundle of
constant rank `s` such that `H¹(X, V ⊗ E₁)`, `H⁰(X, V ⊗ E₂)` and `H¹(X, V ⊗ E₂)` are
finite-dimensional and `H²(X, V ⊗ E₁) = 0`. Then `deg (V ⊗ E₂) = deg (V ⊗ E₁) + s · χ(X, ι_* G)`. -/
theorem vectorBundleDegree_tensor_eq_add_mul_eulerCharBelow_of_shortExact {Z : Scheme.{u}}
    [IsAffine Z] [Finite (MaximalSpectrum Γ(Z, ⊤))] {ι : Z ⟶ X} {G : Z.Modules}
    {g : E₂.obj.obj ⟶ (Scheme.Modules.pushforward ι).obj G} {w : f ≫ g = 0}
    (hS : (ShortComplex.mk f g w).ShortExact) {s : ℕ} (V : FixedRank X s)
    [FiniteDimensional k (Scheme.Modules.Cohomology (V.tensor E₁).obj.obj 1)]
    [FiniteDimensional k (Scheme.Modules.Cohomology (V.tensor E₂).obj.obj 0)]
    [FiniteDimensional k (Scheme.Modules.Cohomology (V.tensor E₂).obj.obj 1)]
    (hvan : Subsingleton (Scheme.Modules.Cohomology (V.tensor E₁).obj.obj 2)) :
    vectorBundleDegree k (V.tensor E₂) = vectorBundleDegree k (V.tensor E₁) +
      s * eulerCharBelow k X ((Scheme.Modules.pushforward ι).obj G) 2 := by
  rw [← Scheme.Hom.eulerCharBelow_tensor_pushforward ι k V G 2]
  exact vectorBundleDegree_tensor_eq_add_eulerCharBelow_tensor_of_shortExact k hS V hvan

/-- **Tensoring a modification with finitely supported cokernel.** Let `X` be locally of finite
type over `k` and `0 ⟶ E₁ ⟶ E₂ ⟶ T ⟶ 0` a short exact sequence in which `E₁` and `E₂` are vector
bundles of the same constant rank and the quotient `T` is supported on finitely many points. Let
`V` be a vector bundle of constant rank `s` such that `H¹(X, V ⊗ E₁)`, `H⁰(X, V ⊗ E₂)` and
`H¹(X, V ⊗ E₂)` are finite-dimensional and `H²(X, V ⊗ E₁) = 0`. Then
`deg (V ⊗ E₂) = deg (V ⊗ E₁) + s · χ(X, T)`. -/
theorem vectorBundleDegree_tensor_eq_add_mul_eulerCharBelow_of_shortExact_of_finite_support
    [LocallyOfFiniteType (X ↘ Spec (.of k))] {g : E₂.obj.obj ⟶ T} {w : f ≫ g = 0}
    (hS : (ShortComplex.mk f g w).ShortExact)
    (hT : {x : X | Nontrivial (T.presheaf.stalk x)}.Finite) {s : ℕ} (V : FixedRank X s)
    [FiniteDimensional k (Scheme.Modules.Cohomology (V.tensor E₁).obj.obj 1)]
    [FiniteDimensional k (Scheme.Modules.Cohomology (V.tensor E₂).obj.obj 0)]
    [FiniteDimensional k (Scheme.Modules.Cohomology (V.tensor E₂).obj.obj 1)]
    (hvan : Subsingleton (Scheme.Modules.Cohomology (V.tensor E₁).obj.obj 2)) :
    vectorBundleDegree k (V.tensor E₂) = vectorBundleDegree k (V.tensor E₁) +
      s * eulerCharBelow k X T 2 := by
  -- The quotient `T` is the cokernel of `f`, hence quasi-coherent and of finite type.
  have : T.IsQuasicoherent := (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso
    (colimit.isoColimitCocone ⟨_, hS.gIsCokernel⟩) (Scheme.Modules.isQuasicoherent_cokernel f)
  have : Epi g := hS.epi_g
  have : T.IsFiniteType := Scheme.Modules.isFiniteType_of_epi g
  rw [← Scheme.Modules.eulerCharBelow_tensor_of_finite_support k V T hT 2]
  exact vectorBundleDegree_tensor_eq_add_eulerCharBelow_tensor_of_shortExact k hS V hvan

/-- **Tensoring a modification with a vector bundle** on a proper scheme `X` of dimension at most
one over `k`, possibly reducible or nonreduced. Let `0 ⟶ E₁ ⟶ E₂ ⟶ T ⟶ 0` be a short exact
sequence in which `E₁` and `E₂` are vector bundles of the same constant rank. Then for every vector
bundle `V` of constant rank `s`, `deg (V ⊗ E₂) = deg (V ⊗ E₁) + s · χ(X, T)`. The quotient `T` is
supported on finitely many points, as it vanishes at the generic points of `X`
(`FiniteLocallyFreeSheaf.finite_setOf_nontrivial_stalk_cokernel`). Together with
`deg E₂ = deg E₁ + χ(X, T)`, this says that `deg (V ⊗ E) - s · deg E` is unchanged by such a
modification of `E`. -/
theorem
  vectorBundleDegree_tensor_eq_add_mul_eulerCharBelow_of_shortExact_of_topologicalKrullDim_le_one
    [IsProper (X ↘ Spec (.of k))] (hX : topologicalKrullDim X ≤ 1) {g : E₂.obj.obj ⟶ T}
    {w : f ≫ g = 0} (hS : (ShortComplex.mk f g w).ShortExact) {s : ℕ} (V : FixedRank X s) :
    vectorBundleDegree k (V.tensor E₂) = vectorBundleDegree k (V.tensor E₁) +
      s * eulerCharBelow k X T 2 := by
  have := finite_cohomology_of_isProper k (V.tensor E₁).obj.obj 1
  have := finite_cohomology_of_isProper k (V.tensor E₂).obj.obj 0
  have := finite_cohomology_of_isProper k (V.tensor E₂).obj.obj 1
  have : IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  have : X.IsSeparated := .of_isSeparated (X ↘ Spec (.of k))
  -- `T` is the cokernel of the monomorphism `f` of vector bundles of the same rank, so it has
  -- finite support.
  have : Mono (ObjectProperty.homMk f : E₁.obj ⟶ E₂.obj).hom := hS.mono_f
  have hf := FiniteLocallyFreeSheaf.finite_setOf_nontrivial_stalk_cokernel hX
    (ObjectProperty.homMk f) fun x _ ↦ (E₁.rank_apply x).trans (E₂.rank_apply x).symm
  let e : cokernel f ≅ T := colimit.isoColimitCocone ⟨_, hS.gIsCokernel⟩
  exact vectorBundleDegree_tensor_eq_add_mul_eulerCharBelow_of_shortExact_of_finite_support k hS
    (hf.subset (Scheme.Modules.Hom.setOf_nontrivial_stalk_subset_of_epi e.hom))
    V (subsingleton_cohomology_of_two_le_of_topologicalKrullDim_le_one _ hX 2 le_rfl)

end Modification

section BaseChange

variable {k} {K : Type u} [Field K] [Algebra k K] {Y : Scheme.{u}} [Y.Over (Spec (.of K))]
  {g : Y ⟶ X}

/-- **The degree is invariant under extension of the ground field.** For a field extension
`K / k`, presented as a pullback square `Y = X ×_k K` with projection `g : Y ⟶ X`, the pullback
`g^* E` of a vector bundle `E` of constant rank `r` has the same degree over `K` as `E` has over
`k`. The scheme `X` need only be quasi-compact and quasi-separated, for instance proper over `k`;
it need not be a curve, irreducible or geometrically connected. -/
theorem vectorBundleDegree_baseChange
    (H : IsPullback g (Y ↘ Spec (.of K)) (X ↘ Spec (.of k))
      (Spec.map (CommRingCat.ofHom (algebraMap k K))))
    [CompactSpace X] [QuasiSeparatedSpace X] (E : FixedRank X r) :
    vectorBundleDegree K ((pullback g).obj E) = vectorBundleDegree k E := by
  -- The pullback of the structure sheaf `𝒪_X` is the structure sheaf `𝒪_Y`.
  let e := InvertibleSheaf.pullbackTrivialObjIso g
  rw [vectorBundleDegree_def, vectorBundleDegree_def, pullback_obj_obj,
    FiniteLocallyFreeSheaf.pullback_obj_obj, ← eulerCharBelow_congr K e 2,
    eulerCharBelow_pullback_eq_of_isPullback H, eulerCharBelow_pullback_eq_of_isPullback H]

end BaseChange

section Pullback

variable {Y : Scheme.{u}} [Y.Over (Spec (.of k))] {f : X ⟶ Y} [f.IsOver (Spec (.of k))]
  [IsFinite f] [Flat f]
  [FiniteDimensional k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 0)]
  [FiniteDimensional k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 1)]
  [IsIntegral Y] [IsProper (Y ↘ Spec (.of k))] [RelativeDimensionLE 1 (Y ↘ Spec (.of k))]
  [FiniteDimensional k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial Y).obj 0)]
  [FiniteDimensional k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial Y).obj 1)]

/-- **The degree of a rank-one bundle under finite flat pullback.** Let `f : X ⟶ Y` be a finite
flat morphism of schemes over `k` of constant rank `d`, where `Y` is an integral scheme proper over
`k` with fibres of dimension at most one, and the structure sheaves of `X` and `Y` have
finite-dimensional `H⁰` and `H¹`. Then `deg f^* E = d · deg E` for every vector bundle `E` of rank
one on `Y`. -/
theorem vectorBundleDegree_pullback_of_finrank_eq {d : ℕ} (hf : ∀ y, f.finrank y = d)
    (E : FixedRank Y 1) :
    vectorBundleDegree k ((pullback f).obj E) = d * vectorBundleDegree k E := by
  -- Both line bundles have underlying sheaf `f^* E`.
  have hpull : LineBundleClass.mk ((toInvertible X).obj ((pullback f).obj E)) =
      LineBundleClass.pullback f (LineBundleClass.mk ((toInvertible Y).obj E)) := by
    rw [LineBundleClass.pullback_mk]
    exact LineBundleClass.mk_eq_mk_iff.mpr ⟨eqToIso (by simp only [toInvertible_obj_obj,
      pullback_obj_obj, FiniteLocallyFreeSheaf.pullback_obj_obj, InvertibleSheaf.pullback_obj_obj])⟩
  simpa only [vectorBundleDegree_eq_eulerDegree_toInvertible, ← LineBundleClass.eulerDegree_mk,
    hpull] using LineBundleClass.eulerDegree_pullback_of_finrank_eq k f hf _

/-- **The degree of a rank-one bundle under pullback along a finite flat dominant morphism.** Let
`f : X ⟶ Y` be a finite flat dominant morphism of integral schemes over `k`, where `Y` is proper
over `k` with fibres of dimension at most one, and the structure sheaves of `X` and `Y` have
finite-dimensional `H⁰` and `H¹`. Then `deg f^* E = [K(X) : f^* K(Y)] · deg E` for every vector
bundle `E` of rank one on `Y`. -/
theorem vectorBundleDegree_pullback_eq_finrank_functionField_mul [IsIntegral X] [IsDominant f]
    (E : FixedRank Y 1) :
    vectorBundleDegree k ((pullback f).obj E) =
      Module.finrank f.functionFieldMap.hom.fieldRange X.functionField * vectorBundleDegree k E :=
  vectorBundleDegree_pullback_of_finrank_eq k f.finrank_eq_finrank_fieldRange_functionFieldMap E

end Pullback

section Twist

/-- **Twisting by `𝒪_X(-D)` lowers the degree by `r · deg D`.** Let `I ⊆ 𝒪_X` be the ideal sheaf
of an effective Cartier divisor `D` finite over `k`, so that `I = 𝒪_X(-D)` is a line bundle, and let
`E` be a vector bundle of constant rank `r` with `H⁰(X, E)` and `H¹(X, E)` finite-dimensional. Then
`deg (E ⊗ 𝒪_X(-D)) = deg E - r · dim_k Γ(D, 𝒪_D)`, the dimension being written as the rank of
`D ⟶ Spec k` at the point `s`. No integrality, properness or regularity of `X` is needed. -/
theorem vectorBundleDegree_twist_toInvertibleSheaf {I : X.IdealSheafData}
    (hI : I.IsEffectiveCartier) [IsFinite (I.subschemeι ≫ X ↘ Spec (.of k))] (E : FixedRank X r)
    [FiniteDimensional k (Scheme.Modules.Cohomology E.obj.obj 0)]
    [FiniteDimensional k (Scheme.Modules.Cohomology E.obj.obj 1)] (s : Spec (.of k)) :
    vectorBundleDegree k (E.twist hI.toInvertibleSheaf) =
      vectorBundleDegree k E - r * (I.subschemeι ≫ X ↘ Spec (.of k)).finrank s := by
  rw [vectorBundleDegree_def, vectorBundleDegree_def, twist_obj_obj,
    Scheme.IdealSheafData.IsEffectiveCartier.toInvertibleSheaf_obj,
    Scheme.IdealSheafData.eulerCharBelow_tensor_sheaf k I E s]
  ring

/-- **Twisting by `𝒪_X(D)` raises the degree by `r · deg D`.** Let `I ⊆ 𝒪_X` be the ideal sheaf
`𝒪_X(-D)` of an effective Cartier divisor `D` finite over `k`, let `L` be a line bundle whose class
is inverse to that of `𝒪_X(-D)`, so that `L ≅ 𝒪_X(D)`, and let `E` be a vector bundle of constant
rank `r` with `H⁰(X, E)` and `H¹(X, E)` finite-dimensional. Then
`deg (E ⊗ 𝒪_X(D)) = deg E + r · dim_k Γ(D, 𝒪_D)`, the dimension being written as the rank of
`D ⟶ Spec k` at the point `s`. No integrality, properness or regularity of `X` is needed. -/
theorem vectorBundleDegree_twist_of_isEffectiveCartier {I : X.IdealSheafData}
    (hI : I.IsEffectiveCartier) [IsFinite (I.subschemeι ≫ X ↘ Spec (.of k))] (E : FixedRank X r)
    [FiniteDimensional k (Scheme.Modules.Cohomology E.obj.obj 0)]
    [FiniteDimensional k (Scheme.Modules.Cohomology E.obj.obj 1)] {L : InvertibleSheaf X}
    (hL : LineBundleClass.mk L = (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹) (s : Spec (.of k)) :
    vectorBundleDegree k (E.twist L) =
      vectorBundleDegree k E + r * (I.subschemeι ≫ X ↘ Spec (.of k)).finrank s := by
  -- `L ⊗ 𝒪_X(-D)` is trivial, so twisting `E ⊗ L` back by `𝒪_X(-D)` recovers `E`.
  obtain ⟨e⟩ := LineBundleClass.mk_eq_mk_iff.mp
    (show LineBundleClass.mk (InvertibleSheaf.tensorProduct L hI.toInvertibleSheaf) =
        LineBundleClass.mk (InvertibleSheaf.trivial X) by
      rw [LineBundleClass.mk_tensorProduct, hL, inv_mul_cancel, LineBundleClass.mk_trivial])
  let φ : ((E.twist L).twist hI.toInvertibleSheaf).obj.obj ≅ E.obj.obj :=
    (Scheme.Modules.isFiniteLocallyFree X).ι.mapIso ((toFiniteLocallyFree X r).mapIso
      (twistTensorProductIso E L _ ≪≫ twistCongr (Iso.refl E) (ObjectProperty.isoMk _ e) ≪≫
        twistTrivialIso E))
  -- Hence `E ⊗ L` has finite-dimensional `H⁰` and `H¹`, as `(E ⊗ L) ⊗ 𝒪_X(-D) ≅ E` has.
  have hfin : ∀ i < 2, FiniteDimensional k
      (Scheme.Modules.Cohomology (E.twist L).obj.obj i) := by
    refine (I.finiteDimensional_cohomology_tensor_sheaf_iff (E := E.twist L)).mp fun i hi ↦ ?_
    rw [← Scheme.IdealSheafData.IsEffectiveCartier.toInvertibleSheaf_obj hI, ← twist_obj_obj,
      finiteDimensional_cohomology_congr k φ i]
    interval_cases i <;> infer_instance
  have := hfin 0 (by norm_num)
  have := hfin 1 (by norm_num)
  have h := vectorBundleDegree_twist_toInvertibleSheaf k hI (E.twist L) s
  rw [vectorBundleDegree_congr k φ] at h
  linear_combination -h

/-- **Twisting by `𝒪_X(D)` on a proper scheme of dimension at most one.** On a scheme `X` proper
over `k` of dimension at most one, possibly reducible or nonreduced, let `D` be an effective Cartier
divisor with ideal sheaf `I = 𝒪_X(-D)` and `L ≅ 𝒪_X(D)` a line bundle whose class is inverse to that
of `𝒪_X(-D)`. Then `deg (E ⊗ 𝒪_X(D)) = deg E + r · dim_k Γ(D, 𝒪_D)` for every vector bundle `E` of
constant rank `r`, the dimension being written as the rank of `D ⟶ Spec k` at the point `s`. -/
theorem vectorBundleDegree_twist_of_isEffectiveCartier_of_topologicalKrullDim_le_one
    [IsProper (X ↘ Spec (.of k))] (hX : topologicalKrullDim X ≤ 1) {I : X.IdealSheafData}
    (hI : I.IsEffectiveCartier) (E : FixedRank X r) {L : InvertibleSheaf X}
    (hL : LineBundleClass.mk L = (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹) (s : Spec (.of k)) :
    vectorBundleDegree k (E.twist L) =
      vectorBundleDegree k E + r * (I.subschemeι ≫ X ↘ Spec (.of k)).finrank s := by
  have : RelativeDimensionLE 1 (X ↘ Spec (.of k)) := (relativeDimensionLE_iff_of_field _).mpr hX
  have : IsFinite (I.subschemeι ≫ X ↘ Spec (.of k)) := hI.isFinite_subschemeι_comp
  have := finite_cohomology_of_isProper k E.obj.obj 0
  have := finite_cohomology_of_isProper k E.obj.obj 1
  exact vectorBundleDegree_twist_of_isEffectiveCartier k hI E hL s

/-- **Twisting by a difference of effective divisors.** On an integral scheme, if a line bundle `L`
has class `[L] = [𝒪_X(D₁)] [𝒪_X(D₂)]⁻¹` with `D₁` and `D₂` effective Cartier divisors, then
`(E ⊗ L) ⊗ 𝒪_X(-D₁) ≅ E ⊗ 𝒪_X(-D₂)` for every vector bundle `E` of constant rank, since
`[L] [𝒪_X(-D₁)] = [𝒪_X(-D₂)]`. -/
theorem nonempty_twist_twist_iso_twist [IsIntegral X] {D₁ D₂ : Scheme.CartierDivisor X}
    (hD₁ : D₁.IsEffective) (hD₂ : D₂.IsEffective) {L : InvertibleSheaf X}
    (hD : D₁.toLineBundleClass * D₂.toLineBundleClass⁻¹ = LineBundleClass.mk L)
    (E : FixedRank X r) :
    Nonempty ((E.twist L).twist hD₁.isEffectiveCartier_sectionsIdealSheaf.toInvertibleSheaf ≅
      E.twist hD₂.isEffectiveCartier_sectionsIdealSheaf.toInvertibleSheaf) := by
  -- `L ⊗ 𝒪_X(-D₁) ≅ 𝒪_X(-D₂)`, since `[L] [𝒪_X(D₁)]⁻¹ = [𝒪_X(D₂)]⁻¹`.
  obtain ⟨e⟩ := LineBundleClass.mk_eq_mk_iff.mp
    (show LineBundleClass.mk (InvertibleSheaf.tensorProduct L
          hD₁.isEffectiveCartier_sectionsIdealSheaf.toInvertibleSheaf) =
        LineBundleClass.mk hD₂.isEffectiveCartier_sectionsIdealSheaf.toInvertibleSheaf by
      rw [LineBundleClass.mk_tensorProduct, hD₁.mk_toInvertibleSheaf_sectionsIdealSheaf,
        hD₂.mk_toInvertibleSheaf_sectionsIdealSheaf, ← hD, mul_right_comm, mul_inv_cancel, one_mul])
  exact ⟨twistTensorProductIso E L _ ≪≫ twistCongr (Iso.refl E) (ObjectProperty.isoMk _ e)⟩

open MonoidalCategory in
/-- **An invariant unchanged along monomorphisms is constant.** On a Noetherian integral scheme of
dimension at most one, a function on vector bundles of constant rank `r` taking the same value at
the source and the target of every monomorphism takes the value of `𝒪_X^r` everywhere. Some twist
`E ⊗ L` contains `𝒪_X^r` (`FixedRank.exists_mono_free_twist_finite_support`), and writing
`[L] = [𝒪_X(D₁)] [𝒪_X(D₂)]⁻¹` with `D₁` and `D₂` effective, `E(-D₂) ≅ (E ⊗ L)(-D₁)` is a subsheaf
of both `E` and `E ⊗ L`. -/
theorem apply_eq_apply_free_of_forall_mono [IsIntegral X] [IsNoetherian X]
    (hX : ∀ x : X, coheight x ≤ 1) {α : Sort*} (D : FixedRank X r → α)
    (hD : ∀ ⦃E F : FixedRank X r⦄ (φ : E ⟶ F), Mono φ.hom.hom → D E = D F)
    (E : FixedRank X r) : D E = D (free X r) := by
  -- `D` is unchanged along the inclusions `F(-D) ⟶ F` for effective Cartier divisors.
  have htwist (F : FixedRank X r) {I : X.IdealSheafData} (hI : I.IsEffectiveCartier) :
      D (F.twist hI.toInvertibleSheaf) = D F := by
    have h : (F.twist hI.toInvertibleSheaf).obj.obj = F.obj.obj ⊗ I.sheaf := by
      rw [twist_obj_obj, Scheme.IdealSheafData.IsEffectiveCartier.toInvertibleSheaf_obj]
    refine hD (ObjectProperty.homMk (ObjectProperty.homMk
      (eqToHom h ≫ I.tensorSheafι F.obj.obj))) ?_
    rw [ObjectProperty.homMk_hom, ObjectProperty.homMk_hom]
    infer_instance
  obtain ⟨L, ψ, _, -⟩ := E.exists_mono_free_twist_finite_support hX
  obtain ⟨D₁, D₂, hD₁, hD₂, hD₁₂⟩ :=
    Scheme.CartierDivisor.exists_isEffective_toLineBundleClass_mul_inv_eq hX (LineBundleClass.mk L)
  obtain ⟨e⟩ := nonempty_twist_twist_iso_twist hD₁ hD₂ hD₁₂ E
  have : IsIso e.hom.hom.hom := by
    rw [← ObjectProperty.ι_map, ← ObjectProperty.ι_map]
    infer_instance
  have : Mono (ObjectProperty.homMk (ObjectProperty.homMk ψ) : free X r ⟶ E.twist L).hom.hom := by
    rw [ObjectProperty.homMk_hom, ObjectProperty.homMk_hom]
    infer_instance
  rw [← htwist E hD₂.isEffectiveCartier_sectionsIdealSheaf, ← hD e.hom inferInstance,
    htwist _ hD₁.isEffectiveCartier_sectionsIdealSheaf,
    hD (ObjectProperty.homMk (ObjectProperty.homMk ψ)) inferInstance]

section Curve

variable [IsIntegral X] [IsProper (X ↘ Spec (.of k))] [RelativeDimensionLE 1 (X ↘ Spec (.of k))]

/-- **Twisting by an effective divisor.** On an integral scheme `X`, proper over `k` with fibres of
dimension at most one, let `D` be an effective Cartier divisor and `E` a vector bundle of constant
rank `r`. Then `deg E(D) = deg E + r · deg D`, where `E(D) = E ⊗ 𝒪_X(D)` and `deg D` is
`dim_k Γ(D, 𝒪_D)`, the rank of `D ⟶ Spec k` at the point `s`. -/
theorem vectorBundleDegree_twist_of_isEffective {D : Scheme.CartierDivisor X} (hD : D.IsEffective)
    (E : FixedRank X r) {L : InvertibleSheaf X} (hL : LineBundleClass.mk L = D.toLineBundleClass)
    (s : Spec (.of k)) :
    vectorBundleDegree k (E.twist L) = vectorBundleDegree k E +
      r * (hD.sectionsIdealSheaf.subschemeι ≫ X ↘ Spec (.of k)).finrank s :=
  vectorBundleDegree_twist_of_isEffectiveCartier_of_topologicalKrullDim_le_one k
    ((relativeDimensionLE_iff_of_field (X ↘ Spec (.of k))).mp inferInstance)
    hD.isEffectiveCartier_sectionsIdealSheaf E
    (by rw [hL, hD.mk_toInvertibleSheaf_sectionsIdealSheaf, inv_inv]) s

end Curve

end Twist

section Tensor

/-- **The degree of a vector bundle tensored with a trivial bundle.** For a vector bundle `V` of
constant rank, `deg (V ⊗ 𝒪_X^r) = r · deg V`, with no hypothesis on `X`: both sides are computed
from `V ⊗ 𝒪_X^r ≅ V^{⊕r}` and `χ(X, V^{⊕r}) = r · χ(X, V)`. -/
theorem vectorBundleDegree_tensor_free {s : ℕ} (V : FixedRank X s) :
    vectorBundleDegree k (V.tensor (free X r)) = r * vectorBundleDegree k V := by
  have : HasFiniteBiproducts X.Modules := Abelian.hasFiniteBiproducts
  have : HasBiproduct (C := X.Modules) fun _ : ULift.{u} (Fin r) ↦ V.obj.obj :=
    HasBiproduct.of_hasCoproduct _
  let e : (V.tensor (free X r)).obj.obj ≅ ⨁ fun _ : Fin r ↦ V.obj.obj :=
    -- `X.ringCatSheaf` and `TauCeti.SheafOfModules.ringCatSheaf X.sheaf` are definitionally equal.
    eqToIso (by rw [tensor_obj_obj, free_obj, FiniteLocallyFreeSheaf.free_obj]; rfl) ≪≫
      (V.obj.obj.biproductConstIsoTensorFree (R := X.sheaf) (ULift.{u} (Fin r))).symm ≪≫
      biproduct.whiskerEquiv (f := fun _ : ULift.{u} (Fin r) ↦ V.obj.obj)
        (g := fun _ : Fin r ↦ V.obj.obj) Equiv.ulift fun _ ↦ Iso.refl _
  rw [vectorBundleDegree_def, vectorBundleDegree_def, eulerCharBelow_congr k e,
    eulerCharBelow_biproduct_const, Fintype.card_fin]
  push_cast
  ring

open MonoidalCategory in
/-- **Twisting a coherent sheaf with a frame by a vector bundle.** On a scheme `X` proper over `k`,
let `E` be a vector bundle of constant rank `r` and `M` a coherent sheaf whose sections over an
affine open `D` with finite complement have a basis over `Γ(X, D)` indexed by `Fin m`. Then
`χ(X, E ⊗ M) = m · deg E + r · χ(X, M)`. -/
theorem eulerCharBelow_tensor_eq_mul_vectorBundleDegree_add_of_basis
    [IsProper (X ↘ Spec (.of k))] (E : FixedRank X r) (M : X.Modules) [M.IsFinitePresentation]
    {D : X.Opens} (hD : IsAffineOpen D) (hfin : (D : Set X)ᶜ.Finite) {m : ℕ}
    (b : Module.Basis (Fin m) Γ(X, D) Γ(M, D)) :
    eulerCharBelow k X (E.obj.obj ⊗ M) 2 =
      m * vectorBundleDegree k E + r * eulerCharBelow k X M 2 := by
  have : IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  have hroof := M.exists_roof_free_of_basis hD b
  rw [show SheafOfModules.free (R := X.ringCatSheaf) (ULift.{u} (Fin m)) = (free X m).obj.obj by
    rw [free_obj, FiniteLocallyFreeSheaf.free_obj]] at hroof
  obtain ⟨G, _, ψ₁, ψ₂, h⟩ := hroof
  -- `χ(E ⊗ M) - r · χ(M) = χ(E ⊗ 𝒪_X^m) - r · χ(𝒪_X^m)`, both being `χ(E ⊗ G) - r · χ(G)`.
  have e₁ := eulerCharBelow_tensor_sub_mul_eq_of_finite k E ψ₁
    (hfin.subset fun x hx hxD ↦ hx (h x hxD).1) 0
  have e₂ := eulerCharBelow_tensor_sub_mul_eq_of_finite k E ψ₂
    (hfin.subset fun x hx hxD ↦ hx (h x hxD).2) 0
  have h₃ := vectorBundleDegree_tensor_free k (r := m) E
  have h₄ := vectorBundleDegree_free k X m
  rw [vectorBundleDegree_def k (E.tensor _), vectorBundleDegree_def k E, tensor_obj_obj] at h₃
  rw [vectorBundleDegree_def] at h₄
  rw [vectorBundleDegree_def k E]
  push_cast at h₃ ⊢
  linear_combination e₂ - e₁ + h₃ - (r : ℤ) * h₄

open MonoidalCategory in
/-- **The Euler characteristic of a coherent sheaf twisted by a vector bundle** (Stacks,
Lemma 0AYV). On an integral scheme `X` proper over `k` of dimension at most one, possibly
singular, let `E` be a vector bundle of constant rank `r` and `M` a coherent sheaf whose stalk at
the generic point has dimension `m` over the function field. Then
`χ(X, E ⊗ M) = m · deg E + r · χ(X, M)`. -/
theorem eulerCharBelow_tensor_eq_finrank_mul_vectorBundleDegree_add [IsIntegral X]
    [IsProper (X ↘ Spec (.of k))] (hX : topologicalKrullDim X ≤ 1) (E : FixedRank X r)
    (M : X.Modules) [M.IsFinitePresentation] :
    eulerCharBelow k X (E.obj.obj ⊗ M) 2 =
      Module.finrank X.functionField (M.presheaf.stalk (genericPoint X)) *
        vectorBundleDegree k E + r * eulerCharBelow k X M 2 := by
  have : IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  obtain ⟨D, m, hD, hη, hfin, ⟨b⟩⟩ := M.exists_isAffineOpen_finite_compl_basis hX
  rw [M.finrank_stalk_of_basis ⟨_, hη⟩ hD b, Nat.card_fin]
  exact eulerCharBelow_tensor_eq_mul_vectorBundleDegree_add_of_basis k E M hD hfin b

/-- **The degree of a tensor product of vector bundles** (Stacks, Lemma 0AYX). On a proper scheme
`X` of dimension at most one over `k`, possibly singular, reducible or nonreduced, for vector
bundles `V` and `E` of constant ranks `s` and `r`, `deg (V ⊗ E) = r · deg V + s · deg E`. -/
theorem vectorBundleDegree_tensor [IsProper (X ↘ Spec (.of k))] (hX : topologicalKrullDim X ≤ 1)
    {s : ℕ} (V : FixedRank X s) (E : FixedRank X r) :
    vectorBundleDegree k (V.tensor E) =
      r * vectorBundleDegree k V + s * vectorBundleDegree k E := by
  have : IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  obtain ⟨D, hD, hfin, ⟨b⟩⟩ := E.exists_isAffineOpen_finite_compl_basis hX
  have h := eulerCharBelow_tensor_eq_mul_vectorBundleDegree_add_of_basis k V E.obj.obj hD hfin b
  rw [vectorBundleDegree_def k (V.tensor E), vectorBundleDegree_def k E, tensor_obj_obj, h]
  push_cast
  ring

/-- **Twisting by a line bundle.** On a proper scheme `X` of dimension at most one over `k`,
possibly singular, reducible or nonreduced, let `E` be a vector bundle of constant rank `r`. Then
for every line bundle `L`, `deg (E ⊗ L) = deg E + r · deg L`. This is the case of rank-one `V` of
`deg (E ⊗ V) = r · deg V + rank V · deg E` (`FixedRank.vectorBundleDegree_tensor`). -/
theorem vectorBundleDegree_twist [IsProper (X ↘ Spec (.of k))] (hX : topologicalKrullDim X ≤ 1)
    (E : FixedRank X r) (L : InvertibleSheaf X) :
    vectorBundleDegree k (E.twist L) = vectorBundleDegree k E + r * L.eulerDegree k := by
  have h := vectorBundleDegree_tensor k hX E ((InvertibleSheaf.toFixedRankOne X).obj L)
  -- `E ⊗ L` is the tensor product of `E` with `L` viewed as a vector bundle of rank one.
  rw [vectorBundleDegree_toFixedRankOne_obj, vectorBundleDegree_def k (E.tensor _), tensor_obj_obj,
    InvertibleSheaf.toFixedRankOne_obj_obj, ObjectProperty.ιOfLE_obj_obj] at h
  rw [vectorBundleDegree_def, twist_obj_obj]
  push_cast at h
  linear_combination h

open MonoidalCategory.MonoidalLeftAction in
/-- **The degree under the action of a line bundle.** On a scheme `X` proper over `k` and of
dimension at most one, acting on a vector bundle of rank `r` by a line bundle `L`, that is,
tensoring it with `L` on the left, changes its degree by `r · deg L`. -/
theorem vectorBundleDegree_actionObj [IsProper (X ↘ Spec (.of k))] (hX : topologicalKrullDim X ≤ 1)
    (L : InvertibleSheaf X) (E : FixedRank X r) :
    vectorBundleDegree k (L ⊙ₗ E) = vectorBundleDegree k E + r * L.eulerDegree k := by
  rw [← vectorBundleDegree_twist k hX]
  exact vectorBundleDegree_congr k
    ((ObjectProperty.ι _).mapIso ((ObjectProperty.ι _).mapIso (actionObjIsoTwist L E)))

end Tensor

section CurveComponents

open MonoidalCategory

/-- The step of the dévissage at an integral closed subscheme `V(I)` of `X`: the defect
`(χ(V ⊗ F) - s · χ(F)) - c · (χ(W ⊗ F) - t · χ(F))` vanishes on `F = ι_* 𝒪_{V(I)}`. When `V(I)` is
a curve, by the projection formula this defect is `deg (V|_{V(I)}) - c · deg (W|_{V(I)})`; when
`V(I)` is a point, `ι_* 𝒪_{V(I)}` has finite support, and twisting a sheaf with finite support by a
bundle of rank `s` multiplies its Euler characteristic by `s`. -/
private theorem eulerCharBelow_tensor_pushforwardSubscheme_sub_mul_eq
    [IsProper (X ↘ Spec (.of k))] (hX : topologicalKrullDim X ≤ 1) {s t : ℕ} (V : FixedRank X s)
    (W : FixedRank X t) (c : ℤ)
    (h : ∀ (C : Scheme.{u}) [C.Over (Spec (.of k))] [C.IsCurveOver k] (i : C ⟶ X)
      [IsClosedImmersion i] [i.IsOver (Spec (.of k))],
      vectorBundleDegree k ((pullback i).obj V) = c * vectorBundleDegree k ((pullback i).obj W))
    (I : X.IdealSheafData) [IsIntegral I.subscheme] :
    eulerCharBelow k X (V.obj.obj ⊗ I.pushforwardSubscheme) 2 -
        s * eulerCharBelow k X I.pushforwardSubscheme 2 =
      c * (eulerCharBelow k X (W.obj.obj ⊗ I.pushforwardSubscheme) 2 -
        t * eulerCharBelow k X I.pushforwardSubscheme 2) := by
  have hC : topologicalKrullDim I.subscheme ≤ 1 :=
    I.subschemeι.isEmbedding.isInducing.topologicalKrullDim_le.trans hX
  rcases Scheme.isCurveOver_or_isFinite_of_topologicalKrullDim_le_one k hC with _ | _
  · -- A curve: by the projection formula, the defect is `deg (V|_{V(I)}) - c · deg (W|_{V(I)})`.
    have hVW := h I.subscheme I.subschemeι
    rw [vectorBundleDegree_def, vectorBundleDegree_def, pullback_obj_obj, pullback_obj_obj,
      ← eulerCharBelow_congr k (InvertibleSheaf.trivialObjIsoUnit I.subscheme).symm] at hVW
    -- `χ(X, ι_* 𝒪_{V(I)}) = χ(V(I), 𝒪_{V(I)})`; `pushforwardSubscheme` is an abbreviation that
    -- `rw` does not unfold to match `Scheme.Hom.eulerCharBelow_pushforward`.
    have hχ : eulerCharBelow k X I.pushforwardSubscheme 2 =
        eulerCharBelow k I.subscheme (SheafOfModules.unit I.subscheme.ringCatSheaf) 2 :=
      I.subschemeι.eulerCharBelow_pushforward k _ 2
    rw [I.eulerCharBelow_tensor_pushforwardSubscheme k V.obj,
      I.eulerCharBelow_tensor_pushforwardSubscheme k W.obj, hχ]
    linear_combination hVW
  · -- A point, finite over `k` of some degree `d`: the three Euler characteristics are `s · d`,
    -- `t · d` and `d`.
    have : IsFinite (I.subschemeι ≫ X ↘ Spec (.of k)) := by
      rwa [← Scheme.IdealSheafData.over_eq_subschemeι_comp]
    let p : Spec (.of k) := Classical.arbitrary _
    -- As above, `pushforwardSubscheme` has to be unfolded by hand to apply the lemma.
    have hχ : eulerCharBelow k X I.pushforwardSubscheme 2 =
        (I.subschemeι ≫ X ↘ Spec (.of k)).finrank p := by
      rw [← Scheme.IdealSheafData.over_eq_subschemeι_comp]
      exact I.subschemeι.eulerCharBelow_pushforward_structureSheaf k p 1
    rw [I.eulerCharBelow_tensor_pushforwardSubscheme_eq_mul_finrank k V p,
      I.eulerCharBelow_tensor_pushforwardSubscheme_eq_mul_finrank k W p, hχ]
    ring

/-- **Dévissage of the degree onto integral curves.** On a proper scheme `X` of dimension at most
one over `k`, let `V` and `W` be vector bundles of constant ranks `s` and `t` and `c` an integer
with `deg (V|_C) = c · deg (W|_C)` on every integral closed curve `C` of `X`. Then
`χ(X, V ⊗ F) - s · χ(X, F) = c · (χ(X, W ⊗ F) - t · χ(X, F))` for every coherent sheaf `F`. Both
sides are additive in short exact sequences of coherent sheaves, so by dévissage it suffices to
treat `F = ι_* 𝒪_{V(I)}` for the integral closed subschemes `V(I)` of `X`. -/
private theorem eulerCharBelow_tensor_sub_mul_eq_of_forall_isCurveOver
    [IsProper (X ↘ Spec (.of k))] (hX : topologicalKrullDim X ≤ 1) {s t : ℕ} (V : FixedRank X s)
    (W : FixedRank X t) (c : ℤ)
    (h : ∀ (C : Scheme.{u}) [C.Over (Spec (.of k))] [C.IsCurveOver k] (i : C ⟶ X)
      [IsClosedImmersion i] [i.IsOver (Spec (.of k))],
      vectorBundleDegree k ((pullback i).obj V) = c * vectorBundleDegree k ((pullback i).obj W))
    (F : X.Modules) [F.IsFinitePresentation] :
    eulerCharBelow k X (V.obj.obj ⊗ F) 2 - s * eulerCharBelow k X F 2 =
      c * (eulerCharBelow k X (W.obj.obj ⊗ F) 2 - t * eulerCharBelow k X F 2) := by
  have : IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  -- The defect `δ M` of the identity is additive in short exact sequences of coherent sheaves.
  let δ (M : X.Modules) : ℤ :=
    (eulerCharBelow k X (V.obj.obj ⊗ M) 2 - s * eulerCharBelow k X M 2) -
      c * (eulerCharBelow k X (W.obj.obj ⊗ M) 2 - t * eulerCharBelow k X M 2)
  have : X.IsSeparated := .of_isSeparated (X ↘ Spec (.of k))
  have hδ (S : ShortComplex X.Modules) (hS : S.ShortExact) [S.X₁.IsFinitePresentation]
      [S.X₂.IsFinitePresentation] : δ S.X₂ = δ S.X₁ + δ S.X₃ := by
    -- The connecting maps `H¹ → H²` vanish, since `H²` of a quasi-coherent sheaf vanishes in
    -- dimension at most one. The twisted sequences start with `E ⊗ S.X₁` (`tensorLeft_obj`),
    -- which instance search does not see through, so their quasi-coherence is passed by hand.
    have h₀ (T : ShortComplex X.Modules) (hT : T.ShortExact) (_ : T.X₁.IsQuasicoherent) :
        Scheme.Modules.cohomologyδBaseLinear k X hT 1 2 rfl = 0 :=
      have := subsingleton_cohomology_of_two_le_of_topologicalKrullDim_le_one T.X₁ hX 2 le_rfl
      LinearMap.ext fun _ ↦ Subsingleton.elim _ _
    have hV := eulerCharBelow_tensor_sub_mul_add_of_shortExact k V hS 1 (h₀ S hS inferInstance)
      (h₀ _ _ (inferInstanceAs (V.obj.obj ⊗ S.X₁).IsQuasicoherent))
    have hW := eulerCharBelow_tensor_sub_mul_add_of_shortExact k W hS 1 (h₀ S hS inferInstance)
      (h₀ _ _ (inferInstanceAs (W.obj.obj ⊗ S.X₁).IsQuasicoherent))
    simp only [δ]
    linear_combination hV - c * hW
  suffices δ F = 0 by simp only [δ] at this; linear_combination this
  refine induction_isFinitePresentation (fun M ↦ δ M = 0) (fun M hM ↦ ?_)
    (fun S hS _ _ _ ↦ ?_) (fun Z ξ _ _ hξ ↦ ?_) F
  · -- The zero sheaf and its twists have no cohomology.
    have hχ {N : X.Modules} (hN : IsZero N) : eulerCharBelow k X N 2 = 0 := by
      have := TauCeti.AlgebraicGeometry.Scheme.Modules.subsingleton_cohomology_of_isZero hN
      simp [Module.finrank_zero_of_subsingleton]
    simp only [δ, hχ hM, hχ (N := V.obj.obj ⊗ M) ((tensorLeft V.obj.obj).map_isZero hM),
      hχ (N := W.obj.obj ⊗ M) ((tensorLeft W.obj.obj).map_isZero hM)]
    ring
  · have := hδ S hS
    exact ⟨fun h₁ h₂ ↦ by linarith, fun h₁ h₃ ↦ by linarith, fun h₂ h₃ ↦ by linarith⟩
  · -- `Z` is the closure of `ξ`, the integral closed subscheme `V(I)` with its reduced structure,
    -- and `ι_* 𝒪_{V(I)}` is supported on `Z` with stalk of length one at `ξ`.
    obtain rfl := hξ.def
    let I := Scheme.IdealSheafData.vanishingIdeal
      (⟨closure {ξ}, isClosed_closure⟩ : TopologicalSpace.Closeds X)
    have hsupp : (I.support : Set X) = closure {ξ} := by
      rw [Scheme.IdealSheafData.coe_support_vanishingIdeal, TopologicalSpace.Closeds.coe_mk]
    have hη : I.subschemeι (genericPoint I.subscheme) = ξ :=
      Scheme.IdealSheafData.subschemeι_genericPoint_vanishingIdeal_closure_singleton ξ
    refine ⟨_, inferInstance,
      Set.ext fun x ↦
        I.nontrivial_stalk_pushforwardSubscheme_iff.trans (by rw [← SetLike.mem_coe, hsupp]),
      hη ▸ I.length_stalk_pushforwardSubscheme_genericPoint, ?_⟩
    have := eulerCharBelow_tensor_pushforwardSubscheme_sub_mul_eq k hX V W c h I
    simp only [δ]
    linear_combination this

/-- **Degrees are determined on integral curves.** On a proper scheme `X` of dimension at most one
over `k`, possibly reducible or nonreduced, let `V` and `W` be vector bundles of constant ranks and
`c` an integer. If `deg (V|_C) = c · deg (W|_C)` for every integral closed curve `i : C ⟶ X` over
`k`, then `deg V = c · deg W`. This passes statements about degrees from integral curves to all
proper schemes of dimension at most one. Compare Stacks, Lemma 0AYW, which writes the degree as the
sum of the degrees on the one-dimensional irreducible components weighted by the lengths of the
generic stalks of `𝒪_X`. -/
theorem vectorBundleDegree_eq_mul_of_forall_isCurveOver [IsProper (X ↘ Spec (.of k))]
    (hX : topologicalKrullDim X ≤ 1) {s t : ℕ} (V : FixedRank X s) (W : FixedRank X t) (c : ℤ)
    (h : ∀ (C : Scheme.{u}) [C.Over (Spec (.of k))] [C.IsCurveOver k] (i : C ⟶ X)
      [IsClosedImmersion i] [i.IsOver (Spec (.of k))],
      vectorBundleDegree k ((pullback i).obj V) = c * vectorBundleDegree k ((pullback i).obj W)) :
    vectorBundleDegree k V = c * vectorBundleDegree k W := by
  have h₁ := eulerCharBelow_tensor_sub_mul_eq_of_forall_isCurveOver k hX V W c h
    (InvertibleSheaf.trivial X).obj
  -- `E ⊗ 𝒪_X ≅ E`.
  have hE {r : ℕ} (E : FixedRank X r) :
      eulerCharBelow k X (E.obj.obj ⊗ (InvertibleSheaf.trivial X).obj) 2 =
        eulerCharBelow k X E.obj.obj 2 :=
    eulerCharBelow_congr k (whiskerLeftIso _ (InvertibleSheaf.trivialObjIsoUnit X) ≪≫ ρ_ _) 2
  rw [hE, hE] at h₁
  rw [vectorBundleDegree_def, vectorBundleDegree_def]
  linear_combination h₁

end CurveComponents

section PullbackOfIsCurveOver

open MonoidalCategory

variable {Y : Scheme.{u}} [Y.Over (Spec (.of k))] {f : X ⟶ Y} [f.IsOver (Spec (.of k))]
  [IsFinite f] [Y.IsCurveOver k]

/-- **The degree of a vector bundle under finite flat pullback** (Stacks, Lemma 0AYZ). Let `Y` be
a proper integral curve over `k`, possibly singular, and `f : X ⟶ Y` a finite flat morphism over
`k` of constant rank `d`. Then `deg f^* E = d · deg E` for every vector bundle `E` of constant rank
on `Y`. The scheme `X` may be singular, reducible or nonreduced. -/
theorem vectorBundleDegree_pullback_of_finrank_eq_of_isCurveOver [Flat f] {d : ℕ}
    (hf : ∀ y, f.finrank y = d) (E : FixedRank Y r) :
    vectorBundleDegree k ((pullback f).obj E) = d * vectorBundleDegree k E := by
  have : IsNoetherian Y := isNoetherian_of_finiteType (Y ↘ Spec (.of k))
  -- The direct image `V = f_* 𝒪_X` is a vector bundle of rank `d` on `Y`.
  let V : FixedRank Y d := ⟨(FiniteLocallyFreeSheaf.pushforward f).obj (𝟙_ _),
    (isConstantRank_iff _ _).mpr fun y ↦ (rank_pushforward_unit_apply f y).trans (hf y)⟩
  have hV : V.obj.obj = (Scheme.Modules.pushforward f).obj (𝟙_ X.Modules) :=
    FiniteLocallyFreeSheaf.pushforward_obj_obj f _
  -- `χ(X, f^* E) = χ(Y, E ⊗ V)` by the projection formula, and `χ(X, 𝒪_X) = χ(Y, V)`.
  have h₁ : eulerCharBelow k X ((pullback f).obj E).obj.obj 2 =
      eulerCharBelow k Y (E.tensor V).obj.obj 2 := by
    rw [tensor_obj_obj, pullback_obj_obj, hV]
    exact ((eulerCharBelow_congr k (tensorPushforwardUnitIso f E.obj) 2).trans
      (Scheme.Hom.eulerCharBelow_pushforward_of_isAffineHom f k _ 2)).symm
  have h₂ : eulerCharBelow k X (InvertibleSheaf.trivial X).obj 2 =
      eulerCharBelow k Y V.obj.obj 2 := by
    rw [eulerCharBelow_congr k (InvertibleSheaf.trivialObjIsoUnit X), hV]
    exact (Scheme.Hom.eulerCharBelow_pushforward_of_isAffineHom f k _ 2).symm
  -- `deg (E ⊗ V) = d · deg E + r · deg V` on the curve `Y`.
  have h₃ := vectorBundleDegree_tensor k (Scheme.IsCurveOver.topologicalKrullDim_eq_one k).le E V
  rw [vectorBundleDegree_def k (E.tensor V), vectorBundleDegree_def k V] at h₃
  rw [vectorBundleDegree_def k ((pullback f).obj E), h₁, h₂]
  push_cast at h₃ ⊢
  linear_combination h₃

/-- **The degree of a vector bundle under pullback along a nonconstant map of curves**
(Stacks, Lemma 0AYZ). Let `Y` be a proper integral curve over `k` whose codimension-one local
rings are discrete valuation rings and `f : X ⟶ Y` a finite dominant morphism over `k` from an
integral scheme. Then `deg f^* E = [K(X) : f^* K(Y)] · deg E` for every vector bundle `E` of
constant rank on `Y`, the degree of `f` being that of the function field of `X` over the image of
the function field of `Y`. Flatness of `f` is automatic, as the local rings of `Y` are valuation
rings. -/
theorem vectorBundleDegree_pullback_eq_finrank_functionField_mul_of_isCurveOver
    [∀ y : CodimensionOnePoint Y, IsDiscreteValuationRing (Y.presheaf.stalk (y : Y))] [IsIntegral X]
    [IsDominant f] (E : FixedRank Y r) :
    vectorBundleDegree k ((pullback f).obj E) =
      Module.finrank f.functionFieldMap.hom.fieldRange X.functionField * vectorBundleDegree k E :=
  have : ∀ y : Y, ValuationRing (Y.presheaf.stalk y) :=
    Scheme.valuationRing_stalk_of_topologicalKrullDim_le_one
      (Scheme.IsCurveOver.topologicalKrullDim_eq_one k).le
  have := f.flat_of_isDominant_of_valuationRing
  vectorBundleDegree_pullback_of_finrank_eq_of_isCurveOver k
    f.finrank_eq_finrank_fieldRange_functionFieldMap E

end PullbackOfIsCurveOver

section PullbackOfModification

variable {Y : Scheme.{u}} [Y.Over (Spec (.of k))] (f : Y ⟶ X) [f.IsOver (Spec (.of k))]
  [IsFinite f] [IsModification f]

/-- **The degree is unchanged by pullback along a finite modification.** Let `X` be a scheme of
dimension at most one, proper over `k`, and `f : Y ⟶ X` a finite scheme-theoretically dominant
modification over `k`. Then `deg f^* E = deg E` for every vector bundle `E` of constant rank on
`X`. This is the case of a finite birational morphism in Stacks, Lemma 0AYZ. The scheme `X` need
not be irreducible. -/
theorem vectorBundleDegree_pullback_of_isModification [IsProper (X ↘ Spec (.of k))]
    (hX : topologicalKrullDim X ≤ 1) [IsSchemeTheoreticallyDominant f] (E : FixedRank X r) :
    vectorBundleDegree k ((pullback f).obj E) = vectorBundleDegree k E := by
  have : IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  -- `Y` is finite, hence proper, over `X`, so its coherent cohomology is finite-dimensional.
  have : IsProper (Y ↘ Spec (.of k)) := by
    rw [← HomIsOver.comp_over (f := f) (S := Spec (.of k))]
    infer_instance
  have := finite_cohomology_of_isProper k (InvertibleSheaf.trivial Y).obj 0
  have := finite_cohomology_of_isProper k (InvertibleSheaf.trivial Y).obj 1
  have := finite_cohomology_of_isProper k ((pullback f).obj E).obj.obj 0
  have := finite_cohomology_of_isProper k ((pullback f).obj E).obj.obj 1
  rw [vectorBundleDegree_def, vectorBundleDegree_def,
    eulerCharBelow_pullback_eq_add_of_isModification E hX f k,
    eulerCharBelow_trivial_eq_add_of_isModification k hX f]
  ring

/-- **The degree of a vector bundle on a curve is that of its pullback to the normalization.** Let
`X` be a proper integral curve over `k`, possibly singular, and `f : Y ⟶ X` a finite modification
over `k`, for instance the normalization of `X` in its function field. Then `deg f^* E = deg E`
for every vector bundle `E` of constant rank on `X`. -/
theorem vectorBundleDegree_pullback_of_isModification_of_isCurveOver [X.IsCurveOver k]
    (E : FixedRank X r) :
    vectorBundleDegree k ((pullback f).obj E) = vectorBundleDegree k E :=
  have : IsSchemeTheoreticallyDominant f := .of_isDominant f
  vectorBundleDegree_pullback_of_isModification k f
    (Scheme.IsCurveOver.topologicalKrullDim_eq_one k).le E

end PullbackOfModification

section PullbackOfCurve

open Scheme.Hom in
/-- **The degree of a vector bundle under pullback along a nonconstant morphism of curves**
(Stacks, Lemma 0AYZ). Let `f : X ⟶ Y` be a dominant, equivalently nonconstant
(`AlgebraicGeometry.Scheme.Hom.isDominant_iff_nontrivial_range`), morphism over `k` of proper
integral curves over `k`. Then `deg f^* E = [K(X) : f^* K(Y)] · deg E` for every vector bundle `E`
of constant rank on `Y`. Both curves may be singular. -/
theorem vectorBundleDegree_pullback {Y : Scheme.{u}} [Y.Over (Spec (.of k))] [X.IsCurveOver k]
    [Y.IsCurveOver k] (f : X ⟶ Y) [f.IsOver (Spec (.of k))] [IsDominant f]
    (E : FixedRank Y r) :
    vectorBundleDegree k ((pullback f).obj E) =
      Module.finrank f.functionFieldMap.hom.fieldRange X.functionField *
        vectorBundleDegree k E := by
  have := f.isFinite_of_isDominant_of_isCurveOver (k := k)
  -- The normalizations `νX : X' ⟶ X` and `νY : Y' ⟶ Y` in the function fields are finite
  -- modifications from regular curves.
  let ηX := X.fromSpecStalk (genericPoint X)
  let ηY := Y.fromSpecStalk (genericPoint Y)
  let νX := ηX.fromNormalization
  let νY := ηY.fromNormalization
  have := isFinite_fromNormalization_fromSpecStalk_genericPoint_of_locallyOfFiniteType
    (X ↘ Spec (.of k))
  have := isFinite_fromNormalization_fromSpecStalk_genericPoint_of_locallyOfFiniteType
    (Y ↘ Spec (.of k))
  have : ηX.normalization.IsCurveOver k := Scheme.IsCurveOver.isCurveOver_normalization k
  have : ηY.normalization.IsCurveOver k := Scheme.IsCurveOver.isCurveOver_normalization k
  have : IsRegular ηY.normalization := Scheme.IsCurveOver.isRegular_normalization k
  have : IsNoetherian ηY.normalization := Scheme.IsCurveOver.isNoetherian k _
  have := Scheme.IsCurveOver.isDiscreteValuationRing_stalk_normalization k (X := Y)
  -- `f` lifts to `g : X' ⟶ Y'`, since `X'` is also the normalization of `Y` in `K(X)`.
  let g : ηX.normalization ⟶ ηY.normalization := ηX.normalizationCompIntegralHom f ≫
    (ηX ≫ f).normalizationMap ηY (Spec.map f.functionFieldMap)
      f.SpecMap_functionFieldMap_fromSpecStalk
  have hg : g ≫ νY = νX ≫ f := by simp [g, νX, νY]
  have : g.IsOver (Spec (.of k)) := ⟨by
    rw [← comp_over νY (Spec (.of k)), reassoc_of% hg, comp_over f, comp_over νX]⟩
  -- `g` is dominant: precomposed with `Spec K(X) ⟶ X'` it is the dominant
  -- `Spec K(X) ⟶ Spec K(Y) ⟶ Y'`.
  have : IsDominant g := by
    have : IsDominant (ηX.toNormalization ≫ g) := by
      simpa [g] using
        (inferInstance : IsDominant (Spec.map f.functionFieldMap ≫ ηY.toNormalization))
    exact .of_comp ηX.toNormalization g
  have := g.isFinite_of_isDominant_of_isCurveOver (k := k)
  -- The modifications `νX` and `νY` have degree one, so `f` and `g` have the same degree.
  have hdeg : g.toRationalMap.topologicalDegree = f.toRationalMap.topologicalDegree := by
    have h := topologicalDegree_comp g νY
    rw [Scheme.RationalMap.topologicalDegree_congr (congrArg toRationalMap hg),
      topologicalDegree_comp,
      IsModification.topologicalDegree_toRationalMap νX,
      IsModification.topologicalDegree_toRationalMap νY] at h
    simpa using h.symm
  rw [← vectorBundleDegree_pullback_of_isModification_of_isCurveOver k νX,
    ← vectorBundleDegree_pullback_comp, ← hg, vectorBundleDegree_pullback_comp,
    vectorBundleDegree_pullback_eq_finrank_functionField_mul_of_isCurveOver k,
    vectorBundleDegree_pullback_of_isModification_of_isCurveOver k νY,
    ← topologicalDegree_toRationalMap, ← topologicalDegree_toRationalMap, hdeg]

end PullbackOfCurve

section Mono

/-- **The degree grows along monomorphisms of vector bundles of the same rank.** On a scheme
of dimension at most one, proper over `k`, let `E₁ ⟶ E₂` be a morphism of vector bundles of the
same constant rank that is a monomorphism of sheaves. Then `deg E₁ ≤ deg E₂`: the quotient
has finite support, so its Euler characteristic is a sum of lengths. -/
theorem vectorBundleDegree_le_of_mono [IsProper (X ↘ Spec (.of k))]
    (hX : topologicalKrullDim X ≤ 1) {E₁ E₂ : FixedRank X r} (f : E₁.obj ⟶ E₂.obj) [Mono f.hom] :
    vectorBundleDegree k E₁ ≤ vectorBundleDegree k E₂ := by
  have : IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  have : (cokernel f.hom).IsQuasicoherent := Scheme.Modules.isQuasicoherent_cokernel f.hom
  have : (cokernel f.hom).IsFiniteType := Scheme.Modules.isFiniteType_of_epi (cokernel.π f.hom)
  rw [vectorBundleDegree_eq_add_eulerCharBelow_of_shortExact_of_topologicalKrullDim_le_one k hX
      (TauCeti.cokernelSequence_shortExact f.hom),
    Scheme.Modules.eulerCharBelow_eq_finsum_of_finite_support k (cokernel f.hom)
      (finite_setOf_nontrivial_stalk_cokernel hX f (by simp)) 1]
  exact le_add_of_nonneg_right (Int.natCast_nonneg _)

end Mono

end FiniteLocallyFreeSheaf.FixedRank

namespace FiniteLocallyFreeSheaf

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]

section Irreducible

variable [IrreducibleSpace X]

/-- The degree `χ(X, E) - rank E · χ(X, 𝒪_X)` of a finite locally free sheaf `E` on an irreducible
scheme over a field `k`, using the degree-`2` truncation `χ(X, M) = dim H⁰(X, M) - dim H¹(X, M)` of
the Euler characteristic. The rank, which is constant, need not be specified; for a sheaf of fixed
rank this is `FixedRank.vectorBundleDegree` (`degree_obj`).

On a proper scheme of dimension at most one over `k` this is the degree of the vector bundle `E`. No
hypothesis is needed to form the invariant; elsewhere it has the junk values of
`Scheme.Modules.eulerCharBelow`. -/
def degree (E : FiniteLocallyFreeSheaf X) : ℤ :=
  FixedRank.vectorBundleDegree k (E.toFixedRank (x := genericPoint X) rfl)

/-- The defining formula of the degree. -/
theorem degree_def (E : FiniteLocallyFreeSheaf X) :
    degree k E = eulerCharBelow k X E.obj 2 -
      E.rank (genericPoint X) * eulerCharBelow k X (InvertibleSheaf.trivial X).obj 2 := by
  rw [degree, FixedRank.vectorBundleDegree_def, toFixedRank_obj]

/-- The degree of the sheaf underlying a vector bundle of fixed rank is the degree of that
bundle. -/
@[simp]
theorem degree_obj {r : ℕ} (E : FixedRank X r) :
    degree k E.obj = FixedRank.vectorBundleDegree k E := by
  rw [degree_def, FixedRank.vectorBundleDegree_def, FixedRank.rank_apply]

/-- Finite locally free sheaves with isomorphic underlying modules have the same degree. -/
theorem degree_congr {E F : FiniteLocallyFreeSheaf X} (e : E.obj ≅ F.obj) :
    degree k E = degree k F := by
  rw [degree_def, degree_def, eulerCharBelow_congr k e, rank_eq_of_iso e]

/-- On an irreducible scheme of dimension at most one, proper over `k`, the degree is additive in
short exact sequences of vector bundles. -/
theorem degree_add_of_shortExact [IsProper (X ↘ Spec (.of k))] (hX : topologicalKrullDim X ≤ 1)
    {E F G : FiniteLocallyFreeSheaf X} {f : E.obj ⟶ F.obj} {g : F.obj ⟶ G.obj} {w : f ≫ g = 0}
    (h : (ShortComplex.mk f g w).ShortExact) : degree k F = degree k E + degree k G := by
  have hr := rank_apply_of_shortExact h (genericPoint X)
  generalize hE : E.rank (genericPoint X) = r₁ at hr
  generalize hF : F.rank (genericPoint X) = r₂ at hr
  generalize hG : G.rank (genericPoint X) = r₃ at hr
  obtain ⟨E, rfl⟩ : ∃ E' : FixedRank X r₁, E'.obj = E := ⟨_, E.toFixedRank_obj hE⟩
  obtain ⟨F, rfl⟩ : ∃ F' : FixedRank X r₂, F'.obj = F := ⟨_, F.toFixedRank_obj hF⟩
  obtain ⟨G, rfl⟩ : ∃ G' : FixedRank X r₃, G'.obj = G := ⟨_, G.toFixedRank_obj hG⟩
  rw [degree_obj, degree_obj, degree_obj]
  exact FixedRank.vectorBundleDegree_add_of_shortExact_of_topologicalKrullDim_le_one k hX h hr

/-- The degree of a direct sum of vector bundles on an irreducible scheme proper over `k` is the sum
of the degrees. -/
theorem degree_biprod [IsProper (X ↘ Spec (.of k))] (E F : FiniteLocallyFreeSheaf X) :
    degree k (E ⊞ F) = degree k E + degree k F := by
  obtain ⟨r, hE⟩ := E.exists_isConstantRank
  obtain ⟨s, hF⟩ := F.exists_isConstantRank
  have h := FixedRank.vectorBundleDegree_biprod_of_isProper k
    (⟨E, hE⟩ : FixedRank X r) (⟨F, hF⟩ : FixedRank X s)
  rwa [← degree_obj, ← degree_obj, ← degree_obj, FixedRank.biprod_obj] at h

/-- On an irreducible scheme of dimension at most one, proper over `k`, the degrees at opposite
corners of a bicartesian square of vector bundles have the same sum. -/
theorem degree_add_degree_eq_of_shortExact_shortComplex [IsProper (X ↘ Spec (.of k))]
    (hX : topologicalKrullDim X ≤ 1) {E₁ E₂ E₃ E₄ : FiniteLocallyFreeSheaf X}
    {t : E₁.obj ⟶ E₂.obj} {l : E₁.obj ⟶ E₃.obj} {r : E₂.obj ⟶ E₄.obj} {b : E₃.obj ⟶ E₄.obj}
    (sq : CommSq t l r b) (h : sq.shortComplex.ShortExact) :
    degree k E₁ + degree k E₄ = degree k E₂ + degree k E₃ := by
  rw [← degree_biprod k E₂ E₃]
  exact (degree_add_of_shortExact k hX (F := E₂ ⊞ E₃)
    (shortExact_map_shortComplex_of_bicartesianSq_hom (t := ObjectProperty.homMk t)
      (l := ObjectProperty.homMk l) (r := ObjectProperty.homMk r) (b := ObjectProperty.homMk b)
      (.of_shortExact_shortComplex sq h))).symm

/-- On an irreducible scheme of dimension at most one, proper over `k`, a morphism `E ⟶ F` of vector
bundles of the same rank that is a monomorphism of sheaves gives `deg E ≤ deg F`. -/
theorem degree_le_of_mono [IsProper (X ↘ Spec (.of k))]
    (hX : topologicalKrullDim X ≤ 1) {E F : FiniteLocallyFreeSheaf X} (f : E ⟶ F) [Mono f.hom]
    (hr : E.rank (genericPoint X) = F.rank (genericPoint X)) : degree k E ≤ degree k F := by
  generalize hF : F.rank (genericPoint X) = r at hr
  obtain ⟨E, rfl⟩ : ∃ E' : FixedRank X r, E'.obj = E := ⟨_, E.toFixedRank_obj hr⟩
  obtain ⟨F, rfl⟩ : ∃ F' : FixedRank X r, F'.obj = F := ⟨_, F.toFixedRank_obj hF⟩
  rw [degree_obj, degree_obj]
  exact FixedRank.vectorBundleDegree_le_of_mono k hX f

end Irreducible

end FiniteLocallyFreeSheaf

end

end AlgebraicGeometry

end TauCeti
