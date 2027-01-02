/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Automorphic.Form
public import TauCeti.RepresentationTheory.Automorphic.JointModule

/-!
# The joint modules of compact-finite functions and of automorphic forms on the adelic points

Let `G = Spec H` be a smooth affine group over a number field `K` and let `L` be a subgroup of
`∏_{w | ∞} G(K_w)`, such as a maximal compact subgroup. The `L`-finite smooth functions of
finite level on `∏_w G(K_w) × G(𝔸_{K,f})` are a `(𝔤, L)`-module with a commuting action of
`G(𝔸_{K,f})`. Finite level means right invariance under one open subgroup of `G(𝔸_{K,f})`. This
file names these objects, which are the case of the adelic points in
`TauCeti.RepresentationTheory.Automorphic.KFinite`. Spaces of automorphic forms are contained in
this module, and their elements are finite under the centre of the enveloping algebra.

The automorphic forms of an `AutomorphicData` are a joint submodule if the chosen maximal compact
subgroup `K_∞` is the fixed subgroup of a reductive Cartan datum. This is the case of the adelic
points in `TauCeti.RepresentationTheory.Automorphic.JointModule`.

## Main definitions

* `TauCeti.AdelicPoints.InfiniteLieAlgebra`, `TauCeti.AdelicPoints.infiniteAdjoint`: the
  complexified Lie algebra of `∏_w G(K_w)` and its adjoint representation.
* `TauCeti.AdelicPoints.compactFiniteModule`, `TauCeti.AdelicPoints.compactFiniteAction`: the
  `(𝔤, L)`-module of `L`-finite functions of finite level with its action of `G(𝔸_{K,f})`.
* `TauCeti.AdelicPoints.AutomorphicData.HasReductiveCartanDatum`: the condition that `K_∞` is the
  fixed subgroup of a reductive Cartan datum.
* `TauCeti.AdelicPoints.AutomorphicData.automorphicFormsAction`: the joint module of automorphic
  forms.

## Main statements

* `TauCeti.AdelicPoints.AutomorphicData.isCenterFinite_of_val_mem_automorphicForms`: automorphic
  forms are finite under the centre of the enveloping algebra, as elements of the joint module.

## References

* A. Borel and H. Jacquet, *Automorphic forms and automorphic representations*,
  Proc. Sympos. Pure Math. 33, Part 1 (1979), §§4.2 and 4.6.
-/

public section

noncomputable section

open NumberField IsDedekindDomain
open scoped NumberField ContDiff Manifold TensorProduct
open scoped NumberField.InfinitePlace.Completion

namespace TauCeti.AdelicPoints

open PointTopology adelicSmoothFunctions
open TauCeti.UniversalEnvelopingAlgebra (IsCenterFinite)

section

variable {K H : Type*} [Field K] [NumberField K] [CommRing H] [HopfAlgebra K H]
  [Algebra.Smooth K H]

variable (K H) in
/-- The complexified Lie algebra of `∏_w G(K_w)`. -/
abbrev InfiniteLieAlgebra : Type _ :=
  ℂ ⊗[ℝ] GroupLieAlgebra (infinitePointsModel K H) (∀ w, InfiniteLocalPoints K H w)

variable (K H) in
/-- The adjoint representation of `∏_w G(K_w)` on its complexified Lie algebra. -/
abbrev infiniteAdjoint :
    Representation ℂ (∀ w, InfiniteLocalPoints K H w) (InfiniteLieAlgebra K H) :=
  Lie.complexAd (infinitePointsModel K H) (∀ w, InfiniteLocalPoints K H w)

variable (L : Subgroup (∀ w, InfiniteLocalPoints K H w))

/-- The `(𝔤, L)`-module of the `L`-finite smooth functions of finite level on
`∏_w G(K_w) × G(𝔸_{K,f})`, for a subgroup `L` of `∏_w G(K_w)`. -/
abbrev compactFiniteModule :
    GKModule ((infiniteAdjoint K H).comp L.subtype) (kFiniteFunctions (infinitePointsModel K H)
      (FiniteAdelicPoints (𝓞 K) K H) L.subtype) :=
  kFiniteModule (infinitePointsModel K H) (FiniteAdelicPoints (𝓞 K) K H) L.subtype

/-- The action of `G(𝔸_{K,f})` on the `L`-finite smooth functions of finite level by right
translation. -/
abbrev compactFiniteAction :
    (compactFiniteModule L).CommutingAction (FiniteAdelicPoints (𝓞 K) K H) :=
  kFiniteAction (infinitePointsModel K H) (FiniteAdelicPoints (𝓞 K) K H) L.subtype

end

universe u

namespace AutomorphicData

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {K H : Type u} [Field K] [NumberField K] [CommRing H] [HopfAlgebra K H]
  [Algebra.Smooth K H] (d : AutomorphicData K H)

/-- **The condition on the maximal compact subgroup at infinity** under which the automorphic forms
are a module for the Lie algebra: the chosen subgroup `K_∞` of `∏_w G(K_w)` is the fixed subgroup of
a reductive Cartan datum. -/
abbrev HasReductiveCartanDatum : Prop :=
  ∃ C : Lie.ReductiveCartanDatum (infinitePointsModel K H) (∀ w, InfiniteLocalPoints K H w),
    C.fixedSubgroup = d.compactSubgroupAtInfinity

/-- **The joint module of automorphic forms on `G(K)\G(𝔸_K)`**, for the maximal compact subgroup
`K_∞` and the height of the data `d`: the `(𝔤, K_∞)`-module of automorphic forms with the action of
`G(𝔸_{K,f})` by right translation. It is an abbreviation, so the results on
`TauCeti.adelicSmoothFunctions.automorphicFormsAction` apply to it directly. -/
abbrev automorphicFormsAction (hd : d.HasReductiveCartanDatum) :=
  adelicSmoothFunctions.automorphicFormsAction hd d.groupHeight
    (rationalSubgroupOfInfinitePlacesFinite (𝓞 K) K H)

end AutomorphicData

/-- A compact-finite function that is an automorphic form is finite under the centre of the
enveloping algebra. -/
theorem AutomorphicData.isCenterFinite_of_val_mem_automorphicForms {K H : Type u} [Field K]
    [NumberField K] [CommRing H] [HopfAlgebra K H] [Algebra.Smooth K H] {d : AutomorphicData K H}
    {f : kFiniteFunctions (infinitePointsModel K H) (FiniteAdelicPoints (𝓞 K) K H)
      d.compactSubgroupAtInfinity.subtype} (hf : f.val ∈ d.automorphicForms) :
    IsCenterFinite ℂ (InfiniteLieAlgebra K H) f :=
  IsCenterFinite.of_injective (f := (kFiniteFunctions (infinitePointsModel K H)
    (FiniteAdelicPoints (𝓞 K) K H) d.compactSubgroupAtInfinity.subtype).incl)
      (mem_automorphicForms.1 hf).centerFinite Subtype.val_injective

end TauCeti.AdelicPoints
