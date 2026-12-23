/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.RingTheory.Ideal.Cotangent
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra
public import TauCeti.RingTheory.Ideal.Cotangent.LocalRing
import TauCeti.Algebra.Algebra.Tower

/-!
# Zariski tangent spaces of schemes

For a point `x` of a scheme `X`, the Zariski cotangent space is
`𝔪ₓ / 𝔪ₓ²`, where `𝔪ₓ` is the maximal ideal of the local ring `𝒪_{X,x}`. The Zariski tangent
space is its dual over the residue field `κ(x)`.

Mathlib supplies the local-ring cotangent space as `IsLocalRing.CotangentSpace`; this file gives
it a scheme-level interface:

* `ZariskiCotangentSpace X x` is `𝔪ₓ / 𝔪ₓ²` over `κ(x)`;
* `ZariskiTangentSpace X x` is its `κ(x)`-linear dual;
* Mathlib's existing instances make both spaces finite-dimensional when the stalk is Noetherian;
* a point with Noetherian stalk is regular exactly when the dimension of the tangent space is the
  coheight of the point;
* `zariskiTangentSpaceEquivDual`: at a point with residue field `k` of a scheme over `Spec k`, the
  Zariski tangent space is the `k`-dual of the cotangent space.

The regularity criterion combines Mathlib's cotangent-space criterion for regular local rings with
its identification of the Krull dimension of `𝒪_{X,x}` and the coheight of `x`.

This is the tangent space of a scheme at a point, over the residue field there. For an affine
group scheme the library also carries a Hopf-algebra description of the tangent space at the
identity: `TauCeti.Bialgebra.CotangentSpace` in
`TauCeti.Algebra.AlgebraicGroup.Tangent.Cotangent` is the augmentation ideal modulo its square,
and `TauCeti.Algebra.AlgebraicGroup.Tangent.Basic` describes that tangent space by counit-valued
derivations. The two interfaces are independent here; no comparison between them is made.

This file does not construct `Pic⁰` or prove the comparison `T₀ Pic⁰ ≅ H¹(X, 𝒪_X)`. No
formalization is vendored; the construction reuses Mathlib's
`IsLocalRing.CotangentSpace`, `Module.Dual`, `IsRegularLocalRing.iff_finrank_cotangentSpace`, and
`ringKrullDim_stalk_eq_coheight`.
-/

public section

open AlgebraicGeometry

namespace TauCeti

namespace AlgebraicGeometry

universe u

noncomputable section

/-- The Zariski cotangent space `𝔪ₓ / 𝔪ₓ²` of a scheme `X` at a point `x`, as a vector space
over the residue field `κ(x)`. -/
abbrev ZariskiCotangentSpace (X : Scheme.{u}) (x : X) : Type u :=
  IsLocalRing.CotangentSpace (X.presheaf.stalk x)

/-- The Zariski tangent space of a scheme `X` at a point `x`: the dual over `κ(x)` of the
cotangent space `𝔪ₓ / 𝔪ₓ²`. -/
abbrev ZariskiTangentSpace (X : Scheme.{u}) (x : X) : Type u :=
  Module.Dual (IsLocalRing.ResidueField (X.presheaf.stalk x))
    (ZariskiCotangentSpace X x)

/-- A point of a scheme with Noetherian stalk is regular exactly when the dimension of its
Zariski tangent space is the coheight of the point. -/
lemma isRegularLocalRing_stalk_iff_finrank_zariskiTangentSpace_eq_coheight (X : Scheme.{u})
    (x : X) [IsNoetherianRing (X.presheaf.stalk x)] :
    IsRegularLocalRing (X.presheaf.stalk x) ↔
      (Module.finrank (IsLocalRing.ResidueField (X.presheaf.stalk x))
        (ZariskiTangentSpace X x) : ℕ∞) = Order.coheight x := by
  rw [IsRegularLocalRing.iff_finrank_cotangentSpace, ringKrullDim_stalk_eq_coheight,
    Subspace.dual_finrank_eq]
  norm_cast

/-- At a regular point of a scheme, the dimension of the Zariski tangent space is the coheight of
the point. -/
lemma finrank_zariskiTangentSpace_eq_coheight (X : Scheme.{u}) (x : X)
    [IsRegularLocalRing (X.presheaf.stalk x)] :
    (Module.finrank (IsLocalRing.ResidueField (X.presheaf.stalk x))
      (ZariskiTangentSpace X x) : ℕ∞) = Order.coheight x :=
  (isRegularLocalRing_stalk_iff_finrank_zariskiTangentSpace_eq_coheight X x).mp inferInstance

section Dual

open _root_.IsLocalRing

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))] {x : X}

/-- At a point with residue field `k`, the Zariski tangent space, which is the dual of
`𝔪_x ⧸ 𝔪_x ^ 2` over the residue field, is its dual over `k`. -/
def zariskiTangentSpaceEquivDual
    (hx : Function.Surjective (algebraMap k (ResidueField (X.presheaf.stalk x)))) :
    ZariskiTangentSpace X x ≃ₗ[k] Module.Dual k (ZariskiCotangentSpace X x) :=
  (LinearMap.extendScalarsOfSurjectiveEquiv hx).symm ≪≫ₗ
    (LinearEquiv.ofBijective (Algebra.linearMap k (ResidueField (X.presheaf.stalk x)))
      ⟨(algebraMap k _).injective, hx⟩).symm.congrRight

/-- Under `zariskiTangentSpaceEquivDual`, the values of a tangent vector in the residue field
`κ(x)` are the images of its values in `k`. -/
@[simp]
theorem algebraMap_zariskiTangentSpaceEquivDual_apply
    (hx : Function.Surjective (algebraMap k (ResidueField (X.presheaf.stalk x))))
    (v : ZariskiTangentSpace X x) (w : ZariskiCotangentSpace X x) :
    algebraMap k (ResidueField (X.presheaf.stalk x)) (zariskiTangentSpaceEquivDual hx v w) =
      v w := by
  rw [zariskiTangentSpaceEquivDual, LinearEquiv.trans_apply,
    LinearMap.extendScalarsOfSurjectiveEquiv_symm_apply, LinearEquiv.congrRight_apply_apply,
    LinearMap.restrictScalars_apply]
  exact (LinearEquiv.ofBijective (Algebra.linearMap k (ResidueField (X.presheaf.stalk x)))
    ⟨(algebraMap k _).injective, hx⟩).apply_symm_apply (v w)

/-- The inverse of `zariskiTangentSpaceEquivDual` composes a functional with `k → κ(x)`. -/
@[simp]
theorem zariskiTangentSpaceEquivDual_symm_apply
    (hx : Function.Surjective (algebraMap k (ResidueField (X.presheaf.stalk x))))
    (v : Module.Dual k (ZariskiCotangentSpace X x)) (w : ZariskiCotangentSpace X x) :
    (zariskiTangentSpaceEquivDual hx).symm v w =
      algebraMap k (ResidueField (X.presheaf.stalk x)) (v w) := by
  rw [← algebraMap_zariskiTangentSpaceEquivDual_apply hx, LinearEquiv.apply_symm_apply]

end Dual

end

end AlgebraicGeometry

end TauCeti
