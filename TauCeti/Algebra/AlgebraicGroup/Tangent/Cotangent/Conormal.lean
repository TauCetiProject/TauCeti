/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
public import TauCeti.Algebra.AlgebraicGroup.IdentityLocus
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Cotangent
public import TauCeti.LinearAlgebra.Dual.BaseChange
import Mathlib.RingTheory.Flat.LocallyFree

/-!
# The conormal module of an identity locus

Let `G = Spec H` be an affine monoid over a commutative ring `k` with cotangent space `ω` at the
identity, and let `P → A` be a surjection of `k`-algebras with kernel `I`. Let `δ` be a point of `G`
over `P` that becomes the identity over `A`. The pullback of functions along `δ` sends the
augmentation ideal of `H` to `I`, so it induces an `A`-linear map `A ⊗[k] ω → I/I²`, the *conormal
map* of `δ`. It sends the class of `h` to the class of `δ(h) - ε(h)`.

If `Spec A` is the whole locus in `Spec P` where `δ` is the identity, then the conormal map is
surjective, so `I/I²` is a quotient of `A ⊗[k] ω`. If `ω` is finite projective, for instance if `G`
is smooth, and `I/I²` is projective of the same rank as `A ⊗[k] ω`, then the conormal map is an
isomorphism. A scheme of homomorphisms from a group with one relation has this form: `Spec P` is the
scheme of families of values at the generators, and `δ` is the value of the relator.

## Main definitions

* `WithConv.conormalMap`: the conormal map.
* `WithConv.conormalDualMap`: its dual, from the normal module `(I/I²)^∨` to the linear maps
  `ω → A`.

## Main results

* `WithConv.conormalMap_surjective`: it is surjective for the identity locus of `δ`.
* `WithConv.conormalMap_bijective`: it is bijective if both modules are projective and their ranks
  agree.
* `Derivation.algEquivSelf_tangentScalarExtensionEquiv_apply`: an element of `A ⊗ ω^∨` gives the
  same function on `G` as a tangent vector and as a linear map `ω → A`.

## References

* The Stacks Project, [Tag 01R1](https://stacks.math.columbia.edu/tag/01R1) (the conormal sheaf of
  an immersion).
-/

public section

open TensorProduct Coalgebra Algebra TauCeti.Bialgebra

namespace WithConv

variable {k H A : Type*} [CommRing k] [CommRing H] [Bialgebra k H] [CommRing A] [Algebra k A]
  {P : Extension k A} {δ : WithConv (H →ₐ[k] P.Ring)}

/-- A point whose identity ideal lies in `I` maps the augmentation ideal to `I`. -/
theorem augmentationIdeal_le_comap {R : Type*} [CommRing R] [Algebra k R]
    {g : WithConv (H →ₐ[k] R)} {I : Ideal R} (h : g.identityIdeal ≤ I) :
    AugmentationIdeal k H ≤ I.comap g.ofConv := fun a ha ↦ by
  have hε : counit (R := k) a = 0 := ha
  simpa [hε] using identityIdeal_le_iff.mp h a

/-- **The conormal map.** Let `δ` be a point of an affine monoid over `P` that becomes the identity
over `A`, for a surjection `P → A` with kernel `I`. The conormal map is the `A`-linear map
`A ⊗ ω → I/I²` that sends the class of `h` in the cotangent space `ω` at the identity to the class
of `δ(h) - ε(h)`. -/
noncomputable def conormalMap (h : δ.identityIdeal ≤ P.ker) :
    A ⊗[k] CotangentSpace k H →ₗ[A] P.Cotangent :=
  LinearMap.liftBaseChange A <|
    (P.cotangentEquivCotangentKer.symm.toLinearMap.restrictScalars k) ∘ₗ
      Ideal.mapCotangent _ P.ker δ.ofConv (augmentationIdeal_le_comap h)

/-- The conormal map sends `a ⊗ [x]` to `a` times the class of `δ(x) - ε(x)`. -/
@[simp]
theorem conormalMap_tmul_cotangentMap (h : δ.identityIdeal ≤ P.ker) (a : A) (x : H) :
    conormalMap h (a ⊗ₜ cotangentMap k H x) =
      a • Extension.Cotangent.mk ⟨δ.ofConv x - algebraMap k P.Ring (counit x),
        h (sub_mem_identityIdeal δ x)⟩ := by
  rw [conormalMap, LinearMap.liftBaseChange_tmul, cotangentMap_apply]
  refine congrArg (a • ·) (congrArg Extension.Cotangent.mk (Subtype.ext ?_))
  -- `Ideal.mapCotangent` is by definition the map of quotients that the restriction of `δ` induces.
  exact (map_sub δ.ofConv _ _).trans (by rw [AlgHom.commutes])

/-- If `Spec A` is the locus where `δ` is the identity, then its conormal map is surjective. -/
theorem conormalMap_surjective (h : δ.identityIdeal = P.ker) :
    Function.Surjective (conormalMap h.le) := by
  rw [← LinearMap.range_eq_top, ← top_le_iff,
    ← Extension.Cotangent.span_eq_top_of_span_eq_ker (P := P) _ (δ.identityIdeal_def.symm.trans h),
    Submodule.span_le]
  rintro _ ⟨x, rfl⟩
  exact ⟨1 ⊗ₜ cotangentMap k H x, by rw [conormalMap_tmul_cotangentMap, one_smul]⟩

/-- **The conormal module of an identity locus of the expected rank.** Let `Spec A` be the locus
where `δ` is the identity. If the cotangent space `ω` at the identity is finite projective,
and if the conormal module `I/I²` is projective and has the rank of `ω` at each maximal ideal of
`A`, then the conormal map `A ⊗ ω → I/I²` is bijective. -/
theorem conormalMap_bijective (h : δ.identityIdeal = P.ker)
    [Module.Finite k (CotangentSpace k H)] [Module.Projective k (CotangentSpace k H)]
    [Module.Projective A P.Cotangent]
    (hr : ∀ (m : Ideal A) [m.IsMaximal],
      Module.rankAtStalk (A ⊗[k] CotangentSpace k H) ⟨m, inferInstance⟩ =
        Module.rankAtStalk P.Cotangent ⟨m, inferInstance⟩) :
    Function.Bijective (conormalMap h.le) :=
  have : Module.Finite A P.Cotangent := .of_surjective _ (conormalMap_surjective h)
  Module.bijective_of_surjective_of_rankAtStalk_eq (conormalMap_surjective h) hr

/-- **The dual of the conormal map.** It sends a linear form `φ` on the conormal module `I/I²` to
the linear map on the cotangent space `ω` at the identity that sends the class of `x` to the value
of `φ` at the class of `δ(x) - ε(x)`. So it is a map from the normal module to the tangent vectors
at the identity with values in `A`. -/
noncomputable def conormalDualMap (h : δ.identityIdeal ≤ P.ker) :
    Module.Dual A P.Cotangent →ₗ[A] CotangentSpace k H →ₗ[k] A :=
  (LinearMap.liftBaseChangeEquiv A).symm.toLinearMap ∘ₗ (conormalMap h).dualMap

@[simp]
theorem conormalDualMap_apply_cotangentMap (h : δ.identityIdeal ≤ P.ker)
    (φ : Module.Dual A P.Cotangent) (x : H) :
    conormalDualMap h φ (cotangentMap k H x) =
      φ (Extension.Cotangent.mk ⟨δ.ofConv x - algebraMap k P.Ring (counit x),
        h (sub_mem_identityIdeal δ x)⟩) := by
  simp [conormalDualMap, LinearMap.liftBaseChangeEquiv_symm_apply]

/-- If `Spec A` is the locus where `δ` is the identity, then the dual of its conormal map is
injective. -/
theorem conormalDualMap_injective (h : δ.identityIdeal = P.ker) :
    Function.Injective (conormalDualMap h.le) :=
  (LinearMap.liftBaseChangeEquiv A).symm.injective.comp <|
    LinearMap.dualMap_injective_of_surjective (conormalMap_surjective h)

/-- If the conormal map is bijective, then so is its dual. -/
theorem conormalDualMap_bijective {h : δ.identityIdeal ≤ P.ker}
    (hb : Function.Bijective (conormalMap h)) : Function.Bijective (conormalDualMap h) :=
  (LinearMap.liftBaseChangeEquiv A).symm.bijective.comp
    (LinearEquiv.ofBijective _ hb).dualMap.bijective

end WithConv

/-- Let the cotangent space `ω` at the identity be finite projective. The tangent vector of an
element `z` of `A ⊗ ω^∨`, as a derivation, has at `x` the value of `z`, as a linear map `ω → A`, at
the class of `x`. -/
theorem Derivation.algEquivSelf_tangentScalarExtensionEquiv_apply {k H A : Type*} [CommRing k]
    [CommRing H] [Bialgebra k H] [CommRing A] [Algebra k A] [Module.Finite k (CotangentSpace k H)]
    [Module.Projective k (CotangentSpace k H)] (z : A ⊗[k] Module.Dual k (CotangentSpace k H))
    (x : H) :
    CounitAlgebra.algEquivSelf k H A (tangentScalarExtensionEquiv z x) =
      TauCeti.Module.Dual.baseChangeLinearMapEquiv z (cotangentMap k H x) := by
  induction z using TensorProduct.inductionOn with
  | add z w hz hw =>
    rw [map_add, map_add, LinearMap.add_apply, _root_.add_apply, map_add, hz, hw]
  | tmul a φ =>
    rw [algEquivSelf_tangentScalarExtensionEquiv_tmul_apply,
      Module.Dual.baseChangeLinearMapEquiv_tmul_apply]
