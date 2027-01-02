/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.InvertibleObject
public import TauCeti.AlgebraicGeometry.Shtuka.Twisted.LineBundleAction
public import TauCeti.CategoryTheory.Monoidal.Action.ActionCategory.Basic

/-!
# The quotient of twisted shtukas by line bundles

Let `X` be a scheme over a finite field `k` and `S` a scheme over `k`. Line bundles on `X` act on
the twisted shtukas over `S` by tensor product
(`TauCeti/AlgebraicGeometry/Shtuka/Twisted/LineBundleAction.lean`). This file defines the quotient
by this action. Its objects are the twisted shtukas, and a morphism `E ⟶ F` is represented by a line
bundle `L` on `X` with a morphism `L ⊙ₗ E ⟶ F` of twisted shtukas, up to isomorphisms of `L`. In
particular the automorphisms of the trivial line bundle, that is, the scalars, become trivial in the
quotient: this is a quotient by the groupoid of line bundles, and not only by the group of their
isomorphism classes.

The isomorphisms of the quotient are represented by the pairs of a line bundle `L` and an
isomorphism `L ⊙ₗ E ≅ F`. By definition, the moduli stack of `PGL_n`-shtukas is the quotient of the
moduli stack of twisted shtukas of rank `n` by this action. So the groupoid of its points over `S`
is, before passing to the associated stack, the groupoid of isomorphisms of the category defined
here.

## Main declarations

* `TwistedShtuka.PicardQuotient`: the quotient of the category of twisted shtukas by line bundles;
* `TwistedShtuka.PicardQuotient.proj`: the projection, which is the identity on objects;
* `TwistedShtuka.PicardQuotient.isIso_homMk_iff`: the isomorphisms of the quotient;
* `TwistedShtuka.PicardQuotient.nonempty_iso_iff`: two twisted shtukas are isomorphic in the
  quotient exactly when one is isomorphic to a tensor product of the other with a line bundle.

The general facts on action categories apply; for instance two morphisms of twisted shtukas become
equal in the quotient exactly when they differ by an automorphism of the trivial line bundle
(`MonoidalActionCategory.inclusion_map_eq_inclusion_map_iff`).

## References

* Z. Yun and W. Zhang, *Shtukas and the Taylor expansion of L-functions (II)*, Section 3.2.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalLeftAction

universe w w' u

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme

noncomputable section

variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] {a : ℕ}
  {ha : Nat.card k = p ^ a} {X : Scheme.{u}} {f : X ⟶ Spec (.of k)} {S : Over (Spec (.of k))}
  {σ : Type w} {I : Type w'} [Fintype I] {m : ℕ}

namespace TwistedShtuka

section

variable (𝔇 : FrobeniusDivisors ha f S σ) (c : I → Fin m) (n : ℕ) (x : I → (S ⟶ Over.mk f))
  (μ : I → ℤˣ) (δ : σ →₀ ℤ)

/-- The **quotient of the category of twisted shtukas by the groupoid of line bundles on `X`**,
which act by tensor product. A morphism `E ⟶ F` is represented by a line bundle `L` on `X`
and a morphism `L ⊙ₗ E ⟶ F` of twisted shtukas (`MonoidalActionCategory.homMk`), up to isomorphisms
of `L`. -/
abbrev PicardQuotient : Type _ :=
  MonoidalActionCategory (InvertibleSheaf X) (TwistedShtuka 𝔇 c n x μ δ)

/-- The projection from twisted shtukas to their quotient by line bundles on `X`. It is the identity
on objects, and sends `φ : E ⟶ F` to the trivial line bundle with `𝟙_ ⊙ₗ E ≅ E ⟶ F`. -/
abbrev PicardQuotient.proj : TwistedShtuka 𝔇 c n x μ δ ⥤ PicardQuotient 𝔇 c n x μ δ :=
  MonoidalActionCategory.inclusion (InvertibleSheaf X) (TwistedShtuka 𝔇 c n x μ δ)

end

namespace PicardQuotient

variable {𝔇 : FrobeniusDivisors ha f S σ} {c : I → Fin m} {n : ℕ} {x : I → (S ⟶ Over.mk f)}
  {μ : I → ℤˣ} {δ : σ →₀ ℤ}

/-- **Isomorphisms of the quotient.** The morphism of the quotient represented by a line bundle `L`
and `φ : L ⊙ₗ E ⟶ F` is an isomorphism exactly when `φ` is an isomorphism of twisted shtukas. -/
theorem isIso_homMk_iff {E F : PicardQuotient 𝔇 c n x μ δ} {L : InvertibleSheaf X}
    (φ : L ⊙ₗ E.of ⟶ F.of) : IsIso (MonoidalActionCategory.homMk L φ) ↔ IsIso φ :=
  (MonoidalActionCategory.isIso_homMk_iff φ).trans (and_iff_right inferInstance)

/-- Two twisted shtukas `E` and `F` are isomorphic in the quotient exactly when `F` is isomorphic to
the tensor product of `E` with a line bundle on `X`. -/
theorem nonempty_iso_iff {E F : PicardQuotient 𝔇 c n x μ δ} :
    Nonempty (E ≅ F) ↔ ∃ L : InvertibleSheaf X, Nonempty (L ⊙ₗ E.of ≅ F.of) :=
  MonoidalActionCategory.nonempty_iso_iff.trans
    (exists_congr fun _ ↦ and_iff_right inferInstance)

end PicardQuotient

end TwistedShtuka

end

end TauCeti.AlgebraicGeometry
