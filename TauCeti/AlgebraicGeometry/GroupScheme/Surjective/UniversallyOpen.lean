/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
public import Mathlib.CategoryTheory.Monoidal.Grp
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import TauCeti.AlgebraicGeometry.GroupScheme.BaseChange
import TauCeti.AlgebraicGeometry.GroupScheme.Surjective.AlgClosed
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Descent
import TauCeti.CategoryTheory.Comma.Over

/-!
# Universally open homomorphisms onto geometrically connected group schemes

Let `φ : G ⟶ H` be a homomorphism of group schemes over a field `k`, with `H` geometrically
connected and locally of finite type. If `φ` is universally open, for instance flat and locally of
finite presentation, then `φ` is surjective.

The base change of `φ` to an algebraic closure `K` of `k` is open onto the connected group scheme
`H_K`, hence surjective (`TauCeti.GroupScheme.surjective_of_isOpen_range`), and surjectivity
descends from `K` to `k`.

This applies to the Lang map of a commutative group scheme over a finite field, which is étale.

## Main results

* `TauCeti.GroupScheme.surjective_of_universallyOpen`: a universally open homomorphism of group
  schemes over a field onto a geometrically connected one locally of finite type is surjective.

## References

* J. S. Milne, *Algebraic Groups*, Cambridge Stud. Adv. Math. 170 (2017), Theorem 17.96
  (Lang's theorem).
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace TauCeti.GroupScheme

universe u

/-- **A universally open homomorphism onto a geometrically connected group scheme is
surjective.** Let `φ : G ⟶ H` be a homomorphism of group schemes over a field `k`, with `H`
geometrically connected and locally of finite type. If `φ` is universally open, for instance flat
and locally of finite presentation, then `φ` is surjective. -/
theorem surjective_of_universallyOpen {k : Type u} [Field k]
    {G H : Grp (Over (Spec (CommRingCat.of k)))} (φ : G ⟶ H)
    [LocallyOfFiniteType H.X.hom] [GeometricallyConnected H.X.hom]
    [UniversallyOpen φ.hom.hom.left] : Surjective φ.hom.hom.left := by
  let f := φ.hom.hom
  -- Base change to an algebraic closure `K` of `k`.
  let K := AlgebraicClosure k
  let s : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of k) :=
    Spec.map (CommRingCat.ofHom (algebraMap k K))
  let φK := (Over.pullback s).mapGrp.map φ
  -- `φK` is `(Over.pullback s).map f` on the underlying objects of `Over (Spec K)`, by
  -- definition of `Functor.mapGrp`, so its underlying morphism of schemes is `fK`.
  let fK : pullback G.X.hom s ⟶ pullback H.X.hom s := ((Over.pullback s).map f).left
  -- The base change of `f` is a base change of `f` as a morphism of schemes.
  have hsq : IsPullback fK (pullback.fst G.X.hom s) (pullback.fst H.X.hom s) f.left :=
    Over.isPullback_pullback_map_left s f
  have hopen : IsOpenMap fK := UniversallyOpen.universally_isOpenMap (f := f.left) _ _ _ hsq
  -- The target of `φK` is `(Over.pullback s).mapGrp.obj H`, whose underlying scheme is
  -- `pullback H.X.hom s` by definition; it is connected because `H` is geometrically connected.
  have : ConnectedSpace ((Over.pullback s).mapGrp.obj H).X.left :=
    GeometricallyConnected.geometrically_connectedSpace (f := H.X.hom) s _ _
      (IsPullback.of_hasPullback H.X.hom s)
  have : LocallyOfFiniteType ((Over.pullback s).mapGrp.obj H).X.hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd H.X.hom s))
  have : Surjective fK := surjective_of_isOpen_range (K := K) φK.hom.hom hopen.isOpen_range
  -- Surjectivity descends along the faithfully flat base change `H_K ⟶ H`.
  exact MorphismProperty.of_isPullback_of_surjective_of_flat_of_quasiCompact (P := @Surjective)
    hsq this

end TauCeti.GroupScheme
