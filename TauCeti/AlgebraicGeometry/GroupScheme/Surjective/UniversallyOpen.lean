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
import TauCeti.AlgebraicGeometry.GroupScheme.Surjective.AlgClosed
import TauCeti.CategoryTheory.Comma.Over

/-!
# Universally open homomorphisms onto geometrically connected group schemes

Let `φ : G ⟶ H` be a homomorphism of group schemes locally of finite type over a field `k`, with
`H` geometrically connected. If `φ` is universally open, for instance flat and locally of finite
presentation, then `φ` is surjective.

The base change of `φ` to an algebraic closure `K` of `k` is open onto the connected group scheme
`H_K`, hence surjective (`TauCeti.GroupScheme.surjective_of_isOpen_range`), and surjectivity
descends from `K` to `k`.

This applies to the Lang map of a commutative group scheme over a finite field, which is étale.

## Main results

* `TauCeti.GroupScheme.surjective_of_universallyOpen`: a universally open homomorphism of group
  schemes locally of finite type over a field onto a geometrically connected one is surjective.

## References

* J. S. Milne, *Algebraic Groups*, Cambridge Stud. Adv. Math. 170 (2017), the proof of
  Theorem 16.1.
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace TauCeti.GroupScheme

universe u

/-- **A universally open homomorphism onto a geometrically connected group scheme is
surjective.** Let `φ : G ⟶ H` be a homomorphism of group schemes locally of finite type over a
field `k`, with `H` geometrically connected. If `φ` is universally open, for instance flat and
locally of finite presentation, then `φ` is surjective. -/
theorem surjective_of_universallyOpen {k : Type u} [Field k]
    {G H : Grp (Over (Spec (CommRingCat.of k)))} (φ : G ⟶ H) [LocallyOfFiniteType G.X.hom]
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
  -- The source and target of `φK` are `(Over.pullback s).obj G.X` and
  -- `(Over.pullback s).obj H.X`, by definition of `Functor.mapGrp` and `Over.pullback_obj`; the
  -- next three instances are stated for their structure morphisms.
  have : LocallyOfFiniteType ((Over.pullback s).mapGrp.obj G).X.hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd G.X.hom s))
  have : LocallyOfFiniteType ((Over.pullback s).mapGrp.obj H).X.hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd H.X.hom s))
  have : ConnectedSpace ((Over.pullback s).mapGrp.obj H).X.left :=
    GeometricallyConnected.geometrically_connectedSpace (f := H.X.hom) s _ _
      (IsPullback.of_hasPullback H.X.hom s)
  have : Surjective fK := surjective_of_isOpen_range (K := K) φK.hom.hom hopen.isOpen_range
  -- Surjectivity descends along the surjective base change `H_K ⟶ H`.
  have : Surjective s := ⟨fun x ↦ ⟨IsLocalRing.closedPoint K, Subsingleton.elim _ _⟩⟩
  have : Surjective (fK ≫ pullback.fst H.X.hom s) := inferInstance
  rw [hsq.w] at this
  exact Surjective.of_comp (pullback.fst G.X.hom s) f.left

end TauCeti.GroupScheme
