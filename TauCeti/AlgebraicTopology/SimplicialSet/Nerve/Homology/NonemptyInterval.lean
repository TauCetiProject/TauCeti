/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Basic
public import TauCeti.Order.Interval.Basic
import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Homology.Homotopy
import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Homology.TheoremA

/-!
# The homology of the poset of closed intervals

For any preorder `T`, the map sending a nonempty closed interval of `T` to its greatest element
induces an isomorphism on the homology of nerves. This is Quillen's Theorem A: the intervals
`[a, b]` with `b ≤ t` are conically contractible, by `[a, b] ≤ [a, t] ≥ [t, t]`.

## Main declarations

* `TauCeti.quasiIso_chainComplexMap_nerveMap_sndHom`: the poset of closed intervals of `T` has the
  homology of `T`.

## References

* D. Quillen, *Higher algebraic K-theory: I*, Lecture Notes in Math. 341 (1973), Section 1.
* D. Quillen, *Homotopy properties of the poset of nontrivial p-subgroups of a group*, Adv. Math. 28
  (1978), 101–128, Section 1, for conically contractible posets.
-/

public section

noncomputable section

open CategoryTheory Limits

universe u v' u'

namespace TauCeti

variable {A : Type u'} [Category.{v'} A] [HasCoproducts.{u} A]
  (T : Type u) [Preorder T] (R : A)

/-- The intervals with greatest element at most `t` contract to `[t, t]`, through
`[a, b] ≤ [a, t] ≥ [t, t]`. -/
private lemma isIso_homologyMap_terminal_nerve_costructuredArrow_sndHom [Preadditive A]
    [CategoryWithHomology A] (t : T) (n : ℕ) :
    IsIso (SSet.homologyMap (terminal.from (nerve
      (CostructuredArrow (NonemptyInterval.sndHom T).monotone.functor t))) R n) := by
  -- The comma category is thin, but it is not the category of a preorder, so
  -- `nerve.isIso_homologyMap_terminal_of_forall_le` does not apply.
  let F := (NonemptyInterval.sndHom T).monotone.functor
  let extend (X : CostructuredArrow F t) : CostructuredArrow F t :=
    CostructuredArrow.mk (S := F) (Y := (⟨(X.left.fst, t), X.left.fst_le_snd.trans X.hom.le⟩ :
      NonemptyInterval T)) (𝟙 t)
  let G : CostructuredArrow F t ⥤ CostructuredArrow F t :=
    { obj := extend
      map f := CostructuredArrow.homMk (homOfLE ⟨f.left.le.1, le_rfl⟩) }
  let c : CostructuredArrow F t :=
    CostructuredArrow.mk (S := F) (Y := NonemptyInterval.pure t) (𝟙 t)
  have h₁ : 𝟭 _ ⟶ G :=
    { app X := CostructuredArrow.homMk (homOfLE ⟨le_rfl, X.hom.le⟩) }
  have h₂ : (Functor.const _).obj c ⟶ G :=
    { app X := CostructuredArrow.homMk (homOfLE ⟨X.left.fst_le_snd.trans X.hom.le, le_rfl⟩) }
  exact ((Zigzag.of_hom h₁).trans (Zigzag.of_inv h₂)).isIso_homologyMap_terminal_nerve R n

/-- **The nerve of the poset of nonempty closed intervals of `T` has the homology of the nerve of
`T`.** The map which sends an interval to its greatest element induces a quasi-isomorphism of chain
complexes. -/
theorem quasiIso_chainComplexMap_nerveMap_sndHom [Abelian A] [AB4OfSize.{u} A] :
    QuasiIso (SSet.chainComplexMap (nerveMap (NonemptyInterval.sndHom T).monotone.functor) R) :=
  Functor.quasiIso_chainComplexMap_nerveMap_of_costructuredArrow
    (isIso_homologyMap_terminal_nerve_costructuredArrow_sndHom T R)

end TauCeti
