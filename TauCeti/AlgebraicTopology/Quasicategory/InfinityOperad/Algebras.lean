/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.InfinityOperad.Functors

/-!
# Algebras over an `∞`-operad and commutative algebra objects

For maps `p : O^⊗ ⟶ N(Fin_*)` and `q : C^⊗ ⟶ N(Fin_*)`, the algebras over `p` with values in `q`
are the maps over `N(Fin_*)` that send the `p`-coCartesian edges over inert maps to
`q`-coCartesian edges. They form the full subcomplex `SSet.InfinityOperad.functors p q` of the
relative functor complex. For a symmetric monoidal quasicategory `q` these are the
`O`-algebras `Alg_O(C)` of Lurie: the sections over `O^⊗` of the pullback of `C^⊗` along `p` are
the maps `O^⊗ ⟶ C^⊗` over `N(Fin_*)`, so no `O`-monoidal structure on the pullback is needed to
define them.

This file adds the commutative algebra objects and their forgetful functor. Evaluation at a color,
`SSet.InfinityOperad.functors.evalColor p q x`, and the algebras in a left fibration or an
isomorphism (`SSet.InfinityOperad.functors.eq_top_of_leftFibration`,
`SSet.InfinityOperad.functors.isTerminalOfIsIso`) are stated for arbitrary maps of
`∞`-operads in `TauCeti.AlgebraicTopology.Quasicategory.InfinityOperad.Functors`.

* `SSet.InfinityOperad.commAlgebras q`: the commutative algebra objects `CAlg(C)` of `q`, the
  algebras over the identity of `N(Fin_*)`, the commutative `∞`-operad. It is the full subcomplex
  of the sections `SSet.coherentSections q` on the sections that send every edge over an inert
  map to a `q`-coCartesian edge (`SSet.InfinityOperad.commAlgebras_eq_fullEnhancedSubcategory`),
  and it contains the coCartesian sections
  (`SSet.InfinityOperad.coCartesianSections_le_commAlgebras`). It is a quasicategory when `q` is an
  inner fibration.
* `SSet.InfinityOperad.commAlgebras.forget q`: the forgetful functor `CAlg(C) ⟶ C`, evaluation at
  the unique color `⟨1⟩` of the commutative `∞`-operad.

The commutative algebra object of a commutative monoid object of a symmetric monoidal category is
in `TauCeti.CategoryTheory.CategoryOfOperators.CommMon.Quasicategory`.

## References

* J. Lurie, *Higher Algebra*, Definition 2.1.3.1 and Example 2.1.3.5.
-/

public section

open CategoryTheory MonoidalCategory TauCeti Opposite Simplicial

universe u

namespace SSet.InfinityOperad

variable {Y : SSet.{u}} (q : Y ⟶ nerve FinPointed.{u})

/-- **The commutative algebra objects** `CAlg(C)` of `q : C^⊗ ⟶ N(Fin_*)`: the algebras over the
commutative `∞`-operad, the identity of `N(Fin_*)`. They are sections of `q`; see
`SSet.InfinityOperad.commAlgebras_eq_fullEnhancedSubcategory`. -/
abbrev commAlgebras : (coherentSections q : SSet).Subcomplex :=
  functors (𝟙 (nerve FinPointed.{u})) q

/-- The commutative algebra objects are the full subcomplex of the sections of `q` on the sections
that send every edge over an inert map to a `q`-coCartesian edge. -/
lemma commAlgebras_eq_fullEnhancedSubcategory :
    commAlgebras q = (coherentSections q : SSet).fullEnhancedSubcategory fun s ↦
      ∀ ⦃x y : (nerve FinPointed.{u}) _⦋0⦌⦄ (e : Edge x y), FinPointed.inert e.edge.hom →
        (e.map (ihomOver.obj₀Equiv s).val).IsCoCartesian q := by
  rw [commAlgebras, functors_eq_fullEnhancedSubcategory]
  congr 1
  funext s
  -- Every edge is coCartesian for the identity, and the identity does not move edges.
  refine propext ⟨fun h x y e hi ↦ h e (Edge.isCoCartesian_of_isIso _ _) (by simpa using hi),
    fun h x y e _ hi ↦ h e (by simpa using hi)⟩

variable {q} in
/-- A section of `q` is a commutative algebra object exactly when it sends every edge over an
inert map to a `q`-coCartesian edge. -/
@[simp]
lemma mem_commAlgebras_obj₀_iff (s : (coherentSections q : SSet) _⦋0⦌) :
    s ∈ (commAlgebras q).obj (op ⦋0⦌) ↔
      ∀ ⦃x y : (nerve FinPointed.{u}) _⦋0⦌⦄ (e : Edge x y), FinPointed.inert e.edge.hom →
        (e.map (ihomOver.obj₀Equiv s).val).IsCoCartesian q := by
  rw [commAlgebras_eq_fullEnhancedSubcategory, mem_fullEnhancedSubcategory_obj_zero_iff]

/-- Every coCartesian section of `q` is a commutative algebra object. -/
lemma coCartesianSections_le_commAlgebras : coCartesianSections q ≤ commAlgebras q := by
  simpa only [coCartesianFunctors_id_left] using functors.coCartesianFunctors_le (𝟙 _) q

namespace commAlgebras

/-- **The forgetful functor** `CAlg(C) ⟶ C` from the commutative algebra objects of `q` to the
fiber of `q` over `⟨1⟩`: evaluation at the unique color `⟨1⟩` of the commutative `∞`-operad. -/
noncomputable def forget : (commAlgebras q : SSet) ⟶ fiber q (FinPointed.mk 1).vertex :=
  functors.evalColor (𝟙 _) q (fiber.basePoint (𝟙 _) rfl)

/-- The forgetful functor is evaluation at the color `⟨1⟩`. -/
lemma forget_def :
    forget q = functors.evalColor (𝟙 _) q (fiber.basePoint (𝟙 _) rfl) :=
  (rfl)

variable {q} in
/-- The underlying object of a commutative algebra object is its value at `⟨1⟩`. -/
@[simp]
lemma coe_forget_app (A : (commAlgebras q : SSet) _⦋0⦌) :
    dsimp% ((forget q).app _ A).val =
      (functors.obj₀Equiv A).hom.app _ (FinPointed.mk 1).vertex := by
  rw [forget_def, functors.coe_evalColor_app]
  exact congrArg _ (fiber.coe_basePoint _ _)

end commAlgebras

end SSet.InfinityOperad
