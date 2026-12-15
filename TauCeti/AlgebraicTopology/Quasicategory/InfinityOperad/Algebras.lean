/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Sections
public import TauCeti.AlgebraicTopology.Quasicategory.InfinityOperad.Functors
public import TauCeti.AlgebraicTopology.SimplicialSet.WeaklyContractible

/-!
# Algebras over an `∞`-operad and commutative algebra objects

For maps `p : O^⊗ ⟶ N(Fin_*)` and `q : C^⊗ ⟶ N(Fin_*)`, the algebras over `p` with values in `q`
are the maps over `N(Fin_*)` that send the `p`-coCartesian edges over inert maps to
`q`-coCartesian edges. They form the full subcomplex `SSet.InfinityOperad.functors p q` of the
relative functor complex. For a symmetric monoidal quasicategory `q` these are the
`O`-algebras `Alg_O(C)` of Lurie: the sections over `O^⊗` of the pullback of `C^⊗` along `p` are
the maps `O^⊗ ⟶ C^⊗` over `N(Fin_*)`, so no `O`-monoidal structure on the pullback is needed to
define them.

This file adds evaluation at a color and the commutative algebra objects.

* `SSet.InfinityOperad.functors.evalColor p q x`: for a color `x` of `p`, a vertex of the fiber of
  `p` over `⟨1⟩`, the evaluation `Alg_O(C) ⟶ C` at `x`, with values in the fiber of `q` over
  `⟨1⟩`. On vertices it evaluates the map of `∞`-operads at `x`
  (`SSet.InfinityOperad.functors.coe_evalColor_app`), and it is compatible with identities and
  composites (`SSet.InfinityOperad.functors.evalColor_id_app`,
  `SSet.InfinityOperad.functors.evalColor_comp_app`).
* `SSet.InfinityOperad.commAlgebras q`: the commutative algebra objects `CAlg(C)` of `q`, the
  algebras over the identity of `N(Fin_*)`, the commutative `∞`-operad. It is the full subcomplex
  of the sections `SSet.coherentSections q` on the sections that send every edge over an inert
  map to a `q`-coCartesian edge (`SSet.InfinityOperad.commAlgebras_eq_fullEnhancedSubcategory`),
  and it contains the coCartesian sections
  (`SSet.InfinityOperad.coCartesianSections_le_commAlgebras`). It is a quasicategory when `q` is an
  inner fibration.
* `SSet.InfinityOperad.commAlgebras.forget q`: the forgetful functor `CAlg(C) ⟶ C`, evaluation at
  the unique color `⟨1⟩` of the commutative `∞`-operad.
* `SSet.InfinityOperad.functors.isTerminalOfIsIso`: the algebras in the terminal symmetric monoidal
  quasicategory, an isomorphism onto `N(Fin_*)`, form a terminal simplicial set, for every `p`.

The commutative algebra object of a commutative monoid object of a symmetric monoidal category is
in `TauCeti.CategoryTheory.CategoryOfOperators.CommMon`.

## References

* J. Lurie, *Higher Algebra*, Definition 2.1.3.1 and Example 2.1.3.5.
-/

public section

open CategoryTheory Limits MonoidalCategory TauCeti Opposite Simplicial

universe u

namespace SSet.InfinityOperad

variable {X Y Z : SSet.{u}} (p : X ⟶ nerve FinPointed.{u}) (q : Y ⟶ nerve FinPointed.{u})
  (r : Z ⟶ nerve FinPointed.{u})

namespace functors

/-- **Evaluation of algebras at a color.** For a color `x` of `p`, a vertex of the fiber of `p`
over `⟨1⟩`, the map from the algebras over `p` with values in `q` to the fiber of `q` over `⟨1⟩`
that evaluates the underlying functor on colors at `x`. -/
noncomputable def evalColor (x : (fiber p (FinPointed.mk 1).vertex : SSet) _⦋0⦌) :
    (functors p q : SSet) ⟶ fiber q (FinPointed.mk 1).vertex :=
  underlying p q ≫ evalAt x _

/-- Evaluation at a color is the underlying functor on colors followed by evaluation. -/
lemma evalColor_def (x : (fiber p (FinPointed.mk 1).vertex : SSet) _⦋0⦌) :
    evalColor p q x = underlying p q ≫ evalAt x _ :=
  (rfl)

variable {p q r}

/-- On vertices, evaluation at a color evaluates the map of `∞`-operads at that color. -/
@[simp]
lemma coe_evalColor_app (x : (fiber p (FinPointed.mk 1).vertex : SSet) _⦋0⦌)
    (f : (functors p q : SSet) _⦋0⦌) :
    dsimp% ((evalColor p q x).app _ f).val = (obj₀Equiv f).hom.app _ x.val := by
  rw [evalColor_def, NatTrans.comp_app, ConcreteCategory.comp_apply,
    ← (ihomObj₀Equiv _ _).symm_apply_apply ((underlying p q).app _ f),
    ihomObj₀Equiv_underlying_app, evalAt_app_ihomObj₀Equiv_symm, fiber.coe_map_app]

/-- Evaluating a composite of maps of `∞`-operads at a color evaluates the second map at the
value of the first. -/
@[simp]
lemma evalColor_comp_app (x : (fiber p (FinPointed.mk 1).vertex : SSet) _⦋0⦌)
    (f : (functors p q : SSet) _⦋0⦌) (g : (functors q r : SSet) _⦋0⦌) :
    dsimp% (evalColor p r x).app _ ((comp p q r).app _ (f, g)) =
      (evalColor q r ((evalColor p q x).app _ f)).app _ g := by
  apply Subtype.ext
  rw [coe_evalColor_app, coe_evalColor_app, coe_evalColor_app, obj₀Equiv_comp_app, Hom.comp_hom]
  rfl

/-- Evaluating the identity map of `∞`-operads at a color gives that color. -/
@[simp]
lemma evalColor_id_app (x : (fiber p (FinPointed.mk 1).vertex : SSet) _⦋0⦌)
    (a : (𝟙_ SSet.{u}) _⦋0⦌) :
    dsimp% (evalColor p p x).app _ ((id p).app _ a) = x := by
  apply Subtype.ext
  simp

variable (p q)

/-- When `q` is an isomorphism, every relative functor is a map of `∞`-operads. -/
lemma eq_top_of_isIso [IsIso q] : functors p q = ⊤ := by
  rw [functors_eq_fullEnhancedSubcategory]
  exact top_unique ((le_fullEnhancedSubcategory_iff _ _).2 fun _ _ _ _ _ _ _ ↦
    Edge.isCoCartesian_of_isIso _ q)

/-- **Algebras in the terminal symmetric monoidal quasicategory.** When `q` is an isomorphism onto
`N(Fin_*)`, the algebras over any `p` with values in `q` form a terminal simplicial set. -/
noncomputable def isTerminalOfIsIso [IsIso q] : IsTerminal (functors p q : SSet) :=
  (by rw [ihomOver_eq_fiber]; exact fiber.isTerminalOfIsIso _ _ :
    IsTerminal (ihomOver q p : SSet)).ofIso
      ((Subcomplex.topIso (ihomOver q p : SSet)).symm ≪≫ eqToIso (by rw [eq_top_of_isIso]))

end functors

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
  rw [commAlgebras_eq_fullEnhancedSubcategory]
  exact (le_fullEnhancedSubcategory_iff _ _).2 fun s hs _ _ e _ ↦
    mem_coCartesianSections_obj_zero_iff.1 hs e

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
