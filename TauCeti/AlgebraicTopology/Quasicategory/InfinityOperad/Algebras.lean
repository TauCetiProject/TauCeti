/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.InfinityOperad.RelativeAlgebras
public import TauCeti.AlgebraicTopology.Quasicategory.Monoidal
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Cancellation

/-!
# Commutative and associative algebra objects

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
* `SSet.InfinityOperad.assocAlgebras p`: the associative algebra objects `Alg(C)` of a monoidal
  quasicategory `p : C^⊗ ⟶ N(Assoc^⊗)`, the algebras over the associative `∞`-operad in the
  sense of `SSet.InfinityOperad.algebras`: the sections of `p` sending every edge over an inert
  map to a `p`-coCartesian edge (`SSet.InfinityOperad.mem_assocAlgebras_obj₀_iff`).
* `SSet.InfinityOperad.assocAlgebras.forget p`: the forgetful functor `Alg(C) ⟶ C`, evaluation at
  the unique color `⟨1⟩` of the associative `∞`-operad.
* `SSet.InfinityOperad.commAlgebras.toAssocAlgebras sq`: for the underlying monoidal
  quasicategory `p` of a symmetric monoidal quasicategory `q`, the base change of `q` along
  `N(Assoc^⊗) ⟶ N(Fin_*)` (`SSet.SymmetricMonoidal.monoidalQuasicategory_of_isPullback`), the map
  `CAlg(C) ⟶ Alg(C)` restricting a commutative algebra object along `N(Assoc^⊗) ⟶ N(Fin_*)`. It
  commutes with the two forgetful functors
  (`SSet.InfinityOperad.commAlgebras.toAssocAlgebras_comp_forget_ι`).

The commutative algebra object of a commutative monoid object of a symmetric monoidal category is
in `TauCeti.CategoryTheory.CategoryOfOperators.CommMon.Quasicategory`.

## References

* J. Lurie, *Higher Algebra*, Definition 2.1.3.1, Example 2.1.3.5 and Definition 4.1.3.16.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory TauCeti Opposite Simplicial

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

/-- The commutative algebra objects are the algebras over the commutative `∞`-operad. -/
lemma algebras_id_eq_commAlgebras : algebras (𝟙 (nerve FinPointed.{u})) q = commAlgebras q :=
  functorsOver_id_left _ _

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

/-! ### Associative algebra objects -/

section Assoc

variable {X : SSet.{u}} (p : X ⟶ nerve Assoc.{u})

/-- **The associative algebra objects** `Alg(C)` of `p : C^⊗ ⟶ N(Assoc^⊗)`, for instance of a
monoidal quasicategory: the algebras over the associative `∞`-operad. They are sections of `p`;
see `SSet.InfinityOperad.mem_assocAlgebras_obj₀_iff`. -/
abbrev assocAlgebras : (coherentSections p : SSet).Subcomplex :=
  algebras.{u} (nerveMap Assoc.toFinPointed.{u}) p

variable {p} in
/-- For an inner fibration `p`, a section of `p` is an associative algebra object exactly when it
sends every edge over an inert map to a `p`-coCartesian edge. -/
lemma mem_assocAlgebras_obj₀_iff [InnerFibration p] (s : (coherentSections p : SSet) _⦋0⦌) :
    s ∈ (assocAlgebras p).obj (op ⦋0⦌) ↔
      ∀ ⦃x y : (nerve Assoc.{u}) _⦋0⦌⦄ (e : Edge x y),
        FinPointed.inert (e.map (nerveMap Assoc.toFinPointed.{u})).edge.hom →
          (e.map (ihomOver.obj₀Equiv s).val).IsCoCartesian p := by
  rw [assocAlgebras, mem_algebras_obj₀_iff]
  refine forall₂_congr fun x y ↦ forall_congr' fun e ↦ ?_
  have hs : ((e.map (ihomOver.obj₀Equiv s).val).map p).edge = e.edge :=
    (e.map_map_edge_of_comp_eq (ihomOver.obj₀Equiv s).property).trans (Edge.map_edge _ _)
  refine ⟨fun h hi ↦ ?_, fun h he hi ↦ ?_⟩
  · have he := Assoc.isCoCartesian_of_inert e hi
    exact (h he hi).of_comp (he.of_edge_eq hs.symm)
  · exact (h hi).comp (he.of_edge_eq hs.symm)

namespace assocAlgebras

/-- **The forgetful functor** `Alg(C) ⟶ C` from the associative algebra objects of `p` to the
fiber of `p` over `⟨1⟩`, the underlying quasicategory of `p`: evaluation at the unique color `⟨1⟩`
of the associative `∞`-operad. -/
noncomputable def forget :
    (assocAlgebras p : SSet) ⟶ fiber p (nerveEquiv.symm (Assoc.mk 1)) :=
  functorsOver.evalColor.{u} (nerveMap Assoc.toFinPointed.{u}) (𝟙 _) p
    (nerveEquiv.symm (Assoc.mk 1)) (fiber.basePoint (x := nerveEquiv.symm (Assoc.mk 1)) (𝟙 _) rfl)

/-- The forgetful functor is evaluation at the color `⟨1⟩`. -/
lemma forget_def :
    forget p = functorsOver.evalColor.{u} (nerveMap Assoc.toFinPointed.{u}) (𝟙 _) p
      (nerveEquiv.symm (Assoc.mk 1))
      (fiber.basePoint (x := nerveEquiv.symm (Assoc.mk 1)) (𝟙 _) rfl) :=
  (rfl)

variable {p} in
/-- The underlying object of an associative algebra object is its value at `⟨1⟩`. -/
@[simp]
lemma coe_forget_app (A : (assocAlgebras p : SSet) _⦋0⦌) :
    dsimp% ((forget p).app _ A).val =
      (functorsOver.obj₀Equiv A).hom.app (op ⦋0⦌) (nerveEquiv.symm (Assoc.mk 1)) := by
  rw [forget_def]
  exact (functorsOver.coe_evalColor_app (nerveEquiv.symm (Assoc.mk 1)) _ A).trans
    (congrArg _ (fiber.coe_basePoint _ _))

end assocAlgebras

/-! ### From commutative to associative algebra objects -/

namespace commAlgebras

variable {X Y : SSet.{u}} {q : Y ⟶ nerve FinPointed.{u}} {t : X ⟶ Y} {p : X ⟶ nerve Assoc.{u}}
  (sq : IsPullback t p q (nerveMap Assoc.toFinPointed.{u}))

/-- The square of the restriction `N(Assoc^⊗) ⟶ N(Fin_*)` with two identities, along which the
relative functors to `q` restrict to the relative functors to its base change `p`. -/
lemma id_comp_nerveMap_toFinPointed :
    𝟙 (nerve Assoc.{u}) ≫ nerveMap Assoc.toFinPointed.{u} =
      nerveMap Assoc.toFinPointed.{u} ≫ 𝟙 (nerve FinPointed.{u}) := by
  rw [Category.id_comp, Category.comp_id]

/-- **The associative algebra object underlying a commutative one.** For the base change `p` of
`q : C^⊗ ⟶ N(Fin_*)` along `N(Assoc^⊗) ⟶ N(Fin_*)`, which is the underlying monoidal quasicategory
of `q` when `q` is symmetric monoidal, the map `CAlg(C) ⟶ Alg(C)` restricting a commutative algebra
object along `N(Assoc^⊗) ⟶ N(Fin_*)` and lifting the restriction to
`C^⊗ ×_{N(Fin_*)} N(Assoc^⊗)`. -/
noncomputable def toAssocAlgebras [CoCartesianFibration q] :
    (commAlgebras q : SSet) ⟶ assocAlgebras p :=
  Subcomplex.lift ((commAlgebras q).ι ≫ ihomOver.pre (nerveMap Assoc.toFinPointed.{u}) ≫
      (ihomOver.isoOfIsPullback sq id_comp_nerveMap_toFinPointed).inv) (by
    rw [assocAlgebras, algebras, functorsOver_eq_fullEnhancedSubcategory,
      range_le_fullEnhancedSubcategory_iff]
    intro A
    -- The section `σ` lifts the restriction of the commutative algebra object `A`.
    let σ := (ihomOver.obj₀Equiv
      ((ihomOver.isoOfIsPullback sq id_comp_nerveMap_toFinPointed).inv.app _
        ((ihomOver.pre (nerveMap Assoc.toFinPointed.{u})).app _ A.val))).val
    have hσt : σ ≫ t = nerveMap Assoc.toFinPointed.{u} ≫ (ihomOver.obj₀Equiv A.val).val := by
      rw [ihomOver.obj₀Equiv_isoOfIsPullback_inv_app_coe_comp, ihomOver.obj₀Equiv_pre_app_coe]
    have hA := (mem_commAlgebras_obj₀_iff A.val).1 A.property
    intro x y e he hi
    have hσ : ((e.map σ).map p).edge = e.edge :=
      (e.map_map_edge_of_comp_eq (ihomOver.obj₀Equiv _).property).trans (Edge.map_edge _ _)
    have he' : e.IsCoCartesian (nerveMap Assoc.toFinPointed.{u}) := by
      rwa [Category.id_comp] at he
    refine (Edge.isCoCartesian_comp_iff_of_isPullback sq (e.map σ)
      (he'.of_edge_eq hσ.symm)).2 ?_
    -- The image of `e` in `C^⊗` is the image under `A` of an inert edge of `N(Fin_*)`.
    exact (hA (e.map (nerveMap Assoc.toFinPointed.{u})) hi).of_edge_eq
      ((e.map_map_edge_of_comp_eq rfl).trans (e.map_map_edge_of_comp_eq hσt).symm))

/-- The restriction to associative algebra objects is the restriction of relative functors along
`N(Assoc^⊗) ⟶ N(Fin_*)`, followed by the lift to the base change. -/
@[reassoc (attr := simp)]
lemma toAssocAlgebras_ι [CoCartesianFibration q] :
    toAssocAlgebras sq ≫ (assocAlgebras p).ι =
      (commAlgebras q).ι ≫ ihomOver.pre (nerveMap Assoc.toFinPointed.{u}) ≫
        (ihomOver.isoOfIsPullback sq id_comp_nerveMap_toFinPointed).inv :=
  Subcomplex.lift_ι _ _

/-- On vertices, the associative algebra object underlying a commutative algebra object `A` lifts
the restriction of `A` along `N(Assoc^⊗) ⟶ N(Fin_*)`. -/
lemma obj₀Equiv_toAssocAlgebras_app_hom_comp [CoCartesianFibration q]
    (A : (commAlgebras q : SSet) _⦋0⦌) :
    (functorsOver.obj₀Equiv ((toAssocAlgebras sq).app _ A)).hom ≫ t =
      nerveMap Assoc.toFinPointed.{u} ≫ (functors.obj₀Equiv A).hom := by
  rw [functorsOver.obj₀Equiv_apply_hom, functors.obj₀Equiv_apply_hom, toAssocAlgebras,
    Subcomplex.lift_app_coe, NatTrans.comp_app, ConcreteCategory.comp_apply, NatTrans.comp_app,
    ConcreteCategory.comp_apply, ihomOver.obj₀Equiv_isoOfIsPullback_inv_app_coe_comp,
    ihomOver.obj₀Equiv_pre_app_coe]
  -- The inclusion of the commutative algebra objects sends `A` to its underlying vertex.
  rfl

/-- **The restriction to associative algebra objects commutes with the forgetful functors**: the
underlying object of the associative algebra object of `A` is the underlying object of `A`, through
the projection `C^⊗ ×_{N(Fin_*)} N(Assoc^⊗) ⟶ C^⊗`. -/
@[reassoc]
lemma toAssocAlgebras_comp_forget_ι [CoCartesianFibration q] :
    toAssocAlgebras sq ≫ assocAlgebras.forget p ≫ (fiber p _).ι ≫ t =
      forget q ≫ (fiber q _).ι := by
  -- The vertex `⟨1⟩` of `N(Assoc^⊗)` is written `nerveEquiv.symm (Assoc.mk 1)`, whose type is the
  -- vertices of the nerve only up to unfolding; name it `v` to rewrite with it.
  obtain ⟨v, hv⟩ : ∃ v : (nerve Assoc.{u}) _⦋0⦌, v = nerveEquiv.symm (Assoc.mk 1) := ⟨_, rfl⟩
  have hA : assocAlgebras.forget p ≫ (fiber p _).ι =
      lift (const v) (𝟙 _) ≫ (ihomOver.homEquiv (assocAlgebras p).ι).val := by
    rw [hv]
    exact (functorsOver.evalColor_ι.{u} (q := nerveMap Assoc.toFinPointed.{u}) (p := 𝟙 _)
      (p' := p) (nerveEquiv.symm (Assoc.mk 1))
      (fiber.basePoint (x := nerveEquiv.symm (Assoc.mk 1)) (𝟙 _) rfl)).trans
      (congrArg (fun v ↦ lift (const v) (𝟙 _) ≫ (ihomOver.homEquiv (assocAlgebras p).ι).val)
        (fiber.coe_basePoint _ _))
  have hC : forget q ≫ (fiber q _).ι =
      lift (const (FinPointed.mk 1).vertex) (𝟙 _) ≫
        (ihomOver.homEquiv (commAlgebras q).ι).val := by
    rw [forget_def, functors.evalColor_def, functors.underlying_def, Category.assoc,
      Category.assoc, ihomOver.comp_evalFiber_evalAt_ι]
    exact congrArg (fun v ↦ lift (const v) (𝟙 _) ≫ (ihomOver.homEquiv (commAlgebras q).ι).val)
      (fiber.coe_basePoint _ _)
  rw [reassoc_of% hA, hC, comp_lift_assoc, comp_const, Category.comp_id]
  have h : lift (const v) (toAssocAlgebras sq) =
      lift (const v) (𝟙 _) ≫ _ ◁ toAssocAlgebras sq := by
    rw [lift_whiskerLeft, Category.id_comp]
  rw [h, Category.assoc, ← Category.assoc (_ ◁ toAssocAlgebras sq), ← ihomOver.homEquiv_comp_coe,
    toAssocAlgebras_ι, ← Category.assoc (commAlgebras q).ι,
    ihomOver.homEquiv_comp_isoOfIsPullback_inv_coe, IsPullback.lift_fst,
    ihomOver.homEquiv_comp_pre_coe, lift_whiskerRight_assoc, const_comp, hv,
    nerveMap_app_nerveEquiv_symm]
  rfl

end commAlgebras

end Assoc

end SSet.InfinityOperad
