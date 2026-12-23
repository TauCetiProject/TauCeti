/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.InfinityOperad.Assoc
public import TauCeti.AlgebraicTopology.Quasicategory.InfinityOperad.Functors

/-!
# Commutative and associative algebra objects

For maps `p : O^⊗ ⟶ N(Fin_*)` and `q : C^⊗ ⟶ N(Fin_*)`, the maps of `∞`-operads from `p` to `q`
are the maps over `N(Fin_*)` that send the `p`-coCartesian edges over inert maps to
`q`-coCartesian edges. They form the full subcomplex `SSet.InfinityOperad.functors p q` of the
relative functor complex. The `O`-algebras `Alg_O(C)` of Lurie in an `O`-monoidal quasicategory
`C^⊗ ⟶ O^⊗` are `SSet.InfinityOperad.algebras`. When `C^⊗` is the base change along `p` of a
symmetric monoidal quasicategory `q`, `SSet.InfinityOperad.algebras.isoOfIsPullback` identifies
them with `SSet.InfinityOperad.functors p q`.

This file adds the commutative and associative algebra objects, their forgetful functors, and the
restriction of commutative algebra objects to associative ones. Evaluation at a color,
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
  A map of `∞`-operads `F` from `q` to `r` induces the map
  `SSet.InfinityOperad.functors.map (𝟙 _) F : CAlg(C) ⟶ CAlg(D)`, compatible with the forgetful
  functors (`SSet.InfinityOperad.commAlgebras.map_forget`) and with the restrictions below
  (`SSet.InfinityOperad.commAlgebras.map_restrict`).
* `SSet.InfinityOperad.commAlgebras.restrict q g`: for any `g : O^⊗ ⟶ N(Fin_*)`, the restriction
  `CAlg(C) ⟶ Fun_{N(Fin_*)}(O^⊗, C^⊗)` of commutative algebra objects to maps of `∞`-operads
  from `g` to `q`, precomposition with `g`. Through `SSet.InfinityOperad.algebras.ofIsPullback` it
  gives, when `q` is an inner fibration, the `O`-algebras underlying commutative algebra objects.
* `SSet.InfinityOperad.assocAlgebras p`: the associative algebra objects `Alg(C)` of a monoidal
  quasicategory `p : C^⊗ ⟶ N(Assoc^⊗)`, the algebras over the associative `∞`-operad in the
  sense of `SSet.InfinityOperad.algebras`: the sections of `p` sending every edge over an inert
  map to a `p`-coCartesian edge (`SSet.InfinityOperad.mem_assocAlgebras_obj₀_iff`).
* `SSet.InfinityOperad.assocAlgebras.forget p`: the forgetful functor `Alg(C) ⟶ C`, evaluation at
  the unique color `⟨1⟩` of the associative `∞`-operad.
* `SSet.InfinityOperad.commAlgebras.toAssocAlgebras sq`: for the base change `p` of an inner
  fibration `q` along `N(Assoc^⊗) ⟶ N(Fin_*)`, which is the underlying monoidal quasicategory of
  `q` when `q` is symmetric monoidal
  (`SSet.SymmetricMonoidal.monoidalQuasicategory_of_isPullback`), the map
  `CAlg(C) ⟶ Alg(C)`: `SSet.InfinityOperad.commAlgebras.restrict` along `N(Assoc^⊗) ⟶ N(Fin_*)`
  followed by `SSet.InfinityOperad.algebras.ofIsPullback`. On universal families it is
  restriction along `N(Assoc^⊗) ⟶ N(Fin_*)`
  (`SSet.InfinityOperad.commAlgebras.homEquiv_toAssocAlgebras_ι_coe_comp`), so it commutes with
  the two forgetful functors (`SSet.InfinityOperad.commAlgebras.toAssocAlgebras_comp_forget_ι`).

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
  (rfl)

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
/-- Every color of the commutative `∞`-operad is `⟨1⟩`, so a property holds for the values of a
commutative algebra object at all colors exactly when it holds for its underlying object. -/
lemma forall_evalColor_iff_forget {P : (fiber q (FinPointed.mk 1).vertex : SSet) _⦋0⦌ → Prop}
    (A : (commAlgebras q : SSet) _⦋0⦌) :
    (∀ x, P ((functors.evalColor (𝟙 _) q x).app _ A)) ↔ P ((forget q).app _ A) := by
  rw [forget_def]
  refine ⟨fun h ↦ h _, fun h x ↦ ?_⟩
  have hx : x = fiber.basePoint (𝟙 _) rfl :=
    Subtype.ext ((fiber.app_coe_obj₀ _ x).trans (fiber.coe_basePoint _ _).symm)
  rwa [hx]

variable {q} in
/-- The underlying object of a commutative algebra object is its value at `⟨1⟩`. -/
@[simp]
lemma coe_forget_app (A : (commAlgebras q : SSet) _⦋0⦌) :
    dsimp% ((forget q).app _ A).val =
      (functors.obj₀Equiv A).hom.app _ (FinPointed.mk 1).vertex := by
  rw [forget_def, functors.obj₀Equiv_apply_hom, ← functorsOver.obj₀Equiv_apply_hom]
  exact functorsOver.coe_evalVertex_basePoint_app _ A

/-- The forgetful functor restricts the uncurried universal family of commutative algebra objects
to `{⟨1⟩}`. -/
@[reassoc]
lemma forget_ι :
    forget q ≫ (fiber q _).ι =
      lift (const (FinPointed.mk 1).vertex) (𝟙 _) ≫
        (ihomOver.homEquiv (commAlgebras q).ι).val :=
  functorsOver.evalVertex_basePoint_ι _

variable {q} in
/-- The map of commutative algebra objects induced by a map of `∞`-operads `F`, such as a lax
symmetric monoidal functor, commutes with the forgetful functors: on underlying objects it is the
underlying functor of `F`. -/
@[reassoc (attr := simp)]
lemma map_forget {Z : SSet.{u}} {r : Z ⟶ nerve FinPointed.{u}} (F : Hom q r) :
    functors.map (𝟙 _) F ≫ forget r = forget q ≫ F.underlying := by
  rw [forget_def, forget_def, functors.map_evalColor]

variable {O : SSet.{u}} (g : O ⟶ nerve FinPointed.{u})

/-- **Restriction of commutative algebra objects** along `g : O^⊗ ⟶ N(Fin_*)`: precomposing a
commutative algebra object, a section `N(Fin_*) ⟶ C^⊗` of `q`, with `g` gives a map of
`∞`-operads from `g` to `q`, which sends every edge over an inert map to a `q`-coCartesian edge. -/
noncomputable def restrict : (commAlgebras q : SSet) ⟶ functors g q :=
  algebras.restrict q (Hom.toBase g) (Hom.toBase_hom g)

/-- Restriction of commutative algebra objects is restriction of relative functors along `g`. -/
@[reassoc (attr := simp)]
lemma restrict_ι : restrict q g ≫ (functors g q).ι = (commAlgebras q).ι ≫ ihomOver.pre g :=
  algebras.restrict_ι q (Hom.toBase g) (Hom.toBase_hom g)

/-- Under the universal property, restriction along `g` precomposes the uncurried universal family
of commutative algebra objects with `g`. -/
lemma homEquiv_restrict_ι_coe :
    (ihomOver.homEquiv (restrict q g ≫ (functors g q).ι)).val =
      g ▷ _ ≫ (ihomOver.homEquiv (commAlgebras q).ι).val :=
  algebras.homEquiv_restrict_ι q (Hom.toBase g) (Hom.toBase_hom g)

variable {q} in
/-- On vertices, the restriction of a commutative algebra object `A` along `g` is the composite of
the map of `∞`-operads `g ⟶ N(Fin_*)` with `A`. -/
@[simp]
lemma obj₀Equiv_restrict_app (A : (commAlgebras q : SSet) _⦋0⦌) :
    dsimp% functors.obj₀Equiv ((restrict q g).app _ A) =
      (Hom.toBase g).comp (functors.obj₀Equiv A) :=
  Hom.ext (by
    rw [Hom.comp_hom, Hom.toBase_hom, functors.obj₀Equiv_apply_hom, functors.obj₀Equiv_apply_hom,
      ← functorsOver.obj₀Equiv_apply_hom, ← functorsOver.obj₀Equiv_apply_hom, restrict,
      algebras.obj₀Equiv_restrict_app_hom])

variable {q} in
/-- **Restriction of commutative algebra objects is natural in the target**: postcomposition with a
map of `∞`-operads `F` commutes with restriction along `g`. -/
@[reassoc]
lemma map_restrict {Z : SSet.{u}} {r : Z ⟶ nerve FinPointed.{u}} (F : Hom q r) :
    functors.map (𝟙 _) F ≫ restrict r g = restrict q g ≫ functors.map g F := by
  apply (cancel_mono (functors g r).ι).1
  apply ihomOver.homEquiv.injective
  apply Subtype.ext
  rw [Category.assoc, Category.assoc, functors.homEquiv_comp_map_ι_coe, homEquiv_restrict_ι_coe,
    ihomOver.homEquiv_comp_coe, homEquiv_restrict_ι_coe, whisker_exchange_assoc,
    ← ihomOver.homEquiv_comp_coe, functors.homEquiv_map_ι_coe, Category.assoc]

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
@[simp]
lemma mem_assocAlgebras_obj₀_iff [InnerFibration p] (s : (coherentSections p : SSet) _⦋0⦌) :
    s ∈ (assocAlgebras p).obj (op ⦋0⦌) ↔
      ∀ ⦃x y : (nerve Assoc.{u}) _⦋0⦌⦄ (e : Edge x y),
        FinPointed.inert (e.map (nerveMap Assoc.toFinPointed.{u})).edge.hom →
          (e.map (ihomOver.obj₀Equiv s).val).IsCoCartesian p := by
  exact mem_algebras_obj₀_iff_of_inert _ p (fun {x y} e h ↦ Assoc.isCoCartesian_of_inert e h) s

namespace assocAlgebras

/-- **The forgetful functor** `Alg(C) ⟶ C` from the associative algebra objects of `p` to the
fiber of `p` over `⟨1⟩`: evaluation at the unique color `⟨1⟩` of the associative `∞`-operad. When
`p` is a monoidal quasicategory, this fiber is its underlying quasicategory `C`. -/
noncomputable def forget :
    (assocAlgebras p : SSet) ⟶ fiber p (nerveEquiv.symm (Assoc.mk 1)) :=
  functorsOver.evalVertex.{u} (nerveMap Assoc.toFinPointed.{u}) (𝟙 _) p
    (nerveEquiv.symm (Assoc.mk 1)) (fiber.basePoint (x := nerveEquiv.symm (Assoc.mk 1)) (𝟙 _) rfl)

/-- The forgetful functor is evaluation at the color `⟨1⟩`. -/
lemma forget_def :
    forget p = functorsOver.evalVertex.{u} (nerveMap Assoc.toFinPointed.{u}) (𝟙 _) p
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
  exact functorsOver.coe_evalVertex_basePoint_app _ A

/-- The forgetful functor restricts the uncurried universal family of associative algebra objects
to `{⟨1⟩}`. -/
@[reassoc]
lemma forget_ι :
    forget p ≫ (fiber p _).ι =
      lift (const (nerveEquiv.symm (Assoc.mk 1) : (nerve Assoc.{u}) _⦋0⦌)) (𝟙 _) ≫
        (ihomOver.homEquiv (assocAlgebras p).ι).val :=
  functorsOver.evalVertex_basePoint_ι _

end assocAlgebras

/-! ### From commutative to associative algebra objects -/

namespace commAlgebras

variable {X Y : SSet.{u}} {q : Y ⟶ nerve FinPointed.{u}} {t : X ⟶ Y} {p : X ⟶ nerve Assoc.{u}}
  (sq : IsPullback t p q (nerveMap Assoc.toFinPointed.{u})) [InnerFibration q]

/-- **The associative algebra object underlying a commutative one.** For the base change `p` of an
inner fibration `q : C^⊗ ⟶ N(Fin_*)` along `N(Assoc^⊗) ⟶ N(Fin_*)`, which is the underlying
monoidal quasicategory of `q` when `q` is symmetric monoidal, the map `CAlg(C) ⟶ Alg(C)`
restricting a commutative algebra object along `N(Assoc^⊗) ⟶ N(Fin_*)` and lifting the
restriction to `C^⊗ ×_{N(Fin_*)} N(Assoc^⊗)`. -/
noncomputable def toAssocAlgebras :
    (commAlgebras q : SSet) ⟶ assocAlgebras p :=
  algebras.restrictToPullback (Hom.toBase _) (Hom.toBase_hom _) sq

/-- The restriction to associative algebra objects is the restriction along
`N(Assoc^⊗) ⟶ N(Fin_*)` followed by the identification of maps of `∞`-operads into `q` with
algebras in its base change. -/
lemma toAssocAlgebras_def :
    toAssocAlgebras sq =
      restrict q (nerveMap Assoc.toFinPointed.{u}) ≫
        algebras.ofIsPullback (Hom.toBase _) (Hom.toBase_hom _) sq :=
  algebras.restrictToPullback_def _ _ sq

/-- On vertices, the associative algebra object underlying a commutative algebra object `A` lifts
the restriction of `A` along `N(Assoc^⊗) ⟶ N(Fin_*)`. -/
lemma obj₀Equiv_toAssocAlgebras_app_hom_comp (A : (commAlgebras q : SSet) _⦋0⦌) :
    (functorsOver.obj₀Equiv ((toAssocAlgebras sq).app _ A)).hom ≫ t =
      nerveMap Assoc.toFinPointed.{u} ≫ (functors.obj₀Equiv A).hom := by
  rw [functors.obj₀Equiv_apply_hom, ← functorsOver.obj₀Equiv_apply_hom]
  exact algebras.obj₀Equiv_restrictToPullback_app_hom_comp _ (Hom.toBase_hom _) sq A

/-- Under the universal property, the associative algebra objects underlying the universal family
of commutative algebra objects, followed by the projection `C^⊗ ×_{N(Fin_*)} N(Assoc^⊗) ⟶ C^⊗`,
are its restriction along `N(Assoc^⊗) ⟶ N(Fin_*)`. -/
lemma homEquiv_toAssocAlgebras_ι_coe_comp :
    (ihomOver.homEquiv (toAssocAlgebras sq ≫ (assocAlgebras p).ι)).val ≫ t =
      nerveMap Assoc.toFinPointed.{u} ▷ _ ≫ (ihomOver.homEquiv (commAlgebras q).ι).val :=
  algebras.homEquiv_restrictToPullback_ι_comp _ (Hom.toBase_hom _) sq

/-- **The restriction to associative algebra objects commutes with the forgetful functors**: the
underlying object of the associative algebra object of `A` is the underlying object of `A`, through
the projection `C^⊗ ×_{N(Fin_*)} N(Assoc^⊗) ⟶ C^⊗`. -/
@[reassoc]
lemma toAssocAlgebras_comp_forget_ι :
    toAssocAlgebras sq ≫ assocAlgebras.forget p ≫ (fiber p _).ι ≫ t =
      forget q ≫ (fiber q _).ι := by
  -- The vertex `⟨1⟩` of `N(Assoc^⊗)` is written `nerveEquiv.symm (Assoc.mk 1)`, whose type is the
  -- vertices of the nerve only up to unfolding; name it `v` to rewrite with it.
  obtain ⟨v, hv⟩ : ∃ v : (nerve Assoc.{u}) _⦋0⦌, v = nerveEquiv.symm (Assoc.mk 1) := ⟨_, rfl⟩
  have h : lift (const v) (toAssocAlgebras sq) =
      lift (const v) (𝟙 _) ≫ _ ◁ toAssocAlgebras sq := by
    rw [lift_whiskerLeft, Category.id_comp]
  rw [assocAlgebras.forget_ι_assoc, ← hv, forget_ι, comp_lift_assoc, comp_const, Category.comp_id,
    h, Category.assoc, ← Category.assoc (_ ◁ _), ← ihomOver.homEquiv_comp_coe,
    homEquiv_toAssocAlgebras_ι_coe_comp, lift_whiskerRight_assoc, const_comp, hv,
    nerveMap_app_nerveEquiv_symm, Assoc.toFinPointed_obj]

end commAlgebras

end Assoc

end SSet.InfinityOperad
