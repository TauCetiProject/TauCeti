/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.InfinityOperad.CoCartesianFibration
public import TauCeti.AlgebraicTopology.SimplicialSet.InternalHom.BaseChange
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Cancellation
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Mono

/-!
# Algebras over an `∞`-operad in an `O`-monoidal quasicategory

Let `q : O^⊗ ⟶ N(Fin_*)` be an `∞`-operad, `p' : C^⊗ ⟶ O^⊗` an `O`-monoidal quasicategory
(`SSet.OperadicCoCartesianFibration q p'`) and `p : O'^⊗ ⟶ O^⊗` a map of `∞`-operads. The
`O'`-algebras in `C` are the maps of `∞`-operads `O'^⊗ ⟶ C^⊗` over `O^⊗`
(`SSet.InfinityOperad.HomOver q p p'`): the maps over `O^⊗` sending the `(p ≫ q)`-coCartesian
edges over inert maps of finite pointed sets to `(p' ≫ q)`-coCartesian edges. They span the full
subcomplex `SSet.InfinityOperad.functorsOver q p p'` of the relative functor complex
`Fun_{O^⊗}(O'^⊗, C^⊗)`, which is a quasicategory when `p'` is an inner fibration. For `p` the
identity of `O^⊗` these are the `O`-algebras `Alg_O(C)` (`SSet.InfinityOperad.algebras q p'`),
the sections of `p'` sending inert edges to inert edges. For `q` the identity of `N(Fin_*)`, the
commutative `∞`-operad, `SSet.InfinityOperad.functorsOver (𝟙 _) p p'` is the complex of maps of
`∞`-operads over `N(Fin_*)`, which is `SSet.InfinityOperad.functors p p'` in
`TauCeti.AlgebraicTopology.Quasicategory.InfinityOperad.Functors`. When `C^⊗` is the base change
along `q` of a symmetric monoidal quasicategory `D^⊗`, the `O`-algebras in `C` are the maps of
`∞`-operads from `O^⊗` to `D^⊗` (`SSet.InfinityOperad.algebras.isoOfIsPullback`).

## Main definitions

* `SSet.InfinityOperad.functorsOver q p p'`: the algebras over `p` in `p'`, with the bijection
  `SSet.InfinityOperad.functorsOver.obj₀Equiv` of its vertices with `HomOver q p p'`.
* `SSet.InfinityOperad.functorsOver.evalVertex q p p' b x`: evaluation at a vertex `x` of `O'^⊗`
  over `b`, a map to the fibre of `p'` over `b`. For a colour `x`, a vertex over `⟨1⟩`, it is
  evaluation of algebras at that colour.
* `SSet.InfinityOperad.functorsOver.id q p`: the identity of `O'^⊗`, a vertex of the complex for
  `p' = p`.
* `SSet.InfinityOperad.algebras q p'`: the `O`-algebras in `C`.
* `SSet.InfinityOperad.algebras.isoOfIsPullback`: when `p'` is the pullback along `q` of a
  coCartesian fibration `r : D^⊗ ⟶ N(Fin_*)`, for instance a symmetric monoidal quasicategory,
  the `O`-algebras in `p'` are the maps of `∞`-operads from `q` to `r`: the base change
  `SSet.ihomOver.isoOfIsPullback` restricted to them
  (`SSet.InfinityOperad.algebras.preimage_isoOfIsPullback_inv`), with vertex formulas for both
  directions.
* `SSet.InfinityOperad.algebras.ofIsPullback`: for a pullback `p'` along `q` of any
  `r : D^⊗ ⟶ N(Fin_*)`, the lift of maps of `∞`-operads from `q` to `r` to `O`-algebras in `p'`;
  for a coCartesian fibration `r` it is the inverse of
  `SSet.InfinityOperad.algebras.isoOfIsPullback`
  (`SSet.InfinityOperad.algebras.isoOfIsPullback_inv`).

## Main results

* `SSet.InfinityOperad.functorsOver.isTerminalOfIsIso`: when `p` is a map of `∞`-operads, the
  algebras over `p` in the terminal `O`-monoidal quasicategory form a terminal simplicial set.

## References

* J. Lurie, *Higher Algebra*, Definition 2.1.2.7 and Definition 2.1.3.1.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed TauCeti
  Opposite Simplicial

universe u

namespace SSet

namespace InfinityOperad

variable {O X Y : SSet.{u}} (q : O ⟶ nerve FinPointed.{u}) (p : X ⟶ O) (p' : Y ⟶ O)

/-- **The algebras over an `∞`-operad in an `O`-monoidal quasicategory.** For maps `p : O'^⊗ ⟶ O^⊗`
and `p' : C^⊗ ⟶ O^⊗` over `q : O^⊗ ⟶ N(Fin_*)`, the full subcomplex of the relative functor
complex `Fun_{O^⊗}(O'^⊗, C^⊗)` on the maps over `O^⊗` sending the `(p ≫ q)`-coCartesian edges over
inert maps to `(p' ≫ q)`-coCartesian edges, the maps of `∞`-operads over `O^⊗`. -/
def functorsOver : (ihomOver p' p : SSet).Subcomplex :=
  (ihomOver p' p : SSet).fullEnhancedSubcategory fun f ↦
    ∀ ⦃x y : X _⦋0⦌⦄ (e : Edge x y), e.IsCoCartesian (p ≫ q) →
      FinPointed.inert (e.map (p ≫ q)).edge.hom →
        (e.map (ihomOver.obj₀Equiv f).val).IsCoCartesian (p' ≫ q)

/-- The full-subcategory presentation of the algebras over `p` in `p'`. -/
lemma functorsOver_eq_fullEnhancedSubcategory :
    functorsOver q p p' = (ihomOver p' p : SSet).fullEnhancedSubcategory fun f ↦
      ∀ ⦃x y : X _⦋0⦌⦄ (e : Edge x y), e.IsCoCartesian (p ≫ q) →
        FinPointed.inert (e.map (p ≫ q)).edge.hom →
          (e.map (ihomOver.obj₀Equiv f).val).IsCoCartesian (p' ≫ q) :=
  (rfl)

namespace functorsOver

variable {q p p'}

/-- A vertex lies in the subcomplex exactly when the relative map is a map of `∞`-operads. -/
@[simp]
lemma mem_obj₀_iff (f : (ihomOver p' p : SSet) _⦋0⦌) :
    f ∈ (functorsOver q p p').obj (op ⦋0⦌) ↔
      ∀ ⦃x y : X _⦋0⦌⦄ (e : Edge x y), e.IsCoCartesian (p ≫ q) →
        FinPointed.inert (e.map (p ≫ q)).edge.hom →
          (e.map (ihomOver.obj₀Equiv f).val).IsCoCartesian (p' ≫ q) := by
  rw [functorsOver_eq_fullEnhancedSubcategory, mem_fullEnhancedSubcategory_obj_zero_iff]

/-- An arbitrary simplex lies in the subcomplex exactly when each of its vertices is a map of
`∞`-operads. -/
@[simp low]
lemma mem_obj_iff {n : ℕ} (f : (ihomOver p' p : SSet) _⦋n⦌) :
    f ∈ (functorsOver q p p').obj (op ⦋n⦌) ↔
      ∀ (i : Fin (n + 1)) ⦃x y : X _⦋0⦌⦄ (e : Edge x y), e.IsCoCartesian (p ≫ q) →
        FinPointed.inert (e.map (p ≫ q)).edge.hom →
        (e.map (ihomOver.obj₀Equiv ((ihomOver p' p : SSet).map
          (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op f)).val).IsCoCartesian (p' ≫ q) := by
  rw [functorsOver_eq_fullEnhancedSubcategory, mem_fullEnhancedSubcategory_obj_iff_forall_fin]

/-- The vertices are the maps of `∞`-operads over `O^⊗`. -/
def obj₀Equiv : (functorsOver q p p' : SSet) _⦋0⦌ ≃ HomOver q p p' where
  toFun f := ⟨_, (ihomOver.obj₀Equiv f.val).property,
    fun e he hi ↦ (mem_obj₀_iff f.val).1 f.property e he hi⟩
  invFun F := ⟨ihomOver.obj₀Equiv.symm ⟨F.hom, F.hom_comp⟩, (mem_obj₀_iff _).2 (by
    rw [Equiv.apply_symm_apply]
    exact fun _ _ e ↦ F.isCoCartesian_map e)⟩
  left_inv f := Subtype.ext (ihomOver.obj₀Equiv.symm_apply_apply _)
  right_inv F := HomOver.ext (congrArg Subtype.val
    (ihomOver.obj₀Equiv.apply_symm_apply ⟨F.hom, F.hom_comp⟩))

@[simp]
lemma obj₀Equiv_apply_hom (f : (functorsOver q p p' : SSet) _⦋0⦌) :
    dsimp% (obj₀Equiv f).hom = (ihomOver.obj₀Equiv f.val).val := by
  unfold obj₀Equiv
  rfl

@[simp]
lemma obj₀Equiv_symm_val (F : HomOver q p p') :
    dsimp% (obj₀Equiv.symm F).val = ihomOver.obj₀Equiv.symm ⟨F.hom, F.hom_comp⟩ := by
  unfold obj₀Equiv
  rfl

/-- A family of relative functors factors through the algebras exactly when each of its vertices
is the underlying map of a map of `∞`-operads over `O^⊗`. -/
lemma range_le_iff {P : SSet.{u}} (f : P ⟶ ihomOver p' p) :
    Subcomplex.range f ≤ functorsOver q p p' ↔
      ∀ a : P _⦋0⦌, ∃ F : HomOver q p p', F.hom = (ihomOver.obj₀Equiv (f.app _ a)).val := by
  constructor
  · intro h a
    exact ⟨obj₀Equiv ((Subcomplex.lift f h).app _ a), by
      rw [obj₀Equiv_apply_hom, Subcomplex.lift_app_coe]⟩
  · intro h
    refine (range_le_fullEnhancedSubcategory_iff _ _).2 fun a ↦ ?_
    obtain ⟨F, hF⟩ := h a
    rw [← hF]
    exact fun _ _ e ↦ F.isCoCartesian_map e

instance isFullyFaithful_ι : IsFullyFaithful (functorsOver q p p').ι :=
  inferInstanceAs (IsFullyFaithful ((ihomOver p' p : SSet).fullEnhancedSubcategory _).ι)

instance innerFibration_ι : InnerFibration (functorsOver q p p').ι :=
  inferInstanceAs (InnerFibration ((ihomOver p' p : SSet).fullEnhancedSubcategory _).ι)

/-- The algebras form a quasicategory, for instance when `p'` is an inner fibration. -/
instance quasicategory [Quasicategory (ihomOver p' p : SSet)] :
    Quasicategory (functorsOver q p p' : SSet) :=
  inferInstanceAs (Quasicategory ((ihomOver p' p : SSet).fullEnhancedSubcategory _ : SSet))

/-! ### Postcomposition -/

variable {W : SSet.{u}} {p'' : W ⟶ O}

/-- Postcomposition with a map of operads over `O` sends families of algebras over `p`
to families of algebras in the new target. -/
def map (F : HomOver q p' p'') : (functorsOver q p p' : SSet) ⟶ functorsOver q p p'' :=
  Subcomplex.lift (ihomOver.homEquiv.symm
    ⟨(ihomOver.homEquiv (functorsOver q p p').ι).val ≫ F.hom, by
      rw [Category.assoc, F.hom_comp, (ihomOver.homEquiv _).property]⟩) ((range_le_iff _).2 fun a ↦
      ⟨(obj₀Equiv a).comp F, by
        rw [ihomOver.obj₀Equiv_app_coe, Equiv.apply_symm_apply, HomOver.comp_hom,
          obj₀Equiv_apply_hom, ← Category.assoc, ← ihomOver.obj₀Equiv_app_coe]
        -- The inclusion of the algebra complex forgets the membership proof.
        rfl⟩)

/-- The uncurried family obtained by postcomposition is the original family followed by `F`. -/
lemma homEquiv_map_ι (F : HomOver q p' p'') :
    (ihomOver.homEquiv (map (p := p) F ≫ (functorsOver q p p'').ι)).val =
      (ihomOver.homEquiv (functorsOver q p p').ι).val ≫ F.hom := by
  rw [map, Subcomplex.lift_ι, Equiv.apply_symm_apply]

/-- Postcomposition of a parameterized family of algebras follows the family by the given map
of operads. -/
lemma homEquiv_comp_map_ι {P : SSet.{u}} (φ : P ⟶ functorsOver q p p')
    (F : HomOver q p' p'') :
    (ihomOver.homEquiv (φ ≫ map F ≫ (functorsOver q p p'').ι)).val =
      (ihomOver.homEquiv (φ ≫ (functorsOver q p p').ι)).val ≫ F.hom := by
  rw [ihomOver.homEquiv_comp_coe, homEquiv_map_ι, ihomOver.homEquiv_comp_coe, Category.assoc]

/-- On vertices, postcomposition is composition of maps of operads. -/
@[simp]
lemma obj₀Equiv_map_app (F : HomOver q p' p'') (a : (functorsOver q p p' : SSet) _⦋0⦌) :
    dsimp% obj₀Equiv ((map (p := p) F).app _ a) = (obj₀Equiv a).comp F := by
  apply HomOver.ext
  -- An included vertex is its underlying relative functor vertex.
  have h : ((map (p := p) F).app _ a).val =
      (map (p := p) F ≫ (functorsOver q p p'').ι).app _ a := rfl
  rw [HomOver.comp_hom, obj₀Equiv_apply_hom, obj₀Equiv_apply_hom, h,
    ihomOver.obj₀Equiv_app_coe, homEquiv_map_ι, ← Category.assoc, ← ihomOver.obj₀Equiv_app_coe]
  rfl

/-- Postcomposition with the identity is the identity on the algebra complex. -/
@[simp]
lemma map_id : map (p := p) (HomOver.id q p') = 𝟙 _ := by
  rw [← cancel_mono (functorsOver q p p').ι]
  apply ihomOver.homEquiv.injective
  apply Subtype.ext
  rw [homEquiv_map_ι, HomOver.id_hom, Category.comp_id, Category.id_comp]

/-- Postcomposition with a composite is the composite of the postcomposition maps. -/
lemma map_comp {U : SSet.{u}} {p''' : U ⟶ O} (F : HomOver q p' p'') (G : HomOver q p'' p''') :
    map (p := p) (F.comp G) = map (p := p) F ≫ map (p := p) G := by
  rw [← cancel_mono (functorsOver q p p''').ι]
  apply ihomOver.homEquiv.injective
  apply Subtype.ext
  simp only [Category.assoc, homEquiv_comp_map_ι, homEquiv_map_ι, HomOver.comp_hom]

/-! ### The identity -/

variable (q p) in
/-- The identity of `O'^⊗`, as a vertex of the algebras over `p` in `p` itself. -/
def id : 𝟙_ SSet.{u} ⟶ functorsOver q p p :=
  Subcomplex.lift (ihomOver.id p) ((range_le_iff _).2 fun a ↦
    ⟨HomOver.id q p, by rw [HomOver.id_hom, ihomOver.obj₀Equiv_id_app_coe]⟩)

variable (q p) in
@[reassoc (attr := simp)]
lemma id_ι : id q p ≫ (functorsOver q p p).ι = ihomOver.id p :=
  Subcomplex.lift_ι _ _

/-- On vertices, the identity is the identity map of `∞`-operads over `O^⊗`. -/
@[simp]
lemma obj₀Equiv_id_app (a : (𝟙_ SSet.{u}) _⦋0⦌) :
    dsimp% obj₀Equiv ((id q p).app _ a) = HomOver.id q p :=
  HomOver.ext (by
    rw [obj₀Equiv_apply_hom, HomOver.id_hom, functorsOver.id, Subcomplex.lift_app_coe,
      ihomOver.obj₀Equiv_id_app_coe])

/-! ### Evaluation at a vertex -/

variable (q p p') in
/-- **Evaluation of algebras at a vertex.** For a vertex `x` of `O'^⊗` over a vertex `b` of `O^⊗`,
the map from the algebras over `p` in `p'` to the fibre of `p'` over `b` evaluating an algebra at
`x`. When `x` lies over `⟨1⟩` it is a colour of `O'`, and this is evaluation at that colour: the
value lies in the fibre of `C^⊗` over the colour `b` of `O`. -/
noncomputable def evalVertex (b : O _⦋0⦌) (x : (fiber p b : SSet) _⦋0⦌) :
    (functorsOver q p p' : SSet) ⟶ fiber p' b :=
  (functorsOver q p p').ι ≫ ihomOver.evalFiber p p' b ≫ evalAt x _

/-- Evaluation at a vertex is the evaluation of the underlying relative functor. -/
lemma evalVertex_def (b : O _⦋0⦌) (x : (fiber p b : SSet) _⦋0⦌) :
    evalVertex q p p' b x = (functorsOver q p p').ι ≫ ihomOver.evalFiber p p' b ≫ evalAt x _ :=
  (rfl)

/-- Evaluation at `x` restricts the uncurried universal family of algebras to `{x}`. -/
@[reassoc]
lemma evalVertex_ι (b : O _⦋0⦌) (x : (fiber p b : SSet) _⦋0⦌) :
    evalVertex q p p' b x ≫ (fiber p' b).ι =
      lift (const x.val) (𝟙 _) ≫ (ihomOver.homEquiv (functorsOver q p p').ι).val := by
  rw [evalVertex_def, Category.assoc, Category.assoc, ihomOver.comp_evalFiber_evalAt_ι]

/-- On vertices, evaluation at `x` evaluates the map of `∞`-operads at `x`. -/
@[simp]
lemma coe_evalVertex_app (b : O _⦋0⦌) (x : (fiber p b : SSet) _⦋0⦌)
    (f : (functorsOver q p p' : SSet) _⦋0⦌) :
    dsimp% ((evalVertex q p p' b x).app _ f).val = (obj₀Equiv f).hom.app _ x.val := by
  rw [evalVertex_def, NatTrans.comp_app, ConcreteCategory.comp_apply, NatTrans.comp_app,
    ConcreteCategory.comp_apply,
    ← (ihomObj₀Equiv _ _).symm_apply_apply ((ihomOver.evalFiber p p' b).app _ _),
    ihomOver.ihomObj₀Equiv_evalFiber_app, evalAt_app_ihomObj₀Equiv_symm, fiber.coe_map_app,
    obj₀Equiv_apply_hom]
  -- The inclusion of the subcomplex sends a vertex to its underlying vertex.
  rfl

/-- Evaluation at a vertex `x` of `O'^⊗`, seen as the base point of the fibre of `p` over `b`,
restricts the uncurried universal family of algebras to `{x}`. -/
@[reassoc]
lemma evalVertex_basePoint_ι {b : O _⦋0⦌} {x : X _⦋0⦌} (hx : p.app _ x = b) :
    evalVertex q p p' b (fiber.basePoint p hx) ≫ (fiber p' b).ι =
      lift (const x) (𝟙 _) ≫ (ihomOver.homEquiv (functorsOver q p p').ι).val := by
  rw [evalVertex_ι, fiber.coe_basePoint]

/-- On vertices, evaluation at a vertex `x` of `O'^⊗`, seen as the base point of the fibre of `p`
over `b`, evaluates the map of `∞`-operads at `x`. -/
lemma coe_evalVertex_basePoint_app {b : O _⦋0⦌} {x : X _⦋0⦌} (hx : p.app _ x = b)
    (f : (functorsOver q p p' : SSet) _⦋0⦌) :
    dsimp% ((evalVertex q p p' b (fiber.basePoint p hx)).app _ f).val =
      (obj₀Equiv f).hom.app _ x := by
  rw [coe_evalVertex_app, fiber.coe_basePoint]

/-- Evaluating the identity at a vertex gives that vertex. -/
@[simp]
lemma evalVertex_id_app (b : O _⦋0⦌) (x : (fiber p b : SSet) _⦋0⦌) (a : (𝟙_ SSet.{u}) _⦋0⦌) :
    dsimp% (evalVertex q p p b x).app _ ((id q p).app _ a) = x := by
  apply Subtype.ext
  simp

/-- Evaluation commutes with postcomposition, on every simplex. -/
@[reassoc]
lemma map_evalVertex (F : HomOver q p' p'') (b : O _⦋0⦌) (x : (fiber p b : SSet) _⦋0⦌) :
    map (p := p) F ≫ evalVertex q p p'' b x = evalVertex q p p' b x ≫ F.fiberMap b := by
  rw [← cancel_mono (fiber p'' b).ι, Category.assoc, evalVertex_ι, Category.assoc,
    fiber.map_ι, evalVertex_ι_assoc, comp_lift_assoc, comp_const, Category.comp_id]
  have h : lift (const x.val) (map (p := p) F) = lift (const x.val) (𝟙 _) ≫ X ◁ map F := by
    rw [lift_whiskerLeft, Category.id_comp]
  rw [h, Category.assoc, ← ihomOver.homEquiv_comp_coe, homEquiv_map_ι]

/-! ### The terminal `O`-monoidal quasicategory -/

/-- When `p'` is an isomorphism and `p` is a map of `∞`-operads, every relative functor from `p`
to `p'` is a map of `∞`-operads over `O^⊗`. -/
lemma eq_top_of_isIso [IsIso p']
    (hp : ∀ ⦃x y : X _⦋0⦌⦄ (e : Edge x y), e.IsCoCartesian (p ≫ q) →
      FinPointed.inert (e.map (p ≫ q)).edge.hom → (e.map p).IsCoCartesian q) :
    functorsOver q p p' = ⊤ := by
  rw [functorsOver_eq_fullEnhancedSubcategory]
  refine top_unique ((le_fullEnhancedSubcategory_iff _ _).2 fun f _ x y e he hi ↦ ?_)
  exact (Edge.isCoCartesian_of_isIso _ p').comp ((hp e he hi).of_edge_eq
    (e.map_map_edge_of_comp_eq (ihomOver.obj₀Equiv f).property).symm)

/-- **Algebras in the terminal `O`-monoidal quasicategory.** When `p'` is an isomorphism onto
`O^⊗` and `p` is a map of `∞`-operads, the algebras over `p` in `p'` form a terminal simplicial
set. -/
noncomputable def isTerminalOfIsIso [IsIso p']
    (hp : ∀ ⦃x y : X _⦋0⦌⦄ (e : Edge x y), e.IsCoCartesian (p ≫ q) →
      FinPointed.inert (e.map (p ≫ q)).edge.hom → (e.map p).IsCoCartesian q) :
    IsTerminal (functorsOver q p p' : SSet) :=
  (by rw [ihomOver_eq_fiber]; exact fiber.isTerminalOfIsIso _ _ :
    IsTerminal (ihomOver p' p : SSet)).ofIso
      ((Subcomplex.topIso (ihomOver p' p : SSet)).symm ≪≫ eqToIso (by rw [eq_top_of_isIso hp]))

end functorsOver

/-! ### The algebras over `O` -/

/-- **The `O`-algebras** `Alg_O(C)` in `p' : C^⊗ ⟶ O^⊗`, over the `∞`-operad
`q : O^⊗ ⟶ N(Fin_*)`: the algebras over the identity of `O^⊗`. They are sections of `p'`; see
`SSet.InfinityOperad.algebras_eq_fullEnhancedSubcategory`. -/
abbrev algebras : (coherentSections p' : SSet).Subcomplex :=
  functorsOver q (𝟙 O) p'

/-- The `O`-algebras are the full subcomplex of the sections of `p'` on the sections that send
every `q`-coCartesian edge over an inert map to a `(p' ≫ q)`-coCartesian edge. -/
lemma algebras_eq_fullEnhancedSubcategory :
    algebras q p' = (coherentSections p' : SSet).fullEnhancedSubcategory fun s ↦
      ∀ ⦃x y : O _⦋0⦌⦄ (e : Edge x y), e.IsCoCartesian q → FinPointed.inert (e.map q).edge.hom →
        (e.map (ihomOver.obj₀Equiv s).val).IsCoCartesian (p' ≫ q) := by
  simp only [algebras, functorsOver_eq_fullEnhancedSubcategory, Edge.map_edge, Category.id_comp]
  -- The two predicates differ by the image of an edge under `𝟙 ≫ q` and under `q`.
  rfl

variable {q p'} in
/-- A section of `p'` is an `O`-algebra exactly when it sends every `q`-coCartesian edge over an
inert map to a `(p' ≫ q)`-coCartesian edge. -/
@[simp]
lemma mem_algebras_obj₀_iff (s : (coherentSections p' : SSet) _⦋0⦌) :
    s ∈ (algebras q p').obj (op ⦋0⦌) ↔
      ∀ ⦃x y : O _⦋0⦌⦄ (e : Edge x y), e.IsCoCartesian q → FinPointed.inert (e.map q).edge.hom →
        (e.map (ihomOver.obj₀Equiv s).val).IsCoCartesian (p' ≫ q) := by
  rw [algebras_eq_fullEnhancedSubcategory, mem_fullEnhancedSubcategory_obj_zero_iff]

/-- When every edge of the base over an inert map is coCartesian, a section is an algebra
exactly when it sends all such edges to coCartesian edges of the inner fibration. -/
lemma mem_algebras_obj₀_iff_of_inert [InnerFibration p']
    (h : ∀ ⦃x y : O _⦋0⦌⦄ (e : Edge x y), FinPointed.inert (e.map q).edge.hom →
      e.IsCoCartesian q) (s : (coherentSections p' : SSet) _⦋0⦌) :
    s ∈ (algebras q p').obj (op ⦋0⦌) ↔
      ∀ ⦃x y : O _⦋0⦌⦄ (e : Edge x y), FinPointed.inert (e.map q).edge.hom →
        (e.map (ihomOver.obj₀Equiv s).val).IsCoCartesian p' := by
  rw [mem_algebras_obj₀_iff]
  refine forall₂_congr fun x y ↦ forall_congr' fun e ↦ ?_
  have hs := coherentSections.map_map_edge_obj₀Equiv s e
  refine ⟨fun H hi ↦ ?_, fun H he hi ↦ ?_⟩
  · have he := h e hi
    exact (H he hi).of_comp (he.of_edge_eq hs.symm)
  · exact (H hi).comp (he.of_edge_eq hs.symm)

namespace algebras

section Restriction

variable {O' : SSet.{u}} {r : O' ⟶ nerve FinPointed.{u}} (g : Hom r q)

/-- Restriction of `O`-algebras along a map of operads `O' ⟶ O`, as relative algebras in the
original total space. -/
noncomputable def restrict : (algebras q p' : SSet) ⟶ functorsOver q g.hom p' :=
  Subcomplex.lift ((algebras q p').ι ≫ ihomOver.pre g.hom)
    ((functorsOver.range_le_iff _).2 fun a ↦ by
      let G : HomOver q g.hom (𝟙 O) :=
        ⟨g.hom, Category.comp_id _, fun e he hi ↦ by
          rw [g.hom_comp] at he hi
          simpa using g.isCoCartesian_map e he hi⟩
      refine ⟨G.comp (functorsOver.obj₀Equiv a), ?_⟩
      rw [HomOver.comp_hom, functorsOver.obj₀Equiv_apply_hom, NatTrans.comp_app_apply,
        ihomOver.obj₀Equiv_pre_app_coe]
      -- The inclusion of the algebra complex forgets the membership proof.
      rfl)

/-- Restriction of algebras is restriction of relative functors. -/
@[reassoc (attr := simp)]
lemma restrict_ι : restrict q p' g ≫ (functorsOver q g.hom p').ι =
    (algebras q p').ι ≫ ihomOver.pre g.hom :=
  Subcomplex.lift_ι _ _

/-- The uncurried universal family of restricted algebras is obtained by precomposition. -/
lemma homEquiv_restrict_ι :
    (ihomOver.homEquiv (restrict q p' g ≫ (functorsOver q g.hom p').ι)).val =
      g.hom ▷ _ ≫ (ihomOver.homEquiv (algebras q p').ι).val := by
  rw [restrict_ι]
  exact ihomOver.homEquiv_comp_pre_coe (f := 𝟙 _) _ g.hom

/-- On vertices, restriction precomposes the section with the map of operads. -/
lemma obj₀Equiv_restrict_app_hom (a : (algebras q p' : SSet) _⦋0⦌) :
    (functorsOver.obj₀Equiv ((restrict q p' g).app _ a)).hom =
      g.hom ≫ (functorsOver.obj₀Equiv a).hom := by
  rw [functorsOver.obj₀Equiv_apply_hom, functorsOver.obj₀Equiv_apply_hom, restrict,
    Subcomplex.lift_app_coe, NatTrans.comp_app_apply]
  exact ihomOver.obj₀Equiv_pre_app_coe (f := 𝟙 _) g.hom a.val

/-- Restriction of a parameterized family of algebras precomposes its uncurried map. -/
lemma homEquiv_comp_restrict_ι {P : SSet.{u}} (φ : P ⟶ algebras q p') :
    (ihomOver.homEquiv (φ ≫ restrict q p' g ≫ (functorsOver q g.hom p').ι)).val =
      g.hom ▷ P ≫ (ihomOver.homEquiv (φ ≫ (algebras q p').ι)).val := by
  rw [restrict_ι, ← Category.assoc]
  exact ihomOver.homEquiv_comp_pre_coe (f := 𝟙 _) _ g.hom

/-- Restricting an algebra and postcomposing it with a map over `O` commute on every simplex. -/
lemma map_restrict {Y'' : SSet.{u}} {p'' : Y'' ⟶ O} (F : HomOver q p' p'') :
    functorsOver.map (p := 𝟙 O) F ≫ restrict q p'' g =
      restrict q p' g ≫ functorsOver.map (p := g.hom) F := by
  rw [← cancel_mono (functorsOver q g.hom p'').ι]
  apply ihomOver.homEquiv.injective
  apply Subtype.ext
  simp only [Category.assoc, homEquiv_comp_restrict_ι, functorsOver.homEquiv_comp_map_ι,
    functorsOver.homEquiv_map_ι, homEquiv_restrict_ι]

/-- Restriction along a monomorphism of operads into an inner fibration is an inner fibration. -/
instance innerFibration_restrict [Mono g.hom] [InnerFibration p'] :
    InnerFibration (restrict q p' g) := by
  have h : innerFibrations (restrict q p' g ≫ (functorsOver q g.hom p').ι) := by
    rw [restrict_ι]
    exact innerFibrations.comp_mem _ _ (mem_innerFibrations _) (mem_innerFibrations _)
  exact ⟨innerFibrations.of_isPullback
    (IsPullback.of_id_snd_comp_mono (restrict q p' g) (functorsOver q g.hom p').ι).flip h⟩

variable {Y' : SSet.{u}} {p₀ : Y' ⟶ O'} {t : Y' ⟶ Y}
  (sq : IsPullback t p₀ p' g.hom)

include g sq in
/-- The image in the original base of an inert coCartesian edge mapped by a section of the
pullback is coCartesian, since the map of operads preserves such edges. -/
private lemma isCoCartesian_map_section_to_base (s : (coherentSections p₀ : SSet) _⦋0⦌)
    {x y : O' _⦋0⦌} (e : Edge x y) (he : e.IsCoCartesian r)
    (hi : FinPointed.inert (e.map r).edge.hom) :
    (((e.map (ihomOver.obj₀Equiv s).val).map t).map p').IsCoCartesian q :=
  (g.isCoCartesian_map e he hi).of_edge_eq (by
    rw [← Edge.map_comp]
    exact (e.map_map_edge_of_comp_eq (by
      rw [sq.w, ← Category.assoc, (ihomOver.obj₀Equiv s).property, Category.id_comp])).symm)

/-- A relative algebra lifts to an algebra in the pullback along a map of operads. -/
lemma mem_obj₀_of_isPullbackOver [InnerFibration p']
    (s : (coherentSections p₀ : SSet) _⦋0⦌)
    (hs : (ihomOver.isoOfIsPullback sq (Category.id_comp g.hom)).hom.app _ s ∈
      (functorsOver q g.hom p').obj (op ⦋0⦌)) :
    s ∈ (algebras r p₀).obj (op ⦋0⦌) := by
  rw [functorsOver.mem_obj₀_iff, ihomOver.obj₀Equiv_isoOfIsPullback_hom_app_coe,
    g.hom_comp] at hs
  rw [mem_algebras_obj₀_iff]
  intro x y e he hi
  let f := e.map (ihomOver.obj₀Equiv s).val
  have ht : ((f.map t).map p').IsCoCartesian q :=
    isCoCartesian_map_section_to_base q p' g sq s e he hi
  have h : (f.map t).IsCoCartesian (p' ≫ q) :=
    (hs e he hi).of_edge_eq (e.map_map_edge_of_comp_eq rfl).symm
  exact ((h.of_comp ht).of_isPullback sq).comp
    (he.of_edge_eq (coherentSections.map_map_edge_obj₀Equiv s e).symm)

/-- Lift relative algebras to sections of the pullback along a map of operads. -/
noncomputable def ofIsPullbackOver [InnerFibration p'] :
    (functorsOver q g.hom p' : SSet) ⟶ algebras r p₀ :=
  Subcomplex.lift
    ((functorsOver q g.hom p').ι ≫ (ihomOver.isoOfIsPullback sq (Category.id_comp g.hom)).inv)
    (by
      rw [algebras_eq_fullEnhancedSubcategory, range_le_fullEnhancedSubcategory_iff]
      intro v
      refine (mem_algebras_obj₀_iff _).1 (mem_obj₀_of_isPullbackOver q p' g sq _ ?_)
      rw [NatTrans.comp_app_apply, Iso.inv_hom_id_app_apply]
      exact v.property)

/-- Lifting relative algebras is inverse base change of relative functors. -/
@[reassoc (attr := simp)]
lemma ofIsPullbackOver_ι [InnerFibration p'] :
    ofIsPullbackOver q p' g sq ≫ (algebras r p₀).ι =
      (functorsOver q g.hom p').ι ≫ (ihomOver.isoOfIsPullback sq (Category.id_comp g.hom)).inv :=
  Subcomplex.lift_ι _ _

/-- A section in the pullback along a map of operads preserves inert edges exactly when the
corresponding relative functor to the original total space does. -/
lemma mem_obj₀_iff_of_isPullbackOver [CoCartesianFibration p'] [Quasicategory O]
    (s : (coherentSections p₀ : SSet) _⦋0⦌) :
    s ∈ (algebras r p₀).obj (op ⦋0⦌) ↔
      (ihomOver.isoOfIsPullback sq (Category.id_comp g.hom)).hom.app _ s ∈
        (functorsOver q g.hom p').obj (op ⦋0⦌) := by
  have := CoCartesianFibration.of_isPullback sq
  rw [mem_algebras_obj₀_iff, functorsOver.mem_obj₀_iff,
    ihomOver.obj₀Equiv_isoOfIsPullback_hom_app_coe]
  simp only [Edge.map_edge, g.hom_comp]
  refine forall₂_congr fun x y ↦ forall_congr' fun e ↦ forall_congr' fun he ↦ ?_
  have hbase : (g.hom ≫ q).app _ e.edge = r.app _ e.edge :=
    congrArg (fun k : O' ⟶ nerve FinPointed.{u} ↦ k.app _ e.edge) g.hom_comp
  rw [hbase]
  refine forall_congr' fun hi ↦ ?_
  -- Cancel the coCartesian image in each base, then compare the edges in the pullback.
  let f := e.map (ihomOver.obj₀Equiv s).val
  have hf : (f.map p₀).IsCoCartesian r :=
    he.of_edge_eq (coherentSections.map_map_edge_obj₀Equiv s e).symm
  have ht : ((f.map t).map p').IsCoCartesian q :=
    isCoCartesian_map_section_to_base q p' g sq s e he hi
  rw [Edge.map_comp, Edge.isCoCartesian_comp_iff hf, Edge.isCoCartesian_comp_iff ht]
  exact Edge.isCoCartesian_iff_map_of_isPullback sq f

/-- Inverse base change carries the relative algebra complex onto the algebra complex
of the pullback. -/
lemma preimage_isoOfIsPullbackOver_inv [CoCartesianFibration p'] [Quasicategory O] :
    (algebras r p₀).preimage (ihomOver.isoOfIsPullback sq (Category.id_comp g.hom)).inv =
      functorsOver q g.hom p' := by
  rw [algebras_eq_fullEnhancedSubcategory, preimage_fullEnhancedSubcategory,
    functorsOver_eq_fullEnhancedSubcategory]
  congr 1
  funext s
  apply propext
  rw [← mem_algebras_obj₀_iff, mem_obj₀_iff_of_isPullbackOver q p' g sq,
    Iso.inv_hom_id_app_apply, functorsOver.mem_obj₀_iff]

/-- Algebras in the base change of an operadic coCartesian fibration are relative algebras in
the original total space, by the universal property of the pullback. -/
noncomputable def isoOfIsPullbackOver [CoCartesianFibration p'] [Quasicategory O] :
    (algebras r p₀ : SSet) ≅ functorsOver q g.hom p' :=
  Subcomplex.isoOfPreimageEq (ihomOver.isoOfIsPullback sq (Category.id_comp g.hom))
    (preimage_isoOfIsPullbackOver_inv q p' g sq)

/-- The comparison of algebra complexes is the base change of relative functor complexes. -/
@[reassoc (attr := simp)]
lemma isoOfIsPullbackOver_hom_ι [CoCartesianFibration p'] [Quasicategory O] :
    (isoOfIsPullbackOver q p' g sq).hom ≫ (functorsOver q g.hom p').ι =
      (algebras r p₀).ι ≫ (ihomOver.isoOfIsPullback sq (Category.id_comp g.hom)).hom :=
  Subcomplex.isoOfPreimageEq_hom_ι _ _

/-- The inverse comparison lifts relative algebras through the pullback. -/
@[reassoc (attr := simp)]
lemma isoOfIsPullbackOver_inv_ι [CoCartesianFibration p'] [Quasicategory O] :
    (isoOfIsPullbackOver q p' g sq).inv ≫ (algebras r p₀).ι =
      (functorsOver q g.hom p').ι ≫ (ihomOver.isoOfIsPullback sq (Category.id_comp g.hom)).inv :=
  Subcomplex.isoOfPreimageEq_inv_ι _ _

/-- The underlying family of the comparison is postcomposition with the projection from the
pullback. -/
lemma homEquiv_isoOfIsPullbackOver_hom_ι [CoCartesianFibration p'] [Quasicategory O] :
    (ihomOver.homEquiv ((isoOfIsPullbackOver q p' g sq).hom ≫
      (functorsOver q g.hom p').ι)).val = (ihomOver.homEquiv (algebras r p₀).ι).val ≫ t := by
  rw [isoOfIsPullbackOver_hom_ι, ihomOver.homEquiv_comp_isoOfIsPullback_hom_coe]

/-- The inverse comparison is the lift of relative algebras through the pullback. -/
lemma isoOfIsPullbackOver_inv [CoCartesianFibration p'] [Quasicategory O] :
    (isoOfIsPullbackOver q p' g sq).inv = ofIsPullbackOver q p' g sq := by
  rw [← cancel_mono (algebras r p₀).ι, isoOfIsPullbackOver_inv_ι, ofIsPullbackOver_ι]

/-- Restrict an algebra along a map of operads and lift it to the pulled-back total space. -/
noncomputable def restrictToPullback [InnerFibration p'] :
    (algebras q p' : SSet) ⟶ algebras r p₀ :=
  restrict q p' g ≫ ofIsPullbackOver q p' g sq

/-- Restriction into the pullback along a monomorphism of operads is an inner fibration. -/
instance innerFibration_restrictToPullback [Mono g.hom] [InnerFibration p'] :
    InnerFibration (restrictToPullback q p' g sq) := by
  have h : innerFibrations (restrictToPullback q p' g sq ≫ (algebras r p₀).ι) := by
    rw [restrictToPullback, Category.assoc, ofIsPullbackOver_ι, ← Category.assoc]
    exact innerFibrations.comp_mem _ _
      (innerFibrations.comp_mem _ _ (mem_innerFibrations _) (mem_innerFibrations _))
      (innerFibrations.of_isIso _)
  exact ⟨innerFibrations.of_isPullback
    (IsPullback.of_id_snd_comp_mono (restrictToPullback q p' g sq) (algebras r p₀).ι).flip h⟩

/-- Under the pullback comparison, restriction to the pullback is ordinary relative
restriction. -/
@[reassoc (attr := simp)]
lemma restrictToPullback_comp_isoOfIsPullbackOver_hom [CoCartesianFibration p'] [Quasicategory O] :
    restrictToPullback q p' g sq ≫ (isoOfIsPullbackOver q p' g sq).hom = restrict q p' g := by
  rw [restrictToPullback, ← isoOfIsPullbackOver_inv, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]

/-- The universal family of restricted algebras projects to the precomposition of the original
family with the map of operads. -/
lemma homEquiv_restrictToPullback_ι_comp [InnerFibration p'] :
    (ihomOver.homEquiv (restrictToPullback q p' g sq ≫ (algebras r p₀).ι)).val ≫ t =
      g.hom ▷ _ ≫ (ihomOver.homEquiv (algebras q p').ι).val := by
  rw [restrictToPullback, Category.assoc, ofIsPullbackOver_ι, ← Category.assoc,
    ihomOver.homEquiv_comp_isoOfIsPullback_inv_coe, IsPullback.lift_fst, homEquiv_restrict_ι]

/-- On vertices, lifting a relative algebra gives a section projecting to that algebra. -/
lemma obj₀Equiv_ofIsPullbackOver_app_hom_comp [InnerFibration p']
    (a : (functorsOver q g.hom p' : SSet) _⦋0⦌) :
    (functorsOver.obj₀Equiv ((ofIsPullbackOver q p' g sq).app _ a)).hom ≫ t =
      (functorsOver.obj₀Equiv a).hom := by
  have h : ((ofIsPullbackOver q p' g sq).app _ a).val =
      (ihomOver.isoOfIsPullback sq (Category.id_comp g.hom)).inv.app _ a.val :=
    congrArg (fun φ ↦ φ.app _ a) (ofIsPullbackOver_ι q p' g sq)
  rw [functorsOver.obj₀Equiv_apply_hom, functorsOver.obj₀Equiv_apply_hom, h,
    ihomOver.obj₀Equiv_isoOfIsPullback_inv_app_coe_comp]

/-- On vertices, the section of a restricted algebra projects to the precomposed section. -/
lemma obj₀Equiv_restrictToPullback_app_hom_comp [InnerFibration p']
    (a : (algebras q p' : SSet) _⦋0⦌) :
    (functorsOver.obj₀Equiv ((restrictToPullback q p' g sq).app _ a)).hom ≫ t =
      g.hom ≫ (functorsOver.obj₀Equiv a).hom := by
  rw [restrictToPullback, NatTrans.comp_app_apply, obj₀Equiv_ofIsPullbackOver_app_hom_comp,
    obj₀Equiv_restrict_app_hom]

/-- On vertices the inverse comparison lifts the relative map through the pullback. -/
lemma obj₀Equiv_isoOfIsPullbackOver_inv_app_hom_comp [CoCartesianFibration p'] [Quasicategory O]
    (a : (functorsOver q g.hom p' : SSet) _⦋0⦌) :
    (functorsOver.obj₀Equiv ((isoOfIsPullbackOver q p' g sq).inv.app _ a)).hom ≫ t =
      (functorsOver.obj₀Equiv a).hom := by
  rw [isoOfIsPullbackOver_inv, obj₀Equiv_ofIsPullbackOver_app_hom_comp]

end Restriction

variable {q p'} {Z : SSet.{u}} {t : Y ⟶ Z} {r : Z ⟶ nerve FinPointed.{u}}

/-- For any pullback square, a section of `p'` whose composite with the projection to `D^⊗` is
a map of `∞`-operads from `q` to `r` is an `O`-algebra. -/
lemma mem_obj₀_of_isPullback (sq : IsPullback t p' r q) (s : (coherentSections p' : SSet) _⦋0⦌)
    (hs : (ihomOver.isoOfIsPullback sq (Category.id_comp q)).hom.app _ s ∈
      (functorsOver (𝟙 _) q r).obj (op ⦋0⦌)) :
    s ∈ (algebras q p').obj (op ⦋0⦌) := by
  rw [functorsOver.mem_obj₀_iff, ihomOver.obj₀Equiv_isoOfIsPullback_hom_app_coe] at hs
  rw [mem_algebras_obj₀_iff]
  intro x y e he hi
  exact (Edge.IsCoCartesian.of_isPullback sq
    ((hs e he hi).of_edge_eq (e.map_map_edge_of_comp_eq rfl).symm)).comp
      (he.of_edge_eq (coherentSections.map_map_edge_obj₀Equiv s e).symm)

/-- When `p'` is the pullback along `q` of a coCartesian fibration `r`, a section of `p'` is an
`O`-algebra exactly when its composite with the projection to `D^⊗` is a map of `∞`-operads from
`q` to `r`. -/
lemma mem_obj₀_iff_of_isPullback (sq : IsPullback t p' r q) [CoCartesianFibration r]
    (s : (coherentSections p' : SSet) _⦋0⦌) :
    s ∈ (algebras q p').obj (op ⦋0⦌) ↔
      (ihomOver.isoOfIsPullback sq (Category.id_comp q)).hom.app _ s ∈
        (functorsOver (𝟙 _) q r).obj (op ⦋0⦌) := by
  exact mem_obj₀_iff_of_isPullbackOver (𝟙 _) r (Hom.toBase q) sq s

/-- The inverse base change of relative functor complexes carries the maps of `∞`-operads from `q`
to `r` exactly onto the `O`-algebras in `p'`. -/
lemma preimage_isoOfIsPullback_inv (sq : IsPullback t p' r q) [CoCartesianFibration r] :
    (algebras q p').preimage (ihomOver.isoOfIsPullback sq (Category.id_comp q)).inv =
      functorsOver (𝟙 _) q r := by
  exact preimage_isoOfIsPullbackOver_inv (𝟙 _) r (Hom.toBase q) sq

/-- **Algebras from maps of `∞`-operads.** For any pullback `p' : C^⊗ ⟶ O^⊗` along `q` of a map
`r : D^⊗ ⟶ N(Fin_*)`, the inverse base change of relative functor complexes lifts a map of
`∞`-operads from `q` to `r` to an `O`-algebra in `p'`. When `r` is a coCartesian fibration this
is the inverse of `SSet.InfinityOperad.algebras.isoOfIsPullback`
(`SSet.InfinityOperad.algebras.isoOfIsPullback_inv`). -/
noncomputable def ofIsPullback (sq : IsPullback t p' r q) :
    (functorsOver (𝟙 _) q r : SSet) ⟶ algebras q p' :=
  Subcomplex.lift
    ((functorsOver (𝟙 _) q r).ι ≫ (ihomOver.isoOfIsPullback sq (Category.id_comp q)).inv) (by
      rw [algebras_eq_fullEnhancedSubcategory, range_le_fullEnhancedSubcategory_iff]
      intro v
      refine (mem_algebras_obj₀_iff _).1 (mem_obj₀_of_isPullback sq _ ?_)
      rw [NatTrans.comp_app, ConcreteCategory.comp_apply, Iso.inv_hom_id_app_apply]
      exact v.property)

/-- The lift of maps of `∞`-operads to algebras is the inverse base change of relative functor
complexes. -/
@[reassoc (attr := simp)]
lemma ofIsPullback_ι (sq : IsPullback t p' r q) :
    ofIsPullback sq ≫ (algebras q p').ι =
      (functorsOver (𝟙 _) q r).ι ≫ (ihomOver.isoOfIsPullback sq (Category.id_comp q)).inv :=
  (rfl)

/-- **Algebras in a pulled-back coCartesian fibration.** When `p' : C^⊗ ⟶ O^⊗` is the pullback
along the `∞`-operad `q` of a coCartesian fibration `r : D^⊗ ⟶ N(Fin_*)`, for instance of a
symmetric monoidal quasicategory, the `O`-algebras in `p'` are the maps of `∞`-operads from `q` to
`r` over `N(Fin_*)`, by the universal property of the pullback: the base change of relative
functor complexes restricts to them. -/
noncomputable def isoOfIsPullback (sq : IsPullback t p' r q) [CoCartesianFibration r] :
    (algebras q p' : SSet) ≅ (functorsOver (𝟙 _) q r : SSet) :=
  isoOfIsPullbackOver (𝟙 _) r (Hom.toBase q) sq

/-- The comparison of algebras is the base change of relative functor complexes. -/
@[reassoc (attr := simp)]
lemma isoOfIsPullback_hom_ι (sq : IsPullback t p' r q) [CoCartesianFibration r] :
    (isoOfIsPullback sq).hom ≫ (functorsOver (𝟙 _) q r).ι =
      (algebras q p').ι ≫ (ihomOver.isoOfIsPullback sq (Category.id_comp q)).hom :=
  isoOfIsPullbackOver_hom_ι (𝟙 _) r (Hom.toBase q) sq

/-- On simplices, the comparison of algebras is the base change of relative functor complexes. -/
@[simp]
lemma isoOfIsPullback_hom_app_coe (sq : IsPullback t p' r q) [CoCartesianFibration r]
    {n : SimplexCategoryᵒᵖ} (s : (algebras q p' : SSet).obj n) :
    dsimp% ((isoOfIsPullback sq).hom.app n s).val =
      (ihomOver.isoOfIsPullback sq (Category.id_comp q)).hom.app n s.val :=
  congrArg (fun φ ↦ φ.app n s) (isoOfIsPullback_hom_ι sq)

/-- The inverse comparison of algebras is the inverse base change of relative functor
complexes. -/
@[reassoc (attr := simp)]
lemma isoOfIsPullback_inv_ι (sq : IsPullback t p' r q) [CoCartesianFibration r] :
    (isoOfIsPullback sq).inv ≫ (algebras q p').ι =
      (functorsOver (𝟙 _) q r).ι ≫ (ihomOver.isoOfIsPullback sq (Category.id_comp q)).inv :=
  isoOfIsPullbackOver_inv_ι (𝟙 _) r (Hom.toBase q) sq

/-- The inverse comparison of algebras is the lift of maps of `∞`-operads to algebras. -/
lemma isoOfIsPullback_inv (sq : IsPullback t p' r q) [CoCartesianFibration r] :
    (isoOfIsPullback sq).inv = ofIsPullback sq := by
  rw [← cancel_mono (algebras q p').ι, isoOfIsPullback_inv_ι, ofIsPullback_ι]

/-- On vertices, the comparison of algebras composes a section of `p'` with the projection
`C^⊗ ⟶ D^⊗`. -/
lemma obj₀Equiv_isoOfIsPullback_hom_app_hom (sq : IsPullback t p' r q) [CoCartesianFibration r]
    (s : (algebras q p' : SSet) _⦋0⦌) :
    dsimp% (functorsOver.obj₀Equiv ((isoOfIsPullback sq).hom.app _ s)).hom =
      (functorsOver.obj₀Equiv s).hom ≫ t := by
  simp

/-- On vertices, the lift of maps of `∞`-operads to algebras sends a map of `∞`-operads from `q`
to `r` to the section of `p'` whose composite with the projection `C^⊗ ⟶ D^⊗` is that map. -/
lemma obj₀Equiv_ofIsPullback_app_hom_comp (sq : IsPullback t p' r q)
    (s : (functorsOver (𝟙 _) q r : SSet) _⦋0⦌) :
    (functorsOver.obj₀Equiv ((ofIsPullback sq).app _ s)).hom ≫ t =
      (functorsOver.obj₀Equiv s).hom := by
  -- The inclusions of the subcomplexes send a vertex to its underlying vertex.
  have h : ((ofIsPullback sq).app _ s).val =
      (ihomOver.isoOfIsPullback sq (Category.id_comp q)).inv.app _ s.val :=
    congrArg (fun φ ↦ φ.app _ s) (ofIsPullback_ι sq)
  rw [functorsOver.obj₀Equiv_apply_hom, functorsOver.obj₀Equiv_apply_hom, h,
    ihomOver.obj₀Equiv_isoOfIsPullback_inv_app_coe_comp]

/-- Under the universal property, the lift of maps of `∞`-operads to algebras followed by the
projection `C^⊗ ⟶ D^⊗` is the family of maps of `∞`-operads it starts from. -/
lemma homEquiv_comp_ofIsPullback_ι_coe_comp (sq : IsPullback t p' r q) {Z : SSet.{u}}
    (φ : Z ⟶ functorsOver (𝟙 _) q r) :
    (ihomOver.homEquiv (φ ≫ ofIsPullback sq ≫ (algebras q p').ι)).val ≫ t =
      (ihomOver.homEquiv (φ ≫ (functorsOver (𝟙 _) q r).ι)).val := by
  rw [ofIsPullback_ι, ← Category.assoc, ihomOver.homEquiv_comp_isoOfIsPullback_inv_coe,
    IsPullback.lift_fst]

end algebras

end InfinityOperad

end SSet
