/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.RightFibration
public import TauCeti.AlgebraicTopology.Quasicategory.InfinityOperad.RelativeAlgebras

/-!
# The relative functor quasicategory of maps of infinity-operads

For maps to `N(Fin_*)`, restrict the relative functor complex to the full subcategory
on the maps of infinity-operads. These preserve coCartesian edges over inert maps.
For symmetric monoidal quasicategories this gives the quasicategory of lax symmetric
monoidal functors. It is the case of the commutative `∞`-operad, the identity of `N(Fin_*)`, of
the algebras over an `∞`-operad: `SSet.InfinityOperad.functors p q` is
`SSet.InfinityOperad.functorsOver (𝟙 _) p q`, whose membership tests, vertices, identity,
evaluation and quasicategory instance it uses. Its vertices are identified with
`SSet.InfinityOperad.Hom` through `SSet.InfinityOperad.HomOver.equivHom`.

The comparison from functors preserving all coCartesian edges is fully faithful.
Composition, the identity and evaluation at the fiber over `⟨1⟩` are simplicial.
On vertices these operations recover the corresponding operations on
`SSet.InfinityOperad.Hom`.

Postcomposition with a map of `∞`-operads `F` from `q` to `r` is the simplicial map
`SSet.InfinityOperad.functors.map p F` from the maps `p ⟶ q` to the maps `p ⟶ r`, the case of
`SSet.InfinityOperad.functorsOver.map` over the commutative `∞`-operad. It is simplicial composition
with the constant family at `F` (`SSet.InfinityOperad.functors.map_eq_lift_comp`), functorial in
`F`, compatible with underlying functors and evaluation at colors, and a monomorphism when the map
underlying `F` is one.

Evaluation at a color `x` of `p`, a vertex of the fiber of `p` over `⟨1⟩`, is the simplicial map
`SSet.InfinityOperad.functors.evalColor p q x` to the fiber of `q` over `⟨1⟩`, the case of
`SSet.InfinityOperad.functorsOver.evalVertex` at the vertex `⟨1⟩` of `N(Fin_*)`; it is compatible
with identities and composites. When `q` is a left fibration every relative functor is a map of
infinity-operads (`SSet.InfinityOperad.functors.eq_top_of_leftFibration`), and when `q` is an
isomorphism the maps of infinity-operads form a terminal simplicial set
(`SSet.InfinityOperad.functors.isTerminalOfIsIso`).

## References

* J. Lurie, *Higher Algebra*, §§2.1.2 and 2.1.3.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory TauCeti Opposite Simplicial

universe u

namespace SSet.InfinityOperad

variable {X Y Z W : SSet.{u}} (p : X ⟶ nerve FinPointed.{u}) (q : Y ⟶ nerve FinPointed.{u})
  (r : Z ⟶ nerve FinPointed.{u}) (s : W ⟶ nerve FinPointed.{u})

/-- The full subcategory of relative functors spanned by the maps of infinity-operads: the
algebras over `p` in `q` over the commutative `∞`-operad, the identity of `N(Fin_*)`. -/
abbrev functors : (ihomOver q p : SSet).Subcomplex :=
  functorsOver (𝟙 (nerve FinPointed.{u})) p q

/-- The full-subcategory presentation of the relative functors of infinity-operads. -/
lemma functors_eq_fullEnhancedSubcategory :
    functors p q = (ihomOver q p : SSet).fullEnhancedSubcategory
      (fun f ↦ ∀ ⦃x y : X _⦋0⦌⦄ (e : Edge x y), e.IsCoCartesian p →
        FinPointed.inert (e.map p).edge.hom →
        (e.map (ihomOver.obj₀Equiv f).val).IsCoCartesian q) := by
  rw [functors, functorsOver_eq_fullEnhancedSubcategory]
  simp only [Edge.map_edge, Category.comp_id]
  -- The two predicates differ by the image of an edge under `p ≫ 𝟙` and under `p`.
  rfl

namespace functors

variable {p q r s}

/-- A vertex lies in the subcategory precisely if the relative map preserves
coCartesian lifts of inert morphisms. This is `SSet.InfinityOperad.functorsOver.mem_obj₀_iff`
with `p ≫ 𝟙` written `p`. -/
lemma mem_obj₀_iff (f : (ihomOver q p : SSet) _⦋0⦌) :
    f ∈ (functors p q).obj (op ⦋0⦌) ↔
      ∀ ⦃x y : X _⦋0⦌⦄ (e : Edge x y), e.IsCoCartesian p → FinPointed.inert (e.map p).edge.hom →
        (e.map (ihomOver.obj₀Equiv f).val).IsCoCartesian q :=
  functorsOver.mem_obj₀_iff f

/-- Identify the vertices with the existing bundled maps of infinity-operads. -/
def obj₀Equiv : (functors p q : SSet) _⦋0⦌ ≃ Hom p q :=
  functorsOver.obj₀Equiv.trans (HomOver.equivHom p q)

@[simp]
lemma obj₀Equiv_apply_hom (f : (functors p q : SSet) _⦋0⦌) :
    dsimp% (obj₀Equiv f).hom = (ihomOver.obj₀Equiv f.val).val := by
  rw [obj₀Equiv, Equiv.trans_apply, HomOver.equivHom_apply_hom, functorsOver.obj₀Equiv_apply_hom]

@[simp]
lemma obj₀Equiv_symm_val (F : Hom p q) :
    dsimp% (obj₀Equiv.symm F).val = ihomOver.obj₀Equiv.symm ⟨F.hom, F.hom_comp⟩ := by
  simp only [obj₀Equiv, Equiv.symm_trans_apply, functorsOver.obj₀Equiv_symm_val,
    HomOver.equivHom_symm_apply_hom]

/-- A relative family factors through operad maps exactly when each of its vertices
is the underlying relative map of such a map. -/
lemma range_le_iff {P : SSet.{u}} (f : P ⟶ ihomOver q p) :
    Subcomplex.range f ≤ functors p q ↔
      ∀ a : P _⦋0⦌, ∃ F : Hom p q, F.hom = (ihomOver.obj₀Equiv (f.app _ a)).val := by
  rw [functorsOver.range_le_iff]
  refine forall_congr' fun _ ↦ (HomOver.equivHom p q).exists_congr_left.trans ?_
  simp only [HomOver.equivHom_symm_apply_hom]

/-- The map of `∞`-operads at a vertex `z` of a family `F` is the restriction of the uncurried form
of `F` to `z`. -/
lemma obj₀Equiv_app_hom {P : SSet.{u}} (F : P ⟶ functors p q) (z : P _⦋0⦌) :
    (obj₀Equiv (F.app _ z)).hom =
      lift (𝟙 _) (const z) ≫ (ihomOver.homEquiv (F ≫ (functors p q).ι)).val := by
  rw [obj₀Equiv_apply_hom, ← ihomOver.obj₀Equiv_app_coe, NatTrans.comp_app_apply,
    Subfunctor.ι_app, TypeCat.ofHom_apply]

variable (p q r s)

/-- Every functor preserving all coCartesian edges is a map of infinity-operads. -/
lemma coCartesianFunctors_le : coCartesianFunctors p q ≤ functors p q := by
  rw [functors_eq_fullEnhancedSubcategory]
  exact (le_fullEnhancedSubcategory_iff _ _).2 fun f hf _ _ e he _ ↦
    (mem_coCartesianFunctors_obj_zero_iff f).1 hf e he

/-- The inclusion from strong to lax functors. -/
def ofCoCartesian : (coCartesianFunctors p q : SSet) ⟶ functors p q :=
  Subcomplex.homOfLE (coCartesianFunctors_le p q)

@[reassoc (attr := simp)]
lemma ofCoCartesian_ι :
    ofCoCartesian p q ≫ (functors p q).ι = (coCartesianFunctors p q).ι :=
  Subcomplex.homOfLE_ι (coCartesianFunctors_le p q)

instance : IsFullyFaithful (ofCoCartesian p q) :=
  have : IsFullyFaithful (ofCoCartesian p q ≫ (functors p q).ι) := by
    rw [ofCoCartesian_ι]
    infer_instance
  IsFullyFaithful.of_comp (ofCoCartesian p q) (functors p q).ι

/-- Simplicial composition of maps of infinity-operads. -/
def comp : (functors p q : SSet) ⊗ (functors q r : SSet) ⟶ functors p r :=
  Subcomplex.lift
    (((functors p q).ι ⊗ₘ (functors q r).ι) ≫ ihomOver.comp p q r)
    ((range_le_iff _).2 fun a ↦ by
      refine ⟨(obj₀Equiv a.1).comp (obj₀Equiv a.2), ?_⟩
      rw [← lift_fst_comp_snd_comp, ihomOver.lift_comp, ihomOver.obj₀Equiv_compHom_app_coe]
      rw [Hom.comp_hom, obj₀Equiv_apply_hom, obj₀Equiv_apply_hom]
      rfl)

@[reassoc (attr := simp)]
lemma comp_ι : comp p q r ≫ (functors p r).ι =
    ((functors p q).ι ⊗ₘ (functors q r).ι) ≫ ihomOver.comp p q r :=
  Subcomplex.lift_ι _ _

/-- Forgetting strong preservation commutes with composition at all simplices. -/
@[reassoc (attr := simp)]
lemma coCartesianFunctors_comp_ofCoCartesian :
    coCartesianFunctors.comp p q r ≫ ofCoCartesian p r =
      (ofCoCartesian p q ⊗ₘ ofCoCartesian q r) ≫ comp p q r := by
  apply (cancel_mono (functors p r).ι).1
  simp [tensorHom_comp_tensorHom_assoc]

/-- On vertices, the simplicial identity is the identity map of infinity-operads. -/
@[simp]
lemma obj₀Equiv_id_app (a : (𝟙_ SSet.{u}) _⦋0⦌) :
    dsimp% obj₀Equiv ((functorsOver.id (𝟙 _) p).app _ a) = Hom.id p :=
  Hom.ext (by rw [obj₀Equiv_apply_hom, ← functorsOver.obj₀Equiv_apply_hom,
    functorsOver.obj₀Equiv_id_app, HomOver.id_hom, Hom.id_hom])

/-- On vertices, simplicial composition gives the composite map of infinity-operads. -/
@[simp]
lemma obj₀Equiv_comp_app (f : (functors p q : SSet) _⦋0⦌) (g : (functors q r : SSet) _⦋0⦌) :
    dsimp% obj₀Equiv ((comp p q r).app _ (f, g)) = (obj₀Equiv f).comp (obj₀Equiv g) := by
  apply Hom.ext
  rw [obj₀Equiv_apply_hom, Hom.comp_hom, obj₀Equiv_apply_hom, obj₀Equiv_apply_hom]
  -- The subtype projection is definitionally evaluation after the inclusion.
  -- Display the composite explicitly so comp_ι can rewrite it.
  change (ihomOver.obj₀Equiv ((comp p q r ≫ (functors p r).ι).app _ (f, g))).val = _
  rw [comp_ι, ← lift_fst_comp_snd_comp, ihomOver.lift_comp, ihomOver.obj₀Equiv_compHom_app_coe]
  rfl

/-- Left unit law for families of operad maps. -/
@[reassoc (attr := simp)]
lemma id_comp :
    (λ_ (functors p q : SSet)).inv ≫ functorsOver.id (𝟙 _) p ▷ _ ≫ comp p p q = 𝟙 _ := by
  apply (cancel_mono (functors p q).ι).1
  simp only [Category.assoc, comp_ι, whiskerRight_comp_tensorHom_assoc, functorsOver.id_ι,
    leftUnitor_inv_comp_tensorHom_assoc, ihomOver.id_comp, Category.comp_id, Category.id_comp]

/-- Right unit law for families of operad maps. -/
@[reassoc (attr := simp)]
lemma comp_id :
    (ρ_ (functors p q : SSet)).inv ≫ _ ◁ functorsOver.id (𝟙 _) q ≫ comp p q q = 𝟙 _ := by
  apply (cancel_mono (functors p q).ι).1
  simp only [Category.assoc, comp_ι, whiskerLeft_comp_tensorHom_assoc, functorsOver.id_ι,
    rightUnitor_inv_comp_tensorHom_assoc, ihomOver.comp_id, Category.comp_id, Category.id_comp]

/-- Associativity of simplicial composition of operad maps. -/
@[reassoc]
lemma assoc :
    (α_ (functors p q : SSet) (functors q r : SSet) (functors r s : SSet)).inv ≫
      comp p q r ▷ _ ≫ comp p r s = _ ◁ comp q r s ≫ comp p q s := by
  apply (cancel_mono (functors p s).ι).1
  simp only [Category.assoc, comp_ι, whiskerRight_comp_tensorHom_assoc,
    whiskerLeft_comp_tensorHom_assoc]
  rw [← tensorHom_comp_whiskerRight_assoc, ← tensorHom_comp_whiskerLeft_assoc,
    ← associator_inv_naturality_assoc, ihomOver.assoc]

/-- The simplicial map on relative functor complexes induced by taking the underlying
functor on colors. -/
def underlying : (functors p q : SSet) ⟶
    (ihom (fiber p (FinPointed.mk 1).vertex : SSet)).obj (fiber q (FinPointed.mk 1).vertex) :=
  (functors p q).ι ≫ ihomOver.evalFiber p q (FinPointed.mk 1).vertex

/-- Evaluate a family of operad maps on the fiber of colors in every simplicial degree. -/
lemma underlying_def :
    underlying p q = (functors p q).ι ≫ ihomOver.evalFiber p q (FinPointed.mk 1).vertex :=
  (rfl)

@[simp]
lemma ihomObj₀Equiv_underlying_app (f : (functors p q : SSet) _⦋0⦌) :
    dsimp% ihomObj₀Equiv _ _ ((underlying p q).app _ f) = (obj₀Equiv f).underlying :=
  (ihomOver.ihomObj₀Equiv_evalFiber_app _ f.val).trans
    (by simp only [Hom.underlying, obj₀Equiv_apply_hom])

/-- Underlying functors respect units simplicially. -/
@[reassoc (attr := simp)]
lemma id_underlying :
    functorsOver.id (𝟙 _) p ≫ underlying p p =
      MonoidalClosed.id (fiber p (FinPointed.mk 1).vertex : SSet) := by
  rw [underlying_def, functorsOver.id_ι_assoc, ihomOver.id_evalFiber]

/-- Underlying functors respect simplicial composition. -/
@[reassoc (attr := simp)]
lemma comp_underlying :
    comp p q r ≫ underlying p r =
      (underlying p q ⊗ₘ underlying q r) ≫ MonoidalClosed.comp
        (fiber p (FinPointed.mk 1).vertex : SSet) (fiber q (FinPointed.mk 1).vertex : SSet)
        (fiber r (FinPointed.mk 1).vertex : SSet) := by
  simp only [underlying_def, comp_ι_assoc, ihomOver.comp_evalFiber, tensorHom_comp_tensorHom_assoc]

/-! ### Postcomposition with a map of `∞`-operads -/

section Map

variable {q r s}

/-- **Postcomposition with a map of `∞`-operads** `F` from `q` to `r`, as a simplicial map from the
maps of `∞`-operads `p ⟶ q` to the maps of `∞`-operads `p ⟶ r`: the case of
`SSet.InfinityOperad.functorsOver.map` over the commutative `∞`-operad. For `p` the identity of
`N(Fin_*)` it is the induced map `CAlg(C) ⟶ CAlg(D)` of commutative algebra objects; when `q` and
`r` are symmetric monoidal quasicategories, `F` is a lax symmetric monoidal functor. -/
def map (F : Hom q r) : (functors p q : SSet) ⟶ functors p r :=
  functorsOver.map ((HomOver.equivHom q r).symm F)

/-- Postcomposition with a map of `∞`-operads is the case of `SSet.InfinityOperad.functorsOver.map`
over the commutative `∞`-operad, so the results on relative postcomposition apply to it. -/
lemma map_def (F : Hom q r) :
    map p F = functorsOver.map (p := p) ((HomOver.equivHom q r).symm F) :=
  (rfl)

/-- Under the universal property, postcomposition with `F` composes the uncurried universal family
with the map underlying `F`. -/
lemma homEquiv_map_ι_coe (F : Hom q r) :
    (ihomOver.homEquiv (map p F ≫ (functors p r).ι)).val =
      (ihomOver.homEquiv (functors p q).ι).val ≫ F.hom := by
  rw [map, functorsOver.homEquiv_map_ι, HomOver.equivHom_symm_apply_hom]

/-- Under the universal property, postcomposition with `F` composes every uncurried family with the
map underlying `F`. -/
lemma homEquiv_comp_map_ι_coe {P : SSet.{u}} (f : P ⟶ functors p q) (F : Hom q r) :
    (ihomOver.homEquiv (f ≫ map p F ≫ (functors p r).ι)).val =
      (ihomOver.homEquiv (f ≫ (functors p q).ι)).val ≫ F.hom := by
  rw [map, functorsOver.homEquiv_comp_map_ι, HomOver.equivHom_symm_apply_hom]

/-- Postcomposition with `F` is simplicial composition with the constant family at `F`. -/
lemma map_eq_lift_comp (F : Hom q r) :
    map p F = lift (𝟙 _) (const (obj₀Equiv.symm F)) ≫ comp p q r := by
  rw [← cancel_mono (functors p r).ι, map, functorsOver.map_ι, Category.assoc, comp_ι,
    lift_map_assoc, Category.id_comp, const_comp, ihomOver.lift_comp, Subfunctor.ι_app,
    TypeCat.ofHom_apply, obj₀Equiv_symm_val]
  simp only [HomOver.equivHom_symm_apply_hom]

/-- Taking underlying functors carries postcomposition with `F` to postcomposition with the
underlying functor of `F`. -/
@[reassoc (attr := simp)]
lemma map_underlying (F : Hom q r) :
    map p F ≫ underlying p r = underlying p q ≫ (ihom _).map F.underlying := by
  have hF : (underlying q r).app _ (obj₀Equiv.symm F) =
      (ihomObj₀Equiv _ _).symm F.underlying := by
    rw [Equiv.eq_symm_apply, ihomObj₀Equiv_underlying_app, Equiv.apply_symm_apply]
  apply MonoidalClosed.uncurry_injective
  rw [map_eq_lift_comp, Category.assoc, comp_underlying, lift_map_assoc, Category.id_comp,
    const_comp, hF, MonoidalClosed.uncurry_lift_comp, MonoidalClosed.uncurry_natural_right,
    const_ihomObj₀Equiv_symm, MonoidalClosed.uncurry_curry, lift_fst_assoc]

/-- On vertices, postcomposition with `F` is composition of maps of `∞`-operads. -/
@[simp]
lemma obj₀Equiv_map_app (F : Hom q r) (f : (functors p q : SSet) _⦋0⦌) :
    dsimp% obj₀Equiv ((map p F).app _ f) = (obj₀Equiv f).comp F := by
  apply Hom.ext
  simp only [obj₀Equiv, Equiv.trans_apply, map, functorsOver.obj₀Equiv_map_app, HomOver.comp_hom,
    Hom.comp_hom, HomOver.equivHom_apply_hom, HomOver.equivHom_symm_apply_hom]

/-- Postcomposition with the identity is the identity. -/
@[simp]
lemma map_id : map p (Hom.id q) = 𝟙 _ := by
  have h : (HomOver.equivHom q q).symm (Hom.id q) = HomOver.id (𝟙 _) q :=
    HomOver.ext (by rw [HomOver.equivHom_symm_apply_hom, Hom.id_hom, HomOver.id_hom])
  rw [map, h, functorsOver.map_id]

/-- Postcomposition is functorial in the map of `∞`-operads. -/
@[reassoc]
lemma map_comp (F : Hom q r) (G : Hom r s) : map p (F.comp G) = map p F ≫ map p G := by
  have h : (HomOver.equivHom q s).symm (F.comp G) =
      ((HomOver.equivHom q r).symm F).comp ((HomOver.equivHom r s).symm G) :=
    HomOver.ext (by simp only [HomOver.equivHom_symm_apply_hom, Hom.comp_hom, HomOver.comp_hom])
  rw [map, h, functorsOver.map_comp, map, map]

/-- Postcomposition with a map of `∞`-operads whose underlying map is a monomorphism is a
monomorphism. -/
instance mono_map (F : Hom q r) [Mono F.hom] : Mono (map p F) := by
  have : Mono ((HomOver.equivHom q r).symm F).hom := by
    rwa [HomOver.equivHom_symm_apply_hom]
  rw [map]
  infer_instance

end Map

/-! ### Evaluation at a color -/

/-- **Evaluation of algebras at a color.** For a color `x` of `p`, a vertex of the fiber of `p`
over `⟨1⟩`, the map from the algebras over `p` with values in `q` to the fiber of `q` over `⟨1⟩`
that evaluates the underlying functor on colors at `x`: evaluation at the vertex `x` over `⟨1⟩`. -/
noncomputable abbrev evalColor (x : (fiber p (FinPointed.mk 1).vertex : SSet) _⦋0⦌) :
    (functors p q : SSet) ⟶ fiber q (FinPointed.mk 1).vertex :=
  functorsOver.evalVertex (𝟙 _) p q (FinPointed.mk 1).vertex x

/-- Evaluation at a color is the underlying functor on colors followed by evaluation. -/
lemma evalColor_def (x : (fiber p (FinPointed.mk 1).vertex : SSet) _⦋0⦌) :
    evalColor p q x = underlying p q ≫ evalAt x _ := by
  rw [evalColor, functorsOver.evalVertex_def, underlying_def, Category.assoc]

section

variable {p q r}

/-- On vertices, evaluation at a color evaluates the map of `∞`-operads at that color:
`SSet.InfinityOperad.functorsOver.coe_evalVertex_app` at `⟨1⟩`, through `functors.obj₀Equiv`. -/
lemma coe_evalColor_app (x : (fiber p (FinPointed.mk 1).vertex : SSet) _⦋0⦌)
    (f : (functors p q : SSet) _⦋0⦌) :
    dsimp% ((evalColor p q x).app _ f).val = (obj₀Equiv f).hom.app _ x.val := by
  rw [obj₀Equiv_apply_hom, ← functorsOver.obj₀Equiv_apply_hom]
  exact functorsOver.coe_evalVertex_app _ x f

/-- The value of a map of `∞`-operads at a color is the vertex of the fiber over `⟨1⟩` given by the
image of that color. -/
lemma evalColor_app_eq_basePoint (x : (fiber p (FinPointed.mk 1).vertex : SSet) _⦋0⦌)
    (f : (functors p q : SSet) _⦋0⦌) :
    (evalColor p q x).app _ f =
      fiber.basePoint q (((obj₀Equiv f).app_hom_app x.val).trans (fiber.app_coe_obj₀ p x)) :=
  Subtype.ext ((coe_evalColor_app x f).trans (fiber.coe_basePoint q _).symm)

/-- Evaluating a composite of maps of `∞`-operads at a color evaluates the second map at the
value of the first. -/
@[simp]
lemma evalColor_comp_app (x : (fiber p (FinPointed.mk 1).vertex : SSet) _⦋0⦌)
    (f : (functors p q : SSet) _⦋0⦌) (g : (functors q r : SSet) _⦋0⦌) :
    dsimp% (evalColor p r x).app _ ((comp p q r).app _ (f, g)) =
      (evalColor q r ((evalColor p q x).app _ f)).app _ g := by
  apply Subtype.ext
  rw [coe_evalColor_app, coe_evalColor_app, coe_evalColor_app, obj₀Equiv_comp_app, Hom.comp_hom,
    NatTrans.comp_app, ConcreteCategory.comp_apply]

variable (p) in
/-- Evaluation at a color commutes with postcomposition: it carries postcomposition with `F` to the
underlying functor of `F` on colors. -/
@[reassoc (attr := simp)]
lemma map_evalColor (F : Hom q r) (x : (fiber p (FinPointed.mk 1).vertex : SSet) _⦋0⦌) :
    map p F ≫ evalColor p r x = evalColor p q x ≫ F.underlying := by
  have h : ((HomOver.equivHom q r).symm F).fiberMap (FinPointed.mk 1).vertex = F.underlying := by
    rw [← cancel_mono (fiber r _).ι, fiber.map_ι, fiber.map_ι, HomOver.equivHom_symm_apply_hom]
  rw [map, functorsOver.map_evalVertex, h]

end

/-! ### Left fibrations and isomorphisms as targets -/

/-- When `q` is a left fibration, every relative functor is a map of `∞`-operads: every edge of
a left fibration is coCartesian. -/
@[simp]
lemma eq_top_of_leftFibration [LeftFibration q] : functors p q = ⊤ := by
  rw [functors_eq_fullEnhancedSubcategory]
  exact top_unique ((le_fullEnhancedSubcategory_iff _ _).2 fun _ _ _ _ _ _ _ ↦
    Edge.isCoCartesian_of_leftFibration _ _)

/-- **Algebras in the terminal symmetric monoidal quasicategory.** When `q` is an isomorphism onto
`N(Fin_*)`, the algebras over any `p` with values in `q` form a terminal simplicial set. -/
noncomputable def isTerminalOfIsIso [IsIso q] : Limits.IsTerminal (functors p q : SSet) :=
  functorsOver.isTerminalOfIsIso fun _ _ _ _ _ ↦ Edge.isCoCartesian_of_isIso _ _

end functors

end SSet.InfinityOperad
