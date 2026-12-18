/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.RightFibration
public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Functors
public import TauCeti.AlgebraicTopology.Quasicategory.InfinityOperad.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.WeaklyContractible

/-!
# The relative functor quasicategory of maps of infinity-operads

For maps to `N(Fin_*)`, restrict the relative functor complex to the full subcategory
on the maps of infinity-operads. These preserve coCartesian edges over inert maps.
For symmetric monoidal quasicategories this gives the quasicategory of lax symmetric
monoidal functors.

The comparison from functors preserving all coCartesian edges is fully faithful.
Composition, the identity and evaluation at the fiber over `⟨1⟩` are simplicial.
On vertices these operations recover the corresponding operations on
`SSet.InfinityOperad.Hom`.

Evaluation at a color `x` of `p`, a vertex of the fiber of `p` over `⟨1⟩`, is the simplicial map
`SSet.InfinityOperad.functors.evalColor p q x` to the fiber of `q` over `⟨1⟩`; it is compatible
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

/-- The full subcategory of relative functors spanned by the maps of infinity-operads. -/
def functors : (ihomOver q p : SSet).Subcomplex :=
  (ihomOver q p : SSet).fullEnhancedSubcategory fun f ↦
    ∀ ⦃x y : X _⦋0⦌⦄ (e : Edge x y), e.IsCoCartesian p → FinPointed.inert (e.map p).edge.hom →
      (e.map (ihomOver.obj₀Equiv f).val).IsCoCartesian q

/-- The full-subcategory presentation of the relative functors of infinity-operads. -/
lemma functors_eq_fullEnhancedSubcategory :
    functors p q = (ihomOver q p : SSet).fullEnhancedSubcategory
      (fun f ↦ ∀ ⦃x y : X _⦋0⦌⦄ (e : Edge x y), e.IsCoCartesian p →
        FinPointed.inert (e.map p).edge.hom →
        (e.map (ihomOver.obj₀Equiv f).val).IsCoCartesian q) :=
  (rfl)

namespace functors

variable {p q r s}

/-- A vertex lies in the subcategory precisely if the relative map preserves
coCartesian lifts of inert morphisms. -/
@[simp]
lemma mem_obj₀_iff (f : (ihomOver q p : SSet) _⦋0⦌) :
    f ∈ (functors p q).obj (op ⦋0⦌) ↔
      ∀ ⦃x y : X _⦋0⦌⦄ (e : Edge x y), e.IsCoCartesian p → FinPointed.inert (e.map p).edge.hom →
        (e.map (ihomOver.obj₀Equiv f).val).IsCoCartesian q := by
  rw [functors_eq_fullEnhancedSubcategory, mem_fullEnhancedSubcategory_obj_zero_iff]

/-- An arbitrary simplex belongs exactly when each vertex preserves coCartesian
lifts of inert morphisms. -/
@[simp low]
lemma mem_obj_iff {n : ℕ} (f : (ihomOver q p : SSet) _⦋n⦌) :
    f ∈ (functors p q).obj (op ⦋n⦌) ↔
      ∀ (i : Fin (n + 1)) ⦃x y : X _⦋0⦌⦄ (e : Edge x y), e.IsCoCartesian p →
        FinPointed.inert (e.map p).edge.hom →
        (e.map (ihomOver.obj₀Equiv ((ihomOver q p : SSet).map
          (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op f)).val).IsCoCartesian q := by
  rw [functors_eq_fullEnhancedSubcategory, mem_fullEnhancedSubcategory_obj_iff_forall_fin]

/-- Identify the vertices with the existing bundled maps of infinity-operads. -/
def obj₀Equiv : (functors p q : SSet) _⦋0⦌ ≃ Hom p q where
  toFun f := ⟨_, (ihomOver.obj₀Equiv f.val).property,
    fun e he hi ↦ (mem_obj₀_iff f.val).1 f.property e he hi⟩
  invFun F := ⟨ihomOver.obj₀Equiv.symm ⟨F.hom, F.hom_comp⟩, (mem_obj₀_iff _).2 (by
    rw [Equiv.apply_symm_apply]
    exact fun _ _ e ↦ F.isCoCartesian_map e)⟩
  left_inv f := Subtype.ext (ihomOver.obj₀Equiv.symm_apply_apply _)
  right_inv F := Hom.ext (congrArg Subtype.val
    (ihomOver.obj₀Equiv.apply_symm_apply ⟨F.hom, F.hom_comp⟩))

@[simp]
lemma obj₀Equiv_apply_hom (f : (functors p q : SSet) _⦋0⦌) :
    dsimp% (obj₀Equiv f).hom = (ihomOver.obj₀Equiv f.val).val := by
  unfold obj₀Equiv
  rfl

@[simp]
lemma obj₀Equiv_symm_val (F : Hom p q) :
    dsimp% (obj₀Equiv.symm F).val = ihomOver.obj₀Equiv.symm ⟨F.hom, F.hom_comp⟩ := by
  unfold obj₀Equiv
  rfl

/-- A relative family factors through operad maps exactly when each of its vertices
is the underlying relative map of such a map. -/
lemma range_le_iff {P : SSet.{u}} (f : P ⟶ ihomOver q p) :
    Subcomplex.range f ≤ functors p q ↔
      ∀ a : P _⦋0⦌, ∃ F : Hom p q, F.hom = (ihomOver.obj₀Equiv (f.app _ a)).val := by
  constructor
  · intro h a
    exact ⟨obj₀Equiv ((Subcomplex.lift f h).app _ a), rfl⟩
  · intro h
    refine (range_le_fullEnhancedSubcategory_iff _ _).2 fun a ↦ ?_
    obtain ⟨F, hF⟩ := h a
    rw [← hF]
    exact fun _ _ e ↦ F.isCoCartesian_map e

instance isFullyFaithful_ι : IsFullyFaithful (functors p q).ι :=
  inferInstanceAs (IsFullyFaithful ((ihomOver q p : SSet).fullEnhancedSubcategory _).ι)

instance innerFibration_ι : InnerFibration (functors p q).ι :=
  inferInstanceAs (InnerFibration ((ihomOver q p : SSet).fullEnhancedSubcategory _).ι)

instance quasicategory [Quasicategory (ihomOver q p : SSet)] :
    Quasicategory (functors p q : SSet) :=
  inferInstanceAs (Quasicategory ((ihomOver q p : SSet).fullEnhancedSubcategory _ : SSet))

variable (p q r s)

/-- Every functor preserving all coCartesian edges is a map of infinity-operads. -/
lemma coCartesianFunctors_le : coCartesianFunctors p q ≤ functors p q :=
  (le_fullEnhancedSubcategory_iff _ _).2 fun f hf _ _ e he _ ↦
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

/-- The unit of the relative functor complex of operad maps. -/
def id : 𝟙_ SSet.{u} ⟶ functors p p :=
  coCartesianFunctors.id p ≫ ofCoCartesian p p

@[reassoc (attr := simp)]
lemma id_ι : id p ≫ (functors p p).ι = ihomOver.id p := by
  simp [id]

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
    dsimp% obj₀Equiv ((id p).app _ a) = Hom.id p := by
  apply Hom.ext
  rw [obj₀Equiv_apply_hom, Hom.id_hom, ← ihomOver.obj₀Equiv_id_app_coe p a, ← id_ι]
  rfl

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
    (λ_ (functors p q : SSet)).inv ≫ id p ▷ _ ≫ comp p p q = 𝟙 _ := by
  apply (cancel_mono (functors p q).ι).1
  simp only [Category.assoc, comp_ι, whiskerRight_comp_tensorHom_assoc, id_ι,
    leftUnitor_inv_comp_tensorHom_assoc, ihomOver.id_comp, Category.comp_id, Category.id_comp]

/-- Right unit law for families of operad maps. -/
@[reassoc (attr := simp)]
lemma comp_id :
    (ρ_ (functors p q : SSet)).inv ≫ _ ◁ id q ≫ comp p q q = 𝟙 _ := by
  apply (cancel_mono (functors p q).ι).1
  simp only [Category.assoc, comp_ι, whiskerLeft_comp_tensorHom_assoc, id_ι,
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
  ihomOver.ihomObj₀Equiv_evalFiber_app _ f.val

/-- Underlying functors respect units simplicially. -/
@[reassoc (attr := simp)]
lemma id_underlying :
    id p ≫ underlying p p = MonoidalClosed.id (fiber p (FinPointed.mk 1).vertex : SSet) := by
  rw [underlying_def, id_ι_assoc, ihomOver.id_evalFiber]

/-- Underlying functors respect simplicial composition. -/
@[reassoc (attr := simp)]
lemma comp_underlying :
    comp p q r ≫ underlying p r =
      (underlying p q ⊗ₘ underlying q r) ≫ MonoidalClosed.comp
        (fiber p (FinPointed.mk 1).vertex : SSet) (fiber q (FinPointed.mk 1).vertex : SSet)
        (fiber r (FinPointed.mk 1).vertex : SSet) := by
  simp only [underlying_def, comp_ι_assoc, ihomOver.comp_evalFiber, tensorHom_comp_tensorHom_assoc]

/-! ### Evaluation at a color -/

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

section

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
  rw [coe_evalColor_app, coe_evalColor_app, coe_evalColor_app, obj₀Equiv_comp_app, Hom.comp_hom,
    NatTrans.comp_app, ConcreteCategory.comp_apply]

/-- Evaluating the identity map of `∞`-operads at a color gives that color. -/
@[simp]
lemma evalColor_id_app (x : (fiber p (FinPointed.mk 1).vertex : SSet) _⦋0⦌)
    (a : (𝟙_ SSet.{u}) _⦋0⦌) :
    dsimp% (evalColor p p x).app _ ((id p).app _ a) = x := by
  apply Subtype.ext
  simp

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
  (by rw [ihomOver_eq_fiber]; exact fiber.isTerminalOfIsIso _ _ :
    Limits.IsTerminal (ihomOver q p : SSet)).ofIso
      ((Subcomplex.topIso (ihomOver q p : SSet)).symm ≪≫
        eqToIso (by rw [eq_top_of_leftFibration]))

end functors

end SSet.InfinityOperad
