/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Functor.TwoSquare
public import Mathlib.CategoryTheory.Monoidal.Closed.Basic
public import Mathlib.CategoryTheory.Monoidal.Braided.Reflection
public import TauCeti.CategoryTheory.Adjunction.Mates
public import TauCeti.CategoryTheory.Monoidal.Functor
-- Non-public: the invertibility of whiskered two-squares, the mate through the identity adjunctions
-- and the invertibility of precomposing an internal Hom with an isomorphism are used only inside
-- the proofs of the declarations below.
import TauCeti.CategoryTheory.Functor.TwoSquare
import TauCeti.CategoryTheory.Monoidal.Closed.Basic

/-!
# Internal Hom comparison for monoidal functors

A lax monoidal functor `F : C ⥤ D` has a canonical comparison morphism whenever
`A` and `F.obj A` are closed:

`F.obj (A ⟶[C] B) ⟶ (F.obj A ⟶[D] F.obj B)`.

It is the mate, under the two tensor--Hom adjunctions, of the tensorator
`F.obj A ⊗ F.obj B ⟶ F.obj (A ⊗ B)`. This file packages the comparison as a natural
transformation in `B`, characterizes it by evaluation and coevaluation, and proves its
contravariant naturality in `A`. These formulas allow closed-structure comparisons to be used
without unfolding the mates construction. The comparison also preserves the enriched units
and compositions of `MonoidalClosed.id` and `MonoidalClosed.comp`.

The construction generalizes Mathlib's Cartesian-closed `CategoryTheory.expComparison`; its
definition and characteristic formulas follow the mate-based development in
`Mathlib.CategoryTheory.Monoidal.Closed.Functor`.

## Main declarations

* `CategoryTheory.Functor.ihomComparison`: the internal Hom comparison of a lax monoidal
  functor;
* `CategoryTheory.Functor.ihomComparison_ev`: its characteristic equation against evaluation;
* `CategoryTheory.Functor.whiskerLeft_ihomComparison_app_unit_comp_map_η_comp_ev`: the
  comparison of duals is compatible with evaluation when the functor also has an oplax structure;
* `CategoryTheory.Functor.ε_comp_map_ihom_id_comp_ihomComparison` and
  `CategoryTheory.Functor.μ_comp_map_ihom_comp_comp_ihomComparison`: preservation of enriched
  identities and composition;
* `CategoryTheory.Functor.ihomComparison_app_eq_curry`: its componentwise curry formula;
* `CategoryTheory.Functor.ihomComparison_isIso_of_tensor_comparison`: an explicit
  compatibility criterion which turns that formula into an isomorphism;
* `CategoryTheory.Functor.ihomComparison_unit_isIso`: invertibility at the tensor unit for a
  strong monoidal functor;
* `CategoryTheory.Functor.ihomComparison_isIso_of_iso`: transport of an invertible comparison
  along an isomorphism in its source object;
* `CategoryTheory.Functor.coev_ihomComparison`: its characteristic equation against
  coevaluation;
* `CategoryTheory.Functor.ihomComparison_whiskerLeft`: its naturality in the source of the
  internal Hom;
* `CategoryTheory.Functor.ihomComparison_comp`: the comparison of a composite of lax monoidal
  functors;
* `CategoryTheory.Monoidal.Reflective.ihomComparisonUnitIso`: the comparison with the internal
  Hom transported to a reflective subcategory;
* `CategoryTheory.Monoidal.Reflective.ihomComparison_app_eq_ihomComparisonUnitIso_inv`:
  identifies that comparison with the internal-Hom comparison of the reflective right adjoint,
  which is therefore invertible (`CategoryTheory.Monoidal.Reflective.isIso_ihomComparison`).
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Functor MonoidalCategory MonoidalClosed

namespace CategoryTheory.Functor

universe v₁ v₂ v₃ u₁ u₂ u₃

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
variable {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
variable (F : C ⥤ D) [F.LaxMonoidal]

/-- The canonical comparison from the image of an internal Hom to the internal Hom of the
images under a lax monoidal functor. It is natural in the target of the internal Hom. -/
def ihomComparison (A : C) [Closed A] [Closed (F.obj A)] :
    TwoSquare (ihom A) F F (ihom (F.obj A)) :=
  mateEquiv (ihom.adjunction A) (ihom.adjunction (F.obj A))
    (laxCommTensorLeft F A)

/-- Evaluation after the internal Hom comparison is the image of evaluation, preceded by the
tensorator. This equation characterizes `ihomComparison`. -/
@[reassoc (attr := simp)]
theorem ihomComparison_ev (A B : C) [Closed A] [Closed (F.obj A)] :
    F.obj A ◁ (ihomComparison F A).app B ≫
        (ihom.ev (F.obj A)).app (F.obj B) =
      Functor.LaxMonoidal.μ F A ((ihom A).obj B) ≫ F.map ((ihom.ev A).app B) := by
  -- The mate lemma uses the square component, tensorLeft.map, and adjunction counits.
  -- Rewrite the tensorator first; the remaining terms match definitionally.
  rw [← laxCommTensorLeft_app F A ((ihom A).obj B)]
  change (tensorLeft (F.obj A)).map ((ihomComparison F A).app B) ≫
      (ihom.adjunction (F.obj A)).counit.app (F.obj B) =
    (laxCommTensorLeft F A).app ((ihom A).obj B) ≫
      F.map ((ihom.adjunction A).counit.app B)
  exact mateEquiv_counit (ihom.adjunction A) (ihom.adjunction (F.obj A))
    (laxCommTensorLeft F A) B

variable [F.OplaxMonoidal] in
/-- The comparison `F.obj (Y ⟶[C] 𝟙_ C) ⟶ (F.obj Y ⟶[D] 𝟙_ D)` of the duals is compatible with
evaluation: evaluating after it is the image of the evaluation of `Y`, preceded by the tensor
comparison and followed by the oplax unit comparison. -/
@[reassoc]
theorem whiskerLeft_ihomComparison_app_unit_comp_map_η_comp_ev (Y : C) [Closed Y]
    [Closed (F.obj Y)] :
    F.obj Y ◁
        ((F.ihomComparison Y).app (𝟙_ C) ≫ (ihom (F.obj Y)).map (OplaxMonoidal.η F)) ≫
        (ihom.ev (F.obj Y)).app (𝟙_ D) =
      LaxMonoidal.μ F Y (Y ⟶[C] 𝟙_ C) ≫ F.map ((ihom.ev Y).app (𝟙_ C)) ≫ OplaxMonoidal.η F := by
  simp

/-- The image of coevaluation followed by the internal Hom comparison is coevaluation followed
by the internal Hom of the tensorator. -/
@[reassoc (attr := simp)]
theorem coev_ihomComparison (A B : C) [Closed A] [Closed (F.obj A)] :
    F.map ((ihom.coev A).app B) ≫
        (ihomComparison F A).app (A ⊗ B) =
      (ihom.coev (F.obj A)).app (F.obj B) ≫
        (ihom (F.obj A)).map (Functor.LaxMonoidal.μ F A B) := by
  -- The mate lemma uses the square component, tensorLeft.obj, and adjunction units.
  -- Rewrite the tensorator first; the remaining terms match definitionally.
  rw [← laxCommTensorLeft_app F A B]
  change F.map ((ihom.adjunction A).unit.app B) ≫
      (ihomComparison F A).app ((tensorLeft A).obj B) =
    (ihom.adjunction (F.obj A)).unit.app (F.obj ((𝟭 C).obj B)) ≫
      (ihom (F.obj A)).map ((laxCommTensorLeft F A).app ((𝟭 C).obj B))
  exact unit_mateEquiv (ihom.adjunction A) (ihom.adjunction (F.obj A))
    (laxCommTensorLeft F A) B

/-- Uncurrying the internal Hom comparison gives the tensorator followed by the image of
evaluation. -/
@[simp]
theorem uncurry_ihomComparison (A B : C) [Closed A] [Closed (F.obj A)] :
    MonoidalClosed.uncurry ((ihomComparison F A).app B) =
      Functor.LaxMonoidal.μ F A ((ihom A).obj B) ≫ F.map ((ihom.ev A).app B) := by
  rw [uncurry_eq, ihomComparison_ev]

open LaxMonoidal in
/-- The uncurrying of the image of a morphism followed by the internal Hom comparison is the
tensorator followed by the image of the uncurried morphism. -/
theorem uncurry_map_comp_ihomComparison (A B X : C) [Closed A] [Closed (F.obj A)]
    (g : X ⟶ (ihom A).obj B) :
    MonoidalClosed.uncurry (F.map g ≫ (F.ihomComparison A).app B) =
      μ F A X ≫ F.map (MonoidalClosed.uncurry g) := by
  rw [uncurry_natural_left, uncurry_ihomComparison, μ_natural_right_assoc, ← F.map_comp,
    ← uncurry_eq]

open LaxMonoidal in
/-- The internal-Hom comparison carries the image of the enriched identity to the enriched
identity, using the lax monoidal unit map. -/
@[reassoc (attr := simp)]
theorem ε_comp_map_ihom_id_comp_ihomComparison (A : C) [Closed A] [Closed (F.obj A)] :
    ε F ≫ F.map (MonoidalClosed.id A) ≫ (F.ihomComparison A).app A =
      MonoidalClosed.id (F.obj A) := by
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_map_comp_ihomComparison]
  simp only [MonoidalClosed.id_eq, uncurry_curry, right_unitality]

open LaxMonoidal in
/-- The internal-Hom comparison carries the image of enriched composition to enriched
composition, using the lax monoidal tensor map. -/
@[reassoc (attr := simp)]
theorem μ_comp_map_ihom_comp_comp_ihomComparison (A B E : C)
    [Closed A] [Closed B] [Closed (F.obj A)] [Closed (F.obj B)] :
    μ F ((ihom A).obj B) ((ihom B).obj E) ≫ F.map (MonoidalClosed.comp A B E) ≫
        (F.ihomComparison A).app E =
      ((F.ihomComparison A).app B ⊗ₘ (F.ihomComparison B).app E) ≫
        MonoidalClosed.comp (F.obj A) (F.obj B) (F.obj E) := by
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_map_comp_ihomComparison, uncurry_natural_left]
  simp only [comp_eq, uncurry_curry, compTranspose_eq, F.map_comp]
  -- Use associativity and naturality of the tensorator on the source composite.
  rw [associativity_inv_assoc, ← μ_natural_left_assoc]
  dsimp only [Functor.id_obj]
  have hα := associator_inv_naturality_assoc (𝟙 (F.obj A))
    ((F.ihomComparison A).app B) ((F.ihomComparison B).app E)
    ((ihom.ev (F.obj A)).app (F.obj B) ▷ _ ≫ (ihom.ev (F.obj B)).app (F.obj E))
  dsimp only [Functor.comp_obj] at hα
  rw [← id_tensorHom (F.obj A), hα, tensorHom_comp_whiskerRight_assoc,
    id_tensorHom, tensorHom_def_assoc]
  dsimp only [Functor.id_obj]
  simp only [ihomComparison_ev, comp_whiskerRight_assoc]

/-- Each component of the internal Hom comparison is the curry of the tensorator followed by
the image of evaluation. -/
theorem ihomComparison_app_eq_curry (A B : C) [Closed A] [Closed (F.obj A)] :
    (ihomComparison F A).app B =
      MonoidalClosed.curry (Functor.LaxMonoidal.μ F A ((ihom A).obj B) ≫
        F.map ((ihom.ev A).app B)) := by
  rw [← uncurry_ihomComparison F A B, curry_uncurry]

/-- The internal Hom comparison of a composite of lax monoidal functors is the image of the
comparison of the first functor followed by the comparison of the second. -/
theorem ihomComparison_comp {E : Type u₃} [Category.{v₃} E] [MonoidalCategory E] [MonoidalClosed E]
    (G : D ⥤ E) [G.LaxMonoidal] (A B : C) [Closed A] [Closed (F.obj A)] :
    ((F ⋙ G).ihomComparison A).app B =
      G.map ((F.ihomComparison A).app B) ≫
        (G.ihomComparison (F.obj A)).app (F.obj B) := by
  apply uncurry_injective
  rw [uncurry_ihomComparison, uncurry_eq, MonoidalCategory.whiskerLeft_comp_assoc]
  dsimp only [Functor.comp_obj]
  rw [ihomComparison_ev, LaxMonoidal.μ_natural_right_assoc, ← G.map_comp, ihomComparison_ev,
    LaxMonoidal.comp_μ, Functor.comp_map, Category.assoc, G.map_comp]

/-- The internal Hom comparison is contravariantly natural in the source of the internal Hom. -/
theorem ihomComparison_whiskerLeft {A A' : C} [Closed A] [Closed A']
    [Closed (F.obj A)] [Closed (F.obj A')] (f : A' ⟶ A) :
    (ihomComparison F A).whiskerBottom (pre (F.map f)) =
      (ihomComparison F A').whiskerTop (pre f) := by
  unfold ihomComparison pre
  -- Across the mate bijection, the claim is that the tensorator square of `A'` whiskered on its
  -- left side by `f` agrees with that of `A` whiskered on its right side by `F.map f`.
  refine (((ihom.adjunction A).whiskerLeft_eq_whiskerRight_iff_mateEquiv
    (ihom.adjunction A') (ihom.adjunction (F.obj A')) (ihom.adjunction (F.obj A))).1 ?_).symm
  ext B
  simp only [Functor.comp_obj, curriedTensor_obj_obj, TwoSquare.whiskerLeft_app,
    TwoSquare.whiskerRight_app, curriedTensor_map_app, laxCommTensorLeft_app]
  rw [Functor.LaxMonoidal.μ_natural_left]

/-- The internal Hom comparison commutes with precomposition at each target object. -/
@[reassoc]
theorem map_pre_app_comp_ihomComparison_app {A A' : C} [Closed A] [Closed A']
    [Closed (F.obj A)] [Closed (F.obj A')] (f : A' ⟶ A) (B : C) :
    F.map ((pre f).app B) ≫ (F.ihomComparison A').app B =
      (F.ihomComparison A).app B ≫ (pre (F.map f)).app (F.obj B) := by
  simpa only [TwoSquare.whiskerTop_app, TwoSquare.whiskerBottom_app] using
    congrArg (fun s ↦ s.app B) (F.ihomComparison_whiskerLeft f).symm

/-- A lax monoidal functor to a braided monoidal closed category sends internal-Hom precomposition
`(A ⟶[C] B) ⟶ (A' ⟶[C] B)` by an arrow `f : A' ⟶ A` with epimorphic image to a monomorphism,
provided the component at `B` of the internal-Hom comparison for `A` is monic. -/
theorem mono_map_pre_app [BraidedCategory D] [MonoidalClosed D]
    {A A' : C} [Closed A] [Closed A'] (f : A' ⟶ A) [Epi (F.map f)] (B : C)
    [Mono ((F.ihomComparison A).app B)] : Mono (F.map ((pre f).app B)) :=
  mono_of_mono_fac (F.map_pre_app_comp_ihomComparison_app f B)

section InternalHomComparison

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
variable {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]

/-- If target comparisons to a common object `T` are compatible with the image of the
source tensor comparison, then the internal Hom comparison for `A` is an isomorphism at `B`.

The hypothesis is the evaluation equation for the transported target comparison.  It is
the precise compatibility needed when a functor transports a chosen duality structure; it
is not supplied by arbitrary closed objects alone.  The common target `T` is arbitrary.  When
`A` has a left dual `X` and `F` is strong monoidal, the natural choice is `F.obj X ⊗ F.obj B`:
both internal Homs are tensor products with the left dual, and the comparison on the source
side goes through the inverse of the tensorator at `X` and `B`. -/
theorem ihomComparison_isIso_of_tensor_comparison
    (F : C ⥤ D) [F.LaxMonoidal] (A B : C) [Closed A] [Closed (F.obj A)] {T : D}
    (t : (ihom (F.obj A)).obj (F.obj B) ≅ T)
    (g : F.obj ((ihom A).obj B) ≅ T)
    (hcompat :
      (MonoidalCategoryStruct.whiskerLeft (F.obj A) g.hom) ≫
          (MonoidalCategoryStruct.whiskerLeft (F.obj A) t.inv) ≫
            (ihom.ev (F.obj A)).app (F.obj B) =
        Functor.LaxMonoidal.μ F A ((ihom A).obj B) ≫
          F.map ((ihom.ev A).app B)) :
    IsIso ((ihomComparison F A).app B) := by
  let γ : F.obj ((ihom A).obj B) ≅ (ihom (F.obj A)).obj (F.obj B) :=
    g.trans t.symm
  have hγ : IsIso γ.hom := by
    dsimp [γ]
    infer_instance
  let α : F.obj ((ihom A).obj B) ⟶ (ihom (F.obj A)).obj (F.obj B) := by
    simpa only [Functor.comp_obj] using (ihomComparison F A).app B
  have hγeq : γ.hom = MonoidalClosed.curry
      (Functor.LaxMonoidal.μ F A ((ihom A).obj B) ≫
        F.map ((ihom.ev A).app B)) := by
    have h : MonoidalClosed.uncurry γ.hom =
        MonoidalClosed.uncurry (MonoidalClosed.curry
          (Functor.LaxMonoidal.μ F A ((ihom A).obj B) ≫
            F.map ((ihom.ev A).app B))) := by
      dsimp [γ]
      rw [MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry]
      rw [MonoidalCategory.whiskerLeft_comp]
      simpa only [Category.assoc, Functor.id_obj] using hcompat
    exact MonoidalClosed.uncurry_injective h
  have hαeq : α = MonoidalClosed.curry
      (Functor.LaxMonoidal.μ F A ((ihom A).obj B) ≫
        F.map ((ihom.ev A).app B)) := by
    dsimp [α]
    rw [ihomComparison_app_eq_curry]
  have hα : IsIso α := by
    rw [hαeq, ← hγeq]
    exact hγ
  simpa only [α, Functor.comp_obj] using hα

/-- A strong monoidal functor preserves the internal-Hom comparison at the tensor unit. -/
theorem ihomComparison_unit_isIso (F : C ⥤ D) [F.Monoidal]
    [Closed (𝟙_ C)] [Closed (F.obj (𝟙_ C))] :
    IsIso (F.ihomComparison (𝟙_ C)) := by
  -- Compare the two tensor--Hom adjunctions with identity adjunctions using the
  -- left-unitors.  The remaining tensorator is a strong monoidal natural isomorphism.
  let adjC :
      CategoryTheory.MonoidalCategory.tensorLeft (C := C) (𝟙_ C) ⊣ ihom (𝟙_ C) :=
    ihom.adjunction (𝟙_ C)
  let adjD :
      CategoryTheory.MonoidalCategory.tensorLeft (C := D) (F.obj (𝟙_ C)) ⊣
        CategoryTheory.ihom (C := D) (F.obj (𝟙_ C)) :=
    ihom.adjunction (F.obj (𝟙_ C))
  let adjIC : (𝟭 C) ⊣ (𝟭 C) := Adjunction.id
  let adjID : (𝟭 D) ⊣ (𝟭 D) := Adjunction.id
  let qC : (𝟭 C) ≅ CategoryTheory.MonoidalCategory.tensorLeft (C := C) (𝟙_ C) :=
    (MonoidalCategory.leftUnitorNatIso C).symm
  let eD : (𝟙_ D : D) ≅ F.obj (𝟙_ C) := Functor.Monoidal.εIso F
  let qD : (𝟭 D) ≅
      CategoryTheory.MonoidalCategory.tensorLeft (C := D) (F.obj (𝟙_ C)) :=
    (MonoidalCategory.leftUnitorNatIso D).symm.trans
      (Functor.mapIso (CategoryTheory.MonoidalCategory.tensoringLeft D) eD)
  let S : CategoryTheory.TwoSquare F
      (CategoryTheory.MonoidalCategory.tensorLeft (C := C) (𝟙_ C))
      (CategoryTheory.MonoidalCategory.tensorLeft (C := D) (F.obj (𝟙_ C))) F :=
    laxCommTensorLeft F (𝟙_ C)
  let S0 := S.whiskerRight (R := 𝟭 D) qD.hom
  let S1 := S0.whiskerLeft (L' := 𝟭 C) qC.symm.hom
  let m0 := mateEquiv adjIC adjID S1
  let m1 := mateEquiv adjC adjID S0
  let m2 := mateEquiv adjC adjD S
  let cC := conjugateEquiv adjIC adjC qC.symm.hom
  let cD := conjugateEquiv adjD adjID qD.hom
  have hleft := conjugateEquiv_mateEquiv_vcomp adjIC adjC adjID qC.symm.hom S0
  have hright := mateEquiv_conjugateEquiv_vcomp adjC adjD adjID S qD.hom
  have hS : IsIso S := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro X
    dsimp only [S]
    rw [laxCommTensorLeft_app]
    exact (Functor.Monoidal.μIso F (𝟙_ C) X).isIso_hom
  -- The whiskered square is a composite of the unitors and the tensorator.
  have hS1 : IsIso S1 := by
    dsimp [S1, S0, TwoSquare.whiskerLeft, TwoSquare.whiskerRight]
    infer_instance
  have hm0 : IsIso m0 := by simpa only [m0, adjIC, adjID, mateEquiv_adjunction_id] using hS1
  have hcC : IsIso cC := conjugateEquiv_iso adjIC adjC qC.symm.hom
  have hcD : IsIso cD := conjugateEquiv_iso adjD adjID qD.hom
  -- Conjugate the first identity mate back across the source unitor.
  have hm1 : IsIso m1 := by
    refine (TwoSquare.isIso_whiskerTop_iff m1 cC).mp ?_
    rw [← hleft]
    simpa only [m0, m1, cC, S1, mateEquiv_adjunction_id] using hm0
  -- Conjugate the target identity mate back across the target unitor and unit map.
  have hm2 : IsIso m2 := by
    refine (TwoSquare.isIso_whiskerBottom_iff m2 cD).mp ?_
    rw [← hright]
    simpa only [m1, m2, cD, S0] using hm1
  -- `ihomComparison` is by definition this mate of the tensorator under the two
  -- tensor--Hom adjunctions, so `m2` is the unit comparison once the local aliases
  -- are unfolded; that single unfolding is the only step identifying the two.
  simpa only [m2, adjC, adjD, S, ihomComparison] using hm2

/-- Transport invertibility of an internal-Hom comparison along an isomorphism in its source
object. -/
theorem ihomComparison_isIso_of_iso
    (F : C ⥤ D) [F.LaxMonoidal]
    {A A' : C} [Closed A] [Closed A'] [Closed (F.obj A)] [Closed (F.obj A')]
    (hA' : IsIso (F.ihomComparison A'))
    (e : A ≅ A') :
    IsIso (F.ihomComparison A) := by
  -- Naturality in the source transports invertibility from `A'` to `A` across `e`.
  have hnat := ihomComparison_whiskerLeft (F := F) (A := A') (A' := A) e.hom
  have hL : IsIso ((F.ihomComparison A').whiskerBottom
      (MonoidalClosed.pre (F.map e.hom))) :=
    (TwoSquare.isIso_whiskerBottom_iff _ _).mpr hA'
  have hR : IsIso ((F.ihomComparison A).whiskerTop
      (MonoidalClosed.pre e.hom)) := by
    rw [← hnat]
    exact hL
  exact (TwoSquare.isIso_whiskerTop_iff _ _).mp hR

end InternalHomComparison


end CategoryTheory.Functor

namespace CategoryTheory.Monoidal.Reflective

open CategoryTheory.Functor

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C]
variable {D : Type u₂} [Category.{v₂} D]
variable [MonoidalCategory D] [SymmetricCategory D] [MonoidalClosed D]
variable [MonoidalCategory C]
variable {L : D ⥤ C} [L.Monoidal] {R : C ⥤ D} [R.Faithful] [R.Full]

/-- The unit isomorphism comparing the internal Hom transported to a reflective subcategory with
the ambient internal Hom. -/
def ihomComparisonUnitIso (adj : L ⊣ R) (A : C) :
    letI : MonoidalClosed C := monoidalClosed adj
    𝟭 C ⋙ (R ⋙ ihom (R.obj A)) ≅ ihom A ⋙ R :=
  NatIso.ofComponents (fun X ↦ @asIso _ _ _ _
    (adj.unit.app ((ihom (R.obj A)).obj (R.obj X)))
    (instIsIsoAppUnitObjIhom adj X (R.obj A))) (fun {X Y} f ↦ by
      exact adj.unit.naturality ((ihom (R.obj A)).map (R.map f)))

/-- Day reflection constructs `ihom.adjunction` by `restrictFullyFaithful`. The tensor comparison
in Mathlib's construction uses `μIso.inv`, which is the oplax tensorator. -/
private theorem ihomAdjunction_eq_restrictFullyFaithful (adj : L ⊣ R) (A : C)
    (comm₁ : R ⋙ tensorLeft (R.obj A) ⋙ L ≅ tensorLeft A ⋙ 𝟭 C)
    (hcomm₁ : ∀ X, comm₁.hom.app X = Functor.OplaxMonoidal.δ L (R.obj A) (R.obj X) ≫
      (adj.counit.app A ⊗ₘ adj.counit.app X)) :
    letI : MonoidalClosed C := monoidalClosed adj
    ihom.adjunction A = ((ihom.adjunction (R.obj A)).comp adj).restrictFullyFaithful
      (Functor.FullyFaithful.ofFullyFaithful R) (Functor.FullyFaithful.id _)
      comm₁ (ihomComparisonUnitIso adj A) := by
  let _ : MonoidalClosed C := monoidalClosed adj
  -- Unfold the Day-reflection adjunction to compare its tensor isomorphism with `comm₁`.
  change ((ihom.adjunction (R.obj A)).comp adj).restrictFullyFaithful
    (Functor.FullyFaithful.ofFullyFaithful R) (Functor.FullyFaithful.id _) _ _ = _
  congr 1
  ext X
  simp only [hcomm₁, NatIso.ofComponents_hom_app, Iso.trans_hom, Iso.symm_hom,
    Monoidal.μIso_inv, asIso_hom]

/-- For the closed structure supplied by Day reflection, the internal-Hom comparison of the
reflective right adjoint is the inverse of the adjunction unit. -/
theorem ihomComparison_app_eq_ihomComparisonUnitIso_inv (adj : L ⊣ R) (A B : C) :
    letI : MonoidalClosed C := monoidalClosed adj
    letI : R.LaxMonoidal := adj.rightAdjointLaxMonoidal
    (R.ihomComparison A).app B = (ihomComparisonUnitIso adj A).inv.app B := by
  let _ : MonoidalClosed C := monoidalClosed adj
  let _ : R.LaxMonoidal := adj.rightAdjointLaxMonoidal
  apply uncurry_injective
  rw [CategoryTheory.Functor.uncurry_ihomComparison]
  let comm₁ : R ⋙ tensorLeft (R.obj A) ⋙ L ≅ tensorLeft A ⋙ 𝟭 C :=
    NatIso.ofComponents (fun X ↦ (adj.tensorIsoOfIsIsoCounit A X).symm) (fun f ↦ by
      dsimp only [Functor.comp_map, curriedTensor_obj_map, Functor.id_map, Iso.symm_hom]
      simpa only [Functor.map_id, id_tensorHom] using
        adj.tensorIsoOfIsIsoCounit_inv_naturality (𝟙 A) f)
  have hcomm₁ (X : C) : comm₁.hom.app X = Functor.OplaxMonoidal.δ L (R.obj A) (R.obj X) ≫
      (adj.counit.app A ⊗ₘ adj.counit.app X) := by
    simp only [comm₁, NatIso.ofComponents_hom_app, Iso.symm_hom,
      adj.tensorIsoOfIsIsoCounit_inv, Monoidal.inv_μ]
  have hc := Adjunction.map_restrictFullyFaithful_counit_app
    ((ihom.adjunction (R.obj A)).comp adj)
    (Functor.FullyFaithful.ofFullyFaithful R)
    (Functor.FullyFaithful.id _) comm₁ (ihomComparisonUnitIso adj A) B
  dsimp only [Functor.id_map, Functor.id_obj] at hc
  rw [uncurry_eq, Adjunction.rightAdjointLaxMonoidal_μ, Adjunction.homEquiv_unit,
    ← ihom.ihom_adjunction_counit A, ihomAdjunction_eq_restrictFullyFaithful adj A comm₁ hcomm₁,
    hc, R.map_comp, R.map_comp]
  slice_lhs 2 4 =>
    rw [← R.map_comp, ← R.map_comp, ← Category.assoc, ← hcomm₁, comm₁.hom_inv_id_app]
    simp only [Functor.comp_obj, curriedTensor_obj_obj, R.map_id]
  rw [Category.id_comp (R.map _)]
  rw [R.map_comp, Adjunction.comp_counit_app, R.map_comp, Functor.comp_map, curriedTensor_obj_map,
    ihom.ihom_adjunction_counit, adj.unit_naturality_assoc, adj.unit_naturality_assoc,
    adj.right_triangle_components, Category.comp_id]

/-- For the closed structure supplied by Day reflection, the internal-Hom comparison of the
reflective right adjoint is an isomorphism: the internal Hom of the reflective subcategory is
computed in the ambient category. -/
theorem isIso_ihomComparison (adj : L ⊣ R) (A : C) :
    letI : MonoidalClosed C := monoidalClosed adj
    letI : R.LaxMonoidal := adj.rightAdjointLaxMonoidal
    IsIso (R.ihomComparison A) := by
  let _ : MonoidalClosed C := monoidalClosed adj
  let _ : R.LaxMonoidal := adj.rightAdjointLaxMonoidal
  rw [NatTrans.isIso_iff_isIso_app]
  intro B
  rw [ihomComparison_app_eq_ihomComparisonUnitIso_inv]
  infer_instance

end CategoryTheory.Monoidal.Reflective
