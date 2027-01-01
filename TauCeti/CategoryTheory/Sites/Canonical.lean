/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.EquivalenceRelation
public import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
public import Mathlib.CategoryTheory.Sites.Canonical
public import Mathlib.CategoryTheory.Sites.LocallySurjective
public import Mathlib.CategoryTheory.Sites.Over

/-!
# Sections and morphisms of represented sheaves

For a subcanonical topology `J` on `C`, the sheaf `J.uliftYoneda.obj X` represented by `X` has the
lifted morphisms `T ⟶ X` as its sections over `T`, and its restriction to the slice over `T` has
the lifted morphisms `U.left ⟶ X` as its sections over `U`
(`CategoryTheory.GrothendieckTopology.uliftYonedaOverObjEquiv`). A morphism of represented sheaves
acts on these sections by composition with the morphism of `C` it comes from, and the global
sections of the sheaf represented by `X` are the morphisms from a terminal object to `X`.
A jointly monic pair of morphisms of `C` stays jointly monic between the represented sheaves
(`CategoryTheory.GrothendieckTopology.jointlyMono₂_uliftYoneda_map`).

The morphism of represented sheaves induced by a morphism `q` is locally surjective if and only if
the singleton sieve of `q` is covering
(`CategoryTheory.Sheaf.isLocallySurjective_uliftYoneda_map_iff`).

Represented presheaves are separated, so morphisms into `X` that agree on a covering sieve are
equal (`CategoryTheory.GrothendieckTopology.hom_ext_of_mem`), and their restrictions to a slice
are sheaves for the induced topology
(`CategoryTheory.GrothendieckTopology.isSheaf_over_forget_op_comp_yoneda_obj`).

Conversely, for any topology `J`, let `Q` be a separated presheaf every section of which is locally
a pull-back of one section `c ∈ Q(Y)`. Let `π : Y ⟶ Z` be a covering arrow for which `Q` satisfies
the sheaf condition. Suppose that `Z` represents a sheaf, as it does if `J` is subcanonical, and
that `π` identifies two points of `Y` exactly when they have the same pull-back of `c`. Then `Z`
represents `Q`, and `π` corresponds to `c`
(`CategoryTheory.GrothendieckTopology.exists_representableBy_of_isSheafFor_singleton`). For the
injectivity in this statement it is enough that `Z` represents a separated presheaf: a section over
`Z` whose pull-backs distinguish the points that lift to `Y` distinguishes all points of `Z`
(`CategoryTheory.GrothendieckTopology.injective_map_op_of_generate_singleton_mem`).
-/

public section

open CategoryTheory Opposite Limits

universe w v u

namespace CategoryTheory.GrothendieckTopology

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} [J.Subcanonical]

/-- A morphism `F` of represented sheaves evaluates on a point `z : T ⟶ X` by composition with the
morphism `X ⟶ Y` it comes from. -/
lemma down_hom_app_up_eq_comp_preimage {X Y : C}
    (F : J.uliftYoneda.{w}.obj X ⟶ J.uliftYoneda.{w}.obj Y) {T : C} (z : T ⟶ X) :
    (F.hom.app (op T) (ULift.up z)).down = z ≫ J.fullyFaithfulUliftYoneda.preimage F := by
  conv_lhs => rw [← J.fullyFaithfulUliftYoneda.map_preimage F]
  rfl

variable (J) in
/-- The morphisms of represented sheaves induced by a jointly monic pair are jointly monic. -/
instance jointlyMono₂_uliftYoneda_map {R X Y : C} (p : R ⟶ X) (q : R ⟶ Y) [JointlyMono₂ p q] :
    JointlyMono₂ (J.uliftYoneda.{w}.map p) (J.uliftYoneda.{w}.map q) where
  right_cancellation F f g hp hq := by
    ext T x
    refine ULift.down_injective
      (JointlyMono₂.right_cancellation (p₁ := p) (p₂ := q) _ _ ?_ ?_)
    -- Sheaf composition evaluates pointwise. By definition, the underlying map of
    -- `J.uliftYoneda.map p` sends `z` to `ULift.up (z.down ≫ p)`, and likewise for `q`.
    · exact congrArg (fun k ↦ (k.hom.app T x).down) hp
    · exact congrArg (fun k ↦ (k.hom.app T x).down) hq

variable (J) in
/-- The sheaf represented by `X` has a global section if and only if there is a morphism from a
terminal object `T` to `X`. -/
lemma nonempty_sections_uliftYoneda_obj_iff {T : C} (hT : IsTerminal T) {X : C} :
    (J.uliftYoneda.{w}.obj X).obj.sections.Nonempty ↔ Nonempty (T ⟶ X) := by
  refine ⟨fun ⟨s, _⟩ ↦ ⟨(s (op T)).down⟩, fun ⟨x⟩ ↦ ?_⟩
  refine ⟨fun U ↦ ULift.up (hT.from (unop U) ≫ x), fun {U U'} f ↦ ?_⟩
  exact congrArg ULift.up (by simp [← Category.assoc, hT.comp_from])

variable (J) in
/-- The sections over `U` of the restriction `(J.uliftYoneda.obj X).over T` of the sheaf
represented by `X` to the slice over `T` are the morphisms `U.left ⟶ X`. -/
def uliftYonedaOverObjEquiv (X : C) {T : C} (U : (Over T)ᵒᵖ) :
    ((J.uliftYoneda.{w}.obj X).over T).obj.obj U ≃ (U.unop.left ⟶ X) :=
  Equiv.ulift

/-- A section of the sheaf represented by `X` on the slice is a lifted morphism into `X`. -/
lemma uliftYonedaOverObjEquiv_apply (X : C) {T : C} (U : (Over T)ᵒᵖ)
    (x : ((J.uliftYoneda.{w}.obj X).over T).obj.obj U) :
    J.uliftYonedaOverObjEquiv X U x = ULift.down x :=
  (rfl)

/-- Restriction of sections of the sheaf represented by `X` on the slice over `T` is
precomposition. It is a pre-simp lemma (`↓`): otherwise `simp` first rewrites the restriction
in the slice into a restriction in `C` (`Functor.sheafPushforwardContinuous_obj_obj_map`), and the
result no longer matches this lemma. -/
@[simp↓]
lemma uliftYonedaOverObjEquiv_map (X : C) {T : C} {U U' : (Over T)ᵒᵖ} (f : U ⟶ U')
    (x : ((J.uliftYoneda.{w}.obj X).over T).obj.obj U) :
    J.uliftYonedaOverObjEquiv X U' (((J.uliftYoneda.{w}.obj X).over T).obj.map f x) =
      f.unop.left ≫ J.uliftYonedaOverObjEquiv X U x :=
  (rfl)

/-- For a subcanonical topology, two morphisms `T ⟶ X` that agree on a covering sieve of `T` are
equal: the presheaf represented by `X` is separated. -/
theorem hom_ext_of_mem {T X : C} {y y' : T ⟶ X} {S : Sieve T} (hS : S ∈ J T)
    (h : ∀ ⦃Z : C⦄ (g : Z ⟶ T), S g → g ≫ y = g ≫ y') : y = y' :=
  ((Subcanonical.isSheaf_of_isRepresentable (J := J)
    (CategoryTheory.yoneda.obj X)).isSeparated S hS).ext fun _ g hg ↦ h g hg

/-- For a subcanonical topology `J`, the presheaf `V ↦ (V.left ⟶ X)` of points of `X` on the slice
over `U` is a sheaf for the induced topology `J.over U`. -/
theorem isSheaf_over_forget_op_comp_yoneda_obj (U X : C) :
    Presieve.IsSheaf (J.over U) ((Over.forget U).op ⋙ CategoryTheory.yoneda.obj X) :=
  (isSheaf_iff_isSheaf_of_type _ _).1
    ((Over.forget U).op_comp_isSheaf (J.over U) J (J.yoneda.obj X))

omit [J.Subcanonical] in
/-- **Injectivity of the pull-back of a section can be checked on a cover.** Let `π : Y ⟶ Z` be a
`J`-covering arrow to an object which represents a `J`-separated presheaf, and `z` a section over
`Z` of a presheaf `Q`. If the points of `Z` that lift to `Y` are distinguished by the pull-backs of
`z`, then so are all points of `Z`. -/
theorem injective_map_op_of_generate_singleton_mem {Q : Cᵒᵖ ⥤ Type w} {Y Z : C} {π : Y ⟶ Z}
    (hZ : Presieve.IsSeparated J (CategoryTheory.yoneda.obj Z))
    (hπ : Sieve.generate (Presieve.singleton π) ∈ J Z) (z : Q.obj (op Z))
    (hz : ∀ ⦃U : C⦄ (y₁ y₂ : U ⟶ Y),
      Q.map (y₁ ≫ π).op z = Q.map (y₂ ≫ π).op z → y₁ ≫ π = y₂ ≫ π) (T : C) :
    Function.Injective fun f : T ⟶ Z ↦ Q.map f.op z := by
  intro f₁ f₂ (h : Q.map f₁.op z = Q.map f₂.op z)
  -- two morphisms to `Z` both lift to `Y` on a covering sieve
  refine (hZ _ (J.intersection_covering (J.pullback_stable f₁ hπ)
    (J.pullback_stable f₂ hπ))).ext ?_
  rintro U g ⟨⟨_, y₁, _, ⟨⟩, h₁⟩, ⟨_, y₂, _, ⟨⟩, h₂⟩⟩
  have hy : Q.map (y₁ ≫ π).op z = Q.map (y₂ ≫ π).op z := by
    rw [h₁, h₂]
    simp only [op_comp, Functor.map_comp_apply, h]
  exact h₁.symm.trans ((hz y₁ y₂ hy).trans h₂)

omit [J.Subcanonical] in
/-- **Presheaves generated locally by one section are representable.** Let `Q` be a `J`-separated
presheaf, `π : Y ⟶ Z` a `J`-covering arrow for which `Q` satisfies the sheaf condition, and
`c ∈ Q(Y)`. Assume that the presheaf represented by `Z` is a `J`-sheaf, for instance that `J` is
subcanonical. Suppose that two points of `Y` have the same pull-back of `c` exactly when they have
the same image in `Z`, and that every section of `Q` is `J`-locally a pull-back of `c`. Then `Z`
represents `Q`, and `π` corresponds to `c`. -/
theorem exists_representableBy_of_isSheafFor_singleton {Q : Cᵒᵖ ⥤ Type w}
    (hQ : Presieve.IsSeparated J Q) {Y Z : C} {π : Y ⟶ Z}
    (hZ : Presieve.IsSheaf J (CategoryTheory.yoneda.obj Z))
    (hπ : Sieve.generate (Presieve.singleton π) ∈ J Z)
    (hQπ : Presieve.IsSheafFor Q (Presieve.singleton π)) (c : Q.obj (op Y))
    (hc : ∀ ⦃T : C⦄ (y₁ y₂ : T ⟶ Y), Q.map y₁.op c = Q.map y₂.op c ↔ y₁ ≫ π = y₂ ≫ π)
    (hloc : ∀ ⦃T : C⦄ (q : Q.obj (op T)), ∃ R ∈ J T, ∀ ⦃U : C⦄ (f : U ⟶ T), R f →
      ∃ y : U ⟶ Y, Q.map y.op c = Q.map f.op q) :
    ∃ r : Q.RepresentableBy Z, r.homEquiv π = c := by
  -- the section `c` descends to a section `z` over `Z`
  obtain ⟨z, hz, -⟩ := Presieve.isSheafFor_singleton.1 hQπ c fun y₁ y₂ h ↦ (hc y₁ y₂).2 h
  have hzπ {T : C} (y : T ⟶ Y) : Q.map (y ≫ π).op z = Q.map y.op c := by
    rw [op_comp, Functor.map_comp_apply, hz]
  have hbij (T : C) : Function.Bijective fun f : T ⟶ Z ↦ Q.map f.op z := by
    refine ⟨J.injective_map_op_of_generate_singleton_mem hZ.isSeparated hπ z
      (fun U y₁ y₂ h ↦ (hc y₁ y₂).1 (by rwa [← hzπ y₁, ← hzπ y₂])) T, fun q ↦ ?_⟩
    -- the local lifts of `q` to `Y` become compatible in `Z`
    obtain ⟨R, hR, hRq⟩ := hloc q
    choose y hy using hRq
    obtain ⟨f, hf, -⟩ := hZ R hR (fun U g hg ↦ y g hg ≫ π)
      fun U₁ U₂ V g₁ g₂ f₁ f₂ h₁ h₂ e ↦ by
        have hq {W : C} (g : V ⟶ W) (f : W ⟶ T) (hf : R f) :
            Q.map (g ≫ y f hf).op c = Q.map (g ≫ f).op q := by
          simp only [op_comp, Functor.map_comp_apply, hy]
        have : (g₁ ≫ y f₁ h₁) ≫ π = (g₂ ≫ y f₂ h₂) ≫ π :=
          (hc _ _).1 ((hq g₁ f₁ h₁).trans (e ▸ (hq g₂ f₂ h₂).symm))
        simpa using this
    refine ⟨f, (hQ R hR).ext fun U g hg ↦ ?_⟩
    have hg' : g ≫ f = y g hg ≫ π := hf g hg
    rw [← Functor.map_comp_apply, ← op_comp, hg', hzπ, hy]
  exact ⟨{ homEquiv := .ofBijective _ (hbij _)
           homEquiv_comp f g := by simp }, hz⟩

end CategoryTheory.GrothendieckTopology

namespace CategoryTheory.Sheaf

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

/-- The morphism of represented sheaves induced by `q : U ⟶ M` is locally surjective if and only if
the sieve generated by `q` is covering. This is Mathlib's criterion for families of morphisms, for
the family with the single member `q`. -/
theorem isLocallySurjective_uliftYoneda_map_iff [J.Subcanonical] {U M : C} {q : U ⟶ M} :
    IsLocallySurjective (J.uliftYoneda.{w}.map q) ↔
      Sieve.generate (Presieve.singleton q) ∈ J M := by
  rw [← Sheaf.isLocallySurjective_sheafToPresheaf_map_iff, ← Presieve.ofArrows_pUnit.{0}]
  exact (J.ofArrows_mem_iff_isLocallySurjective_cofanIsColimitDesc_uliftYoneda_map (fun _ ↦ q)
    (colimitCoconeOfUnique _).isColimit).symm

/-- The map of representable sheaves induced by a morphism `q : U ⟶ M` whose singleton sieve is
`J`-covering is `J`-locally surjective: every `T`-point of `M` lifts to `U` on a covering sieve
of `T`. -/
theorem isLocallySurjective_uliftYoneda_map_of_mem [J.Subcanonical] {U M : C} {q : U ⟶ M}
    (hq : Sieve.generate (Presieve.singleton q) ∈ J M) :
    IsLocallySurjective (J.uliftYoneda.{w}.map q) :=
  isLocallySurjective_uliftYoneda_map_iff.2 hq

end CategoryTheory.Sheaf
