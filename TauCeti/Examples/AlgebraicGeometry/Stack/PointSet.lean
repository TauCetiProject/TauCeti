/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.ContinuousMapGroup
public import TauCeti.AlgebraicGeometry.Sites.Fppf.Covering
public import TauCeti.AlgebraicGeometry.Stack.LocallyEssSurj
public import TauCeti.AlgebraicGeometry.Stack.PointSet.FiberProduct
public import TauCeti.AlgebraicGeometry.Stack.PointSet.Gerbe
public import TauCeti.AlgebraicGeometry.Stack.PointSet.Topology
public import TauCeti.CategoryTheory.Sites.Descent.GroupoidObject.Quotient.Classifying

/-!
# Topological spaces of points of stacks: examples

* The identity atlas of a scheme `U` recovers the topology of `U`, and an étale atlas of an
  algebraic space `F` recovers the topology of `|F|`.
* For a discrete group `G` and a field `k`, the points of the classifying stack `BG` over `Spec k`,
  the quotient stack of the trivial action of `G` on `Spec k`, form a one-point space. Every
  morphism to `BG` from a nonempty scheme, in particular the projection `Spec k ⟶ BG` and its
  composite with `Spec k ⨿ Spec k ⟶ Spec k`, induces a quotient map on points. That these two
  morphisms are smooth atlases is not proved here.
* The points of `Spec k ×_{BG} Spec k` are the elements of `G`. So if `G` is not trivial, the
  surjection `|X ×_Z Y| → |X| ×_{|Z|} |Y|` is not injective for `X = Y = Spec k` and `Z = BG`.
-/

public noncomputable section

open CategoryTheory Limits Bicategory Opposite Topology
open scoped Pseudofunctor.StrongTrans

universe u

namespace TauCeti.StackPointsExample

open _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry StackInGroupoids SchPseudofunctor

/-! ### Atlases of schemes and algebraic spaces -/

/-- The identity atlas of a scheme `U` induces a homeomorphism from `U` to the points of its
stack. -/
theorem isHomeomorph_pointSetOfHom_id (U : Scheme.{u}) :
    IsHomeomorph (pointSetOfHom (𝟙 (ofScheme U).toSchPseudofunctor)) := by
  rw [show pointSetOfHom (𝟙 _) = schemeHomeomorphPointSet U from
    (funext pointSetOfHom_id).trans (coe_schemeHomeomorphPointSet U).symm]
  exact (schemeHomeomorphPointSet U).isHomeomorph

/-- An étale atlas of an algebraic space `F` is a smooth atlas of its stack; it induces the topology
of the points of the stack, which `Spaces.pointSet.homeomorphOfStack` identifies with that of
`|F|`. -/
theorem isOpen_iff_of_etaleAtlas {F : Sheaf Scheme.fppfTopology.{u} (Type u)} {U : Scheme.{u}}
    {a : Scheme.fppfTopology.yoneda.obj U ⟶ F} (ha : Spaces.EtaleAtlas a.hom)
    {W : Set (Spaces.pointSet F.obj)} :
    IsOpen W ↔ IsOpen (Spaces.pointSet.ofHom a.hom ⁻¹' W) := by
  rw [← (Spaces.pointSet.homeomorphOfStack F).isOpen_preimage, ha.smoothAtlas.isOpen_iff]
  refine iff_of_eq (congrArg IsOpen (Set.ext fun u ↦ ?_))
  exact iff_of_eq (congrArg (· ∈ W)
    ((Spaces.pointSet.homeomorphOfStack_apply _).trans
      (Spaces.pointSet.ofStackEquiv_pointSetOfHom a u)))

/-! ### The classifying stack of a discrete group over a field -/

variable (G : Type u) [Group G] [TopologicalSpace G] [DiscreteTopology G]

/-- The constant sheaf of groups `G`, whose sections over `T` are the continuous maps `T → G`. -/
@[expose] def constantGroup : Sheaf Scheme.fppfTopology.{u} GrpCat.{u} :=
  ⟨continuousMapPresheafGrp G, Presheaf.IsSheaf.of_le Scheme.fppfTopology_le_fpqcTopology
    (isSheaf_fpqcTopology_continuousMapPresheafGrp G)⟩

variable (S : Scheme.{u})

/-- The trivial action of `G` on a scheme `S`. -/
@[expose] def trivialAction : Sheaf.MulActionSheaf (constantGroup G) where
  sheaf := Scheme.fppfTopology.yoneda.obj S
  mulAction _ :=
    { smul _ x := x
      one_smul _ := rfl
      mul_smul _ _ _ := rfl }
  map_smul _ _ _ _ _ := rfl

/-- The classifying stack of `G` over a scheme `S`: the quotient stack `[S/G]` of the trivial
action. -/
@[expose] def classifyingOver : StackInGroupoids.{u} where
  toSchPseudofunctor := Stack.quotient Scheme.fppfTopology (trivialAction G S).actionGroupoid
  isGroupoid _ := inferInstance
  isStack := Stack.isStack_stackification _ _ fun _ _ hR ↦
    Precoverage.exists_ofArrows_le_of_mem_toGrothendieck _ hR

/-- The projection `S ⟶ BG` given by the trivial torsor. -/
abbrev proj : (ofScheme S).toSchPseudofunctor ⟶ (classifyingOver G S).toSchPseudofunctor :=
  Stack.quotient.π Scheme.fppfTopology (trivialAction G S).actionGroupoid

theorem proj_surjective : Function.Surjective (pointSetOfHom (proj G S)) :=
  have : (proj G S).IsLocallyEssSurj Scheme.fppfTopology := Stack.quotient.isLocallyEssSurj_π _ _
  pointSetOfHom_surjective_iff.2 (pointSetMap_surjective_of_isLocallyEssSurj
    Scheme.fppfTopology_le_fpqcTopology _)

variable (k : Type u) [Field k]

/-- **The classifying stack of a discrete group over a field has one point.** -/
instance instUniquePointSetClassifyingOver :
    Unique (classifyingOver G (Spec (.of k))).toSchPseudofunctor.pointSet :=
  have := (proj_surjective G (Spec (.of k))).subsingleton
  @Unique.mk' _ ⟨pointSetOfHom (proj G (Spec (.of k))) (Classical.arbitrary _)⟩ _

/-- Every morphism from a nonempty scheme to the classifying stack of a discrete group over a field
induces a quotient map on points. -/
theorem isQuotientMap_pointSetOfHom {U : Scheme.{u}} [Nonempty U]
    (a : (ofScheme U).toSchPseudofunctor ⟶
      (classifyingOver G (Spec (.of k))).toSchPseudofunctor) :
    IsQuotientMap (pointSetOfHom a) :=
  ⟨⟨Subsingleton.elim _ _⟩, Function.surjective_to_subsingleton _⟩

/-- The morphisms `Spec k ⟶ BG` and `Spec k ⨿ Spec k ⟶ Spec k ⟶ BG` induce the same quotient
topology on the points of `BG`. -/
theorem coinduced_proj_eq_coinduced_coprod :
    TopologicalSpace.coinduced (pointSetOfHom (proj G (Spec (.of k)))) inferInstance =
      .coinduced (pointSetOfHom (U := Spec (.of k) ⨿ Spec (.of k))
        ((show (ofScheme _).toSchPseudofunctor ⟶ (ofScheme _).toSchPseudofunctor from
          ofSheafMap (Scheme.fppfTopology.yoneda.map (coprod.desc (𝟙 _) (𝟙 _)))) ≫
            proj G (Spec (.of k)))) inferInstance :=
  Subsingleton.elim _ _

/-! ### The fibre product of `Spec k` with itself over the classifying stack -/

/-- The sheaf of arrows of the action groupoid of the trivial action of `G` on `S`, whose sections
are the pairs of a section of `G` and a section of `S`. -/
abbrev arrows : Sheaf Scheme.fppfTopology.{u} (Type u) :=
  ⟨(trivialAction G S).actionGroupoid.R, (isSheaf_iff_isSheaf_of_type _ _).2
    (Sheaf.MulActionSheaf.actionGroupoid.isSheaf_R _)⟩

/-- The point of the arrows of the action groupoid given by `g : G`, over `Spec k` itself. -/
def arrowPoint (g : G) : Spaces.pointSet (arrows G (Spec (.of k))).obj :=
  Spaces.pointSet.mk (K := k) ((ContinuousMap.const _ g, 𝟙 _) :
    C(Spec (.of k), G) × (Spec (.of k) ⟶ Spec (.of k)))

theorem arrowPoint_bijective : Function.Bijective (arrowPoint G k) := by
  constructor
  · intro g g' h
    obtain ⟨Ω, _, i, j, h⟩ := Spaces.pointSet.mk_eq_mk_iff.1 h
    obtain ⟨s⟩ : Nonempty (Spec (.of Ω)) := inferInstance
    exact congrArg (fun a : C(Spec (.of Ω), G) × (Spec (.of Ω) ⟶ Spec (.of k)) ↦ a.1 s) h
  · intro p
    induction p using Spaces.pointSet.ind with | mk K x =>
    -- The sections of the presheaf of arrows of an action groupoid are by definition the pairs of a
    -- section of the group and a section of the sheaf it acts on, here a continuous map to `G` and
    -- a morphism to `Spec k`. The type of `x` is stated through the sheaf `arrows`, whose sections
    -- have no projections, so `x'` restates it as a pair.
    let x' : C(Spec (.of K), G) × (Spec (.of K) ⟶ Spec (.of k)) := x
    obtain ⟨s⟩ : Nonempty (Spec (.of K)) := inferInstance
    obtain ⟨i, hi⟩ := Spec.map_surjective x'.2
    refine ⟨x'.1 s, (Spaces.pointSet.mk_map i.hom _).symm.trans (congrArg Spaces.pointSet.mk ?_)⟩
    refine Prod.ext (ContinuousMap.ext fun t ↦ ?_) ?_
    · exact congrArg x'.1 (Subsingleton.elim s t)
    · exact (Category.comp_id _).trans hi

/-- **The points of `Spec k ×_{BG} Spec k` are the elements of `G`.** -/
def equivPointSetTwoFiberProduct : G ≃ pointSet (Stack.twoFiberProduct.{u + 1, u}
    (proj G (Spec (.of k))) (proj G (Spec (.of k)))) :=
  let φ := Stack.quotient.toTwoFiberProduct Scheme.fppfTopology
    (trivialAction G (Spec (.of k))).actionGroupoid
  have (T : LocallyDiscrete Scheme.{u}ᵒᵖ) : (φ.app T).toFunctor.IsEquivalence :=
    Stack.quotient.isEquivalence_toTwoFiberProduct_app _ _ T
  (Equiv.ofBijective _ (arrowPoint_bijective G k)).trans <|
    (Spaces.pointSet.ofStackEquiv (arrows G (Spec (.of k)))).symm.trans
      (.ofBijective _ (pointSetMap_bijective_of_isEquivalence φ))

/-- The points of the stack of `Spec k` form a one-point space. -/
instance instSubsingletonPointSetOfSchemeSpec :
    Subsingleton (ofScheme (Spec (.of k))).toSchPseudofunctor.pointSet :=
  (schemeEquivPointSet (Spec (.of k))).symm.subsingleton

/-- **Points do not commute with fibre products.** If `G` is not trivial, the comparison
`|Spec k ×_{BG} Spec k| → |Spec k| × |Spec k|` is not injective, although its target is a
single point. It is surjective onto the fibre product by
`SchPseudofunctor.pointSetMap_fst_pointSetMap_snd_surjective`. -/
theorem not_injective_pointSetMap_fst_snd [Nontrivial G] :
    ¬ Function.Injective fun p ↦
      (pointSetMap (Stack.twoFiberProduct.fst.{u + 1, u}
        (proj G (Spec (.of k))) (proj G (Spec (.of k)))) p,
      pointSetMap (Stack.twoFiberProduct.snd.{u + 1, u}
        (proj G (Spec (.of k))) (proj G (Spec (.of k)))) p) := fun h ↦ by
  obtain ⟨g, g', hg⟩ := exists_pair_ne G
  exact hg ((equivPointSetTwoFiberProduct G k).injective
    (h (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _))))

end TauCeti.StackPointsExample
