/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Cartesian.Over
import TauCeti.CategoryTheory.Monoidal.Cartesian.Mon
public import TauCeti.CategoryTheory.Monoidal.Cartesian.StronglyAlternating
public import TauCeti.CategoryTheory.Sites.Over.Post
import Mathlib.CategoryTheory.Sites.PreservesLocallyBijective

/-!
# Base change of strongly alternating pairings

Let `C` be a category with pullbacks and a Grothendieck topology `J`, and let `A` and `M` be group
objects of `Over S`. For group schemes, `C` is the category of schemes, `J` is the fpqc or fppf
topology, `A` is a commutative group scheme over `S` and `M` is the multiplicative group. A pairing
`e : A ⊗ A ⟶ M` is strongly alternating for `J.over S`
(`TauCeti.CategoryTheory.IsStronglyAlternating`) when, locally on `S`, it is the commutator
pairing of an extension (`TauCeti.CategoryTheory.CommutatorExtension`): a sheaf of groups `E`
with maps of presheaves of groups from the points of `M` and to the points of `A`, the first
injective with central image the kernel of the second, the second locally surjective. For an
arbitrary `J` the presheaves of points of `A` and `M` need not be sheaves; when `J` is
subcanonical, as the fpqc and fppf topologies are, they are, and the witness is a central
extension `1 → M → E → A → 1` of sheaves of groups. This file shows that the property is stable
under arbitrary base change `p : S' ⟶ S`
(`TauCeti.CategoryTheory.IsStronglyAlternating.baseChange`), carrying the witnessing extensions
along.

Over `U` in `Over S`, the middle term of an extension is a sheaf of groups `E` on the slice over
`U`. Its base change over `U ×_S S'` (`TauCeti.CategoryTheory.CommutatorExtension.baseChange`)
has, over an object `V ⟶ U ×_S S'`, the sections of `E` over the composite `V ⟶ U`, with `V`
regarded over `S` (`TauCeti.CategoryTheory.baseChangeSliceFunctor`). Points of the base change
`X ×_S S'` of a group object over `V` are points of `X` over `V` by transposition along
`Over.map p ⊣ Over.pullback p`, an isomorphism of groups natural in `V`
(`TauCeti.CategoryTheory.baseChangePointsIso`), so the structure maps of `E` transport to the base
change. The sheaf condition survives because the slice functor is continuous
(`CategoryTheory.Over.isContinuous_post_map`), and local surjectivity because it is cocontinuous.

## References

* G. Boxer, F. Calegari, T. Gee, V. Pilloni, *Modularity theorems for abelian surfaces*,
  arXiv:2502.20645v1, Remark 10.3.2 and (10.3.3).
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj Opposite

open scoped Obj

attribute [local instance] Over.cartesianMonoidalCategory

universe v u

namespace TauCeti.CategoryTheory

variable {C : Type u} [Category.{v} C] [HasPullbacks C] {S S' : C} (p : S' ⟶ S)

section Points

variable (U : Over S)

/-- The functor from the slice of `Over S'` over the base change `U ×_S S'` to the slice of
`Over S` over `U`: a morphism `V ⟶ U ×_S S'` goes to its composite with the projection to `U`,
with `V` regarded over `S` through `S'`. It is left adjoint to `Over.post (Over.pullback p)`
(`Over.postAdjunctionRight`). -/
noncomputable abbrev baseChangeSliceFunctor : Over ((Over.pullback p).obj U) ⥤ Over U :=
  Over.post (Over.map p) ⋙ Over.map ((Over.mapPullbackAdj p).counit.app U)

/-- The points of a base change `X ×_S S'` over `V`, for `V` in the slice over `U ×_S S'`, are
the points of `X` over the image of `V` in the slice over `U`: transposition along
`Over.map p ⊣ Over.pullback p` is an isomorphism of groups, natural in `V`. -/
noncomputable def baseChangePointsIso (G : Over S) [GrpObj G] :
    (Over.forget ((Over.pullback p).obj U)).op ⋙ yonedaGrpObj ((Over.pullback p).obj G) ≅
      (baseChangeSliceFunctor p U).op ⋙ (Over.forget U).op ⋙ yonedaGrpObj G :=
  NatIso.ofComponents
    (fun V ↦ MulEquiv.toGrpIso ((Over.mapPullbackAdj p).homMulEquivOfMonObj V.unop.left G).symm)
    (fun {V V'} g ↦ by
      ext x
      let adj := Over.mapPullbackAdj p
      calc
        _ = (adj.homEquiv V'.unop.left G).symm (g.unop.left ≫ x) :=
          adj.homMulEquivOfMonObj_symm_apply _
        _ = (Over.map p).map g.unop.left ≫ (adj.homEquiv V.unop.left G).symm x :=
          adj.homEquiv_naturality_left_symm g.unop.left x
        _ = _ := congrArg ((Over.map p).map g.unop.left ≫ ·)
          (adj.homMulEquivOfMonObj_symm_apply (P := G) x).symm)

/-- The forward components of `baseChangePointsIso` are transposition along
`Over.map p ⊣ Over.pullback p`. -/
lemma baseChangePointsIso_hom_app_apply (G : Over S) [GrpObj G]
    (V : (Over ((Over.pullback p).obj U))ᵒᵖ)
    (x : V.unop.left ⟶ (Over.pullback p).obj G) :
    ((baseChangePointsIso p U G).hom.app V).hom x =
      ((Over.mapPullbackAdj p).homEquiv V.unop.left G).symm x :=
  (Over.mapPullbackAdj p).homMulEquivOfMonObj_symm_apply x

/-- The inverse components of `baseChangePointsIso` are transposition along
`Over.map p ⊣ Over.pullback p`. -/
lemma baseChangePointsIso_inv_app_apply (G : Over S) [GrpObj G]
    (V : (Over ((Over.pullback p).obj U))ᵒᵖ)
    (x : (Over.map p).obj V.unop.left ⟶ G) :
    ((baseChangePointsIso p U G).inv.app V).hom x =
      (Over.mapPullbackAdj p).homEquiv V.unop.left G x :=
  (Over.mapPullbackAdj p).homMulEquivOfMonObj_apply x

end Points

variable {J : GrothendieckTopology C} {A M : Over S} [GrpObj A] [GrpObj M]

namespace CommutatorExtension

variable {e : A ⊗ A ⟶ M} {U : Over S} (W : CommutatorExtension (J.over S) e U)

/-- The base change along `p : S' ⟶ S` of an extension over `U` whose commutator pairing is `e`
(a sheaf of groups with maps from the points of `M` and to the points of `A`, see
`CommutatorExtension`): an extension over `U ×_S S'` whose commutator pairing is the base change
of `e`. Its sections over `V ⟶ U ×_S S'` are the sections of the original extension over
`V ⟶ U`. -/
@[expose] noncomputable def baseChange :
    CommutatorExtension (J.over S')
      (Functor.LaxMonoidal.μ (Over.pullback p) A A ≫ (Over.pullback p).map e)
      ((Over.pullback p).obj U) where
  middle := (baseChangeSliceFunctor p U).op ⋙ W.middle
  isSheaf := (baseChangeSliceFunctor p U).op_comp_isSheaf_of_isSheaf _ ((J.over S).over U) _
    W.isSheaf
  inl := (baseChangePointsIso p U M).hom ≫ Functor.whiskerLeft _ W.inl
  rightHom := Functor.whiskerLeft _ W.rightHom ≫ (baseChangePointsIso p U A).inv
  inl_injective V := by
    simp only [NatTrans.comp_app, Functor.whiskerLeft_app, GrpCat.hom_comp,
      MonoidHom.coe_comp]
    exact (W.inl_injective _).comp
      (ConcreteCategory.bijective_of_isIso ((baseChangePointsIso p U M).hom.app V)).1
  range_inl_eq_ker_rightHom V := by
    ext u
    have h := SetLike.ext_iff.mp
      (W.range_inl_eq_ker_rightHom (op ((baseChangeSliceFunctor p U).obj V.unop))) u
    simp only [MonoidHom.mem_range, MonoidHom.mem_ker, NatTrans.comp_app,
      Functor.whiskerLeft_app, GrpCat.hom_comp, MonoidHom.coe_comp, Function.comp_apply] at h ⊢
    rw [map_eq_one_iff _ (ConcreteCategory.bijective_of_isIso
      ((baseChangePointsIso p U A).inv.app V)).1]
    exact (ConcreteCategory.bijective_of_isIso
      ((baseChangePointsIso p U M).hom.app V)).2.exists.symm.trans h
  -- The component of the composite `inl` at `V` is that of `W.inl` after the component of
  -- `baseChangePointsIso` (`NatTrans.comp_app`), so `m` goes to the inclusion by `W` of its image
  -- in the points of `M`, which unification supplies.
  commute_inl V m u := W.commute_inl _ _ u
  isLocallySurjective_rightHom := by
    have : (baseChangeSliceFunctor p U).IsCocontinuous ((J.over S').over _)
        ((J.over S).over U) :=
      isCocontinuous_comp _ _ ((J.over S').over _) ((J.over S).over _)
    have := W.isLocallySurjective_rightHom
    have := Presheaf.isLocallySurjective_whisker ((J.over S').over _) ((J.over S).over U)
      (baseChangeSliceFunctor p U) W.rightHom
    infer_instance
  commutatorElement_eq V u v := by
    -- Transposing the base-changed pairing of two transposed points gives the original pairing.
    rw [W.commutatorElement_eq]
    simp only [NatTrans.comp_app, Functor.whiskerLeft_app, GrpCat.hom_comp,
      MonoidHom.coe_comp, Function.comp_apply]
    apply congrArg (W.inl.app ((baseChangeSliceFunctor p U).op.obj V)).hom
    simp only [baseChangePointsIso_hom_app_apply p U M V]
    let a : (Over.map p).obj V.unop.left ⟶ A :=
      (W.rightHom.app ((baseChangeSliceFunctor p U).op.obj V)).hom u
    let b : (Over.map p).obj V.unop.left ⟶ A :=
      (W.rightHom.app ((baseChangeSliceFunctor p U).op.obj V)).hom v
    let adj := Over.mapPullbackAdj p
    -- Give both transported points their explicit slice types before rewriting.
    change lift a b ≫ e = (adj.homEquiv V.unop.left M).symm
      (lift (((baseChangePointsIso p U A).inv.app V).hom a)
        (((baseChangePointsIso p U A).inv.app V).hom b) ≫
        Functor.LaxMonoidal.μ (Over.pullback p) A A ≫ (Over.pullback p).map e)
    rw [baseChangePointsIso_inv_app_apply p U A V a, baseChangePointsIso_inv_app_apply p U A V b]
    exact (Over.mapPullbackAdj_homEquiv_symm_lift_comp_baseChange p e a b).symm

/-- The sections of the base-changed extension over `V ⟶ U ×_S S'` are the sections of the
original extension over the composite `V ⟶ U`. -/
@[simp]
lemma baseChange_middle : (W.baseChange p).middle = (baseChangeSliceFunctor p U).op ⋙ W.middle :=
  (rfl)

/-- The inclusion of the base change of `M` into the base-changed extension is the inclusion of
`M` applied to transposed points. -/
lemma baseChange_inl_app_apply (V : (Over ((Over.pullback p).obj U))ᵒᵖ)
    (m : V.unop.left ⟶ (Over.pullback p).obj M) :
    ((W.baseChange p).inl.app V).hom m =
      (W.inl.app (op ((baseChangeSliceFunctor p U).obj V.unop))).hom
        (((Over.mapPullbackAdj p).homEquiv V.unop.left M).symm m) := by
  exact congrArg (W.inl.app _).hom (baseChangePointsIso_hom_app_apply p U M V m)

/-- The projection of the base-changed extension to the base change of `A` is the transpose of
the projection of the original extension. -/
lemma baseChange_rightHom_app_apply (V : (Over ((Over.pullback p).obj U))ᵒᵖ)
    (u : W.middle.obj (op ((baseChangeSliceFunctor p U).obj V.unop))) :
    ((W.baseChange p).rightHom.app V).hom u =
      (Over.mapPullbackAdj p).homEquiv V.unop.left A
        ((W.rightHom.app (op ((baseChangeSliceFunctor p U).obj V.unop))).hom u) := by
  exact baseChangePointsIso_inv_app_apply p U A V _

end CommutatorExtension

/-- **Base change of strongly alternating pairings.** If `e : A ⊗ A ⟶ M` is strongly alternating
over `S`, then its base change along any `p : S' ⟶ S` is strongly alternating over `S'`: the
local extensions (`CommutatorExtension`) witnessing strong alternation over the members `U` of a
covering family of `S` base change to witnesses over the members `U ×_S S'` of a covering family
of `S'`. -/
theorem IsStronglyAlternating.baseChange {e : A ⊗ A ⟶ M}
    (he : IsStronglyAlternating (J.over S) e) :
    IsStronglyAlternating (J.over S')
      (Functor.LaxMonoidal.μ (Over.pullback p) A A ≫ (Over.pullback p).map e) := by
  obtain ⟨R, hR, hW⟩ := (isStronglyAlternating_def _).mp he
  refine (isStronglyAlternating_def _).mpr ⟨Presieve.ofArrows
    (fun i : Σ U : Over S, {f : U ⟶ 𝟙_ (Over S) // R f} ↦ (Over.pullback p).obj i.1)
    (fun _ ↦ toUnit _), ?_, ?_⟩
  · -- The base change of the covering sieve generated by `R` is covering, and each of its
    -- arrows factors through the base change of a member of `R`.
    refine (J.over S').superset_covering ?_ ((J.over S').pullback_stable
      (Functor.LaxMonoidal.ε (Over.pullback p))
      ((GrothendieckTopology.coverPreserving_overPullback J p).cover_preserve hR))
    rintro V h ⟨Z, g, k, ⟨U, a, f, hf, rfl⟩, -⟩
    exact ⟨_, k ≫ (Over.pullback p).map a, toUnit _,
      Presieve.ofArrows.mk (⟨U, f, hf⟩ : Σ U : Over S, {f : U ⟶ 𝟙_ (Over S) // R f}),
      toUnit_unique _ _⟩
  · rintro _ _ ⟨⟨U, f, hf⟩⟩
    obtain ⟨W⟩ := hW f hf
    exact ⟨W.baseChange p⟩

end TauCeti.CategoryTheory
