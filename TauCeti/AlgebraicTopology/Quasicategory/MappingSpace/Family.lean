/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.HomotopyCategory
public import TauCeti.AlgebraicTopology.Quasicategory.MappingSpace.Composition
public import TauCeti.AlgebraicTopology.SimplicialSet.WeaklyContractible
import TauCeti.AlgebraicTopology.SimplicialSet.Homotopy.HomotopyCategory
import TauCeti.AlgebraicTopology.SimplicialSet.PiZero
import TauCeti.AlgebraicTopology.SimplicialSet.Vertex

/-!
# Families of edges as edges of functor simplicial sets

Let `x` and `y` be vertices of a simplicial set `X`. A map from `K` to the mapping space
`Hom_X(x, y)` is a family of edges `x ⟶ y` parametrized by `K`, which is the same as an edge of
`Fun(K, X)` from the constant functor at `x` to the constant functor at `y`. Likewise the maps from
`K` to the space of triangles on `x`, `y`, `z` are the `2`-simplices of `Fun(K, X)` whose edges are
families of edges.

When `X` is a quasicategory, the homotopy classes of maps `K ⟶ Hom_X(x, y)` are consequently the
morphisms between the constant functors in the homotopy category of `Fun(K, X)`.

## Main definitions and results

* `SSet.mappingSpace.familyEquiv K x y`: the bijection between maps `K ⟶ Hom_X(x, y)` and edges of
  `Fun(K, X)` between constant functors, with its naturality in `K` and in `X`.
* `SSet.triangleSpace.familyCompStruct`, `SSet.triangleSpace.exists_of_compStruct`: families of
  triangles and triangles of functors.
* `SSet.mappingSpace.homMk_familyEquiv_eq_iff`: two families of edges are homotopic exactly when
  the corresponding edges of `Fun(K, X)` agree in the homotopy category.

## References

* J. Lurie, *Higher Topos Theory*, §1.2.2 and §4.2.1.
* J. Lurie, *Kerodon*, §4.6.1 (morphism spaces).
-/

public section

universe u

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite Simplicial

namespace SSet

variable {X Y K L : SSet.{u}} {x y z : X _⦋0⦌}

/-- The swap of a constant family of constant maps is constant at the constant functor. -/
private lemma ihomSwapEquiv_curry_const (A K : SSet.{u}) (x : X _⦋0⦌) :
    ihomSwapEquiv A K X (curry (const x)) = const ((constMaps K X).app _ x) := by
  rw [ihomSwapEquiv_apply, uncurry_curry, comp_const, ← const_comp]
  apply uncurry_injective
  rw [uncurry_curry, uncurry_natural_left, uncurry_constMaps, whiskerLeft_snd, comp_const]

private lemma whiskerRight_δ_uncurry_eq_const_iff (g : K ⟶ (ihom Δ[1]).obj X) (i : Fin 2) :
    stdSimplex.δ i ▷ K ≫ uncurry g = const x ↔
      ((ihom K).obj X).δ i (yonedaEquiv (ihomSwapEquiv Δ[1] K X g)) =
        (constMaps K X).app _ x := by
  have h : uncurry (g ≫ (pre (stdSimplex.δ i)).app X) = stdSimplex.δ i ▷ K ≫ uncurry g :=
    uncurry_pre_app _ _ _
  rw [← stdSimplex.yonedaEquiv_δ_comp, ← ihomSwapEquiv_comp_pre_app, ← h, ← eq_curry_iff,
    ← (ihomSwapEquiv Δ[0] K X).injective.eq_iff, ihomSwapEquiv_curry_const,
    ← yonedaEquiv.injective.eq_iff, yonedaEquiv_const]

namespace mappingSpace

/-- Maps `K ⟶ Hom_X(x, y)` are the edges of `Fun(K, X)` from the constant functor at `x` to the
constant functor at `y`. -/
noncomputable def familyEquiv (K : SSet.{u}) (x y : X _⦋0⦌) :
    (K ⟶ (X.mappingSpace x y : SSet.{u})) ≃
      Edge ((constMaps K X).app _ x) ((constMaps K X).app _ y) where
  toFun a := .mk (yonedaEquiv (ihomSwapEquiv Δ[1] K X (a ≫ (X.mappingSpace x y).ι)))
    ((whiskerRight_δ_uncurry_eq_const_iff _ _).1 (whiskerRight_δ_one_uncurry_comp_ι x y a))
    ((whiskerRight_δ_uncurry_eq_const_iff _ _).1 (whiskerRight_δ_zero_uncurry_comp_ι x y a))
  invFun e := Subcomplex.lift ((ihomSwapEquiv Δ[1] K X).symm (yonedaEquiv.symm e.edge))
    ((range_le_mappingSpace_iff _).2
      ⟨(whiskerRight_δ_uncurry_eq_const_iff _ _).2 (by
          rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, e.src_eq]),
        (whiskerRight_δ_uncurry_eq_const_iff _ _).2 (by
          rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, e.tgt_eq])⟩)
  left_inv a := by
    rw [← cancel_mono (X.mappingSpace x y).ι, Subcomplex.lift_ι, Edge.mk_edge _ _ _,
      Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  right_inv e := by
    ext
    rw [Edge.mk_edge _ _ _, Subcomplex.lift_ι, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- The `1`-simplex of the edge of `Fun(K, X)` associated with a family of edges `a` is obtained by
exchanging the two variables of `a`. -/
lemma familyEquiv_apply_edge (a : K ⟶ (X.mappingSpace x y : SSet.{u})) :
    (familyEquiv K x y a).edge =
      yonedaEquiv (ihomSwapEquiv Δ[1] K X (a ≫ (X.mappingSpace x y).ι)) :=
  (rfl)

/-- The family of edges associated with an edge `e` of `Fun(K, X)` between constant functors is
obtained by exchanging the two variables of `e`. -/
@[reassoc (attr := simp)]
lemma familyEquiv_symm_apply_comp_ι
    (e : Edge ((constMaps K X).app _ x) ((constMaps K X).app _ y)) :
    (familyEquiv K x y).symm e ≫ (X.mappingSpace x y).ι =
      (ihomSwapEquiv Δ[1] K X).symm (yonedaEquiv.symm e.edge) :=
  (rfl)

/-- Reindexing a family of edges is restriction of the edge of functors. -/
lemma familyEquiv_comp_edge (f : L ⟶ K) (a : K ⟶ (X.mappingSpace x y : SSet.{u})) :
    (familyEquiv L x y (f ≫ a)).edge = ((familyEquiv K x y a).map ((pre f).app X)).edge := by
  rw [familyEquiv_apply_edge, Edge.map_edge, familyEquiv_apply_edge, Category.assoc,
    ihomSwapEquiv_comp, ← yonedaEquiv_comp]

/-- The image of a family of edges under a map `p : X ⟶ Y` is the postcomposition with `p` of the
edge of functors. -/
lemma familyEquiv_comp_map_edge (p : X ⟶ Y) (a : K ⟶ (X.mappingSpace x y : SSet.{u})) :
    (familyEquiv K _ _ (a ≫ map x y p)).edge =
      ((familyEquiv K x y a).map ((ihom K).map p)).edge := by
  rw [familyEquiv_apply_edge, Edge.map_edge, familyEquiv_apply_edge, Category.assoc, map_ι,
    ← yonedaEquiv_comp, ihomSwapEquiv_apply, ihomSwapEquiv_apply, ← curry_natural_right,
    Category.assoc, ← uncurry_natural_right, Category.assoc]

/-- The value at a vertex of `K` of the edge associated with a family of edges. -/
lemma familyEquiv_map_evalAt_edge (a : K ⟶ (X.mappingSpace x y : SSet.{u})) (v : K _⦋0⦌) :
    ((familyEquiv K x y a).map (evalAt v X)).edge = (obj₀Equiv (a.app _ v)).edge := by
  rw [Edge.map_edge, familyEquiv_apply_edge, ← yonedaEquiv_comp, ihomSwapEquiv_apply, curry_evalAt,
    obj₀Equiv_apply_edge, lift_braiding_hom_assoc]
  exact congrArg _ (ihomObj₀Equiv_app (a ≫ (X.mappingSpace x y).ι) v).symm

/-- A constant family of edges is sent to a constant edge. -/
lemma familyEquiv_const_edge (e : Edge x y) :
    (familyEquiv K x y (const (obj₀Equiv.symm e))).edge = (e.map (constMaps K X)).edge := by
  -- The inclusion of a subcomplex is the underlying simplex, by definition.
  have h : (X.mappingSpace x y).ι.app _ (obj₀Equiv.symm e) = (obj₀Equiv.symm e).val := rfl
  rw [familyEquiv_apply_edge, Edge.map_edge, const_comp, h,
    obj₀Equiv_symm_apply_coe, const_ihomObj₀Equiv_symm, ihomSwapEquiv_apply, uncurry_curry,
    braiding_hom_fst_assoc, ← Equiv.eq_symm_apply, ← yonedaEquiv_symm_comp]
  apply uncurry_injective
  rw [uncurry_curry, uncurry_natural_left, uncurry_constMaps, whiskerLeft_snd]

end mappingSpace

namespace triangleSpace

open mappingSpace

/-- A family of triangles is a triangle of functors. -/
noncomputable def familyCompStruct (τ : K ⟶ (X.triangleSpace x y z : SSet.{u})) :
    Edge.CompStruct (familyEquiv K x y (τ ≫ edge₀₁ x y z)) (familyEquiv K y z (τ ≫ edge₁₂ x y z))
      (familyEquiv K x z (τ ≫ edge₀₂ x y z)) :=
  Edge.CompStruct.mk (yonedaEquiv (ihomSwapEquiv Δ[2] K X (τ ≫ (X.triangleSpace x y z).ι)))
    (by rw [familyEquiv_apply_edge, Category.assoc, edge₀₁_ι, ← stdSimplex.yonedaEquiv_δ_comp,
      ← ihomSwapEquiv_comp_pre_app, Category.assoc])
    (by rw [familyEquiv_apply_edge, Category.assoc, edge₁₂_ι, ← stdSimplex.yonedaEquiv_δ_comp,
      ← ihomSwapEquiv_comp_pre_app, Category.assoc])
    (by rw [familyEquiv_apply_edge, Category.assoc, edge₀₂_ι, ← stdSimplex.yonedaEquiv_δ_comp,
      ← ihomSwapEquiv_comp_pre_app, Category.assoc])

/-- A triangle of functors with edges families of edges comes from a family of triangles. -/
lemma exists_of_compStruct {a : K ⟶ (X.mappingSpace x y : SSet.{u})}
    {b : K ⟶ (X.mappingSpace y z : SSet.{u})} {c : K ⟶ (X.mappingSpace x z : SSet.{u})}
    (s : Edge.CompStruct (familyEquiv K x y a) (familyEquiv K y z b) (familyEquiv K x z c)) :
    ∃ τ : K ⟶ (X.triangleSpace x y z : SSet.{u}),
      τ ≫ edge₀₁ x y z = a ∧ τ ≫ edge₁₂ x y z = b ∧ τ ≫ edge₀₂ x y z = c := by
  let g := (ihomSwapEquiv Δ[2] K X).symm (yonedaEquiv.symm s.simplex)
  have hg (i : Fin 3) : ihomSwapEquiv Δ[1] K X (g ≫ (pre (stdSimplex.δ i)).app X) =
      yonedaEquiv.symm (((ihom K).obj X).δ i s.simplex) := by
    rw [ihomSwapEquiv_comp_pre_app, Equiv.apply_symm_apply, Equiv.eq_symm_apply,
      stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
  obtain ⟨τ, -, h⟩ := exists_lift g a b c
    ((ihomSwapEquiv _ _ _).injective (by
      rw [hg, s.d₂, familyEquiv_apply_edge, Equiv.symm_apply_apply]))
    ((ihomSwapEquiv _ _ _).injective (by
      rw [hg, s.d₀, familyEquiv_apply_edge, Equiv.symm_apply_apply]))
    ((ihomSwapEquiv _ _ _).injective (by
      rw [hg, s.d₁, familyEquiv_apply_edge, Equiv.symm_apply_apply]))
  exact ⟨τ, h⟩

end triangleSpace

namespace mappingSpace

open HomotopyCategory

variable [X.Quasicategory]

/-- A square in the homotopy category whose vertical sides are degenerate identifies its horizontal
sides. -/
private lemma homMk_eq_homMk_of_comp_eq_comp {Y : SSet.{u}} {v v' w w' v₀ w₀ : Y _⦋0⦌}
    {e : Edge v w} {e' : Edge v' w'} {c : Edge v v'} {d : Edge w w'}
    (h : homMk e ≫ homMk d = homMk c ≫ homMk e') (hc : c.edge = (Edge.id v').edge)
    (hd : d.edge = (Edge.id w').edge) {e₀ e₀' : Edge v₀ w₀} (he : e₀.edge = e.edge)
    (he' : e₀'.edge = e'.edge) : homMk e₀ = homMk e₀' := by
  cases Edge.sigma_ext hc
  cases Edge.sigma_ext hd
  cases Edge.sigma_ext he
  cases Edge.sigma_ext he'
  simpa using h

/-- **Homotopy classes of families of edges.** For a quasicategory `X`, two maps
`a b : K ⟶ Hom_X(x, y)` are homotopic exactly when the corresponding edges of `Fun(K, X)` have the
same class in the homotopy category. -/
theorem homMk_familyEquiv_eq_iff (a b : K ⟶ (X.mappingSpace x y : SSet.{u})) :
    homMk (familyEquiv K x y a) = homMk (familyEquiv K x y b) ↔ Nonempty (Homotopy a b) := by
  refine ⟨fun h ↦ ?_, fun ⟨H⟩ ↦ ?_⟩
  · obtain ⟨s⟩ := (homMk_eq_homMk_iff _ _).1 h
    have hid : Edge.id ((constMaps K X).app _ x) =
        familyEquiv K x x (const (obj₀Equiv.symm (Edge.id x))) := by
      ext
      rw [familyEquiv_const_edge, Edge.map_id]
    rw [hid] at s
    obtain ⟨τ, h₀₁, h₁₂, rfl⟩ := triangleSpace.exists_of_compStruct s
    have hτ : τ ≫ triangleSpace.spine x x y =
        a ≫ lift (const (obj₀Equiv.symm (Edge.id x))) (𝟙 _) := by
      ext : 1
      · rw [Category.assoc, triangleSpace.spine_fst, h₀₁, Category.assoc, lift_fst, comp_const]
      · rw [Category.assoc, triangleSpace.spine_snd, h₁₂, Category.assoc, lift_snd,
          Category.comp_id]
    obtain ⟨H⟩ := exists_homotopy_comp_edge₀₂ τ
    obtain ⟨H'⟩ := exists_homotopy_id_comp (x := x) (y := y)
    have H'' := H'.precomp a
    rw [← Category.assoc, ← hτ, Category.comp_id] at H''
    exact H''.nonempty_symm.elim fun I ↦ I.nonempty_trans H
  · -- The homotopy induces a homotopy of the restriction functors `Fun(M, X) ⟶ Fun(K, X)`, for `M`
    -- the mapping space, whose components at constant functors are degenerate.
    have key := (H.preApp X).homMk_map_comp_homMk_component (familyEquiv _ x y (𝟙 _))
    have hM (c : K ⟶ (X.mappingSpace x y : SSet.{u})) (z : X _⦋0⦌) :
        ((pre c).app X).app _ ((constMaps _ X).app _ z) = (constMaps K X).app _ z := by
      rw [← NatTrans.comp_app_apply, constMaps_pre]
    exact homMk_eq_homMk_of_comp_eq_comp key
      ((H.component_preApp_constMaps_edge x).trans (by rw [hM b]))
      ((H.component_preApp_constMaps_edge y).trans (by rw [hM b]))
      (by rw [← familyEquiv_comp_edge, Category.comp_id])
      (by rw [← familyEquiv_comp_edge, Category.comp_id])

end mappingSpace

end SSet
