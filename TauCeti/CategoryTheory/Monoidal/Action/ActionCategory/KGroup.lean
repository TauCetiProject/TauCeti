/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ClassifyingSpace.Category.Monoidal
public import TauCeti.CategoryTheory.Monoidal.Action.ActionCategory.Functor
public import TauCeti.Topology.Category.TopCat.ZerothHomotopy
import TauCeti.CategoryTheory.Monoidal.NaturalTransformation

/-!
# The K-theory space `K(S) = B(S⁻¹S)`

Let `S` be a monoidal category, in practice a symmetric monoidal groupoid. Its K-theory space is the
classifying space `K(S) = B(S⁻¹S)` of Quillen's category `S⁻¹S`
(`TauCeti.MonoidalActionCategory.Loc S S`), based at the vertex of the unit object
`(𝟙_ S, 𝟙_ S)`, and its K-groups are the homotopy groups `Kₙ(S) = πₙ(K(S))` at this base point;
for `n = 0` this is the set of path components of `K(S)`.

When `S` is braided, the coordinate swap `(a, b) ↦ (b, a)` of `S⁻¹S`
(`TauCeti.MonoidalActionCategory.locSwap`) inverts path components for the tensor product, in the
sense that the vertex of `x ⊗ swap x` is joined to the base point, by the edge of the morphism
`TauCeti.MonoidalActionCategory.toTensorLocSwap x`. These edges are chosen object by object, so
this says nothing about the swap as a map of spaces.

The construction is meant for symmetric monoidal groupoids: Quillen's group completion theorem
says that `K(S)` is a group completion of the classifying space of `S` when `S` is a symmetric
monoidal groupoid whose translations are faithful. The classifying space of a category with more
morphisms can lose the information: the category of finitely generated projective modules over a
ring, with all linear maps, has the zero module as an initial object, so its classifying space is
contractible. The input to the construction is the groupoid of its isomorphisms instead.

## Main definitions

* `TauCeti.MonoidalActionCategory.kTheorySpace`: the K-theory space `K(S) = B(S⁻¹S)`.
* `TauCeti.MonoidalActionCategory.unitVertex`: its base point, the vertex of `(𝟙_ S, 𝟙_ S)`.
* `TauCeti.MonoidalActionCategory.KGroup`: the K-groups `Kₙ(S) = πₙ(K(S))`.
* `TauCeti.MonoidalActionCategory.KGroup.map`: the homomorphism `Kₙ(S) →* Kₙ(T)`, for `n ≥ 1`, of a
  monoidal functor `S ⥤ T`.
* `TauCeti.MonoidalActionCategory.KGroup.mapZero`: the map `K₀(S) → K₀(T)` of a monoidal functor.

## Main results

* `TauCeti.MonoidalActionCategory.joined_unitVertex_vertex_tensorObj_locSwap`: the vertex of
  `x ⊗ swap x` lies in the path component of the base point.
* `TauCeti.MonoidalActionCategory.isMulCommutative_kGroup`: for a braided monoidal category the
  K-groups `Kₙ(S)`, `n ≥ 1`, are commutative.
* `TauCeti.MonoidalActionCategory.KGroup.map_id`, `TauCeti.MonoidalActionCategory.KGroup.map_comp`,
  `TauCeti.MonoidalActionCategory.KGroup.map_eq_of_iso`: the K-groups are functorial, and
  monoidally isomorphic functors induce the same map.
* `TauCeti.MonoidalActionCategory.KGroup.map_prod'_comp_tensor`: if `T` is braided, the functor
  `s ↦ F s ⊗ G s` induces the product of the maps of `F` and `G` on K-groups.

## References

* D. Grayson, *Higher algebraic K-theory II (after Daniel Quillen)*, in *Algebraic K-theory
  (Evanston 1976)*, Lecture Notes in Math. 551, Springer, 1976, pp. 217–240.
* C. A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Grad. Stud. Math. 145, AMS,
  2013, Chapter IV, Definition 4.3 and Lemma 4.3.1, p. IV.38.
-/

public section

universe v u

open CategoryTheory MonoidalCategory TauCeti.CategoryTheory TauCeti.CategoryTheory.classifyingSpace
open scoped Topology

namespace TauCeti.MonoidalActionCategory

variable (S : Type u) [Category.{v} S] [MonoidalCategory S]

/-- **The K-theory space** `K(S) = B(S⁻¹S)` of a monoidal category `S`: the classifying space of
Quillen's category `S⁻¹S`. It is meant for symmetric monoidal groupoids `S`. -/
noncomputable abbrev kTheorySpace : TopCat.{max u v} :=
  classifyingSpace (Loc S S)

/-- The base point of `K(S)`: the vertex of the object `(𝟙_ S, 𝟙_ S)` of `S⁻¹S`, which is the unit
of its tensor product when `S` is braided. -/
noncomputable abbrev unitVertex : kTheorySpace S :=
  vertex (⟨𝟙_ (S × S)⟩ : Loc S S)

/-- **The K-groups** `Kₙ(S) = πₙ(K(S))` of a monoidal category `S`, based at the vertex of
`(𝟙_ S, 𝟙_ S)`. For `n = 0` this is the set of path components of `K(S)`, by Mathlib's
`HomotopyGroup.pi0EquivZerothHomotopy`. -/
abbrev KGroup (n : ℕ) : Type (max u v) :=
  π_ n (kTheorySpace S) (unitVertex S)

variable {S}

/-- For every object `x` of `S⁻¹S`, the vertex of `x ⊗ swap x` lies in the path component of the
base point of `K(S)`: it is joined to it by the edge of `toTensorLocSwap x`. -/
lemma joined_unitVertex_vertex_tensorObj_locSwap [BraidedCategory S] (x : Loc S S) :
    Joined (unitVertex S) (vertex (x ⊗ (locSwap S).obj x)) :=
  ⟨edge (toTensorLocSwap x)⟩

/-- **The K-groups of a braided monoidal category are commutative** in positive degrees. -/
instance isMulCommutative_kGroup [BraidedCategory S] (n : ℕ) [Nonempty (Fin n)] :
    IsMulCommutative (KGroup S n) :=
  -- The base point is the vertex of the unit object of `S⁻¹S` by definition.
  isMulCommutative_homotopyGroup_tensorUnit (C := Loc S S)

/-! ### Functoriality of the K-groups in positive degrees -/

open Functor Functor.LaxMonoidal Functor.OplaxMonoidal

variable {T U : Type u} [Category.{v} T] [MonoidalCategory T] [Category.{v} U] [MonoidalCategory U]

namespace KGroup

/-- **The map of K-groups of a monoidal functor** `F : S ⥤ T` in positive degrees: the
homomorphism induced by the functor `S⁻¹F : (a, b) ↦ (F a, F b)`, with base point moved from
`(F 𝟙_, F 𝟙_)` to `(𝟙_, 𝟙_)` along the unit isomorphism of `F`. -/
noncomputable def map (F : S ⥤ T) [F.Monoidal] (n : ℕ) [Nonempty (Fin n)] :
    KGroup S n →* KGroup T n :=
  F.mapLoc.classifyingSpaceHomotopyGroupHom ((inclusion T (T × T)).map (η (F.prod F)))

/-- The map of K-groups of `F` is the homomorphism of homotopy groups induced by `S⁻¹F`. -/
theorem map_def (F : S ⥤ T) [F.Monoidal] (n : ℕ) [Nonempty (Fin n)] :
    map F n =
      F.mapLoc.classifyingSpaceHomotopyGroupHom ((inclusion T (T × T)).map (η (F.prod F))) :=
  (rfl)

variable (S) in
/-- The identity functor induces the identity of the K-groups. -/
@[simp]
theorem map_id (n : ℕ) [Nonempty (Fin n)] : map (𝟭 S) n = .id (KGroup S n) := by
  rw [map_def, ← classifyingSpaceHomotopyGroupHom_id]
  refine (congrArg _ ?_).trans
    (NatTrans.classifyingSpaceHomotopyGroupHom_app_comp (mapLocIdIso S).hom (𝟙 _))
  rw [mapLocIdIso_hom_app, Category.comp_id,
    show η ((𝟭 S).prod (𝟭 S)) = 𝟙 _ from Prod.hom_ext (by simp) (by simp)]
  -- The functors `(𝟭 S).mapLoc` and `inclusion` send the unit objects to each other by definition.
  exact CategoryTheory.Functor.map_id _ _

/-- A composite of monoidal functors induces the composite of the maps of K-groups. -/
theorem map_comp (F : S ⥤ T) [F.Monoidal] (G : T ⥤ U) [G.Monoidal] (n : ℕ) [Nonempty (Fin n)] :
    map (F ⋙ G) n = (map G n).comp (map F n) := by
  rw [map_def, map_def, map_def, ← classifyingSpaceHomotopyGroupHom_comp,
    mapLoc_map_inclusion_map, ← Functor.map_comp]
  refine (congrArg _ ?_).trans
    (NatTrans.classifyingSpaceHomotopyGroupHom_app_comp (F.mapLocCompIso G).hom _)
  rw [mapLocCompIso_hom_app, Category.id_comp]
  exact congrArg _ (Prod.hom_ext (by simp) (by simp))

/-- Monoidally isomorphic functors induce the same map of K-groups. -/
theorem map_eq_of_iso {F G : S ⥤ T} [F.Monoidal] [G.Monoidal] (e : F ≅ G)
    [NatTrans.IsMonoidal e.hom] (n : ℕ) [Nonempty (Fin n)] : map F n = map G n := by
  rw [map_def, map_def]
  refine (congrArg _ ?_).trans
    (NatTrans.classifyingSpaceHomotopyGroupHom_app_comp (mapLocNatIso e).hom _)
  rw [mapLocNatIso_hom_app]
  refine Eq.trans (congrArg _ ?_) (Functor.map_comp _ _ _)
  exact Prod.hom_ext (by simp) (by simp)

/-- **Tensor products of functors induce products of maps of K-groups**: for monoidal functors `F`
and `G` to a braided monoidal category, `s ↦ F s ⊗ G s` induces `x ↦ F x * G x`. -/
theorem map_prod'_comp_tensor [BraidedCategory T] (F G : S ⥤ T) [F.Monoidal] [G.Monoidal] (n : ℕ)
    [Nonempty (Fin n)] (x : KGroup S n) :
    map (F.prod' G ⋙ tensor T) n x = map F n x * map G n x := by
  rw [map_def, map_def, map_def]
  -- Both functors send `(a, b)` to `(F a ⊗ G a, F b ⊗ G b)` by definition, so the components of `e`
  -- are identities.
  let e : (F.prod' G ⋙ tensor T).mapLoc ⟶ F.mapLoc.prod' G.mapLoc ⋙ tensor (Loc T T) :=
    { app x := 𝟙 _
      naturality x y f := by
        induction f using hom_induction with | homMk t φ => ?_
        simp only [Functor.comp_map, Functor.prod'_map, tensor_map, mapLoc_map_homMk,
          loc_homMk_tensorHom_homMk, Category.comp_id, Category.id_comp]
        exact (loc_homMk_eq_homMk_iff _ _).2 ⟨Iso.refl _, by simp, by simp⟩ }
  refine Eq.trans ?_ (classifyingSpaceHomotopyGroupHom_prod'_comp_tensor F.mapLoc G.mapLoc _ _ x)
  refine DFunLike.congr_fun ((congrArg _ ?_).trans
    (NatTrans.classifyingSpaceHomotopyGroupHom_app_comp e _)) x
  simp only [inclusion_map_tensorHom_inclusion_map, loc_leftUnitor_hom]
  refine Eq.trans ?_ (Category.id_comp _).symm
  -- The unit object of `S⁻¹S` is `⟨𝟙_ (T × T)⟩` by definition.
  exact (congrArg _ (Prod.hom_ext (by simp) (by simp))).trans ((inclusion T (T × T)).map_comp
    (η (F.prod F) ⊗ₘ η (G.prod G)) (λ_ (𝟙_ (T × T))).hom)

/-! ### Functoriality of `K₀` -/

variable (S) in
/-- The base point of `K₀(S)` is the class of the vertex of the unit object. The left side has the
quotient type and not `KGroup S 0`, so that lemmas about functions on `KGroup S 0` match only after
rewriting with this lemma. -/
theorem mk_const_eq_pi0EquivZerothHomotopy_symm_mk_unitVertex :
    (⟦GenLoop.const⟧ : KGroup S 0) =
      HomotopyGroup.pi0EquivZerothHomotopy.symm (.mk (unitVertex S)) := by
  rw [← HomotopyGroup.pi0EquivZerothHomotopy.symm_apply_apply ⟦GenLoop.const⟧,
    HomotopyGroup.pi0EquivZerothHomotopy_mk, GenLoop.const_apply]

/-- **The map of `K₀` of a monoidal functor** `F : S ⥤ T`: it sends the path component of a point
of `K(S)` to that of its image under the map of classifying spaces of the functor
`S⁻¹F : (a, b) ↦ (F a, F b)`. -/
noncomputable def mapZero (F : S ⥤ T) [F.Monoidal] : KGroup S 0 → KGroup T 0 := fun x ↦
  HomotopyGroup.pi0EquivZerothHomotopy.symm
    (TopCat.zerothHomotopyFunctor.map F.mapLoc.classifyingSpaceMap
      (HomotopyGroup.pi0EquivZerothHomotopy x))

/-- The map of `K₀` sends the component of the vertex of `(a, b)` to that of `(F a, F b)`. -/
@[simp]
theorem mapZero_pi0EquivZerothHomotopy_symm_mk_vertex (F : S ⥤ T) [F.Monoidal] (x : Loc S S) :
    mapZero F (HomotopyGroup.pi0EquivZerothHomotopy.symm (.mk (vertex x))) =
      HomotopyGroup.pi0EquivZerothHomotopy.symm (.mk (vertex (F.mapLoc.obj x))) := by
  rw [mapZero, Equiv.apply_symm_apply]
  exact congrArg _ ((TopCat.zerothHomotopyFunctor_map_mk _ _).trans
    (congrArg _ (F.mapLoc.classifyingSpaceMap_vertex x)))

/-- Every element of `K₀(S)` is the class of the vertex of an object `(a, b)` of `S⁻¹S`. -/
theorem exists_pi0EquivZerothHomotopy_symm_mk_vertex_eq (x : KGroup S 0) :
    ∃ y : Loc S S, HomotopyGroup.pi0EquivZerothHomotopy.symm (.mk (vertex y)) = x := by
  obtain ⟨p, hp⟩ := Quotient.exists_rep (HomotopyGroup.pi0EquivZerothHomotopy x)
  obtain ⟨y, hy⟩ := exists_joined_vertex p
  exact ⟨y, (Equiv.symm_apply_eq _).2 ((Quotient.sound hy).trans hp)⟩

/-- A morphism `x ⟶ y` of `S⁻¹S` joins the vertices of `x` and `y`, so they have the same class in
`K₀(S)`. -/
theorem pi0EquivZerothHomotopy_symm_mk_vertex_eq_of_hom {x y : Loc S S} (f : x ⟶ y) :
    (HomotopyGroup.pi0EquivZerothHomotopy.symm (.mk (vertex x)) : KGroup S 0) =
      HomotopyGroup.pi0EquivZerothHomotopy.symm (.mk (vertex y)) :=
  congrArg _ (ZerothHomotopy.sound (edge f))

/-- The map of `K₀` of a monoidal functor preserves the base point. -/
@[simp]
theorem mapZero_mk_const (F : S ⥤ T) [F.Monoidal] :
    mapZero F ⟦GenLoop.const⟧ = ⟦GenLoop.const⟧ := by
  rw [mk_const_eq_pi0EquivZerothHomotopy_symm_mk_unitVertex S,
    mk_const_eq_pi0EquivZerothHomotopy_symm_mk_unitVertex T,
    mapZero_pi0EquivZerothHomotopy_symm_mk_vertex]
  exact pi0EquivZerothHomotopy_symm_mk_vertex_eq_of_hom ((inclusion T (T × T)).map (η (F.prod F)))

variable (S) in
/-- The identity functor induces the identity of `K₀`. -/
@[simp]
theorem mapZero_id : mapZero (𝟭 S) = id := by
  ext x
  obtain ⟨y, rfl⟩ := exists_pi0EquivZerothHomotopy_symm_mk_vertex_eq x
  rw [mapZero_pi0EquivZerothHomotopy_symm_mk_vertex]
  exact pi0EquivZerothHomotopy_symm_mk_vertex_eq_of_hom ((mapLocIdIso S).hom.app y)

/-- A composite of monoidal functors induces the composite of the maps of `K₀`. -/
theorem mapZero_comp (F : S ⥤ T) [F.Monoidal] (G : T ⥤ U) [G.Monoidal] :
    mapZero (F ⋙ G) = mapZero G ∘ mapZero F := by
  ext x
  obtain ⟨y, rfl⟩ := exists_pi0EquivZerothHomotopy_symm_mk_vertex_eq x
  rw [Function.comp_apply, mapZero_pi0EquivZerothHomotopy_symm_mk_vertex,
    mapZero_pi0EquivZerothHomotopy_symm_mk_vertex, mapZero_pi0EquivZerothHomotopy_symm_mk_vertex]
  exact pi0EquivZerothHomotopy_symm_mk_vertex_eq_of_hom ((F.mapLocCompIso G).hom.app y)

/-- **Monoidal functors related by a natural transformation induce the same map of `K₀`.** The
transformation need not be monoidal: its components at `a` and `b` join the vertices of
`(F a, F b)` and `(G a, G b)`. -/
theorem mapZero_eq_of_natTrans {F G : S ⥤ T} [F.Monoidal] [G.Monoidal] (τ : F ⟶ G) :
    mapZero F = mapZero G := by
  ext x
  obtain ⟨y, rfl⟩ := exists_pi0EquivZerothHomotopy_symm_mk_vertex_eq x
  rw [mapZero_pi0EquivZerothHomotopy_symm_mk_vertex, mapZero_pi0EquivZerothHomotopy_symm_mk_vertex]
  exact pi0EquivZerothHomotopy_symm_mk_vertex_eq_of_hom ((inclusion T (T × T)).map
    (Prod.mkHom (τ.app y.of.1) (τ.app y.of.2)))

end KGroup

end TauCeti.MonoidalActionCategory
