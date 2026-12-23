/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.HomotopyCategory.Shift
public import TauCeti.Algebra.Homology.Cube.Basic
public import TauCeti.Data.Finset.Image
import Mathlib.Tactic.LinearCombination

/-!
# Faces of a cube and their totalizations

Let `F : Finset ι ⥤ C` be a commutative cube indexed by a finite linearly ordered type `ι`. A face
of the cube is the set of vertices `S` with `A ⊆ S ⊆ A ∪ B`, for disjoint `A` and `B`. We describe
`B` by an order embedding `e : κ ↪o ι` whose range is disjoint from `A`, so that the face is itself
a cube `CategoryTheory.Functor.cubeFace F A e` indexed by `κ`, with the vertex `T` sent to
`F(A ∪ e(T))`. Taking for `e` the inclusion of a finite subset `B` of `ι` gives the face of the
statement above; taking for `e` the map `c.succAbove` gives the two faces of a cube indexed by
`Fin (n + 1)` in the direction of an index `c`.

The vertex `T` of the face has height `#T` in the totalization of the face and height `#A + #T`
in the totalization of `F`. The edge `T ⟶ T ∪ {t}` carries the sign `(-1) ^ #{s ∈ T | s < t}` in
the face, while inside `F` it carries `(-1) ^ #{b ∈ A ∪ e(T) | b < e t}`: the elements of `A`
below `e t` contribute an extra sign. The native shift of a cochain complex by `#A` multiplies the
differential by `(-1) ^ #A`, and the remaining discrepancy is a coboundary: with the vertex sign
`(-1) ^ ∑ t ∈ T, #{a ∈ A | e t < a}`, which counts the pairs `(a, t)` with `a ∈ A`, `t ∈ T` and
`a > e t`, the face is a signed copy of its own totalization, shifted by the height `#A`, inside the
totalization of `F`.

Precisely, `CategoryTheory.Functor.cubeFaceι` and `CategoryTheory.Functor.cubeFaceπ` include each
term of the totalization of the face into the term of `F` of height raised by `#A`, and project
back, multiplying the vertex `T` by its vertex sign. The projection is a retraction of the
inclusion (`CategoryTheory.Functor.cubeFaceι_cubeFaceπ`), and the differential of `F`, compressed
to the face, is the differential of the face times `(-1) ^ #A`
(`CategoryTheory.Functor.cubeFaceι_d_cubeFaceπ`). This holds for every face. When the face is
closed upwards in the cube, that is `A ∪ range e = ι`, the differential of `F` preserves it and
the inclusion is a cochain map from the face shifted by `#A`
(`CategoryTheory.Functor.cubeFaceComplexι`); when it is closed downwards, that is `A = ∅`, the
vertices outside it span a subcomplex and the projection is a cochain map onto the face
(`CategoryTheory.Functor.cubeFaceComplexπ`). Every face is a face closed downwards of the face
closed upwards with the same `A`, whose vertices are all the `S ⊇ A`.

For a single direction this is the decomposition of the cube complex into the two faces in that
direction, whose cone is `CategoryTheory.Functor.cubeComplexMappingConeIso`: the `0`-face is
closed downwards and the `1`-face, with `A` the singleton of the first index, is closed upwards,
with vertex signs `1`.

## Main definitions

* `CategoryTheory.Functor.cubeFace F A e`: the face `A ⊆ S ⊆ A ∪ range e` of the cube `F`, as a
  cube indexed by `κ`.
* `CategoryTheory.Functor.cubeFaceι F A e hAe h`, `CategoryTheory.Functor.cubeFaceπ F A e hAe h`:
  the signed inclusion of a term of the totalization of the face into the totalization of `F`,
  raising the degree by `#A`, and the signed projection back.
* `CategoryTheory.Functor.cubeFaceComplexι F A e hAe hA`: for a face closed upwards, the cochain
  map from the totalization of the face, shifted by `#A`, to the totalization of `F`.
* `CategoryTheory.Functor.cubeFaceComplexπ F e`: for a face closed downwards, the cochain map from
  the totalization of `F` onto that of the face.

## Main results

* `CategoryTheory.Functor.cubeFaceι_cubeFaceπ`: the projection is a retraction of the inclusion.
* `CategoryTheory.Functor.cubeFaceι_d_cubeFaceπ`: the differential of the cube compressed to a face
  is the differential of the face up to the sign `(-1) ^ #A` of the shift.

## References

* D. Bar-Natan, *Khovanov's homology for tangles and cobordisms*, Geom. Topol. 9 (2005),
  1443–1499, §2.7 (flattening of cubes).
-/

public section

noncomputable section

open CategoryTheory Limits Finset

universe w w' v u

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] {ι : Type w} [LinearOrder ι] {κ : Type w'} [LinearOrder κ]

section Face

variable (F : Finset ι ⥤ C) (A : Finset ι) (e : κ ↪o ι)

/-- The face of the cube `F` consisting of the vertices `S` with `A ⊆ S ⊆ A ∪ range e`, as a cube
indexed by `κ`: the vertex `T` is sent to `F(A ∪ e(T))`. -/
abbrev cubeFace : Finset κ ⥤ C :=
  -- `Monotone.functor` reads the function off the type of its proof, so `show` states it.
  (show Monotone fun T : Finset κ ↦ A ∪ T.map e.toEmbedding from
    fun _ _ h ↦ union_subset_union_right (map_subset_map.2 h)).functor ⋙ F

end Face

/-! ### Signs -/

section Signs

variable {A : Finset ι} {e : κ ↪o ι}

/-- The elements of `A ∪ e(T)` below `e t` are those of `A` below `e t` and the images of those
of `T` below `t`. -/
private lemma card_filter_union_map_lt (hAe : ∀ t, e t ∉ A) (T : Finset κ) (t : κ) :
    #{b ∈ A ∪ T.map e.toEmbedding | b < e t} = #{a ∈ A | a < e t} + #{s ∈ T | s < t} := by
  rw [filter_union, card_union_of_disjoint (disjoint_filter_filter (disjoint_left.2
    fun _ hx hx' ↦ by
      obtain ⟨s, -, rfl⟩ := mem_map.1 hx'
      exact hAe s hx)), filter_map, card_map]
  congr 2
  ext s
  simp

/-- The elements of `A` are split by a point `e t` outside `A`. -/
private lemma card_filter_lt_add_card_filter_gt (hAe : ∀ t, e t ∉ A) (t : κ) :
    #{a ∈ A | a < e t} + #{a ∈ A | e t < a} = #A := by
  rw [← card_filter_add_card_filter_not (s := A) (p := fun a ↦ a < e t)]
  congr 2
  refine filter_congr fun a ha ↦ ?_
  have : a ≠ e t := fun h ↦ hAe t (h ▸ ha)
  rw [not_lt]
  exact ⟨le_of_lt, fun h ↦ lt_of_le_of_ne h this.symm⟩

/-- The vertices of the cube adjacent to the vertex `A ∪ e(T)` of a face in the direction of
`e t` form the vertex `A ∪ e(T ∪ {t})` of the face. -/
private lemma insert_union_map (T : Finset κ) (t : κ) :
    insert (e t) (A ∪ T.map e.toEmbedding) = A ∪ (insert t T).map e.toEmbedding := by
  rw [map_insert, union_insert]
  rfl

/-- The vertex `A ∪ e(T)` of a face, enlarged by an index outside `A ∪ range e`, lies outside the
face. -/
private lemma insert_union_map_ne {T : Finset κ} {a : ι} (ha : a ∉ A ∪ T.map e.toEmbedding)
    (hae : a ∉ Set.range e) (T' : Finset κ) :
    A ∪ T'.map e.toEmbedding ≠ insert a (A ∪ T.map e.toEmbedding) := by
  intro h'
  have : a ∈ A ∪ T'.map e.toEmbedding := h' ▸ mem_insert_self _ _
  rcases mem_union.1 this with h₁ | h₁
  · exact ha (mem_union_left _ h₁)
  · obtain ⟨t, -, rfl⟩ := mem_map.1 h₁
    exact hae ⟨t, rfl⟩

/-- The index `e t` lies outside the vertex `A ∪ e(T)` of a face exactly when `t ∉ T`. -/
private lemma notMem_union_map (hAe : ∀ t, e t ∉ A) {T : Finset κ} {t : κ} (ht : t ∉ T) :
    e t ∉ A ∪ T.map e.toEmbedding := by
  simp [hAe t, ht]

/-- The vertex signs of a face, together with the edge sign inside the cube, give the edge sign
inside the face times the sign `(-1) ^ #A` of the shift. -/
private lemma cubeFace_sign (hAe : ∀ t, e t ∉ A) {T : Finset κ} {t : κ} (ht : t ∉ T) :
    (-1 : ℤ) ^ (∑ s ∈ T, #{a ∈ A | e s < a}) *
        ((-1 : ℤ) ^ #{b ∈ A ∪ T.map e.toEmbedding | b < e t} *
          (-1 : ℤ) ^ (∑ s ∈ insert t T, #{a ∈ A | e s < a})) =
      (-1 : ℤ) ^ #A * (-1 : ℤ) ^ #{s ∈ T | s < t} := by
  rw [sum_insert ht, card_filter_union_map_lt hAe, ← card_filter_lt_add_card_filter_gt hAe t]
  set N := ∑ s ∈ T, #{a ∈ A | e s < a}
  have hN : (-1 : ℤ) ^ N * (-1) ^ N = 1 := by rw [← mul_pow]; simp
  rw [pow_add, pow_add, pow_add]
  linear_combination ((-1 : ℤ) ^ #{a ∈ A | a < e t} * (-1) ^ #{s ∈ T | s < t} *
    (-1) ^ #{a ∈ A | e t < a}) * hN

/-- The vertex sign of a face squares to one. -/
private lemma cubeFace_sign_mul_self (T : Finset κ) :
    (-1 : ℤ) ^ (∑ s ∈ T, #{a ∈ A | e s < a}) * (-1 : ℤ) ^ (∑ s ∈ T, #{a ∈ A | e s < a}) = 1 := by
  rw [← mul_pow]
  simp

end Signs

/-! ### Directions of a face -/

section Directions

variable [Fintype ι] [Fintype κ] {A : Finset ι} {e : κ ↪o ι}

/-- The direction `e t` of the cube out of the vertex `A ∪ e(T)` of a face, for a direction
`t ∉ T` of the face. -/
private abbrev faceDirection (hAe : ∀ t, e t ∉ A) (T : Finset κ) (t : ↥(Tᶜ)) :
    ↥((A ∪ T.map e.toEmbedding)ᶜ) :=
  ⟨e t.val, mem_compl.2 (notMem_union_map hAe (mem_compl.1 t.property))⟩

private lemma faceDirection_injective (hAe : ∀ t, e t ∉ A) (T : Finset κ) :
    Function.Injective (faceDirection hAe T) :=
  fun _ _ h ↦ Subtype.ext (e.injective (Subtype.ext_iff.1 h))

/-- The directions of the cube out of the vertex `A ∪ e(T)` of a face other than those of the face
lie outside the range of `e`. -/
private lemma notMem_range_of_notMem_range_faceDirection (hAe : ∀ t, e t ∉ A) {T : Finset κ}
    {a : ↥((A ∪ T.map e.toEmbedding)ᶜ)} (ha : a ∉ Set.range (faceDirection hAe T)) :
    a.val ∉ Set.range e := by
  rintro ⟨t, ht⟩
  exact ha ⟨⟨t, mem_compl.2 fun htT ↦ mem_compl.1 a.property
    (ht ▸ mem_union_right _ (mem_map_of_mem _ htT))⟩, Subtype.ext ht⟩

end Directions

variable [Preadditive C] [HasFiniteBiproducts C] [Fintype ι] [Fintype κ]
  (F : Finset ι ⥤ C) (A : Finset ι) (e : κ ↪o ι) (hAe : ∀ t, e t ∉ A)

/-! ### The inclusion and projection of a face -/

/-- The inclusion of the term of degree `s` of the totalization of a face into the term of degree
`r = s + #A` of the totalization of the cube: the vertex `T` of the face is sent to the vertex
`A ∪ e(T)` of the cube, multiplied by the sign `(-1) ^ ∑ t ∈ T, #{a ∈ A | e t < a}`. -/
def cubeFaceι {s r : ℤ} (h : s + #A = r) :
    (F.cubeFace A e).cubeComplex.X s ⟶ F.cubeComplex.X r :=
  (F.cubeFace A e).cubeComplexDesc fun T ↦
    ((-1 : ℤ) ^ ∑ t ∈ T.val, #{a ∈ A | e t < a}) •
      F.cubeComplexι ⟨A ∪ T.val.map e.toEmbedding, by
        rw [card_union_map_of_forall_notMem hAe, Nat.cast_add, T.property]; omega⟩

/-- The projection of the term of degree `r = s + #A` of the totalization of the cube onto the
term of degree `s` of the totalization of a face: the vertex `A ∪ e(T)` of the cube is sent to the
vertex `T` of the face, multiplied by the sign `(-1) ^ ∑ t ∈ T, #{a ∈ A | e t < a}`, and the
vertices outside the face are sent to zero. -/
def cubeFaceπ {s r : ℤ} (h : s + #A = r) :
    F.cubeComplex.X r ⟶ (F.cubeFace A e).cubeComplex.X s :=
  (F.cubeFace A e).cubeComplexLift fun T ↦
    ((-1 : ℤ) ^ ∑ t ∈ T.val, #{a ∈ A | e t < a}) •
      F.cubeComplexπ ⟨A ∪ T.val.map e.toEmbedding, by
        rw [card_union_map_of_forall_notMem hAe, Nat.cast_add, T.property]; omega⟩

section Vertices

variable {s r : ℤ} (h : s + #A = r)

/-- The inclusion of a face sends its vertex `T` to the vertex `A ∪ e(T)` of the cube, with the
vertex sign. -/
@[reassoc (attr := simp)]
lemma cubeComplexι_cubeFaceι (T : {T : Finset κ // (#T : ℤ) = s}) :
    (F.cubeFace A e).cubeComplexι T ≫ F.cubeFaceι A e hAe h =
      ((-1 : ℤ) ^ ∑ t ∈ T.val, #{a ∈ A | e t < a}) •
        F.cubeComplexι ⟨A ∪ T.val.map e.toEmbedding, by
          rw [card_union_map_of_forall_notMem hAe, Nat.cast_add, T.property]; omega⟩ :=
  (F.cubeFace A e).ι_cubeComplexDesc _ T

/-- The projection onto a face, read at its vertex `T`, is the projection onto the vertex
`A ∪ e(T)` of the cube, with the vertex sign. -/
@[reassoc (attr := simp)]
lemma cubeFaceπ_cubeComplexπ (T : {T : Finset κ // (#T : ℤ) = s}) :
    F.cubeFaceπ A e hAe h ≫ (F.cubeFace A e).cubeComplexπ T =
      ((-1 : ℤ) ^ ∑ t ∈ T.val, #{a ∈ A | e t < a}) •
        F.cubeComplexπ ⟨A ∪ T.val.map e.toEmbedding, by
          rw [card_union_map_of_forall_notMem hAe, Nat.cast_add, T.property]; omega⟩ :=
  (F.cubeFace A e).cubeComplexLift_π _ T

/-- The projection onto a face sends the vertex `A ∪ e(T)` of the cube to the vertex `T` of the
face, with the vertex sign. -/
@[reassoc (attr := simp)]
lemma cubeComplexι_cubeFaceπ (T : {T : Finset κ // (#T : ℤ) = s}) :
    F.cubeComplexι ⟨A ∪ T.val.map e.toEmbedding, by
      rw [card_union_map_of_forall_notMem hAe, Nat.cast_add, T.property]; omega⟩ ≫
        F.cubeFaceπ A e hAe h =
      ((-1 : ℤ) ^ ∑ t ∈ T.val, #{a ∈ A | e t < a}) • (F.cubeFace A e).cubeComplexι T := by
  refine cubeComplex_hom_ext' _ fun T' ↦ ?_
  rw [Category.assoc, cubeFaceπ_cubeComplexπ, Preadditive.comp_zsmul, Preadditive.zsmul_comp]
  by_cases hT : T = T'
  · subst hT
    simp
  · rw [cubeComplexι_π_of_ne _ fun h' ↦ hT (Subtype.ext
      (union_map_injective_of_forall_notMem hAe (Subtype.ext_iff.1 h'))),
      cubeComplexι_π_of_ne _ hT, smul_zero, smul_zero]

/-- The projection onto a face vanishes on the vertices of the cube outside the face. -/
@[reassoc]
lemma cubeComplexι_cubeFaceπ_eq_zero (S : {S : Finset ι // (#S : ℤ) = r})
    (hS : ∀ T : Finset κ, A ∪ T.map e.toEmbedding ≠ S.val) :
    F.cubeComplexι S ≫ F.cubeFaceπ A e hAe h = 0 := by
  refine cubeComplex_hom_ext' _ fun T ↦ ?_
  rw [Category.assoc, cubeFaceπ_cubeComplexπ, Preadditive.comp_zsmul,
    cubeComplexι_π_of_ne _ fun h' ↦ hS T.val (Subtype.ext_iff.1 h').symm, smul_zero, zero_comp]

/-- The projection onto a face is a retraction of the inclusion of the face. -/
@[reassoc (attr := simp)]
lemma cubeFaceι_cubeFaceπ : F.cubeFaceι A e hAe h ≫ F.cubeFaceπ A e hAe h = 𝟙 _ := by
  refine cubeComplex_hom_ext _ fun T ↦ ?_
  rw [cubeComplexι_cubeFaceι_assoc, Preadditive.zsmul_comp, cubeComplexι_cubeFaceπ, smul_smul,
    cubeFace_sign_mul_self, one_smul, Category.comp_id]

/-! ### The differential on a face -/

/-- An edge map followed by the inclusion of its target vertex only depends on the target vertex
up to equality. -/
private lemma map_homOfLE_comp_cubeComplexι_congr {r : ℤ} {S U U' : Finset ι} (e : U = U')
    (h : S ⊆ U) (hU : (#U : ℤ) = r) :
    F.map (homOfLE h) ≫ F.cubeComplexι ⟨U, hU⟩ =
      F.map (homOfLE (e ▸ h)) ≫ F.cubeComplexι ⟨U', e ▸ hU⟩ := by
  subst e
  rfl

/-- The cube differential out of the vertex `A ∪ e(T)` of a face, in the direction of `e t` with
`t ∉ T`, followed by the projection onto the face: the edge map of the face in the direction of
`t`, with the vertex sign of its target and the edge sign inside the cube. -/
private lemma edge_comp_cubeFaceπ {s' r' : ℤ} (h' : s' + #A = r') (T : Finset κ) (t : κ)
    (hU : (#(insert (e t) (A ∪ T.map e.toEmbedding)) : ℤ) = r')
    (hT : (#(insert t T) : ℤ) = s') :
    F.map (homOfLE ((A ∪ T.map e.toEmbedding).subset_insert (e t))) ≫
        F.cubeComplexι ⟨_, hU⟩ ≫ F.cubeFaceπ A e hAe h' =
      ((-1 : ℤ) ^ ∑ s ∈ insert t T, #{a ∈ A | e s < a}) •
        (F.cubeFace A e).map (homOfLE (T.subset_insert t)) ≫
          (F.cubeFace A e).cubeComplexι ⟨insert t T, hT⟩ := by
  rw [← Category.assoc, map_homOfLE_comp_cubeComplexι_congr F (insert_union_map T t),
    Category.assoc,
    cubeComplexι_cubeFaceπ F A e hAe h' ⟨insert t T, hT⟩, Preadditive.comp_zsmul]
  -- The edge map of the face is the edge map of the cube between the same vertices.
  rfl

/-- The compression of the cube differential to a face, read at the vertex `T` of the face. -/
private lemma cubeComplexι_cubeFaceι_d_cubeFaceπ {s' r' : ℤ} (h' : s' + #A = r') (hs : s + 1 = s')
    (hr : r + 1 = r') (T : {T : Finset κ // (#T : ℤ) = s}) :
    (F.cubeFace A e).cubeComplexι T ≫ F.cubeFaceι A e hAe h ≫ F.cubeComplex.d r r' ≫
        F.cubeFaceπ A e hAe h' =
      ((-1 : ℤ) ^ #A) • (F.cubeFace A e).cubeComplexι T ≫ (F.cubeFace A e).cubeComplex.d s s' := by
  subst hs hr
  rw [cubeComplexι_cubeFaceι_assoc, Preadditive.zsmul_comp, ι_cubeComplex_d_assoc,
    ι_cubeComplex_d]
  simp only [Finset.smul_sum, Preadditive.sum_comp, Preadditive.zsmul_comp, Category.assoc]
  symm
  -- The directions of the face out of `T` are the directions `e t` of the cube with `t ∉ T`; the
  -- other directions of the cube out of `A ∪ e(T)` leave the face.
  refine Fintype.sum_of_injective (faceDirection hAe T.val) (faceDirection_injective hAe T.val)
    _ _ ?_ ?_
  · intro a ha
    rw [cubeComplexι_cubeFaceπ_eq_zero _ _ _ _ _ _ (insert_union_map_ne (mem_compl.1 a.property)
      (notMem_range_of_notMem_range_faceDirection hAe ha)), comp_zero, smul_zero, smul_zero]
  · rintro ⟨t, ht⟩
    dsimp only
    rw [edge_comp_cubeFaceπ F A e hAe h' T.val t _
      (by rw [card_insert_of_notMem (mem_compl.1 ht), Nat.cast_succ, T.property])]
    simp only [smul_smul]
    rw [cubeFace_sign hAe (mem_compl.1 ht)]

/-- **The differential of the cube compressed to a face.** The inclusion of a face, followed by
the differential of the totalization of the cube and the projection onto the face, is the
differential of the totalization of the face multiplied by `(-1) ^ #A`, the sign of the shift of
cochain complexes by the height `#A`. -/
@[reassoc]
lemma cubeFaceι_d_cubeFaceπ {s' r' : ℤ} (h' : s' + #A = r') :
    F.cubeFaceι A e hAe h ≫ F.cubeComplex.d r r' ≫ F.cubeFaceπ A e hAe h' =
      ((-1 : ℤ) ^ #A) • (F.cubeFace A e).cubeComplex.d s s' := by
  by_cases hs : s + 1 = s'
  · refine cubeComplex_hom_ext _ fun T ↦ ?_
    rw [F.cubeComplexι_cubeFaceι_d_cubeFaceπ A e hAe h h' hs (by omega), Preadditive.comp_zsmul]
  · rw [F.cubeComplex.shape r r' (by simp; omega), (F.cubeFace A e).cubeComplex.shape s s'
      (by simpa using hs), zero_comp, comp_zero, smul_zero]

end Vertices

/-! ### Faces closed upwards -/

variable {A e} in
/-- On a face closed upwards, the cube differential out of a vertex of the face stays in the face:
the inclusion of the face commutes with the differentials, up to the sign of the shift. -/
private lemma cubeFaceι_d (hA : ∀ x, x ∉ A → x ∈ Set.range e) {s r s' r' : ℤ} (h : s + #A = r)
    (h' : s' + #A = r')
    (hs : s + 1 = s') (hr : r + 1 = r') :
    F.cubeFaceι A e hAe h ≫ F.cubeComplex.d r r' =
      ((-1 : ℤ) ^ #A) • (F.cubeFace A e).cubeComplex.d s s' ≫ F.cubeFaceι A e hAe h' := by
  subst hs hr
  refine cubeComplex_hom_ext _ fun T ↦ ?_
  rw [cubeComplexι_cubeFaceι_assoc, Preadditive.zsmul_comp, ι_cubeComplex_d, Preadditive.comp_zsmul,
    ι_cubeComplex_d_assoc]
  simp only [Finset.smul_sum, Preadditive.sum_comp, Preadditive.zsmul_comp, Category.assoc]
  symm
  -- Every direction of the cube out of `A ∪ e(T)` is `e t` for a direction `t` of the face.
  refine Fintype.sum_of_injective (faceDirection hAe T.val) (faceDirection_injective hAe T.val)
    _ _ ?_ ?_
  · intro a ha
    exact (notMem_range_of_notMem_range_faceDirection hAe ha
      (hA a fun haA ↦ mem_compl.1 a.property (mem_union_left _ haA))).elim
  · rintro ⟨t, ht⟩
    dsimp only
    rw [cubeComplexι_cubeFaceι, Preadditive.comp_zsmul]
    simp only [smul_smul]
    rw [← mul_assoc, ← cubeFace_sign hAe (mem_compl.1 ht), mul_assoc, mul_assoc,
      cubeFace_sign_mul_self, mul_one]
    congr 1
    -- The edge map of the face is the edge map of the cube between the same vertices.
    exact (map_homOfLE_comp_cubeComplexι_congr F (insert_union_map T.val t) _ _).symm

/-- **A face closed upwards is a subcomplex.** When `A ∪ range e` is the whole index type, the
vertices `A ⊆ S` of the face are closed under the edges of the cube, and the signed inclusion of
the face is a cochain map from its totalization, shifted by the height `#A`, to the totalization of
the cube. -/
def cubeFaceComplexι (hA : ∀ x, x ∉ A → x ∈ Set.range e) :
    (F.cubeFace A e).cubeComplex⟦-(#A : ℤ)⟧ ⟶ F.cubeComplex where
  f p := F.cubeFaceι A e hAe (s := p + -#A) (r := p) (by omega)
  comm' := by
    rintro p _ rfl
    rw [F.cubeFaceι_d hAe hA (s' := p + 1 + -#A) _ (by omega) (by omega) rfl,
      CochainComplex.shiftFunctor_obj_d', Int.negOnePow_neg, Units.smul_def,
      Int.coe_negOnePow_natCast, Preadditive.zsmul_comp]

/-- The cochain map `Functor.cubeFaceComplexι` is the signed inclusion of the face in each
degree. -/
@[simp]
lemma cubeFaceComplexι_f (hA : ∀ x, x ∉ A → x ∈ Set.range e) (p : ℤ) :
    (F.cubeFaceComplexι A e hAe hA).f p = F.cubeFaceι A e hAe (s := p + -#A) (r := p) (by omega) :=
  (rfl)

/-- The inclusion of a face closed upwards is a monomorphism, split in each degree by the
projection onto the face. -/
instance (hA : ∀ x, x ∉ A → x ∈ Set.range e) : Mono (F.cubeFaceComplexι A e hAe hA) :=
  HomologicalComplex.mono_of_mono_f _ fun p ↦ by
    rw [cubeFaceComplexι_f]
    exact SplitMono.mono ⟨F.cubeFaceπ A e hAe (s := p + -#A) (r := p) (by omega),
      F.cubeFaceι_cubeFaceπ A e hAe _⟩

/-! ### Faces closed downwards -/

omit hAe

variable {e} in
/-- On a face closed downwards, the vertices of the cube outside the face are closed under the
edges of the cube: the projection onto the face commutes with the differentials. -/
private lemma d_cubeFaceπ {r r' : ℤ} (hr : r + 1 = r') :
    F.cubeComplex.d r r' ≫ F.cubeFaceπ ∅ e (fun _ ↦ notMem_empty _) (s := r') (r := r') (by simp) =
      F.cubeFaceπ ∅ e (fun _ ↦ notMem_empty _) (s := r) (r := r) (by simp) ≫
        (F.cubeFace ∅ e).cubeComplex.d r r' := by
  subst hr
  refine cubeComplex_hom_ext _ fun ⟨S, hS⟩ ↦ ?_
  by_cases hface : ∃ T : Finset κ, ∅ ∪ T.map e.toEmbedding = S
  · obtain ⟨T, rfl⟩ := hface
    have hTr : (#T : ℤ) = r := by simpa using hS
    have hι := F.cubeComplexι_cubeFaceι ∅ e (fun _ ↦ notMem_empty _) (s := r) (r := r) (by simp)
      ⟨T, hTr⟩
    simp only [filter_empty, card_empty, sum_const_zero, pow_zero, one_smul] at hι
    rw [← hι, Category.assoc, F.cubeFaceι_d_cubeFaceπ, Category.assoc, cubeFaceι_cubeFaceπ_assoc]
    simp
  · push Not at hface
    rw [cubeComplexι_cubeFaceπ_eq_zero_assoc _ _ _ _ _ _ hface, zero_comp, ι_cubeComplex_d_assoc,
      Preadditive.sum_comp]
    refine Finset.sum_eq_zero fun ⟨a, ha⟩ _ ↦ ?_
    rw [Preadditive.zsmul_comp, Category.assoc, cubeComplexι_cubeFaceπ_eq_zero, comp_zero,
      smul_zero]
    -- Removing the index `a` from a vertex of the face gives a vertex of the face, so `S` would
    -- lie in the face.
    intro T' hT'
    rw [empty_union] at hT'
    have haT' : a ∈ T'.map e.toEmbedding := by
      rw [hT']
      exact mem_insert_self a S
    obtain ⟨t, -, rfl⟩ := mem_map.1 haT'
    refine hface (T'.erase t) ?_
    rw [empty_union, map_erase, hT']
    exact erase_insert (mem_compl.1 ha)

/-- **A face closed downwards is a quotient complex.** The vertices `S ⊆ range e` of the cube form
a face, the vertices outside it are closed under the edges of the cube, and the projection onto the
face is a cochain map from the totalization of the cube onto that of the face. -/
def cubeFaceComplexπ : F.cubeComplex ⟶ (F.cubeFace ∅ e).cubeComplex where
  f p := F.cubeFaceπ ∅ e (fun _ ↦ notMem_empty _) (s := p) (r := p) (by simp)
  comm' := by
    rintro p _ rfl
    exact (F.d_cubeFaceπ (e := e) rfl).symm

/-- The cochain map `Functor.cubeFaceComplexπ` is the projection onto the face in each degree. -/
@[simp]
lemma cubeFaceComplexπ_f (p : ℤ) :
    (F.cubeFaceComplexπ e).f p =
      F.cubeFaceπ ∅ e (fun _ ↦ notMem_empty _) (s := p) (r := p) (by simp) :=
  (rfl)

/-- The projection onto a face closed downwards is an epimorphism, split in each degree by the
inclusion of the face. -/
instance : Epi (F.cubeFaceComplexπ e) :=
  HomologicalComplex.epi_of_epi_f _ fun p ↦ by
    rw [cubeFaceComplexπ_f]
    exact SplitEpi.epi ⟨F.cubeFaceι ∅ e (fun _ ↦ notMem_empty _) (s := p) (r := p) (by simp),
      F.cubeFaceι_cubeFaceπ ∅ e _ _⟩

end CategoryTheory.Functor
