/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Skeleton
public import TauCeti.AlgebraicTopology.ClassifyingSpace.Category.PiZero
public import TauCeti.CategoryTheory.Monoidal.Action.ActionCategory.KGroup
public import TauCeti.CategoryTheory.Monoidal.Skeleton
public import TauCeti.GroupTheory.MonoidLocalization.GrothendieckGroup

/-!
# `π₀` of `S⁻¹S` is the Grothendieck group of the monoid of components

Let `S` be a braided monoidal groupoid. The isomorphism classes of objects of `S` form a
commutative monoid under the tensor product, Mathlib's `CategoryTheory.Skeleton S`, and we write
`[a]` for the class of an object `a`. This file identifies the connected components of Quillen's
category `S⁻¹S` (`TauCeti.MonoidalActionCategory.Loc S S`), and hence the path components
`K₀(S) = π₀(K(S))` of the K-theory space `K(S) = B(S⁻¹S)`, with the Grothendieck group of this
monoid, by `(a, b) ↦ [a] / [b]` (written additively, `[a] - [b]`).

* A morphism `(a, b) ⟶ (a', b')` of `S⁻¹S` is represented by an object `t` with morphisms
  `t ⊗ a ⟶ a'` and `t ⊗ b ⟶ b'`. In a groupoid these are isomorphisms, so `[a'] = [t] [a]` and
  `[b'] = [t] [b]`, and `[a'] / [b'] = [a] / [b]`: the class is constant on components.
* Conversely, if `[a] / [b] = [a'] / [b']`, then `c [a] [b'] = c [a'] [b]` for some class
  `c = [u]`. Translating `(a, b)` by `u ⊗ b'` and `(a', b')` by `u ⊗ b` gives isomorphic objects
  of `S × S`, so `(a, b)` and `(a', b')` lie in the same component.
* Every element of the Grothendieck group is a quotient `[a] / [b]`.

Under this identification the tensor product of `S⁻¹S` induces multiplication, the coordinate swap
`(a, b) ↦ (b, a)` induces inversion, the inclusion `s ↦ (s, 𝟙_ S)` induces the canonical map
`[s] ↦ [s]` from the monoid to its Grothendieck group, and the unit object `(𝟙_ S, 𝟙_ S)`, the base
point of `K(S)`, goes to `1`.

Only the first step uses that `S` is a groupoid, and without it the class is not constant on
components. For the poset `ℕ` under addition, the object `t = 0` with the morphisms `0 + 0 ≤ 1`
and `0 + 0 ≤ 0` represents a morphism `(0, 0) ⟶ (1, 0)` of `S⁻¹S`, while the classes `[0] / [0]`
and `[1] / [0]` differ in the Grothendieck group `ℤ` of `ℕ`.

## Main definitions

* `TauCeti.MonoidalActionCategory.locClass`: the class `[a] / [b]` of an object `(a, b)` of
  `S⁻¹S`.
* `TauCeti.MonoidalActionCategory.locComponentsEquiv`: the bijection between the connected
  components of `S⁻¹S` and the Grothendieck group.
* `TauCeti.MonoidalActionCategory.kTheorySpaceZerothHomotopyEquiv` and
  `TauCeti.MonoidalActionCategory.kGroupZeroEquiv`: the resulting bijections from the path
  components of `K(S)` and from `K₀(S)` to the Grothendieck group.
* `TauCeti.MonoidalActionCategory.skeletonMulEquivOfRank`: the isomorphism from the monoid of
  isomorphism classes to `ℕ` given by an additive rank which classifies the objects.
* `TauCeti.MonoidalActionCategory.kGroupZeroEquivInt`: the bijection `K₀(S) ≃ ℤ` if an additive rank
  identifies the monoid of isomorphism classes with `ℕ`.

## Main results

* `TauCeti.MonoidalActionCategory.locClass_eq_locClass_iff`: two objects of `S⁻¹S` have the same
  class exactly when they are joined by a zigzag of morphisms.
* `TauCeti.MonoidalActionCategory.locClass_tensorObj`,
  `TauCeti.MonoidalActionCategory.locClass_locSwap` and
  `TauCeti.MonoidalActionCategory.locClass_locInclusion_obj`: the class is multiplicative,
  inverted by the swap, and restricts to the canonical map on the inclusion `s ↦ (s, 𝟙_ S)`.
* `TauCeti.MonoidalActionCategory.kGroupZeroEquiv_mapZero`: the identification of `K₀(S)` is natural
  in monoidal functors.
* `TauCeti.MonoidalActionCategory.kGroupZeroEquiv_mapZero_prod'_comp_tensor`: the functor
  `s ↦ F s ⊗ G s` induces the product of the maps of `F` and `G` on `K₀`.

## References

* D. Grayson, *Higher algebraic K-theory II (after Daniel Quillen)*, in *Algebraic K-theory
  (Evanston 1976)*, Lecture Notes in Math. 551, Springer, 1976, pp. 217–240.
* C. A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Grad. Stud. Math. 145, AMS,
  2013, Chapter IV, Lemma 4.3.1 and its proof, p. IV.38.
-/

public section

universe v u

open CategoryTheory MonoidalCategory MonoidalLeftAction Algebra
open TauCeti.CategoryTheory TauCeti.CategoryTheory.classifyingSpace

namespace TauCeti.MonoidalActionCategory

variable {S : Type u} [Category.{v} S] [MonoidalCategory S] [BraidedCategory S]

/-- The class `[a] / [b]` of an object `(a, b)` of `S⁻¹S` in the Grothendieck group of the
commutative monoid of isomorphism classes of objects of `S`. -/
noncomputable def locClass (x : Loc S S) : GrothendieckGroup (Skeleton S) :=
  GrothendieckGroup.of (toSkeleton x.of.1) / GrothendieckGroup.of (toSkeleton x.of.2)

/-- The class of `(a, b)` is `[a] / [b]`. -/
lemma locClass_def (x : Loc S S) :
    locClass x =
      GrothendieckGroup.of (toSkeleton x.of.1) / GrothendieckGroup.of (toSkeleton x.of.2) :=
  (rfl)

/-- The class of `(a, b)` is `[a] / [b]`. -/
@[simp]
lemma locClass_mk (a b : S) :
    locClass (⟨(a, b)⟩ : Loc S S) =
      GrothendieckGroup.of (toSkeleton a) / GrothendieckGroup.of (toSkeleton b) :=
  (rfl)

/-- The class of `(a, b) ⊗ (a', b') = (a ⊗ a', b ⊗ b')` is the product of the classes. -/
@[simp]
lemma locClass_tensorObj (x y : Loc S S) : locClass (x ⊗ y) = locClass x * locClass y := by
  simp only [locClass_def, loc_tensorObj_of, prodMonoidal_tensorObj, Skeleton.toSkeleton_tensorObj,
    map_mul, div_mul_div_comm]

/-- The unit object `(𝟙_ S, 𝟙_ S)` of `S⁻¹S` has class `1`. -/
@[simp]
lemma locClass_tensorUnit : locClass (𝟙_ (Loc S S)) = 1 := by
  simp [locClass_def]

/-- The coordinate swap `(a, b) ↦ (b, a)` inverts the class. -/
lemma locClass_locSwap (x : Loc S S) : locClass ((locSwap S).obj x) = (locClass x)⁻¹ := by
  simp only [locClass_def, locSwap_obj, inv_div]

/-- The inclusion `s ↦ (s, 𝟙_ S)` followed by the class is the canonical map `[s] ↦ [s]` from the
monoid of isomorphism classes to its Grothendieck group. -/
lemma locClass_locInclusion_obj (s : S) :
    locClass ((locInclusion S).obj s) = GrothendieckGroup.of (toSkeleton s) := by
  simp only [locClass_def, locInclusion_obj, ← Skeleton.one_eq, map_one, div_one]

/-- The functor `(a, b) ↦ (F a, F b)` of `S⁻¹S` induced by a monoidal functor `F` acts on classes by
the homomorphism of Grothendieck groups induced by `[a] ↦ [F a]`. -/
lemma locClass_mapLoc_obj {T : Type*} [Category* T] [MonoidalCategory T] [BraidedCategory T]
    (F : S ⥤ T) [F.Monoidal] (x : Loc S S) :
    locClass (F.mapLoc.obj x) = GrothendieckGroup.map (Skeleton.monoidHom F) (locClass x) := by
  rw [locClass_def, locClass_def, map_div, GrothendieckGroup.map_of, GrothendieckGroup.map_of,
    Skeleton.monoidHom_toSkeleton, Skeleton.monoidHom_toSkeleton]
  simp only [Functor.mapLoc_obj, Functor.prod_obj]

/-- Every element of the Grothendieck group is the class of an object of `S⁻¹S`. -/
lemma locClass_surjective : Function.Surjective (locClass (S := S)) := by
  intro z
  obtain ⟨a, b, h⟩ := GrothendieckGroup.exists_mul_of_eq_of z
  exact ⟨⟨((fromSkeleton S).obj a, (fromSkeleton S).obj b)⟩, by
    rw [locClass_mk, toSkeleton_fromSkeleton_obj, toSkeleton_fromSkeleton_obj, ← h,
      mul_div_cancel_right]⟩

/-- Objects of `S⁻¹S` with the same class are joined by a zigzag of morphisms. -/
lemma zigzag_of_locClass_eq {x y : Loc S S} (h : locClass x = locClass y) : Zigzag x y := by
  rw [locClass_def, locClass_def, div_eq_div_iff_mul_eq_mul, ← map_mul, ← map_mul] at h
  obtain ⟨c, hc⟩ := (Localization.monoidOf (⊤ : Submonoid (Skeleton S))).eq_iff_exists.1 h
  obtain ⟨u, hu⟩ : ∃ u : S, toSkeleton u = (c : Skeleton S) :=
    ⟨(fromSkeleton S).obj c, toSkeleton_fromSkeleton_obj (c : Skeleton S)⟩
  -- The translations of `x` by `u ⊗ y.of.2` and of `y` by `u ⊗ x.of.2` are isomorphic in `S × S`.
  have e₁ : Nonempty ((u ⊗ y.of.2) ⊗ x.of.1 ≅ (u ⊗ x.of.2) ⊗ y.of.1) := by
    rw [← toSkeleton_eq_toSkeleton_iff]
    simp only [Skeleton.toSkeleton_tensorObj, hu]
    calc (c : Skeleton S) * toSkeleton y.of.2 * toSkeleton x.of.1
        = c * (toSkeleton x.of.1 * toSkeleton y.of.2) := by ac_rfl
      _ = c * (toSkeleton y.of.1 * toSkeleton x.of.2) := hc
      _ = c * toSkeleton x.of.2 * toSkeleton y.of.1 := by ac_rfl
  have e₂ : Nonempty ((u ⊗ y.of.2) ⊗ x.of.2 ≅ (u ⊗ x.of.2) ⊗ y.of.2) := by
    rw [← toSkeleton_eq_toSkeleton_iff]
    simp only [Skeleton.toSkeleton_tensorObj, mul_right_comm]
  let e : (u ⊗ y.of.2) ⊙ₗ x.of ≅ (u ⊗ x.of.2) ⊙ₗ y.of := e₁.some.prod e₂.some
  exact (Zigzag.of_hom (translationHom _ x.of ≫ (inclusion S (S × S)).map e.hom)).trans
    (Zigzag.of_inv (translationHom _ y.of))

section Groupoid

variable [IsGroupoid S]

/-- In a groupoid, the class is constant along morphisms of `S⁻¹S`. -/
lemma locClass_eq_of_hom {x y : Loc S S} (f : x ⟶ y) : locClass x = locClass y := by
  induction f using hom_induction with | homMk t φ => ?_
  have h₁ : toSkeleton (t ⊗ x.of.1) = toSkeleton y.of.1 := by
    simpa using congr_toSkeleton_of_iso (asIso φ.1)
  have h₂ : toSkeleton (t ⊗ x.of.2) = toSkeleton y.of.2 := by
    simpa using congr_toSkeleton_of_iso (asIso φ.2)
  rw [locClass_def, locClass_def, ← h₁, ← h₂, Skeleton.toSkeleton_tensorObj,
    Skeleton.toSkeleton_tensorObj, map_mul, map_mul, mul_div_mul_left_eq_div]

/-- In a groupoid, objects of `S⁻¹S` joined by a zigzag of morphisms have the same class. -/
lemma locClass_eq_of_zigzag {x y : Loc S S} (h : Zigzag x y) : locClass x = locClass y := by
  induction h with
  | refl => rfl
  | tail _ h ih =>
    obtain ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩ := h
    · exact ih.trans (locClass_eq_of_hom f)
    · exact ih.trans (locClass_eq_of_hom f).symm

/-- In a groupoid, two objects of `S⁻¹S` have the same class exactly when they are joined by a
zigzag of morphisms, that is, when they lie in the same connected component. -/
lemma locClass_eq_locClass_iff {x y : Loc S S} : locClass x = locClass y ↔ Zigzag x y :=
  ⟨zigzag_of_locClass_eq, locClass_eq_of_zigzag⟩

variable (S) in
/-- **`π₀` of `S⁻¹S` is the Grothendieck group.** For a braided monoidal groupoid `S`, the
connected components of `S⁻¹S` correspond to the elements of the Grothendieck group of the monoid
of isomorphism classes of objects of `S`, the component of `(a, b)` to `[a] / [b]`. -/
noncomputable def locComponentsEquiv :
    ConnectedComponents (Loc S S) ≃ GrothendieckGroup (Skeleton S) :=
  Equiv.ofBijective (Quotient.lift locClass fun _ _ ↦ locClass_eq_of_zigzag)
    ⟨fun p q ↦ Quotient.inductionOn₂ p q fun _ _ h ↦ Quotient.sound (zigzag_of_locClass_eq h),
      fun z ↦ let ⟨x, hx⟩ := locClass_surjective z; ⟨.mk x, hx⟩⟩

/-- The component of `(a, b)` corresponds to `[a] / [b]`. -/
@[simp]
lemma locComponentsEquiv_mk (x : Loc S S) :
    locComponentsEquiv S (CategoryTheory.ConnectedComponents.mk x) = locClass x :=
  (rfl)

/-- The class `[a] / [b]` corresponds to the component of `(a, b)`. -/
@[simp]
lemma locComponentsEquiv_symm_locClass (x : Loc S S) :
    (locComponentsEquiv S).symm (locClass x) = CategoryTheory.ConnectedComponents.mk x :=
  (Equiv.symm_apply_eq _).2 (locComponentsEquiv_mk x).symm

/-- The class `1` corresponds to the component of the unit object `(𝟙_ S, 𝟙_ S)`. -/
@[simp]
lemma locComponentsEquiv_symm_one :
    (locComponentsEquiv S).symm 1 = CategoryTheory.ConnectedComponents.mk (𝟙_ (Loc S S)) := by
  rw [← locClass_tensorUnit, locComponentsEquiv_symm_locClass]

variable (S) in
/-- The path components of the K-theory space `K(S) = B(S⁻¹S)` of a braided monoidal groupoid `S`
correspond to the elements of the Grothendieck group of the monoid of isomorphism classes of
objects of `S`: the path component of the vertex of `(a, b)` corresponds to `[a] / [b]`. -/
noncomputable def kTheorySpaceZerothHomotopyEquiv :
    ZerothHomotopy (kTheorySpace S) ≃ GrothendieckGroup (Skeleton S) :=
  (zerothHomotopyEquiv (Loc S S)).trans (locComponentsEquiv S)

/-- The path component of the vertex of `(a, b)` corresponds to `[a] / [b]`. -/
@[simp]
lemma kTheorySpaceZerothHomotopyEquiv_mk_vertex (x : Loc S S) :
    kTheorySpaceZerothHomotopyEquiv S (.mk (vertex x)) = locClass x := by
  rw [kTheorySpaceZerothHomotopyEquiv, Equiv.trans_apply, zerothHomotopyEquiv_mk_vertex,
    locComponentsEquiv_mk]

/-- The class `[a] / [b]` corresponds to the path component of the vertex of `(a, b)`. -/
@[simp]
lemma kTheorySpaceZerothHomotopyEquiv_symm_locClass (x : Loc S S) :
    (kTheorySpaceZerothHomotopyEquiv S).symm (locClass x) = .mk (vertex x) :=
  (Equiv.symm_apply_eq _).2 (kTheorySpaceZerothHomotopyEquiv_mk_vertex x).symm

/-- The path component of the base point of `K(S)`, the vertex of the unit object, corresponds to
`1`. -/
lemma kTheorySpaceZerothHomotopyEquiv_mk_unitVertex :
    kTheorySpaceZerothHomotopyEquiv S (.mk (unitVertex S)) = 1 :=
  (kTheorySpaceZerothHomotopyEquiv_mk_vertex _).trans locClass_tensorUnit

/-- The class `1` corresponds to the path component of the base point of `K(S)`. -/
@[simp]
lemma kTheorySpaceZerothHomotopyEquiv_symm_one :
    (kTheorySpaceZerothHomotopyEquiv S).symm 1 = .mk (unitVertex S) :=
  (Equiv.symm_apply_eq _).2 kTheorySpaceZerothHomotopyEquiv_mk_unitVertex.symm

variable (S) in
/-- **`K₀(S)` as a set is the Grothendieck group.** For a braided monoidal groupoid `S`, the
elements of the pointed set `K₀(S) = π₀(K(S))` correspond to the elements of the Grothendieck group
of the monoid of isomorphism classes of objects of `S`: the class of the vertex of `(a, b)`
corresponds to `[a] / [b]`. Under this bijection the tensor product and the swap of `S⁻¹S` induce
multiplication and inversion, by `locClass_tensorObj` and `locClass_locSwap`. -/
noncomputable def kGroupZeroEquiv : KGroup S 0 ≃ GrothendieckGroup (Skeleton S) :=
  HomotopyGroup.pi0EquivZerothHomotopy.trans (kTheorySpaceZerothHomotopyEquiv S)

/-- The class in `K₀(S)` of the vertex of `(a, b)` corresponds to `[a] / [b]`. -/
@[simp]
lemma kGroupZeroEquiv_pi0EquivZerothHomotopy_symm_mk_vertex (x : Loc S S) :
    kGroupZeroEquiv S (HomotopyGroup.pi0EquivZerothHomotopy.symm (.mk (vertex x))) =
      locClass x := by
  rw [kGroupZeroEquiv, Equiv.trans_apply, Equiv.apply_symm_apply,
    kTheorySpaceZerothHomotopyEquiv_mk_vertex]

/-- The class `[a] / [b]` corresponds to the class in `K₀(S)` of the vertex of `(a, b)`. -/
@[simp]
lemma kGroupZeroEquiv_symm_locClass (x : Loc S S) :
    (kGroupZeroEquiv S).symm (locClass x) =
      HomotopyGroup.pi0EquivZerothHomotopy.symm (.mk (vertex x)) :=
  (Equiv.symm_apply_eq _).2 (kGroupZeroEquiv_pi0EquivZerothHomotopy_symm_mk_vertex x).symm

/-- The base point of `K₀(S)`, the class of the constant map at the base point of `K(S)`,
corresponds to `1`. -/
@[simp]
lemma kGroupZeroEquiv_mk_const : kGroupZeroEquiv S ⟦GenLoop.const⟧ = 1 := by
  rw [KGroup.mk_const_eq_pi0EquivZerothHomotopy_symm_mk_unitVertex, kGroupZeroEquiv,
    Equiv.trans_apply, Equiv.apply_symm_apply, kTheorySpaceZerothHomotopyEquiv_mk_unitVertex]

/-- The element `1` corresponds to the base point of `K₀(S)`, the class of the constant map at the
base point of `K(S)`. -/
@[simp]
lemma kGroupZeroEquiv_symm_one : (kGroupZeroEquiv S).symm 1 = ⟦GenLoop.const⟧ :=
  (Equiv.symm_apply_eq _).2 kGroupZeroEquiv_mk_const.symm

/-- **`K₀(S) ≃ GrothendieckGroup (Skeleton S)` is natural**: the map of `K₀` of a monoidal functor
`F` corresponds to the homomorphism of Grothendieck groups induced by `[a] ↦ [F a]`. -/
theorem kGroupZeroEquiv_mapZero {T : Type u} [Category.{v} T] [IsGroupoid T] [MonoidalCategory T]
    [BraidedCategory T] (F : S ⥤ T) [F.Monoidal] (x : KGroup S 0) :
    kGroupZeroEquiv T (KGroup.mapZero F x) =
      GrothendieckGroup.map (Skeleton.monoidHom F) (kGroupZeroEquiv S x) := by
  obtain ⟨y, rfl⟩ := KGroup.exists_pi0EquivZerothHomotopy_symm_mk_vertex_eq x
  rw [KGroup.mapZero_pi0EquivZerothHomotopy_symm_mk_vertex,
    kGroupZeroEquiv_pi0EquivZerothHomotopy_symm_mk_vertex,
    kGroupZeroEquiv_pi0EquivZerothHomotopy_symm_mk_vertex, locClass_mapLoc_obj]

/-- **Tensor products of functors induce products of maps of `K₀`**: for monoidal functors `F` and
`G` to a braided monoidal groupoid, `s ↦ F s ⊗ G s` induces `x ↦ F x * G x`. The multiplication is
that of the Grothendieck group. The corresponding statement in positive degrees is
`TauCeti.MonoidalActionCategory.KGroup.map_prod'_comp_tensor`. -/
theorem kGroupZeroEquiv_mapZero_prod'_comp_tensor {A : Type u} [Category.{v} A] [MonoidalCategory A]
    (F G : A ⥤ S) [F.Monoidal] [G.Monoidal] (x : KGroup A 0) :
    kGroupZeroEquiv S (KGroup.mapZero (F.prod' G ⋙ tensor S) x) =
      kGroupZeroEquiv S (KGroup.mapZero F x) * kGroupZeroEquiv S (KGroup.mapZero G x) := by
  obtain ⟨y, rfl⟩ := KGroup.exists_pi0EquivZerothHomotopy_symm_mk_vertex_eq x
  simp only [KGroup.mapZero_pi0EquivZerothHomotopy_symm_mk_vertex,
    kGroupZeroEquiv_pi0EquivZerothHomotopy_symm_mk_vertex, locClass_def, Functor.mapLoc_obj,
    Functor.prod_obj, Functor.comp_obj, Functor.prod'_obj, tensor_obj,
    Skeleton.toSkeleton_tensorObj, map_mul, div_mul_div_comm]

section Rank

variable {A : Type*} [Category* A] [MonoidalCategory A] (rank : A → ℕ) (std : ℕ → A)
  (rank_eq_of_iso : ∀ ⦃a b : A⦄, (a ≅ b) → rank a = rank b) (rank_std : ∀ n, rank (std n) = n)
  (nonempty_iso_std : ∀ a, Nonempty (a ≅ std (rank a)))
  (rank_tensorObj : ∀ a b : A, rank (a ⊗ b) = rank a + rank b)

/-- **Isomorphism classes counted by a rank.** Let `rank` be an isomorphism invariant of the objects
of `A` which is additive for the tensor product, and let `std n` be an object of rank `n` to which
every object of rank `n` is isomorphic. Then `rank` identifies the monoid of isomorphism classes
with `ℕ`. -/
noncomputable def skeletonMulEquivOfRank : Skeleton A ≃* Multiplicative ℕ where
  toFun := Quotient.lift (fun a ↦ .ofAdd (rank a))
    fun _ _ ⟨e⟩ ↦ congrArg Multiplicative.ofAdd (rank_eq_of_iso e)
  -- Below, the class of `a` in the quotient is `toSkeleton a` by definition, and the lift takes the
  -- value `.ofAdd (rank a)` on it.
  invFun n := toSkeleton (std n.toAdd)
  left_inv x := by
    induction x using Quotient.inductionOn with | h a => ?_
    exact toSkeleton_eq_toSkeleton_iff.2 ⟨(nonempty_iso_std a).some.symm⟩
  right_inv n := rank_std n.toAdd
  map_mul' x y := by
    induction x using Quotient.inductionOn with | h a => ?_
    induction y using Quotient.inductionOn with | h b => ?_
    exact (congrArg _ (Skeleton.toSkeleton_tensorObj a b).symm).trans
      (congrArg Multiplicative.ofAdd (rank_tensorObj a b))

/-- The isomorphism `skeletonMulEquivOfRank` sends the class of an object to its rank. -/
@[simp]
theorem skeletonMulEquivOfRank_toSkeleton (a : A) :
    skeletonMulEquivOfRank rank std rank_eq_of_iso rank_std nonempty_iso_std rank_tensorObj
      (toSkeleton a) = .ofAdd (rank a) :=
  (rfl)

/-- The inverse of `skeletonMulEquivOfRank` sends `n` to the class of `std n`. -/
@[simp]
theorem skeletonMulEquivOfRank_symm_ofAdd (n : ℕ) :
    (skeletonMulEquivOfRank rank std rank_eq_of_iso rank_std nonempty_iso_std
      rank_tensorObj).symm (.ofAdd n) = toSkeleton (std n) :=
  (rfl)

end Rank

/-- **`K₀(S) ≃ ℤ`** for a braided monoidal groupoid `S` whose isomorphism classes of objects are
counted by an additive rank `e`: the class of the vertex of `(a, b)` corresponds to the difference
of the ranks of `a` and `b`. -/
noncomputable def kGroupZeroEquivInt (e : Skeleton S ≃* Multiplicative ℕ) : KGroup S 0 ≃ ℤ :=
  (kGroupZeroEquiv S).trans <|
    (GrothendieckGroup.mulEquivMultiplicativeInt e).toEquiv.trans Multiplicative.toAdd

/-- The class in `K₀(S)` of the vertex of `(a, b)` corresponds to the difference of the ranks. -/
@[simp]
theorem kGroupZeroEquivInt_pi0EquivZerothHomotopy_symm_mk_vertex
    (e : Skeleton S ≃* Multiplicative ℕ) (x : Loc S S) :
    kGroupZeroEquivInt e (HomotopyGroup.pi0EquivZerothHomotopy.symm (.mk (vertex x))) =
      (e (toSkeleton x.of.1)).toAdd - (e (toSkeleton x.of.2)).toAdd := by
  have h (a : S) := GrothendieckGroup.mulEquivMultiplicativeInt_of e (toSkeleton a)
  -- `simp` rewrites `GrothendieckGroup.of` to the localization map, and so needs the two values of
  -- the isomorphism in this form. They are the two terms of the difference.
  simpa [kGroupZeroEquivInt, locClass_def] using
    congrArg₂ (fun m n ↦ m.toAdd - n.toAdd) (h x.of.1) (h x.of.2)

/-- The base point of `K₀(S)` corresponds to `0`. -/
@[simp]
theorem kGroupZeroEquivInt_mk_const (e : Skeleton S ≃* Multiplicative ℕ) :
    kGroupZeroEquivInt e ⟦GenLoop.const⟧ = 0 := by
  rw [KGroup.mk_const_eq_pi0EquivZerothHomotopy_symm_mk_unitVertex,
    kGroupZeroEquivInt_pi0EquivZerothHomotopy_symm_mk_vertex]
  simp

/-- The integer `0` corresponds to the base point of `K₀(S)`. -/
@[simp]
theorem kGroupZeroEquivInt_symm_zero (e : Skeleton S ≃* Multiplicative ℕ) :
    (kGroupZeroEquivInt e).symm 0 = ⟦GenLoop.const⟧ :=
  (Equiv.symm_apply_eq _).2 (kGroupZeroEquivInt_mk_const e).symm

end Groupoid

end TauCeti.MonoidalActionCategory
