/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import TauCeti.CategoryTheory.Monoidal.TensorPow.Basic
public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
public import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Algebra.BigOperators.Fin

/-!
# Tensor powers in cartesian monoidal categories

The native tensor power is the finite product of copies of its object in a cartesian monoidal
category. We give its coordinate projections, tuple lift, and universal property. We also describe
how coordinates behave under tensor-power maps and under the isomorphism appending a coordinate.
Coordinate permutations give an action by automorphisms of the tensor power. The coordinate
projections are pairwise distinct when the two projections from the tensor square are distinct.
The block product formula computes the product of a weight over two concatenated tuples.

In any category, `homFamilyPresheaf X I` is the presheaf of `I`-indexed families of morphisms into
`X`, for an arbitrary index type `I`. In a cartesian monoidal category and for `I = Fin n` it is
represented by the `n`-th tensor power of `X` (`tensorPow.representableBy`).
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

universe w v u

namespace TauCeti

variable {C : Type u} [Category.{v} C] (X : C)

/-- The presheaf sending `T` to the `I`-indexed families of morphisms `T ⟶ X`. In a cartesian
monoidal category and for `I = Fin n` it is represented by the `n`-th tensor power of `X`, see
`tensorPow.representableBy`. -/
@[expose, simps]
def homFamilyPresheaf (I : Type w) : Cᵒᵖ ⥤ Type (max w v) where
  obj T := I → (T.unop ⟶ X)
  map φ := TypeCat.ofHom fun x i ↦ φ.unop ≫ x i

/-- Reindexing of families of morphisms along a map `ζ : I → J`: it sends `(y_j)_{j ∈ J}` to
`(y_{ζ i})_{i ∈ I}`. The universes of `I` and `J` agree so that both presheaves have the same
target. -/
@[expose, simps]
def homFamilyPresheafMap {I J : Type w} (ζ : I → J) :
    homFamilyPresheaf X J ⟶ homFamilyPresheaf X I where
  app T := TypeCat.ofHom fun y i ↦ y (ζ i)

@[simp] lemma homFamilyPresheafMap_id (I : Type w) :
    homFamilyPresheafMap X (id : I → I) = 𝟙 _ := (rfl)

@[reassoc (attr := simp)]
lemma homFamilyPresheafMap_comp {I J K : Type w} (ξ : I → J) (ζ : J → K) :
    homFamilyPresheafMap X ζ ≫ homFamilyPresheafMap X ξ = homFamilyPresheafMap X (ζ ∘ ξ) := (rfl)

end TauCeti

namespace TauCeti.tensorPow

variable {C : Type*} [Category* C] [CartesianMonoidalCategory C]

/-- The coordinate projections of a cartesian tensor power. -/
def π (X : C) : (n : ℕ) → Fin n → (tensorPow X n ⟶ X)
  | 0, i => Fin.elim0 i
  | n + 1, i => Fin.cases (fst X (tensorPow X n))
      (fun j ↦ snd X (tensorPow X n) ≫ π X n j) i

/-- The first coordinate of a nonempty tensor power. -/
@[simp]
theorem π_zero (X : C) (n : ℕ) : π X (n + 1) 0 = fst X (tensorPow X n) := (rfl)

/-- Projecting to a later coordinate is projecting to the second factor first. -/
@[simp]
theorem π_succ (X : C) (n : ℕ) (i : Fin n) :
    π X (n + 1) i.succ = snd X (tensorPow X n) ≫ π X n i := (rfl)

/-- Each coordinate of a tensor-power map is the corresponding projection followed by the map. -/
@[reassoc (attr := simp)]
theorem tensorPowMap_comp_π {X Y : C} (f : X ⟶ Y) (n : ℕ) (i : Fin n) :
    tensorPowMap f n ≫ π Y n i = π X n i ≫ f := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp only [π_zero, tensorPowMap_succ, tensorHom_fst]
    · simp only [π_succ, tensorPowMap_succ, tensorHom_snd_assoc, Category.assoc, ih]

/-- Lift a tuple of morphisms to the cartesian tensor power. -/
def lift {T X : C} : (n : ℕ) → (Fin n → (T ⟶ X)) → (T ⟶ tensorPow X n)
  | 0, _ => toUnit T
  | n + 1, x => CartesianMonoidalCategory.lift (x 0) (lift n fun i ↦ x i.succ)

/-- The lift of the empty tuple is the unique map to the unit. -/
@[simp]
theorem lift_zero {T X : C} (x : Fin 0 → (T ⟶ X)) :
    lift 0 x = toUnit T := (rfl)

/-- The lift of a nonempty tuple is the pairing of its first coordinate and its tail. -/
theorem lift_succ {T X : C} (n : ℕ) (x : Fin (n + 1) → (T ⟶ X)) :
    lift (n + 1) x = CartesianMonoidalCategory.lift (x 0) (lift n fun i ↦ x i.succ) := (rfl)

/-- Projecting a tuple lift to the first factor gives its first coordinate. -/
@[reassoc (attr := simp)]
theorem lift_comp_fst {T X : C} (n : ℕ) (x : Fin (n + 1) → (T ⟶ X)) :
    lift (n + 1) x ≫ fst X (tensorPow X n) = x 0 := by
  rw [lift_succ, lift_fst]

/-- Projecting a tuple lift to the second factor gives the lift of its tail. -/
@[reassoc (attr := simp)]
theorem lift_comp_snd {T X : C} (n : ℕ) (x : Fin (n + 1) → (T ⟶ X)) :
    lift (n + 1) x ≫ snd X (tensorPow X n) = lift n (fun i ↦ x i.succ) := by
  rw [lift_succ, lift_snd]

/-- The cartesian tensor-power lift has the prescribed coordinate morphisms. -/
@[reassoc (attr := simp)]
theorem lift_comp_π {T X : C} (n : ℕ) (x : Fin n → (T ⟶ X)) (i : Fin n) :
    lift n x ≫ π X n i = x i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [ih]

/-- Distinct projections from the product of two copies of `X` give distinct coordinates
on every tensor power of `X`. -/
theorem π_injective {X : C} (h : fst X X ≠ snd X X) (n : ℕ) :
    Function.Injective (π X n) := by
  classical
  intro i j hij
  by_contra hne
  let a : X ⊗ X ⟶ tensorPow X n := lift n (fun k ↦ if k = i then fst X X else snd X X)
  apply h
  simpa [a, Ne.symm hne] using congrArg (fun g ↦ a ≫ g) hij

/-- Morphisms into a cartesian tensor power are determined by their coordinate projections. -/
theorem hom_ext {T X : C} (n : ℕ) (a b : T ⟶ tensorPow X n)
    (h : ∀ i, a ≫ π X n i = b ≫ π X n i) : a = b := by
  induction n with
  | zero => exact toUnit_unique a b
  | succ n ih =>
    apply CartesianMonoidalCategory.hom_ext
    · simpa only [π_zero] using h 0
    · apply ih
      intro i
      simpa only [π_succ, Category.assoc] using h i.succ

/-- Permute a cartesian tensor power so that its new coordinate at `i` is the old
coordinate at `σ i`. -/
def perm (X : C) {n : ℕ} (σ : Equiv.Perm (Fin n)) : tensorPow X n ⟶ tensorPow X n :=
  lift n fun i ↦ π X n (σ i)

/-- Projecting a permuted tensor power selects the corresponding original coordinate. -/
@[reassoc (attr := simp)]
theorem perm_comp_π (X : C) {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    perm X σ ≫ π X n i = π X n (σ i) :=
  lift_comp_π _ _ _

/-- The identity permutation fixes the cartesian power. -/
@[simp]
theorem perm_one (X : C) (n : ℕ) : perm X (1 : Equiv.Perm (Fin n)) = 𝟙 _ := by
  apply hom_ext n
  simp

/-- The morphisms selecting coordinates compose according to multiplication of permutations. -/
@[reassoc (attr := simp)]
theorem perm_comp_perm (X : C) {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    perm X σ ≫ perm X τ = perm X (σ * τ) := by
  apply hom_ext n
  simp [Category.assoc]

/-- Composing a tuple lift with a permutation reindexes the tuple. -/
@[reassoc (attr := simp)]
theorem lift_comp_perm {T X : C} (n : ℕ) (x : Fin n → (T ⟶ X))
    (σ : Equiv.Perm (Fin n)) : lift n x ≫ perm X σ = lift n (x ∘ σ) := by
  apply hom_ext n
  intro i
  simp only [Category.assoc, perm_comp_π, lift_comp_π, Function.comp_apply]

/-- The action of coordinate permutations on a cartesian tensor power. The underlying morphism
at `σ` sends the old coordinate at `i` to the new coordinate at `σ i`. -/
def permAut (X : C) (n : ℕ) : Equiv.Perm (Fin n) →* Aut (tensorPow X n) where
  toFun σ := Aut.of
    { hom := perm X σ⁻¹
      inv := perm X σ
      hom_inv_id := by simp
      inv_hom_id := by simp }
  map_one' := by
    apply Aut.ext
    apply Iso.ext
    simp
  map_mul' σ τ := by
    apply Aut.ext
    apply Iso.ext
    simp only [Aut.mul_asIso, Iso.trans_hom, perm_comp_perm, mul_inv_rev]

/-- The coordinate morphism of the permutation action is given by the inverse permutation. -/
@[simp]
theorem permAut_asIso_hom (X : C) (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    ((permAut X n) σ).asIso.hom = perm X σ⁻¹ :=
  (rfl)

/-- Precomposing a tuple lift precomposes each of its coordinates. -/
@[reassoc (attr := simp)]
theorem comp_lift {R T X : C} (g : R ⟶ T) (n : ℕ) (x : Fin n → (T ⟶ X)) :
    g ≫ lift n x = lift n (fun i ↦ g ≫ x i) := by
  apply hom_ext n
  intro i
  simp only [Category.assoc, lift_comp_π]

/-- A tensor-power map postcomposes each coordinate of a tuple lift. -/
@[reassoc (attr := simp)]
theorem lift_comp_tensorPowMap {T X Y : C} (n : ℕ) (x : Fin n → (T ⟶ X)) (f : X ⟶ Y) :
    lift n x ≫ tensorPowMap f n = lift n (fun i ↦ x i ≫ f) := by
  apply hom_ext n
  intro i
  simp only [Category.assoc, tensorPowMap_comp_π, lift_comp_π_assoc, lift_comp_π]

/-- Lifting the coordinate projections recovers the identity of the tensor power. -/
@[simp]
theorem lift_π (X : C) (n : ℕ) : lift n (π X n) = 𝟙 (tensorPow X n) := by
  apply hom_ext n
  intro i
  simp only [lift_comp_π, Category.id_comp]

/-- The cartesian tensor power represents tuples of morphisms. -/
def homEquiv {T X : C} (n : ℕ) :
    (T ⟶ tensorPow X n) ≃ (Fin n → (T ⟶ X)) where
  toFun a i := a ≫ π X n i
  invFun := lift n
  left_inv a := hom_ext n _ a (fun i ↦ lift_comp_π n _ i)
  right_inv x := funext (lift_comp_π n x)

/-- The tuple associated to a morphism consists of its coordinate composites. -/
@[simp]
theorem homEquiv_apply {T X : C} (n : ℕ) (a : T ⟶ tensorPow X n) (i : Fin n) :
    homEquiv n a i = a ≫ π X n i := (rfl)

/-- The inverse of the tuple equivalence is the cartesian lift. -/
@[simp]
theorem homEquiv_symm_apply {T X : C} (n : ℕ) (x : Fin n → (T ⟶ X)) :
    (homEquiv n).symm x = lift n x := (rfl)

/-- The `n`-th cartesian tensor power of `X` represents the presheaf of families of morphisms into
`X` indexed by `Fin n`. -/
def representableBy (X : C) (n : ℕ) :
    (homFamilyPresheaf X (Fin n)).RepresentableBy (tensorPow X n) where
  homEquiv := homEquiv n
  homEquiv_comp φ a := by
    have h : homEquiv n (φ ≫ a) = fun i ↦ φ ≫ homEquiv n a i := by ext1 i; simp
    -- By `homFamilyPresheaf_map` the right-hand side is this family. `rw` cannot use that lemma
    -- here, because `homEquiv n a` is not syntactically an element of the value of the presheaf.
    exact h

@[simp] lemma representableBy_homEquiv {T : C} (X : C) (n : ℕ) :
    (representableBy X n).homEquiv (X := T) = homEquiv n := (rfl)

/-- Appending the last coordinate of a tuple agrees with its cartesian tensor-power lift. -/
theorem lift_comp_tensorPowSuccIso_hom {T X : C} (n : ℕ)
    (x : Fin (n + 1) → (T ⟶ X)) :
    CartesianMonoidalCategory.lift (lift n fun i ↦ x i.castSucc) (x (Fin.last n)) ≫
      (tensorPowSuccIso X n).hom = lift (n + 1) x := by
  induction n with
  | zero =>
    rw [lift_zero, tensorPowSuccIso_zero_hom, lift_succ, lift_zero, lift_leftUnitor_hom_assoc]
    apply CartesianMonoidalCategory.hom_ext <;> simp
  | succ n ih =>
    have htail := ih (fun i ↦ x i.succ)
    simp only [Fin.succ_castSucc, Fin.succ_last] at htail
    rw [tensorPowSuccIso_succ_hom, lift_succ, lift_lift_associator_hom_assoc,
      lift_whiskerLeft, htail, Fin.castSucc_zero]
    rw [lift_succ (n + 1) x]

/-- Under the inverse append isomorphism, the tuple splits into its prefix and last entry. -/
@[reassoc]
theorem lift_comp_tensorPowSuccIso_inv {T X : C} (n : ℕ)
    (x : Fin (n + 1) → (T ⟶ X)) :
    lift (n + 1) x ≫ (tensorPowSuccIso X n).inv =
      CartesianMonoidalCategory.lift (lift n fun i ↦ x i.castSucc) (x (Fin.last n)) := by
  rw [← lift_comp_tensorPowSuccIso_hom n x, Category.assoc, Iso.hom_inv_id, Category.comp_id]

section Over

attribute [local instance] Over.cartesianMonoidalCategory

variable {D : Type*} [Category* D] [Limits.HasPullbacks D] {S : D}

/-- The base and coordinate projections jointly detect maps into a fibre power. -/
theorem left_hom_ext {T : D} {X : Over S} {m : ℕ}
    {a b : T ⟶ (tensorPow X m).left} (hb : a ≫ (tensorPow X m).hom = b ≫ (tensorPow X m).hom)
    (hp : ∀ i, a ≫ (tensorPow.π X m i).left = b ≫ (tensorPow.π X m i).left) : a = b := by
  let a' : Over.mk (a ≫ (tensorPow X m).hom) ⟶ tensorPow X m := Over.homMk a
  let b' : Over.mk (a ≫ (tensorPow X m).hom) ⟶ tensorPow X m := Over.homMk b hb.symm
  exact congrArg CommaMorphism.left (tensorPow.hom_ext m a' b' fun i ↦
    Over.OverMorphism.ext (hp i))

/-- The underlying coordinate of a lift in a slice category is the given map. -/
@[reassoc (attr := simp)] theorem lift_left_comp_π_left {T X : Over S} (m : ℕ)
    (x : Fin m → (T ⟶ X)) (i : Fin m) :
    (tensorPow.lift m x).left ≫ (tensorPow.π X m i).left = (x i).left :=
  congrArg CommaMorphism.left (tensorPow.lift_comp_π m x i)

end Over

end TauCeti.tensorPow

namespace TauCeti

variable {C : Type*} [Category* C] [CartesianMonoidalCategory C]

/-- The product of a weight over a concatenated tuple is the product over the two blocks. -/
theorem prod_lift_tensorPowAddIso {M : Type*} [CommMonoid M] {T A : C}
    (w : (T ⟶ A) → M) (m n : ℕ) (x : T ⟶ tensorPow A m) (y : T ⟶ tensorPow A n) :
    (∏ i, w (lift x y ≫ (tensorPowAddIso A m n).hom ≫ tensorPow.π A (n + m) i)) =
      (∏ i, w (x ≫ tensorPow.π A m i)) * ∏ i, w (y ≫ tensorPow.π A n i) := by
  induction m with
  | zero =>
    simp [tensorPowAddIso_zero, lift_leftUnitor_hom_assoc]
  | succ m ih =>
    let x₀ := x ≫ fst A (tensorPow A m)
    let x' := x ≫ snd A (tensorPow A m)
    have h : lift x y ≫ (tensorPowAddIso A (m + 1) n).hom =
        lift x₀ (lift x' y ≫ (tensorPowAddIso A m n).hom) := by
      calc
        _ = lift (lift x₀ x') y ≫ (tensorPowAddIso A (m + 1) n).hom := by
          simp [x₀, x']
        _ = _ := by
          rw [tensorPowAddIso_succ_hom, lift_lift_associator_hom_assoc, lift_whiskerLeft]
    simp only [← Category.assoc (lift x y), h]
    simp only [Nat.add_succ]
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    simp only [tensorPow.π_zero, tensorPow.π_succ, lift_fst, lift_snd_assoc, Category.assoc]
    rw [ih x', mul_assoc]
    simp only [x₀, x', Category.assoc]

end TauCeti
