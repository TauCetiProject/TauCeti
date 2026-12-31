/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
public import Mathlib.LinearAlgebra.TensorPower.Basic
public import TauCeti.CategoryTheory.Monoidal.Braided.TensorPow
public import TauCeti.LinearAlgebra.PiTensorProduct.Fin
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
import TauCeti.Algebra.Category.SemimoduleCat.Iso
import TauCeti.Algebra.Category.SemimoduleCat.Monoidal.Basic
import TauCeti.CategoryTheory.ConcreteCategory.Basic
import TauCeti.LinearAlgebra.Multilinear.Flip

/-!
# Pure tensors under a lax monoidal functor to semimodules

Let `F : D ⥤ SemimoduleCat A` be a lax monoidal functor, for a commutative semiring `A`. Elements
`x ∈ F X` and `y ∈ F Y` have a tensor `x ⊗ y ∈ F (X ⊗ Y)`, the image of `x ⊗ₜ y` under the
tensorator of `F`, and elements `x₁, …, xₙ ∈ F X` have a tensor `x₁ ⊗ ⋯ ⊗ xₙ ∈ F (Xⁿ)`, with
`Xⁿ = TauCeti.tensorPow X n`. This file gives the values of the structure isomorphisms of `D` on
these pure tensors, so that a calculation with the isomorphisms `(X ⊗ Y)ⁿ ≅ Xⁿ ⊗ Yⁿ` or
`Xᵐ ⊗ Xⁿ ≅ Xⁿ⁺ᵐ` can be made on elements.

For a commutative ring `A`, a functor `G : D ⥤ ModuleCat A` is covered by its composite
`G ⋙ ModuleCat.equivalenceSemimoduleCat.functor`, which has the same values and the same tensorator.
An example is the functor of sections of `𝒪_X`-modules over a fixed open set
(`AlgebraicGeometry.Scheme.Modules.sectionsFunctor`).

If `F` is strong monoidal, then `F (Xⁿ)` is the `n`-th tensor power of the semimodule `F X`, and
`x₁ ⊗ ⋯ ⊗ xₙ` is the universal multilinear map. This can fail for a general lax functor: a section
of a tensor product of sheaves need not be a sum of pure tensors.

## Main definitions

* `CategoryTheory.Functor.tensorMk`: the bilinear map `(x, y) ↦ x ⊗ y`.
* `CategoryTheory.Functor.mapTensorPowMk`: the multilinear map `(x₁, …, xₙ) ↦ x₁ ⊗ ⋯ ⊗ xₙ`.
* `CategoryTheory.Functor.mapTensorPowEquiv`: the isomorphism of `⨂[A]^n (F X)` with `F (Xⁿ)`, for
  `F` strong monoidal, or lax monoidal such that the unit map and the tensorators
  `F X ⊗ F (Xⁿ) ⟶ F (Xⁿ⁺¹)` are bijective. Its inverse followed by `PiTensorProduct.lift f` is the
  linear map on `F (Xⁿ)` with value `f (x₁, …, xₙ)` at `x₁ ⊗ ⋯ ⊗ xₙ`, for a multilinear map `f`.

## Main results

* `CategoryTheory.Functor.map_tensorPowAddIso_hom_tensorMk`: joining two blocks.
* `CategoryTheory.Functor.map_tensorPowTensorIso_hom_mapTensorPowMk`: for `F` lax braided,
  `(x₁ ⊗ y₁) ⊗ ⋯ ⊗ (xₙ ⊗ yₙ) ↦ (x₁ ⊗ ⋯ ⊗ xₙ) ⊗ (y₁ ⊗ ⋯ ⊗ yₙ)`.
* `CategoryTheory.Functor.δ_tensorMk`: for `F` strong monoidal, the inverse of the tensorator sends
  `x ⊗ y` to `x ⊗ₜ y`.
* `CategoryTheory.Functor.linearMap_ext_tensorMk` and
  `CategoryTheory.Functor.linearMap_ext_mapTensorPowMk`: for `F` strong monoidal, a linear map out
  of `F (X ⊗ Y)` or `F (Xⁿ)` is determined by its values on pure tensors.
* `CategoryTheory.Functor.comp_equivalenceSemimoduleCat_tensorMk_apply`: for a functor `G` to
  modules, `x ⊗ y` is the image of `x ⊗ₜ y` under the tensorator of `G`.
-/

public section

open CategoryTheory MonoidalCategory
open CategoryTheory.Functor (LaxMonoidal.μ LaxMonoidal.ε)
open TauCeti (tensorPow tensorPowMap tensorPowUnitIso tensorPowAddIso tensorPowTensorIso)
open SemimoduleCat.MonoidalCategory
open scoped TensorProduct

universe u v w

noncomputable section

namespace CategoryTheory.Functor

variable {D : Type v} [Category.{w} D] [MonoidalCategory D] {A : Type u} [CommSemiring A]

section Lax

variable (F : D ⥤ SemimoduleCat.{u} A) [F.LaxMonoidal] (X Y : D)

/-- The tensor `x ⊗ y ∈ F (X ⊗ Y)` of `x ∈ F X` and `y ∈ F Y`, as a bilinear map: the image of
`TensorProduct.mk` under the tensorator of `F`. -/
def tensorMk : F.obj X →ₗ[A] F.obj Y →ₗ[A] F.obj (X ⊗ Y) :=
  (TensorProduct.mk A (F.obj X) (F.obj Y)).compr₂ (LaxMonoidal.μ F X Y).hom

/-- `F.tensorMk X Y x y` is the image of `x ⊗ₜ y` under the tensorator of `F`. -/
theorem tensorMk_apply (x : F.obj X) (y : F.obj Y) :
    F.tensorMk X Y x y = LaxMonoidal.μ F X Y (x ⊗ₜ y) := (rfl)

/-- The tensor `x₁ ⊗ ⋯ ⊗ xₙ ∈ F (Xⁿ)` of elements of `F X`, as a multilinear map. It is nested to
the right, as `TauCeti.tensorPow` is. -/
def mapTensorPowMk : (n : ℕ) →
    MultilinearMap (RingHom.id A) (fun _ : Fin n ↦ F.obj X) (F.obj (tensorPow X n))
  | 0 => MultilinearMap.constOfIsEmpty (RingHom.id A) _ (LaxMonoidal.ε F (1 : A))
  | n + 1 => LinearMap.uncurryLeft
      ((F.tensorMk X (tensorPow X n)).flip.compMultilinearMap (mapTensorPowMk n)).flipLinear

-- `simp` cannot use the applied form `mapTensorPowMk_zero_apply`: the type of the value unfolds to
-- `F.obj (𝟙_ D)`, which hides that form from its index. So this one is about the multilinear maps.
/-- The multilinear map for `n = 0` is constant, with value the image of `1` under the unit map of
`F`. -/
@[simp]
theorem mapTensorPowMk_zero :
    F.mapTensorPowMk X 0 =
      MultilinearMap.constOfIsEmpty (RingHom.id A) _ (LaxMonoidal.ε F (1 : A)) := (rfl)

/-- The empty tensor is the image of `1` under the unit map of `F`. -/
theorem mapTensorPowMk_zero_apply (x : Fin 0 → F.obj X) :
    F.mapTensorPowMk X 0 x = LaxMonoidal.ε F (1 : A) := (rfl)

/-- The recursive step `x₀ ⊗ ⋯ ⊗ xₙ = x₀ ⊗ (x₁ ⊗ ⋯ ⊗ xₙ)`. -/
theorem mapTensorPowMk_succ_apply (n : ℕ) (x : Fin (n + 1) → F.obj X) :
    F.mapTensorPowMk X (n + 1) x =
      F.tensorMk X (tensorPow X n) (x 0) (F.mapTensorPowMk X n (Fin.tail x)) := by
  rw [mapTensorPowMk, LinearMap.uncurryLeft_apply, MultilinearMap.flipLinear_apply_apply,
    LinearMap.compMultilinearMap_apply, LinearMap.flip_apply]

variable {X Y}

/-- A tensor product of morphisms acts factorwise on pure tensors. -/
@[simp]
theorem map_tensorHom_tensorMk {X' Y' : D} (f : X ⟶ X') (g : Y ⟶ Y') (x : F.obj X) (y : F.obj Y) :
    F.map (f ⊗ₘ g) (F.tensorMk X Y x y) = F.tensorMk X' Y' (F.map f x) (F.map g y) := by
  rw [tensorMk_apply, ← comp_apply_tensor, ← LaxMonoidal.μ_natural, comp_apply_tensor,
    tensorHom_tmul, tensorMk_apply]

/-- Whiskering on the left acts on the second factor of a pure tensor. -/
@[simp]
theorem map_whiskerLeft_tensorMk {Y' : D} (g : Y ⟶ Y') (x : F.obj X) (y : F.obj Y) :
    F.map (X ◁ g) (F.tensorMk X Y x y) = F.tensorMk X Y' x (F.map g y) := by
  rw [tensorMk_apply, ← comp_apply_tensor, ← LaxMonoidal.μ_natural_right, comp_apply_tensor,
    whiskerLeft_apply, tensorMk_apply]

/-- Whiskering on the right acts on the first factor of a pure tensor. -/
@[simp]
theorem map_whiskerRight_tensorMk {X' : D} (f : X ⟶ X') (x : F.obj X) (y : F.obj Y) :
    F.map (f ▷ Y) (F.tensorMk X Y x y) = F.tensorMk X' Y (F.map f x) y := by
  rw [tensorMk_apply, ← comp_apply_tensor, ← LaxMonoidal.μ_natural_left, comp_apply_tensor,
    whiskerRight_apply, tensorMk_apply]

/-- The associator sends `(x ⊗ y) ⊗ z` to `x ⊗ (y ⊗ z)`. -/
@[simp]
theorem map_associator_hom_tensorMk {Z : D} (x : F.obj X) (y : F.obj Y) (z : F.obj Z) :
    F.map (α_ X Y Z).hom (F.tensorMk _ _ (F.tensorMk _ _ x y) z) =
      F.tensorMk _ _ x (F.tensorMk _ _ y z) := by
  -- Evaluate the two sides of `LaxMonoidal.associativity` for any tensor in the inner factor.
  have hl (t : ↑(F.obj X ⊗ F.obj Y)) :
      F.map (α_ X Y Z).hom (F.tensorMk _ _ (LaxMonoidal.μ F X Y t) z) =
        (F.obj X ◁ LaxMonoidal.μ F Y Z ≫ LaxMonoidal.μ F X (Y ⊗ Z))
          ((α_ (F.obj X) (F.obj Y) (F.obj Z)).hom (t ⊗ₜ z)) := by
    rw [tensorMk_apply, ← comp_apply_tensor, ← whiskerRight_apply, ← comp_apply_tensor,
      LaxMonoidal.associativity, comp_apply_tensor]
  have hr (t : ↑(F.obj Y ⊗ F.obj Z)) :
      (F.obj X ◁ LaxMonoidal.μ F Y Z ≫ LaxMonoidal.μ F X (Y ⊗ Z)) (x ⊗ₜ t) =
        F.tensorMk _ _ x (LaxMonoidal.μ F Y Z t) := by
    rw [comp_apply_tensor, whiskerLeft_apply, tensorMk_apply]
  rw [F.tensorMk_apply X Y, F.tensorMk_apply Y Z]
  refine (hl (x ⊗ₜ y)).trans ?_
  rw [associator_hom_apply]
  exact hr (y ⊗ₜ z)

/-- The inverse associator sends `x ⊗ (y ⊗ z)` to `(x ⊗ y) ⊗ z`. -/
@[simp]
theorem map_associator_inv_tensorMk {Z : D} (x : F.obj X) (y : F.obj Y) (z : F.obj Z) :
    F.map (α_ X Y Z).inv (F.tensorMk _ _ x (F.tensorMk _ _ y z)) =
      F.tensorMk _ _ (F.tensorMk _ _ x y) z :=
  (F.map_inv_apply_eq_iff (α_ X Y Z)).2 (F.map_associator_hom_tensorMk x y z)

/-- The left unitor sends `ε a ⊗ x` to `a • x`. -/
@[simp]
theorem map_leftUnitor_hom_tensorMk (a : A) (x : F.obj X) :
    F.map (λ_ X).hom (F.tensorMk _ _ (LaxMonoidal.ε F a) x) = a • x := by
  rw [tensorMk_apply, ← leftUnitor_hom_apply, LaxMonoidal.left_unitality, comp_apply_tensor,
    whiskerRight_apply, comp_apply_tensor]

/-- The inverse left unitor sends `x` to `ε 1 ⊗ x`. -/
@[simp]
theorem map_leftUnitor_inv_apply (x : F.obj X) :
    F.map (λ_ X).inv x = F.tensorMk _ _ (LaxMonoidal.ε F (1 : A)) x :=
  (F.map_inv_apply_eq_iff (λ_ X)).2
    ((F.map_leftUnitor_hom_tensorMk 1 x).trans (one_smul A x))

/-- The right unitor sends `x ⊗ ε a` to `a • x`. -/
@[simp]
theorem map_rightUnitor_hom_tensorMk (x : F.obj X) (a : A) :
    F.map (ρ_ X).hom (F.tensorMk _ _ x (LaxMonoidal.ε F a)) = a • x := by
  rw [tensorMk_apply, ← rightUnitor_hom_apply, LaxMonoidal.right_unitality, comp_apply_tensor,
    whiskerLeft_apply, comp_apply_tensor]

/-- The inverse right unitor sends `x` to `x ⊗ ε 1`. -/
@[simp]
theorem map_rightUnitor_inv_apply (x : F.obj X) :
    F.map (ρ_ X).inv x = F.tensorMk _ _ x (LaxMonoidal.ε F (1 : A)) :=
  (F.map_inv_apply_eq_iff (ρ_ X)).2
    ((F.map_rightUnitor_hom_tensorMk x 1).trans (one_smul A x))

/-- A morphism `f` sends `x₁ ⊗ ⋯ ⊗ xₙ` to `f x₁ ⊗ ⋯ ⊗ f xₙ`. -/
@[simp]
theorem map_tensorPowMap_mapTensorPowMk (f : X ⟶ Y) (n : ℕ) (x : Fin n → F.obj X) :
    F.map (tensorPowMap f n) (F.mapTensorPowMk X n x) =
      F.mapTensorPowMk Y n fun i ↦ F.map f (x i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [TauCeti.tensorPowMap_succ, mapTensorPowMk_succ_apply, map_tensorHom_tensorMk, ih,
      mapTensorPowMk_succ_apply]
    exact congrArg (fun z ↦ F.tensorMk _ _ _ (F.mapTensorPowMk Y n z)) (Fin.comp_tail (F.map f) x)

/-- The isomorphism `𝟙ⁿ ≅ 𝟙` sends `ε a₁ ⊗ ⋯ ⊗ ε aₙ` to `ε (a₁ ⋯ aₙ)`. -/
@[simp]
theorem map_tensorPowUnitIso_hom_mapTensorPowMk (n : ℕ) (a : Fin n → A) :
    F.map (tensorPowUnitIso n).hom (F.mapTensorPowMk (𝟙_ D) n fun i ↦ LaxMonoidal.ε F (a i)) =
      LaxMonoidal.ε F (∏ i, a i : A) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [TauCeti.tensorPowUnitIso_succ_hom, F.map_comp, mapTensorPowMk_succ_apply,
      SemimoduleCat.comp_apply, map_leftUnitor_hom_tensorMk, Fin.prod_univ_succ, ← smul_eq_mul]
    -- The tail of the family `ε (a i)` is the family `ε (a i.succ)`, by definition of `Fin.tail`.
    refine (_root_.map_smul (F.map (tensorPowUnitIso n).hom).hom (a 0) _).trans ?_
    refine (congrArg (a 0 • ·) (ih (Fin.tail a))).trans ?_
    exact (_root_.map_smul (LaxMonoidal.ε F).hom (a 0) (∏ i : Fin n, a i.succ : A)).symm

/-- The isomorphism `𝟙 ≅ 𝟙ⁿ` sends `ε 1` to `ε 1 ⊗ ⋯ ⊗ ε 1`. -/
@[simp]
theorem map_tensorPowUnitIso_inv_ε_one (n : ℕ) :
    F.map (tensorPowUnitIso n).inv (LaxMonoidal.ε F (1 : A)) =
      F.mapTensorPowMk (𝟙_ D) n fun _ ↦ LaxMonoidal.ε F (1 : A) :=
  (F.map_inv_apply_eq_iff (tensorPowUnitIso n)).2 (by simp)

/-- The block decomposition `Xᵐ ⊗ Xⁿ ≅ Xⁿ⁺ᵐ` joins two families. The cast is there because
`TauCeti.tensorPowAddIso` writes the total length as `n + m`. -/
@[simp]
theorem map_tensorPowAddIso_hom_tensorMk (m n : ℕ) (x : Fin m → F.obj X)
    (y : Fin n → F.obj X) :
    F.map (tensorPowAddIso X m n).hom
        (F.tensorMk _ _ (F.mapTensorPowMk X m x) (F.mapTensorPowMk X n y)) =
      F.mapTensorPowMk X (n + m) (Fin.append x y ∘ Fin.cast (Nat.add_comm n m)) := by
  induction m with
  | zero =>
    rw [TauCeti.tensorPowAddIso_zero, mapTensorPowMk_zero_apply]
    refine (F.map_leftUnitor_hom_tensorMk 1 _).trans ((one_smul A _).trans (congrArg _ ?_))
    rw [Subsingleton.elim x Fin.elim0, Fin.elim0_append]
    -- Both casts are the identity, since `n + 0` is `n` by definition.
    rfl
  | succ m ih =>
    rw [TauCeti.tensorPowAddIso_succ_hom, F.map_comp, SemimoduleCat.comp_apply,
      mapTensorPowMk_succ_apply, map_associator_hom_tensorMk, map_whiskerLeft_tensorMk, ih]
    -- `n + (m + 1)` is `n + m + 1` by definition. The type of `h` and the last step use this.
    have h : Fin.append x y ∘ Fin.cast (Nat.add_comm n (m + 1)) =
        Fin.cons (x 0) (Fin.append (Fin.tail x) y ∘ Fin.cast (Nat.add_comm n m)) := by
      conv_lhs => rw [← Fin.cons_self_tail x, Fin.append_cons]
      ext i
      -- Both sides are a `Fin.cons`, evaluated at `0` or at `i.succ`. The casts keep these indices,
      -- by definition.
      refine Fin.cases ?_ (fun i ↦ ?_) i <;> rfl
    rw [h]
    exact (F.mapTensorPowMk_succ_apply X (n + m)
      (Fin.cons (x 0) (Fin.append (Fin.tail x) y ∘ Fin.cast (Nat.add_comm n m)))).symm

/-- The inverse of the block decomposition `Xᵐ ⊗ Xⁿ ≅ Xⁿ⁺ᵐ` splits a family into its first `m` and
its last `n` members. -/
@[simp]
theorem map_tensorPowAddIso_inv_mapTensorPowMk (m n : ℕ) (x : Fin (n + m) → F.obj X) :
    F.map (tensorPowAddIso X m n).inv (F.mapTensorPowMk X (n + m) x) =
      F.tensorMk _ _
        (F.mapTensorPowMk X m fun i ↦ x (Fin.cast (Nat.add_comm m n) (Fin.castAdd n i)))
        (F.mapTensorPowMk X n fun i ↦ x (Fin.cast (Nat.add_comm m n) (Fin.natAdd m i))) :=
  (F.map_inv_apply_eq_iff (tensorPowAddIso X m n)).2 <| by
    refine (F.map_tensorPowAddIso_hom_tensorMk m n _ _).trans (congrArg _ ?_)
    rw [Fin.append_castAdd_natAdd (f := fun i ↦ x (Fin.cast (Nat.add_comm m n) i))]
    -- The composite of the two casts is the identity, by definition.
    rfl

/-- A monoidal natural transformation sends `x ⊗ y` to the tensor of the images. -/
@[simp]
theorem app_tensorMk {G : D ⥤ SemimoduleCat.{u} A} [G.LaxMonoidal] (τ : F ⟶ G)
    [NatTrans.IsMonoidal τ] (x : F.obj X) (y : F.obj Y) :
    τ.app (X ⊗ Y) (F.tensorMk X Y x y) = G.tensorMk X Y (τ.app X x) (τ.app Y y) := by
  rw [tensorMk_apply, ← comp_apply_tensor, NatTrans.IsMonoidal.tensor, comp_apply_tensor,
    tensorHom_tmul, tensorMk_apply]

/-- A monoidal natural transformation sends `x₁ ⊗ ⋯ ⊗ xₙ` to the tensor of the images. -/
@[simp]
theorem app_mapTensorPowMk {G : D ⥤ SemimoduleCat.{u} A} [G.LaxMonoidal] (τ : F ⟶ G)
    [NatTrans.IsMonoidal τ] (n : ℕ) (x : Fin n → F.obj X) :
    τ.app (tensorPow X n) (F.mapTensorPowMk X n x) =
      G.mapTensorPowMk X n fun i ↦ τ.app X (x i) := by
  induction n with
  | zero =>
    rw [mapTensorPowMk_zero_apply, mapTensorPowMk_zero_apply]
    exact (comp_apply_tensorUnit _ _ 1).symm.trans
      (ConcreteCategory.congr_hom (NatTrans.IsMonoidal.unit (τ := τ)) (1 : A))
  | succ n ih =>
    rw [mapTensorPowMk_succ_apply, app_tensorMk, ih, mapTensorPowMk_succ_apply]
    exact congrArg (fun z ↦ G.tensorMk _ _ _ (G.mapTensorPowMk X n z)) (Fin.comp_tail (τ.app X) x)

section Equiv

variable (X) (hε : Function.Bijective (LaxMonoidal.ε F))
  (hμ : ∀ n, Function.Bijective (LaxMonoidal.μ F X (tensorPow X n)))

/-- `F (Xⁿ)` is the `n`-th tensor power of the semimodule `F X` if the unit map of `F` and the
tensorators `F X ⊗ F (Xⁿ) ⟶ F (Xⁿ⁺¹)` are bijective. For `F` strong monoidal, both hypotheses are
`ConcreteCategory.bijective_of_isIso _`. -/
def mapTensorPowEquiv : (n : ℕ) → (⨂[A]^n (F.obj X)) ≃ₗ[A] F.obj (tensorPow X n)
  | 0 => PiTensorProduct.isEmptyEquiv (Fin 0) ≪≫ₗ .ofBijective (LaxMonoidal.ε F).hom hε
  | n + 1 => (PiTensorProduct.finConsEquiv A fun _ ↦ F.obj X).symm ≪≫ₗ
      TensorProduct.congr (LinearEquiv.refl A _) (mapTensorPowEquiv n) ≪≫ₗ
        .ofBijective (LaxMonoidal.μ F X (tensorPow X n)).hom (hμ n)

/-- `F.mapTensorPowEquiv X hε hμ n` sends pure tensors to pure tensors. -/
@[simp]
theorem mapTensorPowEquiv_tprod (n : ℕ) (x : Fin n → F.obj X) :
    F.mapTensorPowEquiv X hε hμ n (PiTensorProduct.tprod A x) = F.mapTensorPowMk X n x := by
  induction n with
  | zero =>
    rw [mapTensorPowEquiv, LinearEquiv.trans_apply, PiTensorProduct.isEmptyEquiv_apply_tprod,
      mapTensorPowMk_zero_apply]
    exact LinearEquiv.ofBijective_apply _ _
  | succ n ih =>
    rw [mapTensorPowEquiv]
    -- These two lemmas are applied as terms: the tensorator starts at the object `M ⊗ N` of
    -- `SemimoduleCat A`, which rewriting does not identify with `M ⊗[A] N`.
    refine (LinearEquiv.trans_apply _).trans ((LinearEquiv.ofBijective_apply _ _).trans ?_)
    rw [LinearEquiv.trans_apply, PiTensorProduct.finConsEquiv_symm_tprod,
      TensorProduct.congr_tmul, LinearEquiv.refl_apply, ih, mapTensorPowMk_succ_apply]
    exact (F.tensorMk_apply X (tensorPow X n) _ _).symm

/-- The inverse of `F.mapTensorPowEquiv X hε hμ n` sends pure tensors to pure tensors. -/
@[simp]
theorem mapTensorPowEquiv_symm_mapTensorPowMk (n : ℕ) (x : Fin n → F.obj X) :
    (F.mapTensorPowEquiv X hε hμ n).symm (F.mapTensorPowMk X n x) = PiTensorProduct.tprod A x :=
  (F.mapTensorPowEquiv X hε hμ n).symm_apply_eq.2 (F.mapTensorPowEquiv_tprod X hε hμ n x).symm

end Equiv

end Lax

section Braided

variable [BraidedCategory D] (F : D ⥤ SemimoduleCat.{u} A) [F.LaxBraided] {X Y : D}

/-- The braiding exchanges the factors of a pure tensor. -/
@[simp]
theorem map_braiding_hom_tensorMk (x : F.obj X) (y : F.obj Y) :
    F.map (β_ X Y).hom (F.tensorMk X Y x y) = F.tensorMk Y X y x := by
  rw [tensorMk_apply, ← comp_apply_tensor, LaxBraided.braided, comp_apply_tensor,
    braiding_hom_apply, tensorMk_apply]

/-- The inverse of the braiding exchanges the factors of a pure tensor. -/
@[simp]
theorem map_braiding_inv_tensorMk (x : F.obj X) (y : F.obj Y) :
    F.map (β_ X Y).inv (F.tensorMk Y X y x) = F.tensorMk X Y x y :=
  (F.map_inv_apply_eq_iff (β_ X Y)).2 (F.map_braiding_hom_tensorMk x y)

/-- The exchange of the middle factors sends `(x ⊗ y) ⊗ (z ⊗ w)` to `(x ⊗ z) ⊗ (y ⊗ w)`. -/
@[simp]
theorem map_tensorμ_tensorMk {Z W : D} (x : F.obj X) (y : F.obj Y) (z : F.obj Z) (w : F.obj W) :
    F.map (tensorμ X Y Z W) (F.tensorMk _ _ (F.tensorMk _ _ x y) (F.tensorMk _ _ z w)) =
      F.tensorMk _ _ (F.tensorMk _ _ x z) (F.tensorMk _ _ y w) := by
  -- Evaluate the two sides of `tensorμ_comp_μ_tensorHom_μ_comp_μ` for any tensors in the factors.
  have hl (s : ↑(F.obj X ⊗ F.obj Y)) (t : ↑(F.obj Z ⊗ F.obj W)) :
      F.map (tensorμ X Y Z W)
          (F.tensorMk _ _ (LaxMonoidal.μ F X Y s) (LaxMonoidal.μ F Z W t)) =
        ((LaxMonoidal.μ F X Z ⊗ₘ LaxMonoidal.μ F Y W) ≫ LaxMonoidal.μ F (X ⊗ Z) (Y ⊗ W))
          (tensorμ (F.obj X) (F.obj Y) (F.obj Z) (F.obj W) (s ⊗ₜ t)) := by
    rw [tensorMk_apply, ← comp_apply_tensor, ← tensorHom_tmul, ← comp_apply_tensor,
      ← tensorμ_comp_μ_tensorHom_μ_comp_μ, comp_apply_tensor]
  have hr (s : ↑(F.obj X ⊗ F.obj Z)) (t : ↑(F.obj Y ⊗ F.obj W)) :
      ((LaxMonoidal.μ F X Z ⊗ₘ LaxMonoidal.μ F Y W) ≫ LaxMonoidal.μ F (X ⊗ Z) (Y ⊗ W)) (s ⊗ₜ t) =
        F.tensorMk _ _ (LaxMonoidal.μ F X Z s) (LaxMonoidal.μ F Y W t) := by
    rw [comp_apply_tensor, tensorHom_tmul, tensorMk_apply]
  rw [F.tensorMk_apply X Y, F.tensorMk_apply Z W, F.tensorMk_apply X Z, F.tensorMk_apply Y W]
  refine (hl (x ⊗ₜ y) (z ⊗ₜ w)).trans ?_
  rw [tensorμ_apply]
  exact hr (x ⊗ₜ z) (y ⊗ₜ w)

/-- The inverse exchange of the middle factors sends `(x ⊗ z) ⊗ (y ⊗ w)` to
`(x ⊗ y) ⊗ (z ⊗ w)`. -/
@[simp]
theorem map_tensorδ_tensorMk {Z W : D} (x : F.obj X) (y : F.obj Y) (z : F.obj Z) (w : F.obj W) :
    F.map (tensorδ X Y Z W) (F.tensorMk _ _ (F.tensorMk _ _ x z) (F.tensorMk _ _ y w)) =
      F.tensorMk _ _ (F.tensorMk _ _ x y) (F.tensorMk _ _ z w) := by
  rw [← map_tensorμ_tensorMk, ← SemimoduleCat.comp_apply, ← F.map_comp, tensorμ_tensorδ, F.map_id,
    SemimoduleCat.id_apply]

/-- The isomorphism `(X ⊗ Y)ⁿ ≅ Xⁿ ⊗ Yⁿ` sends `(x₁ ⊗ y₁) ⊗ ⋯ ⊗ (xₙ ⊗ yₙ)` to
`(x₁ ⊗ ⋯ ⊗ xₙ) ⊗ (y₁ ⊗ ⋯ ⊗ yₙ)`. -/
@[simp]
theorem map_tensorPowTensorIso_hom_mapTensorPowMk (n : ℕ) (x : Fin n → F.obj X)
    (y : Fin n → F.obj Y) :
    F.map (tensorPowTensorIso X Y n).hom
        (F.mapTensorPowMk (X ⊗ Y) n fun i ↦ F.tensorMk X Y (x i) (y i)) =
      F.tensorMk _ _ (F.mapTensorPowMk X n x) (F.mapTensorPowMk Y n y) := by
  induction n with
  | zero =>
    rw [TauCeti.tensorPowTensorIso_zero, mapTensorPowMk_zero_apply, mapTensorPowMk_zero_apply,
      mapTensorPowMk_zero_apply]
    exact F.map_leftUnitor_inv_apply _
  | succ n ih =>
    rw [TauCeti.tensorPowTensorIso_succ_hom, F.map_comp, SemimoduleCat.comp_apply,
      mapTensorPowMk_succ_apply, map_whiskerLeft_tensorMk, F.mapTensorPowMk_succ_apply X n x,
      F.mapTensorPowMk_succ_apply Y n y]
    -- The tail of the family `xᵢ ⊗ yᵢ` is the family of the tails, by definition of `Fin.tail`.
    refine (congrArg (F.map _) (congrArg _ (ih (Fin.tail x) (Fin.tail y)))).trans ?_
    exact F.map_tensorμ_tensorMk _ _ _ _

/-- The isomorphism `Xⁿ ⊗ Yⁿ ≅ (X ⊗ Y)ⁿ` sends `(x₁ ⊗ ⋯ ⊗ xₙ) ⊗ (y₁ ⊗ ⋯ ⊗ yₙ)` to
`(x₁ ⊗ y₁) ⊗ ⋯ ⊗ (xₙ ⊗ yₙ)`. -/
@[simp]
theorem map_tensorPowTensorIso_inv_tensorMk (n : ℕ) (x : Fin n → F.obj X) (y : Fin n → F.obj Y) :
    F.map (tensorPowTensorIso X Y n).inv
        (F.tensorMk _ _ (F.mapTensorPowMk X n x) (F.mapTensorPowMk Y n y)) =
      F.mapTensorPowMk (X ⊗ Y) n fun i ↦ F.tensorMk X Y (x i) (y i) :=
  (F.map_inv_apply_eq_iff (tensorPowTensorIso X Y n)).2
    (F.map_tensorPowTensorIso_hom_mapTensorPowMk n x y)

end Braided

section Strong

variable (F : D ⥤ SemimoduleCat.{u} A) [F.Monoidal] (X : D)

variable {X} in
/-- For `F` strong monoidal, the inverse of the tensorator sends `x ⊗ y ∈ F (X ⊗ Y)` to
`x ⊗ₜ y`. -/
@[simp]
theorem δ_tensorMk {Y : D} (x : F.obj X) (y : F.obj Y) :
    OplaxMonoidal.δ F X Y (F.tensorMk X Y x y) = x ⊗ₜ y := by
  rw [tensorMk_apply, ← comp_apply_tensor, Monoidal.μ_δ]
  exact SemimoduleCat.id_apply (F.obj X ⊗ F.obj Y) (x ⊗ₜ y)

variable {F X} in
/-- For `F` strong monoidal, two linear maps out of `F (X ⊗ Y)` which agree on the pure tensors
`x ⊗ y` are equal. -/
theorem linearMap_ext_tensorMk {Y : D} {Q : Type*} [AddCommMonoid Q] [Module A Q]
    {f g : F.obj (X ⊗ Y) →ₗ[A] Q}
    (h : ∀ (x : F.obj X) (y : F.obj Y), f (F.tensorMk X Y x y) = g (F.tensorMk X Y x y)) : f = g :=
  (LinearMap.cancel_right (Monoidal.μIso F X Y).toLinearEquivₛ.surjective).1 <|
    TensorProduct.ext' fun x y ↦ by
      have e : (Monoidal.μIso F X Y).toLinearEquivₛ (x ⊗ₜ y) = F.tensorMk X Y x y := by
        rw [tensorMk_apply, ← Monoidal.μIso_hom]
        exact Iso.toLinearEquivₛ_apply (Monoidal.μIso F X Y) (x ⊗ₜ y)
      -- `LinearMap.comp_apply` is used as a term: rewriting does not identify `F X ⊗ F Y` with
      -- `F X ⊗[A] F Y`.
      exact (LinearMap.comp_apply f _ _).trans <| (congrArg f e).trans <| (h x y).trans <|
        (congrArg g e).symm.trans (LinearMap.comp_apply g _ _).symm

variable {F X} in
/-- For `F` strong monoidal, two linear maps out of `F (Xⁿ)` which agree on the pure tensors
`x₁ ⊗ ⋯ ⊗ xₙ` are equal. -/
theorem linearMap_ext_mapTensorPowMk {Q : Type*} [AddCommMonoid Q] [Module A Q] {n : ℕ}
    {f g : F.obj (tensorPow X n) →ₗ[A] Q}
    (h : ∀ x : Fin n → F.obj X, f (F.mapTensorPowMk X n x) = g (F.mapTensorPowMk X n x)) : f = g :=
  (LinearMap.cancel_right (F.mapTensorPowEquiv X (ConcreteCategory.bijective_of_isIso _)
    (fun _ ↦ ConcreteCategory.bijective_of_isIso _) n).surjective).1 <|
    PiTensorProduct.ext <| MultilinearMap.ext fun x ↦ by simpa using h x

end Strong

section ModuleCat

variable {R : Type u} [CommRing R] (G : D ⥤ ModuleCat.{u} R) [G.LaxMonoidal]

/-- For a module-valued functor `G`, read as a functor to semimodules, the tensorator is that of
`G`. -/
theorem μ_comp_equivalenceSemimoduleCat_apply (X Y : D) (t : G.obj X ⊗[R] G.obj Y) :
    LaxMonoidal.μ (G ⋙ ModuleCat.equivalenceSemimoduleCat.functor) X Y t =
      LaxMonoidal.μ G X Y t := by
  rw [LaxMonoidal.comp_μ]
  -- The equivalence keeps the underlying linear maps, and its own tensorator is the identity.
  rfl

/-- For a module-valued functor `G`, read as a functor to semimodules, `x ⊗ y` is the image of
`x ⊗ₜ y` under the tensorator of `G`. -/
theorem comp_equivalenceSemimoduleCat_tensorMk_apply (X Y : D) (x : G.obj X) (y : G.obj Y) :
    (G ⋙ ModuleCat.equivalenceSemimoduleCat.functor).tensorMk X Y x y =
      LaxMonoidal.μ G X Y (x ⊗ₜ y) :=
  ((G ⋙ ModuleCat.equivalenceSemimoduleCat.functor).tensorMk_apply X Y x y).trans
    (G.μ_comp_equivalenceSemimoduleCat_apply X Y (x ⊗ₜ y))

/-- For a module-valued functor `G`, read as a functor to semimodules, the unit map is that of
`G`. -/
theorem ε_comp_equivalenceSemimoduleCat_apply (a : R) :
    LaxMonoidal.ε (G ⋙ ModuleCat.equivalenceSemimoduleCat.functor) a = LaxMonoidal.ε G a := by
  rw [LaxMonoidal.comp_ε]
  -- The equivalence keeps the underlying linear maps, and its own unit map is the identity.
  rfl

end ModuleCat

end CategoryTheory.Functor
