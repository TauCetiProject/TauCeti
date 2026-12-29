/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import TauCeti.LinearAlgebra.BilinearForm.Isometry.Prod
public import TauCeti.LinearAlgebra.SymplecticGroup.Sum
public import TauCeti.LinearAlgebra.SymplecticModule.Basic
import TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis.Prod
import TauCeti.LinearAlgebra.Dimension.Prod

/-!
# The orthogonal sum of symplectic modules

The orthogonal sum makes the groupoid `TauCeti.SymplecticModule R` of symplectic modules over a
commutative ring `R` a symmetric monoidal category: `X ⊗ Y` is `X × Y` with the form
`((x, y), (x', y')) ↦ b (x, x') + b' (y, y')`, and the unit is the zero module.

The translations of this monoidal groupoid are faithful, which is the condition under which
Quillen's group completion theorem applies to it. The standard symplectic modules add up:
`standard R l ⊗ standard R m` is isometric to `standard R (l ⊕ m)`, and under this isometry the
orthogonal sum of automorphisms is the direct sum `SymplecticGroup.sum` of symplectic matrices. In
particular `f ↦ f ⊗ 𝟙` is the stabilisation of symplectic groups.

## Main definitions

* `TauCeti.SymplecticModule.instMonoidalCategory`, `TauCeti.SymplecticModule.instSymmetricCategory`:
  the symmetric monoidal structure given by the orthogonal sum.
* `TauCeti.SymplecticModule.standardTensorIso`: `standard R l ⊗ standard R m ≅ standard R (l ⊕ m)`.

## Main results

* `TauCeti.SymplecticModule.whiskerRight_injective`,
  `TauCeti.SymplecticModule.whiskerLeft_injective`: translations are faithful.
* `TauCeti.SymplecticModule.halfRank_tensorObj`: over an integral domain the half-rank is
  additive.
* `TauCeti.SymplecticModule.autStandardEquiv_tensor`: the orthogonal sum of automorphisms of
  standard symplectic modules is the direct sum of symplectic matrices.

## References

* T. Feng, S. Galatius, A. Venkatesh, *The Galois action on symplectic K-theory*,
  Invent. Math. 230 (2022), §3.1.
* C. A. Weibel, *The K-book: An introduction to algebraic K-theory*, Graduate Studies in
  Mathematics 145, AMS, 2013, Chapter IV, §4.
-/

public section

open CategoryTheory MonoidalCategory Module Matrix

universe w v u

namespace TauCeti.SymplecticModule

variable {R : Type u} [CommRing R]

/-! ### The symmetric monoidal structure -/

/-- The orthogonal sum of symplectic modules and of isometries. -/
instance instMonoidalCategoryStruct : MonoidalCategoryStruct (SymplecticModule.{v} R) where
  tensorObj X Y :=
    { carrier := X × Y
      form := X.form.prod Y.form
      isAlt := LinearMap.BilinForm.isAlt_prod_iff.2 ⟨X.isAlt, Y.isAlt⟩ }
  tensorUnit :=
    { carrier := PUnit
      form := 0
      isAlt := fun _ ↦ rfl
      isPerfPair :=
        { bijective_left := ⟨Function.injective_of_subsingleton _, fun _ ↦
            ⟨0, Subsingleton.elim _ _⟩⟩
          bijective_right := ⟨Function.injective_of_subsingleton _, fun _ ↦
            ⟨0, Subsingleton.elim _ _⟩⟩ } }
  tensorHom f g := LinearMap.BilinForm.IsometryEquiv.prod f g
  whiskerLeft X _ _ f := LinearMap.BilinForm.IsometryEquiv.prod (.refl X.form) f
  whiskerRight f Y := LinearMap.BilinForm.IsometryEquiv.prod f (.refl Y.form)
  associator X Y Z := isoMk (.prodAssoc X.form Y.form Z.form)
  leftUnitor X := isoMk (.uniqueProd 0 X.form)
  rightUnitor X := isoMk (.prodUnique X.form 0)

section Apply

variable {X Y X' Y' : SymplecticModule.{v} R}

@[simp]
theorem tensorObj_form_apply (x y : X × Y) :
    (X ⊗ Y).form x y = X.form x.1 y.1 + Y.form x.2 y.2 :=
  LinearMap.BilinForm.prod_apply _ _ x y

@[simp]
theorem tensorHom_apply (f : X ⟶ X') (g : Y ⟶ Y') (x : X × Y) :
    (f ⊗ₘ g) x = (f x.1, g x.2) :=
  LinearMap.BilinForm.IsometryEquiv.prod_apply _ _ x

@[simp]
theorem whiskerLeft_apply (X : SymplecticModule.{v} R) (f : Y ⟶ Y') (x : X × Y) :
    (X ◁ f) x = (x.1, f x.2) :=
  LinearMap.BilinForm.IsometryEquiv.prod_apply _ _ x

@[simp]
theorem whiskerRight_apply (f : X ⟶ X') (Y : SymplecticModule.{v} R) (x : X × Y) :
    (f ▷ Y) x = (f x.1, x.2) :=
  LinearMap.BilinForm.IsometryEquiv.prod_apply _ _ x

variable (X Y) (Z : SymplecticModule.{v} R)

@[simp]
theorem associator_hom_apply (x : (X × Y) × Z) : (α_ X Y Z).hom x = (x.1.1, x.1.2, x.2) :=
  (isoMk_hom_apply _ _).trans <| LinearMap.BilinForm.IsometryEquiv.prodAssoc_apply _ _ _ x

@[simp]
theorem associator_inv_apply (x : X × Y × Z) : (α_ X Y Z).inv x = ((x.1, x.2.1), x.2.2) :=
  (isoMk_inv_apply _ _).trans <| LinearMap.BilinForm.IsometryEquiv.prodAssoc_symm_apply _ _ _ x

@[simp]
theorem leftUnitor_hom_apply (x : PUnit × X) : (λ_ X).hom x = x.2 :=
  (isoMk_hom_apply _ _).trans <| LinearMap.BilinForm.IsometryEquiv.uniqueProd_apply _ _ x

@[simp]
theorem leftUnitor_inv_apply (x : X) : (λ_ X).inv x = (0, x) :=
  (isoMk_inv_apply _ _).trans <| LinearMap.BilinForm.IsometryEquiv.uniqueProd_symm_apply 0 X.form x

@[simp]
theorem rightUnitor_hom_apply (x : X × PUnit) : (ρ_ X).hom x = x.1 :=
  (isoMk_hom_apply _ _).trans <| LinearMap.BilinForm.IsometryEquiv.prodUnique_apply _ _ x

@[simp]
theorem rightUnitor_inv_apply (x : X) : (ρ_ X).inv x = (x, 0) :=
  (isoMk_inv_apply _ _).trans <| LinearMap.BilinForm.IsometryEquiv.prodUnique_symm_apply X.form 0 x

end Apply

/-- **Symplectic modules are a monoidal category under orthogonal sum**, with unit the zero
module. -/
instance instMonoidalCategory : MonoidalCategory (SymplecticModule.{v} R) where
  tensorHom_def _ _ := by ext x; simp
  id_tensorHom_id _ _ := by ext x; simp
  tensorHom_comp_tensorHom _ _ _ _ := by ext x; simp
  whiskerLeft_id _ _ := by ext x; simp
  id_whiskerRight _ _ := by ext x; simp
  associator_naturality _ _ _ := by ext x; simp
  leftUnitor_naturality _ := by ext x; simp
  rightUnitor_naturality _ := by ext x; simp
  pentagon _ _ _ _ := by ext x; simp
  triangle _ _ := by ext x; simp

private theorem isoMk_prodComm_hom_apply (X Y : SymplecticModule.{v} R) (x : X × Y) :
    (isoMk (.prodComm X.form Y.form) : X ⊗ Y ≅ Y ⊗ X).hom x = x.swap :=
  (isoMk_hom_apply _ _).trans <| LinearMap.BilinForm.IsometryEquiv.prodComm_apply _ _ x

/-- The orthogonal sum is symmetric monoidal, with braiding exchanging the two summands. -/
instance instSymmetricCategory : SymmetricCategory (SymplecticModule.{v} R) where
  braiding X Y := isoMk (.prodComm X.form Y.form)
  braiding_naturality_right _ _ _ _ := by ext x; simp [isoMk_prodComm_hom_apply, -hom_isoMk_hom]
  braiding_naturality_left _ _ := by ext x; simp [isoMk_prodComm_hom_apply, -hom_isoMk_hom]
  hexagon_forward _ _ _ := by ext x; simp [isoMk_prodComm_hom_apply, -hom_isoMk_hom]
  hexagon_reverse _ _ _ := by ext x; simp [isoMk_prodComm_hom_apply, -hom_isoMk_hom]
  symmetry _ _ := by ext x; simp [isoMk_prodComm_hom_apply, -hom_isoMk_hom]

@[simp]
theorem braiding_hom_apply (X Y : SymplecticModule.{v} R) (x : X × Y) :
    (β_ X Y).hom x = x.swap :=
  isoMk_prodComm_hom_apply X Y x

@[simp]
theorem braiding_inv_apply (X Y : SymplecticModule.{v} R) (x : Y × X) :
    (β_ X Y).inv x = x.swap := by
  rw [← SymmetricCategory.braiding_swap_eq_inv_braiding, braiding_hom_apply]

/-! ### Translations are faithful -/

/-- **Right translations are faithful**: an isometry `f` is determined by `f ⊗ 𝟙`. -/
theorem whiskerRight_injective (X Y Z : SymplecticModule.{v} R) :
    Function.Injective fun f : X ⟶ Y ↦ f ▷ Z := fun f g h ↦ by
  ext x
  simpa using congr(($h ((x, 0) : X × Z)).1)

/-- **Left translations are faithful**: an isometry `f` is determined by `𝟙 ⊗ f`. -/
theorem whiskerLeft_injective (X Y Z : SymplecticModule.{v} R) :
    Function.Injective fun f : Y ⟶ Z ↦ X ◁ f := fun f g h ↦ by
  ext x
  simpa using congr(($h ((0, x) : X × Y)).2)

instance (X : SymplecticModule.{v} R) : (tensorLeft X).Faithful where
  map_injective h := whiskerLeft_injective _ _ _ h

instance (X : SymplecticModule.{v} R) : (tensorRight X).Faithful where
  map_injective h := whiskerRight_injective _ _ _ h

/-! ### Half-rank -/

/-- Over an integral domain the half-rank is additive for orthogonal sums. -/
@[simp]
theorem halfRank_tensorObj [IsDomain R] (X Y : SymplecticModule.{v} R) :
    (X ⊗ Y).halfRank = X.halfRank + Y.halfRank := by
  -- The underlying module of `X ⊗ Y` is `X × Y` by definition.
  have h : finrank R (X ⊗ Y : SymplecticModule.{v} R) = finrank R X + finrank R Y :=
    finrank_prod_of_hasRankNullity (rank_lt_aleph0 R X) (rank_lt_aleph0 R Y)
  rw [← two_mul_halfRank, ← two_mul_halfRank, ← two_mul_halfRank] at h
  lia

@[simp]
theorem halfRank_tensorUnit : (𝟙_ (SymplecticModule.{v} R)).halfRank = 0 := by
  cases subsingleton_or_nontrivial R
  · rw [halfRank_def, finrank_subsingleton]
  · -- The underlying module of the unit is `PUnit` by definition.
    exact (halfRank_def _).trans (congrArg (· / 2) (finrank_zero_of_subsingleton (M := PUnit)))

/-! ### Sums of standard symplectic modules -/

section Standard

variable (R) (l m : Type w) [Fintype l] [DecidableEq l] [Fintype m] [DecidableEq m]

/-- The isometry underlying `standardTensorIso`. -/
private noncomputable def standardProdIsometry :
    ((toBilin' (J l R)).prod (toBilin' (J m R))).IsometryEquiv (toBilin' (J (l ⊕ m) R)) :=
  (((Pi.basisFun R (l ⊕ l)).prod (Pi.basisFun R (m ⊕ m))).reindex
    (Equiv.sumSumSumComm l m l m).symm).isometryEquivOfToMatrixEq
      (Pi.basisFun R ((l ⊕ m) ⊕ (l ⊕ m))) <| by
    rw [LinearMap.BilinForm.toMatrix_prod_reindex_sumSumSumComm_eq_J
      (toMatrix_basisFun_standard_form R l) (toMatrix_basisFun_standard_form R m),
      toMatrix_basisFun_standard_form]

/-- **The orthogonal sum of standard symplectic modules is standard.** The isometry regroups the
coordinates along `Equiv.sumSumSumComm`. -/
noncomputable def standardTensorIso :
    standard R l ⊗ standard R m ≅ standard R (l ⊕ m) :=
  isoMk (standardProdIsometry R l m)

private theorem standardTensorIso_hom_apply (x : (l ⊕ l → R) × (m ⊕ m → R)) :
    (standardTensorIso R l m).hom x = standardProdIsometry R l m x :=
  isoMk_hom_apply (X := standard R l ⊗ standard R m) (Y := standard R (l ⊕ m))
    (standardProdIsometry R l m) x

/-- On the coordinates of the first summand, `standardTensorIso` is the first component. -/
theorem standardTensorIso_hom_apply_sumMap_inl (x : (l ⊕ l → R) × (m ⊕ m → R)) (i : l ⊕ l) :
    (standardTensorIso R l m).hom x (Sum.map Sum.inl Sum.inl i) = x.1 i := by
  have h : standardProdIsometry R l m x (Sum.map Sum.inl Sum.inl i) = x.1 i := by
    rw [standardProdIsometry, Basis.isometryEquivOfToMatrixEq_apply]
    cases i <;> simp
  exact (congrFun (standardTensorIso_hom_apply R l m x) _).trans h

/-- On the coordinates of the second summand, `standardTensorIso` is the second component. -/
theorem standardTensorIso_hom_apply_sumMap_inr (x : (l ⊕ l → R) × (m ⊕ m → R)) (i : m ⊕ m) :
    (standardTensorIso R l m).hom x (Sum.map Sum.inr Sum.inr i) = x.2 i := by
  have h : standardProdIsometry R l m x (Sum.map Sum.inr Sum.inr i) = x.2 i := by
    rw [standardProdIsometry, Basis.isometryEquivOfToMatrixEq_apply]
    cases i <;> simp
  exact (congrFun (standardTensorIso_hom_apply R l m x) _).trans h

/-- The inverse of `standardTensorIso` restricts a vector to the coordinates of each summand. -/
theorem standardTensorIso_inv_apply (y : (l ⊕ m) ⊕ (l ⊕ m) → R) :
    (standardTensorIso R l m).inv y =
      (fun i ↦ y (Sum.map Sum.inl Sum.inl i), fun i ↦ y (Sum.map Sum.inr Sum.inr i)) := by
  refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
  · rw [← standardTensorIso_hom_apply_sumMap_inl R l m ((standardTensorIso R l m).inv y) i]
    simp
  · rw [← standardTensorIso_hom_apply_sumMap_inr R l m ((standardTensorIso R l m).inv y) i]
    simp

/-- **Orthogonal sums of automorphisms are direct sums of symplectic matrices.** Under
`standardTensorIso`, the automorphism `f ⊗ g` of `standard R l ⊗ standard R m` corresponds to the
direct sum of the symplectic matrices of `f` and `g`. -/
theorem autStandardEquiv_tensor (f : Aut (standard R l)) (g : Aut (standard R m)) :
    autStandardEquiv R (l ⊕ m)
        (Aut.autMulEquivOfIso (standardTensorIso R l m) (.of (f.asIso ⊗ᵢ g.asIso))) =
      SymplecticGroup.sum (autStandardEquiv R l f, autStandardEquiv R m g) := by
  refine Subtype.ext <| Matrix.mulVec_injective <| funext fun v ↦ ?_
  obtain ⟨x, rfl⟩ : ∃ x : (l ⊕ l → R) × (m ⊕ m → R), (standardTensorIso R l m).hom x = v :=
    ⟨(standardTensorIso R l m).inv v, by simp⟩
  rw [autStandardEquiv_mulVec, SymplecticGroup.coe_sum]
  have key : (Aut.autMulEquivOfIso (standardTensorIso R l m) (.of (f.asIso ⊗ᵢ g.asIso))).asIso.hom
      ((standardTensorIso R l m).hom x) =
        (standardTensorIso R l m).hom (f.asIso.hom x.1, g.asIso.hom x.2) := by
    simp
  rw [key]
  have hl (i : l ⊕ l) : (standardTensorIso R l m).hom (f.asIso.hom x.1, g.asIso.hom x.2)
      (Sum.map Sum.inl Sum.inl i) = (symplecticSum (autStandardEquiv R l f).val
        (autStandardEquiv R m g).val *ᵥ (standardTensorIso R l m).hom x)
          (Sum.map Sum.inl Sum.inl i) := by
    rw [standardTensorIso_hom_apply_sumMap_inl, symplecticSum_mulVec_sumMap_inl,
      funext (standardTensorIso_hom_apply_sumMap_inl R l m x), autStandardEquiv_mulVec]
  have hr (i : m ⊕ m) : (standardTensorIso R l m).hom (f.asIso.hom x.1, g.asIso.hom x.2)
      (Sum.map Sum.inr Sum.inr i) = (symplecticSum (autStandardEquiv R l f).val
        (autStandardEquiv R m g).val *ᵥ (standardTensorIso R l m).hom x)
          (Sum.map Sum.inr Sum.inr i) := by
    rw [standardTensorIso_hom_apply_sumMap_inr, symplecticSum_mulVec_sumMap_inr,
      funext (standardTensorIso_hom_apply_sumMap_inr R l m x), autStandardEquiv_mulVec]
  ext ((i | i) | (i | i))
  exacts [hl (.inl i), hr (.inl i), hl (.inr i), hr (.inr i)]

end Standard

end TauCeti.SymplecticModule
