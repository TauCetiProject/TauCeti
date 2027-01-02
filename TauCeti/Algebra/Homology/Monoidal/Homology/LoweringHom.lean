/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.CategoryTheory.Monoidal.Closed.Braided
public import TauCeti.Algebra.Homology.ChainComplex.LoweringHom
public import TauCeti.Algebra.Homology.Monoidal.Homology.Cross
public import TauCeti.Algebra.Homology.Monoidal.Tensor.Differential
import TauCeti.CategoryTheory.Monoidal.Preadditive

/-!
# Chain maps of degree `-1` and the homology cross product

Let `h` be a chain map of degree `-1` from `K` to `L` (`ChainComplex.LoweringHom`). It can be
tensored with a third complex `M` on the right. Since `h` stands to the left of `M`, no sign
appears: the family `h ⊗ 1` sends `x ⊗ y` to `h x ⊗ y`, and it is zero on `K₀ ⊗ M`. On homology,
`h ⊗ 1` sends a cross product `x × y` to `h x × y`, and to zero if `x` has degree `0`.

## Main definitions

* `ChainComplex.LoweringHom.tensorRight`: the tensor product `h ⊗ 1` with a complex.

## Main results

* `ChainComplex.LoweringHom.homologyCross_succ_comp_homologyMap_tensorRight`,
  `ChainComplex.LoweringHom.homologyCross_zero_comp_homologyMap_tensorRight`: the action of `h ⊗ 1`
  on cross products. For complexes of modules,
  `ChainComplex.LoweringHom.homologyMap_tensorRight_homologyCross_succ` and
  `ChainComplex.LoweringHom.homologyMap_tensorRight_homologyCross_zero` state it on elements.

## References

* C. Weibel, *An Introduction to Homological Algebra*, Cambridge University Press, 1994, §2.7.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory HomologicalComplex

namespace ChainComplex.LoweringHom

variable {C : Type*} [Category* C] [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C]
  {K L : ChainComplex C ℕ}
  (h : LoweringHom K L) (M : ChainComplex C ℕ) [HasTensor K M] [HasTensor L M]

/-- The component of `h ⊗ 1` on the summand `Kₚ ⊗ M_q`. -/
private def tensorRightι (n : ℕ) : ∀ p q : ℕ, p + q = n + 1 → (K.X p ⊗ M.X q ⟶ (tensorObj L M).X n)
  | 0, _, _ => 0
  | p + 1, q, hpq => (h.f p ▷ M.X q) ≫ ιTensorObj L M p q n (by omega)

private def tensorRightF (n : ℕ) : (tensorObj K M).X (n + 1) ⟶ (tensorObj L M).X n :=
  mapBifunctorDesc fun p q hpq ↦ h.tensorRightι M n p q hpq

@[reassoc]
private lemma ι_tensorRightF_succ {p q n : ℕ} (hpq : p + 1 + q = n + 1) :
    ιTensorObj K M (p + 1) q (n + 1) hpq ≫ h.tensorRightF M n =
      (h.f p ▷ M.X q) ≫ ιTensorObj L M p q n (by omega) :=
  ι_mapBifunctorDesc ..

@[reassoc]
private lemma ι_tensorRightF_zero {q n : ℕ} (hq : 0 + q = n + 1) :
    ιTensorObj K M 0 q (n + 1) hq ≫ h.tensorRightF M n = 0 :=
  ι_mapBifunctorDesc ..

private lemma D₁_tensorRightF (n : ℕ) :
    mapBifunctor.D₁ K M (curriedTensor C) (ComplexShape.down ℕ) (n + 2) (n + 1) ≫
        h.tensorRightF M n =
      -(h.tensorRightF M (n + 1) ≫
        mapBifunctor.D₁ L M (curriedTensor C) (ComplexShape.down ℕ) (n + 1) n) := by
  refine mapBifunctor.hom_ext fun p q (hpq : p + q = n + 2) ↦ ?_
  rw [Preadditive.comp_neg]
  rcases p with _ | _ | p
  · obtain rfl : q = n + 2 := by omega
    rw [ιTensorObj_D₁_zero_assoc, zero_comp]
    exact (neg_eq_zero.2 (by rw [ι_tensorRightF_zero_assoc, zero_comp])).symm
  · obtain rfl : q = n + 1 := by omega
    rw [ιTensorObj_D₁_succ_assoc, ι_tensorRightF_zero, comp_zero, ι_tensorRightF_succ_assoc,
      ιTensorObj_D₁_zero, comp_zero, neg_zero]
  · rw [ιTensorObj_D₁_succ_assoc, ι_tensorRightF_succ, ι_tensorRightF_succ_assoc,
      ιTensorObj_D₁_succ, ← comp_whiskerRight_assoc, h.d_comp_f]
    simp [neg_whiskerRight]

private lemma D₂_tensorRightF (n : ℕ) :
    mapBifunctor.D₂ K M (curriedTensor C) (ComplexShape.down ℕ) (n + 2) (n + 1) ≫
        h.tensorRightF M n =
      -(h.tensorRightF M (n + 1) ≫
        mapBifunctor.D₂ L M (curriedTensor C) (ComplexShape.down ℕ) (n + 1) n) := by
  refine mapBifunctor.hom_ext fun p q (hpq : p + q = n + 2) ↦ ?_
  rw [Preadditive.comp_neg]
  rcases q with _ | q
  · obtain rfl : p = n + 2 := by omega
    rw [ιTensorObj_D₂_zero_assoc, zero_comp, ι_tensorRightF_succ_assoc, ιTensorObj_D₂_zero,
      comp_zero, neg_zero]
  rcases p with _ | p
  · rw [ιTensorObj_D₂_succ_assoc, Preadditive.zsmul_comp, Category.assoc, ι_tensorRightF_zero,
      ι_tensorRightF_zero_assoc, comp_zero, smul_zero, zero_comp, neg_zero]
  · rw [ιTensorObj_D₂_succ_assoc, Preadditive.zsmul_comp, Category.assoc, ι_tensorRightF_succ,
      ι_tensorRightF_succ_assoc, ιTensorObj_D₂_succ, Preadditive.comp_zsmul, whisker_exchange_assoc,
      pow_succ, mul_neg_one, neg_smul]

/-- The tensor product `h ⊗ 1` of a chain map of degree `-1` with a complex: it sends `x ⊗ y` to
`h x ⊗ y`, and it vanishes on `K₀ ⊗ M`. -/
protected def tensorRight : LoweringHom (tensorObj K M) (tensorObj L M) where
  f := h.tensorRightF M
  d_comp_f n := by
    rw [mapBifunctor.d_eq, mapBifunctor.d_eq, Preadditive.add_comp, Preadditive.comp_add,
      D₁_tensorRightF, D₂_tensorRightF, neg_add]

/-- On the summand `Kₚ₊₁ ⊗ M_q`, the map `h ⊗ 1` is `h` tensored with the identity. -/
@[reassoc (attr := simp)]
lemma ι_tensorRight_f_succ {p q n : ℕ} (hpq : p + 1 + q = n + 1) :
    ιTensorObj K M (p + 1) q (n + 1) hpq ≫ (h.tensorRight M).f n =
      (h.f p ▷ M.X q) ≫ ιTensorObj L M p q n (by omega) :=
  h.ι_tensorRightF_succ M hpq

/-- The map `h ⊗ 1` vanishes on the summand `K₀ ⊗ M_q`. -/
@[reassoc (attr := simp)]
lemma ι_tensorRight_f_zero {q n : ℕ} (hq : 0 + q = n + 1) :
    ιTensorObj K M 0 q (n + 1) hq ≫ (h.tensorRight M).f n = 0 :=
  h.ι_tensorRightF_zero M hq

variable [CategoryWithHomology C] {p q n : ℕ}

@[reassoc]
private lemma cyclesCross_succ_comp_cyclesMap_tensorRight (hpq : p + 1 + q = n + 1) :
    cyclesCross K M (p + 1) q (n + 1) hpq ≫ (h.tensorRight M).cyclesMap n =
      (h.cyclesMap p ▷ M.cycles q) ≫ cyclesCross L M p q n (by omega) := by
  rw [← cancel_mono ((tensorObj L M).iCycles n), Category.assoc, cyclesMap_iCycles,
    cyclesCross_iCycles_assoc, ι_tensorRight_f_succ, Category.assoc, cyclesCross_iCycles]
  simp only [tensorHom_def, Category.assoc, ← comp_whiskerRight_assoc, cyclesMap_iCycles]
  simp only [comp_whiskerRight_assoc, whisker_exchange_assoc]

@[reassoc]
private lemma cyclesCross_zero_comp_cyclesMap_tensorRight (hq : 0 + q = n + 1) :
    cyclesCross K M 0 q (n + 1) hq ≫ (h.tensorRight M).cyclesMap n = 0 := by
  rw [← cancel_mono ((tensorObj L M).iCycles n), Category.assoc, cyclesMap_iCycles,
    cyclesCross_iCycles_assoc, ι_tensorRight_f_zero, comp_zero, zero_comp]

variable [∀ X : C, PreservesColimitsOfShape WalkingParallelPair (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfShape WalkingParallelPair (tensorRight X)]

/-- On homology, `h ⊗ 1` sends the cross product `x × y` with a class `x` of positive degree to
`h x × y`. -/
@[reassoc (attr := simp)]
theorem homologyCross_succ_comp_homologyMap_tensorRight (hpq : p + 1 + q = n + 1) :
    homologyCross K M (p + 1) q (n + 1) hpq ≫ (h.tensorRight M).homologyMap n =
      (h.homologyMap p ▷ M.homology q) ≫ homologyCross L M p q n (by omega) := by
  refine homology_tensor_homology_hom_ext K M (p + 1) q ?_
  rw [homologyπ_tensorHom_homologyCross_assoc, homologyπ_homologyMap,
    cyclesCross_succ_comp_cyclesMap_tensorRight_assoc, tensorHom_def', Category.assoc,
    ← comp_whiskerRight_assoc, homologyπ_homologyMap, comp_whiskerRight_assoc,
    whisker_exchange_assoc, ← tensorHom_def'_assoc, homologyπ_tensorHom_homologyCross]

/-- On homology, `h ⊗ 1` sends the cross products with classes of degree `0` of `K` to zero. -/
@[reassoc (attr := simp)]
theorem homologyCross_zero_comp_homologyMap_tensorRight (hq : 0 + q = n + 1) :
    homologyCross K M 0 q (n + 1) hq ≫ (h.tensorRight M).homologyMap n = 0 := by
  refine homology_tensor_homology_hom_ext K M 0 q ?_
  rw [homologyπ_tensorHom_homologyCross_assoc, homologyπ_homologyMap,
    cyclesCross_zero_comp_cyclesMap_tensorRight_assoc, zero_comp, comp_zero]

section ModuleCat

universe u

variable {R : Type u} [CommRing R] {K L : ChainComplex (ModuleCat.{u} R) ℕ} (h : LoweringHom K L)
  (M : ChainComplex (ModuleCat.{u} R) ℕ) {p q n : ℕ}

open TensorProduct

/-- On homology, `h ⊗ 1` sends the cross product `x × y` with a class `x` of positive degree to
`h x × y`. This is `homologyCross_succ_comp_homologyMap_tensorRight` on elements. -/
@[simp]
lemma homologyMap_tensorRight_homologyCross_succ (hpq : p + 1 + q = n + 1)
    (x : K.homology (p + 1)) (y : M.homology q) :
    (h.tensorRight M).homologyMap n (homologyCross K M (p + 1) q (n + 1) hpq (x ⊗ₜ y)) =
      homologyCross L M p q n (by omega) (h.homologyMap p x ⊗ₜ y) := by
  rw [← ModuleCat.comp_apply, homologyCross_succ_comp_homologyMap_tensorRight,
    ModuleCat.comp_apply, ModuleCat.MonoidalCategory.whiskerRight_apply]

/-- On homology, `h ⊗ 1` sends the cross products with classes of degree `0` of `K` to zero. This is
`homologyCross_zero_comp_homologyMap_tensorRight` on elements. -/
@[simp]
lemma homologyMap_tensorRight_homologyCross_zero (hq : 0 + q = n + 1) (x : K.homology 0)
    (y : M.homology q) :
    (h.tensorRight M).homologyMap n (homologyCross K M 0 q (n + 1) hq (x ⊗ₜ y)) = 0 := by
  rw [← ModuleCat.comp_apply, homologyCross_zero_comp_homologyMap_tensorRight]
  simp

end ModuleCat

end ChainComplex.LoweringHom
