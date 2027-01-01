/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Monoidal.Homology.Cross
public import TauCeti.Algebra.Homology.Monoidal.Tensor.Differential
import TauCeti.CategoryTheory.Monoidal.Preadditive

/-!
# Maps of degree `-1` between chain complexes and the homology cross product

Let `K` and `L` be chain complexes indexed by `ℕ`. A family of maps `hₙ : Kₙ₊₁ ⟶ Lₙ` with
`h d = -d h` is a chain map of degree `-1` from `K` to `L`, and induces maps
`Hₙ₊₁(K) ⟶ Hₙ(L)`. On the component of degree `0` of `K` it is zero.

Such a family can be tensored with a third complex `M` on the right. Since `h` stands to the left of
`M`, no sign appears: the family `h ⊗ 1` sends `x ⊗ y` to `h x ⊗ y`, and it is zero on `K₀ ⊗ M`. On
homology, `h ⊗ 1` sends a cross product `x × y` to `h x × y`, and to zero if `x` has degree `0`.

## Main definitions

* `ChainComplex.LoweringHom K L`: the chain maps of degree `-1`.
* `ChainComplex.LoweringHom.homologyMap`: the induced maps on homology.
* `ChainComplex.LoweringHom.tensorRight`: the tensor product `h ⊗ 1` with a complex.

## Main results

* `ChainComplex.LoweringHom.homologyMap_naturality`: naturality of the maps on homology.
* `ChainComplex.LoweringHom.homologyCross_succ_comp_homologyMap_tensorRight`,
  `ChainComplex.LoweringHom.homologyCross_zero_comp_homologyMap_tensorRight`: the action of `h ⊗ 1`
  on cross products.

## References

* C. Weibel, *An Introduction to Homological Algebra*, Cambridge University Press, 1994, §§1.2
  and 2.7.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory HomologicalComplex

namespace ChainComplex

variable {C : Type*} [Category* C] [Preadditive C]

/-- A chain map of degree `-1` between chain complexes: a family of maps `Kₙ₊₁ ⟶ Lₙ` which
anticommutes with the differentials. -/
@[ext]
structure LoweringHom (K L : ChainComplex C ℕ) where
  /-- The component `Kₙ₊₁ ⟶ Lₙ`. -/
  f (n : ℕ) : K.X (n + 1) ⟶ L.X n
  /-- The components anticommute with the differentials. -/
  d_comp_f (n : ℕ) : K.d (n + 2) (n + 1) ≫ f n = -(f (n + 1) ≫ L.d (n + 1) n)

namespace LoweringHom

attribute [reassoc] d_comp_f

section Homology

variable {K L : ChainComplex C ℕ} (h : LoweringHom K L) (n : ℕ)

private lemma iCycles_f_d [K.HasHomology (n + 1)] :
    (K.iCycles (n + 1) ≫ h.f n) ≫ L.d n ((ComplexShape.down ℕ).next n) = 0 := by
  cases n with
  | zero => simp
  | succ n =>
    have hd : h.f (n + 1) ≫ L.d (n + 1) n = -(K.d (n + 2) (n + 1) ≫ h.f n) := by
      rw [h.d_comp_f, neg_neg]
    rw [ChainComplex.next_nat_succ, Category.assoc, hd, Preadditive.comp_neg, iCycles_d_assoc,
      zero_comp, neg_zero]

variable [K.HasHomology (n + 1)] [L.HasHomology n]

/-- The map on cycles induced by a chain map of degree `-1`. -/
def cyclesMap : K.cycles (n + 1) ⟶ L.cycles n :=
  L.liftCycles (K.iCycles (n + 1) ≫ h.f n) _ rfl (h.iCycles_f_d n)

/-- The map on cycles is the restriction of the map on chains. -/
@[reassoc (attr := simp)]
lemma cyclesMap_iCycles : h.cyclesMap n ≫ L.iCycles n = K.iCycles (n + 1) ≫ h.f n :=
  L.liftCycles_i _ _ _ _

@[reassoc]
private lemma toCycles_cyclesMap :
    K.toCycles (n + 2) (n + 1) ≫ h.cyclesMap n = -(h.f (n + 1) ≫ L.toCycles (n + 1) n) := by
  rw [← cancel_mono (L.iCycles n), Category.assoc, cyclesMap_iCycles, toCycles_i_assoc,
    h.d_comp_f, Preadditive.neg_comp, Category.assoc, toCycles_i]

/-- The map `Hₙ₊₁(K) ⟶ Hₙ(L)` induced by a chain map of degree `-1`. -/
def homologyMap : K.homology (n + 1) ⟶ L.homology n :=
  (K.homologyIsCokernel (n + 2) (n + 1) (by simp)).desc
    (CokernelCofork.ofπ (h.cyclesMap n ≫ L.homologyπ n) (by
      rw [toCycles_cyclesMap_assoc, Preadditive.neg_comp, Category.assoc,
        toCycles_comp_homologyπ, comp_zero, neg_zero]))

/-- The map on homology is induced by the map on cycles. -/
@[reassoc (attr := simp)]
lemma homologyπ_homologyMap :
    K.homologyπ (n + 1) ≫ h.homologyMap n = h.cyclesMap n ≫ L.homologyπ n :=
  (K.homologyIsCokernel (n + 2) (n + 1) (by simp)).fac _ WalkingParallelPair.one

/-- If `h` and `h'` commute with chain maps `φ` and `ψ` in degree `n`, then so do the maps which
they induce on homology. -/
@[reassoc]
lemma homologyMap_naturality {K' L' : ChainComplex C ℕ} [K'.HasHomology (n + 1)]
    [L'.HasHomology n] {h' : LoweringHom K' L'} {φ : K ⟶ K'} {ψ : L ⟶ L'}
    (H : φ.f (n + 1) ≫ h'.f n = h.f n ≫ ψ.f n) :
    HomologicalComplex.homologyMap φ (n + 1) ≫ h'.homologyMap n =
      h.homologyMap n ≫ HomologicalComplex.homologyMap ψ n := by
  have hc : HomologicalComplex.cyclesMap φ (n + 1) ≫ h'.cyclesMap n =
      h.cyclesMap n ≫ HomologicalComplex.cyclesMap ψ n := by
    simp [← cancel_mono (L'.iCycles n), H]
  rw [← cancel_epi (K.homologyπ (n + 1)), homologyπ_naturality_assoc, homologyπ_homologyMap,
    homologyπ_homologyMap_assoc, homologyπ_naturality, reassoc_of% hc]

end Homology

section Tensor

variable [MonoidalCategory C] [MonoidalPreadditive C] {K L : ChainComplex C ℕ}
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
@[reassoc]
lemma ι_tensorRight_f_succ {p q n : ℕ} (hpq : p + 1 + q = n + 1) :
    ιTensorObj K M (p + 1) q (n + 1) hpq ≫ (h.tensorRight M).f n =
      (h.f p ▷ M.X q) ≫ ιTensorObj L M p q n (by omega) :=
  h.ι_tensorRightF_succ M hpq

/-- The map `h ⊗ 1` vanishes on the summand `K₀ ⊗ M_q`. -/
@[reassoc]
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
@[reassoc]
theorem homologyCross_succ_comp_homologyMap_tensorRight (hpq : p + 1 + q = n + 1) :
    homologyCross K M (p + 1) q (n + 1) hpq ≫ (h.tensorRight M).homologyMap n =
      (h.homologyMap p ▷ M.homology q) ≫ homologyCross L M p q n (by omega) := by
  refine homology_tensor_homology_hom_ext K M (p + 1) q ?_
  rw [homologyπ_tensorHom_homologyCross_assoc, homologyπ_homologyMap,
    cyclesCross_succ_comp_cyclesMap_tensorRight_assoc, tensorHom_def', Category.assoc,
    ← comp_whiskerRight_assoc, homologyπ_homologyMap, comp_whiskerRight_assoc,
    whisker_exchange_assoc, ← tensorHom_def'_assoc, homologyπ_tensorHom_homologyCross]

/-- On homology, `h ⊗ 1` sends the cross products with classes of degree `0` of `K` to zero. -/
@[reassoc]
theorem homologyCross_zero_comp_homologyMap_tensorRight (hq : 0 + q = n + 1) :
    homologyCross K M 0 q (n + 1) hq ≫ (h.tensorRight M).homologyMap n = 0 := by
  refine homology_tensor_homology_hom_ext K M 0 q ?_
  rw [homologyπ_tensorHom_homologyCross_assoc, homologyπ_homologyMap,
    cyclesCross_zero_comp_cyclesMap_tensorRight_assoc, zero_comp, comp_zero]

end Tensor

end LoweringHom

end ChainComplex
