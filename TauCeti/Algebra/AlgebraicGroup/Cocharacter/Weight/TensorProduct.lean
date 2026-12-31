/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Weight
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight.TensorProduct

/-!
# The weight filtration of a tensor product

Let `l` be a cocharacter with coordinate map `H →ₐc[R] LaurentPolynomial R`, and let `V` and `W`
be right `H`-comodules. Weights add on tensor products, so the decreasing weight filtration of
`V ⊗ W` is the convolution of those of `V` and `W`:

`Fᵃ(V ⊗ W) = ∑ᵢ Fⁱ V ⊗ F^(a - i) W` (`BialgHom.weightFiltration_tensor_eq_iSup`).

Here the image of `P ⊗ Q` in `V ⊗ W`, for submodules `P` of `V` and `Q` of `W`, is written
`Submodule.map₂ (TensorProduct.mk R V W) P Q`, so no flatness is needed. The weight spaces satisfy
the same formula (`BialgHom.cocharacterWeightSpace_tensor_eq_iSup`). In particular upper bounds for
the weights add up (`BialgHom.weightFiltration_tensor_eq_bot`).

For `v ∈ Fⁱ V` and `w ∈ Fʲ W`, the component of `v ⊗ w` of weight `i + j` is the tensor product of
the component of `v` of weight `i` and the component of `w` of weight `j`
(`BialgHom.cocharacterWeightProj_tmul_of_mem_weightFiltration`). The same holds after extension of
scalars (`BialgHom.baseChange_cocharacterWeightProj_tmul_of_mem_weightFiltration`).

All results hold for bialgebras over commutative semirings.

## References

* P. Ziegler, *Graded and filtered fiber functors on Tannakian categories*,
  arXiv:1111.1981v4, §4.1, for the tensor product of filtered modules.
* `TauCeti.map₂_mk_weightFiltration_le` and
  `TauCeti.weightFiltration_tensorProduct_eq_iSup_map₂_of_iSup_eq_top` are the formal precedents for
  `BialgHom.tmul_mem_weightFiltration` and `BialgHom.weightFiltration_tensor_eq_iSup`. They treat
  the increasing filtration by the integer eigenvalues of an element of a Lie algebra. The
  filtration here is decreasing.
-/

public section

open TauCeti TauCeti.DiagonalizableGroup
open scoped TensorProduct

namespace BialgHom

variable {R H : Type*} [CommSemiring R] [Semiring H] [Bialgebra R H]
  (l : H →ₐc[R] LaurentPolynomial R)
variable {V W : Type*} [AddCommMonoid V] [Module R V] [Comodule R H V]
  [AddCommMonoid W] [Module R W] [Comodule R H W]

attribute [local instance] Comodule.tensor

/-- The tensor product of vectors of weights `m` and `n` has weight `m + n`. -/
theorem tmul_mem_cocharacterWeightSpace {m n : ℤ} {v : V} {w : W}
    (hv : v ∈ l.cocharacterWeightSpace V m) (hw : w ∈ l.cocharacterWeightSpace W n) :
    v ⊗ₜ[R] w ∈ l.cocharacterWeightSpace (V ⊗[R] W) (m + n) := by
  rw [cocharacterWeightSpace_def] at hv hw ⊢
  exact tmul_mem_weightSpace_tensor _ hv hw

/-- The tensor product of vectors in the steps `i` and `j` lies in the step `i + j`. -/
theorem tmul_mem_weightFiltration {i j : ℤ} {v : V} {w : W}
    (hv : v ∈ l.weightFiltration V i) (hw : w ∈ l.weightFiltration W j) :
    v ⊗ₜ[R] w ∈ l.weightFiltration (V ⊗[R] W) (i + j) := by
  suffices h : Submodule.map₂ (TensorProduct.mk R V W) (l.weightFiltration V i)
      (l.weightFiltration W j) ≤ l.weightFiltration (V ⊗[R] W) (i + j) from
    h (Submodule.apply_mem_map₂ _ hv hw)
  rw [weightFiltration_def l V, weightFiltration_def l W]
  simp only [Submodule.map₂_iSup_left, Submodule.map₂_iSup_right, iSup_le_iff]
  exact fun n hn m hm ↦ Submodule.map₂_le.mpr fun v hv w hw ↦
    l.cocharacterWeightSpace_le_weightFiltration _ (add_le_add hm hn)
      (l.tmul_mem_cocharacterWeightSpace hv hw)

variable (V W) in
/-- The weight-`a` space of `V ⊗ W` is the sum over `i` of the images of `V_i ⊗ W_(a - i)`. -/
theorem cocharacterWeightSpace_tensor_eq_iSup (a : ℤ) :
    l.cocharacterWeightSpace (V ⊗[R] W) a =
      ⨆ i : ℤ, Submodule.map₂ (TensorProduct.mk R V W) (l.cocharacterWeightSpace V i)
        (l.cocharacterWeightSpace W (a - i)) := by
  simp only [cocharacterWeightSpace_def]
  rw [weightSpace_tensor_eq_iSup, ← Multiplicative.ofAdd.iSup_comp]
  simp only [← ofAdd_neg, ← ofAdd_add, neg_add_eq_sub]

variable (V W) in
/-- **The filtration of a tensor product is the convolution of the filtrations.** The step
`Fᵃ(V ⊗ W)` is the sum over `i` of the images of `Fⁱ V ⊗ F^(a - i) W`. -/
theorem weightFiltration_tensor_eq_iSup (a : ℤ) :
    l.weightFiltration (V ⊗[R] W) a =
      ⨆ i : ℤ, Submodule.map₂ (TensorProduct.mk R V W) (l.weightFiltration V i)
        (l.weightFiltration W (a - i)) := by
  apply le_antisymm
  · rw [weightFiltration_def]
    refine iSup₂_le fun n hn ↦ ?_
    rw [cocharacterWeightSpace_tensor_eq_iSup]
    exact iSup_mono fun i ↦ Submodule.map₂_le_map₂
      (l.cocharacterWeightSpace_le_weightFiltration V le_rfl)
      (l.cocharacterWeightSpace_le_weightFiltration W (sub_le_sub_right hn i))
  · refine iSup_le fun i ↦ Submodule.map₂_le.mpr fun v hv w hw ↦ ?_
    simpa only [TensorProduct.mk_apply, add_sub_cancel] using l.tmul_mem_weightFiltration hv hw

/-- If every weight of `V` is at most `a` and every weight of `W` is less than `b`, then every
weight of `V ⊗ W` is less than `a + b`. -/
theorem weightFiltration_tensor_eq_bot {a b : ℤ} (hV : l.weightFiltration V (a + 1) = ⊥)
    (hW : l.weightFiltration W b = ⊥) : l.weightFiltration (V ⊗[R] W) (a + b) = ⊥ := by
  rw [weightFiltration_tensor_eq_iSup, iSup_eq_bot]
  intro i
  rcases le_or_gt (a + 1) i with hi | hi
  · rw [eq_bot_iff.mpr ((l.weightFiltration_antitone V hi).trans hV.le), Submodule.map₂_bot_left]
  · rw [eq_bot_iff.mpr ((l.weightFiltration_antitone W (by omega)).trans hW.le),
      Submodule.map₂_bot_right]

/-- For `v` in the step `i` and `w` in the step `j`, the weight-`i + j` component of `v ⊗ w` is the
tensor product of the weight-`i` component of `v` and the weight-`j` component of `w`. -/
theorem cocharacterWeightProj_tmul_of_mem_weightFiltration {i j : ℤ} {v : V} {w : W}
    (hv : v ∈ l.weightFiltration V i) (hw : w ∈ l.weightFiltration W j) :
    l.cocharacterWeightProj (V ⊗[R] W) (i + j) (v ⊗ₜ[R] w) =
      l.cocharacterWeightProj V i v ⊗ₜ[R] l.cocharacterWeightProj W j w := by
  refine l.weightFiltration_induction_on hv (fun m hm v hv ↦ ?_) fun x y hx hy ↦ ?_
  · refine l.weightFiltration_induction_on hw (fun n hn w hw ↦ ?_) fun x y hx hy ↦ ?_
    · -- Both sides are `v ⊗ w` if `m = i` and `n = j`, and otherwise both vanish.
      have h := l.tmul_mem_cocharacterWeightSpace hv hw
      rcases hm.eq_or_lt with rfl | hm
      · rcases hn.eq_or_lt with rfl | hn
        · rw [l.cocharacterWeightProj_of_mem h, l.cocharacterWeightProj_of_mem hv,
            l.cocharacterWeightProj_of_mem hw]
        · rw [l.cocharacterWeightProj_of_mem_of_ne (by omega) h,
            l.cocharacterWeightProj_of_mem_of_ne hn.ne hw, TensorProduct.tmul_zero]
      · rw [l.cocharacterWeightProj_of_mem_of_ne (by omega) h,
          l.cocharacterWeightProj_of_mem_of_ne hm.ne hv, TensorProduct.zero_tmul]
    · simp only [TensorProduct.tmul_add, map_add, hx, hy]
  · simp only [TensorProduct.add_tmul, map_add, hx, hy]

/-- The scalar extension of `BialgHom.cocharacterWeightProj_tmul_of_mem_weightFiltration` to an
algebra `A`. For `x` in the scalar extension of the step `i` and `y` in that of the step `j`, the
weight-`i + j` component of `x ⊗ y` is the tensor product of the weight-`i` component of `x` and the
weight-`j` component of `y`. Here `(A ⊗ V) ⊗[A] (A ⊗ W)` is identified with `A ⊗ (V ⊗ W)`. -/
theorem baseChange_cocharacterWeightProj_tmul_of_mem_weightFiltration {A : Type*} [CommSemiring A]
    [Algebra R A] {i j : ℤ} {x : A ⊗[R] V} {y : A ⊗[R] W}
    (hx : x ∈ (l.weightFiltration V i).baseChange A)
    (hy : y ∈ (l.weightFiltration W j).baseChange A) :
    (l.cocharacterWeightProj (V ⊗[R] W) (i + j)).baseChange A
        ((TensorProduct.AlgebraTensorModule.distribBaseChange R A V W).symm (x ⊗ₜ[A] y)) =
      (TensorProduct.AlgebraTensorModule.distribBaseChange R A V W).symm
        ((l.cocharacterWeightProj V i).baseChange A x ⊗ₜ[A]
          (l.cocharacterWeightProj W j).baseChange A y) := by
  rw [Submodule.baseChange_eq_span] at hx hy
  induction hx, hy using Submodule.span_induction₂ with
  | mem_mem x y hx hy =>
    obtain ⟨v, hv, rfl⟩ := hx
    obtain ⟨w, hw, rfl⟩ := hy
    simp [l.cocharacterWeightProj_tmul_of_mem_weightFiltration hv hw]
  | zero_left _ _ => simp
  | zero_right _ _ => simp
  | add_left _ _ _ _ _ _ h h' => simp only [TensorProduct.add_tmul, map_add, h, h']
  | add_right _ _ _ _ _ _ h h' => simp only [TensorProduct.tmul_add, map_add, h, h']
  | smul_left _ _ _ _ _ h => simp only [← TensorProduct.smul_tmul', map_smul, h]
  | smul_right _ _ _ _ _ h => simp only [TensorProduct.tmul_smul, map_smul, h]

end BialgHom
