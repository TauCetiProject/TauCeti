/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.GradedModule.TensorProduct.Basic
public import TauCeti.Geometry.Hodge.RationalSubstructure
public import TauCeti.Geometry.Hodge.WeilOperator

/-!
# Tensor products of pure Hodge structures

The tensor product of pure Hodge structures is graded by adding bidegrees.  We construct its
conjugation from the tensor product of the two conjugate-linear involutions and use the internal
Hodge decompositions to package the total grading as a pure Hodge structure.

For integral pure Hodge structures, the tensor product is carried by the tensor product of the two
lattices: the tensor product of the two complexifications is a complexification of it, whose
lattice conjugation is the tensor product of the two lattice conjugations
(`TauCeti.Hodge.latticeConjugation_tensorProduct`).

## Main declarations

* `TauCeti.Hodge.HodgeStructureOn.tensorProduct`: the tensor product pure Hodge structure.
* `TauCeti.Hodge.HodgeStructureOn.tensorProduct_piece_eq_iSup`: the tensor-product Hodge piece as
  the supremum of products of Hodge pieces of complementary total degree.
* `TauCeti.Hodge.HodgeStructureOn.tensorProduct_F_eq_iSup_piece`: the tensor-product filtration
  as the supremum of products of Hodge pieces.
* `TauCeti.Hodge.HodgeStructureOn.tmul_mem_tensorProduct`: pure tensors have the expected total
  Hodge degree.
* `TauCeti.Hodge.HodgeStructureOn.weilOperator_tensorProduct`: the Weil operator of the tensor
  product is the tensor product of the Weil operators.
* `TauCeti.Hodge.HodgeStructure.tensorProduct`: the tensor product of two integral pure Hodge
  structures, on the tensor product of their lattices.
* `TauCeti.Hodge.HodgeStructure.tensorProduct_weilOperator`: the Weil operator of the integral
  tensor product is the tensor product of the two Weil operators.
* `TauCeti.Hodge.rationalTensorLatticeMap`: the rational structure map of a tensor product.
* `TauCeti.Hodge.RationalHodgeSubstructure.tensorProduct_level_le`: products of rational
  level pieces lie in the level of the tensor product.
-/

public section

open scoped TensorProduct

namespace TauCeti.Hodge

universe u v

namespace HodgeStructureOn

variable {W₁ : Type u} {W₂ : Type v} [AddCommGroup W₁] [Module ℂ W₁]
  [AddCommGroup W₂] [Module ℂ W₂]
variable {ω₁ : Conjugation W₁} {ω₂ : Conjugation W₂} {n₁ n₂ : ℤ}

private noncomputable def pieceGrading (hs : HodgeStructureOn W₁ ω₁ n₁) :
    InternalGrading ℂ W₁ ℤ where
  piece := hs.piece
  isInternal := hs.isInternal_piece

private theorem map_tensorProduct_piece
    (hs₁ : HodgeStructureOn W₁ ω₁ n₁) (hs₂ : HodgeStructureOn W₂ ω₂ n₂) (p q : ℤ) :
    (Submodule.map₂ (TensorProduct.mk ℂ W₁ W₂) (hs₁.piece p) (hs₂.piece q)).map
        (ω₁.tensorProduct ω₂).toEquiv.toLinearMap =
      Submodule.map₂ (TensorProduct.mk ℂ W₁ W₂)
        (hs₁.piece (n₁ - p)) (hs₂.piece (n₂ - q)) := by
  apply le_antisymm
  · rw [Submodule.map_le_iff_le_comap]
    refine Submodule.map₂_le.mpr fun x hx y hy ↦ ?_
    -- The preimage condition is exactly the image of a pure tensor under the tensor conjugation.
    change (ω₁.tensorProduct ω₂).toEquiv (x ⊗ₜ[ℂ] y) ∈
      Submodule.map₂ (TensorProduct.mk ℂ W₁ W₂)
        (hs₁.piece (n₁ - p)) (hs₂.piece (n₂ - q))
    rw [Conjugation.tensorProduct_toEquiv_tmul]
    exact Submodule.apply_mem_map₂ (TensorProduct.mk ℂ W₁ W₂)
      (hs₁.conj_mem_piece hx) (hs₂.conj_mem_piece hy)
  · refine Submodule.map₂_le.mpr fun x hx y hy ↦ ?_
    have hx' : x ∈ (hs₁.piece p).map ω₁.toEquiv.toLinearMap := by
      rw [hs₁.conj_piece]
      exact hx
    have hy' : y ∈ (hs₂.piece q).map ω₂.toEquiv.toLinearMap := by
      rw [hs₂.conj_piece]
      exact hy
    obtain ⟨x', hx₀, hxx⟩ := Submodule.mem_map.1 hx'
    obtain ⟨y', hy₀, hyy⟩ := Submodule.mem_map.1 hy'
    refine Submodule.mem_map.2 ⟨x' ⊗ₜ[ℂ] y',
      Submodule.apply_mem_map₂ (TensorProduct.mk ℂ W₁ W₂) hx₀ hy₀, ?_⟩
    -- Rewrite the bundled semilinear map as its action on a pure tensor.
    change (ω₁.tensorProduct ω₂).toEquiv (x' ⊗ₜ[ℂ] y') = x ⊗ₜ[ℂ] y
    rw [Conjugation.tensorProduct_toEquiv_tmul]
    exact congrArg₂ (fun a b ↦ a ⊗ₜ[ℂ] b)
      (show ω₁.toEquiv x' = x from hxx) (show ω₂.toEquiv y' = y from hyy)

private theorem tensorProduct_piece_map_conj
    (hs₁ : HodgeStructureOn W₁ ω₁ n₁) (hs₂ : HodgeStructureOn W₂ ω₂ n₂) (p : ℤ) :
    (((pieceGrading hs₁).tensorProduct (pieceGrading hs₂)).piece p).map
        (ω₁.tensorProduct ω₂).toEquiv.toLinearMap =
      ((pieceGrading hs₁).tensorProduct (pieceGrading hs₂)).piece (n₁ + n₂ - p) := by
  rw [InternalGrading.tensorProduct_piece_eq_iSup,
    InternalGrading.tensorProduct_piece_eq_iSup, Submodule.map_iSup]
  simp only [pieceGrading]
  -- Unfolding the private wrapper leaves the two total-degree sums in their explicit form.
  change (⨆ q : ℤ, (Submodule.map₂ (TensorProduct.mk ℂ W₁ W₂)
      (hs₁.piece q) (hs₂.piece (p - q))).map
        (ω₁.tensorProduct ω₂).toEquiv.toLinearMap) =
    ⨆ r : ℤ, Submodule.map₂ (TensorProduct.mk ℂ W₁ W₂)
      (hs₁.piece r) (hs₂.piece (n₁ + n₂ - p - r))
  refine le_antisymm (iSup_le fun q ↦ ?_) (iSup_le fun r ↦ ?_)
  · rw [map_tensorProduct_piece hs₁ hs₂]
    apply le_iSup_of_le (n₁ - q)
    -- The selected index is the complementary first degree.
    rw [show n₂ - (p - q) = n₁ + n₂ - p - (n₁ - q) by omega]
  · apply le_iSup_of_le (n₁ - r)
    rw [map_tensorProduct_piece hs₁ hs₂]
    -- The selected index is the inverse reindexing of the first branch.
    rw [show n₁ - (n₁ - r) = r by omega,
      show n₂ - (p - (n₁ - r)) = n₁ + n₂ - p - r by omega]

/-- The tensor product pure Hodge structure, whose weight is the sum of the weights. -/
noncomputable def tensorProduct (hs₁ : HodgeStructureOn W₁ ω₁ n₁)
    (hs₂ : HodgeStructureOn W₂ ω₂ n₂) :
    HodgeStructureOn (W₁ ⊗[ℂ] W₂) (ω₁.tensorProduct ω₂) (n₁ + n₂) :=
  ofDecomposition {
    isInternal := (pieceGrading hs₁).tensorProduct (pieceGrading hs₂) |>.isInternal
    map_conj := tensorProduct_piece_map_conj hs₁ hs₂
    exists_forall_lt_eq_bot := by
      obtain ⟨a₁, ha₁⟩ := hs₁.F_top
      obtain ⟨a₂, ha₂⟩ := hs₂.F_top
      refine ⟨a₁ + a₂, fun p hp ↦ ?_⟩
      rw [InternalGrading.tensorProduct_piece_eq_iSup]
      -- Every total degree below `a₁ + a₂` has a vanishing factor in each summand.
      change (⨆ q : ℤ, Submodule.map₂ (TensorProduct.mk ℂ W₁ W₂)
          (hs₁.piece q) (hs₂.piece (p - q))) = ⊥
      apply bot_unique
      refine iSup_le fun q ↦ ?_
      by_cases hq : q < a₁
      · rw [hs₁.piece_eq_bot_of_F_eq_top ha₁ hq]
        simp
      · have _ : a₁ ≤ q := le_of_not_gt hq
        have hpq : p - q < a₂ := by omega
        rw [hs₂.piece_eq_bot_of_F_eq_top ha₂ hpq]
        simp }

/-- The tensor-product filtration is the supremum of products of Hodge pieces of total degree at
least `p`. -/
theorem tensorProduct_F_eq_iSup_piece (hs₁ : HodgeStructureOn W₁ ω₁ n₁)
    (hs₂ : HodgeStructureOn W₂ ω₂ n₂) (p : ℤ) :
    (hs₁.tensorProduct hs₂).F p =
      ⨆ q : ℤ, ⨆ (_ : p ≤ q), ⨆ r : ℤ,
        Submodule.map₂ (TensorProduct.mk ℂ W₁ W₂)
          (hs₁.piece r) (hs₂.piece (q - r)) := by
  rw [tensorProduct, ofDecomposition_F]
  simp only [InternalGrading.tensorProduct_piece_eq_iSup, pieceGrading]

/-- The tensor-product Hodge piece is the supremum of products of pieces of complementary total
degree. -/
@[simp]
theorem tensorProduct_piece_eq_iSup (hs₁ : HodgeStructureOn W₁ ω₁ n₁)
    (hs₂ : HodgeStructureOn W₂ ω₂ n₂) (p : ℤ) :
    (hs₁.tensorProduct hs₂).piece p =
      ⨆ r : ℤ, Submodule.map₂ (TensorProduct.mk ℂ W₁ W₂)
        (hs₁.piece r) (hs₂.piece (p - r)) := by
  rw [tensorProduct, ofDecomposition_piece]
  exact InternalGrading.tensorProduct_piece_eq_iSup (pieceGrading hs₁) (pieceGrading hs₂) p

/-- A pure tensor of vectors in Hodge degrees `p` and `q` has degree `p + q`. -/
theorem tmul_mem_tensorProduct (hs₁ : HodgeStructureOn W₁ ω₁ n₁)
    (hs₂ : HodgeStructureOn W₂ ω₂ n₂) {p q : ℤ} {x : W₁} {y : W₂}
    (hx : x ∈ hs₁.piece p) (hy : y ∈ hs₂.piece q) :
    x ⊗ₜ[ℂ] y ∈ (hs₁.tensorProduct hs₂).piece (p + q) := by
  rw [tensorProduct, ofDecomposition_piece]
  exact InternalGrading.tmul_mem_tensorProduct (pieceGrading hs₁) (pieceGrading hs₂) hx hy

/-- The Weil operator of a tensor product of pure Hodge structures is the tensor product of the
two Weil operators: on a product of components of degrees `r` and `p - r` both act by
`i^(2r-n₁) i^(2(p-r)-n₂) = i^(2p-(n₁+n₂))`. -/
@[simp]
theorem weilOperator_tensorProduct (hs₁ : HodgeStructureOn W₁ ω₁ n₁)
    (hs₂ : HodgeStructureOn W₂ ω₂ n₂) :
    (hs₁.tensorProduct hs₂).weilOperator =
      TensorProduct.map hs₁.weilOperator hs₂.weilOperator := by
  refine ((hs₁.tensorProduct hs₂).weilOperator_unique _ fun p x hx ↦ ?_).symm
  have hle : (hs₁.tensorProduct hs₂).piece p ≤ LinearMap.ker
      (TensorProduct.map hs₁.weilOperator hs₂.weilOperator -
        Complex.I ^ (2 * p - (n₁ + n₂)) • LinearMap.id) := by
    rw [tensorProduct_piece_eq_iSup]
    refine iSup_le fun r ↦ Submodule.map₂_le.mpr fun a ha b hb ↦ ?_
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      TensorProduct.mk_apply, TensorProduct.map_tmul, hs₁.weilOperator_apply_of_mem ha,
      hs₂.weilOperator_apply_of_mem hb, TensorProduct.smul_tmul_smul,
      ← zpow_add₀ Complex.I_ne_zero, sub_eq_zero]
    congr 2
    ring
  simpa [sub_eq_zero] using hle hx

end HodgeStructureOn

/-! ### The tensor product of two integral Hodge structures -/

variable {V : Type*} {V' : Type*} {Vℂ : Type*} {V'ℂ : Type*}
variable [AddCommGroup V] [AddCommGroup V'] [AddCommGroup Vℂ] [Module ℂ Vℂ]
variable [AddCommGroup V'ℂ] [Module ℂ V'ℂ]
variable {ιℂ : V →ₗ[ℤ] Vℂ} {ι'ℂ : V' →ₗ[ℤ] V'ℂ}

namespace HodgeStructure

variable {hℂ : IsBaseChange ℂ ιℂ} {h'ℂ : IsBaseChange ℂ ι'ℂ} {n n' : ℤ}

/-- The tensor product of two integral pure Hodge structures, of weight the sum of the weights. It
is carried by the tensor product of the lattices, and its Hodge filtration is that of the tensor
product of the complex Hodge structures (`HodgeStructure.tensorProduct_F`). -/
noncomputable def tensorProduct (hs : HodgeStructure hℂ n) (hs' : HodgeStructure h'ℂ n') :
    HodgeStructure (isBaseChange_tensorLatticeMap hℂ h'ℂ) (n + n') :=
  (HodgeStructureOn.tensorProduct hs hs').comap (LinearEquiv.refl ℂ _) fun x ↦ by
    rw [latticeConjugation_tensorProduct, LinearEquiv.refl_apply, LinearEquiv.refl_apply]

variable (hs : HodgeStructure hℂ n) (hs' : HodgeStructure h'ℂ n')

/-- The Hodge filtration of the tensor product of two integral Hodge structures is that of the
tensor product of the complex Hodge structures. -/
@[simp]
theorem tensorProduct_F (p : ℤ) :
    (hs.tensorProduct hs').F p = (HodgeStructureOn.tensorProduct hs hs').F p := by
  rw [tensorProduct, HodgeStructureOn.comap_F, LinearEquiv.refl_toLinearMap, Submodule.comap_id]

/-- The Hodge components of the tensor product of two integral Hodge structures are those of the
tensor product of the complex Hodge structures. -/
@[simp]
theorem tensorProduct_piece (p : ℤ) :
    (hs.tensorProduct hs').piece p = (HodgeStructureOn.tensorProduct hs hs').piece p := by
  rw [tensorProduct, HodgeStructureOn.comap_piece, LinearEquiv.refl_toLinearMap,
    Submodule.comap_id]

/-- The Weil operator of the integral tensor product is the tensor product of the Weil operators. -/
@[simp]
theorem tensorProduct_weilOperator :
    (hs.tensorProduct hs').weilOperator =
      TensorProduct.map hs.weilOperator hs'.weilOperator := by
  simp [tensorProduct, HodgeStructureOn.weilOperator_comap]

end HodgeStructure

noncomputable section RationalLevel

universe u₁ u₂ v₁ v₂ w₁ w₂

variable {I : Type u₁} {J : Type u₂} {A : Type v₁} {B : Type v₂} {X : Type w₁} {Y : Type w₂}
variable [AddCommGroup I] [AddCommGroup J]
variable [AddCommGroup A] [Module ℚ A] [AddCommGroup B] [Module ℚ B]
variable [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
variable {i : I →ₗ[ℤ] A} {j : J →ₗ[ℤ] B}
variable {c : I →ₗ[ℤ] X} {d : J →ₗ[ℤ] Y}

/-- The rational lattice map of a tensor product, sending integral pure tensors to
the tensor of their rational images. -/
@[expose]
def rationalTensorLatticeMap (i : I →ₗ[ℤ] A) (j : J →ₗ[ℤ] B) :
    I ⊗[ℤ] J →ₗ[ℤ] A ⊗[ℚ] B :=
  (TensorProduct.mapOfCompatibleSMul ℚ ℤ ℤ A B ∘ₗ
    TensorProduct.map i j).toAddMonoidHom.toIntLinearMap

/-- The tensor product of two rationalifications is a rationalification of the tensor lattice. -/
theorem isBaseChange_rationalTensorLatticeMap (hi : IsBaseChange ℚ i) (hj : IsBaseChange ℚ j) :
    IsBaseChange ℚ (rationalTensorLatticeMap i j) := hi.tensorProduct hj

/-- The rational tensor lattice map acts componentwise on pure tensors. -/
@[simp]
theorem rationalTensorLatticeMap_tmul (x : I) (y : J) :
    rationalTensorLatticeMap i j (x ⊗ₜ[ℤ] y) = i x ⊗ₜ[ℚ] j y := rfl

/-- Restrict scalars on a complexification to the rationals for the tensor comparison. -/
local instance (priority := low) moduleRatOfTensorComplex {Z : Type*} [AddCommGroup Z]
    [Module ℂ Z] : Module ℚ Z :=
  Module.restrictScalars ℚ ℂ Z
local instance {Z : Type*} [AddCommGroup Z] [Module ℂ Z] : IsScalarTower ℚ ℂ Z :=
  IsScalarTower.restrictScalars ℚ ℂ Z
local instance : IsScalarTower ℤ ℚ ℂ where
  smul_assoc z q w := by norm_num [Algebra.smul_def, smul_eq_mul]; ring
local instance {Z : Type*} [AddCommGroup Z] [Module ℂ Z] : IsScalarTower ℤ ℚ Z :=
  IsScalarTower.to₁₂₄ ℤ ℚ ℂ Z

/-- Complexification of a rational tensor acts componentwise on pure tensors. -/
theorem rationalToComplexMap_tensorProduct_tmul (hi : IsBaseChange ℚ i) (hj : IsBaseChange ℚ j)
    (x : A) (y : B) :
    rationalToComplexMap (isBaseChange_rationalTensorLatticeMap hi hj)
        (tensorLatticeMap c d) (x ⊗ₜ[ℚ] y) =
      rationalToComplexMap hi c x ⊗ₜ[ℂ] rationalToComplexMap hj d y := by
  induction x using hi.inductionOn with
  | tmul v =>
    induction y using hj.inductionOn with
    | tmul w =>
      rw [← rationalTensorLatticeMap_tmul (i := i) (j := j) v w,
        rationalToComplexMap_apply_ι, tensorLatticeMap_tmul]
      simp
    | smul q y hy =>
      rw [TensorProduct.tmul_smul, map_smul, hy]
      simp only [map_smul, TensorProduct.tmul_smul]
    | add y z hy hz =>
      simp only [TensorProduct.tmul_add, map_add] at *
      rw [hy, hz]
  | smul q x hx =>
    rw [← TensorProduct.smul_tmul' q x y, map_smul, hx]
    simp only [map_smul, ← TensorProduct.smul_tmul']
  | add x z hx hz =>
    simp only [TensorProduct.add_tmul, map_add] at *
    rw [hx, hz]

private theorem rationalToComplexSubmodule_tensorProduct_le (hi : IsBaseChange ℚ i)
    (hj : IsBaseChange ℚ j) (hc : IsBaseChange ℂ c) (hd : IsBaseChange ℂ d)
    (U : Submodule ℚ A) (V : Submodule ℚ B) :
    rationalToComplexSubmodule (isBaseChange_rationalTensorLatticeMap hi hj)
        (isBaseChange_tensorLatticeMap hc hd) (Submodule.map₂ (TensorProduct.mk ℚ A B) U V) ≤
      Submodule.map₂ (TensorProduct.mk ℂ X Y)
        (rationalToComplexSubmodule hi hc U) (rationalToComplexSubmodule hj hd V) := by
  let S := Submodule.map₂ (TensorProduct.mk ℂ X Y)
    (rationalToComplexSubmodule hi hc U) (rationalToComplexSubmodule hj hd V)
  have hle : Submodule.map₂ (TensorProduct.mk ℚ A B) U V ≤
      (S.restrictScalars ℚ).comap
        (rationalToComplexMap (isBaseChange_rationalTensorLatticeMap hi hj)
          (tensorLatticeMap c d)) := by
    apply Submodule.map₂_le.mpr
    intro a ha b hb
    -- Unfold the restricted-scalar comap on the pure tensor.
    change rationalToComplexMap (isBaseChange_rationalTensorLatticeMap hi hj) (tensorLatticeMap c d)
      (a ⊗ₜ[ℚ] b) ∈ S
    rw [rationalToComplexMap_tensorProduct_tmul hi hj]
    apply Submodule.apply_mem_map₂ (TensorProduct.mk ℂ X Y)
    · rw [rationalToComplexSubmodule_eq_span]
      exact Submodule.subset_span ⟨a, ha, rationalToComplexLinearEquiv_one_tmul hi hc a⟩
    · rw [rationalToComplexSubmodule_eq_span]
      exact Submodule.subset_span ⟨b, hb, rationalToComplexLinearEquiv_one_tmul hj hd b⟩
  rw [rationalToComplexSubmodule_eq_span]
  apply Submodule.span_le.mpr
  rintro _ ⟨x, hx, rfl⟩
  -- Express the span generator through the base-change equivalence.
  change rationalToComplexLinearEquiv (isBaseChange_rationalTensorLatticeMap hi hj)
    (isBaseChange_tensorLatticeMap hc hd) (1 ⊗ₜ[ℚ] x) ∈ S
  rw [rationalToComplexLinearEquiv_one_tmul]
  exact hle hx

private theorem tensorProduct_le_rationalToComplexSubmodule (hi : IsBaseChange ℚ i)
    (hj : IsBaseChange ℚ j) (hc : IsBaseChange ℂ c) (hd : IsBaseChange ℂ d)
    (U : Submodule ℚ A) (V : Submodule ℚ B) :
    Submodule.map₂ (TensorProduct.mk ℂ X Y)
        (rationalToComplexSubmodule hi hc U) (rationalToComplexSubmodule hj hd V) ≤
      rationalToComplexSubmodule (isBaseChange_rationalTensorLatticeMap hi hj)
        (isBaseChange_tensorLatticeMap hc hd) (Submodule.map₂ (TensorProduct.mk ℚ A B) U V) := by
  rw [rationalToComplexSubmodule_eq_span hi hc U,
    rationalToComplexSubmodule_eq_span hj hd V, Submodule.map₂_span_span]
  apply Submodule.span_le.mpr
  rintro _ ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
  simp only [rationalToComplexLinearEquiv_one_tmul]
  -- The span generator is a pure tensor of complexified rational vectors.
  change rationalToComplexMap hi c a ⊗ₜ[ℂ] rationalToComplexMap hj d b ∈ _
  rw [← rationalToComplexMap_tensorProduct_tmul hi hj]
  rw [rationalToComplexSubmodule_eq_span]
  exact Submodule.subset_span
    ⟨a ⊗ₜ[ℚ] b, Submodule.apply_mem_map₂ (TensorProduct.mk ℚ A B) ha hb,
      by simp only [rationalToComplexLinearEquiv_one_tmul]⟩

/-- Complexification of the tensor-product image is the tensor-product image of the
complexifications. -/
theorem rationalToComplexSubmodule_tensorProduct (hi : IsBaseChange ℚ i)
    (hj : IsBaseChange ℚ j) (hc : IsBaseChange ℂ c) (hd : IsBaseChange ℂ d)
    (U : Submodule ℚ A) (V : Submodule ℚ B) :
    rationalToComplexSubmodule (isBaseChange_rationalTensorLatticeMap hi hj)
        (isBaseChange_tensorLatticeMap hc hd) (Submodule.map₂ (TensorProduct.mk ℚ A B) U V) =
      Submodule.map₂ (TensorProduct.mk ℂ X Y)
        (rationalToComplexSubmodule hi hc U) (rationalToComplexSubmodule hj hd V) :=
  le_antisymm (rationalToComplexSubmodule_tensorProduct_le hi hj hc hd U V)
    (tensorProduct_le_rationalToComplexSubmodule hi hj hc hd U V)

variable {n m : ℤ} {hc : IsBaseChange ℂ c} {hd : IsBaseChange ℂ d}
variable {hs : HodgeStructure hc n} {ht : HodgeStructure hd m}

private theorem tensor_WC_spanning (hi : IsBaseChange ℚ i) (hj : IsBaseChange ℚ j)
    (W : RationalHodgeSubstructure hi hs) (Z : RationalHodgeSubstructure hj ht) :
    let S := Submodule.map₂ (TensorProduct.mk ℂ X Y) W.WC Z.WC
    S ≤ ⨆ k : ℤ, S ⊓ (hs.tensorProduct ht).piece k := by
  dsimp only
  conv_lhs => rw [W.WC_eq_iSup_inf_piece, Z.WC_eq_iSup_inf_piece]
  rw [Submodule.map₂_iSup_left]
  refine iSup_le fun r => ?_
  rw [Submodule.map₂_iSup_right]
  refine iSup_le fun s => le_iSup_of_le (r + s) ?_
  apply Submodule.map₂_le.mpr
  intro x hx y hy
  refine ⟨Submodule.apply_mem_map₂ (TensorProduct.mk ℂ X Y) hx.1 hy.1, ?_⟩
  rw [HodgeStructure.tensorProduct_piece]
  exact HodgeStructureOn.tmul_mem_tensorProduct hs ht hx.2 hy.2

private theorem tensor_F_le (p q : ℤ) :
    Submodule.map₂ (TensorProduct.mk ℂ X Y) (hs.F p) (ht.F q) ≤
      (hs.tensorProduct ht).F (p + q) := by
  rw [HodgeStructure.tensorProduct_F, HodgeStructureOn.tensorProduct_F_eq_iSup_piece]
  simp only [HodgeStructureOn.F_eq_iSup_piece, Submodule.map₂_iSup_left,
    Submodule.map₂_iSup_right]
  refine iSup_le fun r => iSup_le fun hr => iSup_le fun s => iSup_le fun hs => ?_
  refine le_iSup_of_le (s + r) (le_iSup_of_le (add_le_add hs hr) (le_iSup_of_le s ?_))
  rw [show s + r - s = r by omega]

namespace RationalHodgeSubstructure

/-- The tensor product of rational level pieces lies in the level of the tensor product. -/
theorem tensorProduct_level_le (hi : IsBaseChange ℚ i) (hj : IsBaseChange ℚ j)
    (p q : ℤ) :
    Submodule.map₂ (TensorProduct.mk ℚ A B)
        (RationalHodgeSubstructure.level hi hs p).WQ
        (RationalHodgeSubstructure.level hj ht q).WQ ≤
      (RationalHodgeSubstructure.level (isBaseChange_rationalTensorLatticeMap hi hj)
        (hs.tensorProduct ht) (p + q)).WQ := by
  let W := RationalHodgeSubstructure.level hi hs p
  let Z := RationalHodgeSubstructure.level hj ht q
  have hWC :
      rationalToComplexSubmodule (isBaseChange_rationalTensorLatticeMap hi hj)
        (isBaseChange_tensorLatticeMap hc hd) (Submodule.map₂ (TensorProduct.mk ℚ A B) W.WQ Z.WQ) =
      Submodule.map₂ (TensorProduct.mk ℂ X Y) W.WC Z.WC :=
    by simpa only [WC_def] using rationalToComplexSubmodule_tensorProduct hi hj hc hd W.WQ Z.WQ
  let T : RationalHodgeSubstructure (isBaseChange_rationalTensorLatticeMap hi hj)
      (hs.tensorProduct ht) := {
    WQ := Submodule.map₂ (TensorProduct.mk ℚ A B) W.WQ Z.WQ
    hodge_spanning := by
      rw [hWC]
      apply le_antisymm
      · simpa only [HodgeStructure.tensorProduct_piece] using tensor_WC_spanning hi hj W Z
      · exact iSup_le fun _ => inf_le_left }
  have hle : T.WC ≤ (hs.tensorProduct ht).F (p + q) := by
    rw [WC_def, show T.WQ = Submodule.map₂ (TensorProduct.mk ℚ A B) W.WQ Z.WQ from rfl, hWC]
    refine le_trans ?_ (tensor_F_le (hs := hs) (ht := ht) p q)
    apply Submodule.map₂_le.mpr
    intro x hx y hy
    exact Submodule.apply_mem_map₂ (TensorProduct.mk ℂ X Y)
      (RationalHodgeSubstructure.level_WC_le (hℚ := hi) (hs := hs) p hx)
      (RationalHodgeSubstructure.level_WC_le (hℚ := hj) (hs := ht) q hy)
  exact (RationalHodgeSubstructure.le_level_iff T (p + q)).mpr hle

end RationalHodgeSubstructure

end RationalLevel

end TauCeti.Hodge
