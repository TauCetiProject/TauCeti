/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.GradedModule.TensorProduct.Basic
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
* `TauCeti.Hodge.HodgeStructureOn.isMorphism_tensorProduct_iff`: a criterion for a pairing to
  be a Hodge morphism in terms of its action on pure tensors of Hodge components.
* `TauCeti.Hodge.HodgeStructureOn.IsMorphism.tensorProduct_map`: taking the tensor product
  of two morphisms preserves the Hodge structures.
* `TauCeti.Hodge.HodgeStructureOn.weilOperator_tensorProduct`: the Weil operator of the tensor
  product is the tensor product of the Weil operators.
* `TauCeti.Hodge.HodgeStructure.tensorProduct`: the tensor product of two integral pure Hodge
  structures, on the tensor product of their lattices.
* `TauCeti.Hodge.HodgeStructure.tensorProduct_weilOperator`: the Weil operator of the integral
  tensor product is the tensor product of the two Weil operators.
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

namespace HodgeStructureOn

variable {W₁ : Type*} {W₂ : Type*} {W₃ : Type*}
variable [AddCommGroup W₁] [Module ℂ W₁] [AddCommGroup W₂] [Module ℂ W₂]
  [AddCommGroup W₃] [Module ℂ W₃]
variable {ω₁ : Conjugation W₁} {ω₂ : Conjugation W₂} {ω₃ : Conjugation W₃}
variable {n₁ n₂ : ℤ}

/-- A complex-linear map from a tensor product is a Hodge morphism precisely when it
commutes with conjugation and sends pairs of Hodge components into the component of summed
degree. This criterion applies to pairings such as cup products via tensor lifting. -/
theorem isMorphism_tensorProduct_iff (hs₁ : HodgeStructureOn W₁ ω₁ n₁)
    (hs₂ : HodgeStructureOn W₂ ω₂ n₂) (hs₃ : HodgeStructureOn W₃ ω₃ (n₁ + n₂))
    (f : W₁ ⊗[ℂ] W₂ →ₗ[ℂ] W₃) :
    IsMorphism (hs₁.tensorProduct hs₂) hs₃ f ↔
      (∀ x y, f (ω₁.toEquiv x ⊗ₜ[ℂ] ω₂.toEquiv y) = ω₃.toEquiv (f (x ⊗ₜ[ℂ] y))) ∧
        ∀ (p q : ℤ) (x : W₁) (y : W₂), x ∈ hs₁.piece p → y ∈ hs₂.piece q →
          f (x ⊗ₜ[ℂ] y) ∈ hs₃.piece (p + q) := by
  constructor
  · intro hf
    refine ⟨?_, ?_⟩
    · intro x y
      simpa only [Conjugation.tensorProduct_toEquiv_tmul] using hf.commutes_conj (x ⊗ₜ[ℂ] y)
    · intro p q x y hx hy
      exact hf.map_piece_le (p + q) ⟨_, hs₁.tmul_mem_tensorProduct hs₂ hx hy, rfl⟩
  · rintro ⟨hc, hf⟩
    have hc' : ∀ x, f ((ω₁.tensorProduct ω₂).toEquiv x) = ω₃.toEquiv (f x) := by
      intro x
      induction x using TensorProduct.inductionOn with
      | tmul x y => simpa only [Conjugation.tensorProduct_toEquiv_tmul] using hc x y
      | add x y hx hy => simp only [map_add, hx, hy]
    refine ⟨hc', fun p ↦ ?_⟩
    rw [tensorProduct_F_eq_iSup_piece hs₁ hs₂, Submodule.map_le_iff_le_comap]
    refine iSup₂_le fun q hpq ↦ iSup_le fun r ↦ ?_
    refine Submodule.map₂_le.mpr fun x hx y hy ↦ ?_
    change f (x ⊗ₜ[ℂ] y) ∈ hs₃.F p
    have hxy := hf r (q - r) x y hx hy
    rw [show r + (q - r) = q by omega] at hxy
    exact hs₃.F_antitone hpq (hs₃.piece_le_F q hxy)

/-- The tensor of two morphisms of pure Hodge structures is a morphism for the
tensor-product structures. -/
theorem IsMorphism.tensorProduct_map
    {W₄ : Type*} [AddCommGroup W₄] [Module ℂ W₄] {ω₄ : Conjugation W₄}
    {hs₁ : HodgeStructureOn W₁ ω₁ n₁} {hs₂ : HodgeStructureOn W₂ ω₂ n₂}
    {hs₃ : HodgeStructureOn W₃ ω₃ n₁} {hs₄ : HodgeStructureOn W₄ ω₄ n₂}
    {f : W₁ →ₗ[ℂ] W₃} {g : W₂ →ₗ[ℂ] W₄}
    (hf : IsMorphism hs₁ hs₃ f) (hg : IsMorphism hs₂ hs₄ g) :
    IsMorphism (hs₁.tensorProduct hs₂) (hs₃.tensorProduct hs₄)
      (TensorProduct.map f g) := by
  apply (isMorphism_tensorProduct_iff hs₁ hs₂ (hs₃.tensorProduct hs₄) _).mpr
  refine ⟨fun x y ↦ ?_, fun p q x y hx hy ↦ ?_⟩
  · rw [TensorProduct.map_tmul, TensorProduct.map_tmul, hf.commutes_conj, hg.commutes_conj,
      Conjugation.tensorProduct_toEquiv_tmul]
  · rw [TensorProduct.map_tmul]
    exact hs₃.tmul_mem_tensorProduct hs₄ (hf.map_piece_le p ⟨x, hx, rfl⟩)
      (hg.map_piece_le q ⟨y, hy, rfl⟩)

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

end TauCeti.Hodge
