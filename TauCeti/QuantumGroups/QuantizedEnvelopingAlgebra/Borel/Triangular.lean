/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.DegreeWeight
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Borel.Basic
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Grading
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Triangular.Decomposition

import Mathlib.RingTheory.Flat.Basic

/-!
# The triangular factorization of the Borel subalgebras

Let `f` be Lusztig's algebra (`TauCeti.Half`) and `U = U_q(D)`. The multiplication maps

  `f ⊗ K[Y] → U`, `z ⊗ a ↦ z(E) a(K)`  and  `f ⊗ K[Y] → U`, `x ⊗ a ↦ x(F) a(K)`

have ranges the positive and negative Borel subalgebras `B₊` and `B₋`, for every `q`. For `q ≠ 0`
the first is injective, as the restriction of the opposite triangular decomposition
`f ⊗ K[Y] ⊗ f ≅ U` to `f ⊗ K[Y] ⊗ 1`. The second is the first transported by the Chevalley
involution after inverting the torus, so its range and injectivity follow. So
`B₊ ≅ f ⊗ K[Y] ≅ B₋` as vector spaces: every element of `B₊` is uniquely a sum `Σ zⱼ(E) K_(wⱼ)`
with the `wⱼ` distinct, and likewise for `B₋`.

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.positiveBorelMap`, `negativeBorelMap`: the multiplication
  maps `f ⊗ K[Y] → U`.
* `TauCeti.QuantizedEnvelopingAlgebra.positiveBorelEquiv`, `negativeBorelEquiv`: for `q ≠ 0`, the
  linear isomorphisms `f ⊗ K[Y] ≃ B₊` and `f ⊗ K[Y] ≃ B₋`.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.range_positiveBorelMap`, `range_negativeBorelMap`: the
  ranges are `B₊` and `B₋`.
* `TauCeti.QuantizedEnvelopingAlgebra.positiveBorelMap_injective`, `negativeBorelMap_injective`:
  injectivity for `q ≠ 0`.
* `TauCeti.QuantizedEnvelopingAlgebra.positiveBorelEquiv_symm_mul`, `negativeBorelEquiv_symm_mul`:
  the coordinates of `z(E) a(K)` and `x(F) a(K)` are `z ⊗ a` and `x ⊗ a`, with the generator cases
  `positiveBorelEquiv_symm_e`, `positiveBorelEquiv_symm_k`, `negativeBorelEquiv_symm_f` and
  `negativeBorelEquiv_symm_k`.
* `TauCeti.QuantizedEnvelopingAlgebra.positiveBorelMap_positiveBorelEquiv_symm`,
  `negativeBorelMap_negativeBorelEquiv_symm`: every element of `B₊` or `B₋` is reconstructed from
  its coordinates, and `positiveBorelEquiv_symm_positiveBorelMap`,
  `negativeBorelEquiv_symm_negativeBorelMap` give the coordinates of any image.
* `TauCeti.QuantizedEnvelopingAlgebra.positiveBorelEquiv_mul_positiveBorelEquiv`,
  `negativeBorelEquiv_mul_negativeBorelEquiv`: the products of `B₊` and `B₋` in coordinates.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  §3.2.
* I. Heckenberger, *Lusztig isomorphisms for Drinfel'd doubles of bosonizations of Nichols
  algebras of diagonal type*, J. Algebra 323 (2010), §4.
-/

public section

open scoped TensorProduct

noncomputable section

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  (D : CartanDatum ι X Y) (q : K)

local notation "H" => Half (cartanBraiding D q) (cartanBraiding_symm D q)
local notation "U" => QuantizedEnvelopingAlgebra D q
local notation "θ" => halfGenerator (cartanBraiding D q) (cartanBraiding_symm D q)

/-- The multiplication map `f ⊗ K[Y] → U`, `z ⊗ a ↦ z(E) a(K)`, onto the positive Borel
subalgebra. -/
def positiveBorelMap : H ⊗[K] AddMonoidAlgebra K Y →ₗ[K] U :=
  LinearMap.mul' K U ∘ₗ
    TensorProduct.map (positiveHalf D q).toLinearMap (torusAlgHom D q).toLinearMap

/-- The multiplication map `f ⊗ K[Y] → U`, `x ⊗ a ↦ x(F) a(K)`, onto the negative Borel
subalgebra. -/
def negativeBorelMap : H ⊗[K] AddMonoidAlgebra K Y →ₗ[K] U :=
  LinearMap.mul' K U ∘ₗ
    TensorProduct.map (negativeHalf D q).toLinearMap (torusAlgHom D q).toLinearMap

@[simp]
theorem positiveBorelMap_tmul (z : H) (a : AddMonoidAlgebra K Y) :
    positiveBorelMap D q (z ⊗ₜ a) = positiveHalf D q z * torusAlgHom D q a := by
  simp [positiveBorelMap]

@[simp]
theorem negativeBorelMap_tmul (x : H) (a : AddMonoidAlgebra K Y) :
    negativeBorelMap D q (x ⊗ₜ a) = negativeHalf D q x * torusAlgHom D q a := by
  simp [negativeBorelMap]

/-! ### The ranges -/

/-- Right multiplication by `K_y` preserves the range of a map `x ⊗ a ↦ φ(x) a(K)`. -/
private theorem mul_k_mem_range (φ : H →ₐ[K] U) (v : H ⊗[K] AddMonoidAlgebra K Y) (y : Y) :
    (LinearMap.mul' K U ∘ₗ TensorProduct.map φ.toLinearMap (torusAlgHom D q).toLinearMap) v *
        k D q y ∈
      LinearMap.range (LinearMap.mul' K U ∘ₗ
        TensorProduct.map φ.toLinearMap (torusAlgHom D q).toLinearMap) := by
  induction v using TensorProduct.inductionOn with
  | tmul x a =>
    refine ⟨x ⊗ₜ (a * AddMonoidAlgebra.single y 1), ?_⟩
    simp [mul_assoc]
  | add v w hv hw => rw [map_add, add_mul]; exact add_mem hv hw

/-- Right multiplication by `Eᵢ` preserves the range of `positiveBorelMap`. -/
private theorem positiveBorelMap_mul_e_mem_range (v : H ⊗[K] AddMonoidAlgebra K Y) (i : ι) :
    positiveBorelMap D q v * e D q i ∈ LinearMap.range (positiveBorelMap D q) := by
  induction v using TensorProduct.inductionOn with
  | tmul z a =>
    induction a using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => rw [TensorProduct.tmul_add, map_add, add_mul]; exact add_mem ha hb
    | single w c =>
      -- `Eᵢ` moves to the left of `K_w` at the cost of the scalar `q^⟨αᵢ, w⟩`.
      refine ⟨(z * θ i) ⊗ₜ AddMonoidAlgebra.single w (q ^ D.pairing (D.root i) w * c), ?_⟩
      simp only [positiveBorelMap_tmul, torusAlgHom_single, map_mul, positiveHalf_generator,
        mul_smul, smul_mul_assoc, mul_smul_comm, mul_assoc, k_mul_e]
      rw [smul_comm]
  | add v w hv hw => rw [map_add, add_mul]; exact add_mem hv hw

/-- **The range of `z ⊗ a ↦ z(E) a(K)` is the positive Borel subalgebra**, for every `q`. -/
theorem range_positiveBorelMap :
    LinearMap.range (positiveBorelMap D q) = Subalgebra.toSubmodule (positiveBorel D q) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨v, rfl⟩
    induction v using TensorProduct.inductionOn with
    | tmul z a =>
      rw [positiveBorelMap_tmul]
      exact (Subalgebra.mem_toSubmodule _).2 <|
        mul_mem (positiveHalf_mem_positiveBorel D q z) (torusAlgHom_mem_positiveBorel D q a)
    | add v w hv hw => rw [map_add]; exact add_mem hv hw
  · rw [positiveBorel_def, Algebra.adjoin_toSubmodule_le]
    intro u hu
    induction hu using Submonoid.closure_induction_right with
    | one => exact ⟨1 ⊗ₜ 1, by simp⟩
    | mul_right x _ g hg hx =>
      obtain ⟨v, rfl⟩ := hx
      rcases hg with ⟨i, rfl⟩ | ⟨y, rfl⟩
      · exact positiveBorelMap_mul_e_mem_range D q v i
      · exact mul_k_mem_range D q (positiveHalf D q) v y

/-- The negative multiplication map is the positive one transported by the Chevalley involution,
after inverting the torus: `x(F) a(K) = ω(x(E) a(K⁻¹))`. -/
private theorem negativeBorelMap_eq :
    negativeBorelMap D q =
      (chevalleyInvolution D q).toLinearMap ∘ₗ positiveBorelMap D q ∘ₗ
        TensorProduct.map LinearMap.id
          (AddMonoidAlgebra.mapDomainLinearEquiv K K (Equiv.neg Y)).toLinearMap := by
  refine TensorProduct.ext' fun x a => ?_
  induction a using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [TensorProduct.tmul_add, map_add, ha, hb, map_add]
  | single w c => simp [AddMonoidAlgebra.mapDomainLinearEquiv_single]

private theorem map_neg_surjective :
    Function.Surjective (TensorProduct.map (LinearMap.id : H →ₗ[K] H)
      (AddMonoidAlgebra.mapDomainLinearEquiv K K (Equiv.neg Y)).toLinearMap) :=
  TensorProduct.map_surjective Function.surjective_id
    (AddMonoidAlgebra.mapDomainLinearEquiv K K (Equiv.neg Y)).surjective

/-- **The range of `x ⊗ a ↦ x(F) a(K)` is the negative Borel subalgebra**, for every `q`: the
image of the positive one under the Chevalley involution. -/
theorem range_negativeBorelMap :
    LinearMap.range (negativeBorelMap D q) = Subalgebra.toSubmodule (negativeBorel D q) := by
  rw [negativeBorelMap_eq, LinearMap.range_comp, LinearMap.range_comp,
    LinearMap.range_eq_top.mpr (map_neg_surjective D q), Submodule.map_top, range_positiveBorelMap,
    ← map_chevalleyInvolution_positiveBorel, Subalgebra.map_toSubmodule]
  rw [AlgEquiv.toAlgHom_toLinearMap]

/-- Every image of `positiveBorelMap` lies in the positive Borel subalgebra. -/
@[simp]
theorem positiveBorelMap_mem_positiveBorel (v : H ⊗[K] AddMonoidAlgebra K Y) :
    positiveBorelMap D q v ∈ positiveBorel D q :=
  (Subalgebra.mem_toSubmodule _).1 <| range_positiveBorelMap D q ▸ LinearMap.mem_range_self _ v

/-- Every image of `negativeBorelMap` lies in the negative Borel subalgebra. -/
@[simp]
theorem negativeBorelMap_mem_negativeBorel (v : H ⊗[K] AddMonoidAlgebra K Y) :
    negativeBorelMap D q v ∈ negativeBorel D q :=
  (Subalgebra.mem_toSubmodule _).1 <| range_negativeBorelMap D q ▸ LinearMap.mem_range_self _ v

/-! ### Injectivity -/

/-- The inclusion `f ⊗ K[Y] → f ⊗ (K[Y] ⊗ f)`, `x ⊗ a ↦ x ⊗ (a ⊗ 1)`. -/
private def inclTensorOne :
    H ⊗[K] AddMonoidAlgebra K Y →ₗ[K] H ⊗[K] (AddMonoidAlgebra K Y ⊗[K] H) :=
  (TensorProduct.assoc K H (AddMonoidAlgebra K Y) H).toLinearMap ∘ₗ
    (Algebra.TensorProduct.includeLeft : H ⊗[K] AddMonoidAlgebra K Y →ₐ[K] _ ⊗[K] H).toLinearMap

private theorem inclTensorOne_tmul (x : H) (a : AddMonoidAlgebra K Y) :
    inclTensorOne D q (x ⊗ₜ a) = x ⊗ₜ (a ⊗ₜ 1) := by
  simp [inclTensorOne]

private theorem inclTensorOne_injective : Function.Injective (inclTensorOne D q) := by
  rw [inclTensorOne, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, AlgHom.coe_toLinearMap]
  exact (TensorProduct.assoc K H _ H).injective.comp
    (Algebra.TensorProduct.includeLeft_injective (S := K) (algebraMap K H).injective)

variable {D q}

/-- For `q ≠ 0`, `z ⊗ a ↦ z(E) a(K)` is injective: it is the opposite triangular decomposition
restricted to `f ⊗ K[Y] ⊗ 1`. -/
theorem positiveBorelMap_injective (hq : q ≠ 0) : Function.Injective (positiveBorelMap D q) := by
  have h : positiveBorelMap D q = oppositeTriangularMap D q ∘ₗ inclTensorOne D q :=
    TensorProduct.ext' fun z a => by simp [inclTensorOne_tmul]
  rw [h, LinearMap.coe_comp]
  exact (oppositeTriangularMap_bijective hq).injective.comp (inclTensorOne_injective D q)

/-- For `q ≠ 0`, `x ⊗ a ↦ x(F) a(K)` is injective: it is the positive map transported by the
Chevalley involution. -/
theorem negativeBorelMap_injective (hq : q ≠ 0) : Function.Injective (negativeBorelMap D q) := by
  rw [negativeBorelMap_eq, LinearMap.coe_comp, LinearMap.coe_comp]
  exact (chevalleyInvolution D q).injective.comp ((positiveBorelMap_injective hq).comp
    (TensorProduct.map_bijective Function.bijective_id
      (AddMonoidAlgebra.mapDomainLinearEquiv K K (Equiv.neg Y)).bijective).injective)

/-! ### The factorizations -/

/-- **The positive Borel factorization** `f ⊗ K[Y] ≃ B₊`, `z ⊗ a ↦ z(E) a(K)`, for `q ≠ 0`. -/
def positiveBorelEquiv (hq : q ≠ 0) :
    H ⊗[K] AddMonoidAlgebra K Y ≃ₗ[K] positiveBorel D q :=
  (LinearEquiv.ofInjective _ (positiveBorelMap_injective hq)).trans
    (LinearEquiv.ofEq _ _ (range_positiveBorelMap D q))

/-- **The negative Borel factorization** `f ⊗ K[Y] ≃ B₋`, `x ⊗ a ↦ x(F) a(K)`, for `q ≠ 0`. -/
def negativeBorelEquiv (hq : q ≠ 0) :
    H ⊗[K] AddMonoidAlgebra K Y ≃ₗ[K] negativeBorel D q :=
  (LinearEquiv.ofInjective _ (negativeBorelMap_injective hq)).trans
    (LinearEquiv.ofEq _ _ (range_negativeBorelMap D q))

@[simp]
theorem coe_positiveBorelEquiv_apply (hq : q ≠ 0) (v : H ⊗[K] AddMonoidAlgebra K Y) :
    (positiveBorelEquiv hq v : U) = positiveBorelMap D q v := by
  rw [positiveBorelEquiv, LinearEquiv.trans_apply, LinearEquiv.coe_ofEq_apply,
    LinearEquiv.ofInjective_apply]

@[simp]
theorem coe_negativeBorelEquiv_apply (hq : q ≠ 0) (v : H ⊗[K] AddMonoidAlgebra K Y) :
    (negativeBorelEquiv hq v : U) = negativeBorelMap D q v := by
  rw [negativeBorelEquiv, LinearEquiv.trans_apply, LinearEquiv.coe_ofEq_apply,
    LinearEquiv.ofInjective_apply]

/-- Every element of `B₊` is reconstructed from its coordinates. -/
@[simp]
theorem positiveBorelMap_positiveBorelEquiv_symm (hq : q ≠ 0) (u : positiveBorel D q) :
    positiveBorelMap D q ((positiveBorelEquiv hq).symm u) = u := by
  rw [← coe_positiveBorelEquiv_apply hq, LinearEquiv.apply_symm_apply]

/-- Every element of `B₋` is reconstructed from its coordinates. -/
@[simp]
theorem negativeBorelMap_negativeBorelEquiv_symm (hq : q ≠ 0) (u : negativeBorel D q) :
    negativeBorelMap D q ((negativeBorelEquiv hq).symm u) = u := by
  rw [← coe_negativeBorelEquiv_apply hq, LinearEquiv.apply_symm_apply]

/-- The coordinates of `positiveBorelMap v ∈ B₊` are `v`. -/
@[simp]
theorem positiveBorelEquiv_symm_positiveBorelMap (hq : q ≠ 0) (v : H ⊗[K] AddMonoidAlgebra K Y)
    (h : positiveBorelMap D q v ∈ positiveBorel D q) :
    (positiveBorelEquiv hq).symm ⟨_, h⟩ = v := by
  rw [LinearEquiv.symm_apply_eq]
  ext
  rw [coe_positiveBorelEquiv_apply]

/-- The coordinates of `negativeBorelMap v ∈ B₋` are `v`. -/
@[simp]
theorem negativeBorelEquiv_symm_negativeBorelMap (hq : q ≠ 0) (v : H ⊗[K] AddMonoidAlgebra K Y)
    (h : negativeBorelMap D q v ∈ negativeBorel D q) :
    (negativeBorelEquiv hq).symm ⟨_, h⟩ = v := by
  rw [LinearEquiv.symm_apply_eq]
  ext
  rw [coe_negativeBorelEquiv_apply]

/-- The coordinates of `z(E) a(K) ∈ B₊` are `z ⊗ a`. -/
@[simp]
theorem positiveBorelEquiv_symm_mul (hq : q ≠ 0) (z : H) (a : AddMonoidAlgebra K Y)
    (h : positiveHalf D q z * torusAlgHom D q a ∈ positiveBorel D q) :
    (positiveBorelEquiv hq).symm ⟨_, h⟩ = z ⊗ₜ a := by
  rw [LinearEquiv.symm_apply_eq]
  ext
  rw [coe_positiveBorelEquiv_apply, positiveBorelMap_tmul]

/-- The coordinates of `x(F) a(K) ∈ B₋` are `x ⊗ a`. -/
@[simp]
theorem negativeBorelEquiv_symm_mul (hq : q ≠ 0) (x : H) (a : AddMonoidAlgebra K Y)
    (h : negativeHalf D q x * torusAlgHom D q a ∈ negativeBorel D q) :
    (negativeBorelEquiv hq).symm ⟨_, h⟩ = x ⊗ₜ a := by
  rw [LinearEquiv.symm_apply_eq]
  ext
  rw [coe_negativeBorelEquiv_apply, negativeBorelMap_tmul]

/-- The coordinates of `Eᵢ ∈ B₊` are `θᵢ ⊗ 1`. -/
@[simp]
theorem positiveBorelEquiv_symm_e (hq : q ≠ 0) (i : ι) :
    (positiveBorelEquiv hq).symm ⟨e D q i, e_mem_positiveBorel D q i⟩ = θ i ⊗ₜ 1 := by
  rw [LinearEquiv.symm_apply_eq]
  ext
  rw [coe_positiveBorelEquiv_apply, positiveBorelMap_tmul, positiveHalf_generator, map_one,
    mul_one]

/-- The coordinates of `K_y ∈ B₊` are `1 ⊗ e_y`. -/
@[simp]
theorem positiveBorelEquiv_symm_k (hq : q ≠ 0) (y : Y) :
    (positiveBorelEquiv hq).symm ⟨k D q y, k_mem_positiveBorel D q y⟩ =
      1 ⊗ₜ AddMonoidAlgebra.single y 1 := by
  rw [LinearEquiv.symm_apply_eq]
  ext
  rw [coe_positiveBorelEquiv_apply, positiveBorelMap_tmul, map_one, torusAlgHom_single, one_smul,
    one_mul]

/-- The coordinates of `Fᵢ ∈ B₋` are `θᵢ ⊗ 1`. -/
@[simp]
theorem negativeBorelEquiv_symm_f (hq : q ≠ 0) (i : ι) :
    (negativeBorelEquiv hq).symm ⟨f D q i, f_mem_negativeBorel D q i⟩ = θ i ⊗ₜ 1 := by
  rw [LinearEquiv.symm_apply_eq]
  ext
  rw [coe_negativeBorelEquiv_apply, negativeBorelMap_tmul, negativeHalf_generator, map_one,
    mul_one]

/-- The coordinates of `K_y ∈ B₋` are `1 ⊗ e_y`. -/
@[simp]
theorem negativeBorelEquiv_symm_k (hq : q ≠ 0) (y : Y) :
    (negativeBorelEquiv hq).symm ⟨k D q y, k_mem_negativeBorel D q y⟩ =
      1 ⊗ₜ AddMonoidAlgebra.single y 1 := by
  rw [LinearEquiv.symm_apply_eq]
  ext
  rw [coe_negativeBorelEquiv_apply, negativeBorelMap_tmul, map_one, torusAlgHom_single, one_smul,
    one_mul]

/-- The coordinates of `1 ∈ B₊` are `1 ⊗ 1`. -/
@[simp]
theorem positiveBorelEquiv_symm_one (hq : q ≠ 0) :
    (positiveBorelEquiv hq).symm 1 = (1 : H) ⊗ₜ (1 : AddMonoidAlgebra K Y) := by
  rw [LinearEquiv.symm_apply_eq]
  ext
  simp

/-- The coordinates of `1 ∈ B₋` are `1 ⊗ 1`. -/
@[simp]
theorem negativeBorelEquiv_symm_one (hq : q ≠ 0) :
    (negativeBorelEquiv hq).symm 1 = (1 : H) ⊗ₜ (1 : AddMonoidAlgebra K Y) := by
  rw [LinearEquiv.symm_apply_eq]
  ext
  simp

/-! ### Products in coordinates -/

/-- Products in `B₊` in coordinates:
`E(z) K_w · E(z') K_w' = q^⟨|z'|, w⟩ E(z z') K_(w + w')` for `z'` of degree `ν`. -/
theorem positiveBorelMap_mul_positiveBorelMap {ν : ι →₀ ℕ} (z : H) {z' : H}
    (hz' : z' ∈ halfGradedPiece (cartanBraiding D q) (cartanBraiding_symm D q) ν) (w w' : Y) :
    positiveBorelMap D q (z ⊗ₜ AddMonoidAlgebra.single w 1) *
        positiveBorelMap D q (z' ⊗ₜ AddMonoidAlgebra.single w' 1) =
      q ^ D.pairing (D.degreeWeight ν) w •
        positiveBorelMap D q ((z * z') ⊗ₜ AddMonoidAlgebra.single (w + w') 1) := by
  have h := k_mul_of_mem_gradedPiece w (positiveHalf_mem_gradedPiece hz')
  rw [D.linearCombination_root_mapRange_natCast] at h
  have h' (u : U) : k D q w * (positiveHalf D q z' * u) =
      q ^ D.pairing (D.degreeWeight ν) w • (positiveHalf D q z' * (k D q w * u)) := by
    rw [← mul_assoc, h, smul_mul_assoc, mul_assoc]
  simp [mul_assoc, h']

/-- Products in `B₋` in coordinates:
`F(z) K_w · F(z') K_w' = q^(-⟨|z'|, w⟩) F(z z') K_(w + w')` for `z'` of degree `ν`. -/
theorem negativeBorelMap_mul_negativeBorelMap {ν : ι →₀ ℕ} (z : H) {z' : H}
    (hz' : z' ∈ halfGradedPiece (cartanBraiding D q) (cartanBraiding_symm D q) ν) (w w' : Y) :
    negativeBorelMap D q (z ⊗ₜ AddMonoidAlgebra.single w 1) *
        negativeBorelMap D q (z' ⊗ₜ AddMonoidAlgebra.single w' 1) =
      q ^ (-D.pairing (D.degreeWeight ν) w) •
        negativeBorelMap D q ((z * z') ⊗ₜ AddMonoidAlgebra.single (w + w') 1) := by
  have h := k_mul_of_mem_gradedPiece w (negativeHalf_mem_gradedPiece hz')
  rw [map_neg, map_neg, LinearMap.neg_apply, D.linearCombination_root_mapRange_natCast] at h
  have h' (u : U) : k D q w * (negativeHalf D q z' * u) =
      q ^ (-D.pairing (D.degreeWeight ν) w) • (negativeHalf D q z' * (k D q w * u)) := by
    rw [← mul_assoc, h, smul_mul_assoc, mul_assoc]
  simp [mul_assoc, h']

/-- `positiveBorelMap_mul_positiveBorelMap` in `B₊`. -/
theorem positiveBorelEquiv_mul_positiveBorelEquiv (hq : q ≠ 0) {ν : ι →₀ ℕ} (z : H) {z' : H}
    (hz' : z' ∈ halfGradedPiece (cartanBraiding D q) (cartanBraiding_symm D q) ν) (w w' : Y) :
    positiveBorelEquiv hq (z ⊗ₜ AddMonoidAlgebra.single w 1) *
        positiveBorelEquiv hq (z' ⊗ₜ AddMonoidAlgebra.single w' 1) =
      q ^ D.pairing (D.degreeWeight ν) w •
        positiveBorelEquiv hq ((z * z') ⊗ₜ AddMonoidAlgebra.single (w + w') 1) :=
  Subtype.ext <| by
    simpa only [Subalgebra.coe_mul, SetLike.val_smul, coe_positiveBorelEquiv_apply] using
      positiveBorelMap_mul_positiveBorelMap z hz' w w'

/-- `negativeBorelMap_mul_negativeBorelMap` in `B₋`. -/
theorem negativeBorelEquiv_mul_negativeBorelEquiv (hq : q ≠ 0) {ν : ι →₀ ℕ} (z : H) {z' : H}
    (hz' : z' ∈ halfGradedPiece (cartanBraiding D q) (cartanBraiding_symm D q) ν) (w w' : Y) :
    negativeBorelEquiv hq (z ⊗ₜ AddMonoidAlgebra.single w 1) *
        negativeBorelEquiv hq (z' ⊗ₜ AddMonoidAlgebra.single w' 1) =
      q ^ (-D.pairing (D.degreeWeight ν) w) •
        negativeBorelEquiv hq ((z * z') ⊗ₜ AddMonoidAlgebra.single (w + w') 1) :=
  Subtype.ext <| by
    simpa only [Subalgebra.coe_mul, SetLike.val_smul, coe_negativeBorelEquiv_apply] using
      negativeBorelMap_mul_negativeBorelMap z hz' w w'

end TauCeti.QuantizedEnvelopingAlgebra
