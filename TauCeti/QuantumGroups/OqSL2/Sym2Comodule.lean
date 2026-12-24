/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.OqSL2.FundamentalComodule
public import TauCeti.Algebra.Coalgebra.Comodule.Trivial
public import TauCeti.Algebra.Coalgebra.Subcomodule.Induced
public import TauCeti.Algebra.Coalgebra.Subcomodule.Comap
public import TauCeti.QuantumGroups.UqSl2.LadderModule.Basic

/-!
# The positive ladder module `L₂⁺` as a finite `O_q(SL₂)`-comodule

For `q - q⁻¹ ≠ 0` and a unit `β`, the `q`-antisymmetric functional
`e_i ⊗ e_j ↦ J_ij`, `J = [[0, 1], [-q, 0]]`, on `ℂ² ⊗ ℂ²` is a comodule map from the tensor
square of the fundamental comodule of `O_q(SL₂)` to the trivial comodule
(`TauCeti.OqSL2.cupHom`): the identity `∑_{k,l} J_kl u_ki u_lj = J_ij` is exactly the set of
defining relations of `O_q(SL₂)` (`TauCeti.OqSL2.sum_cupMatrix_mul`). Its kernel
`TauCeti.UqSl2.sym2Subcomodule q` is therefore a three-dimensional subcomodule.

Contracting with the Hopf pairing `TauCeti.UqSl2.hopfPairing hq β`, the `U_q(sl₂)`-module of this
subcomodule is the positive ladder module `L₂⁺`: the linear isomorphism
`TauCeti.UqSl2.sym2Equiv β`, sending `v₀ ↦ e₀ ⊗ e₀`, `v₁ ↦ β⁻¹ (q⁻¹ e₁ ⊗ e₀ + e₀ ⊗ e₁)` and
`v₂ ↦ β⁻² e₁ ⊗ e₁`, intertwines the ladder action with the paired action
(`TauCeti.UqSl2.sym2Equiv_smul`). This is the base case of the realization of all positive
ladder modules in `TauCeti.QuantumGroups.OqSL2.LadderComodule`.

Only `q - q⁻¹ ≠ 0` is used (no genericity and no unitary or C*-structure).

This is a step of QuantumGroups §8.6 (finite coefficients of the positive ladder modules).
-/

public section

open TensorProduct TauCeti

namespace TauCeti.OqSL2

variable (q : ℂ) [Fact (q ≠ 0)]

/-- The matrix of the `q`-antisymmetric pairing on `ℂ²`. -/
@[expose] def cupMatrix : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -q, 0]

/-- The `q`-antisymmetric functional `e_i ⊗ e_j ↦ J_ij` on `ℂ² ⊗ ℂ²`. -/
noncomputable def cupFunctional : (Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ) →ₗ[ℂ] ℂ :=
  TensorProduct.lift (LinearMap.mk₂ ℂ (fun v w => v 0 * w 1 - q * (v 1 * w 0))
    (fun _ _ _ => by simp only [Pi.add_apply]; ring)
    (fun _ _ _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (fun _ _ _ => by simp only [Pi.add_apply]; ring)
    (fun _ _ _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring))

omit [Fact (q ≠ 0)] in
theorem cupFunctional_single (i j : Fin 2) :
    cupFunctional q (Pi.single i 1 ⊗ₜ Pi.single j 1) = cupMatrix q i j := by
  fin_cases i <;> fin_cases j <;> simp [cupFunctional, cupMatrix]

omit [Fact (q ≠ 0)] in
/-- The sum `∑_{k,l} J_kl u_ki u_lj` written out: `u_0i u_1j - q u_1i u_0j`. -/
theorem sum_cupMatrix_mul_eq (i j : Fin 2) :
    ∑ k : Fin 2, ∑ l : Fin 2,
        cupMatrix q k l • (fundamentalMatrix q k i * fundamentalMatrix q l j) =
      fundamentalMatrix q 0 i * fundamentalMatrix q 1 j -
        q • (fundamentalMatrix q 1 i * fundamentalMatrix q 0 j) := by
  simp only [Fin.sum_univ_two, cupMatrix, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.empty_val', zero_smul, one_smul, neg_smul,
    zero_add, add_zero, sub_eq_add_neg]

/-- The defining relations of `O_q(SL₂)` in the form `∑_{k,l} J_kl u_ki u_lj = J_ij`. -/
theorem sum_cupMatrix_mul (i j : Fin 2) :
    ∑ k : Fin 2, ∑ l : Fin 2,
        cupMatrix q k l • (fundamentalMatrix q k i * fundamentalMatrix q l j) =
      algebraMap ℂ (OqSL2 q) (cupMatrix q i j) := by
  have hq : q ≠ 0 := Fact.out
  rw [sum_cupMatrix_mul_eq, Algebra.algebraMap_eq_smul_one]
  revert i j
  simp only [Fin.forall_fin_two, fundamentalMatrix_zero_zero, fundamentalMatrix_zero_one,
    fundamentalMatrix_one_zero, fundamentalMatrix_one_one]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · change a q * c q - q • (c q * a q) = (0 : ℂ) • 1
    rw [a_mul_c, sub_self, zero_smul]
  · change a q * d q - q • (c q * b q) = (1 : ℂ) • 1
    rw [← b_mul_c, a_mul_d_sub_b_mul_c, one_smul]
  · change b q * c q - q • (d q * a q) = (-q) • 1
    rw [d_mul_a, smul_add, smul_smul, mul_inv_cancel₀ hq, one_smul, neg_smul]
    abel
  · change b q * d q - q • (d q * b q) = (0 : ℂ) • 1
    rw [b_mul_d, sub_self, zero_smul]

attribute [local instance] Comodule.tensor Comodule.trivial

/-- **The `q`-antisymmetric functional is a comodule map to the trivial comodule.** This is the
content of the defining relations of `O_q(SL₂)`. -/
noncomputable def cupHom :
    letI := fundamentalComodule q
    Comodule.Hom ℂ (OqSL2 q) ((Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ)) ℂ :=
  letI := fundamentalComodule q
  { toLinearMap := cupFunctional q
    map_coact := by
      refine TensorProduct.ext (Module.Basis.ext (Pi.basisFun ℂ (Fin 2)) fun i =>
        Module.Basis.ext (Pi.basisFun ℂ (Fin 2)) fun j => ?_)
      change TensorProduct.map (cupFunctional q) LinearMap.id
          (Comodule.coact (R := ℂ) (C := OqSL2 q)
            ((Pi.basisFun ℂ (Fin 2) i) ⊗ₜ[ℂ] (Pi.basisFun ℂ (Fin 2) j))) =
        Comodule.coact (R := ℂ) (C := OqSL2 q)
          (cupFunctional q ((Pi.basisFun ℂ (Fin 2) i) ⊗ₜ[ℂ] (Pi.basisFun ℂ (Fin 2) j)))
      simp only [Pi.basisFun_apply, Comodule.tensor_coact, Comodule.tensorCoact_tmul,
        fundamentalComodule_coact_single q, Comodule.trivial_coact_apply, cupFunctional_single,
        TensorProduct.sum_tmul, TensorProduct.tmul_sum, map_sum,
        Comodule.tensorCombine_tmul_tmul, TensorProduct.map_tmul, LinearMap.id_apply]
      apply (TensorProduct.lid ℂ (OqSL2 q)).injective
      simp only [map_sum, TensorProduct.lid_tmul]
      rw [Finset.sum_comm, sum_cupMatrix_mul, Algebra.algebraMap_eq_smul_one] }

/-- `cupHom` is the `q`-antisymmetric functional. -/
@[simp]
theorem cupHom_apply (x : (Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ)) :
    letI := fundamentalComodule q
    cupHom q x = cupFunctional q x := by
  rfl

end TauCeti.OqSL2

namespace TauCeti.UqSl2

open OqSL2

attribute [local instance] Comodule.tensor Comodule.trivial

variable {q : ℂ} (hq : q - q⁻¹ ≠ 0) (β : ℂˣ) [Fact (q ≠ 0)]

local notation "e₀" => (Pi.single 0 1 : Fin 2 → ℂ)
local notation "e₁" => (Pi.single 1 1 : Fin 2 → ℂ)

section Tensor

variable {M N : Type*} [AddCommGroup M] [Module ℂ M] [Comodule ℂ (OqSL2 q) M]
  [AddCommGroup N] [Module ℂ N] [Comodule ℂ (OqSL2 q) N]

/-- The paired action of `E` on a tensor product of comodules: `Δ E = E ⊗ 1 + K ⊗ E`. -/
theorem pairedAction_e_tmul (x : M) (y : N) :
    pairedAction hq β (e q) (x ⊗ₜ[ℂ] y) =
      pairedAction hq β (e q) x ⊗ₜ[ℂ] y +
        pairedAction hq β (k q) x ⊗ₜ[ℂ] pairedAction hq β (e q) y := by
  rw [pairedAction_tensor]
  simp [Module.endTensorEndAlgHom_apply]

/-- The paired action of `F` on a tensor product of comodules: `Δ F = F ⊗ K⁻¹ + 1 ⊗ F`. -/
theorem pairedAction_f_tmul (x : M) (y : N) :
    pairedAction hq β (f q) (x ⊗ₜ[ℂ] y) =
      pairedAction hq β (f q) x ⊗ₜ[ℂ] pairedAction hq β (kInv q) y +
        x ⊗ₜ[ℂ] pairedAction hq β (f q) y := by
  rw [pairedAction_tensor]
  simp [Module.endTensorEndAlgHom_apply]

/-- The paired action of `K` on a tensor product of comodules. -/
theorem pairedAction_k_tmul (x : M) (y : N) :
    pairedAction hq β (k q) (x ⊗ₜ[ℂ] y) =
      pairedAction hq β (k q) x ⊗ₜ[ℂ] pairedAction hq β (k q) y := by
  rw [pairedAction_tensor]
  simp [Module.endTensorEndAlgHom_apply]

/-- The paired action of `K⁻¹` on a tensor product of comodules. -/
theorem pairedAction_kInv_tmul (x : M) (y : N) :
    pairedAction hq β (kInv q) (x ⊗ₜ[ℂ] y) =
      pairedAction hq β (kInv q) x ⊗ₜ[ℂ] pairedAction hq β (kInv q) y := by
  rw [pairedAction_tensor]
  simp [Module.endTensorEndAlgHom_apply]

end Tensor

section Vectors

omit [Fact (q ≠ 0)]


theorem rep_e_e₀ : (fundamentalRep q hq β (e q)).mulVec e₀ = 0 := by
  rw [fundamentalRep_e]; ext i; fin_cases i <;> simp [Matrix.mulVec]
theorem rep_e_e₁ : (fundamentalRep q hq β (e q)).mulVec e₁ = (β : ℂ) • e₀ := by
  rw [fundamentalRep_e]; ext i; fin_cases i <;> simp [Matrix.mulVec]
theorem rep_f_e₀ : (fundamentalRep q hq β (f q)).mulVec e₀ = ((β⁻¹ : ℂˣ) : ℂ) • e₁ := by
  rw [fundamentalRep_f]; ext i; fin_cases i <;> simp [Matrix.mulVec]
theorem rep_f_e₁ : (fundamentalRep q hq β (f q)).mulVec e₁ = 0 := by
  rw [fundamentalRep_f]; ext i; fin_cases i <;> simp [Matrix.mulVec]
theorem rep_k_e₀ : (fundamentalRep q hq β (k q)).mulVec e₀ = q • e₀ := by
  rw [fundamentalRep_k]; ext i; fin_cases i <;> simp [Matrix.mulVec]
theorem rep_k_e₁ : (fundamentalRep q hq β (k q)).mulVec e₁ = q⁻¹ • e₁ := by
  rw [fundamentalRep_k]; ext i; fin_cases i <;> simp [Matrix.mulVec]
theorem rep_kInv_e₀ : (fundamentalRep q hq β (kInv q)).mulVec e₀ = q⁻¹ • e₀ := by
  rw [fundamentalRep_kInv]; ext i; fin_cases i <;> simp [Matrix.mulVec]
theorem rep_kInv_e₁ : (fundamentalRep q hq β (kInv q)).mulVec e₁ = q • e₁ := by
  rw [fundamentalRep_kInv]; ext i; fin_cases i <;> simp [Matrix.mulVec]

end Vectors


/-- The images of the ladder vectors of `L₂⁺` in `ℂ² ⊗ ℂ²`:
`v₀ ↦ e₀ ⊗ e₀`, `v₁ ↦ β⁻¹ (q⁻¹ e₁ ⊗ e₀ + e₀ ⊗ e₁)`, `v₂ ↦ β⁻² e₁ ⊗ e₁`. -/
noncomputable def sym2Vec (β : ℂˣ) : Fin 3 → (Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ) :=
  ![e₀ ⊗ₜ[ℂ] e₀, ((β⁻¹ : ℂˣ) : ℂ) • (q⁻¹ • (e₁ ⊗ₜ[ℂ] e₀) + e₀ ⊗ₜ[ℂ] e₁),
    ((β⁻¹ : ℂˣ) : ℂ) ^ 2 • (e₁ ⊗ₜ[ℂ] e₁)]

/-- The linear embedding `L₂⁺ → ℂ² ⊗ ℂ²` of the ladder vectors. -/
noncomputable def sym2Embed (β : ℂˣ) : LadderModule q 2 1 →ₗ[ℂ] (Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ) :=
  (LadderModule.basis q 2 1).constr ℂ (sym2Vec (q := q) β)

omit [Fact (q ≠ 0)] in
theorem sym2Embed_vec (j : Fin 3) : sym2Embed (q := q) β (LadderModule.vec q 2 1 j) =
    sym2Vec (q := q) β j := by
  rw [LadderModule.vec_coe, sym2Embed, Module.Basis.constr_basis]

omit [Fact (q ≠ 0)] in
theorem sym2Embed_vec₀ : sym2Embed (q := q) β (LadderModule.vec q 2 1 0) = e₀ ⊗ₜ[ℂ] e₀ := by
  simpa [sym2Vec] using sym2Embed_vec (q := q) β 0

omit [Fact (q ≠ 0)] in
theorem sym2Embed_vec₁ : sym2Embed (q := q) β (LadderModule.vec q 2 1 1) =
    ((β⁻¹ : ℂˣ) : ℂ) • (q⁻¹ • (e₁ ⊗ₜ[ℂ] e₀) + e₀ ⊗ₜ[ℂ] e₁) := by
  simpa [sym2Vec] using sym2Embed_vec (q := q) β 1

omit [Fact (q ≠ 0)] in
theorem sym2Embed_vec₂ : sym2Embed (q := q) β (LadderModule.vec q 2 1 2) =
    ((β⁻¹ : ℂˣ) : ℂ) ^ 2 • (e₁ ⊗ₜ[ℂ] e₁) := by
  simpa [sym2Vec] using sym2Embed_vec (q := q) β 2

theorem sym2Embed_smul_of_vec (x : UqSl2 q)
    (h : ∀ i : Fin 3, sym2Embed (q := q) β (x • LadderModule.vec q 2 1 i) =
      (letI := fundamentalComodule q; pairedAction hq β x) (sym2Embed (q := q) β
        (LadderModule.vec q 2 1 i)))
    (v : LadderModule q 2 1) :
    sym2Embed (q := q) β (x • v) =
      (letI := fundamentalComodule q; pairedAction hq β x) (sym2Embed (q := q) β v) := by
  let := fundamentalComodule q
  have hext : sym2Embed (q := q) β ∘ₗ Algebra.lsmul ℂ ℂ _ x =
      pairedAction hq β x ∘ₗ sym2Embed (q := q) β :=
    (LadderModule.basis q 2 1).ext fun i => by
      simpa [← LadderModule.vec_coe] using h i
  simpa using LinearMap.congr_fun hext v

/-- Normalize a paired-action computation on `ℂ² ⊗ ℂ²` to a linear combination of basis tensors. -/
local macro "sym2_simp" : tactic => `(tactic| (
  simp only [map_smul, map_add, map_zero, smul_zero, pairedAction_e_tmul, pairedAction_f_tmul,
    pairedAction_k_tmul, pairedAction_kInv_tmul, pairedAction_fundamentalComodule,
    Matrix.mulVecLin_apply, Matrix.mulVec_smul, rep_e_e₀, rep_e_e₁,
    rep_f_e₀, rep_f_e₁, rep_k_e₀, rep_k_e₁, rep_kInv_e₀, rep_kInv_e₁, TensorProduct.zero_tmul,
    TensorProduct.tmul_zero, add_zero, zero_add, ← TensorProduct.smul_tmul',
    TensorProduct.tmul_smul, smul_add, smul_smul, Units.val_one, Int.cast_one, one_mul,
    sym2Embed_vec₀, sym2Embed_vec₁, sym2Embed_vec₂, Units.val_inv_eq_inv_val]))

/-- Close a scalar identity between linear combinations of basis tensors. -/
local macro "sym2_finish" : tactic => `(tactic|
  first
  | (match_scalars <;> ring1)
  | (match_scalars <;> field_simp <;> ring1)
  | (match_scalars <;> field_simp))

theorem sym2Embed_e (v : LadderModule q 2 1) :
    sym2Embed (q := q) β (e q • v) =
      (letI := fundamentalComodule q; pairedAction hq β (e q)) (sym2Embed (q := q) β v) := by
  refine sym2Embed_smul_of_vec hq β _ (fun i => ?_) v
  let := fundamentalComodule q
  have hβ0 : (β : ℂ) ≠ 0 := β.ne_zero
  have hq0 : (q : ℂ) ≠ 0 := Fact.out
  fin_cases i
  · change sym2Embed β (e q • LadderModule.vec q 2 1 0) =
      pairedAction hq β (e q) (sym2Embed β (LadderModule.vec q 2 1 0))
    rw [LadderModule.e_smul_vec, LadderModule.vec_eq_zero_of_neg (by norm_num)]
    sym2_simp
  · change sym2Embed β (e q • LadderModule.vec q 2 1 1) =
      pairedAction hq β (e q) (sym2Embed β (LadderModule.vec q 2 1 1))
    rw [LadderModule.e_smul_vec, show (1 : ℤ) - 1 = 0 by norm_num,
      show ((2 : ℕ) : ℤ) - 1 + 1 = 2 by norm_num, quantumInteger_two hq]
    sym2_simp
    sym2_finish
  · change sym2Embed β (e q • LadderModule.vec q 2 1 2) =
      pairedAction hq β (e q) (sym2Embed β (LadderModule.vec q 2 1 2))
    rw [LadderModule.e_smul_vec, show (2 : ℤ) - 1 = 1 by norm_num,
      show ((2 : ℕ) : ℤ) - 2 + 1 = 1 by norm_num, quantumInteger_one hq]
    sym2_simp
    sym2_finish

theorem sym2Embed_f (v : LadderModule q 2 1) :
    sym2Embed (q := q) β (f q • v) =
      (letI := fundamentalComodule q; pairedAction hq β (f q)) (sym2Embed (q := q) β v) := by
  refine sym2Embed_smul_of_vec hq β _ (fun i => ?_) v
  let := fundamentalComodule q
  fin_cases i
  · change sym2Embed β (f q • LadderModule.vec q 2 1 0) =
      pairedAction hq β (f q) (sym2Embed β (LadderModule.vec q 2 1 0))
    rw [LadderModule.f_smul_vec, show (0 : ℤ) + 1 = 1 by norm_num, quantumInteger_one hq]
    sym2_simp
    sym2_finish
  · change sym2Embed β (f q • LadderModule.vec q 2 1 1) =
      pairedAction hq β (f q) (sym2Embed β (LadderModule.vec q 2 1 1))
    rw [LadderModule.f_smul_vec, show (1 : ℤ) + 1 = 2 by norm_num, quantumInteger_two hq]
    sym2_simp
    sym2_finish
  · change sym2Embed β (f q • LadderModule.vec q 2 1 2) =
      pairedAction hq β (f q) (sym2Embed β (LadderModule.vec q 2 1 2))
    rw [LadderModule.f_smul_vec, LadderModule.vec_eq_zero_of_lt (by norm_num)]
    sym2_simp

theorem sym2Embed_k (v : LadderModule q 2 1) :
    sym2Embed (q := q) β (k q • v) =
      (letI := fundamentalComodule q; pairedAction hq β (k q)) (sym2Embed (q := q) β v) := by
  refine sym2Embed_smul_of_vec hq β _ (fun i => ?_) v
  let := fundamentalComodule q
  have hβ0 : (β : ℂ) ≠ 0 := β.ne_zero
  have hq0 : (q : ℂ) ≠ 0 := Fact.out
  fin_cases i
  · change sym2Embed β (k q • LadderModule.vec q 2 1 0) =
      pairedAction hq β (k q) (sym2Embed β (LadderModule.vec q 2 1 0))
    rw [LadderModule.k_smul_vec, show ((2 : ℕ) : ℤ) - 2 * 0 = 2 by norm_num, zpow_two]
    sym2_simp
  · change sym2Embed β (k q • LadderModule.vec q 2 1 1) =
      pairedAction hq β (k q) (sym2Embed β (LadderModule.vec q 2 1 1))
    rw [LadderModule.k_smul_vec, show ((2 : ℕ) : ℤ) - 2 * 1 = 0 by norm_num, zpow_zero]
    sym2_simp
    sym2_finish
  · change sym2Embed β (k q • LadderModule.vec q 2 1 2) =
      pairedAction hq β (k q) (sym2Embed β (LadderModule.vec q 2 1 2))
    rw [LadderModule.k_smul_vec, show ((2 : ℕ) : ℤ) - 2 * 2 = -2 by norm_num, zpow_neg, zpow_two]
    sym2_simp
    sym2_finish

theorem sym2Embed_kInv (v : LadderModule q 2 1) :
    sym2Embed (q := q) β (kInv q • v) =
      (letI := fundamentalComodule q; pairedAction hq β (kInv q)) (sym2Embed (q := q) β v) := by
  refine sym2Embed_smul_of_vec hq β _ (fun i => ?_) v
  let := fundamentalComodule q
  have hβ0 : (β : ℂ) ≠ 0 := β.ne_zero
  have hq0 : (q : ℂ) ≠ 0 := Fact.out
  fin_cases i
  · change sym2Embed β (kInv q • LadderModule.vec q 2 1 0) =
      pairedAction hq β (kInv q) (sym2Embed β (LadderModule.vec q 2 1 0))
    rw [LadderModule.kInv_smul_vec, show 2 * (0 : ℤ) - ((2 : ℕ) : ℤ) = -2 by norm_num, zpow_neg,
      zpow_two]
    sym2_simp
    sym2_finish
  · change sym2Embed β (kInv q • LadderModule.vec q 2 1 1) =
      pairedAction hq β (kInv q) (sym2Embed β (LadderModule.vec q 2 1 1))
    rw [LadderModule.kInv_smul_vec, show 2 * (1 : ℤ) - ((2 : ℕ) : ℤ) = 0 by norm_num, zpow_zero]
    sym2_simp
    sym2_finish
  · change sym2Embed β (kInv q • LadderModule.vec q 2 1 2) =
      pairedAction hq β (kInv q) (sym2Embed β (LadderModule.vec q 2 1 2))
    rw [LadderModule.kInv_smul_vec, show 2 * (2 : ℤ) - ((2 : ℕ) : ℤ) = 2 by norm_num, zpow_two]
    sym2_simp
    sym2_finish

/-- **The ladder vectors of `L₂⁺` intertwine the ladder action with the paired action** on
`ℂ² ⊗ ℂ²`. -/
theorem sym2Embed_smul (x : UqSl2 q) (v : LadderModule q 2 1) :
    sym2Embed (q := q) β (x • v) =
      (letI := fundamentalComodule q; pairedAction hq β x) (sym2Embed (q := q) β v) := by
  let := fundamentalComodule q
  induction x using UqSl2.induction generalizing v with
  | algebraMap c => simp [algebraMap_smul, AlgHom.commutes]
  | generator g =>
    cases g
    · exact sym2Embed_e hq β v
    · exact sym2Embed_f hq β v
    · exact sym2Embed_k hq β v
    · exact sym2Embed_kInv hq β v
  | mul a b ha hb => rw [mul_smul, ha, hb, map_mul, mul_apply_eq_comp]
  | add a b ha hb => rw [add_smul, map_add, ha, hb, map_add, LinearMap.add_apply]

/-- The tensor basis of `ℂ² ⊗ ℂ²`. -/
noncomputable abbrev tensorBasis : Module.Basis (Fin 2 × Fin 2) ℂ ((Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ)) :=
  (Pi.basisFun ℂ (Fin 2)).tensorProduct (Pi.basisFun ℂ (Fin 2))

theorem tensorBasis_repr_single (a b : Fin 2) (ij : Fin 2 × Fin 2) :
    tensorBasis.repr ((Pi.single a 1 : Fin 2 → ℂ) ⊗ₜ[ℂ] (Pi.single b 1 : Fin 2 → ℂ)) ij =
      if ij = (a, b) then 1 else 0 := by
  obtain ⟨i, j⟩ := ij
  rw [Module.Basis.tensorProduct_repr_tmul_apply]
  simp only [Pi.basisFun_repr, Pi.single_apply, Prod.mk.injEq, smul_eq_mul]
  by_cases hi : i = a <;> by_cases hj : j = b <;> simp [hi, hj]

/-- Coordinates `ℂ² ⊗ ℂ² → L₂⁺`, a left inverse of `sym2Embed`. -/
noncomputable def sym2Coord (β : ℂˣ) :
    (Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ) →ₗ[ℂ] LadderModule q 2 1 :=
  (tensorBasis.coord (0, 0)).smulRight (LadderModule.vec q 2 1 0) +
    (β : ℂ) • (tensorBasis.coord (0, 1)).smulRight (LadderModule.vec q 2 1 1) +
    (β : ℂ) ^ 2 • (tensorBasis.coord (1, 1)).smulRight (LadderModule.vec q 2 1 2)

omit [Fact (q ≠ 0)] in
theorem sym2Coord_sym2Embed (v : LadderModule q 2 1) :
    sym2Coord (q := q) β (sym2Embed (q := q) β v) = v := by
  have h : sym2Coord (q := q) β ∘ₗ sym2Embed (q := q) β = LinearMap.id :=
    (LadderModule.basis q 2 1).ext fun i => by
      rw [← LadderModule.vec_coe]
      fin_cases i
      · change sym2Coord β (sym2Embed β (LadderModule.vec q 2 1 0)) = LadderModule.vec q 2 1 0
        simp [sym2Coord, sym2Embed_vec₀]
      · change sym2Coord β (sym2Embed β (LadderModule.vec q 2 1 1)) = LadderModule.vec q 2 1 1
        simp [sym2Coord, sym2Embed_vec₁, smul_smul]
      · change sym2Coord β (sym2Embed β (LadderModule.vec q 2 1 2)) = LadderModule.vec q 2 1 2
        simp [sym2Coord, sym2Embed_vec₂, smul_smul]
  simpa using LinearMap.congr_fun h v

theorem cupFunctional_sym2Embed (v : LadderModule q 2 1) :
    cupFunctional q (sym2Embed (q := q) β v) = 0 := by
  have : (q : ℂ) ≠ 0 := Fact.out
  have h : cupFunctional q ∘ₗ sym2Embed (q := q) β = 0 :=
    (LadderModule.basis q 2 1).ext fun i => by
      rw [← LadderModule.vec_coe]
      fin_cases i
      · change cupFunctional q (sym2Embed β (LadderModule.vec q 2 1 0)) = 0
        simp [sym2Embed_vec₀, cupFunctional_single, cupMatrix]
      · change cupFunctional q (sym2Embed β (LadderModule.vec q 2 1 1)) = 0
        simp [sym2Embed_vec₁, cupFunctional_single, cupMatrix, this]
      · change cupFunctional q (sym2Embed β (LadderModule.vec q 2 1 2)) = 0
        simp [sym2Embed_vec₂, cupFunctional_single, cupMatrix]
  simpa using LinearMap.congr_fun h v

theorem tensorBasis_eq_sum (x : (Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ)) :
    x = tensorBasis.repr x (0, 0) • (e₀ ⊗ₜ[ℂ] e₀) + tensorBasis.repr x (0, 1) • (e₀ ⊗ₜ[ℂ] e₁) +
      tensorBasis.repr x (1, 0) • (e₁ ⊗ₜ[ℂ] e₀) + tensorBasis.repr x (1, 1) • (e₁ ⊗ₜ[ℂ] e₁) := by
  conv_lhs => rw [← tensorBasis.sum_repr x]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Module.Basis.tensorProduct_apply,
    Pi.basisFun_apply, add_assoc]

theorem sym2Embed_sym2Coord {x : (Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ)} (hx : cupFunctional q x = 0) :
    sym2Embed (q := q) β (sym2Coord (q := q) β x) = x := by
  have hq0 : (q : ℂ) ≠ 0 := Fact.out
  have hc : tensorBasis.repr x (0, 1) - q * tensorBasis.repr x (1, 0) = 0 := by
    rw [tensorBasis_eq_sum x] at hx
    simp [cupFunctional_single, cupMatrix] at hx
    linear_combination hx
  have h10 : tensorBasis.repr x (1, 0) = q⁻¹ * tensorBasis.repr x (0, 1) := by
    rw [eq_inv_mul_iff_mul_eq₀ hq0]
    linear_combination -hc
  conv_rhs => rw [tensorBasis_eq_sum x]
  simp only [sym2Coord, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smulRight_apply,
    Module.Basis.coord_apply, map_add, map_smul, sym2Embed_vec₀, sym2Embed_vec₁, sym2Embed_vec₂,
    smul_add, smul_smul, h10, Units.val_inv_eq_inv_val]
  match_scalars <;> field_simp

/-- The kernel of the `q`-antisymmetric comodule map: a three-dimensional subcomodule of the
tensor square of the fundamental comodule. -/
noncomputable abbrev sym2Subcomodule (q : ℂ) [Fact (q ≠ 0)] :
    letI := fundamentalComodule q
    Subcomodule ℂ (OqSL2 q) ((Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ)) :=
  letI := fundamentalComodule q
  Comodule.Hom.ker (cupHom q)

theorem mem_sym2Subcomodule {x : (Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ)} :
    x ∈ sym2Subcomodule q ↔ cupFunctional q x = 0 := by
  let := fundamentalComodule q
  exact Comodule.Hom.mem_ker (f := cupHom q)

/-- The linear isomorphism `L₂⁺ ≃ sym2Subcomodule q`. -/
noncomputable def sym2Equiv : LadderModule q 2 1 ≃ₗ[ℂ] sym2Subcomodule q where
  toFun v := ⟨sym2Embed (q := q) β v, mem_sym2Subcomodule.mpr (cupFunctional_sym2Embed β v)⟩
  invFun w := sym2Coord (q := q) β w
  map_add' v w := Subtype.ext (map_add _ v w)
  map_smul' c v := Subtype.ext (map_smul _ c v)
  left_inv v := sym2Coord_sym2Embed β v
  right_inv w := Subtype.ext (sym2Embed_sym2Coord β (mem_sym2Subcomodule.mp w.property))

@[simp]
theorem coe_sym2Equiv_apply (v : LadderModule q 2 1) :
    ((sym2Equiv (q := q) β v : sym2Subcomodule q) : (Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ)) =
      sym2Embed (q := q) β v := by
  rfl

/-- **`L₂⁺` is a finite `O_q(SL₂)`-comodule.** The kernel of the `q`-antisymmetric comodule map
`ℂ² ⊗ ℂ² → ℂ` is a subcomodule of the tensor square of the fundamental comodule, and the paired
action of `U_q(sl₂)` on it is the positive ladder module `L₂⁺`: the linear isomorphism
`sym2Equiv` intertwines the two actions. -/
theorem sym2Equiv_smul (x : UqSl2 q) (v : LadderModule q 2 1) :
    sym2Equiv β (x • v) =
      (letI := fundamentalComodule q; pairedAction hq β x) (sym2Equiv β v) := by
  let := fundamentalComodule q
  apply Subtype.ext
  rw [← Subcomodule.subtype_apply (sym2Subcomodule q) (pairedAction hq β x (sym2Equiv β v)),
    Comodule.Hom.map_pairedAction, Subcomodule.subtype_apply]
  exact sym2Embed_smul hq β x v

end TauCeti.UqSl2
