/-
Copyright (c) 2026 Mischa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mischa
-/
module

public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.Multilinear.Curry
public import Mathlib.LinearAlgebra.PiTensorProduct.Basic
public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import Mathlib.LinearAlgebra.ExteriorPower.Pairing
public import TauCeti.Analysis.InnerProductSpace.PhysProofExport.ULiftInnerProduct

/-! # Iterated tensor power with inner product structure (Part 1/2)

Constructs n-fold IterTensor powers with factorized inner products and Gram formulas.

## Implementation Notes

Mathlib equips binary TensorProduct, not PiTensorProduct, with InnerProductSpace.
-/

@[expose] public section

namespace PhysProof

open scoped TensorProduct

universe u_𝕜 u_h

/-- Defines `TensorWithIPS`. -/
structure TensorWithIPS (𝕜 : Type u_𝕜) [RCLike 𝕜] :
    Type (max u_𝕜 u_h + 1) where
  carrier : Type (max u_𝕜 u_h)
  acg : NormedAddCommGroup carrier
  ips : letI := acg; InnerProductSpace 𝕜 carrier

/-- Defines `iterTensorBundle`. -/
noncomputable def iterTensorBundle (𝕜 : Type u_𝕜) [RCLike 𝕜]
    (h : Type u_h) [NormedAddCommGroup h] [InnerProductSpace 𝕜 h] :
    ℕ → TensorWithIPS.{u_𝕜, u_h} 𝕜
  | 0 => ⟨ULift.{u_h} 𝕜, inferInstance, inferInstance⟩
  | n + 1 =>
    let prev := iterTensorBundle 𝕜 h n
    letI : NormedAddCommGroup prev.carrier := prev.acg
    letI : InnerProductSpace 𝕜 prev.carrier := prev.ips
    ⟨h ⊗[𝕜] prev.carrier, inferInstance, inferInstance⟩

/-- Defines `IterTensor` (Iter Tensor) in Iterated tensor power with inner product structure. -/
noncomputable def IterTensor (𝕜 : Type u_𝕜) [RCLike 𝕜]
    (h : Type u_h) [NormedAddCommGroup h] [InnerProductSpace 𝕜 h]
    (n : ℕ) : Type (max u_𝕜 u_h) :=
  (iterTensorBundle 𝕜 h n).carrier

noncomputable instance instNormedAddCommGroup (𝕜 : Type u_𝕜) [RCLike 𝕜]
    (h : Type u_h) [NormedAddCommGroup h] [InnerProductSpace 𝕜 h] (n : ℕ) :
    NormedAddCommGroup (IterTensor 𝕜 h n) :=
  (iterTensorBundle 𝕜 h n).acg

noncomputable instance instInnerProductSpace (𝕜 : Type u_𝕜) [RCLike 𝕜]
    (h : Type u_h) [NormedAddCommGroup h] [InnerProductSpace 𝕜 h] (n : ℕ) :
    InnerProductSpace 𝕜 (IterTensor 𝕜 h n) :=
  (iterTensorBundle 𝕜 h n).ips

section Examples
variable (𝕜 : Type u_𝕜) [RCLike 𝕜]
variable (h : Type u_h) [NormedAddCommGroup h] [InnerProductSpace 𝕜 h]

example : IterTensor 𝕜 h 0 = ULift.{u_h} 𝕜 := rfl

example : IterTensor 𝕜 h 1 = (h ⊗[𝕜] ULift.{u_h} 𝕜) := rfl

example : IterTensor 𝕜 h 2 = (h ⊗[𝕜] (h ⊗[𝕜] ULift.{u_h} 𝕜)) := rfl

noncomputable example (n : ℕ) (x y : IterTensor 𝕜 h n) : 𝕜 := inner 𝕜 x y

end Examples

/-- Defines `elemTensor` (elem Tensor) in Iterated tensor power with inner product structure. -/
noncomputable def elemTensor (𝕜 : Type u_𝕜) [RCLike 𝕜]
    (h : Type u_h) [NormedAddCommGroup h] [InnerProductSpace 𝕜 h] :
    ∀ (n : ℕ), (Fin n → h) → IterTensor 𝕜 h n
  | 0, _ => (ULift.up (1 : 𝕜) : ULift.{u_h} 𝕜)
  | n + 1, f =>
    let : NormedAddCommGroup (IterTensor 𝕜 h n) := instNormedAddCommGroup 𝕜 h n
    let : InnerProductSpace 𝕜 (IterTensor 𝕜 h n) := instInnerProductSpace 𝕜 h n
    show h ⊗[𝕜] IterTensor 𝕜 h n from
    f 0 ⊗ₜ[𝕜] elemTensor 𝕜 h n (Fin.tail f)

/-- Establishes `inner_elemTensor_elemTensor`. -/
theorem inner_elemTensor_elemTensor (𝕜 : Type u_𝕜) [RCLike 𝕜]
    (h : Type u_h) [NormedAddCommGroup h] [InnerProductSpace 𝕜 h] :
    ∀ (n : ℕ) (f g : Fin n → h),
      inner 𝕜 (elemTensor 𝕜 h n f) (elemTensor 𝕜 h n g) =
        ∏ i : Fin n, inner 𝕜 (f i) (g i)
  | 0, f, g => by
    simp only [elemTensor, Fin.prod_univ_zero]
    change inner 𝕜 (ULift.up (1 : 𝕜) : ULift.{u_h} 𝕜)
      (ULift.up (1 : 𝕜) : ULift.{u_h} 𝕜) = 1
    rw [ULift.inner_up]
    simp
  | n + 1, f, g => by
    let : NormedAddCommGroup (IterTensor 𝕜 h n) := instNormedAddCommGroup 𝕜 h n
    let : InnerProductSpace 𝕜 (IterTensor 𝕜 h n) := instInnerProductSpace 𝕜 h n
    change inner 𝕜 (f 0 ⊗ₜ[𝕜] elemTensor 𝕜 h n (Fin.tail f))
        (g 0 ⊗ₜ[𝕜] elemTensor 𝕜 h n (Fin.tail g)) =
      ∏ i : Fin (n + 1), inner 𝕜 (f i) (g i)
    rw [TensorProduct.inner_tmul]
    rw [inner_elemTensor_elemTensor 𝕜 h n (Fin.tail f) (Fin.tail g)]
    rw [Fin.prod_univ_succ]
    rfl

/-- Defines `symTensor` (sym Tensor) in Iterated tensor power with inner product structure. -/
noncomputable def symTensor (𝕜 : Type u_𝕜) [RCLike 𝕜]
    (h : Type u_h) [NormedAddCommGroup h] [InnerProductSpace 𝕜 h]
    (n : ℕ) (f : Fin n → h) : IterTensor 𝕜 h n :=
  ∑ σ : Equiv.Perm (Fin n), elemTensor 𝕜 h n (f ∘ σ)

/-- Establishes `inner_symTensor_symTensor`. -/
theorem inner_symTensor_symTensor (𝕜 : Type u_𝕜) [RCLike 𝕜]
    (h : Type u_h) [NormedAddCommGroup h] [InnerProductSpace 𝕜 h]
    (n : ℕ) (f g : Fin n → h) :
    inner 𝕜 (symTensor 𝕜 h n f) (symTensor 𝕜 h n g) =
      (Fintype.card (Equiv.Perm (Fin n)) : 𝕜) *
        ∑ ρ : Equiv.Perm (Fin n), ∏ i : Fin n, inner 𝕜 (f i) (g (ρ i)) := by
  unfold symTensor
  rw [sum_inner]
  simp_rw [inner_sum, inner_elemTensor_elemTensor]
  have key : ∀ σ : Equiv.Perm (Fin n),
      (∑ τ : Equiv.Perm (Fin n), ∏ i : Fin n,
          inner 𝕜 (f ((σ : Fin n → Fin n) i)) (g ((τ : Fin n → Fin n) i))) =
      ∑ ρ : Equiv.Perm (Fin n), ∏ j : Fin n, inner 𝕜 (f j) (g (ρ j)) := by
    intro σ
    rw [← Equiv.sum_comp (Equiv.mulRight σ)
          (g := fun τ => ∏ i, inner 𝕜 (f (σ i)) (g (τ i)))]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    change (∏ i, inner 𝕜 (f (σ i)) (g (((Equiv.mulRight σ) ρ : Fin n → Fin n) i))) =
      ∏ j : Fin n, inner 𝕜 (f j) (g (ρ j))
    simp only [Equiv.coe_mulRight, Equiv.Perm.mul_apply]
    exact Equiv.prod_comp σ (fun j => inner 𝕜 (f j) (g (ρ j)))
  simp_rw [Function.comp_apply, key]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Establishes `bosonGramPerm_quadForm_re_nonneg`. -/
theorem bosonGramPerm_quadForm_re_nonneg (𝕜 : Type u_𝕜) [RCLike 𝕜]
    (h : Type u_h) [NormedAddCommGroup h] [InnerProductSpace 𝕜 h]
    {d n : ℕ} (f : Fin d → Fin n → h) (c : Fin d → 𝕜) :
    0 ≤ RCLike.re
      ((Fintype.card (Equiv.Perm (Fin n)) : 𝕜) *
        ∑ i : Fin d, ∑ j : Fin d, (star (c i) * c j) *
          ∑ ρ : Equiv.Perm (Fin n), ∏ k : Fin n, inner 𝕜 ((f i) k) ((f j) (ρ k))) := by
  set Y : IterTensor 𝕜 h n := ∑ i, (c i) • symTensor 𝕜 h n (f i)
  have hYY : 0 ≤ RCLike.re (inner 𝕜 Y Y) := inner_self_nonneg
  have hYY_eq :
      inner 𝕜 Y Y =
        (Fintype.card (Equiv.Perm (Fin n)) : 𝕜) *
        ∑ i : Fin d, ∑ j : Fin d, (star (c i) * c j) *
          ∑ ρ : Equiv.Perm (Fin n), ∏ k : Fin n, inner 𝕜 ((f i) k) ((f j) (ρ k)) := by
    change inner 𝕜 (∑ i, (c i) • symTensor 𝕜 h n (f i))
        (∑ j, (c j) • symTensor 𝕜 h n (f j)) = _
    rw [sum_inner]
    have step : ∀ i : Fin d,
        inner 𝕜 ((c i) • symTensor 𝕜 h n (f i))
            (∑ j, (c j) • symTensor 𝕜 h n (f j)) =
        (Fintype.card (Equiv.Perm (Fin n)) : 𝕜) *
        ∑ j : Fin d, (star (c i) * c j) *
          ∑ ρ : Equiv.Perm (Fin n), ∏ k : Fin n, inner 𝕜 ((f i) k) ((f j) (ρ k)) := by
      intro i
      rw [inner_sum]
      have step2 : ∀ j : Fin d,
          inner 𝕜 ((c i) • symTensor 𝕜 h n (f i)) ((c j) • symTensor 𝕜 h n (f j)) =
          (star (c i) * c j) *
            ((Fintype.card (Equiv.Perm (Fin n)) : 𝕜) *
              ∑ ρ : Equiv.Perm (Fin n), ∏ k : Fin n,
                inner 𝕜 ((f i) k) ((f j) (ρ k))) := by
        intro j
        rw [inner_smul_left, inner_smul_right]
        rw [inner_symTensor_symTensor]
        simp only [starRingEnd_apply]
        ring
      simp_rw [step2]
      have heq : ∀ j : Fin d,
          (star (c i) * c j) *
            ((Fintype.card (Equiv.Perm (Fin n)) : 𝕜) *
              ∑ ρ : Equiv.Perm (Fin n), ∏ k : Fin n, inner 𝕜 ((f i) k) ((f j) (ρ k))) =
          (Fintype.card (Equiv.Perm (Fin n)) : 𝕜) *
            ((star (c i) * c j) *
              ∑ ρ : Equiv.Perm (Fin n), ∏ k : Fin n, inner 𝕜 ((f i) k) ((f j) (ρ k))) :=
        fun j => by ring
      simp_rw [heq]
      rw [← Finset.mul_sum]
    simp_rw [step]
    rw [← Finset.mul_sum]
  rw [hYY_eq] at hYY
  exact hYY

/-- Establishes `gramPerm_self_re_nonneg`. -/
theorem gramPerm_self_re_nonneg (𝕜 : Type u_𝕜) [RCLike 𝕜]
    (h : Type u_h) [NormedAddCommGroup h] [InnerProductSpace 𝕜 h]
    {n : ℕ} (f : Fin n → h) :
    0 ≤ RCLike.re (∑ ρ : Equiv.Perm (Fin n), ∏ k : Fin n, inner 𝕜 (f k) (f (ρ k))) := by
  have h_quad := bosonGramPerm_quadForm_re_nonneg 𝕜 h
    (d := 1) (n := n) (fun _ => f) (fun _ => (1 : 𝕜))
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    star_one, one_mul, mul_one] at h_quad
  set N : ℕ := Fintype.card (Equiv.Perm (Fin n))
  set S : 𝕜 := ∑ ρ : Equiv.Perm (Fin n), ∏ k : Fin n, inner 𝕜 (f k) (f (ρ k))
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Fintype.card_pos
  have hN_re : RCLike.re ((N : 𝕜) * S) = (N : ℝ) * RCLike.re S := by
    simp [RCLike.mul_re, RCLike.natCast_im]
  rw [hN_re] at h_quad
  exact nonneg_of_mul_nonneg_right h_quad hN_pos

/-- Establishes `gramPerm_quadForm_re_nonneg`. -/
theorem gramPerm_quadForm_re_nonneg (𝕜 : Type u_𝕜) [RCLike 𝕜]
    (h : Type u_h) [NormedAddCommGroup h] [InnerProductSpace 𝕜 h]
    {d n : ℕ} (f : Fin d → Fin n → h) (c : Fin d → 𝕜) :
    0 ≤ RCLike.re
      (∑ i : Fin d, ∑ j : Fin d, (star (c i) * c j) *
        ∑ ρ : Equiv.Perm (Fin n), ∏ k : Fin n, inner 𝕜 ((f i) k) ((f j) (ρ k))) := by
  have h_quad := bosonGramPerm_quadForm_re_nonneg 𝕜 h f c
  set N : ℕ := Fintype.card (Equiv.Perm (Fin n))
  set S : 𝕜 := ∑ i : Fin d, ∑ j : Fin d, (star (c i) * c j) *
    ∑ ρ : Equiv.Perm (Fin n), ∏ k : Fin n, inner 𝕜 ((f i) k) ((f j) (ρ k))
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Fintype.card_pos
  have hN_re : RCLike.re ((N : 𝕜) * S) = (N : ℝ) * RCLike.re S := by
    simp [RCLike.mul_re, RCLike.natCast_im]
  rw [hN_re] at h_quad
  exact nonneg_of_mul_nonneg_right h_quad hN_pos

/-- Defines `antiTensor` (anti Tensor) in Iterated tensor power with inner product structure. -/
noncomputable def antiTensor (𝕜 : Type u_𝕜) [RCLike 𝕜]
    (h : Type u_h) [NormedAddCommGroup h] [InnerProductSpace 𝕜 h]
    (n : ℕ) (f : Fin n → h) : IterTensor 𝕜 h n :=
  ∑ σ : Equiv.Perm (Fin n),
    (((Equiv.Perm.sign σ : ℤ) : 𝕜)) • elemTensor 𝕜 h n (f ∘ σ)

/-- Establishes `inner_antiTensor_antiTensor`. -/
theorem inner_antiTensor_antiTensor (𝕜 : Type u_𝕜) [RCLike 𝕜]
    (h : Type u_h) [NormedAddCommGroup h] [InnerProductSpace 𝕜 h]
    (n : ℕ) (f g : Fin n → h) :
    inner 𝕜 (antiTensor 𝕜 h n f) (antiTensor 𝕜 h n g) =
      (Fintype.card (Equiv.Perm (Fin n)) : 𝕜) *
        ∑ ρ : Equiv.Perm (Fin n), ((Equiv.Perm.sign ρ : ℤ) : 𝕜) *
          ∏ i : Fin n, inner 𝕜 (f i) (g (ρ i)) := by
  unfold antiTensor
  rw [sum_inner]
  simp_rw [inner_sum, inner_smul_left, inner_smul_right, inner_elemTensor_elemTensor]
  have hstar : ∀ σ : Equiv.Perm (Fin n),
      (starRingEnd 𝕜) (((Equiv.Perm.sign σ : ℤ) : 𝕜)) = ((Equiv.Perm.sign σ : ℤ) : 𝕜) := by
    intro σ
    rw [starRingEnd_apply]
    rw [show ((Equiv.Perm.sign σ : ℤ) : 𝕜) = ((Equiv.Perm.sign σ : ℤ) : ℝ) • (1 : 𝕜) from by
      simp [Int.cast_smul_eq_zsmul, zsmul_eq_mul, mul_one]]
    rw [star_smul]
    simp [star_one]
  simp_rw [hstar]
  have key : ∀ σ : Equiv.Perm (Fin n),
      (∑ τ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : 𝕜) *
          (((Equiv.Perm.sign τ : ℤ) : 𝕜) * ∏ i,
            inner 𝕜 (f ((σ : Fin n → Fin n) i)) (g ((τ : Fin n → Fin n) i)))) =
      ∑ ρ : Equiv.Perm (Fin n), ((Equiv.Perm.sign ρ : ℤ) : 𝕜) *
        ∏ j, inner 𝕜 (f j) (g (ρ j)) := by
    intro σ
    rw [← Equiv.sum_comp (Equiv.mulRight σ)
          (g := fun τ => ((Equiv.Perm.sign σ : ℤ) : 𝕜) *
            (((Equiv.Perm.sign τ : ℤ) : 𝕜) * ∏ i,
              inner 𝕜 (f (σ i)) (g (τ i))))]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    change ((Equiv.Perm.sign σ : ℤ) : 𝕜) *
        (((Equiv.Perm.sign (((Equiv.mulRight σ) ρ) : Equiv.Perm (Fin n)) : ℤ) : 𝕜) *
          ∏ i, inner 𝕜 (f (σ i)) (g (((Equiv.mulRight σ) ρ : Fin n → Fin n) i))) =
      ((Equiv.Perm.sign ρ : ℤ) : 𝕜) * ∏ j, inner 𝕜 (f j) (g (ρ j))
    simp only [Equiv.coe_mulRight, Equiv.Perm.mul_apply, Equiv.Perm.sign_mul]
    rw [show (∏ i, inner 𝕜 (f (σ i)) (g (ρ (σ i)))) =
        ∏ j, inner 𝕜 (f j) (g (ρ j)) from
        Equiv.prod_comp σ (fun j => inner 𝕜 (f j) (g (ρ j)))]
    set P : 𝕜 := ∏ j, inner 𝕜 (f j) (g (ρ j))
    have hsq : ∀ s : ℤˣ, ((s : ℤ) : 𝕜) * ((s : ℤ) : 𝕜) = 1 := by
      intro s
      rcases Int.units_eq_one_or s with h1 | hm1
      · rw [h1]; simp
      · rw [hm1]; simp
    push_cast
    have := hsq (Equiv.Perm.sign σ)
    ring_nf
    linear_combination ((Equiv.Perm.sign ρ : ℤ) : 𝕜) * P * this
  simp_rw [Function.comp_apply, key]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Establishes `antiTensor_eq_zero_of_eq`. -/
theorem antiTensor_eq_zero_of_eq (𝕜 : Type u_𝕜) [RCLike 𝕜]
    (h : Type u_h) [NormedAddCommGroup h] [InnerProductSpace 𝕜 h]
    (n : ℕ) (f : Fin n → h) {i j : Fin n} (hf : f i = f j) (hij : i ≠ j) :
    antiTensor 𝕜 h n f = 0 := by
  unfold antiTensor
  refine Finset.sum_involution (fun σ (_ : σ ∈ Finset.univ) => Equiv.swap i j * σ)
    (fun σ _ => ?pair_sum)
    (fun σ _ _ => ?not_fixed)
    (fun σ _ => Finset.mem_univ _)
    (fun σ _ => ?involutive)
  case pair_sum =>
    have hfunc : (f ∘ ((Equiv.swap i j * σ : Equiv.Perm (Fin n)) : Fin n → Fin n))
        = f ∘ (σ : Fin n → Fin n) := by
      funext k
      change f (Equiv.swap i j (σ k)) = f (σ k)
      exact Equiv.apply_swap_eq_self hf (σ k)
    have hsign : ((Equiv.Perm.sign ((Equiv.swap i j) * σ) : ℤ) : 𝕜) =
        -((Equiv.Perm.sign σ : ℤ) : 𝕜) := by
      rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hij]
      push_cast
      ring
    rw [hfunc, hsign]
    rw [neg_smul]
    exact add_neg_cancel _
  case not_fixed =>
    intro heq
    exact hij (Equiv.swap_mul_eq_iff.mp heq)
  case involutive =>
    exact Equiv.swap_mul_involutive i j σ

/-- Establishes `fermionGramDet_quadForm_re_nonneg`. -/
theorem fermionGramDet_quadForm_re_nonneg (𝕜 : Type u_𝕜) [RCLike 𝕜]
    (h : Type u_h) [NormedAddCommGroup h] [InnerProductSpace 𝕜 h]
    {d n : ℕ} (f : Fin d → Fin n → h) (c : Fin d → 𝕜) :
    0 ≤ RCLike.re
      ((Fintype.card (Equiv.Perm (Fin n)) : 𝕜) *
        ∑ i : Fin d, ∑ j : Fin d, (star (c i) * c j) *
          ∑ ρ : Equiv.Perm (Fin n), ((Equiv.Perm.sign ρ : ℤ) : 𝕜) *
            ∏ k : Fin n, inner 𝕜 ((f i) k) ((f j) (ρ k))) := by
  set Y : IterTensor 𝕜 h n := ∑ i, (c i) • antiTensor 𝕜 h n (f i)
  have hYY : 0 ≤ RCLike.re (inner 𝕜 Y Y) := inner_self_nonneg
  have hYY_eq :
      inner 𝕜 Y Y =
        (Fintype.card (Equiv.Perm (Fin n)) : 𝕜) *
        ∑ i : Fin d, ∑ j : Fin d, (star (c i) * c j) *
          ∑ ρ : Equiv.Perm (Fin n), ((Equiv.Perm.sign ρ : ℤ) : 𝕜) *
            ∏ k : Fin n, inner 𝕜 ((f i) k) ((f j) (ρ k)) := by
    change inner 𝕜 (∑ i, (c i) • antiTensor 𝕜 h n (f i))
        (∑ j, (c j) • antiTensor 𝕜 h n (f j)) = _
    rw [sum_inner]
    have step : ∀ i : Fin d,
        inner 𝕜 ((c i) • antiTensor 𝕜 h n (f i))
            (∑ j, (c j) • antiTensor 𝕜 h n (f j)) =
        (Fintype.card (Equiv.Perm (Fin n)) : 𝕜) *
        ∑ j : Fin d, (star (c i) * c j) *
          ∑ ρ : Equiv.Perm (Fin n), ((Equiv.Perm.sign ρ : ℤ) : 𝕜) *
            ∏ k : Fin n, inner 𝕜 ((f i) k) ((f j) (ρ k)) := by
      intro i
      rw [inner_sum]
      have step2 : ∀ j : Fin d,
          inner 𝕜 ((c i) • antiTensor 𝕜 h n (f i)) ((c j) • antiTensor 𝕜 h n (f j)) =
          (star (c i) * c j) *
            ((Fintype.card (Equiv.Perm (Fin n)) : 𝕜) *
              ∑ ρ : Equiv.Perm (Fin n), ((Equiv.Perm.sign ρ : ℤ) : 𝕜) *
                ∏ k : Fin n, inner 𝕜 ((f i) k) ((f j) (ρ k))) := by
        intro j
        rw [inner_smul_left, inner_smul_right]
        rw [inner_antiTensor_antiTensor]
        simp only [starRingEnd_apply]
        ring
      simp_rw [step2]
      have heq : ∀ j : Fin d,
          (star (c i) * c j) *
            ((Fintype.card (Equiv.Perm (Fin n)) : 𝕜) *
              ∑ ρ : Equiv.Perm (Fin n), ((Equiv.Perm.sign ρ : ℤ) : 𝕜) *
                ∏ k : Fin n, inner 𝕜 ((f i) k) ((f j) (ρ k))) =
          (Fintype.card (Equiv.Perm (Fin n)) : 𝕜) *
            ((star (c i) * c j) *
              ∑ ρ : Equiv.Perm (Fin n), ((Equiv.Perm.sign ρ : ℤ) : 𝕜) *
                ∏ k : Fin n, inner 𝕜 ((f i) k) ((f j) (ρ k))) :=
        fun j => by ring
      simp_rw [heq]
      rw [← Finset.mul_sum]
    simp_rw [step]
    rw [← Finset.mul_sum]
  rw [hYY_eq] at hYY
  exact hYY

/-- Establishes `fermionGramDet_quadForm_re_nonneg'`. -/
theorem fermionGramDet_quadForm_re_nonneg' (𝕜 : Type u_𝕜) [RCLike 𝕜]
    (h : Type u_h) [NormedAddCommGroup h] [InnerProductSpace 𝕜 h]
    {d n : ℕ} (f : Fin d → Fin n → h) (c : Fin d → 𝕜) :
    0 ≤ RCLike.re
      (∑ i : Fin d, ∑ j : Fin d, (star (c i) * c j) *
        ∑ ρ : Equiv.Perm (Fin n), ((Equiv.Perm.sign ρ : ℤ) : 𝕜) *
          ∏ k : Fin n, inner 𝕜 ((f i) k) ((f j) (ρ k))) := by
  have h_quad := fermionGramDet_quadForm_re_nonneg 𝕜 h f c
  set N : ℕ := Fintype.card (Equiv.Perm (Fin n))
  set S : 𝕜 := ∑ i : Fin d, ∑ j : Fin d, (star (c i) * c j) *
    ∑ ρ : Equiv.Perm (Fin n), ((Equiv.Perm.sign ρ : ℤ) : 𝕜) *
      ∏ k : Fin n, inner 𝕜 ((f i) k) ((f j) (ρ k))
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Fintype.card_pos
  have hN_re : RCLike.re ((N : 𝕜) * S) = (N : ℝ) * RCLike.re S := by
    simp [RCLike.mul_re, RCLike.natCast_im]
  rw [hN_re] at h_quad
  exact nonneg_of_mul_nonneg_right h_quad hN_pos

/-- Establishes `gramDet_self_re_nonneg`. -/
theorem gramDet_self_re_nonneg (𝕜 : Type u_𝕜) [RCLike 𝕜]
    (h : Type u_h) [NormedAddCommGroup h] [InnerProductSpace 𝕜 h]
    {n : ℕ} (f : Fin n → h) :
    0 ≤ RCLike.re (∑ ρ : Equiv.Perm (Fin n),
      ((Equiv.Perm.sign ρ : ℤ) : 𝕜) * ∏ k : Fin n, inner 𝕜 (f k) (f (ρ k))) := by
  have h_quad := fermionGramDet_quadForm_re_nonneg' 𝕜 h
    (d := 1) (n := n) (fun _ => f) (fun _ => (1 : 𝕜))
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    star_one, one_mul, mul_one] at h_quad
  exact h_quad

/-- Establishes `bosonGramPerm_quadForm_fintype_re_nonneg`. -/
theorem bosonGramPerm_quadForm_fintype_re_nonneg (𝕜 : Type u_𝕜) [RCLike 𝕜]
    (h : Type u_h) [NormedAddCommGroup h] [InnerProductSpace 𝕜 h]
    {α : Type*} [Fintype α] {n : ℕ} (f : α → Fin n → h) (c : α → 𝕜) :
    0 ≤ RCLike.re
      ((Fintype.card (Equiv.Perm (Fin n)) : 𝕜) *
        ∑ i : α, ∑ j : α, (star (c i) * c j) *
          ∑ ρ : Equiv.Perm (Fin n), ∏ k : Fin n, inner 𝕜 ((f i) k) ((f j) (ρ k))) := by
  set Y : IterTensor 𝕜 h n := ∑ i, (c i) • symTensor 𝕜 h n (f i)
  have hYY : 0 ≤ RCLike.re (inner 𝕜 Y Y) := inner_self_nonneg
  have hYY_eq :
      inner 𝕜 Y Y =
        (Fintype.card (Equiv.Perm (Fin n)) : 𝕜) *
        ∑ i : α, ∑ j : α, (star (c i) * c j) *
          ∑ ρ : Equiv.Perm (Fin n), ∏ k : Fin n, inner 𝕜 ((f i) k) ((f j) (ρ k)) := by
    change inner 𝕜 (∑ i, (c i) • symTensor 𝕜 h n (f i))
        (∑ j, (c j) • symTensor 𝕜 h n (f j)) = _
    rw [sum_inner]
    have step : ∀ i : α,
        inner 𝕜 ((c i) • symTensor 𝕜 h n (f i))
            (∑ j, (c j) • symTensor 𝕜 h n (f j)) =
        (Fintype.card (Equiv.Perm (Fin n)) : 𝕜) *
        ∑ j : α, (star (c i) * c j) *
          ∑ ρ : Equiv.Perm (Fin n), ∏ k : Fin n, inner 𝕜 ((f i) k) ((f j) (ρ k)) := by
      intro i
      rw [inner_sum]
      have step2 : ∀ j : α,
          inner 𝕜 ((c i) • symTensor 𝕜 h n (f i)) ((c j) • symTensor 𝕜 h n (f j)) =
          (star (c i) * c j) *
            ((Fintype.card (Equiv.Perm (Fin n)) : 𝕜) *
              ∑ ρ : Equiv.Perm (Fin n), ∏ k : Fin n, inner 𝕜 ((f i) k) ((f j) (ρ k))) := by
        intro j
        rw [inner_smul_left, inner_smul_right, inner_symTensor_symTensor]
        simp only [starRingEnd_apply]; ring
      simp_rw [step2]
      have heq : ∀ j : α,
          (star (c i) * c j) *
            ((Fintype.card (Equiv.Perm (Fin n)) : 𝕜) *
              ∑ ρ : Equiv.Perm (Fin n), ∏ k : Fin n, inner 𝕜 ((f i) k) ((f j) (ρ k))) =
          (Fintype.card (Equiv.Perm (Fin n)) : 𝕜) *
            ((star (c i) * c j) *
              ∑ ρ : Equiv.Perm (Fin n), ∏ k : Fin n, inner 𝕜 ((f i) k) ((f j) (ρ k))) :=
        fun j => by ring
      simp_rw [heq]
      rw [← Finset.mul_sum]
    simp_rw [step]
    rw [← Finset.mul_sum]
  rw [hYY_eq] at hYY
  exact hYY

/-- Establishes `fermionGramDet_quadForm_fintype_re_nonneg`. -/
theorem fermionGramDet_quadForm_fintype_re_nonneg (𝕜 : Type u_𝕜) [RCLike 𝕜]
    (h : Type u_h) [NormedAddCommGroup h] [InnerProductSpace 𝕜 h]
    {α : Type*} [Fintype α] {n : ℕ} (f : α → Fin n → h) (c : α → 𝕜) :
    0 ≤ RCLike.re
      ((Fintype.card (Equiv.Perm (Fin n)) : 𝕜) *
        ∑ i : α, ∑ j : α, (star (c i) * c j) *
          ∑ ρ : Equiv.Perm (Fin n), ((Equiv.Perm.sign ρ : ℤ) : 𝕜) *
            ∏ k : Fin n, inner 𝕜 ((f i) k) ((f j) (ρ k))) := by
  set Y : IterTensor 𝕜 h n := ∑ i, (c i) • antiTensor 𝕜 h n (f i)
  have hYY : 0 ≤ RCLike.re (inner 𝕜 Y Y) := inner_self_nonneg
  have hYY_eq :
      inner 𝕜 Y Y =
        (Fintype.card (Equiv.Perm (Fin n)) : 𝕜) *
        ∑ i : α, ∑ j : α, (star (c i) * c j) *
          ∑ ρ : Equiv.Perm (Fin n), ((Equiv.Perm.sign ρ : ℤ) : 𝕜) *
            ∏ k : Fin n, inner 𝕜 ((f i) k) ((f j) (ρ k)) := by
    change inner 𝕜 (∑ i, (c i) • antiTensor 𝕜 h n (f i))
        (∑ j, (c j) • antiTensor 𝕜 h n (f j)) = _
    rw [sum_inner]
    have step : ∀ i : α,
        inner 𝕜 ((c i) • antiTensor 𝕜 h n (f i))
            (∑ j, (c j) • antiTensor 𝕜 h n (f j)) =
        (Fintype.card (Equiv.Perm (Fin n)) : 𝕜) *
        ∑ j : α, (star (c i) * c j) *
          ∑ ρ : Equiv.Perm (Fin n), ((Equiv.Perm.sign ρ : ℤ) : 𝕜) *
            ∏ k : Fin n, inner 𝕜 ((f i) k) ((f j) (ρ k)) := by
      intro i
      rw [inner_sum]
      have step2 : ∀ j : α,
          inner 𝕜 ((c i) • antiTensor 𝕜 h n (f i)) ((c j) • antiTensor 𝕜 h n (f j)) =
          (star (c i) * c j) *
            ((Fintype.card (Equiv.Perm (Fin n)) : 𝕜) *
              ∑ ρ : Equiv.Perm (Fin n), ((Equiv.Perm.sign ρ : ℤ) : 𝕜) *
                ∏ k : Fin n, inner 𝕜 ((f i) k) ((f j) (ρ k))) := by
        intro j
        rw [inner_smul_left, inner_smul_right, inner_antiTensor_antiTensor]
        simp only [starRingEnd_apply]; ring
      simp_rw [step2]
      have heq : ∀ j : α,
          (star (c i) * c j) *
            ((Fintype.card (Equiv.Perm (Fin n)) : 𝕜) *
              ∑ ρ : Equiv.Perm (Fin n), ((Equiv.Perm.sign ρ : ℤ) : 𝕜) *
                ∏ k : Fin n, inner 𝕜 ((f i) k) ((f j) (ρ k))) =
          (Fintype.card (Equiv.Perm (Fin n)) : 𝕜) *
            ((star (c i) * c j) *
              ∑ ρ : Equiv.Perm (Fin n), ((Equiv.Perm.sign ρ : ℤ) : 𝕜) *
                ∏ k : Fin n, inner 𝕜 ((f i) k) ((f j) (ρ k))) :=
        fun j => by ring
      simp_rw [heq]
      rw [← Finset.mul_sum]
    simp_rw [step]
    rw [← Finset.mul_sum]
  rw [hYY_eq] at hYY
  exact hYY

/-- Establishes `norm_sq_symTensor_nonneg`. -/
theorem norm_sq_symTensor_nonneg (𝕜 : Type u_𝕜) [RCLike 𝕜]
    (h : Type u_h) [NormedAddCommGroup h] [InnerProductSpace 𝕜 h]
    (n : ℕ) (f : Fin n → h) :
    0 ≤ ‖symTensor 𝕜 h n f‖ ^ 2 :=
  sq_nonneg _

/-- Establishes `norm_sq_antiTensor_nonneg`. -/
theorem norm_sq_antiTensor_nonneg (𝕜 : Type u_𝕜) [RCLike 𝕜]
    (h : Type u_h) [NormedAddCommGroup h] [InnerProductSpace 𝕜 h]
    (n : ℕ) (f : Fin n → h) :
    0 ≤ ‖antiTensor 𝕜 h n f‖ ^ 2 :=
  sq_nonneg _

/-- Establishes `inner_symTensor_smul_left`. -/
theorem inner_symTensor_smul_left (𝕜 : Type u_𝕜) [RCLike 𝕜]
    (h : Type u_h) [NormedAddCommGroup h] [InnerProductSpace 𝕜 h]
    (n : ℕ) (c : 𝕜) (f g : Fin n → h) :
    inner 𝕜 (c • symTensor 𝕜 h n f) (symTensor 𝕜 h n g) =
      starRingEnd 𝕜 c * inner 𝕜 (symTensor 𝕜 h n f) (symTensor 𝕜 h n g) :=
  inner_smul_left _ _ _

/-- Establishes `inner_symTensor_smul_right`. -/
theorem inner_symTensor_smul_right (𝕜 : Type u_𝕜) [RCLike 𝕜]
    (h : Type u_h) [NormedAddCommGroup h] [InnerProductSpace 𝕜 h]
    (n : ℕ) (c : 𝕜) (f g : Fin n → h) :
    inner 𝕜 (symTensor 𝕜 h n f) (c • symTensor 𝕜 h n g) =
      c * inner 𝕜 (symTensor 𝕜 h n f) (symTensor 𝕜 h n g) :=
  inner_smul_right _ _ _

/-- Establishes `inner_symTensor_self_re_nonneg`. -/
theorem inner_symTensor_self_re_nonneg (𝕜 : Type u_𝕜) [RCLike 𝕜]
    (h : Type u_h) [NormedAddCommGroup h] [InnerProductSpace 𝕜 h]
    (n : ℕ) (f : Fin n → h) :
    0 ≤ RCLike.re (inner 𝕜 (symTensor 𝕜 h n f) (symTensor 𝕜 h n f)) :=
  inner_self_nonneg

/-- Establishes `inner_antiTensor_self_re_nonneg`. -/
theorem inner_antiTensor_self_re_nonneg (𝕜 : Type u_𝕜) [RCLike 𝕜]
    (h : Type u_h) [NormedAddCommGroup h] [InnerProductSpace 𝕜 h]
    (n : ℕ) (f : Fin n → h) :
    0 ≤ RCLike.re (inner 𝕜 (antiTensor 𝕜 h n f) (antiTensor 𝕜 h n f)) :=
  inner_self_nonneg

/-- Defines `elemTensorMulti`. -/
noncomputable def elemTensorMulti (𝕜 : Type u_𝕜) [RCLike 𝕜]
    (h : Type u_h) [NormedAddCommGroup h] [InnerProductSpace 𝕜 h] :
    ∀ n : ℕ, MultilinearMap (RingHom.id 𝕜) (fun _ : Fin n => h) (IterTensor 𝕜 h n)
  | 0 => MultilinearMap.constOfIsEmpty (RingHom.id 𝕜) _ (ULift.up (1 : 𝕜) : ULift.{u_h} 𝕜)
  | n + 1 =>
    let : NormedAddCommGroup (IterTensor 𝕜 h n) := instNormedAddCommGroup 𝕜 h n
    let : InnerProductSpace 𝕜 (IterTensor 𝕜 h n) := instInnerProductSpace 𝕜 h n
    LinearMap.uncurryLeft
      { toFun := fun (a : h) =>
          (TensorProduct.mk 𝕜 h (IterTensor 𝕜 h n) a).compMultilinearMap
            (elemTensorMulti 𝕜 h n)
        map_add' := fun a b => by
          ext g
          change (a + b) ⊗ₜ[𝕜] (elemTensorMulti 𝕜 h n) g =
            a ⊗ₜ[𝕜] (elemTensorMulti 𝕜 h n) g + b ⊗ₜ[𝕜] (elemTensorMulti 𝕜 h n) g
          rw [TensorProduct.add_tmul]
        map_smul' := fun c a => by
          ext g
          change (c • a) ⊗ₜ[𝕜] (elemTensorMulti 𝕜 h n) g =
            c • (a ⊗ₜ[𝕜] (elemTensorMulti 𝕜 h n) g)
          rw [TensorProduct.smul_tmul'] }

/-- Defines `elemMap` (elem Map) in Iterated tensor power with inner product structure. -/
noncomputable def elemMap (𝕜 : Type u_𝕜) [RCLike 𝕜]
    (h : Type u_h) [NormedAddCommGroup h] [InnerProductSpace 𝕜 h]
    (n : ℕ) :
    (⨂[𝕜] (_ : Fin n), h) →ₗ[𝕜] IterTensor 𝕜 h n :=
  PiTensorProduct.lift (elemTensorMulti 𝕜 h n)

/-- Defines `symTensorMulti`. -/
noncomputable def symTensorMulti (𝕜 : Type u_𝕜) [RCLike 𝕜]
    (h : Type u_h) [NormedAddCommGroup h] [InnerProductSpace 𝕜 h]
    (n : ℕ) : MultilinearMap (RingHom.id 𝕜) (fun _ : Fin n => h) (IterTensor 𝕜 h n) :=
  ∑ σ : Equiv.Perm (Fin n), (elemTensorMulti 𝕜 h n).domDomCongr σ

/-- Defines `symMap` (sym Map) in Iterated tensor power with inner product structure. -/
noncomputable def symMap (𝕜 : Type u_𝕜) [RCLike 𝕜]
    (h : Type u_h) [NormedAddCommGroup h] [InnerProductSpace 𝕜 h]
    (n : ℕ) :
    (⨂[𝕜] (_ : Fin n), h) →ₗ[𝕜] IterTensor 𝕜 h n :=
  PiTensorProduct.lift (symTensorMulti 𝕜 h n)

/-- Defines `antiTensorMulti`. -/
noncomputable def antiTensorMulti (𝕜 : Type u_𝕜) [RCLike 𝕜]
    (h : Type u_h) [NormedAddCommGroup h] [InnerProductSpace 𝕜 h]
    (n : ℕ) : MultilinearMap (RingHom.id 𝕜) (fun _ : Fin n => h) (IterTensor 𝕜 h n) :=
  ∑ σ : Equiv.Perm (Fin n),
    ((Equiv.Perm.sign σ : ℤ) : 𝕜) • (elemTensorMulti 𝕜 h n).domDomCongr σ

/-- Defines `antiMap` (anti Map) in Iterated tensor power with inner product structure. -/
noncomputable def antiMap (𝕜 : Type u_𝕜) [RCLike 𝕜]
    (h : Type u_h) [NormedAddCommGroup h] [InnerProductSpace 𝕜 h]
    (n : ℕ) :
    (⨂[𝕜] (_ : Fin n), h) →ₗ[𝕜] IterTensor 𝕜 h n :=
  PiTensorProduct.lift (antiTensorMulti 𝕜 h n)

/-- Establishes `elemTensorMulti_apply`. -/
theorem elemTensorMulti_apply (𝕜 : Type u_𝕜) [RCLike 𝕜]
    (h : Type u_h) [NormedAddCommGroup h] [InnerProductSpace 𝕜 h] :
    ∀ (n : ℕ) (f : Fin n → h),
      elemTensorMulti 𝕜 h n f = elemTensor 𝕜 h n f
  | 0, _ => by
    rfl
  | n + 1, f => by
    let : NormedAddCommGroup (IterTensor 𝕜 h n) := instNormedAddCommGroup 𝕜 h n
    let : InnerProductSpace 𝕜 (IterTensor 𝕜 h n) := instInnerProductSpace 𝕜 h n
    have ih := elemTensorMulti_apply 𝕜 h n (Fin.tail f)
    change f 0 ⊗ₜ[𝕜] (elemTensorMulti 𝕜 h n) (Fin.tail f) =
        f 0 ⊗ₜ[𝕜] elemTensor 𝕜 h n (Fin.tail f)
    rw [ih]

/-- Establishes `elemMap_tprod`. -/
@[simp]
theorem elemMap_tprod (𝕜 : Type u_𝕜) [RCLike 𝕜]
    (h : Type u_h) [NormedAddCommGroup h] [InnerProductSpace 𝕜 h]
    (n : ℕ) (f : Fin n → h) :
    elemMap 𝕜 h n (PiTensorProduct.tprod 𝕜 f) = elemTensor 𝕜 h n f := by
  unfold elemMap
  rw [PiTensorProduct.lift.tprod, elemTensorMulti_apply]

/-- Establishes `symMap_tprod`. -/
@[simp]
theorem symMap_tprod (𝕜 : Type u_𝕜) [RCLike 𝕜]
    (h : Type u_h) [NormedAddCommGroup h] [InnerProductSpace 𝕜 h]
    (n : ℕ) (f : Fin n → h) :
    symMap 𝕜 h n (PiTensorProduct.tprod 𝕜 f) = symTensor 𝕜 h n f := by
  unfold symMap
  rw [PiTensorProduct.lift.tprod]
  unfold symTensorMulti symTensor
  rw [sum_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [MultilinearMap.domDomCongr_apply, elemTensorMulti_apply]
  rfl

/-- Establishes `antiMap_tprod`. -/
@[simp]
theorem antiMap_tprod (𝕜 : Type u_𝕜) [RCLike 𝕜]
    (h : Type u_h) [NormedAddCommGroup h] [InnerProductSpace 𝕜 h]
    (n : ℕ) (f : Fin n → h) :
    antiMap 𝕜 h n (PiTensorProduct.tprod 𝕜 f) = antiTensor 𝕜 h n f := by
  unfold antiMap
  rw [PiTensorProduct.lift.tprod]
  unfold antiTensorMulti antiTensor
  rw [sum_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [smul_apply, MultilinearMap.domDomCongr_apply, elemTensorMulti_apply]
  rfl

/-- Establishes `inner_symMap_tprod`. -/
theorem inner_symMap_tprod (𝕜 : Type u_𝕜) [RCLike 𝕜]
    (h : Type u_h) [NormedAddCommGroup h] [InnerProductSpace 𝕜 h]
    (n : ℕ) (f g : Fin n → h) :
    inner 𝕜 (symMap 𝕜 h n (PiTensorProduct.tprod 𝕜 f))
        (symMap 𝕜 h n (PiTensorProduct.tprod 𝕜 g)) =
      (Fintype.card (Equiv.Perm (Fin n)) : 𝕜) *
        ∑ ρ : Equiv.Perm (Fin n), ∏ i : Fin n, inner 𝕜 (f i) (g (ρ i)) := by
  rw [symMap_tprod, symMap_tprod, inner_symTensor_symTensor]

/-- Establishes `inner_antiMap_tprod`. -/
theorem inner_antiMap_tprod (𝕜 : Type u_𝕜) [RCLike 𝕜]
    (h : Type u_h) [NormedAddCommGroup h] [InnerProductSpace 𝕜 h]
    (n : ℕ) (f g : Fin n → h) :
    inner 𝕜 (antiMap 𝕜 h n (PiTensorProduct.tprod 𝕜 f))
        (antiMap 𝕜 h n (PiTensorProduct.tprod 𝕜 g)) =
      (Fintype.card (Equiv.Perm (Fin n)) : 𝕜) *
        ∑ ρ : Equiv.Perm (Fin n), ((Equiv.Perm.sign ρ : ℤ) : 𝕜) *
          ∏ i : Fin n, inner 𝕜 (f i) (g (ρ i)) := by
  rw [antiMap_tprod, antiMap_tprod, inner_antiTensor_antiTensor]

/-- Establishes `inner_symMap_self_re_nonneg`. -/
theorem inner_symMap_self_re_nonneg (𝕜 : Type u_𝕜) [RCLike 𝕜]
    (h : Type u_h) [NormedAddCommGroup h] [InnerProductSpace 𝕜 h]
    (n : ℕ) (a : ⨂[𝕜] (_ : Fin n), h) :
    0 ≤ RCLike.re (inner 𝕜 (symMap 𝕜 h n a) (symMap 𝕜 h n a)) :=
  inner_self_nonneg

/-- Establishes `inner_antiMap_self_re_nonneg`. -/
theorem inner_antiMap_self_re_nonneg (𝕜 : Type u_𝕜) [RCLike 𝕜]
    (h : Type u_h) [NormedAddCommGroup h] [InnerProductSpace 𝕜 h]
    (n : ℕ) (a : ⨂[𝕜] (_ : Fin n), h) :
    0 ≤ RCLike.re (inner 𝕜 (antiMap 𝕜 h n a) (antiMap 𝕜 h n a)) :=
  inner_self_nonneg

/-- Establishes `symMap_zero`. -/
@[simp]
theorem symMap_zero (𝕜 : Type u_𝕜) [RCLike 𝕜]
    (h : Type u_h) [NormedAddCommGroup h] [InnerProductSpace 𝕜 h]
    (n : ℕ) :
    symMap 𝕜 h n 0 = 0 :=
  map_zero _

/-- Establishes `symMap_add` (sym Map add) in Iterated tensor power with inner product structure. -/
@[simp]
theorem symMap_add (𝕜 : Type u_𝕜) [RCLike 𝕜]
    (h : Type u_h) [NormedAddCommGroup h] [InnerProductSpace 𝕜 h]
    (n : ℕ) (a b : ⨂[𝕜] (_ : Fin n), h) :
    symMap 𝕜 h n (a + b) = symMap 𝕜 h n a + symMap 𝕜 h n b :=
  map_add _ _ _

/-- Establishes `symMap_smul`. -/
@[simp]
theorem symMap_smul (𝕜 : Type u_𝕜) [RCLike 𝕜]
    (h : Type u_h) [NormedAddCommGroup h] [InnerProductSpace 𝕜 h]
    (n : ℕ) (c : 𝕜) (a : ⨂[𝕜] (_ : Fin n), h) :
    symMap 𝕜 h n (c • a) = c • symMap 𝕜 h n a :=
  map_smul _ _ _

/-- Establishes `antiMap_zero`. -/
@[simp]
theorem antiMap_zero (𝕜 : Type u_𝕜) [RCLike 𝕜]
    (h : Type u_h) [NormedAddCommGroup h] [InnerProductSpace 𝕜 h]
    (n : ℕ) :
    antiMap 𝕜 h n 0 = 0 :=
  map_zero _


end PhysProof

end
