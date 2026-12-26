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
public import TauCeti.Analysis.InnerProductSpace.PhysProofExport.IteratedTensorPart1

/-! # Iterated tensor power with inner product structure (Part 2/2)

Constructs n-fold IterTensor powers with factorized inner products and Gram formulas.

## Implementation Notes

Mathlib equips binary TensorProduct, not PiTensorProduct, with InnerProductSpace.
-/

@[expose] public section

namespace PhysProof
open scoped TensorProduct
universe u_𝕜 u_h

/-- Establishes `antiMap_add`. -/
@[simp]
theorem antiMap_add (𝕜 : Type u_𝕜) [RCLike 𝕜]
    (h : Type u_h) [NormedAddCommGroup h] [InnerProductSpace 𝕜 h]
    (n : ℕ) (a b : ⨂[𝕜] (_ : Fin n), h) :
    antiMap 𝕜 h n (a + b) = antiMap 𝕜 h n a + antiMap 𝕜 h n b :=
  map_add _ _ _

/-- Establishes `antiMap_smul`. -/
@[simp]
theorem antiMap_smul (𝕜 : Type u_𝕜) [RCLike 𝕜]
    (h : Type u_h) [NormedAddCommGroup h] [InnerProductSpace 𝕜 h]
    (n : ℕ) (c : 𝕜) (a : ⨂[𝕜] (_ : Fin n), h) :
    antiMap 𝕜 h n (c • a) = c • antiMap 𝕜 h n a :=
  map_smul _ _ _

/-- Establishes `inner_symMap_self_add`. -/
theorem inner_symMap_self_add (𝕜 : Type u_𝕜) [RCLike 𝕜]
    (h : Type u_h) [NormedAddCommGroup h] [InnerProductSpace 𝕜 h]
    (n : ℕ) (a b : ⨂[𝕜] (_ : Fin n), h) :
    inner 𝕜 (symMap 𝕜 h n (a + b)) (symMap 𝕜 h n (a + b)) =
      inner 𝕜 (symMap 𝕜 h n a) (symMap 𝕜 h n a) +
      inner 𝕜 (symMap 𝕜 h n a) (symMap 𝕜 h n b) +
      inner 𝕜 (symMap 𝕜 h n b) (symMap 𝕜 h n a) +
      inner 𝕜 (symMap 𝕜 h n b) (symMap 𝕜 h n b) := by
  rw [symMap_add, inner_add_left, inner_add_right, inner_add_right]
  ring

/-- Establishes `inner_symMap_self_smul`. -/
theorem inner_symMap_self_smul (𝕜 : Type u_𝕜) [RCLike 𝕜]
    (h : Type u_h) [NormedAddCommGroup h] [InnerProductSpace 𝕜 h]
    (n : ℕ) (c : 𝕜) (a : ⨂[𝕜] (_ : Fin n), h) :
    inner 𝕜 (symMap 𝕜 h n (c • a)) (symMap 𝕜 h n (c • a)) =
      (star c * c) * inner 𝕜 (symMap 𝕜 h n a) (symMap 𝕜 h n a) := by
  rw [symMap_smul, inner_smul_left, inner_smul_right]
  simp only [starRingEnd_apply]
  ring

/-- Establishes `inner_antiMap_self_add`. -/
theorem inner_antiMap_self_add (𝕜 : Type u_𝕜) [RCLike 𝕜]
    (h : Type u_h) [NormedAddCommGroup h] [InnerProductSpace 𝕜 h]
    (n : ℕ) (a b : ⨂[𝕜] (_ : Fin n), h) :
    inner 𝕜 (antiMap 𝕜 h n (a + b)) (antiMap 𝕜 h n (a + b)) =
      inner 𝕜 (antiMap 𝕜 h n a) (antiMap 𝕜 h n a) +
      inner 𝕜 (antiMap 𝕜 h n a) (antiMap 𝕜 h n b) +
      inner 𝕜 (antiMap 𝕜 h n b) (antiMap 𝕜 h n a) +
      inner 𝕜 (antiMap 𝕜 h n b) (antiMap 𝕜 h n b) := by
  rw [antiMap_add, inner_add_left, inner_add_right, inner_add_right]
  ring

/-- Establishes `inner_antiMap_self_smul`. -/
theorem inner_antiMap_self_smul (𝕜 : Type u_𝕜) [RCLike 𝕜]
    (h : Type u_h) [NormedAddCommGroup h] [InnerProductSpace 𝕜 h]
    (n : ℕ) (c : 𝕜) (a : ⨂[𝕜] (_ : Fin n), h) :
    inner 𝕜 (antiMap 𝕜 h n (c • a)) (antiMap 𝕜 h n (c • a)) =
      (star c * c) * inner 𝕜 (antiMap 𝕜 h n a) (antiMap 𝕜 h n a) := by
  rw [antiMap_smul, inner_smul_left, inner_smul_right]
  simp only [starRingEnd_apply]
  ring

/-- Establishes `antiTensorMulti_apply`. -/
theorem antiTensorMulti_apply (𝕜 : Type u_𝕜) [RCLike 𝕜]
    (h : Type u_h) [NormedAddCommGroup h] [InnerProductSpace 𝕜 h]
    (n : ℕ) (f : Fin n → h) :
    antiTensorMulti 𝕜 h n f = antiTensor 𝕜 h n f := by
  unfold antiTensorMulti antiTensor
  rw [sum_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [smul_apply, MultilinearMap.domDomCongr_apply, elemTensorMulti_apply]
  rfl

/-- Establishes `antiTensorMulti_eq_zero_of_eq`. -/
theorem antiTensorMulti_eq_zero_of_eq (𝕜 : Type u_𝕜) [RCLike 𝕜]
    (h : Type u_h) [NormedAddCommGroup h] [InnerProductSpace 𝕜 h]
    (n : ℕ) (f : Fin n → h) {i j : Fin n} (hf : f i = f j) (hij : i ≠ j) :
    antiTensorMulti 𝕜 h n f = 0 := by
  rw [antiTensorMulti_apply]
  exact antiTensor_eq_zero_of_eq 𝕜 h n f hf hij

/-- Defines `antiAlt` (anti Alt) in Iterated tensor power with inner product structure. -/
noncomputable def antiAlt (𝕜 : Type u_𝕜) [RCLike 𝕜]
    (h : Type u_h) [NormedAddCommGroup h] [InnerProductSpace 𝕜 h]
    (n : ℕ) : h [⋀^Fin n]→ₗ[𝕜] IterTensor 𝕜 h n :=
  { toMultilinearMap := antiTensorMulti 𝕜 h n
    map_eq_zero_of_eq' := fun v _ _ hij i_ne_j =>
      antiTensorMulti_eq_zero_of_eq 𝕜 h n v hij i_ne_j }

/-- Establishes `antiAlt_apply`. -/
@[simp]
theorem antiAlt_apply (𝕜 : Type u_𝕜) [RCLike 𝕜]
    (h : Type u_h) [NormedAddCommGroup h] [InnerProductSpace 𝕜 h]
    (n : ℕ) (f : Fin n → h) :
    antiAlt 𝕜 h n f = antiTensor 𝕜 h n f := antiTensorMulti_apply 𝕜 h n f

/-- Defines `antiExtLift` (anti Ext Lift) in Iterated tensor power with inner product structure. -/
noncomputable def antiExtLift (𝕜 : Type u_𝕜) [RCLike 𝕜]
    (h : Type u_h) [NormedAddCommGroup h] [InnerProductSpace 𝕜 h]
    (n : ℕ) : ⋀[𝕜]^n h →ₗ[𝕜] IterTensor 𝕜 h n :=
  exteriorPower.alternatingMapLinearEquiv (antiAlt 𝕜 h n)

/-- Establishes `antiExtLift_`. -/
@[simp]
theorem antiExtLift_ιMulti (𝕜 : Type u_𝕜) [RCLike 𝕜]
    (h : Type u_h) [NormedAddCommGroup h] [InnerProductSpace 𝕜 h]
    (n : ℕ) (f : Fin n → h) :
    antiExtLift 𝕜 h n (exteriorPower.ιMulti 𝕜 n f) = antiTensor 𝕜 h n f := by
  unfold antiExtLift
  rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  exact antiAlt_apply 𝕜 h n f

/-- Establishes `inner_antiTensor_antiTensor_eq_factorial_det`. -/
theorem inner_antiTensor_antiTensor_eq_factorial_det (𝕜 : Type u_𝕜) [RCLike 𝕜]
    (h : Type u_h) [NormedAddCommGroup h] [InnerProductSpace 𝕜 h]
    (n : ℕ) (f g : Fin n → h) :
    inner 𝕜 (antiTensor 𝕜 h n f) (antiTensor 𝕜 h n g) =
      (Fintype.card (Equiv.Perm (Fin n)) : 𝕜) *
        Matrix.det (Matrix.of (fun p q : Fin n => inner 𝕜 (f p) (g q))) := by
  rw [inner_antiTensor_antiTensor]
  congr 1
  set M : Matrix (Fin n) (Fin n) 𝕜 :=
    Matrix.of (fun p q : Fin n => inner 𝕜 (f p) (g q))
  rw [← Matrix.det_transpose M, Matrix.det_apply]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]
  rfl

example (𝕜 : Type) [RCLike 𝕜] (h : Type) [NormedAddCommGroup h] [InnerProductSpace 𝕜 h]
    (f : Fin 3 → Fin 2 → h) (c : Fin 3 → 𝕜) :
    0 ≤ RCLike.re
      (∑ i : Fin 3, ∑ j : Fin 3, (star (c i) * c j) *
        ∑ ρ : Equiv.Perm (Fin 2), ∏ k : Fin 2, inner 𝕜 ((f i) k) ((f j) (ρ k))) :=
  gramPerm_quadForm_re_nonneg 𝕜 h f c

example (𝕜 : Type) [RCLike 𝕜] (h : Type) [NormedAddCommGroup h] [InnerProductSpace 𝕜 h]
    (f : Fin 3 → Fin 2 → h) (c : Fin 3 → 𝕜) :
    0 ≤ RCLike.re
      (∑ i : Fin 3, ∑ j : Fin 3, (star (c i) * c j) *
        ∑ ρ : Equiv.Perm (Fin 2), ((Equiv.Perm.sign ρ : ℤ) : 𝕜) *
          ∏ k : Fin 2, inner 𝕜 ((f i) k) ((f j) (ρ k))) :=
  fermionGramDet_quadForm_re_nonneg' 𝕜 h f c

/-- Defines `tensorToExt` (tensor To Ext) in Iterated tensor power with inner product structure. -/
noncomputable def tensorToExt (𝕜 : Type u_𝕜) [RCLike 𝕜]
    (h : Type u_h) [NormedAddCommGroup h] [InnerProductSpace 𝕜 h]
    (n : ℕ) :
    (⨂[𝕜] (_ : Fin n), h) →ₗ[𝕜] ⋀[𝕜]^n h :=
  PiTensorProduct.lift (exteriorPower.ιMulti 𝕜 n).toMultilinearMap

/-- Establishes `tensorToExt_tprod`. -/
@[simp]
theorem tensorToExt_tprod (𝕜 : Type u_𝕜) [RCLike 𝕜]
    (h : Type u_h) [NormedAddCommGroup h] [InnerProductSpace 𝕜 h]
    (n : ℕ) (f : Fin n → h) :
    tensorToExt 𝕜 h n (PiTensorProduct.tprod 𝕜 f) =
      exteriorPower.ιMulti 𝕜 n f := by
  unfold tensorToExt
  rw [PiTensorProduct.lift.tprod]
  rfl

/-- Establishes `tensorToExt_comp_toTensorPower`. -/
theorem tensorToExt_comp_toTensorPower (𝕜 : Type u_𝕜) [RCLike 𝕜]
    (h : Type u_h) [NormedAddCommGroup h] [InnerProductSpace 𝕜 h]
    (n : ℕ) :
    (tensorToExt 𝕜 h n).comp (exteriorPower.toTensorPower 𝕜 h n) =
      (n.factorial : 𝕜) • (LinearMap.id : ⋀[𝕜]^n h →ₗ[𝕜] ⋀[𝕜]^n h) := by
  apply exteriorPower.linearMap_ext
  ext f
  simp only [LinearMap.compAlternatingMap_apply, LinearMap.coe_comp, Function.comp_apply]
  rw [exteriorPower.toTensorPower_apply_ιMulti]
  rw [map_sum]
  have key : ∀ σ : Equiv.Perm (Fin n),
      tensorToExt 𝕜 h n (Equiv.Perm.sign σ • PiTensorProduct.tprod 𝕜 (fun i => f (σ i))) =
        exteriorPower.ιMulti 𝕜 n f := by
    intro σ
    rw [Units.smul_def, map_zsmul, tensorToExt_tprod]
    have hperm : exteriorPower.ιMulti 𝕜 n (f ∘ σ) =
        Equiv.Perm.sign σ • exteriorPower.ιMulti 𝕜 n f :=
      AlternatingMap.map_perm (exteriorPower.ιMulti 𝕜 n) f σ
    have hfun : (fun i => f (σ i)) = f ∘ σ := rfl
    rw [hfun, hperm, Units.smul_def, smul_smul]
    have hsq : ((Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign σ : ℤ)) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
      · rw [h]; simp
      · rw [h]; simp
    rw [hsq, one_smul]
  simp_rw [key]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [LinearMap.smul_apply, LinearMap.id_apply]
  exact (Nat.cast_smul_eq_nsmul 𝕜 n.factorial _).symm

/-- Establishes `toTensorPower_injective`. -/
theorem toTensorPower_injective (𝕜 : Type u_𝕜) [RCLike 𝕜]
    (h : Type u_h) [NormedAddCommGroup h] [InnerProductSpace 𝕜 h]
    (n : ℕ) :
    Function.Injective (exteriorPower.toTensorPower 𝕜 h n) := by
  rw [← LinearMap.ker_eq_bot]
  rw [Submodule.eq_bot_iff]
  intro x hx
  have hx' : exteriorPower.toTensorPower 𝕜 h n x = 0 := hx
  have hfact : (tensorToExt 𝕜 h n).comp (exteriorPower.toTensorPower 𝕜 h n) x =
      ((n.factorial : 𝕜) • (LinearMap.id : ⋀[𝕜]^n h →ₗ[𝕜] ⋀[𝕜]^n h)) x := by
    rw [tensorToExt_comp_toTensorPower]
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.smul_apply,
    LinearMap.id_coe, id_eq] at hfact
  rw [hx', map_zero] at hfact
  have hsmul : (n.factorial : 𝕜) • x = 0 := hfact.symm
  have hne : (n.factorial : 𝕜) ≠ 0 := by
    have hpos : 0 < n.factorial := Nat.factorial_pos n
    exact_mod_cast hpos.ne'
  rcases smul_eq_zero.mp hsmul with h1 | h2
  · exact absurd h1 hne
  · exact h2

/-- Establishes `antiExtLift_eq_elemMap_comp_toTensorPower`. -/
theorem antiExtLift_eq_elemMap_comp_toTensorPower (𝕜 : Type u_𝕜) [RCLike 𝕜]
    (h : Type u_h) [NormedAddCommGroup h] [InnerProductSpace 𝕜 h]
    (n : ℕ) :
    antiExtLift 𝕜 h n = (elemMap 𝕜 h n).comp (exteriorPower.toTensorPower 𝕜 h n) := by
  apply exteriorPower.linearMap_ext
  ext f
  simp only [LinearMap.compAlternatingMap_apply, LinearMap.coe_comp, Function.comp_apply,
    antiExtLift_ιMulti]
  rw [exteriorPower.toTensorPower_apply_ιMulti]
  rw [map_sum]
  unfold antiTensor
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Units.smul_def, map_zsmul, elemMap_tprod]
  rw [Int.cast_smul_eq_zsmul]
  rfl

end PhysProof

end
