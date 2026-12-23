/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.HermitianBundle.Submodule

import TauCeti.LinearAlgebra.TensorProduct.Separation

/-!
# Operator norms of linear maps between hermitian vector bundles

Let `E` and `F` be `𝓞 K`-modules with hermitian metrics, and let `φ : K ⊗ E → K ⊗ F` be a
`K`-linear map between their generic fibres. At every complex embedding `σ` of `K` it extends to a
complex linear map `φ_σ : E_σ → F_σ` of the complex fibres. When `E` is finitely generated, `E_σ`
has finite dimension, and `φ_σ` has an operator norm `‖φ‖_σ` for the hermitian norms at `σ`. These
norms are the archimedean terms of the height of `φ`.

## Main definitions

* `TauCeti.HermitianMetric.fiberMap`: the map `φ_σ` of the complex fibres at `σ`.
* `TauCeti.HermitianMetric.opNorm`: the operator norm `‖φ‖_σ`.

## Main results

* `TauCeti.HermitianMetric.fiberMap_baseChange`: for `φ = f_K` with `f : E → F` linear over `𝓞 K`,
  the map `φ_σ` is the scalar extension of `f`.
* `TauCeti.HermitianMetric.isLeast_opNorm`: `‖φ‖_σ` is the least `C ≥ 0` with
  `‖φ_σ(u)‖_σ ≤ C ‖u‖_σ` for all `u ∈ E_σ`.
* `TauCeti.HermitianMetric.opNorm_add_le`: the triangle inequality for `‖·‖_σ`.
* `TauCeti.HermitianMetric.opNorm_smul`, `TauCeti.HermitianMetric.opNorm_comp_le`,
  `TauCeti.HermitianMetric.opNorm_rescale`: the norms of `a φ` and of `ψ ∘ φ`, and the norm of `φ`
  for rescaled metrics.

## References

* J.-B. Bost, *Algebraic leaves of algebraic foliations over number fields*, Publ. Math. IHÉS 93
  (2001), 161–221, (4.10), p. 199.
* É. Gaudron, *Pentes des fibrés vectoriels adéliques sur un corps global*, Rend. Sem. Mat. Univ.
  Padova 119 (2008), 21–95, Déf. 6.1, p. 77.
-/

public noncomputable section

open scoped TensorProduct

namespace TauCeti.HermitianMetric

open NumberField NumberField.ComplexEmbedding TensorProduct.AlgebraTensorModule

variable {K : Type*} [Field K]
variable {E F G : Type*} [AddCommGroup E] [Module (𝓞 K) E] [AddCommGroup F] [Module (𝓞 K) F]
  [AddCommGroup G] [Module (𝓞 K) G]

/-! ### The complex fibres of a linear map -/

section FiberMap

variable (σ : K →+* ℂ)

/-- The complex fibre `φ_σ : E_σ → F_σ` at `σ` of a `K`-linear map `φ` between the generic fibres of
`E` and `F`: the scalar extension of `φ` along `σ`, through `ℂ ⊗_{K,σ} (K ⊗ E) ≅ E_σ`. -/
def fiberMap (φ : K ⊗[𝓞 K] E →ₗ[K] K ⊗[𝓞 K] F) :
    Codomain σ ⊗[𝓞 K] E →ₗ[ℂ] Codomain σ ⊗[𝓞 K] F :=
  ((cancelBaseChange (𝓞 K) K (Codomain σ) (Codomain σ) F).toLinearMap ∘ₗ
    φ.baseChange (Codomain σ) ∘ₗ
      (cancelBaseChange (𝓞 K) K (Codomain σ) (Codomain σ) E).symm.toLinearMap).restrictScalars ℂ

/-- The complex fibre of `φ` is `id ⊗ φ` on `ℂ ⊗_{K,σ} (K ⊗ E)`, read through
`TensorProduct.AlgebraTensorModule.cancelBaseChange` on both sides. -/
theorem fiberMap_def (φ : K ⊗[𝓞 K] E →ₗ[K] K ⊗[𝓞 K] F) :
    fiberMap σ φ =
      ((cancelBaseChange (𝓞 K) K (Codomain σ) (Codomain σ) F).toLinearMap ∘ₗ
        φ.baseChange (Codomain σ) ∘ₗ
          (cancelBaseChange (𝓞 K) K (Codomain σ) (Codomain σ) E).symm.toLinearMap).restrictScalars
            ℂ :=
  (rfl)

/-- On pure tensors, `φ_σ(c ⊗ x)` is the image of `c ⊗ φ(1 ⊗ x)` in the complex fibre. -/
@[simp]
theorem fiberMap_tmul (φ : K ⊗[𝓞 K] E →ₗ[K] K ⊗[𝓞 K] F) (c : Codomain σ) (x : E) :
    fiberMap σ φ (c ⊗ₜ x) =
      cancelBaseChange (𝓞 K) K (Codomain σ) (Codomain σ) F (c ⊗ₜ φ (1 ⊗ₜ x)) := by
  simp [fiberMap]

/-- The complex fibre of `φ` extends `φ`: it sends the image of `c ⊗ t` in `E_σ` to the image of
`c ⊗ φ(t)` in `F_σ`. -/
@[simp]
theorem fiberMap_cancelBaseChange_tmul (φ : K ⊗[𝓞 K] E →ₗ[K] K ⊗[𝓞 K] F) (c : Codomain σ)
    (t : K ⊗[𝓞 K] E) :
    fiberMap σ φ (cancelBaseChange (𝓞 K) K (Codomain σ) (Codomain σ) E (c ⊗ₜ t)) =
      cancelBaseChange (𝓞 K) K (Codomain σ) (Codomain σ) F (c ⊗ₜ φ t) := by
  simp [fiberMap]

/-- The complex fibre of the scalar extension to `K` of an `𝓞 K`-linear map `f` is the scalar
extension of `f` along `σ`. -/
@[simp]
theorem fiberMap_baseChange (f : E →ₗ[𝓞 K] F) :
    fiberMap σ (f.baseChange K) = (f.baseChange (Codomain σ)).restrictScalars ℂ := by
  rw [fiberMap, LinearMap.baseChange_baseChange]
  ext u
  simp

/-- The complex fibre of the zero map is zero. -/
@[simp]
theorem fiberMap_zero : fiberMap σ (0 : K ⊗[𝓞 K] E →ₗ[K] K ⊗[𝓞 K] F) = 0 := by
  ext u
  simp [fiberMap]

/-- Taking complex fibres is additive. -/
@[simp]
theorem fiberMap_add (φ ψ : K ⊗[𝓞 K] E →ₗ[K] K ⊗[𝓞 K] F) :
    fiberMap σ (φ + ψ) = fiberMap σ φ + fiberMap σ ψ := by
  ext u
  simp [fiberMap, LinearMap.baseChange_add]

/-- The complex fibre of the identity is the identity. -/
@[simp]
theorem fiberMap_id : fiberMap σ (LinearMap.id : K ⊗[𝓞 K] E →ₗ[K] K ⊗[𝓞 K] E) = LinearMap.id := by
  ext u
  simp [fiberMap]

/-- Taking complex fibres respects composition. -/
theorem fiberMap_comp (ψ : K ⊗[𝓞 K] F →ₗ[K] K ⊗[𝓞 K] G) (φ : K ⊗[𝓞 K] E →ₗ[K] K ⊗[𝓞 K] F) :
    fiberMap σ (ψ ∘ₗ φ) = fiberMap σ ψ ∘ₗ fiberMap σ φ := by
  ext u
  simp [fiberMap, LinearMap.baseChange_comp]

/-- A scalar `a` of `K` acts on the complex fibre at `σ` as `σ(a)`. -/
@[simp]
theorem fiberMap_smul (a : K) (φ : K ⊗[𝓞 K] E →ₗ[K] K ⊗[𝓞 K] F) :
    fiberMap σ (a • φ) = σ a • fiberMap σ φ := by
  -- In `ℂ ⊗_{K,σ} (K ⊗ F)` the scalar `a` moves to the left factor, where it acts as `σ(a)`.
  have hσ (c : Codomain σ) (t : K ⊗[𝓞 K] F) : c ⊗ₜ[K] (a • t) = σ a • c ⊗ₜ[K] t := by
    have hc : a • c = σ a • c := by
      rw [Algebra.smul_def, Algebra.smul_def, ← Codomain.equiv_algebraMap σ a,
        Codomain.algebraMap_equiv]
    rw [← TensorProduct.smul_tmul, hc, TensorProduct.smul_tmul']
  ext u
  induction u using TensorProduct.inductionOn with
  | add u v hu hv => rw [map_add, hu, hv, map_add]
  | tmul c x =>
    simp only [LinearMap.smul_apply, fiberMap_tmul, hσ]
    exact LinearMapClass.map_smul_of_tower _ _ _

/-- The complex fibre of `φ` vanishes only for `φ = 0`. -/
@[simp]
theorem fiberMap_eq_zero_iff {φ : K ⊗[𝓞 K] E →ₗ[K] K ⊗[𝓞 K] F} : fiberMap σ φ = 0 ↔ φ = 0 := by
  refine ⟨fun h ↦ LinearMap.ext fun t ↦ ?_, fun h ↦ by rw [h, fiberMap_zero]⟩
  by_contra ht
  have h1 := fiberMap_cancelBaseChange_tmul σ φ 1 t
  rw [h, LinearMap.zero_apply] at h1
  exact TauCeti.tmul_ne_zero one_ne_zero ht ((LinearEquiv.map_eq_zero_iff _).1 h1.symm)

end FiberMap

/-! ### The operator norm -/

section OpNorm

variable [Module.Finite (𝓞 K) E]

/-- The **operator norm** `‖φ‖_σ` at a complex embedding `σ` of a `K`-linear map `φ` between the
generic fibres of `E` and `F`: Mathlib's operator norm of `φ_σ : E_σ → F_σ` for the norms of the
hermitian metrics `h` on `E` and `h'` on `F`. The module `E` is finitely generated, so `φ_σ` is
continuous. -/
def opNorm (h : HermitianMetric K E) (h' : HermitianMetric K F) (σ : K →+* ℂ)
    (φ : K ⊗[𝓞 K] E →ₗ[K] K ⊗[𝓞 K] F) : ℝ :=
  letI := h.fiberNormedAddCommGroup σ
  letI := h.fiberNormedSpace σ
  letI := h'.fiberNormedAddCommGroup σ
  letI := h'.fiberNormedSpace σ
  haveI : FiniteDimensional ℂ (Codomain σ ⊗[𝓞 K] E) := Module.Finite.trans (Codomain σ) _
  ‖LinearMap.toContinuousLinearMap (fiberMap σ φ)‖

variable (h : HermitianMetric K E) (h' : HermitianMetric K F) (h'' : HermitianMetric K G)
  (σ : K →+* ℂ)

/-- The operator norm `‖φ‖_σ` is the least `C ≥ 0` with `‖φ_σ(u)‖_σ ≤ C ‖u‖_σ` for all `u` in the
complex fibre of `E` at `σ`. -/
theorem isLeast_opNorm (φ : K ⊗[𝓞 K] E →ₗ[K] K ⊗[𝓞 K] F) :
    IsLeast {C : ℝ | 0 ≤ C ∧ ∀ u, h'.norm σ (fiberMap σ φ u) ≤ C * h.norm σ u}
      (h.opNorm h' σ φ) := by
  let := h.fiberNormedAddCommGroup σ
  let := h.fiberNormedSpace σ
  let := h'.fiberNormedAddCommGroup σ
  let := h'.fiberNormedSpace σ
  have : FiniteDimensional ℂ (Codomain σ ⊗[𝓞 K] E) := Module.Finite.trans (Codomain σ) _
  -- The norms `h.norm σ` and `h'.norm σ` are the norms of these two normed groups.
  rw [opNorm]
  simpa only [norm_eq_norm_toNormedAddCommGroup, LinearMap.coe_toContinuousLinearMap'] using
    ContinuousLinearMap.isLeast_opNorm (LinearMap.toContinuousLinearMap (fiberMap σ φ))

/-- The operator norm as an infimum of bounds. -/
theorem opNorm_def (φ : K ⊗[𝓞 K] E →ₗ[K] K ⊗[𝓞 K] F) :
    h.opNorm h' σ φ =
      sInf {C : ℝ | 0 ≤ C ∧ ∀ u, h'.norm σ (fiberMap σ φ u) ≤ C * h.norm σ u} :=
  (h.isLeast_opNorm h' σ φ).csInf_eq.symm

/-- The operator norm is nonnegative. -/
theorem opNorm_nonneg (φ : K ⊗[𝓞 K] E →ₗ[K] K ⊗[𝓞 K] F) : 0 ≤ h.opNorm h' σ φ :=
  (h.isLeast_opNorm h' σ φ).1.1

/-- The norm of `φ_σ(u)` is at most `‖φ‖_σ ‖u‖_σ`. -/
theorem norm_fiberMap_le (φ : K ⊗[𝓞 K] E →ₗ[K] K ⊗[𝓞 K] F) (u : Codomain σ ⊗[𝓞 K] E) :
    h'.norm σ (fiberMap σ φ u) ≤ h.opNorm h' σ φ * h.norm σ u :=
  (h.isLeast_opNorm h' σ φ).1.2 u

/-- A bound `C ≥ 0` of `φ_σ` on every vector is a bound of the operator norm `‖φ‖_σ`. -/
theorem opNorm_le_bound {φ : K ⊗[𝓞 K] E →ₗ[K] K ⊗[𝓞 K] F} {C : ℝ} (hC : 0 ≤ C)
    (hφ : ∀ u, h'.norm σ (fiberMap σ φ u) ≤ C * h.norm σ u) : h.opNorm h' σ φ ≤ C :=
  (h.isLeast_opNorm h' σ φ).2 ⟨hC, hφ⟩

/-- For a vector `t` of the generic fibre of `E`, `‖φ(t)‖_σ ≤ ‖φ‖_σ ‖t‖_σ`. -/
theorem genericNorm_apply_le (φ : K ⊗[𝓞 K] E →ₗ[K] K ⊗[𝓞 K] F) (t : K ⊗[𝓞 K] E) :
    h'.genericNorm σ (φ t) ≤ h.opNorm h' σ φ * h.genericNorm σ t := by
  simpa only [genericNorm_def, LinearEquiv.restrictScalars_apply, fiberMap_cancelBaseChange_tmul]
    using h.norm_fiberMap_le h' σ φ
      (cancelBaseChange (𝓞 K) K (Codomain σ) (Codomain σ) E (1 ⊗ₜ[K] t))

/-- The operator norm vanishes only for the zero map. -/
@[simp]
theorem opNorm_eq_zero_iff {φ : K ⊗[𝓞 K] E →ₗ[K] K ⊗[𝓞 K] F} : h.opNorm h' σ φ = 0 ↔ φ = 0 := by
  constructor
  · refine fun h0 ↦ (fiberMap_eq_zero_iff σ).1 (LinearMap.ext fun u ↦ ?_)
    rw [LinearMap.zero_apply, ← h'.norm_eq_zero_iff (σ := σ)]
    exact ((h.norm_fiberMap_le h' σ φ u).trans_eq (by rw [h0, zero_mul])).antisymm
      (h'.norm_nonneg σ _)
  · rintro rfl
    exact (h.opNorm_le_bound h' σ le_rfl fun u ↦ by simp).antisymm (h.opNorm_nonneg h' σ 0)

/-- The zero map has operator norm `0`. -/
@[simp]
theorem opNorm_zero : h.opNorm h' σ (0 : K ⊗[𝓞 K] E →ₗ[K] K ⊗[𝓞 K] F) = 0 := by
  simp

/-- The operator norm of a nonzero map is positive. -/
theorem opNorm_pos {φ : K ⊗[𝓞 K] E →ₗ[K] K ⊗[𝓞 K] F} (hφ : φ ≠ 0) : 0 < h.opNorm h' σ φ :=
  (h.opNorm_nonneg h' σ φ).lt_of_ne' (by simpa using hφ)

/-- The triangle inequality for the operator norm. -/
theorem opNorm_add_le (φ ψ : K ⊗[𝓞 K] E →ₗ[K] K ⊗[𝓞 K] F) :
    h.opNorm h' σ (φ + ψ) ≤ h.opNorm h' σ φ + h.opNorm h' σ ψ := by
  refine h.opNorm_le_bound h' σ
    (add_nonneg (h.opNorm_nonneg h' σ φ) (h.opNorm_nonneg h' σ ψ)) fun u ↦ ?_
  rw [fiberMap_add, LinearMap.add_apply, add_mul]
  exact (h'.norm_add_le σ _ _).trans
    (add_le_add (h.norm_fiberMap_le h' σ φ u) (h.norm_fiberMap_le h' σ ψ u))

/-- Multiplying `φ` by `a` multiplies its operator norm at `σ` by `|σ(a)|`. -/
@[simp]
theorem opNorm_smul (a : K) (φ : K ⊗[𝓞 K] E →ₗ[K] K ⊗[𝓞 K] F) :
    h.opNorm h' σ (a • φ) = ‖σ a‖ * h.opNorm h' σ φ := by
  let := h.fiberNormedAddCommGroup σ
  let := h.fiberNormedSpace σ
  let := h'.fiberNormedAddCommGroup σ
  let := h'.fiberNormedSpace σ
  have : FiniteDimensional ℂ (Codomain σ ⊗[𝓞 K] E) := Module.Finite.trans (Codomain σ) _
  rw [opNorm, opNorm, fiberMap_smul, map_smul, _root_.norm_smul]

/-- The operator norm is submultiplicative. -/
theorem opNorm_comp_le [Module.Finite (𝓞 K) F] (ψ : K ⊗[𝓞 K] F →ₗ[K] K ⊗[𝓞 K] G)
    (φ : K ⊗[𝓞 K] E →ₗ[K] K ⊗[𝓞 K] F) :
    h.opNorm h'' σ (ψ ∘ₗ φ) ≤ h'.opNorm h'' σ ψ * h.opNorm h' σ φ := by
  refine h.opNorm_le_bound h'' σ
    (mul_nonneg (h'.opNorm_nonneg h'' σ ψ) (h.opNorm_nonneg h' σ φ)) fun u ↦ ?_
  rw [fiberMap_comp, LinearMap.comp_apply, mul_assoc]
  exact (h'.norm_fiberMap_le h'' σ ψ _).trans
    (mul_le_mul_of_nonneg_left (h.norm_fiberMap_le h' σ φ u) (h'.opNorm_nonneg h'' σ ψ))

/-- One inequality of `opNorm_rescale`, which gives the other one for the inverse rescaling. -/
private theorem opNorm_rescale_le (c c' : ℝ) (φ : K ⊗[𝓞 K] E →ₗ[K] K ⊗[𝓞 K] F) :
    (h.rescale c).opNorm (h'.rescale c') σ φ ≤ Real.exp (c - c') * h.opNorm h' σ φ := by
  refine (h.rescale c).opNorm_le_bound (h'.rescale c') σ
    (mul_nonneg (Real.exp_nonneg _) (h.opNorm_nonneg h' σ φ)) fun u ↦ ?_
  have hexp : Real.exp (c - c') * Real.exp (-c) = Real.exp (-c') := by
    rw [← Real.exp_add]
    ring_nf
  rw [norm_rescale, norm_rescale, mul_mul_mul_comm, hexp]
  exact mul_le_mul_of_nonneg_left (h.norm_fiberMap_le h' σ φ u) (Real.exp_nonneg _)

/-- Rescaling the metrics to `Ē(c)` and `F̄(c')` multiplies the operator norm by `e^{c - c'}`. -/
@[simp]
theorem opNorm_rescale (c c' : ℝ) (φ : K ⊗[𝓞 K] E →ₗ[K] K ⊗[𝓞 K] F) :
    (h.rescale c).opNorm (h'.rescale c') σ φ = Real.exp (c - c') * h.opNorm h' σ φ := by
  refine (h.opNorm_rescale_le h' σ c c' φ).antisymm ?_
  -- The metrics `h` and `h'` are the rescalings of `Ē(c)` and `F̄(c')` by `-c` and `-c'`.
  have hle : h.opNorm h' σ φ ≤
      Real.exp (-c - -c') * (h.rescale c).opNorm (h'.rescale c') σ φ := by
    simpa using (h.rescale c).opNorm_rescale_le (h'.rescale c') σ (-c) (-c') φ
  rwa [← neg_sub', Real.exp_neg, le_inv_mul_iff₀ (Real.exp_pos _)] at hle

/-- The operator norm of the identity is `1` when the generic fibre is nonzero. -/
@[simp]
theorem opNorm_id [Nontrivial (K ⊗[𝓞 K] E)] :
    h.opNorm h σ (LinearMap.id : K ⊗[𝓞 K] E →ₗ[K] K ⊗[𝓞 K] E) = 1 := by
  refine (h.opNorm_le_bound h σ zero_le_one fun u ↦ by simp).antisymm ?_
  have hid : (LinearMap.id : K ⊗[𝓞 K] E →ₗ[K] K ⊗[𝓞 K] E) ≠ 0 := by
    rw [← Module.End.one_eq_id]
    exact one_ne_zero
  have hle := h.opNorm_comp_le h h σ LinearMap.id LinearMap.id
  rwa [LinearMap.id_comp, le_mul_iff_one_le_left (h.opNorm_pos h σ hid)] at hle

/-- An injective `𝓞 K`-linear map `f : E → F` has operator norm at most `1` for the pullback metric
on `E`, as its complex fibres are isometric embeddings. -/
theorem opNorm_comap_baseChange_le_one [NumberField K] (f : E →ₗ[𝓞 K] F)
    (hf : Function.Injective f) : (h'.comap f hf).opNorm h' σ (f.baseChange K) ≤ 1 :=
  (h'.comap f hf).opNorm_le_bound h' σ zero_le_one fun u ↦ by simp

end OpNorm

end TauCeti.HermitianMetric
