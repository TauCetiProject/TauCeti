/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.GFinite.Algebraic
public import TauCeti.RepresentationTheory.SymmetricAlgebra.Basic

/-!
# Tensor products and symmetric algebras of continuous locally finite representations

Let `ρ` be a continuous locally finite representation of `G` on a vector space `V` without a
topology (`Representation.IsContinuousGFinite`): every orbit spans a finite-dimensional space and
the matrix coefficients are continuous. Equivalently, every orbit map is a finite sum
`ρ g v = ∑ i, c i g • u i` with continuous scalar functions `c i`. In this form the condition passes
to tensor products and to symmetric algebras.

## Main statements

* `Representation.isContinuousGFinite_iff_exists_sum`: the description by finite sums.
* `Representation.IsContinuousGFinite.tprod`: the tensor product of two continuous locally finite
  representations is continuous and locally finite.
* `Representation.IsContinuousGFinite.symmetricAlgebra`: so is the induced representation on the
  symmetric algebra.
-/

public section

open scoped TensorProduct

namespace Representation

variable {𝕜 G V W : Type*} [Field 𝕜] [TopologicalSpace 𝕜] [ContinuousAdd 𝕜] [ContinuousMul 𝕜]
  [Monoid G] [TopologicalSpace G] [AddCommGroup V] [Module 𝕜 V] [AddCommGroup W] [Module 𝕜 W]
  {ρ : Representation 𝕜 G V} {σ : Representation 𝕜 G W}

/-- **A representation is continuous and locally finite exactly when every orbit map is a finite sum
of fixed vectors with continuous coefficients.** -/
theorem isContinuousGFinite_iff_exists_sum : ρ.IsContinuousGFinite ↔
    ∀ v, ∃ (ι : Type) (_ : Fintype ι) (c : ι → G → 𝕜) (u : ι → V),
      (∀ i, Continuous (c i)) ∧ ∀ g, ρ g v = ∑ i, c i g • u i := by
  refine ⟨fun hρ v ↦ ?_, fun h ↦ ⟨fun v ↦ ?_, fun f v ↦ ?_⟩⟩
  · obtain ⟨S, hS, hv⟩ := (ρ.isGFinite_iff_exists_subrepresentation v).1 (hρ.isGFinite v)
    let b := Module.finBasis 𝕜 S.toSubmodule
    choose f hf using fun i ↦ (b.coord i).exists_extend
    refine ⟨_, inferInstance, fun i g ↦ f i (ρ g v), fun i ↦ (b i : V),
      fun i ↦ hρ.continuous_dual_apply _ _, fun g ↦ ?_⟩
    have h := congrArg Subtype.val (b.sum_repr ⟨ρ g v, S.apply_mem_toSubmodule g hv⟩)
    rw [AddSubmonoidClass.coe_finsetSum] at h
    exact h.symm.trans (Finset.sum_congr rfl fun i _ ↦
      congrArg (· • (b i : V)) (LinearMap.congr_fun (hf i) _).symm)
  · obtain ⟨ι, _, c, u, -, h⟩ := h v
    have := FiniteDimensional.span_of_finite 𝕜 (Set.finite_range u)
    refine IsGFinite.of_forall_apply_mem (W := Submodule.span 𝕜 (Set.range u)) fun g ↦ ?_
    rw [h]
    exact sum_mem fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · obtain ⟨ι, _, c, u, hc, h⟩ := h v
    simp only [h, map_sum, map_smul, smul_eq_mul]
    fun_prop

namespace IsContinuousGFinite

/-- The tensor product of continuous locally finite representations is continuous and locally
finite. -/
theorem tprod (hρ : ρ.IsContinuousGFinite) (hσ : σ.IsContinuousGFinite) :
    (ρ.tprod σ).IsContinuousGFinite := by
  refine isContinuousGFinite_iff_exists_sum.2 fun z ↦ ?_
  induction z with
  | add x y hx hy =>
    obtain ⟨ι, _, c, u, hc, h⟩ := hx
    obtain ⟨κ, _, d, w, hd, h'⟩ := hy
    exact ⟨ι ⊕ κ, inferInstance, Sum.elim c d, Sum.elim u w, by simp [hc, hd], fun g ↦ by
      rw [map_add, h, h']; simp⟩
  | tmul v w =>
    obtain ⟨ι, _, c, u, hc, h⟩ := isContinuousGFinite_iff_exists_sum.1 hρ v
    obtain ⟨κ, _, d, w, hd, h'⟩ := isContinuousGFinite_iff_exists_sum.1 hσ w
    refine ⟨ι × κ, inferInstance, fun i g ↦ c i.1 g * d i.2 g, fun i ↦ u i.1 ⊗ₜ w i.2,
      fun i ↦ (hc _).mul (hd _), fun g ↦ ?_⟩
    rw [tprod_apply, TensorProduct.map_tmul, h, h', TensorProduct.sum_tmul, Fintype.sum_prod_type]
    simp only [TensorProduct.tmul_sum, TensorProduct.smul_tmul_smul]

/-- The representation on the symmetric algebra induced by a continuous locally finite
representation is continuous and locally finite. -/
theorem symmetricAlgebra (hρ : ρ.IsContinuousGFinite) :
    ρ.symmetricAlgebra.IsContinuousGFinite := by
  refine isContinuousGFinite_iff_exists_sum.2 fun p ↦ ?_
  induction p using SymmetricAlgebra.induction with
  | algebraMap r => exact ⟨Unit, inferInstance, fun _ _ ↦ 1, fun _ ↦ algebraMap 𝕜 _ r,
      fun _ ↦ continuous_const, fun g ↦ by simp⟩
  | ι v =>
    obtain ⟨ι, _, c, u, hc, h⟩ := isContinuousGFinite_iff_exists_sum.1 hρ v
    exact ⟨ι, inferInstance, c, fun i ↦ SymmetricAlgebra.ι 𝕜 V (u i), hc, fun g ↦ by simp [h]⟩
  | mul x y hx hy =>
    obtain ⟨ι, _, c, u, hc, h⟩ := hx
    obtain ⟨κ, _, d, w, hd, h'⟩ := hy
    refine ⟨ι × κ, inferInstance, fun i g ↦ c i.1 g * d i.2 g, fun i ↦ u i.1 * w i.2,
      fun i ↦ (hc _).mul (hd _), fun g ↦ ?_⟩
    rw [symmetricAlgebra_apply, map_mul, ← symmetricAlgebra_apply, ← symmetricAlgebra_apply, h, h',
      Finset.sum_mul_sum, Fintype.sum_prod_type]
    simp only [smul_mul_smul_comm]
  | add x y hx hy =>
    obtain ⟨ι, _, c, u, hc, h⟩ := hx
    obtain ⟨κ, _, d, w, hd, h'⟩ := hy
    exact ⟨ι ⊕ κ, inferInstance, Sum.elim c d, Sum.elim u w, by simp [hc, hd], fun g ↦ by
      rw [map_add, h, h']; simp⟩

end IsContinuousGFinite

end Representation
