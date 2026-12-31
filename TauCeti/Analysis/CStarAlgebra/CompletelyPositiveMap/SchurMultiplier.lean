/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.CompletelyPositiveMap.Order
public import TauCeti.Analysis.InnerProductSpace.TensorProduct.Completion.HilbertSum
public import TauCeti.Analysis.InnerProductSpace.UltraweakTopology
public import TauCeti.Analysis.Normed.Lp.MapCLM
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Basic
import TauCeti.Analysis.InnerProductSpace.TensorProduct.Ultraweak

/-!
# Schur multipliers with Gram kernels

Fix a Hilbert basis `e` of `H` indexed by `ι` and a bounded family of vectors `η : ι → K` in a
second Hilbert space. The **Schur multiplier** of the Gram kernel `(i, j) ↦ ⟪η i, η j⟫` multiplies
the matrix entries of an operator on `H` by the kernel:
`⟪e i, m(x) (e j)⟫ = ⟪η i, η j⟫ * ⟪e i, x (e j)⟫`.
It is a completely positive map on `B(H)`, because it has the Stinespring form
`m(x) = V† (1 ⊗ x) V` for the column operator `V : H → K ⊗̂ H` sending `e i` to `η i ⊗ e i`.
When every `η i` is a unit vector, `V` is an isometry and `m` is unital.

Schur multipliers by positive-definite kernels are the device behind Fourier multipliers on group
von Neumann algebras: for a positive-definite function `φ = ⟪ξ, π(·) ξ⟫` on a group, the kernel
`φ (g * h⁻¹)` is the Gram kernel of the vectors `π h⁻¹ ξ`.

## Main declarations

* `HilbertBasis.schurColumn`: the column operator `e i ↦ η i ⊗ e i`.
* `HilbertBasis.schurMultiplier`: the Schur multiplier as a completely positive map.
* `HilbertBasis.inner_schurMultiplier_apply`: its matrix entries.
* `HilbertBasis.schurMultiplier_one`: it is unital for a family of unit vectors.
* `HilbertBasis.tendsto_schurMultiplier_apply_of_monotone`: it is normal, preserving strong limits
  of monotone nets.

## References

* V. Paulsen, *Completely Bounded Maps and Operator Algebras*, Cambridge Studies in Advanced
  Mathematics 78, 2002, Chapter 8 (Schur products and Grothendieck's characterization).
* N. P. Brown and N. Ozawa, *C⋆-algebras and finite-dimensional approximations*, Graduate Studies
  in Mathematics 88, 2008, Theorem D.3.
-/

public section

noncomputable section

open UniformSpace TensorProduct
open scoped InnerProductSpace lp CStarAlgebra

namespace HilbertBasis

variable {ι H K : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  (e : HilbertBasis ι ℂ H) (η : ι → K) (hη : BddAbove (Set.range fun i ↦ ‖η i‖))

include hη in
/-- The norms of the operators `c ↦ c • η i` are bounded by `⨆ i, ‖η i‖`. -/
private theorem norm_toSpanSingleton_le_iSup (i : ι) :
    ‖ContinuousLinearMap.toSpanSingleton ℂ (η i)‖ ≤ ⨆ i, ‖η i‖ := by
  rw [ContinuousLinearMap.norm_toSpanSingleton]
  exact le_ciSup hη i

variable [CompleteSpace K]

/-- The **column operator** `H → K ⊗̂ H` of a bounded family `η` relative to a Hilbert basis `e`
of `H`: it sends `e i` to `η i ⊗ e i`. -/
def schurColumn : H →L[ℂ] Completion (K ⊗[ℂ] H) :=
  ((e.tensorCompletionEquiv K).symm.toContinuousLinearEquiv : ℓ²(ι, K) →L[ℂ] _) ∘L
    lp.mapCLM 2 (fun i ↦ ContinuousLinearMap.toSpanSingleton ℂ (η i))
      (Real.iSup_nonneg fun _ ↦ norm_nonneg _) (norm_toSpanSingleton_le_iSup η hη) ∘L
    (e.repr.toContinuousLinearEquiv : H →L[ℂ] ℓ²(ι, ℂ))

/-- The column operator sends the basis vector `e i` to `η i ⊗ e i`. -/
@[simp]
theorem schurColumn_apply_self (i : ι) :
    e.schurColumn η hη (e i) = (η i ⊗ₜ[ℂ] e i : K ⊗[ℂ] H) := by
  classical
  simp [schurColumn, HilbertBasis.repr_self]

variable [CompleteSpace H]

/-- The **Schur multiplier** of the Gram kernel `(i, j) ↦ ⟪η i, η j⟫` of a bounded family of
vectors, relative to a Hilbert basis `e` of `H`. It multiplies the matrix entries of an operator by
the kernel (`HilbertBasis.inner_schurMultiplier_apply`), and is completely positive because it is
the compression `x ↦ V† (1 ⊗ x) V` by the column operator `V = e.schurColumn η hη`. -/
def schurMultiplier : (H →L[ℂ] H) →CP (H →L[ℂ] H) :=
  (e.schurColumn η hη).conjAdjoint.comp
    (CompletelyPositiveMap.ofClass (ContinuousLinearMap.lTensorCompletionStarAlgHom ℂ K H))

/-- The Schur multiplier is the compression of `1 ⊗ x` by the column operator. -/
theorem schurMultiplier_apply (x : H →L[ℂ] H) :
    e.schurMultiplier η hη x =
      (e.schurColumn η hη).adjoint ∘L x.lTensorCompletion K ∘L e.schurColumn η hη := by
  simp [schurMultiplier]

/-- **Matrix entries of a Schur multiplier**: the Schur multiplier multiplies the `(i, j)` entry
of an operator by the Gram kernel `⟪η i, η j⟫`. -/
@[simp]
theorem inner_schurMultiplier_apply (x : H →L[ℂ] H) (i j : ι) :
    ⟪e i, e.schurMultiplier η hη x (e j)⟫_ℂ = ⟪η i, η j⟫_ℂ * ⟪e i, x (e j)⟫_ℂ := by
  rw [schurMultiplier_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right, schurColumn_apply_self, schurColumn_apply_self,
    ContinuousLinearMap.lTensorCompletion_tmul, Completion.inner_coe, inner_tmul]

/-- The Schur multiplier is determined by its matrix entries: an operator whose entries are those of
`x` multiplied by the Gram kernel is the Schur multiplier of `x`. -/
theorem eq_schurMultiplier_iff {x y : H →L[ℂ] H} :
    y = e.schurMultiplier η hη x ↔ ∀ i j, ⟪e i, y (e j)⟫_ℂ = ⟪η i, η j⟫_ℂ * ⟪e i, x (e j)⟫_ℂ := by
  refine ⟨fun h i j ↦ h ▸ e.inner_schurMultiplier_apply η hη x i j, fun h ↦ ?_⟩
  exact e.ext_inner_apply e fun i j ↦ by rw [h, inner_schurMultiplier_apply]

/-- For a family of unit vectors the Schur multiplier is unital. -/
theorem schurMultiplier_one (hη₁ : ∀ i, ‖η i‖ = 1) : e.schurMultiplier η hη 1 = 1 := by
  refine ((e.eq_schurMultiplier_iff η hη).2 fun i j ↦ ?_).symm
  rcases eq_or_ne i j with rfl | hij
  · simp [inner_self_eq_norm_sq_to_K, hη₁]
  · simp [e.orthonormal.2 hij]

open TauCeti.ContinuousLinearMapUltraweak in
/-- The Schur multiplier is ultraweakly continuous. -/
theorem continuous_ultraweakOfCLM_schurMultiplier :
    Continuous fun A : TauCeti.ContinuousLinearMapUltraweak ℂ H H ↦
      ofCLM (e.schurMultiplier η hη A.toCLM) := by
  simp_rw [schurMultiplier_apply]
  exact (continuous_postcomp _).comp ((continuous_precomp _).comp
    (continuous_lTensorCompletion (𝕜 := ℂ) K))

/-- **Normality of Schur multipliers.** The Schur multiplier sends a monotone net of operators
converging strongly to `T` to a net converging strongly to its value at `T`. -/
theorem tendsto_schurMultiplier_apply_of_monotone {α : Type*} [Preorder α] {f : α → H →L[ℂ] H}
    (hf : Monotone f) {T : H →L[ℂ] H} (hT : ∀ x, Filter.Tendsto (fun a ↦ f a x) Filter.atTop
      (nhds (T x))) (x : H) :
    Filter.Tendsto (fun a ↦ e.schurMultiplier η hη (f a) x) Filter.atTop
      (nhds (e.schurMultiplier η hη T x)) :=
  TauCeti.ContinuousLinearMapUltraweak.tendsto_map_apply_of_monotone
    (OrderHomClass.mono (e.schurMultiplier η hη))
    (e.continuous_ultraweakOfCLM_schurMultiplier η hη) hf hT x

end HilbertBasis
