/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Tower.LimitTopology
public import TauCeti.Algebra.Category.ModuleCat.Tower.TensorProduct
public import TauCeti.Topology.Algebra.Module.ContractionTopology

/-!
# Finite free coefficient extension of a limit with topological stages

Let `F` be a tower of `R`-modules whose stages carry topologies, and let `M` be an `R`-module.
Give `M ⊗[R] F_n` and `M ⊗[R] lim F` their contraction topologies
(`TauCeti.contractionTopology`, installed as a local instance in the statements below), and
give the limits the product-subspace topologies of `ModuleTower.limWithTopology`. The canonical
comparison `M ⊗[R] lim F → lim (M ⊗[R] F_n)` of `ModuleTower.lTensorLim` is then continuous,
and for a finite free coefficient module `M` it is a homeomorphism
(`TauCeti.ModuleTower.lTensorLimWithTopologyEquiv`). No compactness,
completeness or continuity of the transitions is needed.

So, for instance, extending the coefficients of a compact inverse limit of `ℤ_[p]`-modules along
a finite free ring extension `ℤ_[p] → O` may be done either before or after passing to the limit,
with the same topology.

## Main definitions

* `TauCeti.ModuleTower.lTensorLimWithTopology`: the comparison map on product-subspace limits.
* `TauCeti.ModuleTower.lTensorLimWithTopologyEquiv`: for finite free coefficients, the comparison
  as a continuous linear equivalence.
* `TauCeti.ModuleTower.lTensorLimWithTopologyOfFamily`: for finite free coefficients, the element
  of `M ⊗[R] lim F` with prescribed compatible images in the stages `M ⊗[R] F_n`.

## Main results

* `TauCeti.ModuleTower.lTensor_limWithTopology_ext`: for finite free coefficients, elements of
  `M ⊗[R] lim F` are determined by their images in the stages.
* `TauCeti.ModuleTower.continuous_lTensor_limWithTopology_iff`: for finite free coefficients, a
  map into `M ⊗[R] lim F` is continuous exactly when its images in the stages are.
-/

public section

noncomputable section

namespace TauCeti.ModuleTower

open CategoryTheory Opposite TensorProduct

universe u v

variable {R : Type u} [CommRing R] (F : ModuleTower.{v} R)
  [∀ n, TopologicalSpace (F.obj (op n))] (M : Type v) [AddCommGroup M] [Module R M]

attribute [local instance] contractionTopology

/-- The tensor-limit comparison on the product-subspace limits, as a continuous linear map for
the contraction topologies: a tensor `m ⊗ x` goes to the compatible family `(m ⊗ x_n)`. -/
def lTensorLimWithTopology : M ⊗[R] F.limWithTopology →L[R] (F.lTensor M).limWithTopology :=
  (F.lTensor M).limWithTopologyLift
    (fun n ↦ ⟨(F.limWithTopologyπ n).toLinearMap.lTensor M,
      continuous_lTensor_contractionTopology (F.limWithTopologyπ n).continuous⟩)
    fun n ↦ by
      simp only [lTensor_transition, ← LinearMap.lTensor_comp, transition_comp_limWithTopologyπ]

/-- The level-`n` coordinate of the comparison is the tensor product of the level-`n`
projection with `M`. -/
@[simp]
theorem limWithTopologyπ_lTensorLimWithTopology (n : ℕ) (x : M ⊗[R] F.limWithTopology) :
    (F.lTensor M).limWithTopologyπ n (F.lTensorLimWithTopology M x) =
      (F.limWithTopologyπ n).toLinearMap.lTensor M x :=
  (F.lTensor M).limWithTopologyπ_limWithTopologyLift_apply _ _ n x

/-- On product-subspace limits, the comparison is the algebraic comparison `lTensorLim`. -/
theorem lTensorLimWithTopology_eq :
    ⇑(F.lTensorLimWithTopology M) =
      LinearEquiv.ofEq _ _ (F.lTensor M).limWithTopology_def.symm ∘ F.lTensorLim M ∘
        (LinearEquiv.ofEq _ _ F.limWithTopology_def).lTensor M := by
  ext x : 1
  refine (F.lTensor M).limWithTopology_ext fun n ↦ ?_
  have h : (F.limπ n ∘ₗ (LinearEquiv.ofEq _ _ F.limWithTopology_def).toLinearMap) =
      (F.limWithTopologyπ n).toLinearMap := by
    ext y
    simp [limπ_apply, limWithTopologyπ_apply]
  rw [limWithTopologyπ_lTensorLimWithTopology, ← h, LinearMap.lTensor_comp]
  -- Unfold both coordinates; the sides then differ only in tensoring `ofEq` as a linear map or
  -- as a linear equivalence.
  simp only [Function.comp_apply, limWithTopologyπ_apply (F := F.lTensor M),
    LinearEquiv.coe_ofEq_apply, coe_lTensorLim_apply, LinearMap.comp_apply,
    ← LinearEquiv.coe_lTensor, LinearEquiv.coe_toLinearMap]

/-- The images of an element of `M ⊗[R] lim F` in the stages are compatible under the
transitions tensored with `M`. -/
@[simp]
theorem lTensor_transition_lTensor_limWithTopologyπ_succ (n : ℕ) (x : M ⊗[R] F.limWithTopology) :
    (F.transition n).lTensor M ((F.limWithTopologyπ (n + 1)).toLinearMap.lTensor M x) =
      (F.limWithTopologyπ n).toLinearMap.lTensor M x := by
  rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, transition_comp_limWithTopologyπ]

variable [Module.Free R M] [Module.Finite R M]

/-- For a finite free coefficient module, the comparison on product-subspace limits is
bijective. -/
theorem lTensorLimWithTopology_bijective : Function.Bijective (F.lTensorLimWithTopology M) := by
  rw [lTensorLimWithTopology_eq]
  exact (LinearEquiv.bijective _).comp
    ((F.lTensorLim_bijective_of_basis M (Module.Free.chooseBasis R M)).comp
      (LinearEquiv.bijective _))

/-- The inverse of the bijective comparison is characterized by its coordinates in each
stage. -/
private theorem lTensor_limWithTopologyπ_ofBijective_symm (n : ℕ)
    (y : (F.lTensor M).limWithTopology) :
    (F.limWithTopologyπ n).toLinearMap.lTensor M
        ((LinearEquiv.ofBijective (F.lTensorLimWithTopology M).toLinearMap
          (F.lTensorLimWithTopology_bijective M)).symm y) =
      (F.lTensor M).limWithTopologyπ n y := by
  rw [← limWithTopologyπ_lTensorLimWithTopology]
  exact congrArg _ (LinearEquiv.apply_ofBijective_symm_apply _ y)

/-- **Finite free coefficient extension commutes with limits, topologically.** For a finite free
coefficient module `M`, the comparison `M ⊗[R] lim F → lim (M ⊗[R] F_n)` is a continuous linear
equivalence for the contraction topologies and the product-subspace limit topologies. -/
def lTensorLimWithTopologyEquiv :
    M ⊗[R] F.limWithTopology ≃L[R] (F.lTensor M).limWithTopology where
  toLinearEquiv := .ofBijective (F.lTensorLimWithTopology M).toLinearMap
    (F.lTensorLimWithTopology_bijective M)
  continuous_toFun := (F.lTensorLimWithTopology M).continuous
  continuous_invFun := by
    refine continuous_contractionTopology_iff.mpr fun φ ↦
      F.continuous_limWithTopology_iff.mpr fun n ↦ ?_
    refine ((continuous_contraction φ).comp ((F.lTensor M).limWithTopologyπ n).continuous).congr
      fun y ↦ ?_
    rw [Function.comp_apply, LinearEquiv.invFun_eq_symm,
      ← lTensor_limWithTopologyπ_ofBijective_symm, ← LinearMap.lTensor_rTensor_comm,
      LinearMap.lid_lTensor_apply, ContinuousLinearMap.coe_coe]

/-- The forward map of the topological comparison is the comparison map. -/
@[simp]
theorem lTensorLimWithTopologyEquiv_apply (x : M ⊗[R] F.limWithTopology) :
    F.lTensorLimWithTopologyEquiv M x = F.lTensorLimWithTopology M x :=
  (rfl)

/-- The inverse comparison is characterized by its coordinates in each stage. -/
@[simp]
theorem lTensor_limWithTopologyπ_lTensorLimWithTopologyEquiv_symm (n : ℕ)
    (y : (F.lTensor M).limWithTopology) :
    (F.limWithTopologyπ n).toLinearMap.lTensor M ((F.lTensorLimWithTopologyEquiv M).symm y) =
      (F.lTensor M).limWithTopologyπ n y := by
  rw [← limWithTopologyπ_lTensorLimWithTopology, ← lTensorLimWithTopologyEquiv_apply,
    ContinuousLinearEquiv.apply_symm_apply]

/-- For finite free coefficients, two elements of `M ⊗[R] lim F` are equal when their images in
every stage `M ⊗[R] F_n` agree. -/
theorem lTensor_limWithTopology_ext {x y : M ⊗[R] F.limWithTopology}
    (h : ∀ n, (F.limWithTopologyπ n).toLinearMap.lTensor M x =
      (F.limWithTopologyπ n).toLinearMap.lTensor M y) : x = y :=
  (F.lTensorLimWithTopologyEquiv M).injective <| (F.lTensor M).limWithTopology_ext fun n ↦
    (F.limWithTopologyπ_lTensorLimWithTopology M n x).trans
      ((h n).trans (F.limWithTopologyπ_lTensorLimWithTopology M n y).symm)

/-- For finite free coefficients, a map into `M ⊗[R] lim F` is continuous exactly when its image
in every stage `M ⊗[R] F_n` is continuous. -/
theorem continuous_lTensor_limWithTopology_iff {X : Type*} [TopologicalSpace X]
    {f : X → M ⊗[R] F.limWithTopology} :
    Continuous f ↔ ∀ n, Continuous fun x ↦ (F.limWithTopologyπ n).toLinearMap.lTensor M (f x) := by
  refine ⟨fun hf n ↦
    (continuous_lTensor_contractionTopology (F.limWithTopologyπ n).continuous).comp hf, fun hf ↦ ?_⟩
  have hc : Continuous fun x ↦ F.lTensorLimWithTopologyEquiv M (f x) :=
    (F.lTensor M).continuous_limWithTopology_iff.mpr fun n ↦
      (hf n).congr fun x ↦ (F.limWithTopologyπ_lTensorLimWithTopology M n (f x)).symm
  exact ((F.lTensorLimWithTopologyEquiv M).symm.continuous.comp hc).congr fun x ↦
    (F.lTensorLimWithTopologyEquiv M).symm_apply_apply (f x)

/-- For finite free coefficients, a family of elements of the stages `M ⊗[R] F_n`, compatible
under the transitions tensored with `M`, gives an element of `M ⊗[R] lim F`. -/
def lTensorLimWithTopologyOfFamily (u : ∀ n, M ⊗[R] F.obj (op n))
    (hu : ∀ n, (F.transition n).lTensor M (u (n + 1)) = u n) : M ⊗[R] F.limWithTopology :=
  (F.lTensorLimWithTopologyEquiv M).symm <|
    (F.lTensor M).limWithTopologyOfFamily u fun n ↦ by rw [lTensor_transition, hu]

/-- The element built from a compatible family has that family as its images in the stages. -/
@[simp]
theorem lTensor_limWithTopologyπ_lTensorLimWithTopologyOfFamily (u : ∀ n, M ⊗[R] F.obj (op n))
    (hu : ∀ n, (F.transition n).lTensor M (u (n + 1)) = u n) (n : ℕ) :
    (F.limWithTopologyπ n).toLinearMap.lTensor M (F.lTensorLimWithTopologyOfFamily M u hu) =
      u n := by
  rw [lTensorLimWithTopologyOfFamily, lTensor_limWithTopologyπ_lTensorLimWithTopologyEquiv_symm,
    limWithTopologyπ_limWithTopologyOfFamily]

/-- Every element of `M ⊗[R] lim F` is the element built from its images in the stages. -/
@[simp]
theorem lTensorLimWithTopologyOfFamily_lTensor_limWithTopologyπ (x : M ⊗[R] F.limWithTopology) :
    F.lTensorLimWithTopologyOfFamily M (fun n ↦ (F.limWithTopologyπ n).toLinearMap.lTensor M x)
      (fun n ↦ F.lTensor_transition_lTensor_limWithTopologyπ_succ M n x) = x :=
  F.lTensor_limWithTopology_ext M fun n ↦
    F.lTensor_limWithTopologyπ_lTensorLimWithTopologyOfFamily M _ _ n

end TauCeti.ModuleTower
