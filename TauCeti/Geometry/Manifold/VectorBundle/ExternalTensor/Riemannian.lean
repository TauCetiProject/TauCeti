/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import TauCeti.Geometry.Manifold.VectorBundle.ExternalTensor.Hermitian
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.Trivialization

/-!
# Smoothness of the fibre metric of an external tensor product

Let `V → M` and `W → N` be finite-rank real vector bundles whose fibres are inner product spaces.
The fibres `V x ⊗ W y` of the external tensor product `V ⊠ W` over `M × N`
(`TauCeti.ExternalTensor`) carry the tensor product inner product
`⟪v ⊗ w, v' ⊗ w'⟫ = ⟪v, v'⟫ ⟪w, w'⟫` (`TauCeti.ExternalTensor.instInnerProductSpace`). This file
shows that this fibre metric is `C^n` when the metrics of `V` and `W` are
(`TauCeti.ExternalTensor.instIsContMDiffRiemannianBundle`), so that `V ⊠ W` is a `C^n` Riemannian
vector bundle. It is the metric for which the external tensor product of metric connections is
metric (`CovariantDerivative.IsMetricCompatible.externalTensor`).

Over the base set of the trivialization of `V ⊠ W` induced by trivializations `t` of `V` and `t'`
of `W`, the local frame of `V ⊠ W` in the basis `(bᵢ ⊗ cⱼ)` of the model fibre consists of the pure
tensors `t⁻¹ bᵢ ⊗ t'⁻¹ cⱼ`. The inner product of two of them is
`⟪t⁻¹ bᵢ, t⁻¹ bₖ⟫(x) ⟪t'⁻¹ cⱼ, t'⁻¹ cₗ⟫(y)`, a product of a `C^n` function of `x` and a `C^n`
function of `y`, and a field of bilinear forms whose values on pairs of local-frame vectors are
`C^n` is `C^n` (`TauCeti.isContMDiffRiemannianBundle_of_contMDiffOn_inner_localFrame`).

## Main declarations

* `TauCeti.ExternalTensor.instIsContMDiffRiemannianBundle`: the tensor product of `C^n` fibre
  metrics is a `C^n` fibre metric on `V ⊠ W`.
-/

public section

noncomputable section

open Bundle Set
open scoped Manifold ContDiff TensorProduct InnerProductSpace

namespace TauCeti.ExternalTensor

variable {EM HM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
  {I : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  {EN HN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [TopologicalSpace HN]
  {J : ModelWithCorners ℝ EN HN} {N : Type*} [TopologicalSpace N] [ChartedSpace HN N]
  {n : ℕ∞ω}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [∀ x, FiniteDimensional ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle n F V I]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {W : N → Type*} [∀ y, NormedAddCommGroup (W y)] [∀ y, InnerProductSpace ℝ (W y)]
  [∀ y, FiniteDimensional ℝ (W y)]
  [TopologicalSpace (TotalSpace G W)] [FiberBundle G W] [VectorBundle ℝ G W]
  [ContMDiffVectorBundle n G W J]

/-- **The fibre metric of `V ⊠ W` is `C^n`.** If the fibre metrics of `V` and `W` are `C^n`, so is
the tensor product metric `⟪v ⊗ w, v' ⊗ w'⟫ = ⟪v, v'⟫ ⟪w, w'⟫` on the fibres of the external tensor
product `V ⊠ W`. -/
instance instIsContMDiffRiemannianBundle [IsContMDiffRiemannianBundle I n F V]
    [IsContMDiffRiemannianBundle J n G W] :
    IsContMDiffRiemannianBundle (I.prod J) n (ProjectiveTensor ℝ F G) (ExternalTensor ℝ V W) := by
  let b := Module.finBasis ℝ F
  let c := Module.finBasis ℝ G
  refine isContMDiffRiemannianBundle_of_contMDiffOn_inner_localFrame (ProjectiveTensor.basis b c)
    fun p k l ↦ ?_
  let t := trivializationAt F V p.1
  let t' := trivializationAt G W p.2
  have he : trivializationAt (ProjectiveTensor ℝ F G) (ExternalTensor ℝ V W) p =
      t.externalTensor ℝ t' := trivializationAt_eq p
  have hbase : (trivializationAt (ProjectiveTensor ℝ F G) (ExternalTensor ℝ V W) p).baseSet =
      t.baseSet ×ˢ t'.baseSet := by
    rw [he, Trivialization.baseSet_externalTensor]
  -- On the base set the frame vectors are pure tensors of frame vectors of `V` and `W`, so their
  -- inner products are products of inner products of frame vectors of the factors.
  have hframe (k : Fin (Module.finrank ℝ F) × Fin (Module.finrank ℝ G)) {q : M × N}
      (hq : q ∈ (trivializationAt (ProjectiveTensor ℝ F G) (ExternalTensor ℝ V W) p).baseSet) :
      (trivializationAt (ProjectiveTensor ℝ F G) (ExternalTensor ℝ V W) p).localFrame
        (ProjectiveTensor.basis b c) k q = t.symm q.1 (b k.1) ⊗ₜ t'.symm q.2 (c k.2) := by
    have hq' : q ∈ t.baseSet ×ˢ t'.baseSet := hbase ▸ hq
    rw [← Manifold.symmL_basis_eq_localFrame _ hq, Trivialization.symmL_apply _ hq,
      ProjectiveTensor.basis_apply, he, Trivialization.externalTensor_symm_apply_tmul hq']
    -- The two sides are the same pure tensor, read in `V q.1 ⊗ W q.2` and in the fibre of the
    -- pullbacks of `V` and `W` along the projections, which are these spaces by definition.
    rfl
  have hmaps₁ : MapsTo Prod.fst
      (trivializationAt (ProjectiveTensor ℝ F G) (ExternalTensor ℝ V W) p).baseSet t.baseSet :=
    fun q hq ↦ (hbase ▸ hq).1
  have hmaps₂ : MapsTo Prod.snd
      (trivializationAt (ProjectiveTensor ℝ F G) (ExternalTensor ℝ V W) p).baseSet t'.baseSet :=
    fun q hq ↦ (hbase ▸ hq).2
  -- Vectors with constant coordinates in a trivialization are `C^n` on its base set.
  have h₁ := (Manifold.contMDiffOn_symm_baseSet (I := I) (e := t) (n := n) (b k.1)).inner_bundle
    (Manifold.contMDiffOn_symm_baseSet (e := t) (b l.1))
  have h₂ := (Manifold.contMDiffOn_symm_baseSet (I := J) (e := t') (n := n) (c k.2)).inner_bundle
    (Manifold.contMDiffOn_symm_baseSet (e := t') (c l.2))
  refine ((h₁.comp contMDiffOn_fst hmaps₁).mul (h₂.comp contMDiffOn_snd hmaps₂)).congr
    fun q hq ↦ ?_
  rw [Pi.mul_apply, Function.comp_apply, Function.comp_apply, hframe k hq, hframe l hq]
  -- This is `inner_tmul` for the pure tensors in `V q.1 ⊗ W q.2`, which is the fibre of `V ⊠ W`.
  exact inner_tmul ..

end TauCeti.ExternalTensor
