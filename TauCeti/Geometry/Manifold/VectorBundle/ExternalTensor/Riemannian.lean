/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import TauCeti.Geometry.Manifold.VectorBundle.ExternalTensor.Complex
public import TauCeti.Geometry.Manifold.VectorBundle.ExternalTensor.Hermitian
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.LocalFrame
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Analysis.InnerProductSpace.Complex.Basic
import TauCeti.Analysis.Normed.Module.TensorProduct.FiniteDimension
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.Pullback.Riemannian
import TauCeti.Geometry.Manifold.VectorBundle.Section.Inner
import TauCeti.Geometry.Manifold.VectorBundle.TensorProduct.Hermitian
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

The same holds for the complex external tensor product of complex bundles over real manifolds,
with its real structure obtained by restricting scalars: if the Hermitian metrics of `V` and `W`
are `C^n`, in the sense that their real parts are `C^n` Riemannian metrics, so is the tensor
product Hermitian metric of `V ⊠ W`
(`TauCeti.ExternalTensor.isContMDiffRiemannianBundle_rclikeToReal`).
Indeed `V ⊠ W` is the tensor product of the pullbacks of `V` and `W` along the two projections, so
this follows from the result for tensor products of bundles over the same base
(`TauCeti.contMDiffOn_tensorProduct_localFrame_of_apply_tmul`).

## Main declarations

* `TauCeti.ExternalTensor.instIsContMDiffRiemannianBundle`: the tensor product of `C^n` fibre
  metrics is a `C^n` fibre metric on `V ⊠ W`.
* `TauCeti.ExternalTensor.isContMDiffRiemannianBundle_rclikeToReal`: the tensor product of `C^n`
  Hermitian metrics is a `C^n` Hermitian metric on the complex external tensor product `V ⊠ W`.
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
    rw [← Manifold.symmL_basis_eq_localFrame _, Trivialization.symmL_apply _ hq,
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

namespace TauCeti.ExternalTensor

variable {EM HM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
  {I : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  {EN HN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [TopologicalSpace HN]
  {J : ModelWithCorners ℝ EN HN} {N : Type*} [TopologicalSpace N] [ChartedSpace HN N]
  {n : ℕ∞ω}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℂ (V x)]
  [∀ x, FiniteDimensional ℂ (V x)] [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]
  [VectorBundle ℝ F V] [VectorBundle ℂ F V] [ContMDiffVectorBundle n F V I]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  {W : N → Type*} [∀ y, NormedAddCommGroup (W y)] [∀ y, InnerProductSpace ℂ (W y)]
  [∀ y, FiniteDimensional ℂ (W y)] [TopologicalSpace (TotalSpace G W)] [FiberBundle G W]
  [VectorBundle ℝ G W] [VectorBundle ℂ G W] [ContMDiffVectorBundle n G W J]

/-- **The Hermitian metric of a complex external tensor product is `C^n`.** If the Hermitian
metrics of complex bundles `V` over `M` and `W` over `N` are `C^n`, in the sense that their real
parts are `C^n` Riemannian metrics, then so is the tensor product metric
`⟪v ⊗ w, v' ⊗ w'⟫ = ⟪v, v'⟫ ⟪w, w'⟫` of the complex external tensor product `V ⊠ W` over `M × N`,
with the real structure of `V ⊠ W` obtained by restricting scalars. -/
theorem isContMDiffRiemannianBundle_rclikeToReal
    (hV : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (V x)
      IsContMDiffRiemannianBundle I n F V)
    (hW : letI := fun y ↦ InnerProductSpace.rclikeToReal ℂ (W y)
      IsContMDiffRiemannianBundle J n G W) :
    letI : ∀ p, Module ℝ (ExternalTensor ℂ V W p) := fun _ ↦ NormedSpace.toModule
    haveI : VectorBundle ℝ (ProjectiveTensor ℂ F G) (ExternalTensor ℂ V W) :=
      VectorBundle.restrictScalars ℝ ℂ _ _
    letI := fun p ↦ InnerProductSpace.rclikeToReal ℂ (ExternalTensor ℂ V W p)
    IsContMDiffRiemannianBundle (I.prod J) n (ProjectiveTensor ℂ F G) (ExternalTensor ℂ V W) := by
  let : ∀ p, Module ℝ (ExternalTensor ℂ V W p) := fun _ ↦ NormedSpace.toModule
  have : VectorBundle ℝ (ProjectiveTensor ℂ F G) (ExternalTensor ℂ V W) :=
    VectorBundle.restrictScalars ℝ ℂ _ _
  let := fun p ↦ InnerProductSpace.rclikeToReal ℂ (ExternalTensor ℂ V W p)
  have : ContMDiffVectorBundle n (ProjectiveTensor ℂ F G) (ExternalTensor ℂ V W) (I.prod J) :=
    ContMDiffVectorBundle.externalTensor_restrictScalars
  let := fun x ↦ InnerProductSpace.rclikeToReal ℂ (V x)
  let := fun y ↦ InnerProductSpace.rclikeToReal ℂ (W y)
  have := hV
  have := hW
  -- `V ⊠ W` is the complex tensor product of the pullbacks of `V` and `W` along the projections,
  -- whose metrics are `C^n`.
  have : IsContMDiffRiemannianBundle (I.prod J) n F ((ContinuousMap.fst : C(M × N, M)) *ᵖ V) :=
    Bundle.Pullback.isContMDiffRiemannianBundle (ContMDiffMap.fst : C^n⟮I.prod J, M × N; I, M⟯)
  have : IsContMDiffRiemannianBundle (I.prod J) n G ((ContinuousMap.snd : C(M × N, N)) *ᵖ W) :=
    Bundle.Pullback.isContMDiffRiemannianBundle (ContMDiffMap.snd : C^n⟮I.prod J, M × N; J, N⟯)
  refine isContMDiffRiemannianBundle_of_contMDiffOn_inner_localFrame
    (Complex.basisOneI.smulTower
      (ProjectiveTensor.basis (Module.finBasis ℂ F) (Module.finBasis ℂ G)))
    (contMDiffOn_tensorProduct_localFrame_of_apply_tmul
      (V := (ContinuousMap.fst : C(M × N, M)) *ᵖ V) (W := (ContinuousMap.snd : C(M × N, N)) *ᵖ W)
      (g := fun _ ↦ inner ℝ) (fun p v v' w w' ↦ ?_) _ _)
  -- The fibres of the pullbacks at `p` are `V p.1` and `W p.2` by definition, so this is
  -- `TauCeti.ExternalTensor.inner_tmul`.
  rw [inner_real_eq_re_inner ℂ, RCLike.re_eq_complex_re]
  exact congrArg Complex.re (inner_tmul (𝕜 := ℂ) (V := V) (W := W) v v' w w')

end TauCeti.ExternalTensor
