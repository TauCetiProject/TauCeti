/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongMap.Pullback
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.TensorProduct
public import TauCeti.Geometry.Manifold.VectorBundle.ExternalTensor.Basic

/-!
# The connection on an external tensor product

Let `∇¹` be a connection on a vector bundle `V` over `M` and `∇²` one on a vector bundle `W` over
`N`. The external tensor product `V ⊠ W` over `M × N` (`TauCeti.ExternalTensor`) is the tensor
product of the pullbacks of `V` and `W` along the two projections, so the pullbacks of `∇¹` and
`∇²` (`CovariantDerivative.pullback`) induce a connection on it
(`CovariantDerivative.tensorProduct`): the **external tensor product connection**
`∇¹ ⊠ ∇² = ∇¹ ⊗ 1 + 1 ⊗ ∇²` (`CovariantDerivative.externalTensor`). On the section
`(x, y) ↦ s x ⊗ t y` it is given by the Leibniz rule

`(∇¹ ⊠ ∇²)_(u, v) (s ⊗ t) = ∇¹_u s ⊗ t + s ⊗ ∇²_v t`

(`CovariantDerivative.externalTensor_tmul_apply`): the first factor is differentiated only along
`M` and the second only along `N` (`CovariantDerivative.externalTensor_tmul_apply_mk_zero`,
`CovariantDerivative.externalTensor_tmul_apply_zero_mk`), and this Leibniz rule characterizes it
among the connections on `V ⊠ W` (`CovariantDerivative.eq_externalTensor`), by comparison on the
local frame `eᵢ ⊗ fⱼ` induced by local frames of `V` and `W`. Smooth connections give a smooth
external tensor product connection
(`CovariantDerivative.instContMDiffCovariantDerivativeExternalTensor`), since the pullback of a
smooth connection along a smooth map is smooth
(`CovariantDerivative.contMDiffCovariantDerivative_pullback`).

This is the connection on `V ⊠ W` used to build the Laplacian of an external product of elliptic
operators, whose rough Laplacian is the sum of the rough Laplacians of the factors.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer GTM 176 (2018), Chapter 4
  (induced connections on tensor bundles and the product rule).
* M. F. Atiyah, I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968), §9
  (the external product of elliptic operators).
-/

public section

open Bundle TauCeti
open scoped Manifold ContDiff TensorProduct Topology

noncomputable section

namespace CovariantDerivative

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners 𝕜 E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul 𝕜 (V x)]
  [FiberBundle F V] [VectorBundle 𝕜 F V] [ContMDiffVectorBundle 1 F V I]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G] [FiniteDimensional 𝕜 G]
  {W : N → Type*} [TopologicalSpace (TotalSpace G W)]
  [∀ y, AddCommGroup (W y)] [∀ y, Module 𝕜 (W y)]
  [∀ y, TopologicalSpace (W y)] [∀ y, IsTopologicalAddGroup (W y)]
  [∀ y, ContinuousSMul 𝕜 (W y)]
  [FiberBundle G W] [VectorBundle 𝕜 G W] [ContMDiffVectorBundle 1 G W J]
  (cov₁ : CovariantDerivative I F V) (cov₂ : CovariantDerivative J G W)

/-- The **external tensor product** `∇¹ ⊠ ∇²` of a connection `∇¹` on `V` over `M` and a
connection `∇²` on `W` over `N`: the connection on `V ⊠ W` over `M × N` induced on the tensor
product of the pullbacks of `V` and `W` along the projections by the pullbacks of `∇¹` and `∇²`.
It is characterized by the Leibniz rule `externalTensor_tmul_apply`. -/
def externalTensor :
    CovariantDerivative (I.prod J) (ProjectiveTensor 𝕜 F G) (ExternalTensor 𝕜 V W) :=
  (cov₁.pullback ContinuousMap.fst).tensorProduct (cov₂.pullback ContinuousMap.snd)

/-- The external tensor product connection is the tensor product of the pullbacks of the two
connections along the projections. -/
theorem externalTensor_def :
    cov₁.externalTensor cov₂ =
      (cov₁.pullback ContinuousMap.fst).tensorProduct (cov₂.pullback ContinuousMap.snd) :=
  (rfl)

/-- **The Leibniz rule for the external tensor product connection**: on the section
`(x, y) ↦ s x ⊗ t y`, with `s` and `t` differentiable at `p.1` and `p.2`,
`(∇¹ ⊠ ∇²)_v (s ⊗ t) = ∇¹_{v.1} s ⊗ t + s ⊗ ∇²_{v.2} t`. -/
theorem externalTensor_tmul_apply {s : Π x : M, V x} {t : Π y : N, W y} {p : M × N}
    (hs : MDiffAt (T% s) p.1) (ht : MDiffAt (T% t) p.2) (v : TangentSpace (I.prod J) p) :
    cov₁.externalTensor cov₂ (fun q ↦ (s q.1 ⊗ₜ[𝕜] t q.2 : ExternalTensor 𝕜 V W q)) p v =
      (cov₁ s p.1 v.1 ⊗ₜ[𝕜] t p.2 : ExternalTensor 𝕜 V W p) +
        (s p.1 ⊗ₜ[𝕜] cov₂ t p.2 v.2 : ExternalTensor 𝕜 V W p) := by
  -- The factors `q ↦ s q.1` and `q ↦ t q.2` are the pullbacks of `s` and `t` along the
  -- projections, which the pullback connections differentiate along `v.1` and `v.2`. The tangent
  -- space `TangentSpace (I.prod J) p` is the product of those of the factors only after
  -- unfolding, so evaluating `∇s ∘ pr₁` at `v` is closed by `rfl`.
  have h₁ : cov₁.pullback (J := I.prod J) ContinuousMap.fst (fun q ↦ s q.1) p v =
      cov₁ s p.1 v.1 := by
    rw [← show (cov₁ s p.1).comp (mfderiv (I.prod J) I Prod.fst p) v = cov₁ s p.1 v.1 by
      rw [mfderiv_fst]; rfl]
    exact congrArg (fun L ↦ L v)
      (cov₁.pullback_apply_comp (J := I.prod J) ContinuousMap.fst mdifferentiableAt_fst hs)
  have h₂ : cov₂.pullback (J := I.prod J) ContinuousMap.snd (fun q ↦ t q.2) p v =
      cov₂ t p.2 v.2 := by
    rw [← show (cov₂ t p.2).comp (mfderiv (I.prod J) J Prod.snd p) v = cov₂ t p.2 v.2 by
      rw [mfderiv_snd]; rfl]
    exact congrArg (fun L ↦ L v)
      (cov₂.pullback_apply_comp (J := I.prod J) ContinuousMap.snd mdifferentiableAt_snd ht)
  rw [externalTensor_def, tensorProduct_tmul_apply _ _
      (Manifold.mdifferentiableAt_pullback_of_mdifferentiableAt ContinuousMap.fst
        (hs.comp p mdifferentiableAt_fst))
      (Manifold.mdifferentiableAt_pullback_of_mdifferentiableAt ContinuousMap.snd
        (ht.comp p mdifferentiableAt_snd)) v, h₁, h₂]

/-- Along a tangent vector `(v, 0)` of the first factor, the external tensor product connection
differentiates only the first factor: `(∇¹ ⊠ ∇²)_(v, 0) (s ⊗ t) = ∇¹_v s ⊗ t`. -/
theorem externalTensor_tmul_apply_mk_zero {s : Π x : M, V x} {t : Π y : N, W y} {p : M × N}
    (hs : MDiffAt (T% s) p.1) (ht : MDiffAt (T% t) p.2) (v : TangentSpace I p.1) :
    cov₁.externalTensor cov₂ (fun q ↦ (s q.1 ⊗ₜ[𝕜] t q.2 : ExternalTensor 𝕜 V W q)) p
        ((v, 0) : TangentSpace I p.1 × TangentSpace J p.2) =
      (cov₁ s p.1 v ⊗ₜ[𝕜] t p.2 : ExternalTensor 𝕜 V W p) := by
  rw [cov₁.externalTensor_tmul_apply cov₂ hs ht
      ((v, 0) : TangentSpace I p.1 × TangentSpace J p.2), map_zero, ExternalTensor.tmul_zero,
    add_zero]

/-- Along a tangent vector `(0, v)` of the second factor, the external tensor product connection
differentiates only the second factor: `(∇¹ ⊠ ∇²)_(0, v) (s ⊗ t) = s ⊗ ∇²_v t`. -/
theorem externalTensor_tmul_apply_zero_mk {s : Π x : M, V x} {t : Π y : N, W y} {p : M × N}
    (hs : MDiffAt (T% s) p.1) (ht : MDiffAt (T% t) p.2) (v : TangentSpace J p.2) :
    cov₁.externalTensor cov₂ (fun q ↦ (s q.1 ⊗ₜ[𝕜] t q.2 : ExternalTensor 𝕜 V W q)) p
        ((0, v) : TangentSpace I p.1 × TangentSpace J p.2) =
      (s p.1 ⊗ₜ[𝕜] cov₂ t p.2 v : ExternalTensor 𝕜 V W p) := by
  rw [cov₁.externalTensor_tmul_apply cov₂ hs ht
      ((0, v) : TangentSpace I p.1 × TangentSpace J p.2), map_zero, ExternalTensor.zero_tmul,
    zero_add]

/-- At a section that is not differentiable at `p`, the external tensor product connection
vanishes. -/
@[simp] theorem externalTensor_eq_zero_of_not_mdifferentiableAt
    {σ : Π q : M × N, ExternalTensor 𝕜 V W q} {p : M × N}
    (hσ : ¬ MDifferentiableAt (I.prod J) ((I.prod J).prod 𝓘(𝕜, ProjectiveTensor 𝕜 F G))
      (fun q ↦ TotalSpace.mk' (ProjectiveTensor 𝕜 F G) (E := ExternalTensor 𝕜 V W) q (σ q)) p) :
    cov₁.externalTensor cov₂ σ p = 0 := by
  rw [externalTensor_def]
  exact tensorProduct_eq_zero_of_not_mdifferentiableAt _ _ hσ

/-- **The Leibniz rule characterizes the external tensor product connection** at a point. If a
connection on `V ⊠ W` differentiates the sections `(x, y) ↦ s x ⊗ t y`, with `s` and `t`
differentiable at `p.1` and `p.2`, by `∇_v (s ⊗ t) = ∇¹_{v.1} s ⊗ t + s ⊗ ∇²_{v.2} t`, then it
agrees at `p` with `∇¹ ⊠ ∇²` on every section differentiable at `p`. -/
theorem eq_externalTensor_apply
    {cov : CovariantDerivative (I.prod J) (ProjectiveTensor 𝕜 F G) (ExternalTensor 𝕜 V W)}
    {p : M × N}
    (h : ∀ (s : Π x : M, V x) (t : Π y : N, W y), MDiffAt (T% s) p.1 → MDiffAt (T% t) p.2 →
      ∀ v : TangentSpace (I.prod J) p,
        cov (fun q ↦ (s q.1 ⊗ₜ[𝕜] t q.2 : ExternalTensor 𝕜 V W q)) p v =
          (cov₁ s p.1 v.1 ⊗ₜ[𝕜] t p.2 : ExternalTensor 𝕜 V W p) +
            (s p.1 ⊗ₜ[𝕜] cov₂ t p.2 v.2 : ExternalTensor 𝕜 V W p))
    {σ : Π q : M × N, ExternalTensor 𝕜 V W q}
    (hσ : MDifferentiableAt (I.prod J) ((I.prod J).prod 𝓘(𝕜, ProjectiveTensor 𝕜 F G))
      (fun q ↦ TotalSpace.mk' (ProjectiveTensor 𝕜 F G) (E := ExternalTensor 𝕜 V W) q (σ q)) p) :
    cov σ p = cov₁.externalTensor cov₂ σ p := by
  -- Compare the two on the frame `eᵢ ⊗ fⱼ` induced by the trivializations of `V` and `W` at `p`.
  set e := trivializationAt F V p.1
  set e' := trivializationAt G W p.2
  set b₁ := Module.finBasis 𝕜 F
  set b₂ := Module.finBasis 𝕜 G
  have hp : p ∈ e.baseSet ×ˢ e'.baseSet :=
    ⟨mem_baseSet_trivializationAt F V p.1, mem_baseSet_trivializationAt G W p.2⟩
  have hp' : p ∈ (e.externalTensor 𝕜 e').baseSet := by
    rwa [Trivialization.baseSet_externalTensor]
  refine TauCeti.Manifold.covariantDerivative_eq_of_localFrame_eq (ProjectiveTensor.basis b₁ b₂)
    (e := e.externalTensor 𝕜 e') cov.isCovariantDerivativeOn
    (cov₁.externalTensor cov₂).isCovariantDerivativeOn hp' (fun k ↦ ?_) hσ
  have hs : MDiffAt (T% (e.localFrame b₁ k.1)) p.1 :=
    (contMDiffAt_localFrame_of_mem (n := 1) e b₁ k.1 hp.1).mdifferentiableAt one_ne_zero
  have ht : MDiffAt (T% (e'.localFrame b₂ k.2)) p.2 :=
    (contMDiffAt_localFrame_of_mem (n := 1) e' b₂ k.2 hp.2).mdifferentiableAt one_ne_zero
  have hk := (contMDiffAt_localFrame_of_mem (n := 1) (I := I.prod J) _
    (ProjectiveTensor.basis b₁ b₂) k hp').mdifferentiableAt one_ne_zero
  -- Near `p` the frame vector `eᵢ ⊗ fⱼ` is the pure tensor of the frame sections, on which both
  -- connections follow the Leibniz rule.
  have heq : ∀ᶠ q in 𝓝 p,
      (e.externalTensor 𝕜 e').localFrame (ProjectiveTensor.basis b₁ b₂) k q =
        (e.localFrame b₁ k.1 q.1 ⊗ₜ[𝕜] e'.localFrame b₂ k.2 q.2 : ExternalTensor 𝕜 V W q) := by
    filter_upwards [(e.open_baseSet.prod e'.open_baseSet).mem_nhds hp] with q hq
    exact e.localFrame_externalTensor e' b₁ b₂ hq k
  rw [cov.isCovariantDerivativeOn.congr_of_eventuallyEq_of_mem hk heq,
    (cov₁.externalTensor cov₂).isCovariantDerivativeOn.congr_of_eventuallyEq_of_mem hk heq]
  ext v
  exact (h _ _ hs ht v).trans (cov₁.externalTensor_tmul_apply cov₂ hs ht v).symm

/-- **The Leibniz rule characterizes the external tensor product connection.** A connection on
`V ⊠ W` that differentiates the sections `(x, y) ↦ s x ⊗ t y` of differentiable `s` and `t` by
`∇_v (s ⊗ t) = ∇¹_{v.1} s ⊗ t + s ⊗ ∇²_{v.2} t` and vanishes on sections that are not differentiable
at the base point is `∇¹ ⊠ ∇²`. -/
theorem eq_externalTensor
    {cov : CovariantDerivative (I.prod J) (ProjectiveTensor 𝕜 F G) (ExternalTensor 𝕜 V W)}
    (h : ∀ (p : M × N) (s : Π x : M, V x) (t : Π y : N, W y), MDiffAt (T% s) p.1 →
      MDiffAt (T% t) p.2 → ∀ v : TangentSpace (I.prod J) p,
        cov (fun q ↦ (s q.1 ⊗ₜ[𝕜] t q.2 : ExternalTensor 𝕜 V W q)) p v =
          (cov₁ s p.1 v.1 ⊗ₜ[𝕜] t p.2 : ExternalTensor 𝕜 V W p) +
            (s p.1 ⊗ₜ[𝕜] cov₂ t p.2 v.2 : ExternalTensor 𝕜 V W p))
    (h₀ : ∀ (σ : Π q : M × N, ExternalTensor 𝕜 V W q) (p : M × N),
      ¬ MDifferentiableAt (I.prod J) ((I.prod J).prod 𝓘(𝕜, ProjectiveTensor 𝕜 F G))
        (fun q ↦ TotalSpace.mk' (ProjectiveTensor 𝕜 F G) (E := ExternalTensor 𝕜 V W) q (σ q)) p →
        cov σ p = 0) :
    cov = cov₁.externalTensor cov₂ := by
  ext σ p : 3
  by_cases hσ : MDifferentiableAt (I.prod J) ((I.prod J).prod 𝓘(𝕜, ProjectiveTensor 𝕜 F G))
    (fun q ↦ TotalSpace.mk' (ProjectiveTensor 𝕜 F G) (E := ExternalTensor 𝕜 V W) q (σ q)) p
  · exact cov₁.eq_externalTensor_apply cov₂ (h p) hσ
  · rw [h₀ σ p hσ, cov₁.externalTensor_eq_zero_of_not_mdifferentiableAt cov₂ hσ]

end CovariantDerivative

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {W : N → Type*} [TopologicalSpace (TotalSpace G W)]
  [∀ y, AddCommGroup (W y)] [∀ y, Module ℝ (W y)]
  [∀ y, TopologicalSpace (W y)] [∀ y, IsTopologicalAddGroup (W y)]
  [∀ y, ContinuousSMul ℝ (W y)]
  [FiberBundle G W] [VectorBundle ℝ G W] [ContMDiffVectorBundle ∞ G W J]
  (cov₁ : CovariantDerivative I F V) (cov₂ : CovariantDerivative J G W)
  [ContMDiffCovariantDerivative cov₁ ∞] [ContMDiffCovariantDerivative cov₂ ∞]

/-- The external tensor product of smooth connections is smooth. -/
instance instContMDiffCovariantDerivativeExternalTensor :
    ContMDiffCovariantDerivative (cov₁.externalTensor cov₂) ∞ :=
  haveI := cov₁.contMDiffCovariantDerivative_pullback (J := I.prod J)
    (f := (ContinuousMap.fst : C(M × N, M))) contMDiff_fst
  haveI := cov₂.contMDiffCovariantDerivative_pullback (J := I.prod J)
    (f := (ContinuousMap.snd : C(M × N, N))) contMDiff_snd
  inferInstanceAs (ContMDiffCovariantDerivative
    ((cov₁.pullback ContinuousMap.fst).tensorProduct (cov₂.pullback ContinuousMap.snd)) ∞)

end CovariantDerivative
