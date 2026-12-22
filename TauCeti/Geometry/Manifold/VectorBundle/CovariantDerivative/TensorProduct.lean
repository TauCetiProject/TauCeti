/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LocalFrame
public import TauCeti.Geometry.Manifold.VectorBundle.TensorProduct.LocalFrame
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.LinearAlgebra.TensorProduct.Basic

/-!
# The induced connection on a tensor product bundle

Covariant derivatives `∇¹` on `E₁` and `∇²` on `E₂`, finite-rank vector bundles over a manifold
`M`, induce a covariant derivative `∇` on the tensor product bundle `E₁ ⊗ E₂`
(`CovariantDerivative.tensorProduct`), characterized by the Leibniz rule on pure tensors:

`∇_v (s ⊗ t) = ∇¹_v s ⊗ t + s ⊗ ∇²_v t`

for sections `s` of `E₁` and `t` of `E₂` differentiable at the base point of `v`
(`CovariantDerivative.tensorProduct_tmul_apply`). Every covariant derivative on `E₁ ⊗ E₂`
satisfying this rule at a point agrees with `∇` there on every section differentiable at that point
(`CovariantDerivative.eq_tensorProduct_apply`), since locally the pure tensors of frames of `E₁`
and `E₂` form a frame of `E₁ ⊗ E₂`.

## The construction

Let `e₁`, `e₂` be trivializations of `E₁`, `E₂` with local frames `(eᵢ)`, `(fⱼ)`. Over the
intersection `U` of their base sets the tensor product trivialization has the frame `(eᵢ ⊗ fⱼ)`
(`Bundle.Trivialization.localFrame_tensorProduct`), and the coefficient of `v ⊗ w` on `eᵢ ⊗ fⱼ`
is the product of the coefficients of `v` on `eᵢ` and of `w` on `fⱼ`
(`Bundle.Trivialization.localFrameCoeff_tensorProduct_tmul`). Writing `σ = ∑ σⁱʲ eᵢ ⊗ fⱼ`, the
local derivative

`∇^U σ = ∑ dσⁱʲ ⊗ eᵢ ⊗ fⱼ + ∑ σⁱʲ (∇¹eᵢ ⊗ fⱼ + eᵢ ⊗ ∇²fⱼ)`

is the flat derivative of the frame (`TauCeti.Manifold.frameCovariantDerivative`) plus a term
linear in `σ`: the lift (`TauCeti.bundleTensorLift`) of `(u, w) ↦ Γ¹u ⊗ w + u ⊗ Γ²w`, where `Γ¹`
and `Γ²` are the Christoffel forms of `∇¹` and `∇²` in the two frames
(`TauCeti.Manifold.christoffelForm`). So it is a covariant derivative over `U`. On a pure tensor,
the coefficients `σⁱʲ = sⁱ tʲ` are differentiated by the product rule, and the frame formula
`∇¹s = ∑ dsⁱ ⊗ eᵢ + Γ¹s` for `∇¹` and its analogue for `∇²` give the Leibniz rule above.
The covariant-derivative axioms concern one point at a time, so `∇ σ x` is defined as `∇^U σ x`
for the trivializations at `x` when `σ` is differentiable at `x`, and as `0` otherwise. No
partition of unity is needed, and the construction works over any complete nontrivially normed
field. Over a smooth real manifold, the local frame formula
`∇σ = ∑ dσⁱʲ ⊗ eᵢ ⊗ fⱼ + ∑ σⁱʲ (∇¹eᵢ ⊗ fⱼ + eᵢ ⊗ ∇²fⱼ)` near each point shows that smooth
connections on `E₁` and `E₂` induce a smooth connection on `E₁ ⊗ E₂`.

An external tensor product `E ⊠ F` of bundles over `M` and `N` (`TauCeti.ExternalTensor`) is
the tensor product of the pullbacks of `E` and `F` to `M × N`, so applied to the pullback
connections (`CovariantDerivative.pullback`) this construction gives the connection
`∇^E ⊗ 1 + 1 ⊗ ∇^F` on `E ⊠ F`.

## Main definitions and results

* `CovariantDerivative.tensorProduct`: the covariant derivative on `E₁ ⊗ E₂` induced by
  covariant derivatives on `E₁` and `E₂`.
* `CovariantDerivative.tensorProduct_tmul_apply`: the Leibniz rule
  `∇_v (s ⊗ t) = ∇¹_v s ⊗ t + s ⊗ ∇²_v t`.
* `CovariantDerivative.eq_tensorProduct_apply`, `CovariantDerivative.eq_tensorProduct`: the
  Leibniz rule characterizes it, at a point on differentiable sections, and globally among
  covariant derivatives vanishing on nondifferentiable sections.
* `CovariantDerivative.contMDiff_tensorProduct` and the accompanying
  `ContMDiffCovariantDerivative` instance: over a smooth real manifold, smooth connections on `E₁`
  and `E₂` induce a smooth connection on `E₁ ⊗ E₂`.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, second edition, GTM 176, Springer, 2018,
  Chapter 4 (induced connections on tensor bundles and the product rule).
-/

public section

open Bundle FiberBundle Module Set
open scoped Manifold ContDiff Topology TensorProduct

noncomputable section

section General

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁] [FiniteDimensional 𝕜 F₁]
  {E₁ : M → Type*} [∀ x, AddCommGroup (E₁ x)] [∀ x, Module 𝕜 (E₁ x)]
  [∀ x, TopologicalSpace (E₁ x)] [TopologicalSpace (TotalSpace F₁ E₁)] [FiberBundle F₁ E₁]
  [VectorBundle 𝕜 F₁ E₁] [ContMDiffVectorBundle 1 F₁ E₁ I]
  {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂] [FiniteDimensional 𝕜 F₂]
  {E₂ : M → Type*} [∀ x, AddCommGroup (E₂ x)] [∀ x, Module 𝕜 (E₂ x)]
  [∀ x, TopologicalSpace (E₂ x)] [TopologicalSpace (TotalSpace F₂ E₂)] [FiberBundle F₂ E₂]
  [VectorBundle 𝕜 F₂ E₂] [ContMDiffVectorBundle 1 F₂ E₂ I]
  [∀ x, TopologicalSpace (E₁ x ⊗[𝕜] E₂ x)] [∀ x, IsModuleTopology 𝕜 (E₁ x ⊗[𝕜] E₂ x)]

local notation "PF" => TauCeti.ProjectiveTensor 𝕜 F₁ F₂
local notation "TE" => fun x : M ↦ E₁ x ⊗[𝕜] E₂ x

variable [∀ x, IsTopologicalAddGroup (E₁ x)] [∀ x, ContinuousSMul 𝕜 (E₁ x)]
  [∀ x, IsTopologicalAddGroup (E₂ x)] [∀ x, ContinuousSMul 𝕜 (E₂ x)]

namespace CovariantDerivative

/-- The fibres of the tensor product bundle, with their module topology, are topological groups.
-/
local instance isTopologicalAddGroup_tensorProduct (x : M) :
    IsTopologicalAddGroup (E₁ x ⊗[𝕜] E₂ x) :=
  IsModuleTopology.isTopologicalAddGroup 𝕜 _

/-! ### The local derivative over a tensor product trivialization -/

section Local

variable (cov₁ : CovariantDerivative I F₁ E₁) (cov₂ : CovariantDerivative I F₂ E₂)
  (e₁ : Trivialization F₁ (π F₁ E₁)) [MemTrivializationAtlas e₁]
  (e₂ : Trivialization F₂ (π F₂ E₂)) [MemTrivializationAtlas e₂]
  {ι κ : Type*} [Fintype ι] [Fintype κ] (b₁ : Basis ι 𝕜 F₁) (b₂ : Basis κ 𝕜 F₂)

/-- The bilinear form of the term of the local derivative linear in the section:
`(u, w) ↦ (v ↦ Γ¹_v u ⊗ w + u ⊗ Γ²_v w)`, where `Γ¹` and `Γ²` are the Christoffel forms of `∇¹`
and `∇²` in the frames of `e₁` and `e₂`. -/
private def christoffelTmul (x : M) :
    E₁ x →L[𝕜] E₂ x →L[𝕜] TangentSpace I x →L[𝕜] (E₁ x ⊗[𝕜] E₂ x) :=
  letI := FiberBundle.t2Space F₁ E₁ x
  letI := FiberBundle.t2Space F₂ E₂ x
  letI := VectorBundle.finiteDimensional 𝕜 F₁ E₁ x
  letI := VectorBundle.finiteDimensional 𝕜 F₂ E₂ x
  LinearMap.toContinuousLinearMap
    { toFun u := LinearMap.toContinuousLinearMap
        { toFun w := TauCeti.bundleTmulRight F₁ x w ∘L
              TauCeti.Manifold.christoffelForm b₁ (cov₁.isCovariantDerivativeOn (s := e₁.baseSet))
                x u +
            TauCeti.bundleTmul F₁ F₂ x u ∘L
              TauCeti.Manifold.christoffelForm b₂ (cov₂.isCovariantDerivativeOn (s := e₂.baseSet))
                x w
          map_add' _ _ := by ext; simp [TensorProduct.tmul_add]; abel
          map_smul' _ _ := by ext; simp [TensorProduct.smul_tmul'] }
      map_add' _ _ := by ext; simp; abel
      map_smul' _ _ := by ext; simp [TensorProduct.smul_tmul'] }

/-- The term of the local derivative linear in the section: the lift of `christoffelTmul` to the
tensor product, so `u ⊗ w ↦ (v ↦ Γ¹_v u ⊗ w + u ⊗ Γ²_v w)`. -/
private def tensorProductCorrection (x : M) :
    (E₁ x ⊗[𝕜] E₂ x) →L[𝕜] TangentSpace I x →L[𝕜] (E₁ x ⊗[𝕜] E₂ x) :=
  TauCeti.bundleTensorLift (E₃ := fun y ↦ TangentSpace I y →L[𝕜] (E₁ y ⊗[𝕜] E₂ y))
    (christoffelTmul cov₁ cov₂ e₁ e₂ b₁ b₂) x

/-- The covariant derivative on `E₁ ⊗ E₂` over the base set of the tensor product of
trivializations `e₁` and `e₂`, with frames from the bases `b₁` and `b₂`:
`σ ↦ ∑ dσⁱʲ ⊗ eᵢ ⊗ fⱼ + ∑ σⁱʲ (∇¹eᵢ ⊗ fⱼ + eᵢ ⊗ ∇²fⱼ)`. Outside that set it carries a junk
value. -/
private def tensorProductOn (σ : Π x : M, E₁ x ⊗[𝕜] E₂ x) (x : M) :
    TangentSpace I x →L[𝕜] (E₁ x ⊗[𝕜] E₂ x) :=
  TauCeti.Manifold.frameCovariantDerivative I (TauCeti.ProjectiveTensor.basis b₁ b₂)
      (e₁.tensorProduct 𝕜 e₂) σ x +
    tensorProductCorrection cov₁ cov₂ e₁ e₂ b₁ b₂ x (σ x)

/-- The local derivative over a tensor product trivialization is a covariant derivative over its
base set. -/
private theorem isCovariantDerivativeOn_tensorProductOn :
    IsCovariantDerivativeOn PF (tensorProductOn cov₁ cov₂ e₁ e₂ b₁ b₂)
      (e₁.baseSet ∩ e₂.baseSet) := by
  have h := (TauCeti.Manifold.isCovariantDerivativeOn_frameCovariantDerivative
    (TauCeti.ProjectiveTensor.basis b₁ b₂) (e := e₁.tensorProduct 𝕜 e₂)).add_one_form
    (tensorProductCorrection cov₁ cov₂ e₁ e₂ b₁ b₂)
  rwa [Bundle.Trivialization.baseSet_tensorProduct] at h

/-- The flat derivative of the frame `eᵢ ⊗ fⱼ` satisfies the Leibniz rule on pure tensors: the
coefficients of `s ⊗ t` are the products `sⁱ tʲ`, differentiated by the product rule. -/
private theorem frameCovariantDerivative_tensorProduct_tmul_apply {s : Π x : M, E₁ x}
    {t : Π x : M, E₂ x} {x : M} (hx : x ∈ e₁.baseSet ∩ e₂.baseSet) (hs : MDiffAt (T% s) x)
    (ht : MDiffAt (T% t) x) (v : TangentSpace I x) :
    TauCeti.Manifold.frameCovariantDerivative I (TauCeti.ProjectiveTensor.basis b₁ b₂)
        (e₁.tensorProduct 𝕜 e₂) (fun y ↦ s y ⊗ₜ[𝕜] t y) x v =
      TauCeti.Manifold.frameCovariantDerivative I b₁ e₁ s x v ⊗ₜ[𝕜] t x +
        s x ⊗ₜ[𝕜] TauCeti.Manifold.frameCovariantDerivative I b₂ e₂ t x v := by
  -- The coefficients `sⁱ` of `s` and `tʲ` of `t` in the two frames.
  set a : ι → M → 𝕜 := fun i ↦ LinearMap.piApply (e₁.localFrameCoeff I b₁ i) s
  set c : κ → M → 𝕜 := fun j ↦ LinearMap.piApply (e₂.localFrameCoeff I b₂ j) t
  -- Near `x` the coefficient of `s ⊗ t` on `eᵢ ⊗ fⱼ` is `sⁱ tʲ`, of derivative `sⁱ dtʲ + tʲ dsⁱ`.
  have hd (i : ι) (j : κ) : mvfderiv I (LinearMap.piApply ((e₁.tensorProduct 𝕜 e₂).localFrameCoeff
      I (TauCeti.ProjectiveTensor.basis b₁ b₂) (i, j)) (fun y ↦ s y ⊗ₜ[𝕜] t y)) x v =
      a i x * mvfderiv I (c j) x v + c j x * mvfderiv I (a i) x v := by
    have heq : LinearMap.piApply ((e₁.tensorProduct 𝕜 e₂).localFrameCoeff I
        (TauCeti.ProjectiveTensor.basis b₁ b₂) (i, j)) (fun y ↦ s y ⊗ₜ[𝕜] t y) =ᶠ[𝓝 x]
        a i * c j := by
      filter_upwards [(e₁.open_baseSet.inter e₂.open_baseSet).mem_nhds hx] with y hy
      exact Bundle.Trivialization.localFrameCoeff_tensorProduct_tmul b₁ b₂ hy i j _ _
    rw [heq.mvfderiv_eq, mvfderiv_mul (mdifferentiableAt_localFrameCoeff b₁ hx.1 hs i)
      (mdifferentiableAt_localFrameCoeff b₂ hx.2 ht j)]
    simp only [add_apply, smul_apply, smul_eq_mul, a, c]
  have hsx : s x = ∑ i, a i x • e₁.localFrame b₁ i x :=
    e₁.eq_sum_localFrameCoeff_smul (I := I) (b := b₁) (s := s) hx.1
  have htx : t x = ∑ j, c j x • e₂.localFrame b₂ j x :=
    e₂.eq_sum_localFrameCoeff_smul (I := I) (b := b₂) (s := t) hx.2
  calc
    _ = ∑ i, ∑ j, (a i x * mvfderiv I (c j) x v + c j x * mvfderiv I (a i) x v) •
          (e₁.localFrame b₁ i x ⊗ₜ[𝕜] e₂.localFrame b₂ j x) := by
      rw [TauCeti.Manifold.frameCovariantDerivative_apply, Fintype.sum_prod_type]
      simp only [hd, Bundle.Trivialization.localFrame_tensorProduct b₁ b₂ hx]
    _ = (∑ i, mvfderiv I (a i) x v • e₁.localFrame b₁ i x) ⊗ₜ[𝕜]
          (∑ j, c j x • e₂.localFrame b₂ j x) +
        (∑ i, a i x • e₁.localFrame b₁ i x) ⊗ₜ[𝕜]
          (∑ j, mvfderiv I (c j) x v • e₂.localFrame b₂ j x) := by
      simp only [TensorProduct.sum_smul_tmul_sum_smul, ← Finset.sum_add_distrib, ← add_smul]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring_nf
    _ = _ := by
      rw [← hsx, ← htx, TauCeti.Manifold.frameCovariantDerivative_apply,
        TauCeti.Manifold.frameCovariantDerivative_apply]

open TauCeti.Manifold in
/-- The linear term of the local derivative on a pure tensor `u ⊗ w` is
`v ↦ Γ¹_v u ⊗ w + u ⊗ Γ²_v w`. -/
private theorem tensorProductCorrection_tmul_apply {x : M} (u : E₁ x) (w : E₂ x)
    (v : TangentSpace I x) :
    tensorProductCorrection cov₁ cov₂ e₁ e₂ b₁ b₂ x (u ⊗ₜ[𝕜] w) v =
      christoffelForm b₁ (cov₁.isCovariantDerivativeOn (s := e₁.baseSet)) x u v ⊗ₜ[𝕜] w +
        u ⊗ₜ[𝕜] christoffelForm b₂ (cov₂.isCovariantDerivativeOn (s := e₂.baseSet)) x w v := by
  simp [tensorProductCorrection, christoffelTmul]

/-- **The Leibniz rule for the local derivative.** Over the base set of a tensor product
trivialization, `∇^U_v (s ⊗ t) = ∇¹_v s ⊗ t + s ⊗ ∇²_v t` for sections `s` of `E₁` and `t` of `E₂`
differentiable at the base point. -/
private theorem tensorProductOn_tmul_apply {s : Π x : M, E₁ x} {t : Π x : M, E₂ x} {x : M}
    (hx : x ∈ e₁.baseSet ∩ e₂.baseSet) (hs : MDiffAt (T% s) x) (ht : MDiffAt (T% t) x)
    (v : TangentSpace I x) :
    tensorProductOn cov₁ cov₂ e₁ e₂ b₁ b₂ (fun y ↦ s y ⊗ₜ[𝕜] t y) x v =
      cov₁ s x v ⊗ₜ[𝕜] t x + s x ⊗ₜ[𝕜] cov₂ t x v := by
  -- Both `∇¹` and `∇²` are the flat derivatives of their frames plus their Christoffel forms.
  rw [tensorProductOn, add_apply, frameCovariantDerivative_tensorProduct_tmul_apply e₁ e₂ b₁ b₂ hx
      hs ht, tensorProductCorrection_tmul_apply,
    TauCeti.Manifold.covariantDerivative_eq_add_christoffelForm b₁
      (cov₁.isCovariantDerivativeOn (s := e₁.baseSet)) hx.1 hs,
    TauCeti.Manifold.covariantDerivative_eq_add_christoffelForm b₂
      (cov₂.isCovariantDerivativeOn (s := e₂.baseSet)) hx.2 ht]
  simp only [add_apply, TensorProduct.add_tmul, TensorProduct.tmul_add]
  abel

end Local

/-! ### The induced covariant derivative -/

variable (cov₁ : CovariantDerivative I F₁ E₁) (cov₂ : CovariantDerivative I F₂ E₂)

open scoped Classical in
/-- The covariant derivative on the tensor product bundle `E₁ ⊗ E₂` induced by covariant
derivatives `∇¹` on `E₁` and `∇²` on `E₂`. It is characterized by the Leibniz rule
`∇_v (s ⊗ t) = ∇¹_v s ⊗ t + s ⊗ ∇²_v t` on differentiable sections
(`CovariantDerivative.tensorProduct_tmul_apply`, `CovariantDerivative.eq_tensorProduct_apply`), and
it vanishes on sections that are not differentiable at the base point
(`CovariantDerivative.tensorProduct_eq_zero_of_not_mdifferentiableAt`). -/
def tensorProduct : CovariantDerivative I PF TE where
  toFun σ x :=
    if MDifferentiableAt I (I.prod 𝓘(𝕜, PF)) (fun y ↦ TotalSpace.mk' PF (E := TE) y (σ y)) x then
      tensorProductOn cov₁ cov₂ (trivializationAt F₁ E₁ x) (trivializationAt F₂ E₂ x)
        (Module.finBasis 𝕜 F₁) (Module.finBasis 𝕜 F₂) σ x
    else 0
  isCovariantDerivativeOnUniv := {
    add := fun {_ _ x} hσ hσ' _ ↦ by
      rw [ite_eq_left (mdifferentiableAt_add_section hσ hσ'), ite_eq_left hσ, ite_eq_left hσ']
      exact (isCovariantDerivativeOn_tensorProductOn cov₁ cov₂ (trivializationAt F₁ E₁ x)
        (trivializationAt F₂ E₂ x) (Module.finBasis 𝕜 F₁) (Module.finBasis 𝕜 F₂)).add hσ hσ'
        ⟨mem_baseSet_trivializationAt F₁ E₁ x, mem_baseSet_trivializationAt F₂ E₂ x⟩
    leibniz := fun {_ _ x} hσ hg _ ↦ by
      rw [ite_eq_left (hg.smul_section hσ), ite_eq_left hσ]
      exact (isCovariantDerivativeOn_tensorProductOn cov₁ cov₂ (trivializationAt F₁ E₁ x)
        (trivializationAt F₂ E₂ x) (Module.finBasis 𝕜 F₁) (Module.finBasis 𝕜 F₂)).leibniz hσ hg
        ⟨mem_baseSet_trivializationAt F₁ E₁ x, mem_baseSet_trivializationAt F₂ E₂ x⟩ }

private theorem tensorProduct_apply_of_mdifferentiableAt {σ : Π x : M, E₁ x ⊗[𝕜] E₂ x} {x : M}
    (hσ : MDifferentiableAt I (I.prod 𝓘(𝕜, PF)) (fun y ↦ TotalSpace.mk' PF (E := TE) y (σ y)) x) :
    cov₁.tensorProduct cov₂ σ x = tensorProductOn cov₁ cov₂ (trivializationAt F₁ E₁ x)
      (trivializationAt F₂ E₂ x) (Module.finBasis 𝕜 F₁) (Module.finBasis 𝕜 F₂) σ x :=
  ite_eq_left hσ

/-- At a section that is not differentiable at `x`, the induced covariant derivative on
`E₁ ⊗ E₂` vanishes. -/
@[simp] theorem tensorProduct_eq_zero_of_not_mdifferentiableAt {σ : Π x : M, E₁ x ⊗[𝕜] E₂ x}
    {x : M}
    (hσ : ¬ MDifferentiableAt I (I.prod 𝓘(𝕜, PF)) (fun y ↦ TotalSpace.mk' PF (E := TE) y (σ y))
      x) :
    cov₁.tensorProduct cov₂ σ x = 0 := by
  simp [tensorProduct, hσ]

/-- **The Leibniz rule.** The induced covariant derivative on `E₁ ⊗ E₂` differentiates a pure
tensor `s ⊗ t` of differentiable sections by `∇_v (s ⊗ t) = ∇¹_v s ⊗ t + s ⊗ ∇²_v t`. -/
theorem tensorProduct_tmul_apply {s : Π x : M, E₁ x} {t : Π x : M, E₂ x} {x : M}
    (hs : MDiffAt (T% s) x) (ht : MDiffAt (T% t) x) (v : TangentSpace I x) :
    cov₁.tensorProduct cov₂ (fun y ↦ s y ⊗ₜ[𝕜] t y) x v =
      cov₁ s x v ⊗ₜ[𝕜] t x + s x ⊗ₜ[𝕜] cov₂ t x v :=
  by
  rw [tensorProduct_apply_of_mdifferentiableAt cov₁ cov₂ (hs.tmul_section ht)]
  exact tensorProductOn_tmul_apply cov₁ cov₂ _ _ _ _
    ⟨mem_baseSet_trivializationAt F₁ E₁ x, mem_baseSet_trivializationAt F₂ E₂ x⟩ hs ht v

section Frame

variable (e₁ : Trivialization F₁ (π F₁ E₁)) [MemTrivializationAtlas e₁]
  (e₂ : Trivialization F₂ (π F₂ E₂)) [MemTrivializationAtlas e₂]
  {ι κ : Type*} [Fintype ι] [Fintype κ] (b₁ : Basis ι 𝕜 F₁) (b₂ : Basis κ 𝕜 F₂)

omit [Fintype ι] [Fintype κ] in
/-- Over the common base set of `e₁` and `e₂`, a covariant derivative on `E₁ ⊗ E₂` takes the same
value on the frame section `eᵢ ⊗ fⱼ` of the tensor product trivialization as on the pure tensor of
the frame sections `eᵢ` and `fⱼ`, since the two agree near the point. -/
private theorem apply_localFrame_tensorProduct (cov : CovariantDerivative I PF TE) {x : M}
    (hx : x ∈ e₁.baseSet ∩ e₂.baseSet) (k : ι × κ) :
    cov ((e₁.tensorProduct 𝕜 e₂).localFrame (TauCeti.ProjectiveTensor.basis b₁ b₂) k) x =
      cov (fun y ↦ e₁.localFrame b₁ k.1 y ⊗ₜ[𝕜] e₂.localFrame b₂ k.2 y) x := by
  have hx' : x ∈ (e₁.tensorProduct 𝕜 e₂).baseSet := by
    rwa [Bundle.Trivialization.baseSet_tensorProduct]
  have hs : MDiffAt (T% (e₁.localFrame b₁ k.1)) x :=
    (contMDiffAt_localFrame_of_mem (n := 1) e₁ b₁ k.1 hx.1).mdifferentiableAt one_ne_zero
  have ht : MDiffAt (T% (e₂.localFrame b₂ k.2)) x :=
    (contMDiffAt_localFrame_of_mem (n := 1) e₂ b₂ k.2 hx.2).mdifferentiableAt one_ne_zero
  have hk : MDifferentiableAt I (I.prod 𝓘(𝕜, PF)) (fun y ↦ TotalSpace.mk' PF (E := TE) y
      ((e₁.tensorProduct 𝕜 e₂).localFrame (TauCeti.ProjectiveTensor.basis b₁ b₂) k y)) x :=
    (contMDiffAt_localFrame_of_mem (n := 1) _ _ k hx').mdifferentiableAt one_ne_zero
  have heq : ∀ᶠ y in 𝓝 x, (e₁.tensorProduct 𝕜 e₂).localFrame
      (TauCeti.ProjectiveTensor.basis b₁ b₂) k y =
        e₁.localFrame b₁ k.1 y ⊗ₜ[𝕜] e₂.localFrame b₂ k.2 y := by
    filter_upwards [(e₁.open_baseSet.inter e₂.open_baseSet).mem_nhds hx] with y hy
    exact Bundle.Trivialization.localFrame_tensorProduct b₁ b₂ hy k.1 k.2
  exact cov.isCovariantDerivativeOn.congr_of_eventuallyEq hk (hs.tmul_section ht) Filter.univ_mem
    heq

omit [Fintype ι] [Fintype κ] in
/-- The induced covariant derivative differentiates the frame section `eᵢ ⊗ fⱼ` of the tensor
product trivialization by `∇_v (eᵢ ⊗ fⱼ) = ∇¹_v eᵢ ⊗ fⱼ + eᵢ ⊗ ∇²_v fⱼ`. -/
private theorem tensorProduct_localFrame_apply {x : M} (hx : x ∈ e₁.baseSet ∩ e₂.baseSet)
    (k : ι × κ) (v : TangentSpace I x) :
    cov₁.tensorProduct cov₂
        ((e₁.tensorProduct 𝕜 e₂).localFrame (TauCeti.ProjectiveTensor.basis b₁ b₂) k) x v =
      cov₁ (e₁.localFrame b₁ k.1) x v ⊗ₜ[𝕜] e₂.localFrame b₂ k.2 x +
        e₁.localFrame b₁ k.1 x ⊗ₜ[𝕜] cov₂ (e₂.localFrame b₂ k.2) x v := by
  rw [apply_localFrame_tensorProduct e₁ e₂ b₁ b₂ _ hx k, tensorProduct_tmul_apply cov₁ cov₂
    ((contMDiffAt_localFrame_of_mem (n := 1) e₁ b₁ k.1 hx.1).mdifferentiableAt one_ne_zero)
    ((contMDiffAt_localFrame_of_mem (n := 1) e₂ b₂ k.2 hx.2).mdifferentiableAt one_ne_zero)]

/-- **The local frame formula.** Over the common base set of `e₁` and `e₂`, the induced covariant
derivative of a section `σ = ∑ σⁱʲ eᵢ ⊗ fⱼ` differentiable at the point is
`∑ dσⁱʲ ⊗ eᵢ ⊗ fⱼ + ∑ σⁱʲ (∇¹eᵢ ⊗ fⱼ + eᵢ ⊗ ∇²fⱼ)`. -/
private theorem tensorProduct_apply_eq_frameCovariantDerivative_add_sum
    {σ : Π x : M, E₁ x ⊗[𝕜] E₂ x} {x : M} (hx : x ∈ e₁.baseSet ∩ e₂.baseSet)
    (hσ : MDifferentiableAt I (I.prod 𝓘(𝕜, PF)) (fun y ↦ TotalSpace.mk' PF (E := TE) y (σ y)) x)
    (v : TangentSpace I x) :
    cov₁.tensorProduct cov₂ σ x v =
      TauCeti.Manifold.frameCovariantDerivative I (TauCeti.ProjectiveTensor.basis b₁ b₂)
          (e₁.tensorProduct 𝕜 e₂) σ x v +
        ∑ k, (e₁.tensorProduct 𝕜 e₂).localFrameCoeff I (TauCeti.ProjectiveTensor.basis b₁ b₂) k x
            (σ x) •
          (cov₁ (e₁.localFrame b₁ k.1) x v ⊗ₜ[𝕜] e₂.localFrame b₂ k.2 x +
            e₁.localFrame b₁ k.1 x ⊗ₜ[𝕜] cov₂ (e₂.localFrame b₂ k.2) x v) := by
  have hx' : x ∈ (e₁.tensorProduct 𝕜 e₂).baseSet := by
    rwa [Bundle.Trivialization.baseSet_tensorProduct]
  rw [TauCeti.Manifold.covariantDerivative_eq_frameCovariantDerivative_add_sum
    (TauCeti.ProjectiveTensor.basis b₁ b₂) (cov₁.tensorProduct cov₂).isCovariantDerivativeOn hx'
    hσ, add_apply, sum_apply]
  simp only [smul_apply, tensorProduct_localFrame_apply cov₁ cov₂ e₁ e₂ b₁ b₂ hx]

end Frame

/-- **The Leibniz rule characterizes the induced covariant derivative.** If a covariant
derivative on `E₁ ⊗ E₂` differentiates pure tensors of sections differentiable at `x` by
`∇_v (s ⊗ t) = ∇¹_v s ⊗ t + s ⊗ ∇²_v t`, then it agrees at `x` with
`CovariantDerivative.tensorProduct` on every section differentiable at `x`. -/
theorem eq_tensorProduct_apply {cov : CovariantDerivative I PF TE} {x : M}
    (h : ∀ (s : Π x : M, E₁ x) (t : Π x : M, E₂ x), MDiffAt (T% s) x → MDiffAt (T% t) x →
      ∀ v : TangentSpace I x, cov (fun y ↦ s y ⊗ₜ[𝕜] t y) x v =
        cov₁ s x v ⊗ₜ[𝕜] t x + s x ⊗ₜ[𝕜] cov₂ t x v)
    {σ : Π x : M, E₁ x ⊗[𝕜] E₂ x}
    (hσ : MDifferentiableAt I (I.prod 𝓘(𝕜, PF)) (fun y ↦ TotalSpace.mk' PF (E := TE) y (σ y)) x) :
    cov σ x = cov₁.tensorProduct cov₂ σ x := by
  -- Compare the two on the frame `eᵢ ⊗ fⱼ` of the tensor product of the trivializations at `x`.
  set e₁ := trivializationAt F₁ E₁ x
  set e₂ := trivializationAt F₂ E₂ x
  set b₁ := Module.finBasis 𝕜 F₁
  set b₂ := Module.finBasis 𝕜 F₂
  have hx : x ∈ e₁.baseSet ∩ e₂.baseSet :=
    ⟨mem_baseSet_trivializationAt F₁ E₁ x, mem_baseSet_trivializationAt F₂ E₂ x⟩
  have hx' : x ∈ (e₁.tensorProduct 𝕜 e₂).baseSet := by
    rwa [Bundle.Trivialization.baseSet_tensorProduct]
  refine TauCeti.Manifold.covariantDerivative_eq_of_localFrame_eq
    (TauCeti.ProjectiveTensor.basis b₁ b₂) (e := e₁.tensorProduct 𝕜 e₂) cov.isCovariantDerivativeOn
    (cov₁.tensorProduct cov₂).isCovariantDerivativeOn hx' (fun k ↦ ?_) hσ
  -- Near `x` the frame vector `eᵢ ⊗ fⱼ` is the pure tensor of the frame sections, on which both
  -- covariant derivatives follow the Leibniz rule.
  ext v
  rw [apply_localFrame_tensorProduct e₁ e₂ b₁ b₂ cov hx k,
    h _ _ ((contMDiffAt_localFrame_of_mem (n := 1) e₁ b₁ k.1 hx.1).mdifferentiableAt one_ne_zero)
      ((contMDiffAt_localFrame_of_mem (n := 1) e₂ b₂ k.2 hx.2).mdifferentiableAt one_ne_zero) v,
    tensorProduct_localFrame_apply cov₁ cov₂ e₁ e₂ b₁ b₂ hx k v]

/-- **The Leibniz rule characterizes the induced covariant derivative.** A covariant derivative on
`E₁ ⊗ E₂` that differentiates pure tensors of differentiable sections by
`∇_v (s ⊗ t) = ∇¹_v s ⊗ t + s ⊗ ∇²_v t` and vanishes on sections that are not differentiable at
the base point is `CovariantDerivative.tensorProduct`. -/
theorem eq_tensorProduct {cov : CovariantDerivative I PF TE}
    (h : ∀ (x : M) (s : Π x : M, E₁ x) (t : Π x : M, E₂ x), MDiffAt (T% s) x → MDiffAt (T% t) x →
      ∀ v : TangentSpace I x, cov (fun y ↦ s y ⊗ₜ[𝕜] t y) x v =
        cov₁ s x v ⊗ₜ[𝕜] t x + s x ⊗ₜ[𝕜] cov₂ t x v)
    (h₀ : ∀ (σ : Π x : M, E₁ x ⊗[𝕜] E₂ x) (x : M),
      ¬ MDifferentiableAt I (I.prod 𝓘(𝕜, PF)) (fun y ↦ TotalSpace.mk' PF (E := TE) y (σ y)) x →
        cov σ x = 0) :
    cov = cov₁.tensorProduct cov₂ := by
  ext σ x : 3
  by_cases hσ :
    MDifferentiableAt I (I.prod 𝓘(𝕜, PF)) (fun y ↦ TotalSpace.mk' PF (E := TE) y (σ y)) x
  · exact eq_tensorProduct_apply cov₁ cov₂ (h x) hσ
  · rw [h₀ σ x hσ, tensorProduct_eq_zero_of_not_mdifferentiableAt cov₁ cov₂ hσ]

end CovariantDerivative

end General

/-! ### Smoothness -/

section Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  {E₁ : M → Type*} [∀ x, AddCommGroup (E₁ x)] [∀ x, Module ℝ (E₁ x)]
  [∀ x, TopologicalSpace (E₁ x)] [TopologicalSpace (TotalSpace F₁ E₁)] [FiberBundle F₁ E₁]
  [VectorBundle ℝ F₁ E₁] [ContMDiffVectorBundle ∞ F₁ E₁ I]
  [∀ x, IsTopologicalAddGroup (E₁ x)] [∀ x, ContinuousSMul ℝ (E₁ x)]
  {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [FiniteDimensional ℝ F₂]
  {E₂ : M → Type*} [∀ x, AddCommGroup (E₂ x)] [∀ x, Module ℝ (E₂ x)]
  [∀ x, TopologicalSpace (E₂ x)] [TopologicalSpace (TotalSpace F₂ E₂)] [FiberBundle F₂ E₂]
  [VectorBundle ℝ F₂ E₂] [ContMDiffVectorBundle ∞ F₂ E₂ I]
  [∀ x, IsTopologicalAddGroup (E₂ x)] [∀ x, ContinuousSMul ℝ (E₂ x)]
  [∀ x, TopologicalSpace (E₁ x ⊗[ℝ] E₂ x)] [∀ x, IsModuleTopology ℝ (E₁ x ⊗[ℝ] E₂ x)]

namespace CovariantDerivative

variable (cov₁ : CovariantDerivative I F₁ E₁) (cov₂ : CovariantDerivative I F₂ E₂)
  [ContMDiffCovariantDerivative cov₁ ∞] [ContMDiffCovariantDerivative cov₂ ∞]

/-- The induced covariant derivative of a smooth section of `E₁ ⊗ E₂` is a smooth section of
`Hom(TM, E₁ ⊗ E₂)`. Smoothness of the connections on `E₁` and `E₂` suffices. -/
theorem contMDiff_tensorProduct {σ : Π x : M, E₁ x ⊗[ℝ] E₂ x}
    (hσ : ContMDiff I (I.prod 𝓘(ℝ, TauCeti.ProjectiveTensor ℝ F₁ F₂)) ∞
      (fun x ↦ TotalSpace.mk' (TauCeti.ProjectiveTensor ℝ F₁ F₂)
        (E := fun y ↦ E₁ y ⊗[ℝ] E₂ y) x (σ x))) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] TauCeti.ProjectiveTensor ℝ F₁ F₂)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] TauCeti.ProjectiveTensor ℝ F₁ F₂)
        (E := fun y ↦ TangentSpace I y →L[ℝ] (E₁ y ⊗[ℝ] E₂ y)) x
        (cov₁.tensorProduct cov₂ σ x)) := by
  -- Test against smooth vector fields `X`, and read `∇_X σ` near each point in the frame
  -- `eᵢ ⊗ fⱼ` of the trivializations at that point.
  refine (TauCeti.Manifold.contMDiff_hom_iff _).2 fun X hX x₀ ↦ ?_
  set e₁ := trivializationAt F₁ E₁ x₀
  set e₂ := trivializationAt F₂ E₂ x₀
  set b₁ := Module.finBasis ℝ F₁
  set b₂ := Module.finBasis ℝ F₂
  have hU : IsOpen (e₁.baseSet ∩ e₂.baseSet) := e₁.open_baseSet.inter e₂.open_baseSet
  have hUe : e₁.baseSet ∩ e₂.baseSet ⊆ (e₁.tensorProduct ℝ e₂).baseSet := by
    rw [Bundle.Trivialization.baseSet_tensorProduct]
  refine ContMDiffOn.contMDiffAt ?_ (hU.mem_nhds
    ⟨mem_baseSet_trivializationAt F₁ E₁ x₀, mem_baseSet_trivializationAt F₂ E₂ x₀⟩)
  have hflat := (((TauCeti.Manifold.contMDiffCovariantDerivativeOn_frameCovariantDerivative
    (I := I) (TauCeti.ProjectiveTensor.basis b₁ b₂)
    (e := e₁.tensorProduct ℝ e₂) (m := ∞) (k := ∞) (n := ∞) le_rfl le_rfl).contMDiff
      (hσ.of_le (by simp)).contMDiffOn).mono hUe).clm_bundle_apply hX.contMDiffOn
  have hframe (k : Fin (finrank ℝ F₁) × Fin (finrank ℝ F₂)) :
      ContMDiffOn I (I.prod 𝓘(ℝ, TauCeti.ProjectiveTensor ℝ F₁ F₂)) ∞
        (fun y ↦ TotalSpace.mk' (TauCeti.ProjectiveTensor ℝ F₁ F₂) (E := fun y ↦ E₁ y ⊗[ℝ] E₂ y) y
          (cov₁ (e₁.localFrame b₁ k.1) y (X y) ⊗ₜ[ℝ] e₂.localFrame b₂ k.2 y +
            e₁.localFrame b₁ k.1 y ⊗ₜ[ℝ] cov₂ (e₂.localFrame b₂ k.2) y (X y)))
        (e₁.baseSet ∩ e₂.baseSet) := by
    have hs := e₁.contMDiffOn_localFrame_baseSet (I := I) ∞ b₁ k.1
    have ht := e₂.contMDiffOn_localFrame_baseSet (I := I) ∞ b₂ k.2
    have h₁ := (cov₁.contMDiffOn_apply e₁.open_baseSet hX.contMDiffOn
      (hs.of_le (by simp))).mono (inter_subset_left (t := e₂.baseSet))
    have h₂ := (cov₂.contMDiffOn_apply e₂.open_baseSet hX.contMDiffOn
      (ht.of_le (by simp))).mono (inter_subset_right (s := e₁.baseSet))
    exact (h₁.tmul_section (ht.mono inter_subset_right)).add_section
      ((hs.mono inter_subset_left).tmul_section h₂)
  have hcoeff (k : Fin (finrank ℝ F₁) × Fin (finrank ℝ F₂)) :=
    (contMDiffOn_baseSet_localFrameCoeff (e := e₁.tensorProduct ℝ e₂)
      (TauCeti.ProjectiveTensor.basis b₁ b₂) hσ.contMDiffOn k).mono hUe
  have hsum := ContMDiffOn.sum_section (s := Finset.univ) (t := fun k y ↦
      (e₁.tensorProduct ℝ e₂).localFrameCoeff I (TauCeti.ProjectiveTensor.basis b₁ b₂) k y
        (σ y) •
        (cov₁ (e₁.localFrame b₁ k.1) y (X y) ⊗ₜ[ℝ] e₂.localFrame b₂ k.2 y +
          e₁.localFrame b₁ k.1 y ⊗ₜ[ℝ] cov₂ (e₂.localFrame b₂ k.2) y (X y)))
    fun k _ ↦ (hcoeff k).smul_section (hframe k)
  refine (hflat.add_section hsum).congr fun y hy ↦ ?_
  simp only [tensorProduct_apply_eq_frameCovariantDerivative_add_sum cov₁ cov₂ e₁ e₂ b₁ b₂ hy
    ((hσ y).mdifferentiableAt (by simp)), Pi.add_apply]

/-- Smooth connections on `E₁` and `E₂` induce a smooth connection on `E₁ ⊗ E₂`. -/
instance : ContMDiffCovariantDerivative (cov₁.tensorProduct cov₂) ∞ where
  contMDiff.contMDiff {σ} hσ := by
    rw [contMDiffOn_univ] at hσ ⊢
    exact contMDiff_tensorProduct cov₁ cov₂ (by simpa using hσ)

end CovariantDerivative

end Smooth
