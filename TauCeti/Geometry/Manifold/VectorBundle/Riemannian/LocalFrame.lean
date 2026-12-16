/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import TauCeti.Analysis.InnerProductSpace.Complex.Basic
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.Section.Inner
import TauCeti.Geometry.Manifold.VectorBundle.Trivialization

/-!
# Testing a fibre metric on local frames

A vector bundle whose fibres are inner product spaces is a `C^n` Riemannian bundle when its fibre
metric depends `C^n` on the base point (`IsContMDiffRiemannianBundle`). This file reduces that
condition to finitely many functions near each point: if the inner products
`⟪e.localFrame b i, e.localFrame b j⟫` of the vectors of the local frame of the preferred
trivialization `e` at every point, in a fixed basis `b` of the model fibre, are `C^n` on the base
set of `e`, then the bundle is a `C^n` Riemannian bundle
(`TauCeti.isContMDiffRiemannianBundle_of_contMDiffOn_inner_localFrame`). This is how a metric built
fibrewise from other metrics, for instance on a tensor product of bundles, is shown to be `C^n`:
its values on frame vectors are explicit combinations of the values of the given metrics.

Conversely, for a complex bundle whose Hermitian metric has a `C^n` real part, the Hermitian
pairing `x ↦ ⟪t⁻¹ v, t⁻¹ v'⟫` of two frame vectors of an atlas trivialization `t` is `C^n` on the
base set of `t` (`Bundle.Trivialization.contMDiffOn_inner_symmL_symmL`). These are the values
from which a metric built from Hermitian metrics, for instance on a complex tensor product of
bundles, is tested on local frames.

## Main results

* `TauCeti.isContMDiffRiemannianBundle_of_contMDiffOn_inner_localFrame`: a fibre metric whose
  values on pairs of local-frame vectors are `C^n` is `C^n`.
* `Bundle.Trivialization.contMDiffOn_inner_symmL_symmL`: the Hermitian pairing of two frame
  vectors of a trivialization is `C^n` on its base set when the metric is `C^n`.
-/

public section

open Bundle
open scoped Manifold ContDiff InnerProductSpace

namespace TauCeti

variable
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} {n : ℕ∞ω}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)] [∀ b, NormedAddCommGroup (E b)]
  [∀ b, InnerProductSpace ℝ (E b)] [FiberBundle F E] [VectorBundle ℝ F E]
  [ContMDiffVectorBundle n F E IB]

/-- **A fibre metric is tested on local frames.** The fibre metric of a `C^n` vector bundle with
finite-dimensional model fibre `F` is `C^n` as soon as, for a basis `b` of `F` and every point
`x`, the inner products `⟪e.localFrame b i, e.localFrame b j⟫` of the local frame of the preferred
trivialization `e` at `x` are `C^n` functions on its base set. -/
theorem isContMDiffRiemannianBundle_of_contMDiffOn_inner_localFrame {ι : Type*}
    (b : Module.Basis ι ℝ F)
    (h : ∀ x i j, ContMDiffOn IB 𝓘(ℝ) n
      (fun y ↦ inner ℝ ((trivializationAt F E x).localFrame b i y)
        ((trivializationAt F E x).localFrame b j y)) (trivializationAt F E x).baseSet) :
    IsContMDiffRiemannianBundle IB n F E :=
  ⟨⟨fun _ ↦ innerSL ℝ, fun x ↦
    (Manifold.contMDiffOn_bilinear_of_localFrame b (f := id) contMDiffOn_id
      (fun _ hy ↦ hy) (h x)).contMDiffAt
      ((trivializationAt F E x).open_baseSet.mem_nhds (mem_baseSet_trivializationAt F E x)),
    fun _ _ _ ↦ rfl⟩⟩

end TauCeti

namespace Bundle.Trivialization

variable
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} {n : ℕ∞ω}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)] [∀ b, NormedAddCommGroup (E b)]
  [∀ b, InnerProductSpace ℂ (E b)] [FiberBundle F E] [VectorBundle ℝ F E] [VectorBundle ℂ F E]
  [ContMDiffVectorBundle n F E IB]

/-- **Hermitian pairings of frame vectors are `C^n`.** For a complex vector bundle `E` whose
Hermitian metric is `C^n`, in the sense that its real part is a `C^n` Riemannian metric, the
Hermitian pairing `x ↦ ⟪t⁻¹ v, t⁻¹ v'⟫` of two frame vectors of an atlas trivialization `t` is
`C^n` on the base set of `t`. -/
theorem contMDiffOn_inner_symmL_symmL
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle IB n F E)
    (t : Trivialization F (π F E)) [MemTrivializationAtlas t] (v v' : F) :
    ContMDiffOn IB 𝓘(ℝ, ℂ) n (fun x ↦ ⟪t.symmL ℂ x v, t.symmL ℂ x v'⟫_ℂ) t.baseSet := by
  -- Put the real fibre metric `Re ⟪·, ·⟫_ℂ` in scope so that `hE` can be used as an instance.
  let _ := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
  have : IsContMDiffRiemannianBundle IB n F E := hE
  have hs (v : F) : ContMDiffOn IB (IB.prod 𝓘(ℝ, F)) n
      (fun x ↦ TotalSpace.mk' F x (t.symmL ℂ x v)) t.baseSet :=
    (t.contMDiffOn_section_symm subset_rfl (contMDiffOn_const (c := v))).congr fun y hy ↦ by
      rw [t.symmL_apply (R := ℂ) hy]
  exact ((hs v).extendRCLike_innerₗ_bundle (hs v')).congr fun x _ ↦
    (TauCeti.extendRCLike_innerₗ_eq_inner _ _).symm

end Bundle.Trivialization
