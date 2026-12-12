/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Diffeomorph.Holder
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.ContMDiff.Holder.Inverse

/-!
# Inverse function theorems for `C^{k,α}` maps

Let `1 ≤ k` and `α ≤ 1`. The inverse of a `C^k` partial diffeomorphism `Φ` is `C^{k,α}` at every
point of its target where `Φ` is `C^{k,α}` at the preimage
(`PartialDiffeomorph.contMDiffHolderAt_symm`, and on sets
`PartialDiffeomorph.contMDiffHolderOn_symm`). Boundary and corners are allowed here: this is the
Hölder regularity of local inverses `TauCeti.ContMDiffHolderAt.of_local_inverse`.

Combined with the inverse function theorem for manifolds,
`TauCeti.isLocalDiffeomorphAt_of_mfderiv_eq`, this gives the inverse function theorems in the
`C^{k,α}` class.

* *Local.* A map that is `C^{k,α}` on an open set `s` and has invertible differential at a
  point `x ∈ s` in the manifold interior of `M` (`I.IsInteriorPoint x`) is a local `C^{k,α}`
  diffeomorphism at `x`: there is a `C^k` partial diffeomorphism whose source contains `x` and lies
  in `s`, which agrees with the map on its source and whose inverse is `C^{k,α}` on its target
  (`TauCeti.exists_partialDiffeomorph_contMDiffHolderOn_symm`). The same holds near any point where
  the map is a `C^k` local diffeomorphism, boundary points included
  (`IsLocalDiffeomorphAt.exists_partialDiffeomorph_contMDiffHolderOn_symm`).
* *Global.* On a boundaryless source, a bijective `C^{k,α}` map whose differential is invertible
  at every point is a `C^{k,α}` diffeomorphism (`TauCeti.HolderDiffeomorph.ofBijective`).

The invertibility hypotheses cannot be dropped: the cube map `x ↦ x³` on `ℝ` is a smooth bijection
whose inverse, the cube root, is not differentiable at `0`.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, second edition, Theorem 4.5 (the inverse
  function theorem for manifolds).
-/

public noncomputable section

open Function Set
open scoped ContDiff Manifold NNReal Topology

variable {E E' H H' M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H] [TopologicalSpace H']
  [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace H' N]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'} {k : ℕ} {α : ℝ≥0}

namespace PartialDiffeomorph

open TauCeti

variable (Φ : PartialDiffeomorph I J M N k)

/-- **The inverse of a `C^{k,α}` partial diffeomorphism.** For `1 ≤ k` and `α ≤ 1`, if a `C^k`
partial diffeomorphism `Φ` is `C^{k,α}` at `Φ.symm y` for a point `y` of its target, then its
inverse is `C^{k,α}` at `y`. Boundary and corners are allowed. -/
theorem contMDiffHolderAt_symm (hk : 1 ≤ k) (hα : α ≤ 1) {y : N} (hy : y ∈ Φ.target)
    (hΦ : ContMDiffHolderAt I J k α Φ (Φ.symm y)) : ContMDiffHolderAt J I k α Φ.symm y :=
  hΦ.of_local_inverse hk hα ((Φ.symm.contMDiffOn y hy).contMDiffAt (Φ.open_target.mem_nhds hy))
    (Φ.toOpenPartialHomeomorph.eventually_left_inverse' hy)
    (Φ.toOpenPartialHomeomorph.eventually_right_inverse hy)

/-- **The inverse of a `C^{k,α}` partial diffeomorphism.** For `1 ≤ k` and `α ≤ 1`, if a `C^k`
partial diffeomorphism is `C^{k,α}` on its source, then its inverse is `C^{k,α}` on its target. -/
theorem contMDiffHolderOn_symm (hk : 1 ≤ k) (hα : α ≤ 1)
    (hΦ : ContMDiffHolderOn I J k α Φ Φ.source) : ContMDiffHolderOn J I k α Φ.symm Φ.target :=
  contMDiffHolderOn_iff.2 fun _ hy ↦
    Φ.contMDiffHolderAt_symm hk hα hy (contMDiffHolderOn_iff.1 hΦ _ (Φ.map_target hy))

end PartialDiffeomorph

/-- **The local inverse function theorem in the `C^{k,α}` class**, near a local diffeomorphism.
For `1 ≤ k` and `α ≤ 1`, let `f` be a `C^k` local diffeomorphism at `x` that is `C^{k,α}` on a
neighbourhood `s` of `x`. Then there is a `C^k` partial diffeomorphism whose source contains `x`
and lies in `s`, which agrees with `f` on its source and whose inverse is `C^{k,α}` on its
target. Boundary and corners are allowed. -/
theorem IsLocalDiffeomorphAt.exists_partialDiffeomorph_contMDiffHolderOn_symm {f : M → N} {x : M}
    {s : Set M} (hf : IsLocalDiffeomorphAt I J k f x) (hk : 1 ≤ k) (hα : α ≤ 1)
    (hfs : TauCeti.ContMDiffHolderOn I J k α f s) (hs : s ∈ 𝓝 x) :
    ∃ Φ : PartialDiffeomorph I J M N k, x ∈ Φ.source ∧ Φ.source ⊆ s ∧ EqOn f Φ Φ.source ∧
      TauCeti.ContMDiffHolderOn J I k α Φ.symm Φ.target := by
  obtain ⟨Φ, hxΦ, hΦs, hfΦ⟩ :=
    hf.exists_partialDiffeomorph_eqOn isOpen_interior (mem_interior_iff_mem_nhds.2 hs)
  refine ⟨Φ, hxΦ, hΦs.trans interior_subset, hfΦ, Φ.contMDiffHolderOn_symm hk hα <|
    TauCeti.contMDiffHolderOn_iff.2 fun z hz ↦ ?_⟩
  -- On the open source of `Φ`, `f` agrees with `Φ`, so `Φ` is `C^{k,α}` there.
  exact (TauCeti.contMDiffHolderOn_iff.1 hfs z (interior_subset (hΦs hz))).congr_of_eventuallyEq
    (Filter.eventually_of_mem (Φ.open_source.mem_nhds hz) fun _ hz' ↦ (hfΦ hz').symm)

namespace TauCeti

variable [CompleteSpace E] [IsManifold I k M] [IsManifold J k N]

/-- **The local inverse function theorem in the `C^{k,α}` class.** For `1 ≤ k` and `α ≤ 1`, let
`f` be `C^{k,α}` on an open set `s` and let `x ∈ s` be a point in the manifold interior of `M`
(`I.IsInteriorPoint x`: not a boundary or corner point) at which the differential of `f` is a
continuous linear equivalence. Then `f` is a local `C^{k,α}` diffeomorphism at `x`: there is a
`C^k` partial diffeomorphism whose source contains `x` and lies in `s`, which agrees with `f` on
its source and whose inverse is `C^{k,α}` on its target. For boundary points, see
`IsLocalDiffeomorphAt.exists_partialDiffeomorph_contMDiffHolderOn_symm`. -/
theorem exists_partialDiffeomorph_contMDiffHolderOn_symm {f : M → N} {s : Set M} {x : M}
    (hk : 1 ≤ k) (hα : α ≤ 1) (hf : ContMDiffHolderOn I J k α f s) (hs : IsOpen s) (hx : x ∈ s)
    (hIx : I.IsInteriorPoint x) {e : TangentSpace I x ≃L[ℝ] TangentSpace J (f x)}
    (he : (e : TangentSpace I x →L[ℝ] TangentSpace J (f x)) = mfderiv I J f x) :
    ∃ Φ : PartialDiffeomorph I J M N k, x ∈ Φ.source ∧ Φ.source ⊆ s ∧ EqOn f Φ Φ.source ∧
      ContMDiffHolderOn J I k α Φ.symm Φ.target :=
  (isLocalDiffeomorphAt_of_mfderiv_eq hf.contMDiffOn hs hx hIx (by exact_mod_cast hk)
    he).exists_partialDiffeomorph_contMDiffHolderOn_symm hk hα hf (hs.mem_nhds hx)

variable [BoundarylessManifold I M]

/-- **The global inverse function theorem in the `C^{k,α}` class.** For `1 ≤ k` and `α ≤ 1`, on a
boundaryless source, a bijective `C^{k,α}` map whose differential at every point is a continuous
linear equivalence is a `C^{k,α}` diffeomorphism. -/
def HolderDiffeomorph.ofBijective (f : M → N) (hk : 1 ≤ k) (hα : α ≤ 1)
    (hf : ContMDiffHolder I J k α f) (hbij : Bijective f)
    (he : ∀ x : M, ∃ e : TangentSpace I x ≃L[ℝ] TangentSpace J (f x),
      (e : TangentSpace I x →L[ℝ] TangentSpace J (f x)) = mfderiv I J f x) :
    HolderDiffeomorph I J M N k α :=
  HolderDiffeomorph.ofContMDiffHolder
    ((isLocalDiffeomorph_of_mfderiv_eq hf.contMDiff (by exact_mod_cast hk)
      he).diffeomorphOfBijective hbij) hk hα
    (by rwa [IsLocalDiffeomorph.coe_diffeomorphOfBijective])

/-- The `C^{k,α}` diffeomorphism given by the global inverse function theorem is the given map. -/
@[simp] theorem HolderDiffeomorph.coe_ofBijective (f : M → N) (hk : 1 ≤ k) (hα : α ≤ 1)
    (hf : ContMDiffHolder I J k α f) (hbij : Bijective f)
    (he : ∀ x : M, ∃ e : TangentSpace I x ≃L[ℝ] TangentSpace J (f x),
      (e : TangentSpace I x →L[ℝ] TangentSpace J (f x)) = mfderiv I J f x) :
    ⇑(HolderDiffeomorph.ofBijective f hk hα hf hbij he) = f := by
  rw [HolderDiffeomorph.ofBijective, HolderDiffeomorph.coe_ofContMDiffHolder,
    IsLocalDiffeomorph.coe_diffeomorphOfBijective]

end TauCeti
