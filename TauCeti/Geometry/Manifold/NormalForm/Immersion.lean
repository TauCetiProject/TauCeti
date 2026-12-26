/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Immersion
public import TauCeti.Geometry.Manifold.NormalForm.Basic
import TauCeti.Geometry.Manifold.Immersion.Basic
import TauCeti.Geometry.Manifold.NormalForm.Theorem
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.LeftInverse

/-!
# Immersions from normal-form charts

Let `f : M → N` be a map between manifolds with boundaryless models on Banach spaces. If `f` has
normal-form charts at `x` (`TauCeti.NormalFormAt`) whose linear part `T` is injective, then the
singular part vanishes and the normal form is `u ↦ T u`. Up to the continuous linear equivalence
`(u, q) ↦ T u + q` from `E × Coker` onto the model space of `N`, this is the inclusion
`u ↦ (u, 0)`, so `f` is an immersion at `x` in the sense of Mathlib, and the complement is the
cokernel of the normal form.

With the normal form theorem this gives the immersion theorem on Banach manifolds, with the
complement identified: for a `C^n` map, `1 ≤ n`, between manifolds over `ℝ` or `ℂ` without
boundary, `f` is an immersion at `x` with complement `F` exactly when the derivative
`mfderiv I J f x` has a continuous linear left inverse and `F` is isomorphic to a closed
complement of its range. The version without a complement is
`ContMDiffOn.isImmersionAt_iff_hasLeftInverse_mfderiv`.

## Main results

* `TauCeti.NormalFormAt.isImmersionAtOfComplement`: on Banach spaces and boundaryless models,
  normal-form charts with injective linear part exhibit the map as an immersion at `x`, with the
  cokernel of the normal form as complement.
* `ContMDiffOn.isImmersionAtOfComplement_of_isTopCompl`: a map whose derivative at `x` has a left
  inverse is an immersion at `x` with any prescribed closed complement of the range of the
  derivative as complement.
* `ContMDiffOn.isImmersionAtOfComplement_iff`: the characterization of immersions at a point with
  complement `F`, and `ContMDiff.isImmersionOfComplement_iff`: its global form.

## References

* T. Diez and G. Rudolph, *Normal form of equivariant maps in infinite dimensions*, Ann. Global
  Anal. Geom. (2021), doi:10.1007/s10455-021-09777-2, Proposition 3.3(2) and Remarks 3.6(2).
* J. E. Marsden, T. Ratiu and R. Abraham, *Manifolds, Tensor Analysis, and Applications*, 3rd ed.,
  Applied Mathematical Sciences, Springer (2002), Theorem 2.5.12.
* S. Lang, *Fundamentals of Differential Geometry*, Graduate Texts in Mathematics 191, Springer
  (1999), Chapter II.
-/

public section

noncomputable section

open Set Manifold
open scoped Manifold

namespace TauCeti.NormalFormAt

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] {G : Type*} [TopologicalSpace G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 E' G} [I.Boundaryless] [J.Boundaryless]
  {n : WithTop ℕ∞} [IsManifold I n M] [IsManifold J n N] {f : M → N} {x : M}

/-- On Banach spaces and boundaryless models, a map with normal-form charts at `x` whose linear part
is injective is an immersion at `x`, with the cokernel of the normal form as complement
[Diez–Rudolph, Proposition 3.3(2)]. -/
theorem isImmersionAtOfComplement [CompleteSpace E] [CompleteSpace E']
    (h : NormalFormAt I J n f x) (hker : h.normalForm.linear.ker = ⊥) :
    IsImmersionAtOfComplement h.normalForm.cokernel I J n f x := by
  obtain ⟨φ, hφ, ψ, hψ, -, -, hx, hmaps, heq⟩ := h.exists_maximalAtlas_eqOn
  exact .mk_of_charts (h.normalForm.immersionEquiv hker) φ ψ hx (hmaps hx) hφ hψ hmaps
    (heq.trans (h.normalForm.eqOn_immersionEquiv hker _))

end TauCeti.NormalFormAt

variable {𝕜 : Type*} [RCLike 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [CompleteSpace E']
  {G : Type*} [TopologicalSpace G]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 E' G} [I.Boundaryless] [J.Boundaryless]
  {n : WithTop ℕ∞} [IsManifold I n M] [IsManifold J n N] {f : M → N} {s : Set M} {x : M}

/-- **The immersion theorem on Banach manifolds, with prescribed complement.** Let `f : M → N` be
`C^n`, `1 ≤ n`, on an open set `s ∋ x`, between manifolds over `ℝ` or `ℂ` with boundaryless models,
the model of `N` being a Banach space. If `mfderiv I J f x` has a continuous linear left inverse,
then `f` is an immersion at `x` with complement `Q`, for every topological complement `Q` of the
range of `mfderiv I J f x`. -/
theorem ContMDiffOn.isImmersionAtOfComplement_of_isTopCompl (hf : ContMDiffOn I J n f s)
    (hs : IsOpen s) (hx : x ∈ s) (hn : 1 ≤ n) (hT : (mfderiv I J f x).HasLeftInverse)
    {Q : Submodule 𝕜 E'} (hQ : Q.IsTopCompl (mfderiv I J f x).range) :
    IsImmersionAtOfComplement Q I J n f x := by
  -- `E` is complete, as a retract of `E'` through the derivative and its left inverse.
  have : CompleteSpace E :=
    ContinuousLinearMap.HasLeftInverse.completeSpace (E := E) (F := E') hT
  have hker : (mfderiv I J f x).ker = ⊥ := LinearMap.ker_eq_bot.2 hT.injective
  obtain ⟨h, -, -, hlin, -, rfl⟩ := hf.exists_normalFormAt hs hx hn hT.hasGeneralizedInverse
    (C := ⊤) (hker ▸ Submodule.isTopCompl_bot_top) hQ
  exact h.isImmersionAtOfComplement (hlin ▸ hker)

/-- **The immersion theorem on Banach manifolds.** A `C^n` map `f`, `1 ≤ n`, on an open set
`s ∋ x`, between manifolds over `ℝ` or `ℂ` with boundaryless models, the model of the target being
a Banach space, is an immersion at `x` with complement `F` exactly when `mfderiv I J f x` has a
continuous linear left inverse and `F` is isomorphic to a topological complement of its range
[Diez–Rudolph, Proposition 3.3(2) and Remarks 3.6(2)]. -/
theorem ContMDiffOn.isImmersionAtOfComplement_iff (hf : ContMDiffOn I J n f s)
    (hs : IsOpen s) (hx : x ∈ s) (hn : 1 ≤ n) :
    IsImmersionAtOfComplement F I J n f x ↔ (mfderiv I J f x).HasLeftInverse ∧
      ∃ Q : Submodule 𝕜 E', Q.IsTopCompl (mfderiv I J f x).range ∧ Nonempty (F ≃L[𝕜] Q) := by
  refine ⟨fun h ↦ ?_, fun ⟨hT, Q, hQ, ⟨e⟩⟩ ↦
    (hf.isImmersionAtOfComplement_of_isTopCompl hs hx hn hT hQ).trans_F e.symm⟩
  have hn0 : n ≠ 0 := (zero_lt_one.trans_le hn).ne'
  exact ⟨isDiffImmersionAt_iff.1 (h.isDiffImmersionAt hn0), h.exists_isTopCompl_range_mfderiv hn0⟩

/-- **The immersion theorem on Banach manifolds, global form.** A `C^n` map `f`, `1 ≤ n`, between
manifolds over `ℝ` or `ℂ` with boundaryless models, the model of the target being a Banach space,
is an immersion with complement `F` exactly when at every point `x` the derivative
`mfderiv I J f x` has a continuous linear left inverse and `F` is isomorphic to a topological
complement of its range. -/
theorem ContMDiff.isImmersionOfComplement_iff (hf : ContMDiff I J n f) (hn : 1 ≤ n) :
    IsImmersionOfComplement F I J n f ↔ ∀ x, (mfderiv I J f x).HasLeftInverse ∧
      ∃ Q : Submodule 𝕜 E', Q.IsTopCompl (mfderiv I J f x).range ∧ Nonempty (F ≃L[𝕜] Q) :=
  forall_congr' fun x ↦
    hf.contMDiffOn.isImmersionAtOfComplement_iff isOpen_univ (mem_univ x) hn
