/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Friedrichs.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian.Initial.Basic
import TauCeti.Analysis.InnerProductSpace.LinearPMap.Friedrichs.Transport
import TauCeti.Analysis.InnerProductSpace.LinearPMap.SelfAdjoint
import TauCeti.MeasureTheory.Function.Lp.Star

/-!
# The Friedrichs Laplacian of a Riemannian manifold

Let `M` be a smooth Riemannian manifold without boundary, Hausdorff and σ-compact, with its
Riemannian volume `dV`; it need be neither connected nor complete. The initial Laplacian `Δ₀`
(`TauCeti.Manifold.initialNegLaplacian`), the nonnegative Laplacian `Δ = −div grad` on the classes
in `L²(M, dV)` of compactly supported smooth complex functions, is densely defined, symmetric and
nonnegative. Its Friedrichs extension is the **Friedrichs Laplacian** `Δ_F`
(`TauCeti.Manifold.friedrichsNegLaplacian`), a nonnegative self-adjoint operator on `L²(M, dV)`
with `Δ₀ ⊆ Δ_F ⊆ Δ₀†`, where `Δ₀†` is the maximal Laplacian.

So every Riemannian manifold carries a self-adjoint Laplacian. In general it is not the only
self-adjoint extension of `Δ₀`: on the interval `(0, 1)`, the Friedrichs Laplacian is the Laplacian
with Dirichlet boundary conditions, and the one with Neumann boundary conditions is another. If
`Δ₀` is essentially self-adjoint, then `Δ_F` is its closure
(`TauCeti.Manifold.friedrichsNegLaplacian_eq_closure`).

## Main definitions

* `TauCeti.Manifold.friedrichsNegLaplacian I M`: the Friedrichs Laplacian `Δ_F`.

## Main results

* `TauCeti.Manifold.isSelfAdjoint_friedrichsNegLaplacian`: `Δ_F` is self-adjoint.
* `TauCeti.Manifold.re_inner_friedrichsNegLaplacian_self_nonneg`: `Δ_F` is nonnegative.
* `TauCeti.Manifold.initialNegLaplacian_le_friedrichsNegLaplacian`,
  `TauCeti.Manifold.friedrichsNegLaplacian_le_adjoint`: `Δ₀ ⊆ Δ_F ⊆ Δ₀†`, and
  `TauCeti.Manifold.friedrichsNegLaplacian_toL2`: `Δ_F [u] = [Δu]` for a test function `u`.
* `TauCeti.Manifold.star_mem_domain_friedrichsNegLaplacian_iff`,
  `TauCeti.Manifold.friedrichsNegLaplacian_star`: `Δ_F` commutes with complex conjugation.
* `TauCeti.Manifold.friedrichsNegLaplacian_eq_closure`: `Δ_F` is the closure of `Δ₀` when that
  closure is self-adjoint.

## References

* A. Grigor'yan, *Heat Kernel and Analysis on Manifolds*, AMS/IP Studies in Advanced
  Mathematics 47 (2009), Chapter 4.
* G. Teschl, *Mathematical Methods in Quantum Mechanics*, AMS (2009), §2.3,
  Theorems 2.12 and 2.13.
-/

public section

noncomputable section

open Bundle MeasureTheory
open scoped ContDiff Manifold InnerProductSpace

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [SigmaCompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

variable {I M} in
/-- The initial Laplacian is symmetric with lower bound `0`. -/
theorem isSymmetricBoundedBelow_initialNegLaplacian :
    (initialNegLaplacian I M).IsSymmetricBoundedBelow 0 where
  isFormalAdjoint := isFormalAdjoint_initialNegLaplacian
  mul_norm_sq_le_re_inner x := by
    rw [zero_mul, inner_re_symm]
    exact re_inner_initialNegLaplacian_self_nonneg x

/-- **The Friedrichs Laplacian** `Δ_F` of a smooth Riemannian manifold without boundary, complete
or not: the nonnegative self-adjoint operator on `L²(M, dV)` that is the Friedrichs extension of
the Laplacian `Δ = −div grad` on compactly supported smooth functions,
`TauCeti.Manifold.initialNegLaplacian`. -/
def friedrichsNegLaplacian :
    Lp ℂ 2 (riemannianVolume I M) →ₗ.[ℂ] Lp ℂ 2 (riemannianVolume I M) :=
  LinearPMap.friedrichsExtension (isSymmetricBoundedBelow_initialNegLaplacian (I := I) (M := M))
    dense_domain_initialNegLaplacian

/-- The Friedrichs Laplacian is the Friedrichs extension of the initial Laplacian. -/
theorem friedrichsNegLaplacian_eq_friedrichsExtension :
    friedrichsNegLaplacian I M =
      LinearPMap.friedrichsExtension isSymmetricBoundedBelow_initialNegLaplacian
        dense_domain_initialNegLaplacian :=
  (rfl)

variable {I M}

/-- **The Friedrichs Laplacian is self-adjoint.** -/
theorem isSelfAdjoint_friedrichsNegLaplacian : IsSelfAdjoint (friedrichsNegLaplacian I M) :=
  LinearPMap.isSelfAdjoint_friedrichsExtension _ _

/-- The Friedrichs Laplacian is densely defined. -/
theorem dense_domain_friedrichsNegLaplacian :
    Dense ((friedrichsNegLaplacian I M).domain : Set (Lp ℂ 2 (riemannianVolume I M))) :=
  isSelfAdjoint_friedrichsNegLaplacian.dense_domain

/-- The Friedrichs Laplacian extends the initial Laplacian: `Δ₀ ⊆ Δ_F`. -/
theorem initialNegLaplacian_le_friedrichsNegLaplacian :
    initialNegLaplacian I M ≤ friedrichsNegLaplacian I M :=
  LinearPMap.le_friedrichsExtension _ _

/-- The Friedrichs Laplacian is contained in the maximal Laplacian: `Δ_F ⊆ Δ₀†`. -/
theorem friedrichsNegLaplacian_le_adjoint :
    friedrichsNegLaplacian I M ≤ (initialNegLaplacian I M).adjoint :=
  LinearPMap.friedrichsExtension_le_adjoint _ _

/-- The class of a test function lies in the domain of the Friedrichs Laplacian. -/
theorem toL2_mem_domain_friedrichsNegLaplacian (u : LieTestFunction I M) :
    LieTestFunction.toL2 (riemannianVolume I M) u ∈ (friedrichsNegLaplacian I M).domain :=
  initialNegLaplacian_le_friedrichsNegLaplacian.1 (mem_domain_initialNegLaplacian_iff.2 ⟨u, rfl⟩)

/-- The Friedrichs Laplacian maps the class of a test function `u` to the class of `Δu`. -/
@[simp]
theorem friedrichsNegLaplacian_toL2 (u : LieTestFunction I M)
    (hu : LieTestFunction.toL2 (riemannianVolume I M) u ∈ (friedrichsNegLaplacian I M).domain) :
    friedrichsNegLaplacian I M ⟨LieTestFunction.toL2 (riemannianVolume I M) u, hu⟩ =
      LieTestFunction.toL2 (riemannianVolume I M) (testNegLaplacian I M u) := by
  rw [← initialNegLaplacian_toL2 u (mem_domain_initialNegLaplacian_iff.2 ⟨u, rfl⟩)]
  exact (initialNegLaplacian_le_friedrichsNegLaplacian.2 rfl).symm

/-- **The Friedrichs Laplacian is nonnegative.** -/
theorem re_inner_friedrichsNegLaplacian_self_nonneg (x : (friedrichsNegLaplacian I M).domain) :
    0 ≤ RCLike.re ⟪(x : Lp ℂ 2 (riemannianVolume I M)), friedrichsNegLaplacian I M x⟫_ℂ := by
  have h := LinearPMap.mul_norm_sq_le_re_inner_friedrichsExtension
    isSymmetricBoundedBelow_initialNegLaplacian dense_domain_initialNegLaplacian x
  rwa [zero_mul, inner_re_symm] at h

/-- **If the initial Laplacian is essentially self-adjoint, the Friedrichs Laplacian is its
closure.** -/
theorem friedrichsNegLaplacian_eq_closure
    (h : IsSelfAdjoint (initialNegLaplacian I M).closure) :
    friedrichsNegLaplacian I M = (initialNegLaplacian I M).closure :=
  LinearPMap.friedrichsExtension_eq_closure _ _ h

/-! ### Complex conjugation -/

/-- Complex conjugation maps the graph of the Friedrichs Laplacian onto itself. -/
theorem star_mem_graph_friedrichsNegLaplacian_iff {f g : Lp ℂ 2 (riemannianVolume I M)} :
    (star f, star g) ∈ (friedrichsNegLaplacian I M).graph ↔
      (f, g) ∈ (friedrichsNegLaplacian I M).graph := by
  have key {f g : Lp ℂ 2 (riemannianVolume I M)} (h : (f, g) ∈ (initialNegLaplacian I M).graph) :
      (star f, star g) ∈ (initialNegLaplacian I M).graph := by
    obtain ⟨x, rfl, rfl⟩ := (initialNegLaplacian I M).mem_graph_iff.1 h
    exact (initialNegLaplacian I M).mem_graph_iff.2 ⟨_, rfl, initialNegLaplacian_star x⟩
  exact LinearPMap.map_mem_graph_friedrichsExtension_iff
    isSymmetricBoundedBelow_initialNegLaplacian dense_domain_initialNegLaplacian
    isSymmetricBoundedBelow_initialNegLaplacian dense_domain_initialNegLaplacian
    (starₗᵢ ℂ : Lp ℂ 2 (riemannianVolume I M) ≃ₗᵢ⋆[ℂ] Lp ℂ 2 (riemannianVolume I M))
    fun f g ↦ ⟨fun h ↦ by simpa using key h, key⟩

/-- A class lies in the domain of the Friedrichs Laplacian exactly when its complex conjugate
does. -/
@[simp]
theorem star_mem_domain_friedrichsNegLaplacian_iff {f : Lp ℂ 2 (riemannianVolume I M)} :
    star f ∈ (friedrichsNegLaplacian I M).domain ↔ f ∈ (friedrichsNegLaplacian I M).domain := by
  have key {f : Lp ℂ 2 (riemannianVolume I M)} (h : f ∈ (friedrichsNegLaplacian I M).domain) :
      star f ∈ (friedrichsNegLaplacian I M).domain :=
    LinearPMap.mem_domain_of_mem_graph (star_mem_graph_friedrichsNegLaplacian_iff.2
      ((friedrichsNegLaplacian I M).mem_graph ⟨f, h⟩))
  exact ⟨fun h ↦ star_star f ▸ key h, key⟩

/-- **The Friedrichs Laplacian commutes with complex conjugation:**
`Δ_F (star f) = star (Δ_F f)`. -/
@[simp]
theorem friedrichsNegLaplacian_star (f : (friedrichsNegLaplacian I M).domain)
    (hf : star (f : Lp ℂ 2 (riemannianVolume I M)) ∈ (friedrichsNegLaplacian I M).domain) :
    friedrichsNegLaplacian I M ⟨star (f : Lp ℂ 2 (riemannianVolume I M)), hf⟩ =
      star (friedrichsNegLaplacian I M f) :=
  (friedrichsNegLaplacian I M).mem_graph_snd_inj (LinearPMap.mem_graph _ _)
    (star_mem_graph_friedrichsNegLaplacian_iff.2 ((friedrichsNegLaplacian I M).mem_graph f)) rfl

end TauCeti.Manifold
