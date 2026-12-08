/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.Subdifferential.MaxFormula
public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Analysis.InnerProductSpace.Dual

import Mathlib.Analysis.Normed.Affine.Convex
import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.Analysis.Convex.Intrinsic
import TauCeti.Analysis.Convex.Subdifferential.Nonempty

/-!
# Subgradients on the relative interior of the domain

Let `E` be a finite-dimensional real normed space and `f : E → EReal` a function with convex real
epigraph and effective domain `D = {x | f x ≠ ⊤}`. A convex function is bounded above by a real
number near every interior point of `D`: a small simplex around the point lies in `D`, and by
convexity `f` is at most the largest of its values at the vertices there. So at an interior point
where `f` is not `⊥` the max formula applies: the subdifferential is nonempty and the directional
derivative in each direction is the largest value of a subgradient in that direction.

When `D` has empty interior this says nothing, but the same holds at every point of the *relative*
interior `intrinsicInterior ℝ D`: restricted to the direction `V` of the affine span of `D`, the
function `v ↦ f (x + v)` has `0` as an interior point of its domain, hence a continuous linear
subgradient on `V`, and any Hahn–Banach extension of it to `E` is a subgradient of `f` at `x`,
since `f` is `⊤` off `x + V`. This is the finite-dimensional existence theorem for subgradients,
the input of the subdifferential calculus under relative-interior qualifications.

On a finite-dimensional inner product space the inner product turns the subgradients for the
evaluation pairing into the subgradients for `innerₗ E`, and the two results are restated for the
inner product.

## Main results

* `TauCeti.exists_eventually_le_of_mem_interior`: in finite dimension a convex function is bounded
  above near every interior point of its domain.
* `TauCeti.isGreatest_dirDeriv_of_mem_interior`: the max formula at an interior point of the
  domain, for the evaluation pairing.
* `TauCeti.nonempty_subdifferential_topDualPairing_of_mem_intrinsicInterior`: a continuous linear
  subgradient exists at every point of the relative interior of the domain.
* `TauCeti.mem_subdifferential_innerₗ_iff`,
  `TauCeti.subdifferential_topDualPairing_flip_eq_image_toDual`: subgradients for the inner
  product are the subgradients for the evaluation pairing, read through `innerSL` and
  `InnerProductSpace.toDual`.
* `TauCeti.nonempty_subdifferential_of_mem_intrinsicInterior`: the same existence for the inner
  product.
* `TauCeti.isGreatest_dirDeriv_innerₗ_of_mem_interior`: the max formula at an interior point of
  the domain, for the inner product.

## References

* J.-B. Hiriart-Urruty and C. Lemaréchal, *Convex Analysis and Minimization Algorithms II*,
  Grundlehren 306, Springer, 1993, Chapter X, Theorem 1.4.2, p. 47.
* J. M. Borwein and J. D. Vanderwerff, *Convex Functions*, Cambridge University Press, 2010,
  Theorem 2.4.8, p. 67.
* J. M. Borwein and A. S. Lewis, *Convex Analysis and Nonlinear Optimization*, 2nd ed., Springer,
  2006, Theorem 3.1.8, p. 36.
-/

public section

namespace TauCeti

open Set Filter Topology

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {f : E → EReal} {x : E}

/-- **Convex functions are locally bounded above in finite dimension.** A function `f : E → EReal`
with convex real epigraph on a finite-dimensional real normed space is bounded above by a real
number near every interior point of its effective domain. No hypothesis on the value `⊥` is
needed. -/
theorem exists_eventually_le_of_mem_interior (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2})
    (hx : x ∈ interior {x | f x ≠ ⊤}) : ∃ M : ℝ, ∀ᶠ y in 𝓝 x, f y ≤ M := by
  -- A simplex `convexHull ℝ (range b)` around `x` lies in the domain.
  obtain ⟨b, hxb, hbD⟩ :=
    exists_mem_interior_convexHull_affineBasis (mem_interior_iff_mem_nhds.1 hx)
  set M : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i ↦ (f (b i)).toReal
  refine ⟨M, mem_of_superset (mem_interior_iff_mem_nhds.1 hxb) (convexHull_min ?_ ?_)⟩
  · -- `f` is at most `M` at the vertices,
    rintro _ ⟨i, rfl⟩
    exact (EReal.le_coe_toReal (hbD (subset_convexHull ℝ _ ⟨i, rfl⟩))).trans
      (EReal.coe_le_coe_iff.2 (Finset.le_sup' (fun i ↦ (f (b i)).toReal) (Finset.mem_univ i)))
  · -- and the sublevel set `{y | f y ≤ M}` is convex.
    intro y₁ h₁ y₂ h₂ a c ha hc hac
    simpa [← add_mul, hac] using hf (x := (y₁, M)) (y := (y₂, M)) h₁ h₂ ha hc hac

/-- **The max formula at an interior point of the domain.** Let `f : E → EReal` have convex real
epigraph on a finite-dimensional real normed space, and let `x` be an interior point of its
effective domain with `f x ≠ ⊥`. Then for every direction `d`, the directional derivative
`dirDeriv f x d` is the greatest value of `u d` over the continuous linear subgradients `u` of `f`
at `x`; in particular the subdifferential is nonempty. -/
theorem isGreatest_dirDeriv_of_mem_interior (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2})
    (hxb : f x ≠ ⊥) (hx : x ∈ interior {x | f x ≠ ⊤}) (d : E) :
    IsGreatest ((fun u : StrongDual ℝ E => (u d : EReal)) ''
      subdifferential (topDualPairing ℝ E).flip f x) (dirDeriv f x d) :=
  let ⟨_, hM⟩ := exists_eventually_le_of_mem_interior hf hx
  isGreatest_dirDeriv_of_eventually_le hf hxb hM d

/-- **Subgradients on the relative interior.** A function `f : E → EReal` with convex real epigraph
on a finite-dimensional real normed space has a continuous linear subgradient at every point `x` of
the relative interior of its effective domain at which `f x ≠ ⊥`. -/
theorem nonempty_subdifferential_topDualPairing_of_mem_intrinsicInterior
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hxb : f x ≠ ⊥)
    (hx : x ∈ intrinsicInterior ℝ {x | f x ≠ ⊤}) :
    (subdifferential (topDualPairing ℝ E).flip f x).Nonempty := by
  set D := {x | f x ≠ ⊤}
  set V := (affineSpan ℝ D).direction
  -- The restriction `g` of `f` to `x + V` has `0` in the interior of its domain.
  set g : V → EReal := fun v ↦ f (x + v)
  have hg : Convex ℝ {p : V × ℝ | g p.1 ≤ p.2} := by
    convert (hf.translate_preimage_left (x, 0)).linear_preimage
      (V.subtype.prodMap (LinearMap.id : ℝ →ₗ[ℝ] ℝ)) using 1
    ext p
    simp [g, add_comm]
  have hg0 : (0 : V) ∈ interior {v | g v ≠ ⊤} :=
    mem_interior_iff_mem_nhds.2 (setOf_add_mem_mem_nhds_of_mem_intrinsicInterior hx)
  obtain ⟨M, hM⟩ := exists_eventually_le_of_mem_interior hg hg0
  obtain ⟨u, hu⟩ := nonempty_subdifferential_of_eventually_le hg (by simpa [g] using hxb) hM
  -- A Hahn–Banach extension of a subgradient of `g` at `0` is a subgradient of `f` at `x`,
  -- because `f` is `⊤` off `x + V`.
  obtain ⟨w, hw, -⟩ := exists_extension_norm_eq V u
  have hxD : x ∈ D := intrinsicInterior_subset hx
  refine ⟨w, (mem_subdifferential_iff _).2 ⟨hxb, hxD, fun z ↦ ?_⟩⟩
  by_cases hz : f z = ⊤
  · simp [hz]
  have hzx : z - x ∈ V :=
    AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ D hz) (subset_affineSpan ℝ D hxD)
  have h := ((mem_subdifferential_iff _).1 hu).2.2 ⟨z - x, hzx⟩
  rw [sub_zero, LinearMap.flip_apply, topDualPairing_apply, ← hw] at h
  simpa [g] using h

end Normed

section InnerProduct

open InnerProductSpace RealInnerProductSpace

/-- A vector `y` is a subgradient of `f` at `x` for the inner product exactly when the functional
`innerSL ℝ y = ⟪y, ·⟫` is a subgradient of `f` at `x` for the evaluation pairing. -/
theorem mem_subdifferential_innerₗ_iff {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : E → EReal} {x y : E} :
    y ∈ subdifferential (innerₗ E) f x ↔
      innerSL ℝ y ∈ subdifferential (topDualPairing ℝ E).flip f x := by
  simp [real_inner_comm]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f : E → EReal} {x : E}

/-- On a real Hilbert space the continuous linear subgradients of `f` at `x` are the images under
`InnerProductSpace.toDual` of its subgradients for the inner product. -/
theorem subdifferential_topDualPairing_flip_eq_image_toDual [CompleteSpace E] :
    subdifferential (topDualPairing ℝ E).flip f x =
      toDual ℝ E '' subdifferential (innerₗ E) f x := by
  ext u
  rw [← (toDual ℝ E).apply_symm_apply u, (toDual ℝ E).injective.mem_set_image]
  exact mem_subdifferential_innerₗ_iff.symm

variable [FiniteDimensional ℝ E]

/-- **Subgradients on the relative interior.** A function `f : E → EReal` with convex real epigraph
on a finite-dimensional real inner product space has a subgradient for the inner product at every
point `x` of the relative interior of its effective domain at which `f x ≠ ⊥`. -/
theorem nonempty_subdifferential_of_mem_intrinsicInterior
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hxb : f x ≠ ⊥)
    (hx : x ∈ intrinsicInterior ℝ {x | f x ≠ ⊤}) :
    (subdifferential (innerₗ E) f x).Nonempty := by
  have h := nonempty_subdifferential_topDualPairing_of_mem_intrinsicInterior hf hxb hx
  rw [subdifferential_topDualPairing_flip_eq_image_toDual] at h
  exact h.of_image

/-- **The max formula at an interior point of the domain, for the inner product.** Let
`f : E → EReal` have convex real epigraph on a finite-dimensional real inner product space, and let
`x` be an interior point of its effective domain with `f x ≠ ⊥`. Then for every direction `d`, the
directional derivative `dirDeriv f x d` is the greatest value of `⟪d, y⟫` over the subgradients `y`
of `f` at `x` for the inner product. -/
theorem isGreatest_dirDeriv_innerₗ_of_mem_interior (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2})
    (hxb : f x ≠ ⊥) (hx : x ∈ interior {x | f x ≠ ⊤}) (d : E) :
    IsGreatest ((fun y : E => (⟪d, y⟫ : EReal)) '' subdifferential (innerₗ E) f x)
      (dirDeriv f x d) := by
  have h := isGreatest_dirDeriv_of_mem_interior hf hxb hx d
  rw [subdifferential_topDualPairing_flip_eq_image_toDual, image_image] at h
  simpa only [toDual_apply_apply, real_inner_comm] using h

end InnerProduct

end TauCeti
