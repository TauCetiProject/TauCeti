/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.Analysis.Normed.Operator.Bilinear
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic

/-!
# Saddle-point problems

Given bounded bilinear forms `a` on `V × V` and `b` on `V × Q`, bundled as
`A : V →L[𝕜] V⋆` and `B : V →L[𝕜] Q⋆` (so `A u v = a(u, v)` and `B v q = b(v, q)`), and data
`f ∈ V⋆`, `g ∈ Q⋆`, the saddle-point (or mixed) problem asks for `(u, p) ∈ V × Q` with

* `a(u, v) + b(v, p) = f(v)` for all `v ∈ V`, and
* `b(u, q) = g(q)` for all `q ∈ Q`.

This is the abstract form of mixed formulations such as the Stokes problem and the mixed form
of a diffusion problem, and its Galerkin approximation on pairs of subspaces gives mixed finite
element methods.

The stability of the problem is governed by two inf-sup conditions with explicit constants:
`α ‖v‖ ≤ ‖a(v, ·)‖` on the kernel `ker B` (the norm being that of the restriction to `ker B`),
and `β ‖q‖ ≤ ‖b(·, q)‖` on `Q`.

## Main definitions and results

* `TauCeti.IsMixedSolution A B f g u p`: `(u, p)` solves the saddle-point problem with data
  `(f, g)`; `TauCeti.isMixedSolution_iff` states it pointwise.
* `TauCeti.IsMixedSolution.unique`: if `w ↦ a(w, ·)` is injective as a map from `ker B` to
  functionals on `ker B`, and `q ↦ b(·, q)` is injective, solutions are unique.
* `TauCeti.norm_le_of_isMixedSolution`: the a priori bounds
  `‖u‖ ≤ ‖f‖ / α + (1 + ‖A‖ / α) ‖g‖ / β` and
  `‖p‖ ≤ (1 + ‖A‖ / α) ‖f‖ / β + (‖A‖ / β²) (1 + ‖A‖ / α) ‖g‖`
  when `V` is reflexive and both inf-sup conditions hold.

The a priori bounds lift `g` through `B` by
`TauCeti.exists_apply_eq_and_mul_norm_le_of_mul_norm_le_norm_flip`, which needs the
reflexivity of `V` only.

## References

* A. Ern and J.-L. Guermond, *Finite Elements II: Galerkin Approximation, Elliptic and Mixed
  PDEs*, Springer, 2021: Theorem 49.13 and (49.38).
* D. Boffi, F. Brezzi and M. Fortin, *Mixed Finite Element Methods and Applications*,
  Springer, 2013, §4.2.
-/

public section

open Function NormedSpace

namespace TauCeti

section Basic

variable {𝕜 V Q : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedAddCommGroup Q] [NormedSpace 𝕜 Q]
  {A : V →L[𝕜] StrongDual 𝕜 V} {B : V →L[𝕜] StrongDual 𝕜 Q}
  {f f' : StrongDual 𝕜 V} {g g' : StrongDual 𝕜 Q} {u u' : V} {p p' : Q}

variable (A B f g u p) in
/-- `(u, p)` solves the saddle-point problem with data `(f, g)` for the bilinear forms
`a(u, v) = A u v` and `b(v, q) = B v q`: `a(u, v) + b(v, p) = f(v)` for all `v` and
`b(u, q) = g(q)` for all `q`. Both equations are stated as equalities of functionals;
`TauCeti.isMixedSolution_iff` gives the pointwise form. -/
structure IsMixedSolution : Prop where
  /-- The first equation, `a(u, ·) + b(·, p) = f`. -/
  first : A u + B.flip p = f
  /-- The second equation (the constraint), `b(u, ·) = g`. -/
  second : B u = g

/-- The pointwise form of the saddle-point problem: `a(u, v) + b(v, p) = f(v)` for all `v` and
`b(u, q) = g(q)` for all `q`. -/
theorem isMixedSolution_iff :
    IsMixedSolution A B f g u p ↔ (∀ v, A u v + B v p = f v) ∧ ∀ q, B u q = g q := by
  refine ⟨fun h ↦ ⟨fun v ↦ ?_, fun q ↦ ?_⟩, fun h ↦ ⟨?_, ?_⟩⟩
  · simpa using congr($(h.first) v)
  · rw [h.second]
  · ext v
    simpa using h.1 v
  · ext q
    exact h.2 q

/-- The saddle-point problem is linear: the difference of two solutions solves the problem with
the difference of the data. -/
theorem IsMixedSolution.sub (h : IsMixedSolution A B f g u p)
    (h' : IsMixedSolution A B f' g' u' p') :
    IsMixedSolution A B (f - f') (g - g') (u - u') (p - p') where
  first := by rw [map_sub, map_sub, ← h.first, ← h'.first]; abel
  second := by rw [map_sub, h.second, h'.second]

/-- **Uniqueness for the saddle-point problem.** If `w ∈ ker B` with `a(w, v) = 0` for all
`v ∈ ker B` forces `w = 0`, and `q ↦ b(·, q)` is injective, then the saddle-point problem has at
most one solution for given data. -/
theorem IsMixedSolution.unique
    (hA : ∀ w ∈ B.ker, (∀ v ∈ B.ker, A w v = 0) → w = 0)
    (hB : Injective B.flip) (h : IsMixedSolution A B f g u p)
    (h' : IsMixedSolution A B f g u' p') : u = u' ∧ p = p' := by
  have hd := h.sub h'
  rw [sub_self, sub_self] at hd
  have hker : u - u' ∈ B.ker := LinearMap.mem_ker.2 hd.second
  have hu : u - u' = 0 := hA _ hker fun v hv ↦ by
    have hv : B v = 0 := LinearMap.mem_ker.1 hv
    simpa [hv] using congr($(hd.first) v)
  refine ⟨sub_eq_zero.1 hu, hB ?_⟩
  have := hd.first
  rwa [hu, map_zero, zero_add, map_sub, sub_eq_zero] at this

end Basic

section Bounds

variable {𝕜 V Q : Type*} [RCLike 𝕜]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedAddCommGroup Q] [NormedSpace 𝕜 Q]
  {A : V →L[𝕜] StrongDual 𝕜 V} {B : V →L[𝕜] StrongDual 𝕜 Q}
  {f : StrongDual 𝕜 V} {g : StrongDual 𝕜 Q} {u : V} {p : Q}

/-- **A priori bounds for the saddle-point problem.** Let `V` be reflexive, let `a` satisfy the
inf-sup condition `α ‖v‖ ≤ ‖a(v, ·)|_{ker B}‖` on `ker B`, and let `b` satisfy the inf-sup
condition `β ‖q‖ ≤ ‖b(·, q)‖` with `0 < α` and `0 < β`. Then every solution `(u, p)` with data
`(f, g)` satisfies `‖u‖ ≤ ‖f‖ / α + (1 + ‖A‖ / α) ‖g‖ / β` and
`‖p‖ ≤ (1 + ‖A‖ / α) ‖f‖ / β + (‖A‖ / β²) (1 + ‖A‖ / α) ‖g‖`.
Ern–Guermond II, Theorem 49.13, (49.38a) and (49.38b). -/
theorem norm_le_of_isMixedSolution (hV : Surjective (inclusionInDoubleDual 𝕜 V)) {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β)
    (hA : ∀ v : B.ker, α * ‖v‖ ≤ ‖(A v).comp (B.ker).subtypeL‖)
    (hB : ∀ q, β * ‖q‖ ≤ ‖B.flip q‖) (h : IsMixedSolution A B f g u p) :
    ‖u‖ ≤ ‖f‖ / α + (1 + ‖A‖ / α) * ‖g‖ / β ∧
      ‖p‖ ≤ (1 + ‖A‖ / α) * ‖f‖ / β + ‖A‖ / β ^ 2 * (1 + ‖A‖ / α) * ‖g‖ := by
  -- Lift `g` to `w` with `B w = g` and `β ‖w‖ ≤ ‖g‖`; then `u - w` lies in `ker B`.
  obtain ⟨w, hw, hwn⟩ := exists_apply_eq_and_mul_norm_le_of_mul_norm_le_norm_flip hV B hβ hB g
  have hker : u - w ∈ B.ker := LinearMap.mem_ker.2 (by simp [h.second, hw])
  -- On `ker B`, `a(u - w, v) = f(v) - a(w, v)`, so `α ‖u - w‖ ≤ ‖f‖ + ‖A‖ ‖w‖`.
  have hkern : α * ‖u - w‖ ≤ ‖f‖ + ‖A‖ * ‖w‖ := by
    refine (hA ⟨u - w, hker⟩).trans
      (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_)
    have hv : B v = 0 := LinearMap.mem_ker.1 v.property
    have hf : A u v = f v := by simpa [hv] using congr($(h.first) (v : V))
    calc ‖(A (u - w)).comp (B.ker).subtypeL v‖ = ‖f v - A w v‖ := by
          simp [hf]
      _ ≤ ‖f v‖ + ‖A w v‖ := norm_sub_le _ _
      _ ≤ ‖f‖ * ‖(v : V)‖ + ‖A‖ * ‖w‖ * ‖(v : V)‖ := by
          grw [f.le_opNorm, (A w).le_opNorm, A.le_opNorm]
      _ = (‖f‖ + ‖A‖ * ‖w‖) * ‖v‖ := by rw [Submodule.norm_coe]; ring
  have hw' : ‖w‖ ≤ ‖g‖ / β := by rwa [le_div_iff₀' hβ]
  have hu : ‖u‖ ≤ ‖f‖ / α + (1 + ‖A‖ / α) * ‖g‖ / β := by
    have hdiff : ‖u - w‖ ≤ (‖f‖ + ‖A‖ * ‖w‖) / α := by rwa [le_div_iff₀' hα]
    calc ‖u‖ ≤ ‖u - w‖ + ‖w‖ := norm_le_norm_sub_add u w
      _ ≤ (‖f‖ + ‖A‖ * ‖w‖) / α + ‖w‖ := by grw [hdiff]
      _ = ‖f‖ / α + (1 + ‖A‖ / α) * ‖w‖ := by ring
      _ ≤ ‖f‖ / α + (1 + ‖A‖ / α) * (‖g‖ / β) := by grw [hw']
      _ = ‖f‖ / α + (1 + ‖A‖ / α) * ‖g‖ / β := by ring
  refine ⟨hu, ?_⟩
  -- `β ‖p‖ ≤ ‖b(·, p)‖ = ‖f - a(u, ·)‖ ≤ ‖f‖ + ‖A‖ ‖u‖`, and then the bound on `u`.
  have hp : β * ‖p‖ ≤ ‖f‖ + ‖A‖ * ‖u‖ :=
    calc β * ‖p‖ ≤ ‖B.flip p‖ := hB p
      _ = ‖f - A u‖ := by rw [← h.first, add_sub_cancel_left]
      _ ≤ ‖f‖ + ‖A u‖ := norm_sub_le _ _
      _ ≤ ‖f‖ + ‖A‖ * ‖u‖ := by grw [A.le_opNorm u]
  calc ‖p‖ ≤ (‖f‖ + ‖A‖ * ‖u‖) / β := by rwa [le_div_iff₀' hβ]
    _ ≤ (‖f‖ + ‖A‖ * (‖f‖ / α + (1 + ‖A‖ / α) * ‖g‖ / β)) / β := by grw [hu]
    _ = (1 + ‖A‖ / α) * ‖f‖ / β + ‖A‖ / β ^ 2 * (1 + ‖A‖ / α) * ‖g‖ := by ring

end Bounds

end TauCeti
