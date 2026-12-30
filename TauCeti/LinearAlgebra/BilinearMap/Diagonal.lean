/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.LinearAlgebra.Span.Basic

/-!
# Comparing diagonals of bilinear maps

Over a commutative semiring the diagonal of a bilinear map is determined by its values on a spanning
family and the pairwise sums of opposite entries. This criterion for comparing quadratic
expressions works even when division by two is unavailable.
-/

public section

/-- Two bilinear maps have the same diagonal if their diagonal and symmetrization agree
on a spanning family. -/
theorem LinearMap.apply_self_eq_of_span_range_eq_top
    {R M N ι : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] (B C : M →ₗ[R] M →ₗ[R] N) {v : ι → M}
    (hv : Submodule.span R (Set.range v) = ⊤)
    (hd : ∀ i, B (v i) (v i) = C (v i) (v i))
    (hs : ∀ i j, B (v i) (v j) + B (v j) (v i) = C (v i) (v j) + C (v j) (v i))
    (x : M) : B x x = C x x := by
  have h : B + B.flip = C + C.flip :=
    LinearMap.ext_on_range hv fun i ↦ LinearMap.ext_on_range hv (hs i)
  have hx : x ∈ Submodule.span R (Set.range v) := hv ▸ Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨i, rfl⟩ := hx
    exact hd i
  | zero => simp
  | smul a x _ hx => simp only [map_smul, LinearMap.smul_apply, hx]
  | add x y _ _ hx hy =>
    have hxy := LinearMap.congr_fun (LinearMap.congr_fun h x) y
    simp only [LinearMap.add_apply, LinearMap.flip_apply] at hxy
    simp only [map_add, LinearMap.add_apply, hx, hy]
    grind
