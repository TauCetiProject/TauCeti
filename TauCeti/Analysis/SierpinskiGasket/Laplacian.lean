/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SierpinskiGasket.Network

/-!
# The Laplacian on the Sierpiński gasket

Kigami's Laplacian on the gasket is a limit of the renormalised graph Laplacians of the level
networks. For functions `f` and `u` on the plane and a set `K`, write `Δf = u` on `K`
(`IsLaplacianOn K f u`) when `f` and `u` are continuous on `K` and
`(3/2) 5^m ∑_(y ∼_m x) (f(y) - f(x)) → u(x)` uniformly in the non-boundary vertices `x` of level
`m`, the sum running over the neighbours of `x` in the level-`m` graph
(`isLaplacianOn_iff`). In terms of the Laplacian `L_m` of `levelNetwork m`,
whose conductances are `(5/3)^m`, the level sum is `-(3/2) 3^m (L_m f)(x)`, and this is the form
the definition uses (`neg_mul_levelNetwork_laplacian_mulVec_apply`).

The factor `5^m = (5/3)^m 3^m` is the energy renormalisation times the inverse of the mass
`3^(-m)` of a cell of level `m`, and `3/2` is the inverse of `2/3`, the integral of the tent
function at a junction point in units of `3^(-m)`.

The Laplacian is linear (`IsLaplacianOn.add`, `IsLaplacianOn.const_smul`, `IsLaplacianOn.sub`)
and vanishes on constants (`isLaplacianOn_const`). The level sums at a vertex outside the corners
determine the value of the Laplacian there, so the Laplacian of `f` is determined on the
non-corner vertices (`IsLaplacianOn.eqOn_vertexSet_sdiff_vertices_zero`). These vertices are
dense in every attractor `K` of the Sierpiński system (`closure_vertexSet_sdiff_vertices_zero`),
so on such a set the Laplacian, being continuous, is unique (`IsLaplacianOn.eqOn_of_isAttractor`).
When `K` contains every vertex, only the values of `f` and `u` on `K` matter
(`IsLaplacianOn.congr`).

## Main definitions

* `TauCeti.SierpinskiGasket.IsLaplacianOn`: the relation `Δf = u` on a set `K`.

## Main results

* `TauCeti.SierpinskiGasket.neg_mul_levelNetwork_laplacian_mulVec_apply`: the scaled Laplacian of
  the level network is the sum `(3/2) 5^m ∑_(y ∼_m x) (f(y) - f(x))`.
* `TauCeti.SierpinskiGasket.isLaplacianOn_iff`: the definition in terms of
  the sums `(3/2) 5^m ∑_(y ∼_m x) (f(y) - f(x))` over neighbours in the level graph.
* `TauCeti.SierpinskiGasket.IsLaplacianOn.eqOn_of_isAttractor`: on an attractor, `Δf = u` and
  `Δf = v` force `u = v`.

## References

* J. Kigami, *Harmonic calculus on p.c.f. self-similar sets*, Trans. Amer. Math. Soc. 335
  (1993), 721–755, Definition 6.1 and Example 8.2.
* R. S. Strichartz, *Analysis on fractals*, Notices Amer. Math. Soc. 46 (1999), 1199–1208,
  eq. (9).
-/

public section

noncomputable section

open Set
open scoped Matrix

namespace TauCeti.SierpinskiGasket

/-! ### The Laplacian -/

/-- **The scaled level Laplacian as a sum over neighbours.** For the Laplacian `L_m` of the level
network, `-(3/2) 3^m (L_m f)(x) = (3/2) 5^m ∑_(y ∼_m x) (f(y) - f(x))`, for every function `f` on
the vertices of level `m`. -/
theorem neg_mul_levelNetwork_laplacian_mulVec_apply (m : ℕ) (f : ↥(vertices m) → ℝ)
    (x : ↥(vertices m)) :
    -(3 / 2 * 3 ^ m) * ((levelNetwork m).laplacian *ᵥ f) x =
      3 / 2 * 5 ^ m * ∑ y : ↥(vertices m) with s(x.val, y.val) ∈ edges m, (f y - f x) := by
  have hsum : ∑ y : ↥(vertices m) with s(x.val, y.val) ∈ edges m, (f y - f x) =
      -∑ y : ↥(vertices m) with s(x.val, y.val) ∈ edges m, (f x - f y) := by
    rw [← Finset.sum_neg_distrib]
    simp
  rw [levelNetwork_laplacian_mulVec_apply, hsum,
    show (5 : ℝ) ^ m = 3 ^ m * (5 / 3) ^ m by rw [← mul_pow]; norm_num]
  ring

/-- `Δf = u` on `K`: `f` and `u` are continuous on `K`, and the scaled level Laplacians
`(3/2) 5^m ∑_(y ∼_m x) (f(y) - f(x))` converge to `u(x)` uniformly in the vertices `x` of level `m`
outside the corners. In terms of the Laplacian `L_m` of the level network, the level sum is
`-(3/2) 3^m (L_m f)(x)`.

The set `K`, in applications the gasket, enters only through the continuity conditions: the
uniform convergence is required at all non-corner vertices of level `m`, whether or not they lie
in `K`. -/
def IsLaplacianOn (K : Set Plane) (f u : Plane → ℝ) : Prop :=
  ContinuousOn f K ∧ ContinuousOn u K ∧
    ∀ ε > 0, ∃ M : ℕ, ∀ m ≥ M, ∀ x : ↥(vertices m), (x : Plane) ∉ vertices 0 →
      |-(3 / 2 * 3 ^ m) * ((levelNetwork m).laplacian *ᵥ fun y ↦ f y) x - u x| ≤ ε

/-- The defining formula of `IsLaplacianOn`. -/
theorem isLaplacianOn_def {K : Set Plane} {f u : Plane → ℝ} :
    IsLaplacianOn K f u ↔ ContinuousOn f K ∧ ContinuousOn u K ∧
      ∀ ε > 0, ∃ M : ℕ, ∀ m ≥ M, ∀ x : ↥(vertices m), (x : Plane) ∉ vertices 0 →
        |-(3 / 2 * 3 ^ m) * ((levelNetwork m).laplacian *ᵥ fun y ↦ f y) x - u x| ≤ ε :=
  Iff.rfl

/-- **The Laplacian through the level graphs.** `Δf = u` on `K` exactly when `f` and `u` are
continuous on `K` and `(3/2) 5^m ∑_(y ∼_m x) (f(y) - f(x)) → u(x)` uniformly in the vertices `x`
of level `m` outside the corners, the sum running over the neighbours `y` of `x` in the level-`m`
graph, the vertices with `s(x, y)` an edge of level `m`. -/
theorem isLaplacianOn_iff {K : Set Plane} {f u : Plane → ℝ} :
    IsLaplacianOn K f u ↔ ContinuousOn f K ∧ ContinuousOn u K ∧
      ∀ ε > 0, ∃ M : ℕ, ∀ m ≥ M, ∀ x : ↥(vertices m), (x : Plane) ∉ vertices 0 →
        |3 / 2 * 5 ^ m * ∑ y : ↥(vertices m) with s(x.val, y.val) ∈ edges m, (f y - f x) -
          u x| ≤ ε := by
  simp only [isLaplacianOn_def, neg_mul_levelNetwork_laplacian_mulVec_apply]

namespace IsLaplacianOn

variable {K : Set Plane} {f g u v : Plane → ℝ}

/-- A function with a Laplacian on `K` is continuous on `K`. -/
theorem continuousOn (h : IsLaplacianOn K f u) : ContinuousOn f K :=
  h.1

/-- The Laplacian of a function on `K` is continuous on `K`. -/
theorem continuousOn_laplacian (h : IsLaplacianOn K f u) : ContinuousOn u K :=
  h.2.1

/-- `Δf = u` on `K` implies `Δf = u` on every subset of `K`. -/
theorem mono {K' : Set Plane} (h : IsLaplacianOn K f u) (hK : K' ⊆ K) : IsLaplacianOn K' f u :=
  ⟨h.1.mono hK, h.2.1.mono hK, h.2.2⟩

/-- The Laplacian is additive. -/
theorem add (hf : IsLaplacianOn K f u) (hg : IsLaplacianOn K g v) :
    IsLaplacianOn K (f + g) (u + v) := by
  refine ⟨hf.1.add hg.1, hf.2.1.add hg.2.1, fun ε hε ↦ ?_⟩
  obtain ⟨M, hM⟩ := hf.2.2 (ε / 2) (half_pos hε)
  obtain ⟨M', hM'⟩ := hg.2.2 (ε / 2) (half_pos hε)
  refine ⟨max M M', fun m hm x hx ↦ ?_⟩
  have h₁ := hM m (le_of_max_le_left hm) x hx
  have h₂ := hM' m (le_of_max_le_right hm) x hx
  have hsplit : (fun y : ↥(vertices m) ↦ (f + g) y) =
      (fun y : ↥(vertices m) ↦ f y) + fun y : ↥(vertices m) ↦ g y := rfl
  rw [hsplit, Matrix.mulVec_add, Pi.add_apply, Pi.add_apply]
  calc _ = |(-(3 / 2 * 3 ^ m) * ((levelNetwork m).laplacian *ᵥ fun y ↦ f y) x - u x) +
          (-(3 / 2 * 3 ^ m) * ((levelNetwork m).laplacian *ᵥ fun y ↦ g y) x - v x)| := by
        congr 1
        ring
    _ ≤ ε / 2 + ε / 2 := (abs_add_le _ _).trans (add_le_add h₁ h₂)
    _ = ε := add_halves ε

/-- The Laplacian commutes with multiplication by a constant. -/
theorem const_smul (h : IsLaplacianOn K f u) (c : ℝ) : IsLaplacianOn K (c • f) (c • u) := by
  refine ⟨h.1.const_smul c, h.2.1.const_smul c, fun ε hε ↦ ?_⟩
  have hc : 0 < |c| + 1 := by positivity
  obtain ⟨M, hM⟩ := h.2.2 (ε / (|c| + 1)) (div_pos hε hc)
  refine ⟨M, fun m hm x hx ↦ ?_⟩
  have hsplit : (fun y : ↥(vertices m) ↦ (c • f) y) = c • fun y : ↥(vertices m) ↦ f y := rfl
  rw [hsplit, Matrix.mulVec_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  calc _ = |c| * |-(3 / 2 * 3 ^ m) * ((levelNetwork m).laplacian *ᵥ fun y ↦ f y) x - u x| := by
        rw [← abs_mul]
        congr 1
        ring
    _ ≤ (|c| + 1) * (ε / (|c| + 1)) :=
        mul_le_mul (by linarith) (hM m hm x hx) (abs_nonneg _) hc.le
    _ = ε := mul_div_cancel₀ ε hc.ne'

/-- The Laplacian commutes with negation. -/
theorem neg (h : IsLaplacianOn K f u) : IsLaplacianOn K (-f) (-u) := by
  simpa using h.const_smul (-1)

/-- The Laplacian is subtractive. -/
theorem sub (hf : IsLaplacianOn K f u) (hg : IsLaplacianOn K g v) :
    IsLaplacianOn K (f - g) (u - v) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

/-- **The Laplacian is determined at the non-corner vertices.** If `Δf = u` on `K` and `Δf = v` on
`K'`, then `u` and `v` agree at every vertex other than the corners. The sets `K` and `K'` are
arbitrary and need not contain the vertices. -/
theorem eqOn_vertexSet_sdiff_vertices_zero {K' : Set Plane} (hu : IsLaplacianOn K f u)
    (hv : IsLaplacianOn K' f v) : EqOn u v (vertexSet \ (vertices 0 : Set Plane)) := by
  -- A non-corner vertex lies in `V_m` for all large `m`, and there both `u` and `v` are limits
  -- of the same scaled level sums.
  rintro x ⟨hx, hx₀⟩
  obtain ⟨n, hn⟩ := mem_vertexSet.1 hx
  refine eq_of_forall_dist_le fun ε hε ↦ ?_
  obtain ⟨M, hM⟩ := hu.2.2 (ε / 2) (half_pos hε)
  obtain ⟨M', hM'⟩ := hv.2.2 (ε / 2) (half_pos hε)
  have hm : x ∈ vertices (max n (max M M')) := monotone_vertices (le_max_left _ _) hn
  have h₁ := hM _ ((le_max_left _ _).trans (le_max_right _ _)) ⟨x, hm⟩ hx₀
  have h₂ := hM' _ ((le_max_right _ _).trans (le_max_right _ _)) ⟨x, hm⟩ hx₀
  rw [Real.dist_eq]
  rw [abs_le] at h₁ h₂ ⊢
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]

/-- `Δf = u` on a set `K` containing every vertex depends only on the values of `f` and `u` on
`K`. -/
theorem congr (h : IsLaplacianOn K f u) (hV : vertexSet ⊆ K) (hf : EqOn g f K)
    (hu : EqOn v u K) : IsLaplacianOn K g v := by
  refine ⟨h.1.congr hf, h.2.1.congr hu, fun ε hε ↦ ?_⟩
  obtain ⟨M, hM⟩ := h.2.2 ε hε
  refine ⟨M, fun m hm x hx ↦ ?_⟩
  have hK (y : ↥(vertices m)) : (y : Plane) ∈ K := hV (vertices_subset_vertexSet m y.property)
  have hfg : (fun y : ↥(vertices m) ↦ g y) = fun y : ↥(vertices m) ↦ f y :=
    funext fun y ↦ hf (hK y)
  rw [hfg, hu (hK x)]
  exact hM m hm x hx

/-- **Uniqueness of the Laplacian on the gasket.** On an attractor `K` of the Sierpiński system,
`Δf = u` and `Δf = v` force `u = v` on `K`. -/
theorem eqOn_of_isAttractor (hK : sierpinskiIFS.IsAttractor K) (hu : IsLaplacianOn K f u)
    (hv : IsLaplacianOn K f v) : EqOn u v K :=
  (hu.eqOn_vertexSet_sdiff_vertices_zero hv).of_subset_closure hu.2.1 hv.2.1
    (sdiff_subset.trans (vertexSet_subset_of_isAttractor hK))
    (closure_vertexSet_sdiff_vertices_zero hK).ge

end IsLaplacianOn

/-- A constant function has Laplacian `0` on every set. -/
theorem isLaplacianOn_const (K : Set Plane) (c : ℝ) : IsLaplacianOn K (fun _ ↦ c) 0 := by
  refine ⟨continuousOn_const, continuousOn_const, fun ε hε ↦ ⟨0, fun m _ x _ ↦ ?_⟩⟩
  have hc : (fun _ : ↥(vertices m) ↦ c) = c • (1 : ↥(vertices m) → ℝ) := by
    funext y
    simp
  rw [hc, Matrix.mulVec_smul, ElectricalNetwork.laplacian_mulVec_one]
  simpa using hε.le

end TauCeti.SierpinskiGasket
