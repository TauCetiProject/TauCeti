/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Harmonic
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Indicial roots of the Euclidean Laplacian

Let `E` be a real inner product space of dimension `n = m + 1`, with unit sphere `Sᵐ`. Separating
variables in polar coordinates, a function `y ↦ g ‖y‖ * f (y / ‖y‖)` whose angular factor is an
eigenfunction of the round Laplace–Beltrami operator, `Δ_{Sᵐ} f = -μ f`, has Laplacian

`Δ (g(r) f) = (g'' + m g' / r - μ g / r²) f`

away from the origin (`TauCeti.laplacian_comp_norm_mul_sphereExtend_of_laplaceBeltrami_eq_neg_mul`):
on each eigenspace of the sphere the Euclidean Laplacian is an ordinary differential operator in
the radius. On the power `g(r) = r ^ δ` this operator acts by multiplication by its *indicial
factor*,

`Δ (r ^ δ f) = (δ (δ + m - 1) - μ) r ^ (δ - 2) f`

(`TauCeti.laplacian_norm_rpow_mul_sphereExtend_of_laplaceBeltrami_eq_neg_mul`), so for a nonzero
eigenfunction `r ^ δ f` is harmonic on the punctured space exactly when `δ (δ + m - 1) = μ`
(`TauCeti.harmonicOnNhd_norm_rpow_mul_sphereExtend_iff`).

For the degree-`j` spherical harmonics `Y_j`, the restrictions of harmonic homogeneous polynomials
of degree `j`, the eigenvalue is `μ = j (j + m - 1) = j (j + n - 2)` and the indicial factor splits:

`Δ (r ^ δ Y_j) = (δ - j) (δ + j + n - 2) r ^ (δ - 2) Y_j`

(`TauCeti.laplacian_norm_rpow_mul_sphereExtend_harmonicSphereRestriction`). The positive Laplacian
`Δ⁺ = -Δ` therefore acts on `r ^ δ Y_j` by `j (j + n - 2) - δ (δ + n - 2)`, and a nonzero
`r ^ δ Y_j` is harmonic away from the origin exactly for the two *indicial roots* `δ = j` and
`δ = 2 - n - j` (`TauCeti.harmonicOnNhd_norm_rpow_mul_sphereExtend_harmonicSphereRestriction_iff`).
For `n = 3` and `j = 0` these are the harmonic functions `1` and `r⁻¹`; for `j = 1` they are the
coordinate functions `xᵢ` and the dipoles `xᵢ / r³`.

The union of the indicial roots over all degrees is the set of *exceptional weights*
`{j : j ≥ 0} ∪ {2 - n - j : j ≥ 0}` of the Laplacian (`TauCeti.laplacianExceptionalWeights`).
For `n ≥ 2` it is exactly the set of exponents `δ` for which some nonzero `r ^ δ Y_j` is harmonic
on the punctured space
(`TauCeti.mem_laplacianExceptionalWeights_iff_exists_harmonicOnNhd`), because every degree has a
nonzero spherical harmonic there. The exceptional weights avoid the interval `2 - n < δ < 0`
(`TauCeti.disjoint_laplacianExceptionalWeights_Ioo`): for `n ≥ 3` the two roots of each degree are
distinct, the nonnegative roots lying above the interval and the others below it. On weighted
Sobolev spaces of the exterior of a ball the Laplacian is Fredholm for weights away from the
exceptional ones (Lee–Parker, Theorem 9.2), and the interval between the two families is the range
of weights in which harmonic functions decaying at infinity are studied.

## Main results

* `TauCeti.laplacian_comp_norm_mul_sphereExtend_of_laplaceBeltrami_eq_neg_mul`: the Laplacian on
  an eigenspace of the round sphere is the radial operator `g'' + m g' / r - μ g / r²`.
* `TauCeti.laplacian_norm_rpow_mul_sphereExtend_of_laplaceBeltrami_eq_neg_mul`: the indicial
  factor `δ (δ + m - 1) - μ`.
* `TauCeti.harmonicOnNhd_norm_rpow_mul_sphereExtend_iff`: `r ^ δ f` is harmonic away from `0`
  iff `δ (δ + m - 1) = μ`.
* `TauCeti.laplacian_norm_rpow_mul_sphereExtend_harmonicSphereRestriction`,
  `TauCeti.harmonicOnNhd_norm_rpow_mul_sphereExtend_harmonicSphereRestriction_iff`: the factored
  indicial factor `(δ - j) (δ + j + m - 1)` of a spherical harmonic and its two roots.
* `TauCeti.laplacianExceptionalWeights`: the exceptional weights `{j} ∪ {2 - n - j}`.
* `TauCeti.mem_laplacianExceptionalWeights_iff_exists_harmonicOnNhd`: they are the exponents of
  nonzero harmonic functions `r ^ δ Y_j` on the punctured space.
* `TauCeti.disjoint_laplacianExceptionalWeights_Ioo`: no exceptional weight lies in `(2 - n, 0)`.

## References

* S. Axler, P. Bourdon and W. Ramey, *Harmonic Function Theory*, 2nd ed., Springer GTM 137
  (2001), Chapter 5 (spherical harmonics and the harmonic functions `r ^ j Y_j` and
  `r ^ (2 - n - j) Y_j`).
* J. M. Lee and T. H. Parker, *The Yamabe problem*, Bull. Amer. Math. Soc. 17 (1987), 37–91,
  §9 (the exceptional values of the Laplacian on weighted spaces).
* R. Bartnik, *The mass of an asymptotically flat manifold*, Comm. Pure Appl. Math. 39 (1986),
  661–693, §1 (exceptional values `{j} ∪ {2 - n - j}` of the Euclidean Laplacian).
-/

public section

open Laplacian Metric Module Set InnerProductSpace
open scoped ContDiff Manifold

noncomputable section

namespace TauCeti

/-! ### Eigenfunctions of the round sphere -/

section Eigenfunction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ}
  [Fact (finrank ℝ E = m + 1)] [FiniteDimensional ℝ E]

/-- **The Laplacian on an eigenspace of the round sphere is a radial operator.** If the angular
factor `f` satisfies `Δ_{Sᵐ} f = -μ f` in the direction of `x ≠ 0`, the Laplacian at `x` of the
separated function `y ↦ g ‖y‖ * f (y / ‖y‖)` is `g'' + m g' / r - μ g / r²` evaluated at
`r = ‖x‖`, times the angular factor. -/
theorem laplacian_comp_norm_mul_sphereExtend_of_laplaceBeltrami_eq_neg_mul {g : ℝ → ℝ}
    {f : sphere (0 : E) 1 → ℝ} {μ : ℝ} {x : E} (hx : x ≠ 0) (hg : ContDiffAt ℝ 2 g ‖x‖)
    (hf : ContMDiffAt (𝓡 m) 𝓘(ℝ) 2 f
      ⟨NormedSpace.normalize x, mem_sphere_zero_iff_norm.2 (NormedSpace.norm_normalize hx)⟩)
    (heig : Manifold.laplaceBeltrami (𝓡 m) f
        ⟨NormedSpace.normalize x, mem_sphere_zero_iff_norm.2 (NormedSpace.norm_normalize hx)⟩ =
      -μ * f ⟨NormedSpace.normalize x,
        mem_sphere_zero_iff_norm.2 (NormedSpace.norm_normalize hx)⟩) :
    Δ (fun y : E ↦ g ‖y‖ * sphereExtend f y) x =
      (deriv (deriv g) ‖x‖ + m * deriv g ‖x‖ / ‖x‖ - μ * g ‖x‖ / ‖x‖ ^ 2) *
        sphereExtend f x := by
  rw [laplacian_comp_norm_mul_sphereExtend hx hg hf, heig, sphereExtend_of_ne_zero f hx]
  ring

/-- **The indicial factor of an eigenfunction.** If the angular factor `f` satisfies
`Δ_{Sᵐ} f = -μ f` in the direction of `x ≠ 0`, then
`Δ (r ^ δ f) = (δ (δ + m - 1) - μ) r ^ (δ - 2) f` at `x`. -/
theorem laplacian_norm_rpow_mul_sphereExtend_of_laplaceBeltrami_eq_neg_mul (δ : ℝ)
    {f : sphere (0 : E) 1 → ℝ} {μ : ℝ} {x : E} (hx : x ≠ 0)
    (hf : ContMDiffAt (𝓡 m) 𝓘(ℝ) 2 f
      ⟨NormedSpace.normalize x, mem_sphere_zero_iff_norm.2 (NormedSpace.norm_normalize hx)⟩)
    (heig : Manifold.laplaceBeltrami (𝓡 m) f
        ⟨NormedSpace.normalize x, mem_sphere_zero_iff_norm.2 (NormedSpace.norm_normalize hx)⟩ =
      -μ * f ⟨NormedSpace.normalize x,
        mem_sphere_zero_iff_norm.2 (NormedSpace.norm_normalize hx)⟩) :
    Δ (fun y : E ↦ ‖y‖ ^ δ * sphereExtend f y) x =
      (δ * (δ + m - 1) - μ) * ‖x‖ ^ (δ - 2) * sphereExtend f x := by
  rw [laplacian_norm_rpow_mul_sphereExtend δ hx hf, heig, sphereExtend_of_ne_zero f hx]
  ring

/-- **Indicial roots of an eigenfunction.** For a nonzero `C²` eigenfunction `f` of the round
sphere, `Δ_{Sᵐ} f = -μ f`, the function `y ↦ ‖y‖ ^ δ * f (y / ‖y‖)` is harmonic on the punctured
space exactly when `δ` is a root of the indicial equation `δ (δ + m - 1) = μ`. -/
theorem harmonicOnNhd_norm_rpow_mul_sphereExtend_iff {f : sphere (0 : E) 1 → ℝ} {μ : ℝ}
    (hf : ContMDiff (𝓡 m) 𝓘(ℝ) 2 f)
    (heig : ∀ p, Manifold.laplaceBeltrami (𝓡 m) f p = -μ * f p) (hf0 : f ≠ 0) (δ : ℝ) :
    HarmonicOnNhd (fun y : E ↦ ‖y‖ ^ δ * sphereExtend f y) {0}ᶜ ↔ δ * (δ + m - 1) = μ := by
  constructor
  · intro h
    obtain ⟨p, hp⟩ := Function.ne_iff.1 hf0
    have hp0 : (p : E) ≠ 0 := ne_zero_of_mem_unit_sphere p
    have hΔ := (h p hp0).2.self_of_nhds
    rw [laplacian_norm_rpow_mul_sphereExtend_of_laplaceBeltrami_eq_neg_mul δ hp0 (hf _)
      (heig _)] at hΔ
    rw [norm_eq_of_mem_sphere p, Real.one_rpow, mul_one, sphereExtend_coe, Pi.zero_apply] at hΔ
    exact sub_eq_zero.1 ((mul_eq_zero.1 hΔ).resolve_right hp)
  · intro hδ x hx
    refine ⟨(contDiffAt_norm_rpow_of_ne δ hx).mul (contDiffAt_sphereExtend hx (hf _)), ?_⟩
    filter_upwards [isOpen_compl_singleton.mem_nhds hx] with y hy
    rw [laplacian_norm_rpow_mul_sphereExtend_of_laplaceBeltrami_eq_neg_mul δ hy (hf _) (heig _),
      hδ, sub_self, zero_mul, zero_mul, Pi.zero_apply]

end Eigenfunction

/-! ### Spherical harmonics -/

section SphericalHarmonic

variable {σ : Type*} [Fintype σ] {m : ℕ} [Fact (finrank ℝ (EuclideanSpace ℝ σ) = m + 1)]

/-- **The indicial factor of a spherical harmonic.** For a harmonic homogeneous polynomial `p` of
degree `j` in `n = m + 1` variables, with restriction `Y_j` to the unit sphere,
`Δ (r ^ δ Y_j) = (δ - j) (δ + j + m - 1) r ^ (δ - 2) Y_j` away from the origin. -/
theorem laplacian_norm_rpow_mul_sphereExtend_harmonicSphereRestriction (δ : ℝ) {j : ℕ}
    (p : MvPolynomial.harmonicSubmodule σ ℝ j) {x : EuclideanSpace ℝ σ} (hx : x ≠ 0) :
    Δ (fun y ↦ ‖y‖ ^ δ * sphereExtend (MvPolynomial.harmonicSphereRestriction σ j p) y) x =
      (δ - j) * (δ + j + m - 1) * ‖x‖ ^ (δ - 2) *
        sphereExtend (MvPolynomial.harmonicSphereRestriction σ j p) x := by
  rw [laplacian_norm_rpow_mul_sphereExtend_of_laplaceBeltrami_eq_neg_mul (m := m) δ hx
    (contMDiff_harmonicSphereRestriction j p _) (μ := j * (j + m - 1))
    (by rw [laplaceBeltrami_harmonicSphereRestriction]; ring)]
  ring

/-- **The two indicial roots of a spherical harmonic.** For a nonzero harmonic homogeneous
polynomial `p` of degree `j` in `n = m + 1` variables, with restriction `Y_j` to the unit sphere,
`r ^ δ Y_j` is harmonic on the punctured space exactly when `δ = j` or `δ = 2 - n - j`, written
here as `1 - m - j`. -/
theorem harmonicOnNhd_norm_rpow_mul_sphereExtend_harmonicSphereRestriction_iff {j : ℕ}
    {p : MvPolynomial.harmonicSubmodule σ ℝ j} (hp : p ≠ 0) (δ : ℝ) :
    HarmonicOnNhd
        (fun y ↦ ‖y‖ ^ δ * sphereExtend (MvPolynomial.harmonicSphereRestriction σ j p) y) {0}ᶜ ↔
      δ = j ∨ δ = 1 - m - j := by
  have : Nonempty σ := by
    rw [← Fintype.card_pos_iff, ← finrank_euclideanSpace (𝕜 := ℝ),
      (Fact.out : finrank ℝ (EuclideanSpace ℝ σ) = m + 1)]
    exact m.succ_pos
  have hY : ⇑(MvPolynomial.harmonicSphereRestriction σ j p) ≠ 0 := fun h ↦
    hp <| MvPolynomial.harmonicSphereRestriction_injective j <| by
      rw [map_zero]
      exact ContinuousMap.coe_injective h
  rw [harmonicOnNhd_norm_rpow_mul_sphereExtend_iff (m := m)
    (contMDiff_harmonicSphereRestriction j p)
    (μ := j * (j + m - 1))
    (fun x ↦ by rw [laplaceBeltrami_harmonicSphereRestriction]; ring) hY]
  constructor
  · intro h
    have h' : (δ - j) * (δ - (1 - m - j)) = 0 := by linear_combination h
    rcases mul_eq_zero.1 h' with h' | h'
    · exact Or.inl (sub_eq_zero.1 h')
    · exact Or.inr (sub_eq_zero.1 h')
  · rintro (rfl | rfl) <;> ring

end SphericalHarmonic

/-! ### The exceptional weights -/

/-- The **exceptional weights** of the Laplacian on `ℝⁿ`: the indicial roots `j` and `2 - n - j`
of all degrees `j ≥ 0`. These are the exponents `δ` for which some nonzero `r ^ δ Y_j` with `Y_j`
a spherical harmonic is harmonic away from the origin
(`TauCeti.mem_laplacianExceptionalWeights_iff_exists_harmonicOnNhd`, for `n ≥ 2`). -/
def laplacianExceptionalWeights (n : ℕ) : Set ℝ :=
  {δ | ∃ j : ℕ, δ = j ∨ δ = 2 - n - j}

@[simp]
theorem mem_laplacianExceptionalWeights_iff {n : ℕ} {δ : ℝ} :
    δ ∈ laplacianExceptionalWeights n ↔ ∃ j : ℕ, δ = j ∨ δ = 2 - n - j :=
  Iff.rfl

/-- A weight is exceptional exactly when the indicial factor `(δ - j) (δ + j + n - 2)` of some
degree `j` vanishes. -/
theorem mem_laplacianExceptionalWeights_iff_exists_mul_eq_zero {n : ℕ} {δ : ℝ} :
    δ ∈ laplacianExceptionalWeights n ↔ ∃ j : ℕ, (δ - j) * (δ + j + n - 2) = 0 := by
  simp only [mem_laplacianExceptionalWeights_iff, mul_eq_zero, sub_eq_zero]
  refine exists_congr fun j ↦ or_congr Iff.rfl ⟨fun h ↦ by rw [h]; ring, fun h ↦ ?_⟩
  linear_combination h

/-- Every nonnegative integer is an exceptional weight. -/
theorem natCast_mem_laplacianExceptionalWeights (n j : ℕ) :
    (j : ℝ) ∈ laplacianExceptionalWeights n :=
  ⟨j, Or.inl rfl⟩

/-- The negative indicial root `2 - n - j` of each degree is an exceptional weight. -/
theorem two_sub_sub_mem_laplacianExceptionalWeights (n j : ℕ) :
    (2 - n - j : ℝ) ∈ laplacianExceptionalWeights n :=
  ⟨j, Or.inr rfl⟩

/-- **The exceptional weights are the indicial roots of spherical harmonics.** On
`EuclideanSpace ℝ σ` of dimension `n = m + 1 ≥ 2`, a weight `δ` is exceptional exactly when
`r ^ δ Y_j` is harmonic on the punctured space for some nonzero spherical harmonic `Y_j`. In
dimension one the statement fails: `2` is exceptional, but there is no nonzero harmonic
polynomial of degree `2` in one variable. -/
theorem mem_laplacianExceptionalWeights_iff_exists_harmonicOnNhd {σ : Type*} [Fintype σ] {m : ℕ}
    [Fact (finrank ℝ (EuclideanSpace ℝ σ) = m + 1)] (hm : 1 ≤ m) (δ : ℝ) :
    δ ∈ laplacianExceptionalWeights (m + 1) ↔
      ∃ j : ℕ, ∃ p : MvPolynomial.harmonicSubmodule σ ℝ j, p ≠ 0 ∧
        HarmonicOnNhd
          (fun y ↦ ‖y‖ ^ δ * sphereExtend (MvPolynomial.harmonicSphereRestriction σ j p) y)
          {0}ᶜ := by
  have hroot (j : ℕ) : (2 - ((m + 1 : ℕ) : ℝ) - j) = 1 - m - j := by push_cast; ring
  constructor
  · rintro ⟨j, hj⟩
    have hσ : Fintype.card σ = m + 1 := by
      rw [← finrank_euclideanSpace (𝕜 := ℝ)]
      exact Fact.out
    have : Nontrivial (MvPolynomial.harmonicSubmodule σ ℝ j) :=
      Module.nontrivial_of_finrank_pos (R := ℝ)
        (MvPolynomial.finrank_harmonicSubmodule_pos (by omega) j)
    obtain ⟨p, hp⟩ := exists_ne (0 : MvPolynomial.harmonicSubmodule σ ℝ j)
    refine ⟨j, p, hp, ?_⟩
    rw [harmonicOnNhd_norm_rpow_mul_sphereExtend_harmonicSphereRestriction_iff (m := m) hp,
      ← hroot]
    exact hj
  · rintro ⟨j, p, hp, h⟩
    rw [harmonicOnNhd_norm_rpow_mul_sphereExtend_harmonicSphereRestriction_iff (m := m) hp,
      ← hroot] at h
    exact ⟨j, h⟩

/-- **The gap between the two families of exceptional weights.** No exceptional weight of the
Laplacian on `ℝⁿ` lies strictly between `2 - n` and `0`: the roots `j` are nonnegative and the
roots `2 - n - j` are at most `2 - n`. For `n ≥ 3` the interval is nonempty; there the root
`2 - n - j` is negative while `j ≥ 0`, so the two indicial roots of each degree are distinct. -/
theorem disjoint_laplacianExceptionalWeights_Ioo (n : ℕ) :
    Disjoint (laplacianExceptionalWeights n) (Ioo (2 - n : ℝ) 0) := by
  refine Set.disjoint_left.2 ?_
  rintro δ ⟨j, rfl | rfl⟩ ⟨h₁, h₂⟩
  · exact (Nat.cast_nonneg j).not_gt h₂
  · have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    linarith

end TauCeti
