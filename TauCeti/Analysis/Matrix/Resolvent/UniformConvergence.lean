/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Topology.UniformSpace.UniformConvergence
import TauCeti.Analysis.Matrix.EntrywiseOpNorm
import TauCeti.Analysis.Matrix.Resolvent.Stability

/-!
# Uniform convergence of resolvents of Hermitian matrices on compact sets

Let `A i` and `B i` be two families of Hermitian matrices over `𝕜 = ℝ` or `ℂ`, of sizes that may
depend on `i`, and let `φ : 𝕜 → 𝕜` be continuous at the points of a compact set `K`. This file
compares the resolvents `(A i - z)⁻¹` and `(B i - φ z)⁻¹` along a filter, for `z ∈ K`, when the
comparison is only known at each point `z` of a set `S` whose closure contains `K`.

If `K` stays at distance at least `δ` from the eigenvalues of the `A i`, the resolvents of `A i` are
bounded and Lipschitz near `K`, uniformly in `i`. A bound of the resolvents of `B i` at `φ z` by
those of `A i` at `z`, for `z ∈ S`, therefore passes to `K`, so that `φ '' K` keeps the same
asymptotic distance from the eigenvalues of the `B i`. The resolvents of `B i` are then Lipschitz as
well, and convergence of the sesquilinear forms of the difference at each point of `S` is uniform
on `K`. The points of `K` may be real even if those of `S` are not, which is how estimates in the
upper half-plane reach the real axis outside the spectra.

## Main results

* `Matrix.eventually_forall_le_norm_eigenvalues_sub`: `φ '' K` is eventually at distance at least
  `c` from the eigenvalues of `B i`, for every `c < δ`.
* `Matrix.tendstoUniformlyOn_star_dotProduct_inv_sub_smul_one_sub_inv_sub_smul_one_mulVec`: the
  sesquilinear forms of `(A i - z)⁻¹ - (B i - φ z)⁻¹` tend to `0` uniformly for `z ∈ K`.
-/

public section

open Filter
open scoped Topology Matrix.Norms.L2Operator

namespace Matrix

variable {𝕜 : Type*} [RCLike 𝕜] {φ : 𝕜 → 𝕜} {K S : Set 𝕜} {δ δ' : ℝ}

/-- Near a point of the closure of `S` at which `φ` is continuous there is a point of `S` at which
`φ` takes a nearby value. -/
private theorem exists_ball_forall_norm_sub_lt {x : 𝕜} (hx : x ∈ closure S) (hφ : ContinuousAt φ x)
    {r₀ η : ℝ} (hr₀ : 0 < r₀) (hη : 0 < η) :
    ∃ r, 0 < r ∧ r ≤ r₀ ∧ (∀ y ∈ Metric.ball x r, ‖φ y - φ x‖ < η) ∧
      ∃ z ∈ S, z ∈ Metric.ball x r := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (hφ (Metric.ball_mem_nhds (φ x) hη))
  have hmin : 0 < min r r₀ := lt_min hr hr₀
  obtain ⟨z, hzS, hz⟩ := Metric.mem_closure_iff.1 hx _ hmin
  refine ⟨min r r₀, hmin, min_le_right _ _, fun y hy ↦ ?_, z, hzS, Metric.mem_ball'.2 hz⟩
  exact mem_ball_iff_norm.1 (hball (Metric.ball_subset_ball (min_le_left _ _) hy))

section Eigenvalues

variable {n : Type*} [Fintype n] [DecidableEq n] {M : Matrix n n 𝕜}

/-- If a parameter `x` is at distance at least `δ` from the eigenvalues of a Hermitian matrix, a
parameter within `η` of `x` is at distance at least `δ - η`. -/
private theorem sub_le_norm_eigenvalues_sub (hM : M.IsHermitian) {x y : 𝕜} {η : ℝ}
    (hx : ∀ j, δ ≤ ‖(hM.eigenvalues j : 𝕜) - x‖) (hxy : ‖y - x‖ ≤ η) (j : n) :
    δ - η ≤ ‖(hM.eigenvalues j : 𝕜) - y‖ := by
  have h := norm_add_le ((hM.eigenvalues j : 𝕜) - y) (y - x)
  rw [sub_add_sub_cancel] at h
  linarith [hx j]

/-- The resolvent of a Hermitian matrix varies by at most `ε / 4` on a small enough neighbourhood of
a parameter at distance at least `δ` from the eigenvalues. -/
private theorem norm_inv_sub_smul_one_sub_le_div_four (hM : M.IsHermitian) {x y z : 𝕜} {ε : ℝ}
    (hδ : 0 < δ) (hx : ∀ j, δ ≤ ‖(hM.eigenvalues j : 𝕜) - x‖)
    (hy : ∀ j, δ ≤ ‖(hM.eigenvalues j : 𝕜) - y‖)
    (hyx : ‖y - x‖ < min (δ / 2) (ε * δ ^ 2 / 16)) (hzx : ‖z - x‖ < min (δ / 2) (ε * δ ^ 2 / 16)) :
    ‖(M - y • 1)⁻¹ - (M - z • 1)⁻¹‖ ≤ ε / 4 := by
  rw [lt_min_iff] at hyx hzx
  have hz (j) : δ / 2 ≤ ‖(hM.eigenvalues j : 𝕜) - z‖ :=
    (sub_half δ).symm.trans_le (sub_le_norm_eigenvalues_sub hM hx hzx.1.le j)
  refine (hM.norm_inv_sub_smul_one_sub_inv_sub_smul_one_le_div hδ (half_pos hδ) hy hz).trans ?_
  have h := norm_sub_le_norm_sub_add_norm_sub y x z
  rw [norm_sub_rev x] at h
  rw [div_le_iff₀ (by positivity)]
  linarith [show ε / 4 * (δ * (δ / 2)) = ε * δ ^ 2 / 8 by ring]

end Eigenvalues

variable {ι : Type*} {l : Filter ι} {n : ι → Type*} [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
  {A B : ∀ i, Matrix (n i) (n i) 𝕜}

/-- **Separation of the shifted parameters from the spectra.** Let `A i` and `B i` be Hermitian
matrices and let `K` be a compact set that is eventually at distance at least `δ` from the
eigenvalues of `A i`. Let `S` be a set whose closure contains `K`, and let `φ` be continuous at the
points of `K`. Suppose that for each `z ∈ S` the point `φ z` is eventually not an eigenvalue of
`B i`, and that its inverse distances from the eigenvalues of `B i` are asymptotically at most
`‖(A i - z)⁻¹‖`. Then, for every `c < δ`, the set `φ '' K` is eventually at distance at least `c`
from the eigenvalues of `B i`. -/
theorem eventually_forall_le_norm_eigenvalues_sub (hA : ∀ i, (A i).IsHermitian)
    (hB : ∀ i, (B i).IsHermitian) (hK : IsCompact K) (hKS : K ⊆ closure S)
    (hφ : ∀ x ∈ K, ContinuousAt φ x)
    (hsep : ∀ᶠ i in l, ∀ z ∈ K, ∀ j, δ ≤ ‖((hA i).eigenvalues j : 𝕜) - z‖)
    (hne : ∀ z ∈ S, ∀ᶠ i in l, ∀ j, ((hB i).eigenvalues j : 𝕜) ≠ φ z)
    (hop : ∀ z ∈ S, ∀ ε > 0, ∀ᶠ i in l, ∀ j,
      ‖((hB i).eigenvalues j : 𝕜) - φ z‖⁻¹ ≤ ‖(A i - z • 1)⁻¹‖ + ε) {c : ℝ} (hc : c < δ) :
    ∀ᶠ i in l, ∀ z ∈ K, ∀ j, c ≤ ‖((hB i).eigenvalues j : 𝕜) - φ z‖ := by
  rcases le_or_gt c 0 with hc₀ | hc₀
  · exact .of_forall fun i z _ j ↦ hc₀.trans (norm_nonneg _)
  obtain ⟨η, hη, rfl⟩ : ∃ η, 0 < η ∧ δ - 4 * η = c := ⟨(δ - c) / 4, by linarith, by ring⟩
  have hprod : ∀ᶠ p : ι × 𝕜 in l ×ˢ 𝓝ˢ K,
      ∀ j, δ - 4 * η ≤ ‖((hB p.1).eigenvalues j : 𝕜) - φ p.2‖ := by
    refine hK.mem_prod_nhdsSet_of_forall fun x hx ↦ ?_
    obtain ⟨r, hr, hrη, hrφ, z, hzS, hz⟩ :=
      exists_ball_forall_norm_sub_lt (hKS hx) (hφ x hx) hη hη
    -- At the point `z` of `S` near `x`, the bound on the resolvent of `A i` passes to `B i`.
    have hn : ∀ᶠ i in l, ∀ j, δ - 2 * η ≤ ‖((hB i).eigenvalues j : 𝕜) - φ z‖ := by
      have hgap : 0 < (δ - 2 * η)⁻¹ - (δ - η)⁻¹ :=
        sub_pos.2 (inv_strictAnti₀ (by linarith) (by linarith))
      filter_upwards [hsep, hne z hzS, hop z hzS _ hgap] with i hsi hnei hoi j
      have hR := (hA i).l2_opNorm_inv_sub_smul_one_le_inv (by linarith : 0 < δ - η)
        (sub_le_norm_eigenvalues_sub (hA i) (hsi x hx) ((mem_ball_iff_norm.1 hz).le.trans hrη))
      refine (inv_le_inv₀ (norm_pos_iff.2 (sub_ne_zero.2 (hnei j))) (by linarith)).1 ?_
      linarith [hoi j]
    filter_upwards [prod_mem_prod hn (Metric.ball_mem_nhds x hr)] with p hp j
    have h := norm_sub_le_norm_sub_add_norm_sub (φ p.2) (φ x) (φ z)
    rw [norm_sub_rev (φ x)] at h
    linarith [sub_le_norm_eigenvalues_sub (hB p.1) hp.1 h j, hrφ p.2 hp.2, hrφ z hz]
  exact hprod.curry.mono fun i hi z hz ↦ hi.self_of_nhdsSet z hz

/-- **Uniform convergence of resolvents on compact sets.** Let `A i` and `B i` be Hermitian matrices
and let `K` be a compact set, eventually at distance at least `δ > 0` from the eigenvalues of `A i`
and with `φ '' K` at distance at least `δ' > 0` from those of `B i`, where `φ` is continuous at the
points of `K`. Let `u i` and `v i` be vectors of norm at most one. If the sesquilinear forms at
`u i`, `v i` of `(A i - z)⁻¹ - (B i - φ z)⁻¹` tend to `0` for each `z` in a set `S` whose closure
contains `K`, they tend to `0` uniformly for `z ∈ K`. -/
theorem tendstoUniformlyOn_star_dotProduct_inv_sub_smul_one_sub_inv_sub_smul_one_mulVec
    (hA : ∀ i, (A i).IsHermitian) (hB : ∀ i, (B i).IsHermitian) (hK : IsCompact K)
    (hKS : K ⊆ closure S) (hφ : ∀ x ∈ K, ContinuousAt φ x) (hδ : 0 < δ) (hδ' : 0 < δ')
    (hsep : ∀ᶠ i in l, ∀ z ∈ K, ∀ j, δ ≤ ‖((hA i).eigenvalues j : 𝕜) - z‖)
    (hsep' : ∀ᶠ i in l, ∀ z ∈ K, ∀ j, δ' ≤ ‖((hB i).eigenvalues j : 𝕜) - φ z‖)
    {u v : ∀ i, n i → 𝕜} (hu : ∀ i, ‖WithLp.toLp 2 (u i)‖ ≤ 1)
    (hv : ∀ i, ‖WithLp.toLp 2 (v i)‖ ≤ 1)
    (hpt : ∀ z ∈ S, Tendsto (fun i ↦
      star (u i) ⬝ᵥ ((A i - z • 1)⁻¹ - (B i - φ z • 1)⁻¹) *ᵥ v i) l (𝓝 0)) :
    TendstoUniformlyOn (fun i z ↦
      star (u i) ⬝ᵥ ((A i - z • 1)⁻¹ - (B i - φ z • 1)⁻¹) *ᵥ v i) 0 l K := by
  have hform (i : ι) (M : Matrix (n i) (n i) 𝕜) : ‖star (u i) ⬝ᵥ M *ᵥ v i‖ ≤ ‖M‖ :=
    M.norm_star_dotProduct_mulVec_le_l2_opNorm_of_norm_le_one (hu i) (hv i)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hprod : ∀ᶠ p : ι × 𝕜 in l ×ˢ 𝓝ˢ K, p.2 ∈ K →
      ‖star (u p.1) ⬝ᵥ ((A p.1 - p.2 • 1)⁻¹ - (B p.1 - φ p.2 • 1)⁻¹) *ᵥ v p.1‖ < ε := by
    refine hK.mem_prod_nhdsSet_of_forall fun x hx ↦ ?_
    obtain ⟨r, hr, hrδ, hrφ, z, hzS, hz⟩ := exists_ball_forall_norm_sub_lt (hKS hx) (hφ x hx)
      (lt_min (half_pos hδ) (by positivity : 0 < ε * δ ^ 2 / 16))
      (lt_min (half_pos hδ') (by positivity : 0 < ε * δ' ^ 2 / 16))
    have hball := Metric.ball_mem_nhds x hr
    filter_upwards [prod_mem_prod (hsep.and (hsep'.and ((hpt z hzS).norm.eventually_lt_const
      (u := ε / 2) (by simpa using half_pos hε)))) hball] with ⟨i, y⟩ ⟨⟨hsi, hsi', hzi⟩, hy⟩ hyK
    have h₁ := norm_inv_sub_smul_one_sub_le_div_four (hA i) hδ (hsi x hx) (hsi y hyK)
      ((mem_ball_iff_norm.1 hy).trans_le hrδ) ((mem_ball_iff_norm.1 hz).trans_le hrδ)
    have h₂ := norm_inv_sub_smul_one_sub_le_div_four (hB i) hδ' (hsi' x hx) (hsi' y hyK)
      (hrφ y hy) (hrφ z hz)
    -- Compare the difference at `y` with the one at the point `z` of `S`.
    have hsplit : star (u i) ⬝ᵥ ((A i - y • 1)⁻¹ - (B i - φ y • 1)⁻¹) *ᵥ v i =
        star (u i) ⬝ᵥ ((A i - z • 1)⁻¹ - (B i - φ z • 1)⁻¹) *ᵥ v i +
          (star (u i) ⬝ᵥ ((A i - y • 1)⁻¹ - (A i - z • 1)⁻¹) *ᵥ v i -
            star (u i) ⬝ᵥ ((B i - φ y • 1)⁻¹ - (B i - φ z • 1)⁻¹) *ᵥ v i) := by
      simp only [sub_mulVec, dotProduct_sub]
      ring
    rw [hsplit]
    calc _ ≤ _ + (ε / 4 + ε / 4) := norm_add_le_of_le le_rfl
          (norm_sub_le_of_le ((hform i _).trans h₁) ((hform i _).trans h₂))
      _ < ε := by linarith [hzi]
  filter_upwards [hprod.curry] with i hi z hz
  simpa using hi.self_of_nhdsSet z hz hz

end Matrix
