/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal.W1p
import TauCeti.Analysis.Calculus.ContinuousMap.Parameter

/-!
# Superposition with parameters in a Banach space, supported over a compact set

Let `U ⊆ ℝ × ℝ` be open with a conformal weight `ρ`, let `K ⊆ U` be compact, and let `g l z y ∈ F`
depend on a parameter `l` in a normed space `Λ`, on `z ∈ U` and on `y` in a ball `B(0, r) ⊆ V`, and
vanish for `z ∉ K`. Let `e : X → C_b(ℝ × ℝ, V)` be continuous and linear, as the Sobolev embedding
of `W^{1,p}_0(U, V)` for `p > 2`. This file shows that the superposition operator

`(x, l) ↦ ρ^(-1/2) g(l, z, e x z)`

is as smooth as `g`, as a map to `Lᵖ(U, ρ ds dt; F)` on the pairs `(x, l)` with `‖e x‖ < r`
(`TauCeti.ConformalSobolev.exists_contDiffAt_superposition`), and computes its derivative in `x`.

Perturbations of a first-order equation such as Floer's equation are of this form: `l` is the
perturbation, taken from a Banach space, and `g l z` is the resulting change of the equation in a
chart of the target around a reference map. No derivative is lost, because the parameter enters
through a smooth function of finitely many further variables rather than through its values at
moving points.

## Main results

* `TauCeti.ConformalSobolev.exists_contDiffAt_superposition`: the superposition operator, its
  smoothness, and the formula for its derivative in `x`.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Section 3.2 (the universal moduli space).
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped BoundedContinuousFunction ENNReal

namespace TauCeti.ConformalSobolev

variable {V F Λ X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup X]
  [NormedSpace ℝ X] {U K : Set (ℝ × ℝ)} {ρ : ℝ × ℝ → ℝ} {r : ℝ} {n : ℕ∞}
  {g : Λ → ℝ × ℝ → V → F}

/-- **Superposition with a Banach space of parameters is smooth.** Let `ρ` be a conformal weight on
the open set `U`, let `g l z y` be `C^n`, `n ≥ 1`, in the parameter `l ∈ Λ`, the point `z ∈ U` and
`y ∈ B(0, r)` together, and let it vanish for `z` off a compact set `K ⊆ U`. Let `e` assign bounded
continuous maps linearly and continuously to the elements of `X`. Then there is a map
`N : X × Λ → Lᵖ(U, ρ ds dt; F)` which at the pairs `(x, l)` with `‖e x‖ < r` is `C^n`, is
represented by `z ↦ ρ^(-1/2) g(l, z, e x z)`, and has the derivative
`k ↦ ρ^(-1/2) ∂_y g(l, z, e x z) (e k z)` in the variable `x`. -/
theorem exists_contDiffAt_superposition {p : ℝ≥0∞} [Fact (1 ≤ p)] (hρ : IsWeight U ρ)
    (hK : IsCompact K) (hKU : K ⊆ U) (e : X →L[ℝ] (ℝ × ℝ →ᵇ V)) (hn : 1 ≤ n)
    (hg : ContDiffOn ℝ n (fun q : (Λ × (ℝ × ℝ)) × V ↦ g q.1.1 q.1.2 q.2)
      ((univ ×ˢ U) ×ˢ ball 0 r)) (h0 : ∀ l, ∀ z ∉ K, ∀ y ∈ ball 0 r, g l z y = 0) :
    ∃ N : X × Λ → Lp F p (areaMeasure U ρ), ∀ x l, ‖e x‖ < r →
      ContDiffAt ℝ n N (x, l) ∧
      (N (x, l) =ᵐ[areaMeasure U ρ] fun z ↦ (√(ρ z))⁻¹ • g l z (e x z)) ∧
      ∀ k, fderiv ℝ N (x, l) (k, 0) =ᵐ[areaMeasure U ρ]
        fun z ↦ (√(ρ z))⁻¹ • fderiv ℝ (g l z) (e x z) (e k z) := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have hs : IsOpen ((univ ×ˢ U) ×ˢ ball (0 : V) r : Set ((Λ × (ℝ × ℝ)) × V)) :=
    (isOpen_univ.prod hρ.isOpen).prod isOpen_ball
  -- The superposition operator with values in the continuous functions on `K`.
  let N (q : X × Λ) : C(K, F) := ContinuousMap.mkD (fun t : K ↦ g q.2 t (e q.1 t)) 0
  let L := invSqrtSmulExtendZeroL (V := F) p hρ hKU
  refine ⟨fun q ↦ L (N q), fun x l hx ↦ ?_⟩
  have hmem (z : ℝ × ℝ) : e x z ∈ ball 0 r :=
    mem_ball_zero_iff.2 (((e x).norm_coe_le_norm z).trans_lt hx)
  have hr (z : K) : ((l, (z : ℝ × ℝ)), e x z) ∈ (univ ×ˢ U) ×ˢ ball (0 : V) r :=
    ⟨⟨mem_univ _, hKU z.property⟩, hmem z⟩
  have hNc : ContDiffAt ℝ n N (x, l) := by
    simpa [N] using ContinuousMap.contDiffAt_mkD_comp_graph n hs hg (w := 0) continuousOn_const e
      (r := (x, l)) (by simpa using hr) 0
  have hNz (z : K) : N (x, l) z = g l z (e x z) :=
    ContinuousMap.mkD_apply_of_continuous (hg.continuousOn.comp_continuous
      (f := fun t : K ↦ ((l, (t : ℝ × ℝ)), e x t)) (by fun_prop) hr)
  have hNd (k : X) (z : K) : fderiv ℝ N (x, l) (k, 0) z = fderiv ℝ (g l z) (e x z) (e k z) := by
    simpa [N] using ContinuousMap.fderiv_mkD_comp_graph_apply_mk_zero hs
      (hg.of_le (by exact_mod_cast hn)) (w := 0) continuousOn_const e (r := (x, l))
        (by simpa using hr) 0 k z
  refine ⟨L.contDiff.contDiffAt.comp (x, l) hNc, ?_, fun k ↦ ?_⟩
  · filter_upwards [coeFn_invSqrtSmulExtendZeroL (p := p) hρ hKU (N (x, l))] with z hz
    rw [hz]
    by_cases hzK : z ∈ K
    · rw [ContinuousMap.extendZero_of_mem _ hzK, hNz ⟨z, hzK⟩]
    · rw [ContinuousMap.extendZero_of_notMem _ hzK, h0 l z hzK _ (hmem z)]
  · have hd : fderiv ℝ (fun q ↦ L (N q)) (x, l) = L.comp (fderiv ℝ N (x, l)) :=
      (L.hasFDerivAt.comp (x, l) (hNc.differentiableAt
        (by simpa using (zero_lt_one.trans_le hn).ne')).hasFDerivAt).fderiv
    rw [hd, ContinuousLinearMap.comp_apply]
    filter_upwards [coeFn_invSqrtSmulExtendZeroL (p := p) hρ hKU (fderiv ℝ N (x, l) (k, 0))]
      with z hz
    rw [hz]
    by_cases hzK : z ∈ K
    · rw [ContinuousMap.extendZero_of_mem _ hzK, hNd k ⟨z, hzK⟩]
    · have hev : g l z =ᶠ[𝓝 (e x z)] fun _ ↦ 0 := by
        filter_upwards [isOpen_ball.mem_nhds (hmem z)] with y hy using h0 l z hzK y hy
      rw [ContinuousMap.extendZero_of_notMem _ hzK, hev.fderiv_eq]
      simp

end TauCeti.ConformalSobolev
