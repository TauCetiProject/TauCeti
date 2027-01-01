/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Quasiregular.Beltrami
public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Projection
import TauCeti.Analysis.Complex.PowSubstitution

/-!
# The margin between the distortion of projected curves and the branch exponent

Near an embedded pseudoholomorphic curve, Taubes's analysis of a cycle of multiplicity `m`
estimates the coefficients of the polynomial whose roots are the normal positions of its sheets in
`L^(p_m)`, with `p_m = 2 + 2 / m`. A branch of degree `m` contributes a singularity of order
`1 - 1/m`, and `p_m (1 - 1/m) = 2 - 2/m² < 2` (`TauCeti.two_add_two_div_mul_one_sub_inv`), which
puts the derivatives of branches in `L^(p_m)` (`TauCeti.memLp_norm_fderiv_image_add_pow_iff`). The
sheets live over the projections of the curves to the base of the normal coordinates, which are
not holomorphic but quasiregular, and a quasiregular distortion `K` multiplies the exponent of the
singularity. The margin survives exactly when

`K p_m (1 - 1/m) < 2`

(`TauCeti.mul_two_add_two_div_mul_one_sub_inv_lt_two_iff`). This file proves that, for each
`m ≥ 1`, the projections of the curves close enough to the zero section have such a distortion.

In normal coordinates `(z, W)` around a curve, with the dilated structures `δ_a^* J` and undilated
normal coordinate `ξ = a W`, the projection `f` of a `δ_a^* J`-holomorphic curve satisfies
`|\bar∂f| ≤ C ‖ξ‖ |∂f|` (`IsCompact.exists_pos_forall_norm_conjWirtingerDeriv_fst_le`). So every
Beltrami bound `|\bar∂f| ≤ k |∂f|` holds on a tube `‖ξ‖ ≤ δ` of uniform size
(`IsCompact.exists_pos_forall_norm_conjWirtingerDeriv_fst_le_mul`). The bound `k` gives the
distortion `K = (1 + k) / (1 - k)`
(`TauCeti.norm_fderiv_sq_le_mul_det_of_norm_conjWirtingerDeriv_le`), which meets the margin
exactly when `k (2m² - 1) < 1`
(`TauCeti.one_add_div_one_sub_mul_two_add_two_div_mul_one_sub_inv_lt_two_iff`), so for each `m ≥ 1`
some `k ∈ (0, 1)` meets it (`TauCeti.exists_pos_lt_one_one_add_div_one_sub_mul_lt_two`); for
instance `k = 1 / (2m²)` gives `K = (2m² + 1) / (2m² - 1)`. Hence, for each `m ≥ 1`,
there is a tube on which the projections of the curves satisfy `‖Df‖² ≤ K det Df` with `1 ≤ K` and
`K p_m (1 - 1/m) < 2`
(`IsCompact.exists_pos_exists_mul_lt_two_forall_norm_fderiv_fst_sq_le`),
and are `K`-quasiregular on every open set of the domain over which the curve stays in the tube
(`IsCompact.exists_pos_exists_mul_lt_two_forall_isQuasiregularOn`).
The size of the tube depends on `m`, on the compact set of base points and on the first derivatives
of `J` along the zero section, and not on the dilation parameter `a`.

## References

* C. H. Taubes, *GR = SW: counting curves and connections*, J. Differential Geom. 52 (1999),
  453–609.
* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918.
-/

public section

noncomputable section

open Complex TopologicalSpace

namespace TauCeti

variable {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {J : ℂ × N → ℂ × N →L[ℝ] ℂ × N}

/-- **Every Beltrami bound on a uniform tube.** Let `J` be `C¹` along the zero section over a
compact set `K` of base points, with base structure `i` there. Then for every `k > 0` there is
`δ > 0` such that for every `a`, every curve `u : ℂ → ℂ × N` solving the Cauchy–Riemann equation
for the normal dilation `δ_a^* J` at `x`, where `δ_a^* J` squares to `-1` and preserves the vertical
subspace, with `u x = (z, W)`, `z ∈ K` and undilated normal coordinate `ξ = a W` of norm at most
`δ`, projects to a map with `|\bar∂f| ≤ k |∂f|` at `x`. -/
theorem _root_.IsCompact.exists_pos_forall_norm_conjWirtingerDeriv_fst_le_mul {K : Set ℂ}
    (hK : IsCompact K) (hJ : ∀ z ∈ K, ContDiffAt ℝ 1 J (z, 0))
    (hJ₀ : ∀ z ∈ K, (J (z, 0) (1, 0)).1 = I) {k : ℝ} (hk : 0 < k) :
    ∃ δ > 0, ∀ (a : ℝ) (u : ℂ → ℂ × N) (x : ℂ), (u x).1 ∈ K → ‖a • (u x).2‖ ≤ δ →
      DifferentiableAt ℝ u x →
      fderiv ℝ u x I = normalDilation J a (u x) (fderiv ℝ u x 1) →
      (∀ w, normalDilation J a (u x) (normalDilation J a (u x) w) = -w) →
      (∀ n, (normalDilation J a (u x) (0, n)).1 = 0) →
      ‖conjWirtingerDeriv (fun y ↦ (u y).1) x 1‖ ≤
        k * ‖wirtingerDeriv (fun y ↦ (u y).1) x 1‖ := by
  obtain ⟨δ, hδ, C, hC⟩ := hK.exists_pos_forall_norm_conjWirtingerDeriv_fst_le hJ hJ₀
  refine ⟨min δ (k / (|C| + 1)), by positivity, fun a u x hz hξ hu hCR hsq hV ↦ ?_⟩
  refine (hC a u x hz (hξ.trans (min_le_left _ _)) hu hCR hsq hV).trans
    (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  -- `C ‖ξ‖ ≤ (|C| + 1) ‖ξ‖ ≤ k` on the smaller tube.
  have h := hξ.trans (min_le_right _ _)
  rw [le_div_iff₀ (by positivity)] at h
  nlinarith [le_abs_self C, norm_nonneg (a • (u x).2)]

/-- **The margin between distortion and branch exponent, pointwise.** Let `J` be `C¹` along the
zero section over a compact set `K` of base points, with base structure `i` there, and let
`m ≥ 1`. Then there are `δ > 0` and a distortion `K' ≥ 1` with `K' p_m (1 - 1/m) < 2`, where
`p_m = 2 + 2/m`, such that for every `a`, every curve `u : ℂ → ℂ × N` solving the Cauchy–Riemann
equation for the normal dilation `δ_a^* J` at `x`, where `δ_a^* J` squares to `-1` and preserves the
vertical subspace, with `u x = (z, W)`, `z ∈ K` and undilated normal coordinate `ξ = a W` of norm
at most `δ`, projects to a map `f` with `‖Df(x)‖² ≤ K' det Df(x)`. -/
theorem _root_.IsCompact.exists_pos_exists_mul_lt_two_forall_norm_fderiv_fst_sq_le {K : Set ℂ}
    (hK : IsCompact K) (hJ : ∀ z ∈ K, ContDiffAt ℝ 1 J (z, 0))
    (hJ₀ : ∀ z ∈ K, (J (z, 0) (1, 0)).1 = I) {m : ℕ} (hm : m ≠ 0) :
    ∃ δ > 0, ∃ K' : ℝ, 1 ≤ K' ∧ K' * ((2 + 2 / (m : ℝ)) * (1 - (m : ℝ)⁻¹)) < 2 ∧
      ∀ (a : ℝ) (u : ℂ → ℂ × N) (x : ℂ), (u x).1 ∈ K → ‖a • (u x).2‖ ≤ δ →
        DifferentiableAt ℝ u x →
        fderiv ℝ u x I = normalDilation J a (u x) (fderiv ℝ u x 1) →
        (∀ w, normalDilation J a (u x) (normalDilation J a (u x) w) = -w) →
        (∀ n, (normalDilation J a (u x) (0, n)).1 = 0) →
        ‖fderiv ℝ (fun y ↦ (u y).1) x‖ ^ 2 ≤ K' * (fderiv ℝ (fun y ↦ (u y).1) x).det := by
  obtain ⟨k, hk₀, hk, hK₁, hmargin⟩ := exists_pos_lt_one_one_add_div_one_sub_mul_lt_two hm
  obtain ⟨δ, hδ, h⟩ := hK.exists_pos_forall_norm_conjWirtingerDeriv_fst_le_mul (N := N) hJ hJ₀ hk₀
  exact ⟨δ, hδ, _, hK₁, hmargin, fun a u x hz hξ hu hCR hsq hV ↦
    norm_fderiv_sq_le_mul_det_of_norm_conjWirtingerDeriv_le hk (h a u x hz hξ hu hCR hsq hV)⟩

/-- **The margin between distortion and branch exponent.** Let `J` be `C¹` along the zero section
over a compact set `K` of base points, with base structure `i` there, and let `m ≥ 1`. Then there
are `δ > 0` and a distortion `K' ≥ 1` with `K' p_m (1 - 1/m) < 2`, where `p_m = 2 + 2/m`, such
that for every `a` and every curve `u : ℂ → ℂ × N` of class `C¹` on an open set `Ω`, solving the
Cauchy–Riemann equation for the normal dilation `δ_a^* J` at every point of `Ω`, where `δ_a^* J`
squares to `-1` and preserves the vertical subspace, and staying over `K` within undilated normal
distance `δ` of the zero section, the projection `f = u.1` is `K'`-quasiregular on `Ω`. -/
theorem _root_.IsCompact.exists_pos_exists_mul_lt_two_forall_isQuasiregularOn {K : Set ℂ}
    (hK : IsCompact K) (hJ : ∀ z ∈ K, ContDiffAt ℝ 1 J (z, 0))
    (hJ₀ : ∀ z ∈ K, (J (z, 0) (1, 0)).1 = I) {m : ℕ} (hm : m ≠ 0) :
    ∃ δ > 0, ∃ K' : ℝ, 1 ≤ K' ∧ K' * ((2 + 2 / (m : ℝ)) * (1 - (m : ℝ)⁻¹)) < 2 ∧
      ∀ (a : ℝ) (Ω : Opens ℂ) (u : ℂ → ℂ × N), ContDiffOn ℝ 1 u Ω →
        (∀ x ∈ (Ω : Set ℂ), (u x).1 ∈ K ∧ ‖a • (u x).2‖ ≤ δ ∧
          fderiv ℝ u x I = normalDilation J a (u x) (fderiv ℝ u x 1) ∧
          (∀ w, normalDilation J a (u x) (normalDilation J a (u x) w) = -w) ∧
          (∀ n, (normalDilation J a (u x) (0, n)).1 = 0)) →
        IsQuasiregularOn K' Ω (fun y ↦ (u y).1) := by
  obtain ⟨k, hk₀, hk, hK₁, hmargin⟩ := exists_pos_lt_one_one_add_div_one_sub_mul_lt_two hm
  obtain ⟨δ, hδ, h⟩ := hK.exists_pos_forall_norm_conjWirtingerDeriv_fst_le_mul (N := N) hJ hJ₀ hk₀
  refine ⟨δ, hδ, _, hK₁, hmargin, fun a Ω u hu hx ↦ ?_⟩
  refine isQuasiregularOn_of_forall_norm_conjWirtingerDeriv_le hk₀.le hk
    (contDiff_fst.comp_contDiffOn hu) fun x hxΩ ↦ ?_
  obtain ⟨hz, hξ, hCR, hsq, hV⟩ := hx x hxΩ
  exact h a u x hz hξ
    ((hu.differentiableOn one_ne_zero x hxΩ).differentiableAt (Ω.isOpen.mem_nhds hxΩ))
    hCR hsq hV

end TauCeti
