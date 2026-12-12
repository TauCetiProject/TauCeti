/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Symbol.Pullback
public import TauCeti.Analysis.Pseudodifferential.Symbol.WeakParameter.Resolvent
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.Analysis.InnerProductSpace.Coercive
import TauCeti.Analysis.InnerProductSpace.Positive.Resolvent
import TauCeti.Analysis.Normed.Operator.CompactFamily
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Peetre
import TauCeti.Geometry.Manifold.Diffeomorph.InnerProductSpace
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible

/-!
# Criteria for parameter-ellipticity and its invariance

A symbol `p` of order `d` with values in the endomorphisms of `V` is parameter-elliptic on a set
`R` of reciprocal spectral parameters `r = 1 / λ` (`TauCeti.Symbol.IsParameterElliptic`) if the
values `1 - r p(x, ξ)` are invertible, with
`‖(1 - r p(x, ξ))⁻¹‖ ≤ C (1 + ‖r‖ ⟨ξ⟩ ^ d)⁻¹` locally uniformly in the position. This is the
hypothesis under which the normalized resolvent `(1 - r p)⁻¹` and the parametrices of `1 - r p`
are weakly parameter-dependent symbols, and under which Seeley's Balakrishnan integral computes
the symbols of negative powers. This file gives a criterion for matrix-valued symbols, and shows
that parameter-ellipticity survives the operations by which a symbol of an operator on a manifold
is read in charts and frames: changes of frame, changes of coordinates, and perturbations of lower
order.

* **Hermitian positive symbols** (`TauCeti.Symbol.isParameterElliptic_of_isSelfAdjoint`). On a
  complex Hilbert space, a symbol whose values are self-adjoint with
  `c ⟨ξ⟩ ^ d ‖v‖² ≤ re ⟪p(x, ξ) v, v⟫` for some `c > 0` on each compact set of positions is
  parameter-elliptic on every sector `Re r ≤ c' ‖r‖` with `c' < 1`. The values of `r p(x, ξ)` lie
  in the ray `r [0, ∞)`, which the sector keeps away from `1`
  (`IsSelfAdjoint.mul_norm_inverse_one_sub_smul_le`). This extends the criterion for scalar
  symbols `w(x, ξ) • id`, `TauCeti.Symbol.isParameterElliptic_of_coefficient_eq_smul`, to
  Hermitian matrices, such as the principal symbols of positive elliptic operators between
  bundles read in orthonormal frames.
* **Symbols positive for a varying Hermitian form**
  (`TauCeti.Symbol.isParameterElliptic_of_isSelfAdjoint_mul`). More generally it suffices that
  the values be self-adjoint and positive for inner products `⟪G(x) v, w⟫` depending on the
  position, with `G(x)` bounded and uniformly positive on compact sets: `G(x) p(x, ξ)` is
  self-adjoint with `c ⟨ξ⟩ ^ d ‖v‖² ≤ re ⟪G(x) p(x, ξ) v, v⟫`. The normalized resolvent of
  `p(x, ξ)` is then bounded for the norm of `⟪G(x) ·, ·⟫`, hence for the norm of `V` up to the
  bounds on `G(x)` (`IsSelfAdjoint.mul_norm_inverse_one_sub_smul_le_norm`). Read in an arbitrary
  frame of a Hermitian bundle, the principal symbol of a positive elliptic operator is of this
  form, with `G(x)` the Gram operator of the fibre metric in that frame.
* **Changes of frame** (`TauCeti.Symbol.IsParameterElliptic.of_coefficient_eq_conj`). If
  `p'(x, ξ) = e(x) p(x, ξ) e(x)⁻¹` for a continuous family of isomorphisms `e(x) : V ≃ W`, then
  `p'` is parameter-elliptic on the same set: `1 - r p' = e (1 - r p) e⁻¹`, and `e(x)`, `e(x)⁻¹`
  are bounded on compact sets.
* **Changes of coordinates** (`TauCeti.Symbol.IsParameterElliptic.pullback`). The pullback
  `a(κ x, (Dκ(x)ᵀ)⁻¹ ξ)` along a diffeomorphism `κ` (`TauCeti.Symbol.pullback`) is
  parameter-elliptic on the same set: over a compact set the cotangent map changes the Japanese
  bracket `⟨ξ⟩ ^ d` by a bounded factor (`TauCeti.one_add_norm_sq_rpow_le_of_norm_le_mul`).
* **Lower-order perturbations**
  (`TauCeti.Symbol.IsParameterElliptic.exists_pos_add_inclusion`). If `q` has order `d' < d` and
  vanishes outside a compact set of positions, then `p + q` is parameter-elliptic on `R` intersected
  with a ball `‖r‖ < r₀`, that is for `‖λ‖ > 1 / r₀`. Write
  `1 - r (p + q) = (1 - r p) - r q`. The relative size of the perturbation is at most
  `C ‖r‖ ⟨ξ⟩ ^ d' / (1 + ‖r‖ ⟨ξ⟩ ^ d)`. At large frequencies this is at most `C ⟨ξ⟩ ^ (d' - d)`,
  small since `d' < d`. On the remaining bounded set of frequencies it is at most a constant times
  `‖r‖`. So for small `r` it is at most `1 / 2`
  (`TauCeti.exists_pos_forall_mul_one_add_norm_sq_rpow_le_of_lt`), and the Neumann series inverts
  `1 - r (p + q)` with twice the bound
  (`ContinuousLinearMap.IsInvertible.norm_inverse_le_of_mul_norm_sub_lt`). The
  restriction to large `‖λ‖` cannot be removed: for `d > 0` the scalar symbol `p = ⟨ξ⟩ ^ d` is
  parameter-elliptic on the negative real axis, while for `q(x, ξ) = -2 χ(x)` of order `0`, with a
  cutoff `χ` equal to `1` at `0`, the value `1 - r (p + q)` vanishes at `x = 0`, `ξ = 0` and
  `r = -1`.

## References

* G. Grubb and R. T. Seeley, *Weakly parametric pseudodifferential operators and Atiyah–Patodi–
  Singer boundary problems*, Invent. Math. 121 (1995), 481–529, §1.
* M. A. Shubin, *Pseudodifferential Operators and Spectral Theory*, second edition, Springer
  (2001), Chapter II, §9 (operators elliptic with parameter).
-/

public section

noncomputable section

open Set
open scoped InnerProductSpace Manifold ContDiff

namespace TauCeti

namespace Symbol

variable {n : ℕ} {d : ℝ} {R : Set ℂ}

/-! ### Hermitian positive symbols -/

section Positive

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

/-- **Symbols positive for a position-dependent Hermitian form are parameter-elliptic on
sectors.** Let `G(x)` be self-adjoint operators on a complex Hilbert space `V`, bounded and
uniformly positive on each compact set of positions: `‖G(x)‖ ≤ B` and `γ ‖v‖² ≤ re ⟪G(x) v, v⟫`
with `γ > 0`, so that `⟪G(x) v, w⟫` are inner products on `V` equivalent to `⟪v, w⟫`. A symbol `p`
of order `d` whose values are self-adjoint for these inner products, that is `G(x) p(x, ξ)`
self-adjoint, and positive of size `⟨ξ⟩ ^ d` for them,
`c ⟨ξ⟩ ^ d ‖v‖² ≤ re ⟪G(x) p(x, ξ) v, v⟫` with `c > 0` depending on a compact set containing the
position, is parameter-elliptic on every set of reciprocal parameters in a sector
`Re r ≤ c' ‖r‖` with `c' < 1`. -/
theorem isParameterElliptic_of_isSelfAdjoint_mul {p : Symbol n V V d}
    {G : CoordinateSpace n → V →L[ℂ] V} (hG : ∀ x, IsSelfAdjoint (G x))
    (hGK : ∀ K : Set (CoordinateSpace n), IsCompact K → ∃ γ B, 0 < γ ∧ ∀ x ∈ K, ‖G x‖ ≤ B ∧
      ∀ v, γ * ‖v‖ ^ 2 ≤ RCLike.re ⟪G x v, v⟫_ℂ)
    (hsa : ∀ x ξ, IsSelfAdjoint (G x * p.coefficient (x, ξ)))
    (hpos : ∀ K : Set (CoordinateSpace n), IsCompact K → ∃ c, 0 < c ∧ ∀ x ∈ K, ∀ ξ v,
      c * (1 + ‖ξ‖ ^ 2) ^ (d / 2) * ‖v‖ ^ 2 ≤ RCLike.re ⟪G x (p.coefficient (x, ξ) v), v⟫_ℂ)
    {c' : ℝ} (hc' : c' < 1) (hR : ∀ r ∈ R, r.re ≤ c' * ‖r‖) :
    p.IsParameterElliptic R := by
  refine isParameterElliptic_iff.2 fun K hK ↦ ?_
  obtain ⟨c, hc, hcK⟩ := hpos K hK
  obtain ⟨γ, B, hγ, hGB⟩ := hGK K hK
  have hκ : 0 < (1 - max c' (-1)) / 2 := by linarith [max_lt hc' (show (-1 : ℝ) < 1 by norm_num)]
  set κ := (1 - max c' (-1)) / 2
  have : 0 < min γ c := lt_min hγ hc
  refine ⟨(κ * min γ c)⁻¹ * B, fun x hx ξ r hr ↦ ?_⟩
  obtain ⟨hGxB, hGγ⟩ := hGB x hx
  set W := (1 + ‖ξ‖ ^ 2) ^ (d / 2)
  have hw : 0 ≤ c * W := by positivity
  have hPw : ∀ v, c * W * ‖v‖ ^ 2 ≤ RCLike.re ⟪G x (p.coefficient (x, ξ) v), v⟫_ℂ := hcK x hx ξ
  refine ⟨(hsa x ξ).isInvertible_one_sub_smul_of_mul (hG x) hγ hGγ hw hPw hc' (hR r hr), ?_⟩
  have h := (hsa x ξ).mul_norm_inverse_one_sub_smul_le_norm (hG x) hγ hGγ hw hPw (hR r hr)
  -- `min γ c * (1 + ‖r‖ W) ≤ γ + ‖r‖ (c W)`, so the bound of `h` gives the claim.
  have hmin : min γ c * (1 + ‖r‖ * W) ≤ γ + ‖r‖ * (c * W) := by
    have h1 := min_le_left γ c
    have h2 := min_le_right γ c
    have hW : 0 ≤ ‖r‖ * W := by positivity
    nlinarith
  calc (1 + ‖r‖ * W) * ‖(1 - r • p.coefficient (x, ξ)).inverse‖
      = (κ * min γ c)⁻¹ *
          (κ * (min γ c * (1 + ‖r‖ * W)) * ‖(1 - r • p.coefficient (x, ξ)).inverse‖) := by
        field_simp
    _ ≤ (κ * min γ c)⁻¹ *
          (κ * (γ + ‖r‖ * (c * W)) * ‖(1 - r • p.coefficient (x, ξ)).inverse‖) := by gcongr
    _ ≤ (κ * min γ c)⁻¹ * ‖G x‖ := by gcongr
    _ ≤ (κ * min γ c)⁻¹ * B := by gcongr

/-- **Hermitian positive symbols are parameter-elliptic on sectors.** On a complex Hilbert space,
a symbol `p` of order `d` whose values are self-adjoint and positive of size `⟨ξ⟩ ^ d`, that is
`c ⟨ξ⟩ ^ d ‖v‖² ≤ re ⟪p(x, ξ) v, v⟫` with `c > 0` depending on a compact set containing the
position, is parameter-elliptic on every set of reciprocal parameters in a sector
`Re r ≤ c' ‖r‖` with `c' < 1`. This is the case `G = 1` of
`TauCeti.Symbol.isParameterElliptic_of_isSelfAdjoint_mul`. -/
theorem isParameterElliptic_of_isSelfAdjoint {p : Symbol n V V d}
    (hsa : ∀ q, IsSelfAdjoint (p.coefficient q))
    (hpos : ∀ K : Set (CoordinateSpace n), IsCompact K → ∃ c, 0 < c ∧ ∀ x ∈ K, ∀ ξ v,
      c * (1 + ‖ξ‖ ^ 2) ^ (d / 2) * ‖v‖ ^ 2 ≤ RCLike.re ⟪p.coefficient (x, ξ) v, v⟫_ℂ)
    {c' : ℝ} (hc' : c' < 1) (hR : ∀ r ∈ R, r.re ≤ c' * ‖r‖) :
    p.IsParameterElliptic R :=
  isParameterElliptic_of_isSelfAdjoint_mul (G := fun _ ↦ 1) (fun _ ↦ .one _)
    (fun _ _ ↦ ⟨1, 1, one_pos, fun _ _ ↦ ⟨ContinuousLinearMap.norm_id_le,
      ContinuousLinearMap.one_mul_norm_sq_le_re_inner_one_apply⟩⟩)
    (fun x ξ ↦ by simpa using hsa (x, ξ)) (by simpa using hpos) hc' hR

end Positive

/-! ### Changes of frame and of coordinates -/

section Invariance

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W]
  [NormedSpace ℂ W]

/-- **Parameter-ellipticity does not depend on the frame.** If `p'(x, ξ) = e(x) p(x, ξ) e(x)⁻¹`
for a family of isomorphisms `e(x) : V ≃ W` such that `e(x)` and `e(x)⁻¹` depend continuously on
the position, and `p` is parameter-elliptic on a set `R` of reciprocal parameters, then so is
`p'`. -/
theorem IsParameterElliptic.of_coefficient_eq_conj {p : Symbol n V V d}
    (hp : p.IsParameterElliptic R) {p' : Symbol n W W d} {e : CoordinateSpace n → V ≃L[ℂ] W}
    (he : Continuous fun x ↦ (e x : V →L[ℂ] W))
    (he' : Continuous fun x ↦ ((e x).symm : W →L[ℂ] V))
    (hp' : ∀ x ξ, p'.coefficient (x, ξ) =
      (e x : V →L[ℂ] W) ∘L p.coefficient (x, ξ) ∘L ((e x).symm : W →L[ℂ] V)) :
    p'.IsParameterElliptic R := by
  refine isParameterElliptic_iff.2 fun K hK ↦ ?_
  obtain ⟨C, hC⟩ := isParameterElliptic_iff.1 hp K hK
  obtain ⟨A, hA⟩ := hK.exists_bound_of_continuousOn he.norm.continuousOn
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn he'.norm.continuousOn
  refine ⟨A * C * B, fun x hx ξ r hr ↦ ?_⟩
  obtain ⟨hinv, hbound⟩ := hC x hx ξ r hr
  have hconj : 1 - r • p'.coefficient (x, ξ) =
      (e x : V →L[ℂ] W) ∘L (1 - r • p.coefficient (x, ξ)) ∘L ((e x).symm : W →L[ℂ] V) := by
    ext w
    simp [hp']
  have hAx : ‖(e x : V →L[ℂ] W)‖ ≤ A := by simpa using hA x hx
  have hBx : ‖((e x).symm : W →L[ℂ] V)‖ ≤ B := by simpa using hB x hx
  rw [hconj, ContinuousLinearMap.isInvertible_equiv_comp,
    ContinuousLinearMap.isInvertible_comp_equiv, ContinuousLinearMap.inverse_equiv_comp,
    ContinuousLinearMap.inverse_comp_equiv]
  refine ⟨hinv, ?_⟩
  set T := (1 - r • p.coefficient (x, ξ)).inverse
  have hA0 : 0 ≤ A := (norm_nonneg _).trans hAx
  calc (1 + ‖r‖ * (1 + ‖ξ‖ ^ 2) ^ (d / 2)) * ‖(e x : V →L[ℂ] W) ∘L T ∘L
        ((e x).symm : W →L[ℂ] V)‖
      ≤ (1 + ‖r‖ * (1 + ‖ξ‖ ^ 2) ^ (d / 2)) * (A * ‖T‖ * B) := by
        gcongr
        calc ‖(e x : V →L[ℂ] W) ∘L T ∘L ((e x).symm : W →L[ℂ] V)‖
            ≤ ‖(e x : V →L[ℂ] W)‖ * (‖T‖ * ‖((e x).symm : W →L[ℂ] V)‖) :=
              (ContinuousLinearMap.opNorm_comp_le _ _).trans
                (by gcongr; exact ContinuousLinearMap.opNorm_comp_le _ _)
          _ ≤ A * (‖T‖ * B) := by gcongr
          _ = A * ‖T‖ * B := by ring
    _ = A * ((1 + ‖r‖ * (1 + ‖ξ‖ ^ 2) ^ (d / 2)) * ‖T‖) * B := by ring
    _ ≤ A * C * B := by
        have hB0 : 0 ≤ B := (norm_nonneg _).trans hBx
        gcongr

/-- **Parameter-ellipticity does not depend on the coordinates.** The pullback
`a(κ x, (Dκ(x)ᵀ)⁻¹ ξ)` of a symbol parameter-elliptic on a set `R` of reciprocal parameters along a
diffeomorphism `κ` of `ℝⁿ` is parameter-elliptic on `R`. -/
theorem IsParameterElliptic.pullback {p : Symbol n V V d} (hp : p.IsParameterElliptic R)
    (κ : CoordinateSpace n ≃ₘ⟮𝓘(ℝ, CoordinateSpace n), 𝓘(ℝ, CoordinateSpace n)⟯
      CoordinateSpace n) :
    (pullback κ p).IsParameterElliptic R := by
  refine isParameterElliptic_iff.2 fun K hK ↦ ?_
  have hK' : IsCompact (κ '' K) := hK.image κ.continuous
  obtain ⟨C, hC⟩ := isParameterElliptic_iff.1 hp _ hK'
  -- On `κ '' K` the cotangent map and its inverse are bounded by a common `c ≥ 1`.
  have hL : ContDiff ℝ ∞ fun y ↦ ContinuousLinearMap.adjoint (fderiv ℝ κ.symm y) :=
    κ.contDiff_adjoint_fderiv_symm le_rfl
  have hLinv : ContDiff ℝ ∞ fun y ↦ ContinuousLinearMap.adjoint (fderiv ℝ κ (κ.symm y)) :=
    κ.contDiff_adjoint_fderiv_comp_symm le_rfl
  obtain ⟨c, hc, hcK⟩ := hK'.exists_norm_apply_le_and_norm_le hL.continuous.continuousOn
    hLinv.continuous.continuousOn fun y _ ↦ κ.adjoint_fderiv_comp_adjoint_fderiv_symm (by simp) y
  refine ⟨c ^ |d| * C, fun x hx ξ r hr ↦ ?_⟩
  have hy : κ x ∈ κ '' K := mem_image_of_mem κ hx
  set η := ContinuousLinearMap.adjoint (fderiv ℝ κ.symm (κ x)) ξ
  obtain ⟨hinv, hbound⟩ := hC (κ x) hy η r hr
  rw [coefficient_pullback]
  refine ⟨hinv, ?_⟩
  obtain ⟨h₁, h₂⟩ := hcK (κ x) hy ξ
  have hW : (1 + ‖ξ‖ ^ 2) ^ (d / 2) ≤ c ^ |d| * (1 + ‖η‖ ^ 2) ^ (d / 2) :=
    one_add_norm_sq_rpow_le_of_norm_le_mul hc d h₂ h₁
  have hc1 : 1 ≤ c ^ |d| := Real.one_le_rpow hc (abs_nonneg d)
  have hrW : ‖r‖ * (1 + ‖ξ‖ ^ 2) ^ (d / 2) ≤ c ^ |d| * (‖r‖ * (1 + ‖η‖ ^ 2) ^ (d / 2)) := by
    calc ‖r‖ * (1 + ‖ξ‖ ^ 2) ^ (d / 2) ≤ ‖r‖ * (c ^ |d| * (1 + ‖η‖ ^ 2) ^ (d / 2)) := by gcongr
      _ = c ^ |d| * (‖r‖ * (1 + ‖η‖ ^ 2) ^ (d / 2)) := by ring
  calc (1 + ‖r‖ * (1 + ‖ξ‖ ^ 2) ^ (d / 2)) *
        ‖(1 - r • p.coefficient (κ x, η)).inverse‖
      ≤ (c ^ |d| * (1 + ‖r‖ * (1 + ‖η‖ ^ 2) ^ (d / 2))) *
          ‖(1 - r • p.coefficient (κ x, η)).inverse‖ := by
        gcongr
        linarith
    _ = c ^ |d| * ((1 + ‖r‖ * (1 + ‖η‖ ^ 2) ^ (d / 2)) *
          ‖(1 - r • p.coefficient (κ x, η)).inverse‖) := by ring
    _ ≤ c ^ |d| * C := by gcongr

end Invariance

/-! ### Perturbations of lower order -/

section Perturbation

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V] {d' : ℝ}

/-- **Parameter-ellipticity is stable under perturbations of lower order, for large spectral
parameters.** If `p` of order `d` is parameter-elliptic on a set `R` of reciprocal parameters and
`q` of order `d' < d` vanishes at the positions outside a compact set, then there is `r₀ > 0` such
that `p + q` is parameter-elliptic on the reciprocal parameters `r ∈ R` with `‖r‖ < r₀`, that is
for the spectral parameters `λ = 1 / r` with `‖λ‖ > 1 / r₀`. -/
theorem IsParameterElliptic.exists_pos_add_inclusion {p : Symbol n V V d}
    (hp : p.IsParameterElliptic R) {q : Symbol n V V d'} (hd : d' < d)
    (hq : q.HasCompactSpatialSupport) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ (p + inclusion hd.le q).IsParameterElliptic (R ∩ Metric.ball 0 r₀) := by
  obtain ⟨K₀, hK₀, hK₀q⟩ := hasCompactSpatialSupport_iff.1 hq
  obtain ⟨C₀, hC₀⟩ := isParameterElliptic_iff.1 hp K₀ hK₀
  obtain ⟨B, hB0, hB⟩ := q.exists_bound_coefficient K₀ hK₀
  obtain ⟨r₀, hr₀, hsmall⟩ :=
    exists_pos_forall_mul_one_add_norm_sq_rpow_le_of_lt (E := CoordinateSpace n) hd
      (mul_nonneg (le_max_right C₀ 0) hB0)
  refine ⟨r₀, hr₀, isParameterElliptic_iff.2 fun K hK ↦ ?_⟩
  obtain ⟨C, hC⟩ := isParameterElliptic_iff.1 hp K hK
  refine ⟨max C (2 * C₀), fun x hx ξ r hr ↦ ?_⟩
  obtain ⟨hrR, hrball⟩ := hr
  rw [Metric.mem_ball, dist_zero_right] at hrball
  simp only [coefficient_add, Pi.add_apply, coefficient_inclusion]
  set P := p.coefficient (x, ξ)
  set Q := q.coefficient (x, ξ)
  set w := (1 + ‖r‖ * (1 + ‖ξ‖ ^ 2) ^ (d / 2))
  by_cases hx₀ : x ∉ K₀
  · -- Outside `K₀` the perturbation vanishes.
    obtain ⟨hinv, hbound⟩ := hC x hx ξ r hrR
    rw [show Q = 0 from hK₀q x hx₀ ξ, add_zero]
    exact ⟨hinv, hbound.trans (le_max_left _ _)⟩
  rw [not_not] at hx₀
  obtain ⟨hinv, hbound⟩ := hC₀ x hx₀ ξ r hrR
  -- `1 - r (P + Q)` perturbs `1 - r P` by `-(r Q)`, and `‖(1 - r P)⁻¹‖ ‖r Q‖ ≤ 1 / 2`.
  set M := ‖(1 - r • P).inverse‖ with hMdef
  have hT : M ≤ C₀ / w := by
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact hbound
  have ht : M * ‖-(r • Q)‖ ≤ 1 / 2 := by
    rw [norm_neg, norm_smul]
    have hQB : ‖Q‖ ≤ B * (1 + ‖ξ‖ ^ 2) ^ (d' / 2) := hB x hx₀ ξ
    have hmain := hsmall ξ ‖r‖ (norm_nonneg r) hrball
    calc M * (‖r‖ * ‖Q‖) ≤ max C₀ 0 / w * (‖r‖ * (B * (1 + ‖ξ‖ ^ 2) ^ (d' / 2))) := by
          gcongr
          exact hT.trans (by gcongr; exact le_max_left _ _)
      _ = (max C₀ 0 * B * (‖r‖ * (1 + ‖ξ‖ ^ 2) ^ (d' / 2))) / w := by ring
      _ ≤ (w / 2) / w := by gcongr
      _ = 1 / 2 := by field_simp [show w ≠ 0 by positivity]
  have hsub : 1 - r • (P + Q) - (1 - r • P) = -(r • Q) := by
    rw [smul_add]
    abel
  have hlt : M * ‖1 - r • (P + Q) - (1 - r • P)‖ < 1 := by
    rw [hsub]
    linarith
  have hnorm := hinv.norm_inverse_le_of_mul_norm_sub_lt hMdef.ge hlt
  rw [hsub] at hnorm
  refine ⟨hinv.of_mul_norm_sub_lt hMdef.ge hlt, ?_⟩
  calc w * ‖(1 - r • (P + Q)).inverse‖ ≤ w * (M / (1 - M * ‖-(r • Q)‖)) := by gcongr
    _ ≤ w * (M / (1 / 2)) := by gcongr; linarith
    _ = 2 * (w * M) := by ring
    _ ≤ 2 * C₀ := by gcongr
    _ ≤ max C (2 * C₀) := le_max_right _ _

end Perturbation

end Symbol

end TauCeti
