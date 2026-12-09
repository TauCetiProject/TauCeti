/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Topology.Algebra.Module.Determinant
public import Mathlib.Topology.Homeomorph.Defs
public import TauCeti.Geometry.Symplectic.StripShear
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.UniformSpace.HeineCantor
import TauCeti.Analysis.Calculus.FDeriv.Basic
import TauCeti.Analysis.Calculus.FDeriv.Equiv
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Normed.Operator.Prod
import TauCeti.Data.Nat.Cast.Order.Field
import TauCeti.Logic.Equiv.Set
import TauCeti.Topology.Algebra.Module.Determinant

/-!
# Twist factorization of maps of the strip with near-identity derivative

Let `R_c(x, y) = (x + c y, y)` be the shear of the plane `ℝ × ℝ` with twist `c`
(`TauCeti.stripShear c`). For `c > 0` it is a positive twist map: writing `X` for the first
component of a map, `R_c` has `∂ₓ X = 1 > 0` and `∂_y X = c > 0`.

Every map `H` of the strip is `R_c ∘ N` for `N = R_c⁻¹ ∘ H`. This file shows that where the
derivative of `H` is close to the identity, the first component `X` of `N` has the derivative
signs of a *negative* twist map, `∂ₓ X > 0` and `∂_y X < 0`. Precisely, if `‖DH(q) - 1‖ ≤ δ` then
the first component of `N` satisfies

`∂ₓ X ≥ 1 - δ (1 + c)` and `∂_y X ≤ δ (1 + c) - c`

at `q` (`TauCeti.one_sub_mul_le_fderiv_stripShear_symm_comp_apply_fst`,
`TauCeti.fderiv_stripShear_symm_comp_apply_fst_le`), so both signs are strict once
`δ (1 + c) < min 1 c`. These follow from the formula `∂X - c ∂Y` for the derivative of the first
component of `N`, where `(X, Y)` are the components of `H`
(`TauCeti.fderiv_stripShear_symm_comp_apply_fst`). The factor `N` has the same Jacobian
determinant as `H` (`TauCeti.det_fderiv_stripShear_symm_comp`). Since
`R_c⁻¹ = R_(-c)` (`TauCeti.stripShear_symm`) leaves second coordinates unchanged
(`TauCeti.stripShear_symm_apply`) and commutes with the deck translation
(`TauCeti.stripShear_add_fst`), `N` maps each boundary line of the strip into itself and commutes
with the deck translation whenever `H` does.

The second half supplies the smallness. Let `t ↦ h_t`, `t ∈ [0, 1]`, be a path of maps of the
plane whose derivatives `Dh_t(p)` are jointly continuous and invertible over the unit square and
periodic under `(x, y) ↦ (x + 1, y)`, as for the lifts to the strip of an isotopy of the annulus.
For `s, t ∈ [0, 1]` an *increment* is a map `H` with `H ∘ h_s = h_t` near a point `p`, for
instance `h_t ∘ h_s⁻¹`. Its derivative at `h_s(p)` is `Dh_t(p) Dh_s(p)⁻¹`, and uniform
continuity on the compact set of times and points of the unit square makes it uniformly close to
the identity when `|t - s|` is small (`TauCeti.exists_pos_forall_norm_fderiv_sub_one_lt`).
Hence for every `c > 0` there is a mesh below which every increment `H` is `R_c ∘ N` where the
first component of `N = R_c⁻¹ ∘ H` has `∂ₓ X > 0` and `∂_y X < 0` at every point `h_s(p)` with
`p` in the strip (`TauCeti.exists_pos_forall_fderiv_stripShear_symm_comp_apply_fst_pos_and_neg`),
and in particular one uniform partition `t_j = j / K` of `[0, 1]` works for all its increments
(`TauCeti.exists_pos_forall_lt_fderiv_stripShear_symm_comp_div_apply_fst_pos_and_neg`). This is
the intended use: when the maps `h_t` preserve the strip, composing the increments writes the
time-one map `h_1 ∘ h_0⁻¹` as a composition of `2K` maps alternating between the factors `N_j`
and the shear `R_c`, whose derivatives have these signs. Such factors are the ones whose generating
functions enter the finite-dimensional action of the generating-function proof of the
Poincaré–Birkhoff theorem.

The last part assembles the factorization. For a path `t ↦ φ_t` of homeomorphisms of the plane,
a twist `c` and `K > 0`, the **twist chain** (`TauCeti.stripTwistChain φ c K`) is the sequence of
maps `F_0, F_1, …` with `F_(2j) = N_j = R_c⁻¹ ∘ φ_(t_(j+1)) ∘ φ_(t_j)⁻¹` and `F_(2j+1) = R_c` for
`t_j = j / K`. Each pair `R_c ∘ N_j` is the increment `φ_(t_(j+1)) ∘ φ_(t_j)⁻¹`, so along an orbit
`z_(k+1) = F_k(z_k)` of the first `2K` factors, `z_(2K) = φ_1 (φ_0⁻¹ z_0)`: the composite
`F_(2K-1) ∘ ⋯ ∘ F_0` is exactly `φ_1 ∘ φ_0⁻¹`
(`TauCeti.stripTwistChain_orbit_two_mul_self`). When every `φ_t`, `t ∈ [0, 1]`, maps the strip
`ℝ × [0, 1]` and each of its boundary lines onto itself, commutes with the deck translation and has
Jacobian determinant `1` on the strip, each of the `2K` factors maps the strip and each of its
boundary lines into itself, commutes with the deck translation on the strip and has Jacobian
determinant `1` there (`TauCeti.stripTwistChain_mem_strip`, `TauCeti.stripTwistChain_apply_snd`,
`TauCeti.stripTwistChain_add_fst`, `TauCeti.det_fderiv_stripTwistChain`). If moreover the
derivatives `Dφ_t(p)` are jointly continuous over the unit square and invariant under the deck
translation, then for every twist `c > 0` there is `K > 0` such that the `2K` factors are
alternately negative and positive twist maps: the first component of each of them is strictly
increasing in `x` along each line `y = t`, and in `y ∈ [0, 1]` it is strictly decreasing for the
factors `N_j` and strictly increasing for `R_c`
(`TauCeti.exists_pos_forall_strictMono_stripTwistChain`). These are the monotonicity hypotheses of
the closing defect of broken orbits of a chain of strip maps
(`TauCeti.stripClosingDefect_lt_stripClosingDefect`).

The shear `R_c` must be fixed relative to the size of the increments: for the increment
`H(x, y) = (x + (2y - 1) / 8, y)`, the factor `R_c⁻¹ ∘ H` has `∂_y X = 1 / 4 - c`, which is
negative for `c = 1` but positive for `c = 1 / 8` (see the examples at the end of the file).

## Main results

* `TauCeti.fderiv_stripShear_symm_comp_apply_fst`: the first component of the derivative of
  `R_c⁻¹ ∘ H`.
* `TauCeti.one_sub_mul_le_fderiv_stripShear_symm_comp_apply_fst`,
  `TauCeti.fderiv_stripShear_symm_comp_apply_fst_le`: the twist bounds of `R_c⁻¹ ∘ H` at a point
  where the derivative of `H` is within `δ` of the identity.
* `TauCeti.exists_pos_forall_norm_fderiv_sub_one_lt`: increments of a `C¹` path of maps of the
  strip over short time intervals have derivative uniformly close to the identity.
* `TauCeti.exists_pos_forall_fderiv_stripShear_symm_comp_apply_fst_pos_and_neg`,
  `TauCeti.exists_pos_forall_lt_fderiv_stripShear_symm_comp_div_apply_fst_pos_and_neg`: the finite
  twist factorization: the first component of each factor `R_c⁻¹ ∘ H` has `∂ₓ X > 0` and
  `∂_y X < 0` at `h_s(p)`.

* `TauCeti.stripTwistChain`: the twist chain of a path, alternating the factors `N_j` with the
  shear `R_c`.
* `TauCeti.stripTwistChain_orbit_two_mul_self`: the composite of its `2K` factors is
  `φ_1 ∘ φ_0⁻¹`.
* `TauCeti.stripTwistChain_mem_strip`, `TauCeti.stripTwistChain_apply_snd`,
  `TauCeti.stripTwistChain_add_fst`, `TauCeti.det_fderiv_stripTwistChain`: its factors preserve the
  strip, both boundary lines, the deck translation and area.
* `TauCeti.exists_pos_forall_fderiv_stripTwistChain_two_mul_apply_fst_pos_and_neg`: there is
  `K > 0` such that the factors `N_j` have `∂ₓ X > 0` and `∂_y X < 0` on the strip.
* `TauCeti.strictMono_stripTwistChain`: the factors are then increasing along the lines of the
  strip.
* `TauCeti.exists_pos_forall_strictMono_stripTwistChain`: there is `K > 0` such that the factors are
  alternately negative and positive twist maps.

## References

* C. Conley and E. Zehnder, *The Birkhoff–Lewis fixed point theorem and a conjecture of
  V. I. Arnold*, Invent. Math. 73 (1983), 33–49.
-/

public section

noncomputable section

open Filter Set
open scoped Topology

namespace TauCeti

/-! ### Twist bounds for maps near the identity -/

/-- The first component of the derivative of `R_c⁻¹ ∘ H` is `∂X - c ∂Y`, where `(X, Y)` are the
components of `H`. -/
@[simp]
theorem fderiv_stripShear_symm_comp_apply_fst (c : ℝ) (H : ℝ × ℝ → ℝ × ℝ) (q v : ℝ × ℝ) :
    (fderiv ℝ ((stripShear c).symm ∘ H) q v).1 = (fderiv ℝ H q v).1 - c * (fderiv ℝ H q v).2 := by
  rw [ContinuousLinearEquiv.comp_fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, stripShear_symm_apply]

/-- The second component of `R_c⁻¹ ∘ H` has the same derivative as that of `H`. -/
@[simp]
theorem fderiv_stripShear_symm_comp_apply_snd (c : ℝ) (H : ℝ × ℝ → ℝ × ℝ) (q v : ℝ × ℝ) :
    (fderiv ℝ ((stripShear c).symm ∘ H) q v).2 = (fderiv ℝ H q v).2 := by
  rw [ContinuousLinearEquiv.comp_fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, stripShear_symm_apply]

/-- If `‖DH(q) - 1‖ ≤ δ`, the first component `X` of `R_c⁻¹ ∘ H` has
`∂ₓ X ≥ 1 - δ (1 + c)` at `q`. -/
theorem one_sub_mul_le_fderiv_stripShear_symm_comp_apply_fst {H : ℝ × ℝ → ℝ × ℝ} {q : ℝ × ℝ}
    {c δ : ℝ} (hc : 0 ≤ c) (hH : ‖fderiv ℝ H q - 1‖ ≤ δ) :
    1 - δ * (1 + c) ≤ (fderiv ℝ ((stripShear c).symm ∘ H) q (1, 0)).1 := by
  have h₁ := (fderiv ℝ H q).norm_apply_fst_sub_fst_le (1, 0)
  have h₂ := (fderiv ℝ H q).norm_apply_snd_sub_snd_le (1, 0)
  simp only [Prod.norm_mk, norm_one, norm_zero, zero_le_one, sup_of_le_left, mul_one, sub_zero,
    Real.norm_eq_abs] at h₁ h₂
  rw [fderiv_stripShear_symm_comp_apply_fst]
  nlinarith [(abs_le.1 (h₁.trans hH)).1, (abs_le.1 (h₂.trans hH)).2]

/-- If `‖DH(q) - 1‖ ≤ δ`, the first component `X` of `R_c⁻¹ ∘ H` has
`∂_y X ≤ δ (1 + c) - c` at `q`. -/
theorem fderiv_stripShear_symm_comp_apply_fst_le {H : ℝ × ℝ → ℝ × ℝ} {q : ℝ × ℝ} {c δ : ℝ}
    (hc : 0 ≤ c) (hH : ‖fderiv ℝ H q - 1‖ ≤ δ) :
    (fderiv ℝ ((stripShear c).symm ∘ H) q (0, 1)).1 ≤ δ * (1 + c) - c := by
  have h₁ := (fderiv ℝ H q).norm_apply_fst_sub_fst_le (0, 1)
  have h₂ := (fderiv ℝ H q).norm_apply_snd_sub_snd_le (0, 1)
  simp only [Prod.norm_mk, norm_one, norm_zero, zero_le_one, sup_of_le_right, mul_one, sub_zero,
    Real.norm_eq_abs] at h₁ h₂
  rw [fderiv_stripShear_symm_comp_apply_fst]
  nlinarith [(abs_le.1 (h₁.trans hH)).2, (abs_le.1 (h₂.trans hH)).1]

/-- The factor `R_c⁻¹ ∘ H` has the same Jacobian determinant as `H`; in particular it preserves
area wherever `H` does. -/
@[simp]
theorem det_fderiv_stripShear_symm_comp (c : ℝ) (H : ℝ × ℝ → ℝ × ℝ) (q : ℝ × ℝ) :
    (fderiv ℝ ((stripShear c).symm ∘ H) q).det = (fderiv ℝ H q).det := by
  rw [ContinuousLinearEquiv.comp_fderiv, ContinuousLinearMap.det_comp, stripShear_symm,
    det_stripShear, one_mul]

/-! ### Increments of a path of maps of the strip -/

variable {h : ℝ → ℝ × ℝ → ℝ × ℝ}

/-- On the unit square, `Dh_t(p) Dh_s(p)⁻¹` is uniformly close to the identity for `|t - s|`
small. -/
private theorem exists_pos_forall_norm_mul_inverse_sub_one_lt
    (hD : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ fderiv ℝ (h q.1) q.2)
      (Icc 0 1 ×ˢ (Icc 0 1 ×ˢ Icc 0 1)))
    (hunit : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      IsUnit (fderiv ℝ (h t) p))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ η > 0, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, |t - s| < η →
      ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
        ‖fderiv ℝ (h t) p * Ring.inverse (fderiv ℝ (h s) p) - 1‖ < δ := by
  set S : Set (ℝ × ℝ × (ℝ × ℝ)) := Icc 0 1 ×ˢ (Icc 0 1 ×ˢ (Icc 0 1 ×ˢ Icc 0 1))
  -- `G (s, t, p) = Dh_t(p) Dh_s(p)⁻¹` is continuous on the compact set `S`, and equal to `1`
  -- on its diagonal `s = t`.
  have hcont : ContinuousOn (fun q : ℝ × ℝ × (ℝ × ℝ) ↦
      fderiv ℝ (h q.2.1) q.2.2 * Ring.inverse (fderiv ℝ (h q.1) q.2.2)) S := by
    have hs : ContinuousOn (fun q : ℝ × ℝ × (ℝ × ℝ) ↦ fderiv ℝ (h q.1) q.2.2) S :=
      hD.comp (continuous_fst.prodMk continuous_snd.snd).continuousOn
        fun q (hq : q ∈ S) ↦ ⟨hq.1, hq.2.2⟩
    have hinv : ContinuousOn (fun q : ℝ × ℝ × (ℝ × ℝ) ↦
        Ring.inverse (fderiv ℝ (h q.1) q.2.2)) S := fun q hq ↦ by
      have hu := hunit q.1 hq.1 q.2.2 hq.2.2
      have hi : ContinuousAt Ring.inverse (fderiv ℝ (h q.1) q.2.2) :=
        hu.unit_spec ▸ NormedRing.inverse_continuousAt hu.unit
      exact ContinuousAt.comp_continuousWithinAt (g := Ring.inverse)
        (f := fun q : ℝ × ℝ × (ℝ × ℝ) ↦ fderiv ℝ (h q.1) q.2.2) hi (hs q hq)
    exact (hD.comp continuous_snd.continuousOn fun q (hq : q ∈ S) ↦ hq.2).mul hinv
  have hcompact : IsCompact S :=
    isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  obtain ⟨η, hη, hG⟩ :=
    Metric.uniformContinuousOn_iff.1 (hcompact.uniformContinuousOn_of_continuous hcont) δ hδ
  refine ⟨η, hη, fun s hs t ht hst p hp ↦ ?_⟩
  have hd : dist (s, t, p) (s, s, p) < η := by
    rw [Prod.dist_eq, Prod.dist_eq, dist_self, dist_self, Real.dist_eq]
    exact max_lt hη (max_lt hst hη)
  have := hG _ ⟨hs, ht, hp⟩ _ ⟨hs, hs, hp⟩ hd
  rwa [Ring.mul_inverse_cancel _ (hunit s hs p hp), dist_eq_norm] at this

/-- **Increments of a path of maps of the strip have derivative uniformly close to the identity.**
Let `t ↦ h_t` be a path of maps of the plane whose derivatives `Dh_t(p)` depend continuously on
`(t, p)` and are invertible for `t ∈ [0, 1]` and `p` in the unit square, and are invariant under
the deck translation `(x, y) ↦ (x + 1, y)` of the strip `ℝ × [0, 1]`. Then for every `δ > 0`
there is `η > 0` such that for `s, t ∈ [0, 1]` with `|t - s| < η`, every increment `H` with
`H ∘ h_s = h_t` near a point `p` of the strip, differentiable at `h_s(p)`, has
`‖DH(h_s(p)) - 1‖ < δ`. -/
theorem exists_pos_forall_norm_fderiv_sub_one_lt
    (hD : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ fderiv ℝ (h q.1) q.2)
      (Icc 0 1 ×ˢ (Icc 0 1 ×ˢ Icc 0 1)))
    (hunit : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      IsUnit (fderiv ℝ (h t) p))
    (hper : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p : ℝ × ℝ, p.2 ∈ Icc (0 : ℝ) 1 →
      fderiv ℝ (h t) (p + (1, 0)) = fderiv ℝ (h t) p)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ η > 0, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, |t - s| < η →
      ∀ p : ℝ × ℝ, p.2 ∈ Icc (0 : ℝ) 1 → ∀ H : ℝ × ℝ → ℝ × ℝ,
        DifferentiableAt ℝ H (h s p) → H ∘ h s =ᶠ[𝓝 p] h t →
          ‖fderiv ℝ H (h s p) - 1‖ < δ := by
  obtain ⟨η, hη, hsmall⟩ := exists_pos_forall_norm_mul_inverse_sub_one_lt hD hunit hδ
  refine ⟨η, hη, fun s hs t ht hst p hp H hH hHp ↦ ?_⟩
  -- By periodicity the derivatives at `p` are those at the point `(fract p.1, p.2)` of the
  -- unit square.
  have hfract (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) :
      fderiv ℝ (h r) p = fderiv ℝ (h r) (Int.fract p.1, p.2) := by
    have hP : Function.Periodic (fun x ↦ fderiv ℝ (h r) (x, p.2)) 1 := fun x ↦ by
      have := hper r hr (x, p.2) hp
      rwa [Prod.mk_add_mk, add_zero] at this
    have := hP.sub_int_mul_eq ⌊p.1⌋ (x := p.1)
    rw [mul_one, Int.self_sub_floor] at this
    exact this.symm
  have hsq : (Int.fract p.1, p.2) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
    ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, hp⟩
  have hu : IsUnit (fderiv ℝ (h s) p) := hfract s hs ▸ hunit s hs _ hsq
  -- A unit is nonzero, so `h_s` is differentiable at `p`, and the chain rule identifies the
  -- derivative of the increment with `Dh_t(p) Dh_s(p)⁻¹`.
  have hds : DifferentiableAt ℝ (h s) p := by
    by_contra hnd
    exact not_isUnit_zero (fderiv_zero_of_not_differentiableAt hnd ▸ hu)
  have hchain : fderiv ℝ H (h s p) * fderiv ℝ (h s) p = fderiv ℝ (h t) p := by
    rw [ContinuousLinearMap.mul_def, ← fderiv_comp p hH hds, hHp.fderiv_eq]
  rw [← Ring.mul_inverse_cancel_right _ (fderiv ℝ H (h s p)) hu, hchain, hfract s hs,
    hfract t ht]
  exact hsmall s hs t ht hst _ hsq

/-- **The finite twist factorization.** Under the hypotheses of
`TauCeti.exists_pos_forall_norm_fderiv_sub_one_lt` and for a twist `c > 0`, there is `η > 0`
such that for `s, t ∈ [0, 1]` with `|t - s| < η` every increment `H`, with `H ∘ h_s = h_t` near a
point `p` of the strip, is `R_c ∘ N` where the first component `X` of `N = R_c⁻¹ ∘ H` has
`∂ₓ X > 0` and `∂_y X < 0` at `h_s(p)`. -/
theorem exists_pos_forall_fderiv_stripShear_symm_comp_apply_fst_pos_and_neg
    (hD : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ fderiv ℝ (h q.1) q.2)
      (Icc 0 1 ×ˢ (Icc 0 1 ×ˢ Icc 0 1)))
    (hunit : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      IsUnit (fderiv ℝ (h t) p))
    (hper : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p : ℝ × ℝ, p.2 ∈ Icc (0 : ℝ) 1 →
      fderiv ℝ (h t) (p + (1, 0)) = fderiv ℝ (h t) p)
    {c : ℝ} (hc : 0 < c) :
    ∃ η > 0, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, |t - s| < η →
      ∀ p : ℝ × ℝ, p.2 ∈ Icc (0 : ℝ) 1 → ∀ H : ℝ × ℝ → ℝ × ℝ,
        DifferentiableAt ℝ H (h s p) → H ∘ h s =ᶠ[𝓝 p] h t →
          0 < (fderiv ℝ ((stripShear c).symm ∘ H) (h s p) (1, 0)).1 ∧
            (fderiv ℝ ((stripShear c).symm ∘ H) (h s p) (0, 1)).1 < 0 := by
  -- Any `δ` with `δ (1 + c) < min 1 c` makes both twist bounds strict.
  set δ := min 1 c / (2 * (1 + c)) with hδ
  have hδpos : 0 < δ := div_pos (lt_min one_pos hc) (by positivity)
  have hδc : δ * (1 + c) = min 1 c / 2 := by
    rw [hδ]
    field_simp
  obtain ⟨η, hη, hsmall⟩ := exists_pos_forall_norm_fderiv_sub_one_lt hD hunit hper hδpos
  refine ⟨η, hη, fun s hs t ht hst p hp H hH hHp ↦ ?_⟩
  have hH' := (hsmall s hs t ht hst p hp H hH hHp).le
  have h₁ := one_sub_mul_le_fderiv_stripShear_symm_comp_apply_fst hc.le hH'
  have h₂ := fderiv_stripShear_symm_comp_apply_fst_le hc.le hH'
  have := min_le_left 1 c
  have := min_le_right 1 c
  constructor <;> linarith

/-- **The finite twist factorization along a uniform partition.** Under the hypotheses of
`TauCeti.exists_pos_forall_norm_fderiv_sub_one_lt` and for a twist `c > 0`, there is `K > 0`
such that for the partition `t_j = j / K` of `[0, 1]`, every increment `H_j`, with
`H_j ∘ h_(t_j) = h_(t_(j+1))` near a point `p` of the strip, is `R_c ∘ N_j` where the first
component `X` of `N_j = R_c⁻¹ ∘ H_j` has `∂ₓ X > 0` and `∂_y X < 0` at `h_(t_j)(p)`. -/
theorem exists_pos_forall_lt_fderiv_stripShear_symm_comp_div_apply_fst_pos_and_neg
    (hD : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ fderiv ℝ (h q.1) q.2)
      (Icc 0 1 ×ˢ (Icc 0 1 ×ˢ Icc 0 1)))
    (hunit : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      IsUnit (fderiv ℝ (h t) p))
    (hper : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p : ℝ × ℝ, p.2 ∈ Icc (0 : ℝ) 1 →
      fderiv ℝ (h t) (p + (1, 0)) = fderiv ℝ (h t) p)
    {c : ℝ} (hc : 0 < c) :
    ∃ K : ℕ, 0 < K ∧ ∀ j < K, ∀ p : ℝ × ℝ, p.2 ∈ Icc (0 : ℝ) 1 → ∀ H : ℝ × ℝ → ℝ × ℝ,
      DifferentiableAt ℝ H (h (j / K) p) → H ∘ h (j / K) =ᶠ[𝓝 p] h ((j + 1) / K) →
        0 < (fderiv ℝ ((stripShear c).symm ∘ H) (h (j / K) p) (1, 0)).1 ∧
          (fderiv ℝ ((stripShear c).symm ∘ H) (h (j / K) p) (0, 1)).1 < 0 := by
  obtain ⟨η, hη, htwist⟩ :=
    exists_pos_forall_fderiv_stripShear_symm_comp_apply_fst_pos_and_neg hD hunit hper hc
  obtain ⟨K, hK⟩ := exists_nat_one_div_lt hη
  refine ⟨K + 1, K.succ_pos, fun j hj p hp H hH hHp ↦ ?_⟩
  have hK0 : (0 : ℝ) < (K + 1 : ℕ) := by positivity
  have hj' : (j + 1 : ℝ) ≤ (K + 1 : ℕ) := by exact_mod_cast hj
  have hmem (r : ℝ) (hr0 : 0 ≤ r) (hr : r ≤ (K + 1 : ℕ)) : r / (K + 1 : ℕ) ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one hK0).2 hr⟩
  refine htwist _ (hmem j j.cast_nonneg (by linarith)) _ (hmem (j + 1) (by positivity) hj') ?_
    p hp H hH hHp
  rw [← sub_div, add_sub_cancel_left, abs_of_pos (by positivity)]
  simpa using hK

/-! ### The twist chain of a path of homeomorphisms -/

variable {φ : ℝ → ℝ × ℝ ≃ₜ ℝ × ℝ} {c : ℝ} {K : ℕ}

/-- **The twist chain** of a path `t ↦ φ_t` of homeomorphisms of the plane, for a twist `c` and
the uniform partition `t_j = j / K` of `[0, 1]`. The factor of even index `2 j` is
`N_j = R_c⁻¹ ∘ φ_(t_(j+1)) ∘ φ_(t_j)⁻¹` and the factor of odd index `2 j + 1` is the shear `R_c`
(`TauCeti.stripTwistChain_two_mul`, `TauCeti.stripTwistChain_two_mul_add_one`), so that each pair
`R_c ∘ N_j` is the increment `φ_(t_(j+1)) ∘ φ_(t_j)⁻¹` of the path. -/
def stripTwistChain (φ : ℝ → ℝ × ℝ ≃ₜ ℝ × ℝ) (c : ℝ) (K k : ℕ) : ℝ × ℝ → ℝ × ℝ :=
  if Even k then
    (stripShear c).symm ∘ φ ((((k / 2 : ℕ) : ℝ) + 1) / K) ∘ (φ (((k / 2 : ℕ) : ℝ) / K)).symm
  else stripShear c

/-- The factor of even index `2 j` of the twist chain is `N_j = R_c⁻¹ ∘ φ_(t_(j+1)) ∘ φ_(t_j)⁻¹`. -/
@[simp]
theorem stripTwistChain_two_mul (φ : ℝ → ℝ × ℝ ≃ₜ ℝ × ℝ) (c : ℝ) (K j : ℕ) :
    stripTwistChain φ c K (2 * j) =
      (stripShear c).symm ∘ φ ((j + 1) / K) ∘ (φ (j / K)).symm := by
  simp [stripTwistChain]

/-- The factor of odd index `2 j + 1` of the twist chain is the shear `R_c`. -/
@[simp]
theorem stripTwistChain_two_mul_add_one (φ : ℝ → ℝ × ℝ ≃ₜ ℝ × ℝ) (c : ℝ) (K j : ℕ) :
    stripTwistChain φ c K (2 * j + 1) = stripShear c := by
  simp [stripTwistChain]

/-- **Each pair of factors is an increment of the path**:
`R_c ∘ N_j = φ_(t_(j+1)) ∘ φ_(t_j)⁻¹`. -/
theorem stripTwistChain_two_mul_add_one_comp_two_mul (φ : ℝ → ℝ × ℝ ≃ₜ ℝ × ℝ) (c : ℝ)
    (K j : ℕ) :
    stripTwistChain φ c K (2 * j + 1) ∘ stripTwistChain φ c K (2 * j) =
      φ ((j + 1) / K) ∘ (φ (j / K)).symm := by
  ext1 p
  simp [stripTwistChain_two_mul, stripTwistChain_two_mul_add_one]

/-- **The exact composition.** Along an orbit `z_(k+1) = F_k(z_k)` of the first `2 n` factors of the
twist chain, every second point is the image of the starting point under the increment of the path
from time `0`: `z_(2 j) = φ_(t_j) (φ_0⁻¹ z_0)` for `j ≤ n`. -/
theorem stripTwistChain_orbit_two_mul {n : ℕ} {z : ℕ → ℝ × ℝ}
    (hz : ∀ k < 2 * n, z (k + 1) = stripTwistChain φ c K k (z k)) :
    ∀ j ≤ n, z (2 * j) = φ (j / K) ((φ 0).symm (z 0)) := by
  intro j hj
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring, hz _ (by omega), hz _ (by omega),
      ih (by omega), ← Function.comp_apply (f := stripTwistChain φ c K (2 * j + 1)),
      stripTwistChain_two_mul_add_one_comp_two_mul]
    simp

/-- **The composite of the twist chain is the time-one map.** For `K > 0`, along an orbit
`z_(k+1) = F_k(z_k)` of the `2 K` factors of the twist chain, `z_(2 K) = φ_1 (φ_0⁻¹ z_0)`: the
composite `F_(2K-1) ∘ ⋯ ∘ F_0` is `φ_1 ∘ φ_0⁻¹`. -/
theorem stripTwistChain_orbit_two_mul_self (hK : 0 < K) {z : ℕ → ℝ × ℝ}
    (hz : ∀ k < 2 * K, z (k + 1) = stripTwistChain φ c K k (z k)) :
    z (2 * K) = φ 1 ((φ 0).symm (z 0)) := by
  rw [stripTwistChain_orbit_two_mul hz K le_rfl, div_self (by exact_mod_cast hK.ne')]

/-- **The factors of the twist chain preserve each boundary line** `y = 0` and `y = 1` of the strip,
when every `φ_t`, `t ∈ [0, 1]`, maps each of them onto itself. -/
theorem stripTwistChain_apply_snd
    (hline : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ ({0, 1} : Set ℝ), φ t '' {p | p.2 = y} = {p | p.2 = y})
    {k : ℕ} (hk : k < 2 * K) {y : ℝ} (hy : y ∈ ({0, 1} : Set ℝ)) (x : ℝ) :
    (stripTwistChain φ c K k (x, y)).2 = y := by
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' k
  · have hs : (j : ℝ) / K ∈ Icc (0 : ℝ) 1 := Nat.cast_div_mem_Icc (by omega)
    have ht : ((j : ℝ) + 1) / K ∈ Icc (0 : ℝ) 1 := Nat.cast_add_one_div_mem_Icc (by omega)
    rw [stripTwistChain_two_mul]
    have hp : (φ (j / K)).symm (x, y) ∈ {p : ℝ × ℝ | p.2 = y} := by
      rw [← mem_preimage, Homeomorph.preimage_symm, hline _ hs y hy, mem_ofPred_eq]
    have hq := (hline _ ht y hy).subset (mem_image_of_mem _ hp)
    simpa [stripShear_symm_apply] using hq
  · simp [stripTwistChain_two_mul_add_one, stripShear_apply]

/-- The factors of the twist chain of a path of `Cⁿ` diffeomorphisms of the plane are `Cⁿ`. -/
theorem contDiff_stripTwistChain {n : WithTop ℕ∞}
    (hφ : ∀ t ∈ Icc (0 : ℝ) 1, ContDiff ℝ n (φ t))
    (hφs : ∀ t ∈ Icc (0 : ℝ) 1, ContDiff ℝ n (φ t).symm) {k : ℕ} (hk : k < 2 * K) :
    ContDiff ℝ n (stripTwistChain φ c K k) := by
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' k
  · have hs : (j : ℝ) / K ∈ Icc (0 : ℝ) 1 := Nat.cast_div_mem_Icc (by omega)
    have ht : ((j : ℝ) + 1) / K ∈ Icc (0 : ℝ) 1 := Nat.cast_add_one_div_mem_Icc (by omega)
    rw [stripTwistChain_two_mul]
    exact (stripShear c).symm.contDiff.comp ((hφ _ ht).comp (hφs _ hs))
  · rw [stripTwistChain_two_mul_add_one]
    exact (stripShear c).contDiff

/-- The factors of the twist chain of a path of homeomorphisms of the plane are injective. -/
theorem stripTwistChain_injective (k : ℕ) : Function.Injective (stripTwistChain φ c K k) := by
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' k
  · rw [stripTwistChain_two_mul]
    exact (stripShear c).symm.injective.comp ((φ _).injective.comp (φ _).symm.injective)
  · rw [stripTwistChain_two_mul_add_one]
    exact (stripShear c).injective

section Boundary

variable (hS : ∀ t ∈ Icc (0 : ℝ) 1, φ t '' (univ ×ˢ Icc 0 1) = univ ×ˢ Icc 0 1)
include hS

/-- **The factors of the twist chain preserve the strip** `ℝ × [0, 1]`, when every `φ_t`,
`t ∈ [0, 1]`, maps the strip onto itself. -/
theorem stripTwistChain_mem_strip {k : ℕ} (hk : k < 2 * K) {p : ℝ × ℝ}
    (hp : p ∈ univ ×ˢ Icc (0 : ℝ) 1) : stripTwistChain φ c K k p ∈ univ ×ˢ Icc (0 : ℝ) 1 := by
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' k
  · have hs : (j : ℝ) / K ∈ Icc (0 : ℝ) 1 := Nat.cast_div_mem_Icc (by omega)
    have ht : ((j : ℝ) + 1) / K ∈ Icc (0 : ℝ) 1 := Nat.cast_add_one_div_mem_Icc (by omega)
    rw [stripTwistChain_two_mul]
    have hq := (hS _ ht).subset
      (mem_image_of_mem _ (Equiv.symm_apply_mem_of_image_eq (hS _ hs) hp))
    exact ⟨mem_univ _, by simpa [stripShear_symm_apply] using hq.2⟩
  · rw [stripTwistChain_two_mul_add_one]
    exact ⟨mem_univ _, by simpa [stripShear_apply] using hp.2⟩

/-- **The factors of the twist chain commute with the deck translation** `(x, y) ↦ (x + 1, y)` on
the strip, when every `φ_t`, `t ∈ [0, 1]`, does. -/
theorem stripTwistChain_add_fst
    (hadd : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1, φ t (p + (1, 0)) = φ t p + (1, 0))
    {k : ℕ} (hk : k < 2 * K) {p : ℝ × ℝ} (hp : p ∈ univ ×ˢ Icc (0 : ℝ) 1) :
    stripTwistChain φ c K k (p + (1, 0)) = stripTwistChain φ c K k p + (1, 0) := by
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' k
  · have hs : (j : ℝ) / K ∈ Icc (0 : ℝ) 1 := Nat.cast_div_mem_Icc (by omega)
    have ht : ((j : ℝ) + 1) / K ∈ Icc (0 : ℝ) 1 := Nat.cast_add_one_div_mem_Icc (by omega)
    have hq : (φ (j / K)).symm p ∈ univ ×ˢ Icc (0 : ℝ) 1 :=
      Equiv.symm_apply_mem_of_image_eq (hS _ hs) hp
    have hsymm : (φ (j / K)).symm (p + (1, 0)) = (φ (j / K)).symm p + (1, 0) := by
      rw [Homeomorph.symm_apply_eq, hadd _ hs _ hq, Homeomorph.apply_symm_apply]
    simp only [stripTwistChain_two_mul, Function.comp_apply, hsymm, hadd _ ht _ hq,
      stripShear_symm, stripShear_add_fst]
  · simp only [stripTwistChain_two_mul_add_one, stripShear_add_fst]

end Boundary

/-- **The factors of the twist chain commute with the deck translation** on the whole plane, when
every `φ_t`, `t ∈ [0, 1]`, does. This is the whole-plane counterpart of
`TauCeti.stripTwistChain_add_fst`. -/
theorem stripTwistChain_add_fst_of_forall
    (hadd : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p : ℝ × ℝ, φ t (p + (1, 0)) = φ t p + (1, 0)) {k : ℕ}
    (hk : k < 2 * K) (p : ℝ × ℝ) :
    stripTwistChain φ c K k (p + (1, 0)) = stripTwistChain φ c K k p + (1, 0) := by
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' k
  · have hs : (j : ℝ) / K ∈ Icc (0 : ℝ) 1 := Nat.cast_div_mem_Icc (by omega)
    have ht : ((j : ℝ) + 1) / K ∈ Icc (0 : ℝ) 1 := Nat.cast_add_one_div_mem_Icc (by omega)
    -- `φ_(t_j)⁻¹` commutes with the deck translation since `φ_(t_j)` does.
    have hsymm : (φ (j / K)).symm (p + (1, 0)) = (φ (j / K)).symm p + (1, 0) :=
      (show Function.Semiconj (φ (j / K)) (· + (1, 0)) (· + (1, 0)) from hadd _ hs).inverse_left
        (φ _).left_inv (φ _).right_inv p
    simp only [stripTwistChain_two_mul, Function.comp_apply, hsymm, hadd _ ht, stripShear_symm,
      stripShear_add_fst]
  · simp only [stripTwistChain_two_mul_add_one, stripShear_add_fst]

/-- **The factors of the twist chain are increasing along the lines of the strip**: if the factors
`N_j`, `j < K`, have `∂ₓ X > 0` on the strip, then the first component of each of the first `2 K`
factors is strictly increasing in `x` along every line `y = t`, `t ∈ [0, 1]`. -/
theorem strictMono_stripTwistChain
    (hpos : ∀ j < K, ∀ q ∈ univ ×ˢ Icc (0 : ℝ) 1,
      0 < (fderiv ℝ (stripTwistChain φ c K (2 * j)) q (1, 0)).1)
    {k : ℕ} (hk : k < 2 * K) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    StrictMono fun x ↦ (stripTwistChain φ c K k (x, t)).1 := by
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' k
  · refine strictMono_of_deriv_pos fun x ↦ ?_
    have hpx := hpos j (by omega) (x, t) ⟨mem_univ _, ht⟩
    have hd : DifferentiableAt ℝ (stripTwistChain φ c K (2 * j)) (x, t) :=
      differentiableAt_of_fderiv_ne_zero fun h ↦ hpx.ne' (by rw [h]; simp)
    rw [(hasDerivAt_fst_slice_left hd).deriv]
    exact hpx
  · simp only [stripTwistChain_two_mul_add_one, stripShear_apply]
    exact fun a b hab ↦ by simpa using hab

/-! ### Area and twist signs of the factors -/

section Derivative

variable (hS : ∀ t ∈ Icc (0 : ℝ) 1, φ t '' (univ ×ˢ Icc 0 1) = univ ×ˢ Icc 0 1)
  (hdet : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1, (fderiv ℝ (φ t) p).det ≠ 0)
include hS hdet

/-- An increment `φ_t ∘ φ_s⁻¹`, `s, t ∈ [0, 1]`, of a path with nonzero Jacobian determinant on
the strip is differentiable at every point `q` of the strip, with derivative
`Dφ_t(p) ∘ Dφ_s(p)⁻¹` for `p = φ_s⁻¹ q`. -/
private theorem hasFDerivAt_comp_symm {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
    {q : ℝ × ℝ} (hq : q ∈ univ ×ˢ Icc (0 : ℝ) 1) :
    HasFDerivAt (φ t ∘ (φ s).symm)
      ((fderiv ℝ (φ t) ((φ s).symm q)).comp
        (((fderiv ℝ (φ s) ((φ s).symm q)).toContinuousLinearEquivOfDetNeZero
          (hdet s hs _ (Equiv.symm_apply_mem_of_image_eq (hS _ hs) hq))).symm :
            ℝ × ℝ →L[ℝ] ℝ × ℝ)) q :=
  (differentiableAt_of_det_fderiv_ne_zero
    (hdet t ht _ (Equiv.symm_apply_mem_of_image_eq (hS _ hs) hq))).hasFDerivAt.comp q
    ((φ s).hasFDerivAt_symm_of_det_fderiv_ne_zero
      (hdet s hs _ (Equiv.symm_apply_mem_of_image_eq (hS _ hs) hq)))

omit hdet in
/-- The factor `N_j = R_c⁻¹ ∘ φ_(t_(j+1)) ∘ φ_(t_j)⁻¹` of the twist chain has Jacobian
determinant `1` at every point of the strip. -/
private theorem det_fderiv_stripTwistChain_two_mul
    (hdet : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1, (fderiv ℝ (φ t) p).det = 1)
    {j : ℕ} (hj : 2 * j < 2 * K) {q : ℝ × ℝ} (hq : q ∈ univ ×ˢ Icc (0 : ℝ) 1) :
    (fderiv ℝ (stripTwistChain φ c K (2 * j)) q).det = 1 := by
  have hs : (j : ℝ) / K ∈ Icc (0 : ℝ) 1 := Nat.cast_div_mem_Icc (by omega)
  have ht : ((j : ℝ) + 1) / K ∈ Icc (0 : ℝ) 1 := Nat.cast_add_one_div_mem_Icc (by omega)
  have hp : (φ (j / K)).symm q ∈ univ ×ˢ Icc (0 : ℝ) 1 :=
    Equiv.symm_apply_mem_of_image_eq (hS _ hs) hq
  rw [stripTwistChain_two_mul, det_fderiv_stripShear_symm_comp,
    (hasFDerivAt_comp_symm hS (fun t ht p hp ↦ by simp [hdet t ht p hp]) hs ht hq).fderiv]
  simp [ContinuousLinearMap.det_comp, hdet _ ht _ hp, hdet _ hs _ hp]

omit hdet in
/-- **The factors of the twist chain preserve area**: at every point of the strip each factor has
Jacobian determinant `1`, when every `φ_t`, `t ∈ [0, 1]`, maps the strip onto itself and has
Jacobian determinant `1` at its points. -/
theorem det_fderiv_stripTwistChain
    (hdet : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1, (fderiv ℝ (φ t) p).det = 1)
    {k : ℕ} (hk : k < 2 * K) {q : ℝ × ℝ} (hq : q ∈ univ ×ˢ Icc (0 : ℝ) 1) :
    (fderiv ℝ (stripTwistChain φ c K k) q).det = 1 := by
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' k
  · exact det_fderiv_stripTwistChain_two_mul hS hdet hk hq
  · rw [stripTwistChain_two_mul_add_one, ContinuousLinearEquiv.fderiv, det_stripShear]

/-- **The derivative signs of the negative twist factors.** Let `t ↦ φ_t` be a path of
homeomorphisms of the plane, each mapping the strip `ℝ × [0, 1]` onto itself, with nonzero
Jacobian determinant at the points of the strip, with derivatives `Dφ_t(p)` jointly continuous
over the unit square and invariant under the deck translation `(x, y) ↦ (x + 1, y)`. Then for every
twist `c > 0` there is `K > 0` such that at every point of the strip the first component `X` of
each factor `N_j`, `j < K`, of the twist chain of `φ` has `∂ₓ X > 0` and `∂_y X < 0`. -/
theorem exists_pos_forall_fderiv_stripTwistChain_two_mul_apply_fst_pos_and_neg
    (hD : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ fderiv ℝ (φ q.1) q.2)
      (Icc 0 1 ×ˢ (Icc 0 1 ×ˢ Icc 0 1)))
    (hper : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p : ℝ × ℝ, p.2 ∈ Icc (0 : ℝ) 1 →
      fderiv ℝ (φ t) (p + (1, 0)) = fderiv ℝ (φ t) p)
    (hc : 0 < c) :
    ∃ K : ℕ, 0 < K ∧ ∀ j < K, ∀ q ∈ univ ×ˢ Icc (0 : ℝ) 1,
      0 < (fderiv ℝ (stripTwistChain φ c K (2 * j)) q (1, 0)).1 ∧
        (fderiv ℝ (stripTwistChain φ c K (2 * j)) q (0, 1)).1 < 0 := by
  have hunit (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (p : ℝ × ℝ) (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc 0 1) :
      IsUnit (fderiv ℝ (φ t) p) := by
    have hne := hdet t ht p ⟨mem_univ _, hp.2⟩
    exact ⟨((fderiv ℝ (φ t) p).toContinuousLinearEquivOfDetNeZero hne).toUnit,
      (fderiv ℝ (φ t) p).coe_toContinuousLinearEquivOfDetNeZero hne⟩
  obtain ⟨K, hK, htwist⟩ :=
    exists_pos_forall_lt_fderiv_stripShear_symm_comp_div_apply_fst_pos_and_neg
      (h := fun t ↦ φ t) hD hunit hper hc
  refine ⟨K, hK, fun j hj q hq ↦ ?_⟩
  -- Apply the twist bounds to the increment `φ_(t_(j+1)) ∘ φ_(t_j)⁻¹` at `φ_(t_j)⁻¹ q`.
  have hs : (j : ℝ) / K ∈ Icc (0 : ℝ) 1 := Nat.cast_div_mem_Icc hj.le
  have ht : ((j : ℝ) + 1) / K ∈ Icc (0 : ℝ) 1 := Nat.cast_add_one_div_mem_Icc hj
  have hH := (hasFDerivAt_comp_symm hS hdet hs ht hq).differentiableAt
  have hp : (φ (j / K)).symm q ∈ univ ×ˢ Icc (0 : ℝ) 1 :=
    Equiv.symm_apply_mem_of_image_eq (hS _ hs) hq
  have := htwist j hj _ hp.2 _ (by rwa [Homeomorph.apply_symm_apply])
    (Eventually.of_forall fun y ↦ by simp)
  rw [Homeomorph.apply_symm_apply] at this
  rwa [stripTwistChain_two_mul]

/-- **The twist chain alternates negative and positive twist maps.** Let `t ↦ φ_t` be a path of
homeomorphisms of the plane, each mapping the strip `ℝ × [0, 1]` onto itself, with nonzero
Jacobian determinant at the points of the strip, with derivatives `Dφ_t(p)` jointly continuous
over the unit square and invariant under the deck translation `(x, y) ↦ (x + 1, y)`. Then for every
twist `c > 0` there is `K > 0` such that on the strip the first component `X` of every one of
the first `2K` factors of the twist chain of `φ` is strictly increasing in `x` along every line
`y = t`, `t ∈ [0, 1]`, and in `y ∈ [0, 1]` it is strictly decreasing for the factors `N_j` of even
index and strictly increasing for the shears `R_c` of odd index. -/
theorem exists_pos_forall_strictMono_stripTwistChain
    (hD : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ fderiv ℝ (φ q.1) q.2)
      (Icc 0 1 ×ˢ (Icc 0 1 ×ˢ Icc 0 1)))
    (hper : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p : ℝ × ℝ, p.2 ∈ Icc (0 : ℝ) 1 →
      fderiv ℝ (φ t) (p + (1, 0)) = fderiv ℝ (φ t) p)
    (hc : 0 < c) :
    ∃ K : ℕ, 0 < K ∧ ∀ k < 2 * K,
      (∀ t ∈ Icc (0 : ℝ) 1, StrictMono fun x ↦ (stripTwistChain φ c K k (x, t)).1) ∧
      (Even k → ∀ x, StrictAntiOn (fun t ↦ (stripTwistChain φ c K k (x, t)).1) (Icc 0 1)) ∧
      (Odd k → ∀ x, StrictMonoOn (fun t ↦ (stripTwistChain φ c K k (x, t)).1) (Icc 0 1)) := by
  obtain ⟨K, hK, hsign⟩ :=
    exists_pos_forall_fderiv_stripTwistChain_two_mul_apply_fst_pos_and_neg hS hdet hD hper hc
  refine ⟨K, hK, fun k hk ↦ ⟨fun t ht ↦
    strictMono_stripTwistChain (fun j hj q hq ↦ (hsign j hj q hq).1) hk ht, ?_⟩⟩
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' k
  · exact ⟨fun _ x ↦ strictAntiOn_fst_slice_of_neg ordConnected_Icc fun t ht ↦
        (hsign j (by omega) (x, t) ⟨mem_univ _, ht⟩).2,
      fun h ↦ absurd h (Nat.not_odd_iff_even.2 (even_two_mul j))⟩
  · simp only [stripTwistChain_two_mul_add_one, stripShear_apply]
    exact ⟨fun h ↦ absurd h (Nat.not_even_iff_odd.2 (odd_two_mul_add_one j)),
      fun _ x s _ t _ hst ↦ by simpa using mul_lt_mul_of_pos_left hst hc⟩

end Derivative

/-! ### Examples

For the increment `H(x, y) = (x + (2y - 1) / 8, y)` the factor `R_c⁻¹ ∘ H` has
`∂_y X = 1 / 4 - c`. For `c = 1` this is `-3 / 4`, a negative twist, while for `c = 1 / 8`, a
shear smaller than the twist of the increment, it is `1 / 8 > 0`. -/

example (c : ℝ) (p : ℝ × ℝ) :
    (fderiv ℝ ((stripShear c).symm ∘ fun q : ℝ × ℝ ↦ (q.1 + (2 * q.2 - 1) / 8, q.2)) p
      (0, 1)).1 = 1 / 4 - c := by
  have hH : (fun q : ℝ × ℝ ↦ (q.1 + (2 * q.2 - 1) / 8, q.2)) =
      fun q ↦ stripShear (1 / 4) q - ((1 : ℝ) / 8, (0 : ℝ)) := by
    ext q <;> simp only [stripShear_apply, Prod.fst_sub, Prod.snd_sub, sub_zero]; ring
  rw [ContinuousLinearEquiv.comp_fderiv, hH, fderiv_sub_const, ContinuousLinearEquiv.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, stripShear_apply,
    stripShear_symm_apply]
  ring

end TauCeti
