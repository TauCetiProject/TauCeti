/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.Harmonic.Signature
import TauCeti.Geometry.Manifold.Riemannian.HodgeStar.Pairing
import TauCeti.Geometry.Manifold.Riemannian.L2Form.Adjoint
import TauCeti.LinearAlgebra.BilinearForm.HodgeIndex
import TauCeti.LinearAlgebra.QuadraticForm.LightCone

/-!
# Pairings with a closed self-dual form when `b⁺ = 1`

Let `M` be a compact oriented Riemannian manifold without boundary of dimension `2k`, with `k` even,
and let `Q([φ], [ψ]) = ∫_M φ ∧ ψ` be its intersection form on `H^k_dR(M)`. Suppose that `Q` has
positive index of inertia `b⁺ ≤ 1`. The classes of nonnegative square then form a cone with two
halves, and the sign of the pairing with a closed self-dual form `γ` tells the halves apart. This
file computes that sign from a pairing which does not involve the metric, and shows that it is
stable under a perturbation that is small in `L²`.

Let `φ` and `θ` be closed `k`-forms of nonnegative square with `Q([γ], [θ]) > 0`. For a smooth form
`η`, closed or not, the number `∫_M ⟨φ - η, γ⟩ vol = Q([φ], [γ]) - ∫_M ⟨η, γ⟩ vol` has the sign of
`Q([φ], [θ])` in each of the following two cases:

* `4 ∫ |η|² vol * ∫ |θ⁺|² vol < Q([φ], [θ])²`;
* `∫ |η|² vol < Q([φ], [φ])`, a bound that does not depend on the metric.

On a four-manifold with `b₂⁺ = 1`, where `φ` represents the curvature of a determinant line and `η`
a perturbation of the Seiberg–Witten equations, `∫_M ⟨φ - η, γ⟩ vol` is the coordinate whose sign
distinguishes the two chambers.

**The proof.** By Cauchy–Schwarz `η` does not change the sign as long as
`∫ |η|² vol * Q([γ], [γ]) < Q([φ], [γ])²`. For the first case, `Q` is negative semidefinite on the
orthogonal complement of `[γ]`, which gives `Q(γ, γ) |Q(φ, θ)| ≤ 2 |Q(φ, γ)| Q(γ, θ)`
(`LinearMap.BilinForm.abs_apply_mul_apply_sub_le`), while
`Q(γ, θ)² ≤ ∫ |θ⁺|² vol * Q(γ, γ)`. The second case is the Hodge index inequality
`Q(φ, φ) Q(γ, γ) ≤ Q(φ, γ)²`.

## Main results

All are in the namespace `TauCeti.deRhamCohomology`.

* `integralTopForm_inner_sub_eq_intersectionForm_sub`: the formula for `∫_M ⟨φ - η, γ⟩ vol`.
* `sign_integralTopForm_inner_sub_eq_sign_intersectionForm`: `η` does not change the sign if
  `∫ |η|² vol * Q([γ], [γ]) < Q([φ], [γ])²`. No assumption on `b⁺` is needed.
* `sq_intersectionForm_mk_le_of_mem_selfDualForms`: `Q([θ], [γ])² ≤ ∫ |θ⁺|² vol * Q([γ], [γ])`.
* `sign_integralTopForm_inner_sub_eq_of_four_mul_lt`,
  `sign_integralTopForm_inner_sub_eq_of_lt`: the two cases above, for `b⁺ ≤ 1`.

## References

* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, Chapter 6.
-/

public section

noncomputable section

open Bundle Module QuadraticMap
open scoped Manifold ContDiff

namespace TauCeti.deRhamCohomology

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [BoundarylessManifold I M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] {k : ℕ}
  {o : Manifold.Orientation I M (Fin (k + k))} {φ θ γ : closedForms I M k} {η : SmoothForm I M ℝ k}

/-- `∫_M ⟨φ - η, γ⟩ vol = Q([φ], [γ]) - ∫_M ⟨η, γ⟩ vol` for a closed form `φ`, a closed self-dual
form `γ` and any smooth form `η`, where `Q` is the intersection form. -/
theorem integralTopForm_inner_sub_eq_intersectionForm_sub
    (hγ : γ.val ∈ SmoothForm.selfDualForms o) :
    integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k ((φ.val - η).val x)
        (γ.val.val x) • riemannianVolumeForm o x) =
      intersectionForm o (mk I k φ) (mk I k γ) -
        integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k (η.val x)
          (γ.val.val x) • riemannianVolumeForm o x) := by
  have h := SmoothForm.integralTopForm_inner_add_left o rfl (φ.val - η) η γ.val
    (.inr (by simp [compactlySupportedForms_eq_top]))
  rw [sub_add_cancel] at h
  rw [intersectionForm_mk, ← RoughForm.inner_smul_riemannianVolumeForm_eq_wedge_of_mem_selfDualForms
    o _ (SmoothForm.coe_mem_selfDualForms_iff.2 hγ)]
  linarith

/-- **Small perturbations preserve the sign of the pairing with a self-dual form.** Let `φ` be a
closed form and `γ` a closed self-dual form. If `∫_M |η|² vol * Q([γ], [γ]) < Q([φ], [γ])²`, then
`∫_M ⟨φ - η, γ⟩ vol` has the sign of `Q([φ], [γ])`. -/
theorem sign_integralTopForm_inner_sub_eq_sign_intersectionForm
    (hγ : γ.val ∈ SmoothForm.selfDualForms o)
    (hη : integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k (η.val x) (η.val x) •
        riemannianVolumeForm o x) * intersectionForm o (mk I k γ) (mk I k γ) <
      intersectionForm o (mk I k φ) (mk I k γ) ^ 2) :
    SignType.sign (integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k
        ((φ.val - η).val x) (γ.val.val x) • riemannianVolumeForm o x)) =
      SignType.sign (intersectionForm o (mk I k φ) (mk I k γ)) := by
  rw [integralTopForm_inner_sub_eq_intersectionForm_sub hγ]
  rw [intersectionForm_mk_self_of_mem_selfDualForms o hγ] at hη
  have hcs := SmoothForm.sq_integralTopForm_inner_smul_riemannianVolumeForm_le o (α := η)
    (β := γ.val) (by simp [compactlySupportedForms_eq_top])
    (by simp [compactlySupportedForms_eq_top])
  have habs := abs_lt.1 (sq_lt_sq.1 (hcs.trans_lt hη))
  rcases lt_trichotomy (intersectionForm o (mk I k φ) (mk I k γ)) 0 with h | h | h
  · rw [abs_of_neg h] at habs
    rw [sign_neg h, sign_neg (by linarith)]
  · rw [h, abs_zero] at habs
    linarith
  · rw [abs_of_pos h] at habs
    rw [sign_pos h, sign_pos (by linarith)]

/-- **Cauchy–Schwarz for a closed form and a closed self-dual form**: the square of `Q([θ], [γ])` is
at most `∫_M |θ⁺|² vol * Q([γ], [γ])`, where `θ⁺` is the self-dual part of `θ`. -/
theorem sq_intersectionForm_mk_le_of_mem_selfDualForms (hγ : γ.val ∈ SmoothForm.selfDualForms o) :
    intersectionForm o (mk I k θ) (mk I k γ) ^ 2 ≤
      integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k
          ((SmoothForm.selfDualPart o θ.val).val x) ((SmoothForm.selfDualPart o θ.val).val x) •
            riemannianVolumeForm o x) *
        intersectionForm o (mk I k γ) (mk I k γ) := by
  rw [intersectionForm_mk_eq_integralTopForm_inner_selfDualPart o θ hγ,
    intersectionForm_mk_self_of_mem_selfDualForms o hγ]
  exact SmoothForm.sq_integralTopForm_inner_smul_riemannianVolumeForm_le o
    (by simp [compactlySupportedForms_eq_top]) (by simp [compactlySupportedForms_eq_top])

/-- A closed self-dual form `γ` with `Q([γ], [θ]) ≠ 0` has `Q([γ], [γ]) > 0`. -/
private theorem intersectionForm_self_pos (hγ : γ.val ∈ SmoothForm.selfDualForms o)
    (hγθ : intersectionForm o (mk I k γ) (mk I k θ) ≠ 0) :
    0 < intersectionForm o (mk I k γ) (mk I k γ) := by
  have h0 : 0 ≤ intersectionForm o (mk I k γ) (mk I k γ) := by
    rw [intersectionForm_mk_self_of_mem_selfDualForms o hγ]
    exact SmoothForm.integralTopForm_inner_self_smul_riemannianVolumeForm_nonneg o
      (by simp [compactlySupportedForms_eq_top])
  refine h0.lt_of_ne' fun h ↦ hγθ ?_
  have hle := sq_intersectionForm_mk_le_of_mem_selfDualForms (θ := θ) hγ
  rw [h, mul_zero] at hle
  rw [intersectionForm_swap, pow_eq_zero_iff two_ne_zero |>.1 (hle.antisymm (sq_nonneg _)),
    mul_zero]

variable [FiniteDimensional ℝ (deRhamCohomology I M k)]

/-- The sign and the size of `Q([φ], [γ])` for two classes of nonnegative square and a closed
self-dual form, when `b⁺ ≤ 1`. -/
private theorem sign_eq_and_le (hk : Even k)
    (hsig : sigPos (LinearMap.BilinMap.toQuadraticMap (intersectionForm o)) ≤ 1)
    (hφ : 0 ≤ intersectionForm o (mk I k φ) (mk I k φ))
    (hθ : 0 ≤ intersectionForm o (mk I k θ) (mk I k θ))
    (hφθ : intersectionForm o (mk I k φ) (mk I k θ) ≠ 0)
    (hγ : γ.val ∈ SmoothForm.selfDualForms o)
    (hγθ : 0 < intersectionForm o (mk I k γ) (mk I k θ)) :
    SignType.sign (intersectionForm o (mk I k φ) (mk I k γ)) =
        SignType.sign (intersectionForm o (mk I k φ) (mk I k θ)) ∧
      intersectionForm o (mk I k γ) (mk I k γ) * |intersectionForm o (mk I k φ) (mk I k θ)| ≤
        2 * (|intersectionForm o (mk I k φ) (mk I k γ)| *
          intersectionForm o (mk I k γ) (mk I k θ)) := by
  have hsymm := isSymm_intersectionForm o hk
  have hpos := intersectionForm_self_pos hγ hγθ.ne'
  have h := LinearMap.BilinForm.abs_apply_mul_apply_sub_le hsymm hpos
    (fun d hd ↦ LinearMap.BilinForm.apply_self_nonpos_of_sigPos_le_one hsymm hsig hpos hd) hφ hθ
  rw [hsymm.eq (mk I k θ)] at h
  set a := intersectionForm o (mk I k φ) (mk I k γ)
  set b := intersectionForm o (mk I k γ) (mk I k θ)
  set c := intersectionForm o (mk I k φ) (mk I k θ)
  rcases lt_trichotomy a 0 with ha | ha | ha
  · rw [abs_of_neg (mul_neg_of_neg_of_pos ha hγθ)] at h
    have hc : c < 0 := hφθ.lt_of_le (nonpos_of_mul_nonpos_right (by linarith [abs_le.1 h]) hpos)
    rw [sign_neg ha, sign_neg hc, abs_of_neg ha, abs_of_neg hc]
    exact ⟨rfl, by linarith [abs_le.1 h]⟩
  · rw [ha, zero_mul, sub_zero, abs_zero, abs_nonpos_iff, mul_eq_zero] at h
    exact absurd (h.resolve_left hpos.ne') hφθ
  · rw [abs_of_pos (mul_pos ha hγθ)] at h
    have hc : 0 < c :=
      hφθ.lt_of_le' (nonneg_of_mul_nonneg_right (by linarith [abs_le.1 h]) hpos)
    rw [sign_pos ha, sign_pos hc, abs_of_pos ha, abs_of_pos hc]
    exact ⟨rfl, by linarith [abs_le.1 h]⟩

/-- **The sign of the pairing with a self-dual form when `b⁺ ≤ 1`.** Let the intersection form `Q`
in even degree `k` have positive index at most one. Let `φ` and `θ` be closed forms of nonnegative
square, and let `γ` be a closed self-dual form with `Q([γ], [θ]) > 0`. If
`4 ∫_M |η|² vol * ∫_M |θ⁺|² vol < Q([φ], [θ])²`, then `∫_M ⟨φ - η, γ⟩ vol` has the sign of
`Q([φ], [θ])`. -/
theorem sign_integralTopForm_inner_sub_eq_of_four_mul_lt (hk : Even k)
    (hsig : sigPos (LinearMap.BilinMap.toQuadraticMap (intersectionForm o)) ≤ 1)
    (hφ : 0 ≤ intersectionForm o (mk I k φ) (mk I k φ))
    (hθ : 0 ≤ intersectionForm o (mk I k θ) (mk I k θ))
    (hγ : γ.val ∈ SmoothForm.selfDualForms o)
    (hγθ : 0 < intersectionForm o (mk I k γ) (mk I k θ))
    (hη : 4 * (integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k (η.val x)
          (η.val x) • riemannianVolumeForm o x) *
        integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k
          ((SmoothForm.selfDualPart o θ.val).val x) ((SmoothForm.selfDualPart o θ.val).val x) •
            riemannianVolumeForm o x)) <
      intersectionForm o (mk I k φ) (mk I k θ) ^ 2) :
    SignType.sign (integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k
        ((φ.val - η).val x) (γ.val.val x) • riemannianVolumeForm o x)) =
      SignType.sign (intersectionForm o (mk I k φ) (mk I k θ)) := by
  have hc (α : SmoothForm I M ℝ k) : α ∈ compactlySupportedForms I M k := by
    simp [compactlySupportedForms_eq_top]
  have hN := SmoothForm.integralTopForm_inner_self_smul_riemannianVolumeForm_nonneg o (hc η)
  have hT := SmoothForm.integralTopForm_inner_self_smul_riemannianVolumeForm_nonneg o
    (hc (SmoothForm.selfDualPart o θ.val))
  have hφθ : intersectionForm o (mk I k φ) (mk I k θ) ≠ 0 := fun h ↦ by
    rw [h] at hη
    nlinarith [mul_nonneg hN hT]
  obtain ⟨hsign, hle⟩ := sign_eq_and_le hk hsig hφ hθ hφθ hγ hγθ
  rw [← hsign]
  refine sign_integralTopForm_inner_sub_eq_sign_intersectionForm hγ ?_
  have hpos := intersectionForm_self_pos hγ hγθ.ne'
  have hCS := sq_intersectionForm_mk_le_of_mem_selfDualForms (θ := θ) hγ
  rw [(isSymm_intersectionForm o hk).eq (mk I k θ)] at hCS
  -- With `N = ∫ |η|²`, `T = ∫ |θ⁺|²`, `G = Q(γ, γ)`, `a = Q(φ, γ)`, `b = Q(γ, θ)`, `c = Q(φ, θ)`:
  -- `4 N T G² < c² G² ≤ 4 a² b² ≤ 4 a² T G`, and `T G` is positive because `b` is.
  have hsq := pow_le_pow_left₀ (mul_nonneg hpos.le (abs_nonneg _)) hle 2
  simp only [mul_pow, sq_abs] at hsq
  have hTG := (pow_pos hγθ 2).trans_le hCS
  refine lt_of_mul_lt_mul_right ?_ hTG.le
  nlinarith [mul_lt_mul_of_pos_left hη (pow_pos hpos 2),
    mul_le_mul_of_nonneg_left hCS (sq_nonneg (intersectionForm o (mk I k φ) (mk I k γ)))]

/-- **A metric-independent bound for classes of positive square.** Let the intersection form `Q` in
even degree `k` have positive index at most one. Let `φ` and `θ` be closed forms, `θ` of nonnegative
square, and let `γ` be a closed self-dual form with `Q([γ], [θ]) > 0`. If
`∫_M |η|² vol < Q([φ], [φ])`, then `∫_M ⟨φ - η, γ⟩ vol` has the sign of `Q([φ], [θ])`. -/
theorem sign_integralTopForm_inner_sub_eq_of_lt (hk : Even k)
    (hsig : sigPos (LinearMap.BilinMap.toQuadraticMap (intersectionForm o)) ≤ 1)
    (hθ : 0 ≤ intersectionForm o (mk I k θ) (mk I k θ))
    (hγ : γ.val ∈ SmoothForm.selfDualForms o)
    (hγθ : 0 < intersectionForm o (mk I k γ) (mk I k θ))
    (hη : integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k (η.val x)
        (η.val x) • riemannianVolumeForm o x) < intersectionForm o (mk I k φ) (mk I k φ)) :
    SignType.sign (integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k
        ((φ.val - η).val x) (γ.val.val x) • riemannianVolumeForm o x)) =
      SignType.sign (intersectionForm o (mk I k φ) (mk I k θ)) := by
  have hsymm := isSymm_intersectionForm o hk
  have hφ : 0 < intersectionForm o (mk I k φ) (mk I k φ) :=
    (SmoothForm.integralTopForm_inner_self_smul_riemannianVolumeForm_nonneg o
      (by simp [compactlySupportedForms_eq_top])).trans_lt hη
  have hneg {h d : deRhamCohomology I M k} (hh : 0 < intersectionForm o h h)
      (hd : intersectionForm o d h = 0) : intersectionForm o d d ≤ 0 :=
    LinearMap.BilinForm.apply_self_nonpos_of_sigPos_le_one hsymm hsig hh hd
  -- A class orthogonal to `[φ]` with nonnegative square is in the radical, and `[θ]` is not.
  have hφθ : intersectionForm o (mk I k φ) (mk I k θ) ≠ 0 := fun h ↦ by
    rw [← hsymm.eq] at h
    refine hγθ.ne' ((hsymm.eq _ _).symm.trans ?_)
    exact LinearMap.BilinForm.apply_eq_zero_of_apply_self_eq_zero hsymm hφ.ne'
      (fun _ ↦ hneg hφ) h ((hneg hφ h).antisymm hθ) _
  rw [← (sign_eq_and_le hk hsig hφ.le hθ hφθ hγ hγθ).1]
  refine sign_integralTopForm_inner_sub_eq_sign_intersectionForm hγ ?_
  have hpos := intersectionForm_self_pos hγ hγθ.ne'
  exact (mul_lt_mul_of_pos_right hη hpos).trans_le
    (LinearMap.BilinForm.apply_mul_apply_le_sq hsymm hφ.le (fun _ ↦ hneg hφ) _)

end TauCeti.deRhamCohomology
