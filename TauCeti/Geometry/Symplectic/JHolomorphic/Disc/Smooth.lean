/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Holder.Normed
public import TauCeti.Geometry.Symplectic.JHolomorphic.Disc.Existence
import all TauCeti.Geometry.Symplectic.JHolomorphic.Disc.Existence

/-!
# Smooth dependence of pseudoholomorphic discs on a Banach parameter and the first jet

The Beltrami discs `u_{Q, ξ}` of `TauCeti.Geometry.Symplectic.JHolomorphic.Disc.Existence`
(`TauCeti.beltramiDisc`) solve `\bar∂u = Q(u) ∂u` near `0` with `u(0) = 0` and `∂ₛu(0) = ξ`, for
coefficients `Q : F → (F →L[ℝ] F)` that are small in `C¹` on the ball of radius `4`. For a family
`Q p` depending `C^(n+2)` on a parameter `p` in a finite-dimensional space, the discs and their
derivatives on the closed unit disc are `C^n` in `(p, ξ)` as `1/2`-Hölder fields
(`TauCeti.exists_pos_exists_conjWirtingerDeriv_eq_and_apply_smul_eq_and_norm_sub_le`); the
finite dimension is used there to cut the family off to a compactly supported one. This file
shows the same for a parameter `p` in any Banach space, when `(p, x) ↦ Q p x` is itself Lipschitz
and of class `C^(n+2)` with bounded derivatives of orders `2, …, n + 2`
(`TauCeti.exists_pos_forall_contDiffAt_beltramiDisc`). Through the rescaling of
`TauCeti.Geometry.Symplectic.JHolomorphic.Disc.Rescaling`, this is meant to give the smooth
dependence of the normal discs of an almost complex structure on the base point and the first jet,
which the disc foliations of the large-parameter analysis of the Seiberg–Witten equations need.

The disc is `u(w) = w ξ + T h(w) - T h(0) - w ∂ₛ(T h)(0)`, with `T` the Cauchy transform, and its
source `h` is the unique fixed point, in a ball of `1/2`-Hölder sources supported in the unit
disc, of the map `h ↦ χ · Q(u) ∂u`, which contracts with constant `1/2`. Evaluating
`(p, x) ↦ Q p x` along the field `z ↦ (p, u z)` is postcomposition, which is `C^n` on bounded
Hölder functions (`TauCeti.HolderSpace.contDiff_compLeft`), and `u` and `Du` are bounded linear in
`(ξ, h)`, so the fixed-point map is `C^n` jointly in the parameter, the first jet and the source,
and the implicit function theorem continues the source smoothly, as in the finite-dimensional case
but without the cutoff.

## Main results

* `TauCeti.exists_pos_forall_contDiffAt_beltramiDisc`: for `n ≠ 0` and a Lipschitz `C^(n+2)`
  family of small coefficients `Q p` with bounded derivatives, over a Banach space of parameters,
  the Beltrami discs `u_{Q p, ξ}` and their derivatives on the unit disc are `C^n` in `(p, ξ)` as
  `1/2`-Hölder fields, for `‖ξ‖ < 1`.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  AMS Colloquium Publications 52, 2012, Appendix E.
* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918.
-/

public noncomputable section

open Complex Metric Set Function Filter
open scoped NNReal Topology

namespace TauCeti

universe u

variable {F : Type u} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]

/-- **The Beltrami discs depend smoothly on a Banach parameter of the coefficient and on the first
jet.** There is `η > 0`, depending only on `F`, with the following property. Let
`Q p : F → (F →L[ℝ] F)` be a family of coefficients depending on a parameter `p` in a Banach
space, such that `(p, x) ↦ Q p x` is Lipschitz and of class `C^(n+2)`, `n ≠ 0`, with bounded
derivatives of orders `2, …, n + 2`. Let `‖ξ₀‖ < 1`, and suppose that for `p` near `p₀` the
coefficient `Q p` vanishes at `0` and, on the closed ball of radius `4`, has derivative bounded by
`η` and `η`-Lipschitz. Then on the closed unit disc the Beltrami discs `u_{Q p, ξ}`
(`TauCeti.beltramiDisc`) and their derivatives `Du_{Q p, ξ}` are, as `1/2`-Hölder fields, a `C^n`
function of `(p, ξ)` at `(p₀, ξ₀)`. -/
theorem exists_pos_forall_contDiffAt_beltramiDisc :
    ∃ η > 0, ∀ {P : Type u} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
      (Q : P → F → F →L[ℝ] F) {K : ℝ≥0} {n : ℕ}, n ≠ 0 → LipschitzWith K (uncurry Q) →
      ContDiff ℝ (n + 2 : ℕ) (uncurry Q) →
      (∀ i, 2 ≤ i → i ≤ n + 2 → ∃ C, ∀ y, ‖iteratedFDeriv ℝ i (uncurry Q) y‖ ≤ C) →
      ∀ (p₀ : P) (ξ₀ : F), ‖ξ₀‖ < 1 →
      (∀ᶠ p in 𝓝 p₀, Q p 0 = 0 ∧ (∀ x ∈ closedBall (0 : F) 4, ‖fderiv ℝ (Q p) x‖ ≤ η) ∧
        ∀ x ∈ closedBall (0 : F) 4, ∀ y ∈ closedBall (0 : F) 4,
          ‖fderiv ℝ (Q p) x - fderiv ℝ (Q p) y‖ ≤ η * ‖x - y‖) →
      ∃ U : P × F → HolderSpace (2⁻¹ : ℝ≥0) (closedBall (0 : ℂ) 1) F ×
          HolderSpace (2⁻¹ : ℝ≥0) (closedBall (0 : ℂ) 1) (ℂ →L[ℝ] F),
        ContDiffAt ℝ n U (p₀, ξ₀) ∧ ∀ (q : P × F) (z : closedBall (0 : ℂ) 1),
          (U q).1 z = beltramiDisc (Q q.1) q.2 z ∧
            (U q).2 z = fderiv ℝ (beltramiDisc (Q q.1) q.2) z := by
  refine ⟨smallness F, smallness_pos, fun Q K n hn hQ hQn hbdd p₀ ξ₀ hξ₀ hsmall ↦ ?_⟩
  -- Each `Q p` is differentiable, as the slice `x ↦ uncurry Q (p, x)` of the `C^(n+2)` family.
  have hd : ∀ p x, DifferentiableAt ℝ (Q p) x := fun p x ↦ by
    have hslice : Q p = uncurry Q ∘ fun x ↦ (p, x) := rfl
    rw [hslice]
    exact ((hQn.differentiable (by simp)).comp
      ((differentiable_const p).prodMk differentiable_id)) x
  -- The family `uncurry Q` itself is the global coefficient of the fixed-point map.
  obtain ⟨U, hU, hUeq⟩ := exists_contDiffAt_discMap_discSource
    (contDiffAt_discSource_of_eq (Q := Q) norm_wirtingerAtOne_le hn hξ₀ hQ hQn hbdd one_pos
      (fun _ _ _ _ ↦ rfl) (hsmall.mono fun p hp ↦ ⟨hp.1, fun x _ ↦ hd p x, hp.2.1, hp.2.2⟩))
  exact ⟨U, hU, fun q z ↦ by simpa only [beltramiDisc] using hUeq q z⟩

end TauCeti
