/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.SpecialLinearGroup.GramSchmidt
public import TauCeti.Geometry.Manifold.Instances.OnePoint.SecondJet.Covariant
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The jet normalization of Möbius transformations

A Möbius transformation `g` sending `0` to a finite point `p` has, at `0`, a spherical derivative
`ρ = |v| / (1 + |p| ^ 2)` and a covariant second derivative `W` (`OnePoint.sphericalDeriv`,
`OnePoint.covariantSecondDeriv`), and it is a rotation exactly when `ρ = 1` and `W = 0`
(`OnePoint.mem_range_toPSL_iff_sphericalDeriv_eq_one_and_covariantSecondDeriv_eq_zero`). The
Gram–Schmidt deformation of `PSL(2, ℂ)` onto `PSU(2)`
(`Matrix.ProjectiveSpecialLinearGroup.jetNormalizationHomotopy`, constructed in
`TauCeti.Analysis.Matrix.SpecialLinearGroup.GramSchmidt`) keeps `p`, normalizes the derivative and
contracts the covariant second derivative linearly:

`(p, v, W) ↦ (p, ρ ^ (-t) v, (1 - t) W)`, `t ∈ [0, 1]`.

At time `t` the spherical derivative is `ρ ^ (1 - t)`, so at `t = 1` the transformation has
spherical derivative `1` and covariant second derivative `0`: it is a rotation. A rotation has
`ρ = 1` and `W = 0` and stays fixed throughout.

**The computation in matrices.** For `A = !![a, b; c, d] ∈ SL(2, ℂ)` with `d ≠ 0` put
`N = |b| ^ 2 + |d| ^ 2`. The class of `A` sends `0` to `b / d` with derivative `1 / d ^ 2`,
spherical derivative `1 / N` and covariant second derivative
`-2 (a conj b + c conj d) / (d ^ 2 N)`, by `OnePoint.sphericalDeriv_pslSecondJetHomeomorph_mk` and
`OnePoint.covariantSecondDeriv_pslSecondJetHomeomorph_mk`. At time `t` the deformation multiplies
the second column `(b, d)` by `λ = N ^ (-t / 2)`, so it keeps `b / d` and multiplies the derivative
by `λ ^ (-2) = N ^ t = ρ ^ (-t)`; it turns `N` into `N ^ (1 - t)` and multiplies
`a conj b + c conj d` by `(1 - t) N ^ (-2 t)`, which makes the covariant second derivative exactly
`(1 - t) W`. In summary:

* the image of `0` is unchanged
  (`Matrix.ProjectiveSpecialLinearGroup.jetNormalizationHomotopy_smul_zero`);
* the derivative at `0` is multiplied by `ρ ^ (-t)`
  (`OnePoint.coe_fst_snd_pslSecondJetHomeomorph_jetNormalizationHomotopy`), so the spherical
  derivative becomes `ρ ^ (1 - t)`
  (`OnePoint.sphericalDeriv_pslSecondJetHomeomorph_jetNormalizationHomotopy`);
* the covariant second derivative is multiplied by `1 - t`
  (`OnePoint.covariantSecondDeriv_pslSecondJetHomeomorph_jetNormalizationHomotopy`).

These statements are made in the affine chart at the target, where `g • 0` is finite. The
spherical derivative and the covariant second derivative transform as functions and as tangent
vectors under the change to the inverted chart (`OnePoint.sphericalDeriv_inv_neg_div`,
`OnePoint.covariantSecondDeriv_inv_neg_div`), and the scalings `ρ ^ (-t)` and `1 - t` commute with
that change, so the formulas take the same form in either chart.

## Main results

* `Matrix.ProjectiveSpecialLinearGroup.jetNormalizationHomotopy_smul_zero`: the deformation keeps
  the image of `0`.
* `OnePoint.coe_fst_snd_pslSecondJetHomeomorph_jetNormalizationHomotopy`,
  `OnePoint.sphericalDeriv_pslSecondJetHomeomorph_jetNormalizationHomotopy` and
  `OnePoint.covariantSecondDeriv_pslSecondJetHomeomorph_jetNormalizationHomotopy`: its action on
  the derivative, the spherical derivative and the covariant second derivative at `0`.

## References

* Dusa McDuff and Dietmar Salamon, *J-holomorphic Curves and Symplectic Topology*, second
  edition, American Mathematical Society Colloquium Publications 52, 2012, §9.4, for the
  deformation of the reparametrizations of a ruling sphere onto the rotations.
-/

public section

open ComplexConjugate Matrix Set unitInterval

open scoped MatrixGroups

namespace Matrix.ProjectiveSpecialLinearGroup

/-- **The jet normalization keeps the image of `0`.** -/
@[simp]
theorem jetNormalizationHomotopy_smul_zero (t : I) (g : PSL(2, ℂ)) :
    jetNormalizationHomotopy (t, g) • ((0 : ℂ) : OnePoint ℂ) = g • ((0 : ℂ) : OnePoint ℂ) := by
  induction g using QuotientGroup.induction_on with
  | H A =>
    have hl : ((√(‖A 0 1‖ ^ 2 + ‖A 1 1‖ ^ 2) ^ (-(t : ℝ)) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2
        (Real.rpow_pos_of_pos
          (Real.sqrt_pos.2 (SpecialLinearGroup.sq_norm_add_sq_norm_pos_fin_two A)) _).ne'
    rw [jetNormalizationHomotopy_mk]
    by_cases hd : A 1 1 = 0
    · rw [(mk_smul_zero_eq_infty_iff A).2 hd, mk_smul_zero_eq_infty_iff,
        SpecialLinearGroup.jetNormalizationHomotopy_apply_one_one, hd, mul_zero]
    · rw [(mk_smul_zero_eq_coe_iff (e := A 0 1 / A 1 1)).2 ⟨hd, (div_mul_cancel₀ _ hd).symm⟩,
        mk_smul_zero_eq_coe_iff, SpecialLinearGroup.jetNormalizationHomotopy_apply_zero_one,
        SpecialLinearGroup.jetNormalizationHomotopy_apply_one_one]
      exact ⟨mul_ne_zero hl hd, by field_simp⟩

end Matrix.ProjectiveSpecialLinearGroup

namespace OnePoint

/-! ### The jets of the deformation -/

open Matrix.ProjectiveSpecialLinearGroup

variable (t : I) (g : ↥{g : PSL(2, ℂ) | g • ((0 : ℂ) : OnePoint ℂ) ≠ ∞})

/-- The jet normalization of a Möbius transformation sending `0` to a finite point still sends `0`
to a finite point. -/
theorem jetNormalizationHomotopy_mem_setOf_smul_zero_ne_infty :
    jetNormalizationHomotopy (t, (g : PSL(2, ℂ))) ∈
      {g : PSL(2, ℂ) | g • ((0 : ℂ) : OnePoint ℂ) ≠ ∞} := by
  rw [Set.mem_ofPred_eq, jetNormalizationHomotopy_smul_zero]
  exact g.property

/-- The second-jet coordinates of the jet normalization at time `t` of the class of `A` are those
of the class of the jet normalization of `A`. -/
private theorem pslSecondJetHomeomorph_jetNormalizationHomotopy_mk (A : SL(2, ℂ))
    (h : jetNormalizationHomotopy (t, (A : PSL(2, ℂ))) ∈
      {g : PSL(2, ℂ) | g • ((0 : ℂ) : OnePoint ℂ) ≠ ∞})
    (h' : ((Matrix.SpecialLinearGroup.jetNormalizationHomotopy (t, A) : SL(2, ℂ)) : PSL(2, ℂ)) •
      ((0 : ℂ) : OnePoint ℂ) ≠ ∞) :
    pslSecondJetHomeomorph ⟨_, h⟩ =
      pslSecondJetHomeomorph
        ⟨((Matrix.SpecialLinearGroup.jetNormalizationHomotopy (t, A) : SL(2, ℂ)) : PSL(2, ℂ)),
          h'⟩ :=
  congrArg _ (Subtype.ext (jetNormalizationHomotopy_mk t A))

/-- The square `λ ^ 2` of the factor `λ = √N ^ (-t)` by which the jet normalization multiplies the
second column is `N ^ (-t)`. -/
private theorem sq_sqrt_rpow_neg {N : ℝ} (hN : 0 ≤ N) :
    (√N ^ (-(t : ℝ))) ^ 2 = N ^ (-(t : ℝ)) := by
  rw [Real.rpow_pow_comm (Real.sqrt_nonneg N), Real.sq_sqrt hN]

/-- **The jet normalization keeps the point of the second jet.** -/
theorem fst_pslSecondJetHomeomorph_jetNormalizationHomotopy :
    (pslSecondJetHomeomorph ⟨_, jetNormalizationHomotopy_mem_setOf_smul_zero_ne_infty t g⟩).1 =
      (pslSecondJetHomeomorph g).1 := by
  apply coe_injective
  rw [coe_fst_pslSecondJetHomeomorph, coe_fst_pslSecondJetHomeomorph,
    jetNormalizationHomotopy_smul_zero]

/-- **The jet normalization multiplies the derivative at `0` by `ρ ^ (-t)`**, where `ρ` is the
spherical derivative at `0`. -/
theorem coe_fst_snd_pslSecondJetHomeomorph_jetNormalizationHomotopy :
    ((pslSecondJetHomeomorph
        ⟨_, jetNormalizationHomotopy_mem_setOf_smul_zero_ne_infty t g⟩).2.1 : ℂ) =
      ((sphericalDeriv (pslSecondJetHomeomorph g).1 (pslSecondJetHomeomorph g).2.1 ^
        (-(t : ℝ)) : ℝ) : ℂ) * (pslSecondJetHomeomorph g).2.1 := by
  obtain ⟨g, hg⟩ := g
  induction g using QuotientGroup.induction_on with
  | H A =>
    have h' : ((Matrix.SpecialLinearGroup.jetNormalizationHomotopy (t, A) : SL(2, ℂ)) :
        PSL(2, ℂ)) • ((0 : ℂ) : OnePoint ℂ) ≠ ∞ :=
      by simpa only [Set.mem_ofPred_eq, jetNormalizationHomotopy_mk] using
        jetNormalizationHomotopy_mem_setOf_smul_zero_ne_infty t ⟨_, hg⟩
    rw [pslSecondJetHomeomorph_jetNormalizationHomotopy_mk t A _ h',
      sphericalDeriv_pslSecondJetHomeomorph_mk hg, pslSecondJetHomeomorph_mk _ h',
      pslSecondJetHomeomorph_mk _ hg]
    simp only [Units.val_mk0]
    rw [Matrix.SpecialLinearGroup.jetNormalizationHomotopy_apply_one_one, mul_pow,
      ← Complex.ofReal_pow,
      sq_sqrt_rpow_neg t (Matrix.SpecialLinearGroup.sq_norm_add_sq_norm_pos_fin_two A).le,
      Real.inv_rpow (Matrix.SpecialLinearGroup.sq_norm_add_sq_norm_pos_fin_two A).le,
      Complex.ofReal_inv, mul_inv]

/-- **The jet normalization at time `t` has spherical derivative `ρ ^ (1 - t)`**, where `ρ` is the
spherical derivative at `0` of the original transformation. -/
theorem sphericalDeriv_pslSecondJetHomeomorph_jetNormalizationHomotopy :
    sphericalDeriv
        (pslSecondJetHomeomorph ⟨_, jetNormalizationHomotopy_mem_setOf_smul_zero_ne_infty t g⟩).1
        (pslSecondJetHomeomorph
          ⟨_, jetNormalizationHomotopy_mem_setOf_smul_zero_ne_infty t g⟩).2.1 =
      sphericalDeriv (pslSecondJetHomeomorph g).1 (pslSecondJetHomeomorph g).2.1 ^
        (1 - (t : ℝ)) := by
  have hρ := sphericalDeriv_pos (p := (pslSecondJetHomeomorph g).1)
    (pslSecondJetHomeomorph g).2.1.ne_zero
  rw [fst_pslSecondJetHomeomorph_jetNormalizationHomotopy,
    coe_fst_snd_pslSecondJetHomeomorph_jetNormalizationHomotopy, sphericalDeriv_mul,
    Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hρ.le _), sub_eq_neg_add,
    Real.rpow_add_one hρ.ne']

/-- **The jet normalization at time `t` multiplies the covariant second derivative at `0` by
`1 - t`.** -/
theorem covariantSecondDeriv_pslSecondJetHomeomorph_jetNormalizationHomotopy :
    covariantSecondDeriv
        (pslSecondJetHomeomorph ⟨_, jetNormalizationHomotopy_mem_setOf_smul_zero_ne_infty t g⟩).1
        (pslSecondJetHomeomorph
          ⟨_, jetNormalizationHomotopy_mem_setOf_smul_zero_ne_infty t g⟩).2.1
        (pslSecondJetHomeomorph
          ⟨_, jetNormalizationHomotopy_mem_setOf_smul_zero_ne_infty t g⟩).2.2 =
      (1 - t : ℝ) * covariantSecondDeriv (pslSecondJetHomeomorph g).1
        (pslSecondJetHomeomorph g).2.1 (pslSecondJetHomeomorph g).2.2 := by
  obtain ⟨g, hg⟩ := g
  induction g using QuotientGroup.induction_on with
  | H A =>
    have hN := Matrix.SpecialLinearGroup.sq_norm_add_sq_norm_pos_fin_two A
    have hx : 0 < (‖A 0 1‖ ^ 2 + ‖A 1 1‖ ^ 2) ^ (-(t : ℝ)) := Real.rpow_pos_of_pos hN _
    have hd : A 1 1 ≠ 0 := mt (mk_smul_zero_eq_infty_iff A).2 hg
    have h' : ((Matrix.SpecialLinearGroup.jetNormalizationHomotopy (t, A) : SL(2, ℂ)) :
        PSL(2, ℂ)) • ((0 : ℂ) : OnePoint ℂ) ≠ ∞ :=
      by simpa only [Set.mem_ofPred_eq, jetNormalizationHomotopy_mk] using
        jetNormalizationHomotopy_mem_setOf_smul_zero_ne_infty t ⟨_, hg⟩
    rw [pslSecondJetHomeomorph_jetNormalizationHomotopy_mk t A _ h',
      covariantSecondDeriv_pslSecondJetHomeomorph_mk h',
      covariantSecondDeriv_pslSecondJetHomeomorph_mk hg,
      Matrix.SpecialLinearGroup.mul_conj_add_mul_conj_jetNormalizationHomotopy,
      Matrix.SpecialLinearGroup.sq_norm_add_sq_norm_jetNormalizationHomotopy,
      Matrix.SpecialLinearGroup.jetNormalizationHomotopy_apply_one_one, mul_pow,
      ← Complex.ofReal_pow, sq_sqrt_rpow_neg t hN.le, show -(2 * (t : ℝ)) = -(t : ℝ) * (2 : ℕ) by
        push_cast; ring, Real.rpow_mul hN.le, Real.rpow_natCast, sub_eq_add_neg,
      Real.rpow_add hN, Real.rpow_one]
    have hx' : (((‖A 0 1‖ ^ 2 + ‖A 1 1‖ ^ 2) ^ (-(t : ℝ)) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 hx.ne'
    have hN' : ((‖A 0 1‖ ^ 2 + ‖A 1 1‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hN.ne'
    push_cast at hx' hN' ⊢
    field_simp

end OnePoint
