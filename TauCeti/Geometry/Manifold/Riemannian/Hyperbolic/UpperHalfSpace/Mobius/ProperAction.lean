/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Matrix
public import Mathlib.Topology.Algebra.ProperAction.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.UpperHalfSpace.Mobius.Distance

/-!
# The proper action of `PSL(2, ℂ)` on hyperbolic three-space

The Möbius action of `SL(2, ℂ)` on hyperbolic three-space `ℍ³ = UpperHalfSpace ℂ` is jointly
continuous, and it is proper: the orbit map `A ↦ A • j` at `j = (0, 1)` is a proper map. The
reason is the distance formula

`cosh (dist (A • j) j) = (|a|² + |b|² + |c|² + |d|²) / 2`

for `A = (a b; c d)` (`TauCeti.UpperHalfSpace.cosh_dist_smul_j`), so the matrices carrying `j`
into a bounded set have bounded entries. Both properties descend to `PSL(2, ℂ)` along the open
quotient map `SL(2, ℂ) → PSL(2, ℂ)`.

Properness of the action is what makes discrete subgroups of `PSL(2, ℂ)`, the Kleinian groups,
act properly discontinuously on `ℍ³`; it is the three-dimensional counterpart of Mathlib's
`UpperHalfPlane.instProperSMul` for `SL(2, ℝ)` acting on the upper half-plane.

## Main results

* `ContinuousSMul SL(2, ℂ) (UpperHalfSpace ℂ)` and `ContinuousSMul PSL(2, ℂ) (UpperHalfSpace ℂ)`:
  the Möbius action is jointly continuous.
* `TauCeti.UpperHalfSpace.cosh_dist_smul_j`: the displacement of `j` by `A` in terms of the
  entries of `A`.
* `TauCeti.UpperHalfSpace.isProperMap_smul_j`, `TauCeti.UpperHalfSpace.isProperMap_psl_smul_j`:
  the orbit maps at `j` are proper.
* `ProperSMul SL(2, ℂ) (UpperHalfSpace ℂ)` and `ProperSMul PSL(2, ℂ) (UpperHalfSpace ℂ)`: the
  Möbius action is proper.

## References

* J. Elstrodt, F. Grunewald, J. Mennicke, *Groups Acting on Hyperbolic Space*, Springer (1998),
  Chapter 1, Proposition 1.6 (the distance formula `2 cosh d(j, A j) = ‖A‖²`) and §2.1 (discrete
  subgroups of `PSL(2, ℂ)` act properly discontinuously on `ℍ³`).
-/

public section

noncomputable section

open Matrix ComplexConjugate Real
open scoped MatrixGroups

namespace TauCeti.UpperHalfSpace

/-- The Möbius action of `SL(2, ℂ)` on `ℍ³` is jointly continuous: the coordinates of `A • p`
are rational functions of the entries of `A` and the coordinates of `p`, with nonvanishing
denominator `denom A p`. -/
instance : ContinuousSMul SL(2, ℂ) (UpperHalfSpace ℂ) where
  continuous_smul := by
    rw [isOpenEmbedding_coe.isInducing.continuous_iff]
    have hfun : (coe ∘ fun q : SL(2, ℂ) × UpperHalfSpace ℂ ↦ q.1 • q.2) = fun q ↦ WithLp.toLp 2
        (((q.1 0 0 * (q.2 : WithLp 2 (ℂ × ℝ)).fst + q.1 0 1) *
          conj (q.1 1 0 * (q.2 : WithLp 2 (ℂ × ℝ)).fst + q.1 1 1) +
          q.1 0 0 * conj (q.1 1 0) * ((height q.2 ^ 2 : ℝ) : ℂ)) / (denom q.1 q.2 : ℂ),
        height q.2 / denom q.1 q.2) :=
      funext fun q ↦ (WithLp.ext_iff 2).2 <| Prod.ext (fst_smul q.1 q.2)
        ((snd_coe _).trans (height_smul q.1 q.2))
    have hc : Continuous fun q : SL(2, ℂ) × UpperHalfSpace ℂ ↦ (q.2 : WithLp 2 (ℂ × ℝ)) :=
      isOpenEmbedding_coe.continuous.comp continuous_snd
    have hw : Continuous fun q : SL(2, ℂ) × UpperHalfSpace ℂ ↦ (q.2 : WithLp 2 (ℂ × ℝ)).fst :=
      (WithLp.continuous_fst 2 ℂ ℝ).comp hc
    have ht : Continuous fun q : SL(2, ℂ) × UpperHalfSpace ℂ ↦ height q.2 :=
      ((WithLp.continuous_snd 2 ℂ ℝ).comp hc).congr fun q ↦ snd_coe q.2
    have he (i k : Fin 2) : Continuous fun q : SL(2, ℂ) × UpperHalfSpace ℂ ↦ q.1 i k :=
      (continuous_apply k).comp (SpecialLinearGroup.continuous_apply _ continuous_fst i)
    have hJ : Continuous fun q : SL(2, ℂ) × UpperHalfSpace ℂ ↦ denom q.1 q.2 := by
      simp only [denom_def]
      exact (Complex.continuous_normSq.comp (((he 1 0).mul hw).add (he 1 1))).add
        ((Complex.continuous_normSq.comp (he 1 0)).mul (ht.pow 2))
    rw [hfun]
    refine (WithLp.prod_continuous_toLp 2 ℂ ℝ).comp (Continuous.prodMk ?_ ?_)
    · exact ((((he 0 0).mul hw).add (he 0 1)).mul
        (Complex.continuous_conj.comp (((he 1 0).mul hw).add (he 1 1))) |>.add
        (((he 0 0).mul (Complex.continuous_conj.comp (he 1 0))).mul
          (Complex.continuous_ofReal.comp (ht.pow 2)))).div
        (Complex.continuous_ofReal.comp hJ) fun q ↦ by exact_mod_cast denom_ne_zero q.1 q.2
    · exact ht.div hJ fun q ↦ denom_ne_zero q.1 q.2

/-- The Möbius action of `PSL(2, ℂ)` on `ℍ³` is jointly continuous, since that of `SL(2, ℂ)` is
and `SL(2, ℂ) → PSL(2, ℂ)` is an open quotient map. -/
instance : ContinuousSMul PSL(2, ℂ) (UpperHalfSpace ℂ) where
  continuous_smul := by
    rw [← (QuotientGroup.isOpenQuotientMap_mk.prodMap IsOpenQuotientMap.id).continuous_comp_iff]
    exact continuous_smul (M := SL(2, ℂ)) (X := UpperHalfSpace ℂ)

/-- **The displacement of `j`.** For `A = (a b; c d)` in `SL(2, ℂ)`,
`cosh (dist (A • j) j) = (|a|² + |b|² + |c|² + |d|²) / 2`. This is the analogue of
`Matrix.SpecialLinearGroup.cosh_dist_smul_I` for the upper half-plane. -/
theorem cosh_dist_smul_j (A : SL(2, ℂ)) :
    cosh (dist (A • j) j) = (‖A 0 0‖ ^ 2 + ‖A 0 1‖ ^ 2 + ‖A 1 0‖ ^ 2 + ‖A 1 1‖ ^ 2) / 2 := by
  -- Lagrange's identity
  -- `|b conj d + a conj c|² + |a d - b c|² = (|a|² + |b|²)(|c|² + |d|²)`, with `a d - b c = 1`
  have hL : Complex.normSq (A 0 1 * conj (A 1 1) + A 0 0 * conj (A 1 0)) + 1 =
      (Complex.normSq (A 0 0) + Complex.normSq (A 0 1)) *
        (Complex.normSq (A 1 1) + Complex.normSq (A 1 0)) := by
    have hdet := A.det_coe
    rw [det_fin_two] at hdet
    generalize A 0 0 = a, A 0 1 = b, A 1 0 = c, A 1 1 = d at hdet ⊢
    rw [← Complex.normSq_one, ← hdet]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.mul_re, Complex.add_im,
      Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im]
    ring
  have hJ : denom A j = Complex.normSq (A 1 1) + Complex.normSq (A 1 0) := by
    simp [denom_def]
  have hJpos := denom_pos A j
  rw [hJ] at hJpos
  rw [cosh_dist, WithLp.prod_dist_eq_of_L2, sq_sqrt (by positivity), height_smul, height_j, hJ,
    fst_smul, fst_j, snd_coe, snd_coe, height_smul, height_j, hJ]
  simp only [Complex.sq_norm, Complex.dist_eq, Real.dist_eq, mul_zero, zero_add, one_pow,
    Complex.ofReal_one, mul_one, sub_zero, sq_abs, Complex.normSq_div, Complex.normSq_ofReal]
  rw [eq_sub_of_add_eq hL]
  field_simp
  ring

/-- **The orbit map at `j` is proper.** If `A • j` lies in a compact set `K ⊆ ℍ³`, then
`cosh (dist (A • j) j)` is bounded, so by `cosh_dist_smul_j` the entries of `A` are bounded. -/
theorem isProperMap_smul_j : IsProperMap fun A : SL(2, ℂ) ↦ A • j := by
  refine isProperMap_iff_isCompact_preimage.mpr ⟨by fun_prop, fun K hK ↦ ?_⟩
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall j
  have hbox : IsCompact ((↑) ⁻¹' Set.pi Set.univ fun _ : Fin 2 ↦
      Set.pi Set.univ fun _ : Fin 2 ↦ Metric.closedBall (0 : ℂ) √(2 * cosh R) : Set SL(2, ℂ)) :=
    SpecialLinearGroup.isClosedEmbedding_val.isCompact_preimage
      (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_closedBall _ _)
  refine hbox.of_isClosed_subset (hK.isClosed.preimage (by fun_prop)) fun A hA i _ k _ ↦ ?_
  have hcosh : cosh (dist (A • j) j) ≤ cosh R := by
    rw [cosh_le_cosh, abs_of_nonneg dist_nonneg]
    exact (hR hA).trans (le_abs_self R)
  rw [cosh_dist_smul_j] at hcosh
  rw [Metric.mem_closedBall, dist_zero_right]
  refine le_sqrt_of_sq_le ?_
  fin_cases i <;> fin_cases k <;> simp <;> nlinarith [sq_nonneg ‖A 0 0‖, sq_nonneg ‖A 0 1‖,
    sq_nonneg ‖A 1 0‖, sq_nonneg ‖A 1 1‖]

/-- The Möbius action of `SL(2, ℂ)` on `ℍ³` is proper. -/
instance : ProperSMul SL(2, ℂ) (UpperHalfSpace ℂ) :=
  MulAction.properSMul_of_proper_orbitMap isProperMap_smul_j

/-- The orbit map `g ↦ g • j` of `PSL(2, ℂ)` is proper, since its composite with the quotient
map `SL(2, ℂ) → PSL(2, ℂ)` is the proper orbit map of `SL(2, ℂ)`. -/
theorem isProperMap_psl_smul_j : IsProperMap fun g : PSL(2, ℂ) ↦ g • j :=
  isProperMap_of_comp_of_surj QuotientGroup.continuous_mk (by fun_prop) isProperMap_smul_j
    QuotientGroup.mk_surjective

/-- The Möbius action of `PSL(2, ℂ)` on `ℍ³` is proper. -/
instance : ProperSMul PSL(2, ℂ) (UpperHalfSpace ℂ) :=
  MulAction.properSMul_of_proper_orbitMap isProperMap_psl_smul_j

end TauCeti.UpperHalfSpace
