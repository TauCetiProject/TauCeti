/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.UnitaryGroup.FinTwo
public import TauCeti.Geometry.Manifold.Instances.OnePoint.SecondJet.Trivialization
public import TauCeti.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup.SpecialUnitary
public import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.LinearCombination

/-!
# The covariant second jet of a Möbius transformation

A Möbius transformation `g` of the Riemann sphere is determined by its second jet at `0`: the
point `p = g • 0` and the first and second derivatives `v` and `w` of `g` at `0`, read in the
affine charts at `0` and at `p` (`OnePoint.pslSecondJetHomeomorph`). The first derivative is a
tangent vector at `p`, but the second derivative is not: under the change of chart `z ↦ 1 / z` at
the target it picks up a term in `v ^ 2`. This file measures both against the round metric
`|dz| / (1 + |z| ^ 2)` of the Riemann sphere, whose Hermitian connection has Christoffel symbol
`Γ(p) = ∂_p log (1 + |p| ^ 2) ^ (-2) = -2 conj p / (1 + |p| ^ 2)` in the affine chart.

* **The spherical derivative** `|v| / (1 + |p| ^ 2)` (`OnePoint.sphericalDeriv`) is the ratio of
  the round length of the tangent vector `v` at `p` to that of the tangent vector `1` at `0`: the
  value at `0` of the spherical derivative `|f'| / (1 + |f| ^ 2)` of complex function theory.
* **The covariant second derivative** `w + Γ(p) v ^ 2 = w - 2 conj p v ^ 2 / (1 + |p| ^ 2)`
  (`OnePoint.covariantSecondDeriv`) is the derivative at `0` of `g_* ∂_z` along `g` for this
  connection.

Neither depends on a choice beyond the chart at the target, and both transform correctly under
its change: where `p` is finite and nonzero, the second-jet coordinates read in the inverted chart
at `∞` are `(1 / p, -v / p ^ 2, 2 v ^ 2 / p ^ 3 - w / p ^ 2)`
(`OnePoint.val_pglSecondJetTrivialization_infty_apply_snd_fst`,
`OnePoint.pglSecondJetTrivialization_infty_apply_snd_snd`), and in these coordinates the spherical
derivative is unchanged (`OnePoint.sphericalDeriv_inv_neg_div`) while the covariant second
derivative is multiplied by the derivative `-1 / p ^ 2` of the change of chart, as the first
derivative `v` is (`OnePoint.covariantSecondDeriv_inv_neg_div`). So the spherical derivative is a
function on the bundle of second jets over the sphere, independent of the chart at the target
(`OnePoint.sphericalDeriv_pglSecondJetTrivialization_infty`), and the covariant second derivative
is a tangent vector at `p`: a section of the pullback of the tangent bundle, unlike the second
derivative `w` (`OnePoint.covariantSecondDeriv_pglSecondJetTrivialization_infty`).

For the class of `!![a, b; c, d] ∈ SL(2, ℂ)` with `d ≠ 0`, the spherical derivative is
`1 / (|b| ^ 2 + |d| ^ 2)` (`OnePoint.sphericalDeriv_pslSecondJetHomeomorph_mk`) and the covariant
second derivative is `-2 (a conj b + c conj d) / (d ^ 2 (|b| ^ 2 + |d| ^ 2))`
(`OnePoint.covariantSecondDeriv_pslSecondJetHomeomorph_mk`): the first records the length of the
second column `(b, d)`, which spans the line `g • 0`, and the second the inner product of the two
columns. Hence the rotations are the Möbius transformations with spherical derivative `1` and
covariant second derivative `0`: a transformation sending `0` to a finite point lies in
`PSU(2)` exactly when its two jets take these values
(`OnePoint.mem_range_toPSL_iff_sphericalDeriv_eq_one_and_covariantSecondDeriv_eq_zero`). These are
the coordinates in which the Möbius group deformation retracts onto its rotations by normalizing
the derivative and contracting the covariant second derivative, in
`TauCeti.Geometry.Manifold.Instances.OnePoint.SecondJet.Normalization`.

## Main definitions

* `OnePoint.sphericalDeriv`: the spherical derivative `|v| / (1 + |p| ^ 2)`.
* `OnePoint.covariantSecondDeriv`: the covariant second derivative
  `w - 2 conj p v ^ 2 / (1 + |p| ^ 2)`.

## Main results

* `OnePoint.sphericalDeriv_inv_neg_div` and `OnePoint.covariantSecondDeriv_inv_neg_div`: the
  transition laws under the change of chart `z ↦ 1 / z` at the target.
* `OnePoint.sphericalDeriv_pslSecondJetHomeomorph_mk` and
  `OnePoint.covariantSecondDeriv_pslSecondJetHomeomorph_mk`: both in matrix entries.
* `OnePoint.mem_range_toPSL_iff_sphericalDeriv_eq_one_and_covariantSecondDeriv_eq_zero`: the
  rotations are the Möbius transformations with spherical derivative `1` and covariant second
  derivative `0`.

## References

* Dusa McDuff and Dietmar Salamon, *J-holomorphic Curves and Symplectic Topology*, second
  edition, American Mathematical Society Colloquium Publications 52, 2012, §9.4 and
  Appendix D.1, for the Möbius group as the reparametrizations of the sphere and its retraction
  onto `PSU(2)`.
* Phillip Griffiths and Joseph Harris, *Principles of Algebraic Geometry*, Wiley, 1978,
  Chapter 0, §5, for the Chern connection `∂ log h` of a Hermitian metric `h` on a line bundle.
* Joel L. Schiff, *Normal Families*, Universitext, Springer, 1993, §3.1, for the spherical
  derivative.
-/

public section

open ComplexConjugate Matrix

open scoped MatrixGroups

namespace OnePoint

/-! ### The spherical derivative and the covariant second derivative -/

/-- **The spherical derivative** `|v| / (1 + |p| ^ 2)` of a map sending `0` to `p` with derivative
`v` at `0`: the round length of the tangent vector `v` at `p`, for the metric
`|dz| / (1 + |z| ^ 2)`, relative to that of the tangent vector `1` at `0`. -/
noncomputable def sphericalDeriv (p v : ℂ) : ℝ :=
  ‖v‖ / (1 + ‖p‖ ^ 2)

theorem sphericalDeriv_def (p v : ℂ) : sphericalDeriv p v = ‖v‖ / (1 + ‖p‖ ^ 2) :=
  (rfl)

/-- **The covariant second derivative** `w - 2 conj p v ^ 2 / (1 + |p| ^ 2)` of a holomorphic map
sending `0` to `p` with first and second derivatives `v` and `w` at `0`, for the Hermitian
connection of the round metric `|dz| / (1 + |z| ^ 2)`, whose Christoffel symbol is
`-2 conj p / (1 + |p| ^ 2)`. -/
noncomputable def covariantSecondDeriv (p v w : ℂ) : ℂ :=
  w - 2 * conj p * v ^ 2 / ((1 + ‖p‖ ^ 2 : ℝ) : ℂ)

theorem covariantSecondDeriv_def (p v w : ℂ) :
    covariantSecondDeriv p v w = w - 2 * conj p * v ^ 2 / ((1 + ‖p‖ ^ 2 : ℝ) : ℂ) :=
  (rfl)

private theorem one_add_sq_norm_pos (p : ℂ) : 0 < 1 + ‖p‖ ^ 2 := by positivity

theorem sphericalDeriv_nonneg (p v : ℂ) : 0 ≤ sphericalDeriv p v :=
  div_nonneg (norm_nonneg v) (one_add_sq_norm_pos p).le

theorem sphericalDeriv_pos {p v : ℂ} (hv : v ≠ 0) : 0 < sphericalDeriv p v :=
  div_pos (norm_pos_iff.2 hv) (one_add_sq_norm_pos p)

/-- The spherical derivative is homogeneous in the derivative: scaling `v` by `c` scales it by
`|c|`. -/
theorem sphericalDeriv_mul (p c v : ℂ) : sphericalDeriv p (c * v) = ‖c‖ * sphericalDeriv p v := by
  rw [sphericalDeriv, sphericalDeriv, norm_mul, mul_div_assoc]

/-- At the point `0` the covariant second derivative is the second derivative: the Christoffel
symbol vanishes there. -/
@[simp]
theorem covariantSecondDeriv_zero_left (v w : ℂ) : covariantSecondDeriv 0 v w = w := by
  simp [covariantSecondDeriv]

/-! ### The change of chart at the target -/

/-- **The spherical derivative does not depend on the chart at the target.** For `p ≠ 0`, the
second-jet coordinates `(1 / p, -v / p ^ 2)` read in the inverted chart have the same spherical
derivative as `(p, v)`. -/
theorem sphericalDeriv_inv_neg_div {p : ℂ} (hp : p ≠ 0) (v : ℂ) :
    sphericalDeriv p⁻¹ (-v / p ^ 2) = sphericalDeriv p v := by
  have hp' : ‖p‖ ≠ 0 := norm_ne_zero_iff.2 hp
  rw [sphericalDeriv, sphericalDeriv, norm_div, norm_neg, norm_pow, norm_inv]
  field_simp
  ring

/-- **The covariant second derivative is a tangent vector.** For `p ≠ 0`, the second-jet
coordinates `(1 / p, -v / p ^ 2, 2 v ^ 2 / p ^ 3 - w / p ^ 2)` read in the inverted chart have
covariant second derivative `-1 / p ^ 2` times that of `(p, v, w)`: it transforms by the derivative
of the change of chart `z ↦ 1 / z`, as the first derivative `v` does, whereas the second derivative
`w` acquires the term `2 v ^ 2 / p ^ 3`. -/
theorem covariantSecondDeriv_inv_neg_div {p : ℂ} (hp : p ≠ 0) (v w : ℂ) :
    covariantSecondDeriv p⁻¹ (-v / p ^ 2) (2 * v ^ 2 / p ^ 3 - w / p ^ 2) =
      -covariantSecondDeriv p v w / p ^ 2 := by
  have hcp : conj p ≠ 0 := (map_ne_zero _).2 hp
  have h1 : (1 : ℂ) + p * conj p ≠ 0 := by
    rw [Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_add]
    exact Complex.ofReal_ne_zero.2 (one_add_sq_norm_pos p).ne'
  rw [covariantSecondDeriv, covariantSecondDeriv, Complex.ofReal_add, Complex.ofReal_add,
    Complex.ofReal_pow, Complex.ofReal_pow, ← Complex.mul_conj', ← Complex.mul_conj', map_inv₀,
    Complex.ofReal_one]
  have h2 : (1 : ℂ) + p⁻¹ * (conj p)⁻¹ = (1 + p * conj p) / (p * conj p) := by
    field_simp
    ring
  rw [h2]
  field_simp
  ring

variable {g : PGL(2, ℂ)} {p : ℂ}

/-- The spherical derivative of a Möbius transformation sending `0` to `p ≠ 0` is the same whether
its derivative is read in the affine chart at `p` or in the inverted chart at `∞`. -/
theorem sphericalDeriv_pglSecondJetTrivialization_infty (hp0 : p ≠ 0)
    (hp : g • ((0 : ℂ) : OnePoint ℂ) = p) :
    sphericalDeriv p⁻¹ (pglSecondJetTrivialization ∞ g).2.1 =
      sphericalDeriv p (pglSecondJetEquiv g).2.1 := by
  rw [val_pglSecondJetTrivialization_infty_apply_snd_fst hp0 hp, sphericalDeriv_inv_neg_div hp0]

/-- The covariant second derivative of a Möbius transformation sending `0` to `p ≠ 0`, read in the
inverted chart at `∞`, is `-1 / p ^ 2` times that read in the affine chart at `p`. -/
theorem covariantSecondDeriv_pglSecondJetTrivialization_infty (hp0 : p ≠ 0)
    (hp : g • ((0 : ℂ) : OnePoint ℂ) = p) :
    covariantSecondDeriv p⁻¹ (pglSecondJetTrivialization ∞ g).2.1
        (pglSecondJetTrivialization ∞ g).2.2 =
      -covariantSecondDeriv p (pglSecondJetEquiv g).2.1 (pglSecondJetEquiv g).2.2 / p ^ 2 := by
  rw [val_pglSecondJetTrivialization_infty_apply_snd_fst hp0 hp,
    pglSecondJetTrivialization_infty_apply_snd_snd hp0 hp, covariantSecondDeriv_inv_neg_div hp0]

/-! ### Matrix entries -/

section Matrix

variable {A : SL(2, ℂ)} (hA : (A : PSL(2, ℂ)) • ((0 : ℂ) : OnePoint ℂ) ≠ ∞)
include hA

private theorem coe_one_one_ne_zero : A 1 1 ≠ 0 :=
  mt (ProjectiveSpecialLinearGroup.mk_smul_zero_eq_infty_iff A).2 hA

/-- **The spherical derivative in matrix entries.** The class of `!![a, b; c, d] ∈ SL(2, ℂ)`, with
`d ≠ 0`, has spherical derivative `1 / (|b| ^ 2 + |d| ^ 2)` at `0`. -/
theorem sphericalDeriv_pslSecondJetHomeomorph_mk :
    sphericalDeriv (pslSecondJetHomeomorph ⟨(A : PSL(2, ℂ)), hA⟩).1
        (pslSecondJetHomeomorph ⟨(A : PSL(2, ℂ)), hA⟩).2.1 =
      (‖A 0 1‖ ^ 2 + ‖A 1 1‖ ^ 2)⁻¹ := by
  have hd : 0 < ‖A 1 1‖ := norm_pos_iff.2 (coe_one_one_ne_zero hA)
  rw [pslSecondJetHomeomorph_mk, sphericalDeriv, Units.val_mk0, norm_div, norm_inv, norm_pow]
  field_simp
  ring

/-- **The covariant second derivative in matrix entries.** The class of
`!![a, b; c, d] ∈ SL(2, ℂ)`, with `d ≠ 0`, has covariant second derivative
`-2 (a conj b + c conj d) / (d ^ 2 (|b| ^ 2 + |d| ^ 2))` at `0`. -/
theorem covariantSecondDeriv_pslSecondJetHomeomorph_mk :
    covariantSecondDeriv (pslSecondJetHomeomorph ⟨(A : PSL(2, ℂ)), hA⟩).1
        (pslSecondJetHomeomorph ⟨(A : PSL(2, ℂ)), hA⟩).2.1
        (pslSecondJetHomeomorph ⟨(A : PSL(2, ℂ)), hA⟩).2.2 =
      -2 * (A 0 0 * conj (A 0 1) + A 1 0 * conj (A 1 1)) /
        (A 1 1 ^ 2 * ((‖A 0 1‖ ^ 2 + ‖A 1 1‖ ^ 2 : ℝ) : ℂ)) := by
  have hd := coe_one_one_ne_zero hA
  have hcd : conj (A 1 1) ≠ 0 := (map_ne_zero _).2 hd
  have hNc : ((‖A 0 1‖ ^ 2 + ‖A 1 1‖ ^ 2 : ℝ) : ℂ) =
      A 0 1 * conj (A 0 1) + A 1 1 * conj (A 1 1) := by
    rw [Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_pow, Complex.mul_conj',
      Complex.mul_conj']
  have hN : A 0 1 * conj (A 0 1) + A 1 1 * conj (A 1 1) ≠ 0 := by
    rw [← hNc]
    exact Complex.ofReal_ne_zero.2 (SpecialLinearGroup.sq_norm_add_sq_norm_pos_fin_two A).ne'
  have hN₂ : conj (A 0 1) * A 0 1 + A 1 1 * conj (A 1 1) ≠ 0 := by
    rwa [mul_comm (conj (A 0 1))]
  rw [pslSecondJetHomeomorph_mk, covariantSecondDeriv, Units.val_mk0, Complex.ofReal_add,
    Complex.ofReal_one, Complex.ofReal_pow, ← Complex.mul_conj', hNc, map_div₀]
  have h1 : (1 : ℂ) + A 0 1 / A 1 1 * (conj (A 0 1) / conj (A 1 1)) =
      (A 0 1 * conj (A 0 1) + A 1 1 * conj (A 1 1)) / (A 1 1 * conj (A 1 1)) := by
    field_simp
    ring
  rw [h1]
  field_simp
  linear_combination conj (A 0 1) * SpecialLinearGroup.fin_two_mul_sub_mul_eq_one A

end Matrix

/-! ### The rotations -/

/-- **The rotations are the Möbius transformations with spherical derivative `1` and covariant
second derivative `0`.** A Möbius transformation sending `0` to a finite point lies in `PSU(2)`
exactly when its derivative at `0` has round length one, measured against the tangent vector `1` at
`0`, and its covariant second derivative at `0` vanishes. -/
theorem mem_range_toPSL_iff_sphericalDeriv_eq_one_and_covariantSecondDeriv_eq_zero
    (g : ↥{g : PSL(2, ℂ) | g • ((0 : ℂ) : OnePoint ℂ) ≠ ∞}) :
    (g : PSL(2, ℂ)) ∈ (specialUnitaryGroup.toPSL :
        specialUnitaryGroup (Fin 2) ℂ →* PSL(2, ℂ)).range ↔
      sphericalDeriv (pslSecondJetHomeomorph g).1 (pslSecondJetHomeomorph g).2.1 = 1 ∧
        covariantSecondDeriv (pslSecondJetHomeomorph g).1 (pslSecondJetHomeomorph g).2.1
          (pslSecondJetHomeomorph g).2.2 = 0 := by
  obtain ⟨g, hg⟩ := g
  induction g using QuotientGroup.induction_on with
  | H A =>
    have hd := coe_one_one_ne_zero hg
    have hN0 : ((‖A 0 1‖ ^ 2 + ‖A 1 1‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (SpecialLinearGroup.sq_norm_add_sq_norm_pos_fin_two A).ne'
    rw [specialUnitaryGroup.mk_mem_range_toPSL_iff,
      SpecialLinearGroup.coe_mem_unitaryGroup_iff_fin_two,
      sphericalDeriv_pslSecondJetHomeomorph_mk hg,
      covariantSecondDeriv_pslSecondJetHomeomorph_mk hg, inv_eq_one, div_eq_zero_iff,
      or_iff_left (mul_ne_zero (pow_ne_zero 2 hd) hN0), mul_eq_zero, or_iff_right (by norm_num)]

end OnePoint
