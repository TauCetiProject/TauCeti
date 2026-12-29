/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.ShortWeierstrass

import Mathlib.Algebra.GroupWithZero.Units.Lemmas
import Mathlib.Tactic.FieldSimp
import TauCeti.Algebra.Ring.TwoPowMulThreePow

/-!
# The Jacobian curve `E⟨c₄, c₆⟩ : Y² = X³ - 27c₄X - 54c₆`

For elements `c₄`, `c₆` of a commutative ring, `E⟨c₄, c₆⟩` is the short Weierstrass curve
`Y² = X³ - 27c₄X - 54c₆`. It is the curve in which the invariant theory of genus-one models
expresses Jacobians: a genus-one model `Φ` of degree `n ≤ 5` has invariants `c₄(Φ)`, `c₆(Φ)`, and
over a field of characteristic other than `2` and `3` the Jacobian of the curve `C_Φ` is
`E⟨c₄(Φ), c₆(Φ)⟩` (Weil for binary quartics; Fisher in general).

The coefficients `-27` and `-54` keep the curve integral. Its own invariants are `6⁴c₄` and `6⁶c₆`,
and its discriminant is `2⁶3⁹(c₄³ - c₆²)`, which is `6¹²Δ` when `c₄³ - c₆² = 1728Δ`. Over a field in
which `6` is invertible it is the scaling, by `u = 1/6`, of the canonical equation
`WeierstrassCurve.ofCInvariants c₄ c₆` whose invariants are exactly `c₄` and `c₆`. In particular
every Weierstrass equation `W` over such a field is isomorphic to `E⟨c₄(W), c₆(W)⟩` by a change of
variables with scaling factor `u = 1/6`: on Weierstrass equations, this is the degree-one case of
the Jacobian theorem.

## Main definitions

* `WeierstrassCurve.jacobianCurve c₄ c₆`: the curve `Y² = X³ - 27c₄X - 54c₆`, over any commutative
  ring.

## Main results

* `WeierstrassCurve.jacobianCurve_c₄`, `WeierstrassCurve.jacobianCurve_c₆` and
  `WeierstrassCurve.jacobianCurve_Δ`: its invariants `6⁴c₄`, `6⁶c₆` and `2⁶3⁹(c₄³ - c₆²)`, over
  every commutative ring; `WeierstrassCurve.jacobianCurve_Δ_of_c_relation` gives `6¹²Δ`.
* `WeierstrassCurve.isElliptic_jacobianCurve_iff_isUnit` and
  `WeierstrassCurve.isElliptic_jacobianCurve_iff`: where `2` and `3` are units it is elliptic
  exactly when `c₄³ - c₆²` is a unit; over a field, exactly when `c₄³ ≠ c₆²`. The instance
  `WeierstrassCurve.isElliptic_jacobianCurve` supplies ellipticity from `NeZero (c₄³ - c₆²)`.
* `WeierstrassCurve.jacobianCurve_j` and `WeierstrassCurve.jacobianCurve_j_of_c_relation`: its
  `j`-invariant is `1728c₄³/(c₄³ - c₆²)`, that is `c₄³/Δ` when `c₄³ - c₆² = 1728Δ`.
* `WeierstrassCurve.smul_jacobianCurve`: the scaling `⟨u, 0, 0, 0⟩` carries `E⟨c₄, c₆⟩` to
  `E⟨u⁻⁴c₄, u⁻⁶c₆⟩`.
* `WeierstrassCurve.exists_smul_jacobianCurve_eq_iff`: where `2` and `3` are non-zero-divisors,
  a change of variables carries `E⟨c₄, c₆⟩` to `E⟨c₄', c₆'⟩` exactly when
  `(c₄, c₆) = (u⁴c₄', u⁶c₆')` for a unit `u`.
* `WeierstrassCurve.map_jacobianCurve` and `WeierstrassCurve.baseChange_jacobianCurve`: base
  change.
* `WeierstrassCurve.smul_ofCInvariants_eq_jacobianCurve`: `E⟨c₄, c₆⟩` is the image of
  `ofCInvariants c₄ c₆` under the scaling by `u = 1/6`.
* `WeierstrassCurve.smul_jacobianCurve_c₄_c₆`: over a commutative ring in which `6` is invertible,
  the change of variables `(6, 3b₂, 3a₁, 108a₃)` carries `E⟨c₄, c₆⟩` of the invariants of a
  Weierstrass equation `W` to `W`.
* `WeierstrassCurve.exists_smul_eq_jacobianCurve`: every Weierstrass equation over a field in
  which `6 ≠ 0` is carried onto `E⟨c₄, c₆⟩` of its own invariants by a change of variables with
  `u = 1/6`.

## Implementation notes

Like `WeierstrassCurve.ofCInvariants`, `jacobianCurve` is a `def` with no `IsShortNF` instance:
such an instance would let Mathlib's `@[simp]` lemma `WeierstrassCurve.c₄_of_isCharNeTwoNF` compete
with `jacobianCurve_c₄` and expand `c₄` back into coefficients. Rewrite with
`jacobianCurve_eq_shortCurve` to reach the `shortCurve` API and its instance.

## References

* T. A. Fisher, *The invariants of a genus one curve*, Proc. Lond. Math. Soc. (3) 97 (2008),
  753–782, arXiv:math/0610318: the invariants `c₄`, `c₆` of a genus-one model and its Jacobian
  `E⟨c₄, c₆⟩`.
* J. E. Cremona, T. A. Fisher, M. Stoll, *Minimisation and reduction of 2-, 3- and 4-coverings of
  elliptic curves*, Algebra Number Theory 4 (2010), 763–820, §2.
* J. H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., GTM 106, Springer, 2009, §III.1.
-/

public section

namespace WeierstrassCurve

variable {R S : Type*} [CommRing R] [CommRing S] (c₄ c₆ : R)

/-- **The Jacobian curve** `E⟨c₄, c₆⟩ : Y² = X³ - 27c₄X - 54c₆`. Its invariants are `6⁴c₄` and
`6⁶c₆` (`jacobianCurve_c₄`, `jacobianCurve_c₆`), so over a field in which `6 ≠ 0` it is the curve
whose invariant differential, scaled by `6`, has geometric invariants `c₄` and `c₆`. It is defined
over every commutative ring, with integral coefficients. -/
def jacobianCurve : WeierstrassCurve R :=
  shortCurve (-27 * c₄) (-54 * c₆)

/-- `E⟨c₄, c₆⟩` unfolded to its `shortCurve` spelling, which carries the `IsShortNF` instance. -/
lemma jacobianCurve_eq_shortCurve : jacobianCurve c₄ c₆ = shortCurve (-27 * c₄) (-54 * c₆) :=
  (rfl)

@[simp] lemma jacobianCurve_a₁ : (jacobianCurve c₄ c₆).a₁ = 0 :=
  shortCurve_a₁ _ _

@[simp] lemma jacobianCurve_a₂ : (jacobianCurve c₄ c₆).a₂ = 0 :=
  shortCurve_a₂ _ _

@[simp] lemma jacobianCurve_a₃ : (jacobianCurve c₄ c₆).a₃ = 0 :=
  shortCurve_a₃ _ _

@[simp] lemma jacobianCurve_a₄ : (jacobianCurve c₄ c₆).a₄ = -27 * c₄ :=
  shortCurve_a₄ _ _

@[simp] lemma jacobianCurve_a₆ : (jacobianCurve c₄ c₆).a₆ = -54 * c₆ :=
  shortCurve_a₆ _ _

/-- A point lies on `E⟨c₄, c₆⟩` exactly when `Y² = X³ - 27c₄X - 54c₆`. -/
@[simp] lemma jacobianCurve_equation_iff (x y : R) :
    (jacobianCurve c₄ c₆).toAffine.Equation x y ↔ y ^ 2 = x ^ 3 - 27 * c₄ * x - 54 * c₆ := by
  rw [jacobianCurve_eq_shortCurve, shortCurve_equation_iff]
  ring_nf

/-- A ring hom carries `E⟨c₄, c₆⟩` to `E⟨f c₄, f c₆⟩`. -/
@[simp] lemma map_jacobianCurve (f : R →+* S) :
    (jacobianCurve c₄ c₆).map f = jacobianCurve (f c₄) (f c₆) := by
  simp [jacobianCurve_eq_shortCurve, map_ofNat]

/-- The same statement for a base change; `simp` does not unfold `baseChange`, so
`map_jacobianCurve` never fires on this spelling by itself. -/
@[simp] lemma baseChange_jacobianCurve [Algebra R S] :
    (jacobianCurve c₄ c₆).baseChange S = jacobianCurve (algebraMap R S c₄) (algebraMap R S c₆) :=
  map_jacobianCurve c₄ c₆ _

/-- The invariant `c₄` of `E⟨c₄, c₆⟩` is `6⁴c₄`. -/
@[simp] lemma jacobianCurve_c₄ : (jacobianCurve c₄ c₆).c₄ = 6 ^ 4 * c₄ := by
  rw [jacobianCurve_eq_shortCurve, c₄_of_isShortNF, shortCurve_a₄]
  ring

/-- The invariant `c₆` of `E⟨c₄, c₆⟩` is `6⁶c₆`. -/
@[simp] lemma jacobianCurve_c₆ : (jacobianCurve c₄ c₆).c₆ = 6 ^ 6 * c₆ := by
  rw [jacobianCurve_eq_shortCurve, c₆_of_isShortNF, shortCurve_a₆]
  ring

/-- The discriminant of `E⟨c₄, c₆⟩` is `2⁶3⁹(c₄³ - c₆²)`. -/
@[simp] lemma jacobianCurve_Δ : (jacobianCurve c₄ c₆).Δ = 2 ^ 6 * 3 ^ 9 * (c₄ ^ 3 - c₆ ^ 2) := by
  rw [jacobianCurve_eq_shortCurve, Δ_of_isShortNF, shortCurve_a₄, shortCurve_a₆]
  ring

/-- When `c₄³ - c₆² = 1728Δ`, as for the invariants of a genus-one model, the discriminant of
`E⟨c₄, c₆⟩` is `6¹²Δ`. -/
lemma jacobianCurve_Δ_of_c_relation {Δ : R} (h : c₄ ^ 3 - c₆ ^ 2 = 1728 * Δ) :
    (jacobianCurve c₄ c₆).Δ = 6 ^ 12 * Δ := by
  rw [jacobianCurve_Δ, h]
  ring

/-- **Scaling.** The change of variables `⟨u, 0, 0, 0⟩`, that is `(X, Y) ↦ (u²X, u³Y)`, carries
`E⟨c₄, c₆⟩` to `E⟨u⁻⁴c₄, u⁻⁶c₆⟩`. Read backwards, `⟨u, 0, 0, 0⟩` carries `E⟨u⁴c₄, u⁶c₆⟩` to
`E⟨c₄, c₆⟩`, and scales the invariant differential by `u`. -/
@[simp] lemma smul_jacobianCurve (u : Rˣ) :
    (⟨u, 0, 0, 0⟩ : VariableChange R) • jacobianCurve c₄ c₆ =
      jacobianCurve (u⁻¹ ^ 4 * c₄) (u⁻¹ ^ 6 * c₆) := by
  simp only [jacobianCurve_eq_shortCurve, smul_shortCurve]
  congr 1 <;> ring

/-- **Every Weierstrass equation is a transform of the Jacobian curve of its own invariants**, over
a commutative ring in which `6` is invertible: the change of variables `(6, 3b₂, 3a₁, 108a₃)`, that
is `X = 36x + 3b₂` and `Y = 216y + 108a₁x + 108a₃`, carries `E⟨c₄(W), c₆(W)⟩` to `W`. -/
theorem smul_jacobianCurve_c₄_c₆ {v : Rˣ} (hv : (v : R) = 6) (W : WeierstrassCurve R) :
    (⟨v, 3 * W.b₂, 3 * W.a₁, 108 * W.a₃⟩ : VariableChange R) • jacobianCurve W.c₄ W.c₆ = W := by
  have h (n : ℕ) : (↑v⁻¹ : R) ^ n * 6 ^ n = 1 := by
    rw [← hv, ← mul_pow, Units.inv_mul, one_pow]
  ext
  · simp only [variableChange_a₁, jacobianCurve_a₁]
    linear_combination W.a₁ * h 1
  · simp only [variableChange_a₂, jacobianCurve_a₁, jacobianCurve_a₂, b₂]
    linear_combination W.a₂ * h 2
  · simp only [variableChange_a₃, jacobianCurve_a₁, jacobianCurve_a₃]
    linear_combination W.a₃ * h 3
  · simp only [variableChange_a₄, jacobianCurve_a₁, jacobianCurve_a₂, jacobianCurve_a₃,
      jacobianCurve_a₄, c₄, b₂, b₄]
    linear_combination W.a₄ * h 4
  · simp only [variableChange_a₆, jacobianCurve_a₁, jacobianCurve_a₂, jacobianCurve_a₃,
      jacobianCurve_a₄, jacobianCurve_a₆, c₄, c₆, b₂, b₄, b₆]
    linear_combination W.a₆ * h 6

/-- **Isomorphism of Jacobian curves.** Where `2` and `3` are non-zero-divisors, a change of
variables carries `E⟨c₄, c₆⟩` to `E⟨c₄', c₆'⟩` exactly when `(c₄, c₆) = (u⁴c₄', u⁶c₆')` for some
unit `u`, and the scaling `⟨u, 0, 0, 0⟩` is then one. Over a field of characteristic other than
`2` and `3` this says that `E⟨c₄, c₆⟩` and `E⟨c₄', c₆'⟩` are related by a change of variables
exactly when their invariants differ by a common unit with the weights `4` and `6`. The change of
variables `⟨u, 0, 0, 0⟩` pulls the invariant differential back to `u` times itself
(`TauCeti.Isogeny.pullbackDifferential_variableChangeIsogeny_invariantDifferential`). -/
theorem exists_smul_jacobianCurve_eq_iff (h2 : IsRegular (2 : R)) (h3 : IsRegular (3 : R))
    (c₄' c₆' : R) :
    (∃ C : VariableChange R, C • jacobianCurve c₄ c₆ = jacobianCurve c₄' c₆') ↔
      ∃ u : Rˣ, c₄ = u ^ 4 * c₄' ∧ c₆ = u ^ 6 * c₆' := by
  have h27 : IsLeftRegular (27 : R) := (show (3 : R) ^ 3 = 27 by norm_num) ▸ (h3.pow 3).left
  have h54 : IsLeftRegular (54 : R) :=
    (show (2 : R) * 3 ^ 3 = 54 by norm_num) ▸ (h2.mul (h3.pow 3)).left
  rw [jacobianCurve_eq_shortCurve, jacobianCurve_eq_shortCurve,
    exists_smul_shortCurve_eq_iff _ _ h2 h3]
  refine exists_congr fun u ↦ and_congr ⟨fun h ↦ h27 ?_, fun h ↦ by rw [h]; ring⟩
    ⟨fun h ↦ h54 ?_, fun h ↦ by rw [h]; ring⟩
  · linear_combination -h
  · linear_combination -h

/-- **Ellipticity.** Where `2` and `3` are units, `E⟨c₄, c₆⟩` is elliptic exactly when
`c₄³ - c₆²` is a unit. -/
theorem isElliptic_jacobianCurve_iff_isUnit (h2 : IsUnit (2 : R)) (h3 : IsUnit (3 : R)) :
    (jacobianCurve c₄ c₆).IsElliptic ↔ IsUnit (c₄ ^ 3 - c₆ ^ 2) := by
  rw [isElliptic_iff, jacobianCurve_Δ, IsUnit.mul_iff]
  exact and_iff_right ((h2.pow 6).mul (h3.pow 9))

/-- **Ellipticity over a field.** Over a field of characteristic other than `2` and `3`,
`E⟨c₄, c₆⟩` is elliptic exactly when `c₄³ ≠ c₆²`. -/
theorem isElliptic_jacobianCurve_iff {K : Type*} [Field K] [NeZero (2 : K)] [NeZero (3 : K)]
    (c₄ c₆ : K) : (jacobianCurve c₄ c₆).IsElliptic ↔ c₄ ^ 3 ≠ c₆ ^ 2 := by
  rw [isElliptic_jacobianCurve_iff_isUnit c₄ c₆ (isUnit_iff_ne_zero.2 two_ne_zero)
    (isUnit_iff_ne_zero.2 three_ne_zero), isUnit_iff_ne_zero, sub_ne_zero]

/-- Over a field of characteristic other than `2` and `3`, `E⟨c₄, c₆⟩` is elliptic as soon as
`c₄³ - c₆² ≠ 0`. -/
instance isElliptic_jacobianCurve {K : Type*} [Field K] [NeZero (2 : K)] [NeZero (3 : K)]
    (c₄ c₆ : K) [NeZero (c₄ ^ 3 - c₆ ^ 2)] : (jacobianCurve c₄ c₆).IsElliptic :=
  (isElliptic_jacobianCurve_iff c₄ c₆).2 (sub_ne_zero.1 (NeZero.ne _))

section Field

variable {K : Type*} [Field K] (c₄ c₆ : K)

/-- **The `j`-invariant of `E⟨c₄, c₆⟩`** is `1728c₄³/(c₄³ - c₆²)`. No hypothesis on the
characteristic is needed: an elliptic `E⟨c₄, c₆⟩` has `2⁶3⁹(c₄³ - c₆²) ≠ 0`. -/
theorem jacobianCurve_j [(jacobianCurve c₄ c₆).IsElliptic] :
    (jacobianCurve c₄ c₆).j = 1728 * c₄ ^ 3 / (c₄ ^ 3 - c₆ ^ 2) := by
  have hΔ := (isUnit_Δ (jacobianCurve c₄ c₆)).ne_zero
  rw [jacobianCurve_Δ] at hΔ
  rw [j_eq, jacobianCurve_Δ, jacobianCurve_c₄, inv_mul_eq_div,
    div_eq_div_iff hΔ (right_ne_zero_of_mul hΔ)]
  ring

/-- When `c₄³ - c₆² = 1728Δ`, as for the invariants of a genus-one model, the `j`-invariant of
`E⟨c₄, c₆⟩` is `c₄³/Δ`. -/
theorem jacobianCurve_j_of_c_relation [(jacobianCurve c₄ c₆).IsElliptic] {Δ : K}
    (h : c₄ ^ 3 - c₆ ^ 2 = 1728 * Δ) : (jacobianCurve c₄ c₆).j = c₄ ^ 3 / Δ := by
  have hΔ := (isUnit_Δ (jacobianCurve c₄ c₆)).ne_zero
  rw [jacobianCurve_Δ, h] at hΔ
  rw [jacobianCurve_j, h, mul_div_mul_left _ _ (left_ne_zero_of_mul (right_ne_zero_of_mul hΔ))]

/-- **Comparison with the canonical equation of `(c₄, c₆)`.** Over a field in which `6 ≠ 0`,
`E⟨c₄, c₆⟩` is the image of `WeierstrassCurve.ofCInvariants c₄ c₆` under the scaling
`⟨1/6, 0, 0, 0⟩`, that is `(X, Y) ↦ (X/36, Y/216)`. -/
theorem smul_ofCInvariants_eq_jacobianCurve (h6 : (6 : K) ≠ 0) :
    (⟨(Units.mk0 6 h6)⁻¹, 0, 0, 0⟩ : VariableChange K) • ofCInvariants c₄ c₆ =
      jacobianCurve c₄ c₆ := by
  obtain ⟨h2, h3⟩ := mul_ne_zero_iff.1 (show (2 : K) * 3 ≠ 0 by norm_num [h6])
  let : Invertible (2 : K) := invertibleOfNonzero h2
  let : Invertible (3 : K) := invertibleOfNonzero h3
  have h48 : (48 : K) ≠ 0 :=
    TauCeti.ne_zero_of_eq_two_pow_mul_three_pow (m := 4) (n := 1) (by norm_num)
  have h864 : (864 : K) ≠ 0 :=
    TauCeti.ne_zero_of_eq_two_pow_mul_three_pow (m := 5) (n := 3) (by norm_num)
  rw [ofCInvariants_eq_shortCurve, smul_shortCurve, inv_inv, Units.val_mk0,
    jacobianCurve_eq_shortCurve]
  congr 1 <;> field_simp <;> ring

/-- **The Jacobian theorem in degree one.** Over a field in which `6 ≠ 0`, every Weierstrass
equation `W` is carried onto `E⟨c₄(W), c₆(W)⟩` by a change of variables with scaling factor
`u = 1/6`. -/
theorem exists_smul_eq_jacobianCurve (h6 : (6 : K) ≠ 0) (W : WeierstrassCurve K) :
    ∃ C : VariableChange K, C.u = (Units.mk0 6 h6)⁻¹ ∧ C • W = jacobianCurve W.c₄ W.c₆ := by
  obtain ⟨h2, h3⟩ := mul_ne_zero_iff.1 (show (2 : K) * 3 ≠ 0 by norm_num [h6])
  let : Invertible (2 : K) := invertibleOfNonzero h2
  let : Invertible (3 : K) := invertibleOfNonzero h3
  refine ⟨⟨(Units.mk0 6 h6)⁻¹, 0, 0, 0⟩ * (⟨1, W.b₂ / 12, W.a₁ / 2, W.a₃ / 2⟩)⁻¹, ?_, ?_⟩
  · simp [VariableChange.mul_def, VariableChange.inv_def]
  · rw [mul_smul, inv_smul_eq_iff.2 (smul_ofCInvariants W).symm,
      smul_ofCInvariants_eq_jacobianCurve]

end Field

end WeierstrassCurve
