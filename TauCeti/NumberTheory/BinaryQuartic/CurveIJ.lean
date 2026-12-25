/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.JacobianCurve
public import TauCeti.NumberTheory.BinaryQuartic.Basic

import Mathlib.Tactic.LinearCombination

/-!
# The curve `E_{I,J} : Y² = X³ - 27IX - 27J` of a binary quartic

A binary quartic `g` with invariants `I = I(g)` and `J = J(g)` defines the genus-one curve
`C_g : z² = g(x, y)`, and its Jacobian is `E_{I,J} : Y² = X³ - 27IX - 27J` (Weil). This file
defines `E_{I,J}` for elements `I`, `J` of any commutative ring and computes its invariants.

The curve has `c₄ = 2⁴3⁴I`, `c₆ = 2⁵3⁶J` and discriminant `2⁴3⁹(4I³ - J²)`; at the invariants of a
binary quartic `g`, where `27Δ(g) = 4I³ - J²`, the discriminant is `2⁴3¹²Δ(g)` and the `j`-invariant
is `256I³/Δ(g)`, with `j - 1728 = 64J²/Δ(g)`. In the normalization of genus-one models, the model
`(0, g)` has invariants `c₄ = 2⁴I` and `c₆ = 2⁵J`, and its Jacobian curve
`E⟨2⁴I, 2⁵J⟩ = E_{2⁴I, 2⁶J}` is an instance of `TauCeti.BinaryQuartic.jacobianCurve_eq_curveIJ`.

`E_{I,J}` is not Bhargava–Shankar's `y² = x³ - (I/3)x - J/27`, which is isomorphic to it by
`(x, y) ↦ (x/9, y/27)` where `3` is invertible; the coefficients `-27` keep `E_{I,J}` integral.

## Main definitions

* `TauCeti.BinaryQuartic.curveIJ I J`: the curve `Y² = X³ - 27IX - 27J`.

## Main results

* `TauCeti.BinaryQuartic.curveIJ_c₄`, `TauCeti.BinaryQuartic.curveIJ_c₆` and
  `TauCeti.BinaryQuartic.curveIJ_Δ`: its invariants, over every commutative ring.
* `TauCeti.BinaryQuartic.curveIJ_invI_invJ_Δ`: `Δ(E_{I(g),J(g)}) = 2⁴3¹²Δ(g)`.
* `TauCeti.BinaryQuartic.jacobianCurve_eq_curveIJ`: `E⟨c₄, c₆⟩ = E_{c₄, 2c₆}`.
* `TauCeti.BinaryQuartic.curveIJ_isCharNeTwoNF` and `TauCeti.BinaryQuartic.curveIJ_isElliptic`:
  the instances used by the `2`-descent API.
* `TauCeti.BinaryQuartic.isElliptic_curveIJ_iff` and
  `TauCeti.BinaryQuartic.isElliptic_curveIJ_invI_invJ_iff`: in characteristic other than `2` and
  `3`, `E_{I,J}` is elliptic exactly when `4I³ ≠ J²`, and `E_{I(g),J(g)}` exactly when `Δ(g) ≠ 0`.
* `TauCeti.BinaryQuartic.curveIJ_j`, `TauCeti.BinaryQuartic.curveIJ_invI_invJ_j` and
  `TauCeti.BinaryQuartic.curveIJ_invI_invJ_j_sub_1728`: `j = 6912I³/(4I³ - J²) = 256I³/Δ(g)` and
  `j - 1728 = 64J²/Δ(g)`.
* `TauCeti.BinaryQuartic.smul_curveIJ`: the scaling `⟨u, 0, 0, 0⟩` carries `E_{I,J}` to
  `E_{u⁻⁴I, u⁻⁶J}`.
* `TauCeti.BinaryQuartic.exists_smul_curveIJ_eq_iff`: where `2` and `3` are non-zero-divisors,
  a change of variables carries `E_{I,J}` to `E_{I',J'}` exactly when `(I, J) = (u⁴I', u⁶J')`
  for a unit `u`.

## Implementation notes

`curveIJ` is a `def`; `curveIJ_eq_shortCurve` hands over the `shortCurve` API and its `IsShortNF`
instance. It carries the `IsCharNeTwoNF` instance `TauCeti.BinaryQuartic.curveIJ_isCharNeTwoNF`
that the `2`-descent API needs, and `curveIJ_isElliptic` makes it elliptic from
`NeZero (4I³ - J²)`. The instance also enables Mathlib's `@[simp]` lemma
`WeierstrassCurve.c₄_of_isCharNeTwoNF` and its `c₆`, `Δ` analogues, so `curveIJ_c₄`, `curveIJ_c₆`
and `curveIJ_Δ` have high `simp` priority, to keep the closed forms in terms of `I` and `J`, while
`curveIJ_a₁` and `curveIJ_a₃` are left to `WeierstrassCurve.a₁_of_isCharNeTwoNF` and
`WeierstrassCurve.a₃_of_isCharNeTwoNF`.

## References

* J. E. Cremona, T. A. Fisher, M. Stoll, *Minimisation and reduction of 2-, 3- and 4-coverings of
  elliptic curves*, Algebra Number Theory 4 (2010), 763–820, §§2–3.
* M. Bhargava, A. Shankar, *Binary quartic forms having bounded invariants, and the boundedness of
  the average rank of elliptic curves*, Ann. of Math. 181 (2015), 191–242, Theorem 3.2.
* A. Weil, *Remarques sur un mémoire d'Hermite*, Arch. Math. 5 (1954), 197–202.
-/

public section

open WeierstrassCurve

namespace TauCeti.BinaryQuartic

variable {R S : Type*} [CommRing R] [CommRing S] (I J : R)

/-- **The curve `E_{I,J} : Y² = X³ - 27IX - 27J`.** At the invariants `I(g)`, `J(g)` of a binary
quartic `g` it is the Jacobian of the genus-one curve `z² = g(x, y)`. -/
def curveIJ : WeierstrassCurve R :=
  shortCurve (-27 * I) (-27 * J)

/-- `E_{I,J}` unfolded to its `shortCurve` spelling, which carries the `IsShortNF` instance. -/
lemma curveIJ_eq_shortCurve : curveIJ I J = shortCurve (-27 * I) (-27 * J) :=
  (rfl)

lemma curveIJ_a₁ : (curveIJ I J).a₁ = 0 :=
  shortCurve_a₁ _ _

@[simp] lemma curveIJ_a₂ : (curveIJ I J).a₂ = 0 :=
  shortCurve_a₂ _ _

lemma curveIJ_a₃ : (curveIJ I J).a₃ = 0 :=
  shortCurve_a₃ _ _

@[simp] lemma curveIJ_a₄ : (curveIJ I J).a₄ = -27 * I :=
  shortCurve_a₄ _ _

@[simp] lemma curveIJ_a₆ : (curveIJ I J).a₆ = -27 * J :=
  shortCurve_a₆ _ _

/-- `E_{I,J}` is in the normal form `Y² = X³ + a₂X² + a₄X + a₆` for characteristic other than
`2`, which the `2`-descent API of `WeierstrassCurve.Affine` takes as an instance argument. -/
instance curveIJ_isCharNeTwoNF : (curveIJ I J).IsCharNeTwoNF :=
  ⟨curveIJ_a₁ I J, curveIJ_a₃ I J⟩

/-- A point lies on `E_{I,J}` exactly when `Y² = X³ - 27IX - 27J`. -/
@[simp] lemma curveIJ_equation_iff (x y : R) :
    (curveIJ I J).toAffine.Equation x y ↔ y ^ 2 = x ^ 3 - 27 * I * x - 27 * J := by
  rw [curveIJ_eq_shortCurve, shortCurve_equation_iff]
  ring_nf

/-- A ring hom carries `E_{I,J}` to `E_{f I, f J}`. -/
@[simp] lemma map_curveIJ (f : R →+* S) : (curveIJ I J).map f = curveIJ (f I) (f J) := by
  simp [curveIJ_eq_shortCurve, map_ofNat]

/-- The same statement for a base change; `simp` does not unfold `baseChange`, so `map_curveIJ`
never fires on this spelling by itself. -/
@[simp] lemma baseChange_curveIJ [Algebra R S] :
    (curveIJ I J).baseChange S = curveIJ (algebraMap R S I) (algebraMap R S J) :=
  map_curveIJ I J _

/-- The Jacobian curve `E⟨c₄, c₆⟩ : Y² = X³ - 27c₄X - 54c₆` is `E_{c₄, 2c₆}`. For the model
`(0, g)` of a binary quartic, with `c₄ = 2⁴I(g)` and `c₆ = 2⁵J(g)`, this is
`E⟨2⁴I, 2⁵J⟩ = E_{2⁴I, 2⁶J}`. -/
lemma jacobianCurve_eq_curveIJ (c₄ c₆ : R) : jacobianCurve c₄ c₆ = curveIJ c₄ (2 * c₆) := by
  rw [jacobianCurve_eq_shortCurve, curveIJ_eq_shortCurve, ← mul_assoc]
  norm_num

/-- The invariant `c₄` of `E_{I,J}` is `2⁴3⁴I`. -/
@[simp high] lemma curveIJ_c₄ : (curveIJ I J).c₄ = 2 ^ 4 * 3 ^ 4 * I := by
  rw [curveIJ_eq_shortCurve, c₄_of_isShortNF, shortCurve_a₄]
  ring

/-- The invariant `c₆` of `E_{I,J}` is `2⁵3⁶J`. -/
@[simp high] lemma curveIJ_c₆ : (curveIJ I J).c₆ = 2 ^ 5 * 3 ^ 6 * J := by
  rw [curveIJ_eq_shortCurve, c₆_of_isShortNF, shortCurve_a₆]
  ring

/-- The discriminant of `E_{I,J}` is `2⁴3⁹(4I³ - J²)`. -/
@[simp high] lemma curveIJ_Δ : (curveIJ I J).Δ = 2 ^ 4 * 3 ^ 9 * (4 * I ^ 3 - J ^ 2) := by
  rw [curveIJ_eq_shortCurve, Δ_of_isShortNF, shortCurve_a₄, shortCurve_a₆]
  ring

/-- **The discriminant of the Jacobian of a binary quartic.** At the invariants of a binary
quartic `g`, the discriminant of `E_{I(g),J(g)}` is `2⁴3¹²Δ(g)`, over every commutative ring. -/
theorem curveIJ_invI_invJ_Δ (g : BinaryQuartic R) :
    (curveIJ (invI g) (invJ g)).Δ = 2 ^ 4 * 3 ^ 12 * disc g := by
  rw [curveIJ_Δ, ← disc_relation]
  ring

/-- **Scaling.** The change of variables `⟨u, 0, 0, 0⟩`, that is `(X, Y) ↦ (u²X, u³Y)`, carries
`E_{I,J}` to `E_{u⁻⁴I, u⁻⁶J}`. Read backwards, `⟨u, 0, 0, 0⟩` carries `E_{u⁴I,u⁶J}` to
`E_{I,J}`. -/
@[simp] lemma smul_curveIJ (u : Rˣ) :
    (⟨u, 0, 0, 0⟩ : VariableChange R) • curveIJ I J = curveIJ (u⁻¹ ^ 4 * I) (u⁻¹ ^ 6 * J) := by
  simp only [curveIJ_eq_shortCurve, smul_shortCurve]
  congr 1 <;> ring

/-- **Isomorphism of the curves `E_{I,J}`.** Where `2` and `3` are non-zero-divisors, a change of
variables carries `E_{I,J}` to `E_{I',J'}` exactly when `(I, J) = (u⁴I', u⁶J')` for some unit `u`,
and the scaling `⟨u, 0, 0, 0⟩` is then one. -/
theorem exists_smul_curveIJ_eq_iff (h2 : IsRegular (2 : R)) (h3 : IsRegular (3 : R)) (I' J' : R) :
    (∃ C : VariableChange R, C • curveIJ I J = curveIJ I' J') ↔
      ∃ u : Rˣ, I = u ^ 4 * I' ∧ J = u ^ 6 * J' := by
  have h27 : IsLeftRegular (27 : R) := (show (3 : R) ^ 3 = 27 by norm_num) ▸ (h3.pow 3).left
  rw [curveIJ_eq_shortCurve, curveIJ_eq_shortCurve, exists_smul_shortCurve_eq_iff _ _ h2 h3]
  refine exists_congr fun u ↦ and_congr ⟨fun h ↦ h27 ?_, fun h ↦ by rw [h]; ring⟩
    ⟨fun h ↦ h27 ?_, fun h ↦ by rw [h]; ring⟩
  · linear_combination -h
  · linear_combination -h

/-- **Ellipticity.** Where `2` and `3` are units, `E_{I,J}` is elliptic exactly when `4I³ - J²`
is a unit. -/
theorem isElliptic_curveIJ_iff_isUnit (h2 : IsUnit (2 : R)) (h3 : IsUnit (3 : R)) :
    (curveIJ I J).IsElliptic ↔ IsUnit (4 * I ^ 3 - J ^ 2) := by
  rw [isElliptic_iff, curveIJ_Δ, IsUnit.mul_iff]
  exact and_iff_right ((h2.pow 4).mul (h3.pow 9))

section Field

variable {K : Type*} [Field K]

/-- **Ellipticity over a field.** Over a field of characteristic other than `2` and `3`, `E_{I,J}`
is elliptic exactly when `4I³ ≠ J²`. -/
theorem isElliptic_curveIJ_iff [NeZero (2 : K)] [NeZero (3 : K)] (I J : K) :
    (curveIJ I J).IsElliptic ↔ 4 * I ^ 3 ≠ J ^ 2 := by
  rw [isElliptic_curveIJ_iff_isUnit I J (isUnit_iff_ne_zero.2 two_ne_zero)
    (isUnit_iff_ne_zero.2 three_ne_zero), isUnit_iff_ne_zero, sub_ne_zero]

/-- Over a field of characteristic other than `2` and `3`, `E_{I,J}` is elliptic as soon as
`4I³ - J² ≠ 0`. -/
instance curveIJ_isElliptic [NeZero (2 : K)] [NeZero (3 : K)] (I J : K)
    [NeZero (4 * I ^ 3 - J ^ 2)] : (curveIJ I J).IsElliptic :=
  (isElliptic_curveIJ_iff I J).2 (sub_ne_zero.1 (NeZero.ne _))

/-- **Ellipticity of the Jacobian of a binary quartic.** Over a field of characteristic other than
`2` and `3`, `E_{I(g),J(g)}` is elliptic exactly when `Δ(g) ≠ 0`. -/
theorem isElliptic_curveIJ_invI_invJ_iff [NeZero (2 : K)] [NeZero (3 : K)]
    (g : BinaryQuartic K) : (curveIJ (invI g) (invJ g)).IsElliptic ↔ disc g ≠ 0 := by
  rw [isElliptic_iff, curveIJ_invI_invJ_Δ, isUnit_iff_ne_zero]
  simp [two_ne_zero, three_ne_zero]

/-- **The `j`-invariant of `E_{I,J}`** is `6912I³/(4I³ - J²)`. No hypothesis on the characteristic
is needed: an elliptic `E_{I,J}` has `2⁴3⁹(4I³ - J²) ≠ 0`. -/
theorem curveIJ_j (I J : K) [(curveIJ I J).IsElliptic] :
    (curveIJ I J).j = 6912 * I ^ 3 / (4 * I ^ 3 - J ^ 2) := by
  have hΔ := (isUnit_Δ (curveIJ I J)).ne_zero
  rw [curveIJ_Δ] at hΔ
  rw [j_eq, curveIJ_Δ, curveIJ_c₄, inv_mul_eq_div, div_eq_div_iff hΔ (right_ne_zero_of_mul hΔ)]
  ring

/-- **The `j`-invariant of the Jacobian of a binary quartic** is `256I³/Δ(g)`. -/
theorem curveIJ_invI_invJ_j (g : BinaryQuartic K) [(curveIJ (invI g) (invJ g)).IsElliptic] :
    (curveIJ (invI g) (invJ g)).j = 256 * invI g ^ 3 / disc g := by
  have hΔ := (isUnit_Δ (curveIJ (invI g) (invJ g))).ne_zero
  rw [curveIJ_invI_invJ_Δ] at hΔ
  have h3 : (3 : K) ≠ 0 := fun h3 ↦ hΔ (by simp [h3])
  have h27 : 4 * invI g ^ 3 - invJ g ^ 2 ≠ 0 := by
    rw [← disc_relation, show (27 : K) = 3 ^ 3 by norm_num]
    exact mul_ne_zero (pow_ne_zero 3 h3) (right_ne_zero_of_mul hΔ)
  rw [curveIJ_j, div_eq_div_iff h27 (right_ne_zero_of_mul hΔ), ← disc_relation]
  ring

/-- `j - 1728` for the Jacobian of a binary quartic is `64J²/Δ(g)`. -/
theorem curveIJ_invI_invJ_j_sub_1728 (g : BinaryQuartic K)
    [(curveIJ (invI g) (invJ g)).IsElliptic] :
    (curveIJ (invI g) (invJ g)).j - 1728 = 64 * invJ g ^ 2 / disc g := by
  have hΔ := (isUnit_Δ (curveIJ (invI g) (invJ g))).ne_zero
  rw [curveIJ_invI_invJ_Δ] at hΔ
  rw [curveIJ_invI_invJ_j, eq_div_iff (right_ne_zero_of_mul hΔ), sub_mul,
    div_mul_cancel₀ _ (right_ne_zero_of_mul hΔ)]
  linear_combination (-64) * disc_relation g

end Field

end TauCeti.BinaryQuartic
