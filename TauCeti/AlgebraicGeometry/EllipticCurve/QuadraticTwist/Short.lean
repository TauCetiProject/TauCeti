/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.NormalForms
public import TauCeti.AlgebraicGeometry.EllipticCurve.QuadraticTwist.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.ShortWeierstrass
public import TauCeti.FieldTheory.SquareClassGroup.Basic
public import TauCeti.NumberTheory.BinaryQuartic.CurveIJ

/-!
# Quadratic twists of a short Weierstrass curve by square classes

For `E : y² = x³ + Ax + B` and a unit `u`, the quadratic twist of `E` by `u` is the curve
`uy² = x³ + Ax + B`, whose short model is `y² = x³ + u²Ax + u³B`, that is
`shortCurve (u ^ 2 * A) (u ^ 3 * B)`. Replacing `u` by `us²` changes this model by the scaling
`(x, y) ↦ (s²x, s³y)`, so its isomorphism class depends only on the square class of `u`. This
file packages that observation as a map from the square-class group `Kˣ ⧸ (Kˣ)²` to the
isomorphism classes of Weierstrass curves over `K`, compares the short model with the twists
`WeierstrassCurve.quadraticTwistOf` and `WeierstrassCurve.quadraticTwist`, and computes the
fibres of the map: in characteristic other than `2` and `3`, when `B ≠ 0` (so `j ≠ 1728`) it is
injective; in characteristic other than `2`, when `B = 0` and `A ≠ 0`, the classes `t` and
`t + [-1]` have the same image and no others do.

This is the twist map of the quadratic twist family of an elliptic curve, in which twists are
indexed by square classes and ordered by the square-class height.

## Main definitions

* `WeierstrassCurve.twistClass A B`: the map `Kˣ ⧸ (Kˣ)² → {Weierstrass curves over K} / ≅`
  sending the class of `u` to the class of `y² = x³ + u²Ax + u³B`.

## Main results

* `WeierstrassCurve.smul_shortCurve_mul_sq`: the model at `us²` is carried to the model at `u` by
  the scaling with factor `s`.
* `WeierstrassCurve.Δ_shortCurve_pow_mul`, `WeierstrassCurve.isElliptic_shortCurve_pow_mul` and
  `WeierstrassCurve.j_shortCurve_pow_mul`: the model at a unit `u` has discriminant `u⁶Δ(E)`, is
  elliptic when `E` is, and has the same `j`-invariant;
  `WeierstrassCurve.isUnit_of_isElliptic_shortCurve_pow_mul`: conversely, `u` is a unit when the
  model at `u` is elliptic.
* `WeierstrassCurve.quadraticTwistOf_zero_shortCurve`: the twist of `shortCurve A B` by the
  parameters `(0, n)` is the model at `-4n`.
* `WeierstrassCurve.exists_smul_quadraticTwistOf_zero_neg_eq_shortCurve` and
  `WeierstrassCurve.exists_smul_quadraticTwist_eq_shortCurve`: the twist by `(0, -u)` when `2` is
  a unit, and the twist by a separable quadratic extension `K(√u)`, are isomorphic to the model
  at `u`.
* `WeierstrassCurve.twistClass_squareClass` and `WeierstrassCurve.twistClass_zero`: the value of
  the twist map at the class of `u`, and at the trivial class;
  `WeierstrassCurve.twistClass_squareClass_eq_iff` reads equality of values as a change of
  variables between the short models, and
  `WeierstrassCurve.exists_scale_of_twistClass_squareClass_eq` as a scaling of their coefficients.
* `WeierstrassCurve.twistClass_injective`: in characteristic other than `2` and `3`, the twist map
  is injective when `B ≠ 0`.
* `WeierstrassCurve.twistClass_eq_twistClass_iff_of_a₆_eq_zero`: in characteristic other than `2`,
  for `y² = x³ + Ax` with `A ≠ 0` two classes have isomorphic twists exactly when they are equal
  or differ by the class of `-1`; `WeierstrassCurve.twistClass_add_squareClass_neg_one` is the
  identity behind the second case.
* `WeierstrassCurve.quadraticTwistOf_zero_jacobianCurve`,
  `WeierstrassCurve.exists_smul_quadraticTwistOf_zero_neg_eq_jacobianCurve` and
  `WeierstrassCurve.exists_smul_quadraticTwist_eq_jacobianCurve`: the quadratic twist of the
  Jacobian curve `E⟨c₄, c₆⟩ : Y² = X³ - 27c₄X - 54c₆` by `l` is `E⟨l²c₄, l³c₆⟩`, and likewise
  (`TauCeti.BinaryQuartic.quadraticTwistOf_zero_curveIJ`,
  `TauCeti.BinaryQuartic.exists_smul_quadraticTwistOf_zero_neg_eq_curveIJ` and
  `TauCeti.BinaryQuartic.exists_smul_quadraticTwist_eq_curveIJ`) the twist of
  `E_{I,J} : Y² = X³ - 27IX - 27J` by `l` is `E_{l²I, l³J}`.

## References

* [J. H. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], X.5.4
* M. Bhargava, Z. Klagsbrun, R. J. Lemke Oliver and A. Shnidman, *Three-isogeny Selmer groups
  and ranks of abelian varieties in quadratic twist families over a number field*, §2
-/

public section

namespace WeierstrassCurve

section CommRing

variable {R : Type*} [CommRing R] (A B : R)

/-- The scaling `(x, y) ↦ (s²x, s³y)` carries the short model `y² = x³ + (us²)²Ax + (us²)³B` of the
twist by `us²` to the short model `y² = x³ + u²Ax + u³B` of the twist by `u`. So the isomorphism
class of the model depends only on the square class of `u`. -/
theorem smul_shortCurve_mul_sq (u : R) (s : Rˣ) :
    (⟨s, 0, 0, 0⟩ : VariableChange R) •
        shortCurve ((u * (s : R) ^ 2) ^ 2 * A) ((u * (s : R) ^ 2) ^ 3 * B) =
      shortCurve (u ^ 2 * A) (u ^ 3 * B) := by
  have h4 : ((s⁻¹ : Rˣ) : R) ^ 4 * (s : R) ^ 4 = 1 := by rw [← mul_pow, s.inv_mul, one_pow]
  have h6 : ((s⁻¹ : Rˣ) : R) ^ 6 * (s : R) ^ 6 = 1 := by rw [← mul_pow, s.inv_mul, one_pow]
  rw [smul_shortCurve]
  congr 1
  · linear_combination u ^ 2 * A * h4
  · linear_combination u ^ 3 * B * h6

/-- The discriminant of the short model `y² = x³ + u²Ax + u³B` of the twist by `u` is `u⁶` times
the discriminant of `y² = x³ + Ax + B`. -/
theorem Δ_shortCurve_pow_mul (u : R) :
    (shortCurve (u ^ 2 * A) (u ^ 3 * B)).Δ = u ^ 6 * (shortCurve A B).Δ := by
  simp only [Δ_of_isShortNF, shortCurve_a₄, shortCurve_a₆]
  ring

/-- The short model of the twist of an elliptic curve by a unit is elliptic. -/
theorem isElliptic_shortCurve_pow_mul [(shortCurve A B).IsElliptic] {u : R} (hu : IsUnit u) :
    (shortCurve (u ^ 2 * A) (u ^ 3 * B)).IsElliptic := by
  rw [isElliptic_iff, Δ_shortCurve_pow_mul]
  exact (hu.pow 6).mul (shortCurve A B).isUnit_Δ

/-- Conversely, if the short model `y² = x³ + u²Ax + u³B` is elliptic then `u` is a unit, since
its discriminant `u⁶Δ(E)` is a unit. -/
theorem isUnit_of_isElliptic_shortCurve_pow_mul {u : R}
    [(shortCurve (u ^ 2 * A) (u ^ 3 * B)).IsElliptic] : IsUnit u := by
  have := (shortCurve (u ^ 2 * A) (u ^ 3 * B)).isUnit_Δ
  rw [Δ_shortCurve_pow_mul] at this
  exact (isUnit_pow_iff (by norm_num)).mp (isUnit_of_mul_isUnit_left this)

/-- **The twist of `shortCurve A B` by parameters `(0, n)`** — the trace and norm of a square root
of `-n` — is the short model at `-4n`: the twist parameter's discriminant `D = 0² - 4n` scales
`a₄` by `D²` and `a₆` by `D³`. -/
theorem quadraticTwistOf_zero_shortCurve (n : R) :
    (shortCurve A B).quadraticTwistOf 0 n =
      shortCurve ((-4 * n) ^ 2 * A) ((-4 * n) ^ 3 * B) := by
  ext <;> simp

/-- When `2` is a unit, the twist of `shortCurve A B` by the parameters `(0, -u)` of a square root
of `u` is isomorphic to the short model `y² = x³ + u²Ax + u³B`: it is the model at `4u = u·2²`. -/
theorem exists_smul_quadraticTwistOf_zero_neg_eq_shortCurve (h2 : IsUnit (2 : R)) (u : R) :
    ∃ C : VariableChange R,
      C • (shortCurve A B).quadraticTwistOf 0 (-u) = shortCurve (u ^ 2 * A) (u ^ 3 * B) := by
  obtain ⟨s, hs⟩ := h2
  refine ⟨⟨s, 0, 0, 0⟩, ?_⟩
  rw [quadraticTwistOf_zero_shortCurve, ← smul_shortCurve_mul_sq A B u s, hs]
  congr 2 <;> ring

end CommRing

section Field

variable {K : Type*} [Field K] (A B : K)

/-- The `j`-invariant of the short model of the twist of an elliptic curve by `u ≠ 0` is the
`j`-invariant of the curve. -/
theorem j_shortCurve_pow_mul [(shortCurve A B).IsElliptic] {u : K} (hu : u ≠ 0)
    [(shortCurve (u ^ 2 * A) (u ^ 3 * B)).IsElliptic] :
    (shortCurve (u ^ 2 * A) (u ^ 3 * B)).j = (shortCurve A B).j := by
  rw [j_of_isShortNF, j_of_isShortNF]
  simp only [shortCurve_a₄, shortCurve_a₆]
  rw [show 6912 * (u ^ 2 * A) ^ 3 = u ^ 6 * (6912 * A ^ 3) by ring,
    show 4 * (u ^ 2 * A) ^ 3 + 27 * (u ^ 3 * B) ^ 2 = u ^ 6 * (4 * A ^ 3 + 27 * B ^ 2) by ring,
    mul_div_mul_left _ _ (pow_ne_zero 6 hu)]

/-- **The twist by a quadratic extension `K(√u)`.** If `θ ∉ K` is a square root of `u` in a
separable quadratic extension `L/K`, the quadratic twist of `y² = x³ + Ax + B` by `L` is isomorphic
over `K` to the short model `y² = x³ + u²Ax + u³B`. No assumption on the characteristic is needed:
in characteristic `2` a square root generates an inseparable extension, so no such `θ` exists. -/
theorem exists_smul_quadraticTwist_eq_shortCurve {L : Type*} [Field L] [Algebra K L]
    [Algebra.IsQuadraticExtension K L] [Algebra.IsSeparable K L] {u : K} {θ : L}
    (hθ : θ ∉ Set.range (algebraMap K L)) (hθu : θ ^ 2 = algebraMap K L u) :
    ∃ C : VariableChange K,
      C • (shortCurve A B).quadraticTwist L = shortCurve (u ^ 2 * A) (u ^ 3 * B) := by
  have htr := Algebra.IsQuadraticExtension.trace_eq_zero_of_sq_eq hθ hθu
  have hnorm := Algebra.IsQuadraticExtension.norm_eq_neg_of_sq_eq hθ hθu
  -- The discriminant `0² - 4(-u) = 4u` of `θ` is nonzero, so `2 ≠ 0`.
  have h2 : (2 : K) ≠ 0 := by
    have hD := Algebra.IsQuadraticExtension.discrim_ne_zero K L hθ
    rw [htr, hnorm] at hD
    exact fun h ↦ hD (by linear_combination (2 * u) * h)
  obtain ⟨C₁, hC₁⟩ := (shortCurve A B).exists_smul_quadraticTwist_eq hθ
  rw [htr, hnorm] at hC₁
  obtain ⟨C₂, hC₂⟩ :=
    exists_smul_quadraticTwistOf_zero_neg_eq_shortCurve A B (isUnit_iff_ne_zero.mpr h2) u
  exact ⟨C₂ * C₁, by rw [mul_smul, hC₁, hC₂]⟩

open TauCeti

/-- **The quadratic twist map** of `E : y² = x³ + Ax + B`, from the square-class group
`Kˣ ⧸ (Kˣ)²` to the isomorphism classes of Weierstrass curves over `K`: the class of `u` goes to
the class of `y² = x³ + u²Ax + u³B`, the short model of the twist `uy² = x³ + Ax + B`. It is well
defined by `smul_shortCurve_mul_sq` (`twistClass_squareClass`). -/
noncomputable def twistClass :
    SquareClassGroup K → MulAction.orbitRel.Quotient (VariableChange K) (WeierstrassCurve K) :=
  Quotient.lift
    (fun x : Additive Kˣ ↦ Quotient.mk'' <|
      shortCurve (((x.toMul : Kˣ) : K) ^ 2 * A) (((x.toMul : Kˣ) : K) ^ 3 * B))
    fun x y hxy ↦ by
      have hxy : -x + y ∈ (Subgroup.square Kˣ).toAddSubgroup :=
        QuotientAddGroup.leftRel_apply.mp hxy
      rw [Additive.mem_toAddSubgroup, Subgroup.mem_square] at hxy
      obtain ⟨r, hr⟩ := hxy
      have hy : ((y.toMul : Kˣ) : K) = (x.toMul : K) * (r : K) ^ 2 := by
        have : y.toMul = x.toMul * (r * r) := by rw [← hr]; simp
        rw [this]
        push_cast
        ring
      refine Quotient.sound ⟨⟨r, 0, 0, 0⟩, ?_⟩
      rw [hy]
      exact smul_shortCurve_mul_sq A B _ r

/-- The twist map at the class of `u` is the class of the short model `y² = x³ + u²Ax + u³B`. -/
@[simp]
theorem twistClass_squareClass (u : Kˣ) :
    twistClass A B (squareClass u) =
      Quotient.mk'' (shortCurve ((u : K) ^ 2 * A) ((u : K) ^ 3 * B)) := by
  -- `squareClass u` is the quotient class of `Additive.ofMul u`, on which `Quotient.lift`
  -- computes by definition.
  rw [squareClass_def]
  rfl

/-- The twist map sends the trivial class to the class of `y² = x³ + Ax + B` itself. -/
@[simp]
theorem twistClass_zero : twistClass A B 0 = Quotient.mk'' (shortCurve A B) := by
  rw [← squareClass_one, twistClass_squareClass]
  simp

/-- Two units have isomorphic twists exactly when a change of variables carries the short model
of one to that of the other. -/
theorem twistClass_squareClass_eq_iff (u v : Kˣ) :
    twistClass A B (squareClass u) = twistClass A B (squareClass v) ↔
      ∃ C : VariableChange K, C • shortCurve ((v : K) ^ 2 * A) ((v : K) ^ 3 * B) =
        shortCurve ((u : K) ^ 2 * A) ((u : K) ^ 3 * B) := by
  rw [twistClass_squareClass, twistClass_squareClass, Quotient.eq'', MulAction.orbitRel_apply,
    MulAction.mem_orbit_iff]

/-- **Isomorphic twists differ by a scaling.** If the twists by `u` and `v` are isomorphic, then
in characteristic other than `2` some unit `c` satisfies `c⁴v²A = u²A`, and when also `3 ≠ 0`,
`c⁶v³B = u³B`. -/
theorem exists_scale_of_twistClass_squareClass_eq (h2 : (2 : K) ≠ 0) {u v : Kˣ}
    (h : twistClass A B (squareClass u) = twistClass A B (squareClass v)) :
    ∃ c : Kˣ, (c : K) ^ 4 * v ^ 2 * A = u ^ 2 * A ∧
      ((3 : K) ≠ 0 → (c : K) ^ 6 * v ^ 3 * B = u ^ 3 * B) := by
  obtain ⟨C, hC⟩ := (twistClass_squareClass_eq_iff A B u v).mp h
  have : (C • shortCurve ((v : K) ^ 2 * A) ((v : K) ^ 3 * B)).IsShortNF := hC ▸ inferInstance
  have h2 := isRegular_iff_ne_zero.mpr h2
  refine ⟨C.u⁻¹, ?_, fun h3 ↦ ?_⟩
  · have h4 := congrArg a₄ hC
    rw [variableChange_a₄_of_isShortNF _ _ h2, shortCurve_a₄, shortCurve_a₄] at h4
    linear_combination h4
  · have h6 := congrArg a₆ hC
    rw [variableChange_a₆_of_isShortNF _ _ h2 (isRegular_iff_ne_zero.mpr h3), shortCurve_a₆,
      shortCurve_a₆] at h6
    linear_combination h6

/-- **The twist map is injective when `B ≠ 0`**, in characteristic other than `2` and `3`: if
`j ≠ 1728`, twists by distinct square classes are not isomorphic over `K`. -/
theorem twistClass_injective (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (hB : B ≠ 0) :
    Function.Injective (twistClass A B) := by
  intro s t hst
  obtain ⟨u, rfl⟩ : ∃ u, squareClass u = s := ⟨_, squareClass_toMul_out s⟩
  obtain ⟨v, rfl⟩ : ∃ v, squareClass v = t := ⟨_, squareClass_toMul_out t⟩
  obtain ⟨c, -, h6⟩ := exists_scale_of_twistClass_squareClass_eq A B h2 hst
  have hc : (c : K) ≠ 0 := c.ne_zero
  have hu : (u : K) ≠ 0 := u.ne_zero
  have hv : (v : K) ≠ 0 := v.ne_zero
  -- The scaling gives `c⁶v³B = u³B`, so `(uv)³ = (cv)⁶`, and `x = (uv)² / (cv)³` is a square
  -- root of `uv`.
  have key : ((u : K) * v) ^ 3 = (c * v) ^ 6 := by
    have := mul_right_cancel₀ hB (h6 h3)
    linear_combination (-(v : K) ^ 3) * this
  have hx : ((u : K) * v) ^ 2 / (c * v) ^ 3 ≠ 0 := by positivity
  rw [squareClass_eq_iff_isSquare_mul]
  refine ⟨Units.mk0 _ hx, Units.ext ?_⟩
  simp only [Units.val_mul, Units.val_mk0]
  rw [div_mul_div_comm, eq_div_iff (by positivity)]
  linear_combination (-((u : K) * v)) * key

/-- For `y² = x³ + Ax`, the twists by `u` and `-u` are the same curve, so the twist map takes the
same value at `t` and `t + [-1]`. -/
@[simp]
theorem twistClass_add_squareClass_neg_one (t : SquareClassGroup K) :
    twistClass A 0 (t + squareClass (-1)) = twistClass A 0 t := by
  rw [← squareClass_toMul_out t, ← squareClass_mul, twistClass_squareClass,
    twistClass_squareClass]
  simp

/-- **The fibres of the twist map of `y² = x³ + Ax`**, in characteristic other than `2` and for
`A ≠ 0` (so `j = 1728`): two square classes have isomorphic twists exactly when they are equal or
differ by the class of `-1`. When `-1` is not a square these are two distinct classes, so every
fibre of the twist map has two elements. -/
theorem twistClass_eq_twistClass_iff_of_a₆_eq_zero (h2 : (2 : K) ≠ 0) (hA : A ≠ 0)
    (hB : B = 0) {s t : SquareClassGroup K} :
    twistClass A B s = twistClass A B t ↔ s = t ∨ s = t + squareClass (-1) := by
  subst hB
  refine ⟨fun hst ↦ ?_, ?_⟩
  · obtain ⟨u, rfl⟩ : ∃ u, squareClass u = s := ⟨_, squareClass_toMul_out s⟩
    obtain ⟨v, rfl⟩ : ∃ v, squareClass v = t := ⟨_, squareClass_toMul_out t⟩
    obtain ⟨c, h4, -⟩ := exists_scale_of_twistClass_squareClass_eq A 0 h2 hst
    -- `(uv)² = ((cv)²)²`, so `uv = ±(cv)²`.
    have key : ((u : K) * v) ^ 2 = (((c : K) * v) ^ 2) ^ 2 := by
      have := mul_right_cancel₀ hA h4
      linear_combination (-(v : K) ^ 2) * this
    have hcv : (c : K) * v ≠ 0 := mul_ne_zero c.ne_zero v.ne_zero
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp key with h | h
    · refine .inl ((squareClass_eq_iff_isSquare_mul u v).mpr ⟨Units.mk0 _ hcv, Units.ext ?_⟩)
      simp only [Units.val_mul, Units.val_mk0, h]
      ring
    · refine .inr ?_
      rw [← squareClass_mul, squareClass_eq_iff_isSquare_mul]
      refine ⟨Units.mk0 _ hcv, Units.ext ?_⟩
      simp only [Units.val_mul, Units.val_mk0, Units.val_neg, Units.val_one]
      linear_combination -h
  · rintro (rfl | rfl)
    · rfl
    · exact twistClass_add_squareClass_neg_one A t

end Field

/-! ### Twists of the curves `E⟨c₄, c₆⟩` and `E_{I,J}`

Both curves are short, so the twist by `l` of each is read off from the short model
`y² = x³ + l²Ax + l³B`: it scales `(c₄, c₆)`, or `(I, J)`, by `(l², l³)`. -/

section JacobianCurve

section CommRing

variable {R : Type*} [CommRing R] (c₄ c₆ : R)

/-- The twist of `E⟨c₄, c₆⟩` by the parameters `(0, n)` of a square root of `-n` is
`E⟨(-4n)²c₄, (-4n)³c₆⟩`. -/
theorem quadraticTwistOf_zero_jacobianCurve (n : R) :
    (jacobianCurve c₄ c₆).quadraticTwistOf 0 n =
      jacobianCurve ((-4 * n) ^ 2 * c₄) ((-4 * n) ^ 3 * c₆) := by
  rw [jacobianCurve_eq_shortCurve, quadraticTwistOf_zero_shortCurve, jacobianCurve_eq_shortCurve]
  congr 1 <;> ring

/-- **The twist of `E⟨c₄, c₆⟩` by `l`.** When `2` is a unit, the twist of `E⟨c₄, c₆⟩` by the
parameters `(0, -l)` of a square root of `l` is isomorphic to `E⟨l²c₄, l³c₆⟩`. -/
theorem exists_smul_quadraticTwistOf_zero_neg_eq_jacobianCurve (h2 : IsUnit (2 : R)) (l : R) :
    ∃ C : VariableChange R,
      C • (jacobianCurve c₄ c₆).quadraticTwistOf 0 (-l) =
        jacobianCurve (l ^ 2 * c₄) (l ^ 3 * c₆) := by
  obtain ⟨C, hC⟩ :=
    exists_smul_quadraticTwistOf_zero_neg_eq_shortCurve (-27 * c₄) (-54 * c₆) h2 l
  refine ⟨C, ?_⟩
  rw [jacobianCurve_eq_shortCurve, hC, jacobianCurve_eq_shortCurve]
  congr 1 <;> ring

end CommRing

/-- **The twist of `E⟨c₄, c₆⟩` by a quadratic extension `K(√l)`.** If `θ ∉ K` is a square root of
`l` in a separable quadratic extension `L/K`, the quadratic twist of `E⟨c₄, c₆⟩` by `L` is
isomorphic over `K` to `E⟨l²c₄, l³c₆⟩`. -/
theorem exists_smul_quadraticTwist_eq_jacobianCurve {K L : Type*} [Field K] [Field L]
    [Algebra K L] [Algebra.IsQuadraticExtension K L] [Algebra.IsSeparable K L] (c₄ c₆ : K)
    {l : K} {θ : L} (hθ : θ ∉ Set.range (algebraMap K L)) (hθl : θ ^ 2 = algebraMap K L l) :
    ∃ C : VariableChange K,
      C • (jacobianCurve c₄ c₆).quadraticTwist L = jacobianCurve (l ^ 2 * c₄) (l ^ 3 * c₆) := by
  obtain ⟨C, hC⟩ := exists_smul_quadraticTwist_eq_shortCurve (-27 * c₄) (-54 * c₆) hθ hθl
  refine ⟨C, ?_⟩
  rw [jacobianCurve_eq_shortCurve, hC, jacobianCurve_eq_shortCurve]
  congr 1 <;> ring

end JacobianCurve

end WeierstrassCurve

namespace TauCeti.BinaryQuartic

open WeierstrassCurve

section CommRing

variable {R : Type*} [CommRing R] (I J : R)

/-- The twist of `E_{I,J}` by the parameters `(0, n)` of a square root of `-n` is
`E_{(-4n)²I, (-4n)³J}`. -/
theorem quadraticTwistOf_zero_curveIJ (n : R) :
    (curveIJ I J).quadraticTwistOf 0 n = curveIJ ((-4 * n) ^ 2 * I) ((-4 * n) ^ 3 * J) := by
  rw [curveIJ_eq_shortCurve, quadraticTwistOf_zero_shortCurve, curveIJ_eq_shortCurve]
  congr 1 <;> ring

/-- **The twist of `E_{I,J}` by `l`.** When `2` is a unit, the twist of `E_{I,J}` by the
parameters `(0, -l)` of a square root of `l` is isomorphic to `E_{l²I, l³J}`. -/
theorem exists_smul_quadraticTwistOf_zero_neg_eq_curveIJ (h2 : IsUnit (2 : R)) (l : R) :
    ∃ C : VariableChange R,
      C • (curveIJ I J).quadraticTwistOf 0 (-l) = curveIJ (l ^ 2 * I) (l ^ 3 * J) := by
  obtain ⟨C, hC⟩ :=
    exists_smul_quadraticTwistOf_zero_neg_eq_shortCurve (-27 * I) (-27 * J) h2 l
  refine ⟨C, ?_⟩
  rw [curveIJ_eq_shortCurve, hC, curveIJ_eq_shortCurve]
  congr 1 <;> ring

end CommRing

/-- **The twist of `E_{I,J}` by a quadratic extension `K(√l)`.** If `θ ∉ K` is a square root of
`l` in a separable quadratic extension `L/K`, the quadratic twist of `E_{I,J}` by `L` is
isomorphic over `K` to `E_{l²I, l³J}`. -/
theorem exists_smul_quadraticTwist_eq_curveIJ {K L : Type*} [Field K] [Field L] [Algebra K L]
    [Algebra.IsQuadraticExtension K L] [Algebra.IsSeparable K L] (I J : K) {l : K} {θ : L}
    (hθ : θ ∉ Set.range (algebraMap K L)) (hθl : θ ^ 2 = algebraMap K L l) :
    ∃ C : VariableChange K,
      C • (curveIJ I J).quadraticTwist L = curveIJ (l ^ 2 * I) (l ^ 3 * J) := by
  obtain ⟨C, hC⟩ := exists_smul_quadraticTwist_eq_shortCurve (-27 * I) (-27 * J) hθ hθl
  refine ⟨C, ?_⟩
  rw [curveIJ_eq_shortCurve, hC, curveIJ_eq_shortCurve]
  congr 1 <;> ring

end TauCeti.BinaryQuartic
