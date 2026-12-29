/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.KloostermanSum.LSeries
import Mathlib.RingTheory.Polynomial.SmallDegreeVieta
import TauCeti.Algebra.Group.AddChar.Basic
import TauCeti.Algebra.Polynomial.Degree.Operations
import TauCeti.Analysis.Complex.Basic
import TauCeti.Analysis.Real.Sqrt
import TauCeti.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Arccos
import TauCeti.NumberTheory.KloostermanSum.WeilBound

/-!
# Kloosterman angles over finite fields

Let `ψ` be a nontrivial complex additive character of a finite field `F` of order `q`.
Write `K(a, b) = ∑_{x ∈ Fˣ} ψ(a x + b x⁻¹)`. For `a, b` not both zero, there is a unique
`θ ∈ [0, π]` such that

  `K(a, b) = -2 √q cos θ`.

For nonzero `a` and `b`, the Kloosterman polynomial is `1 + K(a, b) T + q T²`.
The minus sign in the angle convention gives the two reciprocal roots with sum `-K(a, b)` as
`ω = √q exp(iθ)` and `conj ω = √q exp(-iθ)`. When exactly one frequency vanishes,
the polynomial has degree one. The interpretation by two roots requires both to be nonzero.

Over a degree-`n` extension `E/F`, take the additive character `ψ ∘ Tr_{E/F}` and the images
of the two nonzero frequencies. The sum becomes `-2 (√q)^n cos(nθ)`. Its angle is
`arccos (cos (nθ))`, since `nθ` can leave the interval `[0, π]`.

## Main results

* `AddChar.kloostermanAngle` and `TauCeti.kloostermanAngle_eq_iff` give the angle and its
  characterization by the untwisted sum.
* `TauCeti.lSeries_kloostermanWeight_one_eq_mul` factors the series using
  `AddChar.kloostermanRoot` and its conjugate.
* `TauCeti.sq_add_kloostermanSum_one_mul_add_card_eq_zero_iff` identifies every reciprocal
  root. For the two roots in either order,
  `TauCeti.pair_eq_of_add_eq_neg_kloostermanSum_one` identifies the pair with multiplicity.
  The chosen root has argument `θ` by `AddChar.arg_kloostermanRoot`. Its conjugate has
  argument `-θ` modulo `2π` by `Complex.arg_conj_coe_angle`.
* `TauCeti.pair_kloostermanRoot_liftTrace` and `TauCeti.pair_arg_kloostermanRoot_liftTrace`
  describe the roots and their arguments after extension, without choosing an ordering.
* `TauCeti.kloostermanSum_one_liftTrace_eq` and `TauCeti.kloostermanAngle_liftTrace`
  give the sum and its angle over an extension.

## References

* R. Lidl and H. Niederreiter, *Finite Fields*, 2nd ed., Cambridge University Press, 1997,
  Chapter 5, §5.5, for the relation `K_n = -(ω₁ ^ n + ω₂ ^ n)` between the sum `K_n` over the
  degree-`n` extension and the reciprocal roots `ω₁, ω₂`, formalized as
  `TauCeti.kloostermanSum_lift`.
* A. Weil, *On some exponential sums*, Proc. Nat. Acad. Sci. USA 34 (1948), 204–207,
  for the bound `|K(a, b)| ≤ 2 √q`, formalized as `TauCeti.norm_kloostermanSum_one_le`.
* H. Iwaniec and E. Kowalski, *Analytic Number Theory*, AMS Colloquium Publications 53,
  2004, §11.7, Theorem 11.11, for the same bound over a prime field.
-/

public section

open scoped ComplexConjugate Real

namespace AddChar

open TauCeti

variable {R : Type*} [CommRing R] [Finite R]

/-- The Kloosterman angle is the arccosine of the normalized negative real part of the
untwisted sum. This defines an angle over any finite commutative ring. Over a finite field,
for nontrivial `ψ` and frequencies not both zero, its cosine recovers the normalized value. -/
noncomputable def kloostermanAngle (ψ : AddChar R ℂ) (a b : R) : ℝ :=
  Real.arccos (-(kloostermanSum 1 ψ a b).re / (2 * √(Nat.card R)))

/-- The arccosine formula for the Kloosterman angle. -/
theorem kloostermanAngle_def (ψ : AddChar R ℂ) (a b : R) :
    ψ.kloostermanAngle a b =
      Real.arccos (-(kloostermanSum 1 ψ a b).re / (2 * √(Nat.card R))) :=
  (rfl)

/-- The Kloosterman angle is nonnegative. -/
@[simp]
theorem kloostermanAngle_nonneg (ψ : AddChar R ℂ) (a b : R) :
    0 ≤ ψ.kloostermanAngle a b := by
  rw [kloostermanAngle_def]
  exact Real.arccos_nonneg _

/-- The Kloosterman angle is at most `π`. -/
@[simp]
theorem kloostermanAngle_le_pi (ψ : AddChar R ℂ) (a b : R) :
    ψ.kloostermanAngle a b ≤ π := by
  rw [kloostermanAngle_def]
  exact Real.arccos_le_pi _

/-- The Kloosterman angle always lies in the closed interval `[0, π]`. -/
theorem kloostermanAngle_mem_Icc (ψ : AddChar R ℂ) (a b : R) :
    ψ.kloostermanAngle a b ∈ Set.Icc 0 π :=
  ⟨ψ.kloostermanAngle_nonneg a b, ψ.kloostermanAngle_le_pi a b⟩

/-- A value of the untwisted sum in the form `-2 √q x` determines the angle as
`arccos x`. In particular `x` may be the cosine of an angle outside `[0, π]`. -/
theorem kloostermanAngle_eq_arccos_of_kloostermanSum_one_eq (ψ : AddChar R ℂ) {a b : R}
    {x : ℝ} (h : kloostermanSum 1 ψ a b = ↑(-(2 * √(Nat.card R)) * x)) :
    ψ.kloostermanAngle a b = Real.arccos x := by
  have := Nat.card_pos (α := R)
  rw [kloostermanAngle_def, h, Complex.ofReal_re, neg_mul, neg_neg,
    mul_div_cancel_left₀ _ (by positivity)]

/-! ## The root in the closed upper half-plane -/

/-- The point `√q exp(iθ)` with `θ` the Kloosterman angle. For nonzero frequencies over a
finite field and a nontrivial character, this is the reciprocal root with argument in
`[0, π]`. -/
noncomputable def kloostermanRoot (ψ : AddChar R ℂ) (a b : R) : ℂ :=
  ↑(√(Nat.card R)) * Complex.exp (ψ.kloostermanAngle a b * Complex.I)

/-- The polar expression for the point selected by the angle. -/
theorem kloostermanRoot_def (ψ : AddChar R ℂ) (a b : R) :
    ψ.kloostermanRoot a b =
      ↑(√(Nat.card R)) * Complex.exp (ψ.kloostermanAngle a b * Complex.I) :=
  (rfl)

/-- The conjugate point has the opposite phase. -/
theorem conj_kloostermanRoot (ψ : AddChar R ℂ) (a b : R) :
    conj (ψ.kloostermanRoot a b) =
      ↑(√(Nat.card R)) * Complex.exp (-(ψ.kloostermanAngle a b : ℂ) * Complex.I) := by
  simp [kloostermanRoot_def, ← Complex.exp_conj, neg_mul]

/-- The modulus of the point selected by the angle is `√q`. -/
@[simp]
theorem norm_kloostermanRoot (ψ : AddChar R ℂ) (a b : R) :
    ‖ψ.kloostermanRoot a b‖ = √(Nat.card R) := by
  rw [kloostermanRoot_def, Complex.norm_ofReal_mul_exp_mul_I (Real.sqrt_nonneg _)]

/-- The principal argument of the upper point is exactly the Kloosterman angle. -/
@[simp]
theorem arg_kloostermanRoot (ψ : AddChar R ℂ) (a b : R) :
    (ψ.kloostermanRoot a b).arg = ψ.kloostermanAngle a b := by
  obtain ⟨h₀, hπ⟩ := ψ.kloostermanAngle_mem_Icc a b
  rw [kloostermanRoot_def]
  exact Complex.arg_ofReal_mul_exp_mul_I
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr Nat.card_pos))
    ⟨(neg_lt_zero.mpr Real.pi_pos).trans_le h₀, hπ⟩

/-- The product of the two conjugate points is the order of the ring. -/
@[simp]
theorem kloostermanRoot_mul_conj (ψ : AddChar R ℂ) (a b : R) :
    ψ.kloostermanRoot a b * conj (ψ.kloostermanRoot a b) = Nat.card R := by
  rw [Complex.mul_conj', norm_kloostermanRoot, ← Complex.ofReal_pow,
    Real.sq_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]

/-- The power sum of the two conjugate points, valid also for the zeroth power. -/
theorem kloostermanRoot_pow_add_conj_pow (ψ : AddChar R ℂ) (a b : R) (n : ℕ) :
    ψ.kloostermanRoot a b ^ n + conj (ψ.kloostermanRoot a b) ^ n =
      ↑(2 * √(Nat.card R) ^ n * Real.cos (n * ψ.kloostermanAngle a b)) := by
  rw [← map_pow, Complex.add_conj, kloostermanRoot_def, mul_pow, ← Complex.ofReal_pow,
    Complex.re_ofReal_mul, Complex.re_exp_ofReal_mul_I_pow, mul_assoc]

end AddChar

namespace TauCeti

variable {F : Type*} [Field F] [Finite F] {ψ : AddChar F ℂ} {a b : F}

/-! ## Characterization by the untwisted sum -/

/-- The untwisted Kloosterman sum for a nontrivial character and frequencies not both
zero is `-2 √q cos θ`. -/
theorem kloostermanSum_one_eq_neg_two_mul_sqrt_mul_cos (hψ : ψ ≠ 1) (hab : a ≠ 0 ∨ b ≠ 0) :
    kloostermanSum 1 ψ a b =
      ↑(-(2 * √(Nat.card F)) * Real.cos (ψ.kloostermanAngle a b)) := by
  rw [AddChar.kloostermanAngle_def, neg_mul, Complex.ofReal_neg, ← neg_eq_iff_eq_neg,
    ← Complex.neg_re]
  exact Complex.eq_mul_cos_arccos
    (by rw [map_neg, starRingEnd_apply, star_kloostermanSum_one])
    (by rw [norm_neg]; exact norm_kloostermanSum_one_le hψ hab)

/-- For a nontrivial character and frequencies not both zero, the cosine of the angle
is the normalized negative real part of the Kloosterman sum. -/
theorem cos_kloostermanAngle (hψ : ψ ≠ 1) (hab : a ≠ 0 ∨ b ≠ 0) :
    Real.cos (ψ.kloostermanAngle a b) =
      -(kloostermanSum 1 ψ a b).re / (2 * √(Nat.card F)) := by
  have := Nat.card_pos (α := F)
  rw [kloostermanSum_one_eq_neg_two_mul_sqrt_mul_cos hψ hab, Complex.ofReal_re, neg_mul, neg_neg,
    mul_div_cancel_left₀ _ (by positivity)]

/-- For a nontrivial character and frequencies not both zero, the Kloosterman angle is
characterized uniquely by the negative-cosine equation and the range `[0, π]`, including
both endpoints. -/
theorem kloostermanAngle_eq_iff (hψ : ψ ≠ 1) (hab : a ≠ 0 ∨ b ≠ 0) {θ : ℝ} :
    ψ.kloostermanAngle a b = θ ↔ θ ∈ Set.Icc 0 π ∧
      kloostermanSum 1 ψ a b = ↑(-(2 * √(Nat.card F)) * Real.cos θ) := by
  constructor
  · rintro rfl
    exact ⟨ψ.kloostermanAngle_mem_Icc a b, kloostermanSum_one_eq_neg_two_mul_sqrt_mul_cos hψ hab⟩
  · rintro ⟨hθ, h⟩
    exact (ψ.kloostermanAngle_eq_arccos_of_kloostermanSum_one_eq h).trans
      (Real.arccos_cos hθ.1 hθ.2)

/-! ## The two reciprocal roots -/

/-- When the additive character is nontrivial and the frequencies are not both zero,
the two conjugate points sum to the negative of the untwisted sum. -/
theorem kloostermanRoot_add_conj (hψ : ψ ≠ 1) (hab : a ≠ 0 ∨ b ≠ 0) :
    ψ.kloostermanRoot a b + conj (ψ.kloostermanRoot a b) = -kloostermanSum 1 ψ a b := by
  rw [kloostermanSum_one_eq_neg_two_mul_sqrt_mul_cos hψ hab, neg_mul, Complex.ofReal_neg,
    neg_neg]
  simpa only [pow_one, Nat.cast_one, one_mul] using ψ.kloostermanRoot_pow_add_conj_pow a b 1

/-- Over a finite field, the quadratic with linear coefficient `K(a,b)` and constant
coefficient `q` has precisely the roots `√q exp(±iθ)` if the character is nontrivial and
`(a,b) ≠ (0,0)`. For nonzero `a` and `b` these are the reciprocal roots of the
Kloosterman polynomial. -/
theorem sq_add_kloostermanSum_one_mul_add_card_eq_zero_iff (hψ : ψ ≠ 1)
    (hab : a ≠ 0 ∨ b ≠ 0) {z : ℂ} :
    z ^ 2 + kloostermanSum 1 ψ a b * z + Nat.card F = 0 ↔
      z = ψ.kloostermanRoot a b ∨ z = conj (ψ.kloostermanRoot a b) := by
  have h : z ^ 2 + kloostermanSum 1 ψ a b * z + Nat.card F =
      (z - ψ.kloostermanRoot a b) * (z - conj (ψ.kloostermanRoot a b)) := by
    linear_combination z * kloostermanRoot_add_conj hψ hab - ψ.kloostermanRoot_mul_conj a b
  rw [h, mul_eq_zero, sub_eq_zero, sub_eq_zero]

open _root_.Polynomial in
/-- The root selected by the Kloosterman angle is an algebraic integer whenever the
character is nontrivial and the frequencies are not both zero. -/
theorem isIntegral_kloostermanRoot (hψ : ψ ≠ 1) (hab : a ≠ 0 ∨ b ≠ 0) :
    IsIntegral ℤ (ψ.kloostermanRoot a b) := by
  classical
  let O := integralClosure ℤ ℂ
  let c : O := kloostermanSum 1 ψ.toIntegralClosure a b
  have hc : (c : ℂ) = kloostermanSum 1 ψ a b := by
    let := Fintype.ofFinite F
    simp [c, O, kloostermanSum_def]
  refine isIntegral_trans (A := O) _ ⟨_,
    monic_X_pow_add_C_mul_X_pow_add_C (show 1 < 2 by decide) c (Nat.card F : O), ?_⟩
  have h := (sq_add_kloostermanSum_one_mul_add_card_eq_zero_iff hψ hab).mpr (Or.inl rfl)
  simpa [eval₂_add, eval₂_mul, eval₂_pow, hc] using h

/-- For a nontrivial character and frequencies not both zero, any two numbers with sum
`-K(a,b)` and product `q` are the two points selected by the angle, in either order. -/
theorem pair_eq_of_add_eq_neg_kloostermanSum_one (hψ : ψ ≠ 1) (hab : a ≠ 0 ∨ b ≠ 0)
    {ω₁ ω₂ : ℂ} (hadd : ω₁ + ω₂ = -kloostermanSum 1 ψ a b) (hmul : ω₁ * ω₂ = Nat.card F) :
    ({ω₁, ω₂} : Multiset ℂ) = {ψ.kloostermanRoot a b, conj (ψ.kloostermanRoot a b)} := by
  have hv (x y : ℂ) := Polynomial.roots_quadratic_eq_pair_iff_of_ne_zero'
    (b := kloostermanSum 1 ψ a b) (c := (Nat.card F : ℂ)) (x1 := x) (x2 := y) one_ne_zero
  simp only [div_one] at hv
  rw [← (hv _ _).mpr ⟨hadd, hmul⟩, hv]
  exact ⟨kloostermanRoot_add_conj hψ hab, ψ.kloostermanRoot_mul_conj a b⟩

-- Identify the quadratic coefficient in both the series and the lifting relation.
private theorem kloostermanRoot_mul_conj_eq_one_apply_mul_card (ha : a ≠ 0) (hb : b ≠ 0) :
    ψ.kloostermanRoot a b * conj (ψ.kloostermanRoot a b) =
      (1 : MulChar F ℂ) (-b / a) * Nat.card F := by
  rw [MulChar.one_apply (div_ne_zero (neg_ne_zero.mpr hb) ha).isUnit, one_mul,
    AddChar.kloostermanRoot_mul_conj]

/-- For nonzero frequencies and a nontrivial additive character, the untwisted
Kloosterman series is the product `(1 - ω T)(1 - conj ω T)` with `ω = √q exp(iθ)`. -/
theorem lSeries_kloostermanWeight_one_eq_mul (hψ : ψ ≠ 1) (ha : a ≠ 0) (hb : b ≠ 0) :
    Polynomial.lSeries ((1 : MulChar F ℂ).kloostermanWeight ψ a b) =
      (1 - PowerSeries.C (ψ.kloostermanRoot a b) * PowerSeries.X) *
        (1 - PowerSeries.C (conj (ψ.kloostermanRoot a b)) * PowerSeries.X) :=
  MulChar.lSeries_kloostermanWeight_eq_mul 1 hψ (Or.inl ha)
    (kloostermanRoot_add_conj hψ (Or.inl ha))
    (kloostermanRoot_mul_conj_eq_one_apply_mul_card (ψ := ψ) ha hb)

/-! ## Extension of the ground field -/

variable (E : Type*) [Field E] [Finite E] [Algebra F E]

/-- For nonzero frequencies and a nontrivial character, the powers of the two
specified roots sum to the negative of the lifted sum. -/
theorem kloostermanRoot_pow_add_conj_pow_eq_neg_kloostermanSum_one_liftTrace
    (hψ : ψ ≠ 1) (ha : a ≠ 0) (hb : b ≠ 0) :
    ψ.kloostermanRoot a b ^ Module.finrank F E +
      conj (ψ.kloostermanRoot a b) ^ Module.finrank F E =
        -kloostermanSum 1 (ψ.liftTrace E) (algebraMap F E a) (algebraMap F E b) := by
  rw [← MulChar.liftNorm_one E (F := F),
    kloostermanSum_lift E 1 hψ (Or.inl ha) (kloostermanRoot_add_conj hψ (Or.inl ha))
      (kloostermanRoot_mul_conj_eq_one_apply_mul_card (ψ := ψ) ha hb), neg_neg]

/-- For nonzero frequencies and a nontrivial character, the two reciprocal roots over
the extension are the powers of the two original roots. Either power can be the root
in the upper half-plane, so this equality is between multisets. -/
theorem pair_kloostermanRoot_liftTrace (hψ : ψ ≠ 1) (ha : a ≠ 0) (hb : b ≠ 0) :
    ({(ψ.liftTrace E).kloostermanRoot (algebraMap F E a) (algebraMap F E b),
      conj ((ψ.liftTrace E).kloostermanRoot (algebraMap F E a) (algebraMap F E b))} :
        Multiset ℂ) =
      {ψ.kloostermanRoot a b ^ Module.finrank F E,
        conj (ψ.kloostermanRoot a b) ^ Module.finrank F E} := by
  refine (pair_eq_of_add_eq_neg_kloostermanSum_one (AddChar.liftTrace_eq_one_iff.not.mpr hψ)
    (Or.inl ((_root_.map_ne_zero (algebraMap F E)).mpr ha))
    (kloostermanRoot_pow_add_conj_pow_eq_neg_kloostermanSum_one_liftTrace E hψ ha hb) ?_).symm
  rw [← mul_pow, AddChar.kloostermanRoot_mul_conj,
    Module.natCard_eq_pow_finrank (K := F) (V := E), Nat.cast_pow]

/-- For nonzero frequencies and a nontrivial character, the arguments of the two reciprocal
roots over a degree-`n` extension are `nθ` and `-nθ` modulo `2π`, counted with multiplicity. -/
theorem pair_arg_kloostermanRoot_liftTrace (hψ : ψ ≠ 1) (ha : a ≠ 0) (hb : b ≠ 0) :
    ({(((ψ.liftTrace E).kloostermanRoot (algebraMap F E a) (algebraMap F E b)).arg : Real.Angle),
      ((conj ((ψ.liftTrace E).kloostermanRoot (algebraMap F E a) (algebraMap F E b))).arg :
        Real.Angle)} : Multiset Real.Angle) =
      {Module.finrank F E • (ψ.kloostermanAngle a b : Real.Angle),
        -(Module.finrank F E • (ψ.kloostermanAngle a b : Real.Angle))} := by
  simpa [Complex.arg_pow_coe_angle] using
    congrArg (Multiset.map fun z : ℂ ↦ (z.arg : Real.Angle))
      (pair_kloostermanRoot_liftTrace E hψ ha hb)

/-- **Multiplication of the Kloosterman angle under field extension.** For nonzero
frequencies and a nontrivial character lifted by the trace to a degree-`n` extension,
the untwisted sum is `-2 (√q)^n cos(nθ)`, where `q` and `θ` are taken over the base field. -/
theorem kloostermanSum_one_liftTrace_eq (hψ : ψ ≠ 1) (ha : a ≠ 0) (hb : b ≠ 0) :
    kloostermanSum 1 (ψ.liftTrace E) (algebraMap F E a) (algebraMap F E b) =
      ↑(-(2 * √(Nat.card F) ^ Module.finrank F E) *
        Real.cos (Module.finrank F E * ψ.kloostermanAngle a b)) := by
  rw [← neg_eq_iff_eq_neg.mpr
    (kloostermanRoot_pow_add_conj_pow_eq_neg_kloostermanSum_one_liftTrace E hψ ha hb),
    AddChar.kloostermanRoot_pow_add_conj_pow, neg_mul, Complex.ofReal_neg]

/-- For a nontrivial character and nonzero frequencies, the Kloosterman angle of the
trace lift to a degree-`n` extension is `nθ` folded back into `[0, π]` by `arccos ∘ cos`. -/
theorem kloostermanAngle_liftTrace (hψ : ψ ≠ 1) (ha : a ≠ 0) (hb : b ≠ 0) :
    (ψ.liftTrace E).kloostermanAngle (algebraMap F E a) (algebraMap F E b) =
      Real.arccos (Real.cos (Module.finrank F E * ψ.kloostermanAngle a b)) := by
  apply AddChar.kloostermanAngle_eq_arccos_of_kloostermanSum_one_eq
  rw [Module.natCard_eq_pow_finrank (K := F) (V := E), Nat.cast_pow,
    Real.sqrt_pow (Nat.cast_nonneg _)]
  exact kloostermanSum_one_liftTrace_eq E hψ ha hb

end TauCeti
