/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.OreExtension.Polynomial
public import TauCeti.NumberTheory.NewtonPolygon.Slopes
import TauCeti.Analysis.Convex.Sequence.Derivative
import TauCeti.Analysis.Convex.Sequence.Regularity
import TauCeti.NumberTheory.NewtonPolygon.Mul

/-!
# Newton polygons of twisted polynomials

Let `R` be a ring with a real additive valuation `v`. The Newton polygon of an Ore polynomial
`P = ∑ aₙ Xⁿ ∈ R[X; σ, δ]` (`TauCeti.OreExtension.newtonPolygon`) is the lower convex envelope
of its coefficient heights `n ↦ v (aₙ)`, that is, the Newton polygon of the ordinary polynomial with
the same left coefficients; its finite slopes are `TauCeti.OreExtension.newtonSlopes`. As for
polynomials, the points are plotted at `(n, v (aₙ))`. Sources plotting them at `(-n, v (aₙ))`
obtain the same polygon reflected, with all slopes negated.

The interesting case is that of twisted polynomials `R{T}`, the Ore extensions for the identity
twist and a derivation `∂`, in which `T * a = a * T + ∂ a`. Suppose that `∂` is bounded for `v`:
`v (∂ a) ≥ v a + κ` for all `a`. When `v = -log |·|`, the best such constant is
`κ = -log |∂|`, for the operator norm `|∂|`. The product in `R{T}` is then the product of the
coefficient polynomials up to terms that are small at every slope `s > -κ`: if lines of slope `s`
with intercepts `c` and `d` support the coefficient heights of `P` and `Q`, then every coefficient
of the difference has valuation strictly greater than the line of slope `s` and intercept `c + d`
(`TauCeti.OreExtension.lt_addValuation_coeff_mul_sub`). Commuting `T` past a coefficient `a` only
produces the terms `∂ a`, `∂² a`, …; each application of `∂` changes the valuation by at least `κ`
while lowering the degree by one, and so gains at least `κ + s > 0` against the line.

Consequently, at every slope `s > -κ`, Newton polygons of twisted polynomials are additive under
multiplication, exactly as for ordinary polynomials:

* the supporting values add (`TauCeti.OreExtension.supportingValue_addValuation_coeff_mul`), and
  by continuity they still add at `s = -κ`; for `v = -log |·|` this is the multiplicativity of the
  Gauss norm `|∑ aₙ Tⁿ|_ρ = maxₙ |aₙ| ρⁿ` for `ρ ≥ |∂|`;
* the finite faces of slope `s` add, endpoint by endpoint
  (`TauCeti.OreExtension.isFiniteFace_newtonPolygon_mul`);
* the multiplicity of `s` as a slope of `P * Q` is the sum of its multiplicities for `P` and `Q`
  (`TauCeti.OreExtension.count_newtonSlopes_mul`), so the slopes greater than `-κ` of a product are
  those of the two factors together (`TauCeti.OreExtension.filter_newtonSlopes_mul`).

In the reflected convention these are the slopes less than `-log |∂|`. The threshold is sharp. Over
`k⸨t⸩` with the `t`-adic valuation and `∂ = d / dt`, where `κ = -1`, the product `T * t = t * T + 1`
has supporting value `min 0 (1 - s)` at slope `s`, while those of `T` and `t` add to `1 - s`; these
differ for every `s < 1`. At `s = 1` itself the supporting values agree, but in characteristic
zero the product
`T² * t² = t² * T² + 4 t * T + 2` has the face `[0, 2]`, while `T²` and `t²` have the one-point
faces `{2}` and `{0}`.

## Main definitions

* `TauCeti.OreExtension.newtonPolygon P v`: the Newton polygon of an Ore polynomial.
* `TauCeti.OreExtension.newtonSlopes P v`: the multiset of its finite slopes.

## Main results

* `TauCeti.OreExtension.lt_addValuation_coeff_mul_sub`: the twisted product agrees with the
  product of the coefficient polynomials up to terms strictly above the sum of two supporting
  lines of slope `s > -κ`.
* `TauCeti.OreExtension.supportingValue_addValuation_coeff_mul`,
  `TauCeti.OreExtension.supportingValue_newtonPolygon_mul`: supporting values of slope `s ≥ -κ` add
  under multiplication.
* `TauCeti.OreExtension.isFiniteFace_newtonPolygon_mul`: finite faces of slope `s > -κ` add under
  multiplication.
* `TauCeti.OreExtension.count_newtonSlopes_mul`, `TauCeti.OreExtension.filter_newtonSlopes_mul`:
  the finite slopes greater than `-κ` of a product are those of the factors.

## References

* K. S. Kedlaya, *p-adic Differential Equations*, Cambridge Studies in Advanced Mathematics 125,
  Cambridge University Press, 2010, Chapter 6.
* K. S. Kedlaya, *Swan conductors for p-adic differential modules, I: A local construction*,
  Algebra Number Theory 1 (2007), Definition 1.1.8.
* P. Robba, *Lemmes de Hensel pour les opérateurs différentiels. Application à la réduction
  formelle des équations différentielles*, Enseign. Math. (2) 26 (1980), 279–311.
-/

public section

open Filter Set Topology

namespace TauCeti.OreExtension

section Ring

variable {k R : Type*} [CommSemiring k] [Ring R] [Algebra k R] {σ : R →ₐ[k] R}
  {δ : SigmaDerivation σ}

/-- The Newton polygon of an Ore polynomial `∑ aₙ Xⁿ` for a real additive valuation `v`: the lower
convex envelope of its coefficient heights `n ↦ v (aₙ)`, which is the Newton polygon of the
ordinary polynomial with the same coefficients. -/
noncomputable def newtonPolygon (P : OreExtension σ δ) (v : AddValuation R (WithTop ℝ)) :
    ℕ → WithTop ℝ :=
  (toPolynomial P).newtonPolygon v

/-- The finite slopes of the Newton polygon of an Ore polynomial, counted with multiplicity. -/
noncomputable def newtonSlopes (P : OreExtension σ δ) (v : AddValuation R (WithTop ℝ)) :
    Multiset ℝ :=
  (toPolynomial P).newtonSlopes v

variable (P : OreExtension σ δ) (v : AddValuation R (WithTop ℝ))

/-- The Newton polygon of an Ore polynomial is that of its coefficient polynomial. -/
theorem newtonPolygon_def : P.newtonPolygon v = (toPolynomial P).newtonPolygon v :=
  (rfl)

/-- The finite slopes of an Ore polynomial are those of its coefficient polynomial. -/
theorem newtonSlopes_def : P.newtonSlopes v = (toPolynomial P).newtonSlopes v :=
  (rfl)

/-- The Newton polygon of an Ore polynomial is convex. -/
theorem isConvexSeq_newtonPolygon : IsConvexSeq (P.newtonPolygon v) := by
  rw [newtonPolygon_def]
  exact Polynomial.isConvexSeq_newtonPolygon _ v

/-- The Newton polygon of an Ore polynomial is the greatest convex minorant of its coefficient
heights. -/
theorem isLowerConvexEnvelope_newtonPolygon :
    IsLowerConvexEnvelope (fun n ↦ v (coeff P n)) (P.newtonPolygon v) := by
  simpa only [newtonPolygon_def, coeff_toPolynomial] using
    (toPolynomial P).isLowerConvexEnvelope_newtonPolygon v

/-- The Newton polygon of an Ore polynomial has the same supporting values as its coefficient
heights. -/
theorem supportingValue_newtonPolygon :
    supportingValue (P.newtonPolygon v) = supportingValue fun n ↦ v (coeff P n) := by
  simpa only [newtonPolygon_def, coeff_toPolynomial] using
    (toPolynomial P).supportingValue_newtonPolygon v

/-- The Newton polygon of an Ore polynomial is empty exactly when every coefficient has infinite
valuation. -/
theorem newtonPolygon_eq_top_iff : P.newtonPolygon v = ⊤ ↔ ∀ n, v (coeff P n) = ⊤ := by
  simpa only [newtonPolygon_def, coeff_toPolynomial] using
    (toPolynomial P).newtonPolygon_eq_top_iff v

/-- A real number is a finite slope of an Ore polynomial exactly when it is the slope of a finite
unit edge of its Newton polygon. -/
@[simp]
theorem mem_newtonSlopes {m : ℝ} :
    m ∈ P.newtonSlopes v ↔
      ∃ n ∈ finiteEdges (P.newtonPolygon v), unitSlope (P.newtonPolygon v) n = m := by
  rw [newtonSlopes_def, newtonPolygon_def]
  exact Polynomial.mem_newtonSlopes _ v

/-- The zero Ore polynomial has the empty Newton polygon. -/
@[simp]
theorem newtonPolygon_zero : (0 : OreExtension σ δ).newtonPolygon v = ⊤ := by
  rw [newtonPolygon_def, map_zero, Polynomial.newtonPolygon_zero]

/-- The Newton polygon of a constant `C a` is the single point `(0, v a)`, and is empty when
`v a = ⊤`. -/
@[simp]
theorem newtonPolygon_C (a : R) :
    (C a : OreExtension σ δ).newtonPolygon v = fun n ↦ if n = 0 then v a else ⊤ := by
  rw [newtonPolygon_def, toPolynomial_C, Polynomial.newtonPolygon_C]

/-- Left multiplication by a constant translates the Newton polygon by the valuation of the
constant, whatever the twist and the skew derivation. -/
theorem newtonPolygon_C_mul (a : R) :
    (C a * P).newtonPolygon v = fun n ↦ v a + P.newtonPolygon v n := by
  simp only [newtonPolygon_def, toPolynomial_C_mul, Polynomial.newtonPolygon_C_mul]

/-- Right multiplication by `Xᵏ` shifts the Newton polygon `k` places to the right, whatever the
twist and the skew derivation. -/
theorem newtonPolygon_mul_X_pow (k : ℕ) :
    (P * X ^ k).newtonPolygon v =
      fun n ↦ if k ≤ n then P.newtonPolygon v (n - k) else ⊤ := by
  rw [newtonPolygon_def, toPolynomial_mul_X_pow, ← Polynomial.X_pow_mul,
    Polynomial.newtonPolygon_X_pow_mul, newtonPolygon_def]

/-- An Ore monomial, in particular a constant, has no finite slopes. -/
@[simp]
theorem newtonSlopes_monomial (n : ℕ) (a : R) :
    (monomial n a : OreExtension σ δ).newtonSlopes v = 0 := by
  rw [newtonSlopes_def, toPolynomial_monomial, Polynomial.newtonSlopes_monomial]

/-- The zero Ore polynomial has no finite slopes. -/
@[simp]
theorem newtonSlopes_zero : (0 : OreExtension σ δ).newtonSlopes v = 0 := by
  rw [newtonSlopes_def, map_zero, Polynomial.newtonSlopes_zero]

/-- A constant Ore polynomial has no finite slopes. -/
@[simp]
theorem newtonSlopes_C (a : R) : (C a : OreExtension σ δ).newtonSlopes v = 0 := by
  rw [newtonSlopes_def, toPolynomial_C, Polynomial.newtonSlopes_C]

/-- Right multiplication by `Xᵏ` preserves the finite slopes, whatever the twist and the skew
derivation. -/
@[simp]
theorem newtonSlopes_mul_X_pow (k : ℕ) : (P * X ^ k).newtonSlopes v = P.newtonSlopes v := by
  rw [newtonSlopes_def, toPolynomial_mul_X_pow, ← Polynomial.X_pow_mul,
    Polynomial.newtonSlopes_X_pow_mul, newtonSlopes_def]

variable {P v}

/-- Left multiplication by a constant of finite valuation preserves the finite slopes, whatever
the twist and the skew derivation. -/
theorem newtonSlopes_C_mul {a : R} (ha : v a ≠ ⊤) :
    (C a * P).newtonSlopes v = P.newtonSlopes v := by
  rw [newtonSlopes_def, toPolynomial_C_mul, Polynomial.newtonSlopes_C_mul _ v ha, newtonSlopes_def]

/-- If only zero has infinite valuation, a nonzero Ore polynomial has a nonempty Newton polygon.
Over a division ring the hypothesis on `v` is `AddValuation.top_iff`. -/
theorem newtonPolygon_ne_top_of_ne_zero (hv : ∀ x, v x = ⊤ → x = 0) (hP : P ≠ 0) :
    P.newtonPolygon v ≠ ⊤ := by
  rw [newtonPolygon_def]
  exact Polynomial.newtonPolygon_ne_top_of_ne_zero hv ((LinearEquiv.map_ne_zero_iff _).mpr hP)

/-- A nonempty Newton polygon of an Ore polynomial has a finite face of every real slope. -/
theorem exists_isFiniteFace_newtonPolygon (hP : P.newtonPolygon v ≠ ⊤) (s : ℝ) :
    ∃ l u : ℕ, IsFiniteFace (P.newtonPolygon v) s l u := by
  rw [newtonPolygon_def] at hP ⊢
  exact Polynomial.exists_isFiniteFace_newtonPolygon hP s

/-- The multiplicity of a real slope `s` among the finite slopes of an Ore polynomial is the width
`u - l` of the finite face of slope `s`. -/
theorem count_newtonSlopes_of_isFiniteFace {s : ℝ} {l u : ℕ}
    (hf : IsFiniteFace (P.newtonPolygon v) s l u) : (P.newtonSlopes v).count s = u - l := by
  rw [newtonPolygon_def] at hf
  rw [newtonSlopes_def]
  exact Polynomial.count_newtonSlopes_of_isFiniteFace hf

end Ring

/-! ### Products of twisted polynomials -/

section Derivation

variable {k R : Type*} [CommSemiring k] [Ring R] [Algebra k R]
  {δ : SigmaDerivation (AlgHom.id k R)} {v : AddValuation R (WithTop ℝ)} {κ s : ℝ}

/-- A derivation with `v (∂ a) ≥ v a + κ` for all `a` sends an element of valuation above `r` to an
element of valuation above `r + κ`. -/
private theorem coe_lt_addValuation_apply (hδ : ∀ a, v a + κ ≤ v (δ a)) {a : R} {r t : ℝ}
    (ha : (r : WithTop ℝ) < v a) (ht : t ≤ r + κ) : (t : WithTop ℝ) < v (δ a) :=
  calc (t : WithTop ℝ) ≤ ((r + κ : ℝ) : WithTop ℝ) := WithTop.coe_le_coe.mpr ht
    _ = (r : WithTop ℝ) + κ := WithTop.coe_add ..
    _ < v a + κ := WithTop.add_lt_add_right WithTop.coe_ne_top ha
    _ ≤ v (δ a) := hδ a

/-- Left multiplication by the variable moves the coefficients of `E` strictly above a line of slope
`s ≥ -κ` to coefficients strictly above the line lowered by `s`. -/
private theorem lt_addValuation_coeff_X_mul (hδ : ∀ a, v a + κ ≤ v (δ a)) (hs : -κ ≤ s)
    {E : OreExtension (AlgHom.id k R) δ} {m : ℝ}
    (hE : ∀ n : ℕ, ((m + s * n : ℝ) : WithTop ℝ) < v (coeff E n)) (n : ℕ) :
    ((m - s + s * n : ℝ) : WithTop ℝ) < v (coeff (X * E) n) := by
  cases n with
  | zero =>
    rw [coeff_X_mul_zero]
    exact coe_lt_addValuation_apply hδ (hE 0) (by push_cast; linarith)
  | succ n =>
    rw [coeff_X_mul_succ, AlgHom.id_apply]
    refine (lt_min ?_ ?_).trans_le (v.map_add _ _)
    · exact (WithTop.coe_le_coe.mpr (by push_cast; linarith)).trans_lt (hE n)
    · exact coe_lt_addValuation_apply hδ (hE (n + 1)) (by push_cast; linarith)

/-- If a line of slope `s > -κ` with intercept `d` supports the coefficient heights of `Q`, then
`Xⁱ * Q - Q * Xⁱ` has all its coefficients strictly above the line of slope `s` and intercept
`d - s * i`. -/
private theorem lt_addValuation_coeff_X_pow_mul_sub (hδ : ∀ a, v a + κ ≤ v (δ a)) (hs : -κ < s)
    {Q : OreExtension (AlgHom.id k R) δ} {d : ℝ}
    (hQ : IsSupportingLine (fun n ↦ v (coeff Q n)) s d) (i n : ℕ) :
    ((d - s * i + s * n : ℝ) : WithTop ℝ) < v (coeff (X ^ i * Q - Q * X ^ i) n) := by
  induction i generalizing n with
  | zero =>
    rw [pow_zero, one_mul, mul_one, sub_self, coeff_zero, v.map_zero]
    exact WithTop.coe_lt_top _
  | succ i ih =>
    -- Split off the commutator of `X` with `Q * Xⁱ`, whose coefficients are derivatives.
    have hsplit : X ^ (i + 1) * Q - Q * X ^ (i + 1) =
        X * (X ^ i * Q - Q * X ^ i) + (X * (Q * X ^ i) - Q * X ^ i * X) := by
      rw [pow_succ', mul_assoc, (Commute.self_pow X i).eq, ← mul_assoc Q, mul_sub]
      abel
    rw [hsplit, coeff_add, coeff_X_mul_sub_mul_X]
    refine (lt_min ?_ ?_).trans_le (v.map_add _ _)
    · convert lt_addValuation_coeff_X_mul hδ hs.le ih n using 3
      push_cast
      ring
    · have hB : ((d - s * i + s * n : ℝ) : WithTop ℝ) ≤ v (coeff (Q * X ^ i) n) := by
        rw [coeff_mul_X_pow']
        split_ifs with h
        · refine le_of_eq_of_le ?_ (isSupportingLine_iff_forall.mp hQ (n - i))
          rw [Nat.cast_sub h]
          ring_nf
        · simp
      exact coe_lt_addValuation_apply hδ (r := d - s * (i + 1) + s * n - κ)
        ((WithTop.coe_lt_coe.mpr (by linarith)).trans_le hB) (by push_cast; linarith)

/-- **The twisted product is the commutative product up to small terms.** Let `∂` satisfy
`v (∂ a) ≥ v a + κ` for all `a`, and let lines of slope `s > -κ` with intercepts `c` and `d` support
the coefficient heights of `P` and `Q`. Then every coefficient of the difference between `P * Q`
and the product of the coefficient polynomials of `P` and `Q` lies strictly above the line of slope
`s` and intercept `c + d`. -/
theorem lt_addValuation_coeff_mul_sub (hδ : ∀ a, v a + κ ≤ v (δ a)) (hs : -κ < s)
    {P Q : OreExtension (AlgHom.id k R) δ} {c d : ℝ}
    (hP : IsSupportingLine (fun n ↦ v (coeff P n)) s c)
    (hQ : IsSupportingLine (fun n ↦ v (coeff Q n)) s d) (n : ℕ) :
    ((c + d + s * n : ℝ) : WithTop ℝ) <
      v (coeff (P * Q) n - (toPolynomial P * toPolynomial Q).coeff n) := by
  induction P using induction_on with
  | zero =>
    rw [zero_mul, map_zero, zero_mul, coeff_zero, Polynomial.coeff_zero, sub_zero, v.map_zero]
    exact WithTop.coe_lt_top _
  | add i a p hi _ ih =>
    have hpi : coeff p i = 0 := by rwa [Finsupp.notMem_support_iff, ← coeff_def] at hi
    have ha : ((c + s * i : ℝ) : WithTop ℝ) ≤ v a := by
      simpa [coeff_monomial, hpi] using isSupportingLine_iff_forall.mp hP i
    have hp : IsSupportingLine (fun n ↦ v (coeff p n)) s c := by
      refine isSupportingLine_iff_forall.mpr fun m ↦ ?_
      rcases eq_or_ne i m with rfl | hm
      · simp [hpi]
      · simpa [coeff_monomial, hm] using isSupportingLine_iff_forall.mp hP m
    -- The monomial `a Xⁱ` contributes `a` times a coefficient of `Xⁱ * Q` to the twisted
    -- product, and `a` times a coefficient of `Q * Xⁱ` to the commutative one.
    have hore : coeff (monomial i a * Q) n = a * coeff (X ^ i * Q) n := by
      rw [← C_mul_X_pow_eq_monomial, mul_assoc, coeff_C_mul]
    have hpoly : (Polynomial.monomial i a * toPolynomial Q).coeff n = a * coeff (Q * X ^ i) n := by
      rw [← Polynomial.C_mul_X_pow_eq_monomial, mul_assoc, Polynomial.X_pow_mul,
        ← toPolynomial_mul_X_pow, Polynomial.coeff_C_mul, coeff_toPolynomial]
    have hsplit : coeff ((monomial i a + p) * Q) n -
        (toPolynomial (monomial i a + p) * toPolynomial Q).coeff n =
          a * coeff (X ^ i * Q - Q * X ^ i) n +
            (coeff (p * Q) n - (toPolynomial p * toPolynomial Q).coeff n) := by
      simp only [map_add, toPolynomial_monomial, add_mul, coeff_add, Polynomial.coeff_add, hore,
        hpoly, coeff_sub, mul_sub]
      abel
    rw [hsplit]
    refine (lt_min ?_ (ih hp)).trans_le (v.map_add _ _)
    rw [v.map_mul]
    calc ((c + d + s * n : ℝ) : WithTop ℝ) =
        ((c + s * i : ℝ) : WithTop ℝ) + ((d - s * i + s * n : ℝ) : WithTop ℝ) := by
          rw [← WithTop.coe_add]
          ring_nf
      _ < v a + v (coeff (X ^ i * Q - Q * X ^ i) n) :=
          WithTop.add_lt_add_of_le_of_lt WithTop.coe_ne_top ha
            (lt_addValuation_coeff_X_pow_mul_sub hδ hs hQ i n)

/-- Supporting lines of the coefficient heights of two Ore polynomials add to a supporting line of
the coefficient heights of the product of their coefficient polynomials. -/
private theorem isSupportingLine_coeff_toPolynomial_mul {P Q : OreExtension (AlgHom.id k R) δ}
    {c d : ℝ} (hP : IsSupportingLine (fun n ↦ v (coeff P n)) s c)
    (hQ : IsSupportingLine (fun n ↦ v (coeff Q n)) s d) :
    IsSupportingLine (fun n ↦ v ((toPolynomial P * toPolynomial Q).coeff n)) s (c + d) := by
  rw [isSupportingLine_iff, Polynomial.supportingValue_addValuation_coeff_mul, EReal.coe_add]
  simp only [coeff_toPolynomial]
  exact add_le_add (isSupportingLine_iff.mp hP) (isSupportingLine_iff.mp hQ)

/-- Supporting lines of slope `s > -κ` of the coefficient heights of `P` and `Q` add to a
supporting line of the coefficient heights of `P * Q`. -/
private theorem isSupportingLine_coeff_mul (hδ : ∀ a, v a + κ ≤ v (δ a)) (hs : -κ < s)
    {P Q : OreExtension (AlgHom.id k R) δ} {c d : ℝ}
    (hP : IsSupportingLine (fun n ↦ v (coeff P n)) s c)
    (hQ : IsSupportingLine (fun n ↦ v (coeff Q n)) s d) :
    IsSupportingLine (fun n ↦ v (coeff (P * Q) n)) s (c + d) := by
  refine isSupportingLine_iff_forall.mpr fun n ↦ ?_
  rw [← sub_add_cancel (coeff (P * Q) n) ((toPolynomial P * toPolynomial Q).coeff n)]
  exact (le_min (lt_addValuation_coeff_mul_sub hδ hs hP hQ n).le
    (isSupportingLine_iff_forall.mp (isSupportingLine_coeff_toPolynomial_mul hP hQ) n)).trans
      (v.map_add _ _)

/-- The coefficient heights of `P * Q` touch the sum of two supporting lines of slope `s > -κ` of
the factors exactly where those of the product of the coefficient polynomials touch it. -/
private theorem supportingFace_coeff_mul (hδ : ∀ a, v a + κ ≤ v (δ a)) (hs : -κ < s)
    {P Q : OreExtension (AlgHom.id k R) δ} {c d : ℝ}
    (hP : IsSupportingLine (fun n ↦ v (coeff P n)) s c)
    (hQ : IsSupportingLine (fun n ↦ v (coeff Q n)) s d) :
    supportingFace (fun n ↦ v (coeff (P * Q) n)) s (c + d) =
      supportingFace (fun n ↦ v ((toPolynomial P * toPolynomial Q).coeff n)) s (c + d) := by
  ext n
  have hK := lt_addValuation_coeff_mul_sub hδ hs hP hQ n
  simp only [mem_supportingFace]
  rw [← sub_add_cancel (coeff (P * Q) n) ((toPolynomial P * toPolynomial Q).coeff n)]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [v.map_add_eq_of_lt_right (h ▸ hK), h]⟩
  refine ((isSupportingLine_iff_forall.mp (isSupportingLine_coeff_toPolynomial_mul hP hQ) n
    ).eq_of_not_lt fun hlt ↦ ?_).symm
  exact (lt_min hK hlt).not_ge (h ▸ v.map_add _ _) |>.elim

/-- Supporting values of twisted polynomials add under multiplication at every slope `s > -κ`,
where `v (∂ a) ≥ v a + κ` for all `a`. -/
private theorem supportingValue_addValuation_coeff_mul_of_lt (hδ : ∀ a, v a + κ ≤ v (δ a))
    (hs : -κ < s) (P Q : OreExtension (AlgHom.id k R) δ) :
    supportingValue (fun n ↦ v (coeff (P * Q) n)) s =
      supportingValue (fun n ↦ v (coeff P n)) s + supportingValue (fun n ↦ v (coeff Q n)) s := by
  have hfin (P' : OreExtension (AlgHom.id k R) δ) : {n | v (coeff P' n) ≠ ⊤}.Finite := by
    simpa only [coeff_toPolynomial] using
      (toPolynomial P').finite_setOf_addValuation_coeff_ne_top v
  refine le_antisymm ?_ ?_
  · rcases eq_or_ne (supportingValue (fun n ↦ v (coeff P n)) s) ⊤ with hP | hP
    · rw [hP, EReal.top_add_of_ne_bot (supportingValue_ne_bot_of_finite (hfin Q) s)]
      exact le_top
    rcases eq_or_ne (supportingValue (fun n ↦ v (coeff Q n)) s) ⊤ with hQ | hQ
    · rw [hQ, EReal.add_top_of_ne_bot (supportingValue_ne_bot_of_finite (hfin P) s)]
      exact le_top
    obtain ⟨c, i, hc, hi⟩ := exists_isSupportingLine_isLeast_supportingFace (hfin P)
      (Function.ne_iff.mp (mt supportingValue_eq_top_iff.mpr hP)) s
    obtain ⟨d, j, hd, hj⟩ := exists_isSupportingLine_isLeast_supportingFace (hfin Q)
      (Function.ne_iff.mp (mt supportingValue_eq_top_iff.mpr hQ)) s
    rw [supportingValue_eq_coe_of_mem_supportingFace hc hi.1,
      supportingValue_eq_coe_of_mem_supportingFace hd hj.1, ← EReal.coe_add]
    -- The product of the coefficient polynomials touches the line `c + d`, hence so does `P * Q`.
    have hsv : supportingValue (fun n ↦ v ((toPolynomial P * toPolynomial Q).coeff n)) s =
        ((c + d : ℝ) : EReal) := by
      rw [Polynomial.supportingValue_addValuation_coeff_mul]
      simp only [coeff_toPolynomial]
      rw [supportingValue_eq_coe_of_mem_supportingFace hc hi.1,
        supportingValue_eq_coe_of_mem_supportingFace hd hj.1, EReal.coe_add]
    obtain ⟨e, m, he, hm⟩ := exists_isSupportingLine_isLeast_supportingFace
      (Polynomial.finite_setOf_addValuation_coeff_ne_top _ v)
      (Function.ne_iff.mp (mt supportingValue_eq_top_iff.mpr (hsv ▸ EReal.coe_ne_top _))) s
    obtain rfl : e = c + d := by
      exact_mod_cast (supportingValue_eq_coe_of_mem_supportingFace he hm.1).symm.trans hsv
    exact supportingValue_le_coe_of_mem_supportingFace (supportingFace_coeff_mul hδ hs hc hd ▸ hm.1)
  · -- Every pair of supporting lines of the factors adds to a supporting line of the product.
    refine EReal.add_le_of_forall_lt fun a ha b hb ↦ ?_
    induction a using EReal.rec with
    | bot => simp
    | top => exact absurd ha (not_lt.mpr le_top)
    | coe c =>
      induction b using EReal.rec with
      | bot => simp
      | top => exact absurd hb (not_lt.mpr le_top)
      | coe d =>
        rw [← EReal.coe_add, ← isSupportingLine_iff]
        exact isSupportingLine_coeff_mul hδ hs (isSupportingLine_iff.mpr ha.le)
          (isSupportingLine_iff.mpr hb.le)

/-- Supporting values of height sequences with finitely many finite heights are continuous in the
slope, so an additive relation between them at every slope beyond `t` also holds at `t`. -/
private theorem supportingValue_add_of_forall_lt {a b c : ℕ → WithTop ℝ}
    (ha : {n | a n ≠ ⊤}.Finite) (hb : {n | b n ≠ ⊤}.Finite) (hc : {n | c n ≠ ⊤}.Finite) {t : ℝ}
    (h : ∀ τ, t < τ → supportingValue c τ = supportingValue a τ + supportingValue b τ) :
    supportingValue c t = supportingValue a t + supportingValue b t := by
  have hbot {x : ℕ → WithTop ℝ} (hx : {n | x n ≠ ⊤}.Finite) (τ : ℝ) :=
    supportingValue_ne_bot_of_finite hx τ
  -- If one sequence is empty, so is `c`, and both sides are `⊤`.
  by_cases ha' : a = ⊤
  · have hc' : c = ⊤ := (supportingValue_eq_top_iff (σ := t + 1)).mp <| by
      rw [h (t + 1) (by linarith), supportingValue_eq_top_iff.mpr ha',
        EReal.top_add_of_ne_bot (hbot hb _)]
    rw [supportingValue_eq_top_iff.mpr hc', supportingValue_eq_top_iff.mpr ha',
      EReal.top_add_of_ne_bot (hbot hb _)]
  by_cases hb' : b = ⊤
  · have hc' : c = ⊤ := (supportingValue_eq_top_iff (σ := t + 1)).mp <| by
      rw [h (t + 1) (by linarith), supportingValue_eq_top_iff.mpr hb',
        EReal.add_top_of_ne_bot (hbot ha _)]
    rw [supportingValue_eq_top_iff.mpr hc', supportingValue_eq_top_iff.mpr hb',
      EReal.add_top_of_ne_bot (hbot ha _)]
  -- Otherwise all supporting values are real, and both sides are continuous in the slope.
  have hreal {x : ℕ → WithTop ℝ} (hx : {n | x n ≠ ⊤}.Finite) (hx' : x ≠ ⊤) (τ : ℝ) :
      ((supportingValue x τ).toReal : EReal) = supportingValue x τ :=
    EReal.coe_toReal (mt supportingValue_eq_top_iff.mp hx') (hbot hx τ)
  have hc' : c ≠ ⊤ := fun hc' ↦ by
    have h1 := h (t + 1) (by linarith)
    rw [supportingValue_eq_top_iff.mpr hc', ← hreal ha ha', ← hreal hb hb', ← EReal.coe_add] at h1
    exact EReal.coe_ne_top _ h1.symm
  have hclosed : IsClosed {τ | (supportingValue c τ).toReal =
      (supportingValue a τ).toReal + (supportingValue b τ).toReal} :=
    isClosed_eq (continuous_supportingValue_toReal_of_finite hc)
      ((continuous_supportingValue_toReal_of_finite ha).add
        (continuous_supportingValue_toReal_of_finite hb))
  have ht : (supportingValue c t).toReal =
      (supportingValue a t).toReal + (supportingValue b t).toReal := by
    refine hclosed.closure_subset_iff.mpr (fun τ hτ ↦ ?_) (by rw [closure_Ioi]; exact self_mem_Ici)
    have hτ' := h τ hτ
    rw [← hreal hc hc', ← hreal ha ha', ← hreal hb hb', ← EReal.coe_add] at hτ'
    exact EReal.coe_injective hτ'
  rw [← hreal hc hc', ← hreal ha ha', ← hreal hb hb', ← EReal.coe_add, ht]

/-- **Supporting values of twisted polynomials add under multiplication** at every slope `s ≥ -κ`,
where `v (∂ a) ≥ v a + κ` for all `a`. When `v = -log |·|`, this is the multiplicativity of the
Gauss norm `|∑ aₙ Tⁿ|_ρ = maxₙ |aₙ| ρⁿ` for `ρ ≥ |∂|`. Beyond `-κ` the dominant coefficients of
`P * Q` are those of the product of the coefficient polynomials; at `s = -κ` the identity follows
by continuity. -/
theorem supportingValue_addValuation_coeff_mul (hδ : ∀ a, v a + κ ≤ v (δ a)) (hs : -κ ≤ s)
    (P Q : OreExtension (AlgHom.id k R) δ) :
    supportingValue (fun n ↦ v (coeff (P * Q) n)) s =
      supportingValue (fun n ↦ v (coeff P n)) s + supportingValue (fun n ↦ v (coeff Q n)) s := by
  have hfin (P' : OreExtension (AlgHom.id k R) δ) : {n | v (coeff P' n) ≠ ⊤}.Finite := by
    simpa only [coeff_toPolynomial] using
      (toPolynomial P').finite_setOf_addValuation_coeff_ne_top v
  exact supportingValue_add_of_forall_lt (hfin P) (hfin Q) (hfin (P * Q)) fun τ hτ ↦
    supportingValue_addValuation_coeff_mul_of_lt hδ (hs.trans_lt hτ) P Q

/-- **Supporting values of Newton polygons of twisted polynomials add under multiplication** at
every slope `s ≥ -κ`, where `v (∂ a) ≥ v a + κ` for all `a`. -/
theorem supportingValue_newtonPolygon_mul (hδ : ∀ a, v a + κ ≤ v (δ a)) (hs : -κ ≤ s)
    (P Q : OreExtension (AlgHom.id k R) δ) :
    supportingValue ((P * Q).newtonPolygon v) s =
      supportingValue (P.newtonPolygon v) s + supportingValue (Q.newtonPolygon v) s := by
  simp only [supportingValue_newtonPolygon]
  exact supportingValue_addValuation_coeff_mul hδ hs P Q

/-- **Finite faces of Newton polygons of twisted polynomials add under multiplication** at every
slope `s > -κ`, where `v (∂ a) ≥ v a + κ` for all `a`: both absolute endpoints add. -/
theorem isFiniteFace_newtonPolygon_mul (hδ : ∀ a, v a + κ ≤ v (δ a)) (hs : -κ < s)
    {P Q : OreExtension (AlgHom.id k R) δ} {l u l' u' : ℕ}
    (hP : IsFiniteFace (P.newtonPolygon v) s l u) (hQ : IsFiniteFace (Q.newtonPolygon v) s l' u') :
    IsFiniteFace ((P * Q).newtonPolygon v) s (l + l') (u + u') := by
  set f := toPolynomial P
  set g := toPolynomial Q
  -- The product of the coefficient polynomials has this face.
  have hfg : IsFiniteFace ((f * g).newtonPolygon v) s (l + l') (u + u') := by
    rw [newtonPolygon_def] at hP hQ
    have h := PowerSeries.isFiniteFace_newtonPolygon_mul v (f := (f : PowerSeries R)) (g := g)
      (by rwa [Polynomial.newtonPolygon_coe]) (by rwa [Polynomial.newtonPolygon_coe])
    rwa [← Polynomial.coe_mul, Polynomial.newtonPolygon_coe] at h
  -- Near `s`, the supporting values of `P * Q` and of `f * g` are both those of `P` and `Q` added,
  -- so the faces of slope `s` have the same endpoints.
  have hnhds : supportingValue ((P * Q).newtonPolygon v) =ᶠ[𝓝 s]
      supportingValue ((f * g).newtonPolygon v) := by
    filter_upwards [Ioi_mem_nhds hs] with τ hτ
    rw [supportingValue_newtonPolygon_mul hδ hτ.le, Polynomial.supportingValue_newtonPolygon,
      Polynomial.supportingValue_addValuation_coeff_mul]
    simp only [f, g, coeff_toPolynomial, supportingValue_newtonPolygon]
  have hne : (P * Q).newtonPolygon v ≠ ⊤ := by
    rw [Ne, ← supportingValue_eq_top_iff (σ := s), hnhds.self_of_nhds,
      supportingValue_eq_top_iff]
    exact fun htop ↦ hfg.left_ne_top (congrFun htop _)
  obtain ⟨L, U, hLU⟩ := exists_isFiniteFace_newtonPolygon hne s
  obtain ⟨rfl, rfl⟩ := hfg.eq_of_eventuallyEq_supportingValue
    (Polynomial.isConvexSeq_newtonPolygon _ v) hLU (isConvexSeq_newtonPolygon _ v) hnhds
  exact hLU

/-- **Slope multiplicities of twisted polynomials add under multiplication** at every slope
`s > -κ`, where `v (∂ a) ≥ v a + κ` for all `a`. The Newton polygons of the factors must be
nonempty: the product `0 * Q` has no finite slopes, whatever those of `Q`. -/
theorem count_newtonSlopes_mul (hδ : ∀ a, v a + κ ≤ v (δ a)) (hs : -κ < s)
    {P Q : OreExtension (AlgHom.id k R) δ} (hP : P.newtonPolygon v ≠ ⊤)
    (hQ : Q.newtonPolygon v ≠ ⊤) :
    ((P * Q).newtonSlopes v).count s = (P.newtonSlopes v).count s + (Q.newtonSlopes v).count s := by
  obtain ⟨l, u, hf⟩ := exists_isFiniteFace_newtonPolygon hP s
  obtain ⟨l', u', hg⟩ := exists_isFiniteFace_newtonPolygon hQ s
  rw [count_newtonSlopes_of_isFiniteFace (isFiniteFace_newtonPolygon_mul hδ hs hf hg),
    count_newtonSlopes_of_isFiniteFace hf, count_newtonSlopes_of_isFiniteFace hg]
  have := hf.left_le_right
  have := hg.left_le_right
  omega

/-- **The slopes greater than `-κ` of a product of twisted polynomials are those of the factors**,
counted with multiplicity, where `v (∂ a) ≥ v a + κ` for all `a`. In the convention plotting
coefficients at negative indices, these are the slopes less than `κ`, which is `-log |∂|` when
`v = -log |·|`. -/
theorem filter_newtonSlopes_mul (hδ : ∀ a, v a + κ ≤ v (δ a))
    {P Q : OreExtension (AlgHom.id k R) δ} (hP : P.newtonPolygon v ≠ ⊤)
    (hQ : Q.newtonPolygon v ≠ ⊤) :
    ((P * Q).newtonSlopes v).filter (-κ < ·) =
      (P.newtonSlopes v + Q.newtonSlopes v).filter (-κ < ·) := by
  ext t
  rw [Multiset.count_filter, Multiset.count_filter, Multiset.count_add]
  split_ifs with ht
  · exact count_newtonSlopes_mul hδ ht hP hQ
  · rfl

end Derivation

end TauCeti.OreExtension
