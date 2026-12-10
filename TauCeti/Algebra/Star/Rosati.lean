/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.GroupWithZero.NonZeroDivisors
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Algebra.Star.SelfAdjoint
public import Mathlib.Basic.Real.Star
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.RingTheory.Adjoin.Polynomial.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.FieldTheory.Perfect
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.RingTheory.Artinian.Algebra
import Mathlib.Tactic.ComputeDegree
import TauCeti.Algebra.Polynomial.Star

/-!
# Rosati-positive elements and their square roots

Let `E` be a real algebra with an `ℝ`-linear involution `star`, and `t : E →ₗ[ℝ] ℝ` a linear
functional with `t (x * star x) > 0` for every `x ≠ 0`. This is the shape of `ℝ ⊗_ℚ End⁰(A)` for a
polarized abelian variety `A`, with the Rosati involution and the trace of the rational
representation, and of every real matrix algebra with its standard adjoint and trace.

An element `s` is *Rosati-positive* (`TauCeti.IsRosatiPositive t s`) when it is self-adjoint and
the quadratic form `x ↦ t (s * x * star x)` is positive definite. When `t` is moreover cyclic,
`t (x * y) = t (y * x)`, this says that left multiplication by `s` is a positive definite operator
for the inner product `⟪x, y⟫ = t (x * star y)`.

The spectral theory needed here is algebraic. For a self-adjoint element `a` integral over `ℝ`, the
minimal polynomial of `a` is squarefree and splits over `ℝ`
(`IsSelfAdjoint.squarefree_minpoly`, `IsSelfAdjoint.splits_minpoly`), so a real polynomial
vanishes at `a` exactly when it vanishes at the roots of the minimal polynomial
(`IsSelfAdjoint.aeval_eq_zero_iff`). Polynomials interpolating a function on these roots then act
as a functional calculus. For a cyclic trace, a self-adjoint `a` is Rosati-positive exactly when
these roots are positive (`TauCeti.isRosatiPositive_iff_forall_mem_roots_pos`).

## Main results

* `TauCeti.IsRosatiPositive.isUnit`: a Rosati-positive element of an algebra integral over `ℝ` is
  a unit; no invertibility hypothesis is needed.
* `TauCeti.IsRosatiPositive.exists_sqrt`: for a cyclic trace, a Rosati-positive `s` has a square
  root `r` that is a Rosati-positive unit, with `r` and `r⁻¹` real polynomials in `s`; so both
  commute with every element commuting with `s`, and `r` is the only Rosati-positive square root.
* `TauCeti.IsRosatiPositive.eq_of_mul_self_eq_mul_self`: Rosati-positive square roots are unique.

## References

* J. Voight, *Quaternion Algebras*, GTM 288, Springer (2021), §8.4.
* J. S. Milne, *Abelian Varieties* (2008), §14, for the positivity of the Rosati involution.
-/

public section

open Polynomial

variable {E : Type*}

namespace TauCeti

/-- An element `s` of a real algebra with involution is **Rosati-positive** for a linear
functional `t` if it is self-adjoint and the quadratic form `x ↦ t (s * x * star x)` is positive
definite. For the trace of a polarized abelian variety's Rosati involution this is the positivity
of a symmetric element of `ℝ ⊗ End⁰(A)`; for the trace of a real matrix algebra with the transpose,
it is positive definiteness of a symmetric matrix. -/
structure IsRosatiPositive [NonUnitalNonAssocSemiring E] [Module ℝ E] [Star E] (t : E →ₗ[ℝ] ℝ)
    (s : E) : Prop where
  /-- A Rosati-positive element is self-adjoint. -/
  isSelfAdjoint : IsSelfAdjoint s
  /-- The quadratic form `x ↦ t (s * x * star x)` is positive definite. -/
  pos : ∀ x : E, x ≠ 0 → 0 < t (s * x * star x)

end TauCeti

variable [Ring E] [Algebra ℝ E] [StarRing E] {t : E →ₗ[ℝ] ℝ}

/-- A positive functional is nonnegative on every `x * star x`. -/
private theorem trace_mul_star_nonneg (hpos : ∀ x : E, x ≠ 0 → 0 < t (x * star x)) (x : E) :
    0 ≤ t (x * star x) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · exact (hpos x hx).le

/-- A real polynomial interpolates any function on a finite set of nodes. -/
private theorem exists_eval_eq (S : Finset ℝ) (φ : ℝ → ℝ) :
    ∃ p : ℝ[X], ∀ μ ∈ S, p.eval μ = φ μ :=
  let ⟨p, hp⟩ := (exists_eval_eq_iff (Subtype.val : S → ℝ) (φ ∘ Subtype.val)).mpr
    fun _ _ h ↦ congrArg φ h
  ⟨p, fun μ hμ ↦ hp ⟨μ, hμ⟩⟩

namespace IsSelfAdjoint

/-- For a positive functional, a self-adjoint element whose square vanishes is zero. -/
private theorem eq_zero_of_mul_self_eq_zero (hpos : ∀ x : E, x ≠ 0 → 0 < t (x * star x))
    {b : E} (hb : IsSelfAdjoint b) (h : b * b = 0) : b = 0 := by
  by_contra hne
  simpa [hb.star_eq, h] using hpos b hne

variable [StarModule ℝ E]

/-- For a positive functional, a self-adjoint element `c` and a real `d > 0`, the element
`c * c + d` is a left non-zero-divisor. -/
private theorem eq_zero_of_mul_self_add_algebraMap_mul_eq_zero
    (hpos : ∀ x : E, x ≠ 0 → 0 < t (x * star x)) {c : E} (hc : IsSelfAdjoint c) {d : ℝ}
    (hd : 0 < d) {x : E} (h : (c * c + algebraMap ℝ E d) * x = 0) : x = 0 := by
  by_contra hx
  -- Apply the functional to `star x * (c * c + d) * x`, which vanishes.
  have hw : star x * (c * c + algebraMap ℝ E d) = 0 := by
    simpa [star_mul, hc.star_eq, ← algebraMap_star_comm] using congrArg star h
  have hsplit : star x * (c * c + algebraMap ℝ E d) * star (star x) =
      (star x * c) * star (star x * c) + d • (star x * star (star x)) := by
    rw [star_mul, hc.star_eq, Algebra.smul_def, mul_add, add_mul,
      ← Algebra.commutes d (star x)]
    simp only [mul_assoc]
  have key := congrArg t hsplit
  rw [hw, zero_mul, map_zero, map_add, map_smul, smul_eq_mul] at key
  have h1 := trace_mul_star_nonneg hpos (star x * c)
  have h2 := hpos (star x) (star_ne_zero.mpr hx)
  nlinarith

variable [Algebra.IsIntegral ℝ E]

/-- For a positive functional, the minimal polynomial over `ℝ` of a self-adjoint element is
squarefree. -/
theorem squarefree_minpoly (hpos : ∀ x : E, x ≠ 0 → 0 < t (x * star x)) {a : E}
    (ha : IsSelfAdjoint a) : Squarefree (minpoly ℝ a) := by
  rintro g ⟨h, hm⟩
  have hb : aeval a (g * h) * aeval a (g * h) = 0 := by
    rw [← map_mul, show g * h * (g * h) = minpoly ℝ a * h by rw [hm]; ring, map_mul,
      minpoly.aeval, zero_mul]
  have hdvd := minpoly.dvd ℝ a (eq_zero_of_mul_self_eq_zero hpos (ha.aeval (g * h)) hb)
  have hgh : g * h ≠ 0 := by
    rintro hgh
    exact (minpoly.monic (Algebra.IsIntegral.isIntegral (R := ℝ) a)).ne_zero
      (by rw [hm, mul_assoc, hgh, mul_zero])
  rw [hm, mul_assoc, ← one_mul (g * h), ← mul_assoc, mul_one] at hdvd
  exact isUnit_of_dvd_one ((mul_dvd_mul_iff_right hgh).mp hdvd)

/-- For a positive functional, every complex root of the minimal polynomial of a self-adjoint
element is real. -/
private theorem im_eq_zero_of_aeval_minpoly_eq_zero
    (hpos : ∀ x : E, x ≠ 0 → 0 < t (x * star x)) {a : E} (ha : IsSelfAdjoint a) {z : ℂ}
    (hz : aeval z (minpoly ℝ a) = 0) : z.im = 0 := by
  by_contra him
  set Q : ℝ[X] := X ^ 2 - C (2 * z.re) * X + C (‖z‖ ^ 2)
  obtain ⟨h, hh⟩ := quadratic_dvd_of_aeval_eq_zero_im_ne_zero _ hz him
  -- `Q (a) = (a - re z) ^ 2 + (im z) ^ 2` cancels on the left.
  have hQ : Q = (X - C z.re) * (X - C z.re) + C (z.im ^ 2) := by
    simp only [Q]
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [map_add, map_mul, map_pow, map_ofNat]
    ring
  have hc : IsSelfAdjoint (aeval a (X - C z.re)) := ha.aeval _
  have h0 : aeval a h = 0 := by
    refine eq_zero_of_mul_self_add_algebraMap_mul_eq_zero hpos hc (d := z.im ^ 2)
      (by positivity) ?_
    rw [← map_mul, ← aeval_C, ← map_add, ← hQ, ← map_mul, ← hh, minpoly.aeval]
  have hm0 := (minpoly.monic (Algebra.IsIntegral.isIntegral (R := ℝ) a)).ne_zero
  have hh0 : h ≠ 0 := by rintro rfl; exact hm0 (by rw [hh, mul_zero])
  have hdvd : Q * h ∣ 1 * h := by rw [one_mul, ← hh]; exact minpoly.dvd ℝ a h0
  have hQ2 : Q.natDegree = 2 := by simp only [Q]; compute_degree!
  have := natDegree_eq_zero_of_isUnit (isUnit_of_dvd_one ((mul_dvd_mul_iff_right hh0).mp hdvd))
  omega

/-- For a positive functional, the minimal polynomial over `ℝ` of a self-adjoint element is the
product of `X - μ` over its real roots `μ`. -/
private theorem minpoly_eq_prod_roots (hpos : ∀ x : E, x ≠ 0 → 0 < t (x * star x)) {a : E}
    (ha : IsSelfAdjoint a) :
    minpoly ℝ a = ((minpoly ℝ a).roots.map fun μ ↦ X - C μ).prod := by
  set m := minpoly ℝ a
  have hmon : m.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral (R := ℝ) a)
  obtain ⟨h, hh⟩ := prod_multiset_X_sub_C_dvd m
  suffices hu : IsUnit h by
    have hmon' : (m.roots.map fun μ ↦ X - C μ).prod.Monic :=
      monic_multiset_prod_of_monic _ _ fun μ _ ↦ monic_X_sub_C μ
    have h1 : h = 1 := by
      rw [← (hmon'.of_mul_monic_left (hh ▸ hmon)).isUnit_iff]; exact hu
    rw [h1, mul_one] at hh
    exact hh
  -- An irreducible factor of `h` has a real root, which would be a double root of `m`.
  by_contra hu
  obtain ⟨q, -, hq, hqh⟩ := exists_monic_irreducible_factor h hu
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_aeval_eq_zero ℂ q (degree_pos_of_irreducible hq).ne'
  have hqm : q ∣ m := hqh.trans (Dvd.intro_left _ hh.symm)
  have hzm : aeval z m = 0 := by
    obtain ⟨k, hk⟩ := hqm
    rw [hk, map_mul, hz, zero_mul]
  have hre : (z.re : ℂ) = z :=
    Complex.ext rfl (by simp [im_eq_zero_of_aeval_minpoly_eq_zero hpos ha hzm])
  have hroot : q.IsRoot z.re := by
    rw [← hre, ← Complex.coe_algebraMap, aeval_algebraMap_apply_eq_algebraMap_eval] at hz
    exact (FaithfulSMul.algebraMap_eq_zero_iff ℝ ℂ).mp hz
  have hμ : z.re ∈ m.roots :=
    (mem_roots hmon.ne_zero).mpr ((dvd_iff_isRoot.mpr hroot).trans hqm |> dvd_iff_isRoot.mp)
  have h1 : X - C z.re ∣ (m.roots.map fun μ ↦ X - C μ).prod :=
    Multiset.dvd_prod (Multiset.mem_map_of_mem _ hμ)
  have h2 : X - C z.re ∣ h := (dvd_iff_isRoot.mpr hroot).trans hqh
  have h3 : (X - C z.re) * (X - C z.re) ∣ m := by rw [hh]; exact mul_dvd_mul h1 h2
  exact not_isUnit_X_sub_C z.re (squarefree_minpoly hpos ha _ h3)

/-- For a positive functional, the minimal polynomial over `ℝ` of a self-adjoint element splits
over `ℝ`. -/
theorem splits_minpoly (hpos : ∀ x : E, x ≠ 0 → 0 < t (x * star x)) {a : E}
    (ha : IsSelfAdjoint a) : (minpoly ℝ a).Splits := by
  rw [minpoly_eq_prod_roots hpos ha]
  exact Splits.multisetProd fun f hf ↦ by
    obtain ⟨μ, -, rfl⟩ := Multiset.mem_map.mp hf
    exact Splits.X_sub_C μ

/-- For a positive functional, a real polynomial vanishes at a self-adjoint element exactly when it
vanishes at every root of the element's minimal polynomial. -/
theorem aeval_eq_zero_iff (hpos : ∀ x : E, x ≠ 0 → 0 < t (x * star x)) {a : E}
    (ha : IsSelfAdjoint a) {f : ℝ[X]} :
    aeval a f = 0 ↔ ∀ μ ∈ (minpoly ℝ a).roots, f.eval μ = 0 := by
  refine ⟨fun hf μ hμ ↦ ?_, fun hf ↦ ?_⟩
  · obtain ⟨g, rfl⟩ := minpoly.dvd ℝ a hf
    rw [eval_mul, (isRoot_of_mem_roots hμ).eq_zero, zero_mul]
  rw [← minpoly.dvd_iff, minpoly_eq_prod_roots hpos ha]
  rcases eq_or_ne f 0 with rfl | hf0
  · exact dvd_zero _
  have hnodup :=
    nodup_roots (PerfectField.separable_iff_squarefree.mpr (squarefree_minpoly hpos ha))
  rw [Multiset.prod_X_sub_C_dvd_iff_le_roots hf0, Multiset.le_iff_subset hnodup]
  exact fun μ hμ ↦ (mem_roots hf0).mpr (hf μ hμ)

/-- For a positive functional, two real polynomials agree at a self-adjoint element exactly when
they agree at every root of the element's minimal polynomial. -/
theorem aeval_eq_aeval_iff (hpos : ∀ x : E, x ≠ 0 → 0 < t (x * star x)) {a : E}
    (ha : IsSelfAdjoint a) {f g : ℝ[X]} :
    aeval a f = aeval a g ↔ ∀ μ ∈ (minpoly ℝ a).roots, f.eval μ = g.eval μ := by
  simp only [← sub_eq_zero (b := aeval a g), ← map_sub, aeval_eq_zero_iff hpos ha, eval_sub,
    sub_eq_zero]

end IsSelfAdjoint

namespace TauCeti

namespace IsRosatiPositive

/-- For a positive functional, every root of the minimal polynomial of a Rosati-positive element is
positive. -/
theorem pos_of_mem_roots (hpos : ∀ x : E, x ≠ 0 → 0 < t (x * star x)) {s : E}
    (hs : IsRosatiPositive t s) {μ : ℝ} (hμ : μ ∈ (minpoly ℝ s).roots) : 0 < μ := by
  have hm0 : minpoly ℝ s ≠ 0 := ne_zero_of_mem_roots hμ
  obtain ⟨h, hh⟩ := dvd_iff_isRoot.mpr (isRoot_of_mem_roots hμ)
  have hh0 : h ≠ 0 := by rintro rfl; exact hm0 (by rw [hh, mul_zero])
  -- `b = h (s)` is a nonzero element with `s * b = μ • b`.
  have hb : aeval s h ≠ 0 := by
    intro h0
    have := natDegree_le_of_dvd (minpoly.dvd ℝ s h0) hh0
    rw [hh, natDegree_mul (X_sub_C_ne_zero μ) hh0, natDegree_X_sub_C] at this
    omega
  have hsb : s * aeval s h = μ • aeval s h := by
    have := congrArg (aeval s) hh
    rw [minpoly.aeval, map_mul, map_sub, aeval_X, aeval_C, sub_mul, eq_comm, sub_eq_zero] at this
    rw [this, Algebra.smul_def]
  have h1 := hs.pos _ hb
  rw [hsb, smul_mul_assoc, map_smul, smul_eq_mul] at h1
  exact pos_of_mul_pos_left h1 (hpos _ hb).le

/-- The unit is Rosati-positive exactly when the functional is positive on every `x * star x`
with `x ≠ 0`. -/
theorem _root_.TauCeti.isRosatiPositive_one_iff :
    IsRosatiPositive t (1 : E) ↔ ∀ x : E, x ≠ 0 → 0 < t (x * star x) := by
  refine ⟨fun h x hx ↦ by simpa using h.pos x hx, fun h ↦ ⟨.one E, fun x hx ↦ ?_⟩⟩
  simpa using h x hx

/-- A Rosati-positive element is not a zero divisor. -/
theorem mem_nonZeroDivisors {s : E} (hs : IsRosatiPositive t s) : s ∈ nonZeroDivisors E := by
  have hleft (x : E) (hx : s * x = 0) : x = 0 := by
    by_contra hx0
    simpa [hx] using hs.pos x hx0
  refine ⟨hleft, fun x hx ↦ star_eq_zero.mp (hleft _ ?_)⟩
  rw [← hs.isSelfAdjoint.star_eq, ← star_mul, hx, star_zero]

/-- A Rosati-positive element of an algebra integral over `ℝ` is a unit. -/
theorem isUnit [Algebra.IsIntegral ℝ E] {s : E} (hs : IsRosatiPositive t s) : IsUnit s :=
  IsArtinianRing.isUnit_of_isIntegral_of_nonZeroDivisor
    (Algebra.IsIntegral.isIntegral (R := ℝ) s) hs.mem_nonZeroDivisors

end IsRosatiPositive

/-- For a cyclic positive functional, the square of a self-adjoint unit is Rosati-positive. -/
theorem _root_.IsSelfAdjoint.isRosatiPositive_mul_self (hcyc : ∀ x y : E, t (x * y) = t (y * x))
    (hpos : ∀ x : E, x ≠ 0 → 0 < t (x * star x)) {c : E} (hc : IsSelfAdjoint c)
    (hu : IsUnit c) : IsRosatiPositive t (c * c) := by
  refine ⟨by simpa [sq] using hc.pow 2, fun x hx ↦ ?_⟩
  have hcx : c * x ≠ 0 := fun h ↦ hx (hu.mul_right_eq_zero.mp h)
  -- `t (c * c * x * star x) = t ((c * x) * star (c * x))` by cyclicity.
  have heq : t (c * c * x * star x) = t ((c * x) * star (c * x)) := by
    rw [star_mul, hc.star_eq]
    simpa only [mul_assoc] using hcyc c (c * x * star x)
  exact heq ▸ hpos _ hcx

section Spectral

variable [StarModule ℝ E] [Algebra.IsIntegral ℝ E]

/-- On a self-adjoint element with positive spectrum, a function `φ` nonvanishing on positive reals
is realized by a polynomial whose value is a unit with polynomial inverse. -/
private theorem exists_aeval_unit (hpos : ∀ x : E, x ≠ 0 → 0 < t (x * star x)) {a : E}
    (ha : IsSelfAdjoint a) (hroots : ∀ μ ∈ (minpoly ℝ a).roots, 0 < μ) (φ : ℝ → ℝ)
    (hφ : ∀ μ, 0 < μ → φ μ ≠ 0) :
    ∃ p q : ℝ[X], (∀ μ ∈ (minpoly ℝ a).roots, p.eval μ = φ μ) ∧
      aeval a p * aeval a q = 1 ∧ aeval a q * aeval a p = 1 := by
  obtain ⟨p, hp⟩ := exists_eval_eq (minpoly ℝ a).roots.toFinset φ
  obtain ⟨q, hq⟩ := exists_eval_eq (minpoly ℝ a).roots.toFinset fun μ ↦ (φ μ)⁻¹
  have hpq : aeval a (p * q) = aeval a (1 : ℝ[X]) := by
    refine (ha.aeval_eq_aeval_iff hpos).mpr fun μ hμ ↦ ?_
    have hμ' := Multiset.mem_toFinset.mpr hμ
    rw [eval_mul, hp μ hμ', hq μ hμ', eval_one, mul_inv_cancel₀ (hφ μ (hroots μ hμ))]
  refine ⟨p, q, fun μ hμ ↦ hp μ (Multiset.mem_toFinset.mpr hμ), ?_, ?_⟩
  · rw [← map_mul, hpq, map_one]
  · rw [← map_mul, mul_comm, hpq, map_one]

namespace IsRosatiPositive

/-- A Rosati-positive element is the value at its square of every real polynomial that agrees
with the square root at the roots of the minimal polynomial of that square. -/
private theorem aeval_mul_self_eq (hpos : ∀ x : E, x ≠ 0 → 0 < t (x * star x)) {r : E}
    (hr : IsRosatiPositive t r) {f : ℝ[X]}
    (hf : ∀ μ ∈ (minpoly ℝ (r * r)).roots, f.eval μ = √μ) : aeval (r * r) f = r := by
  have hX : aeval r (X * X : ℝ[X]) = r * r := by simp
  rw [← hX, ← aeval_comp]
  conv_rhs => rw [← aeval_X (R := ℝ) r]
  refine (hr.isSelfAdjoint.aeval_eq_aeval_iff hpos).mpr fun μ hμ ↦ ?_
  have hm0 := (minpoly.monic (Algebra.IsIntegral.isIntegral (R := ℝ) (r * r))).ne_zero
  -- `μ * μ` is a root of the minimal polynomial of `r * r`.
  have hμμ : μ * μ ∈ (minpoly ℝ (r * r)).roots := by
    have hdvd : minpoly ℝ r ∣ (minpoly ℝ (r * r)).comp (X * X) :=
      minpoly.dvd ℝ r (by rw [aeval_comp, hX, minpoly.aeval])
    have := (isRoot_of_mem_roots hμ).dvd hdvd
    rw [IsRoot, eval_comp, eval_mul, eval_X] at this
    exact (mem_roots hm0).mpr this
  rw [eval_comp, eval_mul, eval_X, hf _ hμμ, Real.sqrt_mul_self (hr.pos_of_mem_roots hpos hμ).le]

/-- **Uniqueness of Rosati-positive square roots.** Two Rosati-positive elements with the same
square are equal. -/
theorem eq_of_mul_self_eq_mul_self (hpos : ∀ x : E, x ≠ 0 → 0 < t (x * star x)) {r r' : E}
    (hr : IsRosatiPositive t r) (hr' : IsRosatiPositive t r') (h : r * r = r' * r') : r = r' := by
  obtain ⟨f, hf⟩ := exists_eval_eq (minpoly ℝ (r * r)).roots.toFinset Real.sqrt
  have hf' (μ : ℝ) (hμ : μ ∈ (minpoly ℝ (r * r)).roots) : f.eval μ = √μ :=
    hf μ (Multiset.mem_toFinset.mpr hμ)
  calc r = aeval (r * r) f := (hr.aeval_mul_self_eq hpos hf').symm
    _ = aeval (r' * r') f := by rw [h]
    _ = r' := hr'.aeval_mul_self_eq hpos (h ▸ hf')

end IsRosatiPositive

/-- For a cyclic positive functional, a self-adjoint element is Rosati-positive exactly when every
root of its minimal polynomial is positive. -/
theorem isRosatiPositive_iff_forall_mem_roots_pos (hcyc : ∀ x y : E, t (x * y) = t (y * x))
    (hpos : ∀ x : E, x ≠ 0 → 0 < t (x * star x)) {a : E} :
    IsRosatiPositive t a ↔ IsSelfAdjoint a ∧ ∀ μ ∈ (minpoly ℝ a).roots, 0 < μ := by
  refine ⟨fun ha ↦ ⟨ha.isSelfAdjoint, fun μ ↦ ha.pos_of_mem_roots hpos⟩, fun ⟨ha, hroots⟩ ↦ ?_⟩
  obtain ⟨p, q, hp, h1, h2⟩ := exists_aeval_unit hpos ha hroots Real.sqrt
    fun μ hμ ↦ (Real.sqrt_pos.mpr hμ).ne'
  -- `a` is the square of the self-adjoint unit `√a`.
  have hsq : aeval a p * aeval a p = a := by
    rw [← map_mul]
    conv_rhs => rw [← aeval_X (R := ℝ) a]
    refine (ha.aeval_eq_aeval_iff hpos).mpr fun μ hμ ↦ ?_
    rw [eval_mul, hp μ hμ, eval_X, Real.mul_self_sqrt (hroots μ hμ).le]
  exact hsq ▸ (ha.aeval p).isRosatiPositive_mul_self hcyc hpos ⟨⟨_, _, h1, h2⟩, rfl⟩

namespace IsRosatiPositive

/-- **Internal positive square roots.** For a cyclic positive functional on a real algebra with
involution integral over `ℝ`, a Rosati-positive element `s` has a square root `r` which is a
Rosati-positive unit. Both `r` and `r⁻¹` are real polynomials in `s`, so they commute with every
element commuting with `s`, and `r` is the only Rosati-positive square root of `s`. -/
theorem exists_sqrt (hcyc : ∀ x y : E, t (x * y) = t (y * x))
    (hpos : ∀ x : E, x ≠ 0 → 0 < t (x * star x)) {s : E} (hs : IsRosatiPositive t s) :
    ∃ r : Eˣ, IsRosatiPositive t r ∧ (r : E) * r = s ∧
      (r : E) ∈ Algebra.adjoin ℝ {s} ∧ ((r⁻¹ : Eˣ) : E) ∈ Algebra.adjoin ℝ {s} ∧
      (∀ x : E, Commute x s → Commute x r ∧ Commute x ((r⁻¹ : Eˣ) : E)) ∧
      ∀ r' : E, IsRosatiPositive t r' → r' * r' = s → r' = r := by
  have ha := hs.isSelfAdjoint
  -- The root is the square of the fourth root `c`, a self-adjoint unit polynomial in `s`.
  obtain ⟨p, q, hp, h1, h2⟩ := exists_aeval_unit hpos ha (fun μ ↦ hs.pos_of_mem_roots hpos)
    (fun μ ↦ √√μ) fun μ hμ ↦ (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hμ)).ne'
  let c : Eˣ := ⟨aeval s p, aeval s q, h1, h2⟩
  have hr : IsRosatiPositive t ((c * c : Eˣ) : E) :=
    (ha.aeval p).isRosatiPositive_mul_self hcyc hpos c.isUnit
  have hrr : ((c * c : Eˣ) : E) * (c * c : Eˣ) = s := by
    simp only [Units.val_mul, c, ← map_mul]
    conv_rhs => rw [← aeval_X (R := ℝ) s]
    refine (ha.aeval_eq_aeval_iff hpos).mpr fun μ hμ ↦ ?_
    have hμ0 := (hs.pos_of_mem_roots hpos hμ).le
    simp only [eval_mul, hp μ hμ, eval_X]
    rw [Real.mul_self_sqrt (Real.sqrt_nonneg μ), Real.mul_self_sqrt hμ0]
  have hmem : ((c * c : Eˣ) : E) ∈ Algebra.adjoin ℝ {s} := by
    simpa only [Units.val_mul, c, ← map_mul] using aeval_mem_adjoin_singleton ℝ s
  have hmem' : (((c * c)⁻¹ : Eˣ) : E) ∈ Algebra.adjoin ℝ {s} := by
    simpa only [mul_inv_rev, Units.val_mul, Units.inv_mk, c, ← map_mul] using
      aeval_mem_adjoin_singleton ℝ s
  refine ⟨c * c, hr, hrr, hmem, hmem', fun x hx ↦ ⟨?_, ?_⟩, fun r' hr' h ↦ ?_⟩
  · exact Algebra.commute_of_mem_adjoin_singleton_of_commute hmem hx
  · exact Algebra.commute_of_mem_adjoin_singleton_of_commute hmem' hx
  · exact eq_of_mul_self_eq_mul_self hpos hr' hr (h.trans hrr.symm)

end IsRosatiPositive

end Spectral

end TauCeti
