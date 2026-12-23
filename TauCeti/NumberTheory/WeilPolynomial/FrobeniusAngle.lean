/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.WeilPolynomial.Power
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import TauCeti.Analysis.Complex.Polynomial.Conjugation
import TauCeti.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Frobenius angles and the angle rank

The *Frobenius angles* of a polynomial `P ∈ ℤ[X]` are the numbers `arg z / π` for the complex
roots `z` of `P` with `0 ≤ im z`, counted with multiplicity (`TauCeti.frobeniusAngles`). Each lies
in `[0, 1]`. A pair of non-real conjugate roots contributes one angle in `(0, 1)`, while a real
root contributes `0` or `1` with its full multiplicity, so that
`2 * card (frobeniusAngles P) = natDegree P + m`, where `m` is the number of real roots
(`TauCeti.card_frobeniusAngles`). This is the convention under which the LMFDB stores the angles of
an isogeny class of abelian varieties over a finite field: `(T - 2) ^ 2` has angles `[0, 0]`.

The Weil `2`-polynomial `X ^ 2 - 2 X + 2`, with roots `1 ± i`, has the single angle `1 / 4`
(`TauCeti.frobeniusAngles_X_sq_sub_C_two_mul_X_add_C_two`).

For a Weil `q`-polynomial the angles and `q` determine the complex roots,
`√q * exp (± π θ i)` (`TauCeti.IsWeilPolynomial.aroots_eq_map_frobeniusAngles_add`), and hence the
polynomial itself (`TauCeti.IsWeilPolynomial.eq_of_frobeniusAngles_eq`).

The *angle rank* (`TauCeti.angleRank`) is `dim_ℚ span_ℚ ({1} ∪ {θ_i}) - 1`. It vanishes exactly
when every angle is rational (`TauCeti.angleRank_eq_zero_iff_forall_eq_ratCast`), that is, when
`arg z / π` is rational for every complex root `z` (`TauCeti.angleRank_eq_zero_iff_forall_aroots`);
for a Weil `q`-polynomial this means that one positive `m` gives `z ^ (2 * m) = q ^ m` for all roots
(`TauCeti.IsWeilPolynomial.angleRank_eq_zero_iff_exists_pow_eq`). The angle rank is at most
half the degree (`TauCeti.two_mul_angleRank_le_natDegree`), and it is subadditive on products
(`TauCeti.angleRank_mul_le`). Every complex root `z` of `P`, in either half-plane, has `arg z / π`
in this span (`TauCeti.arg_div_pi_mem_span_frobeniusAngles`), and the angle rank is unchanged by the
Weil power transport `TauCeti.weilPower` with positive exponent (`TauCeti.angleRank_weilPower`).
The angles of a Weil power are computed from the angles of `P`
(`TauCeti.frobeniusAngles_weilPower`).

## References

* W. C. Waterhouse, *Abelian varieties over finite fields*, Ann. Sci. École Norm. Sup. (4) 2
  (1969), Chapter 2.
* The LMFDB knowls `av.fq.frobenius_angles` and `av.fq.angle_rank`.
-/

public section

namespace TauCeti

open Polynomial ComplexConjugate Complex

/-- The Frobenius angles of `P ∈ ℤ[X]`: the multiset of the numbers `arg z / π`, where `z` runs
over the complex roots of `P` with `0 ≤ im z`, counted with multiplicity. A pair of non-real
conjugate roots gives a single angle in `(0, 1)`, and a real root gives the angle `0` (if it is
nonnegative) or `1` (if it is negative) with its full multiplicity; for instance `(X - 2) ^ 2` has
angles `[0, 0]`. -/
noncomputable def frobeniusAngles (P : ℤ[X]) : Multiset ℝ :=
  ((P.aroots ℂ).filter fun z => 0 ≤ z.im).map fun z => arg z / Real.pi

/-- The defining formula of `frobeniusAngles`. -/
theorem frobeniusAngles_def (P : ℤ[X]) :
    frobeniusAngles P = ((P.aroots ℂ).filter fun z => 0 ≤ z.im).map fun z => arg z / Real.pi := by
  rw [frobeniusAngles]

/-- The Frobenius angles are the numbers `arg z / π` for the complex roots `z` of `P` with
`0 ≤ im z`. -/
theorem mem_frobeniusAngles {P : ℤ[X]} {θ : ℝ} :
    θ ∈ frobeniusAngles P ↔ ∃ z ∈ P.aroots ℂ, 0 ≤ z.im ∧ arg z / Real.pi = θ := by
  simp [frobeniusAngles_def, and_assoc]

/-- The zero polynomial has no Frobenius angles. -/
@[simp]
theorem frobeniusAngles_zero : frobeniusAngles 0 = 0 := by
  simp [frobeniusAngles_def]

/-- A constant polynomial has no Frobenius angles. -/
theorem frobeniusAngles_C (a : ℤ) : frobeniusAngles (C a) = 0 := by
  simp [frobeniusAngles_def]

/-- A constant polynomial, written as the cast of an integer (the `simp` normal form of `C a`), has
no Frobenius angles. -/
@[simp]
theorem frobeniusAngles_intCast (a : ℤ) : frobeniusAngles (a : ℤ[X]) = 0 := by
  rw [← eq_intCast C, frobeniusAngles_C]

/-- The polynomial `1` has no Frobenius angles. -/
@[simp]
theorem frobeniusAngles_one : frobeniusAngles 1 = 0 := by
  simpa using frobeniusAngles_C 1

/-- The Frobenius angle of the linear polynomial `X - a` is `0` if `0 ≤ a` and `1` otherwise. -/
theorem frobeniusAngles_X_sub_C (a : ℤ) :
    frobeniusAngles (X - C a) = {if 0 ≤ a then 0 else 1} := by
  have ha : ((a : ℂ)).im = 0 := by simp
  rw [frobeniusAngles_def, aroots_X_sub_C, algebraMap_int_eq, eq_intCast,
    Multiset.filter_singleton]
  simp only [ha.ge, ↓reduceIte, Multiset.map_singleton]
  split_ifs with h
  · rw [← ofReal_intCast, arg_ofReal_of_nonneg (by exact_mod_cast h), zero_div]
  · rw [← ofReal_intCast, arg_ofReal_of_neg (by exact_mod_cast not_le.mp h),
      div_self Real.pi_ne_zero]

/-- The Weil `2`-polynomial `X ^ 2 - 2 X + 2`, with roots `1 ± i`, has the single Frobenius angle
`1 / 4`. (Dividing the argument by `2 π` instead of `π` would give `1 / 8`.) -/
theorem frobeniusAngles_X_sq_sub_C_two_mul_X_add_C_two :
    frobeniusAngles (X ^ 2 - C 2 * X + C 2) = {1 / 4} := by
  have hfac : (X ^ 2 - C 2 * X + C 2 : ℤ[X]).map (algebraMap ℤ ℂ) =
      (X - C (1 + I)) * (X - C (1 - I)) := by
    have h1 : (X - C (1 + I)) * (X - C (1 - I)) =
        X ^ 2 - C ((1 + I) + (1 - I)) * X + C ((1 + I) * (1 - I)) := by
      simp only [C_add, C_mul]
      ring
    have h2 : (1 + I) + (1 - I) = 2 := by ring
    have h3 : (1 + I) * (1 - I) = 2 := by linear_combination -I_sq
    rw [h1, h2, h3]
    simp [map_ofNat]
  have harg : arg (1 + I) = Real.pi / 4 := by
    have h : ((Real.sqrt 2 / 2 : ℝ) : ℂ) * (1 + I) =
        cos ↑(Real.pi / 4) + sin ↑(Real.pi / 4) * I := by
      rw [← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_four, Real.sin_pi_div_four]
      push_cast
      ring
    rw [← arg_ofReal_mul (r := Real.sqrt 2 / 2) (by positivity), h]
    exact arg_cos_add_sin_mul_I ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hπ : Real.pi / 4 / Real.pi = 1 / 4 := by field_simp
  rw [frobeniusAngles_def, aroots_def, hfac,
    roots_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)), roots_X_sub_C,
    roots_X_sub_C]
  norm_num [harg, hπ, Multiset.filter_singleton]

/-- The Frobenius angles of a nonzero product are the sum, with multiplicity, of the Frobenius
angles of the factors. -/
theorem frobeniusAngles_mul {P Q : ℤ[X]} (h : P * Q ≠ 0) :
    frobeniusAngles (P * Q) = frobeniusAngles P + frobeniusAngles Q := by
  rw [frobeniusAngles_def, aroots_mul (by simpa [Polynomial.map_mul] using h),
    Multiset.filter_add, Multiset.map_add, frobeniusAngles_def, frobeniusAngles_def]

/-- Every Frobenius angle lies in `[0, 1]`. -/
theorem mem_Icc_of_mem_frobeniusAngles {P : ℤ[X]} {θ : ℝ} (hθ : θ ∈ frobeniusAngles P) :
    θ ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨z, -, hz, rfl⟩ := mem_frobeniusAngles.mp hθ
  exact ⟨div_nonneg (arg_nonneg_iff.mpr hz) Real.pi_pos.le,
    (div_le_one Real.pi_pos).mpr (arg_le_pi z)⟩

/-- The number of Frobenius angles of `P` is half the sum of the degree of `P` and the number of its
real roots, counted with multiplicity: the non-real roots pair off under complex conjugation, and
each real root contributes one angle. -/
theorem card_frobeniusAngles (P : ℤ[X]) :
    2 * Multiset.card (frobeniusAngles P) =
      P.natDegree + Multiset.card ((P.aroots ℂ).filter fun z => z.im = 0) := by
  have hdeg := natDegree_eq_two_mul_card_filter_im_pos_add_card_filter_im_eq_zero
    (P.map (algebraMap ℤ ℝ))
  rw [natDegree_map_eq_of_injective (RingHom.injective_int _), aroots_map] at hdeg
  rw [frobeniusAngles_def, Multiset.card_map, ← Multiset.filter_im_pos_add_filter_im_eq_zero,
    Multiset.card_add]
  omega

/-- A complex root in the closed upper half-plane has angle in `(0, 1)` exactly when it is not
real. -/
private theorem arg_div_pi_mem_Ioo_iff {z : ℂ} (hz : 0 ≤ z.im) :
    (0 < arg z / Real.pi ∧ arg z / Real.pi < 1) ↔ 0 < z.im := by
  rw [div_pos_iff_of_pos_right Real.pi_pos, div_lt_one Real.pi_pos]
  constructor
  · rintro ⟨h0, hπ⟩
    refine hz.lt_of_ne fun him => ?_
    rcases le_or_gt 0 z.re with hre | hre
    · exact h0.ne' (arg_eq_zero_iff.mpr ⟨hre, him.symm⟩)
    · exact hπ.ne (arg_eq_pi_iff.mpr ⟨hre, him.symm⟩)
  · intro him
    exact ⟨(arg_nonneg_iff.mpr hz).lt_of_ne fun h => him.ne' (arg_eq_zero_iff.mp h.symm).2,
      arg_lt_pi_iff.mpr (Or.inr him.ne')⟩

/-- The complex roots of a Weil `q`-polynomial are determined by `q` and its Frobenius angles:
an angle `θ` gives the root `√q * exp (π θ i)`, and, when `0 < θ < 1`, also its complex conjugate
`√q * exp (-π θ i)`. -/
theorem IsWeilPolynomial.aroots_eq_map_frobeniusAngles_add {q : ℕ} {P : ℤ[X]}
    (hP : IsWeilPolynomial q P) :
    P.aroots ℂ =
      (frobeniusAngles P).map (fun θ : ℝ => (Real.sqrt q : ℂ) * exp (θ * Real.pi * I)) +
      ((frobeniusAngles P).filter fun θ => 0 < θ ∧ θ < 1).map
        (fun θ : ℝ => (Real.sqrt q : ℂ) * exp (-(θ * Real.pi * I))) := by
  have hroot : ∀ z ∈ P.aroots ℂ,
      (Real.sqrt q : ℂ) * exp ((arg z / Real.pi : ℝ) * Real.pi * I) = z := fun z hz => by
    rw [← hP.norm_eq_of_mem_aroots hz, ofReal_div,
      div_mul_cancel₀ _ (ofReal_ne_zero.mpr Real.pi_ne_zero), norm_mul_exp_arg_mul_I]
  have hconj : ∀ z ∈ P.aroots ℂ,
      (Real.sqrt q : ℂ) * exp (-((arg z / Real.pi : ℝ) * Real.pi * I)) = conj z := fun z hz => by
    conv_rhs => rw [← hroot z hz]
    simp [← exp_conj]
  have hreal : ((frobeniusAngles P).map
      fun θ : ℝ => (Real.sqrt q : ℂ) * exp (θ * Real.pi * I)) =
        (P.aroots ℂ).filter fun z => 0 ≤ z.im := by
    rw [frobeniusAngles_def, Multiset.map_map]
    exact (Multiset.map_congr rfl fun z hz => hroot z (Multiset.mem_of_mem_filter hz)).trans
      (Multiset.map_id' _)
  have hfilter : ((frobeniusAngles P).filter fun θ => 0 < θ ∧ θ < 1) =
      ((P.aroots ℂ).filter fun z => 0 < z.im).map fun z => arg z / Real.pi := by
    rw [frobeniusAngles_def, Multiset.filter_map, Multiset.filter_filter]
    congr 1
    exact Multiset.filter_congr fun z _ => by
      simp only [Function.comp_apply]
      exact ⟨fun h => (arg_div_pi_mem_Ioo_iff h.2).mp h.1,
        fun h => ⟨(arg_div_pi_mem_Ioo_iff h.le).mpr h, h.le⟩⟩
  have hsplit := aroots_eq_filter_add (P.map (algebraMap ℤ ℝ))
  rw [aroots_map] at hsplit
  rw [hreal, hfilter, Multiset.map_map, ← Multiset.filter_im_pos_add_filter_im_eq_zero]
  conv_lhs => rw [hsplit]
  congr 1
  exact Multiset.map_congr rfl fun z hz => (hconj z (Multiset.mem_of_mem_filter hz)).symm

/-- A Weil `q`-polynomial is determined by `q` and its Frobenius angles. -/
theorem IsWeilPolynomial.eq_of_frobeniusAngles_eq {q : ℕ} {P Q : ℤ[X]}
    (hP : IsWeilPolynomial q P) (hQ : IsWeilPolynomial q Q)
    (h : frobeniusAngles P = frobeniusAngles Q) : P = Q := by
  have hroots : P.aroots ℂ = Q.aroots ℂ := by
    rw [hP.aroots_eq_map_frobeniusAngles_add, hQ.aroots_eq_map_frobeniusAngles_add, h]
  have hPm := hP.monic.map (algebraMap ℤ ℂ)
  have hQm := hQ.monic.map (algebraMap ℤ ℂ)
  refine map_injective _ (RingHom.injective_int (algebraMap ℤ ℂ)) ?_
  refine eq_of_monic_of_associated hPm hQm (associated_of_dvd_dvd ?_ ?_)
  · exact (IsAlgClosed.dvd_iff_roots_le_roots hPm.ne_zero hQm.ne_zero).mpr
      (by rw [← aroots_def, ← aroots_def, hroots])
  · exact (IsAlgClosed.dvd_iff_roots_le_roots hQm.ne_zero hPm.ne_zero).mpr
      (by rw [← aroots_def, ← aroots_def, hroots])

/-- A real number has angle `0` or `1`. -/
private theorem arg_div_pi_eq_zero_or_eq_one {z : ℂ} (hz : z.im = 0) :
    arg z / Real.pi = 0 ∨ arg z / Real.pi = 1 := by
  rcases le_or_gt 0 z.re with hre | hre
  · exact Or.inl (by rw [arg_eq_zero_iff.mpr ⟨hre, hz⟩, zero_div])
  · exact Or.inr (by rw [arg_eq_pi_iff.mpr ⟨hre, hz⟩, div_self Real.pi_ne_zero])

/-- The angle rank of `P ∈ ℤ[X]`: the dimension of the `ℚ`-span of `1` and the Frobenius angles of
`P`, minus one: the largest number of Frobenius angles that are linearly independent over `ℚ`
modulo `ℚ`. -/
noncomputable def angleRank (P : ℤ[X]) : ℕ :=
  Module.finrank ℚ (Submodule.span ℚ (insert (1 : ℝ) {θ | θ ∈ frobeniusAngles P})) - 1

/-- The defining formula of `angleRank`. -/
theorem angleRank_def (P : ℤ[X]) :
    angleRank P =
      Module.finrank ℚ (Submodule.span ℚ (insert (1 : ℝ) {θ | θ ∈ frobeniusAngles P})) - 1 := by
  rw [angleRank]

private theorem finiteDimensional_span_frobeniusAngles (P : ℤ[X]) :
    FiniteDimensional ℚ (Submodule.span ℚ (insert (1 : ℝ) {θ | θ ∈ frobeniusAngles P})) :=
  FiniteDimensional.span_of_finite ℚ ((Multiset.finite_toSet _).insert 1)

private theorem span_one_le_span_frobeniusAngles (P : ℤ[X]) :
    ℚ ∙ (1 : ℝ) ≤ Submodule.span ℚ (insert (1 : ℝ) {θ | θ ∈ frobeniusAngles P}) :=
  Submodule.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))

private theorem one_le_finrank_span_frobeniusAngles (P : ℤ[X]) :
    1 ≤ Module.finrank ℚ (Submodule.span ℚ (insert (1 : ℝ) {θ | θ ∈ frobeniusAngles P})) := by
  have := finiteDimensional_span_frobeniusAngles P
  rw [← finrank_span_singleton (K := ℚ) (one_ne_zero (α := ℝ))]
  exact Submodule.finrank_mono (span_one_le_span_frobeniusAngles P)

/-- If all Frobenius angles are rational, then they lie with `1` in the `ℚ`-line of `1`. -/
private theorem span_insert_one_frobeniusAngles_le {P : ℤ[X]}
    (h : ∀ θ ∈ frobeniusAngles P, ∃ r : ℚ, θ = r) :
    Submodule.span ℚ (insert (1 : ℝ) {θ | θ ∈ frobeniusAngles P}) ≤ ℚ ∙ (1 : ℝ) := by
  refine Submodule.span_le.mpr (Set.insert_subset_iff.mpr ⟨Submodule.mem_span_singleton_self _,
    fun θ hθ => ?_⟩)
  obtain ⟨r, rfl⟩ := h θ hθ
  exact Submodule.mem_span_singleton.mpr ⟨r, Rat.smul_one_eq_cast ℝ r⟩

/-- The angle rank vanishes exactly when every Frobenius angle is rational. -/
theorem angleRank_eq_zero_iff_forall_eq_ratCast {P : ℤ[X]} :
    angleRank P = 0 ↔ ∀ θ ∈ frobeniusAngles P, ∃ r : ℚ, θ = r := by
  have := finiteDimensional_span_frobeniusAngles P
  rw [angleRank_def, Nat.sub_eq_zero_iff_le]
  constructor
  · intro h θ hθ
    have heq := Submodule.eq_of_le_of_finrank_le (span_one_le_span_frobeniusAngles P)
      (h.trans (finrank_span_singleton (K := ℚ) (one_ne_zero (α := ℝ))).ge)
    have hmem : θ ∈ ℚ ∙ (1 : ℝ) := heq ▸ Submodule.subset_span (Set.mem_insert_of_mem _ hθ)
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hmem
    exact ⟨r, by rw [← hr, Rat.smul_one_eq_cast]⟩
  · intro h
    exact (Submodule.finrank_mono (span_insert_one_frobeniusAngles_le h)).trans
      (finrank_span_singleton (K := ℚ) (one_ne_zero (α := ℝ))).le

/-- For every complex root `z` of `P`, also one with `im z < 0`, the number `arg z / π` lies in the
`ℚ`-span of `1` and the Frobenius angles of `P`. -/
theorem arg_div_pi_mem_span_frobeniusAngles {P : ℤ[X]} {z : ℂ} (hz : z ∈ P.aroots ℂ) :
    arg z / Real.pi ∈ Submodule.span ℚ (insert (1 : ℝ) {θ | θ ∈ frobeniusAngles P}) := by
  rcases le_or_gt 0 z.im with him | him
  · exact Submodule.subset_span
      (Set.mem_insert_of_mem _ (mem_frobeniusAngles.mpr ⟨z, hz, him, rfl⟩))
  have h := map_conj_aroots (P.map (algebraMap ℤ ℝ))
  rw [aroots_map] at h
  have hconj : conj z ∈ P.aroots ℂ := by
    rw [← h]
    exact Multiset.mem_map_of_mem _ hz
  have harg : arg (conj z) = -arg z := by
    rw [arg_conj, ite_eq_right (arg_lt_pi_iff.mpr (Or.inr him.ne)).ne]
  have hmem : arg (conj z) / Real.pi ∈
      Submodule.span ℚ (insert (1 : ℝ) {θ | θ ∈ frobeniusAngles P}) :=
    Submodule.subset_span (Set.mem_insert_of_mem _
      (mem_frobeniusAngles.mpr ⟨conj z, hconj, by simpa using him.le, rfl⟩))
  rwa [harg, neg_div, neg_mem_iff] at hmem

/-- The angle rank of `P` is zero exactly when `arg z / π` is rational for every
complex root `z`, including those below the real axis. -/
theorem angleRank_eq_zero_iff_forall_aroots {P : ℤ[X]} :
    angleRank P = 0 ↔ ∀ z ∈ P.aroots ℂ, ∃ r : ℚ, arg z / Real.pi = r := by
  rw [angleRank_eq_zero_iff_forall_eq_ratCast]
  constructor
  · intro h z hz
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp
      (span_insert_one_frobeniusAngles_le h (arg_div_pi_mem_span_frobeniusAngles hz))
    exact ⟨r, by rw [← hr, Rat.smul_one_eq_cast]⟩
  · intro h θ hθ
    obtain ⟨z, hz, -, rfl⟩ := mem_frobeniusAngles.mp hθ
    exact h z hz

/-- For a Weil `q`-polynomial and a root `z`, the angle `arg z / π` is rational exactly when
`z ^ (2 * m) = q ^ m` for some positive `m`. -/
theorem IsWeilPolynomial.exists_arg_div_pi_eq_ratCast_iff {q : ℕ} {P : ℤ[X]}
    (hP : IsWeilPolynomial q P) {z : ℂ} (hz : z ∈ P.aroots ℂ) :
    (∃ r : ℚ, arg z / Real.pi = r) ↔ ∃ m : ℕ, 0 < m ∧ z ^ (2 * m) = (q : ℂ) ^ m := by
  have h (m : ℕ) : (‖z‖ : ℂ) ^ (2 * m) = (q : ℂ) ^ m := by
    rw [pow_mul, hP.norm_eq_of_mem_aroots hz, ← ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg q),
      ofReal_natCast]
  simp only [Complex.exists_arg_div_pi_eq_ratCast_iff, h]

/-- A Weil `q`-polynomial has angle rank zero exactly when there is one positive `m` with
`z ^ (2 * m) = q ^ m` for all its complex roots `z`. -/
theorem IsWeilPolynomial.angleRank_eq_zero_iff_exists_pow_eq {q : ℕ} {P : ℤ[X]}
    (hP : IsWeilPolynomial q P) :
    angleRank P = 0 ↔ ∃ m : ℕ, 0 < m ∧ ∀ z ∈ P.aroots ℂ, z ^ (2 * m) = (q : ℂ) ^ m := by
  rw [angleRank_eq_zero_iff_forall_aroots]
  constructor
  · intro h
    have h' : ∀ z, ∃ m : ℕ, 0 < m ∧ (z ∈ P.aroots ℂ → z ^ (2 * m) = (q : ℂ) ^ m) := fun z => by
      by_cases hz : z ∈ P.aroots ℂ
      · obtain ⟨m, hm, hzm⟩ := (hP.exists_arg_div_pi_eq_ratCast_iff hz).mp (h z hz)
        exact ⟨m, hm, fun _ => hzm⟩
      · exact ⟨1, one_pos, fun h => absurd h hz⟩
    choose m hm hpow using h'
    refine ⟨∏ z ∈ (P.aroots ℂ).toFinset, m z, Finset.prod_pos fun z _ => hm z, fun z hz => ?_⟩
    obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem m (Multiset.mem_toFinset.mpr hz)
    rw [hk, ← mul_assoc, pow_mul, hpow z hz, ← pow_mul]
  · rintro ⟨m, hm, h⟩ z hz
    exact (hP.exists_arg_div_pi_eq_ratCast_iff hz).mpr ⟨m, hm, h z hz⟩

/-- A Weil power with positive exponent has the same angle rank as the original monic
polynomial. -/
@[simp]
theorem angleRank_weilPower {P : ℤ[X]} (hP : P.Monic) {r : ℕ} (hr : 0 < r) :
    angleRank (weilPower hP r) = angleRank P := by
  have key (α : ℂ) : ∃ k : ℤ, arg (α ^ r) / Real.pi =
      (r : ℚ) • (arg α / Real.pi) + (2 * k : ℚ) • (1 : ℝ) := by
    obtain ⟨k, hk⟩ := exists_arg_pow_div_pi_eq α r
    exact ⟨k, by simp [hk, Rat.smul_def]⟩
  have hspan : Submodule.span ℚ (insert (1 : ℝ) {θ | θ ∈ frobeniusAngles (weilPower hP r)}) =
      Submodule.span ℚ (insert (1 : ℝ) {θ | θ ∈ frobeniusAngles P}) := by
    refine Submodule.span_eq_span ?_ ?_ <;>
      refine Set.insert_subset (Submodule.subset_span (Set.mem_insert _ _)) fun θ hθ ↦ ?_
    · obtain ⟨β, hβ, -, rfl⟩ := mem_frobeniusAngles.mp hθ
      rw [aroots_weilPower, Multiset.mem_map] at hβ
      obtain ⟨α, hα, rfl⟩ := hβ
      obtain ⟨k, hk⟩ := key α
      rw [SetLike.mem_coe, hk]
      exact add_mem (Submodule.smul_mem _ _ (arg_div_pi_mem_span_frobeniusAngles hα))
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
    · obtain ⟨α, hα, -, rfl⟩ := mem_frobeniusAngles.mp hθ
      have hβ : α ^ r ∈ (weilPower hP r).aroots ℂ := by
        rw [aroots_weilPower]
        exact Multiset.mem_map_of_mem _ hα
      obtain ⟨k, hk⟩ := key α
      have h := sub_mem (arg_div_pi_mem_span_frobeniusAngles hβ)
        (Submodule.smul_mem _ (2 * k : ℚ) (Submodule.subset_span
          (Set.mem_insert (1 : ℝ) {θ | θ ∈ frobeniusAngles (weilPower hP r)})))
      rw [hk, add_sub_cancel_right] at h
      exact (Submodule.smul_mem_iff _ (Nat.cast_ne_zero.mpr hr.ne')).mp h
  rw [angleRank_def, angleRank_def, hspan]

/-- The Frobenius angles of the `r`-th Weil power of a monic `P`, from those of `P`: each angle `θ`
of `P` gives the representative of `r * θ` modulo `2` in `(-1, 1]`, in absolute value. This entry
occurs twice if `0 < θ < 1` and `r * θ` is an integer, and once otherwise. -/
theorem frobeniusAngles_weilPower {P : ℤ[X]} (hP : P.Monic) (r : ℕ) :
    frobeniusAngles (weilPower hP r) = (frobeniusAngles P).bind fun θ ↦
      if (0 < θ ∧ θ < 1) ∧ Int.fract (r * θ) = 0 then
        {|toIocMod two_pos (-1) (r * θ)|, |toIocMod two_pos (-1) (r * θ)|}
      else {|toIocMod two_pos (-1) (r * θ)|} := by
  -- the angle contributed by a complex number `w`, which is none below the real axis
  let h (w : ℂ) : Multiset ℝ := if 0 ≤ w.im then {arg w / Real.pi} else 0
  have hh (s : Multiset ℂ) : (s.filter fun w => 0 ≤ w.im).map (fun w => arg w / Real.pi) =
      s.bind h := by
    rw [← Multiset.bind_singleton, Multiset.bind_filter]
  have habs (α : ℂ) : |toIocMod two_pos (-1) (r * (arg α / Real.pi))| =
      |arg (α ^ r)| / Real.pi := by
    rw [← arg_pow_div_pi_eq_toIocMod, abs_div, abs_of_pos Real.pi_pos]
  have hsplit := aroots_eq_filter_add (P.map (algebraMap ℤ ℝ))
  rw [aroots_map] at hsplit
  set U := (P.aroots ℂ).filter fun z => 0 < z.im
  set R := (P.aroots ℂ).filter fun z => z.im = 0
  have hP' : frobeniusAngles P = (U + R).map fun z => arg z / Real.pi := by
    rw [frobeniusAngles_def, ← Multiset.filter_im_pos_add_filter_im_eq_zero]
  rw [frobeniusAngles_def, hh, aroots_weilPower, hP', Multiset.bind_map, Multiset.bind_map]
  conv_lhs => rw [hsplit]
  simp only [Multiset.add_bind, Multiset.bind_map]
  rw [add_right_comm, ← Multiset.bind_add]
  congr 1
  · refine Multiset.bind_congr fun α hα => ?_
    have hθ := (arg_div_pi_mem_Ioo_iff (Multiset.mem_filter.mp hα).2.le).mpr
      (Multiset.mem_filter.mp hα).2
    simp only [h, hθ, fract_mul_arg_div_pi_eq_zero_iff, habs, true_and, ← map_pow,
      conj_im, Left.nonneg_neg_iff]
    rcases lt_trichotomy (α ^ r).im 0 with him | him | him
    · have harg := arg_neg_iff.mpr him
      have hconj : arg (starRingEnd ℂ (α ^ r)) = -arg (α ^ r) := by
        rw [arg_conj, ite_eq_right (harg.trans Real.pi_pos).ne]
      simp only [him.not_ge, him.le, him.ne, ↓reduceIte, zero_add, hconj, abs_of_neg harg]
    · simp [him, conj_eq_iff_im.mpr him, abs_of_nonneg (arg_nonneg_iff.mpr him.ge)]
    · simp [him.le, him.ne', him.not_ge, abs_of_nonneg (arg_nonneg_iff.mpr him.le)]
  · refine Multiset.bind_congr fun α hα => ?_
    have him : α.im = 0 := (Multiset.mem_filter.mp hα).2
    have hθ : ¬(0 < arg α / Real.pi ∧ arg α / Real.pi < 1) := fun hc =>
      ((arg_div_pi_mem_Ioo_iff him.ge).mp hc).ne' him
    have hpow : (α ^ r).im = 0 := by
      rw [← conj_eq_iff_im, map_pow, conj_eq_iff_im.mpr him]
    simp [h, hθ, habs, hpow, abs_of_nonneg (arg_nonneg_iff.mpr hpow.ge)]

/-- The zero polynomial, with no Frobenius angles, has angle rank zero. -/
@[simp]
theorem angleRank_zero : angleRank 0 = 0 :=
  angleRank_eq_zero_iff_forall_eq_ratCast.mpr (by simp)

/-- The polynomial `1`, with no Frobenius angles, has angle rank zero. -/
@[simp]
theorem angleRank_one : angleRank 1 = 0 :=
  angleRank_eq_zero_iff_forall_eq_ratCast.mpr (by simp)

/-- The angle rank of `P` is at most half its degree: only the angles of the non-real roots, one
for each conjugate pair, can contribute. In particular a polynomial of degree `2 g` has angle rank
at most `g`. -/
theorem two_mul_angleRank_le_natDegree (P : ℤ[X]) : 2 * angleRank P ≤ P.natDegree := by
  have hdeg := natDegree_eq_two_mul_card_filter_im_pos_add_card_filter_im_eq_zero
    (P.map (algebraMap ℤ ℝ))
  rw [natDegree_map_eq_of_injective (RingHom.injective_int _), aroots_map] at hdeg
  -- Only the angles of the roots in the open upper half-plane matter: the others are `0` or `1`.
  let T := (((P.aroots ℂ).filter fun z => 0 < z.im).map fun z => arg z / Real.pi).toFinset
  have hle : Submodule.span ℚ (insert (1 : ℝ) {θ | θ ∈ frobeniusAngles P}) ≤
      Submodule.span ℚ (↑(insert 1 T) : Set ℝ) := by
    rw [Finset.coe_insert]
    refine Submodule.span_le.mpr (Set.insert_subset_iff.mpr ⟨Submodule.subset_span
      (Set.mem_insert _ _), fun θ hθ => ?_⟩)
    obtain ⟨z, hz, him, rfl⟩ := mem_frobeniusAngles.mp hθ
    rcases him.lt_or_eq with him | him
    · exact Submodule.subset_span (Set.mem_insert_of_mem _ (Multiset.mem_toFinset.mpr
        (Multiset.mem_map.mpr ⟨z, Multiset.mem_filter.mpr ⟨hz, him⟩, rfl⟩)))
    · rcases arg_div_pi_eq_zero_or_eq_one him.symm with h | h
      · rw [h]
        exact Submodule.zero_mem _
      · rw [h]
        exact Submodule.subset_span (Set.mem_insert _ _)
  have hT : T.card ≤ Multiset.card ((P.aroots ℂ).filter fun z => 0 < z.im) :=
    (Multiset.toFinset_card_le _).trans (Multiset.card_map _ _).le
  have hfin := (Submodule.finrank_mono hle).trans (finrank_span_finset_le_card (R := ℚ) _)
  have hins := Finset.card_insert_le (1 : ℝ) T
  rw [angleRank_def]
  omega

/-- The angle rank is subadditive on products. -/
theorem angleRank_mul_le (P Q : ℤ[X]) : angleRank (P * Q) ≤ angleRank P + angleRank Q := by
  rcases eq_or_ne (P * Q) 0 with h | h
  · rw [h, angleRank_zero]
    exact Nat.zero_le _
  have := finiteDimensional_span_frobeniusAngles P
  have := finiteDimensional_span_frobeniusAngles Q
  have hspan : Submodule.span ℚ (insert (1 : ℝ) {θ | θ ∈ frobeniusAngles (P * Q)}) =
      Submodule.span ℚ (insert (1 : ℝ) {θ | θ ∈ frobeniusAngles P}) ⊔
        Submodule.span ℚ (insert (1 : ℝ) {θ | θ ∈ frobeniusAngles Q}) := by
    rw [← Submodule.span_union, ← Set.insert_union_distrib, frobeniusAngles_mul h]
    simp only [Multiset.mem_add]
    rw [Set.ofPred_or]
  have hinf : 1 ≤ Module.finrank ℚ ↥(Submodule.span ℚ (insert (1 : ℝ) {θ | θ ∈ frobeniusAngles P}) ⊓
      Submodule.span ℚ (insert (1 : ℝ) {θ | θ ∈ frobeniusAngles Q})) := by
    rw [← finrank_span_singleton (K := ℚ) (one_ne_zero (α := ℝ))]
    exact Submodule.finrank_mono (le_inf (span_one_le_span_frobeniusAngles P)
      (span_one_le_span_frobeniusAngles Q))
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq
    (Submodule.span ℚ (insert (1 : ℝ) {θ | θ ∈ frobeniusAngles P}))
    (Submodule.span ℚ (insert (1 : ℝ) {θ | θ ∈ frobeniusAngles Q}))
  have hP := one_le_finrank_span_frobeniusAngles P
  have hQ := one_le_finrank_span_frobeniusAngles Q
  rw [angleRank_def, angleRank_def, angleRank_def, hspan]
  omega

end TauCeti
