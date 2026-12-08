/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.WeilPolynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import TauCeti.Analysis.Complex.Polynomial.Conjugation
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
`√q * exp (± π θ i)` (`TauCeti.IsWeilPolynomial.aroots_eq_frobeniusAngles`), and hence the
polynomial itself (`TauCeti.IsWeilPolynomial.eq_of_frobeniusAngles_eq`).

The *angle rank* (`TauCeti.angleRank`) is `dim_ℚ span_ℚ ({1} ∪ {θ_i}) - 1`. It vanishes exactly
when every angle is rational (`TauCeti.angleRank_eq_zero_iff`), it is at most half the degree
(`TauCeti.two_mul_angleRank_le_natDegree`), and it is subadditive on products
(`TauCeti.angleRank_mul_le`).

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
    have h3 : (1 + I) * (1 - I) = 2 := by
      ring_nf
      rw [I_sq]
      ring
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
  rw [frobeniusAngles_def, aroots_def, hfac,
    roots_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)), roots_X_sub_C,
    roots_X_sub_C]
  norm_num [harg, Multiset.filter_singleton]
  field_simp

/-- The Frobenius angles of a product are the union of the Frobenius angles of the factors. -/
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

/-- A multiset of complex numbers splits into the part in the open upper half-plane and the real
part, inside the closed upper half-plane. -/
private theorem filter_im_nonneg (s : Multiset ℂ) :
    s.filter (fun z => 0 ≤ z.im) = s.filter (fun z => 0 < z.im) + s.filter (fun z => z.im = 0) := by
  ext z
  simp only [Multiset.count_add, Multiset.count_filter]
  rcases lt_trichotomy z.im 0 with h | h | h
  · simp [h.not_ge, h.ne, h.not_gt]
  · simp [h]
  · simp [h, h.le, h.ne']

/-- The complex roots of an integer polynomial are those in the open upper half-plane, the real
ones, and the complex conjugates of the first. -/
private theorem aroots_eq_filter_add (P : ℤ[X]) :
    P.aroots ℂ = (P.aroots ℂ).filter (fun z => 0 < z.im) + (P.aroots ℂ).filter (fun z => z.im = 0)
      + ((P.aroots ℂ).filter (fun z => 0 < z.im)).map conj := by
  have hneg := filter_im_neg_aroots (P.map (algebraMap ℤ ℝ))
  rw [aroots_map] at hneg
  rw [← hneg]
  ext z
  simp only [Multiset.count_add, Multiset.count_filter]
  rcases lt_trichotomy z.im 0 with h | h | h
  · simp [h, h.ne, h.not_gt]
  · simp [h]
  · simp [h, h.ne', h.not_gt]

/-- The number of Frobenius angles of `P` is half the sum of the degree of `P` and the number of its
real roots, counted with multiplicity: the non-real roots pair off under complex conjugation, and
each real root contributes one angle. -/
theorem card_frobeniusAngles (P : ℤ[X]) :
    2 * Multiset.card (frobeniusAngles P) =
      P.natDegree + Multiset.card ((P.aroots ℂ).filter fun z => z.im = 0) := by
  have hdeg : Multiset.card (P.aroots ℂ) = P.natDegree := IsAlgClosed.card_aroots_eq_natDegree
  rw [aroots_eq_filter_add P] at hdeg
  rw [frobeniusAngles_def, Multiset.card_map, filter_im_nonneg, Multiset.card_add, ← hdeg]
  simp only [Multiset.card_add, Multiset.card_map]
  ring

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
theorem IsWeilPolynomial.aroots_eq_frobeniusAngles {q : ℕ} {P : ℤ[X]}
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
  rw [hreal, hfilter, Multiset.map_map, filter_im_nonneg]
  conv_lhs => rw [aroots_eq_filter_add P]
  congr 1
  exact Multiset.map_congr rfl fun z hz => (hconj z (Multiset.mem_of_mem_filter hz)).symm

/-- A Weil `q`-polynomial is determined by `q` and its Frobenius angles. -/
theorem IsWeilPolynomial.eq_of_frobeniusAngles_eq {q : ℕ} {P Q : ℤ[X]}
    (hP : IsWeilPolynomial q P) (hQ : IsWeilPolynomial q Q)
    (h : frobeniusAngles P = frobeniusAngles Q) : P = Q := by
  have hroots : P.aroots ℂ = Q.aroots ℂ := by
    rw [hP.aroots_eq_frobeniusAngles, hQ.aroots_eq_frobeniusAngles, h]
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
    have hle : Submodule.span ℚ (insert (1 : ℝ) {θ | θ ∈ frobeniusAngles P}) ≤ ℚ ∙ (1 : ℝ) := by
      refine Submodule.span_le.mpr (Set.insert_subset_iff.mpr ⟨Submodule.mem_span_singleton_self _,
        fun θ hθ => ?_⟩)
      obtain ⟨r, rfl⟩ := h θ hθ
      exact Submodule.mem_span_singleton.mpr ⟨r, Rat.smul_one_eq_cast ℝ r⟩
    exact (Submodule.finrank_mono hle).trans
      (finrank_span_singleton (K := ℚ) (one_ne_zero (α := ℝ))).le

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
  have hdeg : Multiset.card (P.aroots ℂ) = P.natDegree := IsAlgClosed.card_aroots_eq_natDegree
  rw [aroots_eq_filter_add P] at hdeg
  simp only [Multiset.card_add, Multiset.card_map] at hdeg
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
    rfl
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
