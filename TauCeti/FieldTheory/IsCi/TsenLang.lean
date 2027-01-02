/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import TauCeti.FieldTheory.IsCi.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.FieldTheory.PurelyInseparable.Basic
import TauCeti.FieldTheory.Perfect
import TauCeti.Algebra.MvPolynomial.Degrees
import TauCeti.Analysis.SpecificLimits.Basic
import TauCeti.FieldTheory.IsCi.LangNagata
import TauCeti.RingTheory.Localization.Ideal
import TauCeti.RingTheory.MvPolynomial.Box

/-!
# The Tsen–Lang theorem

If `F` is a `C_i` field and `E/F` is an extension of transcendence degree `t`, then `E` is a
`C_{i+t}` field. Thus an extension of transcendence degree `t` of a finite field is `C_{t+1}`, and
one of an algebraically closed field is `C_t`. This is the source of the isotropy of forms in many
variables over function fields.

The proof counts coefficients. Let `f` be a form of degree `d ≥ 1` over `F(x₁, …, xₙ)` in
`N > d ^ (i + n)` variables. Clear denominators, so that the coefficients of `f` are polynomials of
degree at most `c` in each variable `xₖ`. Look for a zero whose coordinates are polynomials of
degree at most `s` in each `xₖ`, with unknown coefficients in `F`: there are `N (s + 1) ^ n`
unknowns. The value of `f` has degree at most `c + d s` in each `xₖ`, so its vanishing amounts to
`(c + d s + 1) ^ n` equations in the unknowns, and each of them is a form of degree `d`. For large
`s`, `(c + d s + 1) ^ n dⁱ < N (s + 1) ^ n`, and the Lang–Nagata theorem gives a nonzero common
solution. An arbitrary extension of transcendence degree `t` is algebraic over a rational function
field in `t` variables, and algebraic extensions of `C_{i+t}` fields are `C_{i+t}`.

## Main results

* `TauCeti.IsCi.exists_ne_zero_eval_eq_zero_mvPolynomial`: over a `C_i` field `F` and a finite
  type `σ` with `n` elements, a form of degree `d ≥ 1` over `F[X_σ]` in more than `d ^ (i + n)`
  variables has a nonzero zero over `F[X_σ]`.
* `TauCeti.IsCi.of_isFractionRing`: the field of fractions of `F[X_σ]` is `C_{i+n}`.
* `TauCeti.IsCi.of_trdeg_le`: **the Tsen–Lang theorem**, an extension of transcendence degree at
  most `t` of a `C_i` field is `C_{i+t}`.
* `TauCeti.isCi_of_trdeg_le_of_isSepClosed`: a perfect field of transcendence degree at most `t`
  over a separably closed subfield is `C_t`. The separably closed field itself need not be `C₀`,
  but its relative algebraic closure in the perfect field is algebraically closed.

## References

* R. Elman, N. Karpenko, A. Merkurjev, *The Algebraic and Geometric Theory of Quadratic Forms*,
  American Mathematical Society Colloquium Publications 56, 2008, Corollaries 97.5–97.6 and
  Theorem 97.7.
* S. Lang, *On quasi algebraic closure*, Ann. of Math. (2) **55** (1952), 373–390.
* M. J. Greenberg, *Lectures on Forms in Many Variables*, W. A. Benjamin, 1969, Theorem 3.6.
-/

public section

open MvPolynomial

namespace TauCeti

variable {F : Type*} [Field F] {i : ℕ}

/-- Let `F` be a `C_i` field and `σ` a finite type with `n` elements. A form of degree `d ≥ 1` over
the polynomial ring `F[X_σ]` in more than `d ^ (i + n)` variables has a nonzero zero over
`F[X_σ]`. -/
theorem IsCi.exists_ne_zero_eval_eq_zero_mvPolynomial (hF : IsCi i F) {σ ι : Type*} [Finite σ]
    [Fintype ι] {d : ℕ} (hd : 0 < d) {f : MvPolynomial ι (MvPolynomial σ F)}
    (hf : f.IsHomogeneous d) (hι : d ^ (i + Nat.card σ) < Fintype.card ι) :
    ∃ w : ι → MvPolynomial σ F, w ≠ 0 ∧ eval w f = 0 := by
  classical
  have := Fintype.ofFinite σ
  -- Bound the partial degrees of the coefficients of `f` by `c`.
  let c := f.support.sup fun m ↦ (f.coeff m).totalDegree
  have hc : ∀ m ∈ f.support, ∀ x, degreeOf x (f.coeff m) ≤ c := fun m hm x ↦
    (degreeOf_le_totalDegree _ x).trans (Finset.le_sup (f := fun m ↦ (f.coeff m).totalDegree) hm)
  -- Choose the size `s` of the box of unknown coefficients.
  obtain ⟨s, hs⟩ := ((Finset.univ : Finset (Fin (d ^ i))).eventually_sum_pow_lt_mul_pow
    (fun _ ↦ d) c (n := Nat.card σ) (by simpa [pow_add] using hι)).exists
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hs
  -- The unknowns are the coefficients of the coordinates on the box of size `s`, and the equations
  -- are the coefficients of the value of `f` on the box of size `c + d s`.
  have hcard : Fintype.card (σ → Fin (c + d * s + 1)) * d ^ i <
      Fintype.card (ι × (σ → Fin (s + 1))) := by
    simpa [Nat.card_eq_fintype_card, mul_comm] using hs
  obtain ⟨y, hy0, hy⟩ := hF.exists_ne_zero_forall_linearMap_eval_sum_smul_eq_zero hd hf
    (fun e : σ → Fin (s + 1) ↦ monomial (boxMonomial (fun _ ↦ s) e) (1 : F))
    (fun m : σ → Fin (c + d * s + 1) ↦ lcoeff F (boxMonomial (fun _ ↦ c + d * s) m)) hcard
  -- The zero `w` has the coefficients `y`.
  let w (j : ι) : MvPolynomial σ F := ofBox (fun _ ↦ s) fun e ↦ y (j, e)
  have hw : (fun j ↦ ∑ e, y (j, e) • monomial (boxMonomial (fun _ ↦ s) e) (1 : F)) = w :=
    funext fun j ↦ by simp [w, ofBox_apply, smul_monomial]
  rw [hw] at hy
  have hdeg (x : σ) : degreeOf x (eval w f) ≤ c + d * s := by
    rw [← eval₂_id]
    refine (degreeOf_eval₂_le x f _ (fun m hm ↦ hc m hm x) fun j _ ↦
      degreeOf_ofBox_le _ x).trans ?_
    gcongr
    exact hf.totalDegree_le
  refine ⟨w, fun h0 ↦ hy0 (funext fun ⟨j, e⟩ ↦ ?_), ?_⟩
  · simpa [w] using congrArg (·.coeff (boxMonomial (fun _ ↦ s) e)) (congrFun h0 j)
  · simp only [lcoeff_apply] at hy
    rw [← ofBox_coeff hdeg]
    simp only [hy, ← Pi.zero_def, map_zero]

/-- **The Tsen–Lang theorem for rational function fields.** If `F` is a `C_i` field and `σ` is a
finite type with `n` elements, then the field of fractions of `F[X_σ]` is `C_{i+n}`. -/
theorem IsCi.of_isFractionRing (hF : IsCi i F) (σ : Type*) [Finite σ] (K : Type*) [Field K]
    [Algebra (MvPolynomial σ F) K] [IsFractionRing (MvPolynomial σ F) K] :
    IsCi (i + Nat.card σ) K := by
  refine isCi_iff.mpr fun N d f hd hf hN ↦ ?_
  have hinj := IsFractionRing.injective (MvPolynomial σ F) K
  -- Clear the denominators of the coefficients of `f`.
  obtain ⟨a, ha, hb⟩ := exists_map_eq_C_mul_of_subset_map
    (M := nonZeroDivisors (MvPolynomial σ F)) (I := ⊤) (Set.finite_singleton f)
    (by simp [Ideal.map_top])
  obtain ⟨q, -, hq⟩ := hb f rfl
  have hqf : q.IsHomogeneous d :=
    IsHomogeneous.of_map hinj (hq ▸ by simpa using (isHomogeneous_C _ _).mul hf)
  obtain ⟨w, hw0, hw⟩ := hF.exists_ne_zero_eval_eq_zero_mvPolynomial hd hqf (by simpa using hN)
  refine ⟨algebraMap _ K ∘ w, (Function.comp_ne_zero_iff w hinj (map_zero _)).mpr hw0, ?_⟩
  have h := eval₂_comp (algebraMap _ K) w q
  rw [← eval_map, hq, hw, map_zero, eval_mul, eval_C] at h
  exact (IsLocalization.map_units K ⟨a, ha⟩).mul_right_eq_zero.mp h.symm

/-- **The Tsen–Lang theorem** (EKM, Theorem 97.7). If `F` is a `C_i` field and `E/F` is an
extension of transcendence degree at most `t`, then `E` is a `C_{i+t}` field. -/
theorem IsCi.of_trdeg_le (hF : IsCi i F) (E : Type*) [Field E] [Algebra F E] {t : ℕ}
    (ht : Algebra.trdeg F E ≤ t) : IsCi (i + t) E := by
  -- `E` is algebraic over the rational function field generated by a transcendence basis `s`.
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis F E
  have hst : Cardinal.mk s ≤ t := hs.cardinalMk_eq_trdeg ▸ ht
  have : Finite s := Cardinal.mk_lt_aleph0_iff.mp (hst.trans_lt (Cardinal.natCast_lt_aleph0))
  rw [← Nat.cast_card, Nat.cast_le] at hst
  have := hs.isAlgebraic_field
  exact (((hF.of_isFractionRing s (FractionRing (MvPolynomial s F))).of_ringEquiv
    hs.1.aevalEquivField.toRingEquiv).of_isAlgebraic E).mono (by omega)

/-- A perfect field `E` of transcendence degree at most `t` over a separably closed field `k` is a
`C_t` field. The field `k` itself need not be `C₀`, since it need not be perfect. -/
theorem isCi_of_trdeg_le_of_isSepClosed (k : Type*) [Field k] [IsSepClosed k] (E : Type*)
    [Field E] [PerfectField E] [Algebra k E] {t : ℕ} (ht : Algebra.trdeg k E ≤ t) : IsCi t E := by
  -- The relative algebraic closure of `k` in `E` is separably closed, as an algebraic extension
  -- of `k`, and perfect, as `E` is, hence algebraically closed; apply Tsen–Lang over it.
  have : IsSepClosed (algebraicClosure k E) := Algebra.IsAlgebraic.isSepClosed (F := k)
  have h : Algebra.trdeg (algebraicClosure k E) E = Algebra.trdeg k E := by
    rw [← trdeg_add_eq k (algebraicClosure k E) (A := E),
      trdeg_eq_zero (R := k) (A := algebraicClosure k E), zero_add]
  simpa using (isCi_zero_of_isAlgClosed (F := algebraicClosure k E)).of_trdeg_le E (h ▸ ht)

end TauCeti
