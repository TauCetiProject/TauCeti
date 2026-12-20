/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Ring.IsFormallyReal
public import Mathlib.RingTheory.Localization.FractionRing
public import TauCeti.Algebra.Ring.PythagorasNumber.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Ring.Semireal.Basic
import TauCeti.Algebra.MvPolynomial.FormallyReal
import TauCeti.Algebra.Polynomial.CasselsPfister
import TauCeti.Algebra.Ring.Semireal
import TauCeti.Algebra.Ring.SumsOfSquares
import TauCeti.RingTheory.Localization.FormallyReal
import TauCeti.RingTheory.Localization.SumsOfSquares

/-!
# The Pythagoras number of a field of rational functions

Let `F` be a semireal field and let `K = F(x₁, …, xₙ)` be the field of rational functions in `n`
variables. For `a ∈ F` the polynomial `a + x₁² + ⋯ + xₙ²` is a sum of `m + n` squares in `K` exactly
when `a` is a sum of `m` squares in `F`. This follows from Cassels' lemma on `X² + a` by induction
on `n`.

For `a = 1` and `m = 0` this says that `1 + x₁² + ⋯ + xₙ²` is not a sum of `n` squares in `K`, the
theorem of Cassels. Applied to elements `a` that need many squares, the equivalence gives
`p(F) + n ≤ p(K)` for the Pythagoras numbers; in particular `p(K)` is infinite if `p(F)` is.

## Main results

* `MvPolynomial.exists_C_add_sum_X_sq_eq_sum_sq_iff`: `a + x₁² + ⋯ + xₙ²` is a sum of `m + n`
  squares in `K` exactly when `a` is a sum of `m` squares in `F`.
* `MvPolynomial.not_exists_one_add_sum_sq_eq_sum_sq`: `1 + x₁² + ⋯ + xₙ²` is not a sum of `n` or
  fewer squares in `K`, also over a formally real domain in place of `F`.
* `TauCeti.pythagorasNumber_add_le`: `p(F) + n ≤ p(K)`.

## References

* J. Bochnak, M. Coste, M.-F. Roy, *Real Algebraic Geometry*, Springer, 1998, Corollary 6.4.8,
  p. 117.
* The passage from `n` to `n + 1` variables is adapted from B. Braams, `lean-POLY`,
  `POLY/Positivity/CasselsPfister.lean`, <https://github.com/bjbraams/lean-POLY>.
-/

public section

namespace MvPolynomial

variable {F : Type*} [Field F] [IsSemireal F]

/-- Removal of one variable: a representation of `a + x₀² + x₁² + ⋯ + xₙ²` as a sum of `m + n + 1`
squares in `F(x₀, x₁, …, xₙ)`, with a common denominator `q`, gives one of `a + x₁² + ⋯ + xₙ²` as a
sum of `m + n` squares in `F(x₁, …, xₙ)`. -/
private theorem exists_algebraMap_C_add_sum_X_sq_eq_of_option {α κ : Type*} [Fintype α]
    [Fintype κ] {a : F} {q : MvPolynomial (Option α) F}
    {g : κ ⊕ Option α → MvPolynomial (Option α) F}
    (hq : q ≠ 0) (h : (C a + ∑ i, X i ^ 2) * q ^ 2 = ∑ i, g i ^ 2) :
    ∃ w : κ ⊕ α → FractionRing (MvPolynomial α F),
      algebraMap (MvPolynomial α F) _ (C a + ∑ i, X i ^ 2) = ∑ i, w i ^ 2 := by
  -- `F[x₀, x₁, …, xₙ]` is a subring of `K[X]` with `K = F(x₁, …, xₙ)` and `x₀ = X`.
  set K := FractionRing (MvPolynomial α F)
  have : IsFormallyReal K := IsLocalization.isFormallyReal (nonZeroDivisors (MvPolynomial α F)) K
  let φ : MvPolynomial (Option α) F →+* Polynomial K :=
    (Polynomial.mapRingHom (algebraMap (MvPolynomial α F) K)).comp
      (optionEquivLeft F α : MvPolynomial (Option α) F →+* Polynomial (MvPolynomial α F))
  have hφ (p) : φ p = (optionEquivLeft F α p).map (algebraMap (MvPolynomial α F) K) := rfl
  have hφq : φ q ≠ 0 := by
    rw [hφ, Polynomial.map_ne_zero_iff (IsFractionRing.injective _ _)]
    exact (map_ne_zero_iff _ (optionEquivLeft F α).injective).2 hq
  have hφp : φ (C a + ∑ i, X i ^ 2) = Polynomial.X ^ 2 +
      Polynomial.C (algebraMap (MvPolynomial α F) K (C a + ∑ i, X i ^ 2)) := by
    have h0 : optionEquivLeft F α (C a + ∑ i, X i ^ 2) =
        Polynomial.X ^ 2 + Polynomial.C (C a + ∑ i, X i ^ 2) := by
      simp only [map_add, map_sum, map_pow, Fintype.sum_option, optionEquivLeft_C,
        optionEquivLeft_X_none, optionEquivLeft_X_some]
      exact add_left_comm _ _ _
    rw [hφ, h0, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
  obtain ⟨g', hg'⟩ := TauCeti.exists_sum_sq_eq_sum_sq_of_card_le
    (κ := Fin (Fintype.card (κ ⊕ α) + 1))
    (by simp only [Fintype.card_fin, Fintype.card_sum, Fintype.card_option, add_assoc, le_refl])
    fun i ↦ φ (g i)
  have h' := congrArg φ h
  rw [map_mul, hφp, map_pow, map_sum] at h'
  simp only [map_pow, hg'] at h'
  rcases (Polynomial.exists_X_sq_add_C_eq_sum_sq_iff
    (K := FractionRing (Polynomial K)) two_ne_zero).1
    ((IsLocalization.exists_algebraMap_eq_sum_sq_iff (nonZeroDivisors (Polynomial K))).2
      ⟨φ q, mem_nonZeroDivisors_of_ne_zero hφq, g', h'⟩) with ⟨w, hw⟩ | ⟨w, hw⟩
  · obtain ⟨w', hw'⟩ := TauCeti.exists_sum_sq_eq_sum_sq_of_card_le (κ := κ ⊕ α)
      (by simp only [Fintype.card_fin, le_refl]) w
    exact ⟨w', hw.trans hw'⟩
  · exact absurd (hw ▸ IsSumSq.sum_sq _ _) (IsSemireal.not_isSumSq_neg_one K)

/-- The induction on the number of variables, in terms of polynomials with a common denominator
`q`. -/
private theorem exists_eq_sum_sq_of_C_add_sum_X_sq_mul_sq_eq (σ κ : Type*) [Fintype σ]
    [Fintype κ] : ∀ {a : F} {q : MvPolynomial σ F} {g : κ ⊕ σ → MvPolynomial σ F},
      q ≠ 0 → (C a + ∑ i, X i ^ 2) * q ^ 2 = ∑ i, g i ^ 2 → ∃ w : κ → F, a = ∑ i, w i ^ 2 := by
  refine Fintype.induction_empty_option (P := fun σ _ ↦ ∀ {a : F} {q : MvPolynomial σ F}
    {g : κ ⊕ σ → MvPolynomial σ F}, q ≠ 0 →
      (C a + ∑ i, X i ^ 2) * q ^ 2 = ∑ i, g i ^ 2 → ∃ w : κ → F, a = ∑ i, w i ^ 2)
    (fun α β _ e ih a q g hq h ↦ ?_) (fun {a q g} hq h ↦ ?_) (fun α _ ih a q g hq h ↦ ?_) σ
  · -- Relabelling the variables.
    let _ := Fintype.ofEquiv β e.symm
    refine ih (a := a) (q := rename e.symm q)
      (g := fun i ↦ rename e.symm (g ((Equiv.refl κ).sumCongr e i)))
      ((map_ne_zero_iff _ (rename_injective _ e.symm.injective)).2 hq) ?_
    have h' := congrArg (rename e.symm) h
    simp only [map_mul, map_add, map_pow, map_sum, rename_C, rename_X] at h'
    rwa [e.symm.sum_comp fun i ↦ (X i : MvPolynomial α F) ^ 2,
      ← ((Equiv.refl κ).sumCongr e).sum_comp] at h'
  · -- No variables.
    have hq' : isEmptyRingEquiv F PEmpty q ≠ 0 := (map_ne_zero_iff _ (RingEquiv.injective _)).2 hq
    have ha : isEmptyRingEquiv F PEmpty (C a) = a := by
      rw [← isEmptyRingEquiv_symm_apply, RingEquiv.apply_symm_apply]
    have h' := congrArg (isEmptyRingEquiv F PEmpty) h
    rw [Finset.univ_eq_empty (α := PEmpty), Finset.sum_empty, add_zero, map_mul, ha, map_pow,
      map_sum, Fintype.sum_sum_type, Finset.univ_eq_empty (α := PEmpty), Finset.sum_empty,
      add_zero] at h'
    simp only [map_pow] at h'
    refine ⟨fun i ↦ isEmptyRingEquiv F PEmpty (g (.inl i)) / isEmptyRingEquiv F PEmpty q, ?_⟩
    simp only [div_pow, ← Finset.sum_div]
    exact (eq_div_iff (pow_ne_zero 2 hq')).2 h'
  · -- One more variable.
    obtain ⟨d, hd, r, hr⟩ := (IsLocalization.exists_algebraMap_eq_sum_sq_iff
      (nonZeroDivisors (MvPolynomial α F))).1
      (exists_algebraMap_C_add_sum_X_sq_eq_of_option hq h)
    exact ih (nonZeroDivisors.ne_zero hd) hr

variable {σ : Type*} [Fintype σ] {K : Type*} [CommRing K] [Algebra (MvPolynomial σ F) K]
  [IsFractionRing (MvPolynomial σ F) K]

/-- Let `F` be a semireal field and let `K = F(x₁, …, xₙ)` be the field of rational functions in the
finite family of variables indexed by `σ`. For `a ∈ F`, the element `a + x₁² + ⋯ + xₙ²` is a sum of
squares indexed by `κ ⊕ σ` in `K` exactly when `a` is a sum of squares indexed by `κ` in `F`: thus
`m + n` squares are needed in `K` if `m` squares are needed for `a` in `F`. -/
theorem exists_C_add_sum_X_sq_eq_sum_sq_iff {κ : Type*} [Fintype κ] {a : F} :
    (∃ v : κ ⊕ σ → K, algebraMap (MvPolynomial σ F) K (C a + ∑ i, X i ^ 2) = ∑ i, v i ^ 2) ↔
      ∃ w : κ → F, a = ∑ i, w i ^ 2 := by
  constructor
  · intro h
    obtain ⟨d, hd, r, hr⟩ := (IsLocalization.exists_algebraMap_eq_sum_sq_iff
      (nonZeroDivisors (MvPolynomial σ F))).1 h
    exact exists_eq_sum_sq_of_C_add_sum_X_sq_mul_sq_eq σ κ (nonZeroDivisors.ne_zero hd) hr
  · rintro ⟨w, rfl⟩
    exact ⟨Sum.elim (fun i ↦ algebraMap (MvPolynomial σ F) K (C (w i)))
      fun i ↦ algebraMap (MvPolynomial σ F) K (X i), by
        simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, map_add, map_sum, map_pow]⟩

/-- Over a formally real domain `R`, the element `1 + x₁² + ⋯ + xₙ²` of the field `K` of fractions
of `R[x₁, …, xₙ]` is not a sum of `n` or fewer squares in `K`. -/
theorem not_exists_one_add_sum_sq_eq_sum_sq {R σ K ι : Type*} [CommRing R] [IsDomain R]
    [IsFormallyReal R] [Fintype σ] [CommRing K] [Algebra (MvPolynomial σ R) K]
    [IsFractionRing (MvPolynomial σ R) K] [Fintype ι] (h : Fintype.card ι ≤ Fintype.card σ) :
    ¬ ∃ v : ι → K, algebraMap (MvPolynomial σ R) K (1 + ∑ i, X i ^ 2) = ∑ i, v i ^ 2 := by
  rintro ⟨v, hv⟩
  -- Pass to the rational functions over the semireal field `L` of fractions of `R`.
  let L := FractionRing R
  have : IsFormallyReal L := IsLocalization.isFormallyReal (nonZeroDivisors R) L
  let K' := FractionRing (MvPolynomial σ L)
  let φ : MvPolynomial σ R →+* K' := (algebraMap (MvPolynomial σ L) K').comp (map (algebraMap R L))
  have hφ : Function.Injective φ :=
    (IsFractionRing.injective _ K').comp (map_injective _ (IsFractionRing.injective R L))
  let ψ : K →+* K' := IsLocalization.lift (M := nonZeroDivisors (MvPolynomial σ R)) (g := φ)
    fun y ↦ IsUnit.mk0 _ ((map_ne_zero_iff φ hφ).2 (nonZeroDivisors.ne_zero y.property))
  obtain ⟨v', hv'⟩ := TauCeti.exists_sum_sq_eq_sum_sq_of_card_le (κ := Empty ⊕ σ)
    (by simpa only [Fintype.card_sum, Fintype.card_empty, zero_add] using h) fun i ↦ ψ (v i)
  have hψ := congrArg ψ hv
  rw [IsLocalization.lift_eq, map_sum] at hψ
  simp only [map_pow, hv'] at hψ
  obtain ⟨w, hw⟩ := (exists_C_add_sum_X_sq_eq_sum_sq_iff (F := L) (K := K') (a := (1 : L))).1
    ⟨v', by simpa only [φ, RingHom.comp_apply, map_add, map_one, map_sum, map_pow, map_X, C_1]
      using hψ⟩
  exact one_ne_zero (hw.trans (Fintype.sum_empty _))

end MvPolynomial

/-- **Growth of the Pythagoras number**: if `K = F(x₁, …, xₙ)` is the field of rational functions in
a finite family of `n` variables over a semireal field `F`, then `p(F) + n ≤ p(K)`. -/
theorem TauCeti.pythagorasNumber_add_le (F σ K : Type*) [Field F] [IsSemireal F] [Fintype σ]
    [CommRing K] [Algebra (MvPolynomial σ F) K] [IsFractionRing (MvPolynomial σ F) K] :
    pythagorasNumber F + Fintype.card σ ≤ pythagorasNumber K := by
  cases hN : pythagorasNumber K using ENat.recTopCoe with
  | top => exact le_top
  | coe N =>
    have h := pythagorasNumber_le_iff.1 hN.le
    -- If `a` is a sum of squares in `F`, then `a + ∑ i, xᵢ²` is a sum of `N` squares in `K`.
    have hsum {a : F} (ha : IsSumSq a) : ∃ v : Fin N → K,
        algebraMap (MvPolynomial σ F) K (MvPolynomial.C a + ∑ i, MvPolynomial.X i ^ 2) =
          ∑ i, v i ^ 2 :=
      h _ (((ha.map MvPolynomial.C).add (.sum_sq _ _)).map (algebraMap (MvPolynomial σ F) K))
    have hle : Fintype.card σ ≤ N := by
      by_contra! hlt
      exact MvPolynomial.not_exists_one_add_sum_sq_eq_sum_sq (R := F) (ι := Fin N)
        (by simpa only [Fintype.card_fin] using hlt.le) (by
          simpa only [MvPolynomial.C_1] using hsum (a := 1) .one)
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hle
    rw [Nat.cast_add]
    gcongr
    refine pythagorasNumber_le_iff.2 fun a ha ↦ ?_
    obtain ⟨v, hv⟩ := hsum ha
    obtain ⟨v', hv'⟩ := exists_sum_sq_eq_sum_sq_of_card_le (κ := Fin k ⊕ σ)
      (by simp only [Fintype.card_fin, Fintype.card_sum, le_refl]) v
    exact MvPolynomial.exists_C_add_sum_X_sq_eq_sum_sq_iff.1 ⟨v', hv.trans hv'⟩
