/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NewtonPolygon.SkewLaurent.Basic
public import TauCeti.NumberTheory.NewtonPolygon.Slopes
public import TauCeti.Algebra.SkewMonoidAlgebra.Laurent.ShiftPoly
import TauCeti.Analysis.Convex.Sequence.Rationality

/-!
# Newton slope multisets of skew Laurent operators

For a skew Laurent operator `P : SkewMonoidAlgebra K (Multiplicative ℤ)` and a real additive
valuation `v : AddValuation K (WithTop ℝ)`, shifting the finite support of `P` to begin at `0`
yields a polynomial over `K` whose lower Newton polygon is a horizontal translate of that of `P`.
Pulling back `Polynomial.newtonSlopes` defines the *Newton slope multiset* `P.newtonSlopes v`,
whose multiplicities agree with `SkewMonoidAlgebra.newtonSlopeMultiplicity`.

When the coefficient action preserves the valuation, slopes are invariant under multiplication by
units and add under multiplication when each factor has a coefficient of finite valuation.
The multiset also records negation under exponent reversal, rationality with denominator dividing
multiplicity for integer-valued valuations, and singleton-face locations at non-slopes.
Finite endpoint valuations give the support width and endpoint valuation difference as the total
multiplicity and geometric slope sum. The upper bound on the total multiplicity needs neither
endpoint valuation. The singleton-face formula needs a finite lower endpoint.

## References

* J.-P. Ramis, J. Sauloy and C. Zhang, *Local analytic classification of q-difference equations*,
  Astérisque **355** (2013), §2.2.1.
* M. van der Put and M. Reversat, *Galois theory of q-difference equations*, Ann. Fac. Sci.
  Toulouse Math. (6) **16** (2007), §1.3.
-/

public noncomputable section

open Multiplicative Polynomial TauCeti

namespace SkewMonoidAlgebra

variable {K : Type*} [Ring K]

/-- The shift polynomial has Newton polygon `⊤` exactly when every Laurent coefficient
has valuation `⊤`. -/
theorem newtonPolygon_shiftPoly_eq_top_iff
    (P : SkewMonoidAlgebra K (Multiplicative ℤ)) (v : AddValuation K (WithTop ℝ)) :
    (shiftPoly P).newtonPolygon v = ⊤ ↔ ∀ a : Multiplicative ℤ, v (P.coeff a) = ⊤ := by
  rw [Polynomial.newtonPolygon_eq_top_iff]
  refine ⟨fun h a ↦ ?_, fun h n ↦ by rw [coeff_shiftPoly]; exact h _⟩
  by_cases ha : a.toAdd < P.laurentInfDegree
  · rw [← ofAdd_toAdd a,
      coeff_eq_zero_of_lt_laurentInfDegree_or_laurentSupDegree_lt (.inl ha), v.map_zero]
  · have := h (a.toAdd - P.laurentInfDegree).toNat
    rw [coeff_shiftPoly_of_le (not_lt.mp ha), ofAdd_toAdd] at this
    exact this

/-- Translate both endpoints of a finite shift-polynomial Newton face to Laurent exponents. -/
theorem isLeast_and_isGreatest_newtonFace_of_isFiniteFace
    {P : SkewMonoidAlgebra K (Multiplicative ℤ)} {v : AddValuation K (WithTop ℝ)}
    {σ : ℝ} {a b : ℕ} (hf : IsFiniteFace ((shiftPoly P).newtonPolygon v) σ a b) :
    IsLeast (P.newtonFace v σ) (P.laurentInfDegree + a) ∧
      IsGreatest (P.newtonFace v σ) (P.laurentInfDegree + b) := by
  have henv := (shiftPoly P).isLowerConvexEnvelope_newtonPolygon v
  obtain ⟨c, hc, hl, hu⟩ :=
    henv.exists_isSupportingLine_isLeast_isGreatest_of_isFiniteFace hf
  have hva : v (P.coeff (ofAdd (P.laurentInfDegree + a))) = ((c + σ * a : ℝ) : WithTop ℝ) := by
    rw [← coeff_shiftPoly]
    exact mem_supportingFace.mp hl.1
  have hvb : v (P.coeff (ofAdd (P.laurentInfDegree + b))) = ((c + σ * b : ℝ) : WithTop ℝ) := by
    rw [← coeff_shiftPoly]
    exact mem_supportingFace.mp hu.1
  let c' : ℝ := c - σ * P.laurentInfDegree
  have hline (i : ℤ) : c' + σ * i = c + σ * ((i : ℝ) - P.laurentInfDegree) := by dsimp [c']; ring
  have hshift : (fun i : ℤ ↦ v (P.coeff (ofAdd (i + P.laurentInfDegree)))) =
      Function.extend ((↑) : ℕ → ℤ) (fun n ↦ v ((shiftPoly P).coeff n)) ⊤ := by
    funext i
    by_cases hi : i < 0
    · rw [Function.extend_natCast_of_neg _ _ hi,
        coeff_eq_zero_of_lt_laurentInfDegree_or_laurentSupDegree_lt (.inl (by omega)),
        v.map_zero, Pi.top_apply]
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp hi)
    rw [Nat.cast_injective.extend_apply, add_comm, coeff_shiftPoly]
  have hc' : intSupportingValue (fun i ↦ v (P.coeff (ofAdd i))) σ = (c' : EReal) := by
    have he := intSupportingValue_comp_add_right (fun i ↦ v (P.coeff (ofAdd i)))
      P.laurentInfDegree σ
    rw [hshift, intSupportingValue_extend, supportingValue_eq_coe_of_mem_supportingFace hc hl.1]
      at he
    unfold c'
    rw [EReal.coe_sub, he, EReal.add_sub_cancel_right]
  have hbound {i : ℤ} (hi : i ∈ P.newtonFace v σ) :
      P.laurentInfDegree + a ≤ i ∧ i ≤ P.laurentInfDegree + b := by
    have hge := (laurentInfDegree_le_and_le_laurentSupDegree_of_coeff_ne_zero
      (coeff_ne_zero_of_mem_newtonFace hi)).1
    rw [mem_newtonFace_iff_of_intSupportingValue_eq hc'] at hi
    set n := (i - P.laurentInfDegree).toNat
    have hnr : ((i - P.laurentInfDegree).toNat : ℝ) = i - P.laurentInfDegree := by
      exact_mod_cast Int.toNat_sub_of_le hge
    have hm : n ∈ supportingFace (fun k ↦ v ((shiftPoly P).coeff k)) σ c :=
      mem_supportingFace.mpr (by rw [coeff_shiftPoly_of_le hge, hi, hline, hnr])
    have hmem : a ≤ n ∧ n ≤ b := ⟨hl.2 hm, hu.2 hm⟩
    omega
  exact ⟨⟨(mem_newtonFace_iff_of_intSupportingValue_eq hc').mpr (by
      rw [hva, hline]; congr 1; push_cast; ring), fun _ hi ↦ (hbound hi).left⟩,
    ⟨(mem_newtonFace_iff_of_intSupportingValue_eq hc').mpr (by
      rw [hvb, hline]; congr 1; push_cast; ring), fun _ hi ↦ (hbound hi).right⟩⟩

/-- The multiset of geometric Newton slopes of a skew Laurent operator `P` for a real additive
valuation `v`. Each real slope `σ` appears with multiplicity `P.newtonSlopeMultiplicity v σ`. -/
def newtonSlopes (P : SkewMonoidAlgebra K (Multiplicative ℤ))
    (v : AddValuation K (WithTop ℝ)) : Multiset ℝ :=
  (shiftPoly P).newtonSlopes v

theorem newtonSlopes_def (P : SkewMonoidAlgebra K (Multiplicative ℤ))
    (v : AddValuation K (WithTop ℝ)) : P.newtonSlopes v = P.shiftPoly.newtonSlopes v := (rfl)

/-- The slope multiset is empty if all coefficients have infinite valuation. -/
theorem newtonSlopes_eq_zero_of_forall_eq_top {P : SkewMonoidAlgebra K (Multiplicative ℤ)}
    {v : AddValuation K (WithTop ℝ)} (h : ∀ a, v (P.coeff a) = ⊤) :
    P.newtonSlopes v = 0 := by
  have hp := (newtonPolygon_shiftPoly_eq_top_iff P v).mpr h
  rw [newtonSlopes_def]
  exact (Polynomial.newtonSlopes_congr (hp.trans (Polynomial.newtonPolygon_zero v).symm)).trans
    (Polynomial.newtonSlopes_zero v)

/-- The multiplicity of `σ` in `P.newtonSlopes v` equals `P.newtonSlopeMultiplicity v σ`. -/
@[simp]
theorem count_newtonSlopes (P : SkewMonoidAlgebra K (Multiplicative ℤ))
    (v : AddValuation K (WithTop ℝ)) (σ : ℝ) :
    (P.newtonSlopes v).count σ = P.newtonSlopeMultiplicity v σ := by
  by_cases htop : ∀ a : Multiplicative ℤ, v (P.coeff a) = ⊤
  · rw [newtonSlopes_eq_zero_of_forall_eq_top htop, Multiset.count_zero,
      newtonSlopeMultiplicity_eq_zero_of_forall_eq_top htop]
  · have hne : (shiftPoly P).newtonPolygon v ≠ ⊤ :=
      mt (newtonPolygon_shiftPoly_eq_top_iff P v).mp htop
    obtain ⟨a, b, hf⟩ := Polynomial.exists_isFiniteFace_newtonPolygon hne σ
    obtain ⟨hl, hu⟩ := isLeast_and_isGreatest_newtonFace_of_isFiniteFace hf
    rw [newtonSlopes, Polynomial.count_newtonSlopes_of_isFiniteFace hf,
      newtonSlopeMultiplicity_eq_of_isLeast_of_isGreatest hl hu]
    omega

/-- A real number belongs to `P.newtonSlopes v` exactly when its multiplicity is positive. -/
@[simp] theorem mem_newtonSlopes_iff {P : SkewMonoidAlgebra K (Multiplicative ℤ)}
    {v : AddValuation K (WithTop ℝ)} {σ : ℝ} :
    σ ∈ P.newtonSlopes v ↔ 0 < P.newtonSlopeMultiplicity v σ := by
  rw [← Multiset.count_pos, count_newtonSlopes]

/-- The zero operator has no Newton slopes. -/
@[simp] theorem newtonSlopes_zero (v : AddValuation K (WithTop ℝ)) :
    (0 : SkewMonoidAlgebra K (Multiplicative ℤ)).newtonSlopes v = 0 :=
  Multiset.ext.mpr fun _ ↦ by simp

/-- The identity operator has no Newton slopes. -/
@[simp] theorem newtonSlopes_one (v : AddValuation K (WithTop ℝ)) :
    (1 : SkewMonoidAlgebra K (Multiplicative ℤ)).newtonSlopes v = 0 :=
  Multiset.ext.mpr fun _ ↦ by simp

/-- A Laurent monomial has no Newton slopes. -/
@[simp] theorem newtonSlopes_single (v : AddValuation K (WithTop ℝ)) (a : Multiplicative ℤ)
    (x : K) : (single a x).newtonSlopes v = 0 :=
  Multiset.ext.mpr fun _ ↦ by simp

/-- Exponent reversal negates all geometric Newton slopes. -/
@[simp] theorem newtonSlopes_invReverse [MulSemiringAction (Multiplicative ℤ) K]
    (P : SkewMonoidAlgebra K (Multiplicative ℤ)) (v : AddValuation K (WithTop ℝ)) :
    (invReverse K P).newtonSlopes v = (P.newtonSlopes v).map Neg.neg :=
  Multiset.ext.mpr fun σ ↦ by
    conv_rhs => rw [← neg_neg σ]
    rw [Multiset.count_map_eq_count' Neg.neg _ neg_injective, count_newtonSlopes,
      count_newtonSlopes, newtonSlopeMultiplicity_invReverse]

/-- If the finite coefficient valuations of `P` are integral, every Newton slope `σ` is
rational and its reduced denominator divides its multiplicity. -/
theorem exists_rat_eq_and_den_dvd_newtonSlopeMultiplicity {v : AddValuation K (WithTop ℝ)}
    {P : SkewMonoidAlgebra K (Multiplicative ℤ)}
    (hint : ∀ i, v (P.coeff i) ≠ ⊤ → ∃ z : ℤ, v (P.coeff i) = ((z : ℝ) : WithTop ℝ))
    {σ : ℝ} (hσ : σ ∈ P.newtonSlopes v) :
    ∃ q : ℚ, (q : ℝ) = σ ∧ q.den ∣ P.newtonSlopeMultiplicity v σ := by
  have hpos : 0 < P.newtonSlopeMultiplicity v σ := mem_newtonSlopes_iff.mp hσ
  have hne : (shiftPoly P).newtonPolygon v ≠ ⊤ := fun hp ↦ by
    have := (newtonPolygon_shiftPoly_eq_top_iff P v).mp hp
    simp [newtonSlopeMultiplicity_eq_zero_of_forall_eq_top this] at hpos
  obtain ⟨a, b, hf⟩ := Polynomial.exists_isFiniteFace_newtonPolygon hne σ
  have hwidth : b - a = P.newtonSlopeMultiplicity v σ := by
    rw [← Polynomial.count_newtonSlopes_of_isFiniteFace hf, ← newtonSlopes_def, count_newtonSlopes]
  have hab : a < b := by omega
  obtain ⟨q, hq, hdvd⟩ :=
    ((shiftPoly P).isLowerConvexEnvelope_newtonPolygon v).exists_rat_eq_and_den_dvd_of_isFiniteFace
      (fun n hn ↦ by rw [coeff_shiftPoly] at hn ⊢; exact hint _ hn) hf hab
  exact ⟨q, hq, hwidth ▸ hdvd⟩

section Mul

variable [MulSemiringAction (Multiplicative ℤ) K] {v : AddValuation K (WithTop ℝ)}
  (hv : ∀ (a : Multiplicative ℤ) (x : K), v (a • x) = v x)

include hv in
/-- A unit has no Newton slopes when the coefficient action preserves the valuation. -/
theorem newtonSlopes_eq_zero_of_isUnit {P : SkewMonoidAlgebra K (Multiplicative ℤ)}
    (hP : IsUnit P) : P.newtonSlopes v = 0 :=
  Multiset.ext.mpr fun _ ↦ by simp [newtonSlopeMultiplicity_eq_zero_of_isUnit hv hP]

include hv in
/-- Left multiplication by a unit preserves slopes when the action preserves the valuation. -/
theorem newtonSlopes_mul_left_of_isUnit {P Q : SkewMonoidAlgebra K (Multiplicative ℤ)}
    (hP : IsUnit P) : (P * Q).newtonSlopes v = Q.newtonSlopes v :=
  Multiset.ext.mpr fun _ ↦ by simp [newtonSlopeMultiplicity_mul_left_of_isUnit hv hP]

include hv in
/-- Right multiplication by a unit preserves slopes when the action preserves the valuation. -/
theorem newtonSlopes_mul_right_of_isUnit {P Q : SkewMonoidAlgebra K (Multiplicative ℤ)}
    (hQ : IsUnit Q) : (P * Q).newtonSlopes v = P.newtonSlopes v :=
  Multiset.ext.mpr fun _ ↦ by simp [newtonSlopeMultiplicity_mul_right_of_isUnit hv hQ]

include hv in
/-- Newton slope multisets add under multiplication when both factors have a coefficient of finite
valuation and the coefficient action preserves the valuation. -/
theorem newtonSlopes_mul_of_exists_ne_top {P Q : SkewMonoidAlgebra K (Multiplicative ℤ)}
    (hP : ∃ i, v (P.coeff i) ≠ ⊤) (hQ : ∃ i, v (Q.coeff i) ≠ ⊤) :
    (P * Q).newtonSlopes v = P.newtonSlopes v + Q.newtonSlopes v :=
  Multiset.ext.mpr fun _ ↦ by simp [newtonSlopeMultiplicity_mul_of_exists_ne_top hv hP hQ]

end Mul

section Window

variable {v : AddValuation K (WithTop ℝ)}

private theorem lower_endpoint_of_window
    {P : SkewMonoidAlgebra K (Multiplicative ℤ)} {a : ℤ}
    (hlo : ∀ i : ℤ, i < a → P.coeff (ofAdd i) = 0)
    (ha : v (P.coeff (ofAdd a)) ≠ ⊤) :
    P.laurentInfDegree = a ∧ v (shiftPoly P).trailingCoeff ≠ ⊤ := by
  have ha₀ : P.coeff (ofAdd a) ≠ 0 := fun h ↦ ha (h ▸ v.map_zero)
  have hP : P ≠ 0 := ne_zero_of_coeff_ne_zero ha₀
  have hm := (laurentInfDegree_eq_iff hP).mpr ⟨ha₀, hlo⟩
  exact ⟨hm, by rwa [trailingCoeff_shiftPoly, hm]⟩

private theorem upper_endpoint_of_window
    {P : SkewMonoidAlgebra K (Multiplicative ℤ)} {b : ℤ}
    (hhi : ∀ i : ℤ, b < i → P.coeff (ofAdd i) = 0)
    (hb : v (P.coeff (ofAdd b)) ≠ ⊤) :
    P.laurentSupDegree = b ∧ v (shiftPoly P).leadingCoeff ≠ ⊤ := by
  have hb₀ : P.coeff (ofAdd b) ≠ 0 := fun h ↦ hb (h ▸ v.map_zero)
  have hP : P ≠ 0 := ne_zero_of_coeff_ne_zero hb₀
  have hm := (laurentSupDegree_eq_iff hP).mpr ⟨hb₀, hhi⟩
  exact ⟨hm, by rwa [leadingCoeff_shiftPoly, hm]⟩

private theorem endpoints_of_window
    {P : SkewMonoidAlgebra K (Multiplicative ℤ)} {a b : ℤ}
    (hsupp : ∀ i : ℤ, i < a ∨ b < i → P.coeff (ofAdd i) = 0)
    (ha : v (P.coeff (ofAdd a)) ≠ ⊤) (hb : v (P.coeff (ofAdd b)) ≠ ⊤) :
    P.laurentInfDegree = a ∧ P.laurentSupDegree = b ∧
      v (shiftPoly P).trailingCoeff ≠ ⊤ ∧ v (shiftPoly P).leadingCoeff ≠ ⊤ := by
  obtain ⟨hl, ht⟩ := lower_endpoint_of_window (fun i hi ↦ hsupp i (.inl hi)) ha
  obtain ⟨hu, hd⟩ := upper_endpoint_of_window (fun i hi ↦ hsupp i (.inr hi)) hb
  exact ⟨hl, hu, ht, hd⟩

/-- Finite endpoint valuations give the support width as the total slope multiplicity. -/
theorem card_newtonSlopes_of_window
    {P : SkewMonoidAlgebra K (Multiplicative ℤ)} {a b : ℤ}
    (hsupp : ∀ i : ℤ, i < a ∨ b < i → P.coeff (ofAdd i) = 0)
    (ha : v (P.coeff (ofAdd a)) ≠ ⊤) (hb : v (P.coeff (ofAdd b)) ≠ ⊤) :
    (P.newtonSlopes v).card = (b - a).toNat := by
  obtain ⟨hlo, hhi, hl, hu⟩ := endpoints_of_window hsupp ha hb
  rw [newtonSlopes, Polynomial.card_newtonSlopes_of_ne_top _ v hl hu, natDegree_shiftPoly,
    degWidth_eq_toNat_sub, natTrailingDegree_shiftPoly, hlo, hhi, Nat.sub_zero]

/-- If only zero has infinite valuation, the total Newton slope multiplicity is the support
width. -/
@[simp] theorem card_newtonSlopes_eq_degWidth
    (hv : ∀ x, v x = ⊤ → x = 0) (P : SkewMonoidAlgebra K (Multiplicative ℤ)) :
    (P.newtonSlopes v).card = P.degWidth := by
  rw [newtonSlopes_def, Polynomial.card_newtonSlopes _ v hv, natDegree_shiftPoly,
    natTrailingDegree_shiftPoly, Nat.sub_zero]

/-- Any operator supported in `[a, b]` has total Newton slope multiplicity at most
`(b - a).toNat`, truncating negative widths to zero. -/
theorem card_newtonSlopes_le_of_window
    {P : SkewMonoidAlgebra K (Multiplicative ℤ)} {a b : ℤ}
    (hsupp : ∀ i : ℤ, i < a ∨ b < i → P.coeff (ofAdd i) = 0) :
    (P.newtonSlopes v).card ≤ (b - a).toNat := by
  rw [newtonSlopes_def]
  exact (Polynomial.card_newtonSlopes_le_natDegree _ v).trans
    ((natDegree_shiftPoly P).trans_le (degWidth_le_of_window hsupp))

/-- The total slope sum is the difference of the finite endpoint valuations. -/
theorem sum_newtonSlopes_of_window
    {P : SkewMonoidAlgebra K (Multiplicative ℤ)} {a b : ℤ}
    (hsupp : ∀ i : ℤ, i < a ∨ b < i → P.coeff (ofAdd i) = 0)
    (ha : v (P.coeff (ofAdd a)) ≠ ⊤) (hb : v (P.coeff (ofAdd b)) ≠ ⊤) :
    (P.newtonSlopes v).sum =
      (v (P.coeff (ofAdd b))).untop₀ - (v (P.coeff (ofAdd a))).untop₀ := by
  obtain ⟨hlo, hhi, hl, hu⟩ := endpoints_of_window hsupp ha hb
  rw [newtonSlopes, Polynomial.sum_newtonSlopes_of_ne_top _ v hl hu, trailingCoeff_shiftPoly,
    leadingCoeff_shiftPoly, hlo, hhi]

/-- At any real number `γ` not in `P.newtonSlopes v`, the Newton face of an operator supported
above `a` with finite coefficient valuation at `a` is the singleton
`{a + card {σ ∈ P.newtonSlopes v | σ < γ}}`. -/
theorem newtonFace_eq_singleton_of_notMem_newtonSlopes
    {P : SkewMonoidAlgebra K (Multiplicative ℤ)} {a : ℤ} {γ : ℝ}
    (hlo : ∀ i : ℤ, i < a → P.coeff (ofAdd i) = 0)
    (hva : v (P.coeff (ofAdd a)) ≠ ⊤) (hγ : γ ∉ P.newtonSlopes v) :
    P.newtonFace v γ = {a + ((P.newtonSlopes v).filter (· < γ)).card} := by
  obtain ⟨hm, htr⟩ := lower_endpoint_of_window hlo hva
  have hL : (shiftPoly P).newtonPolygon v ≠ ⊤ := by
    rw [ne_eq, newtonPolygon_shiftPoly_eq_top_iff]; push Not
    exact ⟨ofAdd a, hva⟩
  obtain ⟨l, u, hf⟩ := Polynomial.exists_isFiniteFace_newtonPolygon hL γ
  have hcount : ((shiftPoly P).newtonSlopes v).count γ = 0 := by
    rw [← newtonSlopes_def, Multiset.count_eq_zero]
    exact hγ
  rw [Polynomial.count_newtonSlopes_of_isFiniteFace hf] at hcount
  have hlu : l = u := by have := hf.left_le_right; omega
  have hl_eq : l = ((P.newtonSlopes v).filter (· < γ)).card := by
    rw [newtonSlopes_def]
    simpa only [natTrailingDegree_shiftPoly, zero_add] using
      Polynomial.left_eq_natTrailingDegree_add_card_filter_newtonSlopes_lt_of_ne_top htr hf
  obtain ⟨hL, hU⟩ := isLeast_and_isGreatest_newtonFace_of_isFiniteFace hf
  rw [hm, hl_eq] at hL
  rw [hm, ← hlu, hl_eq] at hU
  exact Set.Subset.antisymm (fun x hx ↦ le_antisymm (hU.right hx) (hL.right hx))
    (Set.singleton_subset_iff.mpr hL.left)

end Window

section DivisionRing

variable {L : Type*} [DivisionRing L] {v : AddValuation L (WithTop ℝ)}

/-- Newton slope multisets add under multiplication of nonzero skew Laurent operators over a
division ring when the coefficient action preserves the valuation. -/
theorem newtonSlopes_mul [MulSemiringAction (Multiplicative ℤ) L]
    (hv : ∀ (a : Multiplicative ℤ) (x : L), v (a • x) = v x)
    {P Q : SkewMonoidAlgebra L (Multiplicative ℤ)} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    (P * Q).newtonSlopes v = P.newtonSlopes v + Q.newtonSlopes v :=
  newtonSlopes_mul_of_exists_ne_top hv
    (exists_valuation_coeff_ne_top hP v) (exists_valuation_coeff_ne_top hQ v)

end DivisionRing

/-- When the coefficient action preserves the valuation and the left factor has a finite-valued
coefficient, filtering the product slopes recovers the right factor's slopes if the filter
rejects every left-factor slope and accepts every right-factor slope. -/
theorem newtonSlopes_right_eq_filter_newtonSlopes_of_mul_eq [MulSemiringAction (Multiplicative ℤ) K]
    {v : AddValuation K (WithTop ℝ)}
    (hv : ∀ (a : Multiplicative ℤ) (x : K), v (a • x) = v x)
    {P Q R : SkewMonoidAlgebra K (Multiplicative ℤ)} (h : Q * R = P)
    (hq : ∃ i, v (Q.coeff i) ≠ ⊤)
    (p : ℝ → Prop) [DecidablePred p]
    (hQ : ∀ σ ∈ Q.newtonSlopes v, ¬p σ) (hR : ∀ σ ∈ R.newtonSlopes v, p σ) :
    R.newtonSlopes v = (P.newtonSlopes v).filter p := by
  rw [← h]
  by_cases hr : ∃ i, v (R.coeff i) ≠ ⊤
  · rw [newtonSlopes_mul_of_exists_ne_top hv hq hr, Multiset.filter_add,
      Multiset.filter_eq_nil.mpr hQ, Multiset.filter_eq_self.mpr hR, zero_add]
  push Not at hr
  rw [newtonSlopes_eq_zero_of_forall_eq_top hr,
    newtonSlopes_eq_zero_of_forall_eq_top (forall_valuation_coeff_eq_top_mul_left hv hr),
    Multiset.filter_zero]

/-- When the coefficient action preserves the valuation and the right factor has a finite-valued
coefficient, filtering the product slopes recovers the left factor's slopes if the filter
accepts every left-factor slope and rejects every right-factor slope. -/
theorem newtonSlopes_left_eq_filter_newtonSlopes_of_mul_eq [MulSemiringAction (Multiplicative ℤ) K]
    {v : AddValuation K (WithTop ℝ)}
    (hv : ∀ (a : Multiplicative ℤ) (x : K), v (a • x) = v x)
    {P Q R : SkewMonoidAlgebra K (Multiplicative ℤ)} (h : Q * R = P)
    (hr : ∃ i, v (R.coeff i) ≠ ⊤)
    (p : ℝ → Prop) [DecidablePred p]
    (hQ : ∀ σ ∈ Q.newtonSlopes v, p σ) (hR : ∀ σ ∈ R.newtonSlopes v, ¬p σ) :
    Q.newtonSlopes v = (P.newtonSlopes v).filter p := by
  rw [← h]
  by_cases hq : ∃ i, v (Q.coeff i) ≠ ⊤
  · rw [newtonSlopes_mul_of_exists_ne_top hv hq hr, Multiset.filter_add,
      Multiset.filter_eq_self.mpr hQ, Multiset.filter_eq_nil.mpr hR, add_zero]
  push Not at hq
  rw [newtonSlopes_eq_zero_of_forall_eq_top hq,
    newtonSlopes_eq_zero_of_forall_eq_top (forall_valuation_coeff_eq_top_mul_right hq),
    Multiset.filter_zero]

end SkewMonoidAlgebra
