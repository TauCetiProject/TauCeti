/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NewtonPolygon.SkewLaurent.Basic
public import TauCeti.NumberTheory.NewtonPolygon.Slopes
import TauCeti.Algebra.SkewMonoidAlgebra.Laurent.Support
import TauCeti.Analysis.Convex.Sequence.Rationality
import TauCeti.Data.Int.Cast.Basic

/-!
# Newton slope multisets of skew Laurent operators

For a skew Laurent operator `P : SkewMonoidAlgebra K (Multiplicative ℤ)` and a real additive
valuation `v : AddValuation K (WithTop ℝ)`, shifting the finite support of `P` to begin at `0`
yields a polynomial over `K` whose lower Newton polygon is a horizontal translate of that of `P`.
Pulling back `Polynomial.newtonSlopes` defines the *Newton slope multiset* `P.newtonSlopes v`,
whose multiplicities agree with `SkewMonoidAlgebra.newtonSlopeMultiplicity`.

This packages the arithmetic of the Newton polygon for skew Laurent operators: additivity under
multiplication, invariance under units, negation under exponent reversal, the total multiplicity
(support width) and degree (endpoint valuation difference) formulas, rationality with denominator
dividing multiplicity for integer-valued valuations, and singleton-face locations at non-slopes.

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

private def shiftPoly (P : SkewMonoidAlgebra K (Multiplicative ℤ)) : K[X] :=
  let f : ℕ → Multiplicative ℤ := fun n ↦ ofAdd (P.laurentInfDegree + n)
  have hf : Function.Injective f := by
    intro i j h
    simpa [f] using h
  .ofCoeff (P.coeff.comapDomain f hf.injOn)

private theorem coeff_shiftPoly (P : SkewMonoidAlgebra K (Multiplicative ℤ)) (n : ℕ) :
    (shiftPoly P).coeff n = P.coeff (ofAdd (P.laurentInfDegree + n)) := rfl

private theorem coeff_shiftPoly_of_le {P : SkewMonoidAlgebra K (Multiplicative ℤ)} {i : ℤ}
    (hi : P.laurentInfDegree ≤ i) :
    (shiftPoly P).coeff (i - P.laurentInfDegree).toNat = P.coeff (ofAdd i) := by
  rw [coeff_shiftPoly, Int.toNat_of_nonneg (by omega), add_sub_cancel]

private theorem shiftPoly_newtonPolygon_eq_top_iff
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

private theorem isLeast_and_isGreatest_newtonFace_of_isFiniteFace
    {P : SkewMonoidAlgebra K (Multiplicative ℤ)} {v : AddValuation K (WithTop ℝ)}
    {σ : ℝ} {a b : ℕ} (hf : IsFiniteFace ((shiftPoly P).newtonPolygon v) σ a b) :
    IsLeast (P.newtonFace v σ) (P.laurentInfDegree + a) ∧
      IsGreatest (P.newtonFace v σ) (P.laurentInfDegree + b) := by
  obtain ⟨c, hc, hface⟩ := hf.exists_intercept
  have henv := (shiftPoly P).isLowerConvexEnvelope_newtonPolygon v
  have hva : v (P.coeff (ofAdd (P.laurentInfDegree + a))) = ((c + σ * a : ℝ) : WithTop ℝ) := by
    rw [← coeff_shiftPoly, ← henv.eq_left_of_isFiniteFace hf]
    exact mem_supportingFace.mp (hface.symm.subset ⟨le_rfl, hf.left_le_right⟩)
  have hvb : v (P.coeff (ofAdd (P.laurentInfDegree + b))) = ((c + σ * b : ℝ) : WithTop ℝ) := by
    rw [← coeff_shiftPoly, ← henv.eq_right_of_isFiniteFace hf]
    exact mem_supportingFace.mp (hface.symm.subset ⟨hf.left_le_right, le_rfl⟩)
  let c' : ℝ := c - σ * P.laurentInfDegree
  have hline (i : ℤ) : c' + σ * i = c + σ * ((i : ℝ) - P.laurentInfDegree) := by dsimp [c']; ring
  have hle (i : ℤ) : ((c' + σ * i : ℝ) : WithTop ℝ) ≤ v (P.coeff (ofAdd i)) := by
    by_cases hi : i < P.laurentInfDegree
    · rw [coeff_eq_zero_of_lt_laurentInfDegree_or_laurentSupDegree_lt (.inl hi), v.map_zero]
      exact le_top
    · set n := (i - P.laurentInfDegree).toNat
      have hnr := Int.cast_toNat_sub_of_le (R := ℝ) (not_lt.mp hi)
      have h1 := (isSupportingLine_iff_forall.mp hc n).trans (henv.le n)
      rw [coeff_shiftPoly_of_le (not_lt.mp hi)] at h1
      rwa [hline i, ← hnr]
  have hc' : intSupportingValue (fun n ↦ v (P.coeff (ofAdd n))) σ = (c' : EReal) :=
    intSupportingValue_eq_of_forall_le_of_eq hle (by
      rw [hva, hline]; congr 1; push_cast; ring)
  have hbound {i : ℤ} (hi : i ∈ P.newtonFace v σ) :
      P.laurentInfDegree + a ≤ i ∧ i ≤ P.laurentInfDegree + b := by
    rw [mem_newtonFace_iff_of_intSupportingValue_eq hc'] at hi
    have hge : P.laurentInfDegree ≤ i := not_lt.mp fun hlt ↦
      WithTop.coe_ne_top
        (by
          rw [coeff_eq_zero_of_lt_laurentInfDegree_or_laurentSupDegree_lt (.inl hlt),
            v.map_zero] at hi
          exact hi.symm)
    set n := (i - P.laurentInfDegree).toNat
    have hnr := Int.cast_toNat_sub_of_le (R := ℝ) hge
    have hpoly_eq : (shiftPoly P).newtonPolygon v n = ((c + σ * n : ℝ) : WithTop ℝ) :=
      le_antisymm ((henv.le n).trans_eq (by rw [coeff_shiftPoly_of_le hge, hi, hline, hnr]))
        (isSupportingLine_iff_forall.mp hc n)
    have hmem : a ≤ n ∧ n ≤ b := Set.mem_Icc.mp (hface.subset (mem_supportingFace.mpr hpoly_eq))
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

/-- The multiplicity of `σ` in `P.newtonSlopes v` equals `P.newtonSlopeMultiplicity v σ`. -/
@[simp]
theorem count_newtonSlopes (P : SkewMonoidAlgebra K (Multiplicative ℤ))
    (v : AddValuation K (WithTop ℝ)) (σ : ℝ) :
    (P.newtonSlopes v).count σ = P.newtonSlopeMultiplicity v σ := by
  by_cases htop : ∀ a : Multiplicative ℤ, v (P.coeff a) = ⊤
  · have hp : (shiftPoly P).newtonPolygon v = ⊤ := (shiftPoly_newtonPolygon_eq_top_iff P v).mpr htop
    have hempty : P.newtonSlopes v = 0 := by
      rw [newtonSlopes, Polynomial.newtonSlopes_def, Multiset.map_eq_zero, Finset.val_eq_zero,
        Set.Finite.toFinset_eq_empty]
      ext n
      simp [mem_finiteEdges, hp]
    rw [hempty, Multiset.count_zero, newtonSlopeMultiplicity_eq_zero_of_forall_eq_top htop]
  · have hne : (shiftPoly P).newtonPolygon v ≠ ⊤ :=
      mt (shiftPoly_newtonPolygon_eq_top_iff P v).mp htop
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

/-- For a valuation taking only integral finite values, every Newton slope `σ` of `P` is
rational and its reduced denominator divides its multiplicity. -/
theorem exists_rat_eq_and_den_dvd_newtonSlopeMultiplicity {v : AddValuation K (WithTop ℝ)}
    (hint : ∀ x : K, v x ≠ ⊤ → ∃ z : ℤ, v x = ((z : ℝ) : WithTop ℝ))
    {P : SkewMonoidAlgebra K (Multiplicative ℤ)} {σ : ℝ} (hσ : σ ∈ P.newtonSlopes v) :
    ∃ q : ℚ, (q : ℝ) = σ ∧ q.den ∣ P.newtonSlopeMultiplicity v σ := by
  have hpos : 0 < P.newtonSlopeMultiplicity v σ := mem_newtonSlopes_iff.mp hσ
  have hne : (shiftPoly P).newtonPolygon v ≠ ⊤ := fun hp ↦ by
    have := (shiftPoly_newtonPolygon_eq_top_iff P v).mp hp
    simp [newtonSlopeMultiplicity_eq_zero_of_forall_eq_top this] at hpos
  obtain ⟨a, b, hf⟩ := Polynomial.exists_isFiniteFace_newtonPolygon hne σ
  obtain ⟨hl, hu⟩ := isLeast_and_isGreatest_newtonFace_of_isFiniteFace hf
  have hwidth : b - a = P.newtonSlopeMultiplicity v σ := by
    rw [newtonSlopeMultiplicity_eq_of_isLeast_of_isGreatest hl hu]; omega
  have hab : a < b := by omega
  obtain ⟨q, hq, hdvd⟩ :=
    ((shiftPoly P).isLowerConvexEnvelope_newtonPolygon v).exists_rat_eq_and_den_dvd_of_isFiniteFace
      (fun n hn ↦ hint _ hn) hf hab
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
/-- Left multiplication by a unit preserves the Newton slope multiset. -/
theorem newtonSlopes_mul_left_of_isUnit {P Q : SkewMonoidAlgebra K (Multiplicative ℤ)}
    (hP : IsUnit P) : (P * Q).newtonSlopes v = Q.newtonSlopes v :=
  Multiset.ext.mpr fun _ ↦ by simp [newtonSlopeMultiplicity_mul_left_of_isUnit hv hP]

include hv in
/-- Right multiplication by a unit preserves the Newton slope multiset. -/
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

private theorem shiftPoly_natTrailingDegree_eq_zero {P : SkewMonoidAlgebra K (Multiplicative ℤ)}
    {a : ℤ} (hlo : ∀ i : ℤ, i < a → P.coeff (ofAdd i) = 0) (ha : P.coeff (ofAdd a) ≠ 0) :
    (shiftPoly P).natTrailingDegree = 0 := by
  refine Polynomial.natTrailingDegree_eq_zero_of_constantCoeff_ne_zero ?_
  rw [Polynomial.constantCoeff_apply, coeff_shiftPoly,
    (laurentInfDegree_eq_iff (show P ≠ 0 from fun e ↦ ha (by simp [e]))).mpr
        ⟨ha, hlo⟩]
  simpa using ha

private theorem shiftPoly_natDegree_eq {P : SkewMonoidAlgebra K (Multiplicative ℤ)} {a b : ℤ}
    (hab : a ≤ b) (hsupp : ∀ i : ℤ, i < a ∨ b < i → P.coeff (ofAdd i) = 0)
    (ha : P.coeff (ofAdd a) ≠ 0) (hb : P.coeff (ofAdd b) ≠ 0) :
    (shiftPoly P).natDegree = (b - a).toNat := by
  have hm : P.laurentInfDegree = a :=
      (laurentInfDegree_eq_iff (show P ≠ 0 from fun e ↦ ha (by simp [e]))).mpr
        ⟨ha, (fun i hi ↦ hsupp i (.inl hi))⟩
  refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ by
      rw [coeff_shiftPoly, hm]; exact hsupp _ (.inr (by omega)))
    (by rw [← hm, coeff_shiftPoly_of_le (hm.le.trans hab)]; exact hb)

variable {v : AddValuation K (WithTop ℝ)}

/-- The total multiplicity of the Newton slopes of an operator supported in `[a, b]` with nonzero
endpoints equals the support width `b - a`. -/
theorem card_newtonSlopes_of_window
    (hv : ∀ x, v x = ⊤ → x = 0) {P : SkewMonoidAlgebra K (Multiplicative ℤ)} {a b : ℤ}
    (hab : a ≤ b) (hsupp : ∀ i : ℤ, i < a ∨ b < i → P.coeff (ofAdd i) = 0)
    (ha : P.coeff (ofAdd a) ≠ 0) (hb : P.coeff (ofAdd b) ≠ 0) :
    (P.newtonSlopes v).card = (b - a).toNat := by
  rw [newtonSlopes, Polynomial.card_newtonSlopes _ v hv,
    shiftPoly_natDegree_eq hab hsupp ha hb,
    shiftPoly_natTrailingDegree_eq_zero (fun i hi ↦ hsupp i (.inl hi)) ha, Nat.sub_zero]

/-- The total Newton slope multiplicity is the support width. -/
@[simp] theorem card_newtonSlopes_eq_degWidth
    (hv : ∀ x, v x = ⊤ → x = 0) (P : SkewMonoidAlgebra K (Multiplicative ℤ)) :
    (P.newtonSlopes v).card = P.degWidth := by
  by_cases hP : P = 0
  · simp [hP]
  let l := P.laurentInfDegree
  obtain ⟨hl, hlo⟩ := (laurentInfDegree_eq_iff hP (d := l)).mp rfl
  let u := P.laurentSupDegree
  obtain ⟨hu, hhi⟩ := (laurentSupDegree_eq_iff hP (d := u)).mp rfl
  have hlu := not_lt.mp (fun h ↦ hu (hlo u h))
  rw [card_newtonSlopes_of_window hv hlu (fun i h ↦ h.elim (hlo i) (hhi i)) hl hu]
  exact (degWidth_eq_toNat_sub P).symm

/-- Any operator supported in `[a, b]` has total Newton slope multiplicity at most
`(b - a).toNat`, truncating negative widths to zero. -/
theorem card_newtonSlopes_le_of_window
    (hv : ∀ x, v x = ⊤ → x = 0) {P : SkewMonoidAlgebra K (Multiplicative ℤ)} {a b : ℤ}
    (hsupp : ∀ i : ℤ, i < a ∨ b < i → P.coeff (ofAdd i) = 0) :
    (P.newtonSlopes v).card ≤ (b - a).toNat := by
  rw [card_newtonSlopes_eq_degWidth hv]
  exact degWidth_le_of_window hsupp

/-- The sum of the geometric Newton slopes (counted with multiplicity) of an operator supported
in `[a, b]` with nonzero endpoints equals `v(P_b) - v(P_a)`. -/
theorem sum_newtonSlopes_of_window
    (hv : ∀ x, v x = ⊤ → x = 0) {P : SkewMonoidAlgebra K (Multiplicative ℤ)} {a b : ℤ}
    (hab : a ≤ b) (hsupp : ∀ i : ℤ, i < a ∨ b < i → P.coeff (ofAdd i) = 0)
    (ha : P.coeff (ofAdd a) ≠ 0) (hb : P.coeff (ofAdd b) ≠ 0) :
    (P.newtonSlopes v).sum =
      (v (P.coeff (ofAdd b))).untop₀ - (v (P.coeff (ofAdd a))).untop₀ := by
  have hm : P.laurentInfDegree = a :=
      (laurentInfDegree_eq_iff (show P ≠ 0 from fun e ↦ ha (by simp [e]))).mpr
        ⟨ha, (fun i hi ↦ hsupp i (.inl hi))⟩
  have hd : (shiftPoly P).natDegree = (b - a).toNat := shiftPoly_natDegree_eq hab hsupp ha hb
  have ht : (shiftPoly P).natTrailingDegree = 0 :=
    shiftPoly_natTrailingDegree_eq_zero (fun i hi ↦ hsupp i (.inl hi)) ha
  rw [newtonSlopes, Polynomial.sum_newtonSlopes _ v hv,
    Polynomial.leadingCoeff, hd, ← hm, coeff_shiftPoly_of_le (hm.le.trans hab),
    Polynomial.trailingCoeff, ht, coeff_shiftPoly, hm, Nat.cast_zero, add_zero]

/-- At any real number `γ` not in `P.newtonSlopes v`, the Newton face of an operator supported
above `a` with nonzero coefficient at `a` is the singleton
`{a + card {σ ∈ P.newtonSlopes v | σ < γ}}`. -/
theorem newtonFace_eq_singleton_of_notMem_newtonSlopes
    (hv : ∀ x, v x = ⊤ → x = 0)
    {P : SkewMonoidAlgebra K (Multiplicative ℤ)} {a : ℤ} {γ : ℝ}
    (hlo : ∀ i : ℤ, i < a → P.coeff (ofAdd i) = 0)
    (ha : P.coeff (ofAdd a) ≠ 0) (hγ : γ ∉ P.newtonSlopes v) :
    P.newtonFace v γ = {a + ((P.newtonSlopes v).filter (· < γ)).card} := by
  have hm : P.laurentInfDegree = a :=
    (laurentInfDegree_eq_iff (show P ≠ 0 from fun e ↦ ha (by simp [e]))).mpr
        ⟨ha, hlo⟩
  have ht : (shiftPoly P).natTrailingDegree = 0 :=
    shiftPoly_natTrailingDegree_eq_zero hlo ha
  have hL : (shiftPoly P).newtonPolygon v ≠ ⊤ := by
    rw [ne_eq, shiftPoly_newtonPolygon_eq_top_iff]; push Not
    exact ⟨ofAdd a, mt (hv _) ha⟩
  obtain ⟨l, u, hf⟩ := Polynomial.exists_isFiniteFace_newtonPolygon hL γ
  have hcount : ((shiftPoly P).newtonSlopes v).count γ = 0 := Multiset.count_eq_zero.mpr hγ
  rw [Polynomial.count_newtonSlopes_of_isFiniteFace hf] at hcount
  have hlu : l = u := by have := hf.left_le_right; omega
  have hl_eq := Polynomial.left_eq_natTrailingDegree_add_card_filter_newtonSlopes_lt
    hv hf
  rw [ht, zero_add] at hl_eq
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

/-- Filtering the slopes of a product recovers the slopes of the selected factor. -/
theorem filter_newtonSlopes_mul [MulSemiringAction (Multiplicative ℤ) L]
    (hv : ∀ (a : Multiplicative ℤ) (x : L), v (a • x) = v x)
    {P Q R : SkewMonoidAlgebra L (Multiplicative ℤ)} (h : Q * R = P) (hq : Q ≠ 0) (hr : R ≠ 0)
    (p : ℝ → Prop) [DecidablePred p]
    (hQ : ∀ σ ∈ Q.newtonSlopes v, ¬p σ) (hR : ∀ σ ∈ R.newtonSlopes v, p σ) :
    R.newtonSlopes v = (P.newtonSlopes v).filter p := by
  rw [← h, newtonSlopes_mul hv hq hr, Multiset.filter_add, Multiset.filter_eq_nil.mpr hQ,
    Multiset.filter_eq_self.mpr hR, zero_add]

end DivisionRing

end SkewMonoidAlgebra
