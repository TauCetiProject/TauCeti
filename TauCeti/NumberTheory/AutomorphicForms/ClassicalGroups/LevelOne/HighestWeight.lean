/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.AutomorphicForms.ClassicalGroups.LevelOne.Weights
import Mathlib.Algebra.Ring.Int.Parity

/-!
# Highest weights of classical groups and their dual infinitesimal weights

Let `G` be one of `Sp_{2n}`, `SO_{2n+1}` or `SO_{2n}`, with dual group of standard dimension
`m = 2n + 1`, `2n` and `2n` respectively. A dominant integral weight `λ` of `G`, written in the
standard coordinates of its diagonal torus, has infinitesimal character `λ + ρ`; read through the
standard representation of the dual group it is the symmetric weight vector `w(λ)` of length `m`
whose positive coordinates are

* `λᵢ + n + 1 - i` for `Sp_{2n}` (`λ₁ ≥ ⋯ ≥ λₙ ≥ 0`), completed by a middle `0`;
* `λᵢ + n + 1/2 - i` for `SO_{2n+1}` (`λ₁ ≥ ⋯ ≥ λₙ ≥ 0`);
* `|λᵢ| + n - i` for `SO_{2n}` (`λ₁ ≥ ⋯ ≥ λ_{n-1} ≥ |λₙ|`),

followed by their negatives (indices `i` are one-based here). These vectors are the archimedean
weights through which level-one Siegel modular forms and algebraic modular forms of classical
groups are matched with level-one cuspidal representations of general linear groups.

This file defines the three maps into `TauCeti.ModularForm.ClassicalWeightVector`, proves that
their images are regular (for `SO_{2n}` exactly when `n` is even or `λₙ ≠ 0`), and inverts them on
their images: the regular vectors of odd length for `Sp_{2n}`, the regular vectors with odd doubled
coordinates (non-integral weights) of even length for `SO_{2n+1}`, and the regular integral vectors
of length divisible by four for `SO_{2n}`. In type `D` the map only sees `λ` up to the sign of
`λₙ`, that is up to the outer automorphism, so the inverse is defined on the normalized weights
with `λₙ ≥ 0`. Weight vectors are stored through doubled coordinates, so all statements are about
integers.

## Main definitions

* `TauCeti.ModularForm.ClassicalWeightVector.ofSymplectic`,
  `TauCeti.ModularForm.ClassicalWeightVector.ofOddOrthogonal`,
  `TauCeti.ModularForm.ClassicalWeightVector.ofEvenOrthogonal`: the map `λ ↦ w(λ)` for
  `Sp_{2n}`, `SO_{2n+1}` and `SO_{2n}`.
* `TauCeti.ModularForm.ClassicalWeightVector.IsIntegral`: all weights are integers.
* `TauCeti.ModularForm.ClassicalWeightVector.symplecticEquiv`,
  `TauCeti.ModularForm.ClassicalWeightVector.oddOrthogonalEquiv`,
  `TauCeti.ModularForm.ClassicalWeightVector.evenOrthogonalEquiv`: the three maps as bijections
  onto their images.

## Main results

* `TauCeti.ModularForm.ClassicalWeightVector.isRegular_iff_lt_of_two_mul_add_one_lt`: a weight
  vector is regular exactly when its coordinates before the middle strictly decrease and, unless
  `4 ∣ m`, are positive.
* `TauCeti.ModularForm.ClassicalWeightVector.isRegular_ofSymplectic`,
  `TauCeti.ModularForm.ClassicalWeightVector.isRegular_ofOddOrthogonal`,
  `TauCeti.ModularForm.ClassicalWeightVector.isRegular_ofEvenOrthogonal_iff`: regularity of
  `w(λ)`.
* `TauCeti.ModularForm.ClassicalWeightVector.ofEvenOrthogonal_eq_ofEvenOrthogonal_iff`: two
  weights of `SO_{2n}` have the same image exactly when their coordinates agree up to sign.

## References

* G. Chenevier, O. Taïbi, *Discrete series multiplicities for classical groups over `ℤ` and
  level 1 algebraic cusp forms*, Publ. Math. IHÉS 131 (2020), §1.4.
-/

public section

namespace TauCeti.ModularForm

namespace ClassicalWeightVector

variable {m n : ℕ}

/-! ### The coordinates before the middle -/

/-- The middle coordinate of a weight vector of odd length is zero. -/
theorem doubledCoords_eq_zero_of_two_mul_add_one_eq (w : ClassicalWeightVector m) {k : Fin m}
    (hk : 2 * (k : ℕ) + 1 = m) : w.doubledCoords k = 0 := by
  have h : k.rev = k := Fin.ext (by rw [Fin.val_rev]; omega)
  have := w.doubledCoords_rev k
  rw [h] at this
  omega

/-- The coordinates before the middle of a weight vector are nonnegative. -/
theorem zero_le_doubledCoords_of_two_mul_add_one_lt (w : ClassicalWeightVector m) {k : Fin m}
    (hk : 2 * (k : ℕ) + 1 < m) : 0 ≤ w.doubledCoords k := by
  have hle : k ≤ k.rev := Fin.le_def.2 (by rw [Fin.val_rev]; omega)
  have := w.toDominantWeight.antitone hle
  rw [← doubledCoords_apply, ← doubledCoords_apply, doubledCoords_rev] at this
  omega

/-- A weight vector is determined by its coordinates before the middle. -/
theorem ext_of_two_mul_add_one_lt {v w : ClassicalWeightVector m}
    (h : ∀ k : Fin m, 2 * (k : ℕ) + 1 < m → v.doubledCoords k = w.doubledCoords k) : v = w := by
  refine doubledCoords_injective (funext fun k => ?_)
  rcases lt_trichotomy (2 * (k : ℕ) + 1) m with hk | hk | hk
  · exact h k hk
  · rw [v.doubledCoords_eq_zero_of_two_mul_add_one_eq hk,
      w.doubledCoords_eq_zero_of_two_mul_add_one_eq hk]
  · have := h k.rev (by rw [Fin.val_rev]; omega)
    rw [v.doubledCoords_rev, w.doubledCoords_rev] at this
    exact neg_injective this

/-- A weight vector is regular exactly when its coordinates before the middle strictly
decrease and, unless `4 ∣ m`, are positive. -/
theorem isRegular_iff_lt_of_two_mul_add_one_lt (w : ClassicalWeightVector m) :
    w.IsRegular ↔
      (∀ ⦃i j : Fin m⦄, i < j → 2 * (j : ℕ) + 1 < m → w.doubledCoords j < w.doubledCoords i) ∧
        (¬ 4 ∣ m → ∀ k : Fin m, 2 * (k : ℕ) + 1 < m → 0 < w.doubledCoords k) := by
  constructor
  · intro h
    rw [isRegular_iff_no_repeated_coordinates_except_central_zero] at h
    refine ⟨fun i j hij hj => ?_, fun h4 k hk => ?_⟩
    · refine lt_of_le_of_ne (w.toDominantWeight.antitone hij.le) fun heq => ?_
      have := (h hij heq.symm).2.2.1
      omega
    · have hlt : k < k.rev := Fin.lt_def.2 (by rw [Fin.val_rev]; omega)
      have hanti := w.toDominantWeight.antitone hlt.le
      rw [← doubledCoords_apply, ← doubledCoords_apply, doubledCoords_rev] at hanti
      have hnonneg := w.zero_le_doubledCoords_of_two_mul_add_one_lt hk
      refine lt_of_le_of_ne hnonneg fun h0 => h4 (h hlt ?_).1
      rw [doubledCoords_rev]
      omega
  · rintro ⟨hstrict, hpos⟩
    rw [isRegular_def]
    intro i j hij hnot
    rcases lt_or_ge (2 * (j : ℕ) + 1) m with hj | hj
    · exact hstrict (Fin.lt_def.2 (by omega)) hj
    rcases lt_or_ge m (2 * (i : ℕ) + 1) with hi | hi
    · -- Both indices lie after the middle: reflect them before it.
      have := hstrict (i := j.rev) (j := i.rev) (Fin.lt_def.2 (by simp only [Fin.val_rev]; omega))
        (by rw [Fin.val_rev]; omega)
      rw [doubledCoords_rev, doubledCoords_rev] at this
      omega
    rcases eq_or_lt_of_le hi with hi | hi
    · -- `i` is the middle of an odd-length vector.
      rw [w.doubledCoords_eq_zero_of_two_mul_add_one_eq hi, ← neg_neg (w.doubledCoords j),
        ← doubledCoords_rev, neg_lt_zero]
      exact hpos (by omega) _ (by rw [Fin.val_rev]; omega)
    rcases eq_or_lt_of_le hj with hj | hj
    · -- `j` is the middle of an odd-length vector.
      rw [w.doubledCoords_eq_zero_of_two_mul_add_one_eq hj.symm]
      exact hpos (by omega) i (by omega)
    · -- `i` and `j` are the two central indices of an even-length vector.
      have hrev : j.rev = i := Fin.ext (by rw [Fin.val_rev]; omega)
      have hi4 : ¬ 4 ∣ m := fun h4 => hnot ⟨h4, by omega⟩
      rw [← neg_neg (w.doubledCoords j), ← doubledCoords_rev, hrev]
      have := hpos hi4 i (by omega)
      omega

/-! ### Weight vectors with prescribed coordinates before the middle -/

/-- The symmetric vector of length `m` whose coordinates before the middle are those of `a`, those
after it their negatives in reverse order, and whose middle coordinate (for odd `m`) is `0`. -/
private def halfExt (a : Fin n → ℤ) (hm : m / 2 = n) (k : Fin m) : ℤ :=
  if h : 2 * (k : ℕ) + 1 < m then a ⟨k, by omega⟩
  else if h' : m < 2 * (k : ℕ) + 1 then -a ⟨m - 1 - k, by omega⟩
  else 0

private theorem halfExt_of_lt (a : Fin n → ℤ) (hm : m / 2 = n) {k : Fin m}
    (hk : 2 * (k : ℕ) + 1 < m) : halfExt a hm k = a ⟨k, by omega⟩ := by
  simp [halfExt, hk]

private theorem antitone_halfExt {a : Fin n → ℤ} (hm : m / 2 = n) (ha : Antitone a)
    (h0 : ∀ i, 0 ≤ a i) : Antitone (halfExt a hm) := by
  intro k k' hkk'
  have hkk'' : (k : ℕ) ≤ k' := hkk'
  simp only [halfExt]
  split_ifs <;> first
    | omega
    | (apply ha; simp only [Fin.mk_le_mk]; omega)
    | (rw [neg_le_neg_iff]; apply ha; simp only [Fin.mk_le_mk]; omega)
    | exact le_trans (neg_nonpos.2 (h0 _)) (h0 _)
    | exact h0 _
    | exact neg_nonpos.2 (h0 _)

private theorem halfExt_rev (a : Fin n → ℤ) (hm : m / 2 = n) (k : Fin m) :
    halfExt a hm k.rev = -halfExt a hm k := by
  simp only [halfExt, Fin.val_rev]
  split_ifs <;> first
    | omega
    | (rw [neg_neg]; congr 1; ext; simp only; omega)
    | (congr 2; ext; simp only; omega)

private theorem halfExt_modEq {a : Fin n → ℤ} (hm : m / 2 = n) {c : ℤ}
    (hp : ∀ i, a i ≡ c [ZMOD 2]) (hc : Odd m → c ≡ 0 [ZMOD 2]) (k : Fin m) :
    halfExt a hm k ≡ c [ZMOD 2] := by
  simp only [halfExt]
  split_ifs with h1 h2
  · exact hp _
  · have := hp ⟨m - 1 - k, by omega⟩
    simp only [Int.ModEq] at this ⊢
    omega
  · exact (hc ⟨k, by omega⟩).symm

/-- The weight vector whose coordinates before the middle are those of the antitone nonnegative
vector `a`, all congruent to `c` modulo `2`, with `c` even when there is a middle coordinate. -/
private def ofHalf (a : Fin n → ℤ) (hm : m / 2 = n) (ha : Antitone a) (h0 : ∀ i, 0 ≤ a i)
    (c : ℤ) (hp : ∀ i, a i ≡ c [ZMOD 2]) (hc : Odd m → c ≡ 0 [ZMOD 2]) :
    ClassicalWeightVector m :=
  ofDoubledCoords (halfExt a hm) (antitone_halfExt hm ha h0) (halfExt_rev a hm)
    fun i j => (halfExt_modEq hm hp hc i).trans (halfExt_modEq hm hp hc j).symm

private theorem doubledCoords_ofHalf_of_lt {a : Fin n → ℤ} {hm : m / 2 = n} {ha : Antitone a}
    {h0 : ∀ i, 0 ≤ a i} {c : ℤ} {hp : ∀ i, a i ≡ c [ZMOD 2]} {hc : Odd m → c ≡ 0 [ZMOD 2]}
    {k : Fin m} (hk : 2 * (k : ℕ) + 1 < m) :
    (ofHalf a hm ha h0 c hp hc).doubledCoords k = a ⟨k, by omega⟩ := by
  rw [ofHalf, doubledCoords_ofDoubledCoords, halfExt_of_lt a hm hk]

private theorem isRegular_ofHalf_iff {a : Fin n → ℤ} {hm : m / 2 = n} {ha : Antitone a}
    {h0 : ∀ i, 0 ≤ a i} {c : ℤ} {hp : ∀ i, a i ≡ c [ZMOD 2]} {hc : Odd m → c ≡ 0 [ZMOD 2]} :
    (ofHalf a hm ha h0 c hp hc).IsRegular ↔ StrictAnti a ∧ (¬ 4 ∣ m → ∀ i, 0 < a i) := by
  rw [isRegular_iff_lt_of_two_mul_add_one_lt]
  constructor
  · rintro ⟨hstrict, hpos⟩
    refine ⟨fun i j hij => ?_, fun h4 i => ?_⟩
    · have := hstrict (i := Fin.castLE (by omega) i) (j := Fin.castLE (by omega) j) hij
        (by simp only [Fin.val_castLE]; omega)
      rwa [doubledCoords_ofHalf_of_lt (by simp only [Fin.val_castLE]; omega),
        doubledCoords_ofHalf_of_lt (by simp only [Fin.val_castLE]; omega)] at this
    · have := hpos h4 (Fin.castLE (by omega) i) (by simp only [Fin.val_castLE]; omega)
      rwa [doubledCoords_ofHalf_of_lt (by simp only [Fin.val_castLE]; omega)] at this
  · rintro ⟨hstrict, hpos⟩
    refine ⟨fun i j hij hj => ?_, fun h4 k hk => ?_⟩
    · rw [doubledCoords_ofHalf_of_lt hj, doubledCoords_ofHalf_of_lt (by omega)]
      exact hstrict (Fin.lt_def.2 hij)
    · rw [doubledCoords_ofHalf_of_lt hk]
      exact hpos h4 _

/-- A weight vector is determined by its coordinates before the middle, indexed by `Fin n` for
`n = m / 2`. -/
private theorem ext_of_castLE {v w : ClassicalWeightVector m} (hm : m / 2 = n)
    (h : ∀ i : Fin n, v.doubledCoords (Fin.castLE (by omega) i) =
      w.doubledCoords (Fin.castLE (by omega) i)) : v = w :=
  ext_of_two_mul_add_one_lt fun k hk => h ⟨k, by omega⟩

/-- The coordinates before the middle of a regular weight vector, read on `Fin n` for
`n = m / 2`, strictly decrease. -/
private theorem strictAnti_of_isRegular {w : ClassicalWeightVector m} (hw : w.IsRegular)
    (hm : m / 2 = n) :
    StrictAnti fun i : Fin n => w.doubledCoords (Fin.castLE (by omega) i) :=
  fun i j hij =>
    ((isRegular_iff_lt_of_two_mul_add_one_lt w).1 hw).1 (Fin.lt_def.2 hij)
      (by simp only [Fin.val_castLE]; omega)

private theorem strictAnti_add_div_two_sub {w : ClassicalWeightVector m} (hw : w.IsRegular)
    (hm : m / 2 = n) (e : ℤ) :
    StrictAnti fun i : Fin n => (w.doubledCoords (Fin.castLE (by omega) i) + e) / 2 - n := by
  intro i j hij
  have := strictAnti_of_isRegular hw hm hij
  have hp := w.modEq_two (Fin.castLE (by omega) i) (Fin.castLE (by omega) j)
  simp only [Int.ModEq, ← doubledCoords_apply] at hp this ⊢
  omega

/-- The weight `λᵢ = (wᵢ + e) / 2 - n + i` (zero-based `i`) read off from the coordinates before
the middle of a regular weight vector `w`; with `e = 0`, `1` and `2` it inverts `ofSymplectic`,
`ofOddOrthogonal` and `ofEvenOrthogonal`. -/
private def weightOfRegular (w : ClassicalWeightVector m) (hw : w.IsRegular) (hm : m / 2 = n)
    (e : ℤ) : DominantWeight n :=
  DominantWeight.ofRhoShift _ (strictAnti_add_div_two_sub hw hm e)

private theorem val_weightOfRegular (w : ClassicalWeightVector m) (hw : w.IsRegular)
    (hm : m / 2 = n) (e : ℤ) (i : Fin n) :
    (weightOfRegular w hw hm e).val i =
      (w.doubledCoords (Fin.castLE (by omega) i) + e) / 2 - n + i :=
  DominantWeight.ofRhoShift_val ..

private theorem isPolynomial_weightOfRegular (w : ClassicalWeightVector m) (hw : w.IsRegular)
    (hm : m / 2 = n) (e : ℤ)
    (he : ∀ i : Fin n, (i : ℕ) + 1 = n → 2 ≤ w.doubledCoords (Fin.castLE (by omega) i) + e) :
    (weightOfRegular w hw hm e).IsPolynomial := by
  refine (DominantWeight.isPolynomial_def _).2 fun i => ?_
  have hlast : n - 1 < n := by have := i.isLt; omega
  have hanti := (weightOfRegular w hw hm e).antitone
    (Fin.le_def.2 (by simp; omega) : i ≤ ⟨n - 1, hlast⟩)
  have := he ⟨n - 1, hlast⟩ (by simp only; omega)
  rw [val_weightOfRegular, val_weightOfRegular] at hanti
  rw [val_weightOfRegular]
  simp only at hanti this
  omega

/-! ### Integral weight vectors -/

/-- A weight vector is integral when all its weights are integers, that is, when all its doubled
coordinates are even. Since the doubled coordinates share one parity, a nonempty weight vector
that is not integral has all its doubled coordinates odd (`not_isIntegral_iff`). -/
def IsIntegral (w : ClassicalWeightVector m) : Prop :=
  ∀ k, Even (w.doubledCoords k)

/-- A weight vector is integral exactly when all its doubled coordinates are even. -/
theorem isIntegral_iff (w : ClassicalWeightVector m) :
    w.IsIntegral ↔ ∀ k, Even (w.doubledCoords k) :=
  Iff.rfl

/-- A weight vector of odd length is integral: its middle weight is zero. -/
theorem isIntegral_of_odd (hm : Odd m) (w : ClassicalWeightVector m) : w.IsIntegral := by
  obtain ⟨r, hr⟩ := hm
  intro k
  have h := w.modEq_two k ⟨r, by omega⟩
  rw [← doubledCoords_apply, ← doubledCoords_apply,
    w.doubledCoords_eq_zero_of_two_mul_add_one_eq (k := ⟨r, by omega⟩) (by simp only; omega)] at h
  simp only [Int.ModEq] at h
  exact Int.even_iff.2 (by omega)

/-- A nonempty weight vector is not integral exactly when all its doubled coordinates are odd. -/
theorem not_isIntegral_iff (hm : 0 < m) (w : ClassicalWeightVector m) :
    ¬ w.IsIntegral ↔ ∀ k, Odd (w.doubledCoords k) := by
  simp only [IsIntegral, not_forall, Int.not_even_iff_odd]
  refine ⟨fun ⟨k, hk⟩ k' => ?_, fun h => ⟨⟨0, hm⟩, h _⟩⟩
  have := w.modEq_two k k'
  rw [Int.odd_iff] at hk ⊢
  simp only [Int.ModEq, ← doubledCoords_apply] at this
  omega

/-! ### The symplectic groups -/

/-- The weight vector `w(λ) ∈ W_{2n+1}` of a dominant weight `λ₁ ≥ ⋯ ≥ λₙ ≥ 0` of `Sp_{2n}`:
its coordinates are `λᵢ + n + 1 - i` (one-based `i`), a middle `0`, and the negatives. -/
def ofSymplectic (l : DominantWeight n) (hl : l.IsPolynomial) :
    ClassicalWeightVector (2 * n + 1) :=
  ofHalf (fun i => 2 * l.val i + 2 * ((n : ℤ) - i)) (by omega)
    (by
      intro i j hij
      have := l.antitone hij
      have : (i : ℤ) ≤ j := by exact_mod_cast hij
      dsimp only
      omega)
    (fun i => by have := l.isPolynomial_def.1 hl i; have := i.isLt; omega) 0
    (fun i => by simp only [Int.ModEq]; omega) fun _ => rfl

/-- The coordinates of `w(λ)` for `Sp_{2n}` before the middle, doubled and with zero-based `i`. -/
@[simp]
theorem doubledCoords_ofSymplectic (l : DominantWeight n) (hl : l.IsPolynomial) (i : Fin n) :
    (ofSymplectic l hl).doubledCoords (Fin.castLE (by omega) i) =
      2 * l.val i + 2 * ((n : ℤ) - i) :=
  doubledCoords_ofHalf_of_lt (by simp only [Fin.val_castLE]; omega)

/-- `w(λ)` is regular for `Sp_{2n}`. -/
theorem isRegular_ofSymplectic (l : DominantWeight n) (hl : l.IsPolynomial) :
    (ofSymplectic l hl).IsRegular :=
  isRegular_ofHalf_iff.2 ⟨fun i j hij => by
      have := l.antitone hij.le
      have : (i : ℤ) < j := by exact_mod_cast hij
      dsimp only
      omega,
    fun _ i => by have := l.isPolynomial_def.1 hl i; have := i.isLt; omega⟩

/-- The map `λ ↦ w(λ)` for `Sp_{2n}` is a bijection from the dominant weights `λ₁ ≥ ⋯ ≥ λₙ ≥ 0`
onto the regular weight vectors of length `2n + 1`, all of which are integral
(`isIntegral_of_odd`). -/
def symplecticEquiv (n : ℕ) :
    {l : DominantWeight n // l.IsPolynomial} ≃
      {w : ClassicalWeightVector (2 * n + 1) // w.IsRegular} where
  toFun l := ⟨ofSymplectic l.val l.property, isRegular_ofSymplectic l.val l.property⟩
  invFun w := ⟨weightOfRegular w.val w.property (by omega) 0,
    isPolynomial_weightOfRegular _ _ _ _ fun i hi => by
      have := ((isRegular_iff_lt_of_two_mul_add_one_lt w.val).1 w.property).2 (by omega)
        (Fin.castLE (by omega) i : Fin (2 * n + 1)) (by simp only [Fin.val_castLE]; omega)
      have := Int.even_iff.1 (isIntegral_of_odd (odd_two_mul_add_one n) w.val
        (Fin.castLE (by omega) i : Fin (2 * n + 1)))
      omega⟩
  left_inv l := by
    refine Subtype.ext (Subtype.ext (funext fun i => ?_))
    simp only [val_weightOfRegular, doubledCoords_ofSymplectic]
    omega
  right_inv w := by
    obtain ⟨w, hw⟩ := w
    refine Subtype.ext (ext_of_castLE (n := n) (by omega) fun i => ?_)
    have := Int.even_iff.1 (isIntegral_of_odd (odd_two_mul_add_one n) w
      (Fin.castLE (by omega) i))
    simp only [doubledCoords_ofSymplectic, val_weightOfRegular]
    omega

/-- `symplecticEquiv` sends `λ` to `w(λ)`. -/
@[simp]
theorem coe_symplecticEquiv_apply (l : {l : DominantWeight n // l.IsPolynomial}) :
    (symplecticEquiv n l : ClassicalWeightVector (2 * n + 1)) = ofSymplectic l.val l.property :=
  (rfl)

/-! ### The odd special orthogonal groups -/

/-- The weight vector `w(λ) ∈ W_{2n}` of a dominant weight `λ₁ ≥ ⋯ ≥ λₙ ≥ 0` of `SO_{2n+1}`:
its coordinates are `λᵢ + n + 1/2 - i` (one-based `i`) and their negatives. -/
def ofOddOrthogonal (l : DominantWeight n) (hl : l.IsPolynomial) :
    ClassicalWeightVector (2 * n) :=
  ofHalf (fun i => 2 * l.val i + 2 * ((n : ℤ) - i) - 1) (by omega)
    (by
      intro i j hij
      have := l.antitone hij
      have : (i : ℤ) ≤ j := by exact_mod_cast hij
      dsimp only
      omega)
    (fun i => by have := l.isPolynomial_def.1 hl i; have := i.isLt; omega) 1
    (fun i => by simp only [Int.ModEq]; omega) fun h => absurd h (by simp)

/-- The doubled coordinates of `w(λ)` for `SO_{2n+1}` before the middle, with zero-based `i`. -/
@[simp]
theorem doubledCoords_ofOddOrthogonal (l : DominantWeight n) (hl : l.IsPolynomial) (i : Fin n) :
    (ofOddOrthogonal l hl).doubledCoords (Fin.castLE (by omega) i) =
      2 * l.val i + 2 * ((n : ℤ) - i) - 1 :=
  doubledCoords_ofHalf_of_lt (by simp only [Fin.val_castLE]; omega)

/-- The weights of `w(λ)` for `SO_{2n+1}` are not integers: its doubled coordinates are odd. -/
theorem odd_doubledCoords_ofOddOrthogonal (l : DominantWeight n) (hl : l.IsPolynomial)
    (k : Fin (2 * n)) : Odd ((ofOddOrthogonal l hl).doubledCoords k) := by
  have hn : 0 < n := by have := k.isLt; omega
  have h := (ofOddOrthogonal l hl).modEq_two k (Fin.castLE (by omega) (⟨0, hn⟩ : Fin n))
  rw [← doubledCoords_apply, ← doubledCoords_apply, doubledCoords_ofOddOrthogonal] at h
  simp only [Int.ModEq] at h
  exact Int.odd_iff.2 (by omega)

/-- `w(λ)` is regular for `SO_{2n+1}`. -/
theorem isRegular_ofOddOrthogonal (l : DominantWeight n) (hl : l.IsPolynomial) :
    (ofOddOrthogonal l hl).IsRegular :=
  isRegular_ofHalf_iff.2 ⟨fun i j hij => by
      have := l.antitone hij.le
      have : (i : ℤ) < j := by exact_mod_cast hij
      dsimp only
      omega,
    fun _ i => by have := l.isPolynomial_def.1 hl i; have := i.isLt; omega⟩

/-- The map `λ ↦ w(λ)` for `SO_{2n+1}` is a bijection from the dominant weights
`λ₁ ≥ ⋯ ≥ λₙ ≥ 0` onto the regular weight vectors of length `2n` whose doubled coordinates are
odd, that is (for `n ≥ 1`) the regular non-integral ones (`not_isIntegral_iff`). -/
def oddOrthogonalEquiv (n : ℕ) :
    {l : DominantWeight n // l.IsPolynomial} ≃
      {w : ClassicalWeightVector (2 * n) // w.IsRegular ∧ ∀ k, Odd (w.doubledCoords k)} where
  toFun l := ⟨ofOddOrthogonal l.val l.property, isRegular_ofOddOrthogonal l.val l.property,
    odd_doubledCoords_ofOddOrthogonal l.val l.property⟩
  invFun w := ⟨weightOfRegular w.val w.property.left (by omega) 1,
    isPolynomial_weightOfRegular _ _ _ _ fun i hi => by
      have := w.val.zero_le_doubledCoords_of_two_mul_add_one_lt
        (k := (Fin.castLE (by omega) i : Fin (2 * n))) (by simp only [Fin.val_castLE]; omega)
      have := Int.odd_iff.1 (w.property.right (Fin.castLE (by omega) i))
      omega⟩
  left_inv l := by
    refine Subtype.ext (Subtype.ext (funext fun i => ?_))
    simp only [val_weightOfRegular, doubledCoords_ofOddOrthogonal]
    omega
  right_inv w := by
    obtain ⟨w, hw, hodd⟩ := w
    refine Subtype.ext (ext_of_castLE (n := n) (by omega) fun i => ?_)
    have := Int.odd_iff.1 (hodd (Fin.castLE (by omega) i))
    simp only [doubledCoords_ofOddOrthogonal, val_weightOfRegular]
    omega

/-- `oddOrthogonalEquiv` sends `λ` to `w(λ)`. -/
@[simp]
theorem coe_oddOrthogonalEquiv_apply (l : {l : DominantWeight n // l.IsPolynomial}) :
    (oddOrthogonalEquiv n l : ClassicalWeightVector (2 * n)) =
      ofOddOrthogonal l.val l.property :=
  (rfl)

/-! ### The even special orthogonal groups -/

/-- The weight vector `w(λ) ∈ W_{2n}` of a dominant weight of `SO_{2n}`, that is of
`λ : Fin n → ℤ` with `|λⱼ| ≤ λᵢ` for `i < j` (for `n ≥ 2`, `λ₁ ≥ ⋯ ≥ λ_{n-1} ≥ |λₙ|`): its
coordinates are `|λᵢ| + n - i` (one-based `i`) and their negatives. -/
def ofEvenOrthogonal (l : Fin n → ℤ) (hl : ∀ ⦃i j⦄, i < j → |l j| ≤ l i) :
    ClassicalWeightVector (2 * n) :=
  ofHalf (fun i => 2 * |l i| + 2 * ((n : ℤ) - i) - 2) (by omega)
    (by
      intro i j hij
      rcases eq_or_lt_of_le hij with rfl | hij
      · exact le_rfl
      have := hl hij
      have := le_abs_self (l i)
      have : (i : ℤ) < j := by exact_mod_cast hij
      dsimp only
      omega)
    (fun i => by have := abs_nonneg (l i); have := i.isLt; omega) 0
    (fun i => by simp only [Int.ModEq]; omega) fun _ => rfl

/-- The doubled coordinates of `w(λ)` for `SO_{2n}` before the middle, with zero-based `i`. -/
@[simp]
theorem doubledCoords_ofEvenOrthogonal (l : Fin n → ℤ) (hl : ∀ ⦃i j⦄, i < j → |l j| ≤ l i)
    (i : Fin n) :
    (ofEvenOrthogonal l hl).doubledCoords (Fin.castLE (by omega) i) =
      2 * |l i| + 2 * ((n : ℤ) - i) - 2 :=
  doubledCoords_ofHalf_of_lt (by simp only [Fin.val_castLE]; omega)

/-- The weights of `w(λ)` for `SO_{2n}` are integers. -/
theorem isIntegral_ofEvenOrthogonal (l : Fin n → ℤ) (hl : ∀ ⦃i j⦄, i < j → |l j| ≤ l i) :
    (ofEvenOrthogonal l hl).IsIntegral := by
  intro k
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact k.elim0
  have h := (ofEvenOrthogonal l hl).modEq_two k (Fin.castLE (by omega) ⟨0, hn⟩)
  rw [← doubledCoords_apply, ← doubledCoords_apply, doubledCoords_ofEvenOrthogonal] at h
  simp only [Int.ModEq] at h
  exact Int.even_iff.2 (by omega)

/-- Two dominant weights of `SO_{2n}` have the same weight vector exactly when their coordinates
agree up to sign. As all coordinates but the last are nonnegative, this means that they agree up
to the sign of the last coordinate, that is up to the outer automorphism of `SO_{2n}`. -/
theorem ofEvenOrthogonal_eq_ofEvenOrthogonal_iff {l l' : Fin n → ℤ}
    (hl : ∀ ⦃i j⦄, i < j → |l j| ≤ l i) (hl' : ∀ ⦃i j⦄, i < j → |l' j| ≤ l' i) :
    ofEvenOrthogonal l hl = ofEvenOrthogonal l' hl' ↔ ∀ i, |l i| = |l' i| := by
  refine ⟨fun h i => ?_, fun h => ext_of_castLE (n := n) (by omega) fun i => ?_⟩
  · have := congrArg (fun w => w.doubledCoords (Fin.castLE (by omega) i)) h
    simp only [doubledCoords_ofEvenOrthogonal] at this
    omega
  · rw [doubledCoords_ofEvenOrthogonal, doubledCoords_ofEvenOrthogonal, h]

/-- `w(λ)` is regular for `SO_{2n}` exactly when `n` is even, as for the groups `SO_{4k}` with
discrete series, or no coordinate of `λ` vanishes, equivalently `λₙ ≠ 0`. -/
theorem isRegular_ofEvenOrthogonal_iff (l : Fin n → ℤ) (hl : ∀ ⦃i j⦄, i < j → |l j| ≤ l i) :
    (ofEvenOrthogonal l hl).IsRegular ↔ Even n ∨ ∀ i, l i ≠ 0 := by
  have hstrict : StrictAnti fun i : Fin n => 2 * |l i| + 2 * ((n : ℤ) - i) - 2 := fun i j hij => by
    have := hl hij
    have := le_abs_self (l i)
    have : (i : ℤ) < j := by exact_mod_cast hij
    dsimp only
    omega
  have hreg : (ofEvenOrthogonal l hl).IsRegular ↔ StrictAnti (fun i : Fin n =>
      2 * |l i| + 2 * ((n : ℤ) - i) - 2) ∧
        (¬ 4 ∣ 2 * n → ∀ i : Fin n, 0 < 2 * |l i| + 2 * ((n : ℤ) - i) - 2) :=
    isRegular_ofHalf_iff
  rw [hreg, Nat.even_iff, and_iff_right hstrict]
  constructor
  · intro h
    by_cases hn : n % 2 = 0
    · exact .inl hn
    refine .inr fun i hi => ?_
    have hlast : n - 1 < n := by have := i.isLt; omega
    have hlast0 : l ⟨n - 1, hlast⟩ = 0 := by
      rcases eq_or_lt_of_le (Fin.le_def.2 (by simp; omega) : i ≤ ⟨n - 1, hlast⟩) with heq | hlt
      · rw [← heq, hi]
      · have := hl hlt
        rw [hi] at this
        exact abs_nonpos_iff.1 this
    have := h (by omega) ⟨n - 1, hlast⟩
    rw [hlast0, abs_zero] at this
    push_cast [Nat.cast_sub (Nat.one_le_of_lt hlast)] at this
    omega
  · rintro (hn | hn) h4 i
    · omega
    have := abs_pos.2 (hn i)
    have := i.isLt
    omega

/-- `w(λ)` is regular for `SO_{2n}` with `n` even, the groups `SO_{4k}` with discrete series. -/
theorem isRegular_ofEvenOrthogonal (hn : Even n) (l : Fin n → ℤ)
    (hl : ∀ ⦃i j⦄, i < j → |l j| ≤ l i) : (ofEvenOrthogonal l hl).IsRegular :=
  (isRegular_ofEvenOrthogonal_iff l hl).2 (.inl hn)

/-- The entries of a polynomial dominant weight of `GL_n` decrease in absolute value, so it is a
dominant weight of `SO_{2n}`. -/
private theorem abs_le_of_isPolynomial (l : DominantWeight n) (hl : l.IsPolynomial) :
    ∀ ⦃i j⦄, i < j → |l.val j| ≤ l.val i := fun i j hij => by
  rw [abs_of_nonneg (l.isPolynomial_def.1 hl j)]
  exact l.antitone hij.le

private theorem isPolynomial_weightOfRegular_two (w : ClassicalWeightVector (2 * n))
    (hw : w.IsRegular) : (weightOfRegular w hw (n := n) (by omega) 2).IsPolynomial :=
  isPolynomial_weightOfRegular _ _ _ _ fun i hi => by
    have := w.zero_le_doubledCoords_of_two_mul_add_one_lt
      (k := (Fin.castLE (by omega) i : Fin (2 * n))) (by simp only [Fin.val_castLE]; omega)
    omega

/-- For even `n`, the map `λ ↦ w(λ)` for `SO_{2n}` is a bijection from the dominant weights
normalized by `λₙ ≥ 0`, that is those with nonnegative coordinates, onto the regular integral
weight vectors of length `2n`; by `ofEvenOrthogonal_eq_ofEvenOrthogonal_iff` every dominant weight
of `SO_{2n}` has the same image as its normalization `i ↦ |λᵢ|`. -/
def evenOrthogonalEquiv (hn : Even n) :
    {l : Fin n → ℤ // (∀ ⦃i j⦄, i < j → |l j| ≤ l i) ∧ ∀ i, 0 ≤ l i} ≃
      {w : ClassicalWeightVector (2 * n) // w.IsRegular ∧ w.IsIntegral} where
  toFun l := ⟨ofEvenOrthogonal l.val l.property.left,
    isRegular_ofEvenOrthogonal hn _ _, isIntegral_ofEvenOrthogonal _ _⟩
  invFun w := ⟨(weightOfRegular w.val w.property.left (n := n) (by omega) 2).val,
    abs_le_of_isPolynomial _ (isPolynomial_weightOfRegular_two w.val w.property.left),
    (DominantWeight.isPolynomial_def _).1
      (isPolynomial_weightOfRegular_two w.val w.property.left)⟩
  left_inv l := by
    refine Subtype.ext (funext fun i => ?_)
    simp only [val_weightOfRegular, doubledCoords_ofEvenOrthogonal,
      abs_of_nonneg (l.property.right i)]
    omega
  right_inv w := by
    obtain ⟨w, hw, hint⟩ := w
    refine Subtype.ext (ext_of_castLE (n := n) (by omega) fun i => ?_)
    have := Int.even_iff.1 (hint (Fin.castLE (by omega) i))
    have hnonneg := (DominantWeight.isPolynomial_def _).1 (isPolynomial_weightOfRegular_two w hw) i
    rw [val_weightOfRegular] at hnonneg
    simp only [doubledCoords_ofEvenOrthogonal, val_weightOfRegular]
    rw [abs_of_nonneg hnonneg]
    omega

/-- `evenOrthogonalEquiv` sends `λ` to `w(λ)`. -/
@[simp]
theorem coe_evenOrthogonalEquiv_apply (hn : Even n)
    (l : {l : Fin n → ℤ // (∀ ⦃i j⦄, i < j → |l j| ≤ l i) ∧ ∀ i, 0 ≤ l i}) :
    (evenOrthogonalEquiv hn l : ClassicalWeightVector (2 * n)) =
      ofEvenOrthogonal l.val l.property.left :=
  (rfl)

end ClassicalWeightVector

end TauCeti.ModularForm
