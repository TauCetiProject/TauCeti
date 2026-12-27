/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Block
public import TauCeti.LinearAlgebra.QuadraticForm.Split
public import TauCeti.RingTheory.Idempotents.Connected.Spectrum
import Mathlib.Tactic.LinearCombination

/-!
# Upper triangular isometries of the split quadratic form

Let `q_l(x) = Σ_{2i < l} x_i x_{l-1-i}` be the standard split form
(`TauCeti.QuadraticForm.splitForm`) over a commutative ring `A`, with no assumption on `2`. In the
coordinates `(x₀, y, z)` of `A^{l+2}`, with `y ∈ Aˡ`, it is `q_{l+2}(x₀, y, z) = x₀ z + q_l(y)`
(`TauCeti.QuadraticForm.splitForm_add_two_apply`). An upper triangular matrix
```text
⎛ t  w  c  ⎞
⎜ 0  h  v  ⎟
⎝ 0  0  t' ⎠
```
preserves `q_{l+2}` exactly when `h` preserves `q_l` and
```text
t t' = 1,   w · y = -t b(h y, v),   c = -t q_l(v),
```
where `b` is the polar form of `q_l`. So such a matrix is determined by a unit `t`, an arbitrary
vector `v`, and an upper triangular isometry `h` of `q_l`. By induction on `l`, upper triangular
isometries of determinant one lift along every surjective ring homomorphism `f : S → A` along which
units lift: this is `TauCeti.QuadraticForm.exists_isUpperTriangular_map_eq`.

Three such homomorphisms are used for the upper triangular subgroup of `SO(q_l)`. The quotient by a
square-zero ideal gives smoothness over every base ring, a localized polynomial ring mapping onto
the coordinate algebra gives connectedness, and the map `ℤ[A] → A` from the monoid algebra of the
multiplicative monoid of `A` gives Dickson invariant `0` in even rank.

The file also gives two criteria for an entry of an isometry of `q_l` below the diagonal to vanish,
when the isometry has few such entries. They are used to show that the upper triangular subgroup of
`SO(q_l)` is a Borel subgroup.

## Main declarations

* `TauCeti.QuadraticForm.exists_isUpperTriangular_map_eq`: lifting of upper triangular isometries of
  determinant one.
* `TauCeti.QuadraticForm.apply_rev_eq_zero_of_forall_splitForm_mulVec_eq`: vanishing of an
  antidiagonal entry below the diagonal, over a ring with connected spectrum.
* `TauCeti.QuadraticForm.apply_middle_eq_zero_of_forall_splitForm_mulVec_eq`: vanishing of an entry
  in the middle row, for odd `l`, over a reduced ring.
-/

public section

open Matrix

namespace TauCeti.QuadraticForm

/-! ### Bordered upper triangular matrices -/

section Border

variable {A : Type*} [CommRing A] {l : ℕ}

/-- The matrix with rows `(t, w, c)`, `(0, h, v)` and `(0, 0, t')`. -/
private def border (t : A) (w : Fin l → A) (c : A) (h : Matrix (Fin l) (Fin l) A) (v : Fin l → A)
    (t' : A) : Matrix (Fin (l + 2)) (Fin (l + 2)) A :=
  Fin.cons (Fin.cons t (Fin.snoc w c))
    (Fin.snoc (fun i ↦ Fin.cons 0 (Fin.snoc (h i) (v i))) (Fin.cons 0 (Fin.snoc 0 t')))

variable (t : A) (w : Fin l → A) (c : A) (h : Matrix (Fin l) (Fin l) A) (v : Fin l → A) (t' : A)

private theorem border_mulVec_zero (x : Fin (l + 2) → A) :
    (border t w c h v t' *ᵥ x) 0 =
      t * x 0 + ((w ⬝ᵥ fun i ↦ x i.castSucc.succ) + c * x (Fin.last (l + 1))) := by
  simp [border, mulVec, dotProduct, Fin.sum_univ_succ (n := l + 1), Fin.sum_univ_castSucc]

private theorem border_mulVec_mid (x : Fin (l + 2) → A) :
    (fun i : Fin l ↦ (border t w c h v t' *ᵥ x) i.castSucc.succ) =
      h *ᵥ (fun i ↦ x i.castSucc.succ) + x (Fin.last (l + 1)) • v := by
  ext i
  simp [border, mulVec, dotProduct, Fin.sum_univ_succ (n := l + 1), Fin.sum_univ_castSucc,
    mul_comm]

private theorem border_mulVec_last (x : Fin (l + 2) → A) :
    (border t w c h v t' *ᵥ x) (Fin.last (l + 1)) = t' * x (Fin.last (l + 1)) := by
  rw [← Fin.succ_last]
  simp [border, mulVec, dotProduct, Fin.sum_univ_succ (n := l + 1), Fin.sum_univ_castSucc]

private theorem isUpperTriangular_border (hh : h.IsUpperTriangular) :
    (border t w c h v t').IsUpperTriangular := by
  intro i j hij
  simp only [id] at hij
  induction i using Fin.cases with
  | zero => exact absurd hij (Fin.not_lt_zero j)
  | succ i =>
    induction j using Fin.cases with
    | zero => cases i using Fin.lastCases <;> simp [border]
    | succ j =>
      have hij' := Fin.succ_lt_succ_iff.mp hij
      cases j using Fin.lastCases with
      | last => exact absurd hij' (not_lt.mpr (Fin.le_last i))
      | cast j =>
        cases i using Fin.lastCases with
        | last => simp [border]
        | cast i => simpa [border] using hh (Fin.castSucc_lt_castSucc_iff.mp hij')

private theorem det_border (hh : h.IsUpperTriangular) :
    (border t w c h v t').det = t * (h.det * t') := by
  rw [det_of_isUpperTriangular (isUpperTriangular_border t w c h v t' hh),
    det_of_isUpperTriangular hh, Fin.prod_univ_succ, Fin.prod_univ_castSucc]
  simp [border]

private theorem map_border {B : Type*} [CommRing B] (f : A →+* B) :
    (border t w c h v t').map f = border (f t) (f ∘ w) (f c) (h.map f) (f ∘ v) (f t') := by
  ext i j
  rw [Matrix.map_apply]
  induction i using Fin.cases with
  | zero =>
    induction j using Fin.cases with
    | zero => simp [border]
    | succ j => cases j using Fin.lastCases <;> simp [border]
  | succ i =>
    cases i using Fin.lastCases <;> induction j using Fin.cases with
    | zero => simp [border]
    | succ j => cases j using Fin.lastCases <;> simp [border]

/-- An upper triangular matrix is bordered. -/
private theorem exists_eq_border {g : Matrix (Fin (l + 2)) (Fin (l + 2)) A}
    (hg : g.IsUpperTriangular) :
    ∃ t w c h v t', g = border t w c h v t' ∧ h.IsUpperTriangular := by
  refine ⟨g 0 0, fun j ↦ g 0 j.castSucc.succ, g 0 (Fin.last (l + 1)),
    fun i j ↦ g i.castSucc.succ j.castSucc.succ, fun i ↦ g i.castSucc.succ (Fin.last (l + 1)),
    g (Fin.last (l + 1)) (Fin.last (l + 1)), ?_, fun i j hij ↦ hg ?_⟩
  · ext i j
    simp only [← Fin.succ_last]
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => simp [border]
      | succ j => cases j using Fin.lastCases <;> simp [border]
    | succ i =>
      induction j using Fin.cases with
      | zero =>
        refine (hg (Fin.succ_pos i)).trans ?_
        cases i using Fin.lastCases <;> simp [border]
      | succ j =>
        cases i using Fin.lastCases <;> cases j using Fin.lastCases
        case last.cast j =>
          exact (hg (Fin.succ_lt_succ_iff.mpr (Fin.castSucc_lt_last j))).trans (by simp [border])
        all_goals simp [border]
  · exact Fin.succ_lt_succ_iff.mpr (Fin.castSucc_lt_castSucc_iff.mpr hij)

/-- The value of `q_{l+2}` on the image of a vector under a bordered matrix. -/
private theorem splitForm_border_mulVec (x : Fin (l + 2) → A) :
    splitForm A (l + 2) (border t w c h v t' *ᵥ x) =
      (t * x 0 + ((w ⬝ᵥ fun i ↦ x i.castSucc.succ) + c * x (Fin.last (l + 1)))) *
          (t' * x (Fin.last (l + 1))) +
        splitForm A l (h *ᵥ (fun i ↦ x i.castSucc.succ) + x (Fin.last (l + 1)) • v) := by
  rw [splitForm_add_two_apply, border_mulVec_mid, border_mulVec_zero, border_mulVec_last]

variable {t w c h v t'}

/-- **Bordered isometries of the split form.** The matrix with rows `(t, w, c)`, `(0, h, v)` and
`(0, 0, t')` preserves `q_{l+2}` exactly when `h` preserves `q_l`, `t t' = 1`,
`w · y = -t b(h y, v)` and `c = -t q_l(v)`. -/
private theorem forall_splitForm_border_mulVec_iff :
    (∀ x, splitForm A (l + 2) (border t w c h v t' *ᵥ x) = splitForm A (l + 2) x) ↔
      (∀ y, splitForm A l (h *ᵥ y) = splitForm A l y) ∧ t * t' = 1 ∧
        (∀ y, w ⬝ᵥ y = -(t * QuadraticMap.polar (splitForm A l) (h *ᵥ y) v)) ∧
          c = -(t * splitForm A l v) := by
  constructor
  · intro H
    -- Evaluate at the vector with coordinates `(a, y, z)`.
    have H' (a : A) (y : Fin l → A) (z : A) :
        (t * a + (w ⬝ᵥ y + c * z)) * (t' * z) + splitForm A l (h *ᵥ y + z • v) =
          a * z + splitForm A l y := by
      have := H (Fin.cons a (Fin.snoc y z))
      rw [splitForm_border_mulVec, splitForm_add_two_apply, ← Fin.succ_last] at this
      simpa using this
    have hh (y : Fin l → A) : splitForm A l (h *ᵥ y) = splitForm A l y := by
      simpa using H' 0 y 0
    have h1 : c * t' + splitForm A l v = 0 := by simpa using H' 0 0 1
    have h2 : (t + c) * t' + splitForm A l v = 1 := by simpa using H' 1 0 1
    have ht : t * t' = 1 := by linear_combination h2 - h1
    refine ⟨hh, ht, fun y ↦ ?_, by linear_combination t * h1 - c * ht⟩
    have h3 := H' 0 y 1
    simp only [mul_zero, zero_add, mul_one, one_smul] at h3
    rw [QuadraticMap.polar, hh y]
    linear_combination t * h3 - t * h1 - (w ⬝ᵥ y) * ht
  · rintro ⟨hh, ht, hw, hc⟩ x
    rw [splitForm_border_mulVec, splitForm_add_two_apply, hw, hc,
      QuadraticMap.map_add (splitForm A l),
      QuadraticMap.polar_smul_right, QuadraticMap.map_smul, hh]
    simp only [smul_eq_mul]
    linear_combination (x 0 * x (Fin.last (l + 1)) - x (Fin.last (l + 1)) *
      QuadraticMap.polar (splitForm A l) (h *ᵥ fun i ↦ x i.castSucc.succ) v -
        x (Fin.last (l + 1)) * x (Fin.last (l + 1)) * splitForm A l v) * ht

end Border

/-! ### Lifting -/

/-- The linear form `y ↦ -t b(h y, v)` is the dot product with its values on the coordinate
vectors. -/
private theorem neg_mul_polar_single_dotProduct {A : Type*} [CommRing A] {l : ℕ} (t : A)
    (h : Matrix (Fin l) (Fin l) A) (v y : Fin l → A) :
    (fun j ↦ -(t * QuadraticMap.polar (splitForm A l) (h *ᵥ Pi.single j 1) v)) ⬝ᵥ y =
      -(t * QuadraticMap.polar (splitForm A l) (h *ᵥ y) v) := by
  have h1 := LinearMap.pi_apply_eq_sum_univ
    (-(t • ((splitForm A l).polarBilin.flip v ∘ₗ h.mulVecLin))) y
  simpa [dotProduct, mul_comm, ← Pi.single_apply, Pi.single_comm] using h1.symm

/-- **Upper triangular isometries of the split form lift.** Let `f : S → A` be a surjective
homomorphism of commutative rings along which units lift. Every upper triangular matrix over `A` of
determinant one preserving `q_l` is the image of an upper triangular matrix over `S` of determinant
one preserving `q_l`. Nothing is assumed of `2`. -/
theorem exists_isUpperTriangular_map_eq {S A : Type*} [CommRing S] [CommRing A] (f : S →+* A)
    (hf : Function.Surjective f)
    (hu : Function.Surjective (Units.map (f : S →* A))) {l : ℕ} {g : Matrix (Fin l) (Fin l) A}
    (hg : g.IsUpperTriangular) (hq : ∀ x, splitForm A l (g *ᵥ x) = splitForm A l x)
    (hdet : g.det = 1) :
    ∃ g' : Matrix (Fin l) (Fin l) S, g'.IsUpperTriangular ∧
      (∀ x, splitForm S l (g' *ᵥ x) = splitForm S l x) ∧ g'.det = 1 ∧ g'.map f = g := by
  induction l using Nat.twoStepInduction with
  | zero =>
    exact ⟨1, blockTriangular_one, by simp, by simp, Subsingleton.elim _ _⟩
  | one =>
    refine ⟨1, blockTriangular_one, by simp, by simp, ?_⟩
    rw [Matrix.map_one _ (map_zero f) (map_one f)]
    ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0, one_apply_eq, ← hdet, det_fin_one]
  | more l ih _ =>
    obtain ⟨t, w, c, h, v, t', rfl, hh⟩ := exists_eq_border hg
    obtain ⟨hhq, ht, hw, hc⟩ := forall_splitForm_border_mulVec_iff.mp hq
    rw [det_border _ _ _ _ _ _ hh] at hdet
    obtain ⟨h', hh', hhq', hdet', rfl⟩ := ih hh hhq (by linear_combination hdet - h.det * ht)
    obtain ⟨s, hs⟩ := hu (Units.mkOfMulEqOne t t' ht)
    have hs1 : f s = t := congrArg Units.val hs
    have hs2 : f (s⁻¹ : Sˣ) = t' := by
      have h1 : f s * f (s⁻¹ : Sˣ) = 1 := by rw [← map_mul, Units.mul_inv, map_one]
      rw [hs1] at h1
      linear_combination t' * h1 - f (s⁻¹ : Sˣ) * ht
    choose v' hv' using fun i ↦ hf (v i)
    obtain rfl : f ∘ v' = v := funext hv'
    refine ⟨border s (fun j ↦ -(s * QuadraticMap.polar (splitForm S l) (h' *ᵥ Pi.single j 1) v'))
      (-(s * splitForm S l v')) h' v' (s⁻¹ : Sˣ), isUpperTriangular_border _ _ _ _ _ _ hh',
      forall_splitForm_border_mulVec_iff.mpr
        ⟨hhq', s.mul_inv, neg_mul_polar_single_dotProduct _ _ _, rfl⟩, ?_, ?_⟩
    · rw [det_border _ _ _ _ _ _ hh', hdet', one_mul, s.mul_inv]
    · rw [map_border, hs1, hs2]
      congr 1
      · ext j
        have h1 := hw (Pi.single j 1)
        rw [dotProduct_single_one] at h1
        have h2 : f ∘ (h' *ᵥ Pi.single j 1) = h'.map f *ᵥ Pi.single j 1 := by
          ext i
          simp
        rw [h1, Function.comp_apply, map_neg, map_mul, map_polar_splitForm, hs1, h2]
      · rw [hc, map_neg, map_mul, map_splitForm, hs1]

/-! ### Entries of isometries with few entries below the diagonal

Write `i' = l - 1 - i`, which is `i.rev`. -/

section Entries

variable {Q : Type*} [CommRing Q] {l : ℕ} {M : Matrix (Fin l) (Fin l) Q}

/-- In a matrix with no entries strictly below the diagonal outside the antidiagonal, let `b < b'`
and `2i < l` with `i ≠ b`. Then either `i < b` or `b < i < b'`, so `M_{i' b} = 0`, and
`M_{i' b'} = 0` or `M_{i b} = 0`. -/
private theorem apply_rev_eq_zero_and_of_ne {b i : Fin l} (hb : b < b.rev)
    (hlow : ∀ i j, j < i → i ≠ j.rev → M i j = 0) (hi : 2 * (i : ℕ) < l) (hib : i ≠ b) :
    M i.rev b = 0 ∧ (M i.rev b.rev = 0 ∨ M i b = 0) := by
  rcases lt_or_gt_of_ne hib with h | h
  · exact ⟨hlow _ _ (by grind) (by grind), .inl (hlow _ _ (by grind) (by grind))⟩
  · exact ⟨hlow _ _ (by grind) (by grind), .inr (hlow _ _ h (by grind))⟩

/-- For an isometry of `q_l` with no entries strictly below the diagonal outside the antidiagonal,
and `b < b'`, the equation `q_l(M e_b) = 0` reads `M_{b b} M_{b' b} = 0`. -/
private theorem apply_self_mul_apply_rev_eq_zero
    (hM : ∀ x, splitForm Q l (M *ᵥ x) = splitForm Q l x) {b : Fin l} (hb : b < b.rev)
    (hlow : ∀ i j, j < i → i ≠ j.rev → M i j = 0) : M b b * M b.rev b = 0 := by
  have hb' : 2 * (b : ℕ) < l := by grind
  have h := hM (Pi.single b 1)
  rw [splitForm_single, ite_eq_right hb.ne, mulVec_single_one, splitForm_apply,
    Finset.sum_eq_single b] at h
  · simpa only [ite_eq_left hb', col_apply] using h
  · intro i _ hib
    split_ifs with hi
    · rw [col_apply, col_apply, (apply_rev_eq_zero_and_of_ne hb hlow hi hib).1, mul_zero]
    · rfl
  · simp

/-- For an isometry of `q_l` with no entries strictly below the diagonal outside the antidiagonal,
and `b < b'`, the equation `polar q_l (M e_b) (M e_{b'}) = 1` reads
`M_{b b} M_{b' b'} + M_{b' b} M_{b b'} = 1`. -/
private theorem apply_self_mul_apply_rev_add_eq_one
    (hM : ∀ x, splitForm Q l (M *ᵥ x) = splitForm Q l x) {b : Fin l} (hb : b < b.rev)
    (hlow : ∀ i j, j < i → i ≠ j.rev → M i j = 0) :
    M b b * M b.rev b.rev + M b.rev b * M b b.rev = 1 := by
  have hb' : 2 * (b : ℕ) < l := by grind
  have h : QuadraticMap.polar (splitForm Q l) (M *ᵥ Pi.single b 1) (M *ᵥ Pi.single b.rev 1) =
      1 := by
    rw [QuadraticMap.polar, ← mulVec_add, hM, hM, hM]
    exact (polar_splitForm_single _ _ _).trans (by
      rw [Fin.rev_rev, ite_eq_right hb.ne', Pi.single_eq_same, mul_one])
  rw [mulVec_single_one, mulVec_single_one, QuadraticMap.polar, splitForm_apply, splitForm_apply,
    splitForm_apply, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single b] at h
  · simp only [ite_eq_left hb', Pi.add_apply, col_apply] at h
    linear_combination h
  · intro i _ hib
    split_ifs with hi
    · obtain ⟨h1, h2⟩ := apply_rev_eq_zero_and_of_ne hb hlow hi hib
      simp only [Pi.add_apply, col_apply, h1]
      rcases h2 with h2 | h2 <;> rw [h2] <;> ring
    · simp
  · simp

/-- If an isometry of `q_l` over a ring with connected spectrum has no entries strictly below the
diagonal outside the antidiagonal, `b < b'` and `M_{b' b} M_{b b'} ≠ 1`, then `M_{b' b} = 0`. Here
`b' = l - 1 - b`. -/
theorem apply_rev_eq_zero_of_forall_splitForm_mulVec_eq [PreconnectedSpace (PrimeSpectrum Q)]
    (hM : ∀ x, splitForm Q l (M *ᵥ x) = splitForm Q l x) {b : Fin l} (hb : b < b.rev)
    (hlow : ∀ i j, j < i → i ≠ j.rev → M i j = 0) (hne : M b.rev b * M b b.rev ≠ 1) :
    M b.rev b = 0 := by
  have hq := apply_self_mul_apply_rev_eq_zero hM hb hlow
  have hpolar := apply_self_mul_apply_rev_add_eq_one hM hb hlow
  -- So `M_{b' b} M_{b b'}` is idempotent.
  have hidem : IsIdempotentElem (M b.rev b * M b b.rev) := by
    rw [IsIdempotentElem]
    linear_combination (M b.rev b * M b b.rev) * hpolar - M b b.rev * M b.rev b.rev * hq
  have h0 := hidem.eq_zero_or_eq_one_of_preconnectedSpace.resolve_right hne
  linear_combination -M b.rev b * hpolar + M b.rev b.rev * hq + M b.rev b * h0

/-- If an isometry of `q_l` over a reduced ring, for odd `l` with middle index `m`, has no entry in
column `b < m` strictly below the diagonal outside row `m`, then `M_{m b} = 0`. -/
theorem apply_middle_eq_zero_of_forall_splitForm_mulVec_eq [IsReduced Q]
    (hM : ∀ x, splitForm Q l (M *ᵥ x) = splitForm Q l x) {b m : Fin l} (hm : m.rev = m)
    (hb : b < m) (hlow : ∀ i, b < i → i ≠ m → M i b = 0) : M m b = 0 := by
  have hm' : 2 * (m : ℕ) + 1 = l := by grind
  have := Fin.lt_def.mp hb
  have h := hM (Pi.single b 1)
  rw [splitForm_single, ite_eq_right (by grind), mulVec_single_one, splitForm_apply,
    Finset.sum_eq_single m] at h
  · rw [ite_eq_left (by omega), hm, col_apply] at h
    exact (pow_eq_zero_iff two_ne_zero).mp ((sq _).trans h)
  · intro i _ him
    split_ifs with hi
    · have hne : i.rev ≠ m := fun h ↦ him (by rw [← Fin.rev_rev i, h, hm])
      rw [col_apply, col_apply, hlow i.rev (Fin.lt_def.mpr (by rw [Fin.val_rev]; omega)) hne,
        mul_zero]
    · rfl
  · simp

end Entries

end TauCeti.QuadraticForm
