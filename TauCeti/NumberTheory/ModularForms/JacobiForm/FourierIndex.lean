/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.Algebra.Divisibility.Prod

/-!
# Shifts of Fourier indices of Jacobi forms

The Fourier coefficients of a Jacobi form in the modular variable `Z` and the elliptic variable
`W ∈ ℂⁿ` are indexed by pairs `p = (Q, r)`: an integral quadratic form `Q` on `ℤⁿ` indexes the
expansion in `Z`, and a vector `r ∈ ℤⁿ` indexes the expansion in `W`. Translations of `W` by
lattice vectors only make `r` integral. The elliptic transformation law for the translations
`W ↦ W + Zλ`, with `λ` in the period lattice, makes the coefficient at `p` equal to the
coefficient at its *Fourier-index shift*
`S_{a,c,ℓ}(Q, r) = (Q + c (a (ℓ ⬝ᵥ ·)² - (r ⬝ᵥ ·) (ℓ ⬝ᵥ ·)), r - 2aℓ)`,
where `ℓ ∈ ℤⁿ` is `λ` up to sign and rescaling of the lattice, and the index parameter `a` and
the lattice parameter `c` are determined by the index of the form and by the lattice.
Bump, Friedberg and Hoffstein, who write `R` for the vector `r`, use it with `n = 2` for the
Fourier coefficients of their genus-two Jacobi–Eisenstein series of index `m`: there `a = m / N`,
with `c = N` at one of their two cusps and `c = 1` at the other, so `a` is not the index when
`N > 1`.
With `n = 1`, `a = m` and `c = 1` it is the index shift of Eichler and Zagier for forms of
index `m`.

Such a coefficient is therefore constant along shift orbits, and this file classifies the orbits.
The *discriminant form* `Δ_{a,c}(Q, r) = 4aQ - c (r ⬝ᵥ ·)²` is a quadratic form (not its
determinant) that is invariant under shifts, and so is the class of `r` modulo `2a`.
When `2a` is regular (not a zero divisor), for instance when `a ≠ 0` over an integral domain in
which `2 ≠ 0`, these two invariants are complete: two indices lie in one orbit exactly when they
have the same discriminant form and congruent vectors modulo `2a`, and the shift parameter is then
unique. In rank one with `a = m` and `c = 1`, a coefficient
`c(n, r)` that is invariant under the shifts therefore depends only on `4nm - r²` and on `r mod 2m`,
as in Eichler and Zagier's Theorem 2.2.

The indices are pairs in `QuadraticForm R (ι → R) × (ι → R)` for a commutative ring `R` and a
finite type `ι`, and `ℓ ⬝ᵥ ·` is the linear form `dotProductBilin R R ℓ`. No positivity or
nondegeneracy of `Q` is assumed.

## Main definitions

* `TauCeti.JacobiForm.fourierShift`: the shift `S_{a,c,ℓ}` of Fourier indices.
* `TauCeti.JacobiForm.fourierDiscriminant`: the discriminant form `Δ_{a,c}`.

## Main results

* `TauCeti.JacobiForm.fourierShift_zero`, `TauCeti.JacobiForm.fourierShift_add`,
  `TauCeti.JacobiForm.fourierShift_neg_fourierShift`: the shifts satisfy the laws of an action of
  the additive group of `ι → R`.
* `TauCeti.JacobiForm.fourierDiscriminant_fourierShift`,
  `TauCeti.JacobiForm.dvd_sub_fourierShift_snd`: the two orbit invariants.
* `TauCeti.JacobiForm.exists_fourierShift_eq_iff`: the classification of shift orbits.
* `TauCeti.JacobiForm.fourierShift_left_injective`: uniqueness of the shift parameter.
* `TauCeti.JacobiForm.existsUnique_fourierDiscriminant_eq`: each orbit has exactly one index with a
  prescribed vector in the right class modulo `2a`.
* `TauCeti.JacobiForm.apply_eq_of_fourierDiscriminant_eq`: a function of Fourier indices that is
  invariant under shifts depends only on the two invariants.

## References

* D. Bump, S. Friedberg and J. Hoffstein, *Nonvanishing theorems for L-functions of modular forms
  and their derivatives*, Invent. Math. 102 (1990), 543–618; §2, (2.6), (2.9)–(2.10) and the
  proof of Proposition 2.2, pp. 552–553.
* M. Eichler and D. Zagier, *The Theory of Jacobi Forms*, Progress in Mathematics 55,
  Birkhäuser (1985), Theorem 2.2.
-/

public section

open Matrix QuadraticMap

namespace TauCeti.JacobiForm

variable {R ι : Type*} [CommRing R] [Fintype ι]

/-- The shift `S_{a,c,ℓ}(Q, r) = (Q + c (a (ℓ ⬝ᵥ ·)² - (r ⬝ᵥ ·) (ℓ ⬝ᵥ ·)), r - 2aℓ)` of Fourier
indices of Jacobi forms with index parameter `a`, along the lattice vector `ℓ` with lattice
parameter `c`. The module docstring relates `a` and `c` to the index of the form. -/
def fourierShift (a c : R) (ℓ : ι → R) (p : QuadraticForm R (ι → R) × (ι → R)) :
    QuadraticForm R (ι → R) × (ι → R) :=
  (p.1 + c • (a • linMulLin (dotProductBilin R R ℓ) (dotProductBilin R R ℓ) -
      linMulLin (dotProductBilin R R p.2) (dotProductBilin R R ℓ)), p.2 - (2 * a) • ℓ)

/-- The quadratic form of the shift of `p = (Q, r)`:
`Q(x) + c (a (ℓ ⬝ᵥ x)² - (r ⬝ᵥ x) (ℓ ⬝ᵥ x))`. -/
@[simp]
theorem fourierShift_fst_apply (a c : R) (ℓ : ι → R) (p : QuadraticForm R (ι → R) × (ι → R))
    (x : ι → R) :
    (fourierShift a c ℓ p).1 x = p.1 x + c * (a * (ℓ ⬝ᵥ x) ^ 2 - (p.2 ⬝ᵥ x) * (ℓ ⬝ᵥ x)) := by
  simp [fourierShift, _root_.sq]

/-- The vector of the shift of `p = (Q, r)`: `r - 2aℓ`. -/
@[simp]
theorem fourierShift_snd (a c : R) (ℓ : ι → R) (p : QuadraticForm R (ι → R) × (ι → R)) :
    (fourierShift a c ℓ p).2 = p.2 - (2 * a) • ℓ :=
  (rfl)

/-- The shift along the zero vector is the identity. -/
@[simp]
theorem fourierShift_zero (a c : R) (p : QuadraticForm R (ι → R) × (ι → R)) :
    fourierShift a c 0 p = p :=
  Prod.ext (QuadraticMap.ext fun x ↦ by simp) (by simp)

/-- Shifting along `ℓ + k` is shifting along `ℓ`, then along `k`. -/
theorem fourierShift_add (a c : R) (ℓ k : ι → R) (p : QuadraticForm R (ι → R) × (ι → R)) :
    fourierShift a c (ℓ + k) p = fourierShift a c k (fourierShift a c ℓ p) := by
  refine Prod.ext (QuadraticMap.ext fun x ↦ ?_) ?_
  · simp only [fourierShift_fst_apply, fourierShift_snd, add_dotProduct, sub_dotProduct,
      smul_dotProduct, smul_eq_mul]
    ring
  · simp only [fourierShift_snd, smul_add, sub_sub]

/-- The shift along `-ℓ` undoes the shift along `ℓ`, for all parameters `a` and `c`. -/
@[simp]
theorem fourierShift_neg_fourierShift (a c : R) (ℓ : ι → R)
    (p : QuadraticForm R (ι → R) × (ι → R)) :
    fourierShift a c (-ℓ) (fourierShift a c ℓ p) = p := by
  rw [← fourierShift_add, add_neg_cancel, fourierShift_zero]

/-- The discriminant form `Δ_{a,c}(Q, r) = 4aQ - c (r ⬝ᵥ ·)²` of a Fourier index. It is a
quadratic form, not the determinant of one. -/
def fourierDiscriminant (a c : R) (p : QuadraticForm R (ι → R) × (ι → R)) :
    QuadraticForm R (ι → R) :=
  (4 * a) • p.1 - c • linMulLin (dotProductBilin R R p.2) (dotProductBilin R R p.2)

/-- The value of the discriminant form: `Δ_{a,c}(Q, r)(x) = 4a Q(x) - c (r ⬝ᵥ x)²`. -/
@[simp]
theorem fourierDiscriminant_apply (a c : R) (p : QuadraticForm R (ι → R) × (ι → R))
    (x : ι → R) :
    fourierDiscriminant a c p x = 4 * a * p.1 x - c * (p.2 ⬝ᵥ x) ^ 2 := by
  simp [fourierDiscriminant, _root_.sq, mul_assoc]

/-- An index with zero vector has discriminant form `4a Q`. -/
@[simp]
theorem fourierDiscriminant_zero_vector (a c : R) (Q : QuadraticForm R (ι → R)) :
    fourierDiscriminant a c (Q, 0) = (4 * a) • Q :=
  QuadraticMap.ext fun x ↦ by simp

/-- The zero index has zero discriminant form. -/
@[simp]
theorem fourierDiscriminant_zero (a c : R) :
    fourierDiscriminant a c (0 : QuadraticForm R (ι → R) × (ι → R)) = 0 :=
  (fourierDiscriminant_zero_vector a c 0).trans (smul_zero _)

/-- **The discriminant form is invariant under shifts.** -/
@[simp]
theorem fourierDiscriminant_fourierShift (a c : R) (ℓ : ι → R)
    (p : QuadraticForm R (ι → R) × (ι → R)) :
    fourierDiscriminant a c (fourierShift a c ℓ p) = fourierDiscriminant a c p := by
  refine QuadraticMap.ext fun x ↦ ?_
  simp only [fourierDiscriminant_apply, fourierShift_fst_apply, fourierShift_snd, sub_dotProduct,
    smul_dotProduct, smul_eq_mul]
  ring

/-- **The vector of an index is invariant modulo `2a` under shifts.** -/
theorem dvd_sub_fourierShift_snd (a c : R) (ℓ : ι → R) (p : QuadraticForm R (ι → R) × (ι → R))
    (i : ι) : 2 * a ∣ p.2 i - (fourierShift a c ℓ p).2 i :=
  ⟨ℓ i, by simp⟩

/-- Every vector congruent to the vector of `p` modulo `2a` is the vector of a shift of `p`. -/
private theorem exists_fourierShift_snd_eq (a c : R) (p : QuadraticForm R (ι → R) × (ι → R))
    {ν : ι → R} (hν : ∀ i, 2 * a ∣ p.2 i - ν i) : ∃ ℓ, (fourierShift a c ℓ p).2 = ν := by
  obtain ⟨ℓ, hℓ⟩ : (fun _ : ι ↦ 2 * a) ∣ p.2 - ν := pi_dvd_iff.mpr hν
  replace hℓ : p.2 - ν = (2 * a) • ℓ :=
    hℓ.trans (funext fun i ↦ by simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul])
  exact ⟨ℓ, by rw [fourierShift_snd, ← hℓ, sub_sub_cancel]⟩

/-- When `2a` is regular, a Fourier index is determined by its vector and its discriminant form. -/
theorem eq_of_fourierDiscriminant_eq {a c : R} (ha : IsRegular (2 * a))
    {p q : QuadraticForm R (ι → R) × (ι → R)} (h₂ : p.2 = q.2)
    (h : fourierDiscriminant a c p = fourierDiscriminant a c q) : p = q := by
  have h4 : IsRegular (4 * a) := by
    rw [show 4 * a = 2 * (2 * a) by ring]
    exact ha.of_mul_left.mul ha
  refine Prod.ext (QuadraticMap.ext fun x ↦ h4.left ?_) h₂
  simpa [h₂] using DFunLike.congr_fun h x

/-- **Uniqueness of the shift parameter.** When `2a` is regular, distinct vectors shift a Fourier
index to distinct indices. -/
theorem fourierShift_left_injective {a : R} (ha : IsRegular (2 * a)) (c : R)
    (p : QuadraticForm R (ι → R) × (ι → R)) :
    Function.Injective fun ℓ : ι → R ↦ fourierShift a c ℓ p := by
  intro ℓ k h
  have h₂ := congrArg Prod.snd h
  simp only [fourierShift_snd, sub_right_inj] at h₂
  exact funext fun i ↦ ha.left (by simpa only [Pi.smul_apply, smul_eq_mul] using congrFun h₂ i)

/-- **Classification of shift orbits.** When `2a` is regular, the index `q` is a shift of the
index `p` exactly when the two have the same discriminant form and their vectors are congruent
modulo `2a`. -/
theorem exists_fourierShift_eq_iff {a : R} (ha : IsRegular (2 * a)) (c : R)
    {p q : QuadraticForm R (ι → R) × (ι → R)} :
    (∃ ℓ, fourierShift a c ℓ p = q) ↔
      fourierDiscriminant a c p = fourierDiscriminant a c q ∧ ∀ i, 2 * a ∣ p.2 i - q.2 i := by
  refine ⟨?_, fun ⟨hΔ, hdvd⟩ ↦ ?_⟩
  · rintro ⟨ℓ, rfl⟩
    exact ⟨(fourierDiscriminant_fourierShift a c ℓ p).symm, dvd_sub_fourierShift_snd a c ℓ p⟩
  · obtain ⟨ℓ, hℓ⟩ := exists_fourierShift_snd_eq a c p hdvd
    exact ⟨ℓ, eq_of_fourierDiscriminant_eq ha hℓ
      ((fourierDiscriminant_fourierShift a c ℓ p).trans hΔ)⟩

/-- **Unique representative with a prescribed vector.** When `2a` is regular and the vector `ν` is
congruent to the vector of `p` modulo `2a`, exactly one quadratic form `Q` makes `(Q, ν)` have the
discriminant form of `p`; then `(Q, ν)` is a shift of `p` by `exists_fourierShift_eq_iff`. -/
theorem existsUnique_fourierDiscriminant_eq {a : R} (ha : IsRegular (2 * a)) (c : R)
    (p : QuadraticForm R (ι → R) × (ι → R)) {ν : ι → R} (hν : ∀ i, 2 * a ∣ p.2 i - ν i) :
    ∃! Q : QuadraticForm R (ι → R), fourierDiscriminant a c (Q, ν) = fourierDiscriminant a c p := by
  obtain ⟨ℓ, hsnd⟩ := exists_fourierShift_snd_eq a c p hν
  have hS : fourierDiscriminant a c ((fourierShift a c ℓ p).1, ν) = fourierDiscriminant a c p := by
    rw [← hsnd, fourierDiscriminant_fourierShift]
  refine ⟨(fourierShift a c ℓ p).1, hS, fun Q hQ ↦ ?_⟩
  exact congrArg Prod.fst
    (eq_of_fourierDiscriminant_eq (p := (Q, ν)) (q := ((fourierShift a c ℓ p).1, ν)) ha rfl
      (hQ.trans hS.symm))

/-- **Shift-invariant functions of Fourier indices.** When `2a` is regular, a function `B` of
Fourier indices that is unchanged by every shift of `p` takes the same value at `p` and at any
index `q` with the discriminant form of `p` and a vector congruent to that of `p` modulo `2a`. -/
theorem apply_eq_of_fourierDiscriminant_eq {A : Type*} {a : R} (ha : IsRegular (2 * a)) {c : R}
    (B : QuadraticForm R (ι → R) × (ι → R) → A) {p q : QuadraticForm R (ι → R) × (ι → R)}
    (hB : ∀ ℓ, B (fourierShift a c ℓ p) = B p)
    (h : fourierDiscriminant a c p = fourierDiscriminant a c q) (hpq : ∀ i, 2 * a ∣ p.2 i - q.2 i) :
    B p = B q := by
  obtain ⟨ℓ, rfl⟩ := (exists_fourierShift_eq_iff ha c).2 ⟨h, hpq⟩
  exact (hB ℓ).symm

end TauCeti.JacobiForm
