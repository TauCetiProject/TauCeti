/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Riley.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import TauCeti.LinearAlgebra.Eigenspace.Matrix
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.ConjAct

/-!
# Riley's normal form for a pair in `SL₂`

Over an algebraically closed field `K`, two elements `X, Y` of `SL(2, K)` with the same trace that
do not commute are simultaneously conjugate to Riley's pair `!![l, 1; 0, l⁻¹]`, `!![l, 0; -u, l⁻¹]`
for some `l ≠ 0` and `u`. Then `l + l⁻¹ = tr X` and `u = tr (X Y⁻¹) - 2`. In particular this
applies to the images of two conjugate generators of a group, such as two meridians of a two-bridge
knot. No irreducibility is needed, and the characteristic of `K` is arbitrary.

## Main results

* `TauCeti.exists_conj_eq_rileyA_rileyB`: the normal form for two matrices.
* `TauCeti.exists_conj_rileyA_rileyB`: the normal form for the images of two conjugate elements of
  a group.

## Implementation notes

The matrix `Y` has an eigenvector `q`, with eigenvalue `l⁻¹` say, which is not an eigenvector of
`X`: otherwise `X` and `Y` commute. Scale `q` so that `p = X q - l⁻¹ q` and `q` span a
parallelogram of area one. In the basis `p, q` the matrix `X` is Riley's first matrix by the
Cayley–Hamilton theorem, and `Y`, which has the eigenvector `q` and the trace of `X`, is Riley's
second one.

## References

* R. Riley, *Nonabelian representations of 2-bridge knot groups*, Quart. J. Math. Oxford Ser. (2)
  35 (1984).
* M. L. Macasieb, K. L. Petersen, R. M. van Luijk, *On character varieties of two-bridge knot
  groups*, Proc. Lond. Math. Soc. (3) 103 (2011), Proposition 2.1.
-/

public section

open Matrix
open scoped MatrixGroups

namespace TauCeti

/-- **Riley's basis.** Let `q` be an eigenvector of `Y` with eigenvalue `l⁻¹` and suppose that
`p = X q - l⁻¹ q` and `q` span a parallelogram of area one. If `X` and `Y` have trace `l + l⁻¹`,
then in the basis `p, q` they are Riley's pair. -/
private theorem exists_conj_of_eigenvector {R : Type*} [CommRing R] {X Y : SL(2, R)} (l : Rˣ)
    (hX : (X : Matrix (Fin 2) (Fin 2) R).trace = l + ((l⁻¹ : Rˣ) : R))
    (hY : (Y : Matrix (Fin 2) (Fin 2) R).trace = l + ((l⁻¹ : Rˣ) : R)) {q : Fin 2 → R}
    (hq : (Y : Matrix (Fin 2) (Fin 2) R) *ᵥ q = ((l⁻¹ : Rˣ) : R) • q)
    (hXq : ((X : Matrix (Fin 2) (Fin 2) R) *ᵥ q) 0 * q 1 -
      ((X : Matrix (Fin 2) (Fin 2) R) *ᵥ q) 1 * q 0 = 1) :
    ∃ (u : R) (g : SL(2, R)), g * rileyA l * g⁻¹ = X ∧ g * rileyB l u * g⁻¹ = Y := by
  have hdX := X.det_coe
  have hdY := Y.det_coe
  have hl : (l : R) * ((l⁻¹ : Rˣ) : R) = 1 := l.mul_inv
  have hq₀ := congrFun hq 0
  have hq₁ := congrFun hq 1
  simp only [mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul, det_fin_two,
    trace_fin_two] at hX hY hdX hdY hq₀ hq₁ hXq
  obtain ⟨p₀, hp₀⟩ : ∃ p₀, p₀ = X 0 0 * q 0 + X 0 1 * q 1 - ((l⁻¹ : Rˣ) : R) * q 0 := ⟨_, rfl⟩
  obtain ⟨p₁, hp₁⟩ : ∃ p₁, p₁ = X 1 0 * q 0 + X 1 1 * q 1 - ((l⁻¹ : Rˣ) : R) * q 1 := ⟨_, rfl⟩
  have hdet : p₀ * q 1 - q 0 * p₁ = 1 := by
    rw [hp₀, hp₁]
    linear_combination hXq
  obtain ⟨g, hg⟩ : ∃ g : SL(2, R), (g : Matrix (Fin 2) (Fin 2) R) = !![p₀, q 0; p₁, q 1] :=
    ⟨⟨_, by rwa [det_fin_two_of]⟩, rfl⟩
  -- By the Cayley–Hamilton theorem, `X p = l p`.
  have hX₀ : X 0 0 * p₀ + X 0 1 * p₁ = p₀ * l := by
    rw [hp₀, hp₁]
    linear_combination (X 0 0 * q 0 + X 0 1 * q 1) * hX - q 0 * hdX + q 0 * hl
  have hX₁ : X 1 0 * p₀ + X 1 1 * p₁ = p₁ * l := by
    rw [hp₀, hp₁]
    linear_combination (X 1 0 * q 0 + X 1 1 * q 1) * hX - q 1 * hdX + q 1 * hl
  -- The first coordinate of `Y p` in the basis `p, q` is `l`, since `tr Y = l + l⁻¹`.
  have hα : (Y 0 0 * p₀ + Y 0 1 * p₁) * q 1 - (Y 1 0 * p₀ + Y 1 1 * p₁) * q 0 = l := by
    linear_combination (p₀ * q 1 - q 0 * p₁) * hY - p₀ * hq₁ + p₁ * hq₀ + (l : R) * hdet
  refine ⟨p₁ * (Y 0 0 * p₀ + Y 0 1 * p₁) - p₀ * (Y 1 0 * p₀ + Y 1 1 * p₁), g, ?_, ?_⟩ <;>
    rw [mul_inv_eq_iff_eq_mul] <;> ext i j <;>
    rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul, hg]
  · fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination -hX₀
    · linear_combination hp₀
    · linear_combination -hX₁
    · linear_combination hp₁
  · fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination (Y 0 0 * p₀ + Y 0 1 * p₁) * hdet - p₀ * hα
    · linear_combination -hq₀
    · linear_combination (Y 1 0 * p₀ + Y 1 1 * p₁) * hdet - p₁ * hα
    · linear_combination -hq₁

variable {K : Type*} [Field K]

/-- Vectors `p` and `q ≠ 0` in the plane that span no area are proportional. -/
private theorem exists_eq_smul_of_cross_eq_zero {p q : Fin 2 → K} (hq : q ≠ 0)
    (h : p 0 * q 1 - p 1 * q 0 = 0) : ∃ a : K, p = a • q := by
  by_contra! H
  have h' := (LinearIndependent.pair_iff' hq).2 fun a ha => H a ha.symm
  have hu := Matrix.linearIndependent_row_iff_isUnit (A := of ![q, p]).1 h'
  rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero, det_fin_two] at hu
  simp only [of_apply, cons_val_zero, cons_val_one] at hu
  exact hu (by linear_combination -h)

/-- Two common eigenvectors of matrices that do not commute are proportional. -/
private theorem cross_eq_zero_of_common_eigenvectors {X Y : Matrix (Fin 2) (Fin 2) K}
    (hXY : ¬Commute X Y) {p q : Fin 2 → K} {a b c d : K}
    (hXp : X *ᵥ p = a • p) (hYp : Y *ᵥ p = b • p) (hXq : X *ᵥ q = c • q) (hYq : Y *ᵥ q = d • q) :
    p 0 * q 1 - p 1 * q 0 = 0 := by
  by_contra hpq
  have hp : (X * Y - Y * X) *ᵥ p = 0 := by
    rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hXp, hYp, mulVec_smul, mulVec_smul, hXp, hYp,
      smul_comm, sub_self]
  have hq : (X * Y - Y * X) *ᵥ q = 0 := by
    rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hXq, hYq, mulVec_smul, mulVec_smul, hXq, hYq,
      smul_comm, sub_self]
  refine hXY (sub_eq_zero.1 ?_)
  have h : (X * Y - Y * X) * !![p 0, q 0; p 1, q 1] = 0 := by
    ext i j
    fin_cases j
    · simpa [mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two] using congrFun hp i
    · simpa [mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two] using congrFun hq i
  have hu : IsUnit !![p 0, q 0; p 1, q 1] := by
    rw [isUnit_iff_isUnit_det, det_fin_two_of, isUnit_iff_ne_zero]
    rwa [mul_comm (q 0)]
  exact (hu.mul_left_eq_zero).1 h

/-- Matrices with a common eigenvector `q` for the eigenvalue `m`, both of trace `2 m`, commute. -/
private theorem commute_of_common_eigenvector {X Y : Matrix (Fin 2) (Fin 2) K} {m : K}
    (hX : X.trace = m + m) (hY : Y.trace = m + m) {q : Fin 2 → K} (hq : q ≠ 0)
    (hXq : X *ᵥ q = m • q) (hYq : Y *ᵥ q = m • q) : Commute X Y := by
  have hX₀ := congrFun hXq 0
  have hX₁ := congrFun hXq 1
  have hY₀ := congrFun hYq 0
  have hY₁ := congrFun hYq 1
  simp only [mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul, trace_fin_two]
    at hX hY hX₀ hX₁ hY₀ hY₁
  have hq' : q 0 ≠ 0 ∨ q 1 ≠ 0 := by
    by_contra! h
    exact hq (funext (Fin.forall_fin_two.2 h))
  rw [commute_iff_eq]
  ext i j
  obtain h | h := hq' <;> fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one] <;>
    apply mul_left_cancel₀ h <;> grind

/-- A root `m` of the characteristic polynomial of `Y ∈ SL(2, K)` has an eigenvector. -/
private theorem exists_eigenvector_of_add_inv_eq_trace {Y : SL(2, K)} (m : Kˣ)
    (hm : (Y : Matrix (Fin 2) (Fin 2) K).trace = m + ((m⁻¹ : Kˣ) : K)) :
    ∃ q ≠ 0, (Y : Matrix (Fin 2) (Fin 2) K) *ᵥ q = (m : K) • q := by
  rw [← mem_spectrum_iff_exists_mulVec_eq_smul, mem_spectrum_iff_isRoot_charpoly,
    Polynomial.IsRoot.def, charpoly_fin_two, hm, Y.det_coe]
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C]
  linear_combination -m.mul_inv

/-- If `X, Y ∈ SL(2, K)` have the same trace and do not commute, and the characteristic polynomial
of `Y` splits, then `Y` has an eigenvector that is not an eigenvector of `X`. -/
private theorem exists_eigenvector_not_eigenvector {X Y : SL(2, K)}
    (hXY : ¬Commute (X : Matrix (Fin 2) (Fin 2) K) Y) (m : Kˣ)
    (hX : (X : Matrix (Fin 2) (Fin 2) K).trace = m + ((m⁻¹ : Kˣ) : K))
    (hY : (Y : Matrix (Fin 2) (Fin 2) K).trace = m + ((m⁻¹ : Kˣ) : K)) :
    ∃ (l : Kˣ) (q : Fin 2 → K), (l : K) + ((l⁻¹ : Kˣ) : K) = m + ((m⁻¹ : Kˣ) : K) ∧
      (Y : Matrix (Fin 2) (Fin 2) K) *ᵥ q = ((l⁻¹ : Kˣ) : K) • q ∧
      ((X : Matrix (Fin 2) (Fin 2) K) *ᵥ q) 0 * q 1 -
        ((X : Matrix (Fin 2) (Fin 2) K) *ᵥ q) 1 * q 0 ≠ 0 := by
  by_contra! H
  have hY' : (Y : Matrix (Fin 2) (Fin 2) K).trace = ((m⁻¹ : Kˣ) : K) + ((m⁻¹⁻¹ : Kˣ) : K) := by
    rw [hY, inv_inv, add_comm]
  obtain ⟨q, hq, hYq⟩ := exists_eigenvector_of_add_inv_eq_trace m hY
  obtain ⟨p, hp, hYp⟩ := exists_eigenvector_of_add_inv_eq_trace m⁻¹ hY'
  obtain ⟨a, hXq⟩ := exists_eq_smul_of_cross_eq_zero hq
    (H m⁻¹ q (by rw [inv_inv, add_comm]) (by rwa [inv_inv]))
  obtain ⟨b, hXp⟩ := exists_eq_smul_of_cross_eq_zero hp (H m p rfl hYp)
  -- The two eigenvectors of `Y` are common eigenvectors, hence proportional, and `m = m⁻¹`.
  obtain ⟨c, rfl⟩ := exists_eq_smul_of_cross_eq_zero hq
    (cross_eq_zero_of_common_eigenvectors hXY hXp hYp hXq hYq)
  have hc : c ≠ 0 := fun hc => hp (by rw [hc, zero_smul])
  have hm : ((m⁻¹ : Kˣ) : K) = m := by
    rw [mulVec_smul, hYq, smul_comm] at hYp
    exact (smul_left_injective K hp hYp).symm
  -- So `q` is an eigenvector of `X` for the eigenvalue `m` as well.
  have ha : a = m := by
    have h0 : ((X : Matrix (Fin 2) (Fin 2) K) - a • 1).det = 0 :=
      exists_mulVec_eq_zero_iff.1
        ⟨q, hq, by rw [sub_mulVec, hXq, smul_mulVec, one_mulVec, sub_self]⟩
    have hdX := X.det_coe
    have hmm := m.mul_inv
    rw [hm] at hX hmm
    rw [trace_fin_two] at hX
    rw [det_fin_two] at hdX
    simp only [det_fin_two, Matrix.sub_apply, Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one,
      ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true, one_apply_ne, mul_zero, sub_zero] at h0
    refine sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ?_)
    linear_combination h0 - hdX + a * hX + hmm
  rw [hm] at hX hY
  exact hXY (commute_of_common_eigenvector hX hY hq (ha ▸ hXq) hYq)

/-- If `X` is conjugate to Riley's first matrix, then `tr X = l + l⁻¹`. -/
theorem trace_eq_of_conj_rileyA {R : Type*} [CommRing R] {X g : SL(2, R)} {l : Rˣ}
    (hX : g * rileyA l * g⁻¹ = X) :
    (X : Matrix (Fin 2) (Fin 2) R).trace = l + ((l⁻¹ : Rˣ) : R) := by
  rw [← hX, SpecialLinearGroup.trace_mul_mul_inv, trace_rileyA]

/-- If `X` and `Y` are simultaneously conjugate to Riley's pair, then `tr (X Y⁻¹) = 2 + u`. -/
theorem trace_mul_inv_eq_of_conj_rileyA_rileyB {R : Type*} [CommRing R] {X Y g : SL(2, R)}
    {l : Rˣ} {u : R} (hX : g * rileyA l * g⁻¹ = X) (hY : g * rileyB l u * g⁻¹ = Y) :
    ((X * Y⁻¹ : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace = 2 + u := by
  have h : X * Y⁻¹ = g * (rileyA l * (rileyB l u)⁻¹) * g⁻¹ := by
    rw [← hX, ← hY]
    group
  rw [h, SpecialLinearGroup.trace_mul_mul_inv, trace_rileyA_mul_inv_rileyB]

/-- **Riley's normal form.** Over an algebraically closed field, two elements of `SL(2, K)` with
the same trace that do not commute are simultaneously conjugate to Riley's pair
(Macasieb–Petersen–van Luijk, Proposition 2.1). The traces determine the parameters, up to
exchanging `l` and `l⁻¹`: see `TauCeti.trace_eq_of_conj_rileyA` and
`TauCeti.trace_mul_inv_eq_of_conj_rileyA_rileyB`. -/
theorem exists_conj_eq_rileyA_rileyB [IsAlgClosed K] {X Y : SL(2, K)}
    (htr : (X : Matrix (Fin 2) (Fin 2) K).trace = (Y : Matrix (Fin 2) (Fin 2) K).trace)
    (hXY : ¬Commute X Y) :
    ∃ (l : Kˣ) (u : K) (g : SL(2, K)), g * rileyA l * g⁻¹ = X ∧ g * rileyB l u * g⁻¹ = Y := by
  -- `m` is a root of the characteristic polynomial `T² - tr X T + 1`.
  obtain ⟨m, hm⟩ : ∃ m : Kˣ,
      (X : Matrix (Fin 2) (Fin 2) K).trace = m + ((m⁻¹ : Kˣ) : K) := by
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (X : Matrix (Fin 2) (Fin 2) K).charpoly
      (by simp [charpoly_degree_eq_dim])
    have hroot : z ^ 2 - (X : Matrix (Fin 2) (Fin 2) K).trace * z + 1 = 0 := by
      simpa [Polynomial.IsRoot.def, charpoly_fin_two, X.det_coe] using hz
    have hz0 : z ≠ 0 := by
      rintro rfl
      simp at hroot
    refine ⟨Units.mk0 z hz0, ?_⟩
    rw [Units.val_inv_eq_inv_val, Units.val_mk0]
    field_simp
    linear_combination -hroot
  have hXY' : ¬Commute (X : Matrix (Fin 2) (Fin 2) K) Y := fun h => hXY <| by
    rw [commute_iff_eq, SpecialLinearGroup.ext_iff, Matrix.ext_iff, SpecialLinearGroup.coe_mul,
      SpecialLinearGroup.coe_mul]
    exact h
  obtain ⟨l, q, hl, hq, hne⟩ := exists_eigenvector_not_eigenvector hXY' m hm (htr ▸ hm)
  -- Scale the eigenvector so that Riley's basis spans area one.
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (((X : Matrix (Fin 2) (Fin 2) K) *ᵥ q) 0 * q 1 -
    ((X : Matrix (Fin 2) (Fin 2) K) *ᵥ q) 1 * q 0)⁻¹ two_pos
  obtain ⟨u, g, h⟩ := exists_conj_of_eigenvector l (hm.trans hl.symm) ((htr ▸ hm).trans hl.symm)
    (q := s • q) (by rw [mulVec_smul, hq, smul_comm]) (by
      rw [mulVec_smul]
      simp only [Pi.smul_apply, smul_eq_mul]
      linear_combination (((X : Matrix (Fin 2) (Fin 2) K) *ᵥ q) 0 * q 1 -
        ((X : Matrix (Fin 2) (Fin 2) K) *ᵥ q) 1 * q 0) * hs + inv_mul_cancel₀ hne)
  exact ⟨l, u, g, h⟩

/-- **Riley's normal form for group representations.** Over an algebraically closed field `K`, a
homomorphism to `SL(2, K)` sending two conjugate elements `a`, `b` to matrices that do not commute
is conjugate, on `a` and `b`, to Riley's pair. -/
theorem exists_conj_rileyA_rileyB {G : Type*} [Group G] [IsAlgClosed K] {a b : G}
    (hab : IsConj a b) (ρ : G →* SL(2, K)) (hρ : ¬Commute (ρ a) (ρ b)) :
    ∃ (l : Kˣ) (u : K) (g : SL(2, K)),
      g * rileyA l * g⁻¹ = ρ a ∧ g * rileyB l u * g⁻¹ = ρ b := by
  refine exists_conj_eq_rileyA_rileyB ?_ hρ
  obtain ⟨c, hc⟩ := isConj_iff.1 hab
  rw [← hc, _root_.map_mul, _root_.map_mul, _root_.map_inv, SpecialLinearGroup.trace_mul_mul_inv]

end TauCeti
