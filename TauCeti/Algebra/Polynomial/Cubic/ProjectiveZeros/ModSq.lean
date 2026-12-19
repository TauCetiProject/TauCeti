/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import TauCeti.Algebra.Polynomial.Cubic.BinaryForm
public import TauCeti.Algebra.Polynomial.Cubic.ProjectiveZeros.Basic
import TauCeti.Algebra.Polynomial.Cubic.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Coprime

/-!
# Projective zeros of an integral binary cubic form modulo `p²`

Let `f` be an integral binary cubic form and `p` a prime. A point `α` of the projective line
`ℙ¹(𝔽_p)` is a *zero of `f` modulo `p²`* if `f(v) ≡ 0 (mod p²)` for every integral vector `v` whose
reduction modulo `p` is a nonzero vector on the line `α` (`Cubic.projectiveZerosModSq`). These
points count the overrings of index `p` of the cubic ring of `f` (Bhargava–Shankar–Tsimerman,
Proposition 16).

Moving `α` to `(1 : 0)` by some `g ∈ GL₂(ℤ)`, the condition says that `g • f` has `p² ∣ a` and
`p ∣ b` (`Cubic.mem_projectiveZerosModSq_iff_exists`). In particular `g • f ≡ y² (c x + d y)`
modulo `p`, so `α` is a double zero of `f` modulo `p` (every point is one when `f ≡ 0 (mod p)`).
These are the double zeros "with `f(α') ≡ 0 (mod p²)` for every lift `α'`" of
Bhargava–Shankar–Tsimerman. Being a double zero modulo `p` is not enough: `(1 : 0)` is a double
zero of `p x³ + x y²` modulo `p`, but the lift `(1, 0)` gives the value `p`.

## Main definitions

* `Cubic.projectiveZerosModSq P p`: the points of `ℙ¹(𝔽_p)` at which every integral lift is a zero
  of `P` modulo `p²`.

## Main results

* `Projectivization.exists_dvd_sub_mul_of_mk_eq_mk`: integral vectors whose reductions modulo `p`
  span the same line are congruent modulo `p` up to an integer multiple.
* `Cubic.mk_row_mem_projectiveZerosModSq_iff`: the reduction of the first row of `g ∈ GL₂(ℤ)` is a
  zero modulo `p²` exactly when `p² ∣ (g • P).a` and `p ∣ (g • P).b`.
* `Cubic.mem_projectiveZerosModSq_iff_exists`: a point is a zero modulo `p²` exactly when some
  `g ∈ GL₂(ℤ)` moving it to `(1 : 0)` gives `p² ∣ (g • P).a` and `p ∣ (g • P).b`.
* `Cubic.projectiveZerosModSq_subset`: zeros modulo `p²` are zeros of `P` modulo `p`.

## References

* M. Bhargava, A. Shankar and J. Tsimerman, *On the Davenport–Heilbronn theorems and second order
  terms*, Invent. Math. **193** (2013), 439–499, §3, Proposition 16 and its proof.
-/

public section

open MvPolynomial Matrix
open scoped LinearAlgebra.Projectivization

namespace Projectivization

/-- If the reductions modulo a prime `p` of two integral vectors `v` and `w` span the same line,
then `v ≡ m w (mod p)` for some integer `m`. -/
theorem exists_dvd_sub_mul_of_mk_eq_mk {ι : Type*} {p : ℕ} [Fact p.Prime] {v w : ι → ℤ}
    (hv : (Int.cast ∘ v : ι → ZMod p) ≠ 0) (hw : (Int.cast ∘ w : ι → ZMod p) ≠ 0)
    (h : mk (ZMod p) _ hv = mk (ZMod p) _ hw) : ∃ m : ℤ, ∀ j, (p : ℤ) ∣ v j - m * w j := by
  obtain ⟨l, hl⟩ := (mk_eq_mk_iff' _ _ _ hv hw).1 h
  obtain ⟨m, rfl⟩ := ZMod.intCast_surjective l
  refine ⟨m, fun j ↦ ?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have := congr_fun hl j
  simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul] at this
  push_cast
  rw [← this, sub_self]

end Projectivization

namespace Cubic

variable (P : Cubic ℤ) (p : ℕ) [Fact p.Prime]

/-- The **projective zeros modulo `p²`** of an integral binary cubic form `f`: the points `α` of
`ℙ¹(𝔽_p)` such that `p² ∣ f(v)` for every integral vector `v` whose reduction modulo `p` is a
nonzero vector on the line `α`. -/
def projectiveZerosModSq : Set (ℙ (ZMod p) (Fin 2 → ZMod p)) :=
  {x | ∀ (v : Fin 2 → ℤ) (hv : (Int.cast ∘ v : Fin 2 → ZMod p) ≠ 0),
    Projectivization.mk (ZMod p) (Int.cast ∘ v) hv = x →
      (p : ℤ) ^ 2 ∣ eval v (P.toPoly.homogenize 3)}

variable {P p}

theorem mem_projectiveZerosModSq {x : ℙ (ZMod p) (Fin 2 → ZMod p)} :
    x ∈ P.projectiveZerosModSq p ↔ ∀ (v : Fin 2 → ℤ) (hv : (Int.cast ∘ v : Fin 2 → ZMod p) ≠ 0),
      Projectivization.mk (ZMod p) (Int.cast ∘ v) hv = x →
        (p : ℤ) ^ 2 ∣ eval v (P.toPoly.homogenize 3) :=
  Iff.rfl

/-- `f(x g₀ + y g₁) = det(g) (g • f)(x, y)` for the rows `g₀, g₁` of `g`. -/
private theorem eval_add_smul_row (g : GL (Fin 2) ℤ) (x y : ℤ) :
    eval (fun j ↦ x * (g : Matrix (Fin 2) (Fin 2) ℤ) 0 j + y * (g : Matrix (Fin 2) (Fin 2) ℤ) 1 j)
        (P.toPoly.homogenize 3) =
      ↑(GeneralLinearGroup.det g) * ((g • P).a * x ^ 3 + (g • P).b * x ^ 2 * y +
        (g • P).c * x * y ^ 2 + (g • P).d * y ^ 3) := by
  have h := eval_homogenize_toPoly_smul g P ![x, y]
  have hv : ![x, y] ᵥ* (g : Matrix (Fin 2) (Fin 2) ℤ) =
      fun j ↦ x * (g : Matrix (Fin 2) (Fin 2) ℤ) 0 j + y * (g : Matrix (Fin 2) (Fin 2) ℤ) 1 j := by
    ext j
    simp [vecMul, dotProduct, Fin.sum_univ_two]
  rw [hv, eval_homogenize_toPoly (g • P)] at h
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h
  rw [h, ← mul_assoc, Units.mul_inv, one_mul]

/-- If `p² ∣ (g • f).a` and `p ∣ (g • f).b`, then `p² ∣ f(v)` for every lift `v` of the reduction
of the first row of `g`: such a `v` is `(m + p s₀) g₀ + p s₁ g₁`. -/
private theorem sq_dvd_eval_of_mk_eq (g : GL (Fin 2) ℤ)
    (hg : (Int.cast ∘ (g : Matrix (Fin 2) (Fin 2) ℤ) 0 : Fin 2 → ZMod p) ≠ 0)
    (ha : (p : ℤ) ^ 2 ∣ (g • P).a) (hb : (p : ℤ) ∣ (g • P).b) (v : Fin 2 → ℤ)
    (hv : (Int.cast ∘ v : Fin 2 → ZMod p) ≠ 0)
    (hmk : Projectivization.mk (ZMod p) _ hv = Projectivization.mk (ZMod p) _ hg) :
    (p : ℤ) ^ 2 ∣ eval v (P.toPoly.homogenize 3) := by
  -- `v ≡ m g₀ (mod p)`, so `v = (m + p s₀) g₀ + p s₁ g₁`
  obtain ⟨m, hdvd⟩ := Projectivization.exists_dvd_sub_mul_of_mk_eq_mk hv hg hmk
  choose t ht using hdvd
  set s := t ᵥ* ((g⁻¹ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ)
  have hst : s ᵥ* (g : Matrix (Fin 2) (Fin 2) ℤ) = t := by
    rw [vecMul_vecMul, ← GeneralLinearGroup.coe_mul, inv_mul_cancel, GeneralLinearGroup.coe_one,
      vecMul_one]
  have hv' : v = fun j ↦ (m + p * s 0) * (g : Matrix (Fin 2) (Fin 2) ℤ) 0 j +
      (p * s 1) * (g : Matrix (Fin 2) (Fin 2) ℤ) 1 j := by
    ext j
    have hj := congr_fun hst j
    simp only [vecMul, dotProduct, Fin.sum_univ_two] at hj
    linear_combination ht j - (p : ℤ) * hj
  rw [hv', eval_add_smul_row]
  refine Dvd.dvd.mul_left ?_ _
  obtain ⟨a, ha⟩ := ha
  obtain ⟨b, hb⟩ := hb
  exact ⟨a * (m + p * s 0) ^ 3 + b * (m + p * s 0) ^ 2 * s 1 +
    (g • P).c * (m + p * s 0) * s 1 ^ 2 + (g • P).d * p * s 1 ^ 3, by rw [ha, hb]; ring⟩

/-- **Zeros modulo `p²` in a normal form.** The reduction of the first row of `g ∈ GL₂(ℤ)` is a
projective zero of `f` modulo `p²` exactly when `g • f` has `p² ∣ a` and `p ∣ b`, that is when
`(1 : 0)` is a zero of `g • f` modulo `p²`. -/
theorem mk_row_mem_projectiveZerosModSq_iff (g : GL (Fin 2) ℤ)
    (hg : (Int.cast ∘ (g : Matrix (Fin 2) (Fin 2) ℤ) 0 : Fin 2 → ZMod p) ≠ 0) :
    Projectivization.mk (ZMod p) _ hg ∈ P.projectiveZerosModSq p ↔
      (p : ℤ) ^ 2 ∣ (g • P).a ∧ (p : ℤ) ∣ (g • P).b := by
  set D : ℤˣ := GeneralLinearGroup.det g
  constructor
  · intro h
    -- the lift `g₀` gives `p² ∣ det(g) a'`
    have h₀ := h _ hg rfl
    have e₀ := eval_add_smul_row (P := P) g 1 0
    simp only [one_mul, zero_mul, add_zero, one_pow, mul_one, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero] at e₀
    rw [e₀] at h₀
    have ha : (p : ℤ) ^ 2 ∣ (g • P).a := (Units.dvd_mul_left (u := D)).1 h₀
    refine ⟨ha, ?_⟩
    -- the lift `g₀ + p g₁` gives `p² ∣ det(g) (a' + b' p + c' p² + d' p³)`
    have hv : (Int.cast ∘ fun j ↦ 1 * (g : Matrix (Fin 2) (Fin 2) ℤ) 0 j +
        (p : ℤ) * (g : Matrix (Fin 2) (Fin 2) ℤ) 1 j : Fin 2 → ZMod p) =
        Int.cast ∘ (g : Matrix (Fin 2) (Fin 2) ℤ) 0 := by
      ext j
      simp
    have h₁ := h _ (hv ▸ hg) (by simp_rw [hv])
    rw [eval_add_smul_row, Units.dvd_mul_left] at h₁
    have : (p : ℤ) ^ 2 ∣ (g • P).b * p := by
      have h₂ := (dvd_sub h₁ ha).sub (dvd_mul_right ((p : ℤ) ^ 2) ((g • P).c + (g • P).d * p))
      convert h₂ using 1
      ring
    rw [sq] at this
    exact (mul_dvd_mul_iff_right (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)).1
      (by simpa [mul_comm] using this)
  · exact fun h v hv hmk ↦ sq_dvd_eval_of_mk_eq g hg h.1 h.2 v hv hmk

/-- **Zeros modulo `p²` in coordinates.** A point of `ℙ¹(𝔽_p)` is a projective zero
of `f` modulo `p²` exactly when some `g ∈ GL₂(ℤ)` moving it to `(1 : 0)` gives `p² ∣ a` and
`p ∣ b` for `g • f`, so that `g • f ≡ y² (c x + d y) (mod p)`. -/
theorem mem_projectiveZerosModSq_iff_exists {x : ℙ (ZMod p) (Fin 2 → ZMod p)} :
    x ∈ P.projectiveZerosModSq p ↔
      ∃ (g : GL (Fin 2) ℤ) (hg : (Int.cast ∘ (g : Matrix (Fin 2) (Fin 2) ℤ) 0 :
        Fin 2 → ZMod p) ≠ 0), Projectivization.mk (ZMod p) _ hg = x ∧
          (p : ℤ) ^ 2 ∣ (g • P).a ∧ (p : ℤ) ∣ (g • P).b := by
  constructor
  · intro h
    obtain ⟨g, hg, rfl⟩ := GeneralLinearGroup.exists_mk_row_eq x
    exact ⟨g, hg, rfl, (mk_row_mem_projectiveZerosModSq_iff g hg).1 h⟩
  · rintro ⟨g, hg, rfl, h⟩
    exact (mk_row_mem_projectiveZerosModSq_iff g hg).2 h

/-- A projective zero of `f` modulo `p²` is a projective zero of `f` modulo `p`. -/
theorem projectiveZerosModSq_subset :
    P.projectiveZerosModSq p ⊆ (P.map (Int.castRingHom (ZMod p))).projectiveZeros := by
  intro x hx
  induction x using Projectivization.ind with | h u hu => ?_
  obtain ⟨z, rfl⟩ : ∃ z : Fin 2 → ℤ, Int.cast ∘ z = u := ZMod.intCast_surjective.comp_left u
  have h := hx z hu rfl
  rw [eval_homogenize_toPoly] at h
  have key := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 ((dvd_pow_self (p : ℤ) two_ne_zero).trans h)
  rw [mk_mem_projectiveZeros_iff, eval_homogenize_toPoly]
  simpa [map_a, map_b, map_c, map_d] using key

end Cubic
