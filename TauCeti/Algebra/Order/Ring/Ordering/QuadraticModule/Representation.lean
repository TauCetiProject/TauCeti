/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Order.Ring.Ordering.QuadraticModule.State
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.LinearAlgebra.SesquilinearForm.Basic
import TauCeti.Algebra.Algebra.Basic
import TauCeti.Algebra.Algebra.NatCast

/-!
# Pure states are characters, and the representation theorem

Let `A` be a commutative real algebra and `Q` an Archimedean quadratic module or preprime of `A`.
The extreme points of the states of `Q` (its *pure states*) are multiplicative, so each of them
is a character of `A` nonnegative on `Q` (`TauCeti.map_mul_of_mem_extremePoints_states`). With the
separation of an element outside `Q` by a pure state
(`TauCeti.exists_mem_extremePoints_states_nonpos`), this gives the **representation theorem** of
Stone, Kadison, Krivine and Jacobi: an element of `A` that is positive under every character
nonnegative on `Q` lies in `Q` (`TauCeti.mem_of_forall_charactersOn_pos`). For `A` a polynomial
algebra this is the algebraic core of Putinar's and Handelman's Positivstellensätze.

A pure state `φ` is multiplicative because, for `s` with `0 ≤ φ (s * q)` and
`0 ≤ φ ((r - s) * q)` on `Q`, the functional `b ↦ φ (s * b)` lies between `0` and `r • φ` on
`Q`, and a functional squeezed in this way below a pure state is a multiple of it
(`TauCeti.eq_smul_of_mem_extremePoints_states`); this is
`TauCeti.apply_mul_eq_of_mem_extremePoints_states`. For a preprime this applies to every `s ∈ Q`,
since `Q` is closed under multiplication. For a quadratic module it applies to every square
`s = c ^ 2`, since `φ ((r - c ^ 2) * q) ≥ 0` whenever `r - c ^ 2 ∈ Q`, `q ∈ Q` and `q` is bounded
above (`TauCeti.IsQuadraticModule.apply_algebraMap_sub_sq_mul_nonneg`). Schmüdgen derives this
inequality from the Taylor polynomials of `√(1 - t)` (Lemma 12.34). Here it comes from the
Cauchy–Schwarz inequality for the form `(x, y) ↦ φ (x * y * q)`
(`TauCeti.IsQuadraticModule.apply_mul_mul_sq_le`): the moments `aₘ = φ (c ^ (2 * m) * q)` are
log-convex, hence `a₁ ^ m * a₀ ≤ a₀ ^ m * aₘ`
(`TauCeti.IsQuadraticModule.apply_sq_mul_pow_mul_le`), so they grow at least like
`(a₁ / a₀) ^ m`, while `r - c ^ 2 ∈ Q` bounds them by a multiple of `r ^ m`.

## Main results

* `TauCeti.IsQuadraticModule.apply_mul_mul_sq_le`: the Cauchy–Schwarz inequality for
  `(x, y) ↦ φ (x * y * q)`.
* `TauCeti.IsQuadraticModule.apply_sq_mul_pow_mul_le`: the moments `aₘ = φ (c ^ (2 * m) * q)` are
  log-convex, hence `a₁ ^ m * a₀ ≤ a₀ ^ m * aₘ`.
* `TauCeti.IsQuadraticModule.apply_pow_mul_le`: the bound `φ (c ^ (2 * m) * q) ≤ s * φ 1 * r ^ m`
  when `0 ≤ s`, `s - q ∈ Q` and `r - c ^ 2 ∈ Q`.
* `TauCeti.IsQuadraticModule.apply_algebraMap_sub_sq_mul_nonneg`: `0 ≤ φ ((r - c ^ 2) * q)`.
* `TauCeti.map_mul_of_mem_extremePoints_states`,
  `TauCeti.exists_mem_charactersOn_toLinearMap_eq_of_mem_extremePoints_states`: pure states of an
  Archimedean quadratic module or preprime are characters.
* `TauCeti.mem_of_forall_charactersOn_pos`: the representation theorem.

## References

* K. Schmüdgen, *The Moment Problem*, Graduate Texts in Mathematics 277, Springer, 2017,
  Proposition 12.33, Lemma 12.34 and Theorem 12.35, pp. 300–302.
-/

public section

open Set

namespace TauCeti

variable {A : Type*} [CommRing A] [Algebra ℝ A] {Q : Set A}

namespace IsQuadraticModule

variable {φ : A →ₗ[ℝ] ℝ} {q : A}

/-- **Cauchy–Schwarz inequality for a localizing form.** If `φ` is nonnegative on a quadratic
module `Q` and `q ∈ Q`, then `φ (x * y * q) ^ 2 ≤ φ (x * x * q) * φ (y * y * q)`. -/
theorem apply_mul_mul_sq_le (hQ : IsQuadraticModule Q) (hφ : ∀ q ∈ Q, 0 ≤ φ q) (hq : q ∈ Q)
    (x y : A) : φ (x * y * q) ^ 2 ≤ φ (x * x * q) * φ (y * y * q) := by
  let B : LinearMap.BilinForm ℝ A := (LinearMap.mul ℝ A).compr₂ (φ ∘ₗ LinearMap.mulRight ℝ q)
  have hB (x y : A) : B x y = φ (x * y * q) := by simp [B]
  have := B.apply_mul_apply_le_of_forall_zero_le
    (fun z ↦ (hB z z).symm ▸ hφ _ (hQ.mul_self_mul_mem z hq)) x y
  rwa [hB, hB, hB, hB, mul_comm y x, ← sq] at this

/-- **Growth of the log-convex moments of a localizing functional.** If `φ` is nonnegative on a
quadratic module `Q` and `q ∈ Q`, the values `aₘ = φ (c ^ (2 * m) * q)` are log-convex, and
hence satisfy `a₁ ^ m * a₀ ≤ a₀ ^ m * aₘ`. -/
theorem apply_sq_mul_pow_mul_le (hQ : IsQuadraticModule Q) (hφ : ∀ q ∈ Q, 0 ≤ φ q) (hq : q ∈ Q)
    (c : A) (m : ℕ) : φ (c ^ 2 * q) ^ m * φ q ≤ φ q ^ m * φ (c ^ (2 * m) * q) := by
  set a : ℕ → ℝ := fun m ↦ φ (c ^ (2 * m) * q)
  have ha (m : ℕ) : 0 ≤ a m := hφ _ (by
    simpa only [← pow_add, ← two_mul] using hQ.mul_self_mul_mem (c ^ m) hq)
  have hconv (m : ℕ) : a (m + 1) ^ 2 ≤ a m * a (m + 2) := by
    have := hQ.apply_mul_mul_sq_le hφ hq (c ^ m) (c ^ (m + 2))
    simp only [a]
    rwa [← pow_add, ← pow_add, ← pow_add, show m + (m + 2) = 2 * (m + 1) by ring,
      ← two_mul, show m + 2 + (m + 2) = 2 * (m + 2) by ring] at this
  -- The ratios `a (m + 1) / a m` increase: `a₁ * aₘ ≤ a₀ * aₘ₊₁`.
  have hrat (m : ℕ) : a 1 * a m ≤ a 0 * a (m + 1) := by
    induction m with
    | zero => rw [zero_add, mul_comm]
    | succ m ih =>
      rcases (ha m).eq_or_lt with h0 | hpos
      · have : a (m + 1) = 0 := by nlinarith [hconv m, ha (m + 2)]
        rw [this, mul_zero]
        exact mul_nonneg (ha 0) (ha _)
      · refine le_of_mul_le_mul_left ?_ hpos
        nlinarith [mul_le_mul_of_nonneg_left ih (ha (m + 1)),
          mul_le_mul_of_nonneg_left (hconv m) (ha 0)]
  have key (m : ℕ) : a 1 ^ m * a 0 ≤ a 0 ^ m * a m := by
    induction m with
    | zero => simp
    | succ m ih =>
      calc a 1 ^ (m + 1) * a 0 = a 1 * (a 1 ^ m * a 0) := by ring
        _ ≤ a 1 * (a 0 ^ m * a m) := mul_le_mul_of_nonneg_left ih (ha 1)
        _ = a 0 ^ m * (a 1 * a m) := by ring
        _ ≤ a 0 ^ m * (a 0 * a (m + 1)) :=
          mul_le_mul_of_nonneg_left (hrat m) (pow_nonneg (ha 0) m)
        _ = a 0 ^ (m + 1) * a (m + 1) := by ring
  simpa [a] using key m

/-- **Growth of the moments of a localizing functional.** If `φ` is nonnegative on a quadratic
module `Q`, `s - q ∈ Q` with `0 ≤ s` and `r - c ^ 2 ∈ Q`, then
`φ (c ^ (2 * m) * q) ≤ s * φ 1 * r ^ m`. -/
theorem apply_pow_mul_le (hQ : IsQuadraticModule Q) (hφ : ∀ q ∈ Q, 0 ≤ φ q) {s : ℝ} (hs : 0 ≤ s)
    (hqs : algebraMap ℝ A s - q ∈ Q) {c : A} {r : ℝ} (hc : algebraMap ℝ A r - c ^ 2 ∈ Q)
    (m : ℕ) : φ (c ^ (2 * m) * q) ≤ s * φ 1 * r ^ m := by
  rcases lt_or_ge r 0 with hr | hr
  · -- For `r < 0`, `Q` is the whole algebra, so `φ = 0`.
    have hQu := hQ.eq_univ_of_algebraMap_sub_sq_mem hc hr
    have h0 (x : A) : φ x = 0 := le_antisymm
      (by simpa using hφ (-x) (hQu ▸ mem_univ _)) (hφ x (hQu ▸ mem_univ _))
    simp [h0]
  -- A scalar bound `x ≤ t` in `Q` bounds `φ (x * c ^ (2 * m))` by `t * φ (c ^ (2 * m))`.
  have hb {t : ℝ} {x : A} (hx : algebraMap ℝ A t - x ∈ Q) (m : ℕ) :
      φ (x * c ^ (2 * m)) ≤ t * φ (c ^ (2 * m)) := by
    have h := hφ _ (hQ.mul_self_mul_mem (c ^ m) hx)
    rwa [show c ^ m * c ^ m * (algebraMap ℝ A t - x) = (algebraMap ℝ A t - x) * c ^ (2 * m) by
        ring, LinearMap.map_algebraMap_sub_mul, Algebra.algebraMap_self_apply, sub_nonneg] at h
  have hpow (m : ℕ) : φ (c ^ (2 * m)) ≤ r ^ m * φ 1 := by
    induction m with
    | zero => simp
    | succ m ih =>
      calc φ (c ^ (2 * (m + 1))) = φ (c ^ 2 * c ^ (2 * m)) := by ring_nf
        _ ≤ r * φ (c ^ (2 * m)) := hb hc m
        _ ≤ r * (r ^ m * φ 1) := mul_le_mul_of_nonneg_left ih hr
        _ = r ^ (m + 1) * φ 1 := by ring
  calc φ (c ^ (2 * m) * q) = φ (q * c ^ (2 * m)) := by rw [mul_comm]
    _ ≤ s * φ (c ^ (2 * m)) := hb hqs m
    _ ≤ s * (r ^ m * φ 1) := mul_le_mul_of_nonneg_left (hpow m) hs
    _ = s * φ 1 * r ^ m := by ring

/-- If `φ` is nonnegative on a quadratic module `Q`, `q ∈ Q` is bounded above by a scalar and
`r - c ^ 2 ∈ Q`, then `φ (c ^ 2 * q) ≤ r * φ q`, that is, `0 ≤ φ ((r - c ^ 2) * q)`. The product
`(r - c ^ 2) * q` need not lie in `Q` (compare Schmüdgen, Lemma 12.34). -/
theorem apply_algebraMap_sub_sq_mul_nonneg (hQ : IsQuadraticModule Q) (hφ : ∀ q ∈ Q, 0 ≤ φ q)
    (hq : q ∈ Q) {s : ℝ} (hqs : algebraMap ℝ A s - q ∈ Q) {c : A} {r : ℝ}
    (hc : algebraMap ℝ A r - c ^ 2 ∈ Q) : 0 ≤ φ ((algebraMap ℝ A r - c ^ 2) * q) := by
  rcases lt_or_ge r 0 with hr | hr
  · exact hφ _ (hQ.eq_univ_of_algebraMap_sub_sq_mem hc hr ▸ mem_univ _)
  -- Raise the bound `s` of `q` to a nonnegative one.
  obtain ⟨s, hs, hqs⟩ : ∃ s : ℝ, 0 ≤ s ∧ algebraMap ℝ A s - q ∈ Q :=
    ⟨max s 0, le_max_right _ _, algebraMap_sub_mem_of_le (fun _ h ↦ hQ.algebraMap_mem h)
      (fun _ _ ↦ hQ.add_mem) hqs (le_max_left _ _)⟩
  rw [LinearMap.map_algebraMap_sub_mul, Algebra.algebraMap_self_apply, sub_nonneg]
  -- Suppose `r * v < u` for `u = φ (c ^ 2 * q)` and `v = φ q`.
  by_contra! hlt
  set u := φ (c ^ 2 * q)
  set v := φ q
  have hv : 0 ≤ v := hφ q hq
  have hu : 0 < u := (mul_nonneg hr hv).trans_lt hlt
  rcases hv.eq_or_lt with hv0 | hvpos
  · -- If `v = 0`, Cauchy–Schwarz gives `u ^ 2 ≤ v * φ (c ^ 4 * q) = 0`.
    have : u ^ 2 ≤ v * φ (c ^ 2 * c ^ 2 * q) := by
      simpa using hQ.apply_mul_mul_sq_le hφ hq 1 (c ^ 2)
    rw [← hv0, zero_mul] at this
    exact (pow_pos hu 2).not_ge this
  -- If `v > 0`, `u ^ m * v ≤ v ^ m * K * r ^ m` with `K = s * φ 1`, while `y = r * v / u < 1`.
  set K := s * φ 1
  have hK : 0 ≤ K := mul_nonneg hs (hφ 1 hQ.one_mem)
  have hy : r * v / u < 1 := (div_lt_one hu).2 hlt
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (div_pos hvpos (add_pos_of_nonneg_of_pos hK one_pos))
    hy
  have hy0 : 0 ≤ (r * v / u) ^ m := pow_nonneg (div_nonneg (mul_nonneg hr hv) hu.le) m
  have hle : u ^ m * v ≤ K * (r * v / u) ^ m * u ^ m := by
    calc u ^ m * v ≤ v ^ m * φ (c ^ (2 * m) * q) := hQ.apply_sq_mul_pow_mul_le hφ hq c m
      _ ≤ v ^ m * (K * r ^ m) :=
        mul_le_mul_of_nonneg_left (hQ.apply_pow_mul_le hφ hs hqs hc m) (pow_nonneg hv m)
      _ = K * (r * v / u) ^ m * u ^ m := by
        have hum : u ^ m ≠ 0 := pow_ne_zero m hu.ne'
        rw [div_pow, mul_pow]
        field_simp
  have hlt' : K * (r * v / u) ^ m < v := by
    calc K * (r * v / u) ^ m ≤ (K + 1) * (r * v / u) ^ m := by nlinarith
      _ < (K + 1) * (v / (K + 1)) := by gcongr
      _ = v := by field_simp
  have := mul_lt_mul_of_pos_right hlt' (pow_pos hu m)
  linarith

end IsQuadraticModule

/-- **Pure states are characters** (Schmüdgen, Proposition 12.33): a pure state of an Archimedean
quadratic module or preprime `Q`, an extreme point of the states of `Q`, is multiplicative. -/
theorem map_mul_of_mem_extremePoints_states (hQ : IsQuadraticModule Q ∨ IsPreprime Q)
    (hA : IsArchimedeanCone Q) {φ : A →ₗ[ℝ] ℝ} (hφ : φ ∈ (states Q).extremePoints ℝ) (a b : A) :
    φ (a * b) = φ a * φ b := by
  have hφQ : ∀ q ∈ Q, 0 ≤ φ q := (mem_states.1 hφ.1).2
  rcases hQ with hQ | hQ
  · -- Squares are multiplicative for `φ`, and `a = x * x - y * y` with `x, y = (a ± 1) / 2`.
    have hsq (x b : A) : φ (x * x * b) = φ (x * x) * φ b := by
      obtain ⟨r, hr⟩ := isArchimedeanCone_def.1 hA (x ^ 2)
      refine apply_mul_eq_of_mem_extremePoints_states hφ
        (fun q hq ↦ hφQ _ (hQ.mul_self_mul_mem x hq)) (r := r)
        (fun q hq ↦ ?_) b
      obtain ⟨s, hs⟩ := isArchimedeanCone_def.1 hA q
      simpa [sq] using hQ.apply_algebraMap_sub_sq_mul_nonneg hφQ hq hs hr
    rw [← half_add_one_mul_self_sub_half_sub_one_mul_self (K := ℝ) two_ne_zero a, sub_mul, map_sub,
      map_sub, hsq, hsq, sub_mul]
  · -- Elements of `Q` are multiplicative for `φ`, and `a = (c + a) - c` with `c + a, c ∈ Q`.
    have hmem (p b : A) (hp : p ∈ Q) : φ (p * b) = φ p * φ b := by
      obtain ⟨r, hr⟩ := isArchimedeanCone_def.1 hA p
      exact apply_mul_eq_of_mem_extremePoints_states hφ
        (fun q hq ↦ hφQ _ (hQ.mul_mem hp hq)) (r := r) (fun q hq ↦ hφQ _ (hQ.mul_mem hr hq)) b
    obtain ⟨c, hc⟩ := isArchimedeanCone_def.1 hA (-a)
    have hc' : algebraMap ℝ A (max c 0) - -a ∈ Q :=
      algebraMap_sub_mem_of_le (fun _ h ↦ hQ.algebraMap_mem h) (fun _ _ ↦ hQ.add_mem) hc
        (le_max_left _ _)
    have hc0 := hQ.algebraMap_mem (le_max_right c 0)
    have ha : a = (algebraMap ℝ A (max c 0) - -a) - algebraMap ℝ A (max c 0) := by ring
    rw [ha, sub_mul, map_sub, map_sub, hmem _ _ hc', hmem _ _ hc0, sub_mul]

/-- **Pure states are characters** (Schmüdgen, Proposition 12.33): every pure state of an
Archimedean quadratic module or preprime `Q` is a character of `A` nonnegative on `Q`. -/
theorem exists_mem_charactersOn_toLinearMap_eq_of_mem_extremePoints_states
    (hQ : IsQuadraticModule Q ∨ IsPreprime Q) (hA : IsArchimedeanCone Q) {φ : A →ₗ[ℝ] ℝ}
    (hφ : φ ∈ (states Q).extremePoints ℝ) : ∃ χ ∈ charactersOn Q, χ.toLinearMap = φ :=
  ⟨AlgHom.ofLinearMap φ (mem_states.1 hφ.1).1 (map_mul_of_mem_extremePoints_states hQ hA hφ),
    mem_charactersOn.2 fun q hq ↦ by simpa using (mem_states.1 hφ.1).2 q hq,
    AlgHom.toLinearMap_ofLinearMap _ _ _⟩

/-- **The representation theorem** of Stone, Kadison, Krivine and Jacobi (Schmüdgen,
Theorem 12.35): for an Archimedean quadratic module or preprime `Q`, an element that is positive
under every character of `A` nonnegative on `Q` lies in `Q`. -/
theorem mem_of_forall_charactersOn_pos (hQ : IsQuadraticModule Q ∨ IsPreprime Q)
    (hA : IsArchimedeanCone Q) {a : A} (h : ∀ χ ∈ charactersOn Q, 0 < χ a) : a ∈ Q := by
  have h1 : (1 : A) ∈ Q := hQ.elim (·.one_mem) (·.one_mem)
  have hadd : ∀ a ∈ Q, ∀ b ∈ Q, a + b ∈ Q := fun _ ha _ hb ↦
    hQ.elim (·.add_mem ha hb) (·.add_mem ha hb)
  have hsmul : ∀ c : ℝ, 0 ≤ c → ∀ a ∈ Q, c • a ∈ Q := fun _ hc _ ha ↦
    hQ.elim (·.smul_mem hc ha) (·.smul_mem hc ha)
  by_contra ha
  obtain ⟨φ, hφ, hφa⟩ := exists_mem_extremePoints_states_nonpos h1 hadd hsmul hA ha
  obtain ⟨χ, hχ, rfl⟩ := exists_mem_charactersOn_toLinearMap_eq_of_mem_extremePoints_states hQ hA hφ
  exact (h χ hχ).not_ge hφa

end TauCeti
