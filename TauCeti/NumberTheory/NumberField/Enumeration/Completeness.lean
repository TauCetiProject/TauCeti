/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import TauCeti.NumberTheory.NumberField.Enumeration.DefiningPolys
public import TauCeti.NumberTheory.NumberField.Enumeration.T2
import Mathlib.Algebra.Order.Star.Real
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.NumberTheory.NumberField.Norm
import TauCeti.Algebra.Polynomial.Irreducible
import TauCeti.Data.Matrix.DotProduct
import TauCeti.NumberTheory.NumberField.Enumeration.Hunter.Basic
import TauCeti.NumberTheory.NumberField.Index.Discriminant

/-!
# Completeness of the Hunter candidates in prime degree

For `n, D : ℕ` and `Γ : ℝ`, **Hunter's bound** is
`hunterBound n D Γ = ⌊n / 2⌋ ^ 2 / n + Γ (D / n) ^ (1 / (n - 1))`, the right-hand side of Hunter's
theorem `TauCeti.NumberField.hunter` for a trace in `[0, n / 2]` and `|discr K| ≤ D`. The
**Hunter candidates** `hunterCandidates n D Γ` are the irreducible monic integer polynomials of
degree `n` with `T₂ ≤ hunterBound n D Γ` whose discriminant is `f ^ 2 · D'` in absolute value for
some natural numbers `f` and `D' ≤ D`. They form a finite set.

The completeness theorem: if `K` is a number field whose only intermediate fields are `⊥` and `⊤`
(for instance of prime degree), `|discr K| ≤ D`, and `Γ` is admissible in rank `[K : ℚ] - 1` (the
hypothesis of `TauCeti.NumberField.hunter`), then some Hunter candidate is a defining polynomial
of `K`. Hunter's element `θ` is not rational, so it generates `K`; its minimal polynomial has
`T₂ = ∑_σ ‖σ θ‖ ^ 2`, and its discriminant is `index(θ) ^ 2 · discr K`.

The definitions and the finiteness hold for all `n`, `D` and `Γ`. The bound increases with `Γ`
for all `n` and `D`, and with `D` when `0 ≤ Γ`. The admissibility hypothesis cannot hold in
degree one (the empty matrix is positive definite and has no nonzero integer vector), so the
completeness theorems need no hypothesis `2 ≤ [K : ℚ]`.

## Main definitions

* `TauCeti.NumberField.hunterBound n D Γ`: Hunter's bound on `T₂`.
* `TauCeti.NumberField.hunterCandidates n D Γ`: the Hunter candidate polynomials.

## Main statements

* `TauCeti.NumberField.hunterCandidates_finite`: the Hunter candidates form a finite set.
* `TauCeti.NumberField.hunterCandidates_eq_empty_of_neg`: there are no Hunter candidates for
  `Γ < 0`.
* `TauCeti.NumberField.hunterCandidates_mono`, `TauCeti.NumberField.hunterCandidates_mono_discr`:
  the candidate sets increase with `Γ` and with `D`.
* `TauCeti.NumberField.t2_minpoly_le_hunterBound`: Hunter's bound on `∑_σ ‖σ θ‖ ^ 2` for a
  generator `θ` with `0 ≤ Tr θ ≤ [K : ℚ] / 2` bounds the `T₂` norm of its minimal polynomial.
* `TauCeti.NumberField.exists_mem_hunterCandidates_of_forall_eq_bot_or_eq_top`: completeness for
  a field without proper intermediate fields.
* `TauCeti.NumberField.exists_mem_hunterCandidates_of_prime`: completeness in prime degree.

## References

* J. Martinet, *Méthodes géométriques dans la recherche des petits discriminants*, Séminaire de
  Théorie des Nombres, Paris 1983–84, Progr. Math. 59, Birkhäuser 1985, 147–179; corrected author
  version, Corollary 2.9, p. 8.
-/

public section

open Polynomial Module Matrix NumberField

namespace TauCeti.NumberField

/-! ### Hunter's bound -/

/-- **Hunter's bound** `⌊n / 2⌋ ^ 2 / n + Γ (D / n) ^ (1 / (n - 1))` on the `T₂` norm of a Hunter
element in a number field of degree `n` and `|discr| ≤ D`. -/
noncomputable def hunterBound (n D : ℕ) (Γ : ℝ) : ℝ :=
  ((n / 2 : ℕ) : ℝ) ^ 2 / n + Γ * ((D : ℝ) / n) ^ (1 / ((n : ℝ) - 1))

/-- The unfolding lemma of `hunterBound`. -/
theorem hunterBound_def (n D : ℕ) (Γ : ℝ) :
    hunterBound n D Γ = ((n / 2 : ℕ) : ℝ) ^ 2 / n + Γ * ((D : ℝ) / n) ^ (1 / ((n : ℝ) - 1)) :=
  (rfl)

/-- In degree `0`, Hunter's bound is `0`: division by `0` and `0 ^ (-1)` are `0`. -/
@[simp]
theorem hunterBound_zero (D : ℕ) (Γ : ℝ) : hunterBound 0 D Γ = 0 := by
  simp [hunterBound_def]

/-- In degree `1`, Hunter's bound is `Γ`: the exponent `1 / (1 - 1)` is `0`. -/
@[simp]
theorem hunterBound_one (D : ℕ) (Γ : ℝ) : hunterBound 1 D Γ = Γ := by
  simp [hunterBound_def]

/-- Hunter's bound increases with `Γ`. -/
theorem hunterBound_mono (n D : ℕ) : Monotone (hunterBound n D) := fun Γ Γ' h ↦ by
  rw [hunterBound_def, hunterBound_def]
  gcongr

/-- For `0 ≤ Γ`, Hunter's bound increases with `D`. -/
theorem hunterBound_mono_discr (n : ℕ) {Γ : ℝ} (hΓ : 0 ≤ Γ) :
    Monotone fun D ↦ hunterBound n D Γ := fun D D' h ↦ by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [hunterBound_zero, le_refl]
  simp only [hunterBound_def]
  gcongr
  exact one_div_nonneg.mpr (sub_nonneg.mpr (mod_cast hn))

/-! ### Hunter candidates -/

/-- The **Hunter candidates**: the irreducible monic integer polynomials `P` of degree `n` with
`t2 P ≤ hunterBound n D Γ` and `|disc P| = f ^ 2 · D'` for some natural numbers `f` and
`D' ≤ D`. -/
def hunterCandidates (n D : ℕ) (Γ : ℝ) : Set ℤ[X] :=
  {P | P ∈ candidates n (hunterBound n D Γ) ∧ Irreducible P ∧
    ∃ f D' : ℕ, D' ≤ D ∧ |P.discr| = (f : ℤ) ^ 2 * D'}

/-- Membership in the Hunter candidates. -/
@[simp]
theorem mem_hunterCandidates {n D : ℕ} {Γ : ℝ} {P : ℤ[X]} :
    P ∈ hunterCandidates n D Γ ↔ P ∈ candidates n (hunterBound n D Γ) ∧ Irreducible P ∧
      ∃ f D' : ℕ, D' ≤ D ∧ |P.discr| = (f : ℤ) ^ 2 * D' :=
  Iff.rfl

/-- The Hunter candidates are candidates of degree `n` and `T₂ ≤ hunterBound n D Γ`. -/
theorem hunterCandidates_subset_candidates (n D : ℕ) (Γ : ℝ) :
    hunterCandidates n D Γ ⊆ candidates n (hunterBound n D Γ) :=
  fun _ hP ↦ (mem_hunterCandidates.mp hP).1

/-- **Finiteness of the Hunter candidates**, as a subset of the finite set of candidates. -/
theorem hunterCandidates_finite (n D : ℕ) (Γ : ℝ) : (hunterCandidates n D Γ).Finite :=
  (candidates_finite n _).subset (hunterCandidates_subset_candidates n D Γ)

/-- The Hunter candidate sets increase with `Γ`. -/
theorem hunterCandidates_mono (n D : ℕ) : Monotone (hunterCandidates n D) :=
  fun _ _ h _ hP ↦ mem_hunterCandidates.mpr
    ⟨candidates_mono n (hunterBound_mono n D h) (mem_hunterCandidates.mp hP).1,
      (mem_hunterCandidates.mp hP).2⟩

/-- There are no Hunter candidates for `Γ < 0`, in any degree `n` and for any `D`. -/
theorem hunterCandidates_eq_empty_of_neg (n D : ℕ) {Γ : ℝ} (hΓ : Γ < 0) :
    hunterCandidates n D Γ = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun P hP ↦ ?_
  obtain ⟨hc, hirr, -⟩ := mem_hunterCandidates.mp hP
  obtain ⟨hmon, hdeg, ht2⟩ := mem_candidates.mp hc
  obtain rfl | rfl | hn : n = 0 ∨ n = 1 ∨ 2 ≤ n := by omega
  -- In degree `0` the only monic polynomial is `1`, which is not irreducible.
  · exact hirr.not_isUnit (by rw [eq_one_of_monic_natDegree_zero hmon hdeg]; exact isUnit_one)
  -- In degree `1` the bound is `Γ < 0 ≤ T₂`.
  · rw [hunterBound_one] at ht2
    linarith [t2_nonneg P]
  -- In degree `n ≥ 2` the constant coefficient is nonzero, so `n ≤ T₂`, while the bound is at
  -- most `⌊n / 2⌋ ^ 2 / n < n`.
  have h0 : P.coeff 0 ≠ 0 := hirr.coeff_zero_ne_zero (by omega)
  have hle := natDegree_le_t2 (P := P)
    (by rw [hmon.leadingCoeff, abs_one]; exact Int.one_le_abs h0)
  have hpos : (0 : ℝ) < n := by positivity
  have hhalf : ((n / 2 : ℕ) : ℝ) < n := mod_cast Nat.div_lt_self (by omega) one_lt_two
  have hterm : Γ * ((D : ℝ) / n) ^ (1 / ((n : ℝ) - 1)) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hΓ.le (by positivity)
  have hfirst : ((n / 2 : ℕ) : ℝ) ^ 2 / n < n := by
    rw [div_lt_iff₀ hpos, ← sq]
    gcongr
  rw [hunterBound_def] at ht2
  rw [hdeg] at hle
  linarith

/-- The Hunter candidate sets increase with `D`. -/
theorem hunterCandidates_mono_discr (n : ℕ) (Γ : ℝ) :
    Monotone fun D ↦ hunterCandidates n D Γ := fun D _ h P hP ↦ by
  rcases lt_or_ge Γ 0 with hΓ | hΓ
  · simp [hunterCandidates_eq_empty_of_neg n D hΓ] at hP
  obtain ⟨hc, hirr, f, D', hD', hdisc⟩ := mem_hunterCandidates.mp hP
  exact mem_hunterCandidates.mpr
    ⟨candidates_mono n (hunterBound_mono_discr n hΓ h) hc, hirr, f, D', hD'.trans h, hdisc⟩

/-! ### Completeness -/

variable {K : Type*} [Field K] [NumberField K]

/-- For `|discr K| ≤ D`, the minimal polynomial of an integral primitive element `θ` of `K` is a
Hunter candidate exactly when its `T₂` norm is at most Hunter's bound. -/
theorem minpoly_mem_hunterCandidates_iff (θ : IntegralPrimitiveElement K) {D : ℕ}
    (hD : (discr K).natAbs ≤ D) {Γ : ℝ} :
    minpoly ℤ θ.val ∈ hunterCandidates (finrank ℚ K) D Γ ↔
      t2 (minpoly ℤ θ.val) ≤ hunterBound (finrank ℚ K) D Γ := by
  have hP := minpoly_mem_definingPolys θ
  refine ⟨fun h ↦ (mem_candidates.mp (mem_hunterCandidates.mp h).1).2.2, fun h ↦ ?_⟩
  refine mem_hunterCandidates.mpr ⟨mem_candidates.mpr ⟨monic_of_mem_definingPolys hP,
    natDegree_of_mem_definingPolys hP, h⟩, irreducible_of_mem_definingPolys hP, θ.index,
    (discr K).natAbs, hD, ?_⟩
  rw [θ.discr_minpoly_eq_index_sq_mul_discr, abs_mul, abs_pow, Int.natCast_natAbs, Nat.abs_cast]

/-- Let `θ` be an integral primitive element of `K` with `0 ≤ Tr θ ≤ [K : ℚ] / 2` that satisfies
Hunter's bound on `∑_σ ‖σ θ‖ ^ 2`. Then `T₂ (minpoly ℤ θ) ≤ hunterBound [K : ℚ] |discr K| Γ`. -/
theorem t2_minpoly_le_hunterBound (θ : IntegralPrimitiveElement K) {Γ : ℝ}
    (h0 : 0 ≤ Algebra.trace ℚ K (θ.val : K))
    (h2 : Algebra.trace ℚ K (θ.val : K) ≤ (finrank ℚ K : ℚ) / 2)
    (hsum : ∑ σ : K →+* ℂ, ‖σ θ.val‖ ^ 2 ≤ (Algebra.trace ℚ K (θ.val : K) : ℝ) ^ 2 /
      finrank ℚ K + Γ * (|(discr K : ℝ)| / finrank ℚ K) ^ (1 / ((finrank ℚ K : ℝ) - 1))) :
    t2 (minpoly ℤ θ.val) ≤ hunterBound (finrank ℚ K) (discr K).natAbs Γ := by
  have hn : (0 : ℝ) < finrank ℚ K := mod_cast finrank_pos
  -- The trace is an integer `t` with `0 ≤ t ≤ ⌊[K : ℚ] / 2⌋`.
  rw [← Algebra.coe_trace_int] at h0 h2 hsum
  set t := Algebra.trace ℤ (𝓞 K) θ.val
  have ht0 : 0 ≤ t := mod_cast h0
  have ht2 : t ≤ ((finrank ℚ K / 2 : ℕ) : ℤ) := by
    rw [le_div_iff₀ two_pos] at h2
    have : t * 2 ≤ finrank ℚ K := mod_cast h2
    omega
  have ht2' : (t : ℝ) ≤ ((finrank ℚ K / 2 : ℕ) : ℝ) := by
    simpa only [Int.cast_natCast] using Int.cast_le (R := ℝ).mpr ht2
  rw [NumberField.RingOfIntegers.sum_norm_sq_embeddings_eq_finrank_div_mul_t2,
    θ.natDegree_minpoly, div_self hn.ne', one_mul, Rat.cast_intCast] at hsum
  refine hsum.trans ?_
  rw [hunterBound_def, Nat.cast_natAbs, Int.cast_abs]
  gcongr

variable (K) in
/-- **Completeness of the Hunter candidates for primitive fields.** If the only intermediate fields
of `K` are `⊥` and `⊤`, `|discr K| ≤ D`, and `Γ` is admissible in rank `[K : ℚ] - 1`, then some
Hunter candidate in `hunterCandidates [K : ℚ] D Γ` is a defining polynomial of `K`. -/
theorem exists_mem_hunterCandidates_of_forall_eq_bot_or_eq_top
    (hprim : ∀ F : IntermediateField ℚ K, F = ⊥ ∨ F = ⊤) {D : ℕ} (hD : |discr K| ≤ D) {Γ : ℝ}
    (hΓ : ∀ A : Matrix (Fin (finrank ℚ K - 1)) (Fin (finrank ℚ K - 1)) ℝ,
      A.PosDef → ∃ x : Fin (finrank ℚ K - 1) → ℤ, x ≠ 0 ∧
        (fun i ↦ (x i : ℝ)) ⬝ᵥ A *ᵥ (fun i ↦ (x i : ℝ)) ≤
          Γ * A.det ^ (1 / ((finrank ℚ K : ℝ) - 1))) :
    ∃ P ∈ hunterCandidates (finrank ℚ K) D Γ, P ∈ definingPolys K := by
  -- Admissibility at the identity matrix gives `0 ≤ x ⬝ᵥ x ≤ Γ`.
  have hΓ₀ : 0 ≤ Γ := by
    obtain ⟨x, -, hx⟩ := hΓ 1 PosDef.one
    rw [one_mulVec, det_one, Real.one_rpow, mul_one] at hx
    exact (dotProduct_self_nonneg _).trans hx
  obtain ⟨θ, hθ, h0, h2, hsum⟩ := hunter K hΓ
  -- `θ` is not rational, so it generates `K`.
  have hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤ := by
    refine (IntermediateField.adjoin_eq_top_iff_of_isAlgebraic
      fun x _ ↦ IsAlgebraic.of_finite ℚ x).mp ((hprim _).resolve_left fun h ↦ hθ ?_)
    exact IntermediateField.mem_bot.mp (IntermediateField.adjoin_simple_eq_bot_iff.mp h)
  let θ' : IntegralPrimitiveElement K := ⟨θ, hgen⟩
  have hD' : (discr K).natAbs ≤ D := Int.ofNat_le.mp (by rwa [Int.natCast_natAbs])
  exact ⟨_, (minpoly_mem_hunterCandidates_iff θ' hD').mpr ((t2_minpoly_le_hunterBound θ' h0 h2
    hsum).trans (hunterBound_mono_discr _ hΓ₀ hD')), minpoly_mem_definingPolys θ'⟩

variable (K) in
/-- **Completeness of the Hunter candidates in prime degree.** If `[K : ℚ]` is prime,
`|discr K| ≤ D`, and `Γ` is admissible in rank `[K : ℚ] - 1`, then some Hunter candidate in
`hunterCandidates [K : ℚ] D Γ` is a defining polynomial of `K`. -/
theorem exists_mem_hunterCandidates_of_prime (hp : (finrank ℚ K).Prime) {D : ℕ}
    (hD : |discr K| ≤ D) {Γ : ℝ}
    (hΓ : ∀ A : Matrix (Fin (finrank ℚ K - 1)) (Fin (finrank ℚ K - 1)) ℝ,
      A.PosDef → ∃ x : Fin (finrank ℚ K - 1) → ℤ, x ≠ 0 ∧
        (fun i ↦ (x i : ℝ)) ⬝ᵥ A *ᵥ (fun i ↦ (x i : ℝ)) ≤
          Γ * A.det ^ (1 / ((finrank ℚ K : ℝ) - 1))) :
    ∃ P ∈ hunterCandidates (finrank ℚ K) D Γ, P ∈ definingPolys K :=
  have := IntermediateField.isSimpleOrder_of_finrank_prime ℚ K hp
  exists_mem_hunterCandidates_of_forall_eq_bot_or_eq_top K eq_bot_or_eq_top hD hΓ

end TauCeti.NumberField
