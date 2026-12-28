/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Nat.Prime.Basic
public import TauCeti.NumberTheory.ArithmeticStatistics.ArithmeticFamily.LocalInvariants
public import TauCeti.NumberTheory.ArithmeticStatistics.LocalConditions
import TauCeti.NumberTheory.Padics.PadicInt.CoprimeApprox

/-!
# Elliptic families defined by congruence conditions, and largeness

A curve `E : y² = x³ + Ax + B` of the family of elliptic curves over `ℚ` is localised at a prime
`p` through its invariant pair `(I, J) = (-3A, -27B)`, viewed in `ℤ_p²`. A family defined by
congruence conditions prescribes a subset `Σ_p ⊆ ℤ_p²` at every prime and a sign of the
discriminant at the infinite place. A set `F` of curves is *large* when, at all but finitely many
primes `p`, its local invariant set `Inv_p(F)` (`TauCeti.EllipticFamily.invLocal`, the closure of
the invariants of `F` in `ℤ_p²` minus the singular locus) contains every pair `(I, J)` with
`p² ∤ 4I³ - J²`. For `p ≠ 3` this is the condition `p² ∤ Δ(I, J)` on the quartic discriminant
`Δ(I, J) = (4I³ - J²)/27`. Largeness is what lets Bhargava and Shankar impose infinitely many local
conditions on the curves and still compute averages of `2`-Selmer groups with the uniformity
estimate for the discriminant: the excluded local sets are confined to `{p² ∣ Δ}`.

The main theorem is that the whole family is large. More precisely, the curves whose
coefficients `A` and `B` are coprime already form a large family: for `p ≠ 3` the closure of their
invariants in `ℤ_p²` contains the whole locus `p² ∤ 4I³ - J²`. The approximating pairs come from
`PadicInt.exists_coprime_dvd_sub`, which uses only the Chinese remainder theorem and no sieve
estimate. By monotonicity the curves with `ℓ ∤ gcd(A, B)` at every prime `ℓ ≥ 5`, which for these
minimal pairs are the curves with semistable reduction away from `2` and `3`, form a large family
too. In contrast, the curves with `B = 0` (and `j = 1728`) do not: their invariants miss `(0, 1)`
at every prime.

## Main definitions

* `TauCeti.EllipticFamily.IsLarge F`: at all but finitely many `p`, `Inv_p(F)` contains every pair
  with `p² ∤ 4I³ - J²`.
* `TauCeti.EllipticFamily.SignCondition`: one of the three conditions `Δ > 0`, `Δ < 0`, `Δ ≠ 0` at
  the infinite place.
* `TauCeti.EllipticFamily.congruenceFamily V s`: the family `F_Σ` of curves whose invariants lie in
  the local set `V p` at every prime `p` and satisfy the sign condition `s`.

## Main results

* `TauCeti.EllipticFamily.IsLarge.mono`: largeness passes to larger sets of curves.
* `TauCeti.EllipticFamily.isLarge_family_iff`: for a family cut out by local conditions on the
  invariants, largeness is `TauCeti.LocalConditions.IsLargeRel` for the bad loci
  `p² ∣ 4I³ - J²`.
* `TauCeti.EllipticFamily.congruenceFamily_eq_inter_family` and
  `TauCeti.EllipticFamily.congruenceFamily_nonzero_eq_family`: `F_Σ` is the sign condition
  intersected with the family of `TauCeti.LocalConditions` given by the local sets `V p`.
* `TauCeti.EllipticFamily.congruenceFamily_univ_nonzero` and
  `TauCeti.EllipticFamily.congruenceFamily_nonsingular_nonzero`: with no local condition beyond
  nonsingularity and no sign condition, `F_Σ` is the whole family.
* `TauCeti.EllipticFamily.mem_image_invariants_congruenceFamily_iff`: when every `V p` is closed
  in the nonsingular locus, the invariant pairs of `F_Σ` are the integral pairs satisfying the sign
  condition and lying in `Inv_p(F_Σ)` at every prime.
* `TauCeti.EllipticFamily.subset_closure_setOf_isCoprime`: for `p ≠ 3`, every pair
  `(I, J) ∈ ℤ_p²` with `p² ∤ 4I³ - J²` is a `p`-adic limit of invariants of curves with
  `gcd(A, B) = 1`.
* `TauCeti.EllipticFamily.isLarge_univ`: all elliptic curves over `ℚ` form a large family.
* `TauCeti.EllipticFamily.isLarge_semistableAwayFromSix`: so do the curves with `ℓ ∤ gcd(A, B)`
  for every prime `ℓ ≥ 5`.
* `TauCeti.EllipticFamily.not_isLarge_setOf_a₆_eq_zero`: the curves with `B = 0` do not.

## References

* M. Bhargava, A. Shankar, *Binary quartic forms having bounded invariants, and the
  boundedness of the average rank of elliptic curves*, Ann. of Math. 181 (2015), §3, the opening
  and the remarks after Theorem 3.1.
-/

public section

open Filter Set WeierstrassCurve

namespace TauCeti

namespace EllipticFamily

/-! ### Largeness -/

/-- **Largeness of a set of curves.** For all but finitely many primes `p`, every pair
`(I, J) ∈ ℤ_p²` with `p² ∤ 4I³ - J²` lies in `Inv_p(F)`. For `p ≠ 3` the condition is
`p² ∤ Δ(I, J)` on the quartic discriminant `Δ(I, J) = (4I³ - J²)/27`. Only the closure of the
actual invariants of `F` matters, not any local conditions used to define `F`. -/
def IsLarge (F : Set Carrier) : Prop :=
  ∀ᶠ p in cofinite, ∀ [Fact p.Prime] (q : ℤ_[p] × ℤ_[p]),
    ¬ (p : ℤ_[p]) ^ 2 ∣ 4 * q.1 ^ 3 - q.2 ^ 2 → q ∈ invLocal F p

theorem isLarge_iff {F : Set Carrier} :
    IsLarge F ↔ ∀ᶠ p in cofinite, ∀ [Fact p.Prime] (q : ℤ_[p] × ℤ_[p]),
      ¬ (p : ℤ_[p]) ^ 2 ∣ 4 * q.1 ^ 3 - q.2 ^ 2 → q ∈ invLocal F p :=
  (Iff.rfl)

/-- Largeness in terms of closures: since the good locus `p² ∤ 4I³ - J²` avoids the singular
pairs, at almost all `p` it must lie in the closure of the invariants of `F`. -/
theorem isLarge_iff_closure {F : Set Carrier} :
    IsLarge F ↔ ∀ᶠ p in cofinite, ∀ [Fact p.Prime] (q : ℤ_[p] × ℤ_[p]),
      ¬ (p : ℤ_[p]) ^ 2 ∣ 4 * q.1 ^ 3 - q.2 ^ 2 →
        q ∈ closure ((fun E : Carrier ↦ ((E.invI : ℤ_[p]), (E.invJ : ℤ_[p]))) '' F) := by
  refine Filter.eventually_congr (Eventually.of_forall fun p ↦ ?_)
  refine ⟨fun h _ q hq ↦ (mem_invLocal.1 (h q hq)).1, fun h _ q hq ↦
    mem_invLocal.2 ⟨h q hq, fun h0 ↦ hq (by simp [h0])⟩⟩

/-- Largeness passes to larger sets of curves. -/
theorem IsLarge.mono {F G : Set Carrier} (hF : IsLarge F) (h : F ⊆ G) : IsLarge G :=
  Filter.Eventually.mono hF fun _ hp _ q hq ↦ invLocal_mono h (hp q hq)

/-- **Largeness as largeness relative to local conditions.** For a family cut out by local
conditions on the invariant pairs `(I(E), J(E)) ∈ ℤ_p²`, largeness is largeness relative to the
bad loci `p² ∣ 4I³ - J²` in the sense of `TauCeti.LocalConditions.IsLargeRel`. -/
theorem isLarge_family_iff
    (σ : LocalConditions fun (p : Nat.Primes) (E : Carrier) ↦
      ((E.invI : ℤ_[p]), (E.invJ : ℤ_[p]))) :
    IsLarge σ.family ↔ σ.IsLargeRel fun p ↦ {q | (p : ℤ_[p]) ^ 2 ∣ 4 * q.1 ^ 3 - q.2 ^ 2} := by
  rw [isLarge_iff_closure, LocalConditions.isLargeRel_iff]
  constructor
  · intro h
    filter_upwards [Nat.Primes.coe_nat_injective.tendsto_cofinite.eventually h] with p hp q hq
    exact hp q hq
  · -- A natural number outside the image of the finitely many bad primes is either a good prime
    -- or not prime, and then the condition is vacuous.
    intro h
    rw [Filter.eventually_cofinite] at h ⊢
    refine (h.image (↑)).subset fun n hn ↦ ?_
    by_cases hp : n.Prime
    · exact ⟨⟨n, hp⟩, fun h' ↦ hn fun _ hq ↦ h' hq, rfl⟩
    · exact absurd (fun (hf : Fact n.Prime) ↦ absurd hf.out hp) hn

/-! ### Families defined by congruence conditions -/

/-- **A sign condition at the infinite place**: the discriminant is positive, negative, or
merely nonzero. -/
inductive SignCondition
  /-- The condition `Δ > 0`. -/
  | pos
  /-- The condition `Δ < 0`. -/
  | neg
  /-- No condition beyond `Δ ≠ 0`. -/
  | nonzero
  deriving DecidableEq

namespace SignCondition

variable {R : Type*}

/-- The value `d` satisfies the sign condition. -/
def Holds [Zero R] [LT R] : SignCondition → R → Prop
  | pos, d => 0 < d
  | neg, d => d < 0
  | nonzero, d => d ≠ 0

@[simp]
theorem holds_pos [Zero R] [LT R] {d : R} : pos.Holds d ↔ 0 < d :=
  (Iff.rfl)

@[simp]
theorem holds_neg [Zero R] [LT R] {d : R} : neg.Holds d ↔ d < 0 :=
  (Iff.rfl)

@[simp]
theorem holds_nonzero [Zero R] [LT R] {d : R} : nonzero.Holds d ↔ d ≠ 0 :=
  (Iff.rfl)

/-- Each sign condition excludes the value zero. -/
theorem Holds.ne_zero [Zero R] [Preorder R] {s : SignCondition} {d : R} (h : s.Holds d) :
    d ≠ 0 := by
  cases s
  · exact (holds_pos.1 h).ne'
  · exact (holds_neg.1 h).ne
  · exact holds_nonzero.1 h

/-- A sign condition holds for an integer exactly when it holds for its image in an ordered
ring. -/
@[simp, norm_cast]
theorem holds_intCast [Ring R] [PartialOrder R] [IsStrictOrderedRing R] {s : SignCondition}
    {d : ℤ} : s.Holds (d : R) ↔ s.Holds d := by
  cases s <;> simp

end SignCondition

/-- **The family `F_Σ` defined by congruence conditions**: the curves whose invariant pair lies in
the local set `V p ⊆ ℤ_p²` at every prime `p` and whose discriminant satisfies the sign condition
`s`. The sign is read off `4I³ - J² = 27 Δ(I, J)`, which has the sign of the quartic discriminant
`Δ(I, J)`. The local sets are arbitrary here; the theorems that compare `F_Σ` with its local
invariant sets ask each `V p` to be closed in the nonsingular locus. -/
def congruenceFamily (V : (p : ℕ) → [Fact p.Prime] → Set (ℤ_[p] × ℤ_[p]))
    (s : SignCondition) : Set Carrier :=
  {E | s.Holds (4 * E.invI ^ 3 - E.invJ ^ 2) ∧
    ∀ (p : ℕ) [Fact p.Prime], ((E.invI : ℤ_[p]), (E.invJ : ℤ_[p])) ∈ V p}

@[simp]
theorem mem_congruenceFamily {V : (p : ℕ) → [Fact p.Prime] → Set (ℤ_[p] × ℤ_[p])}
    {s : SignCondition} {E : Carrier} :
    E ∈ congruenceFamily V s ↔ s.Holds (4 * E.invI ^ 3 - E.invJ ^ 2) ∧
      ∀ (p : ℕ) [Fact p.Prime], ((E.invI : ℤ_[p]), (E.invJ : ℤ_[p])) ∈ V p :=
  (Iff.rfl)

/-- Enlarging every local set enlarges `F_Σ`. -/
theorem congruenceFamily_mono {V W : (p : ℕ) → [Fact p.Prime] → Set (ℤ_[p] × ℤ_[p])}
    (h : ∀ (p : ℕ) [Fact p.Prime], V p ⊆ W p) (s : SignCondition) :
    congruenceFamily V s ⊆ congruenceFamily W s :=
  fun _ hE ↦ ⟨hE.1, fun p _ ↦ h p (hE.2 p)⟩

/-- Without a sign condition, `F_Σ` is cut out by the local conditions alone: every curve has
`4I³ - J² = -27(4A³ + 27B²) ≠ 0`. -/
@[simp]
theorem congruenceFamily_nonzero (V : (p : ℕ) → [Fact p.Prime] → Set (ℤ_[p] × ℤ_[p])) :
    congruenceFamily V .nonzero =
      {E | ∀ (p : ℕ) [Fact p.Prime], ((E.invI : ℤ_[p]), (E.invJ : ℤ_[p])) ∈ V p} := by
  ext E
  refine ⟨fun hE ↦ hE.2, fun hE ↦ ⟨?_, hE⟩⟩
  rw [SignCondition.holds_nonzero, E.four_mul_invI_pow_three_sub_invJ_sq]
  exact mul_ne_zero (by norm_num) E.four_mul_a₄_pow_three_add_ne_zero

/-- **`F_Σ` as a family cut out by local conditions.** `F_Σ` is the curves satisfying the sign
condition inside the family of `TauCeti.LocalConditions` given by the local sets `V p` on the
invariant pairs, indexed by `Nat.Primes`. -/
theorem congruenceFamily_eq_inter_family (V : (p : ℕ) → [Fact p.Prime] → Set (ℤ_[p] × ℤ_[p]))
    (s : SignCondition) :
    congruenceFamily V s = {E | s.Holds (4 * E.invI ^ 3 - E.invJ ^ 2)} ∩
      (⟨fun p ↦ V p⟩ : LocalConditions fun (p : Nat.Primes) (E : Carrier) ↦
        ((E.invI : ℤ_[p]), (E.invJ : ℤ_[p]))).family := by
  ext E
  rw [mem_inter_iff, LocalConditions.mem_family]
  exact and_congr Iff.rfl ⟨fun h p ↦ h p, fun h p _ ↦ h ⟨p, Fact.out⟩⟩

/-- Without a sign condition, `F_Σ` is the family of `TauCeti.LocalConditions` given by the local
sets `V p`, so `isLarge_family_iff` and the `TauCeti.LocalConditions` API apply to it. -/
theorem congruenceFamily_nonzero_eq_family
    (V : (p : ℕ) → [Fact p.Prime] → Set (ℤ_[p] × ℤ_[p])) :
    congruenceFamily V .nonzero =
      (⟨fun p ↦ V p⟩ : LocalConditions fun (p : Nat.Primes) (E : Carrier) ↦
        ((E.invI : ℤ_[p]), (E.invJ : ℤ_[p]))).family := by
  rw [congruenceFamily_nonzero]
  ext E
  rw [LocalConditions.mem_family]
  exact ⟨fun h p ↦ h p, fun h p _ ↦ h ⟨p, Fact.out⟩⟩

/-- With no local conditions and no sign condition, `F_Σ` is the whole family. -/
theorem congruenceFamily_univ_nonzero :
    congruenceFamily (fun _ _ ↦ univ) .nonzero = univ := by
  simp

/-- Requiring only nonsingularity `4I³ - J² ≠ 0` at every prime, with no sign condition, `F_Σ` is
again the whole family: the invariants of every curve are nonsingular in every `ℤ_p²`. -/
theorem congruenceFamily_nonsingular_nonzero :
    congruenceFamily (fun p _ ↦ {q : ℤ_[p] × ℤ_[p] | 4 * q.1 ^ 3 - q.2 ^ 2 ≠ 0}) .nonzero =
      univ := by
  rw [congruenceFamily_nonzero, eq_univ_iff_forall]
  exact fun E p _ ↦ (mem_invLocal.1 (invariants_mem_invLocal (F := univ) (mem_univ E))).2

/-- **The invariant pairs of `F_Σ` are cut out by its local invariant sets.** When every local set
`V p` is closed in the nonsingular locus, an integral pair `(I, J)` is the invariant pair of a
member of `F_Σ` exactly when it satisfies the sign condition and lies in `Inv_p(F_Σ)` at every
prime `p`. -/
theorem mem_image_invariants_congruenceFamily_iff
    {V : (p : ℕ) → [Fact p.Prime] → Set (ℤ_[p] × ℤ_[p])} {s : SignCondition}
    (hc : ∀ (p : ℕ) [Fact p.Prime], ∀ q ∈ closure (V p), 4 * q.1 ^ 3 - q.2 ^ 2 ≠ 0 → q ∈ V p)
    (I J : ℤ) :
    (I, J) ∈ Carrier.invariants '' congruenceFamily V s ↔ s.Holds (4 * I ^ 3 - J ^ 2) ∧
      ∀ (p : ℕ) [Fact p.Prime], ((I : ℤ_[p]), (J : ℤ_[p])) ∈ invLocal (congruenceFamily V s) p := by
  have hF (E : Carrier) : E ∈ congruenceFamily V s ↔
      ((E.invI : ℝ), (E.invJ : ℝ)) ∈ {q : ℝ × ℝ | s.Holds (4 * q.1 ^ 3 - q.2 ^ 2)} ∧
        ∀ (p : ℕ) [Fact p.Prime], ((E.invI : ℤ_[p]), (E.invJ : ℤ_[p])) ∈ V p := by
    simp only [mem_congruenceFamily, mem_ofPred_eq]
    norm_cast
  rw [mem_image_invariants_iff_local hF hc, mem_ofPred_eq]
  dsimp only
  norm_cast

/-! ### All elliptic curves form a large family -/

/-- The curve `y² = x³ + Ax + B` for coprime natural numbers `A`, `B`, a member of the family:
coprime pairs are minimal pairs, and `4A³ + 27B² > 0`. -/
private def ofCoprime (A B : ℕ) (hAB : A.Coprime B) : Carrier :=
  Carrier.ofNeZero (shortCurve (A : ℤ) (B : ℤ))
    (IsMinimalPairNF.of_isCoprime <| by
      rw [shortCurve_a₄, shortCurve_a₆]
      exact Nat.isCoprime_iff_coprime.2 hAB)
    (by
      simp only [shortCurve_a₄, shortCurve_a₆]
      rcases Nat.eq_zero_or_pos A with rfl | hA
      · simp [(Nat.coprime_zero_left B).1 hAB]
      · positivity)

private theorem ofCoprime_a₄ (A B : ℕ) (hAB : A.Coprime B) :
    (ofCoprime A B hAB).model.a₄ = A := by
  rw [ofCoprime, Carrier.model_ofNeZero, shortCurve_a₄]

private theorem ofCoprime_a₆ (A B : ℕ) (hAB : A.Coprime B) :
    (ofCoprime A B hAB).model.a₆ = B := by
  rw [ofCoprime, Carrier.model_ofNeZero, shortCurve_a₆]

/-- **Invariants of coprime pairs are dense in the good locus.** For `p ≠ 3`, every
`(I, J) ∈ ℤ_p²` with `p² ∤ 4I³ - J²` is a `p`-adic limit of invariant pairs `(-3A, -27B)` of curves
of the family with `gcd(A, B) = 1`. The hypothesis `p ≠ 3` is needed: the invariants of every
curve lie in `3ℤ × 27ℤ`. -/
theorem subset_closure_setOf_isCoprime {p : ℕ} [Fact p.Prime] (hp : p ≠ 3) :
    {q : ℤ_[p] × ℤ_[p] | ¬ (p : ℤ_[p]) ^ 2 ∣ 4 * q.1 ^ 3 - q.2 ^ 2} ⊆
      closure ((fun E : Carrier ↦ ((E.invI : ℤ_[p]), (E.invJ : ℤ_[p]))) ''
        {E | IsCoprime E.model.a₄ E.model.a₆}) := by
  -- Since `3` is a unit in `ℤ_p`, write `(I, J) = (-3A₀, -27B₀)`; then
  -- `4I³ - J² = -27(4A₀³ + 27B₀²)`, so `p` does not divide both `A₀` and `B₀`, and
  -- `PadicInt.exists_coprime_dvd_sub` applies to `(A₀, B₀)`.
  rintro ⟨I, J⟩ hq
  have h3 : IsUnit (3 : ℤ_[p]) := by
    have := PadicInt.isUnit_natCast_iff (p := p) (n := 3)
    push_cast at this
    exact this.2 fun h ↦ hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_three).1 h)
  obtain ⟨A₀, hA₀⟩ := h3.dvd (a := -I)
  obtain ⟨B₀, hB₀⟩ := (h3.pow 3).dvd (a := -J)
  have hI : I = -3 * A₀ := by linear_combination -hA₀
  have hJ : J = -27 * B₀ := by linear_combination -hB₀
  have hnd : ¬ ((p : ℤ_[p]) ∣ A₀ ∧ (p : ℤ_[p]) ∣ B₀) := fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ↦
    hq ⟨-27 * (4 * p * a ^ 3 + 27 * b ^ 2), by simp only [hI, hJ, ha, hb]; ring⟩
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨k, hk⟩ := PadicInt.exists_pow_neg_lt p hε
  obtain ⟨A, B, hAB, hdA, hdB⟩ := PadicInt.exists_coprime_dvd_sub hnd k
  refine ⟨_, mem_image_of_mem _ (show ofCoprime A B hAB ∈ {E | IsCoprime E.model.a₄ E.model.a₆}
    from by simpa [ofCoprime_a₄, ofCoprime_a₆] using Nat.isCoprime_iff_coprime.2 hAB), ?_⟩
  refine lt_of_le_of_lt ?_ hk
  rw [Prod.dist_eq, max_le_iff]
  refine ⟨?_, ?_⟩ <;>
    rw [dist_eq_norm, PadicInt.norm_le_pow_iff_mem_span_pow, Ideal.mem_span_singleton] <;>
    simp only [Carrier.invI_def, Carrier.invJ_def, ofCoprime_a₄, ofCoprime_a₆]
  · rw [hI]
    push_cast
    exact (hdA.mul_left 3).trans (dvd_of_eq (by ring))
  · rw [hJ]
    push_cast
    exact (hdB.mul_left 27).trans (dvd_of_eq (by ring))

/-- **The curves with `gcd(A, B) = 1` form a large family.** -/
theorem isLarge_setOf_isCoprime : IsLarge {E : Carrier | IsCoprime E.model.a₄ E.model.a₆} :=
  isLarge_iff_closure.2 <| (eventually_cofinite_ne 3).mono
    fun _ hp _ _ hq ↦ subset_closure_setOf_isCoprime hp hq

/-- **All elliptic curves over `ℚ` form a large family.** At all but finitely many primes `p`,
every pair `(I, J) ∈ ℤ_p²` with `p² ∤ 4I³ - J²` is a `p`-adic limit of invariant pairs of curves;
the version for each single prime `p ≠ 3` is `subset_closure_setOf_isCoprime`. -/
theorem isLarge_univ : IsLarge (univ : Set Carrier) :=
  isLarge_setOf_isCoprime.mono (subset_univ _)

/-- **The curves with `ℓ ∤ gcd(A, B)` for every prime `ℓ ≥ 5` form a large family.** For a
minimal pair and `ℓ ≥ 5` this is semistability at `ℓ`, so conditions at `2` and `3` aside, the
semistable curves form a large family even though they exclude the additive locus, a set of
positive measure, at every prime `ℓ ≥ 5`. -/
theorem isLarge_semistableAwayFromSix :
    IsLarge {E : Carrier | ∀ ℓ : ℕ, ℓ.Prime → 5 ≤ ℓ →
      ¬ ((ℓ : ℤ) ∣ E.model.a₄ ∧ (ℓ : ℤ) ∣ E.model.a₆)} :=
  isLarge_setOf_isCoprime.mono fun _ hE _ hℓ _ h ↦
    (Nat.prime_iff_prime_int.1 hℓ).not_isUnit (IsCoprime.isUnit_of_dvd' hE h.1 h.2)

/-- **The curves with `B = 0` do not form a large family.** At every prime `p`, the closure of
their invariants misses the pair `(0, 1)`, at which `4I³ - J² = -1` is a unit. -/
theorem not_isLarge_setOf_a₆_eq_zero : ¬ IsLarge {E : Carrier | E.model.a₆ = 0} := by
  -- The invariants of these curves lie on the closed line `J = 0` of `ℤ_p²`.
  intro h
  rw [isLarge_iff_closure, Nat.cofinite_eq_atTop, eventually_atTop] at h
  obtain ⟨N, hN⟩ := h
  obtain ⟨p, hNp, hp⟩ := Nat.exists_infinite_primes N
  have : Fact p.Prime := ⟨hp⟩
  have hgood : ¬ (p : ℤ_[p]) ^ 2 ∣ 4 * (0 : ℤ_[p]) ^ 3 - 1 ^ 2 := by
    intro hdvd
    have hunit : IsUnit ((p : ℤ_[p]) ^ 2) :=
      isUnit_of_dvd_unit (by simpa using hdvd) isUnit_one.neg
    exact PadicInt.p_nonunit ((isUnit_pow_iff two_ne_zero).1 hunit)
  have hclosed : IsClosed {q : ℤ_[p] × ℤ_[p] | q.2 = 0} :=
    isClosed_eq continuous_snd continuous_const
  have hsub : (fun E : Carrier ↦ ((E.invI : ℤ_[p]), (E.invJ : ℤ_[p]))) ''
      {E : Carrier | E.model.a₆ = 0} ⊆ {q : ℤ_[p] × ℤ_[p] | q.2 = 0} := by
    rintro _ ⟨E, hE, rfl⟩
    simp [Carrier.invJ_def, show E.model.a₆ = 0 from hE]
  exact one_ne_zero (closure_minimal hsub hclosed (hN p hNp (0, 1) hgood) :
    ((0, 1) : ℤ_[p] × ℤ_[p]).2 = 0)

end EllipticFamily

end TauCeti
