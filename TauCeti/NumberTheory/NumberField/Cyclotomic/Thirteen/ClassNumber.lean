/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.NumberField.Cyclotomic.Embeddings
import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime

/-!
# The thirteenth cyclotomic field has class number one

Let `K = ℚ(ζ₁₃)`, with integral primitive thirteenth root of unity `θ`. This file proves that
`𝓞 K = ℤ[θ]` is a principal ideal domain, so that `K` has class number one. The class number
is an input to the descent along an endomorphism of norm `19` of `J₁(13)` in the Mazur–Tate proof
that no elliptic curve over `ℚ` has a rational point of order `13`.

The field has degree `12`, six complex places and discriminant `13 ^ 11`, so its Minkowski bound
`(4 / π) ^ 6 · (12! / 12 ^ 12) · √(13 ^ 11) ≈ 306.4` has integral part `306`. Since `K / ℚ` is
Galois, it suffices to find, for each rational prime `p ≤ 306`, one prime of `𝓞 K` above `p` that
is either principal or of norm `p ^ f > 306`, where `f` is the order of `p` modulo `13`
(`isPrincipalIdealRing_of_isPrincipal_of_lt_or_isPrincipal_of_mem_primesOver_of_mem_Icc`).
The primes of norm at most `306` lie above `13`, `3` (of residue degree `3`, norm `27`) and the
split primes `53`, `79`, `131` and `157`, and each has an explicit generator:

| prime above | generator | norm |
| --- | --- | ---: |
| `13` | `θ - 1` | `13` |
| `3` | `1 + θ - θ ^ 3` | `27` |
| `53` | `1 - θ + θ ^ 3` | `53` |
| `79` | `1 - θ - θ ^ 4` | `79` |
| `131` | `1 - θ - θ ^ 3` | `131` |
| `157` | `1 - θ + θ ^ 2 + θ ^ 4` | `157` |

Above a split prime `p` the prime `(p, θ - a)`, for a root `a` of `Φ₁₃` modulo `p`, is shown to
equal the ideal of the generator `g(θ)` by exhibiting `g(θ)` as a divisor of `p` and of `θ - a`.
Above `3` the prime is `(3, θ ^ 3 - θ - 1)`, from the irreducible factor `X ^ 3 - X - 1` of `Φ₁₃`
modulo `3`, and `1 + θ - θ ^ 3` divides `3`.

## Main results

* `TauCeti.IsCyclotomicExtension.Rat.floor_minkowskiNormBound_thirteen`: the integral part of the
  Minkowski bound of `ℚ(ζ₁₃)` is `306`.
* `TauCeti.IsCyclotomicExtension.Rat.thirteen_pid`: the ring of integers of `ℚ(ζ₁₃)` is a
  principal ideal domain.
* `TauCeti.classNumber_cyclotomicField_thirteen`: `CyclotomicField 13 ℚ` has class number one.

## References

* The proof follows Mathlib's `IsCyclotomicExtension.Rat.eleven_pid` and
  `IsCyclotomicExtension.Rat.floor_minkowskiNormBound_eleven`
  (`Mathlib/NumberTheory/NumberField/Cyclotomic/PID.lean`, by Riccardo Brasca), extended by a prime
  of residue degree three and by four split primes.
* J. M. Masley and H. L. Montgomery, *Cyclotomic fields with unique factorization*, J. Reine
  Angew. Math. 286/287 (1976), 248–256.
* B. Mazur and J. Tate, *Points of order 13 on elliptic curves*, Invent. Math. 22 (1973), 41–49,
  §4.
* L. C. Washington, *Introduction to Cyclotomic Fields*, 2nd ed., Chapter 11.
-/

public section

namespace TauCeti.IsCyclotomicExtension.Rat

open NumberField NumberField.RingOfIntegers NumberField.Ideal Polynomial Ideal Real
  _root_.IsCyclotomicExtension _root_.IsCyclotomicExtension.Rat

variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {13} ℚ K]

local instance : Fact (Nat.Prime 13) := ⟨by norm_num⟩

/-- The integral part of the Minkowski bound of `ℚ(ζ₁₃)` is `306`. -/
theorem floor_minkowskiNormBound_thirteen : ⌊minkowskiNormBound K⌋₊ = 306 := by
  have hπ : π ∈ Set.Ioo 3.1415 3.1416 := ⟨pi_gt_d4, pi_lt_d4⟩
  rw [minkowskiNormBound, Nat.floor_eq_iff (by positivity), discr_prime 13, finrank 13,
    nrComplexPlaces_eq_totient_div_two 13, Nat.totient_prime (by norm_num)]
  norm_num
  -- `√(13 ^ 11)` lies between `1338715` and `1338716`.
  have hlo : (1338715 : ℝ) ≤ √1792160394037 := Real.le_sqrt_of_sq_le (by norm_num)
  have hhi : √1792160394037 ≤ 1338716 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  constructor
  · calc (306 : ℝ) ≤ (4 / 3.1416) ^ 6 * (1925 / 35831808 * 1338715) := by norm_num
      _ ≤ _ := by gcongr; exact hπ.2.le
  · calc (4 / π) ^ 6 * (1925 / 35831808 * √1792160394037)
          ≤ (4 / 3.1415) ^ 6 * (1925 / 35831808 * 1338716) := by gcongr; exact hπ.1.le
      _ < 307 := by norm_num

/-- For every prime `p` other than `3`, `13`, `53`, `79`, `131` and `157`, the order `f` of `p`
modulo `13` is large enough that `306 < p ^ f`. -/
private lemma lt_pow_orderOf_thirteen {p : ℕ} (hp : p.Prime) (h3 : p ≠ 3) (h13 : p ≠ 13)
    (h53 : p ≠ 53) (h79 : p ≠ 79) (h131 : p ≠ 131) (h157 : p ≠ 157) :
    306 < p ^ orderOf (p : ZMod 13) := by
  have hpos : 0 < orderOf (p : ZMod 13) := orderOf_pos_iff.mpr <| isOfFinOrder_iff_isUnit.mpr <|
    (ZMod.isUnit_iff_coprime p 13).mpr <| (Nat.coprime_primes hp (by norm_num)).mpr h13
  obtain h306 | h306 := lt_or_ge 306 p
  · exact h306.trans_le (Nat.le_self_pow hpos.ne' p)
  obtain h1 | h1 := eq_or_ne (orderOf (p : ZMod 13)) 1
  · -- A prime `p ≡ 1 [MOD 13]` up to `306` is one of the excluded split primes.
    have hmod : p % 13 = 1 := by
      simpa using (ZMod.natCast_eq_natCast_iff' p 1 13).mp (by simpa using orderOf_eq_one_iff.mp h1)
    obtain ⟨k, rfl⟩ : ∃ k, p = 13 * k + 1 := ⟨p / 13, by omega⟩
    have hk : k ≤ 23 := by omega
    interval_cases k <;> first | omega | norm_num at hp
  obtain h18 | h18 := lt_or_ge p 18
  · -- The small primes `2, 5, 7, 11, 17` have orders `12, 4, 12, 12, 6` modulo `13`.
    interval_cases p <;> first
      | contradiction
      | rw [(orderOf_eq_iff (n := 4) (by decide)).mpr (by decide)]; decide
      | rw [(orderOf_eq_iff (n := 6) (by decide)).mpr (by decide)]; decide
      | rw [(orderOf_eq_iff (n := 12) (by decide)).mpr (by decide)]; decide
  · -- Otherwise the order is at least `2` and `306 < 18 ^ 2 ≤ p ^ 2`.
    calc 306 < p ^ 2 := by nlinarith
      _ ≤ p ^ orderOf (p : ZMod 13) := Nat.pow_le_pow_right hp.pos (by omega)

/-- The integral primitive thirteenth root of unity `θ` satisfies `1 + θ + ⋯ + θ ^ 12 = 0`. -/
private lemma sum_pow_toInteger_thirteen :
    letI θ := (zeta_spec 13 ℚ K).toInteger
    1 + θ + θ ^ 2 + θ ^ 3 + θ ^ 4 + θ ^ 5 + θ ^ 6 + θ ^ 7 + θ ^ 8 + θ ^ 9 + θ ^ 10 + θ ^ 11 +
      θ ^ 12 = 0 := by
  simpa [Finset.sum_range_succ] using
    (zeta_spec 13 ℚ K).toInteger_isPrimitiveRoot.geom_sum_eq_zero (by norm_num)

/-- Let `θ` be the integral primitive thirteenth root of unity, `p` a prime and `a` an integer
that is a primitive thirteenth root of unity modulo `p`. If `p ∣ g(a)` and `g(θ)` divides both
`p` and `θ - a`, then `span {p, θ - a}` is a prime of `𝓞 K` over `p`, and it is generated by
`g(θ)`. -/
private lemma exists_mem_primesOver_isPrincipal_of_dvd {p : ℕ} [Fact p.Prime] {a : ℤ}
    (ha : IsPrimitiveRoot (a : ZMod p) 13) {g : ℤ[X]} (hga : (p : ℤ) ∣ g.eval a)
    (hgp : aeval (zeta_spec 13 ℚ K).toInteger g ∣ (p : 𝓞 K))
    (hgθ : aeval (zeta_spec 13 ℚ K).toInteger g ∣ (zeta_spec 13 ℚ K).toInteger - a) :
    ∃ P ∈ primesOver (span {(p : ℤ)}) (𝓞 K), Submodule.IsPrincipal P := by
  set θ := (zeta_spec 13 ℚ K).toInteger
  have hroot : ((minpoly ℤ θ).map (Int.castRingHom (ZMod p))).IsRoot a := by
    rw [(zeta_spec 13 ℚ K).minpoly_toInteger, map_cyclotomic_int]
    exact ha.isRoot_cyclotomic (by norm_num)
  have hmem := mem_span_pair_sub_of_dvd_eval θ hga
  rw [algebraMap_int_eq, eq_intCast, eq_intCast, Int.cast_natCast] at hmem
  refine ⟨_, span_sub_intCast_mem_primesOver ((zeta_spec 13 ℚ K).not_dvd_exponent_toInteger p)
    hroot, aeval θ g, ?_⟩
  rw [submodule_span_eq]
  exact le_antisymm (span_le.mpr (Set.pair_subset (mem_span_singleton.mpr hgp)
    (mem_span_singleton.mpr hgθ))) ((span_singleton_le_iff_mem _).mpr hmem)

/-- The prime `53` has a principal prime above it, generated by `1 - θ + θ ^ 3`. -/
private lemma exists_mem_primesOver_isPrincipal_fiftythree :
    ∃ P ∈ primesOver (span {((53 : ℕ) : ℤ)}) (𝓞 K), Submodule.IsPrincipal P := by
  have ha : IsPrimitiveRoot ((16 : ℤ) : ZMod 53) 13 :=
    IsPrimitiveRoot.iff_orderOf.mpr (orderOf_eq_prime (by decide) (by decide))
  have : Fact (Nat.Prime 53) := ⟨by norm_num⟩
  have hsum := sum_pow_toInteger_thirteen K
  set θ := (zeta_spec 13 ℚ K).toInteger
  refine exists_mem_primesOver_isPrincipal_of_dvd K ha (g := 1 - X + X ^ 3) (by norm_num)
    ⟨15 + 9 * θ ^ 2 - 7 * θ ^ 3 - 8 * θ ^ 4 - 18 * θ ^ 5 - 12 * θ ^ 6 - 5 * θ ^ 7 + 12 * θ ^ 8 +
      23 * θ ^ 9 + 27 * θ ^ 10 + 14 * θ ^ 11 - 10 * θ ^ 12, ?_⟩
    ⟨-5 - 3 * θ ^ 2 + 2 * θ ^ 3 + 2 * θ ^ 4 + 5 * θ ^ 5 + 3 * θ ^ 6 + θ ^ 7 - 4 * θ ^ 8 -
      7 * θ ^ 9 - 8 * θ ^ 10 - 4 * θ ^ 11 + 3 * θ ^ 12, ?_⟩
  · simp only [map_add, map_sub, map_one, map_pow, aeval_X]
    grind
  · simp only [map_add, map_sub, map_one, map_pow, aeval_X]
    grind

/-- The prime `79` has a principal prime above it, generated by `1 - θ - θ ^ 4`. -/
private lemma exists_mem_primesOver_isPrincipal_seventynine :
    ∃ P ∈ primesOver (span {((79 : ℕ) : ℤ)}) (𝓞 K), Submodule.IsPrincipal P := by
  have ha : IsPrimitiveRoot ((-17 : ℤ) : ZMod 79) 13 :=
    IsPrimitiveRoot.iff_orderOf.mpr (orderOf_eq_prime (by decide) (by decide))
  have : Fact (Nat.Prime 79) := ⟨by norm_num⟩
  have hsum := sum_pow_toInteger_thirteen K
  set θ := (zeta_spec 13 ℚ K).toInteger
  refine exists_mem_primesOver_isPrincipal_of_dvd K ha (g := 1 - X - X ^ 4) (by norm_num)
    ⟨33 + 34 * θ + 20 * θ ^ 2 - 21 * θ ^ 3 + 22 * θ ^ 5 + 30 * θ ^ 6 - 3 * θ ^ 7 - 15 * θ ^ 8 -
      5 * θ ^ 9 + 13 * θ ^ 10 - 2 * θ ^ 11 - 29 * θ ^ 12, ?_⟩
    ⟨7 + 8 * θ + 5 * θ ^ 2 - 4 * θ ^ 3 + 5 * θ ^ 5 + 7 * θ ^ 6 - 3 * θ ^ 8 - θ ^ 9 + 3 * θ ^ 10 -
      6 * θ ^ 12, ?_⟩
  · simp only [map_sub, map_one, map_pow, aeval_X]
    grind
  · simp only [map_sub, map_one, map_pow, aeval_X]
    grind

/-- The prime `131` has a principal prime above it, generated by `1 - θ - θ ^ 3`. -/
private lemma exists_mem_primesOver_isPrincipal_onehundredthirtyone :
    ∃ P ∈ primesOver (span {((131 : ℕ) : ℤ)}) (𝓞 K), Submodule.IsPrincipal P := by
  have ha : IsPrimitiveRoot ((-51 : ℤ) : ZMod 131) 13 :=
    IsPrimitiveRoot.iff_orderOf.mpr (orderOf_eq_prime (by decide) (by decide))
  have : Fact (Nat.Prime 131) := ⟨by norm_num⟩
  have hsum := sum_pow_toInteger_thirteen K
  set θ := (zeta_spec 13 ℚ K).toInteger
  refine exists_mem_primesOver_isPrincipal_of_dvd K ha (g := 1 - X - X ^ 3) (by norm_num)
    ⟨65 + 32 * θ - 29 * θ ^ 2 + 21 * θ ^ 3 + 38 * θ ^ 4 - 6 * θ ^ 5 + 23 * θ ^ 7 + 2 * θ ^ 8 -
      13 * θ ^ 9 - 5 * θ ^ 10 - 18 * θ ^ 11 - 46 * θ ^ 12, ?_⟩
    ⟨25 + 13 * θ - 11 * θ ^ 2 + 8 * θ ^ 3 + 15 * θ ^ 4 - 2 * θ ^ 5 + 9 * θ ^ 7 + θ ^ 8 -
      5 * θ ^ 9 - 2 * θ ^ 10 - 7 * θ ^ 11 - 18 * θ ^ 12, ?_⟩
  · simp only [map_sub, map_one, map_pow, aeval_X]
    grind
  · simp only [map_sub, map_one, map_pow, aeval_X]
    grind

/-- The prime `157` has a principal prime above it, generated by `1 - θ + θ ^ 2 + θ ^ 4`. -/
private lemma exists_mem_primesOver_isPrincipal_onehundredfiftyseven :
    ∃ P ∈ primesOver (span {((157 : ℕ) : ℤ)}) (𝓞 K), Submodule.IsPrincipal P := by
  have ha : IsPrimitiveRoot ((75 : ℤ) : ZMod 157) 13 :=
    IsPrimitiveRoot.iff_orderOf.mpr (orderOf_eq_prime (by decide) (by decide))
  have : Fact (Nat.Prime 157) := ⟨by norm_num⟩
  have hsum := sum_pow_toInteger_thirteen K
  set θ := (zeta_spec 13 ℚ K).toInteger
  refine exists_mem_primesOver_isPrincipal_of_dvd K ha (g := 1 - X + X ^ 2 + X ^ 4) (by norm_num)
    ⟨16 + 13 * θ - 31 * θ ^ 2 + 4 * θ ^ 3 - 6 * θ ^ 4 - 48 * θ ^ 5 - 36 * θ ^ 6 - 17 * θ ^ 7 +
      40 * θ ^ 9 + 51 * θ ^ 10 + 3 * θ ^ 11 - 73 * θ ^ 12, ?_⟩
    ⟨-8 - 6 * θ + 15 * θ ^ 2 - 2 * θ ^ 3 + 3 * θ ^ 4 + 23 * θ ^ 5 + 17 * θ ^ 6 + 8 * θ ^ 7 -
      19 * θ ^ 9 - 24 * θ ^ 10 - θ ^ 11 + 35 * θ ^ 12, ?_⟩
  · simp only [map_add, map_sub, map_one, map_pow, aeval_X]
    grind
  · simp only [map_add, map_sub, map_one, map_pow, aeval_X]
    grind

/-- The polynomial `X ^ 3 - X - 1` is irreducible over `𝔽₃` and divides `Φ₁₃`: its roots are
the elements of `𝔽₂₇` with `x ^ 3 = x + 1`, of norm `1` and hence of order `13`. -/
private lemma mem_monicFactorsMod_three :
    (X ^ 3 - X - 1 : ℤ[X]).map (Int.castRingHom (ZMod 3)) ∈
      monicFactorsMod (zeta_spec 13 ℚ K).toInteger 3 := by
  have h3 : (3 : (ZMod 3)[X]) = 0 := by
    simpa using CharP.cast_eq_zero (ZMod 3)[X] 3
  rw [mem_monicFactorsMod_iff, (zeta_spec 13 ℚ K).minpoly_toInteger, map_cyclotomic_int]
  simp only [Polynomial.map_sub, Polynomial.map_pow, map_X, Polynomial.map_one]
  have hdeg : (X ^ 3 - X - 1 : (ZMod 3)[X]).natDegree = 3 := by compute_degree!
  refine ⟨irreducible_of_degree_le_three_of_not_isRoot (by simp [hdeg]) ?_, ?_,
    ⟨X ^ 9 + X ^ 8 - X ^ 7 + X ^ 5 - X ^ 3 - X ^ 2 - 1, ?_⟩⟩
  · simp only [IsRoot, eval_sub, eval_pow, eval_X, eval_one]
    decide
  · monicity!
  · rw [cyclotomic_prime]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    linear_combination (X ^ 5 + X ^ 6 + X ^ 9 + X ^ 10) * h3

/-- The prime `3`, of residue degree `3` in `ℚ(ζ₁₃)`, has a principal prime above it, generated
by `1 + θ - θ ^ 3`. -/
private lemma exists_mem_primesOver_isPrincipal_three :
    ∃ P ∈ primesOver (span {((3 : ℕ) : ℤ)}) (𝓞 K), Submodule.IsPrincipal P := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hsum := sum_pow_toInteger_thirteen K
  set θ := (zeta_spec 13 ℚ K).toInteger
  have hP := ((primesOverSpanEquivMonicFactorsMod
    ((zeta_spec 13 ℚ K).not_dvd_exponent_toInteger 3)).symm
      ⟨_, mem_monicFactorsMod_three K⟩).prop
  rw [primesOverSpanEquivMonicFactorsMod_symm_apply_eq_span] at hP
  refine ⟨_, hP, 1 + θ - θ ^ 3, ?_⟩
  -- `span {3, θ ^ 3 - θ - 1} = span {1 + θ - θ ^ 3}`, since `1 + θ - θ ^ 3` divides `3`.
  have h3 : 1 + θ - θ ^ 3 ∣ (3 : 𝓞 K) := ⟨θ + θ ^ 4 - θ ^ 5 + θ ^ 6 - θ ^ 8 + 2 * θ ^ 9 -
    2 * θ ^ 10 + θ ^ 11 + θ ^ 12, by grind⟩
  rw [submodule_span_eq]
  simp only [map_sub, map_pow, aeval_X, map_one, Nat.cast_ofNat]
  refine le_antisymm (span_le.mpr (Set.pair_subset (mem_span_singleton.mpr h3)
    (mem_span_singleton.mpr ⟨-1, by ring⟩))) ((span_singleton_le_iff_mem _).mpr ?_)
  exact mem_span_pair.mpr ⟨0, -1, by ring⟩

/-- **The ring of integers of `ℚ(ζ₁₃)` is a principal ideal domain.** -/
theorem thirteen_pid : IsPrincipalIdealRing (𝓞 K) := by
  have : IsGalois ℚ K := isGalois {13} ℚ K
  refine isPrincipalIdealRing_of_isPrincipal_of_lt_or_isPrincipal_of_mem_primesOver_of_mem_Icc
    fun p _ hp ↦ ?_
  -- The primes `3, 53, 79, 131, 157` have principal primes above them.
  have principal {q : ℕ} (h : ∃ P ∈ primesOver (span {(q : ℤ)}) (𝓞 K), Submodule.IsPrincipal P) :
      ∃ P ∈ primesOver (span {(q : ℤ)}) (𝓞 K),
        ⌊minkowskiNormBound K⌋₊ < q ^ P.inertiaDeg ℤ ∨ Submodule.IsPrincipal P :=
    h.imp fun _ hP ↦ ⟨hP.1, .inr hP.2⟩
  obtain rfl | h3 := eq_or_ne p 3
  · exact principal (exists_mem_primesOver_isPrincipal_three K)
  obtain rfl | h53 := eq_or_ne p 53
  · exact principal (exists_mem_primesOver_isPrincipal_fiftythree K)
  obtain rfl | h79 := eq_or_ne p 79
  · exact principal (exists_mem_primesOver_isPrincipal_seventynine K)
  obtain rfl | h131 := eq_or_ne p 131
  · exact principal (exists_mem_primesOver_isPrincipal_onehundredthirtyone K)
  obtain rfl | h157 := eq_or_ne p 157
  · exact principal (exists_mem_primesOver_isPrincipal_onehundredfiftyseven K)
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨P⟩ := (span {(p : ℤ)}).nonempty_primesOver (S := 𝓞 K)
  refine ⟨P, P.prop, ?_⟩
  obtain rfl | h13 := eq_or_ne p 13
  · -- `13` is the only ramified prime, and its prime ideal is generated by `θ - 1`.
    exact .inr ⟨_, eq_span_zeta_sub_one_of_liesOver' 13 K (zeta_spec 13 ℚ K) P⟩
  -- Every other prime has inertia degree `f` with `306 < p ^ f`.
  rw [floor_minkowskiNormBound_thirteen K, inertiaDeg_eq_of_not_dvd (m := 13) p K P
    (mt (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h13)]
  exact .inl (lt_pow_orderOf_thirteen hp h3 h13 h53 h79 h131 h157)

end TauCeti.IsCyclotomicExtension.Rat

namespace TauCeti

open NumberField

/-- **The thirteenth cyclotomic field `ℚ(ζ₁₃)` has class number one.** -/
theorem classNumber_cyclotomicField_thirteen : classNumber (CyclotomicField 13 ℚ) = 1 := by
  have : IsCyclotomicExtension {13} ℚ (CyclotomicField 13 ℚ) :=
    CyclotomicField.isCyclotomicExtension 13 ℚ
  exact classNumber_eq_one_iff.mpr (IsCyclotomicExtension.Rat.thirteen_pid _)

end TauCeti
