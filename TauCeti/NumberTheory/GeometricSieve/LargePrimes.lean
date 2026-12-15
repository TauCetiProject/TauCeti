/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.GeometricSieve.PointsModPrime
public import TauCeti.NumberTheory.GeometryOfNumbers.ResidueClassCount
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Algebra.MvPolynomial.Eval
import TauCeti.Analysis.MvPolynomial.L1Norm
import TauCeti.Data.Int.CardIntervalMod
import TauCeti.Data.ZMod.IntCast
import TauCeti.NumberTheory.PrimeFactors.Bounds

/-!
# The large-prime half of the geometric sieve

Let `Y = Spec (ℤ[x₁, …, xₙ] ⧸ I)` be a closed subscheme of `𝔸ⁿ_ℤ` of codimension at least `n - d`,
that is, of Krull dimension at most `d + 1`, and let `B ⊆ ℝⁿ` be bounded. Then for `r ≥ 1` the pairs
`(a, p)` with `a ∈ r • B ∩ ℤⁿ` not on `Y(ℤ)`, `p > r` prime and `a mod p ∈ Y(𝔽_p)` number at most
`C · r ^ (d + 1)`, with `C` depending only on `B` and `Y`. Together with the small-prime estimate
of `TauCeti.NumberTheory.GeometricSieve.SmallPrimes` and the lattice-point bound for `Y(ℤ)` of
`TauCeti.NumberTheory.GeometricSieve.LatticePoints`, this bounds the points of `r • B ∩ ℤⁿ`
reducing into `Y` modulo some prime `p > M`.

The points of `Y(ℤ)` are excluded: each of them reduces into `Y(𝔽_p)` for every prime `p`. It is
enough that the generic fibre `Y_ℚ` have dimension at most `d`.

The proof needs no decomposition of `Y`. Take the integral equations of a linear Noether
normalization of `Y_ℚ` (`TauCeti.GeometricSieve.exists_leadingCoeff_eq_C_mul_eval₂_mem`): integral
linear forms `L = (L₁, …, L_e)` with `e ≤ d`, and polynomials `Qⱼ(y; T)` with nonzero integer
leading coefficients `cⱼ`, such that a nonzero integer multiple `nⱼ Gⱼ` of `Gⱼ = Qⱼ(L; xⱼ)` lies
in `I`. Discard the finitely many primes dividing some `cⱼ` or `nⱼ`; they contribute `O(1)` pairs.
For the others, `a mod p ∈ Y(𝔽_p)` gives `Gⱼ(a) ≡ 0 mod p` for every `j`.

* If `Gⱼ(a) = Qⱼ(L(a); aⱼ)` is nonzero for some `j`, then it is an integer of size `O(r ^ D)`, so
  it has `O(1)` prime divisors `p > r`. The pair `(L(a), aⱼ)` takes `O(r ^ (e + 1))` values. Given
  `L(a)` and `p`, each coordinate `aᵢ` lies in one of at most `deg Qᵢ` residue classes modulo `p`,
  and since `p > r` each class meets the interval `[-O(r), O(r)]` in `O(1)` integers.
* If every `Gⱼ(a)` vanishes, then each `aⱼ` is one of the at most `deg Qⱼ` integer roots of
  `Qⱼ(L(a); T)`, and `L(a)` takes `O(r ^ e)` values. Since `a ∉ Y(ℤ)`, one of finitely many fixed
  generators `g` of `I` has `g(a) ≠ 0`, and `p` is one of its `O(1)` prime divisors `p > r`.

## Main results

* `TauCeti.GeometricSieve.exists_finite_and_ncard_pairs_large_prime_le_of_ringKrullDim_map_le`: the
  bound for pairs when the generic fibre has dimension at most `d`.
* `TauCeti.GeometricSieve.exists_finite_and_ncard_pairs_large_prime_le`: the bound for pairs when
  `Y` has dimension at most `d + 1`.
* `TauCeti.GeometricSieve.exists_finite_and_ncard_exists_large_prime_le`: the same bound for the
  points `a` reducing into `Y(𝔽_p)` for at least one prime `p > r`.

## References

* M. Bhargava, *The geometric sieve and the density of squarefree values of invariant
  polynomials*, arXiv:1402.0031, proof of Theorem 3.3, the bound for the set (21).
-/

public section

open Finset MvPolynomial
open scoped Matrix Pointwise

namespace TauCeti.GeometricSieve

variable {ι : Type*}

/-- Evaluating `Q(L; xⱼ)` at a point `a` evaluates the polynomial `Q(y; T)` at `y = L(a)` and
`T = aⱼ`. -/
private theorem aeval_eval₂_X {σ τ S : Type*} [CommRing S] (L : σ → MvPolynomial τ ℤ)
    (Q : Polynomial (MvPolynomial σ ℤ)) (j : τ) (a : τ → S) :
    aeval a (Q.eval₂ (aeval L).toRingHom (X j)) =
      (Q.map (aeval fun i ↦ aeval a (L i)).toRingHom).eval (a j) := by
  rw [Polynomial.eval_map, ← comp_aeval, ← AlgHom.coe_toRingHom, Polynomial.hom_eval₂,
    AlgHom.coe_toRingHom, aeval_X, AlgHom.toRingHom_eq_coe, AlgHom.toRingHom_eq_coe,
    AlgHom.comp_toRingHom]

/-- The linear form `∑ₖ Mᵢₖ xₖ` takes the value `(M a)ᵢ` at a point `a`. -/
private theorem aeval_sum_C_mul_X {κ S : Type*} [Fintype ι] [CommRing S] (M : Matrix κ ι ℤ)
    (a : ι → ℤ) (i : κ) :
    aeval (fun k ↦ (a k : S)) (∑ k, C (M i k) * X k) = ((M *ᵥ a) i : S) := by
  simp [Matrix.mulVec, dotProduct]

/-- A polynomial whose leading coefficient is an integer `c` stays nonzero after evaluating its
coefficients at a point of a ring in which `c` is nonzero. -/
private theorem map_aeval_ne_zero {σ S : Type*} [CommRing S] {Q : Polynomial (MvPolynomial σ ℤ)}
    {c : ℤ} (hQ : Q.leadingCoeff = C c) (b : σ → S) (hc : (c : S) ≠ 0) :
    Q.map (aeval b).toRingHom ≠ 0 := by
  intro h0
  have h := congrArg (fun q ↦ q.coeff Q.natDegree) h0
  rw [Polynomial.coeff_map, Polynomial.coeff_natDegree, hQ, Polynomial.coeff_zero] at h
  exact hc (by simpa using h)

/-- The coordinates of an integer point of `r • B` are at most `r R` in absolute value, if the
points of `B` have norm at most `R`. -/
private theorem abs_le_of_mem_smul [Fintype ι] {B : Set (ι → ℝ)} {R r : ℝ}
    (hR : ∀ x ∈ B, ‖x‖ ≤ R) (hr : 0 ≤ r) {a : ι → ℤ} (ha : (fun i ↦ (a i : ℝ)) ∈ r • B) (i : ι) :
    |(a i : ℝ)| ≤ r * R := by
  obtain ⟨x, hx, hxa⟩ := Set.mem_smul_set.mp ha
  rw [← congrFun hxa i, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hr]
  exact mul_le_mul_of_nonneg_left ((Real.norm_eq_abs _ ▸ norm_le_pi_norm x i).trans (hR x hx)) hr

/-- The integer points of `r • B` lie in the box `[-⌊r R⌋, ⌊r R⌋] ^ ι`, if the points of `B` have
norm at most `R`. -/
private theorem mem_Icc_floor_of_mem_smul [Fintype ι] {B : Set (ι → ℝ)} {R r : ℝ}
    (hR : ∀ x ∈ B, ‖x‖ ≤ R) (hr : 0 ≤ r) {a : ι → ℤ} (ha : (fun i ↦ (a i : ℝ)) ∈ r • B) (i : ι) :
    a i ∈ Icc (-⌊r * R⌋) ⌊r * R⌋ := by
  have h := abs_le.mp (abs_le_of_mem_smul hR hr ha i)
  rw [mem_Icc, neg_le, Int.le_floor, Int.le_floor]
  push_cast
  exact ⟨by linarith, h.2⟩

/-- The values of a fixed integral polynomial at the integer points of `r • B` have boundedly many
prime divisors `p > r`, uniformly in `r ≥ 1`: the values are nonzero integers of size `O(r ^ D)`
or zero. -/
private theorem exists_card_primeFactors_eval_le {σ : Type*} [Finite σ] (P : MvPolynomial σ ℤ)
    {B : Set (σ → ℝ)} (hB : Bornology.IsBounded B) :
    ∃ c : ℕ, ∀ r : ℝ, 1 ≤ r → ∀ w : σ → ℤ, (fun i ↦ (w i : ℝ)) ∈ r • B →
      #((eval w P).natAbs.primeFactors.filter fun p : ℕ ↦ r < p) ≤ c := by
  let := Fintype.ofFinite σ
  obtain ⟨R, -, hR⟩ := hB.exists_pos_norm_le
  set R' := max 1 R
  obtain ⟨c, hc⟩ := pow_unbounded_of_one_lt (P.l1Norm * R' ^ P.totalDegree) one_lt_two
  refine ⟨c + P.totalDegree, fun r hr w hw ↦
    Nat.card_primeFactors_filter_gt_le_of_le_two_pow_mul_pow _ (zero_le_one.trans hr) ?_⟩
  have hw : ‖w‖ ≤ r * R' := (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ by
    rw [Int.norm_eq_abs]
    exact (abs_le_of_mem_smul hR (zero_le_one.trans hr) hw i).trans
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (zero_le_one.trans hr))
  have hmax : max 1 ‖w‖ ≤ r * R' :=
    max_le (one_le_mul_of_one_le_of_one_le hr (le_max_left _ _)) hw
  calc ((eval w P).natAbs : ℝ) = ‖eval w P‖ := by
        rw [Int.norm_eq_abs, Nat.cast_natAbs, Int.cast_abs]
    _ ≤ P.l1Norm * max 1 ‖w‖ ^ P.totalDegree := P.norm_eval_le_l1Norm_mul_max_one_pow w
    _ ≤ P.l1Norm * (r * R') ^ P.totalDegree := by
        gcongr
        exact P.l1Norm_nonneg
    _ = P.l1Norm * R' ^ P.totalDegree * r ^ P.totalDegree := by ring
    _ ≤ 2 ^ c * r ^ P.totalDegree := by gcongr

/-- An integer point `a ∈ r • B` is carried by an integral matrix `A` to an integer point of
`r • A(B)`. -/
private theorem mulVec_mem_smul_image [Fintype ι] {κ : Type*} (A : Matrix κ ι ℤ)
    {B : Set (ι → ℝ)} {r : ℝ} {a : ι → ℤ} (ha : (fun i ↦ (a i : ℝ)) ∈ r • B) :
    (fun k ↦ ((A *ᵥ a) k : ℝ)) ∈ r • ((A.map (Int.castRingHom ℝ)).mulVecLin '' B) := by
  obtain ⟨x, hx, hxa⟩ := Set.mem_smul_set.mp ha
  have hL : (fun k ↦ ((A *ᵥ a) k : ℝ)) = (A.map (Int.castRingHom ℝ)).mulVecLin
      (fun i ↦ (a i : ℝ)) := by
    funext k
    exact (Int.castRingHom ℝ).map_mulVec A a k
  rw [hL, ← hxa, map_smul]
  exact Set.smul_mem_smul_set (Set.mem_image_of_mem _ hx)

/-- For `p > r ≥ 1`, each residue class modulo `p` meets `[-⌊r R⌋, ⌊r R⌋]` in at most
`⌊2 R⌋ + 2` integers. -/
private theorem card_Icc_filter_intCast_eq_le {R r : ℝ} (hR : 0 ≤ R) (hr : 1 ≤ r) {p : ℕ}
    (hp : r < p) (u : ZMod p) :
    #{s ∈ Icc (-⌊r * R⌋) ⌊r * R⌋ | ((s : ℤ) : ZMod p) = u} ≤ ⌊2 * R⌋₊ + 2 := by
  have hp' : (0 : ℝ) < p := by linarith
  have hp0 : 0 < p := by exact_mod_cast hp'
  have : NeZero p := ⟨hp0.ne'⟩
  set L := ⌊r * R⌋
  have hL0 : 0 ≤ L := Int.floor_nonneg.mpr (by positivity)
  have hLr : (L : ℝ) ≤ r * R := Int.floor_le _
  have hfilter : {s ∈ Icc (-L) L | ((s : ℤ) : ZMod p) = u} =
      {s ∈ Ico (-L) (L + 1) | s ≡ (u.val : ℤ) [ZMOD p]} := by
    rw [Finset.Ico_add_one_right_eq_Icc]
    refine filter_congr fun s _ ↦ ?_
    rw [← ZMod.intCast_eq_intCast_iff, Int.cast_natCast, ZMod.natCast_zmod_val]
  have h₁ : ((#{s ∈ Ico (-L) (L + 1) | s ≡ (u.val : ℤ) [ZMOD p]} : ℚ) : ℝ) ≤
      ((((L + 1 - -L : ℤ) : ℚ) / ((p : ℤ) : ℚ) + 1 : ℚ) : ℝ) := by
    exact_mod_cast Int.card_Ico_filter_modEq_le (by exact_mod_cast hp0) (by omega) _
  push_cast at h₁
  -- `(2 L + 1) / p + 1 ≤ (2 r R + 1) / r + 1 ≤ 2 R + 2 < ⌊2 R⌋ + 3`.
  have h₂ : ((L : ℝ) + 1 - -L) / p ≤ 2 * R + 1 := by
    calc ((L : ℝ) + 1 - -L) / p ≤ (2 * L + 1) / r :=
          by rw [show (L : ℝ) + 1 - -L = 2 * L + 1 by ring]
             exact div_le_div_of_nonneg_left (by positivity) (by linarith) hp.le
      _ ≤ (2 * (r * R) + 1) / r := by gcongr
      _ = 2 * R + 1 / r := by field_simp
      _ ≤ 2 * R + 1 := by gcongr; exact div_le_one_of_le₀ hr (by linarith)
  have h₃ := Nat.lt_floor_add_one (2 * R)
  have h₄ : (#{s ∈ Icc (-L) L | ((s : ℤ) : ZMod p) = u} : ℝ) < ⌊2 * R⌋₊ + 2 + 1 := by
    rw [hfilter]
    linarith
  exact Nat.lt_add_one_iff.mp (by exact_mod_cast h₄)

/-- For `p > r ≥ 1` not dividing the leading coefficients `cᵢ`, the points of the box
`[-⌊r R⌋, ⌊r R⌋] ^ ι` whose coordinates `aᵢ` are roots modulo `p` of `Qᵢ(b; T)` number at most
`∏ᵢ deg Qᵢ · (⌊2 R⌋ + 2)`. -/
private theorem card_piFinset_filter_eval_eq_zero_le [Fintype ι] [DecidableEq ι] {e : ℕ}
    (Q : ι → Polynomial (MvPolynomial (Fin e) ℤ)) (c : ι → ℤ)
    (hQ : ∀ j, (Q j).leadingCoeff = C (c j)) {p : ℕ} [Fact p.Prime]
    (hc : ∀ j, (c j : ZMod p) ≠ 0) (b : Fin e → ZMod p) {R r : ℝ} (hR : 0 ≤ R) (hr : 1 ≤ r)
    (hp : r < p) :
    #(Fintype.piFinset fun i ↦ {s ∈ Icc (-⌊r * R⌋) ⌊r * R⌋ |
        ((Q i).map (aeval b).toRingHom).eval ((s : ℤ) : ZMod p) = 0}) ≤
      ∏ i, (Q i).natDegree * (⌊2 * R⌋₊ + 2) := by
  classical
  rw [Fintype.card_piFinset]
  refine prod_le_prod fun i _ ↦ ?_
  set P := (Q i).map (aeval b).toRingHom
  have hP : P ≠ 0 := map_aeval_ne_zero (hQ i) b (hc i)
  calc #{s ∈ Icc (-⌊r * R⌋) ⌊r * R⌋ | P.eval ((s : ℤ) : ZMod p) = 0}
      ≤ #(P.roots.toFinset.biUnion fun u ↦
          {s ∈ Icc (-⌊r * R⌋) ⌊r * R⌋ | ((s : ℤ) : ZMod p) = u}) := by
        refine card_le_card fun s hs ↦ ?_
        obtain ⟨hs, hPs⟩ := mem_filter.mp hs
        exact mem_biUnion.mpr ⟨s, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP).mpr hPs),
          mem_filter.mpr ⟨hs, rfl⟩⟩
    _ ≤ ∑ u ∈ P.roots.toFinset, #{s ∈ Icc (-⌊r * R⌋) ⌊r * R⌋ | ((s : ℤ) : ZMod p) = u} :=
        card_biUnion_le
    _ ≤ ∑ _u ∈ P.roots.toFinset, (⌊2 * R⌋₊ + 2) :=
        sum_le_sum fun u _ ↦ card_Icc_filter_intCast_eq_le hR hr hp u
    _ = #P.roots.toFinset * (⌊2 * R⌋₊ + 2) := by rw [sum_const, smul_eq_mul]
    _ ≤ (Q i).natDegree * (⌊2 * R⌋₊ + 2) :=
        Nat.mul_le_mul_right _ ((Multiset.toFinset_card_le _).trans
          ((Polynomial.card_roots' _).trans Polynomial.natDegree_map_le))

/-- The pairs `(a, p)` with `a ∈ r • B` and `r < p ≤ M₀` are finite in number and bounded
independently of `r ≥ 1`. -/
private theorem exists_finite_ncard_pairs_le_of_le [Finite ι] {B : Set (ι → ℝ)}
    (hB : Bornology.IsBounded B) (M₀ : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 1 ≤ r →
      {x : (ι → ℤ) × ℕ | (fun i ↦ (x.1 i : ℝ)) ∈ r • B ∧ r < x.2 ∧ x.2 ≤ M₀}.Finite ∧
      ({x : (ι → ℤ) × ℕ | (fun i ↦ (x.1 i : ℝ)) ∈ r • B ∧ r < x.2 ∧ x.2 ≤ M₀}.ncard : ℝ) ≤
        C := by
  let := Fintype.ofFinite ι
  obtain ⟨K, hK, hcount⟩ := hB.exists_ncard_intCast_mem_smul_le
  refine ⟨K * M₀ ^ Fintype.card ι * (M₀ + 1), by positivity, fun r hr ↦ ?_⟩
  set A := {a : ι → ℤ | (fun i ↦ (a i : ℝ)) ∈ r • B}
  have hA : A.Finite := (hB.smul₀ r).finite_setOf_intCast_mem
  have hsub : {x : (ι → ℤ) × ℕ | (fun i ↦ (x.1 i : ℝ)) ∈ r • B ∧ r < x.2 ∧ x.2 ≤ M₀} ⊆
      A ×ˢ ↑(range (M₀ + 1)) :=
    fun x hx ↦ ⟨hx.1, mem_coe.mpr (mem_range.mpr (Nat.lt_succ_of_le hx.2.2))⟩
  have hfin := hA.prod (range (M₀ + 1)).finite_toSet
  refine ⟨hfin.subset hsub, ?_⟩
  rcases le_or_gt (M₀ : ℝ) r with hrM | hrM
  · -- No prime lies in `(r, M₀]`.
    have h0 : {x : (ι → ℤ) × ℕ | (fun i ↦ (x.1 i : ℝ)) ∈ r • B ∧ r < x.2 ∧ x.2 ≤ M₀} = ∅ :=
      Set.eq_empty_of_forall_notMem fun x hx ↦ by
        have : (x.2 : ℝ) ≤ M₀ := by exact_mod_cast hx.2.2
        linarith [hx.2.1]
    rw [h0, Set.ncard_empty, Nat.cast_zero]
    positivity
  · calc _ ≤ ((A ×ˢ (↑(range (M₀ + 1)) : Set ℕ)).ncard : ℝ) := by
          exact_mod_cast Set.ncard_le_ncard hsub hfin
      _ = (A.ncard : ℝ) * (M₀ + 1) := by
          rw [Set.ncard_prod, Set.ncard_coe_finset, card_range]
          push_cast
          ring
      _ ≤ K * r ^ Fintype.card ι * (M₀ + 1) := by gcongr; exact hcount r hr
      _ ≤ K * M₀ ^ Fintype.card ι * (M₀ + 1) := by gcongr

/-- A prime `p` at which an integral polynomial `g` vanishes at the reduction of an integer point
`a` with `g(a) ≠ 0` is a prime factor of `g(a)`. -/
private theorem mem_primeFactors_natAbs_eval {p : ℕ} (hp : p.Prime) {a : ι → ℤ}
    {g : MvPolynomial ι ℤ} (hg : eval a g ≠ 0) (h : aeval (fun i ↦ (a i : ZMod p)) g = 0) :
    p ∈ (eval a g).natAbs.primeFactors := by
  refine Nat.mem_primeFactors.mpr ⟨hp, ?_, Int.natAbs_ne_zero.mpr hg⟩
  rw [← Int.natCast_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd, ← eq_intCast (Int.castRingHom _),
    ← aeval_eq_eval, ← aeval_ringHom_comp, Function.comp_def]
  exact h

/-- A set contained in a finset `F` is finite, with at most `#F` elements. -/
private theorem finite_and_ncard_le_of_subset {α : Type*} {S : Set α} {F : Finset α}
    (hS : S ⊆ F) {X : ℝ} (hF : (#F : ℝ) ≤ X) : S.Finite ∧ (S.ncard : ℝ) ≤ X :=
  ⟨F.finite_toSet.subset hS, le_trans (by
    exact_mod_cast (Set.ncard_le_ncard hS F.finite_toSet).trans (Set.ncard_coe_finset F).le) hF⟩

/-- The pairs `(a, p)` with `a ∈ r • B` off `Y(ℤ)`, `p > r` prime and `a mod p ∈ Y(𝔽_p)` at which
every `Gⱼ = Qⱼ(L; xⱼ)` vanishes number `O(r ^ e)`. -/
private theorem exists_finite_ncard_pairs_forall_eq_zero_le [Fintype ι]
    (I : Ideal (MvPolynomial ι ℤ)) {e : ℕ} (M : Matrix (Fin e) ι ℤ)
    (Q : ι → Polynomial (MvPolynomial (Fin e) ℤ)) (c : ι → ℤ) (hc : ∀ j, c j ≠ 0)
    (hQ : ∀ j, (Q j).leadingCoeff = C (c j)) (G : ι → MvPolynomial ι ℤ)
    (hG : ∀ (a : ι → ℤ) (j : ι),
      eval a (G j) = ((Q j).map (aeval fun i ↦ (M *ᵥ a) i).toRingHom).eval (a j))
    {B : Set (ι → ℝ)} (hB : Bornology.IsBounded B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 1 ≤ r →
      {x : (ι → ℤ) × ℕ | (fun i ↦ (x.1 i : ℝ)) ∈ r • B ∧ x.2.Prime ∧ r < x.2 ∧
          (∃ f ∈ I, eval x.1 f ≠ 0) ∧ (∀ f ∈ I, aeval (fun i ↦ (x.1 i : ZMod x.2)) f = 0) ∧
          ∀ j, eval x.1 (G j) = 0}.Finite ∧
      ({x : (ι → ℤ) × ℕ | (fun i ↦ (x.1 i : ℝ)) ∈ r • B ∧ x.2.Prime ∧ r < x.2 ∧
          (∃ f ∈ I, eval x.1 f ≠ 0) ∧ (∀ f ∈ I, aeval (fun i ↦ (x.1 i : ZMod x.2)) f = 0) ∧
          ∀ j, eval x.1 (G j) = 0}.ncard : ℝ) ≤ C * r ^ e := by
  classical
  obtain ⟨s, hs⟩ : I.FG := IsNoetherian.noetherian I
  choose cg hcg using fun g : MvPolynomial ι ℤ ↦ exists_card_primeFactors_eval_le g hB
  set B' := (M.map (Int.castRingHom ℝ)).mulVecLin '' B
  have hB' : Bornology.IsBounded B' :=
    hB.image (M.map (Int.castRingHom ℝ)).mulVecLin.toContinuousLinearMap
  obtain ⟨K, hK, hcount⟩ := hB'.exists_ncard_intCast_mem_smul_le
  set N := (∏ j, (Q j).natDegree) * ∑ g ∈ s, cg g
  refine ⟨K * N, by positivity, fun r hr ↦ ?_⟩
  have hW := (hB'.smul₀ r).finite_setOf_intCast_mem
  -- The values `b = M a`, the integer points `a ∈ r • B` over them, and the primes `p` for `a`.
  set E : (Fin e → ℤ) → Finset (ι → ℤ) := fun b ↦ (Fintype.piFinset fun j ↦
    ((Q j).map (aeval b).toRingHom).roots.toFinset).filter fun a ↦ (fun i ↦ (a i : ℝ)) ∈ r • B
  set P : (ι → ℤ) → Finset ℕ := fun a ↦
    s.biUnion fun g ↦ (eval a g).natAbs.primeFactors.filter fun p : ℕ ↦ r < p
  set F := hW.toFinset.biUnion fun b ↦ (E b).biUnion fun a ↦ (P a).image fun p ↦ (a, p)
  refine finite_and_ncard_le_of_subset (F := F) ?_ ?_
  · rintro ⟨a, p⟩ ⟨ha, hp, hrp, ⟨f, hfI, hf⟩, hY, hG0⟩
    -- Some generator `g` of `I` does not vanish at `a`, and `p` divides `g(a)`.
    obtain ⟨g, hgs, hg⟩ : ∃ g ∈ s, eval a g ≠ 0 := by
      by_contra! h
      rw [← hs] at hfI
      exact hf ((Ideal.span_le.mpr fun g hg ↦ RingHom.mem_ker.mpr (h g hg)) hfI)
    simp only [F, coe_biUnion, coe_image, Set.mem_iUnion]
    refine ⟨M *ᵥ a, hW.mem_toFinset.mpr (mulVec_mem_smul_image M ha), a,
      mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun j ↦ Multiset.mem_toFinset.mpr
        ((Polynomial.mem_roots (map_aeval_ne_zero (hQ j) _ (by simpa using hc j))).mpr
          (Polynomial.IsRoot.def.mpr ((hG a j).symm.trans (hG0 j)))), ha⟩,
      Set.mem_image_of_mem _ (mem_biUnion.mpr ⟨g, hgs, mem_filter.mpr
        ⟨mem_primeFactors_natAbs_eval hp hg (hY g (hs ▸ Ideal.subset_span hgs)), hrp⟩⟩)⟩
  · -- Each `b` has at most `∏ⱼ deg Qⱼ` points `a` over it, each with at most `∑_g c_g` primes.
    have hF : #F ≤ hW.toFinset.card * N := by
      refine card_biUnion_le.trans ((sum_le_sum fun b _ ↦ ?_).trans_eq (sum_const _))
      refine card_biUnion_le.trans ((sum_le_sum fun a ha ↦ card_image_le.trans
        (card_biUnion_le.trans (sum_le_sum fun g _ ↦ hcg g r hr a (mem_filter.mp ha).2))).trans ?_)
      rw [sum_const, smul_eq_mul]
      refine Nat.mul_le_mul_right _ ((card_filter_le _ _).trans ?_)
      rw [Fintype.card_piFinset]
      exact prod_le_prod fun j _ ↦ (Multiset.toFinset_card_le _).trans
        ((Polynomial.card_roots' _).trans Polynomial.natDegree_map_le)
    have hWcard : (hW.toFinset.card : ℝ) ≤ K * r ^ e := by
      rw [← Set.ncard_eq_toFinset_card _ hW]
      simpa only [Fintype.card_fin] using hcount r hr
    calc (#F : ℝ) ≤ hW.toFinset.card * N := by exact_mod_cast hF
      _ ≤ K * r ^ e * N := by gcongr
      _ = K * N * r ^ e := by ring

/-- The polynomial `Q(y; T)` evaluated at `y = M a` and `T = aⱼ` is a polynomial `H` evaluated at
the image `(aⱼ, M a)` of `a` under an integral matrix `M'`. -/
private theorem exists_eval_mulVec_eq [Fintype ι] {e : ℕ}
    (M : Matrix (Fin e) ι ℤ) (Q : Polynomial (MvPolynomial (Fin e) ℤ)) (j : ι) :
    ∃ (M' : Matrix (Option (Fin e)) ι ℤ) (H : MvPolynomial (Option (Fin e)) ℤ),
      (∀ a : ι → ℤ, eval (M' *ᵥ a) H = (Q.map (aeval fun i ↦ (M *ᵥ a) i).toRingHom).eval (a j)) ∧
      ∀ (a : ι → ℤ) (i : Fin e), (M' *ᵥ a) (some i) = (M *ᵥ a) i := by
  classical
  set M' : Matrix (Option (Fin e)) ι ℤ := Matrix.of fun o k ↦
    o.elim (if k = j then 1 else 0) fun i ↦ M i k
  set y : Fin e → MvPolynomial (Option (Fin e)) ℤ := fun i ↦ X (some i)
  refine ⟨M', Q.eval₂ (aeval y).toRingHom (X none), fun a ↦ ?_,
    fun a i ↦ by simp [M', Matrix.mulVec, dotProduct]⟩
  have h := aeval_eval₂_X y Q none (M' *ᵥ a)
  simp only [y, aeval_eq_eval, aeval_X] at h
  rw [h]
  simp [M', Matrix.mulVec, dotProduct]

/-- The pairs `(a, p)` with `a ∈ r • B`, `p > max(r, M₀)` prime and `Gᵢ(a) ≡ 0 mod p` for every
`i`, at which a given `Gⱼ = Qⱼ(L; xⱼ)` does not vanish, number `O(r ^ (e + 1))`, provided that
the primes `p > M₀` divide none of the leading coefficients `cᵢ`. -/
private theorem exists_finite_ncard_pairs_ne_zero_le [Fintype ι] {e : ℕ} (M : Matrix (Fin e) ι ℤ)
    (Q : ι → Polynomial (MvPolynomial (Fin e) ℤ)) (c : ι → ℤ)
    (hQ : ∀ j, (Q j).leadingCoeff = C (c j)) (G : ι → MvPolynomial ι ℤ)
    (hG : ∀ (S : Type) [CommRing S] (a : ι → ℤ) (j : ι), aeval (fun k ↦ (a k : S)) (G j) =
      ((Q j).map (aeval fun i ↦ ((M *ᵥ a) i : S)).toRingHom).eval (a j : S))
    (M₀ : ℕ) (hM₀ : ∀ q : ℕ, M₀ < q → ∀ i, (c i : ZMod q) ≠ 0) (j : ι)
    {B : Set (ι → ℝ)} (hB : Bornology.IsBounded B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 1 ≤ r →
      {x : (ι → ℤ) × ℕ | (fun i ↦ (x.1 i : ℝ)) ∈ r • B ∧ x.2.Prime ∧ r < x.2 ∧ M₀ < x.2 ∧
          (∀ i, aeval (fun k ↦ (x.1 k : ZMod x.2)) (G i) = 0) ∧ eval x.1 (G j) ≠ 0}.Finite ∧
      ({x : (ι → ℤ) × ℕ | (fun i ↦ (x.1 i : ℝ)) ∈ r • B ∧ x.2.Prime ∧ r < x.2 ∧ M₀ < x.2 ∧
          (∀ i, aeval (fun k ↦ (x.1 k : ZMod x.2)) (G i) = 0) ∧ eval x.1 (G j) ≠ 0}.ncard : ℝ) ≤
        C * r ^ (e + 1) := by
  classical
  obtain ⟨R, hR0, hR⟩ := hB.exists_pos_norm_le
  obtain ⟨M', H, hH, hM'⟩ := exists_eval_mulVec_eq M (Q j) j
  set B' := (M'.map (Int.castRingHom ℝ)).mulVecLin '' B
  have hB' : Bornology.IsBounded B' :=
    hB.image (M'.map (Int.castRingHom ℝ)).mulVecLin.toContinuousLinearMap
  obtain ⟨K, hK, hcount⟩ := hB'.exists_ncard_intCast_mem_smul_le
  obtain ⟨cH, hcH⟩ := exists_card_primeFactors_eval_le H hB'
  set N := cH * ∏ i, (Q i).natDegree * (⌊2 * R⌋₊ + 2)
  refine ⟨K * N, by positivity, fun r hr ↦ ?_⟩
  have hW := (hB'.smul₀ r).finite_setOf_intCast_mem
  -- The values `w = M' a = (aⱼ, M a)`, the primes `p` dividing `Gⱼ(a) = H(w)`, and the points `a`
  -- whose coordinates are roots of the `Qᵢ(M a; T)` modulo `p`.
  set P : (Option (Fin e) → ℤ) → Finset ℕ := fun w ↦
    (eval w H).natAbs.primeFactors.filter fun p : ℕ ↦ r < p ∧ M₀ < p
  set Fib : (Option (Fin e) → ℤ) → ℕ → Finset (ι → ℤ) := fun w p ↦
    Fintype.piFinset fun i ↦ {s ∈ Icc (-⌊r * R⌋) ⌊r * R⌋ |
      ((Q i).map (aeval fun l ↦ (w (some l) : ZMod p)).toRingHom).eval ((s : ℤ) : ZMod p) = 0}
  set F := hW.toFinset.biUnion fun w ↦ (P w).biUnion fun p ↦ (Fib w p).image fun a ↦ (a, p)
  refine finite_and_ncard_le_of_subset (F := F) ?_ ?_
  · rintro ⟨a, p⟩ ⟨ha, hp, hrp, hMp, hY, hGj⟩
    have hHG : eval (M' *ᵥ a) H = eval a (G j) := by
      rw [hH]
      simpa using (hG ℤ a j).symm
    simp only [F, coe_biUnion, coe_image, Set.mem_iUnion]
    refine ⟨M' *ᵥ a, hW.mem_toFinset.mpr (mulVec_mem_smul_image M' ha), p,
      mem_filter.mpr ⟨hHG ▸ mem_primeFactors_natAbs_eval hp hGj (hY j), hrp, hMp⟩,
      Set.mem_image_of_mem _ (Fintype.mem_piFinset.mpr fun i ↦
        mem_filter.mpr ⟨mem_Icc_floor_of_mem_smul hR (zero_le_one.trans hr) ha i, ?_⟩)⟩
    simpa only [hM', ← hG] using hY i
  · -- Each `w` has at most `cH` primes `p`, and each `(w, p)` at most `∏ᵢ deg Qᵢ (⌊2 R⌋ + 2)`
    -- points `a`.
    have hF : #F ≤ hW.toFinset.card * N := by
      refine card_biUnion_le.trans ((sum_le_sum fun w hw ↦ ?_).trans_eq (sum_const _))
      refine card_biUnion_le.trans ((sum_le_sum (g := fun _ ↦ ∏ i, (Q i).natDegree *
        (⌊2 * R⌋₊ + 2)) fun p hp ↦ card_image_le.trans ?_).trans ?_)
      · obtain ⟨hp, hrp, hMp⟩ := mem_filter.mp hp
        have := Fact.mk (Nat.prime_of_mem_primeFactors hp)
        exact card_piFinset_filter_eval_eq_zero_le Q c hQ (hM₀ p hMp) _ hR0.le hr hrp
      · rw [sum_const, smul_eq_mul]
        exact Nat.mul_le_mul_right _ ((card_le_card (monotone_filter_right _ fun _ _ h ↦ h.1)).trans
          (hcH r hr w (hW.mem_toFinset.mp hw)))
    have hWcard : (hW.toFinset.card : ℝ) ≤ K * r ^ (e + 1) := by
      rw [← Set.ncard_eq_toFinset_card _ hW]
      simpa only [Fintype.card_option, Fintype.card_fin] using hcount r hr
    calc (#F : ℝ) ≤ hW.toFinset.card * N := by exact_mod_cast hF
      _ ≤ K * r ^ (e + 1) * N := by gcongr
      _ = K * N * r ^ (e + 1) := by ring

/-- A set covered by `T₁`, `T₂` and the `T₃ j`, of sizes at most `C₁`, `C₂ r ^ e` and
`C₃ j r ^ (e + 1)`, is finite with at most `(C₁ + C₂ + ∑ⱼ C₃ j) r ^ (d + 1)` elements when `r ≥ 1`
and `e ≤ d`. -/
private theorem finite_and_ncard_le_of_subset_union [Fintype ι] {α : Type*} {S T₁ T₂ : Set α}
    {T₃ : ι → Set α} (hS : S ⊆ T₁ ∪ T₂ ∪ ⋃ j ∈ (univ : Finset ι), T₃ j) {C₁ C₂ r : ℝ}
    {C₃ : ι → ℝ} {e d : ℕ} (hed : e ≤ d) (hr : 1 ≤ r) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hC₃ : ∀ j, 0 ≤ C₃ j) (h₁ : T₁.Finite ∧ (T₁.ncard : ℝ) ≤ C₁)
    (h₂ : T₂.Finite ∧ (T₂.ncard : ℝ) ≤ C₂ * r ^ e)
    (h₃ : ∀ j, (T₃ j).Finite ∧ ((T₃ j).ncard : ℝ) ≤ C₃ j * r ^ (e + 1)) :
    S.Finite ∧ (S.ncard : ℝ) ≤ (C₁ + C₂ + ∑ j, C₃ j) * r ^ (d + 1) := by
  have hfin₃ := Set.Finite.biUnion (univ : Finset ι).finite_toSet fun j _ ↦ (h₃ j).1
  have hfin := (h₁.1.union h₂.1).union hfin₃
  refine ⟨hfin.subset hS, ?_⟩
  calc (S.ncard : ℝ) ≤ ((T₁ ∪ T₂ ∪ ⋃ j ∈ (univ : Finset ι), T₃ j).ncard : ℝ) := by
        exact_mod_cast Set.ncard_le_ncard hS hfin
    _ ≤ C₁ + C₂ * r ^ e + ∑ j, C₃ j * r ^ (e + 1) := by
        refine (Nat.cast_le.mpr ((Set.ncard_union_le _ _).trans (Nat.add_le_add
          (Set.ncard_union_le _ _) ((univ : Finset ι).set_ncard_biUnion_le _)))).trans ?_
        push_cast
        gcongr with j
        · exact h₁.2
        · exact h₂.2
        · exact (h₃ j).2
    _ ≤ C₁ * r ^ (d + 1) + C₂ * r ^ (d + 1) + ∑ j, C₃ j * r ^ (d + 1) :=
        add_le_add (add_le_add (le_mul_of_one_le_right hC₁ (one_le_pow₀ hr))
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr (by omega)) hC₂))
          (sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr (by omega)) (hC₃ j))
    _ = (C₁ + C₂ + ∑ j, C₃ j) * r ^ (d + 1) := by rw [add_mul, add_mul, sum_mul]

/-- **The geometric sieve for large primes.** Let `I` be an ideal of `ℤ[ι]` such that the generic
fibre `ℚ[ι] ⧸ I ℚ[ι]` of `Y = Spec (ℤ[ι] ⧸ I)` has Krull dimension at most `d`, and let
`B ⊆ ℝ^ι` be bounded. There is a constant `C` such that for every `r ≥ 1` the pairs `(a, p)` with
`a ∈ r • B ∩ ℤ^ι` not in `Y(ℤ)`, `p > r` prime and `a mod p ∈ Y(𝔽_p)` are finite in number, and
number at most `C · r ^ (d + 1)`. -/
theorem exists_finite_and_ncard_pairs_large_prime_le_of_ringKrullDim_map_le [Finite ι]
    (I : Ideal (MvPolynomial ι ℤ)) {d : ℕ}
    (hd : ringKrullDim (MvPolynomial ι ℚ ⧸ I.map (map (Int.castRingHom ℚ))) ≤ d)
    {B : Set (ι → ℝ)} (hB : Bornology.IsBounded B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 1 ≤ r →
      {x : (ι → ℤ) × ℕ | (fun i ↦ (x.1 i : ℝ)) ∈ r • B ∧ x.2.Prime ∧ r < x.2 ∧
          (∃ f ∈ I, eval x.1 f ≠ 0) ∧
          ∀ f ∈ I, aeval (fun i ↦ (x.1 i : ZMod x.2)) f = 0}.Finite ∧
      ({x : (ι → ℤ) × ℕ | (fun i ↦ (x.1 i : ℝ)) ∈ r • B ∧ x.2.Prime ∧ r < x.2 ∧
          (∃ f ∈ I, eval x.1 f ≠ 0) ∧
          ∀ f ∈ I, aeval (fun i ↦ (x.1 i : ZMod x.2)) f = 0}.ncard : ℝ) ≤ C * r ^ (d + 1) := by
  classical
  let := Fintype.ofFinite ι
  obtain ⟨e, M, Q, c, n, hed, hc, hQ, hn, hnG⟩ := exists_leadingCoeff_eq_C_mul_eval₂_mem I hd
  set G : ι → MvPolynomial ι ℤ := fun j ↦
    (Q j).eval₂ (aeval fun i ↦ ∑ k, C (M i k) * X k).toRingHom (X j)
  have hG (S : Type) [CommRing S] (a : ι → ℤ) (j : ι) : aeval (fun k ↦ (a k : S)) (G j) =
      ((Q j).map (aeval fun i ↦ ((M *ᵥ a) i : S)).toRingHom).eval (a j : S) := by
    simp only [G, aeval_eval₂_X, aeval_sum_C_mul_X]
  obtain ⟨M₀, hM₀⟩ := ZMod.exists_forall_intCast_ne_zero (c := Sum.elim c n)
    (by rintro (j | j) <;> simp [hc, hn])
  obtain ⟨C₁, hC₁, h₁⟩ := exists_finite_ncard_pairs_le_of_le hB M₀
  obtain ⟨C₂, hC₂, h₂⟩ := exists_finite_ncard_pairs_forall_eq_zero_le I M Q c hc hQ G
    (fun a j ↦ by simpa using hG ℤ a j) hB
  choose C₃ hC₃ h₃ using fun j ↦ exists_finite_ncard_pairs_ne_zero_le M Q c hQ G hG M₀
    (fun q hq i ↦ hM₀ q hq (.inl i)) j hB
  refine ⟨C₁ + C₂ + ∑ j, C₃ j, add_nonneg (add_nonneg hC₁ hC₂) (sum_nonneg fun j _ ↦ hC₃ j),
    fun r hr ↦ finite_and_ncard_le_of_subset_union ?_ hed hr hC₁ hC₂ hC₃ (h₁ r hr) (h₂ r hr)
      fun j ↦ h₃ j r hr⟩
  -- Split the pairs by whether `p ≤ M₀`, and otherwise by which `Gⱼ` do not vanish at `a`.
  rintro ⟨a, p⟩ ⟨ha, hp, hrp, hYZ, hY⟩
  rcases le_or_gt p M₀ with hpM | hpM
  · exact .inl (.inl ⟨ha, hrp, hpM⟩)
  by_cases h0 : ∀ j, eval a (G j) = 0
  · exact .inl (.inr ⟨ha, hp, hrp, hYZ, hY, h0⟩)
  push Not at h0
  obtain ⟨j, hj⟩ := h0
  -- Since `p` divides no `nᵢ`, every `Gᵢ` vanishes at `a mod p`.
  have := Fact.mk hp
  refine .inr (Set.mem_biUnion (mem_univ j) ⟨ha, hp, hrp, hpM, fun i ↦ ?_, hj⟩)
  have h := hY _ (hnG i)
  rw [map_mul, aeval_C, algebraMap_int_eq, eq_intCast] at h
  exact (mul_eq_zero.mp h).resolve_left (hM₀ p hpM (.inr i))

/-- **The geometric sieve for large primes**, for `Y = Spec (ℤ[ι] ⧸ I)` of Krull dimension at most
`d + 1`, that is, of codimension at least `n - d` in `𝔸ⁿ_ℤ` for `ι` of cardinality `n`. For
bounded `B ⊆ ℝ^ι` there is a constant `C` such that for every `r ≥ 1` the pairs `(a, p)` with
`a ∈ r • B ∩ ℤ^ι` not in `Y(ℤ)`, `p > r` prime and `a mod p ∈ Y(𝔽_p)` are finite in number, and
number at most `C · r ^ (d + 1)`. -/
theorem exists_finite_and_ncard_pairs_large_prime_le [Finite ι] (I : Ideal (MvPolynomial ι ℤ))
    {d : ℕ} (hd : ringKrullDim (MvPolynomial ι ℤ ⧸ I) ≤ d + 1)
    {B : Set (ι → ℝ)} (hB : Bornology.IsBounded B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 1 ≤ r →
      {x : (ι → ℤ) × ℕ | (fun i ↦ (x.1 i : ℝ)) ∈ r • B ∧ x.2.Prime ∧ r < x.2 ∧
          (∃ f ∈ I, eval x.1 f ≠ 0) ∧
          ∀ f ∈ I, aeval (fun i ↦ (x.1 i : ZMod x.2)) f = 0}.Finite ∧
      ({x : (ι → ℤ) × ℕ | (fun i ↦ (x.1 i : ℝ)) ∈ r • B ∧ x.2.Prime ∧ r < x.2 ∧
          (∃ f ∈ I, eval x.1 f ≠ 0) ∧
          ∀ f ∈ I, aeval (fun i ↦ (x.1 i : ZMod x.2)) f = 0}.ncard : ℝ) ≤ C * r ^ (d + 1) :=
  exists_finite_and_ncard_pairs_large_prime_le_of_ringKrullDim_map_le I
    (ringKrullDim_quotient_map_map_intCastRingHom_le I hd) hB

/-- **The geometric sieve for large primes, counting points.** Let `Y = Spec (ℤ[ι] ⧸ I)` have Krull
dimension at most `d + 1`, and let `B ⊆ ℝ^ι` be bounded. There is a constant `C` such that for
every `r ≥ 1` the points `a ∈ r • B ∩ ℤ^ι` not in `Y(ℤ)` that reduce into `Y(𝔽_p)` for at least
one prime `p > r` are finite in number, and number at most `C · r ^ (d + 1)`. -/
theorem exists_finite_and_ncard_exists_large_prime_le [Finite ι] (I : Ideal (MvPolynomial ι ℤ))
    {d : ℕ} (hd : ringKrullDim (MvPolynomial ι ℤ ⧸ I) ≤ d + 1)
    {B : Set (ι → ℝ)} (hB : Bornology.IsBounded B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 1 ≤ r →
      {a : ι → ℤ | (fun i ↦ (a i : ℝ)) ∈ r • B ∧ (∃ f ∈ I, eval a f ≠ 0) ∧
          ∃ p : ℕ, p.Prime ∧ r < p ∧ ∀ f ∈ I, aeval (fun i ↦ (a i : ZMod p)) f = 0}.Finite ∧
      ({a : ι → ℤ | (fun i ↦ (a i : ℝ)) ∈ r • B ∧ (∃ f ∈ I, eval a f ≠ 0) ∧
          ∃ p : ℕ, p.Prime ∧ r < p ∧ ∀ f ∈ I, aeval (fun i ↦ (a i : ZMod p)) f = 0}.ncard : ℝ) ≤
        C * r ^ (d + 1) := by
  obtain ⟨C, hC, h⟩ := exists_finite_and_ncard_pairs_large_prime_le I hd hB
  refine ⟨C, hC, fun r hr ↦ ?_⟩
  obtain ⟨hfin, hcard⟩ := h r hr
  -- Every such point is the first coordinate of a counted pair.
  have hsub : {a : ι → ℤ | (fun i ↦ (a i : ℝ)) ∈ r • B ∧ (∃ f ∈ I, eval a f ≠ 0) ∧
      ∃ p : ℕ, p.Prime ∧ r < p ∧ ∀ f ∈ I, aeval (fun i ↦ (a i : ZMod p)) f = 0} ⊆
      Prod.fst '' {x : (ι → ℤ) × ℕ | (fun i ↦ (x.1 i : ℝ)) ∈ r • B ∧ x.2.Prime ∧ r < x.2 ∧
        (∃ f ∈ I, eval x.1 f ≠ 0) ∧ ∀ f ∈ I, aeval (fun i ↦ (x.1 i : ZMod x.2)) f = 0} := by
    rintro a ⟨ha, hYZ, p, hp, hrp, hY⟩
    exact ⟨(a, p), ⟨ha, hp, hrp, hYZ, hY⟩, rfl⟩
  refine ⟨(hfin.image Prod.fst).subset hsub, (Nat.cast_le.mpr ?_).trans hcard⟩
  exact (Set.ncard_le_ncard hsub (hfin.image Prod.fst)).trans (Set.ncard_image_le hfin)

end TauCeti.GeometricSieve
