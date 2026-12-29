/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.Frobenius.Contraction
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.TypeOne.HighestWeight
import TauCeti.QuantumGroups.Frobenius.SerreRelation
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.DividedPowerCommutation
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.TypeOne.DividedPower
import TauCeti.QuantumGroups.QuantumInteger.Laurent.Lucas

/-!
# Simple modules with highest weight in the modified weight lattice

Let `k` be a field over `ℤ[v, v⁻¹]` in which the image `ζ` of `v` has `ζ²` of order `L`, with
`L = 0` if `ζ` is not a root of unity. Let `U_k` be the specialized integral form of the quantized
enveloping algebra of a Cartan datum `D`. Let `ℓᵢ` be the order of `ζ^(2 dᵢ)`, where `dᵢ` is the
symmetrizer, so that `ℓᵢ = 0` if `L = 0`, and let `X*` be the modified weight lattice: the weights
`λ` with `ℓᵢ ∣ ⟨λ, hᵢ⟩` for every `i`.

Let `M` be a simple type-1 `U_k`-module with a highest-weight vector `m` of weight `λ ∈ X*`. This
file proves that the divided powers `Eᵢ^(n)` and `Fᵢ^(n)` act by `0` on `M` unless `ℓᵢ ∣ n`, and
that all weights of `M` lie in `X*`. So the Frobenius contraction of `M` is `M` itself, and only the
operators `Eᵢ^(ℓᵢ n)` and `Fᵢ^(ℓᵢ n)` can act nontrivially. All this includes the case `L = 0`, in
which these operators are the identity. If `L > 0`, they satisfy the relations of the modified
datum, by the results of `TauCeti.QuantumGroups.Frobenius.Contraction`.

Lusztig proves the vanishing under conditions on the orders `ℓᵢ`, from the higher order quantum
Serre relations. Those conditions are not needed here, and the Cartan datum is arbitrary.

The proof considers the vectors `x` obtained from `m` by the operators `Fⱼ^(ℓⱼ b)`, and uses
induction on the sum of the `b`. By the commutation relations and the quantum Lucas theorem, all
`Eⱼ^(n)` with `n > 0` kill `Fᵢ^(r) x` if `ℓᵢ ∤ r`. The weight of `Fᵢ^(r) x` is not `λ`, so it is
zero.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.IsHighestWeightVector.dividedE_smul_eq_zero_of_not_dvd`,
  `TauCeti.QuantizedEnvelopingAlgebra.IsHighestWeightVector.dividedF_smul_eq_zero_of_not_dvd`:
  `Eᵢ^(n)` and `Fᵢ^(n)` act by `0` unless `ℓᵢ ∣ n`.
* `TauCeti.QuantizedEnvelopingAlgebra.IsHighestWeightVector.mem_modifiedWeightLattice`: the weights
  lie in `X*`.
* `TauCeti.QuantizedEnvelopingAlgebra.IsHighestWeightVector.contraction_eq_top`: the Frobenius
  contraction of `M` is `M`.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  §35.2, for the statement under conditions on the orders `ℓᵢ`.
-/

public section

open LaurentPolynomial Finset
open scoped TensorProduct

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι] {D : CartanDatum ι X Y}
  {k : Type*} [Field k] [Algebra ℤ[T;T⁻¹] k] {L : ℕ}
  {M : Type*} [AddCommGroup M] [Module k M] [Module (IntegralFormBaseChange D k) M]

/-! ### The vectors obtained by the operators `Fⱼ^(ℓⱼ b)` -/

/-- `x` is obtained from `m` by operators `Fⱼ^(ℓⱼ b)` with `b > 0`, and `N` is the sum of the `b`.
-/
private inductive IsWord (D : CartanDatum ι X Y) (k : Type*) [Field k] [Algebra ℤ[T;T⁻¹] k] (L : ℕ)
    {M : Type*} [AddCommGroup M] [Module (IntegralFormBaseChange D k) M] (m : M) : ℕ → M → Prop
  | nil : IsWord D k L m 0 m
  | cons {N : ℕ} {x : M} (hx : IsWord D k L m N x) (i : ι) {b : ℕ} (hb : 0 < b) :
      IsWord D k L m (N + b) (specializedDividedF D k i (D.frobeniusOrder L i * b) • x)

/-- The span of the words of sum less than `N`. -/
private def wordSpan (D : CartanDatum ι X Y) (k : Type*) [Field k] [Algebra ℤ[T;T⁻¹] k] (L : ℕ)
    {M : Type*} [AddCommGroup M] [Module k M] [Module (IntegralFormBaseChange D k) M] (m : M)
    (N : ℕ) : Submodule k M :=
  Submodule.span k {x | ∃ N' < N, IsWord D k L m N' x}

/-- `x` is killed by `Eᵢ^(n)` and `Fᵢ^(n)` unless `ℓᵢ ∣ n`. -/
private def IsKilled (D : CartanDatum ι X Y) (k : Type*) [Field k] [Algebra ℤ[T;T⁻¹] k] (L : ℕ)
    {M : Type*} [AddCommGroup M] [Module (IntegralFormBaseChange D k) M] (x : M) : Prop :=
  ∀ i n, ¬ D.frobeniusOrder L i ∣ n →
    specializedDividedE D k i n • x = 0 ∧ specializedDividedF D k i n • x = 0

variable [IsScalarTower k (IntegralFormBaseChange D k) M]

/-- An operator that maps the words of sum less than `N` into a subspace maps their span into it. -/
private theorem smul_mem_of_mem_wordSpan {m : M} {N : ℕ} {P : Submodule k M}
    {u : IntegralFormBaseChange D k} (hu : ∀ N' < N, ∀ x, IsWord D k L m N' x → u • x ∈ P) {x : M}
    (hx : x ∈ wordSpan D k L m N) : u • x ∈ P := by
  have : wordSpan D k L m N ≤ P.comap (Algebra.lsmul k k M u) :=
    Submodule.span_le.2 fun x ⟨N', hN', hx⟩ => hu N' hN' x hx
  exact this hx

/-- If `ℓᵢ ∤ r`, then `Fᵢ^(r)` kills the span of the words of sum less than `N` when it kills these
words. -/
private theorem dividedF_smul_eq_zero_of_mem_wordSpan {m : M} {N : ℕ}
    (ih : ∀ N' < N, ∀ y, IsWord D k L m N' y → IsKilled D k L y) {i : ι} {r : ℕ}
    (hr : ¬ D.frobeniusOrder L i ∣ r) {x : M} (hx : x ∈ wordSpan D k L m N) :
    specializedDividedF D k i r • x = 0 :=
  (Submodule.mem_bot k).1 (smul_mem_of_mem_wordSpan
    (fun N' hN' y hy => (Submodule.mem_bot k).2 (ih N' hN' y hy i r hr).2) hx)

/-- The operator `Fᵢ^(ℓᵢ b')`, `b' ≤ b`, raises the bound on the sums by at most `b`. -/
private theorem dividedF_smul_mem_wordSpan {m : M} {N b b' : ℕ} (hb : b' ≤ b) (i : ι) {z : M}
    (hz : z ∈ wordSpan D k L m N) :
    specializedDividedF D k i (D.frobeniusOrder L i * b') • z ∈ wordSpan D k L m (N + b) := by
  refine smul_mem_of_mem_wordSpan (fun N' hN' x hx => Submodule.subset_span ?_) hz
  obtain rfl | hb0 := Nat.eq_zero_or_pos b'
  · rw [mul_zero, specializedDividedF_zero, one_smul]
    exact ⟨N', by omega, hx⟩
  · exact ⟨N' + b', by omega, hx.cons i hb0⟩

variable {w : X → Submodule k M} {lam : X} {m : M}

/-- The weight of a word is in `X*`, and it is `λ` minus a sum of simple roots. -/
private theorem IsWord.exists_mem (h : SatisfiesWeightLaws D M w) (hm : m ∈ w lam)
    (hlam : lam ∈ D.modifiedWeightLattice L) {N : ℕ} {x : M} (hx : IsWord D k L m N x) :
    ∃ c : ι →₀ ℕ, lam - Finsupp.linearCombination ℕ D.root c ∈ D.modifiedWeightLattice L ∧
      x ∈ w (lam - Finsupp.linearCombination ℕ D.root c) := by
  induction hx with
  | nil => exact ⟨0, by simpa using hlam, by simpa using hm⟩
  | @cons _ _ _ i b _ ih =>
    obtain ⟨c, hc, hxc⟩ := ih
    refine ⟨c + Finsupp.single i (D.frobeniusOrder L i * b), ?_⟩
    rw [map_add, Finsupp.linearCombination_single, ← sub_sub]
    refine ⟨sub_mem hc ?_, h.dividedF_smul_mem hxc i _⟩
    rw [mul_comm, mul_smul]
    exact nsmul_mem (D.frobeniusOrder_nsmul_root_mem_modifiedWeightLattice L i) b

/-! ### The operators `Eᵢ^(n)` on a word -/

/-- The step for `Eᵢ^(n)`, `ℓᵢ ∤ n`, on a word `Fᵢ^(ℓᵢ b) y`: it is zero. -/
private theorem IsKilled.dividedE_smul_dividedF_mul_smul_eq_zero {y : M} (hyk : IsKilled D k L y)
    (h : SatisfiesWeightLaws D M w) {μ : X} (hμ : y ∈ w μ) {N : ℕ}
    (ih : ∀ N' < N, ∀ z, IsWord D k L m N' z → IsKilled D k L z) {i : ι}
    (hyE : ∀ a, 0 < D.frobeniusOrder L i * a →
      specializedDividedE D k i (D.frobeniusOrder L i * a) • y ∈ wordSpan D k L m N) {n : ℕ}
    (hn : ¬ D.frobeniusOrder L i ∣ n) (b : ℕ) :
    specializedDividedE D k i n • specializedDividedF D k i (D.frobeniusOrder L i * b) • y = 0 := by
  rw [h.dividedE_smul_dividedF_smul hμ]
  refine sum_eq_zero fun t ht => ?_
  have ht' : t ≤ n ∧ t ≤ D.frobeniusOrder L i * b := by
    rw [mem_range] at ht
    omega
  by_cases h1 : D.frobeniusOrder L i ∣ n - t
  swap
  · rw [(hyk i _ h1).1, smul_zero, smul_zero]
  have h2 : ¬ D.frobeniusOrder L i ∣ D.frobeniusOrder L i * b - t := fun h2 =>
    hn ((Nat.dvd_sub_iff_left ht'.1 ((Nat.dvd_sub_iff_right ht'.2 (dvd_mul_right _ _)).1 h2)).1 h1)
  obtain h0 | h0 := Nat.eq_zero_or_pos (n - t)
  · rw [h0, specializedDividedE_zero, one_smul, (hyk i _ h2).2, smul_zero]
  · obtain ⟨a, ha⟩ := h1
    rw [ha] at h0 ⊢
    rw [dividedF_smul_eq_zero_of_mem_wordSpan ih h2 (hyE a h0), smul_zero]

/-- The step for `Eᵢ^(ℓᵢ a)`, `ℓᵢ a > 0`, on a word `Fᵢ^(ℓᵢ b) y`: it lowers the sum. -/
private theorem IsWord.dividedE_mul_smul_dividedF_mul_smul_mem
    (hζ : IsPrimitiveRoot (laurentParameter k ^ 2) L) (h : SatisfiesWeightLaws D M w) {N : ℕ}
    {y : M} (hy : IsWord D k L m N y) {ν : D.modifiedWeightLattice L} (hν : y ∈ w ν) {i : ι}
    (hyE : ∀ a, 0 < D.frobeniusOrder L i * a →
      specializedDividedE D k i (D.frobeniusOrder L i * a) • y ∈ wordSpan D k L m N) {a b : ℕ}
    (ha : 0 < D.frobeniusOrder L i * a) (hb : 0 < b) :
    specializedDividedE D k i (D.frobeniusOrder L i * a) •
      specializedDividedF D k i (D.frobeniusOrder L i * b) • y ∈ wordSpan D k L m (N + b) := by
  have hl : 0 < D.frobeniusOrder L i := Nat.pos_of_ne_zero (left_ne_zero_of_mul ha.ne')
  have ha' : 0 < a := Nat.pos_of_ne_zero (right_ne_zero_of_mul ha.ne')
  have hL : 0 < L := Nat.pos_of_ne_zero fun h0 => hl.ne' (by simp [h0, D.frobeniusOrder_def])
  rw [h.dividedE_mul_smul_dividedF_mul_smul hL hζ hν]
  refine sum_mem fun t ht => Submodule.smul_mem _ _ ?_
  have ht' : t ≤ a ∧ t ≤ b := by
    rw [mem_range] at ht
    omega
  obtain rfl | hta := ht'.1.eq_or_lt
  · rw [Nat.sub_self, mul_zero, specializedDividedE_zero, one_smul]
    refine Submodule.subset_span ?_
    obtain hb0 | hb0 := Nat.eq_zero_or_pos (b - t)
    · rw [hb0, mul_zero, specializedDividedF_zero, one_smul]
      exact ⟨N, by omega, hy⟩
    · exact ⟨N + (b - t), by omega, hy.cons i hb0⟩
  · exact dividedF_smul_mem_wordSpan (Nat.sub_le _ _) i
      (hyE _ (Nat.mul_pos hl (Nat.sub_pos_of_lt hta)))

/-- The operators `Eᵢ^(n)` on a word of sum `N`, when the words of smaller sum are killed by the
`Eᵢ^(n)` and `Fᵢ^(n)` with `ℓᵢ ∤ n`: they are zero if `ℓᵢ ∤ n`, and lower the sum if `ℓᵢ ∣ n` and
`n > 0`. -/
private theorem IsWord.dividedE_smul
    (hζ : IsPrimitiveRoot (laurentParameter k ^ 2) L) (h : SatisfiesWeightLaws D M w)
    (hm : IsHighestWeightVector D w lam m) (hlam : lam ∈ D.modifiedWeightLattice L) {N : ℕ} {x : M}
    (hx : IsWord D k L m N x) (ih : ∀ N' < N, ∀ y, IsWord D k L m N' y → IsKilled D k L y) (i : ι) :
    (∀ n, ¬ D.frobeniusOrder L i ∣ n → specializedDividedE D k i n • x = 0) ∧
      ∀ a, 0 < D.frobeniusOrder L i * a → specializedDividedE D k i (D.frobeniusOrder L i * a) • x ∈
        wordSpan D k L m N := by
  induction hx with
  | nil =>
    have hE0 {n : ℕ} (hn : n ≠ 0) : specializedDividedE D k i n • m = 0 := by
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      exact hm.dividedE_succ_smul i n
    refine ⟨fun n hn => hE0 (fun h0 => hn (h0 ▸ dvd_zero _)), fun a ha => ?_⟩
    rw [hE0 ha.ne']
    exact zero_mem _
  | @cons N y hy j b hb ihy =>
    have hyk := ih N (by omega) y hy
    have ih' : ∀ N' < N, ∀ z, IsWord D k L m N' z → IsKilled D k L z :=
      fun N' hN' => ih N' (by omega)
    obtain ⟨-, hyE⟩ := ihy ih'
    obtain rfl | hij := eq_or_ne i j
    · obtain ⟨c, hc, hyc⟩ := hy.exists_mem h hm.mem hlam
      exact ⟨fun n hn => hyk.dividedE_smul_dividedF_mul_smul_eq_zero h hyc ih' hyE hn b,
        fun a ha => hy.dividedE_mul_smul_dividedF_mul_smul_mem hζ h (ν := ⟨_, hc⟩) hyc hyE ha hb⟩
    · refine ⟨fun n hn => ?_, fun a ha => ?_⟩
      · rw [← mul_smul, (commute_specializedDividedE_specializedDividedF hij _ _).eq, mul_smul,
          (hyk i n hn).1, smul_zero]
      · rw [← mul_smul, (commute_specializedDividedE_specializedDividedF hij _ _).eq, mul_smul]
        exact dividedF_smul_mem_wordSpan le_rfl j (hyE a ha)

/-! ### The operators `Fᵢ^(r)` on a word -/

/-- If `ℓᵢ ∤ r`, then `Eᵢ^(n)`, `n > 0`, kills `Fᵢ^(r) x`, where `x` has weight in `X*`, is killed
by the `Eᵢ^(n)` with `ℓᵢ ∤ n` and by the `Fᵢ^(r')` with `r' < r` and `ℓᵢ ∤ r'`, and the vectors
`Eᵢ^(ℓᵢ a) x`, `a > 0`, are killed by the `Fᵢ^(r')` with `ℓᵢ ∤ r'`. -/
private theorem SatisfiesWeightLaws.dividedE_smul_dividedF_smul_eq_zero
    (hζ : IsPrimitiveRoot (laurentParameter k ^ 2) L) (h : SatisfiesWeightLaws D M w) {μ : X}
    (hμ : μ ∈ D.modifiedWeightLattice L) {x : M} (hx : x ∈ w μ) {i : ι}
    (hE : ∀ n, ¬ D.frobeniusOrder L i ∣ n → specializedDividedE D k i n • x = 0)
    (hFE : ∀ n, 0 < n → D.frobeniusOrder L i ∣ n → ∀ r, ¬ D.frobeniusOrder L i ∣ r →
      specializedDividedF D k i r • specializedDividedE D k i n • x = 0) {r : ℕ}
    (hF : ∀ r' < r, ¬ D.frobeniusOrder L i ∣ r' → specializedDividedF D k i r' • x = 0)
    (hr : ¬ D.frobeniusOrder L i ∣ r) {n : ℕ} (hn : 0 < n) :
    specializedDividedE D k i n • specializedDividedF D k i r • x = 0 := by
  rw [h.dividedE_smul_dividedF_smul hx]
  refine sum_eq_zero fun t ht => ?_
  have ht' : t ≤ n ∧ t ≤ r := by
    rw [mem_range] at ht
    omega
  by_cases h2 : D.frobeniusOrder L i ∣ n - t
  swap
  · rw [hE _ h2, smul_zero, smul_zero]
  by_cases h1 : D.frobeniusOrder L i ∣ r - t
  · -- the coefficient is zero by the quantum Lucas theorem
    have h3 : ¬ D.frobeniusOrder L i ∣ t := fun h3 => hr ((Nat.dvd_sub_iff_left ht'.2 h3).1 h1)
    have h4 : (D.frobeniusOrder L i : ℤ) ∣ D.pairing μ (D.coroot i) + n - r := by
      have h5 := dvd_sub (Int.natCast_dvd_natCast.2 h2) (Int.natCast_dvd_natCast.2 h1)
      rw [Nat.cast_sub ht'.1, Nat.cast_sub ht'.2, sub_sub_sub_cancel_right] at h5
      rw [add_sub_assoc]
      exact dvd_add ((D.mem_modifiedWeightLattice_iff L _).1 hμ i) h5
    rw [laurentEval_signedLaurentQuantumBinomial_eq_zero_of_dvd_of_not_dvd
      (by simpa using isPrimitiveRoot_laurentParameter_pow_symmetrizer_sq (D := D) hζ i) h4 h3,
      zero_smul]
  · obtain h5 | h5 := Nat.eq_zero_or_pos (n - t)
    · rw [h5, specializedDividedE_zero, one_smul, hF (r - t) (by omega) h1, smul_zero]
    · rw [hFE _ h5 h2 _ h1, smul_zero]

variable [DecidableEq X] {G : InternalGrading k M X} [IsSimpleModule (IntegralFormBaseChange D k) M]

/-- In a simple module, a word is killed by the `Fᵢ^(r)` with `ℓᵢ ∤ r` if the words of smaller sum
are killed by the `Eᵢ^(n)` and `Fᵢ^(n)` with `ℓᵢ ∤ n`. -/
private theorem IsWord.dividedF_smul_eq_zero
    (hζ : IsPrimitiveRoot (laurentParameter k ^ 2) L) (h : SatisfiesWeightLaws D M G.piece)
    (hm : IsHighestWeightVector D G.piece lam m) (hlam : lam ∈ D.modifiedWeightLattice L) {N : ℕ}
    {x : M} (hx : IsWord D k L m N x)
    (ih : ∀ N' < N, ∀ y, IsWord D k L m N' y → IsKilled D k L y) (i : ι) {r : ℕ}
    (hr : ¬ D.frobeniusOrder L i ∣ r) : specializedDividedF D k i r • x = 0 := by
  have hE (j : ι) := hx.dividedE_smul hζ h hm hlam ih j
  have hFE (j : ι) {n : ℕ} (hn : 0 < n) (hjn : D.frobeniusOrder L j ∣ n) {r' : ℕ}
      (hr' : ¬ D.frobeniusOrder L i ∣ r') :
      specializedDividedF D k i r' • specializedDividedE D k j n • x = 0 := by
    obtain ⟨a, rfl⟩ := hjn
    exact dividedF_smul_eq_zero_of_mem_wordSpan ih hr' ((hE j).2 a hn)
  obtain ⟨c, hc, hxc⟩ := hx.exists_mem h hm.mem hlam
  induction r using Nat.strong_induction_on with
  | _ r ihr =>
  by_contra hne
  have hF : IsHighestWeightVector D G.piece
      (lam - Finsupp.linearCombination ℕ D.root c - r • D.root i)
      (specializedDividedF D k i r • x) := by
    refine ⟨h.dividedF_smul_mem hxc i r, fun j n => ?_, hne⟩
    obtain rfl | hij := eq_or_ne j i
    · exact h.dividedE_smul_dividedF_smul_eq_zero hζ hc hxc (hE j).1
        (fun n hn hjn r' hr' => hFE j hn hjn hr') ihr hr n.succ_pos
    · rw [← mul_smul, (commute_specializedDividedE_specializedDividedF hij _ _).eq, mul_smul]
      by_cases hn : D.frobeniusOrder L j ∣ n + 1
      · exact hFE j n.succ_pos hn hr
      · rw [(hE j).1 _ hn, smul_zero]
  -- the weight of `Fᵢ^(r) x` is not `λ`
  have h1 := hm.weight_unique hF h hm.span_eq_top hF.span_eq_top
  have h2 : Finsupp.linearCombination ℕ D.root (c + Finsupp.single i r) =
      Finsupp.linearCombination ℕ D.root 0 := by
    rw [map_add, Finsupp.linearCombination_single, map_zero]
    rw [sub_sub] at h1
    exact sub_eq_self.1 h1.symm
  have h3 := DFunLike.congr_fun (D.linearIndependent_root.restrict_scalars' ℕ h2) i
  have h4 : r = 0 := by
    simp at h3
    omega
  exact hr (h4 ▸ dvd_zero _)

/-! ### The simple module -/

/-- In a simple module, all words are killed by the `Eᵢ^(n)` and `Fᵢ^(n)` with `ℓᵢ ∤ n`. -/
private theorem IsWord.isKilled (hζ : IsPrimitiveRoot (laurentParameter k ^ 2) L)
    (h : SatisfiesWeightLaws D M G.piece) (hm : IsHighestWeightVector D G.piece lam m)
    (hlam : lam ∈ D.modifiedWeightLattice L) {N : ℕ} {x : M} (hx : IsWord D k L m N x) :
    IsKilled D k L x := by
  induction N using Nat.strong_induction_on generalizing x with
  | _ N ih =>
  exact fun i n hn =>
    ⟨(hx.dividedE_smul hζ h hm hlam (fun N' hN' y hy => ih N' hN' hy) i).1 n hn,
      hx.dividedF_smul_eq_zero hζ h hm hlam (fun N' hN' y hy => ih N' hN' hy) i hn⟩

/-- `M` is spanned by the words. -/
private theorem IsHighestWeightVector.span_isWord
    (hζ : IsPrimitiveRoot (laurentParameter k ^ 2) L) (h : SatisfiesWeightLaws D M G.piece)
    (hm : IsHighestWeightVector D G.piece lam m) (hlam : lam ∈ D.modifiedWeightLattice L) :
    Submodule.span k {x | ∃ N, IsWord D k L m N x} = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  obtain ⟨u, rfl⟩ := Submodule.mem_span_singleton.1 (hm.span_eq_top ▸ Submodule.mem_top (x := x))
  have hmS : m ∈ Submodule.span k {x | ∃ N, IsWord D k L m N x} :=
    Submodule.subset_span ⟨0, .nil⟩
  refine hm.smul_mem_of_dividedF_smul_mem h hmS (fun i r s hs => ?_) u
  induction hs using Submodule.span_induction with
  | mem s hs =>
    obtain ⟨N, hs⟩ := hs
    by_cases hr : D.frobeniusOrder L i ∣ r + 1
    · obtain ⟨b, hb⟩ := hr
      have hb0 : 0 < b := Nat.pos_of_ne_zero (by rintro rfl; simp at hb)
      rw [hb]
      exact Submodule.subset_span ⟨N + b, hs.cons i hb0⟩
    · rw [(hs.isKilled hζ h hm hlam i _ hr).2]
      exact zero_mem _
  | zero => rw [smul_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [smul_add]; exact add_mem hx hy
  | smul c x _ hx => rw [smul_algebra_smul_comm]; exact Submodule.smul_mem _ c hx

/-- An element of `U_k` that kills all words acts by `0` on `M`. -/
private theorem IsHighestWeightVector.smul_eq_zero_of_forall_isWord
    (hζ : IsPrimitiveRoot (laurentParameter k ^ 2) L) (h : SatisfiesWeightLaws D M G.piece)
    (hm : IsHighestWeightVector D G.piece lam m) (hlam : lam ∈ D.modifiedWeightLattice L)
    {u : IntegralFormBaseChange D k} (hu : ∀ N x, IsWord D k L m N x → u • x = 0) (x : M) :
    u • x = 0 := by
  have hle : Submodule.span k {x | ∃ N, IsWord D k L m N x} ≤
      LinearMap.ker (Algebra.lsmul k k M u) := Submodule.span_le.2 fun x ⟨N, hx⟩ => hu N x hx
  exact hle (hm.span_isWord hζ h hlam ▸ Submodule.mem_top)

/-- **`Eᵢ^(n)` acts by `0` unless `ℓᵢ ∣ n`** on a simple type-1 module with highest weight in `X*`,
where `ζ²` has order `L` (`0` if `ζ` is not a root of unity) and `ℓᵢ` is the order of `ζ^(2 dᵢ)`.
-/
theorem IsHighestWeightVector.dividedE_smul_eq_zero_of_not_dvd
    (hζ : IsPrimitiveRoot (laurentParameter k ^ 2) L)
    (h : SatisfiesWeightLaws D M G.piece) (hm : IsHighestWeightVector D G.piece lam m)
    (hlam : lam ∈ D.modifiedWeightLattice L) {i : ι} {n : ℕ} (hn : ¬ D.frobeniusOrder L i ∣ n)
    (x : M) : specializedDividedE D k i n • x = 0 :=
  hm.smul_eq_zero_of_forall_isWord hζ h hlam
    (fun _ _ hx => (hx.isKilled hζ h hm hlam i n hn).1) x

/-- **`Fᵢ^(n)` acts by `0` unless `ℓᵢ ∣ n`** on a simple type-1 module with highest weight in `X*`,
where `ζ²` has order `L` (`0` if `ζ` is not a root of unity) and `ℓᵢ` is the order of `ζ^(2 dᵢ)`.
-/
theorem IsHighestWeightVector.dividedF_smul_eq_zero_of_not_dvd
    (hζ : IsPrimitiveRoot (laurentParameter k ^ 2) L)
    (h : SatisfiesWeightLaws D M G.piece) (hm : IsHighestWeightVector D G.piece lam m)
    (hlam : lam ∈ D.modifiedWeightLattice L) {i : ι} {n : ℕ} (hn : ¬ D.frobeniusOrder L i ∣ n)
    (x : M) : specializedDividedF D k i n • x = 0 :=
  hm.smul_eq_zero_of_forall_isWord hζ h hlam
    (fun _ _ hx => (hx.isKilled hζ h hm hlam i n hn).2) x

/-- **The Frobenius contraction of a simple type-1 module with highest weight in `X*` is the whole
module**, for `ζ²` of order `L` (`0` if `ζ` is not a root of unity). -/
theorem IsHighestWeightVector.contraction_eq_top
    (hζ : IsPrimitiveRoot (laurentParameter k ^ 2) L)
    (h : SatisfiesWeightLaws D M G.piece) (hm : IsHighestWeightVector D G.piece lam m)
    (hlam : lam ∈ D.modifiedWeightLattice L) : contraction D L G = ⊤ := by
  rw [eq_top_iff, ← hm.span_isWord hζ h hlam, Submodule.span_le]
  rintro x ⟨N, hx⟩
  obtain ⟨c, hc, hxc⟩ := hx.exists_mem h hm.mem hlam
  exact G.piece_le_contractSubmodule _ (⟨_, hc⟩ : D.modifiedWeightLattice L) hxc

/-- **The weights lie in `X*`** for a simple type-1 module with highest weight in `X*`, where `ζ²`
has order `L` (`0` if `ζ` is not a root of unity). -/
theorem IsHighestWeightVector.mem_modifiedWeightLattice
    (hζ : IsPrimitiveRoot (laurentParameter k ^ 2) L)
    (h : SatisfiesWeightLaws D M G.piece) (hm : IsHighestWeightVector D G.piece lam m)
    (hlam : lam ∈ D.modifiedWeightLattice L) {μ : X} (hμ : G.piece μ ≠ ⊥) :
    μ ∈ D.modifiedWeightLattice L := by
  by_contra hne
  refine hμ ((Submodule.eq_bot_iff _).2 fun x hx => ?_)
  have hx' : x ∈ contraction D L G :=
    hm.contraction_eq_top hζ h hlam ▸ Submodule.mem_top
  have h1 := (G.mem_contractSubmodule_iff _).1 hx' μ (by simpa using hne)
  rwa [DirectSum.decompose_of_mem_same _ hx] at h1

end TauCeti.QuantizedEnvelopingAlgebra
