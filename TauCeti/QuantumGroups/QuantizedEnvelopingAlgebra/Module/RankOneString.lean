/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.Weight
public import TauCeti.QuantumGroups.QuantumInteger.Factorial

/-!
# The rank-one string decomposition

Let `M` be a module over `U = QuantizedEnvelopingAlgebra D q`, fix an index `i`, write
`qᵢ = q^(dᵢ)` and assume `qᵢ` is generic (nonzero and not a root of unity). If `Eᵢ` and `Fᵢ` act
locally nilpotently on `M` (for instance if `M` is integrable), every vector `u` of a type-1 weight
space `M_λ` has a unique **string decomposition**
`u = Σₙ Fᵢ^(n) uₙ`, `uₙ ∈ M_(λ+nαᵢ)`, `Eᵢuₙ = 0`, `uₙ = 0` unless `n ≤ ⟨λ + nαᵢ, hᵢ⟩`,
where `Fᵢ^(n) = Fᵢⁿ / [n]ᵢ!` (Kashiwara 1993; KacMoodyPartII §1.1). Only the rank-one
subalgebra at `i` is used, and `K` is an arbitrary field.

The proof is elementary and avoids the complete reducibility of `Uᵢ`-modules:
* on `M_λ`, `Eᵢ Fᵢⁿ⁺¹ = Fᵢⁿ⁺¹ Eᵢ + [n + 1][⟨λ, hᵢ⟩ - n] Fᵢⁿ` (`e_smul_f_pow_succ_smul`);
* a vector `m ∈ M_λ` with `Eᵢm = 0` on which `Fᵢ` is nilpotent is killed by `Fᵢ^(⟨λ, hᵢ⟩ + 1)`, and
  is zero if `⟨λ, hᵢ⟩ < 0` (`f_pow_smul_eq_zero_of_e_smul_eq_zero`);
* existence is by induction on the nilpotency order of `Eᵢ` on `u`: decompose `Eᵢu` and lift each
  term `Fᵢᵏyₖ` to `Fᵢᵏ⁺¹yₖ` when `⟨λ, hᵢ⟩ ≥ 0`; when `⟨λ, hᵢ⟩ < 0`, the commutation formula and the
  nilpotency of `Fᵢ` show by downward induction that `u` itself lies in the span of the `Fᵢᵏ⁺¹yₖ`;
* uniqueness: applying `Eᵢᵃ` for the largest index `a` isolates
  `[a]ᵢ!⁻¹ ∏ⱼ [j + 1][⟨λ + aαᵢ, hᵢ⟩ - j] uₐ`, a nonzero multiple of `uₐ` by the bound on `a`.

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.IsStringDecomposition`: `us` is a string decomposition of
  `u ∈ M_λ` along `i`.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.e_smul_f_pow_succ_smul`: the commutation of `Eᵢ` with
  `Fᵢⁿ⁺¹` on a weight space.
* `TauCeti.QuantizedEnvelopingAlgebra.f_pow_smul_eq_zero_of_e_smul_eq_zero`,
  `TauCeti.QuantizedEnvelopingAlgebra.eq_zero_of_e_smul_eq_zero_of_pairing_neg`: `Uᵢ`-highest-weight
  vectors.
* `TauCeti.QuantizedEnvelopingAlgebra.existsUnique_isStringDecomposition`,
  `TauCeti.QuantizedEnvelopingAlgebra.IsIntegrable.existsUnique_isStringDecomposition`: existence
  and uniqueness of the string decomposition.

## References

* M. Kashiwara, *Global crystal bases of quantum groups*, Duke Math. J. 69 (1993), 455--485.
* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  Chapter 3.
-/

public section

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  {D : CartanDatum ι X Y} {q : K}
  {M : Type*} [AddCommGroup M] [Module K M] [Module (QuantizedEnvelopingAlgebra D q) M]
  [IsScalarTower K (QuantizedEnvelopingAlgebra D q) M]

variable (i : ι) {lam : X} {m : M}

/-! ### The rank-one action on a weight space -/

omit [DecidableEq ι] in
/-- The pairing of `λ - n αᵢ` with `hᵢ` is `⟨λ, hᵢ⟩ - 2n`. -/
theorem pairing_sub_nsmul_root_coroot (lam : X) (n : ℕ) :
    D.pairing (lam - n • D.root i) (D.coroot i) = D.pairing lam (D.coroot i) - 2 * n := by
  simp [D.pairing_root_coroot, mul_comm]

omit [DecidableEq ι] in
/-- The pairing of `λ + n αᵢ` with `hᵢ` is `⟨λ, hᵢ⟩ + 2n`. -/
theorem pairing_add_nsmul_root_coroot (lam : X) (n : ℕ) :
    D.pairing (lam + n • D.root i) (D.coroot i) = D.pairing lam (D.coroot i) + 2 * n := by
  simp [D.pairing_root_coroot, mul_comm]

/-- `Kᵢ` acts on `M_λ` by `qᵢ^⟨λ, hᵢ⟩`. -/
theorem simpleK_smul_of_mem_weightSpace (hm : m ∈ weightSpace D q M lam) :
    simpleK D q i • m = (q ^ D.symmetrizer i) ^ D.pairing lam (D.coroot i) • m := by
  rw [simpleK_def, (mem_weightSpace.mp hm) (D.simpleTorus i), D.simpleTorus_def, map_nsmul,
    nsmul_eq_mul, ← zpow_natCast, ← zpow_mul]

/-- `Kᵢ⁻¹` acts on `M_λ` by `qᵢ^(-⟨λ, hᵢ⟩)`. -/
theorem simpleKInv_smul_of_mem_weightSpace (hm : m ∈ weightSpace D q M lam) :
    simpleKInv D q i • m = (q ^ D.symmetrizer i) ^ (-D.pairing lam (D.coroot i)) • m := by
  rw [simpleKInv_def, (mem_weightSpace.mp hm) (-D.simpleTorus i), D.simpleTorus_def, map_neg,
    map_nsmul, nsmul_eq_mul, ← zpow_natCast, ← zpow_mul, mul_neg]

/-- On `M_λ`, `EᵢFᵢ - FᵢEᵢ` acts by the quantum integer `[⟨λ, hᵢ⟩]_(qᵢ)`. -/
theorem e_smul_f_smul_of_mem_weightSpace (hm : m ∈ weightSpace D q M lam) :
    e D q i • f D q i • m =
      f D q i • e D q i • m +
        quantumInteger (q ^ D.symmetrizer i) (D.pairing lam (D.coroot i)) • m := by
  rw [← mul_smul, ← mul_smul, ← sub_eq_iff_eq_add', ← sub_smul, e_mul_f_sub_f_mul_e_self,
    smul_assoc, sub_smul, simpleK_smul_of_mem_weightSpace i hm,
    simpleKInv_smul_of_mem_weightSpace i hm, ← sub_smul, smul_smul, quantumInteger_def,
    div_eq_inv_mul]

/-- `Fᵢⁿ` lowers weights by `nαᵢ`. -/
theorem f_pow_smul_mem_weightSpace (hm : m ∈ weightSpace D q M lam) (n : ℕ) :
    f D q i ^ n • m ∈ weightSpace D q M (lam - n • D.root i) := by
  induction n with
  | zero => simpa using hm
  | succ n ih =>
    rw [pow_succ', mul_smul]
    convert f_smul_mem_weightSpace ih i using 2
    rw [succ_nsmul, sub_add_eq_sub_sub]

/-- `Eᵢⁿ` raises weights by `nαᵢ`. -/
theorem e_pow_smul_mem_weightSpace (hm : m ∈ weightSpace D q M lam) (n : ℕ) :
    e D q i ^ n • m ∈ weightSpace D q M (lam + n • D.root i) := by
  induction n with
  | zero => simpa using hm
  | succ n ih =>
    rw [pow_succ', mul_smul]
    convert e_smul_mem_weightSpace ih i using 2
    rw [succ_nsmul, add_assoc]

/-- `[a][p - a + 1] + [p - 2a] = [a + 1][p - a]`. -/
private theorem quantumInteger_identity {t : K} (ht : t ≠ 0) (a p : ℤ) :
    quantumInteger t a * quantumInteger t (p - a + 1) + quantumInteger t (p - 2 * a) =
      quantumInteger t (a + 1) * quantumInteger t (p - a) := by
  by_cases hd : t - t⁻¹ = 0
  · simp [quantumInteger_def, hd]
  have hd' : t ^ 2 - 1 ≠ 0 := fun h => hd (by field_simp; linear_combination h)
  rw [show p - 2 * a = p - a - a by ring]
  simp only [quantumInteger_def, zpow_add₀ ht, zpow_sub₀ ht, zpow_neg, zpow_one]
  have hA := zpow_ne_zero a ht
  have hP := zpow_ne_zero p ht
  generalize t ^ a = A at *
  generalize t ^ p = P at *
  field_simp
  ring

/-- **The commutation of `Eᵢ` with `Fᵢⁿ⁺¹`** on `M_λ`, `p = ⟨λ, hᵢ⟩`:
`Eᵢ Fᵢⁿ⁺¹ m = Fᵢⁿ⁺¹ Eᵢ m + [n + 1][p - n] Fᵢⁿ m`. -/
theorem e_smul_f_pow_succ_smul (hq : q ≠ 0) (hm : m ∈ weightSpace D q M lam) (n : ℕ) :
    e D q i • f D q i ^ (n + 1) • m =
      f D q i ^ (n + 1) • e D q i • m +
        (quantumInteger (q ^ D.symmetrizer i) (n + 1) *
          quantumInteger (q ^ D.symmetrizer i) (D.pairing lam (D.coroot i) - n)) •
          f D q i ^ n • m := by
  induction n with
  | zero =>
    have h1 : quantumInteger (q ^ D.symmetrizer i) 1 *
        quantumInteger (q ^ D.symmetrizer i) (D.pairing lam (D.coroot i)) =
          quantumInteger (q ^ D.symmetrizer i) (D.pairing lam (D.coroot i)) := by
      by_cases hd : q ^ D.symmetrizer i - (q ^ D.symmetrizer i)⁻¹ = 0
      · simp [quantumInteger_def, hd]
      · rw [quantumInteger_one hd, one_mul]
    simpa [h1] using e_smul_f_smul_of_mem_weightSpace i hm
  | succ n ih =>
    have hw := f_pow_smul_mem_weightSpace i hm (n + 1)
    rw [pow_succ' _ (n + 1), mul_smul, e_smul_f_smul_of_mem_weightSpace i hw, ih,
      pairing_sub_nsmul_root_coroot, smul_add, ← mul_smul, ← pow_succ', smul_comm (f D q i),
      ← mul_smul (f D q i), ← pow_succ', add_assoc, ← add_smul]
    congr 2
    have := quantumInteger_identity (pow_ne_zero (D.symmetrizer i) hq) ((n : ℤ) + 1)
      (D.pairing lam (D.coroot i))
    push_cast at this ⊢
    rw [← this]
    ring_nf

/-! ### Highest-weight vectors for `Uᵢ` -/

/-- On a vector `m ∈ M_λ` with `Eᵢm = 0`, `Eᵢ Fᵢⁿ⁺¹ m = [n + 1][p - n] Fᵢⁿ m`, `p = ⟨λ, hᵢ⟩`. -/
theorem e_smul_f_pow_succ_smul_of_e_smul_eq_zero (hq : q ≠ 0) (hm : m ∈ weightSpace D q M lam)
    (he : e D q i • m = 0) (n : ℕ) :
    e D q i • f D q i ^ (n + 1) • m =
      (quantumInteger (q ^ D.symmetrizer i) (n + 1) *
        quantumInteger (q ^ D.symmetrizer i) (D.pairing lam (D.coroot i) - n)) •
        f D q i ^ n • m := by
  rw [e_smul_f_pow_succ_smul i hq hm, he, smul_zero, zero_add]

/-- On a vector `m ∈ M_λ` with `Eᵢm = 0`,
`Eᵢᵃ Fᵢᵇ⁺ᵃ m = (∏_(j < a) [b + j + 1][p - b - j]) Fᵢᵇ m`, `p = ⟨λ, hᵢ⟩`. -/
theorem e_pow_smul_f_pow_add_smul (hq : q ≠ 0) (hm : m ∈ weightSpace D q M lam)
    (he : e D q i • m = 0) (a b : ℕ) :
    e D q i ^ a • f D q i ^ (b + a) • m =
      (∏ j ∈ Finset.range a, quantumInteger (q ^ D.symmetrizer i) (b + j + 1) *
        quantumInteger (q ^ D.symmetrizer i) (D.pairing lam (D.coroot i) - (b + j))) •
        f D q i ^ b • m := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ, mul_smul, ← add_assoc, e_smul_f_pow_succ_smul_of_e_smul_eq_zero i hq hm he,
      smul_comm, ih, smul_smul, Finset.prod_range_succ]
    push_cast
    ring_nf

/-- On a vector `m ∈ M_λ` with `Eᵢm = 0`, `Eᵢᵃ Fᵢᵇ m = 0` for `b < a`. -/
theorem e_pow_smul_f_pow_smul_eq_zero (hq : q ≠ 0) (hm : m ∈ weightSpace D q M lam)
    (he : e D q i • m = 0) {a b : ℕ} (hab : b < a) :
    e D q i ^ a • f D q i ^ b • m = 0 := by
  obtain ⟨c, rfl⟩ : ∃ c, a = c + 1 + b := ⟨a - b - 1, by omega⟩
  have h := e_pow_smul_f_pow_add_smul i hq hm he b 0
  rw [zero_add, pow_zero, one_smul] at h
  rw [pow_add, mul_smul, h, pow_succ, mul_smul, smul_comm (e D q i), he, smul_zero, smul_zero]

/-- A vector `m ∈ M_λ` with `Eᵢm = 0` on which `Fᵢ` is nilpotent is killed by
`Fᵢ^(p + 1)`, `p = ⟨λ, hᵢ⟩` (read as `Fᵢ⁰ = 1` when `p < 0`, so that `m = 0`). -/
theorem f_pow_smul_eq_zero_of_e_smul_eq_zero
    (hgen : IsGenericQuantumParameter (q ^ D.symmetrizer i))
    (hm : m ∈ weightSpace D q M lam) (he : e D q i • m = 0)
    (hF : ∃ N : ℕ, f D q i ^ N • m = 0) :
    f D q i ^ (D.pairing lam (D.coroot i) + 1).toNat • m = 0 := by
  classical
  have hq : q ≠ 0 := fun h => hgen.ne_zero (by simp [h, D.symmetrizer_pos i |>.ne'])
  obtain ⟨N, hN, hmin⟩ : ∃ N, f D q i ^ N • m = 0 ∧ ∀ n < N, f D q i ^ n • m ≠ 0 :=
    ⟨Nat.find hF, Nat.find_spec hF, fun n hn => Nat.find_min hF hn⟩
  rcases N with _ | N
  · rw [pow_zero, one_smul] at hN
    simp [hN]
  have h := e_smul_f_pow_succ_smul_of_e_smul_eq_zero i hq hm he N
  rw [hN, smul_zero, eq_comm, smul_eq_zero] at h
  rcases h with h | h
  · rcases mul_eq_zero.mp h with h | h
    · exact absurd h (quantumInteger_ne_zero hgen (by omega))
    · have hp : D.pairing lam (D.coroot i) = N := by
        by_contra hp
        exact quantumInteger_ne_zero hgen (sub_ne_zero.mpr hp) h
      rwa [hp, show ((N : ℤ) + 1).toNat = N + 1 by omega]
  · exact absurd h (hmin N (by omega))

/-- A vector `m ∈ M_λ` with `⟨λ, hᵢ⟩ < 0` and `Eᵢm = 0`, on which `Fᵢ` is nilpotent, is zero. -/
theorem eq_zero_of_e_smul_eq_zero_of_pairing_neg
    (hgen : IsGenericQuantumParameter (q ^ D.symmetrizer i)) (hm : m ∈ weightSpace D q M lam)
    (he : e D q i • m = 0) (hF : ∃ N : ℕ, f D q i ^ N • m = 0)
    (hp : D.pairing lam (D.coroot i) < 0) : m = 0 := by
  have h := f_pow_smul_eq_zero_of_e_smul_eq_zero i hgen hm he hF
  rwa [show (D.pairing lam (D.coroot i) + 1).toNat = 0 by omega, pow_zero, one_smul] at h

/-! ### Existence of the string decomposition -/

variable (D q) in
/-- The span `Wⱼ` of the vectors `Fᵢ^(k + j) yₖ`. -/
private noncomputable def stringSpan (y : ℕ → M) (j : ℕ) : Submodule K M :=
  Submodule.span K (Set.range fun k => f D q i ^ (k + j) • y k)

private theorem e_smul_mem_stringSpan (hq : q ≠ 0) {y : ℕ → M}
    (hy : ∀ k, ∃ μ, y k ∈ weightSpace D q M μ) (hey : ∀ k, e D q i • y k = 0) {j : ℕ} {x : M}
    (hx : x ∈ stringSpan D q i y (j + 1)) : e D q i • x ∈ stringSpan D q i y j := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, rfl⟩ := hx
    obtain ⟨μ, hμ⟩ := hy k
    change e D q i • f D q i ^ (k + (j + 1)) • y k ∈ _
    rw [← add_assoc, e_smul_f_pow_succ_smul_of_e_smul_eq_zero i hq hμ (hey k)]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  | zero => simp
  | add x y _ _ hx hy => rw [smul_add]; exact add_mem hx hy
  | smul c x _ hx => rw [smul_comm]; exact Submodule.smul_mem _ c hx

private theorem f_pow_smul_mem_stringSpan {y : ℕ → M} {x : M} (hx : x ∈ stringSpan D q i y 0)
    (j : ℕ) : f D q i ^ j • x ∈ stringSpan D q i y j := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, rfl⟩ := hx
    change f D q i ^ j • f D q i ^ (k + 0) • y k ∈ _
    rw [← mul_smul, ← pow_add, add_zero, add_comm]
    exact Submodule.subset_span ⟨k, rfl⟩
  | zero => simp
  | add x y _ _ hx hy => rw [smul_add]; exact add_mem hx hy
  | smul c x _ hx => rw [smul_comm]; exact Submodule.smul_mem _ c hx

/-- If `⟨λ, hᵢ⟩ < 0` and `Eᵢu` lies in the span of the `Fᵢᵏ yₖ`, then `u` lies in the span of the
`Fᵢᵏ⁺¹ yₖ`. -/
private theorem mem_stringSpan_one (hgen : IsGenericQuantumParameter (q ^ D.symmetrizer i))
    {u : M} (hF : ∃ N : ℕ, f D q i ^ N • u = 0) (hu : u ∈ weightSpace D q M lam)
    (hl : D.pairing lam (D.coroot i) < 0) {y : ℕ → M}
    (hy : ∀ k, ∃ μ, y k ∈ weightSpace D q M μ) (hey : ∀ k, e D q i • y k = 0)
    (hx : e D q i • u ∈ stringSpan D q i y 0) : u ∈ stringSpan D q i y 1 := by
  have hq : q ≠ 0 := fun h => hgen.ne_zero (by simp [h, (D.symmetrizer_pos i).ne'])
  obtain ⟨N, hN⟩ := hF
  suffices h : ∀ t ≤ N, f D q i ^ (N - t) • u ∈ stringSpan D q i y (N - t + 1) by
    simpa using h N le_rfl
  intro t ht
  induction t with
  | zero => simp [hN]
  | succ t ih =>
    obtain ⟨j, hj⟩ : ∃ j, N - t = j + 1 := ⟨N - t - 1, by omega⟩
    have ih := ih (by omega)
    rw [hj] at ih
    rw [show N - (t + 1) = j by omega]
    have h1 := e_smul_mem_stringSpan i hq hy hey ih
    rw [e_smul_f_pow_succ_smul i hq hu] at h1
    have h3 := sub_mem h1 (f_pow_smul_mem_stringSpan i hx (j + 1))
    rw [add_sub_cancel_left] at h3
    refine (Submodule.smul_mem_iff _ ?_).mp h3
    exact mul_ne_zero (quantumInteger_ne_zero hgen (by omega))
      (quantumInteger_ne_zero hgen (by omega))

omit [DecidableEq ι] in
private theorem weight_add_root_add (lam : X) (k : ℕ) :
    lam + D.root i + k • D.root i = lam + (k + 1) • D.root i := by
  rw [add_smul, one_smul, add_assoc, add_comm (D.root i)]

/-- The inductive step of `exists_pow_string` when `⟨λ, hᵢ⟩ ≥ 0`: lift each term of `Eᵢu`. -/
private theorem exists_pow_string_of_nonneg
    (hgen : IsGenericQuantumParameter (q ^ D.symmetrizer i))
    {u : M} (hu : u ∈ weightSpace D q M lam) {B : ℕ} {y : ℕ → M}
    (hy : ∀ k, y k ∈ weightSpace D q M (lam + D.root i + k • D.root i))
    (hey : ∀ k, e D q i • y k = 0) (hx : e D q i • u = ∑ k ∈ Finset.range B, f D q i ^ k • y k)
    (hl : 0 ≤ D.pairing lam (D.coroot i)) :
    ∃ (B : ℕ) (us : ℕ → M), (∀ n, us n ∈ weightSpace D q M (lam + n • D.root i)) ∧
        (∀ n, e D q i • us n = 0) ∧ u = ∑ n ∈ Finset.range B, f D q i ^ n • us n := by
  have hq : q ≠ 0 := fun h => hgen.ne_zero (by simp [h, (D.symmetrizer_pos i).ne'])
  have hyw : ∀ k, y k ∈ weightSpace D q M (lam + (k + 1) • D.root i) := fun k => by
    simpa [weight_add_root_add] using hy k
  let c : ℕ → K := fun k : ℕ => (quantumInteger (q ^ D.symmetrizer i) (k + 1) *
    quantumInteger (q ^ D.symmetrizer i) (D.pairing lam (D.coroot i) + k + 2))⁻¹
  have hc : ∀ k : ℕ, (quantumInteger (q ^ D.symmetrizer i) (k + 1) *
      quantumInteger (q ^ D.symmetrizer i)
        (D.pairing (lam + D.root i + k • D.root i) (D.coroot i) - k)) * c k = 1 := by
    intro k
    rw [pairing_add_nsmul_root_coroot, show D.pairing (lam + D.root i) (D.coroot i) =
      D.pairing lam (D.coroot i) + 2 by simp [D.pairing_root_coroot],
      show D.pairing lam (D.coroot i) + 2 + 2 * k - k = D.pairing lam (D.coroot i) + k + 2 by
        ring]
    exact mul_inv_cancel₀ (mul_ne_zero (quantumInteger_ne_zero hgen (by omega))
      (quantumInteger_ne_zero hgen (by omega)))
  refine ⟨B + 1, fun n => if n = 0 then u - ∑ k ∈ Finset.range B,
    f D q i ^ (k + 1) • c k • y k else c (n - 1) • y (n - 1), fun n => ?_, fun n => ?_, ?_⟩
  · beta_reduce
    split_ifs with h
    · subst h
      rw [zero_smul, add_zero]
      refine sub_mem hu (sum_mem fun k _ => ?_)
      simpa using f_pow_smul_mem_weightSpace i (Submodule.smul_mem _ (c k) (hyw k)) (k + 1)
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      simpa using Submodule.smul_mem _ (c k) (hyw k)
  · beta_reduce
    split_ifs with h
    · rw [smul_sub, Finset.smul_sum, sub_eq_zero, hx]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [smul_comm (f D q i ^ (k + 1)) (c k), smul_comm (e D q i) (c k),
        e_smul_f_pow_succ_smul_of_e_smul_eq_zero i hq (hy k) (hey k), smul_smul, mul_comm,
        hc, one_smul]
    · rw [smul_comm, hey, smul_zero]
  · rw [Finset.sum_range_succ']
    simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, pow_zero, one_smul]
    abel

/-- The inductive step of `exists_pow_string` when `⟨λ, hᵢ⟩ < 0`. -/
private theorem exists_pow_string_of_neg
    (hgen : IsGenericQuantumParameter (q ^ D.symmetrizer i))
    {u : M} (hu : u ∈ weightSpace D q M lam) {B : ℕ} {y : ℕ → M}
    (hy : ∀ k, y k ∈ weightSpace D q M (lam + D.root i + k • D.root i))
    (hey : ∀ k, e D q i • y k = 0) (hx : e D q i • u = ∑ k ∈ Finset.range B, f D q i ^ k • y k)
    (hF : ∃ N : ℕ, f D q i ^ N • u = 0) (hl : D.pairing lam (D.coroot i) < 0) :
      ∃ (B : ℕ) (us : ℕ → M), (∀ n, us n ∈ weightSpace D q M (lam + n • D.root i)) ∧
        (∀ n, e D q i • us n = 0) ∧ u = ∑ n ∈ Finset.range B, f D q i ^ n • us n := by
  have hyw : ∀ k, y k ∈ weightSpace D q M (lam + (k + 1) • D.root i) := fun k => by
    simpa [weight_add_root_add] using hy k
  have hmem := mem_stringSpan_one i hgen hF hu hl (fun k => ⟨_, hy k⟩) hey
    (hx ▸ sum_mem fun k _ => Submodule.subset_span ⟨k, by simp⟩)
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hmem
  have hsupp : c.support ⊆ Finset.range (c.support.sup id + 1) := fun k hk =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk))
  refine ⟨c.support.sup id + 2, fun n => if n = 0 then 0 else c (n - 1) • y (n - 1),
    fun n => ?_, fun n => ?_, ?_⟩
  · beta_reduce
    split_ifs with h
    · exact zero_mem _
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      simpa using Submodule.smul_mem _ (c k) (hyw k)
  · beta_reduce
    split_ifs
    · exact smul_zero _
    · rw [smul_comm, hey, smul_zero]
  · rw [← hc, Finsupp.sum_of_support_subset _ hsupp _ (fun _ _ => by simp),
      Finset.sum_range_succ' _ (c.support.sup id + 1)]
    simp [smul_comm (c _)]

/-- The string decomposition with ordinary powers and no bound on the lengths: if `Eᵢᴺu = 0`, then
`u = Σₙ Fᵢⁿuₙ` with `uₙ ∈ M_(λ+nαᵢ)` and `Eᵢuₙ = 0`. -/
private theorem exists_pow_string (hgen : IsGenericQuantumParameter (q ^ D.symmetrizer i))
    (hF : ∀ m : M, ∃ N : ℕ, f D q i ^ N • m = 0) (N : ℕ) :
    ∀ (lam : X) (u : M), u ∈ weightSpace D q M lam → e D q i ^ N • u = 0 →
      ∃ (B : ℕ) (us : ℕ → M), (∀ n, us n ∈ weightSpace D q M (lam + n • D.root i)) ∧
        (∀ n, e D q i • us n = 0) ∧ u = ∑ n ∈ Finset.range B, f D q i ^ n • us n := by
  induction N with
  | zero =>
    intro lam u _ hu
    exact ⟨0, fun _ => 0, fun _ => zero_mem _, fun _ => smul_zero _, by simpa using hu⟩
  | succ N ih =>
    intro lam u hu hN
    obtain ⟨B, y, hy, hey, hx⟩ := ih (lam + D.root i) (e D q i • u)
      (e_smul_mem_weightSpace hu i) (by rwa [← mul_smul, ← pow_succ])
    rcases le_or_gt 0 (D.pairing lam (D.coroot i)) with hl | hl
    · exact exists_pow_string_of_nonneg i hgen hu hy hey hx hl
    · exact exists_pow_string_of_neg i hgen hu hy hey hx (hF u) hl

/-! ### The string decomposition -/

variable (D q) in
/-- The conditions on a string decomposition `u = Σₙ Fᵢ^(n) uₙ` of `u ∈ M_λ`: `uₙ ∈ M_(λ+nαᵢ)`,
`Eᵢuₙ = 0`, and `uₙ = 0` unless `n ≤ ⟨λ + nαᵢ, hᵢ⟩`. -/
def IsStringDecomposition (i : ι) (lam : X) (u : M) (us : ℕ →₀ M) : Prop :=
  (∀ n, us n ∈ weightSpace D q M (lam + n • D.root i)) ∧ (∀ n, e D q i • us n = 0) ∧
    (∀ n, us n ≠ 0 → (n : ℤ) ≤ D.pairing (lam + n • D.root i) (D.coroot i)) ∧
    u = us.sum fun n w => quantumDividedPower (q ^ D.symmetrizer i) (f D q i) n • w

/-- **Existence of the string decomposition** (Kashiwara 1993, §1.1 of the roadmap): if `Eᵢ` and
`Fᵢ` act locally nilpotently, every `u ∈ M_λ` is `Σₙ Fᵢ^(n) uₙ` with `uₙ ∈ M_(λ+nαᵢ)`,
`Eᵢuₙ = 0` and `uₙ = 0` unless `n ≤ ⟨λ + nαᵢ, hᵢ⟩`. -/
theorem exists_isStringDecomposition (hgen : IsGenericQuantumParameter (q ^ D.symmetrizer i))
    (hE : ∀ m : M, ∃ N : ℕ, e D q i ^ N • m = 0) (hF : ∀ m : M, ∃ N : ℕ, f D q i ^ N • m = 0)
    {u : M} (hu : u ∈ weightSpace D q M lam) :
    ∃ us : ℕ →₀ M, IsStringDecomposition D q i lam u us := by
  classical
  obtain ⟨N, hN⟩ := hE u
  obtain ⟨B, us, hw, he, rfl⟩ := exists_pow_string i hgen hF N lam u hu hN
  let g : ℕ → M := fun n => if n < B ∧ (n : ℤ) ≤ D.pairing (lam + n • D.root i) (D.coroot i) then
    quantumFactorial (q ^ D.symmetrizer i) n • us n else 0
  have hg : ∀ n, g n ≠ 0 → n ∈ Finset.range B := fun n hn => by
    by_contra h
    simp only [g] at hn
    split_ifs at hn with h'
    · exact h (Finset.mem_range.mpr h'.1)
    · exact hn rfl
  refine ⟨Finsupp.onFinset _ g hg, fun n => ?_, fun n => ?_, fun n hn => ?_, ?_⟩
  · simp only [Finsupp.onFinset_apply, g]
    split_ifs
    exacts [Submodule.smul_mem _ _ (hw n), zero_mem _]
  · simp only [Finsupp.onFinset_apply, g]
    split_ifs
    exacts [by rw [smul_comm, he, smul_zero], smul_zero _]
  · simp only [Finsupp.onFinset_apply, g, ne_eq, ite_eq_right_iff, not_forall] at hn
    exact hn.1.2
  · rw [Finsupp.onFinset_sum _ fun _ => smul_zero _]
    refine Finset.sum_congr rfl fun n hn => ?_
    simp only [g, Finset.mem_range.mp hn, true_and]
    split_ifs with h
    · rw [quantumDividedPower_def, smul_assoc, smul_comm, smul_smul,
        inv_mul_cancel₀ (quantumFactorial_ne_zero hgen n), one_smul]
    · rw [smul_zero]
      obtain ⟨c, hc⟩ : ∃ c, n = c + (D.pairing (lam + n • D.root i) (D.coroot i) + 1).toNat :=
        ⟨n - (D.pairing (lam + n • D.root i) (D.coroot i) + 1).toNat, by omega⟩
      rw [hc, pow_add, mul_smul, ← hc,
        f_pow_smul_eq_zero_of_e_smul_eq_zero i hgen (hw n) (he n) (hF _), smul_zero]

/-- **Uniqueness of the string decomposition**: the vectors `uₙ` of a string decomposition are
determined by `u`. -/
theorem IsStringDecomposition.unique (hgen : IsGenericQuantumParameter (q ^ D.symmetrizer i))
    {u : M} {us vs : ℕ →₀ M} (hus : IsStringDecomposition D q i lam u us)
    (hvs : IsStringDecomposition D q i lam u vs) : us = vs := by
  classical
  have hq : q ≠ 0 := fun h => hgen.ne_zero (by simp [h, (D.symmetrizer_pos i).ne'])
  rw [← sub_eq_zero]
  set d := us - vs with hd
  have hdw : ∀ n, d n ∈ weightSpace D q M (lam + n • D.root i) := fun n =>
    sub_mem (hus.1 n) (hvs.1 n)
  have hde : ∀ n, e D q i • d n = 0 := fun n => by
    rw [hd, sub_apply, smul_sub, hus.2.1, hvs.2.1, sub_zero]
  have hdb : ∀ n, d n ≠ 0 → (n : ℤ) ≤ D.pairing (lam + n • D.root i) (D.coroot i) := by
    intro n hn
    by_cases h : us n = 0
    · exact hvs.2.2.1 n fun h' => hn (by rw [hd, sub_apply, h, h', sub_zero])
    · exact hus.2.2.1 n h
  have hsum : (d.sum fun n w => quantumDividedPower (q ^ D.symmetrizer i) (f D q i) n • w) = 0 := by
    rw [hd, Finsupp.sum_sub_index fun _ _ _ => smul_sub _ _ _, ← hus.2.2.2, ← hvs.2.2.2, sub_self]
  by_contra hne
  have hS : d.support.Nonempty := Finsupp.support_nonempty_iff.mpr hne
  set a := d.support.max' hS
  have ha : a ∈ d.support := d.support.max'_mem hS
  have key := congrArg (e D q i ^ a • ·) hsum
  simp only [smul_zero, Finsupp.sum, Finset.smul_sum] at key
  rw [Finset.sum_eq_single a (fun n hn hna => ?_) (fun h => absurd ha h)] at key
  · have h := e_pow_smul_f_pow_add_smul i hq (hdw a) (hde a) a 0
    rw [zero_add, pow_zero, one_smul] at h
    rw [quantumDividedPower_def, smul_assoc, smul_comm, h, smul_smul, smul_eq_zero] at key
    refine (Finsupp.mem_support_iff.mp ha) (key.resolve_left (mul_ne_zero
      (inv_ne_zero (quantumFactorial_ne_zero hgen a)) (Finset.prod_ne_zero_iff.mpr fun j hj => ?_)))
    have hb := hdb a (Finsupp.mem_support_iff.mp ha)
    have := Finset.mem_range.mp hj
    exact mul_ne_zero (quantumInteger_ne_zero hgen (by omega))
      (quantumInteger_ne_zero hgen (by omega))
  · have hlt : n < a := lt_of_le_of_ne (d.support.le_max' n hn) hna
    rw [quantumDividedPower_def, smul_assoc, smul_comm,
      e_pow_smul_f_pow_smul_eq_zero i hq (hdw n) (hde n) hlt, smul_zero]

/-- **The string decomposition exists and is unique** (KacMoodyPartII §1.1) for every vector of a
weight space of a module on which `Eᵢ` and `Fᵢ` act locally nilpotently. -/
theorem existsUnique_isStringDecomposition
    (hgen : IsGenericQuantumParameter (q ^ D.symmetrizer i))
    (hE : ∀ m : M, ∃ N : ℕ, e D q i ^ N • m = 0) (hF : ∀ m : M, ∃ N : ℕ, f D q i ^ N • m = 0)
    {u : M} (hu : u ∈ weightSpace D q M lam) :
    ∃! us : ℕ →₀ M, IsStringDecomposition D q i lam u us :=
  let ⟨us, hus⟩ := exists_isStringDecomposition i hgen hE hF hu
  ⟨us, hus, fun _ hvs => hvs.unique i hgen hus⟩

/-- In an integrable module every vector of a weight space has a unique string decomposition. -/
theorem IsIntegrable.existsUnique_isStringDecomposition (hM : IsIntegrable D q M)
    (hgen : IsGenericQuantumParameter (q ^ D.symmetrizer i)) {u : M}
    (hu : u ∈ weightSpace D q M lam) : ∃! us : ℕ →₀ M, IsStringDecomposition D q i lam u us :=
  QuantizedEnvelopingAlgebra.existsUnique_isStringDecomposition i hgen
    (hM.exists_pow_e_smul_eq_zero i) (hM.exists_pow_f_smul_eq_zero i) hu

end TauCeti.QuantizedEnvelopingAlgebra
