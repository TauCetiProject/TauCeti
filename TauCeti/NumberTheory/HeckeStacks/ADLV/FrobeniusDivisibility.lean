/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeStacks.ADLV.LeadingIndex
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.FieldSimp
import TauCeti.RingTheory.Valuation.AddValuation

/-!
# Frobenius divisibility of superbasic lattices

Let `K` be a field with an additive valuation `v : K → ℤ ∪ {∞}`, valuation ring `O` and an
element `ϖ` of valuation `1`, and let `σ` be a ring endomorphism of `K` preserving `v`. For the
superbasic element `b e_i = e_{i+m}` of `GL_h` (where `e_{i+h} = ϖ e_i`) write
`Φ = TauCeti.ADLV.superbasicFrobenius m σ ϖ` for the `σ`-semilinear map `x ↦ b σ(x)`. For an
`O`-submodule `M` of `K^h`, Viehmann's function `φ_M : ℤ → ℕ ∪ {-∞}` ([Vie06, §4]) is
`TauCeti.ADLV.frobeniusDivisibility v m σ ϖ M`: it is `-∞` off the set `A(M)` of leading indices
(`TauCeti.ADLV.leadingIndices`), and at `a ∈ A(M)` it is the largest `n ≥ 0` such that
`ϖ^(-n) Φ(x) ∈ M` for some `x ∈ M` of leading index `a`.

On the affine Deligne–Lusztig variety of `b`, Viehmann labels the stratum containing a lattice
`M` by the pair `(A(M), φ_M)`, an extended semi-module (`TauCeti.ExtendedSemiModule`). This file
proves that, for a lattice `M` stable under `Φ`, the function `φ_M` satisfies the conditions on
`φ` in the definition of an extended semi-module other than the decomposition into sequences:

* it is `-∞` exactly off `A(M)`;
* `φ_M (a + h) ≥ φ_M a + 1`;
* `φ_M a` is at most the jump `TauCeti.semiModuleJump m h (A(M)) a`, with equality as soon as
  `A(M)` contains every integer `≥ a`; this equality needs `σ` to be surjective, as the Frobenius
  of `W(k)[1/p]` or of `k((t))` is for a perfect field `k`.

The other ingredient of this equality is that a lattice `M` whose set `A(M)` contains `[a, ∞)`
contains every vector of leading index at least `a`
(`TauCeti.ADLV.mem_of_Ici_subset_leadingIndices`), since a lattice contains every vector of large
enough leading index (`TauCeti.ADLV.exists_forall_le_leadingIndex_mem_span`).

Multiplying `b` by `ϖ ^ k` replaces `m` by `m + k h` and raises `φ_M` by `k` on `A(M)`
(`TauCeti.ADLV.frobeniusDivisibility_add_mul_left`), matching
`TauCeti.ExtendedSemiModule.centralShift`.
For the standard lattice `O^h` one gets `φ (a) = ⌊(a + m) / h⌋` for every `a ≥ 0`
(`TauCeti.ADLV.frobeniusDivisibility_span_single`).

## Main definitions

* `TauCeti.ADLV.frobeniusDivisibility v m σ ϖ M`: Viehmann's function `φ_M`.

## Main results

* `TauCeti.ADLV.coe_le_frobeniusDivisibility_iff`: `n ≤ φ_M a` exactly when some `x ∈ M` of
  leading index `a` has `ϖ^(-n) Φ(x) ∈ M`.
* `TauCeti.ADLV.frobeniusDivisibility_add_h`: `φ_M a + 1 ≤ φ_M (a + h)`.
* `TauCeti.ADLV.frobeniusDivisibility_le_semiModuleJump` and
  `TauCeti.ADLV.frobeniusDivisibility_eq_semiModuleJump`: `φ_M` is bounded by the jump of `A(M)`,
  with equality on every half-line contained in `A(M)`.
* `TauCeti.ADLV.frobeniusDivisibility_add_mul_left`: the central shift raises `φ_M` by `k`.
* `TauCeti.ADLV.frobeniusDivisibility_span_single`: `φ` of the standard lattice.

## References

* [Vie06] E. Viehmann, *The dimension of some affine Deligne–Lusztig varieties*,
  Ann. Sci. École Norm. Sup. (4) 39 (2006), 513–526, Definition 3.4 and §4.
-/

public section

namespace TauCeti.ADLV

variable {K : Type*} [Field K] {v : AddValuation K (WithTop ℤ)} {h : ℕ}

/-! ### Normalizing by powers of `ϖ` -/

/-- An `O`-submodule is stable under multiplication by elements of nonnegative valuation. -/
private theorem smul_mem_of_nonneg {M : Submodule (AddValuation.toValuation v).integer (Fin h → K)}
    {c : K} (hc : 0 ≤ v c) {x : Fin h → K} (hx : x ∈ M) : c • x ∈ M := by
  have := M.smul_mem ⟨c, (AddValuation.mem_integer_toValuation_iff v).mpr hc⟩ hx
  rwa [Subring.smul_def] at this

/-- `ϖ^(-n) b σ(x)` has leading index `ℓ(x) + m - n h`. -/
theorem leadingIndex_inv_pow_smul_superbasicFrobenius [NeZero h] {m : ℕ} {σ : K →+* K} {ϖ : K}
    (hσ : ∀ c, v (σ c) = v c) (hϖ : v ϖ = 1) (n : ℕ) (x : Fin h → K) :
    leadingIndex v ((ϖ ^ n)⁻¹ • superbasicFrobenius m σ ϖ x) =
      leadingIndex v x + (((m : ℤ) - n * h : ℤ) : WithTop ℤ) := by
  have hc : v (ϖ ^ n)⁻¹ = ((-n : ℤ) : WithTop ℤ) := by
    rw [v.map_inv, v.map_pow, hϖ, nsmul_one, ← WithTop.coe_natCast,
      WithTop.LinearOrderedAddCommGroup.coe_neg]
  rw [leadingIndex_smul hc, leadingIndex_superbasicFrobenius hσ hϖ, add_assoc,
    ← WithTop.coe_natCast, ← WithTop.coe_add]
  congr 2
  ring

/-! ### Viehmann's function `φ_M` -/

variable (v) in
open Classical in
/-- Viehmann's function `φ_M : ℤ → ℕ ∪ {-∞}` of an `O`-submodule `M ⊆ K^h` ([Vie06, §4]), with
`⊥` standing for `-∞`: it is `⊥` off the set `A(M)` of leading indices of `M`, and at `a ∈ A(M)`
it is the largest `n` such that `ϖ^(-n) b σ(x) ∈ M` for some `x ∈ M` of leading index `a`, where
`b σ` is the superbasic Frobenius `TauCeti.ADLV.superbasicFrobenius m σ ϖ`. -/
noncomputable def frobeniusDivisibility [NeZero h] (m : ℕ) (σ : K →+* K) (ϖ : K)
    (M : Submodule (AddValuation.toValuation v).integer (Fin h → K)) (a : ℤ) : WithBot ℕ :=
  if a ∈ leadingIndices v (M : Set (Fin h → K)) then
    ((sSup {n : ℕ | ∃ x ∈ M, leadingIndex v x = a ∧
      (ϖ ^ n)⁻¹ • superbasicFrobenius m σ ϖ x ∈ M} : ℕ) : WithBot ℕ)
  else ⊥

variable [NeZero h] {m : ℕ} {σ : K →+* K} {ϖ : K}
  {M : Submodule (AddValuation.toValuation v).integer (Fin h → K)} {a : ℤ}

/-- On `A(M)`, `φ_M a` is the supremum of the `n` such that `ϖ^(-n) b σ(x) ∈ M` for some `x ∈ M`
of leading index `a`. -/
theorem frobeniusDivisibility_of_mem (ha : a ∈ leadingIndices v (M : Set (Fin h → K))) :
    frobeniusDivisibility v m σ ϖ M a = ((sSup {n : ℕ | ∃ x ∈ M, leadingIndex v x = a ∧
      (ϖ ^ n)⁻¹ • superbasicFrobenius m σ ϖ x ∈ M} : ℕ) : WithBot ℕ) := by
  simp [frobeniusDivisibility, ha]

/-- Off `A(M)`, `φ_M` is `⊥`. -/
theorem frobeniusDivisibility_of_notMem (ha : a ∉ leadingIndices v (M : Set (Fin h → K))) :
    frobeniusDivisibility v m σ ϖ M a = ⊥ := by
  simp [frobeniusDivisibility, ha]

/-- `φ_M` is `⊥` exactly off `A(M)`. -/
@[simp]
theorem frobeniusDivisibility_eq_bot_iff :
    frobeniusDivisibility v m σ ϖ M a = ⊥ ↔ a ∉ leadingIndices v (M : Set (Fin h → K)) := by
  by_cases ha : a ∈ leadingIndices v (M : Set (Fin h → K))
  · simp [frobeniusDivisibility_of_mem ha, ha]
  · simp [frobeniusDivisibility_of_notMem ha, ha]

/-- If `ϖ^(-n) b σ(x) ∈ M` for `x` of leading index `a`, then `a + m - n h ∈ A(M)`. -/
private theorem add_sub_mul_mem_leadingIndices (hσ : ∀ c, v (σ c) = v c) (hϖ : v ϖ = 1)
    {x : Fin h → K} (hx : leadingIndex v x = a) {n : ℕ}
    (hn : (ϖ ^ n)⁻¹ • superbasicFrobenius m σ ϖ x ∈ M) :
    a + m - n * h ∈ leadingIndices v (M : Set (Fin h → K)) :=
  mem_leadingIndices.mpr ⟨_, hn, by
    rw [leadingIndex_inv_pow_smul_superbasicFrobenius hσ hϖ, hx, ← WithTop.coe_add]
    congr 1
    ring⟩

/-- The `n` with `ϖ^(-n) b σ(x) ∈ M` for some `x ∈ M` of leading index `a` are bounded. -/
private theorem bddAbove_setOf (hσ : ∀ c, v (σ c) = v c) (hϖ : v ϖ = 1)
    (hbdd : BddBelow (leadingIndices v (M : Set (Fin h → K)))) :
    BddAbove {n : ℕ | ∃ x ∈ M, leadingIndex v x = a ∧
      (ϖ ^ n)⁻¹ • superbasicFrobenius m σ ϖ x ∈ M} := by
  obtain ⟨L, hL⟩ := hbdd
  refine ⟨(a + m - L).toNat, fun n ⟨x, _, hx, hn⟩ => ?_⟩
  have hmem := hL (add_sub_mul_mem_leadingIndices hσ hϖ hx hn)
  have h1 : (1 : ℤ) ≤ h := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne h)
  have : (n : ℤ) ≤ n * h := le_mul_of_one_le_right (by positivity) h1
  omega

omit [NeZero h] in
/-- If `ϖ^(-k) z ∈ M` and `n ≤ k`, then `ϖ^(-n) z ∈ M`. -/
private theorem inv_pow_smul_mem_of_le (hϖ : v ϖ = 1) {z : Fin h → K} {n k : ℕ}
    (hz : (ϖ ^ k)⁻¹ • z ∈ M) (hnk : n ≤ k) : (ϖ ^ n)⁻¹ • z ∈ M := by
  have hϖ0 : ϖ ≠ 0 := v.ne_top_iff.mp (hϖ ▸ WithTop.one_ne_top)
  have : (ϖ ^ n)⁻¹ • z = ϖ ^ (k - n) • ((ϖ ^ k)⁻¹ • z) := by
    rw [smul_smul, ← Nat.sub_add_cancel hnk, pow_add, Nat.add_sub_cancel]
    field_simp
  rw [this]
  exact smul_mem_of_nonneg (by rw [v.map_pow, hϖ, nsmul_one]; exact_mod_cast Nat.zero_le _) hz

/-- `n ≤ φ_M a` exactly when some `x ∈ M` of leading index `a` has `ϖ^(-n) b σ(x) ∈ M`, for an
`O`-submodule `M` stable under `b σ` with leading indices bounded below. -/
theorem coe_le_frobeniusDivisibility_iff (hσ : ∀ c, v (σ c) = v c) (hϖ : v ϖ = 1)
    (hbdd : BddBelow (leadingIndices v (M : Set (Fin h → K))))
    (hΦ : ∀ x ∈ M, superbasicFrobenius m σ ϖ x ∈ M) {n : ℕ} :
    (n : WithBot ℕ) ≤ frobeniusDivisibility v m σ ϖ M a ↔
      ∃ x ∈ M, leadingIndex v x = a ∧ (ϖ ^ n)⁻¹ • superbasicFrobenius m σ ϖ x ∈ M := by
  constructor
  · intro hn
    have ha : a ∈ leadingIndices v (M : Set (Fin h → K)) := by
      by_contra ha
      rw [frobeniusDivisibility_of_notMem ha] at hn
      exact WithBot.not_coe_le_bot _ hn
    rw [frobeniusDivisibility_of_mem ha] at hn
    norm_cast at hn
    -- The supremum is attained, and smaller `n` are admissible as well.
    obtain ⟨x, hxM, hxa⟩ := mem_leadingIndices.mp ha
    obtain ⟨y, hyM, hya, hy⟩ := Nat.sSup_mem (s := {n : ℕ | ∃ x ∈ M, leadingIndex v x = a ∧
      (ϖ ^ n)⁻¹ • superbasicFrobenius m σ ϖ x ∈ M}) ⟨0, x, hxM, hxa, by simpa using hΦ x hxM⟩
      (bddAbove_setOf hσ hϖ hbdd)
    exact ⟨y, hyM, hya, inv_pow_smul_mem_of_le hϖ hy hn⟩
  · rintro ⟨x, hxM, hxa, hx⟩
    rw [frobeniusDivisibility_of_mem (mem_leadingIndices.mpr ⟨x, hxM, hxa⟩)]
    exact_mod_cast le_csSup (bddAbove_setOf hσ hϖ hbdd) ⟨x, hxM, hxa, hx⟩

/-- `φ_M` rises by at least one under adding `h` ([Vie06, §4]). -/
theorem frobeniusDivisibility_add_h (hσ : ∀ c, v (σ c) = v c) (hϖ : v ϖ = 1)
    (hbdd : BddBelow (leadingIndices v (M : Set (Fin h → K))))
    (hΦ : ∀ x ∈ M, superbasicFrobenius m σ ϖ x ∈ M) (a : ℤ) :
    frobeniusDivisibility v m σ ϖ M a + 1 ≤ frobeniusDivisibility v m σ ϖ M (a + h) := by
  by_cases ha : a ∈ leadingIndices v (M : Set (Fin h → K))
  · obtain ⟨p, hp⟩ : ∃ p : ℕ, frobeniusDivisibility v m σ ϖ M a = p :=
      ⟨_, frobeniusDivisibility_of_mem ha⟩
    obtain ⟨x, hxM, hxa, hx⟩ := (coe_le_frobeniusDivisibility_iff hσ hϖ hbdd hΦ).mp hp.ge
    rw [hp, ← Nat.cast_succ, coe_le_frobeniusDivisibility_iff hσ hϖ hbdd hΦ]
    -- `ϖ x` has leading index `a + h`, and `ϖ^(-(p+1)) b σ(ϖ x) = (σ(ϖ) / ϖ) ϖ^(-p) b σ(x)`.
    have hϖ0 : ϖ ≠ 0 := v.ne_top_iff.mp (hϖ ▸ WithTop.one_ne_top)
    refine ⟨ϖ • x, smul_mem_of_nonneg (by rw [hϖ]; exact zero_le_one) hxM, ?_, ?_⟩
    · rw [leadingIndex_smul (k := 1) (hϖ.trans WithTop.coe_one.symm), hxa, mul_one]
      norm_cast
    · have : (ϖ ^ (p + 1))⁻¹ • superbasicFrobenius m σ ϖ (ϖ • x) =
          (σ ϖ / ϖ) • ((ϖ ^ p)⁻¹ • superbasicFrobenius m σ ϖ x) := by
        rw [LinearMap.map_smulₛₗ, smul_smul, smul_smul]
        congr 1
        field_simp
        ring
      rw [this]
      refine smul_mem_of_nonneg ?_ hx
      rw [v.map_div, hσ, hϖ, ← WithTop.coe_one, ← WithTop.LinearOrderedAddCommGroup.coe_sub,
        sub_self, WithTop.coe_zero]
  · rw [frobeniusDivisibility_of_notMem ha, WithBot.bot_add]
    exact bot_le

/-- `φ_M a` is at most the jump `max {n | a + m - n h ∈ A(M)}` of `A(M)` ([Vie06, §4]). -/
theorem frobeniusDivisibility_le_semiModuleJump (hσ : ∀ c, v (σ c) = v c) (hϖ : v ϖ = 1)
    (hbdd : BddBelow (leadingIndices v (M : Set (Fin h → K)))) (a : ℤ) :
    frobeniusDivisibility v m σ ϖ M a ≤
      semiModuleJump m h (leadingIndices v (M : Set (Fin h → K))) a := by
  by_cases ha : a ∈ leadingIndices v (M : Set (Fin h → K))
  · rw [frobeniusDivisibility_of_mem ha]
    norm_cast
    rcases Set.eq_empty_or_nonempty {n : ℕ | ∃ x ∈ M, leadingIndex v x = a ∧
      (ϖ ^ n)⁻¹ • superbasicFrobenius m σ ϖ x ∈ M} with hS | hS
    · simp [hS]
    refine csSup_le hS fun n ⟨x, _, hxa, hn⟩ => ?_
    have hmem := add_sub_mul_mem_leadingIndices hσ hϖ hxa hn
    exact (isGreatest_semiModuleJump (Nat.pos_of_ne_zero (NeZero.ne h)) hbdd ⟨n, hmem⟩).2 hmem
  · rw [frobeniusDivisibility_of_notMem ha]
    exact bot_le

/-- **Equality on half-lines** ([Vie06, §4]). If `A(M)` contains every integer `≥ a` and `M`
contains every vector of large enough leading index, then `φ_M a` is the jump
`max {n | a + m - n h ∈ A(M)}` of `A(M)`, for `σ` surjective. -/
theorem frobeniusDivisibility_eq_semiModuleJump (hσ : ∀ c, v (σ c) = v c)
    (hσs : Function.Surjective σ) (hϖ : v ϖ = 1) {N : ℤ}
    (hN : ∀ y : Fin h → K, (N : WithTop ℤ) ≤ leadingIndex v y → y ∈ M)
    (ha : Set.Ici a ⊆ leadingIndices v (M : Set (Fin h → K))) :
    frobeniusDivisibility v m σ ϖ M a =
      semiModuleJump m h (leadingIndices v (M : Set (Fin h → K))) a := by
  have hϖ0 : ϖ ≠ 0 := v.ne_top_iff.mp (hϖ ▸ WithTop.one_ne_top)
  -- The admissible `n` are exactly those with `a + m - n h ∈ A(M)`.
  have hS : {n : ℕ | ∃ x ∈ M, leadingIndex v x = a ∧
      (ϖ ^ n)⁻¹ • superbasicFrobenius m σ ϖ x ∈ M} =
      {n : ℕ | a + m - (n : ℤ) * h ∈ leadingIndices v (M : Set (Fin h → K))} := by
    ext n
    refine ⟨fun ⟨x, _, hxa, hn⟩ => add_sub_mul_mem_leadingIndices hσ hϖ hxa hn, fun hn => ?_⟩
    obtain ⟨w, hwM, hw⟩ := mem_leadingIndices.mp hn
    -- Take `x` with `b σ(x) = ϖ^n w`; it has leading index `a`, so it lies in `M`.
    obtain ⟨x, hx⟩ := superbasicFrobenius_surjective (m := m) hσs hϖ0 (ϖ ^ n • w)
    have hxa : leadingIndex v x = a := by
      have h1 := leadingIndex_superbasicFrobenius (m := m) hσ hϖ x
      have h2 : v (ϖ ^ n) = ((n : ℤ) : WithTop ℤ) := by
        rw [v.map_pow, hϖ, nsmul_one, WithTop.coe_natCast]
      rw [hx, leadingIndex_smul h2, hw, ← WithTop.coe_add] at h1
      induction hℓ : leadingIndex v x using WithTop.recTopCoe with
      | top =>
        rw [hℓ, WithTop.top_add] at h1
        exact absurd h1 WithTop.coe_ne_top
      | coe c =>
        rw [hℓ, ← WithTop.coe_natCast, ← WithTop.coe_add, WithTop.coe_inj] at h1
        rw [WithTop.coe_inj]
        linarith
    refine ⟨x, mem_of_Ici_subset_leadingIndices hN ha hxa.ge, hxa, ?_⟩
    rw [hx, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ hϖ0), one_smul]
    exact hwM
  rw [frobeniusDivisibility_of_mem (ha Set.self_mem_Ici), hS, semiModuleJump_def]

/-- **Central shift.** Multiplying the superbasic element `b` by `ϖ ^ k`, which replaces `m` by
`m + k h`, raises `φ_M` by `k`. -/
theorem frobeniusDivisibility_add_mul_left (hσ : ∀ c, v (σ c) = v c) (hϖ : v ϖ = 1)
    (hbdd : BddBelow (leadingIndices v (M : Set (Fin h → K))))
    (hΦ : ∀ x ∈ M, superbasicFrobenius m σ ϖ x ∈ M) (k : ℕ) (a : ℤ) :
    frobeniusDivisibility v (m + k * h) σ ϖ M a = frobeniusDivisibility v m σ ϖ M a + k := by
  have hϖ0 : ϖ ≠ 0 := v.ne_top_iff.mp (hϖ ▸ WithTop.one_ne_top)
  by_cases ha : a ∈ leadingIndices v (M : Set (Fin h → K))
  · have hΦ' : ∀ x ∈ M, superbasicFrobenius (m + k * h) σ ϖ x ∈ M := fun x hx => by
      rw [superbasicFrobenius_add_mul]
      exact smul_mem_of_nonneg (by rw [v.map_pow, hϖ, nsmul_one]; exact_mod_cast Nat.zero_le k)
        (hΦ x hx)
    obtain ⟨p, hp⟩ : ∃ p : ℕ, frobeniusDivisibility v m σ ϖ M a = p :=
      ⟨_, frobeniusDivisibility_of_mem ha⟩
    obtain ⟨q, hq⟩ : ∃ q : ℕ, frobeniusDivisibility v (m + k * h) σ ϖ M a = q :=
      ⟨_, frobeniusDivisibility_of_mem ha⟩
    rw [hp, hq, ← Nat.cast_add, Nat.cast_inj]
    refine le_antisymm ?_ ?_
    · -- A witness for `q > k` with `ϖ^k b` is a witness for `q - k` with `b`.
      by_contra hlt
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (le_of_lt (lt_of_le_of_lt (Nat.le_add_left k p)
        (not_le.mp hlt)))
      obtain ⟨x, hxM, hxa, hx⟩ := (coe_le_frobeniusDivisibility_iff hσ hϖ hbdd hΦ').mp hq.ge
      have : (r : WithBot ℕ) ≤ frobeniusDivisibility v m σ ϖ M a := by
        refine (coe_le_frobeniusDivisibility_iff hσ hϖ hbdd hΦ).mpr ⟨x, hxM, hxa, ?_⟩
        rw [superbasicFrobenius_add_mul, smul_smul] at hx
        convert hx using 2
        field_simp
        ring
      rw [hp, Nat.cast_le] at this
      omega
    · rw [← Nat.cast_le (α := WithBot ℕ), ← hq, coe_le_frobeniusDivisibility_iff hσ hϖ hbdd hΦ']
      obtain ⟨x, hxM, hxa, hx⟩ := (coe_le_frobeniusDivisibility_iff hσ hϖ hbdd hΦ).mp hp.ge
      refine ⟨x, hxM, hxa, ?_⟩
      rw [superbasicFrobenius_add_mul, smul_smul]
      convert hx using 2
      field_simp
      ring
  · rw [frobeniusDivisibility_of_notMem ha, frobeniusDivisibility_of_notMem ha, WithBot.bot_add]

/-- **The standard lattice.** For the standard lattice `O^h` and `a ≥ 0`,
`φ (a) = ⌊(a + m) / h⌋`; for instance `φ (a) = ⌊(a + 1) / 2⌋` for `h = 2` and `m = 1`. -/
theorem frobeniusDivisibility_span_single (hσ : ∀ c, v (σ c) = v c) (hϖ : v ϖ = 1)
    (ha : 0 ≤ a) :
    frobeniusDivisibility v m σ ϖ (Submodule.span (AddValuation.toValuation v).integer
      (Set.range fun i : Fin h => Pi.single i (1 : K))) a = ((a + m) / h).toNat := by
  have hh : (0 : ℤ) < h := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne h)
  have hA := leadingIndices_span_single (v := v) (h := h) hϖ
  have ha' : a ∈ leadingIndices v (Submodule.span (AddValuation.toValuation v).integer
      (Set.range fun i : Fin h => Pi.single i (1 : K)) : Set (Fin h → K)) := by
    rw [hA]
    exact ha
  -- Every vector of nonnegative leading index lies in `O^h`, so the admissible `n` are those
  -- with `a + m - n h ≥ 0`.
  have hS : {n : ℕ | ∃ x ∈ Submodule.span (AddValuation.toValuation v).integer
      (Set.range fun i : Fin h => Pi.single i (1 : K)), leadingIndex v x = a ∧
      (ϖ ^ n)⁻¹ • superbasicFrobenius m σ ϖ x ∈ Submodule.span
        (AddValuation.toValuation v).integer (Set.range fun i : Fin h => Pi.single i (1 : K))} =
      {n : ℕ | (n : ℤ) * h ≤ a + m} := by
    ext n
    constructor
    · rintro ⟨x, -, hxa, hn⟩
      have := add_sub_mul_mem_leadingIndices hσ hϖ hxa hn
      rw [hA, Set.mem_Ici] at this
      exact (sub_nonneg.mp this)
    · intro hn
      obtain ⟨x, hxM, hxa⟩ := mem_leadingIndices.mp ha'
      refine ⟨x, hxM, hxa, ?_⟩
      rw [mem_span_single_iff, leadingIndex_inv_pow_smul_superbasicFrobenius hσ hϖ, hxa,
        ← WithTop.coe_add, ← WithTop.coe_zero, WithTop.coe_le_coe]
      have hn' : (n : ℤ) * h ≤ a + m := hn
      linarith
  rw [frobeniusDivisibility_of_mem ha', hS]
  have hnn : 0 ≤ (a + m) / h := Int.ediv_nonneg (by positivity) hh.le
  congr 1
  refine IsGreatest.csSup_eq ⟨?_, fun n hn => ?_⟩
  · simp only [Set.mem_ofPred_eq, Int.toNat_of_nonneg hnn]
    exact Int.ediv_mul_le _ hh.ne'
  · rw [← Int.ofNat_le, Int.toNat_of_nonneg hnn]
    exact (Int.le_ediv_iff_mul_le hh).mpr hn

end TauCeti.ADLV
