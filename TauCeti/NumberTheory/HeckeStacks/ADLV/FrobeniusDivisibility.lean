/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeStacks.ADLV.LeadingIndex
public import TauCeti.NumberTheory.HeckeStacks.ADLV.SuperbasicPhi
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.FieldSimp
import TauCeti.Algebra.Module.LinearMap.DivisionRing
import TauCeti.RingTheory.Valuation.AddValuation

/-!
# Frobenius divisibility of superbasic lattices

Let `K` be a field with an additive valuation `v : K → ℤ ∪ {∞}`, valuation ring `O` and an
element `ϖ` of valuation `1`, and let `σ` be a ring endomorphism of `K` preserving `v`. For the
superbasic element `b e_i = e_{i+m}` of `GL_h` (where `e_{i+h} = ϖ e_i`) write
`Φ = TauCeti.ADLV.superbasicFrobenius m σ ϖ` for the `σ`-semilinear map `x ↦ b σ(x)`. For an
`O`-submodule `M` of `K^h`, Viehmann's function `φ_M : ℤ → ℕ ∪ {-∞}` ([Vie06, §4]) is
`TauCeti.ADLV.frobeniusDivisibility v m σ ϖ M`: it is `-∞` off the set `A(M)` of leading indices
(`TauCeti.ADLV.leadingIndices`), and at `a ∈ A(M)` it is the supremum in `ℕ` of the `n` such
that `ϖ^(-n) Φ(x) ∈ M` for some `x ∈ M` of leading index `a`. For `M` stable under `Φ` with `A(M)`
bounded below this supremum is attained, so it is the largest such `n`
(`TauCeti.ADLV.coe_le_frobeniusDivisibility_iff`); otherwise the set of such `n` may be empty or
unbounded, and `sSup` on `ℕ` then returns the junk value `0`.

On the affine Deligne–Lusztig variety of `b`, Viehmann labels the stratum containing a lattice
`M` by the pair `(A(M), φ_M)`, an extended semi-module (`TauCeti.ExtendedSemiModule`). This file
proves that, for a lattice `M` stable under `Φ`, the function `φ_M` satisfies the conditions on
`φ` in the definition of an extended semi-module other than the decomposition into sequences, for
which see `TauCeti.NumberTheory.HeckeStacks.ADLV.ExtendedSemiModule`:

* it is `-∞` exactly off `A(M)`;
* `φ_M (a + h) ≥ φ_M a + 1`;
* `φ_M a` is at most the jump `TauCeti.semiModuleJump m h (A(M)) a`, with equality as soon as
  `A(M)` contains every integer `≥ a`; this equality is proved for `σ` surjective, as the
  Frobenius of `W(k)[1/p]` or of `k((t))` is for a perfect field `k`.

The other ingredient of this equality is that a submodule `M` whose set `A(M)` contains `[a, ∞)`
contains every vector of leading index at least `a`
(`TauCeti.ADLV.mem_of_Ici_subset_leadingIndices`).

Multiplying `b` by `ϖ ^ k` replaces `m` by `m + k h` and raises `φ_M` by `k` on `A(M)`
(`TauCeti.ADLV.frobeniusDivisibility_add_mul_left`), matching
`TauCeti.ExtendedSemiModule.centralShift`.
For the standard lattice `O^h` one gets `φ (a) = ⌊(a + m) / h⌋` for every `a ≥ 0`
(`TauCeti.ADLV.frobeniusDivisibility_span_single`).

## Main definitions

* `TauCeti.ADLV.frobeniusDivisibility v m σ ϖ M`: Viehmann's function `φ_M`.
* `TauCeti.ADLV.superlevel`: the submodule of the `x ∈ M` with `ϖ^(-n) Φ(x) ∈ M`.

## Main results

* `TauCeti.ADLV.coe_le_frobeniusDivisibility_iff`: `n ≤ φ_M a` exactly when some `x ∈ M` of
  leading index `a` has `ϖ^(-n) Φ(x) ∈ M`.
* `TauCeti.ADLV.leadingIndices_superlevel`: the leading indices of the `n`-th superlevel lattice are
  the `a` with `n ≤ φ_M a`.
* `TauCeti.ADLV.frobeniusDivisibility_add_h`: `φ_M a + 1 ≤ φ_M (a + h)`.
* `TauCeti.ADLV.frobeniusDivisibility_le_semiModuleJump` and
  `TauCeti.ADLV.frobeniusDivisibility_eq_semiModuleJump`: `φ_M` is bounded by the jump of `A(M)`,
  with equality on every half-line contained in `A(M)` when `σ` is surjective.
* `TauCeti.ADLV.frobeniusDivisibility_add_mul_left`: the central shift raises `φ_M` by `k`.
* `TauCeti.ADLV.frobeniusDivisibility_map_superbasicFrobenius`: for `σ` fixing `ϖ`, the linear
  superbasic map `b_n` translates `φ` by `n`, `φ_{b_n M}(a + n) = φ_M(a)`.
* `TauCeti.ADLV.frobeniusDivisibility_span_single`: `φ` of the standard lattice.
* `Submodule.superbasicPhi_eq_frobeniusDivisibility`: for stable submodules `M` with `A(M)` bounded
  below, `φ_M` agrees with `Submodule.superbasicPhi`, for which
  `Submodule.superbasicPhi_add_of_coe_eq_image` is the translation by `b_n`.

## References

* [Vie06] E. Viehmann, *The dimension of some affine Deligne–Lusztig varieties*,
  Ann. Sci. École Norm. Sup. (4) 39 (2006), 513–526, Definition 3.4 and §4.
-/

public section

namespace TauCeti.ADLV

variable {K : Type*} [Field K] {v : AddValuation K (WithTop ℤ)} {h : ℕ}

/-! ### Normalizing by powers of `ϖ` -/

/-- `ϖ^(-n) b σ(x)` has leading index `ℓ(x) + m - n h`. -/
theorem leadingIndex_inv_pow_smul_superbasicFrobenius [NeZero h] {m : ℕ} {σ : K →+* K} {ϖ : K}
    (hσ : ∀ c, v (σ c) = v c) (hϖ : v ϖ = 1) (n : ℕ) (x : Fin h → K) :
    leadingIndex v ((ϖ ^ n)⁻¹ • superbasicFrobenius m σ ϖ x) =
      leadingIndex v x + (((m : ℤ) - n * h : ℤ) : WithTop ℤ) := by
  have hc : v (ϖ ^ n)⁻¹ = ((-n : ℤ) : WithTop ℤ) := by
    simp [v.map_inv, AddValuation.map_pow_of_map_eq_one hϖ]
  rw [leadingIndex_smul hc, leadingIndex_superbasicFrobenius hσ hϖ, add_assoc,
    ← WithTop.coe_natCast, ← WithTop.coe_add]
  congr 2
  ring

/-- The map `ϖ^(-n) Φ` carries vectors of leading index at least `a` to vectors of leading index at
least `a + m - n h`. -/
theorem inv_pow_smul_superbasicFrobenius_mem_leadingIndexSubmodule [NeZero h] {m : ℕ}
    {σ : K →+* K} {ϖ : K} (hσ : ∀ c, v (σ c) = v c) (hϖ : v ϖ = 1) {n : ℕ} {a b : ℤ}
    (hb : b ≤ a + (m - n * h)) {z : Fin h → K} (hz : z ∈ leadingIndexSubmodule v h a) :
    (ϖ ^ n)⁻¹ • superbasicFrobenius m σ ϖ z ∈ leadingIndexSubmodule v h b := by
  rw [mem_leadingIndexSubmodule] at hz ⊢
  rw [leadingIndex_inv_pow_smul_superbasicFrobenius hσ hϖ]
  refine (WithTop.coe_le_coe.mpr hb).trans ?_
  rw [WithTop.coe_add]
  exact add_le_add_left hz _

/-! ### Viehmann's function `φ_M` -/

variable (v) in
/-- The admissible exponents at `a`: the `n` such that `ϖ^(-n) b σ(x) ∈ M` for some `x ∈ M` of
leading index `a`. On `A(M)`, `φ_M a` is their supremum. -/
private def admissibleExponents [NeZero h] (m : ℕ) (σ : K →+* K) (ϖ : K)
    (M : Submodule (AddValuation.toValuation v).integer (Fin h → K)) (a : ℤ) : Set ℕ :=
  {n | ∃ x ∈ M, leadingIndex v x = a ∧ (ϖ ^ n)⁻¹ • superbasicFrobenius m σ ϖ x ∈ M}

private theorem mem_admissibleExponents [NeZero h] {m : ℕ} {σ : K →+* K} {ϖ : K}
    {M : Submodule (AddValuation.toValuation v).integer (Fin h → K)} {a : ℤ} {n : ℕ} :
    n ∈ admissibleExponents v m σ ϖ M a ↔
      ∃ x ∈ M, leadingIndex v x = a ∧ (ϖ ^ n)⁻¹ • superbasicFrobenius m σ ϖ x ∈ M :=
  Iff.rfl

variable (v) in
open Classical in
/-- Viehmann's function `φ_M : ℤ → ℕ ∪ {-∞}` of an `O`-submodule `M ⊆ K^h` ([Vie06, §4]), with
`⊥` standing for `-∞`: it is `⊥` off the set `A(M)` of leading indices of `M`, and at `a ∈ A(M)`
it is the supremum in `ℕ` of the `n` such that `ϖ^(-n) b σ(x) ∈ M` for some `x ∈ M` of leading
index `a`, where `b σ` is the superbasic Frobenius `TauCeti.ADLV.superbasicFrobenius m σ ϖ`.

When `M` is stable under `b σ` and `A(M)` is bounded below, this supremum is attained, so it is
the largest such `n` (`TauCeti.ADLV.coe_le_frobeniusDivisibility_iff`). Otherwise the set of such
`n` may be empty or unbounded, and `sSup` on `ℕ` then returns the junk value `0`. -/
noncomputable def frobeniusDivisibility [NeZero h] (m : ℕ) (σ : K →+* K) (ϖ : K)
    (M : Submodule (AddValuation.toValuation v).integer (Fin h → K)) (a : ℤ) : WithBot ℕ :=
  if a ∈ leadingIndices v (M : Set (Fin h → K)) then
    ((sSup (admissibleExponents v m σ ϖ M a) : ℕ) : WithBot ℕ)
  else ⊥

variable [NeZero h] {m : ℕ} {σ : K →+* K} {ϖ : K}
  {M : Submodule (AddValuation.toValuation v).integer (Fin h → K)} {a : ℤ}

/-- On `A(M)`, `φ_M a` is the supremum of the admissible exponents. -/
private theorem frobeniusDivisibility_eq_sSup (ha : a ∈ leadingIndices v (M : Set (Fin h → K))) :
    frobeniusDivisibility v m σ ϖ M a = ((sSup (admissibleExponents v m σ ϖ M a) : ℕ) :
      WithBot ℕ) := by
  simp [frobeniusDivisibility, ha]

/-- On `A(M)`, `φ_M a` is the supremum of the `n` such that `ϖ^(-n) b σ(x) ∈ M` for some `x ∈ M`
of leading index `a`. -/
theorem frobeniusDivisibility_of_mem (ha : a ∈ leadingIndices v (M : Set (Fin h → K))) :
    frobeniusDivisibility v m σ ϖ M a = ((sSup {n : ℕ | ∃ x ∈ M, leadingIndex v x = a ∧
      (ϖ ^ n)⁻¹ • superbasicFrobenius m σ ϖ x ∈ M} : ℕ) : WithBot ℕ) :=
  frobeniusDivisibility_eq_sSup ha

/-- Off `A(M)`, `φ_M` is `⊥`. -/
theorem frobeniusDivisibility_of_notMem (ha : a ∉ leadingIndices v (M : Set (Fin h → K))) :
    frobeniusDivisibility v m σ ϖ M a = ⊥ := by
  simp [frobeniusDivisibility, ha]

/-- `φ_M` is `⊥` exactly off `A(M)`. -/
@[simp]
theorem frobeniusDivisibility_eq_bot_iff :
    frobeniusDivisibility v m σ ϖ M a = ⊥ ↔ a ∉ leadingIndices v (M : Set (Fin h → K)) := by
  by_cases ha : a ∈ leadingIndices v (M : Set (Fin h → K))
  · simp [frobeniusDivisibility_eq_sSup ha, ha]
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

/-- Every admissible exponent at `a` is at most the jump of `A(M)` at `a`. -/
private theorem le_semiModuleJump_of_mem_admissibleExponents (hσ : ∀ c, v (σ c) = v c)
    (hϖ : v ϖ = 1) (hbdd : BddBelow (leadingIndices v (M : Set (Fin h → K)))) {n : ℕ}
    (hn : n ∈ admissibleExponents v m σ ϖ M a) :
    n ≤ semiModuleJump m h (leadingIndices v (M : Set (Fin h → K))) a := by
  obtain ⟨x, _, hxa, hx⟩ := hn
  have hmem := add_sub_mul_mem_leadingIndices hσ hϖ hxa hx
  exact (isGreatest_semiModuleJump (Nat.pos_of_ne_zero (NeZero.ne h)) hbdd ⟨n, hmem⟩).2 hmem

/-- The admissible exponents at `a` are bounded above. -/
private theorem bddAbove_admissibleExponents (hσ : ∀ c, v (σ c) = v c) (hϖ : v ϖ = 1)
    (hbdd : BddBelow (leadingIndices v (M : Set (Fin h → K)))) :
    BddAbove (admissibleExponents v m σ ϖ M a) :=
  ⟨_, fun _ hn => le_semiModuleJump_of_mem_admissibleExponents hσ hϖ hbdd hn⟩

/-- The admissible exponents at `a` are at most `φ_M a`. -/
private theorem coe_le_frobeniusDivisibility_of_mem_admissibleExponents (hσ : ∀ c, v (σ c) = v c)
    (hϖ : v ϖ = 1) (hbdd : BddBelow (leadingIndices v (M : Set (Fin h → K)))) {n : ℕ}
    (hn : n ∈ admissibleExponents v m σ ϖ M a) : n ≤ frobeniusDivisibility v m σ ϖ M a := by
  obtain ⟨x, hxM, hxa, -⟩ := mem_admissibleExponents.mp hn
  rw [frobeniusDivisibility_eq_sSup (mem_leadingIndices.mpr ⟨x, hxM, hxa⟩)]
  exact_mod_cast le_csSup (bddAbove_admissibleExponents hσ hϖ hbdd) hn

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
    rw [frobeniusDivisibility_eq_sSup ha] at hn
    norm_cast at hn
    -- The supremum is attained, and smaller `n` are admissible as well.
    obtain ⟨x, hxM, hxa⟩ := mem_leadingIndices.mp ha
    obtain ⟨y, hyM, hya, hy⟩ := Nat.sSup_mem (s := admissibleExponents v m σ ϖ M a)
      ⟨0, x, hxM, hxa, by simpa using hΦ x hxM⟩ (bddAbove_admissibleExponents hσ hϖ hbdd)
    exact ⟨y, hyM, hya, AddValuation.inv_pow_smul_mem_of_le
      (AddValuation.ne_zero_of_map_eq_one hϖ) (zero_le_one.trans_eq hϖ.symm) hy hn⟩
  · exact fun hn => coe_le_frobeniusDivisibility_of_mem_admissibleExponents hσ hϖ hbdd
      (mem_admissibleExponents.mpr hn)

/-! ### The superlevel lattices of `φ_M` -/

/-- The `O`-submodule of the `x ∈ M` with `ϖ^(-n) Φ(x) ∈ M`. If `v ϖ = 1`, `A(M)` is bounded below
and `M` is stable under `Φ`, then its leading indices are the `a` with `n ≤ φ_M a`
(`TauCeti.ADLV.leadingIndices_superlevel`). -/
def superlevel (hσ : ∀ c, v (σ c) = v c) (m : ℕ) (ϖ : K)
    (M : Submodule (AddValuation.toValuation v).integer (Fin h → K)) (n : ℕ) :
    Submodule (AddValuation.toValuation v).integer (Fin h → K) where
  carrier := {x | x ∈ M ∧ (ϖ ^ n)⁻¹ • superbasicFrobenius m σ ϖ x ∈ M}
  add_mem' hx hy := ⟨M.add_mem hx.1 hy.1, by
    rw [map_add, smul_add]
    exact M.add_mem hx.2 hy.2⟩
  zero_mem' := by simp
  smul_mem' c x hx := ⟨M.smul_mem c hx.1, by
    rw [Subring.smul_def, LinearMap.map_smulₛₗ, smul_comm]
    refine AddValuation.smul_mem_of_nonneg ?_ hx.2
    rw [hσ]
    exact (AddValuation.mem_integer_toValuation_iff v).mp c.property⟩

section Superlevel

variable (hσ : ∀ c, v (σ c) = v c)

/-- A vector `x` lies in the `n`-th superlevel lattice of `M` exactly when `x ∈ M` and
`ϖ^(-n) Φ(x) ∈ M`. -/
@[simp]
theorem mem_superlevel {n : ℕ} {x : Fin h → K} :
    x ∈ superlevel hσ m ϖ M n ↔ x ∈ M ∧ (ϖ ^ n)⁻¹ • superbasicFrobenius m σ ϖ x ∈ M :=
  Iff.rfl

/-- The superlevel lattices of `M` are contained in `M`. -/
theorem superlevel_le (n : ℕ) : superlevel hσ m ϖ M n ≤ M :=
  fun _ hx => ((mem_superlevel hσ).mp hx).1

/-- The superlevel lattices of `M` decrease in `n`. -/
theorem superlevel_antitone (hϖ : v ϖ = 1) : Antitone (superlevel hσ m ϖ M) :=
  fun _ _ hn _ hx => (mem_superlevel hσ).mpr ⟨((mem_superlevel hσ).mp hx).1,
    AddValuation.inv_pow_smul_mem_of_le (AddValuation.ne_zero_of_map_eq_one hϖ)
      (zero_le_one.trans_eq hϖ.symm) ((mem_superlevel hσ).mp hx).2 hn⟩

/-- If `M` is stable under `Φ` and `A(M)` is bounded below, then the leading indices of the `n`-th
superlevel lattice of `M` are the `a` with `n ≤ φ_M a`. -/
theorem leadingIndices_superlevel (hϖ : v ϖ = 1)
    (hbdd : BddBelow (leadingIndices v (M : Set (Fin h → K))))
    (hΦ : ∀ x ∈ M, superbasicFrobenius m σ ϖ x ∈ M) (n : ℕ) :
    leadingIndices v (superlevel hσ m ϖ M n : Set (Fin h → K)) =
      {a | (n : WithBot ℕ) ≤ frobeniusDivisibility v m σ ϖ M a} := by
  ext a
  simp only [Set.mem_ofPred_eq, coe_le_frobeniusDivisibility_iff hσ hϖ hbdd hΦ, mem_leadingIndices,
    SetLike.mem_coe, mem_superlevel]
  exact ⟨fun ⟨x, ⟨hx, hx'⟩, ha⟩ => ⟨x, hx, ha, hx'⟩, fun ⟨x, hx, ha, hx'⟩ => ⟨x, ⟨hx, hx'⟩, ha⟩⟩

/-- If `A(M)` is bounded below and `φ_M a < n`, then `a` is not a leading index of the `n`-th
superlevel lattice of `M`: a vector of this lattice of leading index at least `a` has leading index
at least `a + 1`. -/
theorem mem_leadingIndexSubmodule_add_one_of_frobeniusDivisibility_lt (hϖ : v ϖ = 1)
    (hbdd : BddBelow (leadingIndices v (M : Set (Fin h → K)))) {n : ℕ}
    (ha : frobeniusDivisibility v m σ ϖ M a < n) {x : Fin h → K}
    (hx : x ∈ superlevel hσ m ϖ M n) (hxa : x ∈ leadingIndexSubmodule v h a) :
    x ∈ leadingIndexSubmodule v h (a + 1) := by
  refine mem_leadingIndexSubmodule_add_one_of_notMem (fun hmem => ha.not_ge ?_) hx hxa
  obtain ⟨y, hy, hya⟩ := mem_leadingIndices.mp hmem
  obtain ⟨hyM, hΦy⟩ := (mem_superlevel hσ).mp hy
  exact coe_le_frobeniusDivisibility_of_mem_admissibleExponents hσ hϖ hbdd
    (mem_admissibleExponents.mpr ⟨y, hyM, hya, hΦy⟩)

/-- Multiplication by `ϖ` carries the `n`-th superlevel lattice into the next one, and only the
vectors of `M` in the `n`-th superlevel lattice are carried there. -/
theorem smul_mem_superlevel_succ_iff (hϖ : v ϖ = 1) {n : ℕ} {x : Fin h → K} (hx : x ∈ M) :
    ϖ • x ∈ superlevel hσ m ϖ M (n + 1) ↔ x ∈ superlevel hσ m ϖ M n := by
  have hv : v (σ ϖ / ϖ) = 0 := by simp [v.map_div, hσ, hϖ]
  have hϖx : ϖ • x ∈ M := AddValuation.smul_mem_of_nonneg (zero_le_one.trans_eq hϖ.symm) hx
  rw [mem_superlevel, mem_superlevel, LinearMap.inv_pow_succ_smul_map_smul,
    AddValuation.smul_mem_iff_of_map_eq_zero hv, and_iff_right hx, and_iff_right hϖx]

end Superlevel

/-! ### Properties of `φ_M` -/

/-- `φ_M` rises by at least one under adding `h` ([Vie06, §4]). -/
theorem frobeniusDivisibility_add_h (hσ : ∀ c, v (σ c) = v c) (hϖ : v ϖ = 1)
    (hbdd : BddBelow (leadingIndices v (M : Set (Fin h → K))))
    (hΦ : ∀ x ∈ M, superbasicFrobenius m σ ϖ x ∈ M) (a : ℤ) :
    frobeniusDivisibility v m σ ϖ M a + 1 ≤ frobeniusDivisibility v m σ ϖ M (a + h) := by
  by_cases ha : a ∈ leadingIndices v (M : Set (Fin h → K))
  · obtain ⟨p, hp⟩ : ∃ p : ℕ, frobeniusDivisibility v m σ ϖ M a = p :=
      ⟨_, frobeniusDivisibility_eq_sSup ha⟩
    obtain ⟨x, hxM, hxa, hx⟩ := (coe_le_frobeniusDivisibility_iff hσ hϖ hbdd hΦ).mp hp.ge
    rw [hp, ← Nat.cast_succ, coe_le_frobeniusDivisibility_iff hσ hϖ hbdd hΦ]
    -- `ϖ x` has leading index `a + h` and lies in the next superlevel lattice.
    obtain ⟨hϖxM, hϖx⟩ := (mem_superlevel hσ).mp
      ((smul_mem_superlevel_succ_iff hσ hϖ hxM).mpr ((mem_superlevel hσ).mpr ⟨hxM, hx⟩))
    refine ⟨ϖ • x, hϖxM, ?_, hϖx⟩
    rw [leadingIndex_smul (k := 1) (hϖ.trans WithTop.coe_one.symm), hxa, mul_one]
    norm_cast
  · rw [frobeniusDivisibility_of_notMem ha, WithBot.bot_add]
    exact bot_le

/-- `φ_M a` is at most the jump `max {n | a + m - n h ∈ A(M)}` of `A(M)` ([Vie06, §4]). -/
theorem frobeniusDivisibility_le_semiModuleJump (hσ : ∀ c, v (σ c) = v c) (hϖ : v ϖ = 1)
    (hbdd : BddBelow (leadingIndices v (M : Set (Fin h → K)))) (a : ℤ) :
    frobeniusDivisibility v m σ ϖ M a ≤
      semiModuleJump m h (leadingIndices v (M : Set (Fin h → K))) a := by
  by_cases ha : a ∈ leadingIndices v (M : Set (Fin h → K))
  · rw [frobeniusDivisibility_eq_sSup ha]
    norm_cast
    rcases (admissibleExponents v m σ ϖ M a).eq_empty_or_nonempty with hS | hS
    · simp [hS]
    exact csSup_le hS fun _ hn => le_semiModuleJump_of_mem_admissibleExponents hσ hϖ hbdd hn
  · rw [frobeniusDivisibility_of_notMem ha]
    exact bot_le

/-- **Equality on half-lines** ([Vie06, §4]). If `A(M)` contains every integer `≥ a`,
then `φ_M a` is the jump `max {n | a + m - n h ∈ A(M)}` of `A(M)`, for `σ` surjective. -/
theorem frobeniusDivisibility_eq_semiModuleJump (hσ : ∀ c, v (σ c) = v c)
    (hσs : Function.Surjective σ) (hϖ : v ϖ = 1)
    (ha : Set.Ici a ⊆ leadingIndices v (M : Set (Fin h → K))) :
    frobeniusDivisibility v m σ ϖ M a =
      semiModuleJump m h (leadingIndices v (M : Set (Fin h → K))) a := by
  have hϖ0 := AddValuation.ne_zero_of_map_eq_one hϖ
  -- The admissible `n` are exactly those with `a + m - n h ∈ A(M)`.
  have hS : admissibleExponents v m σ ϖ M a =
      {n : ℕ | a + m - (n : ℤ) * h ∈ leadingIndices v (M : Set (Fin h → K))} := by
    ext n
    refine ⟨fun ⟨x, _, hxa, hn⟩ => add_sub_mul_mem_leadingIndices hσ hϖ hxa hn, fun hn => ?_⟩
    obtain ⟨w, hwM, hw⟩ := mem_leadingIndices.mp hn
    -- Take `x` with `b σ(x) = ϖ^n w`; it has leading index `a`, so it lies in `M`.
    obtain ⟨x, hx⟩ := superbasicFrobenius_surjective (m := m) hσs hϖ0.isUnit (ϖ ^ n • w)
    have hxa : leadingIndex v x = a := by
      rw [← leadingIndex_superbasicFrobenius_eq_add_iff (m := m) hσ hϖ, hx,
        leadingIndex_smul (AddValuation.map_pow_of_map_eq_one hϖ n), hw, ← WithTop.coe_add]
      congr 1
      ring
    refine ⟨x, mem_of_Ici_subset_leadingIndices ha hxa.ge, hxa, ?_⟩
    rw [hx, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ hϖ0), one_smul]
    exact hwM
  rw [frobeniusDivisibility_eq_sSup (ha Set.self_mem_Ici), hS, semiModuleJump_def]

/-- **Central shift.** Multiplying the superbasic element `b` by `ϖ ^ k`, which replaces `m` by
`m + k h`, raises `φ_M` by `k`. -/
theorem frobeniusDivisibility_add_mul_left (hσ : ∀ c, v (σ c) = v c) (hϖ : v ϖ = 1)
    (hbdd : BddBelow (leadingIndices v (M : Set (Fin h → K))))
    (hΦ : ∀ x ∈ M, superbasicFrobenius m σ ϖ x ∈ M) (k : ℕ) (a : ℤ) :
    frobeniusDivisibility v (m + k * h) σ ϖ M a = frobeniusDivisibility v m σ ϖ M a + k := by
  have hϖ0 := AddValuation.ne_zero_of_map_eq_one hϖ
  by_cases ha : a ∈ leadingIndices v (M : Set (Fin h → K))
  · have hΦ' : ∀ x ∈ M, superbasicFrobenius (m + k * h) σ ϖ x ∈ M := fun x hx => by
      rw [superbasicFrobenius_add_mul]
      refine AddValuation.smul_mem_of_nonneg ?_ (hΦ x hx)
      rw [AddValuation.map_pow_of_map_eq_one hϖ]
      exact_mod_cast k.zero_le
    obtain ⟨p, hp⟩ : ∃ p : ℕ, frobeniusDivisibility v m σ ϖ M a = p :=
      ⟨_, frobeniusDivisibility_eq_sSup ha⟩
    obtain ⟨q, hq⟩ : ∃ q : ℕ, frobeniusDivisibility v (m + k * h) σ ϖ M a = q :=
      ⟨_, frobeniusDivisibility_eq_sSup ha⟩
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

open scoped Pointwise in
/-- **Centralizer shift.** If `σ` fixes `ϖ`, the linear superbasic map `b_n` of slope `n / h`
commutes with `b σ`. It carries an `O`-submodule `M` to a submodule whose function `φ` is that of
`M` translated by `n`: `φ_{b_n M}(a + n) = φ_M(a)`. -/
theorem frobeniusDivisibility_map_superbasicFrobenius (hϖ : v ϖ = 1) (hfix : σ ϖ = ϖ) (n : ℕ)
    (a : ℤ) :
    frobeniusDivisibility v m σ ϖ (M.map ((superbasicFrobenius n (RingHom.id K) ϖ).restrictScalars
      (AddValuation.toValuation v).integer)) (a + n) = frobeniusDivisibility v m σ ϖ M a := by
  set T := superbasicFrobenius (h := h) n (RingHom.id K) ϖ
  have hT : Function.Injective T := (superbasicFrobenius_bijective Function.bijective_id
    (AddValuation.ne_zero_of_map_eq_one hϖ).isUnit).1
  have hℓ (x : Fin h → K) := leadingIndex_superbasicFrobenius_eq_add_iff (m := n) (x := x) (a := a)
    (σ := RingHom.id K) (fun _ => rfl) hϖ
  have hcomm (c : K) (x : Fin h → K) :
      c • superbasicFrobenius m σ ϖ (T x) = T (c • superbasicFrobenius m σ ϖ x) := by
    rw [map_smul, superbasicFrobenius_superbasicFrobenius_id_comm hfix]
  have hA : a + n ∈ leadingIndices v ((M.map (T.restrictScalars
      (AddValuation.toValuation v).integer) : Submodule _ _) : Set (Fin h → K)) ↔
      a ∈ leadingIndices v (M : Set (Fin h → K)) := by
    rw [Submodule.map_coe, LinearMap.coe_restrictScalars,
      leadingIndices_image_superbasicFrobenius (fun _ => rfl) hϖ, add_comm, ← vadd_eq_add,
      Set.vadd_mem_vadd_set_iff]
  by_cases ha : a ∈ leadingIndices v (M : Set (Fin h → K))
  · rw [frobeniusDivisibility_of_mem (hA.mpr ha), frobeniusDivisibility_of_mem ha]
    congr 2
    ext k
    simp only [Set.mem_ofPred_eq, Submodule.mem_map, LinearMap.coe_restrictScalars]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, hxa, y, hy, hyx⟩
      rw [hcomm] at hyx
      exact ⟨x, hx, (hℓ x).mp hxa, hT hyx ▸ hy⟩
    · rintro ⟨x, hx, hxa, hk⟩
      exact ⟨T x, ⟨x, hx, rfl⟩, (hℓ x).mpr hxa, _, hk, (hcomm _ x).symm⟩
  · rw [frobeniusDivisibility_of_notMem (mt hA.mp ha), frobeniusDivisibility_of_notMem ha]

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
  have hS : admissibleExponents v m σ ϖ (Submodule.span (AddValuation.toValuation v).integer
      (Set.range fun i : Fin h => Pi.single i (1 : K))) a = {n : ℕ | (n : ℤ) * h ≤ a + m} := by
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
  rw [frobeniusDivisibility_eq_sSup ha', hS]
  have hnn : 0 ≤ (a + m) / h := Int.ediv_nonneg (by positivity) hh.le
  congr 1
  refine IsGreatest.csSup_eq ⟨?_, fun n hn => ?_⟩
  · simp only [Set.mem_ofPred_eq, Int.toNat_of_nonneg hnn]
    exact Int.ediv_mul_le _ hh.ne'
  · rw [← Int.ofNat_le, Int.toNat_of_nonneg hnn]
    exact (Int.le_ediv_iff_mul_le hh).mpr hn

/-- Both forms of Viehmann's function agree on a submodule `M` that is stable under `Φ` and whose
set `A(M)` of leading indices is bounded below. The function `Submodule.superbasicPhi` is defined
over any ring of scalars, and `M'` is `M` as a submodule over the valuation ring. -/
theorem _root_.Submodule.superbasicPhi_eq_frobeniusDivisibility {R : Type*} [CommSemiring R]
    [Algebra R K] {M : Submodule R (Fin h → K)} {ϖ : R} (hϖ : v (algebraMap R K ϖ) = 1)
    (hσ : ∀ c, v (σ c) = v c) (hbdd : BddBelow (leadingIndices v (M : Set (Fin h → K))))
    (hF : ∀ x ∈ M, superbasicFrobenius m σ (algebraMap R K ϖ) x ∈ M)
    {M' : Submodule (AddValuation.toValuation v).integer (Fin h → K)}
    (hM : (M : Set (Fin h → K)) = M') :
    M.superbasicPhi v σ ϖ m = frobeniusDivisibility v m σ (algebraMap R K ϖ) M' := by
  have hmem (x : Fin h → K) : x ∈ M ↔ x ∈ M' := Set.ext_iff.mp hM x
  have hϖ0 := AddValuation.ne_zero_of_map_eq_one hϖ
  funext a
  refine eq_of_forall_le_iff fun n ↦ ?_
  induction n with
  | bot => simp
  | coe n =>
    refine (Submodule.coe_le_superbasicPhi_iff hϖ hσ hbdd).trans (Iff.trans ?_
      (coe_le_frobeniusDivisibility_iff hσ hϖ (hM ▸ hbdd) (by simpa only [hmem] using hF)).symm)
    refine exists_congr fun x ↦ and_congr (hmem x) (and_congr_right fun _ ↦ ?_)
    rw [Submodule.mem_smul_pointwise_iff_exists, ← map_pow]
    have h0 : algebraMap R K (ϖ ^ n) ≠ 0 := by simpa using pow_ne_zero n hϖ0
    refine ⟨fun ⟨y, hy, he⟩ ↦ ?_, fun hx ↦ ⟨_, (hmem _).mpr hx, ?_⟩⟩
    · rwa [← he, ← algebraMap_smul K (ϖ ^ n) y, inv_smul_smul₀ h0, ← hmem]
    · rw [← algebraMap_smul K (ϖ ^ n), smul_inv_smul₀ h0]

open scoped Pointwise in
/-- The shift for `Submodule.superbasicPhi`: if `σ` fixes `ϖ` and `M' = b_n M`, then
`φ_{M'}(a + n) = φ_M(a)`. -/
theorem _root_.Submodule.superbasicPhi_add_of_coe_eq_image {R : Type*} [CommSemiring R]
    [Algebra R K] {M M' : Submodule R (Fin h → K)} {ϖ : R} {n : ℕ}
    (hϖ : v (algebraMap R K ϖ) = 1) (hfix : σ (algebraMap R K ϖ) = algebraMap R K ϖ)
    (hM' : (M' : Set (Fin h → K)) =
      superbasicFrobenius n (RingHom.id K) (algebraMap R K ϖ) '' M) (a : ℤ) :
    M'.superbasicPhi v σ ϖ m (a + n) = M.superbasicPhi v σ ϖ m a := by
  set T := superbasicFrobenius (h := h) n (RingHom.id K) (algebraMap R K ϖ)
  have hinj : Function.Injective T :=
    (superbasicFrobenius_bijective Function.bijective_id
      (AddValuation.ne_zero_of_map_eq_one hϖ).isUnit).injective
  have hT (x : Fin h → K) := leadingIndex_superbasicFrobenius_eq_add_iff (m := n) (x := x) (a := a)
    (σ := RingHom.id K) (fun _ ↦ rfl) hϖ
  have hmem (x : Fin h → K) : T x ∈ M' ↔ x ∈ M := by
    rw [← SetLike.mem_coe, hM', hinj.mem_set_image, SetLike.mem_coe]
  have hsmul (k : ℕ) (z : Fin h → K) : T (ϖ ^ k • z) = ϖ ^ k • T z := by
    rw [← algebraMap_smul K, map_smulₛₗ, RingHom.id_apply, algebraMap_smul]
  have hcomm (x : Fin h → K) := superbasicFrobenius_superbasicFrobenius_id_comm hfix m n x
  have hpow (k : ℕ) (x : Fin h → K) : T x ∈ ϖ ^ k • M' ↔ x ∈ ϖ ^ k • M := by
    rw [← SetLike.mem_coe, Submodule.coe_pointwise_smul, hM', ← Set.image_smul,
      Set.image_image, ← SetLike.mem_coe, Submodule.coe_pointwise_smul, ← Set.image_smul]
    simp only [← hsmul k]
    rw [← Set.image_image T, hinj.mem_set_image]
  rw [Submodule.superbasicPhi_def, Submodule.superbasicPhi_def]
  congr 2
  ext k
  constructor
  · rintro ⟨y, hy, ha, hk⟩
    obtain ⟨x, hx, rfl⟩ := hM'.subset hy
    exact ⟨x, hx, (hT x).mp ha, (hpow k _).mp (hcomm x ▸ hk)⟩
  · rintro ⟨x, hx, ha, hk⟩
    exact ⟨T x, (hmem x).mpr hx, (hT x).mpr ha, hcomm x ▸ (hpow k _).mpr hk⟩

end TauCeti.ADLV
