/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Monoid.Unbundled.WithTop
public import Mathlib.Logic.Equiv.Defs
public import TauCeti.NumberTheory.NumericalSemigroup.SemiModule
import Mathlib.Algebra.Order.Monoid.WithTop
import Mathlib.Basic.Finite.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Cast.WithTop
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-!
# Extended semi-modules

Fix natural numbers `m` and `h` and an `h`-tuple `μ` of natural numbers. An *extended
semi-module* for `μ` ([Vie06, Definition 3.4]) is a normalized semi-module `A ⊆ ℤ`
(`TauCeti.IsNormalizedSemiModule`) together with a function `φ : ℤ → ℕ ∪ {-∞}` such that

* `φ a = -∞` exactly when `a ∉ A`;
* `φ (a + h) ≥ φ a + 1`;
* `φ a ≤ max {n ≥ 0 | a + m - n h ∈ A}` (the jump `TauCeti.semiModuleJump`) for `a ∈ A`, with
  equality whenever every integer `≥ a` lies in `A`;
* `A` is the disjoint union of `h` infinite sequences along which `φ` rises by one at each step,
  the successor of `a` being `a + h` when `φ (a + h) = φ a + 1` and larger otherwise, and the
  initial values of `φ` on the sequences are `μ` up to order.

Here `-∞` is `⊥ : WithBot ℕ`. The decomposition into sequences is a condition on `(A, φ)`, not
part of the data, so an extended semi-module is determined by `φ`
(`TauCeti.ExtendedSemiModule.ext`).

For the superbasic element of `GL_h` of slope `m / h` with `m` coprime to `h`, Viehmann attaches
to each lattice in the affine Deligne–Lusztig variety of Hodge type `μ` its set `A` of leading
indices and the function `φ` whose value at a leading index `a` is the largest `n` with
`ϖ^(-n) b σ(v)` in the lattice for some `v` of leading index `a`; the resulting pairs are the
extended semi-modules for `μ`, and they index a stratification of the variety. The stratum
of `(A, φ)` has dimension the number of elements of the *chart index set*
`V = {(a, b) ∈ A × A | a < b, φ b < φ a, φ (a - h) < φ b}`.

An extended semi-module is *cyclic* when `φ` equals the jump on all of `A`. For a normalized
semi-module `A`, with `m` coprime to `0 < h`, the jump is the only possible such `φ`, and it is an
extended semi-module for exactly the rearrangements of the type `TauCeti.semiModuleType m h A`.

## Main definitions

* `TauCeti.IsSequenceDecomposition h μ A φ seq`: `seq` decomposes `A` into `h` sequences along
  which `φ` rises by one, with initial values a rearrangement of `μ`.
* `TauCeti.ExtendedSemiModule m h μ`: extended semi-modules for `μ`.
* `TauCeti.ExtendedSemiModule.IsCyclic`: `φ` is the jump on all of `A`.
* `TauCeti.ExtendedSemiModule.chartIndices`: the chart index set `V`.
* `TauCeti.ExtendedSemiModule.cyclic`: the cyclic extended semi-module of a normalized
  semi-module, for any rearrangement of its type.

## Main results

* `TauCeti.ExtendedSemiModule.ext`: an extended semi-module is determined by `φ`.
* `TauCeti.ExtendedSemiModule.IsCyclic.ext` and `TauCeti.ExtendedSemiModule.IsCyclic.eq_cyclic`:
  a cyclic extended semi-module is determined by `A`, and is the cyclic extended semi-module of `A`.
* `TauCeti.ExtendedSemiModule.IsCyclic.exists_perm_comp_eq_semiModuleType`: for `m` coprime to
  `h`, if a cyclic extended semi-module for `μ` exists, then `μ` is a rearrangement of the type of
  its semi-module; with `TauCeti.ExtendedSemiModule.cyclic` this gives
  `TauCeti.IsNormalizedSemiModule.exists_extendedSemiModule_isCyclic_iff`.
* `TauCeti.ExtendedSemiModule.finite_chartIndices`: for `m` coprime to `h`, the chart index set of
  every extended semi-module is finite.
* `TauCeti.finite_extendedSemiModule`: for `m` coprime to `h`, there are only finitely many
  extended semi-modules for `μ`.

## References

* [Vie06] E. Viehmann, *The dimension of some affine Deligne–Lusztig varieties*,
  Ann. Sci. École Norm. Sup. (4) 39 (2006), 513–526, Definition 3.4 and Theorem 4.3.
-/

public section

namespace TauCeti

variable {m h : ℕ} {μ : Fin h → ℕ} {A : Set ℤ} {φ : ℤ → WithBot ℕ} {a c : ℤ}

/-- `seq` decomposes `A` into `h` sequences for `φ` with initial values `μ` up to order
([Vie06, Definition 3.4]): `(l, j) ↦ seq l j` is a bijection from `Fin h × ℕ` onto `A`, `φ` rises
by one from each term of a sequence to the next, the successor of `a` is `a + h` when
`φ (a + h) = φ a + 1` and is larger than `a + h` otherwise, and `l ↦ φ (seq l 0)` is a
rearrangement of `μ`. -/
structure IsSequenceDecomposition (h : ℕ) (μ : Fin h → ℕ) (A : Set ℤ) (φ : ℤ → WithBot ℕ)
    (seq : Fin h → ℕ → ℤ) : Prop where
  /-- Distinct indices give distinct terms. -/
  injective : Function.Injective fun p : Fin h × ℕ => seq p.1 p.2
  /-- The terms of the sequences are exactly the elements of `A`. -/
  range_eq : Set.range (fun p : Fin h × ℕ => seq p.1 p.2) = A
  /-- `φ` rises by one from each term to the next. -/
  φ_succ : ∀ l j, φ (seq l (j + 1)) = φ (seq l j) + 1
  /-- The successor of `a` is `a + h` when `φ (a + h) = φ a + 1`. -/
  succ_eq : ∀ l j, φ (seq l j + h) = φ (seq l j) + 1 → seq l (j + 1) = seq l j + h
  /-- The successor of `a` is larger than `a + h` when `φ (a + h) ≠ φ a + 1`. -/
  add_lt_succ : ∀ l j, φ (seq l j + h) ≠ φ (seq l j) + 1 → seq l j + h < seq l (j + 1)
  /-- The initial values of `φ` on the sequences are `μ` up to order. -/
  exists_perm : ∃ e : Equiv.Perm (Fin h), ∀ l, φ (seq l 0) = μ (e l)

/-- The height at step `j` is the initial height of the sequence plus `j`. -/
theorem IsSequenceDecomposition.φ_seq {seq : Fin h → ℕ → ℤ}
    (hseq : IsSequenceDecomposition h μ A φ seq) {l : Fin h} {n : ℕ}
    (hn : φ (seq l 0) = n) (j : ℕ) : φ (seq l j) = ((n + j : ℕ) : WithBot ℕ) := by
  induction j with
  | zero => simpa using hn
  | succ j ih => rw [hseq.φ_succ, ih]; norm_cast

/-- An *extended semi-module* for `m`, `h` and an `h`-tuple `μ` ([Vie06, Definition 3.4]): a
normalized semi-module `A ⊆ ℤ` with a function `φ : ℤ → WithBot ℕ`, where `⊥` stands for `-∞`,
that is `⊥` exactly off `A`, rises by at least one under adding `h`, is bounded on `A` by the jump
`TauCeti.semiModuleJump m h A` with equality on every half-line contained in `A`, and admits a
decomposition of `A` into `h` sequences with initial values `μ` up to order
(`TauCeti.IsSequenceDecomposition`). -/
structure ExtendedSemiModule (m h : ℕ) (μ : Fin h → ℕ) where
  /-- The underlying semi-module. -/
  A : Set ℤ
  isNormalizedSemiModule : IsNormalizedSemiModule m h A
  /-- The function `φ`, with `⊥` standing for `-∞`. -/
  φ : ℤ → WithBot ℕ
  φ_eq_bot_iff : ∀ a, φ a = ⊥ ↔ a ∉ A
  φ_add_h : ∀ a, φ a + 1 ≤ φ (a + h)
  φ_le_semiModuleJump : ∀ a ∈ A, φ a ≤ semiModuleJump m h A a
  φ_eq_semiModuleJump : ∀ a, Set.Ici a ⊆ A → φ a = semiModuleJump m h A a
  exists_isSequenceDecomposition : ∃ seq, IsSequenceDecomposition h μ A φ seq

namespace ExtendedSemiModule

variable (E : ExtendedSemiModule m h μ)

attribute [simp] φ_eq_bot_iff

/-- `φ` is finite exactly on `A`. -/
theorem φ_ne_bot_iff : E.φ a ≠ ⊥ ↔ a ∈ E.A := by
  simp

/-- On `A`, `φ` takes a value in `ℕ`. -/
theorem exists_φ_eq_coe (ha : a ∈ E.A) : ∃ n : ℕ, E.φ a = n :=
  WithBot.ne_bot_iff_exists.mp ((E.φ_ne_bot_iff).mpr ha) |>.imp fun _ => Eq.symm

/-- The semi-module `A` is the set where `φ` is finite. -/
theorem A_eq : E.A = {a | E.φ a ≠ ⊥} := by
  ext a
  simp

/-- An extended semi-module is determined by `φ`. -/
@[ext]
theorem ext {E E' : ExtendedSemiModule m h μ} (hφ : E.φ = E'.φ) : E = E' := by
  have hA : E.A = E'.A := by rw [E.A_eq, E'.A_eq, hφ]
  cases E
  cases E'
  cases hA
  cases hφ
  rfl

/-- There are no extended semi-modules for `h = 0`. -/
theorem h_pos (E : ExtendedSemiModule m h μ) : 0 < h := by
  rcases Nat.eq_zero_or_pos h with rfl | hh
  · -- The semi-module is nonempty, but no sequence covers any of its elements.
    obtain ⟨seq, hseq⟩ := E.exists_isSequenceDecomposition
    obtain ⟨a, ha⟩ := E.isNormalizedSemiModule.nonempty
    rw [← hseq.range_eq] at ha
    obtain ⟨⟨l, _⟩, _⟩ := ha
    exact l.elim0
  · exact hh

/-- Iterating `φ (a + h) ≥ φ a + 1`, `φ` rises by at least `k` from `a` to `a + k h`. -/
theorem φ_add_le_φ_add_mul (a : ℤ) (k : ℕ) : E.φ a + k ≤ E.φ (a + k * h) := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc E.φ a + ↑(k + 1) = E.φ a + k + 1 := by rw [Nat.cast_succ, add_assoc]
      _ ≤ E.φ (a + k * h) + 1 := by gcongr
      _ ≤ E.φ (a + k * h + h) := E.φ_add_h _
      _ = E.φ (a + ↑(k + 1) * h) := by push_cast; ring_nf

/-- If every integer `≥ a - h` lies in `A`, then `φ (a - h) + 1 = φ a`. -/
theorem φ_sub_h_add_one (hc : Set.Ici (a - h) ⊆ E.A) : E.φ (a - h) + 1 = E.φ a := by
  have hA := E.isNormalizedSemiModule.toIsSemiModule
  have hjump := hA.semiModuleJump_add_h E.h_pos (hc (Set.self_mem_Ici (a := a - h)))
  rw [sub_add_cancel] at hjump
  rw [E.φ_eq_semiModuleJump _ hc,
    E.φ_eq_semiModuleJump _ ((Set.Ici_subset_Ici.mpr (by omega)).trans hc), hjump]
  norm_cast

/-- For each `x`, only finitely many `a ∈ A` have `φ a < x`. -/
theorem finite_setOf_mem_φ_lt (x : WithBot ℕ) : {a | a ∈ E.A ∧ E.φ a < x}.Finite := by
  -- Every element of `A` is `b + k h` with `b` in the finite residue basis, and there `φ` is at
  -- least `k`.
  have hA := E.isNormalizedSemiModule.toIsSemiModule
  induction x using WithBot.recBotCoe with
  | bot => simp
  | coe n =>
    refine (((finite_residueBasis hA.add_h_mem).prod (Set.finite_Iio n)).image
      fun p : ℤ × ℕ => p.1 + p.2 * h).subset ?_
    rintro _ ⟨ha, hlt⟩
    obtain ⟨b, hb, k, rfl⟩ := exists_mem_residueBasis_add_mul_eq E.h_pos hA.bddBelow ha
    obtain ⟨n₀, hn₀⟩ := E.exists_φ_eq_coe (residueBasis_subset hb)
    have hle := E.φ_add_le_φ_add_mul b k
    rw [hn₀, ← Nat.cast_add, Nat.cast_withBot] at hle
    have : n₀ + k < n := WithBot.coe_lt_coe.mp (hle.trans_lt hlt)
    exact ⟨(b, k), ⟨hb, Set.mem_Iio.mpr (by omega)⟩, rfl⟩

/-! ### Cyclic extended semi-modules -/

/-- An extended semi-module is *cyclic* when `φ` equals the jump `TauCeti.semiModuleJump` on all
of `A` ([Vie06, after Definition 3.4]). -/
def IsCyclic : Prop :=
  ∀ a ∈ E.A, E.φ a = semiModuleJump m h E.A a

/-- An extended semi-module is cyclic exactly when `φ` is the jump on all of `A`. -/
theorem isCyclic_iff : E.IsCyclic ↔ ∀ a ∈ E.A, E.φ a = semiModuleJump m h E.A a :=
  Iff.rfl

variable {E}

/-- On a cyclic extended semi-module, `φ` rises by exactly one from `a ∈ A` to `a + h`. -/
theorem IsCyclic.φ_add_h (hE : E.IsCyclic) (ha : a ∈ E.A) : E.φ (a + h) = E.φ a + 1 := by
  have hA := E.isNormalizedSemiModule.toIsSemiModule
  rw [hE _ ha, hE _ (hA.add_h_mem _ ha),
    hA.semiModuleJump_add_h E.h_pos ha]
  norm_cast

/-- A cyclic extended semi-module is determined by its semi-module `A`. -/
theorem IsCyclic.ext {E' : ExtendedSemiModule m h μ} (hE : E.IsCyclic) (hE' : E'.IsCyclic)
    (hA : E.A = E'.A) : E = E' := by
  refine ExtendedSemiModule.ext (funext fun a => ?_)
  by_cases ha : a ∈ E.A
  · rw [hE _ ha, hE' _ (hA ▸ ha), hA]
  · rw [(E.φ_eq_bot_iff a).mpr ha, (E'.φ_eq_bot_iff a).mpr (hA ▸ ha)]

/-- In a decomposition of a cyclic extended semi-module, every sequence is an arithmetic
progression with difference `h`. -/
theorem IsCyclic.seq_succ (hE : E.IsCyclic) {seq : Fin h → ℕ → ℤ}
    (hseq : IsSequenceDecomposition h μ E.A E.φ seq) (l : Fin h) (j : ℕ) :
    seq l (j + 1) = seq l j + h :=
  hseq.succ_eq l j (hE.φ_add_h (hseq.range_eq ▸ ⟨(l, j), rfl⟩))

/-- In a decomposition of a cyclic extended semi-module, the initial terms of the sequences are
exactly the elements of the residue basis of `A`. -/
theorem IsCyclic.range_seq_zero (hE : E.IsCyclic) {seq : Fin h → ℕ → ℤ}
    (hseq : IsSequenceDecomposition h μ E.A E.φ seq) :
    Set.range (seq · 0) = residueBasis h E.A := by
  ext b
  rw [mem_residueBasis, ← hseq.range_eq]
  constructor
  · rintro ⟨l, rfl⟩
    refine ⟨⟨(l, 0), rfl⟩, ?_⟩
    -- `seq l 0 - h` would be followed by `seq l 0` in its own sequence.
    rintro ⟨⟨l', j⟩, hj⟩
    have := @hseq.injective (l', j + 1) (l, 0)
      (by simp only [hE.seq_succ hseq, hj, sub_add_cancel])
    simp at this
  · rintro ⟨⟨⟨l, j⟩, rfl⟩, hbh⟩
    rcases j with _ | j
    · exact ⟨l, rfl⟩
    · -- A later term of a sequence is `h` more than the previous one.
      exact absurd ⟨(l, j), by simp [hE.seq_succ hseq]⟩ hbh

/-- For `m` coprime to `h`, the tuple `μ` of a cyclic extended semi-module is a rearrangement of
the type `TauCeti.semiModuleType m h A` of its semi-module. -/
theorem IsCyclic.exists_perm_comp_eq_semiModuleType (hE : E.IsCyclic) (hmh : m.Coprime h) :
    ∃ e : Equiv.Perm (Fin h), μ ∘ e = semiModuleType m h E.A := by
  -- The sequences of a decomposition start at the elements of the residue basis, which are the
  -- values of the cycle, and there `φ` is the jump.
  have hA := E.isNormalizedSemiModule.toIsSemiModule
  obtain ⟨seq, hseq⟩ := E.exists_isSequenceDecomposition
  obtain ⟨e, he⟩ := hseq.exists_perm
  have hcyc := hA.bijOn_semiModuleCycle hmh
  -- Match each value of the cycle with the sequence starting there.
  have hstart (i : Fin h) : ∃ l, seq l 0 = semiModuleCycle m h E.A i := by
    rw [← Set.mem_range, hE.range_seq_zero hseq]
    exact hcyc.mapsTo i.isLt
  choose f hf using hstart
  have hf_inj : Function.Injective f := fun i j hij =>
    Fin.ext (hcyc.injOn i.isLt j.isLt (by rw [← hf, ← hf, hij]))
  refine ⟨(Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)).trans e,
    funext fun i => ?_⟩
  have := he (f i)
  rw [hf, hE _ (residueBasis_subset (hcyc.mapsTo i.isLt))] at this
  simpa [semiModuleType_apply] using (WithBot.coe_injective this).symm

open Classical in
/-- The cyclic extended semi-module of a normalized semi-module `A`, for `m` coprime to `0 < h`
and any rearrangement `μ` of the type of `A` ([Vie06, after Definition 3.4]): `φ` is the jump on
`A` and `⊥` off `A`, and the sequences are `bᵢ + hℕ` for the elements `bᵢ` of the cycle
`TauCeti.semiModuleCycle m h A`. -/
noncomputable def cyclic (hA : IsNormalizedSemiModule m h A) (hh : 0 < h) (hmh : m.Coprime h)
    (hμ : ∃ e : Equiv.Perm (Fin h), μ ∘ e = semiModuleType m h A) : ExtendedSemiModule m h μ where
  A := A
  isNormalizedSemiModule := hA
  φ a := if a ∈ A then (semiModuleJump m h A a : WithBot ℕ) else ⊥
  φ_eq_bot_iff a := by split_ifs with ha <;> simp [ha]
  φ_add_h a := by
    split_ifs with ha ha'
    · rw [hA.semiModuleJump_add_h hh ha]
      norm_cast
    · exact absurd (hA.add_h_mem _ ha) ha'
    · simp
    · simp
  φ_le_semiModuleJump a ha := by simp [ha]
  φ_eq_semiModuleJump a ha := by simp [ha Set.self_mem_Ici]
  exists_isSequenceDecomposition := by
    have hbij := hA.toIsSemiModule.bijOn_semiModuleCycle_add_mul hh hmh
    have hmem (l : Fin h) (j : ℕ) : semiModuleCycle m h A l + j * h ∈ A :=
      hbij.mapsTo (Set.mem_univ (l, j))
    obtain ⟨e, he⟩ := hμ
    refine ⟨fun l j => semiModuleCycle m h A l + j * h,
      ⟨Set.injOn_univ.mp hbij.injOn, by rw [← Set.image_univ, hbij.image_eq],
        fun l j => ?_, fun l j _ => by push_cast; ring, fun l j hne => ?_,
        ⟨e, fun l => ?_⟩⟩⟩
    · have hsucc : semiModuleCycle m h A l + ↑(j + 1) * h =
          semiModuleCycle m h A l + j * h + h := by push_cast; ring
      simp only [hmem, ↓reduceIte]
      rw [hsucc, hA.semiModuleJump_add_h hh (hmem l j)]
      norm_cast
    · refine absurd ?_ hne
      simp only [hmem l j, hA.add_h_mem _ (hmem l j), ↓reduceIte]
      rw [hA.semiModuleJump_add_h hh (hmem l j)]
      norm_cast
    · have h0 := hmem l 0
      simp only [Nat.cast_zero, zero_mul, add_zero] at h0 ⊢
      simp only [h0, ↓reduceIte, ← semiModuleType_apply, ← he, Function.comp_apply]

section cyclic

variable (hA : IsNormalizedSemiModule m h A) (hh : 0 < h) (hmh : m.Coprime h)
  (hμ : ∃ e : Equiv.Perm (Fin h), μ ∘ e = semiModuleType m h A)

/-- The semi-module of the cyclic extended semi-module of `A` is `A`. -/
@[simp]
theorem cyclic_A : (cyclic hA hh hmh hμ).A = A :=
  (rfl)

/-- On `A`, the cyclic extended semi-module of `A` has `φ` equal to the jump. -/
@[simp]
theorem cyclic_φ_of_mem (ha : a ∈ A) : (cyclic hA hh hmh hμ).φ a = semiModuleJump m h A a := by
  simp [cyclic, ha]

/-- Off `A`, the cyclic extended semi-module of `A` has `φ` equal to `⊥`. -/
@[simp]
theorem cyclic_φ_of_notMem (ha : a ∉ A) : (cyclic hA hh hmh hμ).φ a = ⊥ := by
  simp [cyclic, ha]

/-- The cyclic extended semi-module of `A` is cyclic. -/
theorem isCyclic_cyclic : (cyclic hA hh hmh hμ).IsCyclic :=
  fun _ ha => cyclic_φ_of_mem hA hh hmh hμ ha

/-- A cyclic extended semi-module is the cyclic extended semi-module of its semi-module. -/
theorem IsCyclic.eq_cyclic (hE : E.IsCyclic) (hmh : m.Coprime h) :
    E = cyclic E.isNormalizedSemiModule E.h_pos hmh (hE.exists_perm_comp_eq_semiModuleType hmh) :=
  hE.ext (isCyclic_cyclic _ _ _ _) (cyclic_A _ _ _ _).symm

end cyclic

/-! ### Chart index sets -/

variable (E)

/-- The chart index set `V = {(a, b) ∈ A × A | a < b, φ b < φ a, φ (a - h) < φ b}` of an extended
semi-module ([Vie06, (4.1)]). Its number of elements is the dimension of the stratum of `(A, φ)`
in the superbasic affine Deligne–Lusztig variety ([Vie06, Theorem 4.3]). -/
def chartIndices : Set (ℤ × ℤ) :=
  {p | p.1 ∈ E.A ∧ p.2 ∈ E.A ∧ p.1 < p.2 ∧ E.φ p.2 < E.φ p.1 ∧ E.φ (p.1 - h) < E.φ p.2}

/-- Membership in the chart index set. -/
@[simp, grind =]
theorem mem_chartIndices {p : ℤ × ℤ} :
    p ∈ E.chartIndices ↔
      p.1 ∈ E.A ∧ p.2 ∈ E.A ∧ p.1 < p.2 ∧ E.φ p.2 < E.φ p.1 ∧ E.φ (p.1 - h) < E.φ p.2 :=
  Iff.rfl

/-- If `A` contains the half-line `[c, ∞)`, the chart index set is finite. -/
theorem finite_chartIndices_of_Ici_subset (hc : Set.Ici c ⊆ E.A) : E.chartIndices.Finite := by
  -- The first coordinates lie in `A` below `c + h`, since beyond that `φ (a - h) + 1 = φ a` leaves
  -- no room for `φ b`, and for each first coordinate `a` the second coordinates lie in the finite
  -- set where `φ < φ a`.
  have hA := E.isNormalizedSemiModule.toIsSemiModule
  obtain ⟨L, hL⟩ := hA.bddBelow
  refine ((Set.finite_Ico L (c + h)).biUnion fun a _ =>
    ((E.finite_setOf_mem_φ_lt (E.φ a)).image (Prod.mk a))).subset ?_
  rintro ⟨a, b⟩ ⟨ha, hb, -, hba, hab⟩
  dsimp only at ha hb hba hab
  have hac : a < c + h := by
    by_contra hac
    have := E.φ_sub_h_add_one (a := a) ((Set.Ici_subset_Ici.mpr (by omega)).trans hc)
    -- Now `φ (a - h) < φ b < φ (a - h) + 1` in `WithBot ℕ`.
    obtain ⟨k, hk⟩ := E.exists_φ_eq_coe hb
    obtain ⟨k', hk'⟩ := E.exists_φ_eq_coe (a := a - h) (hc (by simp only [Set.mem_Ici]; omega))
    rw [hk, hk'] at hab
    rw [← this, hk', hk] at hba
    norm_cast at hab hba
    omega
  exact Set.mem_biUnion (x := a) ⟨hL ha, hac⟩ ⟨b, ⟨hb, hba⟩, rfl⟩

/-- For `m` coprime to `h`, the chart index set of an extended semi-module is finite. -/
theorem finite_chartIndices (hmh : m.Coprime h) : E.chartIndices.Finite :=
  have ⟨_, hc⟩ := E.isNormalizedSemiModule.exists_Ici_subset hmh
  E.finite_chartIndices_of_Ici_subset hc

end ExtendedSemiModule

/-- For a normalized semi-module `A` with `m` coprime to `0 < h`, there is a cyclic extended
semi-module for `μ` with semi-module `A` exactly when `μ` is a rearrangement of the type of `A`;
it is then unique (`TauCeti.ExtendedSemiModule.IsCyclic.ext`). -/
theorem IsNormalizedSemiModule.exists_extendedSemiModule_isCyclic_iff
    (hA : IsNormalizedSemiModule m h A) (hh : 0 < h) (hmh : m.Coprime h) :
    (∃ E : ExtendedSemiModule m h μ, E.A = A ∧ E.IsCyclic) ↔
      ∃ e : Equiv.Perm (Fin h), μ ∘ e = semiModuleType m h A := by
  refine ⟨fun ⟨E, hEA, hE⟩ => hEA ▸ hE.exists_perm_comp_eq_semiModuleType hmh, fun hμ => ?_⟩
  exact ⟨.cyclic hA hh hmh hμ, ExtendedSemiModule.cyclic_A hA hh hmh hμ,
    ExtendedSemiModule.isCyclic_cyclic hA hh hmh hμ⟩

/-! ### Finiteness -/

namespace ExtendedSemiModule

/-- For a semi-module `A` with `m` coprime to `h`, only finitely many functions `φ` are `⊥` exactly
off `A`, bounded on `A` by the jump, and equal to the jump on every half-line in `A`. -/
private theorem finite_setOf_φ (hA : IsSemiModule m h A) (hmh : m.Coprime h) :
    {φ : ℤ → WithBot ℕ | (∀ a, φ a = ⊥ ↔ a ∉ A) ∧ (∀ a ∈ A, φ a ≤ semiModuleJump m h A a) ∧
      ∀ a, Set.Ici a ⊆ A → φ a = semiModuleJump m h A a}.Finite := by
  -- Such a `φ` is determined by its values on the finite window between a lower bound of `A` and
  -- the start of a half-line in `A`, where each value is at most the jump.
  obtain ⟨c, hc⟩ := hA.exists_Ici_subset hmh
  obtain ⟨L, hL⟩ := hA.bddBelow
  have : Finite (Set.Ico L c) := (Set.finite_Ico L c).to_subtype
  refine Set.Finite.of_finite_image (f := fun φ (a : Set.Ico L c) => φ a)
    ((Set.Finite.pi fun a : Set.Ico L c =>
      Set.finite_Iic (semiModuleJump m h A a : WithBot ℕ)).subset ?_) ?_
  · rintro _ ⟨φ, ⟨hbot, hle, -⟩, rfl⟩ a -
    by_cases ha : (a : ℤ) ∈ A
    · exact hle _ ha
    · simp [(hbot a).mpr ha]
  · rintro φ ⟨hbot, -, heq⟩ ψ ⟨hbot', -, heq'⟩ hφψ
    funext a
    by_cases hLa : L ≤ a
    · by_cases hac : a < c
      · exact congrFun hφψ ⟨a, hLa, hac⟩
      · have hIci : Set.Ici a ⊆ A := (Set.Ici_subset_Ici.mpr (not_lt.mp hac)).trans hc
        rw [heq a hIci, heq' a hIci]
    · have ha : a ∉ A := fun ha => hLa (hL ha)
      rw [(hbot a).mpr ha, (hbot' a).mpr ha]

end ExtendedSemiModule

/-- For `m` coprime to `h`, there are only finitely many extended semi-modules for `μ`. -/
theorem finite_extendedSemiModule (hmh : m.Coprime h) : Finite (ExtendedSemiModule m h μ) := by
  -- There are finitely many normalized semi-modules, and for each of them finitely many
  -- admissible `φ`.
  rcases Nat.eq_zero_or_pos h with rfl | hh
  · have : IsEmpty (ExtendedSemiModule m 0 μ) := ⟨fun E => E.h_pos.ne' rfl⟩
    infer_instance
  have hfin : (Set.range (ExtendedSemiModule.φ (m := m) (μ := μ))).Finite :=
    ((finite_setOf_isNormalizedSemiModule hh hmh).biUnion fun A hA =>
      ExtendedSemiModule.finite_setOf_φ hA.toIsSemiModule hmh).subset <| by
      rintro _ ⟨E, rfl⟩
      exact Set.mem_biUnion E.isNormalizedSemiModule
        ⟨E.φ_eq_bot_iff, E.φ_le_semiModuleJump, E.φ_eq_semiModuleJump⟩
  have := hfin.to_subtype
  exact Finite.of_injective (Set.rangeFactorization _)
    fun E E' hEE' => ExtendedSemiModule.ext (congrArg Subtype.val hEE')

end TauCeti
