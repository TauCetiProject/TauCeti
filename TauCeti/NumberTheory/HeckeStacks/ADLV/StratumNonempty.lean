/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeStacks.ADLV.FrobeniusDivisibility
public import TauCeti.NumberTheory.HeckeStacks.ADLV.HodgeType
public import TauCeti.NumberTheory.NumericalSemigroup.ExtendedSemiModule
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.RingTheory.Nakayama
import TauCeti.Algebra.Module.LinearMap.DivisionRing
import TauCeti.Data.Int.DivMod
import TauCeti.NumberTheory.HeckeStacks.ADLV.ExtendedSemiModule
import TauCeti.NumberTheory.HeckeStacks.ADLV.MonomialLattice
import TauCeti.RingTheory.Valuation.AddValuation

/-!
# Every extended semi-module is that of a lattice

Let `K` be a field with an additive valuation `v : K → ℤ ∪ {∞}`, valuation ring `O` and an element
`ϖ` of valuation `1`, let `σ` be a ring endomorphism of `K` preserving `v`, and let `Φ` be the
`σ`-semilinear map `x ↦ b σ(x)` of `K^h` for the superbasic element `b e_i = e_{i+m}`
(`TauCeti.ADLV.superbasicFrobenius`), with `m` coprime to `h`. A lattice `M ⊆ K^h` of Hodge type `μ`
has a set `A(M)` of leading indices and a function `φ_M`, which form an extended semi-module for `μ`
if `A(M)` is normalized and `σ` is surjective (`TauCeti.ADLV.HasHodgeType.extendedSemiModule`).

This file proves the converse: for every extended semi-module `(A, φ)` for `μ` there is a lattice
`M` of Hodge type `μ` with `A(M) = A` and `φ_M = φ`
(`TauCeti.ExtendedSemiModule.exists_hasHodgeType`). So every stratum in Viehmann's stratification of
the superbasic affine Deligne–Lusztig variety is nonempty ([Vie06, Theorem 4.3]). For cyclic
extended semi-modules one can take a monomial lattice (`TauCeti.ADLV.monomialLattice`). In general
one cannot.

## The construction

Write `s a` for the successor of `a ∈ A` in a decomposition of `A` into sequences. Suppose that
vectors `F a` of leading index `a`, for `a ∈ A`, satisfy

* `F (a + h) = ϖ F a - F (s a)`, without the last term if `s a = a + h`;
* `F b = ϖ^(-φ a) Φ(F a)` for `b` in the residue basis of `A` other than its largest element `y`,
  and `a = b - m + N h` with `N` large.

They are Viehmann's vectors for the coordinates `-1` at the pairs `(a + h, s a)` with
`s a ≠ a + h`, and `0` at the other chart indices. Let `M` be the lattice they span. The first
relation shows that the vectors `F a` and `ϖ^(-φ a) Φ(F a)`, for `a` the initial terms of the
sequences, are two bases of `M`, so `M` has Hodge type `μ`. As `φ ≤ φ_M`, and both functions have
decompositions into sequences with initial values `μ`, they are equal.

The first relation determines `F` from its values on the residue basis. The second is then an
equation for these values, whose solution is a limit in `K^h`. Since `M` contains all vectors of
leading index at least `y`, it is enough to solve it up to such vectors, which takes finitely many
steps. So `K` need not be complete.

## Main results

* `TauCeti.ExtendedSemiModule.exists_hasHodgeType`: every extended semi-module for `μ` is
  `(A(M), φ_M)` for a lattice `M` of Hodge type `μ`.

## References

* [Vie06] E. Viehmann, *The dimension of some affine Deligne–Lusztig varieties*,
  Ann. Sci. École Norm. Sup. (4) 39 (2006), 513–526, Theorem 4.3.
-/

public section

namespace TauCeti

variable {m h : ℕ} {μ : Fin h → ℕ}

namespace ExtendedSemiModule

open ADLV Module Submodule

variable (E : ExtendedSemiModule m h μ) {s : ℤ → ℤ} {a : ℤ}

/-! ### The successor function -/

/-- `s` sends `a ∈ A` to the element after `a` in its sequence. -/
private structure IsSuccessor (E : ExtendedSemiModule m h μ) (s : ℤ → ℤ) : Prop where
  mem : ∀ a ∈ E.A, s a ∈ E.A
  φ_eq : ∀ a ∈ E.A, E.φ (s a) = E.φ a + 1
  add_lt : ∀ a ∈ E.A, E.φ (a + h) ≠ E.φ a + 1 → a + h < s a
  eq_add : ∀ a ∈ E.A, E.φ (a + h) = E.φ a + 1 → s a = a + h

private theorem exists_isSuccessor {seq : Fin h → ℕ → ℤ}
    (hseq : IsSequenceDecomposition h μ E.A E.φ seq) :
    ∃ s, E.IsSuccessor s ∧ ∀ l j, s (seq l j) = seq l (j + 1) := by
  let s := Function.extend (fun p : Fin h × ℕ => seq p.1 p.2) (fun p => seq p.1 (p.2 + 1)) id
  have hs (l : Fin h) (j : ℕ) : s (seq l j) = seq l (j + 1) :=
    hseq.injective.extend_apply _ _ (l, j)
  have key {P : ℤ → Prop} (H : ∀ l j, P (seq l j)) : ∀ a ∈ E.A, P a := by
    intro a ha
    rw [← hseq.range_eq] at ha
    obtain ⟨p, rfl⟩ := ha
    exact H p.1 p.2
  refine ⟨s, ⟨key fun l j => ?_, key fun l j => ?_, key fun l j => ?_, key fun l j => ?_⟩, hs⟩ <;>
    rw [hs]
  · exact hseq.range_eq ▸ ⟨(l, j + 1), rfl⟩
  · exact hseq.φ_succ l j
  · exact hseq.add_lt_succ l j
  · exact hseq.succ_eq l j

variable {E}

/-- **Induction on heights.** A property of the elements of `A` holds if it holds on the residue
basis and passes from `a` and, when `a + h` is not the successor of `a`, from the successor of `a`
to `a + h`. -/
private theorem IsSuccessor.induction (hs : E.IsSuccessor s) {P : ℤ → Prop}
    (base : ∀ b ∈ residueBasis h E.A, P b)
    (step : ∀ a ∈ E.A, P a → (E.φ (a + h) ≠ E.φ a + 1 → P (s a)) → P (a + h)) :
    ∀ a ∈ E.A, P a := by
  intro a ha
  induction hw : E.φ a using WellFoundedLT.induction generalizing a with
  | _ w ih =>
    subst hw
    by_cases hb : a - h ∈ E.A
    · have hle := E.φ_add_h (a - h)
      rw [sub_add_cancel] at hle
      have hlt := E.φ_lt_φ_add_h hb
      rw [sub_add_cancel] at hlt
      have := step _ hb (ih _ hlt _ hb rfl) fun hne => by
        rw [sub_add_cancel] at hne
        exact ih _ (hs.φ_eq _ hb ▸ lt_of_le_of_ne hle hne.symm) _ (hs.mem _ hb) rfl
      rwa [sub_add_cancel] at this
    · exact base a (mem_residueBasis.mpr ⟨ha, hb⟩)

/-! ### Families of vectors -/

variable {K : Type*} [Field K] {v : AddValuation K (WithTop ℤ)} {ϖ : K} {x x' : ℤ → Fin h → K}

open Classical in
/-- The extension of a family of vectors `x b`, `b` in the residue basis of `A`, to all of `A` by
the rule `F (a + h) = ϖ F a - F (s a)`, where the last term is dropped if `s a = a + h`. -/
private noncomputable def extend (E : ExtendedSemiModule m h μ) (s : ℤ → ℤ) (ϖ : K)
    (x : ℤ → Fin h → K) (a : ℤ) : Fin h → K :=
  if _ : E.φ (a - h) < E.φ a ∧ a - h ∈ E.A then
    ϖ • extend E s ϖ x (a - h) -
      if _ : E.φ (s (a - h)) < E.φ a then extend E s ϖ x (s (a - h)) else 0
  else x a
termination_by E.φ a
decreasing_by all_goals tauto

private theorem extend_of_mem_residueBasis {b : ℤ} (hb : b ∈ residueBasis h E.A) :
    E.extend s ϖ x b = x b := by
  rw [extend, dite_eq_right fun H => (mem_residueBasis.mp hb).2 H.2]

private theorem extend_add_of_eq (hs : E.IsSuccessor s) (ha : a ∈ E.A)
    (heq : E.φ (a + h) = E.φ a + 1) :
    E.extend s ϖ x (a + h) = ϖ • E.extend s ϖ x a := by
  rw [extend, add_sub_cancel_right, dite_eq_left ⟨E.φ_lt_φ_add_h ha, ha⟩, hs.eq_add a ha heq,
    dite_eq_right (lt_irrefl _), sub_zero]

private theorem extend_add_of_ne (hs : E.IsSuccessor s) (ha : a ∈ E.A)
    (hne : E.φ (a + h) ≠ E.φ a + 1) :
    E.extend s ϖ x (a + h) = ϖ • E.extend s ϖ x a - E.extend s ϖ x (s a) := by
  rw [extend, add_sub_cancel_right, dite_eq_left ⟨E.φ_lt_φ_add_h ha, ha⟩, dite_eq_left]
  rw [hs.φ_eq a ha]
  exact lt_of_le_of_ne (E.φ_add_h a) hne.symm

private theorem extend_sub (hs : E.IsSuccessor s) :
    ∀ a ∈ E.A, E.extend s ϖ (x - x') a = E.extend s ϖ x a - E.extend s ϖ x' a := by
  refine hs.induction (fun b hb => ?_) fun a ha h1 h2 => ?_
  · simp only [extend_of_mem_residueBasis hb, Pi.sub_apply]
  · by_cases heq : E.φ (a + h) = E.φ a + 1
    · simp only [extend_add_of_eq hs ha heq, h1, smul_sub]
    · simp only [extend_add_of_ne hs ha heq, h1, h2 heq, smul_sub]
      abel

/-- Every submodule containing the `x b` contains the whole extended family. -/
private theorem extend_mem (hs : E.IsSuccessor s) (hϖ : 0 ≤ v ϖ)
    {N : Submodule (AddValuation.toValuation v).integer (Fin h → K)}
    (hx : ∀ b ∈ residueBasis h E.A, x b ∈ N) : ∀ a ∈ E.A, E.extend s ϖ x a ∈ N := by
  refine hs.induction (fun b hb => ?_) fun a ha h1 h2 => ?_
  · rw [extend_of_mem_residueBasis hb]
    exact hx b hb
  · by_cases heq : E.φ (a + h) = E.φ a + 1
    · rw [extend_add_of_eq hs ha heq]
      exact AddValuation.smul_mem_of_nonneg hϖ h1
    · rw [extend_add_of_ne hs ha heq]
      exact N.sub_mem (AddValuation.smul_mem_of_nonneg hϖ h1) (h2 heq)

private theorem leadingIndex_extend (hs : E.IsSuccessor s) (hϖ : v ϖ = 1)
    (hx : ∀ b ∈ residueBasis h E.A, leadingIndex v (x b) = b) :
    ∀ a ∈ E.A, leadingIndex v (E.extend s ϖ x a) = a := by
  refine hs.induction (fun b hb => ?_) fun a ha h1 h2 => ?_
  · rw [extend_of_mem_residueBasis hb, hx b hb]
  · have h3 : leadingIndex v (ϖ • E.extend s ϖ x a) = ((a + h : ℤ) : WithTop ℤ) := by
      rw [leadingIndex_smul (k := 1) hϖ, mul_one, h1, WithTop.coe_add]
    by_cases heq : E.φ (a + h) = E.φ a + 1
    · rw [extend_add_of_eq hs ha heq, h3]
    · rw [extend_add_of_ne hs ha heq, sub_eq_add_neg, leadingIndex_add_eq_left_of_lt, h3]
      rw [h3, leadingIndex_neg, h2 heq, WithTop.coe_lt_coe]
      exact hs.add_lt a ha heq

/-- If `x b` has leading index at least `b + δ b`, where the depth `δ` depends only on the residue
class and varies by at most one, then the extended family satisfies the same bounds. -/
private theorem extend_mem_leadingIndexSubmodule (hs : E.IsSuccessor s) (hϖ : v ϖ = 1)
    {δ : ℤ → ℤ} (hδ : ∀ a, δ (a + h) = δ a) (hδ' : ∀ a b, δ a ≤ δ b + 1)
    (hx : ∀ b ∈ residueBasis h E.A, x b ∈ leadingIndexSubmodule v h (b + δ b)) :
    ∀ a ∈ E.A, E.extend s ϖ x a ∈ leadingIndexSubmodule v h (a + δ a) := by
  refine hs.induction (fun b hb => ?_) fun a ha h1 h2 => ?_
  · rw [extend_of_mem_residueBasis hb]
    exact hx b hb
  · have h3 : ϖ • E.extend s ϖ x a ∈ leadingIndexSubmodule v h (a + h + δ (a + h)) := by
      rw [mem_leadingIndexSubmodule] at h1 ⊢
      rw [leadingIndex_smul (k := 1) hϖ, mul_one, hδ, add_right_comm, WithTop.coe_add]
      gcongr
    by_cases heq : E.φ (a + h) = E.φ a + 1
    · rwa [extend_add_of_eq hs ha heq]
    · rw [extend_add_of_ne hs ha heq]
      refine sub_mem h3 (leadingIndexSubmodule_antitone ?_ (h2 heq))
      have := hs.add_lt a ha heq
      have := hδ' (a + h) (s a)
      omega

/-! ### Solving the recursion approximately -/

section Approximation

variable [NeZero h] {σ : K →+* K} {N : ℕ} {y : ℤ}

/-- The number of steps from the class of `y` to the class of `a` modulo `h`, in steps of `m`. -/
private noncomputable def position (m h : ℕ) (y a : ℤ) : ℕ :=
  (((a - y : ℤ) : ZMod h) * (m : ZMod h)⁻¹).val

omit [NeZero h] in
private theorem position_add_mul (y a : ℤ) (n : ℕ) :
    position m h y (a + n * h) = position m h y a := by
  simp [position]

private theorem position_add_m (hmh : m.Coprime h) (hne : ¬a + m ≡ y [ZMOD h]) :
    position m h y (a + m) = position m h y a + 1 := by
  have hm : (m : ZMod h) * (m : ZMod h)⁻¹ = 1 := ZMod.coe_mul_inv_eq_one m hmh
  set p := ((a - y : ℤ) : ZMod h) * (m : ZMod h)⁻¹ with hp
  have hstep : ((a + m - y : ℤ) : ZMod h) * (m : ZMod h)⁻¹ = ((p.val + 1 : ℕ) : ZMod h) := by
    rw [Nat.cast_succ, ZMod.natCast_zmod_val, hp, ← hm]
    push_cast
    ring
  -- The position does not wrap around, as `a + m` is not in the class of `y`.
  have hlt : p.val + 1 ≠ h := fun H => hne <| (ZMod.intCast_eq_intCast_iff _ _ _).mp <| by
    rw [H, ZMod.natCast_self] at hstep
    have := (IsUnit.of_mul_eq_one_right _ hm).mul_left_eq_zero.mp hstep
    simpa [sub_eq_zero] using this
  rw [position, position, hstep, ZMod.val_natCast, Nat.mod_eq_of_lt]
  exact lt_of_le_of_ne (ZMod.val_lt p) hlt

/-- The depth to which the `k`-th iterate solves the recursion at `a`. -/
private noncomputable def depth (m h : ℕ) (y : ℤ) (k : ℕ) (a : ℤ) : ℤ :=
  ((k + (h - 1 - position m h y a)) / h : ℕ)

omit [NeZero h] in
private theorem depth_add_mul (k : ℕ) (a : ℤ) (n : ℕ) :
    depth m h y k (a + n * h) = depth m h y k a := by
  rw [depth, position_add_mul, depth]

private theorem depth_le_add_one (k : ℕ) (a b : ℤ) :
    depth m h y k a ≤ depth m h y k b + 1 := by
  have hh := NeZero.pos h
  rw [depth, depth]
  norm_cast
  rw [← Nat.add_div_right _ hh]
  exact Nat.div_le_div_right (by omega)

private theorem depth_add_m (hmh : m.Coprime h) (k : ℕ) (hne : ¬a + m ≡ y [ZMOD h]) :
    depth m h y (k + 1) (a + m) = depth m h y k a := by
  have : position m h y (a + m) < h := ZMod.val_lt _
  rw [position_add_m hmh hne] at this
  rw [depth, depth, position_add_m hmh hne]
  congr 2
  omega

/-- One step of the recursion: `x b` becomes `ϖ⁻ᴺ Φ(F (b - m + N h))` for `b ≠ y`. -/
private noncomputable def step (E : ExtendedSemiModule m h μ) (s : ℤ → ℤ) (σ : K →+* K) (ϖ : K)
    (N : ℕ) (y : ℤ) (x : ℤ → Fin h → K) (b : ℤ) : Fin h → K :=
  if b = y then x b else
    (ϖ ^ N)⁻¹ • superbasicFrobenius m σ ϖ (E.extend s ϖ x (b - m + N * h))

private theorem step_self : E.step s σ ϖ N y x y = x y := by simp [step]

private theorem step_of_ne {b : ℤ} (hb : b ≠ y) : E.step s σ ϖ N y x b =
    (ϖ ^ N)⁻¹ • superbasicFrobenius m σ ϖ (E.extend s ϖ x (b - m + N * h)) := by simp [step, hb]

private theorem leadingIndex_step (hs : E.IsSuccessor s) (hσ : ∀ c, v (σ c) = v c) (hϖ : v ϖ = 1)
    (hN : ∀ b ∈ residueBasis h E.A, Set.Ici (b - m + N * h : ℤ) ⊆ E.A)
    (hx : ∀ b ∈ residueBasis h E.A, leadingIndex v (x b) = b) :
    ∀ b ∈ residueBasis h E.A, leadingIndex v (E.step s σ ϖ N y x b) = b := by
  intro b hb
  rcases eq_or_ne b y with rfl | hby
  · rw [step_self, hx b hb]
  · rw [step_of_ne hby, leadingIndex_inv_pow_smul_superbasicFrobenius hσ hϖ,
      leadingIndex_extend hs hϖ hx _ (hN b hb Set.self_mem_Ici), ← WithTop.coe_add]
    congr 1
    ring

/-- A step improves the depth to which two families agree. -/
private theorem step_sub_mem (hs : E.IsSuccessor s) (hσ : ∀ c, v (σ c) = v c) (hϖ : v ϖ = 1)
    (hmh : m.Coprime h) (hy : y ∈ residueBasis h E.A)
    (hN : ∀ b ∈ residueBasis h E.A, Set.Ici (b - m + N * h : ℤ) ⊆ E.A) (k : ℕ) (hxy : x y = x' y)
    (hx : ∀ b ∈ residueBasis h E.A,
      x b - x' b ∈ leadingIndexSubmodule v h (b + depth m h y k b)) :
    ∀ b ∈ residueBasis h E.A, E.step s σ ϖ N y x b - E.step s σ ϖ N y x' b ∈
      leadingIndexSubmodule v h (b + depth m h y (k + 1) b) := by
  intro b hb
  rcases eq_or_ne b y with rfl | hby
  · simp [step_self, hxy]
  · have hmod : ¬b - m + m ≡ y [ZMOD h] := fun H => hby
      (eq_of_mem_residueBasis_of_modEq E.isNormalizedSemiModule.add_h_mem hb hy (by simpa using H))
    have hmem := extend_mem_leadingIndexSubmodule (x := x - x') hs hϖ
      (fun a => by simpa using depth_add_mul k a 1)
      (depth_le_add_one k) hx _ (hN b hb Set.self_mem_Ici)
    rw [mem_leadingIndexSubmodule, depth_add_mul, ← depth_add_m hmh k hmod, sub_add_cancel] at hmem
    rw [step_of_ne hby, step_of_ne hby, ← smul_sub, ← map_sub,
      ← extend_sub hs _ (hN b hb Set.self_mem_Ici), mem_leadingIndexSubmodule,
      leadingIndex_inv_pow_smul_superbasicFrobenius hσ hϖ]
    refine le_trans (le_of_eq ?_) (add_le_add_left hmem _)
    rw [← WithTop.coe_add]
    congr 1
    ring

/-- **Approximate solution of the recursion.** -/
private theorem exists_step_sub_mem (hs : E.IsSuccessor s) (hσ : ∀ c, v (σ c) = v c)
    (hϖ : v ϖ = 1) (hmh : m.Coprime h) (hy : y ∈ residueBasis h E.A)
    (hN : ∀ b ∈ residueBasis h E.A, Set.Ici (b - m + N * h : ℤ) ⊆ E.A) :
    ∃ x : ℤ → Fin h → K, (∀ b ∈ residueBasis h E.A, leadingIndex v (x b) = b) ∧
      ∀ b ∈ residueBasis h E.A, E.step s σ ϖ N y x b - x b ∈ leadingIndexSubmodule v h y := by
  let X (k : ℕ) : ℤ → Fin h → K := (E.step s σ ϖ N y)^[k] (indexVector h ϖ)
  have hXs (k : ℕ) : X (k + 1) = E.step s σ ϖ N y (X k) := Function.iterate_succ_apply' _ _ _
  have hX (k : ℕ) : ∀ b ∈ residueBasis h E.A, leadingIndex v (X k b) = b := by
    induction k with
    | zero => exact fun b _ => leadingIndex_indexVector hϖ b
    | succ k ih => rw [hXs]; exact leadingIndex_step hs hσ hϖ hN ih
  have hD (k : ℕ) : ∀ b ∈ residueBasis h E.A,
      X (k + 1) b - X k b ∈ leadingIndexSubmodule v h (b + depth m h y k b) := by
    induction k with
    | zero =>
      intro b hb
      have h0 : depth m h y 0 b = 0 := by
        rw [depth, Nat.cast_eq_zero]
        exact Nat.div_eq_of_lt (by have := NeZero.pos h; omega)
      rw [h0, add_zero]
      exact sub_mem (mem_leadingIndexSubmodule.mpr (hX 1 b hb).ge)
        (mem_leadingIndexSubmodule.mpr (hX 0 b hb).ge)
    | succ k ih =>
      have := step_sub_mem hs hσ hϖ hmh hy hN k (by rw [hXs, step_self]) ih
      rwa [← hXs, ← hXs] at this
  refine ⟨X ((y - sInf E.A).toNat * h), hX _, fun b hb => ?_⟩
  rw [← hXs]
  refine leadingIndexSubmodule_antitone ?_ (hD _ b hb)
  have hle : (y - sInf E.A).toNat ≤
      ((y - sInf E.A).toNat * h + (h - 1 - position m h y b)) / h :=
    (Nat.le_div_iff_mul_le (NeZero.pos h)).mpr (Nat.le_add_right _ _)
  have := csInf_le E.isNormalizedSemiModule.bddBelow (residueBasis_subset hb)
  rw [depth]
  omega

/-! ### The lattice of the family -/

/-- The height of `a` as a natural number. -/
private def height (E : ExtendedSemiModule m h μ) (a : ℤ) : ℕ := (E.φ a).unbotD 0

omit [NeZero h] in
private theorem height_eq_of_φ_eq {n : ℕ} (hn : E.φ a = n) : E.height a = n := by
  rw [height, hn, Nat.cast_withBot, WithBot.unbotD_coe]

omit [NeZero h] in
private theorem φ_eq_height (ha : a ∈ E.A) : E.φ a = E.height a := by
  obtain ⟨n, hn⟩ := E.exists_φ_eq_coe ha
  rw [height_eq_of_φ_eq hn, hn]

/-- The vector `ϖ^(-φ a) Φ(F a)`. -/
private noncomputable def divided (E : ExtendedSemiModule m h μ) (s : ℤ → ℤ) (σ : K →+* K) (ϖ : K)
    (x : ℤ → Fin h → K) (a : ℤ) : Fin h → K :=
  (ϖ ^ E.height a)⁻¹ • superbasicFrobenius m σ ϖ (E.extend s ϖ x a)

private theorem divided_add_of_eq (hs : E.IsSuccessor s) (ha : a ∈ E.A)
    (heq : E.φ (a + h) = E.φ a + 1) :
    E.divided s σ ϖ x (a + h) = (σ ϖ / ϖ) • E.divided s σ ϖ x a := by
  have hn : E.height (a + h) = E.height a + 1 :=
    height_eq_of_φ_eq (by rw [heq, φ_eq_height ha]; norm_cast)
  rw [divided, hn, extend_add_of_eq hs ha heq, LinearMap.inv_pow_succ_smul_map_smul, divided]

private theorem divided_add_of_ne (hs : E.IsSuccessor s) (hϖ : ϖ ≠ 0) (ha : a ∈ E.A)
    (hne : E.φ (a + h) ≠ E.φ a + 1) :
    ∃ r : ℕ, ϖ ^ (r + 1) • E.divided s σ ϖ x (a + h) =
      (σ ϖ / ϖ) • E.divided s σ ϖ x a - E.divided s σ ϖ x (s a) := by
  have hs' : E.height (s a) = E.height a + 1 :=
    height_eq_of_φ_eq (by rw [hs.φ_eq a ha, φ_eq_height ha]; norm_cast)
  have hlt := lt_of_le_of_ne (E.φ_add_h a) hne.symm
  rw [φ_eq_height ha, φ_eq_height (E.isNormalizedSemiModule.add_h_mem a ha)] at hlt
  norm_cast at hlt
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_lt hlt
  refine ⟨r, ?_⟩
  rw [divided, divided, divided, hs', ← LinearMap.inv_pow_succ_smul_map_smul, ← smul_sub,
    ← map_sub, ← extend_add_of_ne hs ha hne, hr, smul_smul]
  congr 1
  field_simp
  ring

private theorem leadingIndex_divided (hs : E.IsSuccessor s) (hσ : ∀ c, v (σ c) = v c)
    (hϖ : v ϖ = 1) (hx : ∀ b ∈ residueBasis h E.A, leadingIndex v (x b) = b) (ha : a ∈ E.A) :
    leadingIndex v (E.divided s σ ϖ x a) = ((a + m - E.height a * h : ℤ) : WithTop ℤ) := by
  rw [divided, leadingIndex_inv_pow_smul_superbasicFrobenius hσ hϖ,
    leadingIndex_extend hs hϖ hx _ ha, ← WithTop.coe_add, add_sub_assoc]

/-- If the vectors attached to `b - m + N h` lie in `M`, then so do those attached to
`b - m + (N + k) h`. -/
private theorem divided_mem_of_mem_residueBasis
    (hs : E.IsSuccessor s) (hσ : ∀ c, v (σ c) = v c) (hϖ : v ϖ = 1)
    (hN : ∀ b ∈ residueBasis h E.A, Set.Ici (b - m + N * h : ℤ) ⊆ E.A)
    {M : Submodule (AddValuation.toValuation v).integer (Fin h → K)}
    {b : ℤ} (hb : b ∈ residueBasis h E.A)
    (hM : (ϖ ^ N)⁻¹ • superbasicFrobenius m σ ϖ (E.extend s ϖ x (b - m + N * h)) ∈ M) (k : ℕ) :
    E.divided s σ ϖ x (b - m + (N + k : ℕ) * h) ∈ M := by
  have hφ (k : ℕ) : E.φ (b - m + (N + k : ℕ) * h) = (N + k : ℕ) :=
    E.φ_eq_of_mem_residueBasis ((Set.Ici_subset_Ici.mpr (by push_cast; nlinarith)).trans (hN b hb))
      (by rwa [add_right_comm, sub_add_cancel, add_sub_cancel_right])
  induction k with
  | zero =>
    rw [divided, height_eq_of_φ_eq (hφ 0)]
    exact hM
  | succ k ih =>
    have hadd : b - m + (N + (k + 1) : ℕ) * h = b - m + (N + k : ℕ) * h + h := by push_cast; ring
    rw [hadd, divided_add_of_eq (σ := σ) (ϖ := ϖ) (x := x) hs]
    · exact AddValuation.smul_mem_of_nonneg (by simp [v.map_div, hσ, hϖ]) ih
    · exact E.φ_ne_bot_iff.mp (by rw [hφ]; exact WithBot.natCast_ne_bot _)
    · rw [← hadd, hφ, hφ]
      norm_cast

/-- If the vectors attached to `b - m + N h`, for `b` in the residue basis, lie in `M`, then
`ϖ^(-φ a) Φ(F a) ∈ M` for all `a ∈ A`. -/
private theorem divided_mem (hs : E.IsSuccessor s) (hσ : ∀ c, v (σ c) = v c) (hϖ : v ϖ = 1)
    (hN : ∀ b ∈ residueBasis h E.A, Set.Ici (b - m + N * h : ℤ) ⊆ E.A)
    {M : Submodule (AddValuation.toValuation v).integer (Fin h → K)}
    (hM : ∀ b ∈ residueBasis h E.A,
      (ϖ ^ N)⁻¹ • superbasicFrobenius m σ ϖ (E.extend s ϖ x (b - m + N * h)) ∈ M)
    (hmh : m.Coprime h) : ∀ a ∈ E.A, E.divided s σ ϖ x a ∈ M := by
  have hA := E.isNormalizedSemiModule
  have hu : v (σ ϖ / ϖ) = 0 := by simp [v.map_div, hσ, hϖ]
  have hh : (0 : ℤ) < h := by exact_mod_cast NeZero.pos h
  -- Beyond some bound every `a` is some `b - m + (N + k) h`; below it use descending induction.
  obtain ⟨c, hc⟩ := (finite_residueBasis hA.add_h_mem).bddAbove
  intro a ha
  induction hk : (c + N * h - m - a).toNat using Nat.strong_induction_on generalizing a with
  | _ k ih =>
    subst hk
    by_cases hle : c + N * h - m ≤ a
    · obtain ⟨b, ⟨hb, hmod⟩, -⟩ :=
        hA.existsUnique_mem_residueBasis_modEq (NeZero.pos h) hmh (a + m)
      obtain ⟨t, ht⟩ := hmod.dvd
      have hbc := hc hb
      obtain ⟨k, rfl⟩ := Int.exists_add_of_le (le_of_mul_le_mul_left (by linarith) hh : (N : ℤ) ≤ t)
      convert divided_mem_of_mem_residueBasis hs hσ hϖ hN hb (hM b hb) k using 2
      push_cast
      linarith
    · have h1 := ih _ (by omega) (a + h) (hA.add_h_mem a ha) rfl
      by_cases heq : E.φ (a + h) = E.φ a + 1
      · rwa [divided_add_of_eq (σ := σ) (ϖ := ϖ) (x := x) hs ha heq,
          AddValuation.smul_mem_iff_of_map_eq_zero hu] at h1
      · have hlt := hs.add_lt a ha heq
        have h2 := ih _ (by omega) (s a) (hs.mem a ha) rfl
        obtain ⟨r, hr⟩ := divided_add_of_ne (σ := σ) (x := x) hs
          (AddValuation.ne_zero_of_map_eq_one hϖ) ha heq
        rw [← AddValuation.smul_mem_iff_of_map_eq_zero hu, ← sub_add_cancel (_ • _), ← hr]
        refine M.add_mem (AddValuation.smul_mem_of_nonneg ?_ h1) h2
        rw [v.map_pow, hϖ]
        exact nsmul_nonneg zero_le_one _

omit [NeZero h] in
/-- **Nakayama for sequences.** Let `M` be finitely generated by a family `G a`, `a ∈ A`. If the
value of `G` at each successor is, modulo `ϖ M`, a combination of the values at smaller elements,
then the values at the initial terms of the sequences generate `M`. -/
private theorem span_range_eq_of_forall_successor (hϖ : v ϖ = 1) {seq : Fin h → ℕ → ℤ}
    (hseq : IsSequenceDecomposition h μ E.A E.φ seq) (hss : ∀ l j, s (seq l j) = seq l (j + 1))
    {G : ℤ → Fin h → K} {M : Submodule (AddValuation.toValuation v).integer (Fin h → K)}
    (hfg : M.FG) (hG : span _ (G '' E.A) = M)
    (hrel : ∀ a ∈ E.A, ∃ z ∈ M, ∃ z' ∈ span (AddValuation.toValuation v).integer
      (G '' {c | c ∈ E.A ∧ c < s a}), G (s a) = ϖ • z + z') :
    span _ (Set.range fun l => G (seq l 0)) = M := by
  let ϖ' : (AddValuation.toValuation v).integer :=
    ⟨ϖ, (AddValuation.mem_integer_toValuation_iff v).mpr (zero_le_one.trans_eq hϖ.symm)⟩
  have hmem (l : Fin h) (j : ℕ) : seq l j ∈ E.A := hseq.range_eq ▸ ⟨(l, j), rfl⟩
  have hjac : Ideal.span {ϖ'} ≤ Ring.jacobson _ := by
    rw [Ideal.span_singleton_le_iff_mem, AddValuation.mem_jacobson_integer_toValuation_iff, hϖ]
    exact zero_lt_one
  refine le_antisymm (span_le.mpr ?_) (le_of_le_smul_of_le_jacobson hfg hjac ?_)
  · rintro _ ⟨l, rfl⟩
    exact hG ▸ subset_span ⟨_, hmem l 0, rfl⟩
  · -- Induct on `a ∈ A`, which is bounded below.
    nth_rw 1 [← hG]
    rw [span_le]
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨c, hc⟩ := E.isNormalizedSemiModule.bddBelow
    induction hk : (a - c).toNat using Nat.strong_induction_on generalizing a with
    | _ k ih =>
      subst hk
      obtain ⟨⟨l, j⟩, rfl⟩ := hseq.range_eq.superset ha
      cases j with
      | zero => exact mem_sup_left (subset_span ⟨l, rfl⟩)
      | succ j =>
        obtain ⟨z, hz, z', hz', heq⟩ := hrel _ (hmem l j)
        rw [hss] at heq hz'
        rw [SetLike.mem_coe]
        change G (seq l (j + 1)) ∈ _
        rw [heq]
        refine add_mem (mem_sup_right (smul_mem_smul (Ideal.mem_span_singleton_self ϖ') hz))
          (span_le.mpr ?_ hz')
        rintro _ ⟨d, ⟨hd, hlt⟩, rfl⟩
        have := hc hd
        exact ih _ (by simp only at *; omega) d hd rfl

omit [NeZero h] in
/-- As many vectors as the dimension form a basis if their span over the valuation ring contains all
vectors of large leading index. -/
private theorem exists_basis_coe_eq (hϖ : v ϖ = 1) {u : Fin h → Fin h → K} {y : ℤ}
    (hu : leadingIndexSubmodule v h y ≤ span _ (Set.range u)) :
    ∃ b : Basis (Fin h) K (Fin h → K), ⇑b = u :=
  ⟨basisOfTopLeSpanOfCardEqFinrank u (by
    rw [← span_span_of_tower (AddValuation.toValuation v).integer,
      span_eq_top_of_leadingIndexSubmodule_le hϖ hu]) (by simp),
    coe_basisOfTopLeSpanOfCardEqFinrank _ _ _⟩

/-- The lattice spanned by the extended family has set of leading indices `A`. -/
private theorem leadingIndices_span_image (hs : E.IsSuccessor s) (hϖ : v ϖ = 1)
    (hmh : m.Coprime h) (hx : ∀ b ∈ residueBasis h E.A, leadingIndex v (x b) = b) :
    ∃ u : Fin h → Fin h → K,
      span (AddValuation.toValuation v).integer (E.extend s ϖ x '' E.A) = span _ (Set.range u) ∧
      leadingIndices v (span (AddValuation.toValuation v).integer (E.extend s ϖ x '' E.A) :
        Set (Fin h → K)) = E.A := by
  have hA := E.isNormalizedSemiModule
  have hbij := hA.toIsSemiModule.bijOn_semiModuleCycle hmh
  have hB (i : Fin h) : semiModuleCycle m h E.A i ∈ residueBasis h E.A := hbij.mapsTo i.isLt
  have hspan : span (AddValuation.toValuation v).integer (E.extend s ϖ x '' E.A) =
      span _ (Set.range fun i : Fin h => x (semiModuleCycle m h E.A i)) := by
    refine le_antisymm (span_le.mpr ?_) (span_mono ?_)
    · rintro _ ⟨a, ha, rfl⟩
      refine extend_mem hs (zero_le_one.trans_eq hϖ.symm) (fun b hb => ?_) a ha
      obtain ⟨i, hi, rfl⟩ := hbij.surjOn hb
      exact subset_span ⟨⟨i, hi⟩, rfl⟩
    · rintro _ ⟨i, rfl⟩
      exact ⟨_, residueBasis_subset (hB i), extend_of_mem_residueBasis (hB i)⟩
  refine ⟨_, hspan, ?_⟩
  ext a
  rw [hspan, mem_leadingIndices_span_iff hϖ (fun i => hx _ (hB i)) fun i j hij =>
      Fin.ext (eq_of_semiModuleCycle_modEq hmh i.isLt j.isLt hij),
    mem_iff_exists_mem_residueBasis_add_mul_eq (NeZero.pos h) hA.bddBelow hA.add_h_mem]
  constructor
  · rintro ⟨i, t, rfl⟩
    exact ⟨_, hB i, t, by ring⟩
  · rintro ⟨b, hb, t, rfl⟩
    obtain ⟨i, hi, rfl⟩ := hbij.surjOn hb
    exact ⟨⟨i, hi⟩, t, by ring⟩

/-- If the vectors `ϖ^(-φ a) Φ(F a)` lie in `M` and `M` has set of leading indices `A`, then they
span `M`. -/
private theorem span_divided_eq (hs : E.IsSuccessor s) (hσ : ∀ c, v (σ c) = v c) (hϖ : v ϖ = 1)
    (hN : ∀ b ∈ residueBasis h E.A, Set.Ici (b - m + N * h : ℤ) ⊆ E.A)
    (hx : ∀ b ∈ residueBasis h E.A, leadingIndex v (x b) = b)
    {M : Submodule (AddValuation.toValuation v).integer (Fin h → K)}
    (hAM : leadingIndices v (M : Set (Fin h → K)) = E.A)
    (hWM : ∀ a ∈ E.A, E.divided s σ ϖ x a ∈ M) :
    span (AddValuation.toValuation v).integer (E.divided s σ ϖ x '' E.A) = M := by
  have hA := E.isNormalizedSemiModule
  have hle : span (AddValuation.toValuation v).integer (E.divided s σ ϖ x '' E.A) ≤ M :=
    span_le.mpr (Set.image_subset_iff.mpr hWM)
  obtain ⟨c, hc⟩ := hA.bddBelow
  refine le_antisymm hle fun z hz => mem_of_forall_mem_leadingIndices hle (a := c)
    (fun d hd _ => ?_) hz ?_
  · -- `d = b + t h` is the leading index of `ϖ ^ t` times the vector attached to `b - m + N h`.
    rw [hAM] at hd
    obtain ⟨b, hb, t, rfl⟩ := exists_mem_residueBasis_add_mul_eq (NeZero.pos h) hA.bddBelow hd
    have hbA := hN b hb Set.self_mem_Ici
    have hht : E.height (b - m + N * h) = N :=
      height_eq_of_φ_eq <| E.φ_eq_of_mem_residueBasis (hN b hb)
        (by rwa [add_right_comm, sub_add_cancel, add_sub_cancel_right])
    refine mem_leadingIndices.mpr ⟨ϖ ^ t • E.divided s σ ϖ x (b - m + N * h),
      AddValuation.smul_mem_of_nonneg ?_ (subset_span ⟨_, hbA, rfl⟩), ?_⟩
    · rw [v.map_pow, hϖ]
      exact nsmul_nonneg zero_le_one t
    · rw [leadingIndex_smul (AddValuation.map_pow_of_map_eq_one hϖ t),
        leadingIndex_divided hs hσ hϖ hx hbA, hht, ← WithTop.coe_add]
      congr 1
      ring
  · rcases eq_or_ne (leadingIndex v z) ⊤ with h0 | h0
    · simp [h0]
    · obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp h0
      rw [← hn, WithTop.coe_le_coe]
      exact hc (hAM ▸ mem_leadingIndices.mpr ⟨z, hz, hn.symm⟩)

/-- The lattice spanned by the family `F` has Hodge type `μ`: the vectors `F a` and
`ϖ^(-φ a) Φ(F a)`, for `a` the initial terms of the sequences, are two bases of it. -/
private theorem hasHodgeType_of_span_eq (hs : E.IsSuccessor s) (hσ : ∀ c, v (σ c) = v c)
    (hϖ : v ϖ = 1) {seq : Fin h → ℕ → ℤ} (hseq : IsSequenceDecomposition h μ E.A E.φ seq)
    (hss : ∀ l j, s (seq l j) = seq l (j + 1))
    {M : Submodule (AddValuation.toValuation v).integer (Fin h → K)} (hfg : M.FG)
    (hyM : leadingIndexSubmodule v h y ≤ M)
    (hF : span (AddValuation.toValuation v).integer (E.extend s ϖ x '' E.A) = M)
    (hW : span (AddValuation.toValuation v).integer (E.divided s σ ϖ x '' E.A) = M) :
    HasHodgeType v (superbasicFrobenius m σ ϖ) ϖ μ M := by
  have hA := E.isNormalizedSemiModule
  have hϖ0 := AddValuation.ne_zero_of_map_eq_one hϖ
  have hh : (0 : ℤ) < h := by exact_mod_cast NeZero.pos h
  have hF₀ : span _ (Set.range fun l => E.extend s ϖ x (seq l 0)) = M := by
    refine span_range_eq_of_forall_successor hϖ hseq hss hfg hF fun a ha =>
      ⟨E.extend s ϖ x a, hF ▸ subset_span ⟨a, ha, rfl⟩, ?_⟩
    by_cases heq : E.φ (a + h) = E.φ a + 1
    · exact ⟨0, zero_mem _, by rw [hs.eq_add a ha heq, extend_add_of_eq hs ha heq, add_zero]⟩
    · refine ⟨-E.extend s ϖ x (a + h), neg_mem (subset_span ⟨_, ⟨hA.add_h_mem a ha,
        hs.add_lt a ha heq⟩, rfl⟩), ?_⟩
      rw [extend_add_of_ne hs ha heq]
      abel
  have hW₀ : span _ (Set.range fun l => E.divided s σ ϖ x (seq l 0)) = M := by
    refine span_range_eq_of_forall_successor hϖ hseq hss hfg hW fun a ha => ?_
    have hmem (hlt : a < s a) : (σ ϖ / ϖ) • E.divided s σ ϖ x a ∈
        span (AddValuation.toValuation v).integer
          (E.divided s σ ϖ x '' {c | c ∈ E.A ∧ c < s a}) :=
      AddValuation.smul_mem_of_nonneg (by simp [v.map_div, hσ, hϖ])
        (subset_span ⟨a, ⟨ha, hlt⟩, rfl⟩)
    by_cases heq : E.φ (a + h) = E.φ a + 1
    · have := hs.eq_add a ha heq
      exact ⟨0, zero_mem _, _, hmem (by omega), by
        rw [this, divided_add_of_eq hs ha heq, smul_zero, zero_add]⟩
    · obtain ⟨r, hr⟩ := divided_add_of_ne (σ := σ) (x := x) hs hϖ0 ha heq
      refine ⟨-(ϖ ^ r • E.divided s σ ϖ x (a + h)), neg_mem (AddValuation.smul_mem_of_nonneg ?_
        (hW ▸ subset_span ⟨_, hA.add_h_mem a ha, rfl⟩)), _,
        hmem (by have := hs.add_lt a ha heq; omega), ?_⟩
      · rw [v.map_pow, hϖ]
        exact nsmul_nonneg zero_le_one r
      · rw [smul_neg, smul_smul, ← pow_succ', hr]
        abel
  obtain ⟨u, hu⟩ := exists_basis_coe_eq hϖ (hyM.trans hF₀.ge)
  obtain ⟨w, hw⟩ := exists_basis_coe_eq hϖ (hyM.trans hW₀.ge)
  obtain ⟨e, he⟩ := hseq.exists_perm
  have hM : HasHodgeType v (superbasicFrobenius m σ ϖ) ϖ (μ ∘ e) M := by
    refine hasHodgeType_iff.mpr ⟨u, w, by rw [hu, hF₀], by rw [hw, hW₀], fun l => ?_⟩
    simp only [hu, hw, divided, height_eq_of_φ_eq (he l), Function.comp_apply]
    rw [smul_inv_smul₀ (pow_ne_zero _ hϖ0)]
  simpa [Function.comp_assoc] using hM.comp_perm e.symm

/-- A lattice of Hodge type `μ` with `A(M) = A` and `φ ≤ φ_M` has `φ_M = φ`. -/
private theorem frobeniusDivisibility_eq_of_le (hσ : ∀ c, v (σ c) = v c) (hϖ : v ϖ = 1)
    {M : Submodule (AddValuation.toValuation v).integer (Fin h → K)}
    (hM : HasHodgeType v (superbasicFrobenius m σ ϖ) ϖ μ M)
    (hAM : leadingIndices v (M : Set (Fin h → K)) = E.A)
    (hle : ∀ a ∈ E.A, E.φ a ≤ frobeniusDivisibility v m σ ϖ M a) :
    frobeniusDivisibility v m σ ϖ M = E.φ := by
  obtain ⟨seq, hseq⟩ := E.exists_isSequenceDecomposition
  obtain ⟨seq', hseq'⟩ := hM.exists_isSequenceDecomposition hσ hϖ
  rw [hAM] at hseq'
  funext a
  by_cases ha : a ∈ E.A
  · exact (hseq.eqOn_of_le hseq' hle ha).symm
  · rw [frobeniusDivisibility_of_notMem (hAM ▸ ha), (E.φ_eq_bot_iff a).mpr ha]

/-- **Every extended semi-module occurs** ([Vie06, Theorem 4.3]). Let `σ` preserve `v`, let
`v(ϖ) = 1` and let `m` be coprime to `h`. For every extended semi-module `E` for `μ` there is a
lattice `M` of Hodge type `μ` for the superbasic Frobenius `b σ` whose set of leading indices is
`E.A` and whose function `φ_M` is `E.φ`. -/
theorem exists_hasHodgeType (E : ExtendedSemiModule m h μ) (hσ : ∀ c, v (σ c) = v c)
    (hϖ : v ϖ = 1) (hmh : m.Coprime h) :
    ∃ M : Submodule (AddValuation.toValuation v).integer (Fin h → K),
      HasHodgeType v (superbasicFrobenius m σ ϖ) ϖ μ M ∧
      leadingIndices v (M : Set (Fin h → K)) = E.A ∧
      frobeniusDivisibility v m σ ϖ M = E.φ := by
  have hA := E.isNormalizedSemiModule
  obtain ⟨seq, hseq⟩ := E.exists_isSequenceDecomposition
  obtain ⟨s, hs, hss⟩ := E.exists_isSuccessor hseq
  obtain ⟨y, hyB, hy⟩ := hA.exists_mem_residueBasis_Ici_subset (NeZero.pos h) hmh
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ b ∈ residueBasis h E.A, Set.Ici (b - m + N * h : ℤ) ⊆ E.A := by
    refine ⟨(y + m - sInf E.A).toNat, fun b hb => (Set.Ici_subset_Ici.mpr ?_).trans hy⟩
    have := csInf_le hA.bddBelow (residueBasis_subset hb)
    have hh : (1 : ℤ) ≤ h := by exact_mod_cast NeZero.pos h
    nlinarith [Int.self_le_toNat (y + m - sInf E.A),
      Int.natCast_nonneg (y + m - sInf E.A).toNat]
  -- The lattice spanned by an approximate solution of the recursion.
  obtain ⟨x, hx, hstep⟩ := exists_step_sub_mem (σ := σ) hs hσ hϖ hmh hyB hN
  obtain ⟨u, hu, hAM⟩ := leadingIndices_span_image hs hϖ hmh hx
  set M := span (AddValuation.toValuation v).integer (E.extend s ϖ x '' E.A) with hM
  have hyM : leadingIndexSubmodule v h y ≤ M := fun z hz =>
    mem_of_Ici_subset_leadingIndices (hy.trans hAM.superset) (mem_leadingIndexSubmodule.mp hz)
  have hFM : ∀ a ∈ E.A, E.extend s ϖ x a ∈ M := fun a ha => subset_span ⟨a, ha, rfl⟩
  have hWM : ∀ a ∈ E.A, E.divided s σ ϖ x a ∈ M := by
    refine divided_mem hs hσ hϖ hN (fun b hb => ?_) hmh
    rcases eq_or_ne b y with rfl | hby
    · refine hyM (mem_leadingIndexSubmodule.mpr (le_of_eq ?_))
      rw [leadingIndex_inv_pow_smul_superbasicFrobenius hσ hϖ,
        leadingIndex_extend hs hϖ hx _ (hN b hb Set.self_mem_Ici), ← WithTop.coe_add]
      congr 1
      ring
    · have hbM := hFM b (residueBasis_subset hb)
      rw [extend_of_mem_residueBasis hb] at hbM
      rw [← step_of_ne hby, ← sub_add_cancel (E.step s σ ϖ N y x b) (x b)]
      exact M.add_mem (hyM (hstep b hb)) hbM
  have hHodge := hasHodgeType_of_span_eq hs hσ hϖ hseq hss
    (hu ▸ fg_span (Set.finite_range _)) hyM hM.symm (span_divided_eq hs hσ hϖ hN hx hAM hWM)
  refine ⟨M, hHodge, hAM, frobeniusDivisibility_eq_of_le hσ hϖ hHodge hAM fun a ha => ?_⟩
  rw [φ_eq_height ha, coe_le_frobeniusDivisibility_iff hσ hϖ
    (hAM ▸ hA.bddBelow) fun _ hz => hHodge.apply_mem hσ (zero_le_one.trans_eq hϖ.symm) hz]
  exact ⟨_, hFM a ha, leadingIndex_extend hs hϖ hx a ha, hWM a ha⟩

end Approximation

end ExtendedSemiModule

end TauCeti
