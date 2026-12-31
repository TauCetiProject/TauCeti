/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.SingleOracle.Stage.Relative
public import TauCeti.Computability.SingleOracle.Prefix
public import TauCeti.Computability.SingleOracle.Limit
public import Mathlib.Order.Filter.EventuallyConst
import TauCeti.Computability.Primrec.List
import TauCeti.Computability.SingleOracle.Combinators
import TauCeti.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Lattice.Prod
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Interval.Finset.Nat

/-!
# Normalized stage approximations and recorded uses

This file defines a normalized stage approximation for oracle programs
`TauCeti.Oracle.Single.Code`, built on top of `TauCeti.Oracle.Single.Code.evalStage`. At stage `s`
and against a sequence of stage oracle answers `σ : ℕ → ℕ → Option ℕ`, the program `c` is simulated
at each argument `y` with fuel `s / 2` against `σ s`, so the inputs, outputs and uses of the
restricted simulations are below `s / 2` (uses at most `s / 2`). The **recorded use**
`normUse σ s c x` is `x + 1` plus the historical maximum `normHistUse σ s c x` of the uses of all
convergent restricted simulations at arguments `y ≤ x` and stages `t ≤ s`. The normalized
computation `normStage σ s c x` converges when `x < s / 2` and the restricted simulations at all
`y ≤ x` converge at stage `s`, returning the output of the simulation at `x`.

Unlike raw stage evaluation, the recorded uses are strictly increasing in the argument,
nondecreasing in the stage, and bounded by `s` whenever `x < s / 2`. Moreover, a convergent
normalized computation persists while the answers agree with its stage below `normHistUse σ s c x`
(and hence below `normUse σ s c x`), and if the answers of `σ` agree throughout the intervening
stages then the recorded use itself remains unchanged and bounded by the stage at which the
computation converged.

The index transformation `TauCeti.Oracle.Single.Code.normCode` (defined in
`TauCeti.Computability.SingleOracle.Prefix`) computes `c` at `x` precisely when `c` converges at
every `y ≤ x`, and therefore agrees with `c` on every total computation. Under pointwise
convergence of the stage answers (in particular for monotone enumerations of c.e. sets), at inputs
`x` where `normCode c` halts relative to the limit oracle (equivalently, where `c` halts on all
`y ≤ x`), normalized stage computations eventually converge to `normCode c` and their recorded
uses eventually stabilize.

Finally, the file includes two separating checks for concrete oracle programs: for the unhalved
variant using raw stage computations, the recorded use can exceed a later stage `s + 2` even when
`A (s + 2) = A s`; and the historical maximum use `normHistUse` alone need not be strictly
increasing in the argument.

## Main definitions

* `TauCeti.Oracle.Single.Code.normHistUse`: historical maximum of restricted uses over `t ≤ s` and
  `y ≤ x`.
* `TauCeti.Oracle.Single.Code.normUse`: recorded use `x + 1 + normHistUse σ s c x`.
* `TauCeti.Oracle.Single.Code.normStage`: normalized stage computation with fuel `s / 2`.

## Main results

* `TauCeti.Oracle.Single.Code.normHistUse_le_iff`: upper-bound characterization of the historical
  maximum use.
* `TauCeti.Oracle.Single.Code.normUse_le`, `TauCeti.Oracle.Single.Code.normUse_strictMono`,
  `TauCeti.Oracle.Single.Code.normUse_mono_stage`: stage bound and monotonicity of recorded uses.
* `TauCeti.Oracle.Single.Code.normStage_eq_some_of_eqOn`,
  `TauCeti.Oracle.Single.Code.normUse_eq_of_forall_evalStage_half_eq`,
  `TauCeti.Oracle.Single.Code.normUse_eq_of_eqOn`,
  `TauCeti.Oracle.Single.Code.normStage_eq_some_of_eqOn_normHistUse`,
  `TauCeti.Oracle.Single.Code.normUse_eq_of_eqOn_normHistUse`: persistence of normalized
  computations and recorded uses under agreement below the recorded use (or below `normHistUse`,
  assuming convergence at `s` for the recorded-use preservation results).
* `TauCeti.Oracle.Single.Code.eventually_normStage_of_converges`,
  `TauCeti.Oracle.Single.Code.eventuallyConst_normUse_of_converges`: eventual convergence and
  stabilization at inputs where `normCode c` halts relative to the limit oracle (equivalently, `c`
  halts on all `y ≤ x`), with specializations to monotone enumerations.
* `TauCeti.Oracle.Single.Code.primrec_normStage`,
  `TauCeti.Oracle.Single.Code.computableIn_normStage` (and their `normHistUse`/`normUse`
  counterparts): effectiveness.
* `TauCeti.Oracle.Single.Code.exists_code_not_persistent_unhalvedUse`,
  `TauCeti.Oracle.Single.Code.exists_code_normHistUse_eq_and_normUse_lt`: separating checks for
  the unhalved variant's stage bound (despite restored endpoint answers) and non-strict
  monotonicity of `normHistUse` alone.

## References

* S. Lempp and M. Lerman, *Priority arguments using iterated trees of strategies*, preprint,
  pp. 2 and 14; <https://people.math.wisc.edu/~slempp/papers/oberwolf.pdf>.
-/

public section

open Filter TauCeti.Approximation TauCeti.Enumeration

namespace TauCeti.Oracle.Single.Code

/-! ### Normalized stage approximation and recorded uses -/

/-- The historical maximum of the uses of the restricted stage simulations `evalStage (σ t) (t / 2)
c y` over stages `t ≤ s` and arguments `y ≤ x` (with failed simulations contributing `0`). -/
def normHistUse (σ : ℕ → ℕ → Option ℕ) (s : ℕ) (c : Code) (x : ℕ) : ℕ :=
  ((Finset.range (s + 1)) ×ˢ (Finset.range (x + 1))).sup fun p =>
    ((evalStage (σ p.1) (p.1 / 2) c p.2).map Halt.use).getD 0

/-- The recorded use of the normalized stage approximation at stage `s` and argument `x`:
`x + 1 + normHistUse σ s c x`. It depends on the stage answers at all stages `t ≤ s`. -/
def normUse (σ : ℕ → ℕ → Option ℕ) (s : ℕ) (c : Code) (x : ℕ) : ℕ :=
  x + 1 + normHistUse σ s c x

/-- The normalized stage computation of `c` at stage `s` on argument `x` against stage answers
`σ`: it converges when `x < s / 2` and the restricted simulation `evalStage (σ s) (s / 2) c y`
converges at every `y ≤ x`, returning the output at `x`. -/
def normStage (σ : ℕ → ℕ → Option ℕ) (s : ℕ) (c : Code) (x : ℕ) : Option ℕ :=
  if x < s / 2 ∧ ∀ y ≤ x, (evalStage (σ s) (s / 2) c y).isSome then
    (evalStage (σ s) (s / 2) c x).map Halt.output
  else none

variable {σ τ : ℕ → ℕ → Option ℕ} {s t x y v : ℕ} {c : Code} {d : Halt}

/-- Unfolding `TauCeti.Oracle.Single.Code.normHistUse`. -/
theorem normHistUse_def (σ : ℕ → ℕ → Option ℕ) (s : ℕ) (c : Code) (x : ℕ) :
    normHistUse σ s c x =
      ((Finset.range (s + 1)) ×ˢ (Finset.range (x + 1))).sup fun p =>
        ((evalStage (σ p.1) (p.1 / 2) c p.2).map Halt.use).getD 0 := (rfl)

/-- Unfolding `TauCeti.Oracle.Single.Code.normUse`. -/
theorem normUse_def (σ : ℕ → ℕ → Option ℕ) (s : ℕ) (c : Code) (x : ℕ) :
    normUse σ s c x = x + 1 + normHistUse σ s c x := (rfl)

/-- Unfolding `TauCeti.Oracle.Single.Code.normStage`. -/
theorem normStage_def (σ : ℕ → ℕ → Option ℕ) (s : ℕ) (c : Code) (x : ℕ) :
    normStage σ s c x =
      if x < s / 2 ∧ ∀ y ≤ x, (evalStage (σ s) (s / 2) c y).isSome then
        (evalStage (σ s) (s / 2) c x).map Halt.output
      else none := (rfl)

/-- Characterization of convergence of `normStage` to a given value `v`. -/
@[simp]
theorem normStage_eq_some_iff :
    normStage σ s c x = some v ↔
      x < s / 2 ∧ (∀ y ≤ x, (evalStage (σ s) (s / 2) c y).isSome) ∧
        (evalStage (σ s) (s / 2) c x).map Halt.output = some v := by
  unfold normStage
  split_ifs with h
  · exact ⟨fun hv => ⟨h.1, h.2, hv⟩, fun hv => hv.2.2⟩
  · simp only [false_iff]
    exact fun hv => h ⟨hv.1, hv.2.1⟩

/-- Characterization of convergence of `normStage`. -/
@[simp]
theorem normStage_isSome_iff :
    (normStage σ s c x).isSome ↔
      x < s / 2 ∧ ∀ y ≤ x, (evalStage (σ s) (s / 2) c y).isSome := by
  unfold normStage
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => by simpa only [Option.isSome_map] using h.2 x le_rfl⟩
  · simp [h]

/-- Characterization of divergence of `normStage`. -/
@[simp]
theorem normStage_eq_none_iff :
    normStage σ s c x = none ↔
      (x < s / 2 → ∃ y ≤ x, evalStage (σ s) (s / 2) c y = none) := by
  rw [← Option.not_isSome_iff_eq_none, normStage_isSome_iff]
  simp

/-- Stage `0` has no convergent normalized computations. -/
@[simp]
theorem normStage_zero (σ : ℕ → ℕ → Option ℕ) (c : Code) (x : ℕ) :
    normStage σ 0 c x = none := by
  simp

/-- Stage `1` has no convergent normalized computations. -/
@[simp]
theorem normStage_one (σ : ℕ → ℕ → Option ℕ) (c : Code) (x : ℕ) :
    normStage σ 1 c x = none := by
  simp

/-- Normalized stage computation fails whenever `s / 2 ≤ x`. -/
theorem normStage_eq_none_of_le (hx : s / 2 ≤ x) : normStage σ s c x = none :=
  normStage_eq_none_iff.2 fun hlt => absurd hlt (not_lt.mpr hx)

/-- A convergent normalized computation has input strictly below `s / 2`. -/
theorem normStage_input_lt (h : normStage σ s c x = some v) : x < s / 2 :=
  (normStage_eq_some_iff.1 h).1

/-- A convergent normalized computation has output strictly below `s / 2`. -/
theorem normStage_output_lt (h : normStage σ s c x = some v) : v < s / 2 := by
  obtain ⟨-, -, hv⟩ := normStage_eq_some_iff.1 h
  obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.1 hv
  exact evalStage_output_lt hd

/-- A convergent normalized computation has program index strictly below `s / 2`. -/
theorem normStage_index_lt (h : normStage σ s c x = some v) : Encodable.encode c < s / 2 := by
  obtain ⟨-, -, hv⟩ := normStage_eq_some_iff.1 h
  obtain ⟨d, hd, -⟩ := Option.map_eq_some_iff.1 hv
  exact evalStage_index_lt hd

/-- Convergence of `normStage` at `x` implies convergence at every `y ≤ x` at the same stage. -/
theorem normStage_isSome_of_le (h : (normStage σ s c x).isSome) (hy : y ≤ x) :
    (normStage σ s c y).isSome := by
  obtain ⟨hx, hall⟩ := normStage_isSome_iff.1 h
  exact normStage_isSome_iff.2 ⟨by omega, fun z hz => hall z (hz.trans hy)⟩

/-- Normalized stage computation depends only on the stage-`s` answers below `s / 2`. -/
theorem normStage_eq_of_eqOn (hστ : Set.EqOn (σ s) (τ s) (Set.Iio (s / 2))) :
    normStage σ s c x = normStage τ s c x := by
  have heq : ∀ y, evalStage (σ s) (s / 2) c y = evalStage (τ s) (s / 2) c y :=
    fun y => evalStage_eq_of_eqOn hστ
  simp only [normStage, heq]

/-- Upper-bound characterization of `normHistUse`: it is at most `U` precisely when every
convergent restricted simulation at `t ≤ s` and `y ≤ x` has use at most `U`. -/
theorem normHistUse_le_iff {U : ℕ} :
    normHistUse σ s c x ≤ U ↔
      ∀ t ≤ s, ∀ y ≤ x, ∀ d : Halt, evalStage (σ t) (t / 2) c y = some d → d.use ≤ U := by
  rw [normHistUse_def, Finset.sup_le_iff]
  constructor
  · intro h t ht y hy d hd
    have hmem : (t, y) ∈ Finset.range (s + 1) ×ˢ Finset.range (x + 1) :=
      Finset.mem_product.2 ⟨Finset.mem_range.2 (by omega), Finset.mem_range.2 (by omega)⟩
    simpa [hd] using h (t, y) hmem
  · rintro h ⟨t, y⟩ hp
    obtain ⟨ht, hy⟩ := Finset.mem_product.1 hp
    cases hd : evalStage (σ t) (t / 2) c y with
    | none => simp
    | some d =>
      simpa using h t (Nat.lt_succ_iff.1 (Finset.mem_range.1 ht))
        y (Nat.lt_succ_iff.1 (Finset.mem_range.1 hy)) d hd

/-- The historical maximum use at `(s, x)` is at most `s / 2`. -/
theorem normHistUse_le : normHistUse σ s c x ≤ s / 2 :=
  normHistUse_le_iff.2 fun _ ht _ _ _ hd => (evalStage_use_le hd).trans (Nat.div_le_div_right ht)

/-- The use of any convergent restricted simulation with `t ≤ s` and `y ≤ x` is bounded by
`normHistUse σ s c x`. -/
theorem use_le_normHistUse (ht : t ≤ s) (hy : y ≤ x)
    (hd : evalStage (σ t) (t / 2) c y = some d) :
    d.use ≤ normHistUse σ s c x :=
  normHistUse_le_iff.1 le_rfl t ht y hy d hd

/-- The historical maximum use is monotone in the argument. -/
theorem normHistUse_mono_arg : Monotone (normHistUse σ s c) := fun _ _ h =>
  Finset.sup_mono
    (Finset.product_subset_product (Finset.Subset.refl _) (Finset.range_mono (by omega)))

/-- The historical maximum use is monotone in the stage. -/
theorem normHistUse_mono_stage : Monotone fun s => normHistUse σ s c x := fun _ _ h =>
  Finset.sup_mono
    (Finset.product_subset_product (Finset.range_mono (by omega)) (Finset.Subset.refl _))

/-- The recorded use is at most `s` whenever `x < s / 2`. -/
theorem normUse_le (hx : x < s / 2) : normUse σ s c x ≤ s := by
  have := normHistUse_le (σ := σ) (s := s) (c := c) (x := x)
  rw [normUse_def]
  omega

/-- The recorded use of a convergent normalized computation is at most its stage. -/
theorem normUse_le_of_normStage_eq_some (h : normStage σ s c x = some v) :
    normUse σ s c x ≤ s :=
  normUse_le (normStage_input_lt h)

/-- Every argument lies strictly below its recorded use. -/
theorem lt_normUse : x < normUse σ s c x := by
  rw [normUse_def]
  omega

/-- The historical maximum use is strictly below the recorded use. -/
theorem normHistUse_lt_normUse : normHistUse σ s c x < normUse σ s c x := by
  rw [normUse_def]
  omega

/-- The use of any convergent restricted simulation with `t ≤ s` and `y ≤ x` is strictly below
`normUse σ s c x`. -/
theorem use_lt_normUse (ht : t ≤ s) (hy : y ≤ x)
    (hd : evalStage (σ t) (t / 2) c y = some d) :
    d.use < normUse σ s c x := by
  have := use_le_normHistUse ht hy hd
  rw [normUse_def]
  omega

/-- The recorded use is strictly increasing in the argument. -/
theorem normUse_strictMono : StrictMono (normUse σ s c) := fun _ _ h => by
  have := normHistUse_mono_arg (σ := σ) (s := s) (c := c) h.le
  rw [normUse_def, normUse_def]
  omega

/-- The recorded use is nondecreasing in the stage. -/
theorem normUse_mono_stage : Monotone fun s => normUse σ s c x := fun _ _ h =>
  Nat.add_le_add_left (normHistUse_mono_stage h) (x + 1)

/-- The recorded use at stage `s` depends only on the answers at stages `t ≤ s` below `t / 2`. -/
theorem normUse_eq_of_eqOn_stages (hστ : ∀ t ≤ s, Set.EqOn (σ t) (τ t) (Set.Iio (t / 2))) :
    normUse σ s c x = normUse τ s c x := by
  rw [normUse_def, normUse_def, normHistUse_def, normHistUse_def]
  congr 1
  refine Finset.sup_congr rfl fun p hp => ?_
  have hps : p.1 ≤ s := Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_product.1 hp).1)
  rw [evalStage_eq_of_eqOn (hστ p.1 hps)]

/-! ### Persistence of computation and recorded use -/

/-- When `normStage σ s c x = some v` and `τ t` agrees with `σ s` below `normHistUse σ s c x` at a
later stage `t ≥ s`, the restricted simulations at all `y ≤ x` remain unchanged. -/
theorem evalStage_half_eq_of_normStage_eq_some_of_eqOn (h : normStage σ s c x = some v)
    (hst : s ≤ t) (hagree : Set.EqOn (σ s) (τ t) (Set.Iio (normHistUse σ s c x))) (hy : y ≤ x) :
    evalStage (τ t) (t / 2) c y = evalStage (σ s) (s / 2) c y := by
  obtain ⟨-, hall, -⟩ := normStage_eq_some_iff.1 h
  obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 (hall y hy)
  rw [hd]
  exact evalStage_eq_some_of_eqOn hd
    (hagree.mono fun _ hz => hz.trans_le (use_le_normHistUse le_rfl hy hd))
    (Nat.div_le_div_right hst)

/-- **Persistence (historical use).** A convergent normalized computation at stage `s` against `σ`
persists with the same value at any later stage `t ≥ s` against any sequence `τ` whose stage-`t`
answers agree with `σ s` below `normHistUse σ s c x`. -/
theorem normStage_eq_some_of_eqOn_normHistUse (h : normStage σ s c x = some v) (hst : s ≤ t)
    (hagree : Set.EqOn (σ s) (τ t) (Set.Iio (normHistUse σ s c x))) :
    normStage τ t c x = some v := by
  obtain ⟨hx, hall, hv⟩ := normStage_eq_some_iff.1 h
  have hdiv : s / 2 ≤ t / 2 := Nat.div_le_div_right hst
  refine normStage_eq_some_iff.2 ⟨by omega, fun y hy => ?_, ?_⟩
  · rw [evalStage_half_eq_of_normStage_eq_some_of_eqOn h hst hagree hy]
    exact hall y hy
  · rw [evalStage_half_eq_of_normStage_eq_some_of_eqOn h hst hagree le_rfl]
    exact hv

/-- **Persistence.** A convergent normalized computation at stage `s` against `σ` persists with the
same value at any later stage `t ≥ s` against any sequence `τ` whose stage-`t` answers agree with
`σ s` below `normUse σ s c x`. -/
theorem normStage_eq_some_of_eqOn (h : normStage σ s c x = some v) (hst : s ≤ t)
    (hagree : Set.EqOn (σ s) (τ t) (Set.Iio (normUse σ s c x))) :
    normStage τ t c x = some v :=
  normStage_eq_some_of_eqOn_normHistUse h hst
    (hagree.mono fun _ hz => hz.trans normHistUse_lt_normUse)

/-- If every restricted simulation on `y ≤ x` at every stage `t' ∈ [s, t]` equals the simulation
at stage `s`, then the recorded use does not change between `s` and `t`. -/
theorem normUse_eq_of_forall_evalStage_half_eq (hst : s ≤ t)
    (heq : ∀ t' ∈ Set.Icc s t, ∀ y ≤ x,
      evalStage (σ t') (t' / 2) c y = evalStage (σ s) (s / 2) c y) :
    normUse σ t c x = normUse σ s c x := by
  refine le_antisymm ?_ (normUse_mono_stage hst)
  rw [normUse_def, normUse_def, add_le_add_iff_left]
  refine normHistUse_le_iff.2 fun r hr y hy d hd => ?_
  rcases le_total r s with hrs | hsr
  · exact use_le_normHistUse hrs hy hd
  · rw [heq r ⟨hsr, hr⟩ y hy] at hd
    exact use_le_normHistUse le_rfl hy hd

/-- If `normStage σ s c x` converges and the stage answers agree with `σ s` below
`normHistUse σ s c x` at every stage from `s` to `t`, then the recorded use does not grow between
`s` and `t`. -/
theorem normUse_eq_of_eqOn_normHistUse (h : normStage σ s c x = some v) (hst : s ≤ t)
    (hagree : ∀ t' ∈ Set.Icc s t, Set.EqOn (σ s) (σ t') (Set.Iio (normHistUse σ s c x))) :
    normUse σ t c x = normUse σ s c x :=
  normUse_eq_of_forall_evalStage_half_eq hst fun t' ht' _ hy =>
    evalStage_half_eq_of_normStage_eq_some_of_eqOn h ht'.1 (hagree t' ht') hy

/-- If `normStage σ s c x` converges and the stage answers agree with `σ s` below
`normUse σ s c x` at every stage from `s` to `t`, then the recorded use does not grow between `s`
and `t`. -/
theorem normUse_eq_of_eqOn (h : normStage σ s c x = some v) (hst : s ≤ t)
    (hagree : ∀ t' ∈ Set.Icc s t, Set.EqOn (σ s) (σ t') (Set.Iio (normUse σ s c x))) :
    normUse σ t c x = normUse σ s c x :=
  normUse_eq_of_eqOn_normHistUse h hst fun t' ht' =>
    (hagree t' ht').mono fun _ hz => hz.trans normHistUse_lt_normUse

/-- If `normStage σ s c x` converges and the answers agree with `σ s` below `normHistUse σ s c x`
at every stage in `Set.Icc s t`, then the recorded use at stage `t` is bounded by `s` (for any
stage `t`, by monotonicity when `t ≤ s`). -/
theorem normUse_le_of_eqOn_normHistUse (h : normStage σ s c x = some v)
    (hagree : ∀ t' ∈ Set.Icc s t, Set.EqOn (σ s) (σ t') (Set.Iio (normHistUse σ s c x))) :
    normUse σ t c x ≤ s := by
  rcases le_total s t with hst | hts
  · exact (normUse_eq_of_eqOn_normHistUse h hst hagree).le.trans (normUse_le_of_normStage_eq_some h)
  · exact (normUse_mono_stage hts).trans (normUse_le_of_normStage_eq_some h)

/-- If `normStage σ s c x` converges and the answers agree with `σ s` below `normUse σ s c x` at
every stage in `Set.Icc s t`, then the recorded use at stage `t` is bounded by `s` (for any stage
`t`, by monotonicity when `t ≤ s`). -/
theorem normUse_le_of_eqOn (h : normStage σ s c x = some v)
    (hagree : ∀ t' ∈ Set.Icc s t, Set.EqOn (σ s) (σ t') (Set.Iio (normUse σ s c x))) :
    normUse σ t c x ≤ s :=
  normUse_le_of_eqOn_normHistUse h fun t' ht' =>
    (hagree t' ht').mono fun _ hz => hz.trans normHistUse_lt_normUse

/-- A convergent normalized computation is sound for `normCode c` relative to any oracle extending
the stage answers below `normHistUse σ s c x`. -/
theorem normStage_sound {O : ℕ →. ℕ} (h : normStage σ s c x = some v)
    (hσ : ∀ z < normHistUse σ s c x, ∀ y, σ s z = some y → y ∈ O z) :
    v ∈ eval O (normCode c) x := by
  obtain ⟨-, hall, hv⟩ := normStage_eq_some_iff.1 h
  refine mem_eval_normCode_iff.2 ⟨fun y hy => ?_, ?_⟩
  · obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 (hall y hy)
    exact Part.dom_iff_mem.2 ⟨d.output,
      evalStage_sound hd fun z hz => hσ z (hz.trans_le (use_le_normHistUse le_rfl hy hd))⟩
  · obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.1 hv
    exact evalStage_sound hd fun z hz => hσ z (hz.trans_le (use_le_normHistUse le_rfl le_rfl hd))

/-! ### Eventual convergence, stabilization, and monotone enumerations -/

/-- Under converging oracle answers, if `c` has convergent stage runs against the limit answers at
all `y ≤ x`, then from some stage on every restricted simulation `evalStage (σ s) (s / 2) c y`
for `y ≤ x` stabilizes to that fixed limit run. -/
private theorem eventually_evalStage_half_of_converges {τ₀ : ℕ → Option ℕ}
    (hconv : Converges σ τ₀) (hlim : ∀ y ≤ x, ∃ k d, evalStage τ₀ k c y = some d) :
    ∃ D : ℕ → Halt, (∀ y ≤ x, ∃ k, evalStage τ₀ k c y = some (D y)) ∧
      ∀ᶠ s in atTop, x < s / 2 ∧ ∀ y ≤ x, evalStage (σ s) (s / 2) c y = some (D y) := by
  have hlim' : ∀ y ∈ Finset.range (x + 1), ∃ v k u, evaln τ₀ k c y = some ⟨v, u⟩ := by
    intro y hy
    obtain ⟨k, d, hd⟩ := hlim y (Nat.lt_succ_iff.1 (Finset.mem_range.1 hy))
    exact ⟨d.output, k, d.use, (evalStage_eq_some_iff.1 hd).2.1⟩
  choose! v hv using hlim'
  obtain ⟨u, s₀, H⟩ := exists_forall_evalStage_eq_some_of_forall_exists_evaln
    (I := Finset.range (x + 1)) (σ := τ₀) (c := fun _ => c) (x := id) (y := v) hv
  have hdiv : Tendsto (fun s : ℕ => s / 2) atTop atTop :=
    (Filter.map_div_atTop_eq_nat 2 (by decide)).le
  refine ⟨fun y => ⟨v y, u y⟩, fun y hy =>
    ⟨s₀, H τ₀ (fun _ _ => rfl) s₀ le_rfl y (Finset.mem_range.2 (by omega))⟩, ?_⟩
  refine ((hconv.eventually_forall_mem (Finset.range ((Finset.range (x + 1)).sup u))).and
    (hdiv.eventually_ge_atTop (max s₀ (x + 1)))).mono ?_
  rintro s ⟨hagree, hge⟩
  refine ⟨by omega, fun y hy => H (σ s) ?_ (s / 2) (by omega) y (Finset.mem_range.2 (by omega))⟩
  exact fun z hz => (hagree z (Finset.mem_range.2 hz)).symm

/-- **Eventual convergence.** If the stage answers converge pointwise to `τ₀` and `c` has
convergent stage runs against `τ₀` at every `y ≤ x`, then `normStage σ s c x` eventually stabilizes
to the output at `x`. -/
theorem eventually_normStage_of_converges {τ₀ : ℕ → Option ℕ} (hconv : Converges σ τ₀)
    (hlim : ∀ y ≤ x, ∃ k d, evalStage τ₀ k c y = some d) :
    ∃ d k, evalStage τ₀ k c x = some d ∧ ∀ᶠ s in atTop, normStage σ s c x = some d.output := by
  obtain ⟨D, hD, hsev⟩ := eventually_evalStage_half_of_converges hconv hlim
  obtain ⟨k, hk⟩ := hD x le_rfl
  refine ⟨D x, k, hk, hsev.mono fun s ⟨hx, hs⟩ => normStage_eq_some_iff.2
    ⟨hx, fun y hy => by simp [hs y hy], by simp [hs x le_rfl]⟩⟩

/-- **Stabilization of recorded uses.** Under the same hypotheses, `normUse σ s c x` is eventually
constant. -/
theorem eventuallyConst_normUse_of_converges {τ₀ : ℕ → Option ℕ} (hconv : Converges σ τ₀)
    (hlim : ∀ y ≤ x, ∃ k d, evalStage τ₀ k c y = some d) :
    EventuallyConst (fun s => normUse σ s c x) atTop := by
  obtain ⟨D, -, hsev⟩ := eventually_evalStage_half_of_converges hconv hlim
  obtain ⟨s₀, hs₀⟩ := eventually_atTop.1 hsev
  refine eventuallyConst_atTop.2 ⟨s₀, fun s hs =>
    normUse_eq_of_forall_evalStage_half_eq hs fun t' ht' y hy => ?_⟩
  rw [(hs₀ t' ht'.1).2 y hy, (hs₀ s₀ le_rfl).2 y hy]

private theorem exists_evalStage_of_forall_dom {O : ℕ →. ℕ} {τ₀ : ℕ → Option ℕ}
    (hO : ∀ z y, y ∈ O z → τ₀ z = some y) (hdom : ∀ y ≤ x, (eval O c y).Dom) :
    ∀ y ≤ x, ∃ k d, evalStage τ₀ k c y = some d := by
  intro y hy
  obtain ⟨w, hw⟩ := Part.dom_iff_mem.1 (hdom y hy)
  obtain ⟨d, -, k, hk⟩ := exists_eventually_evalStage_eq_some_of_mem_eval hO hw
  exact ⟨k, d, hk k le_rfl⟩

/-- If `σ s` converges pointwise to answers supplying every value of `O`, then any value of
`normCode c` relative to `O` eventually appears in `normStage`. -/
theorem eventually_normStage_eq_some_of_mem_eval_normCode {O : ℕ →. ℕ} {τ₀ : ℕ → Option ℕ}
    (hconv : Converges σ τ₀) (hO : ∀ z y, y ∈ O z → τ₀ z = some y)
    (hv : v ∈ eval O (normCode c) x) :
    ∀ᶠ s in atTop, normStage σ s c x = some v := by
  obtain ⟨hdom, hvx⟩ := mem_eval_normCode_iff.1 hv
  obtain ⟨d, k, hk, hsev⟩ := eventually_normStage_of_converges hconv
    (exists_evalStage_of_forall_dom hO hdom)
  obtain ⟨d', hd', s', hs'⟩ := exists_eventually_evalStage_eq_some_of_mem_eval hO hvx
  have hdd' : d = d' := evalStage_unique hk (hs' s' le_rfl)
  rw [hdd', hd'] at hsev
  exact hsev

/-- If `σ s` converges pointwise to answers supplying every value of `O`, and `normCode c` halts
at `x` relative to `O`, then the recorded use `normUse σ s c x` is eventually constant. -/
theorem eventuallyConst_normUse_of_dom_eval_normCode {O : ℕ →. ℕ} {τ₀ : ℕ → Option ℕ}
    (hconv : Converges σ τ₀) (hO : ∀ z y, y ∈ O z → τ₀ z = some y)
    (hdom : (eval O (normCode c) x).Dom) :
    EventuallyConst (fun s => normUse σ s c x) atTop :=
  eventuallyConst_normUse_of_converges hconv
    (exists_evalStage_of_forall_dom hO (dom_eval_normCode_iff.1 hdom))

/-- Soundness of a frequently occurring normalized computation whose recorded use stays eventually
bounded along converging oracle answers. -/
theorem mem_eval_normCode_of_frequently_normStage {O : ℕ →. ℕ} {τ₀ : ℕ → Option ℕ}
    (hconv : Converges σ τ₀) (hO : ∀ z y, τ₀ z = some y → y ∈ O z)
    (hv : ∃ᶠ s in atTop, normStage σ s c x = some v)
    (hU : ∃ U, ∀ᶠ s in atTop, normUse σ s c x ≤ U) :
    v ∈ eval O (normCode c) x := by
  obtain ⟨U, hU⟩ := hU
  obtain ⟨s, ⟨hsv, hsU⟩, hσs⟩ :=
    ((hv.and_eventually hU).and_eventually (hconv.eventually_forall_mem (Finset.range U))).exists
  refine normStage_sound hsv fun z hz y hy => hO z y ?_
  have hzU : z < U := (hz.trans normHistUse_lt_normUse).trans_le hsU
  exact (hσs z (Finset.mem_range.2 hzU)).symm.trans hy

/-- Preservation of `normStage` along a monotone finite-stage enumeration when nothing below
`normHistUse` enters between stages `s` and `t`. -/
theorem normStage_setAnswers_eq_some_of_forall_notMem_fresh_normHistUse {A : ℕ → Finset ℕ}
    (hA : Monotone A) (h : normStage (fun r => setAnswers (A r)) s c x = some v) (hst : s ≤ t)
    (hfresh : ∀ t', s ≤ t' → t' < t →
      ∀ z < normHistUse (fun r => setAnswers (A r)) s c x, z ∉ fresh A t') :
    normStage (fun r => setAnswers (A r)) t c x = some v :=
  normStage_eq_some_of_eqOn_normHistUse h hst <|
    eqOn_setAnswers_iff.2 fun z hz => agrees_of_no_fresh_below hA hst hfresh z hz

/-- Preservation of `normStage` along a monotone finite-stage enumeration when nothing below the
recorded use enters between stages `s` and `t`. -/
theorem normStage_setAnswers_eq_some_of_forall_notMem_fresh {A : ℕ → Finset ℕ} (hA : Monotone A)
    (h : normStage (fun r => setAnswers (A r)) s c x = some v) (hst : s ≤ t)
    (hfresh : ∀ t', s ≤ t' → t' < t →
      ∀ z < normUse (fun r => setAnswers (A r)) s c x, z ∉ fresh A t') :
    normStage (fun r => setAnswers (A r)) t c x = some v :=
  normStage_setAnswers_eq_some_of_forall_notMem_fresh_normHistUse hA h hst fun t' h1 h2 z hz =>
    hfresh t' h1 h2 z (hz.trans normHistUse_lt_normUse)

/-- Constancy of `normUse` along a monotone finite-stage enumeration when `normStage` converges at
stage `s` and nothing below `normHistUse` enters between stages `s` and `t`. -/
theorem normUse_setAnswers_eq_of_forall_notMem_fresh_normHistUse {A : ℕ → Finset ℕ}
    (hA : Monotone A) (h : normStage (fun r => setAnswers (A r)) s c x = some v) (hst : s ≤ t)
    (hfresh : ∀ t', s ≤ t' → t' < t →
      ∀ z < normHistUse (fun r => setAnswers (A r)) s c x, z ∉ fresh A t') :
    normUse (fun r => setAnswers (A r)) t c x = normUse (fun r => setAnswers (A r)) s c x :=
  normUse_eq_of_eqOn_normHistUse h hst fun _ ht' =>
    eqOn_setAnswers_iff.2 fun z hz =>
      agrees_of_no_fresh_below hA ht'.1 (fun r hr1 hr2 => hfresh r hr1 (hr2.trans_le ht'.2)) z hz

/-- Constancy of `normUse` along a monotone finite-stage enumeration when `normStage` converges at
stage `s` and nothing below the recorded use enters between stages `s` and `t`. -/
theorem normUse_setAnswers_eq_of_forall_notMem_fresh {A : ℕ → Finset ℕ} (hA : Monotone A)
    (h : normStage (fun r => setAnswers (A r)) s c x = some v) (hst : s ≤ t)
    (hfresh : ∀ t', s ≤ t' → t' < t →
      ∀ z < normUse (fun r => setAnswers (A r)) s c x, z ∉ fresh A t') :
    normUse (fun r => setAnswers (A r)) t c x = normUse (fun r => setAnswers (A r)) s c x :=
  normUse_setAnswers_eq_of_forall_notMem_fresh_normHistUse hA h hst fun t' h1 h2 z hz =>
    hfresh t' h1 h2 z (hz.trans normHistUse_lt_normUse)

/-- Eventual convergence of `normStage` along a monotone finite-stage enumeration at inputs where
`normCode c` evaluates to `v` against the limit oracle (equivalently, `c` halts on all `y ≤ x`
and outputs `v` at `x`). -/
theorem eventually_normStage_setAnswers_stageLimit {A : ℕ → Finset ℕ} (hA : Monotone A)
    (hv : v ∈ eval (stageLimit A).oracle (normCode c) x) :
    ∀ᶠ s in atTop, normStage (fun r => setAnswers (A r)) s c x = some v :=
  eventually_normStage_eq_some_of_mem_eval_normCode (converges_setAnswers_stageLimit hA)
    (by simp) hv

/-- Eventual stabilization of `normUse` along a monotone finite-stage enumeration at inputs where
`normCode c` halts against the limit oracle (equivalently, `c` halts on all `y ≤ x`). -/
theorem eventuallyConst_normUse_setAnswers_stageLimit {A : ℕ → Finset ℕ} (hA : Monotone A)
    (hdom : (eval (stageLimit A).oracle (normCode c) x).Dom) :
    EventuallyConst (fun s => normUse (fun r => setAnswers (A r)) s c x) atTop :=
  eventuallyConst_normUse_of_dom_eval_normCode (converges_setAnswers_stageLimit hA) (by simp) hdom

/-- Eventual convergence of `normStage` along a monotone sequence of sets converging to `⋃ s, A s`
at inputs where `normCode c` evaluates to `v` against the limit oracle (equivalently, `c` halts on
all `y ≤ x` and outputs `v` at `x`). -/
theorem eventually_normStage_setAnswers_iUnion {A : ℕ → Set ℕ} (hA : Monotone A)
    (hv : v ∈ eval (⋃ s, A s).oracle (normCode c) x) :
    ∀ᶠ s in atTop, normStage (fun r => setAnswers (A r)) s c x = some v :=
  eventually_normStage_eq_some_of_mem_eval_normCode (converges_setAnswers_iUnion hA) (by simp) hv

/-- Eventual stabilization of `normUse` along a monotone sequence of sets converging to `⋃ s, A s`
at inputs where `normCode c` halts against the limit oracle (equivalently, `c` halts on all
`y ≤ x`). -/
theorem eventuallyConst_normUse_setAnswers_iUnion {A : ℕ → Set ℕ} (hA : Monotone A)
    (hdom : (eval (⋃ s, A s).oracle (normCode c) x).Dom) :
    EventuallyConst (fun s => normUse (fun r => setAnswers (A r)) s c x) atTop :=
  eventuallyConst_normUse_of_dom_eval_normCode (converges_setAnswers_iUnion hA) (by simp) hdom

/-! ### Effectiveness -/

private def normRowMax (σ : ℕ → ℕ → Option ℕ) (t : ℕ) (c : Code) (x : ℕ) : ℕ :=
  ((List.range (x + 1)).map fun y =>
    ((evalStage (σ t) (t / 2) c y).map Halt.use).getD 0).foldr max 0

private theorem normRowMax_def (σ : ℕ → ℕ → Option ℕ) (t : ℕ) (c : Code) (x : ℕ) :
    normRowMax σ t c x =
      ((List.range (x + 1)).map fun y =>
        ((evalStage (σ t) (t / 2) c y).map Halt.use).getD 0).foldr max 0 := (rfl)

private theorem normHistUse_eq_foldr (σ : ℕ → ℕ → Option ℕ) (s : ℕ) (c : Code) (x : ℕ) :
    normHistUse σ s c x =
      ((List.range (s + 1)).map fun t => normRowMax σ t c x).foldr max 0 := by
  rw [normHistUse_def, Finset.sup_product_left, ← Nat.bot_eq_zero,
    List.foldr_sup_map_eq_sup_toFinset, List.toFinset_range]
  exact Finset.sup_congr rfl fun t _ => by
    rw [normRowMax_def, ← Nat.bot_eq_zero, List.foldr_sup_map_eq_sup_toFinset,
      List.toFinset_range]

private theorem primrec_evalStage_half_arg {α : Type*} [Primcodable α] :
    Primrec fun q : (α × ℕ × Code) × ℕ =>
      ((q.1.1, q.1.2.1), (q.1.2.1 / 2, q.1.2.2, q.2)) :=
  (Primrec.pair (Primrec.fst.comp Primrec.fst)
    (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))).pair <|
    (Primrec.nat_div.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
      (Primrec.const 2)).pair <|
      (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)).pair Primrec.snd

private theorem primrec_evalStage_half {α : Type*} [Primcodable α]
    {σ : α → ℕ → ℕ → Option ℕ} (hσ : Primrec₂ fun (p : α × ℕ) z => σ p.1 p.2 z) :
    Primrec₂ fun (p : α × ℕ × Code) y =>
      evalStage (σ p.1 p.2.1) (p.2.1 / 2) p.2.2 y :=
  (primrec_evalStage hσ).comp primrec_evalStage_half_arg

/-- The historical maximum use is primitive recursive uniformly in a primitive recursive family of
stage oracle answers. -/
theorem primrec_normHistUse {α : Type*} [Primcodable α] {σ : α → ℕ → ℕ → Option ℕ}
    (hσ : Primrec₂ fun (p : α × ℕ) z => σ p.1 p.2 z) :
    Primrec fun p : α × ℕ × Code × ℕ => normHistUse (σ p.1) p.2.1 p.2.2.1 p.2.2.2 := by
  have heval : Primrec₂ fun (p : α × ℕ × Code) y =>
      ((evalStage (σ p.1 p.2.1) (p.2.1 / 2) p.2.2 y).map Halt.use).getD 0 :=
    Halt.primrec_option_use_getD.comp (primrec_evalStage_half hσ)
  have hre : Primrec fun r : (α × ℕ × Code × ℕ) × ℕ => (r.1.1, r.2, r.1.2.2.1) :=
    (Primrec.fst.comp Primrec.fst).pair
      (Primrec.snd.pair (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))
  have hrow : Primrec₂ fun (p : α × ℕ × Code × ℕ) (t : ℕ) =>
      normRowMax (σ p.1) t p.2.2.1 p.2.2.2 :=
    (Primrec.list_foldr_max.comp <|
      Primrec.list_map
        (Primrec.list_range.comp (Primrec.succ.comp (Primrec.snd.comp (Primrec.snd.comp
          (Primrec.snd.comp Primrec.fst)))))
        (heval.comp (hre.comp Primrec.fst) Primrec.snd).to₂).of_eq fun _ => by
      simp only [normRowMax_def, Nat.succ_eq_add_one]
  exact (Primrec.list_foldr_max.comp <|
    Primrec.list_map
      (Primrec.list_range.comp (Primrec.succ.comp (Primrec.fst.comp Primrec.snd))) hrow).of_eq
    fun p => (normHistUse_eq_foldr _ _ _ _).symm

/-- The recorded use is primitive recursive uniformly in a primitive recursive family of stage
oracle answers. -/
theorem primrec_normUse {α : Type*} [Primcodable α] {σ : α → ℕ → ℕ → Option ℕ}
    (hσ : Primrec₂ fun (p : α × ℕ) z => σ p.1 p.2 z) :
    Primrec fun p : α × ℕ × Code × ℕ => normUse (σ p.1) p.2.1 p.2.2.1 p.2.2.2 :=
  (Primrec.nat_add.comp
    (Primrec.succ.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
    (primrec_normHistUse hσ)).of_eq fun _ => (normUse_def _ _ _ _).symm

/-- The normalized stage computation is primitive recursive uniformly in a primitive recursive
family of stage oracle answers. -/
theorem primrec_normStage {α : Type*} [Primcodable α] {σ : α → ℕ → ℕ → Option ℕ}
    (hσ : Primrec₂ fun (p : α × ℕ) z => σ p.1 p.2 z) :
    Primrec fun p : α × ℕ × Code × ℕ => normStage (σ p.1) p.2.1 p.2.2.1 p.2.2.2 := by
  have hre : Primrec fun p : α × ℕ × Code × ℕ => (p.1, p.2.1, p.2.2.1) :=
    Primrec.fst.pair ((Primrec.fst.comp Primrec.snd).pair
      (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
  have heval : Primrec₂ fun (p : α × ℕ × Code × ℕ) y =>
      evalStage (σ p.1 p.2.1) (p.2.1 / 2) p.2.2.1 y :=
    ((primrec_evalStage_half hσ).comp (hre.comp Primrec.fst) Primrec.snd).to₂
  have hlt : PrimrecPred fun p : α × ℕ × Code × ℕ => p.2.2.2 < p.2.1 / 2 :=
    Primrec.nat_lt.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.nat_div.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 2))
  have hR : PrimrecRel fun (y : ℕ) (p : α × ℕ × Code × ℕ) =>
      ((evalStage (σ p.1 p.2.1) (p.2.1 / 2) p.2.2.1 y).isSome : Prop) :=
    Primrec.eq.comp (Primrec.option_isSome.comp (heval.comp Primrec.snd Primrec.fst))
      (Primrec.const true)
  have hall : PrimrecPred fun p : α × ℕ × Code × ℕ =>
      ∀ y ≤ p.2.2.2, (evalStage (σ p.1 p.2.1) (p.2.1 / 2) p.2.2.1 y).isSome :=
    (hR.forall_mem_list.comp
      (Primrec.list_range.comp (Primrec.succ.comp (Primrec.snd.comp (Primrec.snd.comp
        Primrec.snd)))) Primrec.id).of_eq fun _ => by simp
  exact (Primrec.ite (hlt.and hall)
    (Primrec.option_map (heval.comp Primrec.id (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
      (Halt.primrec_output.comp Primrec.snd).to₂)
    (Primrec.const none)).of_eq fun _ => (normStage_def _ _ _ _).symm

private theorem computableIn_evalStage_half {α : Type*} [Primcodable α] {G : Set (ℕ →. ℕ)}
    {σ : α → ℕ → ℕ → Option ℕ} (hσ : ComputableIn₂ G fun (p : α × ℕ) z => σ p.1 p.2 z) :
    ComputableIn₂ G fun (p : α × ℕ × Code) y =>
      evalStage (σ p.1 p.2.1) (p.2.1 / 2) p.2.2 y :=
  (computableIn_evalStage hσ).comp primrec_evalStage_half_arg.computableIn

private theorem computableIn_normRowMax {α : Type*} [Primcodable α] {G : Set (ℕ →. ℕ)}
    {σ : α → ℕ → ℕ → Option ℕ} (hσ : ComputableIn₂ G fun (p : α × ℕ) z => σ p.1 p.2 z) :
    ComputableIn₂ G fun (q : α × Code × ℕ) t =>
      normRowMax (σ q.1) t q.2.1 q.2.2 := by
  have huses : ComputableIn₂ G fun (p : α × ℕ × Code) y =>
      ((evalStage (σ p.1 p.2.1) (p.2.1 / 2) p.2.2 y).map Halt.use).getD 0 :=
    Halt.primrec_option_use_getD.computableIn.comp (computableIn_evalStage_half hσ)
  have hre : Primrec fun r : (α × Code × ℕ) × ℕ => ((r.1.1, r.2, r.1.2.1), r.1.2.2 + 1) :=
    ((Primrec.fst.comp Primrec.fst).pair
      (Primrec.snd.pair (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))).pair
      (Primrec.succ.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
  exact RecursiveIn.of_eq (Primrec.list_foldr_max.computableIn.comp
    (huses.list_range_map.comp hre.computableIn)) fun _ =>
      congrArg Part.some (normRowMax_def _ _ _ _).symm

/-- The historical maximum use is computable relative to `G` uniformly in a `G`-computable family
of stage oracle answers. -/
theorem computableIn_normHistUse {α : Type*} [Primcodable α] {G : Set (ℕ →. ℕ)}
    {σ : α → ℕ → ℕ → Option ℕ} (hσ : ComputableIn₂ G fun (p : α × ℕ) z => σ p.1 p.2 z) :
    ComputableIn G fun p : α × ℕ × Code × ℕ => normHistUse (σ p.1) p.2.1 p.2.2.1 p.2.2.2 := by
  have hre : Primrec fun p : α × ℕ × Code × ℕ => ((p.1, p.2.2.1, p.2.2.2), p.2.1 + 1) :=
    (Primrec.fst.pair (Primrec.snd.comp Primrec.snd)).pair
      (Primrec.succ.comp (Primrec.fst.comp Primrec.snd))
  exact RecursiveIn.of_eq (Primrec.list_foldr_max.computableIn.comp
    ((computableIn_normRowMax hσ).list_range_map.comp hre.computableIn))
    fun p => congrArg Part.some (normHistUse_eq_foldr _ _ _ _).symm

/-- The recorded use is computable relative to `G` uniformly in a `G`-computable family of stage
oracle answers. -/
theorem computableIn_normUse {α : Type*} [Primcodable α] {G : Set (ℕ →. ℕ)}
    {σ : α → ℕ → ℕ → Option ℕ} (hσ : ComputableIn₂ G fun (p : α × ℕ) z => σ p.1 p.2 z) :
    ComputableIn G fun p : α × ℕ × Code × ℕ => normUse (σ p.1) p.2.1 p.2.2.1 p.2.2.2 :=
  RecursiveIn.of_eq
    (Primrec.nat_add.computableIn.comp <|
      (Primrec.succ.computableIn.comp
        (ComputableIn.snd.comp (ComputableIn.snd.comp ComputableIn.snd))).pair
      (computableIn_normHistUse hσ))
    fun _ => congrArg Part.some (normUse_def _ _ _ _).symm

/-- The normalized stage computation is computable relative to `G` uniformly in a `G`-computable
family of stage oracle answers. -/
theorem computableIn_normStage {α : Type*} [Primcodable α] {G : Set (ℕ →. ℕ)}
    {σ : α → ℕ → ℕ → Option ℕ} (hσ : ComputableIn₂ G fun (p : α × ℕ) z => σ p.1 p.2 z) :
    ComputableIn G fun p : α × ℕ × Code × ℕ => normStage (σ p.1) p.2.1 p.2.2.1 p.2.2.2 := by
  have hpref : ComputableIn G fun p : (α × ℕ) × ℕ × Code × ℕ =>
      normStage (fun _ => σ p.1.1 p.1.2) p.2.1 p.2.2.1 p.2.2.2 :=
    hσ.computableIn_of_primrec_range_map_option
      (F := fun τ s (q : Code × ℕ) => normStage (fun _ => τ) s q.1 q.2)
      (primrec_normStage (σ := fun (l : List (Option ℕ)) _ z => l[z]?.bind id)
        (Primrec.list_getElem?_bind_id.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂)
      fun a k q => normStage_eq_of_eqOn fun z hz => by
        rw [List.getElem?_map, List.getElem?_range (hz.trans_le (Nat.div_le_self k 2))]
        simp
  have hre : Primrec fun p : α × ℕ × Code × ℕ => ((p.1, p.2.1), p.2.1, p.2.2.1, p.2.2.2) :=
    (Primrec.fst.pair (Primrec.fst.comp Primrec.snd)).pair Primrec.snd
  exact RecursiveIn.of_eq (hpref.comp hre.computableIn) fun _ =>
    congrArg Part.some (normStage_eq_of_eqOn fun _ _ => rfl)

/-! ### Checks -/

/-- Witness program for `exists_code_not_persistent_unhalvedUse`: it queries `0`, and on answer
`1` queries `Nat.pair y y` (toggled to `{0}` at stage `s + 1` alone in the proof). -/
private def unhalvedCheckCode : Code :=
  comp (prec zero (comp zero (comp oracle (pair left left))))
    (pair (pair left right) (comp oracle zero))

private theorem evaln_unhalvedArg (σ : ℕ → Option ℕ) {k y b : ℕ}
    (hy : y < k) (h0 : σ 0 = some b) :
    evaln σ k (pair (pair left right) (comp oracle zero)) y = some ⟨Nat.pair y b, 1⟩ := by
  cases k with
  | zero => omega
  | succ k =>
    have hyk : y ≤ k := Nat.lt_succ_iff.1 hy
    have hlr := evaln_pair_left_right (σ := σ) hy
    have ho0 : evaln σ (k + 1) (comp oracle zero) y = some ⟨b, 1⟩ := by
      rw [evaln_comp_zero hy]
      exact evaln_succ_oracle_eq_some.2 ⟨Nat.zero_le k, b, h0, rfl⟩
    exact evaln_succ_pair_eq_some.2 ⟨hyk, _, _, hlr, ho0, rfl⟩

private theorem evaln_unhalvedCheckCode_empty {k y : ℕ} (hpair : Nat.pair y 0 < k) :
    evaln (setAnswers ∅) k unhalvedCheckCode y = some ⟨0, 1⟩ := by
  have hk : y < k := (Nat.left_le_pair y 0).trans_lt hpair
  cases k with
  | zero => omega
  | succ k =>
    exact evaln_succ_comp_eq_some.2 ⟨Nat.lt_succ_iff.1 hk, _, _,
      evaln_unhalvedArg (b := 0) (setAnswers ∅) hk (by simp),
      (evaln_prec_zero hpair).trans (evaln_succ_zero_eq_some.2 ⟨Nat.lt_succ_iff.1 hk, rfl⟩), rfl⟩

private theorem evaln_unhalvedCheckCode_singleton {x : ℕ} (hx : 3 ≤ x) :
    let s := Nat.pair x x
    evaln (setAnswers ({0} : Set ℕ)) (s + 1) unhalvedCheckCode x = some ⟨0, s + 1⟩ := by
  intro s
  have hxs : x ≤ s := Nat.right_le_pair x x
  have hs1 : Nat.pair x 1 ≤ s := (Nat.pair_lt_pair_right x (by omega)).le
  have hs0 : Nat.pair x 0 < s := Nat.pair_lt_pair_right x (by omega)
  have hpair00 : Nat.pair 0 0 = 0 := rfl
  have hbase : evaln (setAnswers ({0} : Set ℕ)) s
      (prec zero (comp zero (comp oracle (pair left left)))) (Nat.pair x 0) = some ⟨0, 0⟩ := by
    rw [evaln_prec_zero hs0]
    obtain ⟨s', hs'⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    rw [hs']
    have hxl : x ≤ Nat.pair x 0 := Nat.left_le_pair x 0
    exact evaln_succ_zero_eq_some.2 ⟨by omega, rfl⟩
  have hpxx : evaln (setAnswers {0}) (s + 1) (pair left left) (Nat.pair x (Nat.pair 0 0)) =
      some ⟨s, 0⟩ :=
    evaln_succ_pair_eq_some.2 ⟨by rw [hpair00]; exact hs0.le, _, _,
      evaln_succ_left_eq_some.2 ⟨by rw [hpair00]; exact hs0.le, rfl⟩,
      evaln_succ_left_eq_some.2 ⟨by rw [hpair00]; exact hs0.le, rfl⟩,
      by simp [s, Nat.unpair_pair]⟩
  have horacle : evaln (setAnswers {0}) (s + 1) (comp oracle (pair left left))
      (Nat.pair x (Nat.pair 0 0)) = some ⟨0, s + 1⟩ :=
    evaln_succ_comp_eq_some.2 ⟨by rw [hpair00]; exact hs0.le, _, _, hpxx,
      evaln_succ_oracle_eq_some.2 ⟨le_rfl, 0, by simp [show s ≠ 0 by omega], rfl⟩, by simp⟩
  have hstep : evaln (setAnswers {0}) (s + 1) (comp zero (comp oracle (pair left left)))
      (Nat.pair x (Nat.pair 0 0)) = some ⟨0, s + 1⟩ :=
    evaln_succ_comp_eq_some.2 ⟨by rw [hpair00]; exact hs0.le, _, _, horacle,
      evaln_succ_zero_eq_some.2 ⟨Nat.zero_le s, rfl⟩, by simp⟩
  have hprec : evaln (setAnswers {0}) (s + 1)
      (prec zero (comp zero (comp oracle (pair left left)))) (Nat.pair x 1) = some ⟨0, s + 1⟩ :=
    evaln_succ_prec_succ_eq_some.2 ⟨hs1, _, _, hbase, hstep, by simp⟩
  exact evaln_succ_comp_eq_some.2 ⟨hxs, _, _,
    evaln_unhalvedArg (setAnswers {0}) (by omega) (by simp), hprec, by simp⟩

/-- **Failure of the unhalved variant's stage bound.** For the historical recorded use taken over
raw stage computations without halving, there are a program `c`, an oracle sequence `A`, and
numbers `x` and `s` such that all raw runs `evalStage (setAnswers (A s)) s c y` for `y ≤ x`
converge at stage `s` with recorded use at most `s`, yet although `A (s + 2) = A s`, the recorded
use at stage `s + 2` exceeds `s + 2`. In the witness `unhalvedCheckCode`, the oracle is toggled to
`{0}` at stage `s + 1` alone. -/
theorem exists_code_not_persistent_unhalvedUse :
    ∃ (c : Code) (A : ℕ → Set ℕ) (x s : ℕ),
      let unhalvedUse := fun t =>
        x + 1 + ((Finset.range (t + 1)) ×ˢ (Finset.range (x + 1))).sup fun p =>
          ((evalStage (setAnswers (A p.1)) p.1 c p.2).map Halt.use).getD 0
      (∀ y ≤ x, (evalStage (setAnswers (A s)) s c y).isSome) ∧
        unhalvedUse s ≤ s ∧ A (s + 2) = A s ∧ s + 2 < unhalvedUse (s + 2) := by
  let c := unhalvedCheckCode; let x := Encodable.encode c + 3; let s := Nat.pair x x
  let A : ℕ → Set ℕ := fun t => if t = s + 1 then {0} else ∅
  have hx3 : 3 ≤ x := by omega
  have hxs : x + 2 ≤ s := (by omega : x + 2 ≤ x + x).trans (Nat.add_le_pair x x)
  have hpair_lt : ∀ y ≤ x, Nat.pair y 0 < s := fun y hy => by
    rcases hy.eq_or_lt with rfl | hlt
    · exact Nat.pair_lt_pair_right x (by omega)
    · exact (Nat.pair_lt_pair_left 0 hlt).trans (Nat.pair_lt_pair_right x (by omega))
  have hAs : A s = ∅ := by simp [A]
  have hAs1 : A (s + 1) = {0} := by simp [A]
  have hconv : ∀ y ≤ x, evalStage (setAnswers (A s)) s c y = some ⟨0, 1⟩ := fun y hy =>
    evalStage_eq_some_iff.2 ⟨by omega,
      hAs ▸ evaln_unhalvedCheckCode_empty (hpair_lt y hy), by dsimp only; omega⟩
  have hsup_le : (((Finset.range (s + 1)) ×ˢ (Finset.range (x + 1))).sup fun p =>
      ((evalStage (setAnswers (A p.1)) p.1 c p.2).map Halt.use).getD 0) ≤ 1 :=
    Finset.sup_le fun p hp => by
      have hps : p.1 ≤ s := Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_product.1 hp).1)
      have hpy : p.2 ≤ x := Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_product.1 hp).2)
      have hAp : A p.1 = ∅ := by simp [A, show p.1 ≠ s + 1 by omega]
      cases hrun : evalStage (setAnswers (A p.1)) p.1 c p.2 with
      | none => simp
      | some d =>
        have hdeq : d = ⟨0, 1⟩ := evalStage_unique (hAp ▸ hrun) (hAs ▸ hconv p.2 hpy)
        simp [hdeq]
  have hrun_s1 : evalStage (setAnswers (A (s + 1))) (s + 1) c x = some ⟨0, s + 1⟩ :=
    evalStage_eq_some_iff.2 ⟨by omega, hAs1 ▸ evaln_unhalvedCheckCode_singleton hx3,
      by dsimp only; omega⟩
  have hge : s + 1 ≤ ((Finset.range (s + 2 + 1)) ×ˢ (Finset.range (x + 1))).sup fun p =>
      ((evalStage (setAnswers (A p.1)) p.1 c p.2).map Halt.use).getD 0 := by
    have hmem : (s + 1, x) ∈ Finset.range (s + 2 + 1) ×ˢ Finset.range (x + 1) :=
      Finset.mem_product.2 ⟨Finset.mem_range.2 (by omega), Finset.mem_range.2 (by omega)⟩
    simpa [hrun_s1] using Finset.le_sup (b := (s + 1, x))
      (f := fun p : ℕ × ℕ => ((evalStage (setAnswers (A p.1)) p.1 c p.2).map Halt.use).getD 0) hmem
  exact ⟨c, A, x, s, fun y hy => by simp [hconv y hy],
    by dsimp only; omega, by simp [A], by dsimp only; omega⟩

/-- Witness program for `exists_code_normHistUse_eq_and_normUse_lt`: it queries address `1` on
input `0` (use `2`) and returns `0` without queries on positive inputs (use `0`). -/
private def monoCheckCode : Code :=
  comp (prec zero (comp oracle (comp succ zero)))
    (pair zero (boolNot (pair left right)))

private theorem exists_evaln_monoCheckCode :
    ∃ K, ∀ k, K ≤ k →
      evaln (setAnswers ∅) k monoCheckCode 0 = some ⟨0, 2⟩ ∧
        evaln (setAnswers ∅) k monoCheckCode 1 = some ⟨0, 0⟩ := by
  let O : ℕ →. ℕ := fun _ => Part.none
  have hnot0 : eval O (boolNot (pair left right)) 0 = Part.some 1 :=
    eval_boolNot O _ 0 false (by rw [eval_pair_left_right]; exact Part.mem_some 0)
  have hnot1 : eval O (boolNot (pair left right)) 1 = Part.some 0 :=
    eval_boolNot O _ 1 true (by rw [eval_pair_left_right]; exact Part.mem_some 1)
  have harg0 : Nat.pair 0 1 ∈ eval O (pair zero (boolNot (pair left right))) 0 := by
    rw [eval_pair_of_left_eq_some (eval_zero 0), hnot0, Part.map_some]
    exact Part.mem_some _
  have harg1 : Nat.pair 0 0 ∈ eval O (pair zero (boolNot (pair left right))) 1 := by
    rw [eval_pair_of_left_eq_some (eval_zero 1), hnot1, Part.map_some]
    exact Part.mem_some _
  obtain ⟨k₀, hk₀⟩ := exists_forall_evaln_eq_some_of_mem_eval_none harg0
  obtain ⟨k₁, hk₁⟩ := exists_forall_evaln_eq_some_of_mem_eval_none harg1
  refine ⟨max (max k₀ k₁) 5, fun k hk => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 5 := ⟨k - 5, by omega⟩
  have h00 : Nat.pair 0 0 = 0 := rfl
  have h01 : Nat.pair 0 1 = 1 := rfl
  have hr0 := evaln_mono (k₁ := k₀) (k₂ := m + 5) (by omega) (hk₀ (setAnswers ∅))
  have hr1 := evaln_mono (k₁ := k₁) (k₂ := m + 5) (by omega) (hk₁ (setAnswers ∅))
  have hstep : evaln (setAnswers ∅) (m + 5) (comp oracle (comp succ zero))
      (Nat.pair 0 (Nat.pair 0 0)) = some ⟨0, 2⟩ :=
    evaln_succ_comp_eq_some.2 ⟨by simp only [h00]; omega, _, _,
      (evaln_comp_zero (by simp only [h00]; omega)).trans
        (evaln_succ_succ_eq_some.2 ⟨Nat.zero_le _, rfl⟩),
      evaln_succ_oracle_eq_some.2 ⟨by dsimp only; omega, 0, by simp, rfl⟩, rfl⟩
  have hbase : evaln (setAnswers ∅) (m + 4) (prec zero (comp oracle (comp succ zero)))
      (Nat.pair 0 0) = some ⟨0, 0⟩ :=
    (evaln_prec_zero (by simp only [h00]; omega)).trans
      (evaln_succ_zero_eq_some.2 ⟨Nat.zero_le _, rfl⟩)
  have hprec0 : evaln (setAnswers ∅) (m + 5) (prec zero (comp oracle (comp succ zero)))
      (Nat.pair 0 1) = some ⟨0, 2⟩ :=
    evaln_succ_prec_succ_eq_some.2 ⟨by simp only [h01]; omega, _, _, hbase, hstep, rfl⟩
  have hprec1 : evaln (setAnswers ∅) (m + 5) (prec zero (comp oracle (comp succ zero)))
      (Nat.pair 0 0) = some ⟨0, 0⟩ :=
    (evaln_prec_zero (by simp only [h00]; omega)).trans
      (evaln_succ_zero_eq_some.2 ⟨Nat.zero_le _, rfl⟩)
  exact ⟨evaln_succ_comp_eq_some.2 ⟨by omega, _, _, hr0, hprec0, rfl⟩,
    evaln_succ_comp_eq_some.2 ⟨by omega, _, _, hr1, hprec1, rfl⟩⟩

/-- **Non-strict monotonicity of `normHistUse` alone.** There are a program and a stage `s` such
that, against the empty-set oracle at every stage, the simulations with fuel `s / 2` at inputs `0`
and `1` both output `0`, with uses `2` and `0`. The historical maximum uses at stage `s` are then
both `2`, while the recorded uses are `3` and `4`. -/
theorem exists_code_normHistUse_eq_and_normUse_lt :
    ∃ (c : Code) (s : ℕ),
      let σ : ℕ → ℕ → Option ℕ := fun _ => setAnswers ∅
      evalStage (σ s) (s / 2) c 0 = some ⟨0, 2⟩ ∧
        evalStage (σ s) (s / 2) c 1 = some ⟨0, 0⟩ ∧
        normHistUse σ s c 0 = 2 ∧ normHistUse σ s c 1 = 2 ∧
        normUse σ s c 0 = 3 ∧ normUse σ s c 1 = 4 := by
  obtain ⟨K, hK⟩ := exists_evaln_monoCheckCode
  let c := monoCheckCode
  let k := max K (Encodable.encode c + 1)
  let s := 2 * k
  let σ : ℕ → ℕ → Option ℕ := fun _ => setAnswers ∅
  have hdiv : s / 2 = k := by omega
  obtain ⟨hr0, hr1⟩ := hK k (le_max_left _ _)
  have h0 : evalStage (σ s) (s / 2) c 0 = some ⟨0, 2⟩ :=
    evalStage_eq_some_iff.2 ⟨by omega, hdiv ▸ hr0, by dsimp only; omega⟩
  have h1 : evalStage (σ s) (s / 2) c 1 = some ⟨0, 0⟩ :=
    evalStage_eq_some_iff.2 ⟨by omega, hdiv ▸ hr1, by dsimp only; omega⟩
  have hhist_le : ∀ x, x ≤ 1 → normHistUse σ s c x ≤ 2 := fun x hx =>
    normHistUse_le_iff.2 fun _ _ y hy _ hrun => by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (hy.trans hx) with rfl | rfl
      · simp [evalStage_unique hrun h0]
      · simp [evalStage_unique hrun h1]
  have hhist0 : normHistUse σ s c 0 = 2 :=
    le_antisymm (hhist_le 0 (by omega)) (use_le_normHistUse le_rfl le_rfl h0)
  have hhist1 : normHistUse σ s c 1 = 2 :=
    le_antisymm (hhist_le 1 le_rfl) (use_le_normHistUse le_rfl (by omega) h0)
  refine ⟨c, s, h0, h1, hhist0, hhist1, ?_, ?_⟩
  · rw [normUse_def, hhist0]
  · rw [normUse_def, hhist1]

end TauCeti.Oracle.Single.Code
