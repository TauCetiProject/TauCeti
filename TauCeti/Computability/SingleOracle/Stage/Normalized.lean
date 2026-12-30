/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.SingleOracle.Stage
public import TauCeti.Computability.SingleOracle.Stage.Relative
public import TauCeti.Computability.SingleOracle.Limit
public import Mathlib.Order.Filter.EventuallyConst
import TauCeti.Data.PFun.Basic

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
normalized computation persists while the answers agree with its stage below the recorded use, and
if the answers agree throughout the intervening stages then the recorded use itself remains
unchanged and bounded by the stage at which the computation first appeared.

The index transformation `normCode c` computes `c` at `x` precisely when `c` converges at every
`y ≤ x`, and therefore agrees with `c` on every total computation. Under pointwise convergence of
the stage answers (in particular for monotone enumerations of c.e. sets), normalized stage
computations eventually converge to `normCode c` and their recorded uses eventually stabilize.

Finally, the file includes two separating checks for concrete oracle programs: halving the stage
bound is necessary for persistence of the historical recorded use, and adding `x + 1` is necessary
for strict monotonicity in the argument.

## Main definitions

* `TauCeti.Oracle.Single.Code.normHistUse`: historical maximum of restricted uses over `t ≤ s` and
  `y ≤ x`.
* `TauCeti.Oracle.Single.Code.normUse`: recorded use `x + 1 + normHistUse σ s c x`.
* `TauCeti.Oracle.Single.Code.normStage`: normalized stage computation with fuel `s / 2`.
* `TauCeti.Oracle.Single.Code.normCode`: primitive recursive index transformation matching the
  limit behavior of `normStage`.

## Main results

* `TauCeti.Oracle.Single.Code.normUse_le`, `TauCeti.Oracle.Single.Code.normUse_strictMono`,
  `TauCeti.Oracle.Single.Code.normUse_mono_stage`: stage bound and monotonicity of recorded uses.
* `TauCeti.Oracle.Single.Code.normStage_eq_some_of_eqOn`,
  `TauCeti.Oracle.Single.Code.normUse_eq_of_eqOn`: persistence of normalized computations and
  recorded uses under agreement below the recorded use.
* `TauCeti.Oracle.Single.Code.mem_eval_normCode_iff`,
  `TauCeti.Oracle.Single.Code.eval_normCode_eq_of_total`: semantics of `normCode`.
* `TauCeti.Oracle.Single.Code.eventually_normStage_of_converges`,
  `TauCeti.Oracle.Single.Code.eventuallyConst_normUse_of_converges`: eventual convergence and
  stabilization under converging oracle answers, with specializations to monotone enumerations.
* `TauCeti.Oracle.Single.Code.primrec_normStage`,
  `TauCeti.Oracle.Single.Code.computableIn_normStage` (and their `normHistUse`/`normUse`
  counterparts): effectiveness.
* `TauCeti.Oracle.Single.Code.exists_code_not_persistent_unhalvedUse`,
  `TauCeti.Oracle.Single.Code.exists_code_normHistUse_eq_and_normUse_lt`: necessity of halving and
  of the `x + 1` summand.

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

/-- Characterization of convergence for `normStage`. -/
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

/-- Stage `0` has no convergent normalized computations. -/
@[simp]
theorem normStage_zero (σ : ℕ → ℕ → Option ℕ) (c : Code) (x : ℕ) :
    normStage σ 0 c x = none := by
  simp [normStage]

/-- Stage `1` has no convergent normalized computations. -/
@[simp]
theorem normStage_one (σ : ℕ → ℕ → Option ℕ) (c : Code) (x : ℕ) :
    normStage σ 1 c x = none := by
  simp [normStage]

/-- Normalized stage computation fails whenever `s / 2 ≤ x`. -/
theorem normStage_eq_none_of_le (hx : s / 2 ≤ x) : normStage σ s c x = none := by
  simp [normStage, not_lt.mpr hx]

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
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 h
  obtain ⟨hx, hall, -⟩ := normStage_eq_some_iff.1 hv
  obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 (hall y hy)
  exact Option.isSome_iff_exists.2 ⟨d.output, normStage_eq_some_iff.2
    ⟨by omega, fun z hz => hall z (hz.trans hy), by simp [hd]⟩⟩

/-- Normalized stage computation depends only on the stage-`s` answers below `s / 2`. -/
theorem normStage_eq_of_eqOn (hστ : Set.EqOn (σ s) (τ s) (Set.Iio (s / 2))) :
    normStage σ s c x = normStage τ s c x := by
  have heq : ∀ y, evalStage (σ s) (s / 2) c y = evalStage (τ s) (s / 2) c y :=
    fun y => evalStage_eq_of_eqOn hστ
  simp only [normStage, heq]

/-- The contribution of a restricted simulation at stage `t` is at most `t / 2`. -/
private theorem contrib_le (σ : ℕ → ℕ → Option ℕ) (t : ℕ) (c : Code) (y : ℕ) :
    ((evalStage (σ t) (t / 2) c y).map Halt.use).getD 0 ≤ t / 2 := by
  cases h : evalStage (σ t) (t / 2) c y with
  | none => simp
  | some d => simpa using evalStage_use_le h

/-- The historical maximum use at `(s, x)` is at most `s / 2`. -/
theorem normHistUse_le : normHistUse σ s c x ≤ s / 2 :=
  Finset.sup_le fun p hp => (contrib_le σ p.1 c p.2).trans <|
    Nat.div_le_div_right <| Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_product.1 hp).1)

/-- The use of any convergent restricted simulation with `t ≤ s` and `y ≤ x` is bounded by
`normHistUse σ s c x`. -/
theorem use_le_normHistUse (ht : t ≤ s) (hy : y ≤ x)
    (hd : evalStage (σ t) (t / 2) c y = some d) :
    d.use ≤ normHistUse σ s c x := by
  have hmem : (t, y) ∈ Finset.range (s + 1) ×ˢ Finset.range (x + 1) :=
    Finset.mem_product.2 ⟨Finset.mem_range.2 (by omega), Finset.mem_range.2 (by omega)⟩
  rw [normHistUse_def]
  simpa [hd] using Finset.le_sup (b := (t, y))
    (f := fun p : ℕ × ℕ => ((evalStage (σ p.1) (p.1 / 2) c p.2).map Halt.use).getD 0) hmem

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

/-- While the stage answers agree with those of stage `s` below `normUse σ s c x`, the restricted
simulations at all `y ≤ x` of a convergent normalized computation remain unchanged. -/
theorem evalStage_half_eq_of_normStage_eq_some_of_eqOn (h : normStage σ s c x = some v)
    (hst : s ≤ t) (hagree : Set.EqOn (σ s) (σ t) (Set.Iio (normUse σ s c x))) (hy : y ≤ x) :
    evalStage (σ t) (t / 2) c y = evalStage (σ s) (s / 2) c y := by
  obtain ⟨-, hall, -⟩ := normStage_eq_some_iff.1 h
  obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 (hall y hy)
  rw [hd]
  exact evalStage_eq_some_of_eqOn hd
    (hagree.mono fun _ hz => hz.trans (use_lt_normUse le_rfl hy hd)) (Nat.div_le_div_right hst)

/-- **Persistence.** A convergent normalized computation persists with the same value at every
later stage whose answers agree with stage `s` below its recorded use. -/
theorem normStage_eq_some_of_eqOn (h : normStage σ s c x = some v) (hst : s ≤ t)
    (hagree : Set.EqOn (σ s) (σ t) (Set.Iio (normUse σ s c x))) :
    normStage σ t c x = some v := by
  obtain ⟨hx, hall, hv⟩ := normStage_eq_some_iff.1 h
  have hdiv : s / 2 ≤ t / 2 := Nat.div_le_div_right hst
  refine normStage_eq_some_iff.2 ⟨by omega, fun y hy => ?_, ?_⟩
  · rw [evalStage_half_eq_of_normStage_eq_some_of_eqOn h hst hagree hy]
    exact hall y hy
  · rw [evalStage_half_eq_of_normStage_eq_some_of_eqOn h hst hagree le_rfl]
    exact hv

/-- If the stage answers agree with those of stage `s` below `normUse σ s c x` at every stage
from `s` to `t`, then the recorded use does not grow between `s` and `t`. -/
theorem normUse_eq_of_eqOn (h : normStage σ s c x = some v) (hst : s ≤ t)
    (hagree : ∀ t' ∈ Set.Icc s t, Set.EqOn (σ s) (σ t') (Set.Iio (normUse σ s c x))) :
    normUse σ t c x = normUse σ s c x := by
  induction t, hst using Nat.le_induction with
  | base => rfl
  | succ t hst ih =>
    rw [← ih fun t' ht' => hagree t' ⟨ht'.1, ht'.2.trans t.le_succ⟩]
    refine le_antisymm ?_ (normUse_mono_stage t.le_succ)
    rw [normUse_def, normUse_def, add_le_add_iff_left, normHistUse_def]
    refine Finset.sup_le fun p hp => ?_
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.1 hp
    rw [Finset.mem_range] at hp1 hp2
    have hpy : p.2 ≤ x := Nat.lt_succ_iff.1 hp2
    rcases Nat.lt_succ_iff_lt_or_eq.1 hp1 with hlt | heq
    · cases hrun : evalStage (σ p.1) (p.1 / 2) c p.2 with
      | none => simp
      | some d => simpa using use_le_normHistUse (Nat.lt_succ_iff.1 hlt) hpy hrun
    · rw [heq, evalStage_half_eq_of_normStage_eq_some_of_eqOn h (hst.trans t.le_succ)
        (hagree (t + 1) ⟨hst.trans t.le_succ, le_rfl⟩) hpy]
      cases hrun : evalStage (σ s) (s / 2) c p.2 with
      | none => simp
      | some d => simpa using use_le_normHistUse hst hpy hrun

/-- While the answers agree with those of stage `s` below `normUse σ s c x`, the recorded use
stays bounded by the stage `s`. -/
theorem normUse_le_of_eqOn (h : normStage σ s c x = some v) (hst : s ≤ t)
    (hagree : ∀ t' ∈ Set.Icc s t, Set.EqOn (σ s) (σ t') (Set.Iio (normUse σ s c x))) :
    normUse σ t c x ≤ s :=
  (normUse_eq_of_eqOn h hst hagree).le.trans (normUse_le_of_normStage_eq_some h)

/-! ### Index transformation `normCode` -/

/-- The index transformation `c ↦ normCode c`: it evaluates `c` on every `y ≤ x` in order and
returns the value at `x`, so it converges at `x` precisely when `c` converges on all `y ≤ x`. -/
def normCode (c : Code) : Code :=
  comp (prec c (comp c (comp succ (comp left right)))) (pair zero (pair left right))

/-- Unfolding `TauCeti.Oracle.Single.Code.normCode`. -/
theorem normCode_def (c : Code) :
    normCode c =
      comp (prec c (comp c (comp succ (comp left right)))) (pair zero (pair left right)) := (rfl)

/-- The index transformation `normCode` is primitive recursive. -/
theorem primrec_normCode : Primrec normCode :=
  primrec₂_comp.comp
    (primrec₂_prec.comp Primrec.id
      (primrec₂_comp.comp Primrec.id (Primrec.const _)))
    (Primrec.const _)

/-- The index transformation `normCode` is injective. -/
theorem normCode_injective : Function.Injective normCode := by
  intro c₁ c₂ h
  simp only [normCode, Code.comp.injEq, Code.prec.injEq] at h
  exact h.1.1

/-- `normCode c` evaluates to `v` at `x` precisely when `c` halts on all `y ≤ x` and outputs `v`
at `x`. -/
theorem mem_eval_normCode_iff {O : ℕ →. ℕ} {c : Code} {x v : ℕ} :
    v ∈ eval O (normCode c) x ↔ (∀ y ≤ x, (eval O c y).Dom) ∧ v ∈ eval O c x := by
  suffices hprec : ∀ n, v ∈ eval O (prec c (comp c (comp succ (comp left right)))) (Nat.pair 0 n) ↔
      (∀ y ≤ n, (eval O c y).Dom) ∧ v ∈ eval O c n by
    simpa [normCode, eval_comp, eval_pair_of_left_eq_some (eval_zero x), eval_pair_left_right,
      PFun.some_bind] using hprec x
  intro n
  induction n generalizing v with
  | zero =>
    simp only [eval_prec_zero, Nat.le_zero, forall_eq]
    exact ⟨fun hv => ⟨Part.dom_iff_mem.2 ⟨v, hv⟩, hv⟩, And.right⟩
  | succ n ih =>
    rw [eval_prec_succ]
    simp only [Bind.bind, Part.mem_bind_iff]
    constructor
    · rintro ⟨w, hw, hv⟩
      have hdom := (ih.1 hw).1
      have hval : v ∈ eval O c (n + 1) := by
        simpa [eval_comp, eval_left, eval_right, eval_succ, PFun.some_bind] using hv
      refine ⟨fun y hy => ?_, hval⟩
      rcases Nat.le_succ_iff_eq_or_le.1 hy with rfl | hyn
      · exact Part.dom_iff_mem.2 ⟨v, hval⟩
      · exact hdom y hyn
    · rintro ⟨hdom, hv⟩
      obtain ⟨w, hw⟩ := Part.dom_iff_mem.1 (hdom n n.le_succ)
      refine ⟨w, ih.2 ⟨fun y hy => hdom y (hy.trans n.le_succ), hw⟩, ?_⟩
      simpa [eval_comp, eval_left, eval_right, eval_succ, PFun.some_bind] using hv

/-- The domain of `normCode c` at `x` is the conjunction of the domains of `c` on all `y ≤ x`. -/
@[simp]
theorem dom_eval_normCode_iff {O : ℕ →. ℕ} {c : Code} {x : ℕ} :
    (eval O (normCode c) x).Dom ↔ ∀ y ≤ x, (eval O c y).Dom := by
  simp only [Part.dom_iff_mem, mem_eval_normCode_iff]
  exact ⟨fun ⟨_, h, _⟩ => h, fun h => let ⟨v, hv⟩ := h x le_rfl; ⟨v, h, hv⟩⟩

/-- When `c` converges on all `y ≤ x`, `normCode c` agrees with `c` at `x`. -/
theorem eval_normCode_eq_of_forall_dom {O : ℕ →. ℕ} {c : Code} {x : ℕ}
    (h : ∀ y ≤ x, (eval O c y).Dom) :
    eval O (normCode c) x = eval O c x :=
  Part.ext fun _ => by rw [mem_eval_normCode_iff]; exact ⟨And.right, fun hv => ⟨h, hv⟩⟩

/-- When `c` is total relative to `O`, `normCode c` computes the exact same function as `c`. -/
theorem eval_normCode_eq_of_total {O : ℕ →. ℕ} {c : Code} (h : ∀ y, (eval O c y).Dom) :
    eval O (normCode c) = eval O c :=
  funext fun _ => eval_normCode_eq_of_forall_dom fun y _ => h y

/-- A convergent normalized computation is sound for `normCode c` relative to any oracle extending
the stage answers below the recorded use. -/
theorem normStage_sound {O : ℕ →. ℕ} (h : normStage σ s c x = some v)
    (hσ : ∀ z < normUse σ s c x, ∀ y, σ s z = some y → y ∈ O z) :
    v ∈ eval O (normCode c) x := by
  obtain ⟨-, hall, hv⟩ := normStage_eq_some_iff.1 h
  refine mem_eval_normCode_iff.2 ⟨fun y hy => ?_, ?_⟩
  · obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 (hall y hy)
    exact Part.dom_iff_mem.2
      ⟨d.output, evalStage_sound hd fun z hz => hσ z (hz.trans (use_lt_normUse le_rfl hy hd))⟩
  · obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.1 hv
    exact evalStage_sound hd fun z hz => hσ z (hz.trans (use_lt_normUse le_rfl le_rfl hd))

/-! ### Eventual convergence, stabilization, and monotone enumerations -/

/-- Under converging oracle answers, if `c` has convergent stage runs against the limit answers at
all `y ≤ x`, then from some stage on every restricted simulation `evalStage (σ s) (s / 2) c y`
for `y ≤ x` stabilizes to that fixed limit run. -/
private theorem eventually_evalStage_half_of_converges {τ₀ : ℕ → Option ℕ}
    (hconv : Converges σ τ₀) (hlim : ∀ y ≤ x, ∃ k d, evalStage τ₀ k c y = some d) :
    ∃ D : ℕ → Halt, (∀ y ≤ x, ∃ k, evalStage τ₀ k c y = some (D y)) ∧
      ∀ᶠ s in atTop, x < s / 2 ∧ ∀ y ≤ x, evalStage (σ s) (s / 2) c y = some (D y) := by
  classical
  have hlim' : ∀ y, ∃ k d, y ≤ x → evalStage τ₀ k c y = some d := fun y =>
    if hy : y ≤ x then let ⟨k, d, h⟩ := hlim y hy; ⟨k, d, fun _ => h⟩
    else ⟨0, ⟨0, 0⟩, fun h => absurd h hy⟩
  choose k D hD using hlim'
  have hdiv : Tendsto (fun s : ℕ => s / 2) atTop atTop :=
    tendsto_atTop_atTop.2 fun b => ⟨2 * b, fun s hs => by omega⟩
  have hruns : ∀ y ∈ Finset.range (x + 1),
      ∀ᶠ s in atTop, evalStage (σ s) (s / 2) c y = some (D y) := by
    intro y hy
    have hyx : y ≤ x := Nat.lt_succ_iff.1 (Finset.mem_range.1 hy)
    obtain ⟨_, hr, _⟩ := evalStage_eq_some_iff.1 (hD y hyx)
    refine ((eventually_evaln_eq_some_of_converges_of_tendsto hconv hdiv hr).and
      (hdiv.eventually_ge_atTop (max (Encodable.encode c) (D y).output + 1))).mono ?_
    rintro s ⟨hsr, hsb⟩
    exact evalStage_eq_some_iff.2 ⟨by omega, hsr, by omega⟩
  refine ⟨D, fun y hy => ⟨k y, hD y hy⟩,
    ((hdiv.eventually_ge_atTop (x + 1)).and ((eventually_all_finset _).2 hruns)).mono ?_⟩
  rintro s ⟨hsx, hsr⟩
  exact ⟨by omega, fun y hy => hsr y (Finset.mem_range.2 (by omega))⟩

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
  suffices hconst : ∀ s, s₀ ≤ s → normUse σ s c x = normUse σ s₀ c x by
    refine eventuallyConst_atTop_nat.2 ⟨s₀, fun s hs => ?_⟩
    rw [hconst (s + 1) (hs.trans s.le_succ), hconst s hs]
  intro s hs
  induction s, hs using Nat.le_induction with
  | base => rfl
  | succ s hs ih =>
    rw [← ih]
    refine le_antisymm ?_ (normUse_mono_stage s.le_succ)
    rw [normUse_def, normUse_def, add_le_add_iff_left, normHistUse_def]
    refine Finset.sup_le fun p hp => ?_
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.1 hp
    rw [Finset.mem_range] at hp1 hp2
    have hpy : p.2 ≤ x := Nat.lt_succ_iff.1 hp2
    rcases Nat.lt_succ_iff_lt_or_eq.1 hp1 with hlt | heq
    · cases hrun : evalStage (σ p.1) (p.1 / 2) c p.2 with
      | none => simp
      | some d => simpa using use_le_normHistUse (Nat.lt_succ_iff.1 hlt) hpy hrun
    · have h1 := (hs₀ (s + 1) (hs.trans s.le_succ)).2 p.2 hpy
      have h0 := (hs₀ s₀ le_rfl).2 p.2 hpy
      rw [heq, h1]
      simpa using use_le_normHistUse hs hpy h0

/-- If `σ s` converges pointwise to answers supplying every value of `O`, then any value of
`normCode c` relative to `O` eventually appears in `normStage`. -/
theorem eventually_normStage_eq_some_of_mem_eval_normCode {O : ℕ →. ℕ} {τ₀ : ℕ → Option ℕ}
    (hconv : Converges σ τ₀) (hO : ∀ z y, y ∈ O z → τ₀ z = some y)
    (hv : v ∈ eval O (normCode c) x) :
    ∀ᶠ s in atTop, normStage σ s c x = some v := by
  obtain ⟨hdom, hvx⟩ := mem_eval_normCode_iff.1 hv
  have hlim : ∀ y ≤ x, ∃ k d, evalStage τ₀ k c y = some d := by
    intro y hy
    obtain ⟨w, hw⟩ := Part.dom_iff_mem.1 (hdom y hy)
    obtain ⟨d, -, s, hs⟩ := exists_eventually_evalStage_eq_some_of_mem_eval hO hw
    exact ⟨s, d, hs s le_rfl⟩
  obtain ⟨d, k, hk, hsev⟩ := eventually_normStage_of_converges hconv hlim
  obtain ⟨d', hd', s', hs'⟩ := exists_eventually_evalStage_eq_some_of_mem_eval hO hvx
  have hdd' : d = d' := evalStage_unique hk (hs' s' le_rfl)
  rw [hdd', hd'] at hsev
  exact hsev

/-- If `σ s` converges pointwise to answers supplying every value of `O`, and `normCode c` halts
at `x` relative to `O`, then the recorded use `normUse σ s c x` is eventually constant. -/
theorem eventuallyConst_normUse_of_dom_eval_normCode {O : ℕ →. ℕ} {τ₀ : ℕ → Option ℕ}
    (hconv : Converges σ τ₀) (hO : ∀ z y, y ∈ O z → τ₀ z = some y)
    (hdom : (eval O (normCode c) x).Dom) :
    EventuallyConst (fun s => normUse σ s c x) atTop := by
  have hdom' := dom_eval_normCode_iff.1 hdom
  have hlim : ∀ y ≤ x, ∃ k d, evalStage τ₀ k c y = some d := by
    intro y hy
    obtain ⟨w, hw⟩ := Part.dom_iff_mem.1 (hdom' y hy)
    obtain ⟨d, -, s, hs⟩ := exists_eventually_evalStage_eq_some_of_mem_eval hO hw
    exact ⟨s, d, hs s le_rfl⟩
  exact eventuallyConst_normUse_of_converges hconv hlim

/-- Soundness of an eventually persistent normalized computation whose recorded use stays bounded
along converging oracle answers. -/
theorem mem_eval_normCode_of_eventually_normStage {O : ℕ →. ℕ} {τ₀ : ℕ → Option ℕ}
    (hconv : Converges σ τ₀) (hO : ∀ z y, τ₀ z = some y → y ∈ O z)
    (hv : ∀ᶠ s in atTop, normStage σ s c x = some v)
    (hU : ∃ U, ∀ᶠ s in atTop, normUse σ s c x ≤ U) :
    v ∈ eval O (normCode c) x := by
  obtain ⟨U, hU⟩ := hU
  obtain ⟨s, ⟨hsv, hsU⟩, hσs⟩ :=
    ((hv.and hU).and (hconv.eventually_forall_mem (Finset.range U))).exists
  refine normStage_sound hsv fun z hz y hy => hO z y ?_
  have hzU : z < U := hz.trans_le hsU
  exact (hσs z (Finset.mem_range.2 hzU)).symm.trans hy

/-- Preservation of `normStage` along a monotone finite-stage enumeration when nothing below the
recorded use enters between stages `s` and `t`. -/
theorem normStage_setAnswers_eq_some_of_forall_notMem_fresh {A : ℕ → Finset ℕ} (hA : Monotone A)
    (h : normStage (fun r => setAnswers (A r)) s c x = some v) (hst : s ≤ t)
    (hfresh : ∀ t', s ≤ t' → t' < t →
      ∀ z < normUse (fun r => setAnswers (A r)) s c x, z ∉ fresh A t') :
    normStage (fun r => setAnswers (A r)) t c x = some v :=
  normStage_eq_some_of_eqOn h hst <|
    eqOn_setAnswers_iff.2 fun z hz => agrees_of_no_fresh_below hA hst hfresh z hz

/-- Constancy of `normUse` along a monotone finite-stage enumeration when nothing below the
recorded use enters between stages `s` and `t`. -/
theorem normUse_setAnswers_eq_of_forall_notMem_fresh {A : ℕ → Finset ℕ} (hA : Monotone A)
    (h : normStage (fun r => setAnswers (A r)) s c x = some v) (hst : s ≤ t)
    (hfresh : ∀ t', s ≤ t' → t' < t →
      ∀ z < normUse (fun r => setAnswers (A r)) s c x, z ∉ fresh A t') :
    normUse (fun r => setAnswers (A r)) t c x = normUse (fun r => setAnswers (A r)) s c x :=
  normUse_eq_of_eqOn h hst fun _ ht' =>
    eqOn_setAnswers_iff.2 fun z hz =>
      agrees_of_no_fresh_below hA ht'.1 (fun r hr1 hr2 => hfresh r hr1 (hr2.trans_le ht'.2)) z hz

/-- Eventual convergence of `normStage` along a monotone finite-stage enumeration. -/
theorem eventually_normStage_setAnswers_stageLimit {A : ℕ → Finset ℕ} (hA : Monotone A)
    (hv : v ∈ eval (stageLimit A).oracle (normCode c) x) :
    ∀ᶠ s in atTop, normStage (fun r => setAnswers (A r)) s c x = some v :=
  eventually_normStage_eq_some_of_mem_eval_normCode (converges_setAnswers_stageLimit hA)
    (by simp) hv

/-- Eventual stabilization of `normUse` along a monotone finite-stage enumeration. -/
theorem eventuallyConst_normUse_setAnswers_stageLimit {A : ℕ → Finset ℕ} (hA : Monotone A)
    (hdom : (eval (stageLimit A).oracle (normCode c) x).Dom) :
    EventuallyConst (fun s => normUse (fun r => setAnswers (A r)) s c x) atTop :=
  eventuallyConst_normUse_of_dom_eval_normCode (converges_setAnswers_stageLimit hA) (by simp) hdom

/-- Eventual convergence of `normStage` along a monotone sequence of sets converging to `⋃ s, A s`.
-/
theorem eventually_normStage_setAnswers_iUnion {A : ℕ → Set ℕ} (hA : Monotone A)
    (hv : v ∈ eval (⋃ s, A s).oracle (normCode c) x) :
    ∀ᶠ s in atTop, normStage (fun r => setAnswers (A r)) s c x = some v :=
  eventually_normStage_eq_some_of_mem_eval_normCode (converges_setAnswers_iUnion hA) (by simp) hv

/-- Eventual stabilization of `normUse` along a monotone sequence of sets converging to `⋃ s, A s`.
-/
theorem eventuallyConst_normUse_setAnswers_iUnion {A : ℕ → Set ℕ} (hA : Monotone A)
    (hdom : (eval (⋃ s, A s).oracle (normCode c) x).Dom) :
    EventuallyConst (fun s => normUse (fun r => setAnswers (A r)) s c x) atTop :=
  eventuallyConst_normUse_of_dom_eval_normCode (converges_setAnswers_iUnion hA) (by simp) hdom

/-! ### Effectiveness -/

private theorem foldl_max_eq_sup {β : Type*} [DecidableEq β] (l : List β) (f : β → ℕ) :
    ∀ init : ℕ, l.foldl (fun acc b => max acc (f b)) init = max init (l.toFinset.sup f) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    intro init
    simp only [List.foldl_cons, ih, List.toFinset_cons, Finset.sup_insert, max_assoc]

private theorem normHistUse_eq_foldl (σ : ℕ → ℕ → Option ℕ) (s : ℕ) (c : Code) (x : ℕ) :
    normHistUse σ s c x =
      (List.range (s + 1)).foldl (fun acc t =>
        max acc ((List.range (x + 1)).foldl (fun a y =>
          max a (((evalStage (σ t) (t / 2) c y).map Halt.use).getD 0)) 0)) 0 := by
  rw [foldl_max_eq_sup, zero_max, normHistUse_def]
  refine le_antisymm ?_ ?_
  · refine Finset.sup_le fun p hp => ?_
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.1 hp
    have h1 : p.1 ∈ (List.range (s + 1)).toFinset := by simpa using hp1
    have h2 : p.2 ∈ (List.range (x + 1)).toFinset := by simpa using hp2
    have hinner : ((evalStage (σ p.1) (p.1 / 2) c p.2).map Halt.use).getD 0 ≤
        (List.range (x + 1)).toFinset.sup fun y =>
          ((evalStage (σ p.1) (p.1 / 2) c y).map Halt.use).getD 0 :=
      Finset.le_sup (f := fun y => ((evalStage (σ p.1) (p.1 / 2) c y).map Halt.use).getD 0) h2
    refine le_trans hinner ?_
    rw [← zero_max (a := (List.range (x + 1)).toFinset.sup _), ← foldl_max_eq_sup]
    exact Finset.le_sup
      (f := fun t => (List.range (x + 1)).foldl (fun a y =>
        max a (((evalStage (σ t) (t / 2) c y).map Halt.use).getD 0)) 0) h1
  · refine Finset.sup_le fun t ht => ?_
    rw [foldl_max_eq_sup, zero_max]
    refine Finset.sup_le fun y hy => ?_
    have hmem : (t, y) ∈ Finset.range (s + 1) ×ˢ Finset.range (x + 1) :=
      Finset.mem_product.2 ⟨by simpa using ht, by simpa using hy⟩
    exact Finset.le_sup
      (f := fun p : ℕ × ℕ => ((evalStage (σ p.1) (p.1 / 2) c p.2).map Halt.use).getD 0)
      (b := (t, y)) hmem

private theorem normStage_eq_ite_all (σ : ℕ → ℕ → Option ℕ) (s : ℕ) (c : Code) (x : ℕ) :
    normStage σ s c x =
      if x < s / 2 ∧
          (List.range (x + 1)).all (fun y => (evalStage (σ s) (s / 2) c y).isSome) = true then
        (evalStage (σ s) (s / 2) c x).map Halt.output
      else none := by
  rw [normStage_def]
  congr 1
  simp [List.all_eq_true]

private theorem primrec_haltUseOrZero :
    Primrec fun o : Option Halt => (o.map Halt.use).getD 0 :=
  Primrec.option_getD.comp (Primrec.option_map Primrec.id (Halt.primrec_use.comp Primrec.snd).to₂)
    (Primrec.const 0)

private theorem primrec_foldl_max :
    Primrec fun l : List ℕ => l.foldl max 0 :=
  Primrec.list_foldl Primrec.id (Primrec.const 0)
    (Primrec.nat_max.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂

private theorem primrec_foldl_foldl_max :
    Primrec fun m : List (List ℕ) => m.foldl (fun acc r => max acc (r.foldl max 0)) 0 :=
  Primrec.list_foldl Primrec.id (Primrec.const 0)
    (Primrec.nat_max.comp (Primrec.fst.comp Primrec.snd)
      (primrec_foldl_max.comp (Primrec.snd.comp Primrec.snd))).to₂

/-- The historical maximum use is primitive recursive uniformly in a primitive recursive family of
stage oracle answers. -/
theorem primrec_normHistUse {α : Type*} [Primcodable α] {σ : α → ℕ → ℕ → Option ℕ}
    (hσ : Primrec₂ fun (p : α × ℕ) z => σ p.1 p.2 z) :
    Primrec fun p : α × ℕ × Code × ℕ => normHistUse (σ p.1) p.2.1 p.2.2.1 p.2.2.2 := by
  have heval : Primrec fun q : (α × ℕ × Code × ℕ) × ℕ × ℕ =>
      ((evalStage (σ q.1.1 q.2.1) (q.2.1 / 2) q.1.2.2.1 q.2.2).map Halt.use).getD 0 :=
    primrec_haltUseOrZero.comp <| (primrec_evalStage hσ).comp <|
      (Primrec.pair (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)).pair <|
        (Primrec.nat_div.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 2)).pair <|
          (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))).pair
            (Primrec.snd.comp Primrec.snd)
  have hrow : Primrec fun p : (α × ℕ × Code × ℕ) × ℕ =>
      (List.range (p.1.2.2.2 + 1)).map fun y =>
        ((evalStage (σ p.1.1 p.2) (p.2 / 2) p.1.2.2.1 y).map Halt.use).getD 0 :=
    Primrec.list_map
      (Primrec.list_range.comp (Primrec.succ.comp (Primrec.snd.comp (Primrec.snd.comp
        (Primrec.snd.comp Primrec.fst)))))
      (heval.comp ((Primrec.fst.comp Primrec.fst).pair
        ((Primrec.snd.comp Primrec.fst).pair Primrec.snd))).to₂
  have hmat : Primrec fun p : α × ℕ × Code × ℕ =>
      (List.range (p.2.1 + 1)).map fun t =>
        (List.range (p.2.2.2 + 1)).map fun y =>
          ((evalStage (σ p.1 t) (t / 2) p.2.2.1 y).map Halt.use).getD 0 :=
    Primrec.list_map (Primrec.list_range.comp (Primrec.succ.comp (Primrec.fst.comp Primrec.snd)))
      hrow.to₂
  refine (primrec_foldl_foldl_max.comp hmat).of_eq fun p => ?_
  simp only [normHistUse_eq_foldl, List.foldl_map]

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
  have heval : Primrec₂ fun (p : α × ℕ × Code × ℕ) y =>
      evalStage (σ p.1 p.2.1) (p.2.1 / 2) p.2.2.1 y :=
    ((primrec_evalStage hσ).comp <|
      (Primrec.pair (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp (Primrec.snd.comp
        Primrec.fst))).pair <|
        (Primrec.nat_div.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
          (Primrec.const 2)).pair <|
          (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))).pair Primrec.snd).to₂
  have hlt : PrimrecPred fun p : α × ℕ × Code × ℕ => p.2.2.2 < p.2.1 / 2 :=
    Primrec.nat_lt.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.nat_div.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 2))
  have hall : PrimrecPred fun p : α × ℕ × Code × ℕ =>
      (List.range (p.2.2.2 + 1)).all (fun y =>
        (evalStage (σ p.1 p.2.1) (p.2.1 / 2) p.2.2.1 y).isSome) = true :=
    Primrec.eq.comp
      (Primrec.list_all
        (Primrec.list_range.comp (Primrec.succ.comp (Primrec.snd.comp (Primrec.snd.comp
          Primrec.snd))))
        (Primrec.option_isSome.comp heval).to₂)
      (Primrec.const true)
  exact (Primrec.ite (hlt.and hall)
    (Primrec.option_map (heval.comp Primrec.id (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
      (Halt.primrec_output.comp Primrec.snd).to₂)
    (Primrec.const none)).of_eq fun p => (normStage_eq_ite_all _ _ _ _).symm

private theorem computableIn_evalStage_half {α : Type*} [Primcodable α] {G : Set (ℕ →. ℕ)}
    {σ : α → ℕ → ℕ → Option ℕ} (hσ : ComputableIn₂ G fun (p : α × ℕ) z => σ p.1 p.2 z) :
    ComputableIn₂ G fun (p : α × ℕ × Code) y =>
      evalStage (σ p.1 p.2.1) (p.2.1 / 2) p.2.2 y := by
  have harg : Primrec fun q : (α × ℕ × Code) × ℕ =>
      ((q.1.1, q.1.2.1), (q.1.2.1 / 2, q.1.2.2, q.2)) :=
    (Primrec.pair (Primrec.fst.comp Primrec.fst)
      (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))).pair <|
      (Primrec.nat_div.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
        (Primrec.const 2)).pair <|
        (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)).pair Primrec.snd
  exact (computableIn_evalStage hσ).comp harg.computableIn

private theorem primrec_foldl_max_option :
    Primrec fun r : List (Option Halt) =>
      (r.map fun o => (o.map Halt.use).getD 0).foldl max 0 :=
  primrec_foldl_max.comp
    (Primrec.list_map Primrec.id (primrec_haltUseOrZero.comp Primrec.snd).to₂)

private def normRowMax (σ : ℕ → ℕ → Option ℕ) (t : ℕ) (c : Code) (x : ℕ) : ℕ :=
  ((List.range (x + 1)).map fun y =>
    ((evalStage (σ t) (t / 2) c y).map Halt.use).getD 0).foldl max 0

private theorem computableIn_normRowMax {α : Type*} [Primcodable α] {G : Set (ℕ →. ℕ)}
    {σ : α → ℕ → ℕ → Option ℕ} (hσ : ComputableIn₂ G fun (p : α × ℕ) z => σ p.1 p.2 z) :
    ComputableIn G fun q : (α × ℕ × Code) × ℕ =>
      normRowMax (σ q.1.1) q.1.2.1 q.1.2.2 q.2 := by
  have hr := (computableIn_evalStage_half hσ).list_range_map.comp
    (Primrec.fst.pair (Primrec.succ.comp Primrec.snd)).computableIn
  exact RecursiveIn.of_eq (primrec_foldl_max_option.computableIn.comp hr) fun q => by
    congr 1; simp only [normRowMax, List.map_map, Function.comp_def, Nat.succ_eq_add_one]

/-- The historical maximum use is computable relative to `G` uniformly in a `G`-computable family
of stage oracle answers. -/
theorem computableIn_normHistUse {α : Type*} [Primcodable α] {G : Set (ℕ →. ℕ)}
    {σ : α → ℕ → ℕ → Option ℕ} (hσ : ComputableIn₂ G fun (p : α × ℕ) z => σ p.1 p.2 z) :
    ComputableIn G fun p : α × ℕ × Code × ℕ => normHistUse (σ p.1) p.2.1 p.2.2.1 p.2.2.2 := by
  have hrm := computableIn_normRowMax hσ
  have h0 : Primrec fun p : α × ℕ × Code × ℕ => ((p.1, 0, p.2.2.1), p.2.2.2) :=
    (Primrec.fst.pair
      ((Primrec.const 0).pair (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))).pair
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hs : Primrec fun q : (α × ℕ × Code × ℕ) × ℕ × ℕ =>
      ((q.1.1, q.2.1 + 1, q.1.2.2.1), q.1.2.2.2) :=
    ((Primrec.fst.comp Primrec.fst).pair
      ((Primrec.succ.comp (Primrec.fst.comp Primrec.snd)).pair
        (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))).pair
      (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
  have hstep : ComputableIn₂ G fun (p : α × ℕ × Code × ℕ) (na : ℕ × ℕ) =>
      max na.2 (normRowMax (σ p.1) (na.1 + 1) p.2.2.1 p.2.2.2) :=
    Primrec.nat_max.computableIn.comp
      ((Primrec.snd.comp Primrec.snd).computableIn.pair (hrm.comp hs.computableIn))
  have hrec := ComputableIn.nat_rec (Primrec.fst.comp Primrec.snd).computableIn
    (hrm.comp h0.computableIn) hstep
  refine RecursiveIn.of_eq hrec fun p => congrArg Part.some ?_
  dsimp only
  rw [normHistUse_eq_foldl]
  have hrm_eq : ∀ t, normRowMax (σ p.1) t p.2.2.1 p.2.2.2 =
      (List.range (p.2.2.2 + 1)).foldl (fun a y =>
        max a (((evalStage (σ p.1 t) (t / 2) p.2.2.1 y).map Halt.use).getD 0)) 0 :=
    fun t => by simp only [normRowMax, List.foldl_map]
  induction p.2.1 with
  | zero =>
    rw [hrm_eq 0, List.range_one, List.foldl_cons, List.foldl_nil, zero_max]
    rfl
  | succ s ih =>
    rw [List.range_succ (n := s + 1), List.foldl_append, List.foldl_cons, List.foldl_nil, ← hrm_eq]
    exact congrArg (fun a => max a (normRowMax (σ p.1) (s + 1) p.2.2.1 p.2.2.2)) ih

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
  have hrow : ComputableIn G fun q : (α × ℕ × Code) × ℕ =>
      (List.range (q.2 + 1)).map fun y =>
        evalStage (σ q.1.1 q.1.2.1) (q.1.2.1 / 2) q.1.2.2 y :=
    (computableIn_evalStage_half hσ).list_range_map.comp
      (Primrec.fst.pair (Primrec.succ.comp Primrec.snd)).computableIn
  have hlist : ComputableIn G fun p : α × ℕ × Code × ℕ =>
      (List.range (p.2.2.2 + 1)).map fun y =>
        evalStage (σ p.1 p.2.1) (p.2.1 / 2) p.2.2.1 y := by
    have hre : Primrec fun p : α × ℕ × Code × ℕ => ((p.1, p.2.1, p.2.2.1), p.2.2.2) :=
      (Primrec.fst.pair ((Primrec.fst.comp Primrec.snd).pair
        (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))).pair
        (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
    exact hrow.comp hre.computableIn
  have hpost : Primrec fun q : (ℕ × ℕ) × List (Option Halt) =>
      if q.1.2 < q.1.1 / 2 ∧ q.2.all Option.isSome = true then
        (q.2[q.1.2]?.bind id).map Halt.output
      else none :=
    Primrec.ite
      ((Primrec.nat_lt.comp (Primrec.snd.comp Primrec.fst)
        (Primrec.nat_div.comp (Primrec.fst.comp Primrec.fst) (Primrec.const 2))).and
        (Primrec.eq.comp
          (Primrec.list_all Primrec.snd (Primrec.option_isSome.comp Primrec.snd).to₂)
          (Primrec.const true)))
      (Primrec.option_map
        (Primrec.option_bind
          (Primrec.list_getElem?.comp Primrec.snd (Primrec.snd.comp Primrec.fst))
          Primrec₂.right)
        (Halt.primrec_output.comp Primrec.snd).to₂)
      (Primrec.const none)
  refine RecursiveIn.of_eq
    (hpost.computableIn.comp
      (((ComputableIn.fst.comp ComputableIn.snd).pair
        (ComputableIn.snd.comp (ComputableIn.snd.comp ComputableIn.snd))).pair hlist))
    fun p => congrArg Part.some ?_
  dsimp only
  rw [normStage_eq_ite_all]
  simp only [List.all_map, Function.comp_def, List.getElem?_map,
    List.getElem?_range (Nat.lt_succ_self p.2.2.2), Option.map_some, Option.bind_some, id_eq]

/-! ### Checks -/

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
    have hlr : evaln σ (k + 1) (pair left right) y = some ⟨y, 0⟩ :=
      evaln_succ_pair_eq_some.2 ⟨hyk, _, _, evaln_succ_left_eq_some.2 ⟨hyk, rfl⟩,
        evaln_succ_right_eq_some.2 ⟨hyk, rfl⟩, by simp [Nat.pair_unpair]⟩
    have ho0 : evaln σ (k + 1) (comp oracle zero) y = some ⟨b, 1⟩ :=
      evaln_succ_comp_eq_some.2 ⟨hyk, _, _, evaln_succ_zero_eq_some.2 ⟨hyk, rfl⟩,
        evaln_succ_oracle_eq_some.2 ⟨Nat.zero_le k, b, h0, rfl⟩, rfl⟩
    exact evaln_succ_pair_eq_some.2 ⟨hyk, _, _, hlr, ho0, rfl⟩

private theorem evaln_unhalvedCheckCode_empty {k y : ℕ}
    (hk : y < k) (hpair : Nat.pair y 0 < k) :
    evaln (setAnswers ∅) k unhalvedCheckCode y = some ⟨0, 1⟩ := by
  cases k with
  | zero => omega
  | succ k =>
    have hprec : evaln (setAnswers ∅) (k + 1)
        (prec zero (comp zero (comp oracle (pair left left)))) (Nat.pair y 0) = some ⟨0, 0⟩ :=
      evaln_succ_prec_zero_eq_some.2 ⟨Nat.lt_succ_iff.1 hpair,
        evaln_succ_zero_eq_some.2 ⟨Nat.lt_succ_iff.1 hk, rfl⟩⟩
    exact evaln_succ_comp_eq_some.2 ⟨Nat.lt_succ_iff.1 hk, _, _,
      evaln_unhalvedArg (b := 0) (setAnswers ∅) hk (by simp), hprec, rfl⟩

private theorem evaln_unhalvedCheckCode_singleton {x : ℕ} (hx : 3 ≤ x) :
    let s := Nat.pair x x
    evaln (setAnswers ({0} : Set ℕ)) (s + 1) unhalvedCheckCode x = some ⟨0, s + 1⟩ := by
  intro s
  have hxs : x ≤ s := Nat.right_le_pair x x
  have hs1 : Nat.pair x 1 ≤ s := by
    dsimp only [s, Nat.pair]; simp only [lt_self_iff_false, ↓reduceIte, show ¬x < 1 by omega]; omega
  have hs0 : Nat.pair x 0 < s := by
    dsimp only [s, Nat.pair]; simp only [lt_self_iff_false, ↓reduceIte, show ¬x < 0 by omega]; omega
  have hpair00 : Nat.pair 0 0 = 0 := rfl
  have hbase : evaln (setAnswers {0}) s
      (prec zero (comp zero (comp oracle (pair left left)))) (Nat.pair x 0) = some ⟨0, 0⟩ := by
    cases hs' : s with
    | zero => omega
    | succ k =>
      have hk : Nat.pair x 0 ≤ k := Nat.lt_succ_iff.1 (by rwa [Nat.succ_eq_add_one, ← hs'])
      exact evaln_succ_prec_zero_eq_some.2 ⟨hk,
        evaln_succ_zero_eq_some.2 ⟨(Nat.left_le_pair x 0).trans hk, rfl⟩⟩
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

/-- **Halving is necessary for persistence.** Without halving the stage bound, the historical
recorded use over raw stage computations can jump past the current stage when the oracle changes
at an intermediate stage and then returns to its original values. -/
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
  have hxs : x + 2 ≤ s := by
    dsimp only [s, Nat.pair]; simp only [lt_self_iff_false, ↓reduceIte]
    have := Nat.mul_le_mul_right x hx3; omega
  have hpair_lt : ∀ y ≤ x, Nat.pair y 0 < s := fun y hy => by
    dsimp only [s, Nat.pair]; simp only [lt_self_iff_false, ↓reduceIte, show ¬y < 0 by omega]
    have := Nat.mul_le_mul hy hy; omega
  have hAs : A s = ∅ := by simp [A]
  have hAs1 : A (s + 1) = {0} := by simp [A]
  have hconv : ∀ y ≤ x, evalStage (setAnswers (A s)) s c y = some ⟨0, 1⟩ := fun y hy =>
    evalStage_eq_some_iff.2 ⟨by omega,
      hAs ▸ evaln_unhalvedCheckCode_empty (by omega) (hpair_lt y hy), by dsimp only; omega⟩
  have hsup_le : (((Finset.range (s + 1)) ×ˢ (Finset.range (x + 1))).sup fun p =>
      ((evalStage (setAnswers (A p.1)) p.1 c p.2).map Halt.use).getD 0) ≤ 1 :=
    Finset.sup_le fun p hp => by
      have hps : p.1 ≤ s := Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_product.1 hp).1)
      have hpy : p.2 ≤ x := Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_product.1 hp).2)
      have hAp : A p.1 = ∅ := by simp [A, show p.1 ≠ s + 1 by omega]
      cases hrun : evalStage (setAnswers (A p.1)) p.1 c p.2 with
      | none => simp
      | some d =>
        have hdeq : d = ⟨0, 1⟩ := evaln_unique
          (hAp ▸ (evalStage_eq_some_iff.1 hrun).2.1)
          (hAs ▸ (evalStage_eq_some_iff.1 (hconv p.2 hpy)).2.1)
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

private def monoCheckCode : Code :=
  comp (prec zero (comp oracle (comp succ zero)))
    (pair zero (comp (prec (comp succ zero) zero) (pair zero (pair left right))))

private theorem evaln_monoCheckCode_zero {k : ℕ} (hk : 5 ≤ k) :
    evaln (setAnswers ∅) k monoCheckCode 0 = some ⟨0, 2⟩ := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 5 := ⟨k - 5, by omega⟩
  have h00 : Nat.pair 0 0 = 0 := rfl
  have h01 : Nat.pair 0 1 = 1 := rfl
  have h0 : evaln (setAnswers ∅) (m + 5) zero 0 = some ⟨0, 0⟩ :=
    evaln_succ_zero_eq_some.2 ⟨by omega, rfl⟩
  have hlr : evaln (setAnswers ∅) (m + 5) (pair left right) 0 = some ⟨0, 0⟩ :=
    evaln_succ_pair_eq_some.2 ⟨by omega, _, _,
      evaln_succ_left_eq_some.2 ⟨by omega, rfl⟩,
      evaln_succ_right_eq_some.2 ⟨by omega, rfl⟩, rfl⟩
  have hbn : evaln (setAnswers ∅) (m + 5)
      (comp (prec (comp succ zero) zero) (pair zero (pair left right))) 0 = some ⟨1, 0⟩ :=
    evaln_succ_comp_eq_some.2 ⟨by omega, _, _,
      evaln_succ_pair_eq_some.2 ⟨by omega, _, _, h0, hlr, rfl⟩,
      evaln_succ_prec_zero_eq_some.2 ⟨by simp only [h00]; omega,
        evaln_succ_comp_eq_some.2 ⟨by dsimp only; omega, _, _, h0,
          evaln_succ_succ_eq_some.2 ⟨by dsimp only; omega, rfl⟩, rfl⟩⟩, rfl⟩
  have harg : evaln (setAnswers ∅) (m + 5)
      (pair zero (comp (prec (comp succ zero) zero) (pair zero (pair left right)))) 0 =
      some ⟨Nat.pair 0 1, 0⟩ :=
    evaln_succ_pair_eq_some.2 ⟨by omega, _, _, h0, hbn, rfl⟩
  have hstep : evaln (setAnswers ∅) (m + 5) (comp oracle (comp succ zero))
      (Nat.pair 0 (Nat.pair 0 0)) = some ⟨0, 2⟩ :=
    evaln_succ_comp_eq_some.2 ⟨by simp only [h00]; omega, _, _,
      evaln_succ_comp_eq_some.2 ⟨by simp only [h00]; omega, _, _,
        evaln_succ_zero_eq_some.2 ⟨by simp only [h00]; omega, rfl⟩,
        evaln_succ_succ_eq_some.2 ⟨by dsimp only; omega, rfl⟩, rfl⟩,
      evaln_succ_oracle_eq_some.2 ⟨by dsimp only; omega, 0, by simp, rfl⟩, rfl⟩
  have hbase : evaln (setAnswers ∅) (m + 4) (prec zero (comp oracle (comp succ zero)))
      (Nat.pair 0 0) = some ⟨0, 0⟩ :=
    evaln_succ_prec_zero_eq_some.2 ⟨by simp only [h00]; omega,
      evaln_succ_zero_eq_some.2 ⟨by omega, rfl⟩⟩
  exact evaln_succ_comp_eq_some.2 ⟨by omega, _, _, harg,
    evaln_succ_prec_succ_eq_some.2 ⟨by simp only [h01]; omega, _, _, hbase, hstep, rfl⟩, rfl⟩

private theorem evaln_monoCheckCode_one {k : ℕ} (hk : 5 ≤ k) :
    evaln (setAnswers ∅) k monoCheckCode 1 = some ⟨0, 0⟩ := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 5 := ⟨k - 5, by omega⟩
  have h00 : Nat.pair 0 0 = 0 := rfl
  have h01 : Nat.pair 0 1 = 1 := rfl
  have h01' : evaln (setAnswers ∅) (m + 5) zero 1 = some ⟨0, 0⟩ :=
    evaln_succ_zero_eq_some.2 ⟨by omega, rfl⟩
  have hlr : evaln (setAnswers ∅) (m + 5) (pair left right) 1 = some ⟨1, 0⟩ :=
    evaln_succ_pair_eq_some.2 ⟨by omega, _, _,
      evaln_succ_left_eq_some.2 ⟨by omega, rfl⟩,
      evaln_succ_right_eq_some.2 ⟨by omega, rfl⟩, by simp [Nat.pair_unpair]⟩
  have hb0 : evaln (setAnswers ∅) (m + 4) (prec (comp succ zero) zero) (Nat.pair 0 0) =
      some ⟨1, 0⟩ :=
    evaln_succ_prec_zero_eq_some.2 ⟨by simp only [h00]; omega,
      evaln_succ_comp_eq_some.2 ⟨by omega, _, _,
        evaln_succ_zero_eq_some.2 ⟨by omega, rfl⟩,
        evaln_succ_succ_eq_some.2 ⟨by dsimp only; omega, rfl⟩, rfl⟩⟩
  have hbn : evaln (setAnswers ∅) (m + 5)
      (comp (prec (comp succ zero) zero) (pair zero (pair left right))) 1 = some ⟨0, 0⟩ :=
    evaln_succ_comp_eq_some.2 ⟨by omega, _, _,
      evaln_succ_pair_eq_some.2 ⟨by omega, _, _, h01', hlr, rfl⟩,
      evaln_succ_prec_succ_eq_some.2 ⟨by simp only [h01]; omega, _, _, hb0,
        evaln_succ_zero_eq_some.2 ⟨by simp only [h01]; omega, rfl⟩, rfl⟩, rfl⟩
  have harg : evaln (setAnswers ∅) (m + 5)
      (pair zero (comp (prec (comp succ zero) zero) (pair zero (pair left right)))) 1 =
      some ⟨Nat.pair 0 0, 0⟩ :=
    evaln_succ_pair_eq_some.2 ⟨by omega, _, _, h01', hbn, rfl⟩
  have hprec : evaln (setAnswers ∅) (m + 5) (prec zero (comp oracle (comp succ zero)))
      (Nat.pair 0 0) = some ⟨0, 0⟩ :=
    evaln_succ_prec_zero_eq_some.2 ⟨by simp only [h00]; omega,
      evaln_succ_zero_eq_some.2 ⟨by omega, rfl⟩⟩
  exact evaln_succ_comp_eq_some.2 ⟨by omega, _, _, harg, hprec, rfl⟩

/-- **The `x + 1` summand is necessary for strict monotonicity.** There is a program returning the
answer at `1` on input `0` (use `2`) and `0` without queries on input `1` (use `0`); its historical
maximum uses are `2` and `2`, whereas its recorded uses are `3` and `4`. -/
theorem exists_code_normHistUse_eq_and_normUse_lt :
    ∃ (c : Code) (s : ℕ),
      let σ : ℕ → ℕ → Option ℕ := fun _ => setAnswers ∅
      evalStage (σ s) (s / 2) c 0 = some ⟨0, 2⟩ ∧
        evalStage (σ s) (s / 2) c 1 = some ⟨0, 0⟩ ∧
        normHistUse σ s c 0 = 2 ∧ normHistUse σ s c 1 = 2 ∧
        normUse σ s c 0 = 3 ∧ normUse σ s c 1 = 4 := by
  let c := monoCheckCode
  let s := 2 * (Encodable.encode c + 5)
  let σ : ℕ → ℕ → Option ℕ := fun _ => setAnswers ∅
  have hdiv : s / 2 = Encodable.encode c + 5 := by omega
  have h0 : evalStage (σ s) (s / 2) c 0 = some ⟨0, 2⟩ :=
    evalStage_eq_some_iff.2 ⟨by omega, evaln_monoCheckCode_zero (by omega), by dsimp only; omega⟩
  have h1 : evalStage (σ s) (s / 2) c 1 = some ⟨0, 0⟩ :=
    evalStage_eq_some_iff.2 ⟨by omega, evaln_monoCheckCode_one (by omega), by dsimp only; omega⟩
  have hhist_le : ∀ x, x ≤ 1 → normHistUse σ s c x ≤ 2 := fun x hx => by
    refine Finset.sup_le fun p hp => ?_
    have hpy : p.2 ≤ 1 :=
      (Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_product.1 hp).2)).trans hx
    cases hrun : evalStage (σ p.1) (p.1 / 2) c p.2 with
    | none => simp
    | some d =>
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hpy with hpy0 | hpy1
      · rw [hpy0] at hrun
        have := evaln_unique (evalStage_eq_some_iff.1 hrun).2.1 (evalStage_eq_some_iff.1 h0).2.1
        simp [this]
      · rw [hpy1] at hrun
        have := evaln_unique (evalStage_eq_some_iff.1 hrun).2.1 (evalStage_eq_some_iff.1 h1).2.1
        simp [this]
  have hhist0 : normHistUse σ s c 0 = 2 :=
    le_antisymm (hhist_le 0 (by omega)) (use_le_normHistUse le_rfl le_rfl h0)
  have hhist1 : normHistUse σ s c 1 = 2 :=
    le_antisymm (hhist_le 1 le_rfl) (use_le_normHistUse le_rfl (by omega) h0)
  refine ⟨c, s, h0, h1, hhist0, hhist1, ?_, ?_⟩
  · rw [normUse_def, hhist0]
  · rw [normUse_def, hhist1]

end TauCeti.Oracle.Single.Code
