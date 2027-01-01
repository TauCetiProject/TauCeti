/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.NeuralNetwork.ReLU.Basic
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Group.MinMax
import TauCeti.Data.Fin.Tuple.Basic
import TauCeti.Data.Matrix.ColumnRowPartitioned
import TauCeti.Geometry.Neuromanifold.MLP.Composition

/-!
# Building ReLU networks

This file assembles new ReLU networks from given ones, keeping track of depth and widths.

* A network of depth `L + 2` is a ReLU layer `x ↦ σ(W x + b)` followed by a network of depth
  `L + 1` (`reluNetRealizes_cons_iff`); a network of depth `1` is an affine map
  (`reluNetRealizes_depth_one_iff`) and one of depth `0` the identity
  (`reluNetRealizes_depth_zero_iff`). Every other construction is an induction on these.
* Composition: if networks of depths `L₁ ≥ 1` and `M + 1` realize `g : ℝⁿ → ℝᵏ` and
  `h : ℝᵏ → ℝᵐ`, a network of depth `L₁ + M` realizes `h ∘ g`
  (`ReLUNetRealizes.comp`). The last affine map of the first network is merged with the first
  affine map of the second, so the widths are those of the first network without its output
  layer followed by those of the second without its input layer. The special cases with an
  affine map on either side keep the depth (`ReLUNetRealizes.comp_affine`,
  `ReLUNetRealizes.affine_comp`). A block of depth `2` with hidden width `w` on top of a network
  with hidden widths `w` adds one hidden layer of width `w` (`ReLUNetRealizes.comp_block`).
* Parallel sums: two networks of the same depth run side by side with added widths, on separate
  inputs (`ReLUNetRealizes.parallel`) or, at depth at least `1`, on a shared one
  (`ReLUNetRealizes.append`).
  For scalar outputs this gives `a f + b f' + c` with hidden widths `d i + d' i`
  (`ReLUNetComputes.mul_add_mul_add_const`).
* One hidden layer: a network of depth `2` and hidden width `k` computes exactly the sums
  `∑ i, v i * σ(w i ⬝ᵥ x + b i) + c` (`reluNetComputes_depth_two_iff`).
* Affine maps: since `t = σ(t) - σ(-t)`, an affine map `ℝⁿ → ℝᵐ` is realized at every depth
  `L + 1` with all hidden widths `m + m` (`reluNetRealizes_affine`, and
  `reluNetComputes_affine` for `m = 1`).
* Depth padding: composing with the identity network of depth `2` on `ℝᵐ` adds a hidden layer
  of `m + m` units without changing the function (`ReLUNetRealizes.pad`,
  `ReLUNetComputes.pad`).
* Widening: constant maps are realized with arbitrary widths (`reluNetRealizes_const`), so
  hidden layers can be widened by units with zero weights without changing the function
  (`ReLUNetComputes.mono`).

## References

* Raman Arora, Amitabh Basu, Poorya Mianjy and Anirbit Mukherjee, *Understanding Deep Neural
  Networks with Rectified Linear Units*, ICLR 2018, Lemmas D.1, D.2 and D.4.
-/

public section

namespace TauCeti

open Matrix Neuromanifold

variable {L n m : ℕ}

/-! ### Peeling off the first layer -/

/-- On parameters assembled by `Fin.cons`, a ReLU network of depth at least `2` applies its first
affine layer, the rectifier, and then the network formed by the remaining layers. -/
private theorem realize_reluSpec_cons {d : Fin (L + 1) → ℕ} (hL : L ≠ 0)
    (θ₀ : Matrix (Fin (d 0)) (Fin n) ℝ × (Fin (d 0) → ℝ)) (θ : (reluSpec d).Parameters)
    (x : Fin n → ℝ) :
    (reluSpec (Fin.cons n d : Fin (L + 2) → ℕ)).realize (Fin.cons θ₀ θ) x =
      (reluSpec d).realize θ fun j => max 0 ((θ₀.1 *ᵥ x) j + θ₀.2 j) := by
  have h : (reluSpec (Fin.cons n d : Fin (L + 2) → ℕ)).layerActivation 0 = fun t => max 0 t :=
    MLPSpec.layerActivation_of_lt _ 0 (by rw [Fin.val_zero]; omega)
  have hact : activation ((reluSpec (Fin.cons n d : Fin (L + 2) → ℕ)).layerActivation 0) ()
      (dense θ₀ x) = fun j => max 0 ((θ₀.1 *ᵥ x) j + θ₀.2 j) := by
    rw [h]
    funext j
    simp only [activation_apply, dense_apply, Pi.add_apply]
  -- The tail of `reluSpec (Fin.cons n d)` is `reluSpec d` by definition.
  exact (congrFun (MLPSpec.realize_cons (reluSpec (Fin.cons n d : Fin (L + 2) → ℕ)) θ₀ θ) x).trans
    (congrArg ((reluSpec d).realize θ) hact)

/-- The networks of depth `0` realize exactly the identity maps, up to the identification of
`ℝⁿ` with `ℝᵐ` when `n = m`. -/
theorem reluNetRealizes_depth_zero_iff {d : Fin 1 → ℕ} {g : (Fin n → ℝ) → Fin m → ℝ} :
    ReLUNetRealizes d g ↔ d 0 = n ∧ ∃ h : n = m, ∀ x, g x = x ∘ Fin.cast h.symm := by
  constructor
  · rintro ⟨hin, hout, θ, hθ⟩
    subst hin hout
    exact ⟨rfl, rfl, fun x => (hθ x).symm.trans (MLPSpec.realize_depth_zero _ θ x)⟩
  · rintro ⟨hin, rfl, hg⟩
    subst hin
    exact ⟨rfl, rfl, finZeroElim, fun x =>
      (MLPSpec.realize_depth_zero (reluSpec d) finZeroElim x).trans (hg x).symm⟩

/-- The networks of depth `1` realize exactly the affine maps `x ↦ W x + b`. -/
theorem reluNetRealizes_depth_one_iff {d : Fin 2 → ℕ} {g : (Fin n → ℝ) → Fin m → ℝ} :
    ReLUNetRealizes d g ↔ d 0 = n ∧ d (Fin.last 1) = m ∧
      ∃ (W : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ), ∀ x, g x = W *ᵥ x + b := by
  constructor
  · rintro ⟨hin, hout, θ, hθ⟩
    subst hin hout
    exact ⟨rfl, rfl, (θ 0).1, (θ 0).2, fun x =>
      (hθ x).symm.trans (MLPSpec.realize_depth_one _ θ x)⟩
  · rintro ⟨hin, hout, W, b, hg⟩
    subst hin hout
    let θ : (reluSpec d).Parameters := Fin.cons (W, b) finZeroElim
    exact ⟨rfl, rfl, θ, fun x => (MLPSpec.realize_depth_one (reluSpec d) θ x).trans (hg x).symm⟩

/-- A network of depth `L + 1 ≥ 2` with input width `n` and remaining widths `d` realizes `g`
exactly when `g` is a ReLU layer `x ↦ σ(W x + b)` into `ℝ^(d 0)` followed by a map that a network
of widths `d` realizes. -/
theorem reluNetRealizes_cons_iff {d : Fin (L + 1) → ℕ} (hL : L ≠ 0)
    {g : (Fin n → ℝ) → Fin m → ℝ} :
    ReLUNetRealizes (Fin.cons n d : Fin (L + 2) → ℕ) g ↔
      ∃ (W : Matrix (Fin (d 0)) (Fin n) ℝ) (b : Fin (d 0) → ℝ)
        (g' : (Fin (d 0) → ℝ) → Fin m → ℝ),
        ReLUNetRealizes d g' ∧ ∀ x, g x = g' fun i => max 0 ((W *ᵥ x) i + b i) := by
  constructor
  · rintro ⟨hin, hout, θ, hθ⟩
    subst hout
    obtain ⟨θ₀, θ', rfl⟩ : ∃ θ₀ θ', θ = Fin.cons θ₀ θ' :=
      ⟨θ 0, Fin.tail θ, (Fin.cons_self_tail θ).symm⟩
    have hout : d (Fin.last L) = (Fin.cons n d : Fin (L + 2) → ℕ) (Fin.last (L + 1)) := by
      rw [← Fin.succ_last, Fin.cons_succ]
    -- `θ'` has the parameter type of `reluSpec d` only by unfolding `reluSpec`, as in
    -- `realize_reluSpec_cons`, so the realization equation is closed by `rfl`: both sides apply
    -- `(reluSpec d).realize θ'` to `x`, since `Fin.cast` between equal widths is the identity by
    -- structure eta.
    exact ⟨θ₀.1, θ₀.2, (reluSpec d).realize θ', ⟨rfl, hout, θ', fun _ => rfl⟩, fun x =>
      (hθ x).symm.trans (realize_reluSpec_cons hL θ₀ θ' x)⟩
  · rintro ⟨W, b, g', ⟨hin, hout, θ, hθ⟩, hg⟩
    subst hout
    refine ⟨rfl, rfl, Fin.cons (W.submatrix (Fin.cast hin) id, b ∘ Fin.cast hin) θ, fun x => ?_⟩
    exact (realize_reluSpec_cons hL _ θ x).trans ((hθ _).trans (congrArg (· ∘ _) (hg x).symm))

/-- Prepending a ReLU layer `x ↦ σ(W x + b)` to a network of depth `L ≥ 1` gives a network of depth
`L + 1` whose input width is that of the new layer. -/
theorem ReLUNetRealizes.comp_relu_affine {k : ℕ} {d : Fin (L + 1) → ℕ} (hL : L ≠ 0)
    {g : (Fin k → ℝ) → Fin m → ℝ} (h : ReLUNetRealizes d g) (W : Matrix (Fin k) (Fin n) ℝ)
    (b : Fin k → ℝ) :
    ReLUNetRealizes (Fin.cons n d : Fin (L + 2) → ℕ)
      fun x => g fun i => max 0 ((W *ᵥ x) i + b i) := by
  obtain rfl := h.input_width
  exact (reluNetRealizes_cons_iff hL).2 ⟨W, b, g, h, fun _ => rfl⟩

/-- The widths of a network realizing a map on `ℝⁿ` start with `n`. -/
private theorem ReLUNetRealizes.eq_cons_tail {d : Fin (L + 2) → ℕ}
    {g : (Fin n → ℝ) → Fin m → ℝ} (h : ReLUNetRealizes d g) : d = Fin.cons n (Fin.tail d) := by
  rw [← h.input_width]
  exact (Fin.cons_self_tail d).symm

/-! ### Composition -/

/-- Precomposing a network of depth `L ≥ 1` with an affine map `x ↦ W x + b` keeps the depth:
the affine map is merged into the first layer, whose input width becomes `n`. -/
theorem ReLUNetRealizes.comp_affine {k : ℕ} {d : Fin (L + 1) → ℕ} (hL : L ≠ 0)
    {h : (Fin k → ℝ) → Fin m → ℝ} (hh : ReLUNetRealizes d h) (W : Matrix (Fin k) (Fin n) ℝ)
    (b : Fin k → ℝ) :
    ReLUNetRealizes (Fin.cons n (Fin.tail d) : Fin (L + 1) → ℕ) fun x => h (W *ᵥ x + b) := by
  rcases L with _ | _ | L
  · exact absurd rfl hL
  · obtain ⟨-, hout, W', b', hh'⟩ := reluNetRealizes_depth_one_iff.1 hh
    exact reluNetRealizes_depth_one_iff.2 ⟨rfl, hout, W' * W, W' *ᵥ b + b', fun x => by
      rw [hh', mulVec_add, mulVec_mulVec, add_assoc]⟩
  · rw [hh.eq_cons_tail] at hh
    obtain ⟨W', b', h', hh', hh''⟩ := (reluNetRealizes_cons_iff (by omega)).1 hh
    refine (reluNetRealizes_cons_iff (by omega)).2 ⟨W' * W, W' *ᵥ b + b', h', hh', fun x => ?_⟩
    rw [hh'', mulVec_add, mulVec_mulVec]
    simp only [Pi.add_apply, add_assoc]

/-- Composition of ReLU networks (Arora, Basu, Mianjy and Mukherjee, Lemma D.1): if a network of
depth `L₁ ≥ 1` and widths `d₁` realizes `g : ℝⁿ → ℝᵏ` and a network of depth `M + 1` and widths
`d₂` realizes `h : ℝᵏ → ℝᵐ`, then a network of depth `L₁ + M` realizes `h ∘ g`. Its widths are
`d₁ 0, …, d₁ (L₁ - 1)` followed by `d₂ 1, …, d₂ (M + 1)`: the output layer of the first network
and the input layer of the second disappear, their affine maps being merged. -/
theorem ReLUNetRealizes.comp {L₁ M k : ℕ} {d₁ : Fin (L₁ + 1) → ℕ} {d₂ : Fin (M + 2) → ℕ}
    {g : (Fin n → ℝ) → Fin k → ℝ} {h : (Fin k → ℝ) → Fin m → ℝ}
    (hh : ReLUNetRealizes d₂ h) (hg : ReLUNetRealizes d₁ g) (hL₁ : L₁ ≠ 0) :
    ReLUNetRealizes (L := L₁ + M)
      (Fin.append (Fin.init d₁) (Fin.tail d₂) : Fin (L₁ + (M + 1)) → ℕ) (h ∘ g) := by
  induction L₁ generalizing n with
  | zero => exact absurd rfl hL₁
  | succ l ih =>
    rcases l with _ | l
    · -- The first network is an affine map, merged into the first layer of the second.
      obtain ⟨hin, -, W, b, hgW⟩ := reluNetRealizes_depth_one_iff.1 hg
      have hfun : h ∘ g = fun x => h (W *ᵥ x + b) := funext fun x => by simp [hgW]
      rw [hfun]
      refine (hh.comp_affine (by omega) W b).congr_widths (by omega) fun i => ?_
      simp [Fin.append_left_eq_cons, Fin.init, hin]
    · -- Peel the first ReLU layer off the first network and compose the rest.
      have hin := hg.input_width
      rw [hg.eq_cons_tail] at hg
      obtain ⟨W, b, g', hg', hgg'⟩ := (reluNetRealizes_cons_iff (by omega)).1 hg
      have hfun : h ∘ g = fun x => (h ∘ g') fun i => max 0 ((W *ᵥ x) i + b i) :=
        funext fun x => by simp [hgg', -Fin.tail_apply_zero]
      rw [hfun]
      refine ((ih hg' (by omega)).comp_relu_affine (by omega) W b).congr_widths (by omega)
        fun i => ?_
      have hinit : Fin.init d₁ = Fin.cons n (Fin.init (Fin.tail d₁)) := by
        rw [← Fin.tail_init_eq_init_tail, ← hin]
        exact (Fin.cons_self_tail _).symm
      simp [hinit, Fin.append_cons]

/-- A block of depth `2` with widths `![c, w, b]` on top of a network of depth `L + 1` with input
width `a`, hidden widths `w` and output width `c` gives a network of depth `L + 2` with input
width `a`, hidden widths `w` and output width `b`. -/
theorem ReLUNetRealizes.comp_block {a b c w : ℕ} {g : (Fin n → ℝ) → Fin c → ℝ}
    {h : (Fin c → ℝ) → Fin m → ℝ} (hh : ReLUNetRealizes ![c, w, b] h)
    (hg : ReLUNetRealizes
      (fun i : Fin (L + 2) => if i = 0 then a else if i = Fin.last (L + 1) then c else w) g) :
    ReLUNetRealizes
      (fun i : Fin (L + 3) => if i = 0 then a else if i = Fin.last (L + 2) then b else w)
      (h ∘ g) := by
  refine (hh.comp hg (by omega)).congr_widths rfl fun i => ?_
  obtain ⟨j, rfl⟩ | ⟨j, rfl⟩ : (∃ j : Fin (L + 1), i = Fin.castAdd 2 j) ∨
      ∃ j : Fin 2, i = Fin.natAdd (L + 1) j :=
    Fin.addCases (m := L + 1) (n := 2) (fun j => .inl ⟨j, rfl⟩) (fun j => .inr ⟨j, rfl⟩) i
  · rw [Fin.append_left]
    simp only [Fin.init, Fin.ext_iff, Fin.val_cast, Fin.val_castAdd, Fin.val_castSucc,
      Fin.val_zero, Fin.val_last]
    have := j.isLt
    split_ifs <;> omega
  · rw [Fin.append_right]
    fin_cases j <;> simp [Fin.ext_iff, Fin.tail]

/-! ### Affine maps and depth padding -/

/-- The `(m + m) × m` matrix with the identity above its negative. -/
private def plusMinus (m : ℕ) : Matrix (Fin (m + m)) (Fin m) ℝ :=
  reindex finSumFinEquiv (Equiv.refl _) (fromRows 1 (-1))

/-- The transpose of `plusMinus m` subtracts the last `m` entries of a vector from the first. -/
private theorem transpose_plusMinus_mulVec (v : Fin (m + m) → ℝ) :
    (plusMinus m)ᵀ *ᵥ v = v ∘ Fin.castAdd m - v ∘ Fin.natAdd m := by
  rw [plusMinus, transpose_reindex, transpose_fromRows, reindex_fromCols_mulVec, transpose_one,
    transpose_neg, transpose_one, one_mulVec, neg_mulVec, one_mulVec, sub_eq_add_neg]

/-- With `E = plusMinus m`, `Eᵀ σ(E y) = σ(y) - σ(-y) = y`. -/
private theorem transpose_plusMinus_mulVec_relu (y : Fin m → ℝ) :
    (plusMinus m)ᵀ *ᵥ (fun i => max 0 ((plusMinus m *ᵥ y) i)) = y := by
  rw [transpose_plusMinus_mulVec, plusMinus, reindex_fromRows_mulVec]
  funext j
  simp only [Pi.sub_apply, Function.comp_apply, Fin.append_left, Fin.append_right, one_mulVec,
    neg_mulVec, Pi.neg_apply]
  rw [max_comm 0, max_comm 0]
  exact max_zero_sub_max_neg_zero_eq_self (y j)

/-- An affine map `x ↦ W x + b` from `ℝⁿ` to `ℝᵐ` is realized at every depth `L + 1`, with all
hidden widths `m + m` (Arora, Basu, Mianjy and Mukherjee, Lemma D.4, for depth `2`). Each hidden
layer stores `σ(y)` and `σ(-y)` for the current value `y`, from which the next layer recovers
`y = σ(y) - σ(-y)`. -/
theorem reluNetRealizes_affine (L : ℕ) (W : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    ReLUNetRealizes (Fin.cons n (Fin.snoc (fun _ : Fin L => m + m) m) : Fin (L + 2) → ℕ)
      fun x => W *ᵥ x + b := by
  induction L generalizing n W b with
  | zero => exact reluNetRealizes_depth_one_iff.2 ⟨rfl, rfl, W, b, fun _ => rfl⟩
  | succ L ih =>
    rw [Fin.snoc_const_succ]
    convert (ih (plusMinus m)ᵀ 0).comp_relu_affine (by omega) (plusMinus m * W)
      (plusMinus m *ᵥ b) using 1
    funext x
    rw [← mulVec_mulVec]
    simp only [← Pi.add_apply, ← mulVec_add, add_zero, transpose_plusMinus_mulVec_relu]

/-- Depth padding: a network of depth `L ≥ 1` realizing `g : ℝⁿ → ℝᵐ` gives one of depth `L + 1`
realizing `g`, whose last hidden layer has `m + m` units: it is composed with the identity network
`y ↦ σ(y) - σ(-y)` of depth `2`. -/
theorem ReLUNetRealizes.pad {d : Fin (L + 1) → ℕ} {g : (Fin n → ℝ) → Fin m → ℝ}
    (h : ReLUNetRealizes d g) (hL : L ≠ 0) :
    ReLUNetRealizes (L := L + 1) (Fin.append (Fin.init d) ![m + m, m] : Fin (L + 2) → ℕ) g := by
  have := (reluNetRealizes_affine 1 (1 : Matrix (Fin m) (Fin m) ℝ) 0).comp h hL
  simp only [one_mulVec, add_zero] at this
  have hw : (![m + m, m] : Fin 2 → ℕ) = Fin.snoc (fun _ : Fin 1 => m + m) m := by
    funext i
    refine Fin.cases rfl (fun j => ?_) i
    obtain rfl := Subsingleton.elim j 0
    rfl
  refine this.congr_widths rfl fun i => ?_
  simp [hw]

/-- Postcomposing a network of depth `L ≥ 1` with an affine map `y ↦ W y + b` keeps the depth: the
affine map is merged into the output layer, whose width becomes `p`. -/
theorem ReLUNetRealizes.affine_comp {p : ℕ} {d : Fin (L + 1) → ℕ}
    {g : (Fin n → ℝ) → Fin m → ℝ} (h : ReLUNetRealizes d g) (hL : L ≠ 0)
    (W : Matrix (Fin p) (Fin m) ℝ) (b : Fin p → ℝ) :
    ReLUNetRealizes (Function.update d (Fin.last L) p) fun x => W *ᵥ g x + b := by
  refine ((reluNetRealizes_affine 0 W b).comp h hL).congr_widths rfl fun i => ?_
  rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
  · simp [Fin.append_snoc, Fin.append_right_nil, Fin.init, Fin.castSucc_ne_last]
  · simp [Fin.append_snoc]

/-! ### Parallel networks -/

section Parallel

variable {n₁ n₂ m₁ m₂ : ℕ}

/-- Parallel networks (Arora, Basu, Mianjy and Mukherjee, Lemma D.2): networks of the same depth
`L` realizing `g₁ : ℝ^n₁ → ℝ^m₁` and `g₂ : ℝ^n₂ → ℝ^m₂` give a network of depth `L` and widths
`d₁ + d₂` realizing `g₁ × g₂` on `ℝ^(n₁ + n₂)`, with block-diagonal weights. -/
theorem ReLUNetRealizes.parallel {d₁ d₂ : Fin (L + 1) → ℕ} {g₁ : (Fin n₁ → ℝ) → Fin m₁ → ℝ}
    {g₂ : (Fin n₂ → ℝ) → Fin m₂ → ℝ} (h₁ : ReLUNetRealizes d₁ g₁) (h₂ : ReLUNetRealizes d₂ g₂) :
    ReLUNetRealizes (d₁ + d₂)
      fun x => Fin.append (g₁ (x ∘ Fin.castAdd n₂)) (g₂ (x ∘ Fin.natAdd n₁)) := by
  induction L generalizing n₁ n₂ with
  | zero =>
    obtain ⟨hin₁, rfl, hg₁⟩ := reluNetRealizes_depth_zero_iff.1 h₁
    obtain ⟨hin₂, rfl, hg₂⟩ := reluNetRealizes_depth_zero_iff.1 h₂
    refine reluNetRealizes_depth_zero_iff.2 ⟨congrArg₂ (· + ·) hin₁ hin₂, rfl, fun x => ?_⟩
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [hg₁, hg₂]
  | succ L ih =>
    rcases L with _ | L
    · obtain ⟨hin₁, hout₁, W₁, b₁, hg₁⟩ := reluNetRealizes_depth_one_iff.1 h₁
      obtain ⟨hin₂, hout₂, W₂, b₂, hg₂⟩ := reluNetRealizes_depth_one_iff.1 h₂
      refine reluNetRealizes_depth_one_iff.2 ⟨congrArg₂ (· + ·) hin₁ hin₂,
        congrArg₂ (· + ·) hout₁ hout₂, reindex finSumFinEquiv finSumFinEquiv
          (fromBlocks W₁ 0 0 W₂), Fin.append b₁ b₂, fun x => ?_⟩
      rw [reindex_fromBlocks_mulVec, zero_mulVec, zero_mulVec, add_zero, zero_add]
      funext i
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [hg₁, hg₂]
    · -- Peel the first ReLU layer off both networks and run the rest in parallel.
      have hin₁ := h₁.input_width
      have hin₂ := h₂.input_width
      rw [h₁.eq_cons_tail] at h₁
      rw [h₂.eq_cons_tail] at h₂
      obtain ⟨W₁, b₁, g₁', h₁', hg₁⟩ := (reluNetRealizes_cons_iff (by omega)).1 h₁
      obtain ⟨W₂, b₂, g₂', h₂', hg₂⟩ := (reluNetRealizes_cons_iff (by omega)).1 h₂
      -- The block-diagonal matrix with blocks `W₁` and `W₂`.
      obtain ⟨B, hB⟩ : ∃ B : Matrix _ (Fin (n₁ + n₂)) ℝ, ∀ x, B *ᵥ x =
          Fin.append (W₁ *ᵥ (x ∘ Fin.castAdd n₂)) (W₂ *ᵥ (x ∘ Fin.natAdd n₁)) :=
        ⟨reindex finSumFinEquiv finSumFinEquiv (fromBlocks W₁ 0 0 W₂), fun x => by
          rw [reindex_fromBlocks_mulVec, zero_mulVec, zero_mulVec, add_zero, zero_add]⟩
      have key := (ih h₁' h₂').comp_relu_affine (n := n₁ + n₂) (by omega) B (Fin.append b₁ b₂)
      have hfun : (fun x => Fin.append (g₁ (x ∘ Fin.castAdd n₂)) (g₂ (x ∘ Fin.natAdd n₁))) =
          fun x : Fin (n₁ + n₂) → ℝ => Fin.append
            (g₁' ((fun i => max 0 ((B *ᵥ x) i + Fin.append b₁ b₂ i)) ∘
              Fin.castAdd _))
            (g₂' ((fun i => max 0 ((B *ᵥ x) i + Fin.append b₁ b₂ i)) ∘
              Fin.natAdd _)) := by
        funext x
        simp only [hg₁, hg₂, hB]
        congr 2 <;> funext i <;> simp [-Fin.tail_apply_zero]
      rw [hfun]
      refine key.congr_widths rfl fun i => ?_
      refine Fin.cases ?_ (fun j => ?_) i <;> simp [hin₁, hin₂, Fin.tail]

/-- Networks of the same depth `L ≥ 1` realizing `g₁ : ℝⁿ → ℝ^m₁` and `g₂ : ℝⁿ → ℝ^m₂` give a
network of depth `L` realizing `x ↦ (g₁ x, g₂ x)`, with input width `n` and every other width
`d₁ i + d₂ i`. -/
theorem ReLUNetRealizes.append {d₁ d₂ : Fin (L + 1) → ℕ} {g₁ : (Fin n → ℝ) → Fin m₁ → ℝ}
    {g₂ : (Fin n → ℝ) → Fin m₂ → ℝ} (h₁ : ReLUNetRealizes d₁ g₁) (h₂ : ReLUNetRealizes d₂ g₂)
    (hL : L ≠ 0) :
    ReLUNetRealizes (Fin.cons n (Fin.tail (d₁ + d₂)) : Fin (L + 1) → ℕ)
      fun x => Fin.append (g₁ x) (g₂ x) := by
  convert (h₁.parallel h₂).comp_affine hL
    (reindex finSumFinEquiv (Equiv.refl _) (fromRows (1 : Matrix (Fin n) (Fin n) ℝ) 1)) 0 using 1
  funext x
  simp only [reindex_fromRows_mulVec, one_mulVec, add_zero, Function.comp_def, Fin.append_left,
    Fin.append_right]

end Parallel

/-! ### Scalar networks -/

/-- An affine function `x ↦ a ⬝ᵥ x + c` on `ℝⁿ` is computed at every depth `L + 1`, with all
hidden widths `2` (Arora, Basu, Mianjy and Mukherjee, Lemma D.4, for depth `2`). -/
theorem reluNetComputes_affine (L : ℕ) (a : Fin n → ℝ) (c : ℝ) :
    ReLUNetComputes (Fin.cons n (Fin.snoc (fun _ : Fin L => 2) 1) : Fin (L + 2) → ℕ)
      fun x => a ⬝ᵥ x + c := by
  refine reluNetComputes_iff_reluNetRealizes.2 ?_
  convert reluNetRealizes_affine L (Matrix.of fun _ : Fin 1 => a) (fun _ => c) using 1
  funext x _
  simp [mulVec]

/-- The networks of depth `2` with hidden width `k` compute exactly the functions
`x ↦ ∑ i, v i * max 0 (w i ⬝ᵥ x + b i) + c`: one rectified unit per hidden neuron, with input
weights `w i` and bias `b i`, combined with output weights `v i` and output bias `c`. -/
theorem reluNetComputes_depth_two_iff {k : ℕ} {f : (Fin n → ℝ) → ℝ} :
    ReLUNetComputes ![n, k, 1] f ↔ ∃ (w : Fin k → Fin n → ℝ) (b v : Fin k → ℝ) (c : ℝ),
      ∀ x, f x = ∑ i, v i * max 0 (w i ⬝ᵥ x + b i) + c := by
  rw [reluNetComputes_iff_reluNetRealizes, ← Fin.cons_vecCons,
    reluNetRealizes_cons_iff one_ne_zero]
  constructor
  · rintro ⟨W, b, g', hg', hf⟩
    obtain ⟨-, -, V, c, hV⟩ := reluNetRealizes_depth_one_iff.1 hg'
    -- The hidden width `![k, 1] 0` unfolds to `k`, so the rows of `W` are vectors on `Fin k`.
    refine ⟨fun i => W i, b, fun i => V 0 i, c 0, fun x => ?_⟩
    have := congrFun (hf x) 0
    rw [hV] at this
    simp only [Pi.add_apply, mulVec, dotProduct] at this
    -- `this` matches the goal up to the same unfolding of the hidden width.
    exact this
  · rintro ⟨w, b, v, c, hf⟩
    refine ⟨Matrix.of (m := Fin k) w, b, fun y _ => v ⬝ᵥ y + c, reluNetRealizes_depth_one_iff.2
      ⟨rfl, rfl, Matrix.of (n := Fin k) fun _ => v, fun _ => c, fun y => by
        ext
        simp only [Pi.add_apply, mulVec, dotProduct]
        -- The two sums differ only in writing the hidden width as `k` or as `![k, 1] 0`.
        rfl⟩,
      fun x => funext fun _ => ?_⟩
    simp only [mulVec, Matrix.of_apply, dotProduct]
    -- The hidden width `![k, 1] 0` unfolds to `k`.
    exact hf x

/-- Composing a network that realizes `g : ℝⁿ → ℝᵏ` with one that computes `h : ℝᵏ → ℝ`, as in
`ReLUNetRealizes.comp`. -/
theorem ReLUNetComputes.comp {L₁ M k : ℕ} {d₁ : Fin (L₁ + 1) → ℕ} {d₂ : Fin (M + 2) → ℕ}
    {g : (Fin n → ℝ) → Fin k → ℝ} {h : (Fin k → ℝ) → ℝ} (hh : ReLUNetComputes d₂ h)
    (hg : ReLUNetRealizes d₁ g) (hL₁ : L₁ ≠ 0) :
    ReLUNetComputes (L := L₁ + M)
      (Fin.append (Fin.init d₁) (Fin.tail d₂) : Fin (L₁ + (M + 1)) → ℕ) (h ∘ g) :=
  reluNetComputes_iff_reluNetRealizes.2 ((reluNetComputes_iff_reluNetRealizes.1 hh).comp hg hL₁)

/-- Depth padding for scalar networks: a network of depth `L ≥ 1` computing `f` gives one of depth
`L + 1` computing `f`, by appending a hidden layer of two units and `t = σ(t) - σ(-t)`. -/
theorem ReLUNetComputes.pad {d : Fin (L + 1) → ℕ} {f : (Fin n → ℝ) → ℝ}
    (h : ReLUNetComputes d f) (hL : L ≠ 0) :
    ReLUNetComputes (L := L + 1) (Fin.append (Fin.init d) ![2, 1] : Fin (L + 2) → ℕ) f :=
  reluNetComputes_iff_reluNetRealizes.2 ((reluNetComputes_iff_reluNetRealizes.1 h).pad hL)

/-- Parallel sums of scalar networks (Arora, Basu, Mianjy and Mukherjee, Lemma D.2): if networks
of the same depth `L ≥ 1` with widths `d₁` and `d₂` compute `f₁` and `f₂`, a network of depth `L`
with hidden widths `d₁ i + d₂ i` computes `a f₁ + b f₂ + c`. -/
theorem ReLUNetComputes.mul_add_mul_add_const {d₁ d₂ : Fin (L + 1) → ℕ}
    {f₁ f₂ : (Fin n → ℝ) → ℝ} (h₁ : ReLUNetComputes d₁ f₁) (h₂ : ReLUNetComputes d₂ f₂)
    (hL : L ≠ 0) (a b c : ℝ) :
    ReLUNetComputes (fun i => if i ∈ hiddenLayers L then d₁ i + d₂ i else d₁ i)
      fun x => a * f₁ x + b * f₂ x + c := by
  have h := ((reluNetComputes_iff_reluNetRealizes.1 h₁).append
    (reluNetComputes_iff_reluNetRealizes.1 h₂) hL).affine_comp hL
    (Matrix.of fun _ : Fin 1 => (![a, b] : Fin (1 + 1) → ℝ)) fun _ => c
  refine reluNetComputes_iff_reluNetRealizes.2 ?_
  convert h.congr_widths rfl ?_ using 1
  · funext x i
    simp only [Pi.add_apply, mulVec, dotProduct, of_apply, Fin.sum_univ_add, Fin.append_left,
      Fin.append_right]
    simp
  · intro i
    simp only [Fin.cast_eq_self, mem_hiddenLayers]
    by_cases hl : i = Fin.last L
    · subst hl
      simp [h₁.output_width]
    · rw [Function.update_of_ne hl]
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
      · simp [h₁.input_width]
      · simp [hl, Fin.tail]

/-- A constant map is realized by a network of any depth `L + 1 ≥ 1` and any widths with the right
input and output widths: every weight vanishes and the last bias is the constant. -/
theorem reluNetRealizes_const {d : Fin (L + 2) → ℕ} (hin : d 0 = n)
    (hout : d (Fin.last (L + 1)) = m) (c : Fin m → ℝ) :
    ReLUNetRealizes d fun _ : Fin n → ℝ => c := by
  induction L generalizing n with
  | zero =>
    subst hin hout
    exact reluNetRealizes_depth_one_iff.2 ⟨rfl, rfl, 0, c, fun x => by simp⟩
  | succ L ih =>
    subst hin
    rw [← Fin.cons_self_tail d]
    refine (reluNetRealizes_cons_iff (Nat.succ_ne_zero L)).2 ⟨0, 0, fun _ => c, ih rfl ?_,
      fun _ => rfl⟩
    rwa [Fin.tail, Fin.succ_last]

/-- Widening the hidden layers keeps a function computable: if a network with widths `d` computes
`f`, so does one whose widths `d'` have the same input and output widths and are at least `d` on
the hidden layers. The added units get zero weights. -/
theorem ReLUNetComputes.mono {d d' : Fin (L + 2) → ℕ} {f : (Fin n → ℝ) → ℝ}
    (h : ReLUNetComputes d f) (hin : d' 0 = d 0)
    (hout : d' (Fin.last (L + 1)) = d (Fin.last (L + 1)))
    (hd : ∀ i ∈ hiddenLayers (L + 1), d i ≤ d' i) : ReLUNetComputes d' f := by
  -- Run a network of the missing widths `d' - d` that computes `0` in parallel with `h`.
  let e : Fin (L + 2) → ℕ := fun i => if i ∈ hiddenLayers (L + 1) then d' i - d i else d i
  have he : ReLUNetComputes e fun _ : Fin n → ℝ => 0 := by
    refine reluNetComputes_iff_reluNetRealizes.2 (reluNetRealizes_const ?_ ?_ _) <;>
      simp [e, h.input_width, h.output_width]
  have hs := h.mul_add_mul_add_const he (Nat.succ_ne_zero L) 1 0 0
  simp only [one_mul, mul_zero, add_zero] at hs
  convert hs using 1
  funext i
  by_cases hi : i ∈ hiddenLayers (L + 1)
  · simp only [e, hi, ↓reduceIte]
    have := hd i hi
    omega
  · rw [mem_hiddenLayers, not_and_or, not_not, not_not] at hi
    simp only [e, mem_hiddenLayers]
    rcases hi with rfl | rfl <;> simp [hin, hout]

end TauCeti
