/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.NeuralNetwork.ReLU.Constructions
public import TauCeti.Analysis.Real.AffineOffFinset
public import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.Compact
import TauCeti.Data.Fin.Tuple.Basic

/-!
# Deep narrow ReLU networks

`TauCeti.reluClass W L d` is the class `Υ^(W,L)` of functions `ℝᵈ → ℝ` computed by ReLU networks
with `L` hidden layers, all of width `W`. Deep networks of fixed width are the setting of the
approximation rates that depth buys, such as bit extraction and super-convergence. The class grows
with the width, and with the depth once `W ≥ 2`.

The basic construction in this class spends one hidden layer of width `3` on each breakpoint. On a
bounded set, a sum `ℓ(y) + ∑ᵢ cᵢ σ(v ⬝ y - tᵢ)` of an affine function and `L` rectified units in a
common direction `v` is computed in `Υ^(3,L)`. In one variable, every continuous function affine off
a finite set of at most `L` points is computed on a bounded set in `Υ^(3,L)`.

## Main definitions

* `TauCeti.reluClass`: the class `Υ^(W,L)` of functions on `ℝᵈ` computed by ReLU networks with `L`
  hidden layers of width `W`.

## Main statements

* `TauCeti.mem_reluClass_iff_of_widths`: membership in `Υ^(W,L)` for any width function with input
  width `d`, output width `1` and width `W` on every hidden layer.
* `TauCeti.reluClass_mono_width`, `TauCeti.reluClass_mono_depth`: `Υ^(W,L)` grows with the width,
  and with the depth once `W ≥ 2`.
* `TauCeti.const_mem_reluClass`, `TauCeti.affine_mem_reluClass`, `TauCeti.mem_reluClass_zero_iff`:
  constants lie in every `Υ^(W,L)`, affine functions in `Υ^(W,L)` for `W ≥ 2`, and `Υ^(W,0)` is the
  class of affine functions.
* `TauCeti.reluClass_mul_add_mul_add_const`: `a f + b g + c ∈ Υ^(W₁ + W₂,L)` for `f ∈ Υ^(W₁,L)` and
  `g ∈ Υ^(W₂,L)`.
* `TauCeti.reluClass_comp`: `g ∘ f ∈ Υ^(W,L₁ + L₂)` for `f ∈ Υ^(W,L₁)` and `g ∈ Υ^(W,L₂)`.
* `TauCeti.exists_reluNetRealizes_three_eqOn_add_sum_mul_max_zero`: on a bounded set, a network
  with `L` hidden layers of width three returns both the position `v ⬝ y` and an affine function
  plus `L` rectified units in direction `v`.
* `TauCeti.exists_mem_reluClass_three_eqOn_add_sum_mul_max_zero`: on a bounded set, an affine
  function plus `L` rectified units in one direction agrees with a member of `Υ^(3,L)`.
* `TauCeti.AffineOffFinset.exists_mem_reluClass_three_eqOn`: on a bounded subset of `ℝ`, a
  continuous function affine off at most `L` points agrees with a member of `Υ^(3,L)`.

## Implementation notes

Hidden layer `k` of the width-`3` network carries the position `v ⬝ y`, shifted to be nonnegative;
the unit `σ(v ⬝ y - tₖ)`; and the partial sum of the first `k` terms, shifted to be nonnegative. A
rectifier is the identity on the shifted values, so each layer passes the position and the running
sum on and adds one more unit. The shifts exist because every partial sum is bounded below on a
bounded set.

## References

* Ronald DeVore, Boris Hanin and Guergana Petrova, *Neural network approximation*, Acta Numerica
  30 (2021), 327–444, §§2.1–2.2 for the classes `Υ^(W,L)` and Proposition 3.9 for continuous
  piecewise linear functions in `Υ^(3,L)`.
-/

public section

namespace TauCeti

open Matrix Set

/-- The class `Υ^(W,L)` of functions `ℝᵈ → ℝ` computed by ReLU networks with `L` hidden layers,
all of width `W`: the network has the widths `d, W, …, W, 1` with `L` entries `W`, and arbitrary
weights and biases. For `L = 0` the class consists of the affine functions. -/
def reluClass (W L d : ℕ) : Set ((Fin d → ℝ) → ℝ) :=
  {f | ReLUNetComputes (Fin.cons d (Fin.snoc (fun _ : Fin L => W) 1) : Fin (L + 2) → ℕ) f}

/-- Membership in `Υ^(W,L)`: a ReLU network with widths `d, W, …, W, 1` computes the function. -/
theorem mem_reluClass_iff {W L d : ℕ} {f : (Fin d → ℝ) → ℝ} :
    f ∈ reluClass W L d ↔
      ReLUNetComputes (Fin.cons d (Fin.snoc (fun _ : Fin L => W) 1) : Fin (L + 2) → ℕ) f :=
  Iff.rfl

/-- Membership in `Υ^(W,L)` for widths written in any form: `d'` may be any width function with
input width `d`, output width `1` and width `W` on every hidden layer, such as
`fun i => if i = 0 then d else if i = Fin.last (L + 1) then 1 else W`. -/
theorem mem_reluClass_iff_of_widths {W L d : ℕ} {f : (Fin d → ℝ) → ℝ} {d' : Fin (L + 2) → ℕ}
    (hin : d' 0 = d) (hout : d' (Fin.last (L + 1)) = 1)
    (hd : ∀ i ∈ hiddenLayers (L + 1), d' i = W) :
    f ∈ reluClass W L d ↔ ReLUNetComputes d' f := by
  have hd' : d' = Fin.cons d (Fin.snoc (fun _ : Fin L => W) 1) := by
    funext i
    cases i using Fin.cases with
    | zero => simpa using hin
    | succ j =>
      cases j using Fin.lastCases with
      | last => simpa using hout
      | cast k => simpa using hd _ (mem_hiddenLayers_succ_iff.2 ⟨k, rfl⟩)
  rw [hd', mem_reluClass_iff]

/-- **Monotonicity in the width.** Widening every hidden layer keeps a function in the class: the
added units get zero weights. -/
theorem reluClass_mono_width {W W' : ℕ} (hW : W ≤ W') (L d : ℕ) :
    reluClass W L d ⊆ reluClass W' L d := by
  intro f hf
  refine ReLUNetComputes.mono hf rfl ?_ fun i hi => ?_
  · simp
  · obtain ⟨k, rfl⟩ := mem_hiddenLayers_succ_iff.1 hi
    simpa using hW

/-- **Monotonicity in the depth.** For `W ≥ 2`, adding hidden layers keeps a function in the class:
each new layer of width `W` passes the output `t` on as `σ(t) - σ(-t)`. The bound on `W` is needed:
`x ↦ x` lies in `Υ^(1,0)`, but a single rectified unit is constant on a half-line, so it is not in
`Υ^(1,1)`. -/
theorem reluClass_mono_depth {W : ℕ} (hW : 2 ≤ W) {L L' : ℕ} (hL : L ≤ L') (d : ℕ) :
    reluClass W L d ⊆ reluClass W L' d := by
  induction L', hL using Nat.le_induction with
  | base => exact subset_rfl
  | succ L' _ ih =>
    refine ih.trans fun f hf => ?_
    -- Pad the network by a last hidden layer of width `2`, then widen that layer to `W`.
    refine (ReLUNetComputes.pad hf (Nat.succ_ne_zero L')).mono rfl ?_ fun i hi => ?_
    · conv_rhs => rw [show Fin.last (L' + 1 + 1) = Fin.natAdd (L' + 1) (1 : Fin 2) from rfl,
        Fin.append_right]
      simp
    obtain ⟨k, rfl⟩ := mem_hiddenLayers_succ_iff.1 hi
    rcases Fin.eq_castSucc_or_eq_last k with ⟨l, rfl⟩ | rfl
    · conv_lhs => rw [show l.castSucc.castSucc.succ = Fin.castAdd 2 l.succ from rfl,
        Fin.append_left]
      simp [Fin.init]
    · conv_lhs => rw [show (Fin.last L').castSucc.succ = Fin.natAdd (L' + 1) (0 : Fin 2) from rfl,
        Fin.append_right]
      simpa using hW

/-- Constant functions lie in every class `Υ^(W,L)`: every weight vanishes. -/
@[simp]
theorem const_mem_reluClass (W L d : ℕ) (c : ℝ) : (fun _ => c) ∈ reluClass W L d :=
  reluNetComputes_iff_reluNetRealizes.2 (reluNetRealizes_const rfl (by simp) _)

/-- For `W ≥ 2`, affine functions `y ↦ w ⬝ y + a` lie in `Υ^(W,L)`: each hidden layer stores
`σ(t)` and `σ(-t)` for the current value `t`. -/
theorem affine_mem_reluClass {W : ℕ} (hW : 2 ≤ W) (L : ℕ) {d : ℕ} (w : Fin d → ℝ) (a : ℝ) :
    (fun y => w ⬝ᵥ y + a) ∈ reluClass W L d :=
  reluClass_mono_width hW L d (reluNetComputes_affine L w a)

/-- Without hidden layers, `Υ^(W,0)` consists of the affine functions `y ↦ w ⬝ y + a`. -/
theorem mem_reluClass_zero_iff {W d : ℕ} {f : (Fin d → ℝ) → ℝ} :
    f ∈ reluClass W 0 d ↔ ∃ (w : Fin d → ℝ) (a : ℝ), f = fun y => w ⬝ᵥ y + a := by
  rw [mem_reluClass_iff, reluNetComputes_iff_reluNetRealizes, reluNetRealizes_depth_one_iff]
  constructor
  · rintro ⟨-, -, A, b, hf⟩
    exact ⟨A 0, b 0, funext fun y => by simpa [mulVec] using congrFun (hf y) 0⟩
  · rintro ⟨w, a, rfl⟩
    exact ⟨rfl, rfl, Matrix.of fun _ => w, fun _ => a, fun y => by ext; simp [mulVec]⟩

/-- The classes `Υ^(W,L)` are closed under linear combination, at the cost of adding the widths:
the two networks run in parallel and the output layer combines them. -/
theorem reluClass_mul_add_mul_add_const {W₁ W₂ L d : ℕ} {f g : (Fin d → ℝ) → ℝ}
    (hf : f ∈ reluClass W₁ L d) (hg : g ∈ reluClass W₂ L d) (a b c : ℝ) :
    (fun y => a * f y + b * g y + c) ∈ reluClass (W₁ + W₂) L d := by
  refine (mem_reluClass_iff_of_widths ?_ ?_ fun i hi => ?_).2
    (ReLUNetComputes.mul_add_mul_add_const hf hg (Nat.succ_ne_zero L) a b c)
  · simp
  · simp
  · obtain ⟨k, rfl⟩ := mem_hiddenLayers_succ_iff.1 hi
    simp

/-- **Composition.** Composing `f ∈ Υ^(W,L₁)` with `g ∈ Υ^(W,L₂)` on `ℝ` gives a member of
`Υ^(W,L₁ + L₂)`: the output layer of the first network merges with the input layer of the second.
-/
theorem reluClass_comp {W L₁ L₂ d : ℕ} {f : (Fin d → ℝ) → ℝ} {g : (Fin 1 → ℝ) → ℝ}
    (hf : f ∈ reluClass W L₁ d) (hg : g ∈ reluClass W L₂ 1) :
    (fun y => g fun _ => f y) ∈ reluClass W (L₁ + L₂) d := by
  have h := hg.comp (reluNetComputes_iff_reluNetRealizes.1 hf) (Nat.succ_ne_zero L₁)
  rw [mem_reluClass_iff, reluNetComputes_iff_reluNetRealizes]
  refine (reluNetComputes_iff_reluNetRealizes.1 h).congr_widths (by omega) fun i => ?_
  -- Layers `0, …, L₁` come from the first network, the remaining `L₂ + 1` from the second.
  refine Fin.addCases (m := L₁ + 1) (n := L₂ + 1) (fun j => ?_) (fun j => ?_) i
  · rw [Fin.append_left]
    cases j using Fin.cases with
    | zero => rfl
    | succ k =>
      rw [show Fin.cast _ (Fin.castAdd (L₂ + 1) k.succ) = (k.castAdd L₂).castSucc.succ from
        Fin.ext rfl]
      simp [Fin.init]
  · rw [Fin.append_right]
    cases j using Fin.lastCases with
    | last =>
      rw [show Fin.cast _ (Fin.natAdd (L₁ + 1) (Fin.last L₂)) = Fin.last (L₁ + L₂ + 1) from
        Fin.ext (by simp)]
      simp [Fin.tail]
    | cast k =>
      rw [show Fin.cast _ (Fin.natAdd (L₁ + 1) k.castSucc) = (k.natAdd L₁).castSucc.succ from
        Fin.ext (by simp; omega), Fin.cons_succ, Fin.snoc_castSucc]
      simp [Fin.tail]

/-- If all hidden widths are at most `W`, each coordinate of the output belongs to the
scalar class of width `W` and the same depth. The projection merges into the last affine layer. -/
theorem ReLUNetRealizes.apply_mem_reluClass {n m L W : ℕ} {d : Fin (L + 2) → ℕ}
    {g : (Fin n → ℝ) → Fin m → ℝ} (hg : ReLUNetRealizes d g)
    (hd : ∀ i ∈ hiddenLayers (L + 1), d i ≤ W) (j : Fin m) :
    (fun x => g x j) ∈ reluClass W L n := by
  have h := hg.affine_comp (Nat.succ_ne_zero L) (replicateRow (Fin 1) (Pi.single j 1)) 0
  simp only [replicateRow_mulVec_eq_const, single_one_dotProduct, add_zero] at h
  rw [mem_reluClass_iff]
  refine (reluNetComputes_iff_reluNetRealizes.mpr h).mono ?_ ?_ fun i hi => ?_
  · simp [hg.input_width]
  · simp
  · rw [Function.update_of_ne (mem_hiddenLayers.mp hi).2]
    obtain ⟨k, rfl⟩ := mem_hiddenLayers_succ_iff.mp hi
    simpa using hd _ hi

-- The offset e in the first output compensates for shifts of the position in hidden layers.
private theorem exists_reluNetRealizes_three_of_isCompact (L : ℕ) {n : ℕ} {K : Set (Fin n → ℝ)}
    (hK : IsCompact K) (w v : Fin n → ℝ) (a e : ℝ) (t c : Fin L → ℝ) :
    ∃ g : (Fin n → ℝ) → Fin 2 → ℝ,
      ReLUNetRealizes (Fin.cons n (Fin.snoc (fun _ : Fin L => 3) 2) : Fin (L + 2) → ℕ) g ∧
      EqOn g (fun y => ![v ⬝ᵥ y + e, w ⬝ᵥ y + a + ∑ i, c i * max 0 (v ⬝ᵥ y - t i)]) K := by
  induction L generalizing n a e with
  | zero =>
    refine ⟨fun y => ![v ⬝ᵥ y + e, w ⬝ᵥ y + a], reluNetRealizes_depth_one_iff.2
      ⟨rfl, rfl, Matrix.of ![v, w], ![e, a], fun y => ?_⟩, fun y _ => by simp⟩
    ext i
    fin_cases i <;> simp
  | succ L ih =>
    -- Lower bounds `α` for the position `v ⬝ y` and `m` for the linear part `w ⬝ y` on `K`.
    obtain ⟨α, hα⟩ := hK.bddBelow_image (f := fun y => v ⬝ᵥ y) (by fun_prop)
    obtain ⟨m, hm⟩ := hK.bddBelow_image (f := fun y => w ⬝ᵥ y) (by fun_prop)
    let A : Matrix (Fin 3) (Fin n) ℝ := Matrix.of ![v, v, w]
    let b : Fin 3 → ℝ := ![-α, -t 0, -m]
    let h : (Fin n → ℝ) → Fin 3 → ℝ := fun y i => max 0 ((A *ᵥ y) i + b i)
    have hhK : IsCompact (h '' K) := hK.image (by fun_prop)
    obtain ⟨f, hf, hfK⟩ := ih hhK ![0, c 0, 1] ![1, 0, 0] (a + m) (e + α)
      (fun i => t i.succ - α) (fun i => c i.succ)
    refine ⟨f ∘ h, ?_, fun y hy => ?_⟩
    · rw [Fin.snoc_const_succ]
      exact hf.comp_relu_affine (Nat.succ_ne_zero L) A b
    · have hvy : α ≤ v ⬝ᵥ y := hα (mem_image_of_mem _ hy)
      have hwy : m ≤ w ⬝ᵥ y := hm (mem_image_of_mem _ hy)
      have h0 : h y 0 = v ⬝ᵥ y - α := by
        simp [h, A, b, hvy, sub_eq_add_neg]
      have h1 : h y 1 = max 0 (v ⬝ᵥ y - t 0) := by
        simp [h, A, b, sub_eq_add_neg]
      have h2 : h y 2 = w ⬝ᵥ y - m := by
        simp [h, A, b, hwy, sub_eq_add_neg]
      have e₁ : ![0, c 0, 1] ⬝ᵥ h y = c 0 * max 0 (v ⬝ᵥ y - t 0) + (w ⬝ᵥ y - m) := by
        rw [dotProduct, Fin.sum_univ_three, h0, h1, h2]
        simp
      have e₂ : ![1, 0, 0] ⬝ᵥ h y = v ⬝ᵥ y - α := by
        rw [dotProduct, Fin.sum_univ_three, h0, h1, h2]
        simp
      rw [Function.comp_apply, hfK (mem_image_of_mem h hy)]
      dsimp only
      rw [e₁, e₂, Fin.sum_univ_succ]
      simp only [sub_sub_sub_cancel_right]
      ring_nf

/-- On a bounded set a network with `L` hidden layers of width three returns both the
position `v ⬝ y` and an affine function plus `L` rectified units in direction `v`. -/
theorem exists_reluNetRealizes_three_eqOn_add_sum_mul_max_zero {n L : ℕ} {K : Set (Fin n → ℝ)}
    (hK : Bornology.IsBounded K) (w v : Fin n → ℝ) (a : ℝ) (t c : Fin L → ℝ) :
    ∃ g : (Fin n → ℝ) → Fin 2 → ℝ,
      ReLUNetRealizes (fun i : Fin (L + 2) =>
        if i = 0 then n else if i = Fin.last (L + 1) then 2 else 3) g ∧
      EqOn g (fun y => ![v ⬝ᵥ y, w ⬝ᵥ y + a + ∑ i, c i * max 0 (v ⬝ᵥ y - t i)]) K := by
  obtain ⟨g, hg, he⟩ := exists_reluNetRealizes_three_of_isCompact L hK.isCompact_closure w v a 0 t c
  refine ⟨g, hg.congr_widths rfl ?_, by simpa only [add_zero] using he.mono subset_closure⟩
  intro i
  cases i using Fin.cases with
  | zero => simp
  | succ j => cases j using Fin.lastCases <;> simp [← Fin.succ_last]

/-- **Affine functions plus units in one direction in `Υ^(3,L)`.** On a bounded set `K ⊆ ℝⁿ`, an
affine function `y ↦ w ⬝ y + a` plus `L` rectified units `cᵢ σ(v ⬝ y - tᵢ)` with a common direction
`v` agrees with a function computed by a ReLU network with `L` hidden layers of width `3`. -/
theorem exists_mem_reluClass_three_eqOn_add_sum_mul_max_zero {n L : ℕ} {K : Set (Fin n → ℝ)}
    (hK : Bornology.IsBounded K) (w v : Fin n → ℝ) (a : ℝ) (t c : Fin L → ℝ) :
    ∃ f ∈ reluClass 3 L n,
      EqOn f (fun y => w ⬝ᵥ y + a + ∑ i, c i * max 0 (v ⬝ᵥ y - t i)) K := by
  obtain ⟨g, hg, he⟩ := exists_reluNetRealizes_three_eqOn_add_sum_mul_max_zero hK w v a t c
  refine ⟨_, hg.apply_mem_reluClass ?_ 1, fun y hy => by simp [he hy]⟩
  intro i hi
  obtain ⟨hi₀, hi₁⟩ := mem_hiddenLayers.mp hi
  simp [hi₀, hi₁]

/-- **Continuous piecewise linear functions in `Υ^(3,L)`** (DeVore, Hanin and Petrova,
Proposition 3.9). On a bounded set `K ⊆ ℝ`, a continuous function `g : ℝ → ℝ` that is affine off a
finite set of at most `L` points agrees with a function computed by a ReLU network with `L` hidden
layers of width `3`. -/
theorem AffineOffFinset.exists_mem_reluClass_three_eqOn {g : ℝ → ℝ} {s : Finset ℝ}
    (hg : AffineOffFinset g s) (hc : Continuous g) {L : ℕ} (hs : s.card ≤ L) {K : Set ℝ}
    (hK : Bornology.IsBounded K) :
    ∃ f ∈ reluClass 3 L 1, EqOn (fun x => f fun _ => x) g K := by
  obtain ⟨c, e, k, hgk⟩ := hg.exists_eq_mul_add_add_sum_mul_max_zero hc
  -- Place the breakpoints `p ∈ s` at the indices `φ p` and give the remaining units weight zero.
  let φ : s → Fin L := Fin.castLE hs ∘ s.equivFin
  have hφ : Function.Injective φ := (Fin.castLE_injective hs).comp s.equivFin.injective
  let k' : Fin L → ℝ := Function.extend φ (fun p => k p) 0
  let t' : Fin L → ℝ := Function.extend φ (fun p => -(p : ℝ)) 0
  have hK' : Bornology.IsBounded ((fun x : ℝ => fun _ : Fin 1 => x) '' K) :=
    Bornology.forall_isBounded_image_eval_iff.1 fun _ => by simpa [image_image] using hK
  obtain ⟨f, hf, hfK⟩ := exists_mem_reluClass_three_eqOn_add_sum_mul_max_zero hK'
    (fun _ => c) (fun _ => -1) e t' k'
  refine ⟨f, hf, fun x hx => ?_⟩
  have hd (u : ℝ) : (fun _ : Fin 1 => u) ⬝ᵥ (fun _ => x) = u * x := by simp [dotProduct]
  dsimp only
  rw [hfK (mem_image_of_mem _ hx), hgk x]
  dsimp only
  rw [hd, hd, ← Finset.sum_coe_sort s]
  congr 1
  refine (Finset.sum_of_injOn φ hφ.injOn (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))
    (fun i _ hi => ?_) fun p _ => ?_).symm
  · rw [Finset.coe_univ, image_univ] at hi
    simp [k', Function.extend_apply' _ _ _ fun ⟨p, hp⟩ => hi ⟨p, hp⟩]
  · simp only [k', t', hφ.extend_apply]
    congr 2
    ring

end TauCeti
