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

* `TauCeti.reluClass_mono_width`, `TauCeti.reluClass_mono_depth`: `Υ^(W,L)` grows with the width,
  and with the depth once `W ≥ 2`.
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

/-- **Monotonicity in the width.** Widening every hidden layer keeps a function in the class: the
added units get zero weights. -/
theorem reluClass_mono_width {W W' : ℕ} (hW : W ≤ W') (L d : ℕ) :
    reluClass W L d ⊆ reluClass W' L d := by
  intro f hf
  refine ReLUNetComputes.mono hf rfl ?_ fun i hi => ?_
  · simp
  · obtain ⟨hi₀, hi₁⟩ := mem_hiddenLayers.1 hi
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 hi₀
    obtain ⟨k, rfl⟩ := Fin.exists_castSucc_eq.2 fun hj : j = Fin.last L => hi₁ (by
      rw [hj, Fin.succ_last])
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
    have hp := ReLUNetComputes.pad hf (Nat.succ_ne_zero L')
    have h21 : (![2, 1] : Fin 2 → ℕ) = Fin.snoc ![2] 1 := by
      funext i
      fin_cases i <;> rfl
    rw [Fin.cons_snoc_eq_snoc_cons, Fin.init_snoc, h21, Fin.append_snoc, Fin.append_right_eq_snoc,
      ← Fin.cons_snoc_eq_snoc_cons, ← Fin.cons_snoc_eq_snoc_cons] at hp
    refine hp.mono rfl ?_ fun i hi => ?_
    · rw [← Fin.succ_last, Fin.cons_succ, Fin.cons_succ, Fin.snoc_last, Fin.snoc_last]
    obtain ⟨hi₀, hi₁⟩ := mem_hiddenLayers.1 hi
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 hi₀
    obtain ⟨k, rfl⟩ := Fin.exists_castSucc_eq.2 fun hj : j = Fin.last (L' + 1) => hi₁ (by
      rw [hj, Fin.succ_last])
    rcases Fin.eq_castSucc_or_eq_last k with ⟨l, rfl⟩ | rfl <;> simp [hW]

/-- The widths of `Υ^(W,L+1)` begin with a hidden layer of width `W`, followed by the widths of
`Υ^(W,L)` without their input width. -/
private theorem snoc_const_succ (W L : ℕ) :
    (Fin.snoc (fun _ : Fin (L + 1) => W) 1 : Fin (L + 2) → ℕ) =
      Fin.cons W (Fin.snoc (fun _ : Fin L => W) 1) := by
  rw [Fin.cons_snoc_eq_snoc_cons]
  congr 1
  funext i
  exact Fin.cases rfl (fun _ => rfl) i

/-- The construction behind `exists_mem_reluClass_three_eqOn_add_sum_mul_max_zero`, on a compact
set: by induction on `L`, the first hidden layer computes the shifted position, the first unit and
the shifted affine part, and the remaining `L` layers treat the resulting points of `ℝ³`. -/
private theorem exists_mem_reluClass_three_of_isCompact (L : ℕ) {n : ℕ} {K : Set (Fin n → ℝ)}
    (hK : IsCompact K) (w v : Fin n → ℝ) (a : ℝ) (t c : Fin L → ℝ) :
    ∃ f ∈ reluClass 3 L n,
      EqOn f (fun y => w ⬝ᵥ y + a + ∑ i, c i * max 0 (v ⬝ᵥ y - t i)) K := by
  induction L generalizing n a with
  | zero =>
    refine ⟨fun y => w ⬝ᵥ y + a, ?_, fun y _ => by simp⟩
    have hw : (fun _ : Fin 0 => (3 : ℕ)) = fun _ => 2 := funext fun i => i.elim0
    rw [mem_reluClass_iff, hw]
    exact reluNetComputes_affine 0 w a
  | succ L ih =>
    -- Lower bounds `α` for the position `v ⬝ y` and `m` for the linear part `w ⬝ y` on `K`.
    obtain ⟨α, hα⟩ := hK.bddBelow_image (f := fun y => v ⬝ᵥ y) (by fun_prop)
    obtain ⟨m, hm⟩ := hK.bddBelow_image (f := fun y => w ⬝ᵥ y) (by fun_prop)
    let A : Matrix (Fin 3) (Fin n) ℝ := Matrix.of ![v, v, w]
    let b : Fin 3 → ℝ := ![-α, -t 0, -m]
    let h : (Fin n → ℝ) → Fin 3 → ℝ := fun y i => max 0 ((A *ᵥ y) i + b i)
    have hhK : IsCompact (h '' K) := hK.image (by fun_prop)
    obtain ⟨f, hf, hfK⟩ := ih hhK ![0, c 0, 1] ![1, 0, 0] (a + m)
      (fun i => t i.succ - α) (fun i => c i.succ)
    refine ⟨f ∘ h, ?_, fun y hy => ?_⟩
    · rw [mem_reluClass_iff, reluNetComputes_iff_reluNetRealizes, snoc_const_succ]
      exact (reluNetComputes_iff_reluNetRealizes.1 hf).comp_relu_affine (Nat.succ_ne_zero L) A b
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
      ring

/-- **Affine functions plus units in one direction in `Υ^(3,L)`.** On a bounded set `K ⊆ ℝⁿ`, an
affine function `y ↦ w ⬝ y + a` plus `L` rectified units `cᵢ σ(v ⬝ y - tᵢ)` with a common direction
`v` agrees with a function computed by a ReLU network with `L` hidden layers of width `3`. -/
theorem exists_mem_reluClass_three_eqOn_add_sum_mul_max_zero {n L : ℕ} {K : Set (Fin n → ℝ)}
    (hK : Bornology.IsBounded K) (w v : Fin n → ℝ) (a : ℝ) (t c : Fin L → ℝ) :
    ∃ f ∈ reluClass 3 L n,
      EqOn f (fun y => w ⬝ᵥ y + a + ∑ i, c i * max 0 (v ⬝ᵥ y - t i)) K := by
  obtain ⟨f, hf, hfK⟩ := exists_mem_reluClass_three_of_isCompact L hK.isCompact_closure w v a t c
  exact ⟨f, hf, hfK.mono subset_closure⟩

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
    ((hK.isCompact_closure.image (f := fun x : ℝ => fun _ : Fin 1 => x) (by fun_prop)).isBounded
      ).subset (image_mono subset_closure)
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
