/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.NeuralNetwork.ReLU.Basic
import TauCeti.Geometry.Neuromanifold.MLP.Append
import TauCeti.Geometry.Neuromanifold.MLP.Composition
import TauCeti.Geometry.Neuromanifold.MLP.Congr

/-!
# Composition and depth padding for ReLU networks

Merging the affine output layer of a depth-`(L₁ + 1)` ReLU network with the affine input layer of
a depth-`(L₂ + 1)` ReLU network yields a depth-`(L₁ + L₂ + 1)` ReLU network realizing the
composite (`ReLUNetRealizes.comp`, `ReLUNetComputes.comp`) with widths `compWidths`.

Composing with the depth-2 identity network `ReLUNetRealizes.id_depth_two` appends a `2 * m`-unit
hidden layer (two units in the scalar case) without changing the realized function
(`ReLUNetRealizes.pad`, `ReLUNetComputes.pad`), showing that every continuous affine functional
and every ReLU-computable scalar function is computed at every larger depth
(`exists_reluNetComputes_of_continuousAffineMap`, `exists_reluNetComputes_of_le`).

## References

* Raman Arora, Amitabh Basu, Poorya Mianjy, and Anirbit Mukherjee, *Understanding deep neural
  networks with rectified linear units*, ICLR 2018;
  [arXiv:1611.01491v6](https://arxiv.org/abs/1611.01491v6), Theorem 2.1 and Appendix D.
* Christoph Hertrich, Amitabh Basu, Marco Di Summa, and Martin Skutella, *Towards lower bounds on
  the depth of ReLU neural networks*, Discrete & Computational Geometry (2024);
  [arXiv:2105.14835v5](https://arxiv.org/abs/2105.14835v5), §2 and Figure 1.
-/

public section

open Matrix

namespace TauCeti

open Neuromanifold

/-! ### Composition -/

/-- The width tuple obtained by merging the output affine layer of a depth-`(L₁ + 1)` network
with the input affine layer of a depth-`(L₂ + 1)` network, producing depth `L₁ + L₂ + 1`. -/
def compWidths {L₁ L₂ : ℕ} (d₁ : Fin (L₁ + 2) → ℕ) (d₂ : Fin (L₂ + 2) → ℕ) :
    Fin (L₁ + L₂ + 2) → ℕ :=
  Fin.append (Fin.init d₁) (Fin.tail d₂) ∘ Fin.cast (by omega)

/-- `compWidths d₁ d₂` is the concatenation of `Fin.init d₁` and `Fin.tail d₂`, reindexed to
`Fin (L₁ + L₂ + 2)`. -/
theorem compWidths_def {L₁ L₂ : ℕ} (d₁ : Fin (L₁ + 2) → ℕ) (d₂ : Fin (L₂ + 2) → ℕ) :
    compWidths d₁ d₂ = Fin.append (Fin.init d₁) (Fin.tail d₂) ∘ Fin.cast (by omega) := (rfl)

/-- On indices `i : Fin (L₁ + 1)` below the merge layer, `compWidths` agrees with `d₁`. -/
@[simp]
theorem compWidths_left {L₁ L₂ : ℕ} (d₁ : Fin (L₁ + 2) → ℕ)
    (d₂ : Fin (L₂ + 2) → ℕ) (i : Fin (L₁ + 1)) :
    compWidths d₁ d₂ ⟨i.val, by omega⟩ = d₁ i.castSucc := by
  change Fin.append (Fin.init d₁) (Fin.tail d₂) (Fin.castAdd (L₂ + 1) i) = Fin.init d₁ i
  exact Fin.append_left (Fin.init d₁) (Fin.tail d₂) i

/-- On shifted indices `L₁ + 1 + i` above the merge layer, `compWidths` agrees with `d₂ i.succ`. -/
@[simp]
theorem compWidths_right {L₁ L₂ : ℕ} (d₁ : Fin (L₁ + 2) → ℕ)
    (d₂ : Fin (L₂ + 2) → ℕ) (i : Fin (L₂ + 1)) :
    compWidths d₁ d₂ ⟨L₁ + 1 + i.val, by omega⟩ = d₂ i.succ := by
  change Fin.append (Fin.init d₁) (Fin.tail d₂) (Fin.natAdd (L₁ + 1) i) = Fin.tail d₂ i
  exact Fin.append_right (Fin.init d₁) (Fin.tail d₂) i

/-- On indices `i` with `i.val ≤ L₁`, `compWidths d₁ d₂ i` agrees with `d₁`. -/
theorem compWidths_of_le {L₁ L₂ : ℕ} (d₁ : Fin (L₁ + 2) → ℕ)
    (d₂ : Fin (L₂ + 2) → ℕ) {i : Fin (L₁ + L₂ + 2)} (hi : i.val ≤ L₁) :
    compWidths d₁ d₂ i = d₁ ⟨i.val, by omega⟩ :=
  compWidths_left d₁ d₂ ⟨i.val, by omega⟩

/-- On indices `i` with `L₁ < i.val`, `compWidths d₁ d₂ i` agrees with `d₂` shifted by `L₁`. -/
theorem compWidths_of_lt {L₁ L₂ : ℕ} (d₁ : Fin (L₁ + 2) → ℕ)
    (d₂ : Fin (L₂ + 2) → ℕ) {i : Fin (L₁ + L₂ + 2)} (hi : L₁ < i.val) :
    compWidths d₁ d₂ i = d₂ ⟨i.val - L₁, by omega⟩ := by
  have hi_eq : i = ⟨L₁ + 1 + (i.val - (L₁ + 1)), by omega⟩ := Fin.ext (by simp; omega)
  exact (congrArg (compWidths d₁ d₂) hi_eq).trans <|
    (compWidths_right d₁ d₂ ⟨i.val - (L₁ + 1), by omega⟩).trans
      (congrArg d₂ (Fin.ext (by simp; omega)))

/-- The input width of `compWidths d₁ d₂` is `d₁ 0`. -/
@[simp]
theorem compWidths_zero {L₁ L₂ : ℕ} (d₁ : Fin (L₁ + 2) → ℕ)
    (d₂ : Fin (L₂ + 2) → ℕ) :
    compWidths d₁ d₂ 0 = d₁ 0 :=
  compWidths_left d₁ d₂ 0

/-- The output width of `compWidths d₁ d₂` is `d₂ (Fin.last (L₂ + 1))`. -/
@[simp]
theorem compWidths_last {L₁ L₂ : ℕ} (d₁ : Fin (L₁ + 2) → ℕ)
    (d₂ : Fin (L₂ + 2) → ℕ) :
    compWidths d₁ d₂ (Fin.last (L₁ + L₂ + 1)) = d₂ (Fin.last (L₂ + 1)) := by
  have hlast : Fin.last (L₁ + L₂ + 1) = ⟨L₁ + 1 + (Fin.last L₂).val, by omega⟩ :=
    Fin.ext (by simp; omega)
  rw [hlast]
  exact compWidths_right d₁ d₂ (Fin.last L₂)

private def reluConsParams {L : ℕ} (d : Fin (L + 2) → ℕ) {d' : Fin (L + 1) → ℕ}
    (ht : Fin.tail d = d')
    (θ₀ : Matrix (Fin ((reluSpec d).width 1)) (Fin ((reluSpec d).width 0)) ℝ ×
      (Fin ((reluSpec d).width 1) → ℝ))
    (θ' : (reluSpec d').Parameters) : (reluSpec d).Parameters :=
  Fin.cons θ₀
    (cast (congrArg MLPSpec.Parameters ((tail_reluSpec d).trans (congrArg reluSpec ht)).symm) θ')

private theorem reluSpec_cons_realize {L : ℕ} (d : Fin (L + 2) → ℕ) {d' : Fin (L + 1) → ℕ}
    (ht : Fin.tail d = d')
    (θ₀ : Matrix (Fin ((reluSpec d).width 1)) (Fin ((reluSpec d).width 0)) ℝ ×
      (Fin ((reluSpec d).width 1) → ℝ))
    (θ' : (reluSpec d').Parameters)
    (x : Fin ((reluSpec d).width 0) → ℝ)
    (j : Fin ((reluSpec d).width (Fin.last (L + 1)))) :
    (reluSpec d).realize (reluConsParams d ht θ₀ θ') x j =
      (reluSpec d').realize θ'
        (fun i => Neuromanifold.activation ((reluSpec d).layerActivation 0) ()
          (Neuromanifold.dense θ₀ x) (Fin.cast (congrArg (· 0) ht.symm) i))
        (Fin.cast (congrArg (fun f => f (Fin.last L)) ht) j) := by
  have htail : reluSpec d' = (reluSpec d).tail :=
    ((tail_reluSpec d).trans (congrArg reluSpec ht)).symm
  have hreal := congrFun (congrFun (MLPSpec.realize_cons (reluSpec d) θ₀
    (cast (congrArg MLPSpec.Parameters htail) θ')) x) j
  have hcast := MLPSpec.realize_cast htail θ'
    (Neuromanifold.activation ((reluSpec d).layerActivation 0) () (Neuromanifold.dense θ₀ x)) j
  exact (hreal.trans hcast).trans (congrArg₂ ((reluSpec d').realize θ')
    (funext fun _ => congrArg _ (Fin.ext rfl)) (Fin.ext rfl))

private theorem reluNetRealizes_comp_one {n m p L₂ : ℕ}
    {d₁ : Fin 2 → ℕ} {d₂ : Fin (L₂ + 2) → ℕ}
    {g : (Fin n → ℝ) → (Fin m → ℝ)} {h : (Fin m → ℝ) → (Fin p → ℝ)}
    (hg : ReLUNetRealizes d₁ g) (hh : ReLUNetRealizes d₂ h) :
    ReLUNetRealizes (fun i : Fin (L₂ + 2) => if i = 0 then d₁ 0 else d₂ i) (h ∘ g) := by
  obtain ⟨h0₁, hm₁, θ₁, hθ₁⟩ := reluNetRealizes_iff.mp hg
  obtain ⟨hm₂, hp₂, θ₂, hθ₂⟩ := reluNetRealizes_iff.mp hh
  let d : Fin (L₂ + 2) → ℕ := fun i => if i = 0 then d₁ 0 else d₂ i
  have hd0 : d 0 = n := by simpa [d] using h0₁
  have hd0_w : (reluSpec d).width 0 = n := hd0
  have hdL : d (Fin.last (L₂ + 1)) = p := by simpa [d, Fin.succ_ne_zero] using hp₂
  have ht : Fin.tail d = Fin.tail d₂ := funext fun i => by simp [Fin.tail, d, Fin.succ_ne_zero]
  have h0₁' : (reluSpec d₁).width (0 : Fin 1).castSucc = n := h0₁
  have hm₁' : (reluSpec d₁).width (0 : Fin 1).succ = m := hm₁
  have hm₂' : (reluSpec d₂).width (0 : Fin (L₂ + 1)).castSucc = m := hm₂
  have hd1' : (reluSpec d).width 1 = (reluSpec d₂).width (0 : Fin (L₂ + 1)).succ := by simp [d]
  have hd0' : (reluSpec d).width 0 = (reluSpec d₁).width (0 : Fin 1).castSucc := rfl
  let W₂' := (θ₂ 0).1.submatrix (finCongr hd1') (finCongr hm₂').symm
  let W₁' := (θ₁ 0).1.submatrix (finCongr hm₁').symm (finCongr hd0')
  let θ₀ :=
    (W₂' * W₁', W₂' *ᵥ ((θ₁ 0).2 ∘ (finCongr hm₁').symm) + (θ₂ 0).2 ∘ finCongr hd1')
  let θ₂_tail := cast (congrArg MLPSpec.Parameters (tail_reluSpec d₂)) (Fin.tail θ₂)
  refine reluNetRealizes_iff.mpr ⟨hd0, hdL, reluConsParams d ht θ₀ θ₂_tail, fun x j => ?_⟩
  have hlayer1 : (θ₁ 0).1 *ᵥ (fun i => x (Fin.cast h0₁' i)) + (θ₁ 0).2 =
      fun k => g x (Fin.cast hm₁' k) := funext fun k => by
    have h1 := hθ₁ x (Fin.cast hm₁' k); rw [MLPSpec.realize_depth_one] at h1; exact h1
  have hdense : Neuromanifold.dense θ₀ (fun i => x (Fin.cast hd0_w i)) =
      Neuromanifold.dense (θ₂ 0) (fun u => g x (Fin.cast hm₂' u)) ∘ finCongr hd1' := by
    rw [Neuromanifold.dense_apply, Neuromanifold.dense_apply]; dsimp only [θ₀, W₂', W₁']
    rw [← Matrix.mulVec_mulVec,
      Matrix.submatrix_mulVec_equiv (θ₁ 0).1 _ (finCongr hm₁').symm _]
    have hx : (fun i => x (Fin.cast hd0_w i)) ∘ (finCongr hd0').symm = _ := rfl
    rw [hx, ← add_assoc, ← Matrix.mulVec_add]
    change W₂' *ᵥ (((θ₁ 0).1 *ᵥ (fun i => x (Fin.cast h0₁' i)) + (θ₁ 0).2) ∘
      (finCongr hm₁').symm) + (θ₂ 0).2 ∘ finCongr hd1' = _
    rw [hlayer1, Matrix.submatrix_mulVec_equiv]; rfl
  have hreal := reluSpec_cons_realize d ht θ₀ θ₂_tail (fun i => x (Fin.cast hd0_w i))
    (Fin.cast hdL.symm j)
  have hcast₂ := MLPSpec.realize_cast (tail_reluSpec d₂) (Fin.tail θ₂)
    (fun i => Neuromanifold.activation ((reluSpec d).layerActivation 0) ()
      (Neuromanifold.dense θ₀ fun i => x (Fin.cast hd0_w i))
      (Fin.cast (congrArg (· 0) ht.symm) i))
    (Fin.cast (congrArg (fun f => f (Fin.last L₂)) ht) (Fin.cast hdL.symm j))
  have hreal₂ := congrFun (congrFun (MLPSpec.realize_eq_tail_comp (reluSpec d₂) θ₂)
    (fun u => g x (Fin.cast hm₂' u))) (Fin.cast hp₂.symm j)
  dsimp only [Function.comp_def] at hreal₂; refine (hreal.trans hcast₂).trans (Eq.trans ?_
    (hreal₂.symm.trans (hθ₂ (g x) j)))
  refine congrArg₂ ((reluSpec d₂).tail.realize (Fin.tail θ₂)) (funext fun u => ?_) (Fin.ext rfl)
  simp only [Function.comp_apply, hdense, Neuromanifold.activation_apply,
    layerActivation_reluSpec_eq d d₂ (i₁ := 0) (i₂ := 0) Iff.rfl]
  exact congrArg ((reluSpec d₂).layerActivation 0)
    (congrArg (Neuromanifold.dense (θ₂ 0) fun u => g x (Fin.cast hm₂' u)) (Fin.ext rfl))

private theorem compWidths_eq_append {L₁ L₂ : ℕ}
    (d₁ : Fin ((L₁ + 1) + 2) → ℕ) (d₂ : Fin (L₂ + 2) → ℕ) :
    let C : MLPSpec ℝ (L₁ + 1 + (0 + 1)) := reluSpec d₁
    let B : MLPSpec ℝ (L₂ + 1) :=
      reluSpec (fun i : Fin (L₂ + 2) => if i = 0 then C.upperLayers.width 0 else d₂ i)
    let D := C.lowerLayers.append B (max 0 ·)
    D = reluSpec D.width ∧
      ∀ i : Fin (L₁ + 1 + (L₂ + 1) + 1),
        D.width i = compWidths d₁ d₂ (Fin.cast (by omega) i) := by
  intro C B D
  constructor
  · refine MLPSpec.ext rfl (funext fun j =>
      Fin.addCases (m := L₁ + 1) (n := L₂) (fun j => ?_) (fun j => ?_) j)
    · induction j using Fin.lastCases <;> simp [D, C]
    · simp [D, B]
  · intro i
    refine Fin.addCases (m := L₁ + 1) (n := L₂ + 2) (fun i => ?_) (fun i => ?_) i
    · rw [MLPSpec.append_width_castAdd, MLPSpec.lowerLayers_width, compWidths_of_le _ _ (by simp)]
      exact congrArg d₁ (Fin.ext (by simp))
    · rw [MLPSpec.append_width_natAdd]
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨k, rfl⟩
      · simp [B, compWidths_of_le]; rfl
      · simp only [B, reluSpec_width, Fin.succ_ne_zero, ↓reduceIte]
        rw [compWidths_of_lt _ _ (by simp)]
        exact congrArg d₂ (Fin.ext (by simp))

private theorem reluNetRealizes_comp_succ {n m p L₁ L₂ : ℕ}
    {d₁ : Fin ((L₁ + 1) + 2) → ℕ} {d₂ : Fin (L₂ + 2) → ℕ}
    {g : (Fin n → ℝ) → (Fin m → ℝ)} {h : (Fin m → ℝ) → (Fin p → ℝ)}
    (hg : ReLUNetRealizes d₁ g) (hh : ReLUNetRealizes d₂ h) :
    ReLUNetRealizes (compWidths d₁ d₂) (h ∘ g) := by
  let C : MLPSpec ℝ (L₁ + 1 + (0 + 1)) := reluSpec d₁
  obtain ⟨h0₁, hm₁, θ₁, hθ₁⟩ := reluNetRealizes_iff.mp hg
  let θ_low := (C.splitParameters θ₁).1
  let θ_up := (C.splitParameters θ₁).2
  have hup : C.upperLayers = reluSpec C.upperLayers.width :=
    MLPSpec.ext rfl (funext fun j => Fin.elim0 j)
  let g_up : (Fin (C.upperLayers.width 0) → ℝ) → (Fin m → ℝ) :=
    fun v j => C.upperLayers.realize θ_up v (Fin.cast hm₁.symm j)
  have hg_up : ReLUNetRealizes C.upperLayers.width g_up :=
    reluNetRealizes_iff.mpr ⟨rfl, hm₁, cast (congrArg MLPSpec.Parameters hup) θ_up,
      fun v j => by rw [MLPSpec.realize_cast hup]; rfl⟩
  obtain ⟨h0', hp', θ_up', hθ_up'⟩ := reluNetRealizes_iff.mp (reluNetRealizes_comp_one hg_up hh)
  let B : MLPSpec ℝ (L₂ + 1) :=
    reluSpec (fun i : Fin (L₂ + 2) => if i = 0 then C.upperLayers.width 0 else d₂ i)
  have hmatch : C.lowerLayers.width (Fin.last (L₁ + 1)) = B.width 0 := rfl
  let D := C.lowerLayers.append B (max 0 ·)
  obtain ⟨hD, hDw⟩ := compWidths_eq_append d₁ d₂
  let θ := cast (congrArg MLPSpec.Parameters hD)
    ((C.lowerLayers.appendParameterEquiv B (max 0 ·) hmatch).symm (θ_low, θ_up'))
  have hD0 : D.width 0 = n := (MLPSpec.append_width_zero C.lowerLayers B _).trans h0₁
  have hDL : D.width (Fin.last (L₁ + 1 + (L₂ + 1))) = p :=
    (MLPSpec.append_width_last C.lowerLayers B _).trans hp'
  refine (reluNetRealizes_iff.mpr ⟨hD0, hDL, θ, fun x j => ?_⟩).congr_depth (by omega) hDw
  rw [MLPSpec.realize_cast hD, MLPSpec.realize_appendParameterEquiv_symm]
  let u : Fin (B.width 0) → ℝ := fun i =>
    max 0 (C.lowerLayers.realize θ_low (fun k => x (Fin.cast h0₁ k)) (Fin.cast hmatch.symm i))
  have hg_eq : g_up u = g x := funext fun k => by
    have hsplit := congrFun (congrFun (C.realize_splitParameters_symm θ_low θ_up)
      (fun i => x (Fin.cast h0₁ i))) (Fin.cast hm₁.symm k)
    rw [C.splitParameters.symm_apply_apply θ₁] at hsplit
    refine (congrArg₂ (C.upperLayers.realize θ_up) (funext fun i => ?_) rfl).trans
      (hsplit.symm.trans (hθ₁ x k))
    dsimp only [u, Function.comp_apply, Pi.map]
    rw [C.junctionActivation_def]
    exact congrArg (max 0) (congrArg (C.lowerLayers.realize θ_low _) (Fin.ext rfl))
  dsimp only [Function.comp_apply]
  rw [← hg_eq]
  refine (congrArg₂ (B.realize θ_up') (funext fun i => ?_) (Fin.ext rfl)).trans (hθ_up' u j)
  exact congrArg (max 0) (congrArg₂ (C.lowerLayers.realize θ_low)
    (funext fun k => congrArg x (Fin.ext rfl)) (Fin.ext rfl))

/-- Merging the affine output layer of a depth-`(L₁ + 1)` network realizing `g` with the affine
input layer of a depth-`(L₂ + 1)` network realizing `h` gives a depth-`(L₁ + L₂ + 1)` network
realizing `h ∘ g`. -/
theorem ReLUNetRealizes.comp {n m p L₁ L₂ : ℕ}
    {d₁ : Fin (L₁ + 2) → ℕ} {d₂ : Fin (L₂ + 2) → ℕ}
    {g : (Fin n → ℝ) → (Fin m → ℝ)} {h : (Fin m → ℝ) → (Fin p → ℝ)}
    (hg : ReLUNetRealizes d₁ g) (hh : ReLUNetRealizes d₂ h) :
    ReLUNetRealizes (compWidths d₁ d₂) (h ∘ g) := by
  cases L₁ with
  | zero =>
    refine (reluNetRealizes_comp_one hg hh).congr_depth (by omega) fun i => ?_
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨k, rfl⟩
    · simp [compWidths_of_le]
    · simp only [Fin.succ_ne_zero, ↓reduceIte]
      rw [compWidths_of_lt _ _ (by simp)]
      exact congrArg d₂ (Fin.ext (by simp))
  | succ L₁ => exact reluNetRealizes_comp_succ hg hh

/-- Merging a depth-`(L₁ + 1)` network realizing `g : ℝⁿ → ℝᵐ` with a depth-`(L₂ + 1)`
network computing `h : ℝᵐ → ℝ` yields a depth-`(L₁ + L₂ + 1)` network computing
`h ∘ g`. -/
theorem ReLUNetComputes.comp {n m L₁ L₂ : ℕ}
    {d₁ : Fin (L₁ + 2) → ℕ} {d₂ : Fin (L₂ + 2) → ℕ}
    {g : (Fin n → ℝ) → (Fin m → ℝ)} {h : (Fin m → ℝ) → ℝ}
    (hg : ReLUNetRealizes d₁ g) (hh : ReLUNetComputes d₂ h) :
    ReLUNetComputes (compWidths d₁ d₂) (h ∘ g) :=
  reluNetComputes_iff_reluNetRealizes.mpr
    (hg.comp (reluNetComputes_iff_reluNetRealizes.mp hh))

/-! ### Depth padding -/

/-- Appending the depth-2 identity network `![m, 2 * m, m]` preserves realization, increasing
depth by one. -/
theorem ReLUNetRealizes.pad {n m L : ℕ} {d : Fin (L + 2) → ℕ}
    {f : (Fin n → ℝ) → (Fin m → ℝ)} (hf : ReLUNetRealizes d f) :
    ReLUNetRealizes (compWidths d ![m, 2 * m, m]) f :=
  hf.comp (ReLUNetRealizes.id_depth_two m)

/-- Appending the scalar depth-2 identity network `![1, 2, 1]` preserves computation, increasing
depth by one. -/
theorem ReLUNetComputes.pad {n L : ℕ} {d : Fin (L + 2) → ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf : ReLUNetComputes d f) :
    ReLUNetComputes (compWidths d ![1, 2, 1]) f :=
  reluNetComputes_iff_reluNetRealizes.mpr
    (reluNetComputes_iff_reluNetRealizes.mp hf).pad

private theorem ReLUNetComputes.pad_pos {n L : ℕ} (hL : 1 ≤ L) {d : Fin (L + 1) → ℕ}
    {f : (Fin n → ℝ) → ℝ} (hf : ReLUNetComputes d f) :
    ∃ d' : Fin (L + 2) → ℕ, ReLUNetComputes d' f := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hL)
  subst hm
  exact ⟨_, hf.pad⟩

private theorem exists_reluNetComputes_of_le_pos {n L₁ L₂ : ℕ} (hL₁ : 1 ≤ L₁) (hL : L₁ ≤ L₂)
    {d₁ : Fin (L₁ + 1) → ℕ} {f : (Fin n → ℝ) → ℝ} (hf : ReLUNetComputes d₁ f) :
    ∃ d₂ : Fin (L₂ + 1) → ℕ, ReLUNetComputes d₂ f := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hL
  induction k with
  | zero => exact ⟨d₁, hf⟩
  | succ k ih =>
    obtain ⟨d, hd⟩ := ih (by omega)
    rw [← Nat.add_assoc]
    exact hd.pad_pos (by omega)

/-- Every continuous affine functional `(Fin n → ℝ) →ᴬ[ℝ] ℝ` is computed by a ReLU
network of every positive depth `L ≥ 1`. -/
theorem exists_reluNetComputes_of_continuousAffineMap {n L : ℕ} (hL : 1 ≤ L)
    (A : (Fin n → ℝ) →ᴬ[ℝ] ℝ) :
    ∃ d : Fin (L + 1) → ℕ, ReLUNetComputes d A :=
  exists_reluNetComputes_of_le_pos (le_refl 1) hL (ReLUNetComputes.of_continuousAffineMap A)

/-- A scalar function computed at depth `L₁` is computed at every depth `L₂ ≥ L₁`. -/
theorem exists_reluNetComputes_of_le {n L₁ L₂ : ℕ} (hL : L₁ ≤ L₂)
    {d₁ : Fin (L₁ + 1) → ℕ} {f : (Fin n → ℝ) → ℝ} (hf : ReLUNetComputes d₁ f) :
    ∃ d₂ : Fin (L₂ + 1) → ℕ, ReLUNetComputes d₂ f := by
  rcases Nat.eq_zero_or_pos L₁ with rfl | hL₁
  · rcases Nat.eq_zero_or_pos L₂ with rfl | hL₂
    · exact ⟨d₁, hf⟩
    · have hn : n = 1 := hf.width_zero.symm.trans hf.width_last
      subst hn
      have hd₁ : d₁ = ![1] := funext fun i => by
        rw [Fin.eq_zero i]
        exact hf.width_last
      have hfn : f =
          ⇑((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)).toContinuousAffineMap) :=
        reluNetComputes_depth_zero_iff.mp (hf.of_width_eq hd₁)
      rw [hfn]
      exact exists_reluNetComputes_of_continuousAffineMap hL₂ _
  · exact exists_reluNetComputes_of_le_pos hL₁ hL hf

end TauCeti
