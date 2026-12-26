/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Filter.Extr
public import Mathlib.Topology.Order.LocalExtr
public import TauCeti.Geometry.Neuromanifold.LinearAutoencoder.Loss
import TauCeti.Analysis.InnerProductSpace.CompleteSquare
import TauCeti.Data.Matrix.Basis
import TauCeti.Geometry.Neuromanifold.LinearAutoencoder.LocalMin
import TauCeti.Topology.Algebra.Module.AddSMul

/-!
# Local extrema of the square loss of a linear autoencoder

Let `X` be a real `n × m` data matrix whose columns are the samples, and let
`linearAutoencoderLoss X q = ‖X - B A X‖²` be the square loss of the linear autoencoder
`q = (A, B)` of hidden width `p`. If `p ≥ 1` and `X ≠ 0`, the loss has no local maximum
(`TauCeti.Neuromanifold.not_isLocalMax_linearAutoencoderLoss`). Both hypotheses are needed: for
`p = 0` the loss is the constant `‖X‖²`, and for `X = 0` it is the constant `0`.

The proof moves along lines `s ↦ q + s • d`. Along a direction `d = (dA, dB)` with
`dB dA X = 0`, the residual is `R - s L` with `L = (dB A + B dA) X`, so the loss is a quadratic
in `s` with leading coefficient `‖L‖²`, which has no local maximum unless `L = 0`. At a local
maximum this forces `A X = 0` (directions `(0, dB)`) and `B = 0` (directions `(dA, 0)`). The loss
is then `‖X‖²` on the whole set `{B = 0}`, so moving the encoder to some `A'` with `A' X ≠ 0`
gives nearby local maxima at which `A' X = 0` fails.

Together with the absence of spurious local minima
(`IsLocalMin.isMinOn_linearAutoencoderLoss`), this shows that the local extrema of the loss are
exactly its global minima, with no hypothesis on `p` or `X`
(`TauCeti.Neuromanifold.isLocalExtr_linearAutoencoderLoss_iff`): when `p = 0` or `X = 0` the loss is
constant, so every parameter is a global minimum. In particular every critical point that is not a
global minimum is a saddle point, neither a local minimum nor a local maximum.

## Main statements

* `TauCeti.Neuromanifold.not_isLocalMax_linearAutoencoderLoss`: for `p ≠ 0` and `X ≠ 0` the loss
  has no local maximum.
* `TauCeti.Neuromanifold.isLocalExtr_linearAutoencoderLoss_iff`: a parameter is a local extremum
  of the loss exactly when it is a global minimum.

## References

* Yi Zhou and Yingbin Liang, *Critical points of neural networks: analytical forms and landscape
  properties*, arXiv:1710.11205v1 (2017), Proposition 3 and Theorem 2. Their Proposition 3,
  item 3, gives an ascent direction only at pairs with `B A X ≠ 0`.
-/

public section

namespace TauCeti.Neuromanifold

open Matrix Filter Topology
open scoped Matrix.Norms.Frobenius

variable {n p : ℕ} {ι : Type*} [Fintype ι]

/-- At a local maximum `q = (A, B)` of the loss, the first-order term `(dB A + B dA) X` vanishes
along every direction `d = (dA, dB)` whose second-order term `dB dA X` vanishes. -/
private theorem mul_eq_zero_of_isLocalMax {X : Matrix (Fin n) ι ℝ}
    {q d : Matrix (Fin p) (Fin n) ℝ × Matrix (Fin n) (Fin p) ℝ}
    (hq : IsLocalMax (linearAutoencoderLoss X) q) (hd : d.2 * d.1 * X = 0) :
    (d.2 * q.1 + q.2 * d.1) * X = 0 := by
  have hq' : IsLocalMax (linearAutoencoderLoss X) ((fun s : ℝ => q + s • d) 0) := by
    simpa only [zero_smul, add_zero] using hq
  have hline := hq'.comp_continuous (g := fun s : ℝ => q + s • d) (by fun_prop)
  refine eq_zero_of_eventually_norm_sub_smul_sq_le (r := X - q.2 * q.1 * X) ?_
  filter_upwards [hline] with s hs
  simp only [Function.comp_apply, zero_smul, add_zero] at hs
  rwa [linearAutoencoderLoss_add_smul, hd, smul_zero, sub_zero,
    linearAutoencoderLoss_eq_frobenius_norm_sq] at hs

/-- At a local maximum `(A, B)` of the loss, the encoder kills the data: `A X = 0`. (The index
`j` only witnesses that the data have at least one coordinate.) -/
private theorem mul_eq_zero_of_isLocalMax_fst {X : Matrix (Fin n) ι ℝ}
    {q : Matrix (Fin p) (Fin n) ℝ × Matrix (Fin n) (Fin p) ℝ}
    (hq : IsLocalMax (linearAutoencoderLoss X) q) (j : Fin n) : q.1 * X = 0 := by
  ext k t
  have h := mul_eq_zero_of_isLocalMax (d := (0, single j k 1)) hq
    (by rw [Matrix.mul_zero, Matrix.zero_mul])
  dsimp only at h
  rw [Matrix.mul_zero, add_zero, Matrix.mul_assoc] at h
  have hjt := congr_fun (congr_fun h j) t
  rwa [Matrix.single_mul_apply_same, one_mul, Matrix.zero_apply] at hjt

/-- At a local maximum `(A, B)` of the loss on data `X` with a nonzero entry `X l t`, the
decoder is `0`. -/
private theorem snd_eq_zero_of_isLocalMax {X : Matrix (Fin n) ι ℝ}
    {q : Matrix (Fin p) (Fin n) ℝ × Matrix (Fin n) (Fin p) ℝ}
    (hq : IsLocalMax (linearAutoencoderLoss X) q) {l : Fin n} {t : ι} (hlt : X l t ≠ 0) :
    q.2 = 0 := by
  ext j k
  have h := mul_eq_zero_of_isLocalMax (d := (single k l 1, 0)) hq
    (by rw [Matrix.zero_mul, Matrix.zero_mul])
  dsimp only at h
  rw [Matrix.zero_mul, zero_add] at h
  have hjt := congr_fun (congr_fun h j) t
  rw [Matrix.mul_single_mul_apply, mul_one, Matrix.zero_apply] at hjt
  exact (mul_eq_zero.1 hjt).resolve_right hlt

/-- **The square loss of a linear autoencoder has no local maximum.** If the hidden width `p` is
positive and the data `X` are not all `0`, no parameter `(A, B)` is a local maximum of
`linearAutoencoderLoss X`. -/
theorem not_isLocalMax_linearAutoencoderLoss {X : Matrix (Fin n) ι ℝ} (hX : X ≠ 0) (hp : p ≠ 0)
    (q : Matrix (Fin p) (Fin n) ℝ × Matrix (Fin n) (Fin p) ℝ) :
    ¬IsLocalMax (linearAutoencoderLoss X) q := by
  intro hq
  obtain ⟨l, hl⟩ := Function.ne_iff.1 hX
  obtain ⟨t, hlt⟩ := Function.ne_iff.1 hl
  have hA := mul_eq_zero_of_isLocalMax_fst hq l
  have hB := snd_eq_zero_of_isLocalMax hq hlt
  let k : Fin p := ⟨0, Nat.pos_of_ne_zero hp⟩
  let d : Matrix (Fin p) (Fin n) ℝ × Matrix (Fin n) (Fin p) ℝ := (single k l 1, 0)
  -- The loss is `‖X‖²` wherever the decoder is `0`, so the points `q + s • d` near `q` are local
  -- maxima as well.
  have hconst (s : ℝ) : linearAutoencoderLoss X (q + s • d) = linearAutoencoderLoss X q := by
    simp only [linearAutoencoderLoss_eq_frobenius_norm_sq, Prod.snd_add, Prod.smul_snd, d, hB,
      smul_zero, add_zero, Matrix.zero_mul]
  have hnear : ∀ᶠ y in 𝓝 q, ∀ᶠ z in 𝓝 y, linearAutoencoderLoss X z ≤ linearAutoencoderLoss X q :=
    eventually_eventually_nhds.2 hq
  have htend : Tendsto (fun s : ℝ => q + s • d) (𝓝[≠] 0) (𝓝 q) :=
    tendsto_add_smul_nhdsWithin_zero _ q d
  obtain ⟨s, hs, hs0⟩ :=
    ((htend.eventually hnear).and (self_mem_nhdsWithin : {s : ℝ | s ≠ 0} ∈ 𝓝[≠] 0)).exists
  have hmax : IsLocalMax (linearAutoencoderLoss X) (q + s • d) := by
    rw [IsLocalMax, IsMaxFilter, hconst]
    exact hs
  -- At the local maximum `q + s • d` the encoder `A + s E_{k l}` must kill the data, but it sends
  -- the column `t` of `X` to a vector with entry `s X_{l t} ≠ 0` at `k`.
  have h := congr_fun (congr_fun (mul_eq_zero_of_isLocalMax_fst hmax l) k) t
  apply mul_ne_zero hs0 hlt
  simpa [d, Matrix.add_mul, hA] using h

/-- If the hidden width `p` is `0` or the data `X` are `0`, the loss is constant, so every
parameter is a global minimum. -/
private theorem isMinOn_linearAutoencoderLoss_of_eq_zero_or {X : Matrix (Fin n) ι ℝ}
    (h : X = 0 ∨ p = 0) (q : Matrix (Fin p) (Fin n) ℝ × Matrix (Fin n) (Fin p) ℝ) :
    IsMinOn (linearAutoencoderLoss X) Set.univ q := by
  have hconst (r : Matrix (Fin p) (Fin n) ℝ × Matrix (Fin n) (Fin p) ℝ) :
      linearAutoencoderLoss X r = ‖X‖ ^ 2 := by
    rw [linearAutoencoderLoss_eq_frobenius_norm_sq]
    rcases h with rfl | rfl
    · simp
    · rw [show r.2 = 0 from Matrix.ext fun _ j => j.elim0, Matrix.zero_mul, Matrix.zero_mul,
        sub_zero]
  exact isMinOn_univ_iff.2 fun r => (hconst q).trans_le (hconst r).ge

/-- **The local extrema of the square loss of a linear autoencoder are its global minima.** A
parameter `(A, B)` is a local minimum or a local maximum of `linearAutoencoderLoss X` exactly when
it is a global minimum. In particular every critical point that is not a global minimum is a
saddle point: neither a local minimum nor a local maximum. There is no assumption on the data `X`
or on the sizes. -/
theorem isLocalExtr_linearAutoencoderLoss_iff {X : Matrix (Fin n) ι ℝ}
    {q : Matrix (Fin p) (Fin n) ℝ × Matrix (Fin n) (Fin p) ℝ} :
    IsLocalExtr (linearAutoencoderLoss X) q ↔ IsMinOn (linearAutoencoderLoss X) Set.univ q := by
  refine ⟨fun h => h.elim IsLocalMin.isMinOn_linearAutoencoderLoss fun hmax => ?_,
    fun h => h.isExtrOn.isLocalExtr univ_mem⟩
  by_cases hXp : X = 0 ∨ p = 0
  · exact isMinOn_linearAutoencoderLoss_of_eq_zero_or hXp q
  · push Not at hXp
    exact absurd hmax (not_isLocalMax_linearAutoencoderLoss hXp.1 hXp.2 q)

end TauCeti.Neuromanifold
