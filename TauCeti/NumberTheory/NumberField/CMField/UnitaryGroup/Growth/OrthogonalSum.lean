/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.FirstMinimum.OrthogonalSum
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Growth

/-!
# Rapid decay on the summands of an orthogonal sum

Let `V` and `V′` be hermitian spaces with an adelic frame over a CM field, with adelic unitary
groups `G(s)` and `G(s′)`, and let `diag(g, g′)` be the point of the unitary group of `V ⊕ V′` with
blocks `g ∈ G(s)` and `g′ ∈ G(s′)`. The height of `V ⊕ V′` at `diag(g, g′)` is at most the product
of the heights of `g` and `g′`. So if `f` and `f′` decay rapidly on `G(s)` and `G(s′)`, the product
`f(g) f′(g′)` absorbs every power of the height of `V ⊕ V′` at `diag(g, g′)`.

## Main results

* `TauCeti.FramedHermitianSpace.HasRapidDecay.exists_norm_mul_norm_mul_height_sum_pow_le`:
  `|f(g)| |f′(g′)| ht_{V ⊕ V′}(diag(g, g′))^B` is bounded, for every `B`.

## Attribution

Ported from a step of `New.Exchange.exists_integrable_kernel_bound` in
`src/New/Determinant/Exchange/OneSquare.lean` of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0; it
descends from https://github.com/lsernau/grh-lean).
-/

public section

open NumberField

namespace TauCeti.FramedHermitianSpace

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {s : ι → ℤˣ} {s' : κ → ℤˣ} {V : FramedHermitianSpace E s} {V' : FramedHermitianSpace E s'}
  {W W' : Type*} [SeminormedAddCommGroup W] [SeminormedAddCommGroup W']

/-- **Rapid decay on two summands absorbs the height of the orthogonal sum.** If `f` and `f'` decay
rapidly for `V` and `V′`, then for every `B` the product of `‖f g‖ ‖f' g'‖` and the `B`-th power of
the height of `V ⊕ V′` at `diag(g, g′)` is bounded. -/
theorem HasRapidDecay.exists_norm_mul_norm_mul_height_sum_pow_le
    {f : adelicUnitaryGroup E s → W} {f' : adelicUnitaryGroup E s' → W'}
    (hf : V.HasRapidDecay f) (hf' : V'.HasRapidDecay f') (B : ℕ) :
    ∃ C : ℝ, ∀ g g', ‖f g‖ * ‖f' g'‖ *
      (V.sum V').height (adelicUnitaryGroup.sumHom E s s' (g, g')) ^ B ≤ C := by
  obtain ⟨C, hC⟩ := V.hasRapidDecay_iff.1 hf B
  obtain ⟨C', hC'⟩ := V'.hasRapidDecay_iff.1 hf' B
  refine ⟨C * C', fun g g' ↦ ?_⟩
  have hg := (V.height_pos g).le
  have hg' := (V'.height_pos g').le
  calc ‖f g‖ * ‖f' g'‖ * (V.sum V').height (adelicUnitaryGroup.sumHom E s s' (g, g')) ^ B
      ≤ ‖f g‖ * ‖f' g'‖ * (V.height g * V'.height g') ^ B := by
        gcongr
        · exact (height_pos _ _).le
        · exact height_sum_le_mul V V' g g'
    _ = (‖f g‖ * V.height g ^ B) * (‖f' g'‖ * V'.height g' ^ B) := by ring
    _ ≤ C * C' := mul_le_mul (hC g) (hC' g') (by positivity) ((by positivity : (0 : ℝ) ≤
        ‖f g‖ * V.height g ^ B).trans (hC g))

end TauCeti.FramedHermitianSpace
