/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Edge
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Highest.StaircaseMinor
import TauCeti.RepresentationTheory.DiscreteSeries.JointHarmonic.Definite
import TauCeti.RepresentationTheory.DiscreteSeries.JointHarmonic.Uniqueness
public import TauCeti.RepresentationTheory.DiscreteSeries.RegularParameter.DefiniteBlockRule

/-!
# The joint harmonic of a definite pair as a Schur coefficient polynomial

Let `n < n'` and let `ν` be a family of Young diagrams with at most `n` rows at the infinite places
of a CM field. Write `κ_w p` for the number of columns of height `p` of `ν w`. Let `l'` and `l` be
the doubled Harish-Chandra parameters of the weights `(κ, e_a)` in rank `n'` and `(κ, e_b + κ n)` in
rank `n`. By the block rule for definite signs these parameters correspond. This file shows that
their joint harmonic is a nonzero multiple of the Schur coefficient polynomial of the two highest
vectors. The theta kernel of a definite pair at the joint harmonic is thereby a matrix coefficient
of the Schur jet matrix.

## Main results

* `TauCeti.exists_jointHarmonic_eq_smul_prodSchurCoeffPoly`.

## Attribution

Adapted from `New.exists_smul_schurCoeffPoly_eq_jointHarmonic` in
`src/Lib/Weil/CompactLift/DefiniteThetaLift.lean` of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0), which
descends from grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic,
PBC). There the shapes are given by column counts, and the factor is not said to be nonzero.
-/

public section

open Finset Matrix MvPolynomial NumberField TauCeti.DualWeylModule

namespace TauCeti

variable {E : Type*} [Field E] [NumberField E] {n n' : ℕ}
  {ν : InfinitePlace E → YoungDiagram} {ea eb : InfinitePlace E → ℤ}
  {l' : InfinitePlace E → Fin n' → ℤ} {l : InfinitePlace E → Fin n → ℤ}

/-- **The joint harmonic of a definite pair is a Schur coefficient polynomial.** Let `n < n'`, let
the diagrams `ν w` have at most `n` rows, and let `κ_w p` be the number of columns of height `p` of
`ν w`. If `l' w` and `l w` are the doubled Harish-Chandra parameters of `(κ_w, e_a w)` in rank `n'`
and of `(κ_w, e_b w + κ_w n)` in rank `n`, then the joint harmonic for the signs `+1` is a nonzero
multiple of the Schur coefficient polynomial of the highest vectors of `l'` and `l`, the first one
paired by the Gram matrix. -/
theorem exists_jointHarmonic_eq_smul_prodSchurCoeffPoly [DecidableEq (InfinitePlace E)]
    (hn : n < n') (hν : ∀ w, (ν w).colLen 0 ≤ n)
    (hl' : ∀ w, IsDoubledHCParameter
      (fun p ↦ #{j : Fin ((ν w).rowLen 0) | (ν w).colLen j = p}) (ea w) (l' w))
    (hl : ∀ w, IsDoubledHCParameter
      (fun p ↦ #{j : Fin ((ν w).rowLen 0) | (ν w).colLen j = p})
      (eb w + #{j : Fin ((ν w).rowLen 0) | (ν w).colLen j = n}) (l w)) :
    ∃ β : ℂ, β ≠ 0 ∧ jointHarmonic ea eb l l' 1 1 = β • prodSchurCoeffPoly ν
      (highestVector (N := fun _ ↦ n') ℂ (fun w ↦ (hν w).trans hn.le) l' ᵥ*
        prodGramMatrix ℂ (fun _ ↦ n') ν)
      (highestVector (N := fun _ ↦ n) ℂ hν l) := by
  have hone (m : ℕ) : (fun a ↦ decide ((1 : Fin m → ℤˣ) a = 1)) = fun _ ↦ true := by simp
  -- No column has height greater than `n`.
  have hκ (w : InfinitePlace E) (p : ℕ) (hp : n < p) :
      #{j : Fin ((ν w).rowLen 0) | (ν w).colLen j = p} = 0 :=
    card_eq_zero.2 <| filter_eq_empty_iff.2 fun j _ hj ↦
      (((ν w).colLen_anti 0 j (Nat.zero_le _)).trans (hν w)).not_gt (hj ▸ hp)
  -- At each place the product of staircase minors is a joint harmonic, so it is the chosen one up
  -- to a factor.
  have key (w : InfinitePlace E) : ∃ c : ℂ, c ≠ 0 ∧ jointHarmonicAt ea eb l l' 1 1 w =
      c • ∏ j : Fin ((ν w).rowLen 0),
        staircaseMinor (fun _ ↦ true) (l' w) (l w) ℂ ((ν w).colLen j) := by
    rw [prod_staircaseMinor_colLen_eq_staircaseProd ℂ _ _ ((hν w).trans_lt hn)]
    have hP := IsDoubledHCParameter.isJointHarmonic_staircaseProd (eb := eb w) (l := l w) ℂ
      (hl' w) (by simpa using hl w) (by simpa using hn) fun p hp _ ↦ hκ w p (by simpa using hp)
    have hQ := isJointHarmonic_jointHarmonicAt ea eb l l' (s := 1) (t := 1) w
      ⟨_, by simpa only [hone] using hP⟩
    have hm := DiscreteSeries.isBlockRule_iff_isMatching.1
      ((IsDoubledHCParameter.isBlockRule_one_one_iff (l := l w) (eb := eb w)
        (by simpa using hl w) (by simpa using hn) (fun p hp _ ↦ hκ w p (by simpa using hp))
        n').2 (hl' w))
    obtain ⟨c, hc⟩ := hm.symm.exists_eq_smul_of_isPreJointHarmonic (K := ℂ) (by simp)
      hQ.isPreJointHarmonic (by simpa only [hone] using hP.isPreJointHarmonic)
    exact ⟨c, fun h0 ↦ hQ.ne_zero (by rw [hc, h0, zero_smul]), hc⟩
  choose c hc0 hc using key
  refine ⟨∏ w, c w, prod_ne_zero_iff.2 fun w _ ↦ hc0 w, ?_⟩
  rw [jointHarmonic_def, prodSchurCoeffPoly_highestVector _ _ (fun w ↦ (hl' w).injective)
    fun w ↦ (hl w).injective]
  simp only [hc, map_smul, map_prod, prod_smul]

end TauCeti
