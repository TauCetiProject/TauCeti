/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.Pair.Laws
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.RealPair.Holomorphic

/-!
# Theta kernels of vectors with holomorphic coefficients

Let `E` be a CM field with a CM type `Φ`, and `s`, `s′` sign vectors on `n`, `n′`. A Fock vector `v`
has holomorphic coefficients of weight `u` if the functions `x ↦ ℓ(ω_∞(x, 1) v)` are holomorphic of
weight `u` on `G_∞(s)` for the real Weil action `ω_∞` and every bounded linear form `ℓ`
(`TauCeti.holomorphicVectors`). This file shows that a theta kernel whose datum `v ⊗ f` has such a
Fock vector is holomorphic in the archimedean variable of the first group, at every adelic point.

## Main results

* `TauCeti.WeilData.isHolOfWeight_pairTheta_realIntegrated`: the theta kernel of `v ⊗ f`.

## Attribution

Adapted from `New.Rows.isAdelicHol_pairTheta` in
`src/Lib/Weil/DualPair/HolomorphicData.lean` of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0; it
descends from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC). There the
theta functional is fixed by the space; here the linear form `θ` is a parameter.
-/

public section
noncomputable section

open NumberField NumberField.IsCMField Matrix
open TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter

namespace TauCeti

open Fock DiscreteSeries

namespace WeilData

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  [DecidableEq (InfinitePlace E)]
  {n n' : Type*} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  {s : n → ℤˣ} {s' : n' → ℤˣ} (a b : normOneAutomorphicCharacters E)
  {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)
  {γ' : InfinitePlace E → ℤ} {o : n → ℤ} {u : InfinitePlace E → n → ℤ}

/-- **Theta kernels of vectors with holomorphic coefficients are holomorphic**: let `b` have
weight `γ′` on the norm-one ideles with trivial finite part, let `v` have holomorphic coefficients
of weight `u`, and let `f` be a datum. Then for all adelic points `g`, `k` the function
`x ↦ θ_{a,b}(v ⊗ f; g · (x, 1), k)` on `G_∞(s)`, read through `Φ`, is holomorphic of weight `u`. -/
theorem isHolOfWeight_pairTheta_realIntegrated
    (hb : ∀ u : normOneIdeles (maximalRealSubfield E) E,
      IdeleGroup.toFiniteIdele (𝓞 E) E u.val = 1 → (b.val u : ℂ) = Φ.normOneWeightCharacter γ' u)
    (θ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ)
    {v : FockSpace (blockSign (InfinitePlace E) (pairSigns s' s))}
    (hv : v ∈ holomorphicVectors Φ s s' γ' o u) (f : W.spaceOfData (pairSigns s' s))
    (g : adelicUnitaryGroup E s) (k : adelicUnitaryGroup E s') :
    IsHolOfWeight s o u fun x ↦ W.pairTheta a b h₄ h₇ θ (W.realIntegrated (pairSigns s' s) v f)
      (g * adelicUnitaryGroup.ofInfinite E s ((fockUnitaryEquiv Φ s).symm x), k) := by
  -- A real point acts on `v` alone, so the kernel is a fixed form at `ω_∞(x, 1) v`.
  have h (x : infiniteAdelicUnitaryGroup E s) :
      W.pairTheta a b h₄ h₇ θ (W.realIntegrated (pairSigns s' s) v f)
          (g * adelicUnitaryGroup.ofInfinite E s x, k) =
        (θ ∘L (W.pairWeilRep s s' a b h₄ h₇).toContRepresentation (g, k) ∘L
            (W.realIntegrated (pairSigns s' s)).flip f)
          (realPairWeil Φ s s' 0 γ' (x, 1) v) := by
    -- The character `a` is evaluated at `det 1`, so it can be replaced by the trivial one.
    have ha : W.pairWeilRep s s' a b h₄ h₇ (adelicUnitaryGroup.ofInfinite E s x, 1) =
        W.pairWeilRep s s' 1 b h₄ h₇ (adelicUnitaryGroup.ofInfinite E s x, 1) :=
      LinearMap.ext fun f ↦ by simp [pairWeilRep_apply, pairCharacter_apply]
    have hx := W.pairWeilRep_ofInfinite_realIntegrated 1 b h₄ h₇ (γ := 0) (by simp) hb x 1 v f
    rw [map_one, ← ha] at hx
    rw [show (g * adelicUnitaryGroup.ofInfinite E s x, k) =
      (g, k) * (adelicUnitaryGroup.ofInfinite E s x, 1) by simp, pairTheta_mul, hx,
      pairTheta_apply]
    simp
  simp only [h]
  exact (mem_holomorphicVectors_iff 0).1 hv _

end WeilData

end TauCeti
