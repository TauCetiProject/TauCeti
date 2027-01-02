/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.PadicComponents
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitPlace.Basic

/-!
# The `p`-adic components of a split-place embedding

For a split finite place `w` of a CM field `E`, the `p`-adic component of `ι_w(g)` at an embedding
`σ τ : E →+* F` into a normed field over `ℚ_[p]` is `1` whenever the prime induced by `σ τ` is
neither `w` nor `conj w`. In particular, if `w` does not lie above `p`, every `p`-adic component
of `ι_w(g)` is `1`.

## Main results

* `TauCeti.finiteAdelicUnitaryGroup.padicComponents_ofSplitPlace_of_ne`: the component of `ι_w(g)`
  at an embedding is `1` unless the prime that the embedding induces is `w` or `conj w`.
* `TauCeti.finiteAdelicUnitaryGroup.padicComponents_ofSplitPlace_of_notMem`: all components of
  `ι_w(g)` are `1` if `w` does not lie above `p`.

## Provenance

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC),
`New.padicComponents_ofSplitPlace` in `src/Lib/GaloisRep/WeightCongruence.lean`.
-/

public section

noncomputable section

open IsDedekindDomain Matrix NumberField

namespace TauCeti.finiteAdelicUnitaryGroup

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {F : Type*} [NormedField F] (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] F]
  {T : Type*} (σ : T → E →+* F) {w : HeightOneSpectrum (𝓞 E)} (hw : w.conjPlace ≠ w)

/-- The component of `ι_w(g)` at `τ` is `1` if the prime that `σ τ` induces is neither `w` nor
`conj w`. -/
@[simp]
theorem padicComponents_ofSplitPlace_of_ne (g : GL ι (w.adicCompletion E)) {τ : T}
    (h₁ : (σ τ).padicPrime p ≠ w) (h₂ : (σ τ).padicPrime p ≠ w.conjPlace) :
    padicComponents p σ (ofSplitPlace E ι w hw g) τ = 1 := by
  ext a b
  have h := congrArg (fun x : GL ι (((σ τ).padicPrime p).adicCompletion E) ↦ x.val a b)
    (proj_ofSplitPlace_of_ne hw h₁ h₂ g)
  simp only [proj_apply] at h
  rw [padicComponents_apply, GeneralLinearGroup.map_apply, RingHom.finiteAdeleRingExtension_apply,
    h, Units.val_one, Units.val_one, Matrix.one_apply, Matrix.one_apply]
  split_ifs <;> simp

/-- If `w` does not lie above `p`, every component of `ι_w(g)` is `1`. -/
@[simp]
theorem padicComponents_ofSplitPlace_of_notMem (hp : (p : 𝓞 E) ∉ w.asIdeal)
    (g : GL ι (w.adicCompletion E)) : padicComponents p σ (ofSplitPlace E ι w hw g) = 1 :=
  funext fun τ ↦ by
    -- the right side `(1 : T → GL ι F) τ` is `1` by definition
    have hmem := RingHom.natCast_p_mem_padicPrime (σ τ) p
    refine padicComponents_ofSplitPlace_of_ne p σ hw g (fun h ↦ hp (h ▸ hmem)) fun h ↦ hp ?_
    exact (HeightOneSpectrum.natCast_mem_asIdeal_conjPlace_iff w p).mp (h ▸ hmem)

end TauCeti.finiteAdelicUnitaryGroup
