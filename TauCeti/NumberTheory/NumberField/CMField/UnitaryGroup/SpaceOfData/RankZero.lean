/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Adapted.LocalDatum

/-!
# Data on the zero space

Let `E` be a CM field with Weil data `W`, and let `s` be the signs of the zero hermitian space:
their index set `n` is empty. The space of data `𝒮(0)` is then the line of the vacuum `vac`, and a
datum `f` is `f 0 · vac` (`TauCeti.ReproducingModel.eq_apply_zero_smul_vacuum`). This file
evaluates on it the operators that build data from functions at a set `S` of finite places and
from Fock vectors: the operator `Ψ·` named by a Schwartz–Bruhat function is multiplication by
`Ψ 0`, the real insertion `v ⊗ ·` is multiplication by `v 0`, and so the local datum of `v` and `Ψ`
is `v 0 Ψ 0 · vac`.

The theta kernels and theta integrals of a pair of spaces one of which is zero are computed from
these values.

## Main results

* `TauCeti.WeilData.projOn_of_isEmpty`: the vacuum projections are the identity.
* `TauCeti.WeilData.schrodingerOp_of_isEmpty`: `Ψ·f = Ψ 0 · f`.
* `TauCeti.WeilData.realIntegrated_of_isEmpty`: `v ⊗ f = v 0 · f`.
* `TauCeti.WeilData.localDatum_of_isEmpty`: `v ⊗ (Ψ ∘ π)·vac = v 0 Ψ 0 · vac`.

## References

Adapted from `New.Exchange.schrodingerOp_vacElem_of_isEmpty` in
`src/New/Determinant/Exchange/VanishingDescends.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean). The source treats the vacuum and the places of
a tame character; here the datum and the set of places are arbitrary, and the real insertion is
evaluated too.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
open NumberField
open scoped NumberField.AdeleRing

namespace TauCeti.WeilData

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n : Type*} [Fintype n] [DecidableEq n] [IsEmpty n] {s : n → ℤˣ}
  {S : Set (HeightOneSpectrum (𝓞 E))}

/-- On the zero space the vacuum projections are the identity. -/
theorem projOn_of_isEmpty (f : W.spaceOfData s) : W.projOn s S f = f := by
  rw [ReproducingModel.eq_apply_zero_smul_vacuum f, map_smul, ← dataVacuum_eq, projOn_dataVacuum]

/-- On the zero space the operator `Ψ·` named by a Schwartz–Bruhat function `Ψ` above `S` is
multiplication by `Ψ 0`. -/
theorem schrodingerOp_of_isEmpty
    (hc : indicatorOne (K := E) S * star (indicatorOne (K := E) S) = 0)
    (Ψ : LinearMap.range (W.schrodingerCombination (n := n) S)) (f : W.spaceOfData s) :
    W.schrodingerOp s hc Ψ f = Ψ.val 0 • f := by
  -- `Ψ` is a constant function, so it is `Ψ 0` times the indicator of the box, which is `1`.
  have h_box : (integralBox (K := E) (ι := n) S : Set (n → 𝔸ᶠ[E])).indicator (fun _ ↦ (1 : ℂ)) ∈
      LinearMap.range (W.schrodingerCombination S) :=
    W.mem_range_schrodingerCombination hc (isSchwartzBruhatAbove_integralBox S)
  have hΨ : Ψ = Ψ.val 0 • ⟨_, h_box⟩ := by
    ext x
    simp [Subsingleton.elim x 0]
  conv_lhs => rw [hΨ, map_smul, _root_.smul_apply, schrodingerOp_indicator, projOn_of_isEmpty]

variable [DecidableEq (InfinitePlace E)]

/-- On the zero space the real insertion `v ⊗ ·` of a Fock vector `v` is multiplication by
`v 0`. -/
theorem realIntegrated_of_isEmpty
    (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) s)) (f : W.spaceOfData s) :
    W.realIntegrated s v f = v 0 • f := by
  have hf : W.realIntegrated s ReproducingModel.vacuum f = f := by
    rw [← projReal_apply, ReproducingModel.eq_apply_zero_smul_vacuum f, map_smul, ← dataVacuum_eq,
      projReal_dataVacuum]
  conv_lhs => rw [ReproducingModel.eq_apply_zero_smul_vacuum v, map_smul, _root_.smul_apply, hf]

end TauCeti.WeilData

namespace TauCeti.WeilData

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n : Type*} [Fintype n] [DecidableEq n] [IsEmpty n] [DecidableEq (InfinitePlace E)]
  {F : Type*} [Ring F] [TopologicalSpace F] {O : Subring F} {A : Set (HeightOneSpectrum (𝓞 E))}
  {π : 𝔸ᶠ[E] →+* F}

/-- On the zero space the local datum of the Fock vector `v` and the function `Ψ` is `v 0 Ψ 0`
times the vacuum. -/
theorem localDatum_of_isEmpty (s : n → ℤˣ)
    (hc : indicatorOne (K := E) A * star (indicatorOne (K := E) A) = 0) (h : ReadsAt O A π)
    (Ψ : LocallyConstant.compactlySupported ℂ (n → F) ℂ)
    (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) s)) :
    W.localDatum s hc h Ψ v = (v 0 * Ψ.val 0) • W.dataVacuum s := by
  simp only [localDatum_def, schrodingerOp_of_isEmpty, realIntegrated_of_isEmpty, smul_smul,
    Subsingleton.elim (π ∘ (0 : n → 𝔸ᶠ[E])) 0]

end TauCeti.WeilData
