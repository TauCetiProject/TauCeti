/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.FiniteMultiplier
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.PadicNorm
import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.FinitePart

/-!
# `p`-adic norms of the finite Weil multiplier

Let `E` be a CM field with CM type `Φ` and Weil data `W`, and let `ι : ℂ →+* F` be a ring
homomorphism into a normed division ring `F` that is a normed algebra over `ℚ_[p]` for a prime `p`.
The adelic character `χ_𝔸 = υ |·|^{−1/2}` (`TauCeti.WeilData.adelicChar`) has algebraic infinity
type (`TauCeti.WeilData.infinityType_adelicChar`) and open kernel on finite
ideles (`HeckeCharacter.isOpen_ker_finitePart`). Hence by
`MonoidHom.norm_map_apply_eq_one_of_isOpen_ker`, `‖ι (χ_𝔸(y))‖ = 1` whenever the finite idele `y`
is a unit at every prime above `p` (`TauCeti.WeilData.norm_map_finitePart_adelicChar_eq_one`).

For any `g ∈ GL_n(𝔸_f)` whose entries are integral at every prime `v` above `p`, every saturating
matrix `u` of `g` has `det u` a local unit at `v`
(`Matrix.GeneralLinearGroup.IsSaturating.valued_det_apply_eq_one_of_forall_mem`). Therefore
`‖ι (Δ_f(g))‖ = 1` (`TauCeti.WeilData.norm_map_finMultiplier_eq_one`).

## Main results

* `TauCeti.WeilData.norm_map_finitePart_adelicChar_eq_one`: `‖ι (χ_𝔸(y))‖ = 1` when `y` is a unit
  at every prime above `p`.
* `TauCeti.WeilData.norm_map_finMultiplier_eq_one`: `‖ι (Δ_f(g))‖ = 1` when every entry of
  `g ∈ GL_n(𝔸_f)` is integral at every prime above `p`.

## Provenance

Adapted from `New.Parameters.norm_finMultiplier_eq_one` in
`grh/src/New/UpperBound/Seesaw/AdmissibleCombinations.lean` of
[grh-lean at `72fead1`](https://github.com/lsernau/grh-lean) (Apache 2.0, Copyright 2026
Anthropic, PBC), generalized from `ℂ_[p]` and `g ∈ G_f` integral above `p` to any normed
`ℚ_[p]`-algebra division ring `F` and any `g ∈ GL_n(𝔸_f)` with integral entries above `p`.
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
open Matrix Matrix.GeneralLinearGroup NumberField NumberField.FiniteAdeleRing
open TauCeti.GlobalNumberFields
open scoped NumberField.AdeleRing

namespace TauCeti.WeilData

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {F : Type*} [NormedDivisionRing F] (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] F]

/-- If a finite idele `y` is a unit at every prime above `p`, then `‖ι (χ_𝔸(y))‖ = 1` for every
ring homomorphism `ι : ℂ →+* F` into a normed `ℚ_[p]`-algebra division ring `F`. -/
theorem norm_map_finitePart_adelicChar_eq_one (ι : ℂ →+* F) {y : 𝔸ᶠ[E]ˣ}
    (hy : ∀ v : HeightOneSpectrum (𝓞 E), (p : 𝓞 E) ∈ v.asIdeal →
      Valued.v ((y : 𝔸ᶠ[E]) v) = 1) :
    ‖ι (W.adelicChar.finitePart y : ℂ)‖ = 1 :=
  MonoidHom.norm_map_apply_eq_one_of_isOpen_ker p W.adelicChar.finitePart.toMonoidHom
    (HeckeCharacter.isOpen_ker_finitePart W.adelicChar)
    (HeckeCharacter.coe_finitePart_unitEmbedding_of_infinityType_eq W.adelicChar
      W.infinityType_adelicChar) ι hy

/-- If every entry of `g ∈ GL_n(𝔸_f)` is integral at every prime above `p`, then
`‖ι (Δ_f(g))‖ = 1` for every ring homomorphism `ι : ℂ →+* F` into a normed `ℚ_[p]`-algebra
division ring `F`. -/
theorem norm_map_finMultiplier_eq_one {n : Type*} [Fintype n] [DecidableEq n]
    (ι : ℂ →+* F) {g : GL n 𝔸ᶠ[E]}
    (hg : ∀ v : HeightOneSpectrum (𝓞 E), (p : 𝓞 E) ∈ v.asIdeal →
      ∀ i j, ((g : Matrix n n 𝔸ᶠ[E]) i j) v ∈ v.adicCompletionIntegers E) :
    ‖ι (W.finMultiplier g)‖ = 1 := by
  obtain ⟨u, hu⟩ := exists_isSaturating g
  rw [hu.finMultiplier_eq]
  exact W.norm_map_finitePart_adelicChar_eq_one p ι fun v hv ↦
    hu.valued_det_apply_eq_one_of_forall_mem (hg v hv)

end TauCeti.WeilData
