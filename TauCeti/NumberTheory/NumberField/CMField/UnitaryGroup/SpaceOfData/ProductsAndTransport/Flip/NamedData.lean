/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ProductsAndTransport.Flip
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.NamedData.Products

/-!
# Named data under the flip of a dual pair

Let `E` be a CM field with Weil data `(j, α, υ)`, `s` and `s′` signs on `n` and `n′`, `c` a unit of
`Ô` with `conj c · c = -1`, and `D` the transport of data along the flip
(`TauCeti.WeilData.pairFlip`), whose finite part is `y ↦ c · y*`.

Let `S` be a set of finite places disjoint from its conjugate, and `Ψ·` the operator on the space of
data named by a Schwartz–Bruhat function `Ψ` above `S` (`TauCeti.WeilData.schrodingerOp`). Complex
conjugation exchanges the places of `S` and of its conjugate, so `Ψ′(y) = Ψ(c · y*)` is
Schwartz–Bruhat above the conjugate of `S`, and `D(Ψ·f) = Ψ′·(D f)`. Since `D` keeps the vacuum
(`TauCeti.WeilData.CoordChange.map_dataVacuum`), this gives `D(Ψ·vac) = Ψ′·vac`.

## Main results

* `TauCeti.WeilData.pairFlip_finEquiv_indicatorOne_preimage_conjPlace_smul`: the finite part of the
  flip exchanges the projections to the places of `S` and of its conjugate.
* `TauCeti.WeilData.comp_pairFlip_finEquiv_mem_range_schrodingerCombination`: `y ↦ Ψ(c · y*)` is
  Schwartz–Bruhat above the conjugate of `S`.
* `TauCeti.WeilData.pairFlip_map_schrodingerOp`: `D(Ψ·f) = Ψ′·(D f)`.

## Attribution

Adapted from `New.flipCoords_map_schrodingerOp` in `src/Lib/Weil/DualPair/Flip.lean` of
https://github.com/leanprover-community/riemann-hypothesis (commit `bc0e48a9c6`, Apache 2.0; it
descends from https://github.com/lsernau/grh-lean). There the operator is applied to the
vacuum; here it is applied to an arbitrary datum.
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
open NumberField Matrix TauCeti.GlobalNumberFields
open scoped NumberField.AdeleRing

namespace TauCeti.WeilData

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n n' : Type*} [Fintype n] [Fintype n'] [DecidableEq n] [DecidableEq n']
  [DecidableEq (InfinitePlace E)] {c : (integralAdeles (𝓞 E) E)ˣ} (hc : star c * c = -1)
  (s : n → ℤˣ) (s' : n' → ℤˣ)

variable {S : Set (HeightOneSpectrum (𝓞 E))}

/-- The finite part `z ↦ c · z*` of the flip carries the projection to the places of the conjugate
of `S` to the projection to the places of `S`. -/
theorem pairFlip_finEquiv_indicatorOne_preimage_conjPlace_smul
    (S : Set (HeightOneSpectrum (𝓞 E))) (z : n × n' → 𝔸ᶠ[E]) :
    (W.pairFlip hc s s').finEquiv (indicatorOne (K := E) (conjPlace ⁻¹' S) • z) =
      indicatorOne (K := E) S • (W.pairFlip hc s s').finEquiv z := by
  funext p
  rw [Pi.smul_apply, pairFlip_finEquiv_apply, pairFlip_finEquiv_apply, Pi.smul_apply,
    smul_eq_mul, smul_eq_mul, star_mul', ← star_indicatorOne, star_star, mul_left_comm]

/-- If `Ψ` is Schwartz–Bruhat above `S`, then `y ↦ Ψ(c · y*)` is Schwartz–Bruhat above the
conjugate of `S`. -/
theorem comp_pairFlip_finEquiv_mem_range_schrodingerCombination
    {Ψ : (n' × n → 𝔸ᶠ[E]) → ℂ} (hΨ : Ψ ∈ LinearMap.range (W.schrodingerCombination S)) :
    (fun y ↦ Ψ ((W.pairFlip hc s s').finEquiv y)) ∈
      LinearMap.range (W.schrodingerCombination (n := n × n') (conjPlace ⁻¹' S)) := by
  refine (W.pairFlip hc s s').comp_finEquiv_mem_range_schrodingerCombination
    (W.pairFlip_finEquiv_indicatorOne_preimage_conjPlace_smul hc s s' S) (fun y ↦ ?_) hΨ
  rw [star_indicatorOne, star_indicatorOne]
  exact W.pairFlip_finEquiv_indicatorOne_preimage_conjPlace_smul hc s s' _ y

/-- **Named data under the flip**: let `S` be disjoint from its conjugate and `Ψ`
Schwartz–Bruhat above `S`. If `Ψ′(y) = Ψ(c · y*)`, then `D(Ψ·f) = Ψ′·(D f)`, where `D` is the
transport along the flip and `Ψ′` is Schwartz–Bruhat above the conjugate of `S`. -/
theorem pairFlip_map_schrodingerOp
    (hS : indicatorOne (K := E) S * star (indicatorOne (K := E) S) = 0)
    (Ψ : LinearMap.range (W.schrodingerCombination (n := n' × n) S))
    (Ψ' : LinearMap.range (W.schrodingerCombination (n := n × n') (conjPlace ⁻¹' S)))
    (hΨ' : ∀ y, (Ψ' : (n × n' → 𝔸ᶠ[E]) → ℂ) y =
      (Ψ : (n' × n → 𝔸ᶠ[E]) → ℂ) fun p ↦ ((c : integralAdeles (𝓞 E) E) : 𝔸ᶠ[E]) * star (y p.swap))
    (f : W.spaceOfData (pairSigns s' s)) :
    (W.pairFlip hc s s').map (W.schrodingerOp (pairSigns s' s) hS Ψ f) =
      W.schrodingerOp (pairSigns (-s) s') (indicatorOne_preimage_conjPlace_mul_star_eq_zero hS) Ψ'
        ((W.pairFlip hc s s').map f) := by
  refine (W.pairFlip hc s s').map_schrodingerOp
    (W.pairFlip_finEquiv_indicatorOne_preimage_conjPlace_smul hc s s' S) hS _ (fun x ↦ ?_) Ψ Ψ'
    (fun y ↦ ?_) f
  · rw [← Set.preimage_union, pairFlip_finEquiv_indicatorOne_preimage_conjPlace_smul]
  · rw [hΨ', RingHom.id_apply]
    exact congrArg _ (funext fun p ↦ (W.pairFlip_finEquiv_apply hc s s' y p).symm)

end TauCeti.WeilData
