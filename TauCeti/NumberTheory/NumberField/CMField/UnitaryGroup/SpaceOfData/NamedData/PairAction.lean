/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.NamedData.WeilAction
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.Pair.Basic

/-!
# Integral finite points of a dual pair on named data

Let `E` be a CM field with Weil data, containing a primitive fourth and a primitive seventh root
of unity, `s`, `s′` signs on `n`, `n′`, `a`, `b` automorphic characters of `U(1)`, and `ω_{a,b}` the
Weil representation of `G(s) × G(s′)` on the space of data of `n′ × n` matrices
(`TauCeti.WeilData.pairWeilRep`). Let `S` be a set of finite places disjoint from its conjugate
and `Ψ·f` the vector named by a Schwartz–Bruhat function `Ψ` above `S`
(`TauCeti.WeilData.schrodingerOp`).

For `g`, `h` whose finite parts are integral at the places of `S`, so is `x ↦ h x g⁻¹`, which
therefore preserves the box of the vectors integral at `S` and commutes with the vacuum projection
`P^S`. Hence
`ω_{a,b}(g, h)(Ψ·f) = (Ψ ∘ u⁻¹)·ω_{a,b}(g, h) f`, where `u` is the finite part of `x ↦ h x g⁻¹`
and `u⁻¹` acts on matrices by `X ↦ h_f⁻¹ X g_f`
(`TauCeti.adelicUnitaryGroup.finitePart_onHom_inv_smul_uncurry`). If moreover `g`, `h` are finite
points equal to `1` outside `S ∪ conj S` and `P^S f = f`, then `x ↦ h x g⁻¹` fixes `f`, and
`ω_{a,b}(g, h) f = a(det h) b(det g)⁻¹ · f`.

## Main results

* `TauCeti.WeilData.pairWeilRep_schrodingerOp_of_mem_integralOn`:
  `ω_{a,b}(g, h)(Ψ·f) = (Ψ ∘ u⁻¹)·ω_{a,b}(g, h) f` for `g_f`, `h_f` integral at the places of `S`.
* `TauCeti.WeilData.pairWeilRep_schrodingerOp_of_mem_integralOn_mul_mul`: the same with the new
  name written on matrices as `X ↦ Ψ(h_f⁻¹ X g_f)`.
* `TauCeti.WeilData.pairWeilRep_ofFinite_eq_smul_of_projOn_eq`:
  `ω_{a,b}(g, h) f = a(det h) b(det g)⁻¹ · f` for `g, h ∈ K₀` equal to `1` outside `S ∪ conj S` and
  `P^S f = f`.

## Attribution

Ported from `New.pairWeil_schrodingerOp_of_mem` and `New.pairWeil_eq_smul_of_projOn_eq` in
`grh/src/Lib/Weil/DualPair/FiniteAction.lean` of grh-lean
(https://github.com/lsernau/grh-lean at commit 72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0,
Copyright 2026 Anthropic, PBC).
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
open NumberField TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter
open scoped NumberField.AdeleRing

namespace TauCeti.WeilData

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n n' : Type*} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {s : n → ℤˣ}
  {s' : n' → ℤˣ} (a b : normOneAutomorphicCharacters E) {S : Set (HeightOneSpectrum (𝓞 E))}
  {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)

/-- **Integral pairs on named data.** Let `S` be disjoint from its conjugate, `Ψ` Schwartz–Bruhat
above `S`, and `g ∈ G(s)`, `h ∈ G(s′)` with `(g_f)_w ∈ GL_n(𝒪_w)` and `(h_f)_w ∈ GL_{n′}(𝒪_w)` at
every place `w ∈ S`. With `u` the finite part of `x ↦ h x g⁻¹`,
`ω_{a,b}(g, h)(Ψ·f) = (Ψ ∘ u⁻¹)·ω_{a,b}(g, h) f`; on matrices `u⁻¹` is
`X ↦ h_f⁻¹ X g_f` (`TauCeti.adelicUnitaryGroup.finitePart_onHom_inv_smul_uncurry`). -/
theorem pairWeilRep_schrodingerOp_of_mem_integralOn
    (hc : indicatorOne (K := E) S * star (indicatorOne (K := E) S) = 0)
    {Ψ : (n' × n → 𝔸ᶠ[E]) → ℂ} (hΨ : IsSchwartzBruhatAbove S Ψ) {g : adelicUnitaryGroup E s}
    {h : adelicUnitaryGroup E s'}
    (hg : adelicUnitaryGroup.finitePart E s g ∈ finiteAdelicUnitaryGroup.integralOn E n S)
    (hh : adelicUnitaryGroup.finitePart E s' h ∈ finiteAdelicUnitaryGroup.integralOn E n' S)
    (f : W.spaceOfData (pairSigns s' s)) :
    W.pairWeilRep s s' a b h₄ h₇ (g, h)
        (W.schrodingerOp _ hc ⟨Ψ, W.mem_range_schrodingerCombination hc hΨ⟩ f) =
      W.schrodingerOp _ hc ⟨fun x ↦ Ψ ((adelicUnitaryGroup.finitePart E (pairSigns s' s)
          (adelicUnitaryGroup.onHom E s s' (g, h)))⁻¹ • x),
          W.mem_range_schrodingerCombination hc (hΨ.comp_smul _)⟩
        (W.pairWeilRep s s' a b h₄ h₇ (g, h) f) := by
  rw [pairWeilRep_apply, pairWeilRep_apply, map_smul,
    W.dataWeilRep_schrodingerOp_of_mem_integralOn h₄ h₇ hc hΨ
      (adelicUnitaryGroup.finitePart_onHom_mem_integralOn (p := (g, h)) hg hh)]

/-- **Integral pairs on named data, on matrices.** Let `S` be disjoint from its conjugate, `Ψ`
Schwartz–Bruhat above `S`, and `g ∈ G(s)`, `h ∈ G(s′)` with `(g_f)_w ∈ GL_n(𝒪_w)` and
`(h_f)_w ∈ GL_{n′}(𝒪_w)` at every place `w ∈ S`. Reading a vector on `n′ × n` as a matrix `X`,
`ω_{a,b}(g, h)(Ψ·f) = Ψ(h_f⁻¹ X g_f)·ω_{a,b}(g, h) f`. -/
theorem pairWeilRep_schrodingerOp_of_mem_integralOn_mul_mul
    (hc : indicatorOne (K := E) S * star (indicatorOne (K := E) S) = 0)
    {Ψ : (n' × n → 𝔸ᶠ[E]) → ℂ} (hΨ : IsSchwartzBruhatAbove S Ψ) {g : adelicUnitaryGroup E s}
    {h : adelicUnitaryGroup E s'}
    (hg : adelicUnitaryGroup.finitePart E s g ∈ finiteAdelicUnitaryGroup.integralOn E n S)
    (hh : adelicUnitaryGroup.finitePart E s' h ∈ finiteAdelicUnitaryGroup.integralOn E n' S)
    (f : W.spaceOfData (pairSigns s' s)) :
    W.pairWeilRep s s' a b h₄ h₇ (g, h)
        (W.schrodingerOp _ hc ⟨Ψ, W.mem_range_schrodingerCombination hc hΨ⟩ f) =
      W.schrodingerOp _ hc ⟨fun x ↦ Ψ (Function.uncurry
          ((((h : GL n' (InfiniteAdeleRing E) × GL n' 𝔸ᶠ[E]).2⁻¹ : GL n' 𝔸ᶠ[E]) :
            Matrix n' n' 𝔸ᶠ[E]) * Matrix.of (Function.curry x) *
              ((g : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).2 : Matrix n n 𝔸ᶠ[E]))),
          W.mem_range_schrodingerCombination hc ((congrArg (IsSchwartzBruhatAbove S)
            (funext fun x ↦ congrArg Ψ (adelicUnitaryGroup.finitePart_onHom_inv_smul_uncurry
              (g, h) (Matrix.of (Function.curry x))))).mp (hΨ.comp_smul _))⟩
        (W.pairWeilRep s s' a b h₄ h₇ (g, h) f) := by
  rw [W.pairWeilRep_schrodingerOp_of_mem_integralOn a b h₄ h₇ hc hΨ hg hh]
  exact congrArg (W.schrodingerOp _ hc · _) (Subtype.ext (funext fun x ↦ congrArg Ψ
    (adelicUnitaryGroup.finitePart_onHom_inv_smul_uncurry (g, h) (Matrix.of (Function.curry x)))))

/-- **Integral pairs on the image of a vacuum projection.** Let `k ∈ K₀ ⊆ G_f(n)` and
`k′ ∈ K₀ ⊆ G_f(n′)` be equal to `1` outside `S ∪ conj S`, and `P^S f = f`. Then, for the finite
points `g = (1, k)` and `h = (1, k′)`, `ω_{a,b}(g, h) f = a(det h) b(det g)⁻¹ · f`. -/
theorem pairWeilRep_ofFinite_eq_smul_of_projOn_eq {k : finiteAdelicUnitaryGroup E n}
    (hk : k ∈ integralAdelicUnitaryGroup E n)
    (hkS : k ∈ finiteAdelicUnitaryGroup.supportedOn E n (S ∪ conjPlace ⁻¹' S))
    {k' : finiteAdelicUnitaryGroup E n'} (hk' : k' ∈ integralAdelicUnitaryGroup E n')
    (hk'S : k' ∈ finiteAdelicUnitaryGroup.supportedOn E n' (S ∪ conjPlace ⁻¹' S))
    {f : W.spaceOfData (pairSigns s' s)} (hf : W.projOn _ S f = f) :
    W.pairWeilRep s s' a b h₄ h₇
        (adelicUnitaryGroup.ofFinite E s k, adelicUnitaryGroup.ofFinite E s' k') f =
      (pairCharacter s s' a b
        (adelicUnitaryGroup.ofFinite E s k, adelicUnitaryGroup.ofFinite E s' k') : ℂ) • f := by
  rw [pairWeilRep_apply, ← adelicUnitaryGroup.ofFinite_finitePart_onHom_ofFinite,
    W.dataWeilRep_ofFinite_eq_self h₄ h₇
      (adelicUnitaryGroup.finitePart_onHom_mem_supportedOn (p := (_, _))
        (by rwa [adelicUnitaryGroup.finitePart_ofFinite])
        (by rwa [adelicUnitaryGroup.finitePart_ofFinite]))
      (adelicUnitaryGroup.finitePart_onHom_ofFinite_mem_integralAdelicUnitaryGroup hk hk') hf]

end TauCeti.WeilData
