/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.NamedData.WeilAction
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.Pair.Basic
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.Hom.IntegralOn
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Idempotent.Kronecker
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Determinant.SupportedOn
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.Data.AdelicChar

/-!
# Integral and supported finite points of a dual pair on named data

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
(`TauCeti.adelicUnitaryGroup.finitePart_onHom_inv_smul_uncurry`). The companion law for integral
finite points on the image of `P^S` is `TauCeti.WeilData.pairWeilRep_ofFinite_eq_smul_of_projOn_eq`
in `TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.Pair.Laws`.

For finite points `g = (1, k)` and `h = (1, k′)` equal to `1` outside `S ∪ conj S`, the finite
part of `x ↦ h x g⁻¹` is supported on `S ∪ conj S`, so it acts on `Ψ·f` by renaming `Ψ` and a
scalar (`TauCeti.WeilData.dataWeilRep_ofFinite_schrodingerOp`). Let `k_S` be the matrix equal to
`k` at the places of `S` and to `1` elsewhere, and `d` the idele with finite part `det k_S` and
infinite part `1`. The determinant of `g` is `d / conj d`
(`TauCeti.adelicUnitaryGroup.det_ofFinite_eq_ideleDivConj_of_mem_supportedOn`), and the scalar is
`a_{|n|}(d′) b_{|n′|}(d)⁻¹ |d|^{|n′|/2} |d′|^{−|n|/2}`, where `a_m = a(· / conj ·) υ^{−m}`.

## Main results

* `TauCeti.WeilData.pairWeilRep_schrodingerOp_of_mem_integralOn`:
  `ω_{a,b}(g, h)(Ψ·f) = (Ψ ∘ u⁻¹)·ω_{a,b}(g, h) f` for `g_f`, `h_f` integral at the places of `S`.
* `TauCeti.WeilData.pairWeilRep_schrodingerOp_inv_mul_mul_of_mem_integralOn`: the same with the new
  name written on matrices as `X ↦ Ψ(h_f⁻¹ X g_f)`.
* `TauCeti.WeilData.pairWeilRep_ofFinite_schrodingerOp`: for `k ∈ G_f(n)`, `k′ ∈ G_f(n′)` equal to
  `1` outside `S ∪ conj S`, `ω_{a,b}((1, k), (1, k′))(Ψ·f)` is `(Ψ ∘ u⁻¹)·f` times
  `a(det k′) b(det k)⁻¹ · conj χ_𝔸(det(k′_S)^{|n|} det(k_S)^{−|n′|})`.
* `TauCeti.WeilData.pairWeilRep_ofFinite_schrodingerOp_eq_ofNormOneHom`: the same multiplier
  written as `a_{|n|}(d′) b_{|n′|}(d)⁻¹ |d|^{|n′|/2} |d′|^{−|n|/2}` for the ideles `d`, `d′` with
  finite parts `det k_S`, `det k′_S`, where `a_m = a(· / conj ·) υ^{−m}`.
* `TauCeti.WeilData.pairWeilRep_ofFinite_schrodingerOp_inv_mul_mul`: the same with the new name
  written on matrices as `X ↦ Ψ(k′⁻¹ X k)`, by
  `TauCeti.adelicUnitaryGroup.finitePart_onHom_ofFinite_inv_smul_eq_uncurry`.

## Attribution

Ported from `New.pairWeil_schrodingerOp_of_mem` and
`New.pairWeil_schrodingerOp_of_mem_supportedOn` in
`grh/src/Lib/Weil/DualPair/FiniteAction.lean` of grh-lean
(https://github.com/lsernau/grh-lean at commit 72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0,
Copyright 2026 Anthropic, PBC).
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
open NumberField TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter
open scoped NumberField.AdeleRing ComplexConjugate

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
      (adelicUnitaryGroup.finitePart_onHom_mem_integralOn hg hh)]

/-- **Integral pairs on named data, on matrices.** Let `S` be disjoint from its conjugate, `Ψ`
Schwartz–Bruhat above `S`, and `g ∈ G(s)`, `h ∈ G(s′)` with `(g_f)_w ∈ GL_n(𝒪_w)` and
`(h_f)_w ∈ GL_{n′}(𝒪_w)` at every place `w ∈ S`. Reading a vector on `n′ × n` as a matrix `X`,
`ω_{a,b}(g, h)(Ψ·f) = (X ↦ Ψ(h_f⁻¹ X g_f))·ω_{a,b}(g, h) f`. -/
theorem pairWeilRep_schrodingerOp_inv_mul_mul_of_mem_integralOn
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
            (funext fun x ↦ congrArg Ψ (adelicUnitaryGroup.finitePart_onHom_inv_smul_eq_uncurry
              (g, h) x))).mp (hΨ.comp_smul _))⟩
        (W.pairWeilRep s s' a b h₄ h₇ (g, h) f) := by
  rw [W.pairWeilRep_schrodingerOp_of_mem_integralOn a b h₄ h₇ hc hΨ hg hh]
  exact congrArg (W.schrodingerOp _ hc · _) (Subtype.ext (funext fun x ↦ congrArg Ψ
    (adelicUnitaryGroup.finitePart_onHom_inv_smul_eq_uncurry (g, h) x)))

/-- **Finite pairs supported on `S ∪ conj S` on named data.** Let `S` be disjoint from its
conjugate, `Ψ` Schwartz–Bruhat above `S`, and `k ∈ G_f(n)`, `k′ ∈ G_f(n′)` equal to `1` outside
`S ∪ conj S`. Let `k_S` be the matrix equal to `k` at the places of `S` and to `1` elsewhere, and
`χ_𝔸` the adelic character of the Weil data. Then `ω_{a,b}((1, k), (1, k′))(Ψ·f)` is
`a(det k′) b(det k)⁻¹ · conj χ_𝔸(det(k′_S)^{|n|} det(k_S)^{−|n′|})` times `(Ψ ∘ u⁻¹)·f`. Here `u` is
the finite part of `x ↦ (1, k′) x (1, k)⁻¹`; on matrices `u⁻¹ X = k′⁻¹ X k`
(`TauCeti.adelicUnitaryGroup.finitePart_onHom_inv_smul_uncurry`). -/
theorem pairWeilRep_ofFinite_schrodingerOp
    (hc : indicatorOne (K := E) S * star (indicatorOne (K := E) S) = 0)
    {Ψ : (n' × n → 𝔸ᶠ[E]) → ℂ} (hΨ : IsSchwartzBruhatAbove S Ψ) {k : finiteAdelicUnitaryGroup E n}
    (hk : k ∈ finiteAdelicUnitaryGroup.supportedOn E n (S ∪ conjPlace ⁻¹' S))
    {k' : finiteAdelicUnitaryGroup E n'}
    (hk' : k' ∈ finiteAdelicUnitaryGroup.supportedOn E n' (S ∪ conjPlace ⁻¹' S))
    (f : W.spaceOfData (pairSigns s' s)) :
    W.pairWeilRep s s' a b h₄ h₇ (adelicUnitaryGroup.ofFinite E s k,
        adelicUnitaryGroup.ofFinite E s' k')
        (W.schrodingerOp _ hc ⟨Ψ, W.mem_range_schrodingerCombination hc hΨ⟩ f) =
      ((pairCharacter s s' a b (adelicUnitaryGroup.ofFinite E s k,
          adelicUnitaryGroup.ofFinite E s' k') : ℂ) *
        conj (W.adelicChar.finitePart
          (Matrix.GeneralLinearGroup.det
              ((isIdempotentElem_indicatorOne S).cutGL (k' : GL n' 𝔸ᶠ[E])) ^ Fintype.card n *
            (Matrix.GeneralLinearGroup.det
              ((isIdempotentElem_indicatorOne S).cutGL (k : GL n 𝔸ᶠ[E])) ^
                Fintype.card n')⁻¹) : ℂ)) •
        W.schrodingerOp _ hc ⟨fun x ↦ Ψ ((adelicUnitaryGroup.finitePart E (pairSigns s' s)
            (adelicUnitaryGroup.onHom E s s' (adelicUnitaryGroup.ofFinite E s k,
              adelicUnitaryGroup.ofFinite E s' k')))⁻¹ • x),
          W.mem_range_schrodingerCombination hc (hΨ.comp_smul _)⟩ f := by
  conv_lhs => rw [pairWeilRep_apply, ← adelicUnitaryGroup.ofFinite_finitePart_onHom_ofFinite k k']
  rw [W.dataWeilRep_ofFinite_schrodingerOp h₄ h₇ hc hΨ
      (adelicUnitaryGroup.finitePart_onHom_mem_supportedOn
        (by rwa [adelicUnitaryGroup.finitePart_ofFinite])
        (by rwa [adelicUnitaryGroup.finitePart_ofFinite])),
    adelicUnitaryGroup.coe_finitePart_onHom_ofFinite_eq_kroneckerHom,
    IsIdempotentElem.cutGL_kroneckerHom, IsIdempotentElem.cutGL_inverseTranspose,
    Matrix.GeneralLinearGroup.det_kroneckerHom, Matrix.GeneralLinearGroup.det_inverseTranspose,
    inv_pow, smul_smul]

/-- **Finite pairs supported on `S ∪ conj S` on named data, with the splitting characters.** Let
`S` be disjoint from its conjugate, `Ψ` Schwartz–Bruhat above `S`, and `k ∈ G_f(n)`,
`k′ ∈ G_f(n′)` equal to `1` outside `S ∪ conj S`. Let `d` and `d′` be the ideles with finite parts
`det k_S` and `det k′_S` and infinite parts `1`, where `k_S` is the matrix equal to `k` at the
places of `S` and to `1` elsewhere. Then `ω_{a,b}((1, k), (1, k′))(Ψ·f)` is
`a_{|n|}(d′) b_{|n′|}(d)⁻¹ |d|^{|n′|/2} |d′|^{−|n|/2} · (Ψ ∘ u⁻¹)·f`,
where `a_m = a(· / conj ·) υ^{−m}` and `u` is the finite part of `x ↦ (1, k′) x (1, k)⁻¹`, acting on
matrices by `u⁻¹ X = k′⁻¹ X k` (`TauCeti.adelicUnitaryGroup.finitePart_onHom_inv_smul_uncurry`). -/
theorem pairWeilRep_ofFinite_schrodingerOp_eq_ofNormOneHom
    (hc : indicatorOne (K := E) S * star (indicatorOne (K := E) S) = 0)
    {Ψ : (n' × n → 𝔸ᶠ[E]) → ℂ} (hΨ : IsSchwartzBruhatAbove S Ψ) {k : finiteAdelicUnitaryGroup E n}
    (hk : k ∈ finiteAdelicUnitaryGroup.supportedOn E n (S ∪ conjPlace ⁻¹' S))
    {k' : finiteAdelicUnitaryGroup E n'}
    (hk' : k' ∈ finiteAdelicUnitaryGroup.supportedOn E n' (S ∪ conjPlace ⁻¹' S))
    (f : W.spaceOfData (pairSigns s' s)) :
    W.pairWeilRep s s' a b h₄ h₇ (adelicUnitaryGroup.ofFinite E s k,
        adelicUnitaryGroup.ofFinite E s' k')
        (W.schrodingerOp _ hc ⟨Ψ, W.mem_range_schrodingerCombination hc hΨ⟩ f) =
      (((ofNormOneHom a * W.υ⁻¹ ^ Fintype.card n) (IdeleGroup.ofFiniteIdele (𝓞 E) E
          (Matrix.GeneralLinearGroup.det
            ((isIdempotentElem_indicatorOne S).cutGL (k' : GL n' 𝔸ᶠ[E])))) : ℂ) *
        ((ofNormOneHom b * W.υ⁻¹ ^ Fintype.card n') (IdeleGroup.ofFiniteIdele (𝓞 E) E
          (Matrix.GeneralLinearGroup.det
            ((isIdempotentElem_indicatorOne S).cutGL (k : GL n 𝔸ᶠ[E])))) : ℂ)⁻¹ *
        (√((ideleNorm (IdeleGroup.ofFiniteIdele (𝓞 E) E (Matrix.GeneralLinearGroup.det
          ((isIdempotentElem_indicatorOne S).cutGL (k : GL n 𝔸ᶠ[E])))) : NNReal) : ℝ) : ℂ) ^
            Fintype.card n' *
        ((√((ideleNorm (IdeleGroup.ofFiniteIdele (𝓞 E) E (Matrix.GeneralLinearGroup.det
          ((isIdempotentElem_indicatorOne S).cutGL (k' : GL n' 𝔸ᶠ[E])))) : NNReal) : ℝ) : ℂ) ^
            Fintype.card n)⁻¹) •
        W.schrodingerOp _ hc ⟨fun x ↦ Ψ ((adelicUnitaryGroup.finitePart E (pairSigns s' s)
            (adelicUnitaryGroup.onHom E s s' (adelicUnitaryGroup.ofFinite E s k,
              adelicUnitaryGroup.ofFinite E s' k')))⁻¹ • x),
          W.mem_range_schrodingerCombination hc (hΨ.comp_smul _)⟩ f := by
  rw [W.pairWeilRep_ofFinite_schrodingerOp a b h₄ h₇ hc hΨ hk hk', pairCharacter_apply,
    adelicUnitaryGroup.det_ofFinite_eq_ideleDivConj_of_mem_supportedOn hc hk,
    adelicUnitaryGroup.det_ofFinite_eq_ideleDivConj_of_mem_supportedOn hc hk']
  congr 1
  simp only [map_mul, map_pow, map_inv, map_inv₀, Units.val_mul, Units.val_pow_eq_pow_val,
    Units.val_inv_eq_inv_val, HeckeCharacter.finitePart_apply, W.conj_adelicChar_mk,
    ← ofNormOneHom_apply_mk, _root_.mul_apply, _root_.pow_apply, _root_.inv_apply]
  simp only [mul_pow, inv_pow, mul_inv, inv_inv]
  ring

/-- For finite points `(1, k)` and `(1, k′)`, the inverse of the finite part of
`x ↦ (1, k′) x (1, k)⁻¹` acts on a vector on `n′ × n`, read as a matrix `X`, by `X ↦ k′⁻¹ X k`. -/
theorem _root_.TauCeti.adelicUnitaryGroup.finitePart_onHom_ofFinite_inv_smul_eq_uncurry
    (k : finiteAdelicUnitaryGroup E n) (k' : finiteAdelicUnitaryGroup E n')
    (x : n' × n → 𝔸ᶠ[E]) :
    (adelicUnitaryGroup.finitePart E (pairSigns s' s) (adelicUnitaryGroup.onHom E s s'
        (adelicUnitaryGroup.ofFinite E s k, adelicUnitaryGroup.ofFinite E s' k')))⁻¹ • x =
      Function.uncurry ((((k' : GL n' 𝔸ᶠ[E])⁻¹ : GL n' 𝔸ᶠ[E]) : Matrix n' n' 𝔸ᶠ[E]) *
        Matrix.of (Function.curry x) * ((k : GL n 𝔸ᶠ[E]) : Matrix n n 𝔸ᶠ[E])) := by
  simp only [adelicUnitaryGroup.finitePart_onHom_inv_smul_eq_uncurry,
    adelicUnitaryGroup.coe_ofFinite]

/-- **Finite pairs supported on `S ∪ conj S` on named data, on matrices.** Let `S` be disjoint from
its conjugate, `Ψ` Schwartz–Bruhat above `S`, and `k ∈ G_f(n)`, `k′ ∈ G_f(n′)` equal to `1` outside
`S ∪ conj S`. Let `d` and `d′` be the ideles with finite parts `det k_S` and `det k′_S` and infinite
parts `1`, where `k_S` is the matrix equal to `k` at the places of `S` and to `1` elsewhere.
Reading a vector on `n′ × n` as a matrix `X`, `ω_{a,b}((1, k), (1, k′))(Ψ·f)` is
`a_{|n|}(d′) b_{|n′|}(d)⁻¹ |d|^{|n′|/2} |d′|^{−|n|/2} · (X ↦ Ψ(k′⁻¹ X k))·f`, where
`a_m = a(· / conj ·) υ^{−m}`. -/
theorem pairWeilRep_ofFinite_schrodingerOp_inv_mul_mul
    (hc : indicatorOne (K := E) S * star (indicatorOne (K := E) S) = 0)
    {Ψ : (n' × n → 𝔸ᶠ[E]) → ℂ} (hΨ : IsSchwartzBruhatAbove S Ψ) {k : finiteAdelicUnitaryGroup E n}
    (hk : k ∈ finiteAdelicUnitaryGroup.supportedOn E n (S ∪ conjPlace ⁻¹' S))
    {k' : finiteAdelicUnitaryGroup E n'}
    (hk' : k' ∈ finiteAdelicUnitaryGroup.supportedOn E n' (S ∪ conjPlace ⁻¹' S))
    (f : W.spaceOfData (pairSigns s' s)) :
    W.pairWeilRep s s' a b h₄ h₇ (adelicUnitaryGroup.ofFinite E s k,
        adelicUnitaryGroup.ofFinite E s' k')
        (W.schrodingerOp _ hc ⟨Ψ, W.mem_range_schrodingerCombination hc hΨ⟩ f) =
      (((ofNormOneHom a * W.υ⁻¹ ^ Fintype.card n) (IdeleGroup.ofFiniteIdele (𝓞 E) E
          (Matrix.GeneralLinearGroup.det
            ((isIdempotentElem_indicatorOne S).cutGL (k' : GL n' 𝔸ᶠ[E])))) : ℂ) *
        ((ofNormOneHom b * W.υ⁻¹ ^ Fintype.card n') (IdeleGroup.ofFiniteIdele (𝓞 E) E
          (Matrix.GeneralLinearGroup.det
            ((isIdempotentElem_indicatorOne S).cutGL (k : GL n 𝔸ᶠ[E])))) : ℂ)⁻¹ *
        (√((ideleNorm (IdeleGroup.ofFiniteIdele (𝓞 E) E (Matrix.GeneralLinearGroup.det
          ((isIdempotentElem_indicatorOne S).cutGL (k : GL n 𝔸ᶠ[E])))) : NNReal) : ℝ) : ℂ) ^
            Fintype.card n' *
        ((√((ideleNorm (IdeleGroup.ofFiniteIdele (𝓞 E) E (Matrix.GeneralLinearGroup.det
          ((isIdempotentElem_indicatorOne S).cutGL (k' : GL n' 𝔸ᶠ[E])))) : NNReal) : ℝ) : ℂ) ^
            Fintype.card n)⁻¹) •
        W.schrodingerOp _ hc ⟨fun x ↦ Ψ (Function.uncurry
            ((((k' : GL n' 𝔸ᶠ[E])⁻¹ : GL n' 𝔸ᶠ[E]) : Matrix n' n' 𝔸ᶠ[E]) *
              Matrix.of (Function.curry x) *
              ((k : GL n 𝔸ᶠ[E]) : Matrix n n 𝔸ᶠ[E]))),
          W.mem_range_schrodingerCombination hc ((congrArg (IsSchwartzBruhatAbove S)
            (funext fun x ↦ congrArg Ψ
              (adelicUnitaryGroup.finitePart_onHom_ofFinite_inv_smul_eq_uncurry (s := s) (s' := s')
                k k' x))).mp (hΨ.comp_smul _))⟩ f := by
  rw [W.pairWeilRep_ofFinite_schrodingerOp_eq_ofNormOneHom a b h₄ h₇ hc hΨ hk hk']
  exact congrArg (_ • W.schrodingerOp _ hc · f) (Subtype.ext (funext fun x ↦ congrArg Ψ
    (adelicUnitaryGroup.finitePart_onHom_ofFinite_inv_smul_eq_uncurry (s := s) (s' := s') k k' x)))

end TauCeti.WeilData
