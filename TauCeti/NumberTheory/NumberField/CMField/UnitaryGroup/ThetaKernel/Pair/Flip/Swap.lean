/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ProductsAndTransport.Flip.Move
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.Flip.Modulus
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.Neg

/-!
# Reversal of a dual pair for theta kernels modulo an ideal

Let `E` be a CM field containing a primitive fourth and a primitive seventh root of unity, with Weil
data `(j, α, υ)`, and let `V` and `T` be hermitian spaces with adelic frames of signs `s` and `s′`
on `n` and `n′`. Let `𝔪` be a conjugation-free modulus with residues `R_𝔪 = Ô / 𝔪 Ô`, and let
`z = t / conj t` be the unitary generator of `𝔪` (`Modulus.unitaryGenerator`).

With the scalar `conj α / α` (`TauCeti.WeilData.flipMove`) and the flip scalar
`f = (conj α / α) z⁻¹` (`TauCeti.WeilData.flipScalar`) in `G_f(n)`, the complex conjugate of the
theta kernel modulo `𝔪` of `(V, T)` with characters `(a, b)` is a constant `C` with
`|C|² · #(R_𝔪^{n′ × n}) = 1` times the theta kernel modulo `𝔪` of `(T, V)` with characters `(b, a)`,
evaluated at `(h, g · f)`, with the discrete Fourier transform of `conj ∘ Ψ` for the primitive
additive character `completedIdealAddChar` of `R_𝔪`, and the signed transpose of `conj P`
(`TauCeti.WeilData.exists_conj_modKernel_eq_swap`). Here the theta functionals of `Hom(V, T)` and
`Hom(T, V)` defining the two kernels are normalized by right-invariant probability measures on the
quotients of the adelic spaces by their rational vectors; the value of `|C|` depends on this
normalization.

The proof composes negation of the source `V ↦ V⁻`
(`TauCeti.WeilData.exists_norm_eq_one_conj_modKernel_eq_mul_modKernel_neg`), using a unit `u` of
`Ô` with `conj u · u = -1` (`IsCMField.exists_star_mul_self_eq_neg_one`), with the flip of the pair
`(V⁻, T)` (`TauCeti.WeilData.exists_modKernel_eq_mul_modKernel_pairFlip`) for the unit `c = -u`.
Since `conj (-u) · u = 1`, the flipped space `(V⁻)^♭` is `V` moved by `conj α / α`, the factors
`[u⁻¹]` and `[conj (-u)]` cancel in the Fourier sum, and the characters `(a, b)` return to `(b, a)`.

## Main results

* `TauCeti.WeilData.exists_modKernel_neg_eq_mul_modKernel_swap`:
  `θ^{V⁻,T}_{a,b}[Ψ, P](g⁻, h) = C θ^{T,V}_{b⁻¹ υ₁^{|n′|}, a⁻¹ υ₁^{|n|}}[Ψ̂, P′](h, g · f)`
  with `|C|² · #(R_𝔪^{n′ × n}) = 1`.
* `TauCeti.WeilData.exists_conj_modKernel_eq_swap`:
  `conj θ^{V,T}_{a,b}[Ψ, P](g, h) = C θ^{T,V}_{b,a}[Ψ̂, P′](h, g · f)` with
  `|C|² · #(R_𝔪^{n′ × n}) = 1`.

## Attribution

Adapted from `New.Modulus.exists_modKernel_flip` and `New.Exchange.exists_conj_modKernel_eq_swap`
in `src/Lib/Weil/DualPair/Flip.lean` of
https://github.com/leanprover-community/riemann-hypothesis (commit `bc0e48a9c6`, Apache 2.0; it
descends from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC). There the theta
functionals are fixed by the spaces and `normNegOne` is chosen globally; here the theta functionals
are parameters and the norm-`-1` unit is obtained from the primitive fourth and seventh roots.
-/

public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
open NumberField NumberField.IsCMField Matrix Matrix.GeneralLinearGroup TauCeti.GlobalNumberFields
open TauCeti.GlobalNumberFields.HeckeCharacter MeasureTheory
open MulOpposite (op)
open scoped NumberField.AdeleRing ComplexConjugate nonZeroDivisors

namespace TauCeti.WeilData

open ReproducingModel

section Swap

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n n' : Type*} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {s : n → ℤˣ}
  {s' : n' → ℤˣ}

/-- Re-indexing the Fourier sum by `x ↦ [u] • x` cancels `[u⁻¹]` against `[conj (-u)]`. -/
private theorem fourier_conj_cancel {u : (integralAdeles (𝓞 E) E)ˣ} (hu : star u * u = -1)
    {𝔪 : Modulus E}
    [Fintype (integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart)]
    (Ψ : (n' × n → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ)
    (y : n × n' → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) :
    ∑ x, conj (Ψ (Ideal.Quotient.mk (completedIdeal E 𝔪.finitePart) ↑u⁻¹ • x)) *
        (completedIdealAddChar W.selfDualAddChar W.forall_selfDualAddChar_mul_eq_one_iff
          𝔪.finitePart_ne_bot 𝔪.toFractionalIdeal_generator
          (y ⬝ᵥ fun q : n × n' ↦
            Ideal.Quotient.mk (completedIdeal E 𝔪.finitePart)
              (star ((-u : (integralAdeles (𝓞 E) E)ˣ) : integralAdeles (𝓞 E) E)) *
              x q.swap) : ℂ) =
      ∑ x, conj (Ψ x) *
        (completedIdealAddChar W.selfDualAddChar W.forall_selfDualAddChar_mul_eq_one_iff
          𝔪.finitePart_ne_bot 𝔪.toFractionalIdeal_generator
          (y ⬝ᵥ fun q : n × n' ↦ x q.swap) : ℂ) := by
  let uq : (integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart)ˣ :=
    Units.map (Ideal.Quotient.mk (completedIdeal E 𝔪.finitePart)).toMonoidHom u
  -- both `[u⁻¹]` and `[conj (-u)]` are the inverse of the unit `[u]`
  have hinv : Ideal.Quotient.mk (completedIdeal E 𝔪.finitePart) ↑u⁻¹ = ↑uq⁻¹ :=
    (Units.coe_map_inv _ u).symm
  have hstar : star (-u) = u⁻¹ :=
    eq_inv_of_mul_eq_one_left (by rw [Units.star_neg, neg_mul, hu, neg_neg])
  refine Fintype.sum_equiv (MulAction.toPerm uq⁻¹) _ _ fun x ↦ ?_
  rw [← Units.coe_star, hstar, hinv]
  simp only [MulAction.toPerm_apply, Units.smul_def, Pi.smul_apply, smul_eq_mul]

variable [DecidableEq (InfinitePlace E)] {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
  (h₇ : IsPrimitiveRoot ζ₇ 7)

/-- `exists_modKernel_eq_mul_modKernel_pairFlip` with `s₂ = -s₁` abstracted so `V` can keep its
original sign type `s` when `s₁ = -s`. -/
private theorem exists_modKernel_eq_mul_modKernel_pairFlip_of_eq {s₁ s₂ : n → ℤˣ} (hs : s₂ = -s₁)
    {c : (integralAdeles (𝓞 E) E)ˣ} (hc : star c * c = -1) {𝔪 : Modulus E} (h𝔪 : 𝔪.IsConjFree)
    (b : normOneAutomorphicCharacters E) (V₁ : FramedHermitianSpace E s₁)
    (T : FramedHermitianSpace E s') (V₂ : FramedHermitianSpace E s₂)
    (hl : op (adelicUnitaryGroup.ofFinite E s₂ (W.flipMove n)) • V₂ =
      (W.pairFlipSpace hc V₁).castSigns hs.symm)
    {ν₁ : Measure (((n' × n → InfiniteAdeleRing E) × (n' × n → 𝔸ᶠ[E])) ⧸
      (V₁.hom T).rationalVectors.range)} [IsProbabilityMeasure ν₁] [ν₁.IsAddRightInvariant]
    {θ₁ : W.spaceOfData (pairSigns s' s₁) →L[ℂ] ℂ}
    (hθ₁ : IsThetaFunctional (V₁.hom T).rationalVectors ν₁ θ₁)
    {ν₂ : Measure (((n × n' → InfiniteAdeleRing E) × (n × n' → 𝔸ᶠ[E])) ⧸
      (T.hom V₂).rationalVectors.range)} [IsProbabilityMeasure ν₂] [ν₂.IsAddRightInvariant]
    {θ₂ : W.spaceOfData (pairSigns s₂ s') →L[ℂ] ℂ}
    (hθ₂ : IsThetaFunctional (T.hom V₂).rationalVectors ν₂ θ₂)
    [Fintype (integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart)] :
    ∃ C : ℂ, ‖C‖ ^ 2 * Fintype.card (n' × n → integralAdeles (𝓞 E) E ⧸
      completedIdeal E 𝔪.finitePart) = 1 ∧ ∀ (a : normOneAutomorphicCharacters E)
      (Ψ : (n' × n → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ)
      (P : MvPolynomial (InfinitePlace E × n' × n) ℂ) (g : adelicUnitaryGroup E s₂)
      (h : adelicUnitaryGroup E s'),
        W.modKernel a b h₄ h₇ θ₁ h𝔪 Ψ P
            ((adelicUnitaryGroup.negEquivOfEq hs).symm g, h) =
          C * W.modKernel (b⁻¹ * normOneAutomorphicRestriction W.υ ^ Fintype.card n')
            (a⁻¹ * normOneAutomorphicRestriction W.υ ^ Fintype.card n) h₄ h₇ θ₂ h𝔪
            (fun y ↦ ∑ x, Ψ x * (completedIdealAddChar W.selfDualAddChar
              W.forall_selfDualAddChar_mul_eq_one_iff 𝔪.finitePart_ne_bot
                𝔪.toFractionalIdeal_generator
              (y ⬝ᵥ fun q : n × n' ↦
                Ideal.Quotient.mk _ (star (c : integralAdeles (𝓞 E) E)) * x q.swap) : ℂ))
            (Fock.pairFlipPoly s' s₁ (InfinitePlace E) ℂ P)
            (h, g * adelicUnitaryGroup.ofFinite E s₂ (W.flipScalar n 𝔪)) := by
  subst hs
  rw [FramedHermitianSpace.castSigns_rfl] at hl
  obtain ⟨C, hC, hpair⟩ := W.exists_modKernel_eq_mul_modKernel_pairFlip hc h𝔪
    𝔪.toFractionalIdeal_generator b h₄ h₇ V₁ T hl hθ₁ hθ₂
    (finiteAdelicUnitaryGroup.coe_scalar 𝔪.unitaryGenerator)
    (fun v hv ↦ 𝔪.unitsProj_toUnits_unitaryGenerator_of_notMem hv)
    (by rw [Unitary.val_toUnits_apply]; exact h𝔪.indicatorOne_mul_unitaryGenerator)
  refine ⟨C, hC, fun a Ψ P g h ↦ ?_⟩
  have h' := hpair a Ψ P ((adelicUnitaryGroup.negEquiv E s₁).symm g) h
  rw [ofFinite_flipMove_mul_negEquiv, ContinuousMulEquiv.apply_symm_apply] at h'
  rwa [adelicUnitaryGroup.negEquivOfEq_rfl]

/-- **Flipping the negative of a space in a dual pair modulo `𝔪`.** Let `E` contain a primitive
fourth and a primitive seventh root of unity, `V` and `T` be framed hermitian spaces of signs `s`
and `s′` on `n` and `n′`, `u` be a unit of `Ô` with `conj u · u = -1`, `V⁻` be the negative of `V`
with finite frame multiplied by `u`, and `𝔪` be a conjugation-free modulus. For theta functionals
`θ₁` of `Hom(V⁻, T)` and `θ₂` of `Hom(T, V)`, each normalized by a right-invariant probability
measure on the quotient of the adelic space by its rational vectors, and a character `b` of
`[U(1)]`, there is `C` with `|C|² · #(R_𝔪^{n′ × n}) = 1` such that for every character `a`,
function `Ψ` on `n′ × n` matrices over `R_𝔪 = Ô / 𝔪 Ô`, polynomial `P`, and
`(g, h) ∈ G(s) × G(s′)`:
`θ^{V⁻,T}_{a,b}[Ψ, P](g⁻, h) = C θ^{T,V}_{b⁻¹ υ₁^{|n′|}, a⁻¹ υ₁^{|n|}}[Ψ̂, P′](h, g · f)`,
where `Ψ̂(y) = Σ_x Ψ(x) · ψ_𝔪(y · (conj (-u) · xᵀ))` for the primitive character `ψ_𝔪` of `R_𝔪`,
`P′` is the signed transpose `Fock.pairFlipPoly s′ (-s)` of `P`, and `f = W.flipScalar n 𝔪` is
the flip scalar of `𝔪`. -/
theorem exists_modKernel_neg_eq_mul_modKernel_swap {u : (integralAdeles (𝓞 E) E)ˣ}
    (hu : star u * u = -1) (V : FramedHermitianSpace E s) (T : FramedHermitianSpace E s')
    {𝔪 : Modulus E} (h𝔪 : 𝔪.IsConjFree)
    {ν₁ : Measure (((n' × n → InfiniteAdeleRing E) × (n' × n → 𝔸ᶠ[E])) ⧸
      ((V.neg (coe_star_mul_self_eq_neg_one hu)).hom T).rationalVectors.range)}
    [IsProbabilityMeasure ν₁] [ν₁.IsAddRightInvariant]
    {θ₁ : W.spaceOfData (pairSigns s' (-s)) →L[ℂ] ℂ}
    (hθ₁ : IsThetaFunctional ((V.neg (coe_star_mul_self_eq_neg_one hu)).hom T).rationalVectors
      ν₁ θ₁)
    {ν₂ : Measure (((n × n' → InfiniteAdeleRing E) × (n × n' → 𝔸ᶠ[E])) ⧸
      (T.hom V).rationalVectors.range)} [IsProbabilityMeasure ν₂] [ν₂.IsAddRightInvariant]
    {θ₂ : W.spaceOfData (pairSigns s s') →L[ℂ] ℂ}
    (hθ₂ : IsThetaFunctional (T.hom V).rationalVectors ν₂ θ₂)
    (b : normOneAutomorphicCharacters E)
    [Fintype (integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart)] :
    ∃ C : ℂ, ‖C‖ ^ 2 * Fintype.card (n' × n → integralAdeles (𝓞 E) E ⧸
      completedIdeal E 𝔪.finitePart) = 1 ∧
      ∀ (a : normOneAutomorphicCharacters E)
        (Ψ : (n' × n → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ)
        (P : MvPolynomial (InfinitePlace E × n' × n) ℂ) (g : adelicUnitaryGroup E s)
        (h : adelicUnitaryGroup E s'),
        W.modKernel a b h₄ h₇ θ₁ h𝔪 Ψ P (adelicUnitaryGroup.negEquiv E s g, h) =
          C * W.modKernel (b⁻¹ * normOneAutomorphicRestriction W.υ ^ Fintype.card n')
            (a⁻¹ * normOneAutomorphicRestriction W.υ ^ Fintype.card n) h₄ h₇ θ₂ h𝔪
            (fun y ↦ ∑ x, Ψ x * (completedIdealAddChar W.selfDualAddChar
              W.forall_selfDualAddChar_mul_eq_one_iff 𝔪.finitePart_ne_bot
                𝔪.toFractionalIdeal_generator
              (y ⬝ᵥ fun q : n × n' ↦
                Ideal.Quotient.mk _ (star ((-u : (integralAdeles (𝓞 E) E)ˣ) :
                  integralAdeles (𝓞 E) E)) * x q.swap) : ℂ))
            (Fock.pairFlipPoly s' (-s) (InfinitePlace E) ℂ P)
            (h, g * adelicUnitaryGroup.ofFinite E s (W.flipScalar n 𝔪)) := by
  simpa only [adelicUnitaryGroup.symm_negEquivOfEq_neg_neg] using
    W.exists_modKernel_eq_mul_modKernel_pairFlip_of_eq h₄ h₇ (neg_neg s).symm
      ((Units.star_neg_mul_neg u).trans hu) h𝔪 b (V.neg (coe_star_mul_self_eq_neg_one hu)) T V
      (W.op_flipMove_smul_eq_pairFlipSpace_neg hu V) hθ₁ hθ₂

/-- **Reversal of a dual pair for theta kernels modulo `𝔪`.** Let `E` contain a primitive fourth
and a primitive seventh root of unity, `V` and `T` be framed hermitian spaces of signs `s` and `s′`
on `n` and `n′`, and `𝔪` be a conjugation-free modulus. For theta functionals `θ` of `Hom(V, T)`
and `θ′` of `Hom(T, V)`, each normalized by a right-invariant probability measure on the quotient
of the adelic space by its rational vectors, and a character `b` of `[U(1)]`, there is `C` with
`|C|² · #(R_𝔪^{n′ × n}) = 1` such that for every character `a`, function `Ψ` on `n′ × n` matrices
over `R_𝔪 = Ô / 𝔪 Ô`, polynomial `P`, and `(g, h) ∈ G(s) × G(s′)`:
`conj θ^{V,T}_{a,b}[Ψ, P](g, h) = C θ^{T,V}_{b,a}[Ψ̂, P′](h, g · f)`,
where `Ψ̂(y) = Σ_x conj (Ψ x) · ψ_𝔪(y · xᵀ)` for the primitive character `ψ_𝔪` of `R_𝔪`, `P′` is
the signed transpose `Fock.pairFlipPoly s′ (-s)` of `conj P`, and `f = W.flipScalar n 𝔪` is the
flip scalar of `𝔪`. -/
theorem exists_conj_modKernel_eq_swap (V : FramedHermitianSpace E s)
    (T : FramedHermitianSpace E s') {𝔪 : Modulus E} (h𝔪 : 𝔪.IsConjFree)
    {ν : Measure (((n' × n → InfiniteAdeleRing E) × (n' × n → 𝔸ᶠ[E])) ⧸
      (V.hom T).rationalVectors.range)} [IsProbabilityMeasure ν] [ν.IsAddRightInvariant]
    {θ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ}
    (hθ : IsThetaFunctional (V.hom T).rationalVectors ν θ)
    {ν' : Measure (((n × n' → InfiniteAdeleRing E) × (n × n' → 𝔸ᶠ[E])) ⧸
      (T.hom V).rationalVectors.range)} [IsProbabilityMeasure ν'] [ν'.IsAddRightInvariant]
    {θ' : W.spaceOfData (pairSigns s s') →L[ℂ] ℂ}
    (hθ' : IsThetaFunctional (T.hom V).rationalVectors ν' θ')
    (b : normOneAutomorphicCharacters E)
    [Fintype (integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart)] :
    ∃ C : ℂ, ‖C‖ ^ 2 * Fintype.card (n' × n → integralAdeles (𝓞 E) E ⧸
      completedIdeal E 𝔪.finitePart) = 1 ∧
      ∀ (a : normOneAutomorphicCharacters E)
        (Ψ : (n' × n → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ)
        (P : MvPolynomial (InfinitePlace E × n' × n) ℂ) (g : adelicUnitaryGroup E s)
        (h : adelicUnitaryGroup E s'),
        conj (W.modKernel a b h₄ h₇ θ h𝔪 Ψ P (g, h)) =
          C * W.modKernel b a h₄ h₇ θ' h𝔪
            (fun y ↦ ∑ x, conj (Ψ x) * (completedIdealAddChar W.selfDualAddChar
              W.forall_selfDualAddChar_mul_eq_one_iff 𝔪.finitePart_ne_bot
                𝔪.toFractionalIdeal_generator
              (y ⬝ᵥ fun q : n × n' ↦ x q.swap) : ℂ))
            (Fock.pairFlipPoly s' (-s) (InfinitePlace E) ℂ (MvPolynomial.map (starRingEnd ℂ) P))
            (h, g * adelicUnitaryGroup.ofFinite E s (W.flipScalar n 𝔪)) := by
  obtain ⟨u, hu⟩ := exists_star_mul_self_eq_neg_one h₄ h₇
  let V₁ : FramedHermitianSpace E (-s) := V.neg (coe_star_mul_self_eq_neg_one hu)
  obtain ⟨ν₁, θ₁, _, _, hθ₁⟩ := W.exists_isProbabilityMeasure_isThetaFunctional (V₁.hom T)
  obtain ⟨c, hc, hneg⟩ := W.exists_norm_eq_one_conj_modKernel_eq_mul_modKernel_neg hu V T h₄ h₇
    hθ hθ₁
  obtain ⟨C, hC, hflip⟩ := W.exists_modKernel_neg_eq_mul_modKernel_swap h₄ h₇ hu V T h𝔪 hθ₁ hθ'
    (b⁻¹ * normOneAutomorphicRestriction W.υ ^ Fintype.card n')
  refine ⟨c * C, ?_, fun a Ψ P g h ↦ ?_⟩
  · rw [norm_mul, hc, one_mul, hC]
  · rw [hneg a b 𝔪 h𝔪 Ψ P g h,
      hflip (a⁻¹ * normOneAutomorphicRestriction W.υ ^ Fintype.card n)
        (fun r ↦ conj (Ψ (Ideal.Quotient.mk (completedIdeal E 𝔪.finitePart) ↑u⁻¹ • r)))
        (MvPolynomial.map (starRingEnd ℂ) P) g h,
      ← mul_assoc]
    have hchars_b :
        (b⁻¹ * normOneAutomorphicRestriction W.υ ^ Fintype.card n')⁻¹ *
          normOneAutomorphicRestriction W.υ ^ Fintype.card n' = b := by
      rw [mul_inv, inv_inv, inv_mul_cancel_right]
    have hchars_a :
        (a⁻¹ * normOneAutomorphicRestriction W.υ ^ Fintype.card n)⁻¹ *
          normOneAutomorphicRestriction W.υ ^ Fintype.card n = a := by
      rw [mul_inv, inv_inv, inv_mul_cancel_right]
    rw [hchars_b, hchars_a]
    congr 2
    funext y
    exact W.fourier_conj_cancel hu Ψ y

end Swap

end TauCeti.WeilData
