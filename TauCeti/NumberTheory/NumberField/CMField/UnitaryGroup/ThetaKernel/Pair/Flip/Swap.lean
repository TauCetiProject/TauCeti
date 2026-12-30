/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.UnitaryGenerator
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Scalar
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.Flip.Modulus
import TauCeti.NumberTheory.NumberField.CMField.IntegralAdeleNorm
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ThetaFunctional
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
(`TauCeti.WeilData.exists_conj_modKernel_eq_swap`).

The proof composes negation of the source `V ↦ V⁻`
(`TauCeti.WeilData.exists_norm_eq_one_conj_modKernel_eq_mul_modKernel_neg`), using a unit `u` of
`Ô` with `conj u · u = -1` (`IsCMField.exists_star_mul_self_eq_neg_one`), with the flip of the pair
`(V⁻, T)` (`TauCeti.WeilData.exists_modKernel_eq_mul_modKernel_pairFlip`) for the unit `c = -u`.
Since `conj (-u) · u = 1`, the flipped space `(V⁻)^♭` is `V` moved by `conj α / α`, the factors
`[u⁻¹]` and `[conj (-u)]` cancel in the Fourier sum, and the characters `(a, b)` return to `(b, a)`.

## Main definitions

* `TauCeti.WeilData.flipMove`: the scalar `conj α / α` in `G_f(n)`.
* `TauCeti.WeilData.flipScalar`: the flip scalar `(conj α / α) z⁻¹` in `G_f(n)` for a modulus `𝔪`.

## Main results

* `TauCeti.WeilData.exists_conj_modKernel_eq_swap`:
  `conj θ^{V,T}_{a,b}[Ψ, P](g, h) = C θ^{T,V}_{b,a}[Ψ̂, P′](h, g · f)` with
  `|C|² · #(R_𝔪^{n′ × n}) = 1`.

## Attribution

Adapted from `New.Modulus.flipScalar` and `New.Exchange.exists_conj_modKernel_eq_swap` in
`src/Lib/Weil/DualPair/Flip.lean` of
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

section FlipScalar

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)

/-- The scalar `conj α / α` in `G_f(n)` moving a framed hermitian space `V` to the flipped space
of its negative `V⁻`. -/
def flipMove (n : Type*) [Fintype n] [DecidableEq n] : finiteAdelicUnitaryGroup E n :=
  haveI : IsStarNormal (star W.α) := ⟨Commute.all _ _⟩
  finiteAdelicUnitaryGroup.scalar E n
    (unitarySubgroupUnitsEquiv ⟨star W.α * W.α⁻¹, by
      have h := Unitary.mul_star_inv_mem (star W.α)
      rwa [star_star] at h⟩)

/-- The scalar matrix of `flipMove` is `conj α / α`. -/
@[simp]
theorem coe_flipMove (n : Type*) [Fintype n] [DecidableEq n] :
    (W.flipMove n : GL n 𝔸ᶠ[E]) = GeneralLinearGroup.scalar n (star W.α * W.α⁻¹) := by
  rw [flipMove, finiteAdelicUnitaryGroup.coe_scalar, ← coe_unitarySubgroupUnitsEquiv_symm_apply,
    MulEquiv.symm_apply_apply]

/-- The **flip scalar** modulo `𝔪` on `n`: `conj α / α` times the inverse of the unitary generator
`t / conj t` of `𝔪`, a scalar element of `G_f(n)`. -/
def flipScalar (n : Type*) [Fintype n] [DecidableEq n] (𝔪 : Modulus E) :
    finiteAdelicUnitaryGroup E n :=
  W.flipMove n * (finiteAdelicUnitaryGroup.scalar E n 𝔪.unitaryGenerator)⁻¹

/-- The flip scalar modulo `𝔪` is `flipMove` times the inverse of the scalar of the unitary
generator of `𝔪`. -/
theorem flipScalar_def (n : Type*) [Fintype n] [DecidableEq n] (𝔪 : Modulus E) :
    W.flipScalar n 𝔪 =
      W.flipMove n * (finiteAdelicUnitaryGroup.scalar E n 𝔪.unitaryGenerator)⁻¹ :=
  (rfl)

/-- The scalar matrix of `flipScalar` is `(conj α / α) z⁻¹`, for the unitary generator `z` of `𝔪`.
-/
@[simp]
theorem coe_flipScalar (n : Type*) [Fintype n] [DecidableEq n] (𝔪 : Modulus E) :
    (W.flipScalar n 𝔪 : GL n 𝔸ᶠ[E]) = GeneralLinearGroup.scalar n
      (star W.α * W.α⁻¹ * (Unitary.toUnits 𝔪.unitaryGenerator)⁻¹) := by
  rw [flipScalar_def, Subgroup.coe_mul, InvMemClass.coe_inv, coe_flipMove,
    finiteAdelicUnitaryGroup.coe_scalar, ← map_inv, ← map_mul]

end FlipScalar

section Swap

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n n' : Type*} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {s : n → ℤˣ}
  {s' : n' → ℤˣ}

/-- If `conj u · u = -1`, then `conj (-u) · (-u) = -1`. -/
private theorem star_neg_mul_neg {u : (integralAdeles (𝓞 E) E)ˣ} (hu : star u * u = -1) :
    star (-u) * (-u) = -1 := by
  apply Units.ext
  have h := congrArg Units.val hu
  simp only [Units.val_mul, Units.coe_star, Units.val_neg, Units.val_one, star_neg, neg_mul,
    mul_neg, neg_neg] at h ⊢
  exact h

/-- Moving `V` by `flipMove` produces the flipped space of `V⁻` for the unit `-u`, where
`conj u · u = -1`. -/
private theorem op_flipMove_smul_eq_pairFlipSpace_neg {s₁ s₂ : n → ℤˣ} (hs : s₂ = -s₁)
    {u : (integralAdeles (𝓞 E) E)ˣ} (hu : star u * u = -1)
    (V : FramedHermitianSpace E s₂) (V₁ : FramedHermitianSpace E s₁)
    (hgram : V₁.gram = -V.gram) (hframe₁ : V₁.frame.1 = V.frame.1)
    (hframe₂ : (V₁.frame.2 : Matrix n n 𝔸ᶠ[E]) =
      ((u : integralAdeles (𝓞 E) E) : 𝔸ᶠ[E]) • (V.frame.2 : Matrix n n 𝔸ᶠ[E])) :
    op (adelicUnitaryGroup.ofFinite E s₂ (W.flipMove n)) • V =
      hs ▸ W.pairFlipSpace (star_neg_mul_neg hu) V₁ := by
  subst hs
  refine FramedHermitianSpace.ext ?_ (Prod.ext ?_ (Units.ext ?_))
  · rw [FramedHermitianSpace.gram_smul, gram_pairFlipSpace, hgram, neg_neg]
  · rw [FramedHermitianSpace.frame_smul_ofFinite_fst, frame_fst_pairFlipSpace, hframe₁]
  · rw [FramedHermitianSpace.frame_smul_ofFinite_snd, Units.val_mul, coe_flipMove,
      GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal,
      Matrix.mul_smul, Matrix.mul_one, val_frame_snd_pairFlipSpace, hframe₂, smul_smul,
      pairFlipScalar_def]
    congr 1
    have hu' := coe_star_mul_self_eq_neg_one hu
    simp only [Units.val_mul, Units.coe_star, Units.val_neg, star_mul', star_star, star_neg,
      NegMemClass.coe_neg]
    linear_combination (star (W.α : 𝔸ᶠ[E]) * ((W.α⁻¹ : (𝔸ᶠ[E])ˣ) : 𝔸ᶠ[E])) * hu'

/-- `ofFinite (W.flipMove n)` is central in `adelicUnitaryGroup E s`. -/
private theorem ofFinite_flipMove_mul_comm (g : adelicUnitaryGroup E s) :
    adelicUnitaryGroup.ofFinite E s (W.flipMove n) * g =
      g * adelicUnitaryGroup.ofFinite E s (W.flipMove n) := by
  have hfin (k : finiteAdelicUnitaryGroup E n) : W.flipMove n * k = k * W.flipMove n :=
    (finiteAdelicUnitaryGroup.commute_scalar _ k).eq
  rw [← adelicUnitaryGroup.ofFinite_finitePart_mul_ofInfinite_infinitePart
      (adelicUnitaryGroup.ofFinite E s (W.flipMove n) * g),
    ← adelicUnitaryGroup.ofFinite_finitePart_mul_ofInfinite_infinitePart
      (g * adelicUnitaryGroup.ofFinite E s (W.flipMove n))]
  simp only [map_mul, adelicUnitaryGroup.finitePart_ofFinite,
    adelicUnitaryGroup.infinitePart_ofFinite, one_mul, mul_one, hfin]

/-- Rewriting `(negEquiv (-s)).symm ((neg_neg s).symm ▸ g) = negEquiv s g`. -/
private theorem negEquiv_symm_eq_negEquiv (g : adelicUnitaryGroup E s) :
    (adelicUnitaryGroup.negEquiv E (-s)).symm ((neg_neg s).symm ▸ g) =
      adelicUnitaryGroup.negEquiv E s g := by
  rw [← adelicUnitaryGroup.ofFinite_finitePart_mul_ofInfinite_infinitePart
      ((adelicUnitaryGroup.negEquiv E (-s)).symm ((neg_neg s).symm ▸ g)),
    ← adelicUnitaryGroup.ofFinite_finitePart_mul_ofInfinite_infinitePart
      (adelicUnitaryGroup.negEquiv E s g)]
  congr 2
  · rw [adelicUnitaryGroup.finitePart_negEquiv]
    have h₂ : ∀ {s₂ : n → ℤˣ} (hs : s₂ = -(-s)) (x : adelicUnitaryGroup E s₂),
        adelicUnitaryGroup.finitePart E (-s)
          ((adelicUnitaryGroup.negEquiv E (-s)).symm (hs ▸ x)) =
        adelicUnitaryGroup.finitePart E s₂ x := by
      intro s₂ hs x
      subst hs
      exact adelicUnitaryGroup.finitePart_negEquiv_symm x
    exact h₂ (neg_neg s).symm g
  · apply Subtype.ext
    rw [adelicUnitaryGroup.infinitePart_negEquiv, infiniteAdelicUnitaryGroup.coe_negEquiv]
    have h₁ : ∀ {s₂ : n → ℤˣ} (hs : s₂ = -(-s)) (x : adelicUnitaryGroup E s₂),
        ((adelicUnitaryGroup.infinitePart E (-s)
          ((adelicUnitaryGroup.negEquiv E (-s)).symm (hs ▸ x)) :
          infiniteAdelicUnitaryGroup E (-s)) : GL n (InfiniteAdeleRing E)) =
        ((adelicUnitaryGroup.infinitePart E s₂ x :
          infiniteAdelicUnitaryGroup E s₂) : GL n (InfiniteAdeleRing E)) := by
      intro s₂ hs x
      subst hs
      rw [adelicUnitaryGroup.infinitePart_negEquiv_symm,
        infiniteAdelicUnitaryGroup.coe_negEquiv_symm]
    exact h₁ (neg_neg s).symm g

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
  refine Fintype.sum_equiv (MulAction.toPerm uq).symm _ _ fun x ↦ ?_
  have h1 : Ideal.Quotient.mk (completedIdeal E 𝔪.finitePart) ↑u⁻¹ • x =
      (MulAction.toPerm uq).symm x := by
    ext p
    simp [uq, MulAction.toPerm_symm_apply, Units.smul_def, smul_eq_mul]
  have hstar : star ((-u : (integralAdeles (𝓞 E) E)ˣ) : integralAdeles (𝓞 E) E) *
      (u : integralAdeles (𝓞 E) E) = 1 := by
    have h := congrArg Units.val hu
    simp only [Units.val_mul, Units.coe_star, Units.val_neg, Units.val_one, star_neg,
      neg_mul] at h ⊢
    rw [h, neg_neg]
  have hmul : Ideal.Quotient.mk (completedIdeal E 𝔪.finitePart)
        (star ((-u : (integralAdeles (𝓞 E) E)ˣ) : integralAdeles (𝓞 E) E)) *
      (uq : integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) = 1 := by
    rw [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, ← map_mul, hstar,
      map_one]
  have h2 : Ideal.Quotient.mk (completedIdeal E 𝔪.finitePart)
        (star ((-u : (integralAdeles (𝓞 E) E)ˣ) : integralAdeles (𝓞 E) E)) =
      (uq⁻¹ : (integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart)ˣ) := by
    rw [← mul_one (Ideal.Quotient.mk (completedIdeal E 𝔪.finitePart) _),
      ← Units.mul_inv uq, ← mul_assoc, hmul, one_mul]
  rw [h1]
  congr 1
  refine congrArg (fun c : Circle ↦ (c : ℂ)) (congrArg _ (congrArg (y ⬝ᵥ ·) ?_))
  ext q
  simp only [h2, MulAction.toPerm_symm_apply, Pi.smul_apply, Units.smul_def, smul_eq_mul]

variable [DecidableEq (InfinitePlace E)] {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
  (h₇ : IsPrimitiveRoot ζ₇ 7)

/-- `exists_modKernel_eq_mul_modKernel_pairFlip` with `s₂ = -s₁` abstracted so `V` can keep its
original sign type `s` when `s₁ = -s`. -/
private theorem exists_modKernel_eq_mul_modKernel_pairFlip_of_eq {s₁ s₂ : n → ℤˣ} (hs : s₂ = -s₁)
    {c : (integralAdeles (𝓞 E) E)ˣ} (hc : star c * c = -1) {𝔪 : Modulus E} (h𝔪 : 𝔪.IsConjFree)
    (b : normOneAutomorphicCharacters E) (V₁ : FramedHermitianSpace E s₁)
    (T : FramedHermitianSpace E s') (V₂ : FramedHermitianSpace E s₂)
    (hl : op (adelicUnitaryGroup.ofFinite E s₂ (W.flipMove n)) • V₂ =
      hs ▸ W.pairFlipSpace hc V₁)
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
            ((adelicUnitaryGroup.negEquiv E s₁).symm (hs ▸ g), h) =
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
  obtain ⟨C, hC, hpair⟩ := W.exists_modKernel_eq_mul_modKernel_pairFlip hc h𝔪
    𝔪.toFractionalIdeal_generator b h₄ h₇ V₁ T hl hθ₁ hθ₂
    (finiteAdelicUnitaryGroup.coe_scalar 𝔪.unitaryGenerator)
    (fun v hv ↦ 𝔪.unitsProj_toUnits_unitaryGenerator_of_notMem hv)
    (by rw [Unitary.val_toUnits_apply]; exact h𝔪.indicatorOne_mul_unitaryGenerator)
  refine ⟨C, hC, fun a Ψ P g h ↦ ?_⟩
  have harg : adelicUnitaryGroup.ofFinite E (-s₁) (W.flipMove n) *
      adelicUnitaryGroup.negEquiv E s₁
        ((adelicUnitaryGroup.negEquiv E s₁).symm g *
          (adelicUnitaryGroup.ofFinite E s₁
            (finiteAdelicUnitaryGroup.scalar E n 𝔪.unitaryGenerator))⁻¹) =
      g * adelicUnitaryGroup.ofFinite E (-s₁) (W.flipScalar n 𝔪) := by
    rw [map_mul, map_inv, ContinuousMulEquiv.apply_symm_apply, adelicUnitaryGroup.negEquiv_ofFinite,
      flipScalar_def, map_mul, map_inv, ← mul_assoc, W.ofFinite_flipMove_mul_comm g, mul_assoc]
  simpa only [harg] using hpair a Ψ P ((adelicUnitaryGroup.negEquiv E s₁).symm g) h

/-- **Reversal of a dual pair for theta kernels modulo `𝔪`.** Let `E` contain a primitive fourth
and a primitive seventh root of unity, `V` and `T` be framed hermitian spaces of signs `s` and `s′`
on `n` and `n′`, and `𝔪` be a conjugation-free modulus. For theta functionals `θ` of `Hom(V, T)`
and `θ′` of `Hom(T, V)` and a character `b` of `[U(1)]`, there is `C` with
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
  have hl := W.op_flipMove_smul_eq_pairFlipSpace_neg (neg_neg s).symm hu V V₁
    (V.gram_neg _) (V.frame_fst_neg _) (V.val_frame_snd_neg _)
  obtain ⟨C, hC, hflip⟩ := W.exists_modKernel_eq_mul_modKernel_pairFlip_of_eq h₄ h₇
    (neg_neg s).symm (star_neg_mul_neg hu) h𝔪
    (b⁻¹ * normOneAutomorphicRestriction W.υ ^ Fintype.card n') V₁ T V hl hθ₁ hθ'
  refine ⟨c * C, ?_, fun a Ψ P g h ↦ ?_⟩
  · rw [norm_mul, hc, one_mul, hC]
  · rw [hneg a b 𝔪 h𝔪 Ψ P g h, ← negEquiv_symm_eq_negEquiv g,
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
