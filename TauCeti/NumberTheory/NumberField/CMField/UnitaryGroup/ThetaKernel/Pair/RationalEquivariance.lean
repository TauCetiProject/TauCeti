/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.Rational
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.Pair.Laws

/-!
# Rational equivariance of the kernel modulo an ideal

Let `E` be a CM field with a CM type `Φ` and Weil data `W`, `S`, `T` hermitian spaces with adelic
frames of signs `s`, `s′`, `a`, `b` automorphic characters of `U(1)` of weights `e`, `e′` (on
norm-one ideles with trivial finite part they are the weight characters of `e`, `e′`), and `θ` a
bounded form on the space of data invariant under the rational vectors of `Hom(S, T)`. Write
`θ^{a,b}[Ψ, P]` for the kernel modulo `𝔪` (`TauCeti.WeilData.modKernel`).

Moving the finite parts of finite points by rational points `γ ∈ Γ_S`, `γ′ ∈ Γ_T` is absorbed by
the invariance of `θ`, up to the real points `(γ_∞⁻¹, γ′_∞⁻¹)`; these act on the Fock vector
alone, by the real Weil action `ω_∞` of weights `e`, `e′`:

`θ^{a,b}[Ψ, P]((1, γ_f k), (1, γ′_f k′)) = θ_{a,b}(v ⊗ (lift Ψ · vac); (1, k), (1, k′))` with
`v = ω_∞(γ_∞⁻¹, γ′_∞⁻¹) v_P`.

If the signs of `S` and `T` are all one sign `ε`, then `ω_∞(γ_∞⁻¹, γ′_∞⁻¹) v_P` is `c · v_{P′}`
with `c = ∏_τ det τ(γ′⁻¹)^{e(τ)} · det τ(γ⁻¹)^{−e′(τ)}`. Here `τ` runs over the components at the
infinite places read through `Φ` (`TauCeti.fockUnitaryAt`), and `P′` is `P` with the variables
`x_τ` (an `n′ × n` matrix at each infinite place) replaced by `τ(γ′⁻¹)ᵀ x_τ τ(γ)ᵀ`. This
gives ThetaLiftChainsAndTheSeesawIdentity §1.7 (a)
(`TauCeti.WeilData.modKernel_ofFinite_finitePart_mul_of_mem_rationalPoints_of_forall_eq`):
as `det τ(γ′⁻¹)^{e(τ)} = (det τ(γ′))^{−e(τ)}` and `det τ(γ⁻¹)^{−e′(τ)} = (det τ(γ))^{e′(τ)}`, the
scalar of the theorem is the roadmap's `∏_τ τ(det γ′)^{−e(τ)} τ(det γ)^{e′(τ)}` once
`det τ(γ)` is read as `τ(det γ)`. For a general frame `τ(γ)` is the component of the adelic point
`γ`, that is, the rational element conjugated by the frame; identifying `det τ(γ)` with
`Φ_w(det γ)` for a rational point is left to the consumer.

## Main results

* `TauCeti.adelicUnitaryGroup.ofFinite_finitePart_mul`: `(1, g_f k) = g (1, k) (g_∞⁻¹, 1)`.
* `TauCeti.det_toSquareBlock_of_forall_eq`: the blocks of a matrix for one sign.
* `TauCeti.WeilData.pairWeilRep_ofInfinite_modDatum`: real points act on the datum modulo `𝔪`
  through its Fock vector.
* `TauCeti.WeilData.modKernel_ofFinite_finitePart_mul_of_mem_rationalPoints`: the law above.
* `TauCeti.WeilData.modKernel_ofFinite_finitePart_mul_of_mem_rationalPoints_of_forall_eq`: for
  signs all equal to one sign, rational points act on the polynomial by a two-sided substitution
  and a determinant scalar.

## Attribution

Adapted from `New.Rows.modKernelStdSpace_embFin_mul` in
`grh/src/New/UpperBound/Kernels/DefiniteKernelSize.lean` of grh-lean
(https://github.com/lsernau/grh-lean at commit 72fead102f663d5c7a407964a13dc0cf9d977207,
Apache 2.0, Copyright 2026 Anthropic, PBC). There the spaces are the standard definite spaces;
here they are any framed hermitian spaces, the form `θ` is any bounded form invariant under the
rational vectors, and the general law is stated before specialising to definite signs.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField NumberField.IsCMField Matrix
open TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter

namespace TauCeti

open ReproducingModel adelicUnitaryGroup

section Points

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {n : Type*} [Fintype n]
  [DecidableEq n] {s : n → ℤˣ}

/-- Moving the finite part of `(1, k)` by `g_f` factors through `g` and the inverse of its
archimedean part: `(1, g_f k) = g (1, k) (g_∞⁻¹, 1)`. -/
theorem adelicUnitaryGroup.ofFinite_finitePart_mul (g : adelicUnitaryGroup E s)
    (k : finiteAdelicUnitaryGroup E n) :
    ofFinite E s (adelicUnitaryGroup.finitePart E s g * k) =
      g * ofFinite E s k * ofInfinite E s (infinitePart E s g)⁻¹ :=
  Subtype.ext <| Prod.ext (by simp) (by simp)

/-- If all the signs are `ε`, the block of `M` for the sign `σ` has determinant `det M` if
`σ = ε`, and is empty otherwise. -/
theorem det_toSquareBlock_of_forall_eq {R : Type*} [CommRing R] (M : Matrix n n R) {ε : ℤˣ}
    (hs : ∀ i, s i = ε) (σ : ℤˣ) :
    (M.toSquareBlock s σ).det = if σ = ε then M.det else 1 := by
  split_ifs with h
  · subst h
    rw [← det_reindex_self (Equiv.subtypeUnivEquiv hs)]
    exact congrArg det (ext fun i j ↦ by simp [toSquareBlock_def])
  · have : IsEmpty {i // s i = σ} := ⟨fun i ↦ h (i.property.symm.trans (hs i))⟩
    exact det_isEmpty

end Points

namespace WeilData

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n n' : Type*} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  {s : n → ℤˣ} {s' : n' → ℤˣ} {a b : normOneAutomorphicCharacters E}
  {ζ₄ ζ₇ : E} {h₄ : IsPrimitiveRoot ζ₄ 4} {h₇ : IsPrimitiveRoot ζ₇ 7}
  [DecidableEq (InfinitePlace E)] {𝔪 : Modulus E} (h𝔪 : 𝔪.IsConjFree)
  {e e' : InfinitePlace E → ℤ}

/-- **Real points act on the datum modulo `𝔪` through its Fock vector**: if `a`, `b` have weights
`e`, `e′`, then `ω_{a,b}((x, 1), (y, 1))(v ⊗ (lift Ψ · vac)) = (ω_∞(x, y) v) ⊗ (lift Ψ · vac)`. -/
theorem pairWeilRep_ofInfinite_modDatum
    (ha : ∀ u : normOneIdeles (maximalRealSubfield E) E,
      IdeleGroup.toFiniteIdele (𝓞 E) E u.val = 1 → (a.val u : ℂ) = Φ.normOneWeightCharacter e u)
    (hb : ∀ u : normOneIdeles (maximalRealSubfield E) E,
      IdeleGroup.toFiniteIdele (𝓞 E) E u.val = 1 → (b.val u : ℂ) = Φ.normOneWeightCharacter e' u)
    (Ψ : (n' × n → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ)
    (x : infiniteAdelicUnitaryGroup E s) (y : infiniteAdelicUnitaryGroup E s')
    (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns s' s))) :
    W.pairWeilRep s s' a b h₄ h₇ (ofInfinite E s x, ofInfinite E s' y)
        (W.modDatum (ε := pairSigns s' s) h𝔪 Ψ v) =
      W.modDatum (ε := pairSigns s' s) h𝔪 Ψ (realPairWeil Φ s s' e e' (x, y) v) := by
  rw [modDatum_def, modDatum_def, W.pairWeilRep_ofInfinite_realIntegrated a b h₄ h₇ ha hb]

variable {S : FramedHermitianSpace E s} {T : FramedHermitianSpace E s'}
  {θ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ}

/-- **Rational equivariance of the kernel modulo `𝔪`**: for a bounded form `θ` invariant under the
rational vectors of `Hom(S, T)`, characters `a`, `b` of weights `e`, `e′`, rational points
`γ ∈ Γ_S`, `γ′ ∈ Γ_T` and finite points `k`, `k′`,
`θ^{a,b}[Ψ, P]((1, γ_f k), (1, γ′_f k′)) = θ_{a,b}(v ⊗ (lift Ψ · vac); (1, k), (1, k′))` with
`v = ω_∞(γ_∞⁻¹, γ′_∞⁻¹) v_P`. -/
theorem modKernel_ofFinite_finitePart_mul_of_mem_rationalPoints
    (hθ : IsLatticeInvariant (S.hom T).rationalVectors θ)
    (ha : ∀ u : normOneIdeles (maximalRealSubfield E) E,
      IdeleGroup.toFiniteIdele (𝓞 E) E u.val = 1 → (a.val u : ℂ) = Φ.normOneWeightCharacter e u)
    (hb : ∀ u : normOneIdeles (maximalRealSubfield E) E,
      IdeleGroup.toFiniteIdele (𝓞 E) E u.val = 1 → (b.val u : ℂ) = Φ.normOneWeightCharacter e' u)
    (Ψ : (n' × n → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ)
    (P : MvPolynomial (InfinitePlace E × n' × n) ℂ) {γ : adelicUnitaryGroup E s}
    {γ' : adelicUnitaryGroup E s'} (hγ : γ ∈ S.rationalPoints) (hγ' : γ' ∈ T.rationalPoints)
    (k : finiteAdelicUnitaryGroup E n) (k' : finiteAdelicUnitaryGroup E n') :
    W.modKernel a b h₄ h₇ θ h𝔪 Ψ P (ofFinite E s (adelicUnitaryGroup.finitePart E s γ * k),
        ofFinite E s' (adelicUnitaryGroup.finitePart E s' γ' * k')) =
      W.pairTheta a b h₄ h₇ θ (W.modDatum (ε := pairSigns s' s) h𝔪 Ψ
          (realPairWeil Φ s s' e e' ((infinitePart E s γ)⁻¹, (infinitePart E s' γ')⁻¹)
            (Fock.polyVector _ P)))
        (ofFinite E s k, ofFinite E s' k') := by
  -- `γ`, `γ′` are absorbed by `θ`; the real points left over act on the Fock vector alone.
  rw [modKernel_apply, pairTheta_apply, pairTheta_apply, ofFinite_finitePart_mul,
    ofFinite_finitePart_mul, mul_assoc γ, mul_assoc γ',
    W.apply_pairWeilRep_mul_of_mem_rationalPoints hθ hγ hγ',
    ← Prod.mk_mul_mk, map_mul, mul_apply_eq_comp, W.pairWeilRep_ofInfinite_modDatum h𝔪 ha hb]

/-- **Rational equivariance of definite kernels modulo `𝔪`** (ThetaLiftChainsAndTheSeesawIdentity
§1.7 (a)): if moreover all the signs of `S` and `T` are one sign `ε`, then
`θ^{a,b}[Ψ, P]((1, γ_f k), (1, γ′_f k′)) = c · θ^{a,b}[Ψ, P′]((1, k), (1, k′))` with
`c = ∏_τ det τ(γ′⁻¹)^{e(τ)} · det τ(γ⁻¹)^{−e′(τ)}`, where `τ` reads the components through `Φ`
and `P′` is `P` with `x_τ` replaced by `τ(γ′⁻¹)ᵀ x_τ τ(γ)ᵀ`. -/
theorem modKernel_ofFinite_finitePart_mul_of_mem_rationalPoints_of_forall_eq
    (hθ : IsLatticeInvariant (S.hom T).rationalVectors θ)
    (ha : ∀ u : normOneIdeles (maximalRealSubfield E) E,
      IdeleGroup.toFiniteIdele (𝓞 E) E u.val = 1 → (a.val u : ℂ) = Φ.normOneWeightCharacter e u)
    (hb : ∀ u : normOneIdeles (maximalRealSubfield E) E,
      IdeleGroup.toFiniteIdele (𝓞 E) E u.val = 1 → (b.val u : ℂ) = Φ.normOneWeightCharacter e' u)
    {ε : ℤˣ} (hs : ∀ i, s i = ε) (hs' : ∀ i, s' i = ε)
    (Ψ : (n' × n → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ)
    (P : MvPolynomial (InfinitePlace E × n' × n) ℂ) {γ : adelicUnitaryGroup E s}
    {γ' : adelicUnitaryGroup E s'} (hγ : γ ∈ S.rationalPoints) (hγ' : γ' ∈ T.rationalPoints)
    (k : finiteAdelicUnitaryGroup E n) (k' : finiteAdelicUnitaryGroup E n') :
    W.modKernel a b h₄ h₇ θ h𝔪 Ψ P (ofFinite E s (adelicUnitaryGroup.finitePart E s γ * k),
        ofFinite E s' (adelicUnitaryGroup.finitePart E s' γ' * k')) =
      (∏ w, ((fockUnitaryAt Φ w s' (infinitePart E s' γ')⁻¹ : GL n' ℂ) : Matrix n' n' ℂ).det ^ e w *
        ((fockUnitaryAt Φ w s (infinitePart E s γ)⁻¹ : GL n ℂ) : Matrix n n ℂ).det ^ (-e' w)) *
      W.modKernel a b h₄ h₇ θ h𝔪 Ψ (MvPolynomial.linearSubst
          (Matrix.of fun c d : InfinitePlace E × n' × n ↦
            if c.1 = d.1 then
              ((fockUnitaryAt Φ c.1 s' (infinitePart E s' γ')⁻¹ : GL n' ℂ) :
                Matrix n' n' ℂ) d.2.1 c.2.1 *
              (((fockUnitaryAt Φ c.1 s (infinitePart E s γ)⁻¹ : GL n ℂ)⁻¹ : GL n ℂ) :
                Matrix n n ℂ) c.2.2 d.2.2
            else 0) P)
        (ofFinite E s k, ofFinite E s' k') := by
  -- No component mixes the signs, so `ω_∞` substitutes in `P`.
  rw [W.modKernel_ofFinite_finitePart_mul_of_mem_rationalPoints h𝔪 hθ ha hb Ψ P hγ hγ',
    realPairWeil_polyVector_of_signBlocks Φ s s' e e' _ _
      (fun _ i j h ↦ absurd ((hs i).trans (hs j).symm) h)
      (fun _ i j h ↦ absurd ((hs' i).trans (hs' j).symm) h),
    modDatum_smul_right, pairTheta_smul, modKernel_apply]
  congr 1
  · -- Only the block of the sign `ε` is nonempty, and it is the whole matrix.
    refine Finset.prod_congr rfl fun w _ ↦ ?_
    rw [Fintype.prod_eq_single ε fun σ hσ ↦ by
      simp only [det_toSquareBlock_of_forall_eq _ hs, det_toSquareBlock_of_forall_eq _ hs', hσ,
        ↓reduceIte, _root_.one_zpow, one_mul]]
    simp only [det_toSquareBlock_of_forall_eq _ hs, det_toSquareBlock_of_forall_eq _ hs',
      ↓reduceIte, (Fintype.card_eq_zero_iff (α := {i // s i = -ε})).2
        ⟨fun i ↦ units_ne_neg_self ε ((hs i).symm.trans i.property)⟩,
      (Fintype.card_eq_zero_iff (α := {i // s' i = -ε})).2
        ⟨fun i ↦ units_ne_neg_self ε ((hs' i).symm.trans i.property)⟩,
      Nat.cast_zero, sub_zero, zero_sub]
  · simp [hs, hs']

end WeilData

end TauCeti
