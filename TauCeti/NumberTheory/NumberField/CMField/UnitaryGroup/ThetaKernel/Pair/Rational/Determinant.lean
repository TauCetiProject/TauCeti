/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.Rational.Equivariance
public import TauCeti.LinearAlgebra.Matrix.MvPolynomial.MatchedPoly

/-!
# Rational invariance of determinant kernels modulo an ideal

Let `E` be a CM field with a CM type `Φ` and Weil data `W`, `S`, `T` hermitian spaces with adelic
frames on the same index set `n`, all of whose signs are one sign, `a`, `b` automorphic characters
of `U(1)` of weights `e`, `e′`, and `θ` a bounded form on the space of data invariant under the
rational vectors of `Hom(S, T)`. Here `τ` runs over the components at the infinite places read
through `Φ` (`TauCeti.fockUnitaryAt`). For `c : InfinitePlace E → ℕ`, the determinant polynomial
`P = ∏_τ det(x_τ)^{c(τ)}` is the product of powers of the full minors of the variable matrices
(`TauCeti.variableMinor`). Write `θ^{a,b}[Ψ, P]` for the kernel modulo `𝔪`
(`TauCeti.WeilData.modKernel`).

Rational points `γ ∈ Γ_S`, `γ′ ∈ Γ_T` act on a kernel modulo `𝔪` by a scalar and the substitution
`x_τ ↦ τ(γ′⁻¹)ᵀ x_τ τ(γ)ᵀ`
(`TauCeti.WeilData.modKernel_ofFinite_finitePart_mul_of_mem_rationalPoints_of_forall_eq`). This is
the two-sided substitution of the family of variable matrices
(`TauCeti.linearSubst_eq_familyMvPolynomialSubst_transpose`), which multiplies `P` by
`∏_τ (det τ(γ′⁻¹) · det τ(γ⁻¹)⁻¹)^{c(τ)}`
(`TauCeti.familyMvPolynomialSubst_prod_variableMinor_pow`). So `γ`, `γ′` act on `θ^{a,b}[Ψ, P]` by
a scalar alone. When `a` and `b` both have weight `−c` the scalar is `1`: the determinant kernel is
left invariant under the rational points.

## Main results

* `TauCeti.WeilData.modKernel_prod_variableMinor_ofFinite_finitePart_mul`:
  `θ^{a,b}[Ψ, P]((1, γ_f k), (1, γ′_f k′)) =
  ∏_τ det τ(γ′⁻¹)^{e(τ) + c(τ)} det τ(γ⁻¹)^{−(e′(τ) + c(τ))} · θ^{a,b}[Ψ, P]((1, k), (1, k′))`.
* `TauCeti.WeilData.modKernel_prod_variableMinor_ofFinite_finitePart_mul_of_eq_neg`: if `e = −c`
  and `e′ = −c`, then `θ^{a,b}[Ψ, P]((1, γ_f k), (1, γ′_f k′)) = θ^{a,b}[Ψ, P]((1, k), (1, k′))`.

## Attribution

Adapted from `New.Rows.detKernel_stdEmbFin_mul` in `src/New/OneLift/HeckeValues/PeriodAtOne.lean`
of https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`
(Apache 2.0). There the spaces are the standard definite spaces, the two characters are equal and
only the second point is moved; here the frames are arbitrary of one sign, both points are moved,
and the scalar is computed for any weights.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField NumberField.IsCMField Matrix
open TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter

namespace TauCeti

open ReproducingModel adelicUnitaryGroup

namespace WeilData

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n : Type*} [Fintype n] [DecidableEq n] {s s' : n → ℤˣ}
  {a b : normOneAutomorphicCharacters E}
  {ζ₄ ζ₇ : E} {h₄ : IsPrimitiveRoot ζ₄ 4} {h₇ : IsPrimitiveRoot ζ₇ 7}
  [DecidableEq (InfinitePlace E)] {𝔪 : Modulus E} (h𝔪 : 𝔪.IsConjFree)
  {e e' : InfinitePlace E → ℤ}
  {S : FramedHermitianSpace E s} {T : FramedHermitianSpace E s'}
  {θ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ}

/-- **Rational equivariance of determinant kernels modulo `𝔪`**: if all the signs of `S` and `T`
are one sign and `P = ∏_τ det(x_τ)^{c(τ)}`, then
`θ^{a,b}[Ψ, P]((1, γ_f k), (1, γ′_f k′)) = λ · θ^{a,b}[Ψ, P]((1, k), (1, k′))` with
`λ = ∏_τ det τ(γ′⁻¹)^{e(τ) + c(τ)} · det τ(γ⁻¹)^{−(e′(τ) + c(τ))}`. -/
theorem modKernel_prod_variableMinor_ofFinite_finitePart_mul
    (hθ : IsLatticeInvariant (S.hom T).rationalVectors θ)
    (ha : ∀ u : normOneIdeles (maximalRealSubfield E) E,
      IdeleGroup.toFiniteIdele (𝓞 E) E u.val = 1 → (a.val u : ℂ) = Φ.normOneWeightCharacter e u)
    (hb : ∀ u : normOneIdeles (maximalRealSubfield E) E,
      IdeleGroup.toFiniteIdele (𝓞 E) E u.val = 1 → (b.val u : ℂ) = Φ.normOneWeightCharacter e' u)
    {ε : ℤˣ} (hs : ∀ i, s i = ε) (hs' : ∀ i, s' i = ε)
    (Ψ : (n × n → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ)
    (c : InfinitePlace E → ℕ) {γ : adelicUnitaryGroup E s} {γ' : adelicUnitaryGroup E s'}
    (hγ : γ ∈ S.rationalPoints) (hγ' : γ' ∈ T.rationalPoints)
    (k k' : finiteAdelicUnitaryGroup E n) :
    W.modKernel a b h₄ h₇ θ h𝔪 Ψ (∏ w, variableMinor w id id ^ c w)
        (ofFinite E s (adelicUnitaryGroup.finitePart E s γ * k),
          ofFinite E s' (adelicUnitaryGroup.finitePart E s' γ' * k')) =
      (∏ w, ((fockUnitaryAt Φ w s' (infinitePart E s' γ')⁻¹ : GL n ℂ) : Matrix n n ℂ).det ^
          (e w + c w) *
        ((fockUnitaryAt Φ w s (infinitePart E s γ)⁻¹ : GL n ℂ) : Matrix n n ℂ).det ^
          (-(e' w + c w))) *
      W.modKernel a b h₄ h₇ θ h𝔪 Ψ (∏ w, variableMinor w id id ^ c w)
        (ofFinite E s k, ofFinite E s' k') := by
  rw [W.modKernel_ofFinite_finitePart_mul_of_mem_rationalPoints_of_forall_eq h𝔪 hθ ha hb hs hs'
    Ψ _ hγ hγ' k k', linearSubst_eq_familyMvPolynomialSubst_transpose
      (fun w ↦ ((fockUnitaryAt Φ w s' (infinitePart E s' γ')⁻¹ : GL n ℂ) : Matrix n n ℂ))
      (fun w ↦ (((fockUnitaryAt Φ w s (infinitePart E s γ)⁻¹ : GL n ℂ)⁻¹ : GL n ℂ) :
        Matrix n n ℂ)), familyMvPolynomialSubst_prod_variableMinor_pow,
    modKernel_smul_right, ← mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun w _ ↦ ?_
  set A' : GL n ℂ := (fockUnitaryAt Φ w s' (infinitePart E s' γ')⁻¹ : GL n ℂ)
  set A : GL n ℂ := (fockUnitaryAt Φ w s (infinitePart E s γ)⁻¹ : GL n ℂ)
  have hA' : (A' : Matrix n n ℂ).det ≠ 0 := A'.det_ne_zero
  have hA : (A : Matrix n n ℂ).det ≠ 0 := A.det_ne_zero
  have hAinv : ((A⁻¹ : GL n ℂ) : Matrix n n ℂ).det = (A : Matrix n n ℂ).det⁻¹ := by
    rw [coe_units_inv, det_nonsing_inv, Ring.inverse_eq_inv']
  simp only [det_transpose, hAinv, zpow_add₀ hA, zpow_add₀ hA', _root_.zpow_neg, zpow_natCast]
  field_simp
  rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hA)]

/-- **Rational invariance of determinant kernels modulo `𝔪`**: if all the signs of `S` and `T` are
one sign, `a` and `b` both have weight `−c` and `P = ∏_τ det(x_τ)^{c(τ)}`, then
`θ^{a,b}[Ψ, P]((1, γ_f k), (1, γ′_f k′)) = θ^{a,b}[Ψ, P]((1, k), (1, k′))` for rational points
`γ ∈ Γ_S`, `γ′ ∈ Γ_T`. -/
theorem modKernel_prod_variableMinor_ofFinite_finitePart_mul_of_eq_neg
    (hθ : IsLatticeInvariant (S.hom T).rationalVectors θ)
    (ha : ∀ u : normOneIdeles (maximalRealSubfield E) E,
      IdeleGroup.toFiniteIdele (𝓞 E) E u.val = 1 → (a.val u : ℂ) = Φ.normOneWeightCharacter e u)
    (hb : ∀ u : normOneIdeles (maximalRealSubfield E) E,
      IdeleGroup.toFiniteIdele (𝓞 E) E u.val = 1 → (b.val u : ℂ) = Φ.normOneWeightCharacter e' u)
    {ε : ℤˣ} (hs : ∀ i, s i = ε) (hs' : ∀ i, s' i = ε)
    (Ψ : (n × n → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ)
    {c : InfinitePlace E → ℕ} (he : ∀ w, e w = -c w) (he' : ∀ w, e' w = -c w)
    {γ : adelicUnitaryGroup E s} {γ' : adelicUnitaryGroup E s'}
    (hγ : γ ∈ S.rationalPoints) (hγ' : γ' ∈ T.rationalPoints)
    (k k' : finiteAdelicUnitaryGroup E n) :
    W.modKernel a b h₄ h₇ θ h𝔪 Ψ (∏ w, variableMinor w id id ^ c w)
        (ofFinite E s (adelicUnitaryGroup.finitePart E s γ * k),
          ofFinite E s' (adelicUnitaryGroup.finitePart E s' γ' * k')) =
      W.modKernel a b h₄ h₇ θ h𝔪 Ψ (∏ w, variableMinor w id id ^ c w)
        (ofFinite E s k, ofFinite E s' k') := by
  rw [W.modKernel_prod_variableMinor_ofFinite_finitePart_mul h𝔪 hθ ha hb hs hs' Ψ c hγ hγ' k k']
  simp [he, he']

end WeilData

end TauCeti
