/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.Rational.Basic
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
`x_τ` (an `n′ × n` matrix at each infinite place) replaced by `τ(γ′⁻¹)ᵀ x_τ τ(γ)ᵀ`
(`TauCeti.WeilData.modKernel_ofFinite_finitePart_mul_of_mem_rationalPoints_of_forall_eq`). As
`det τ(γ′⁻¹)^{e(τ)} = (det τ(γ′))^{−e(τ)}` and `det τ(γ⁻¹)^{−e′(τ)} = (det τ(γ))^{e′(τ)}`, the
scalar is `∏_τ (det τ(γ′))^{−e(τ)} (det τ(γ))^{e′(τ)}`. For a general frame `τ(γ)` is the
component of the adelic point `γ`, that is, the rational element conjugated by the frame;
identifying `det τ(γ)` with `Φ_w(det γ)` for a rational point is not proved here.

Without the finite parts, rational points `γ ∈ Γ_S`, `γ′ ∈ Γ_T` fix the kernel on the left. If
moreover `a` has weight `e` and the real points `y` of `G(T)` fix the Fock vector of `P`,
`ω_∞(1, y) v_P = v_P` for the real Weil action of weights `e`, `0`, then the kernel does not depend
on the real part of the second point, and `k ↦ θ^{a,b}[Ψ, P](g, (1, k))` is invariant under left
multiplication by the finite rational points `Γ_{T,f}`.

## Main results

* `TauCeti.WeilData.pairWeilRep_ofInfinite_modDatum`: real points act on the datum modulo `𝔪`
  through its Fock vector.
* `TauCeti.WeilData.modKernel_ofFinite_finitePart_mul_of_mem_rationalPoints`: the law above.
* `TauCeti.WeilData.modKernel_ofFinite_finitePart_mul_of_mem_rationalPoints_of_forall_eq`: for
  signs all equal to one sign, rational points act on the polynomial by a two-sided substitution
  and a determinant scalar.
* `TauCeti.WeilData.modKernel_mul_of_mem_rationalPoints`: rational points fix the kernel on the
  left.
* `TauCeti.WeilData.modKernel_mul_ofInfinite_right`: under the hypothesis on `P`, the kernel does
  not depend on the real part of the second point.
* `TauCeti.WeilData.modKernel_mul_ofInfinite_right_of_piPairWeil_eq`: a family of real points
  of `G(s′)` that carries the Fock vector of `Q₀` to that of `Q` moves the kernel of `Q₀` to that
  of `Q`.
* `TauCeti.WeilData.modKernel_ofFinite_mul_of_mem_finiteRationalPoints`: under the hypothesis on
  `P`, finite rational points of `T` fix `k ↦ θ^{a,b}[Ψ, P](g, (1, k))` on the left.

## Attribution

Adapted from `New.Rows.modKernelStdSpace_embFin_mul` in
`grh/src/New/UpperBound/Kernels/DefiniteKernelSize.lean` of grh-lean
(https://github.com/lsernau/grh-lean at commit 72fead102f663d5c7a407964a13dc0cf9d977207,
Apache 2.0, Copyright 2026 Anthropic, PBC). There the spaces are the standard definite spaces;
here they are any framed hermitian spaces, the form `θ` is any bounded form invariant under the
rational vectors, and the general law is stated before specialising to definite signs.

`TauCeti.WeilData.modKernel_ofFinite_mul_of_mem_finiteRationalPoints` is adapted from
`New.Rows.fixesLeft_modKernelStdSpace` in `src/New/OneLift/ComparisonOperator/OneExchange.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC; descended from grh-lean). There the second space is the standard
definite space of rank `m`; here `S`, `T`, the characters and `P` are arbitrary, and the condition
at the real places is the hypothesis on `P`.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField NumberField.IsCMField Matrix
open TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter

namespace TauCeti

open ReproducingModel adelicUnitaryGroup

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

/-- **Rational equivariance of definite kernels modulo `𝔪`**: if moreover all the signs of `S`
and `T` are one sign `ε`, then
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
  rw [W.modKernel_ofFinite_finitePart_mul_of_mem_rationalPoints h𝔪 hθ ha hb Ψ P hγ hγ',
    realPairWeil_polyVector_of_forall_eq Φ s s' e e' hs hs', modDatum_smul_right, pairTheta_smul,
    modKernel_apply]

/-- **Rational points fix the kernel on the left**: if `θ` is invariant under the rational vectors
of `Hom(S, T)`, then `θ^{a,b}[Ψ, P](γ g, γ′ h) = θ^{a,b}[Ψ, P](g, h)` for `γ ∈ Γ_S` and
`γ′ ∈ Γ_T`. -/
theorem modKernel_mul_of_mem_rationalPoints (hθ : IsLatticeInvariant (S.hom T).rationalVectors θ)
    (Ψ : (n' × n → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ)
    (P : MvPolynomial (InfinitePlace E × n' × n) ℂ) {γ : adelicUnitaryGroup E s}
    {γ' : adelicUnitaryGroup E s'} (hγ : γ ∈ S.rationalPoints) (hγ' : γ' ∈ T.rationalPoints)
    (g : adelicUnitaryGroup E s) (h : adelicUnitaryGroup E s') :
    W.modKernel a b h₄ h₇ θ h𝔪 Ψ P (γ * g, γ' * h) = W.modKernel a b h₄ h₇ θ h𝔪 Ψ P (g, h) := by
  have := W.apply_pairWeilRep_mul_of_mem_rationalPoints (a := a) (b := b) (h₄ := h₄)
    (h₇ := h₇) hθ hγ hγ' g h (W.modDatum (ε := pairSigns s' s) h𝔪 Ψ (Fock.polyVector _ P))
  rwa [← pairTheta_apply, ← pairTheta_apply, ← modKernel_apply, ← modKernel_apply] at this

/-- **The kernel does not depend on the real part of the second point.** If `a` has weight `e`
and the real points of `G(T)` fix the Fock vector of `P` for the weights `e`, `0`, then
`θ^{a,b}[Ψ, P](g, h z) = θ^{a,b}[Ψ, P](g, h)` for `z ∈ G_∞(T)`. -/
theorem modKernel_mul_ofInfinite_right
    (ha : ∀ u : normOneIdeles (maximalRealSubfield E) E,
      IdeleGroup.toFiniteIdele (𝓞 E) E u.val = 1 → (a.val u : ℂ) = Φ.normOneWeightCharacter e u)
    (Ψ : (n' × n → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ)
    {P : MvPolynomial (InfinitePlace E × n' × n) ℂ}
    (hP : ∀ y, realPairWeil Φ s s' e 0 (1, y) (Fock.polyVector _ P) = Fock.polyVector _ P)
    (g : adelicUnitaryGroup E s) (h : adelicUnitaryGroup E s')
    (z : infiniteAdelicUnitaryGroup E s') :
    W.modKernel a b h₄ h₇ θ h𝔪 Ψ P (g, h * ofInfinite E s' z) =
      W.modKernel a b h₄ h₇ θ h𝔪 Ψ P (g, h) := by
  -- Only `(1, z)` acts, on which `b` is trivial: twisting `(a, 1)` by `(1, b)` multiplies both
  -- sides by `b(det g)⁻¹`, so it suffices to take `b = 1`, of weight `0`.
  have h_tw := W.modKernel_twist (a := a) (b := 1) h₄ h₇ θ h𝔪 Ψ P 1 b
  simp only [mul_one, one_mul] at h_tw
  rw [h_tw, h_tw]
  congr 1
  · simp [pairCharacter_apply]
  have h_pt : ((g, h * ofInfinite E s' z) : adelicUnitaryGroup E s × adelicUnitaryGroup E s') =
      (g, h) * (ofInfinite E s 1, ofInfinite E s' z) := by
    rw [Prod.mk_mul_mk, map_one, mul_one]
  rw [h_pt, modKernel_mul, W.pairWeilRep_ofInfinite_modDatum (e' := 0) h𝔪 ha (fun _ _ ↦ by simp),
    hP, ← modKernel_apply]

/-- **Real translates in the second variable move the polynomial.** If `a` has weight `e` and the
family `x` of real points of `G(s′)` carries the Fock vector of `Q₀` to that of `Q` for the
weights `(e, 0)`, `ω_∞(x, 1) v_{Q₀} = v_Q`, then `θ^{a,b}[Ψ, Q₀](g, h x) = θ^{a,b}[Ψ, Q](g, h)`. -/
theorem modKernel_mul_ofInfinite_right_of_piPairWeil_eq
    (ha : ∀ u : normOneIdeles (maximalRealSubfield E) E,
      IdeleGroup.toFiniteIdele (𝓞 E) E u.val = 1 → (a.val u : ℂ) = Φ.normOneWeightCharacter e u)
    (Ψ : (n' × n → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ)
    {Q₀ Q : MvPolynomial (InfinitePlace E × n' × n) ℂ} (x : InfinitePlace E → Fock.unitaryGroup s')
    (hQ : Fock.piPairWeil s' s (InfinitePlace E) e 0 (x, 1) (Fock.polyVector _ Q₀) =
      Fock.polyVector _ Q)
    (g : adelicUnitaryGroup E s) (h : adelicUnitaryGroup E s') :
    W.modKernel a b h₄ h₇ θ h𝔪 Ψ Q₀ (g, h * ofInfinite E s' ((fockUnitaryEquiv Φ s').symm x)) =
      W.modKernel a b h₄ h₇ θ h𝔪 Ψ Q (g, h) := by
  -- Only `(1, x)` acts, on which `b` is trivial: as in `modKernel_mul_ofInfinite_right`, it
  -- suffices to take `b = 1`, of weight `0`.
  have h_tw₀ := W.modKernel_twist (a := a) (b := 1) h₄ h₇ θ h𝔪 Ψ Q₀ 1 b
  have h_tw := W.modKernel_twist (a := a) (b := 1) h₄ h₇ θ h𝔪 Ψ Q 1 b
  simp only [mul_one, one_mul] at h_tw₀ h_tw
  rw [h_tw₀, h_tw]
  congr 1
  · simp [pairCharacter_apply]
  have h_pt : ((g, h * ofInfinite E s' ((fockUnitaryEquiv Φ s').symm x)) :
      adelicUnitaryGroup E s × adelicUnitaryGroup E s') =
      (g, h) * (ofInfinite E s 1, ofInfinite E s' ((fockUnitaryEquiv Φ s').symm x)) := by
    rw [Prod.mk_mul_mk, map_one, mul_one]
  have hw : realPairWeil Φ s s' e 0 (1, (fockUnitaryEquiv Φ s').symm x) =
      Fock.piPairWeil s' s (InfinitePlace E) e 0 (x, 1) := by
    rw [← map_one (fockUnitaryEquiv Φ s).symm, realPairWeil_fockUnitaryEquiv_symm, neg_zero]
  rw [h_pt, modKernel_mul, W.pairWeilRep_ofInfinite_modDatum (e' := 0) h𝔪 ha (fun _ _ ↦ by simp),
    hw, hQ, ← modKernel_apply]

/-- **Finite rational points fix the kernel on the left.** Under the hypotheses of
`modKernel_mul_ofInfinite_right` and the rational invariance of `θ`,
`θ^{a,b}[Ψ, P](g, (1, γ k)) = θ^{a,b}[Ψ, P](g, (1, k))` for `γ ∈ Γ_{T,f}` and `k ∈ G_f(T)`. -/
theorem modKernel_ofFinite_mul_of_mem_finiteRationalPoints
    (hθ : IsLatticeInvariant (S.hom T).rationalVectors θ)
    (ha : ∀ u : normOneIdeles (maximalRealSubfield E) E,
      IdeleGroup.toFiniteIdele (𝓞 E) E u.val = 1 → (a.val u : ℂ) = Φ.normOneWeightCharacter e u)
    (Ψ : (n' × n → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ)
    {P : MvPolynomial (InfinitePlace E × n' × n) ℂ}
    (hP : ∀ y, realPairWeil Φ s s' e 0 (1, y) (Fock.polyVector _ P) = Fock.polyVector _ P)
    (g : adelicUnitaryGroup E s) {γ : finiteAdelicUnitaryGroup E n'}
    (hγ : γ ∈ T.finiteRationalPoints) (k : finiteAdelicUnitaryGroup E n') :
    W.modKernel a b h₄ h₇ θ h𝔪 Ψ P (g, ofFinite E s' (γ * k)) =
      W.modKernel a b h₄ h₇ θ h𝔪 Ψ P (g, ofFinite E s' k) := by
  rw [T.finiteRationalPoints_eq_map] at hγ
  obtain ⟨γ₀, hγ₀, rfl⟩ := hγ
  have h_rat := W.modKernel_mul_of_mem_rationalPoints (a := a) (b := b) (h₄ := h₄) (h₇ := h₇)
    h𝔪 hθ Ψ P S.rationalPoints.one_mem hγ₀ g (ofFinite E s' k)
  rw [one_mul] at h_rat
  rw [ofFinite_finitePart_mul, W.modKernel_mul_ofInfinite_right h𝔪 ha Ψ hP, h_rat]

end WeilData

end TauCeti
