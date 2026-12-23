/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.DoubleCoset.ClassSum
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.NegSourceTheta
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.NamedData.Modulus.NegSource

/-!
# Conjugating the kernel modulo an ideal by negating the source

Let `E` be a CM field containing a primitive fourth and a primitive seventh root of unity, with
Weil data `(j, α, υ)`, `V` and `T` hermitian spaces with adelic frames
of signs `s` and `s′` on `n` and `n′`, `u` a unit of `Ô` with `conj u · u = -1`, and `V⁻` the
negative of `V` (`TauCeti.FramedHermitianSpace.neg`, with the finite frame multiplied by `u`). Take
theta functionals `θ` of `Hom(V, T)` and `θ⁻` of `Hom(V⁻, T)` (`TauCeti.FramedHermitianSpace.hom`)
for right-invariant probability measures on the quotients.

Then there is `c` of modulus one such that for all automorphic characters `a`, `b` of `U(1)`,
conjugation-free moduli `𝔪`, functions `Ψ` of residues modulo `𝔪 Ô`, polynomials `P` and points
`(g, h)`, the kernels modulo `𝔪` (`TauCeti.WeilData.modKernel`) satisfy
`conj θ_{a,b}[Ψ, P](g, h) = c · θ⁻_{a⁻¹ υ₁^{|n|}, b⁻¹ υ₁^{|n′|}}[Ψ′, conj P](g⁻, h)`. Here
`Ψ′(r) = conj Ψ([u⁻¹] r)`, `conj P` has the conjugate coefficients, `υ₁` is the restriction of `υ`
to the norm-one ideles, and `g⁻ ∈ G(-s)` has the matrices of `g`
(`TauCeti.adelicUnitaryGroup.negEquiv`).

The antilinear transport `D` along `x ↦ (x_∞, u⁻¹ x_f)` (`TauCeti.WeilData.negSource`) satisfies
`θ⁻(c D f) = conj θ(f)` (`TauCeti.WeilData.exists_norm_eq_one_apply_smul_negSource_map_eq_conj`)
and intertwines the pair representations (`TauCeti.WeilData.pairWeilRep_negSource`), so for every
datum `f` the theta kernels (`TauCeti.WeilData.pairTheta`) satisfy
`conj θ_{a,b}(f; g, h) = c · θ⁻_{a⁻¹ υ₁^{|n|}, b⁻¹ υ₁^{|n′|}}(D f; g⁻, h)`. The transport carries
the datum of `Ψ` and `v_P` to that of `Ψ′` and `v_{conj P}`
(`TauCeti.WeilData.negSource_map_modDatum`, `TauCeti.WeilData.negSource_realMap_polyVector`).
Conjugation is injective and additive, so it commutes with the weighted class sums over the finite
points of `G(s′)` (`TauCeti.map_doubleCosetClassSum_of_injective`), and the same `c` relates their
class sums.

## Main results

* `TauCeti.WeilData.exists_norm_eq_one_conj_pairTheta_eq_mul_pairTheta_neg`:
  `conj θ_{a,b}(f; g, h) = c · θ⁻_{a⁻¹ υ₁^{|n|}, b⁻¹ υ₁^{|n′|}}(D f; g⁻, h)`, with `‖c‖ = 1`.
* `TauCeti.WeilData.exists_norm_eq_one_conj_modKernel_eq_mul_modKernel_neg`:
  `conj θ_{a,b}[Ψ, P](g, h) = c · θ⁻_{a⁻¹ υ₁^{|n|}, b⁻¹ υ₁^{|n′|}}[Ψ′, conj P](g⁻, h)`, with
  `‖c‖ = 1`.
* `TauCeti.WeilData.exists_norm_eq_one_conj_doubleCosetClassSum_modKernel_eq_mul`: the same for
  the class sums `S_{Γ,K}(k ↦ θ_{a,b}[Ψ, P](g, k))` over the finite points `k` of `G(s′)`.

## Attribution

Adapted from `New.exists_conj_modKernel_eq_mul_modKernel_neg` in
`grh/src/Lib/Weil/DualPair/KernelLaws.lean` of grh-lean (https://github.com/lsernau/grh-lean at
commit 72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic, PBC). There
`θ` and `θ⁻` are the theta functionals fixed by the spaces and `u` is a chosen element; here they
are parameters. The class sum version adapts
`New.Rows.exists_stdClassSum_modKernelStdSpace_neg_eq_one` in
`src/New/OneLift/ComparisonOperator/ThreeExchanges.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean). There `V`, `T` are the standard definite
space of rank `m`, `Ψ = χ⁻¹ ∘ det`, `P = 1`, the class sum is at the level of the standard lattice,
and the identity is stated for class sums equal to `1`; here the spaces, `Ψ`, `P` and the
subgroups are arbitrary.
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField NumberField.IsCMField
open TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter MeasureTheory
open scoped NumberField.AdeleRing ComplexConjugate

namespace TauCeti.WeilData

open ReproducingModel

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n n' : Type*} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {s : n → ℤˣ}
  {s' : n' → ℤˣ} [DecidableEq (InfinitePlace E)] {u : (integralAdeles (𝓞 E) E)ˣ}
  (hu : star u * u = -1) (V : FramedHermitianSpace E s) (T : FramedHermitianSpace E s')
  {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)

/-- **Negating the source conjugates the theta kernels**: let `E` contain a primitive fourth and a
primitive seventh root of unity. For theta functionals `θ` of `Hom(V, T)` and `θ⁻` of `Hom(V⁻, T)`,
for right-invariant probability measures `ν`, `ν′` on the quotients, where `V⁻` has the finite
frame of `V` multiplied by a unit `u` of `Ô` with `conj u · u = -1`, there is `c` of modulus one
with `conj θ_{a,b}(f; g, h) = c · θ⁻_{a⁻¹ υ₁^{|n|}, b⁻¹ υ₁^{|n′|}}(D f; g⁻, h)` for all `a`, `b`,
data `f` and `g`, `h`, where `D` is the antilinear transport along `x ↦ (x_∞, u⁻¹ x_f)`. -/
theorem exists_norm_eq_one_conj_pairTheta_eq_mul_pairTheta_neg
    {ν : Measure (((n' × n → InfiniteAdeleRing E) × (n' × n → 𝔸ᶠ[E])) ⧸
      (V.hom T).rationalVectors.range)} [IsProbabilityMeasure ν] [ν.IsAddRightInvariant]
    {θ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ}
    (hθ : IsThetaFunctional (V.hom T).rationalVectors ν θ)
    {ν' : Measure (((n' × n → InfiniteAdeleRing E) × (n' × n → 𝔸ᶠ[E])) ⧸
      ((V.neg (coe_star_mul_self_eq_neg_one hu)).hom T).rationalVectors.range)}
    [IsProbabilityMeasure ν'] [ν'.IsAddRightInvariant]
    {θ' : W.spaceOfData (pairSigns s' (-s)) →L[ℂ] ℂ}
    (hθ' : IsThetaFunctional ((V.neg (coe_star_mul_self_eq_neg_one hu)).hom T).rationalVectors
      ν' θ') :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ (a b : normOneAutomorphicCharacters E)
      (f : W.spaceOfData (pairSigns s' s)) (g : adelicUnitaryGroup E s)
      (h : adelicUnitaryGroup E s'),
        conj (W.pairTheta a b h₄ h₇ θ f (g, h)) =
          c * W.pairTheta (a⁻¹ * normOneAutomorphicRestriction W.υ ^ Fintype.card n)
            (b⁻¹ * normOneAutomorphicRestriction W.υ ^ Fintype.card n') h₄ h₇ θ'
            ((W.negSource hu (pairSigns_neg_right s' s)).map f)
            (adelicUnitaryGroup.negEquiv E s g, h) := by
  -- `θ⁻(c D f) = conj θ(f)`, and `D` intertwines the pair representations.
  obtain ⟨c, hc, hθc⟩ := W.exists_norm_eq_one_apply_smul_negSource_map_eq_conj hu V T hθ hθ'
  refine ⟨c, hc, fun a b f g h ↦ ?_⟩
  rw [pairTheta_apply, pairTheta_apply, ← hθc, map_smul, smul_eq_mul, pairWeilRep_negSource]

/-- **Negating the source conjugates the kernels modulo an ideal**: let `E` contain a primitive
fourth and a primitive seventh root of unity. For theta functionals `θ` of `Hom(V, T)` and `θ⁻` of
`Hom(V⁻, T)`, for right-invariant probability measures `ν`, `ν′` on the quotients, where `V⁻` has
the finite frame of `V` multiplied by a unit `u` of `Ô` with `conj u · u = -1`, there is `c` of
modulus one with
`conj θ_{a,b}[Ψ, P](g, h) = c · θ⁻_{a⁻¹ υ₁^{|n|}, b⁻¹ υ₁^{|n′|}}[Ψ′, conj P](g⁻, h)` for all
`a`, `b`, conjugation-free moduli `𝔪`, and all `Ψ`, `P`, `g`, `h`, where `Ψ′(r) = conj Ψ([u⁻¹] r)`
and `conj P` has the conjugate coefficients. -/
theorem exists_norm_eq_one_conj_modKernel_eq_mul_modKernel_neg
    {ν : Measure (((n' × n → InfiniteAdeleRing E) × (n' × n → 𝔸ᶠ[E])) ⧸
      (V.hom T).rationalVectors.range)} [IsProbabilityMeasure ν] [ν.IsAddRightInvariant]
    {θ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ}
    (hθ : IsThetaFunctional (V.hom T).rationalVectors ν θ)
    {ν' : Measure (((n' × n → InfiniteAdeleRing E) × (n' × n → 𝔸ᶠ[E])) ⧸
      ((V.neg (coe_star_mul_self_eq_neg_one hu)).hom T).rationalVectors.range)}
    [IsProbabilityMeasure ν'] [ν'.IsAddRightInvariant]
    {θ' : W.spaceOfData (pairSigns s' (-s)) →L[ℂ] ℂ}
    (hθ' : IsThetaFunctional ((V.neg (coe_star_mul_self_eq_neg_one hu)).hom T).rationalVectors
      ν' θ') :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ (a b : normOneAutomorphicCharacters E) (𝔪 : Modulus E)
      (h𝔪 : 𝔪.IsConjFree)
      (Ψ : (n' × n → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ)
      (P : MvPolynomial (InfinitePlace E × n' × n) ℂ) (g : adelicUnitaryGroup E s)
      (h : adelicUnitaryGroup E s'),
        conj (W.modKernel a b h₄ h₇ θ h𝔪 Ψ P (g, h)) =
          c * W.modKernel (a⁻¹ * normOneAutomorphicRestriction W.υ ^ Fintype.card n)
            (b⁻¹ * normOneAutomorphicRestriction W.υ ^ Fintype.card n') h₄ h₇ θ' h𝔪
            (fun r ↦ conj (Ψ (Ideal.Quotient.mk (completedIdeal E 𝔪.finitePart) ↑u⁻¹ • r)))
            (MvPolynomial.map (starRingEnd ℂ) P) (adelicUnitaryGroup.negEquiv E s g, h) := by
  -- Specialize the law for theta kernels to the datum modulo `𝔪`, which `D` carries to the datum
  -- of `Ψ′` and `v_{conj P}`.
  obtain ⟨c, hc, hθc⟩ :=
    W.exists_norm_eq_one_conj_pairTheta_eq_mul_pairTheta_neg hu V T h₄ h₇ hθ hθ'
  refine ⟨c, hc, fun a b 𝔪 h𝔪 Ψ P g h ↦ ?_⟩
  rw [modKernel_apply, modKernel_apply, hθc, negSource_map_modDatum, negSource_realMap_polyVector]

/-- **Negating the source conjugates class sums of kernels modulo an ideal**: let `E` contain a
primitive fourth and a primitive seventh root of unity. For theta functionals `θ` of `Hom(V, T)`
and `θ⁻` of `Hom(V⁻, T)` as in `exists_norm_eq_one_conj_modKernel_eq_mul_modKernel_neg`, there is
`c` of modulus one with
`conj S_{Γ,K}(k ↦ θ_{a,b}[Ψ, P](g, k))` equal to
`c · S_{Γ,K}(k ↦ θ⁻_{a⁻¹ υ₁^{|n|}, b⁻¹ υ₁^{|n′|}}[Ψ′, conj P](g⁻, k))`
for all `a`, `b`, conjugation-free moduli `𝔪`, all `Ψ`, `P`, `g` and all subgroups `Γ`, `K` of
the finite points of `G(s′)`, where `S_{Γ,K}` is the weighted class sum over `Γ \ G_f / K`. -/
theorem exists_norm_eq_one_conj_doubleCosetClassSum_modKernel_eq_mul
    {ν : Measure (((n' × n → InfiniteAdeleRing E) × (n' × n → 𝔸ᶠ[E])) ⧸
      (V.hom T).rationalVectors.range)} [IsProbabilityMeasure ν] [ν.IsAddRightInvariant]
    {θ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ}
    (hθ : IsThetaFunctional (V.hom T).rationalVectors ν θ)
    {ν' : Measure (((n' × n → InfiniteAdeleRing E) × (n' × n → 𝔸ᶠ[E])) ⧸
      ((V.neg (coe_star_mul_self_eq_neg_one hu)).hom T).rationalVectors.range)}
    [IsProbabilityMeasure ν'] [ν'.IsAddRightInvariant]
    {θ' : W.spaceOfData (pairSigns s' (-s)) →L[ℂ] ℂ}
    (hθ' : IsThetaFunctional ((V.neg (coe_star_mul_self_eq_neg_one hu)).hom T).rationalVectors
      ν' θ') :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ (a b : normOneAutomorphicCharacters E) (𝔪 : Modulus E)
      (h𝔪 : 𝔪.IsConjFree)
      (Ψ : (n' × n → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ)
      (P : MvPolynomial (InfinitePlace E × n' × n) ℂ)
      (Γ K : Subgroup (finiteAdelicUnitaryGroup E n')) (g : adelicUnitaryGroup E s),
        conj (doubleCosetClassSum Γ K fun k ↦
          W.modKernel a b h₄ h₇ θ h𝔪 Ψ P (g, adelicUnitaryGroup.ofFinite E s' k)) =
          c * doubleCosetClassSum Γ K fun k ↦
            W.modKernel (a⁻¹ * normOneAutomorphicRestriction W.υ ^ Fintype.card n)
              (b⁻¹ * normOneAutomorphicRestriction W.υ ^ Fintype.card n') h₄ h₇ θ' h𝔪
              (fun r ↦ conj (Ψ (Ideal.Quotient.mk (completedIdeal E 𝔪.finitePart) ↑u⁻¹ • r)))
              (MvPolynomial.map (starRingEnd ℂ) P)
              (adelicUnitaryGroup.negEquiv E s g, adelicUnitaryGroup.ofFinite E s' k) := by
  obtain ⟨c, hc, h_conj⟩ :=
    W.exists_norm_eq_one_conj_modKernel_eq_mul_modKernel_neg hu V T h₄ h₇ hθ hθ'
  refine ⟨c, hc, fun a b 𝔪 h𝔪 Ψ P Γ K g ↦ ?_⟩
  -- Conjugation is injective and additive, so it commutes with class sums.
  rw [← smul_eq_mul, ← doubleCosetClassSum_smul]
  refine (map_doubleCosetClassSum_of_injective _ _ (starAddEquiv : ℂ ≃+ ℂ).toAddMonoidHom
    (starAddEquiv : ℂ ≃+ ℂ).injective _).trans
      (congrArg (doubleCosetClassSum _ _) (funext fun k ↦ ?_))
  rw [Function.comp_apply, AddEquiv.coe_toAddMonoidHom, starAddEquiv_apply, ← starRingEnd_apply,
    h_conj, Pi.smul_apply, smul_eq_mul]

end TauCeti.WeilData
