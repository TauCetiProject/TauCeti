/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.NegSourceTheta
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.NamedData.Modulus.NegSource

/-!
# Conjugating the kernel modulo an ideal by negating the source

Let `E` be a CM field with Weil data `(j, α, υ)`, `V` and `T` hermitian spaces with adelic frames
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
`θ⁻(c D f) = conj θ(f)` (`TauCeti.WeilData.exists_norm_eq_one_apply_smul_negSource_map_eq_conj`),
intertwines the pair representations (`TauCeti.WeilData.pairWeilRep_negSource`), and carries the
datum of `Ψ` and `v_P` to that of `Ψ′` and `v_{conj P}` (`TauCeti.WeilData.negSource_map_modDatum`).

## Main results

* `TauCeti.WeilData.exists_norm_eq_one_conj_modKernel_eq_mul_modKernel_neg`:
  `conj θ_{a,b}[Ψ, P](g, h) = c · θ⁻_{a⁻¹ υ₁^{|n|}, b⁻¹ υ₁^{|n′|}}[Ψ′, conj P](g⁻, h)`, with
  `‖c‖ = 1`.

## Attribution

Adapted from `New.exists_conj_modKernel_eq_mul_modKernel_neg` in
`grh/src/Lib/Weil/DualPair/KernelLaws.lean` of grh-lean (https://github.com/lsernau/grh-lean at
commit 72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic, PBC). There
`θ` and `θ⁻` are the theta functionals fixed by the spaces and `u` is a chosen element; here they
are parameters.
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

/-- **Negating the source conjugates the kernels modulo an ideal**: for theta functionals `θ` of
`Hom(V, T)` and `θ⁻` of `Hom(V⁻, T)`, for right-invariant probability measures `ν`, `ν′` on the
quotients, where `V⁻` has the finite frame of `V` multiplied by `u`, there is `c` of modulus one
with `conj θ_{a,b}[Ψ, P](g, h) = c · θ⁻_{a⁻¹ υ₁^{|n|}, b⁻¹ υ₁^{|n′|}}[Ψ′, conj P](g⁻, h)` for all
`a`, `b`, `𝔪`, `Ψ`, `P`, `g`, `h`, where `Ψ′(r) = conj Ψ([u⁻¹] r)` and `conj P` has the conjugate
coefficients. -/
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
  -- `θ⁻(c D f) = conj θ(f)`, `D` intertwines the pair representations and carries the datum of
  -- `Ψ` and `v_P` to that of `Ψ′` and `v_{conj P}`.
  obtain ⟨c, hc, hθc⟩ := W.exists_norm_eq_one_apply_smul_negSource_map_eq_conj hu V T hθ hθ'
  refine ⟨c, hc, fun a b 𝔪 h𝔪 Ψ P g h ↦ ?_⟩
  rw [modKernel_apply, modKernel_apply, pairTheta_apply, pairTheta_apply, ← hθc, map_smul,
    smul_eq_mul, ← pairWeilRep_negSource, negSource_map_modDatum]

end TauCeti.WeilData
