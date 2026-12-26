/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.ConstantTerm.Unfold
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IsotropicSplitting.LineUnfolding

/-!
# The constant term of the theta kernel in Iwasawa coordinates

Let `E` be a CM field containing a primitive fourth and a primitive seventh root of unity. Let `A`
split a framed hermitian space `S′` over `S` and `X` split `T′` over `T`, both along one isotropic
line. The constant term along `A` of the theta kernel of the pair `(S′, T′)` is the sum of
the terms `CT_ξ(ω_{a,b}(g, h) f)` over the rational vectors `ξ` of `T′`. When the term of the zero
vector vanishes, its integral over `Γ_{T′} \ G(t′)` unfolds along the isotropic lines to an integral
over `P_X(E) \ G(t′)`, for `P_X(E)` the rational stabilizer of the line of `X`. This file writes
that integral in the coordinates `h = n m(u⁻¹, h₀) κ` of the Iwasawa decomposition: if the function
`|u| ^ (|m| + 1) ∑_{c ∈ E^×} θ₀(λ₊(c)(ω_{a,b}(g, m(u⁻¹, h₀) κ) f))`, where `m` is the index type of
`T`, is integrable over `u ∈ E^× \ 𝔸_E^×`, `h₀ ∈ Γ_T \ G(t)` and `κ` in the maximal compact
subgroup, then up to a nonzero constant the integral over `Γ_{T′} \ G(t′)` is the integral of this
function.

## Main results

* `TauCeti.IsotropicSplitting.exists_integral_tsum_radicalThetaTerm_eq_smul_integral`: the
  unfolding in Iwasawa coordinates.

## Attribution

Ported from `New.Exchange.exists_unfold_constant_term` in
`src/Lib/SiegelWeil/Tower/ConstantTerm.lean` of leanprover-community/riemann-hypothesis at
`bc0e48a9c6` (https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, descended from
https://github.com/lsernau/grh-lean). There the theta functionals are fixed and the measures are
chosen; here they are parameters.

## References

* S. Rallis, *On the Howe duality conjecture*, Compositio Math. 51 (1984), Theorem I.1.1.
* C. Wu, *Irreducibility of theta lifting for unitary groups*, J. Number Theory 133 (2013),
  Proposition 3.1 (the case of unitary groups).
-/

public section
noncomputable section

open MeasureTheory NumberField
open scoped NNReal NumberField.AdeleRing

namespace TauCeti

namespace IsotropicSplitting

open ReproducingModel WeilData FramedHermitianSpace GlobalNumberFields HeckeCharacter

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n n' m m' : Type*} [Fintype n]
  [DecidableEq n] [Fintype n'] [DecidableEq n'] [Fintype m] [DecidableEq m] [Fintype m']
  [DecidableEq m'] {s : n → ℤˣ} {s' : n' → ℤˣ} {t : m → ℤˣ} {t' : m' → ℤˣ}
  {S : FramedHermitianSpace E s} {S' : FramedHermitianSpace E s'} {T : FramedHermitianSpace E t}
  {T' : FramedHermitianSpace E t'} (A : IsotropicSplitting S'.gram S.gram Unit)
  (X : IsotropicSplitting T'.gram T.gram Unit) {Φ : CMType E} (W : WeilData Φ)
  {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)
  (μ : Measure (((m' × Unit → InfiniteAdeleRing E) × (m' × Unit → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E (m' × Unit)).rationalVectors.range))
  (μ' : Measure (((Unit × n → InfiniteAdeleRing E) × (Unit × n → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E (Unit × n)).rationalVectors.range))
  {θ : W.spaceOfData (pairSigns t' s') →L[ℂ] ℂ} {θ₁ : W.spaceOfData (pairSigns t' s) →L[ℂ] ℂ}
  {θ₀ : W.spaceOfData (pairSigns t s) →L[ℂ] ℂ}
  [IsProbabilityMeasure μ] [μ.IsAddRightInvariant] [IsProbabilityMeasure μ']
  [μ'.IsAddRightInvariant] (hθ : IsLatticeInvariant (S'.hom T').rationalVectors θ)
  {ν₁ : Measure (((m' × n → InfiniteAdeleRing E) × (m' × n → 𝔸ᶠ[E])) ⧸
    (S.hom T').rationalVectors.range)} [IsProbabilityMeasure ν₁] [ν₁.IsAddRightInvariant]
  (hθ₁ : IsThetaFunctional (S.hom T').rationalVectors ν₁ θ₁)
  {ν₀ : Measure (((m × n → InfiniteAdeleRing E) × (m × n → 𝔸ᶠ[E])) ⧸
    (S.hom T).rationalVectors.range)} [IsProbabilityMeasure ν₀] [ν₀.IsAddRightInvariant]
  (hθ₀ : IsThetaFunctional (S.hom T).rationalVectors ν₀ θ₀)

include hθ hθ₁ hθ₀ in
/-- **Unfolding the constant term of the theta kernel in Iwasawa coordinates.** Let `E` be a CM
field containing a primitive fourth and a primitive seventh root of unity, let `A` and `X` split off
one isotropic line, and let `ρ`, `μ₀`, `ν` and `κ` be Haar measures on `G(t′)`, `G(t)`,
the ideles and the maximal compact subgroup of `G(t′)`. There is `c ≠ 0` such that for all `a`, `b`,
`g` and `f` for which the term `CT_0(ω_{a,b}(g, h) f)` of the zero vector vanishes for every `h`,
and for which `Θ((u, h), k) = |u| ^ (|m| + 1) ∑_{c ∈ E^×} θ₀(λ₊(c)(ω_{a,b}(g, m(u⁻¹, h) k) f))` is
integrable over `(E^× \ 𝔸_E^× × Γ_T \ G(t)) × K`, the sum `∑_ξ CT_ξ(ω_{a,b}(g, h) f)` over the
rational vectors is integrable over `Γ_{T′} \ G(t′)`, and its integral is `c` times that of `Θ`. The
sum over `E^×` is `TauCeti.IsotropicSplitting.lineSum`. Here `θ` is invariant under the rational
vectors of `Hom(S′, T′)`, `θ₁` and `θ₀` are theta functionals of `Hom(S, T′)` and `Hom(S, T)`, and
their measures, `μ` and `μ′` are right-invariant probability measures. -/
theorem exists_integral_tsum_radicalThetaTerm_eq_smul_integral
    (ρ : Measure (adelicUnitaryGroup E t')) [ρ.IsHaarMeasure]
    (μ₀ : Measure (adelicUnitaryGroup E t)) [μ₀.IsHaarMeasure]
    (ν : Measure (IdeleGroup (𝓞 E) E)) [ν.IsHaarMeasure]
    (κ : Measure (adelicUnitaryGroup.maxCompact E t')) [κ.IsHaarMeasure] :
    ∃ c ≠ (0 : ℝ), ∀ (a b : normOneAutomorphicCharacters E) (g : adelicUnitaryGroup E s')
      (f : W.spaceOfData (pairSigns t' s')),
      let Θ : (IdeleGroup (𝓞 E) E × adelicUnitaryGroup E t) × adelicUnitaryGroup.maxCompact E t' →
          ℂ := fun x ↦
        ((ideleNorm x.1.1 : ℝ≥0) ^ (Fintype.card m + 1) : ℝ) •
          A.lineSum X W h₄ h₇ a b μ μ' θ θ₁ θ₀ g f (X.adelicLineLevi x.1 * x.2)
      let α := (((IdeleGroup.principalSubgroup (𝓞 E) E).cutoffMeasure ν).prod
        (T.rationalPoints.cutoffMeasure μ₀)).prod κ
      (∀ h, A.radicalThetaTerm T' W μ θ θ₁ a b h₄ h₇ 0
        (W.pairWeilRep s' t' a b h₄ h₇ (g, h) f) = 0) → Integrable Θ α →
      Integrable (fun h ↦ ∑' ξ : Matrix m' Unit E, A.radicalThetaTerm T' W μ θ θ₁ a b h₄ h₇ ξ
          (W.pairWeilRep s' t' a b h₄ h₇ (g, h) f)) (T'.rationalPoints.cutoffMeasure ρ) ∧
        ∫ h, ∑' ξ : Matrix m' Unit E, A.radicalThetaTerm T' W μ θ θ₁ a b h₄ h₇ ξ
            (W.pairWeilRep s' t' a b h₄ h₇ (g, h) f) ∂T'.rationalPoints.cutoffMeasure ρ =
          c • ∫ x, Θ x ∂α := by
  obtain ⟨c, hc, h_iwasawa⟩ :=
    X.exists_integral_cutoffMeasure_rationalParabolic h₄ h₇ (B := ℂ) ρ μ₀ ν κ
  refine ⟨c, hc, fun a b g f ↦ ?_⟩
  intro Θ α h_zero hΘ
  -- `lineSum` is invariant under the unipotent radical and `P_X(E)`, so it has Iwasawa coordinates.
  obtain ⟨h_int, h_eq⟩ := h_iwasawa (A.lineSum X W h₄ h₇ a b μ μ' θ θ₁ θ₀ g f)
    (A.measurable_lineSum X W h₄ h₇ a b μ μ' θ θ₁ θ₀ g f)
    (fun x hx h ↦ by
      obtain ⟨z, y, rfl⟩ :=
        (X.mem_adelicUnipotentRadical_adelicK_iff (j := Units.mk0 W.j W.j_ne_zero) W.star_j).1 hx
      exact A.lineSum_adelicUnipotent_mul X W h₄ h₇ a b μ μ' g f hθ hθ₁ hθ₀ W.star_j z y h)
    (fun γ hγ h ↦ A.lineSum_mul_of_mem_rationalParabolic X W h₄ h₇ a b μ μ' g f hθ hθ₁ hθ₀ hγ h) hΘ
  rw [← h_eq]
  exact A.integral_tsum_radicalThetaTerm_eq_integral_lineSum_of_unique X W h₄ h₇ a b μ μ' g f
    hθ hθ₁ hθ₀ h_zero h_int

end IsotropicSplitting

end TauCeti
