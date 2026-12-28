/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.Edge.Family
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.RealTranslate

/-!
# The seesaw of periods along two edge families

Take an edge family from `S` to `T` (characters `a j`, `b j`, types `k`, `l`, polynomial `P`) and
one from `T'` to `S'` (characters `a' j`, `b' j`, types `l'`, `k'`, polynomial `P'`). Let `y j i`
be forms of type `k d` on `S`, `f j i` forms of type `k' (!d')` on `S'`, and `N j i`, `n j i`
moderate weights and maps from `G(s)` to `G(t')`. A polynomial `p` for the pair `(T', S')` is
*matched* if there are a polynomial `Q`, residue functions `Ψ j i` and moderate weights `M j i`
with maps `m j i : G(s') → G(t)` such that (a) for every real point of `T` the combinations, with
coefficients `u j i`, of the periods of `f j i` against the translates of the lifts of `y j i` by
`P` are proportional to a fixed vector `c`, and (b) the kernel of `p` weighted by `N` agrees with
the kernel of `Q` weighted by `M`. If the matched polynomials span all polynomials, then the
combinations of the periods of `y j i` against the real translates of the transposed lifts of
`f j i` by any Fock vector are proportional to `c`.

## Main results

* `TauCeti.WeilData.IsEdgeFamily.exists_forall_sum_integral_mul_swap_lift_mul_ofInfinite_eq`: the
  seesaw of periods.

## Attribution

Adapted from `New.Exchange.IsSeesawMatched`, `New.Exchange.mem_span_of_isSeesawMatched` and
`New.Exchange.seesaw_periods` in `src/Lib/Weil/Seesaw.lean` of the community Riemann Hypothesis
repository (https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`,
Apache 2.0; it descends from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC).
There the matched polynomials are a named predicate and the coefficients run over finite sets; here
the predicate is written out in the hypothesis and the coefficients run over finite types. The
seesaw identity goes back to S. Kudla, *Seesaw dual reductive pairs* (1984).
-/

public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing MeasureTheory NumberField
open TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter

namespace TauCeti.WeilData

open ReproducingModel FramedHermitianSpace adelicUnitaryGroup

variable {E : Type} [Field E] [NumberField E] [IsCMField E] [DecidableEq (InfinitePlace E)]
  {Φ : CMType E} {W : WeilData Φ} {ζ₄ ζ₇ : E} {h₄ : IsPrimitiveRoot ζ₄ 4}
  {h₇ : IsPrimitiveRoot ζ₇ 7}
  {ι κ ι' κ' : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype ι']
  [DecidableEq ι'] [Fintype κ'] [DecidableEq κ'] {s : ι → ℤˣ} {t : κ → ℤˣ} {s' : ι' → ℤˣ}
  {t' : κ' → ℤˣ} {S : FramedHermitianSpace E s} {T : FramedHermitianSpace E t}
  {S' : FramedHermitianSpace E s'} {T' : FramedHermitianSpace E t'}
  [MeasurableSpace (adelicUnitaryGroup E s)] [OpensMeasurableSpace (adelicUnitaryGroup E s)]
  [MeasurableSpace (adelicUnitaryGroup E t)] [BorelSpace (adelicUnitaryGroup E t)]
  [MeasurableMul₂ (adelicUnitaryGroup E t)]
  [MeasurableSpace (adelicUnitaryGroup E s')] [OpensMeasurableSpace (adelicUnitaryGroup E s')]
  [MeasurableSpace (adelicUnitaryGroup E t')] [OpensMeasurableSpace (adelicUnitaryGroup E t')]
  [MeasurableSpace (infiniteAdelicUnitaryGroup E s)]
  [OpensMeasurableSpace (infiniteAdelicUnitaryGroup E s)]
  [MeasurableSpace (infiniteAdelicUnitaryGroup E t)]
  [OpensMeasurableSpace (infiniteAdelicUnitaryGroup E t)]
  [MeasurableSpace (infiniteAdelicUnitaryGroup E s')]
  [OpensMeasurableSpace (infiniteAdelicUnitaryGroup E s')]
  [MeasurableSpace (infiniteAdelicUnitaryGroup E t')]
  [OpensMeasurableSpace (infiniteAdelicUnitaryGroup E t')]

/-- **The seesaw of periods.** Let `h` be an edge family from `S` to `T` with polynomial `P` and
`h'` one from `T'` to `S'` with polynomial `P'`, where `h` is for the characters `a j`, `b j` and
`h'` for the characters `a' j`, `b' j`. Let `y j i` be forms of type `k d` on `S`, `f j i` forms
of type `k' (!d')` on `S'`, and let `N j i`, `n j i` satisfy the hypotheses of
`TauCeti.FramedHermitianSpace.ThetaKernel.exists_continuousLinearMap_integral_mul_lift_comp`.
Suppose the matched polynomials `p` span all polynomials: those for which there are `Q`, residue
functions `Ψ j i` modulo `𝔪 j`, moderate weights `M j i` and measurable maps `m j i` such that the
`u`-combinations of the periods with weight `M` of `f j i` against the real translates of the lifts
of `y j i` by `P` and `Ψ j i` are multiples of `c`, and the kernel of `p` weighted by `N` is the
kernel of `Q` weighted by `M`. Then for every real point `r` of `T'` the `u`-combinations of the
periods with weight `N` of `y j i` against the translates by `r` of the transposed lifts of `f j i`
by any Fock vector `v` and `Ψ' j i` are `β * c j` for one `β`. -/
theorem IsEdgeFamily.exists_forall_sum_integral_mul_swap_lift_mul_ofInfinite_eq
    {J : Type*} {I : J → Type*} [∀ j, Fintype (I j)]
    {a b : J → normOneIdeles (maximalRealSubfield E) E →ₜ* Circle}
    {ha : ∀ j x, x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → a j x = 1}
    {hb : ∀ j x, x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → b j x = 1}
    {θ : W.spaceOfData (pairSigns t s) →L[ℂ] ℂ}
    {hθ : IsLatticeInvariant (S.hom T).rationalVectors θ}
    {μ : Measure (adelicUnitaryGroup E s)} [IsFiniteMeasure μ]
    {μT : Measure (adelicUnitaryGroup E t)} {ρ : Measure (infiniteAdelicUnitaryGroup E s)}
    {ρT : Measure (infiniteAdelicUnitaryGroup E t)} [SFinite ρT]
    {k : Bool → infiniteAdelicUnitaryGroup E s → ℂ} {l : Bool → infiniteAdelicUnitaryGroup E t → ℂ}
    {d : Bool} {P : MvPolynomial (InfinitePlace E × κ × ι) ℂ}
    (h : W.IsEdgeFamily h₄ h₇ a b ha hb hθ μ μT ρ ρT k l d P)
    {a' b' : J → normOneIdeles (maximalRealSubfield E) E →ₜ* Circle}
    {ha' : ∀ j x, x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → a' j x = 1}
    {hb' : ∀ j x, x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → b' j x = 1}
    {θ' : W.spaceOfData (pairSigns s' t') →L[ℂ] ℂ}
    {hθ' : IsLatticeInvariant (T'.hom S').rationalVectors θ'}
    {μT' : Measure (adelicUnitaryGroup E t')} {μ' : Measure (adelicUnitaryGroup E s')}
    [IsFiniteMeasure μ'] {ρT' : Measure (infiniteAdelicUnitaryGroup E t')}
    {ρ' : Measure (infiniteAdelicUnitaryGroup E s')}
    {l' : Bool → infiniteAdelicUnitaryGroup E t' → ℂ}
    {k' : Bool → infiniteAdelicUnitaryGroup E s' → ℂ} {d' : Bool}
    {P' : MvPolynomial (InfinitePlace E × ι' × κ') ℂ}
    (h' : W.IsEdgeFamily h₄ h₇ a' b' ha' hb' hθ' μT' μ' ρT' ρ' l' k' d' P')
    {𝔪 : J → Modulus E} (h𝔪 : ∀ j, (𝔪 j).IsConjFree)
    (Ψ' : ∀ j, I j → (ι' × κ' → integralAdeles (𝓞 E) E ⧸ completedIdeal E (𝔪 j).finitePart) → ℂ)
    {u : ∀ j, I j → ℂ} {c : J → ℂ} (y : ∀ j, I j → (S.formsOfType ρ (k d)).toSubmodule)
    (f : ∀ j, I j → (S'.formsOfType ρ' (k' !d')).toSubmodule)
    {N : ∀ j, I j → adelicUnitaryGroup E s → ℂ}
    {n : ∀ j, I j → adelicUnitaryGroup E s → adelicUnitaryGroup E t'}
    (hN : ∀ j i, S.HasModerateGrowth (N j i)) (hNm : ∀ j i, AEStronglyMeasurable (N j i) μ)
    (hn : ∀ j i, Measurable (n j i))
    (hnB : ∀ j i, ∃ B : ℝ, ∀ g, T'.height (n j i g) ≤ B * S.height g)
    (hspan : Submodule.span ℂ {p : MvPolynomial (InfinitePlace E × ι' × κ') ℂ |
      ∃ (Q : MvPolynomial (InfinitePlace E × κ × ι) ℂ)
        (Ψ : ∀ j, I j → (κ × ι → integralAdeles (𝓞 E) E ⧸ completedIdeal E (𝔪 j).finitePart) → ℂ)
        (M : ∀ j, I j → adelicUnitaryGroup E s' → ℂ)
        (m : ∀ j, I j → adelicUnitaryGroup E s' → adelicUnitaryGroup E t),
        (∀ j i, S'.HasModerateGrowth (M j i)) ∧ (∀ j i, AEStronglyMeasurable (M j i) μ') ∧
        (∀ j i, Measurable (m j i)) ∧
        -- (a) the `u`-combinations of the periods of the translated lifts by `P` are multiples
        -- of `c`
        (∀ r : infiniteAdelicUnitaryGroup E t, ∃ β : ℂ, ∀ j, ∑ i, u j i * ∫ x, M j i x *
          (f j i).val x * (W.pairThetaKernel (circleNormOneAutomorphicCharacter (a j) (ha j))
            (circleNormOneAutomorphicCharacter (b j) (hb j)) h₄ h₇ hθ).lift μ
            (W.modDatum (ε := pairSigns t s) (h𝔪 j) (Ψ j i) (Fock.polyVector _ P)) (y j i).val
            (m j i x * ofInfinite E t r) ∂μ' = β * c j) ∧
        -- (b) the kernel of `p` weighted by `N` is the kernel of `Q` weighted by `M`
        ∀ j i g x, N j i g *
          (W.pairThetaKernel (circleNormOneAutomorphicCharacter (a' j) (ha' j))
            (circleNormOneAutomorphicCharacter (b' j) (hb' j)) h₄ h₇ hθ').swap.θ
            ((W.pairThetaKernel (circleNormOneAutomorphicCharacter (a' j) (ha' j))
              (circleNormOneAutomorphicCharacter (b' j) (hb' j)) h₄ h₇ hθ').swap.ω
              (x, n j i g) (W.modDatum (ε := pairSigns s' t') (h𝔪 j) (Ψ' j i)
                (Fock.polyVector _ p))) =
          M j i x * (W.pairThetaKernel (circleNormOneAutomorphicCharacter (a j) (ha j))
            (circleNormOneAutomorphicCharacter (b j) (hb j)) h₄ h₇ hθ).θ
            ((W.pairThetaKernel (circleNormOneAutomorphicCharacter (a j) (ha j))
              (circleNormOneAutomorphicCharacter (b j) (hb j)) h₄ h₇ hθ).ω (g, m j i x)
              (W.modDatum (ε := pairSigns t s) (h𝔪 j) (Ψ j i) (Fock.polyVector _ Q)))} = ⊤)
    (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns s' t')))
    (r : infiniteAdelicUnitaryGroup E t') :
    ∃ β : ℂ, ∀ j, ∑ i, u j i * ∫ g, N j i g * (y j i).val g *
      (W.pairThetaKernel (circleNormOneAutomorphicCharacter (a' j) (ha' j))
        (circleNormOneAutomorphicCharacter (b' j) (hb' j)) h₄ h₇ hθ').swap.lift μ'
        (W.modDatum (ε := pairSigns s' t') (h𝔪 j) (Ψ' j i) v) (f j i).val
        (n j i g * ofInfinite E t' r) ∂μ = β * c j := by
  -- The characters `a' j`, `b' j` have weights `γ`, `γ'` that do not depend on `j`.
  obtain ⟨γ, γ', hw⟩ := h'.exists_hasWeightTamePart
  choose Q ψ hw using hw
  -- Forms of type `k d` on `S` and of type `k' (!d')` on `S'` decay rapidly (they are sources of
  -- arrows).
  have hy (j : J) (i : I j) : S.HasRapidDecay (y j i).val :=
    (h.isPairEdge.isArrow j (h𝔪 j) 0).hasRapidDecay (y j i)
  have hf (j : J) (i : I j) : S'.HasRapidDecay (f j i).val :=
    (h'.isPairEdge_star.isArrow_swap j (h𝔪 j) 0).hasRapidDecay (f j i)
  refine _root_.TauCeti.WeilData.exists_forall_sum_integral_mul_swap_lift_mul_ofInfinite_eq W h₄ h₇
    (e := γ) (e' := γ')
    (fun j x hx ↦ by
      rw [coe_circleNormOneAutomorphicCharacter_apply]
      exact congrArg (fun z : Circle ↦ (z : ℂ)) ((hw j).1.apply_of_toFiniteIdele_eq_one x hx))
    (fun j x hx ↦ by
      rw [coe_circleNormOneAutomorphicCharacter_apply]
      exact congrArg (fun z : Circle ↦ (z : ℂ)) ((hw j).2.apply_of_toFiniteIdele_eq_one x hx))
    hθ' h𝔪 Ψ' hN hNm hn hnB hy (fun j i ↦ (y j i).val.val.continuous.aestronglyMeasurable) hf
    (fun j i ↦ (f j i).val.val.continuous.aestronglyMeasurable) hspan ?_ v r
  rintro p ⟨Q, Ψ, M, m, hM, hMm, hm, hper, hker⟩
  -- The lift by `Q` is the convolution of the lift by `P`, which is a bounded form.
  obtain ⟨α, hα, hconv⟩ := h.isPairEdge.exists_lift_eq_infiniteConv Q
  have hA (j : J) (i : I j) := h.isPairEdge.isArrow j (h𝔪 j) (Ψ j i)
  refine ThetaKernel.exists_forall_sum_integral_mul_lift_comp_eq
    (fun j ↦ W.pairThetaKernel (circleNormOneAutomorphicCharacter (a j) (ha j))
      (circleNormOneAutomorphicCharacter (b j) (hb j)) h₄ h₇ hθ)
    (fun j ↦ (W.pairThetaKernel (circleNormOneAutomorphicCharacter (a' j) (ha' j))
      (circleNormOneAutomorphicCharacter (b' j) (hb' j)) h₄ h₇ hθ').swap)
    hN hNm hn hnB hy (fun j i ↦ (y j i).val.val.continuous.aestronglyMeasurable) hf
    (fun j i ↦ (f j i).val.val.continuous.aestronglyMeasurable) hM hMm hm hker hα
    (fun j i ↦ (hA j i).coe_formLift (y j i) ▸
      ((hA j i).formLift (y j i)).val.val.continuous.measurable)
    (C := fun j i ↦ ‖((hA j i).formLift (y j i)).val.val‖)
    (fun j i g ↦ (hA j i).coe_formLift (y j i) ▸
      ((hA j i).formLift (y j i)).val.val.norm_coe_le_norm g)
    (fun j i ↦ hconv j (h𝔪 j) (Ψ j i) (y j i)) hper

end TauCeti.WeilData
