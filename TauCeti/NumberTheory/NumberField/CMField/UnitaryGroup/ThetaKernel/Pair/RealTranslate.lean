/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.Fock.Fischer
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.Rational.Equivariance
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.WeightedSeesaw

/-!
# Periods of real translates of transposed lifts

Let `T'`, `S'` be framed hermitian spaces, and for each `j` in a type `J` let `a j`, `b j` be
automorphic characters of `U(1)` of weights `e`, `e'` that do not depend on `j`. Take the theta
kernel of the pair `(T', S')` for `a j`, `b j` and a form `θ`, with the groups exchanged, and its
lifts from `S'` to `T'` by the data `v ⊗ (lift Ψ · vac)` modulo `𝔪 j` (`TauCeti.WeilData.modDatum`).
Fix finite families of functions `f j i` on `G(s')`, `y j i` and weights `N j i` on `G(s)`, maps
`n j i : G(s) → G(t')` and coefficients `u j i`.

Suppose that for every polynomial `p` in a spanning set, the linear combinations over `i` with
coefficients `u j i` of the weighted periods `∫ N(g) y(g) L_p f (n g)` of the lifts by the Fock
vector of `p` are `β * c j` for a fixed vector `c` and some `β`. Then the same holds for the
lifts by the Fock vector of any polynomial, translated by any real point `r` of `T'`. A real
translate of a lift is the lift by the datum moved by `ω_∞(r, 1)`, which acts on the Fock vector
alone, and proportionality to `c` passes to limits of linear combinations.

## Main results

* `TauCeti.WeilData.exists_forall_sum_integral_mul_swap_lift_mul_ofInfinite_eq`: proportionality
  of the weighted periods passes from a spanning set of polynomials to the real translates of the
  lifts by any polynomial.

## Attribution

Adapted from the density and translation steps of `New.Exchange.seesaw_periods` and from
`New.Exchange.modTransposedLift_mul_real_eq_integral` in `src/Lib/Weil/Seesaw.lean` of the
community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0; it
descends from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC). There the
functions are forms of cusp types and the spanning set is that of matched polynomials; here the
functions decay rapidly and the spanning set is arbitrary.
-/

public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing MeasureTheory NumberField
open TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter

namespace TauCeti.WeilData

open ReproducingModel FramedHermitianSpace adelicUnitaryGroup

variable {E : Type} [Field E] [NumberField E] [IsCMField E] [DecidableEq (InfinitePlace E)]
  {Φ : CMType E} (W : WeilData Φ) {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
  (h₇ : IsPrimitiveRoot ζ₇ 7)
  {ι ι' κ' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] [Fintype κ']
  [DecidableEq κ'] {s : ι → ℤˣ} {s' : ι' → ℤˣ} {t' : κ' → ℤˣ} {S : FramedHermitianSpace E s}
  {S' : FramedHermitianSpace E s'} {T' : FramedHermitianSpace E t'}
  [MeasurableSpace (adelicUnitaryGroup E s)]
  [MeasurableSpace (adelicUnitaryGroup E s')] [OpensMeasurableSpace (adelicUnitaryGroup E s')]
  [MeasurableSpace (adelicUnitaryGroup E t')] [OpensMeasurableSpace (adelicUnitaryGroup E t')]
  {ν : Measure (adelicUnitaryGroup E s)} [IsFiniteMeasure ν]
  {ν' : Measure (adelicUnitaryGroup E s')} [IsFiniteMeasure ν']

/-- **Proportional periods of real translates of transposed lifts.** For each `j` let `a j`, `b j`
have the weights `e`, `e'`, and let `L^j_v` be the lift from `S'` to `T'` for the kernel of the
pair `(T', S')` with the groups exchanged and the datum `v ⊗ (lift Ψ j i · vac)` modulo `𝔪 j`. Let
`N j i`, `n j i`, `y j i` and `f j i` satisfy the hypotheses of
`TauCeti.FramedHermitianSpace.ThetaKernel.exists_continuousLinearMap_integral_mul_lift_comp`. If
for every `p` in a set `A` of polynomials that spans all polynomials the linear combinations
`∑ i, u j i * ∫ N j i (g) y j i (g) L^j_{v_p} (f j i) (n j i g) dν` are `β * c j` for one `β`, then
so are the combinations of the periods of the lifts by `v_P` translated by any real point `r` of
`T'`, for every polynomial `P`. -/
theorem exists_forall_sum_integral_mul_swap_lift_mul_ofInfinite_eq {J : Type*} {I : J → Type*}
    [∀ j, Fintype (I j)] {a b : J → normOneAutomorphicCharacters E} {e e' : InfinitePlace E → ℤ}
    (ha : ∀ j (x : normOneIdeles (maximalRealSubfield E) E),
      IdeleGroup.toFiniteIdele (𝓞 E) E x.val = 1 → ((a j).val x : ℂ) = Φ.normOneWeightCharacter e x)
    (hb : ∀ j (x : normOneIdeles (maximalRealSubfield E) E),
      IdeleGroup.toFiniteIdele (𝓞 E) E x.val = 1 →
        ((b j).val x : ℂ) = Φ.normOneWeightCharacter e' x)
    {θ : W.spaceOfData (pairSigns s' t') →L[ℂ] ℂ}
    (hθ : IsLatticeInvariant (T'.hom S').rationalVectors θ) {𝔪 : J → Modulus E}
    (h𝔪 : ∀ j, (𝔪 j).IsConjFree)
    (Ψ : ∀ j, I j → (ι' × κ' → integralAdeles (𝓞 E) E ⧸ completedIdeal E (𝔪 j).finitePart) → ℂ)
    {u : ∀ j, I j → ℂ} {c : J → ℂ} {N y : ∀ j, I j → adelicUnitaryGroup E s → ℂ}
    {n : ∀ j, I j → adelicUnitaryGroup E s → adelicUnitaryGroup E t'}
    {f : ∀ j, I j → adelicUnitaryGroup E s' → ℂ}
    (hN : ∀ j i, S.HasModerateGrowth (N j i)) (hNm : ∀ j i, AEStronglyMeasurable (N j i) ν)
    (hn : ∀ j i, Measurable (n j i))
    (hnB : ∀ j i, ∃ B : ℝ, ∀ g, T'.height (n j i g) ≤ B * S.height g)
    (hy : ∀ j i, S.HasRapidDecay (y j i)) (hym : ∀ j i, AEStronglyMeasurable (y j i) ν)
    (hf : ∀ j i, S'.HasRapidDecay (f j i)) (hfm : ∀ j i, AEStronglyMeasurable (f j i) ν')
    {A : Set (MvPolynomial (InfinitePlace E × ι' × κ') ℂ)} (hA : Submodule.span ℂ A = ⊤)
    (hprop : ∀ p ∈ A, ∃ β : ℂ, ∀ j, ∑ i, u j i * ∫ g, N j i g * y j i g *
      (W.pairThetaKernel (a j) (b j) h₄ h₇ hθ).swap.lift ν'
        (W.modDatum (ε := pairSigns s' t') (h𝔪 j) (Ψ j i) (Fock.polyVector _ p)) (f j i)
        (n j i g) ∂ν = β * c j)
    (P : MvPolynomial (InfinitePlace E × ι' × κ') ℂ) (r : infiniteAdelicUnitaryGroup E t') :
    ∃ β : ℂ, ∀ j, ∑ i, u j i * ∫ g, N j i g * y j i g *
      (W.pairThetaKernel (a j) (b j) h₄ h₇ hθ).swap.lift ν'
        (W.modDatum (ε := pairSigns s' t') (h𝔪 j) (Ψ j i) (Fock.polyVector _ P)) (f j i)
        (n j i g * ofInfinite E t' r) ∂ν = β * c j := by
  -- The datum modulo `𝔪 j` is a continuous linear function of the Fock vector.
  let D (j : J) (i : I j) :
      Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns s' t')) →L[ℂ]
        W.spaceOfData (pairSigns s' t') :=
    (W.realIntegrated (pairSigns s' t')).flip
      (W.schrodingerOp (pairSigns s' t') (h𝔪 j).indicatorOne_support_mul_star_eq_zero
        (W.integralBoxResidueLiftRange (h𝔪 j).indicatorOne_support_mul_star_eq_zero
          (𝔪 j).finitePart_ne_bot (Ψ j i))
        (W.dataVacuum (pairSigns s' t')))
  have hD (j : J) (i : I j) v : D j i v = W.modDatum (h𝔪 j) (Ψ j i) v := by
    rw [W.modDatum_def]
    exact ContinuousLinearMap.flip_apply _ _ _
  -- The Fock vectors of `A` span a dense subspace, since polynomial vectors are dense.
  have hdense : Dense (Submodule.span ℂ (Fock.polyVector (Fock.blockSign (InfinitePlace E)
      (pairSigns s' t')) '' A) : Set (Fock.FockSpace (Fock.blockSign (InfinitePlace E)
        (pairSigns s' t')))) := by
    rw [Submodule.span_image, hA, Submodule.map_top]
    exact Fock.denseRange_polyVector
  -- A real translate of the lift is the lift by the Fock vector moved by `ω_∞(r, 1)`.
  have htrans (j : J) (i : I j) (g : adelicUnitaryGroup E s) :
      (W.pairThetaKernel (a j) (b j) h₄ h₇ hθ).swap.lift ν'
          (W.modDatum (ε := pairSigns s' t') (h𝔪 j) (Ψ j i) (Fock.polyVector _ P)) (f j i)
          (n j i g * ofInfinite E t' r) =
        (W.pairThetaKernel (a j) (b j) h₄ h₇ hθ).swap.lift ν' (D j i
          (realPairWeil Φ t' s' e e' (r, 1) (Fock.polyVector _ P))) (f j i) (n j i g) := by
    rw [ThetaKernel.lift_mul_right, ThetaKernel.swap_omega_apply, pairThetaKernel_omega, hD,
      ← map_one (ofInfinite E s'), W.pairWeilRep_ofInfinite_modDatum (h𝔪 j) (ha j) (hb j)]
  simp only [htrans]
  refine ThetaKernel.exists_forall_sum_integral_mul_lift_comp_eq_of_dense
    (fun j ↦ (W.pairThetaKernel (a j) (b j) h₄ h₇ hθ).swap) hN hNm hn hnB hy hym hf hfm D
    hdense ?_ _
  rintro _ ⟨p, hp, rfl⟩
  simpa only [hD] using hprop p hp

end TauCeti.WeilData
