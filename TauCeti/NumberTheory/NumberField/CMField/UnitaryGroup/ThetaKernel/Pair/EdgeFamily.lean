/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.Edge
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AutomorphicFunction.CuspKernel
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.Weight

/-!
# Edge families of theta lifts

An *edge family* over one real edge is a family of pairs `a i`, `b i` of characters of the
norm-one ideles of a CM field `E`, trivial on the principal ideles, together with two pairs `k`,
`k'` of types on the real groups of hermitian spaces `S`, `T` and a polynomial `P` in the real
coordinates of `Hom(S, T)`. The types `k false`, `k true` are cusp kernels of order `0` that are
complex conjugates of each other, and likewise `k'`; all `a i` have one weight and all `b i` one
weight, with a common tame part for each `i`; and the lifts by the data of `P` form an edge from
`k d` to `k' d` (`TauCeti.WeilData.IsPairEdge`). Edge families are the input of the seesaw
of periods.

## Main definitions

* `TauCeti.WeilData.IsConjKernelPair`: two functions on `G_∞(s)` are conjugate cusp kernels of
  order `0`.
* `TauCeti.WeilData.IsEdgeFamily`: the edge family.

## Main results

* `TauCeti.WeilData.IsEdgeFamily.isPairEdge_star`: an edge family is also an edge between the
  conjugates of the opposite types.

## Attribution

Adapted from `New.Exchange.IsConjKernelPair` and `New.Exchange.IsEdgeFamily` in
`src/Lib/Weil/Seesaw.lean` of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0; it
descends from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC). There the edge
clause is an edge of the real Weil representation for the common weights; here it is
`TauCeti.WeilData.IsPairEdge` for the automorphic characters of the family, and the weights are
read through `TauCeti.CMType.HasWeightTamePart`.
-/

public section
noncomputable section

open IsDedekindDomain MeasureTheory NumberField
open TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter

namespace TauCeti.WeilData

open ReproducingModel adelicUnitaryGroup FramedHermitianSpace

variable {E : Type} [Field E] [NumberField E] [IsCMField E] [DecidableEq (InfinitePlace E)]
  {Φ : CMType E} (W : WeilData Φ) {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
  (h₇ : IsPrimitiveRoot ζ₇ 7)

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] {s : n → ℤˣ}
  {t : m → ℤˣ} {S : FramedHermitianSpace E s} {T : FramedHermitianSpace E t}
  [MeasurableSpace (adelicUnitaryGroup E s)] [MeasurableSpace (adelicUnitaryGroup E t)]
  [MeasurableSpace (infiniteAdelicUnitaryGroup E s)]
  [OpensMeasurableSpace (infiniteAdelicUnitaryGroup E s)]
  [MeasurableSpace (infiniteAdelicUnitaryGroup E t)]
  [OpensMeasurableSpace (infiniteAdelicUnitaryGroup E t)]

/-- Two functions `k false`, `k true` on `G_∞(s)` form a **conjugate pair of cusp kernels** for the
measure `ρ`: each is a cusp kernel of order `0`, and they are complex conjugates of each other. -/
def IsConjKernelPair (ρ : Measure (infiniteAdelicUnitaryGroup E s))
    (k : Bool → infiniteAdelicUnitaryGroup E s → ℂ) : Prop :=
  ∀ d : Bool, IsCuspKernel ρ 0 (k d) ∧ k (!d) = star (k d)

/-- A family of pairs of characters `a i`, `b i` of the norm-one ideles over one real edge, with
types `k d` on `S` and `k' d` on `T` and polynomial `P`: (a) `k` and `k'` are conjugate pairs of
cusp kernels; (b) all `a i` have one weight `γ`, all `b i` one weight `γ'`, and for each `i`,
`a i` and `b i` have the same tame part; (c) the lifts of the pair kernels of `a i`, `b i` form an
edge between `k d` and `k' d` (`TauCeti.WeilData.IsPairEdge`). -/
structure IsEdgeFamily {I : Type*}
    (a b : I → normOneIdeles (maximalRealSubfield E) E →ₜ* Circle)
    (ha : ∀ i x, x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → a i x = 1)
    (hb : ∀ i x, x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → b i x = 1)
    {θ : W.spaceOfData (pairSigns t s) →L[ℂ] ℂ}
    (hθ : IsLatticeInvariant (S.hom T).rationalVectors θ)
    (μ : Measure (adelicUnitaryGroup E s)) (μ' : Measure (adelicUnitaryGroup E t))
    (ρ : Measure (infiniteAdelicUnitaryGroup E s)) (ρ' : Measure (infiniteAdelicUnitaryGroup E t))
    (k : Bool → infiniteAdelicUnitaryGroup E s → ℂ) (k' : Bool → infiniteAdelicUnitaryGroup E t → ℂ)
    (d : Bool) (P : MvPolynomial (InfinitePlace E × m × n) ℂ) : Prop where
  /-- The types on `S` are a conjugate pair of cusp kernels. -/
  conjPair : IsConjKernelPair ρ k
  /-- The types on `T` are a conjugate pair of cusp kernels. -/
  conjPair' : IsConjKernelPair ρ' k'
  /-- The characters `a i` have one weight `γ`, the `b i` one weight `γ'`, and for each `i` the
  characters `a i`, `b i` share a tame part `ψ` on a finite set `Q` of places, which may depend
  on `i`. -/
  weights : ∃ γ γ' : InfinitePlace E → ℤ, ∀ i, ∃ (Q : Finset (HeightOneSpectrum (𝓞 E)))
    (ψ : (v : Q) → (IsLocalRing.ResidueField (v.val.adicCompletionIntegers E))ˣ →* Circle),
    Φ.HasWeightTamePart γ ψ (a i) ∧ Φ.HasWeightTamePart γ' ψ (b i)
  /-- The lifts form an edge between `k d` and `k' d`. -/
  isPairEdge : W.IsPairEdge h₄ h₇ (fun i ↦ circleNormOneAutomorphicCharacter (a i) (ha i))
    (fun i ↦ circleNormOneAutomorphicCharacter (b i) (hb i)) hθ μ μ' ρ ρ' (k d) (k' d) P

variable {W h₄ h₇}

/-- An edge family is also an edge between the conjugates `star (k !d)` and `star (k' !d)` of the
opposite types, which are `k d` and `k' d`. -/
theorem IsEdgeFamily.isPairEdge_star {I : Type*}
    {a b : I → normOneIdeles (maximalRealSubfield E) E →ₜ* Circle}
    {ha : ∀ i x, x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → a i x = 1}
    {hb : ∀ i x, x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → b i x = 1}
    {θ : W.spaceOfData (pairSigns t s) →L[ℂ] ℂ}
    {hθ : IsLatticeInvariant (S.hom T).rationalVectors θ}
    {μ : Measure (adelicUnitaryGroup E s)} {μ' : Measure (adelicUnitaryGroup E t)}
    {ρ : Measure (infiniteAdelicUnitaryGroup E s)} {ρ' : Measure (infiniteAdelicUnitaryGroup E t)}
    {k : Bool → infiniteAdelicUnitaryGroup E s → ℂ} {k' : Bool → infiniteAdelicUnitaryGroup E t → ℂ}
    {d : Bool} {P : MvPolynomial (InfinitePlace E × m × n) ℂ}
    (h : W.IsEdgeFamily h₄ h₇ a b ha hb hθ μ μ' ρ ρ' k k' d P) :
    W.IsPairEdge h₄ h₇ (fun i ↦ circleNormOneAutomorphicCharacter (a i) (ha i))
      (fun i ↦ circleNormOneAutomorphicCharacter (b i) (hb i)) hθ μ μ' ρ ρ'
      (star (k !d)) (star (k' !d)) P := by
  simpa only [(h.conjPair d).2, (h.conjPair' d).2, star_star] using h.isPairEdge

end TauCeti.WeilData
