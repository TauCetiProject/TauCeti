/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Bordered.CurveHomology
public import TauCeti.LowDimTopology.Bordered.Grading.Domain

/-!
# The gradings of the generators of a bordered Heegaard diagram

Lipshitz, Ozsváth and Thurston grade the bordered invariants of a bordered Heegaard diagram one
spin^c structure at a time. Fix a generator `x₀`. For a generator `x` in the same `ε`-class,
`ε(x₀, x) = 0`, there is a domain `B` from `x₀` to `x` with basepoint multiplicity zero, and the
grading of `x` is the right coset `P(x₀) g'(B)` of the grading `g'(B)` of `B` modulo the
subgroup `P(x₀)` of gradings of periodic domains at `x₀`. It does not depend on the choice of `B`
(`TauCeti.BorderedHeegaardRegionSystem.IsDomainBetween.rightRel_domainGrading`). Generators in
other `ε`-classes get no grading from `x₀`: no domain connects them to `x₀`.

This file defines that grading,
`TauCeti.BorderedHeegaardRegionSystem.generatorGrading χ x₀ x h : P(x₀) \ G`, for a generator `x`
with `h : ε(x₀, x) = 0`, where `G` is the grading group `TauCeti.StrandGradingGroup (Fin n)` and
`χ` records the Euler characteristics of the regions. Its characteristic property is that it is
the class of `g'(B)` for every domain `B` from `x₀` to `x` with basepoint multiplicity zero
(`TauCeti.BorderedHeegaardRegionSystem.IsDomainBetween.generatorGrading_eq`). The base generator
has the class of `1`, and a domain `B` of basepoint multiplicity zero from `x` to `y` multiplies
the grading by `g'(B)` on the right,
`gr(y) = gr(x) g'(B)`
(`TauCeti.BorderedHeegaardRegionSystem.IsDomainBetween.generatorGrading_eq_mk_mul`).

## Main definitions

* `TauCeti.BorderedHeegaardRegionSystem.generatorGrading`: the grading `P(x₀) g'(B)` of a
  generator in the `ε`-class of `x₀`.

## Main results

* `TauCeti.BorderedHeegaardRegionSystem.IsDomainBetween.generatorGrading_eq`: the grading is the
  class of the grading of any domain from `x₀` with basepoint multiplicity zero.
* `TauCeti.BorderedHeegaardRegionSystem.generatorGrading_self`: the base generator has grading
  the class of `1`.
* `TauCeti.BorderedHeegaardRegionSystem.IsDomainBetween.generatorGrading_eq_mk_mul`:
  `gr(y) = gr(x) g'(B)` for a domain `B` from `x` to `y` with basepoint multiplicity zero.

## References

* R. Lipshitz, P. Ozsváth and D. Thurston, *Bordered Heegaard Floer homology*, Mem. Amer. Math.
  Soc. **254** (2018), no. 1216, [arXiv:0810.0687](https://arxiv.org/abs/0810.0687), Chapter 10:
  the grading sets of the bordered invariants as cosets of the gradings of periodic domains, and
  the gradings of generators within a spin^c structure.
-/

public section

namespace TauCeti

namespace BorderedHeegaardRegionSystem

universe u v w r

variable {g n : ℕ} {Arc : Type u} {AlphaCircle : Type v} {Point : Type w} {Region : Type r}
  (H : BorderedHeegaardRegionSystem g n Arc AlphaCircle Point Region)
  [Fintype Point] [DecidableEq Region] [Fintype Region] (χ : Region → ℤ)

/-- The **grading of a generator** `x` in the `ε`-class of the base generator `x₀`: the right
coset `P(x₀) g'(B)` of the grading of a domain `B` from `x₀` to `x` with basepoint multiplicity
zero, modulo the gradings `P(x₀)` of the periodic domains at `x₀`. By
`IsDomainBetween.generatorGrading_eq` every such domain gives the same coset. -/
noncomputable def generatorGrading (x₀ x : H.Generator) (h : H.epsilon x₀ x = 0) :
    Quotient (QuotientGroup.rightRel (H.periodicGradings χ x₀)) :=
  Quotient.mk _ (H.domainGrading χ x₀ x ((epsilon_eq_zero_iff_exists_basepoint_eq 0).mp h).choose)

variable {H} {x₀ x y : H.Generator} {D B : Region → ℤ}

/-- **The grading of a generator is the class of the grading of any domain** from the base
generator to it with basepoint multiplicity zero. -/
theorem IsDomainBetween.generatorGrading_eq (hD : H.IsDomainBetween x₀ x D)
    (h₀ : D (H.borderRegion 0) = 0) (h : H.epsilon x₀ x = 0) :
    H.generatorGrading χ x₀ x h = Quotient.mk _ (H.domainGrading χ x₀ x D) := by
  have hB := ((epsilon_eq_zero_iff_exists_basepoint_eq 0).mp h).choose_spec
  exact Quotient.sound (hB.1.rightRel_domainGrading χ hD (h₀.trans hB.2.symm))

/-- The base generator has the grading of the trivial coset. -/
@[simp]
theorem generatorGrading_self (x₀ : H.Generator) (h : H.epsilon x₀ x₀ = 0) :
    H.generatorGrading χ x₀ x₀ h = Quotient.mk _ 1 := by
  rw [(isDomainBetween_zero x₀).generatorGrading_eq χ rfl, domainGrading_zero]

/-- **A domain multiplies the grading by its own grading.** If `B` connects `x` to `y` with
basepoint multiplicity zero, then `gr(y) = gr(x) g'(B)` for the gradings relative to any base
generator `x₀` in their `ε`-class: whenever `gr(x)` is the coset of `a`, `gr(y)` is the coset of
`a g'(B)`. -/
theorem IsDomainBetween.generatorGrading_eq_mk_mul (hB : H.IsDomainBetween x y B)
    (h₀ : B (H.borderRegion 0) = 0) {hx : H.epsilon x₀ x = 0} {a : StrandGradingGroup (Fin n)}
    (ha : H.generatorGrading χ x₀ x hx = Quotient.mk _ a) (hy : H.epsilon x₀ y = 0) :
    H.generatorGrading χ x₀ y hy = Quotient.mk _ (a * H.domainGrading χ x y B) := by
  obtain ⟨D, hD, hD₀⟩ := (epsilon_eq_zero_iff_exists_basepoint_eq 0).mp hx
  rw [hD.generatorGrading_eq χ hD₀] at ha
  have hrel : QuotientGroup.rightRel _ _ _ := Quotient.exact ha
  rw [(hD.add hB).generatorGrading_eq χ (by simp [hD₀, h₀]), hD.domainGrading_add χ hB]
  exact Quotient.sound <| QuotientGroup.rightRel_apply.mpr <| by
    simpa [mul_assoc] using QuotientGroup.rightRel_apply.mp hrel

end BorderedHeegaardRegionSystem

end TauCeti
