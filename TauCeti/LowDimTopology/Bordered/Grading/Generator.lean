/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Bordered.CurveHomology
public import TauCeti.LowDimTopology.Bordered.Grading.Domain
import TauCeti.Algebra.Group.Subgroup.Ker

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

This grading is a case of the grading relative to a subgroup `S` of the periodic domains and an
additive subgroup `K` of domains (`TauCeti.BorderedHeegaardRegionSystem.generatorGradingOf`): the
class of `g'(B)` modulo the gradings `P_S(x₀)` of the domains of `S`, for a domain `B ∈ K` from
`x₀` to `x`. It is well defined when the domains of `K` from `x₀` to itself lie in `S`. The grading
above takes for `S` all the periodic domains and for `K` the domains of basepoint multiplicity
zero; the generators of an arced diagram, with two basepoints, are graded by another choice.

## Main definitions

* `TauCeti.BorderedHeegaardRegionSystem.generatorGradingOf`: the grading `P_S(x₀) g'(B)` of a
  generator joined to `x₀` by a domain `B ∈ K`.
* `TauCeti.BorderedHeegaardRegionSystem.generatorGrading`: the grading `P(x₀) g'(B)` of a
  generator in the `ε`-class of `x₀`.

## Main results

* `TauCeti.BorderedHeegaardRegionSystem.IsDomainBetween.generatorGradingOf_eq`,
  `TauCeti.BorderedHeegaardRegionSystem.generatorGradingOf_self` and
  `TauCeti.BorderedHeegaardRegionSystem.IsDomainBetween.generatorGradingOf_eq_mk_mul`: the
  three properties below for the grading relative to `S` and `K`.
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

/-! ### Gradings relative to a subgroup of the periodic domains -/

section Of

/-- The **grading of a generator** `x` relative to a subgroup `S` of the periodic domains and an
additive subgroup `K` of domains: the right coset `P_S(x₀) g'(B)` of the grading of a domain
`B ∈ K` from `x₀` to `x`, modulo the gradings `P_S(x₀)` of the domains of `S` at `x₀`. When the
domains of `K` from `x₀` to itself lie in `S`, every such domain gives the same coset
(`IsDomainBetween.generatorGradingOf_eq`). -/
noncomputable def generatorGradingOf (S : AddSubgroup (Region → ℤ)) (hS : S ≤ H.periodicDomains)
    (K : AddSubgroup (Region → ℤ)) (x₀ x : H.Generator) (h : ∃ B ∈ K, H.IsDomainBetween x₀ x B) :
    Quotient (QuotientGroup.rightRel (H.periodicGradingsOf χ S hS x₀)) :=
  Quotient.mk _ (H.domainGrading χ x₀ x h.choose)

variable {H} {S K : AddSubgroup (Region → ℤ)} {hS : S ≤ H.periodicDomains}
  {x₀ x y : H.Generator} {D B : Region → ℤ}

/-- **The grading of a generator is the class of the grading of any domain of `K`** from the base
generator to it, when the domains of `K` from the base generator to itself lie in `S`. -/
theorem IsDomainBetween.generatorGradingOf_eq
    (hK : ∀ P ∈ K, H.IsDomainBetween x₀ x₀ P → P ∈ S) (hD : H.IsDomainBetween x₀ x D)
    (hDK : D ∈ K) (h : ∃ B ∈ K, H.IsDomainBetween x₀ x B) :
    H.generatorGradingOf χ S hS K x₀ x h = Quotient.mk _ (H.domainGrading χ x₀ x D) := by
  obtain ⟨hBK, hB⟩ := h.choose_spec
  refine Quotient.sound (hB.rightRel_periodicGradingsOf_domainGrading χ
    (hK _ (sub_mem hDK hBK) ?_))
  rw [sub_eq_add_neg]
  exact hD.add hB.neg

/-- The base generator has the grading of the trivial coset. -/
theorem generatorGradingOf_self (hK : ∀ P ∈ K, H.IsDomainBetween x₀ x₀ P → P ∈ S)
    (h : ∃ B ∈ K, H.IsDomainBetween x₀ x₀ B) :
    H.generatorGradingOf χ S hS K x₀ x₀ h = Quotient.mk _ 1 := by
  rw [(isDomainBetween_zero x₀).generatorGradingOf_eq χ hK (zero_mem K), domainGrading_zero]

/-- **A domain multiplies the grading by its own grading.** If `B ∈ K` connects `x` to `y`, then
`gr(y) = gr(x) g'(B)` for the gradings relative to `S`, `K` and a base generator `x₀` whose domains
of `K` to itself lie in `S`: whenever `gr(x)` is the coset of `a`, `gr(y)` is the coset of
`a g'(B)`. -/
theorem IsDomainBetween.generatorGradingOf_eq_mk_mul
    (hK : ∀ P ∈ K, H.IsDomainBetween x₀ x₀ P → P ∈ S) (hB : H.IsDomainBetween x y B) (hBK : B ∈ K)
    {hx : ∃ D ∈ K, H.IsDomainBetween x₀ x D} {a : StrandGradingGroup (Fin n)}
    (ha : H.generatorGradingOf χ S hS K x₀ x hx = Quotient.mk _ a)
    (hy : ∃ D ∈ K, H.IsDomainBetween x₀ y D) :
    H.generatorGradingOf χ S hS K x₀ y hy = Quotient.mk _ (a * H.domainGrading χ x y B) := by
  obtain ⟨D, hDK, hD⟩ := hx
  rw [hD.generatorGradingOf_eq χ hK hDK] at ha
  have hrel : QuotientGroup.rightRel _ _ _ := Quotient.exact ha
  rw [(hD.add hB).generatorGradingOf_eq χ hK (add_mem hDK hBK), hD.domainGrading_add χ hB]
  exact Quotient.sound <| QuotientGroup.rightRel_apply.mpr <| by
    simpa [mul_assoc] using QuotientGroup.rightRel_apply.mp hrel

end Of

/-! ### Gradings within an `ε`-class -/

/-- The **grading of a generator** `x` in the `ε`-class of the base generator `x₀`: the right
coset `P(x₀) g'(B)` of the grading of a domain `B` from `x₀` to `x` with basepoint multiplicity
zero, modulo the gradings `P(x₀)` of the periodic domains at `x₀`. By
`IsDomainBetween.generatorGrading_eq` every such domain gives the same coset. -/
noncomputable def generatorGrading (x₀ x : H.Generator) (h : H.epsilon x₀ x = 0) :
    Quotient (QuotientGroup.rightRel (H.periodicGradings χ x₀)) :=
  H.generatorGradingOf χ H.periodicDomains le_rfl
    (Pi.evalAddMonoidHom (fun _ => ℤ) (H.borderRegion 0)).ker x₀ x
    (have ⟨B, hB, hB₀⟩ := (epsilon_eq_zero_iff_exists_basepoint_eq 0).mp h
     ⟨B, AddMonoidHom.mem_ker_evalAddMonoidHom.mpr hB₀, hB⟩)

variable {H} {x₀ x y : H.Generator} {D B : Region → ℤ}

omit [Fintype Point] [DecidableEq Region] [Fintype Region] in
/-- A domain from a generator to itself with basepoint multiplicity zero is periodic. -/
private theorem mem_periodicDomains_of_mem_ker [Finite Point] :
    ∀ P ∈ (Pi.evalAddMonoidHom (fun _ => ℤ) (H.borderRegion 0)).ker,
      H.IsDomainBetween x₀ x₀ P → P ∈ H.periodicDomains :=
  fun _ hP hPx => isDomainBetween_self_iff.mp ⟨hPx, AddMonoidHom.mem_ker_evalAddMonoidHom.mp hP⟩

/-- **The grading of a generator is the class of the grading of any domain** from the base
generator to it with basepoint multiplicity zero. -/
theorem IsDomainBetween.generatorGrading_eq (hD : H.IsDomainBetween x₀ x D)
    (h₀ : D (H.borderRegion 0) = 0) (h : H.epsilon x₀ x = 0) :
    H.generatorGrading χ x₀ x h = Quotient.mk _ (H.domainGrading χ x₀ x D) :=
  hD.generatorGradingOf_eq (hS := le_rfl) χ mem_periodicDomains_of_mem_ker
    (AddMonoidHom.mem_ker_evalAddMonoidHom.mpr h₀) _

/-- The base generator has the grading of the trivial coset. -/
@[simp]
theorem generatorGrading_self (x₀ : H.Generator) (h : H.epsilon x₀ x₀ = 0) :
    H.generatorGrading χ x₀ x₀ h = Quotient.mk _ 1 :=
  generatorGradingOf_self (hS := le_rfl) χ mem_periodicDomains_of_mem_ker _

/-- **A domain multiplies the grading by its own grading.** If `B` connects `x` to `y` with
basepoint multiplicity zero, then `gr(y) = gr(x) g'(B)` for the gradings relative to any base
generator `x₀` in their `ε`-class: whenever `gr(x)` is the coset of `a`, `gr(y)` is the coset of
`a g'(B)`. -/
theorem IsDomainBetween.generatorGrading_eq_mk_mul (hB : H.IsDomainBetween x y B)
    (h₀ : B (H.borderRegion 0) = 0) {hx : H.epsilon x₀ x = 0} {a : StrandGradingGroup (Fin n)}
    (ha : H.generatorGrading χ x₀ x hx = Quotient.mk _ a) (hy : H.epsilon x₀ y = 0) :
    H.generatorGrading χ x₀ y hy = Quotient.mk _ (a * H.domainGrading χ x y B) :=
  hB.generatorGradingOf_eq_mk_mul (hS := le_rfl) χ mem_periodicDomains_of_mem_ker
    (AddMonoidHom.mem_ker_evalAddMonoidHom.mpr h₀) ha _

end BorderedHeegaardRegionSystem

end TauCeti
