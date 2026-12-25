/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Bordered.Grading.EmbeddedIndex
public import TauCeti.LowDimTopology.Bordered.Grading.Refined
public import TauCeti.LowDimTopology.Bordered.StrandsAlgebra.BoundaryMonotone
import TauCeti.Algebra.BigOperators.Group.List

/-!
# The grading law of the type `A` module of a bordered Heegaard diagram

A bordered Heegaard diagram `H` with boundary the pointed matched circle `Z` has a type `A` module
`CFA(H)` over the algebra `A(Z)`, a right `A∞` module on the generators of `H`. Its operations are

`m_{m+1}(x, a(ρ₁), …, a(ρₘ)) = ∑ y, #ℳ(x, y; ρ) y`,

where `#ℳ(x, y; ρ)` counts holomorphic curves from `x` to `y` in the classes `(B, ρ)` of embedded
index one: `B` is a domain from `x` to `y` with multiplicity zero at the basepoint region, and
`ρ = (ρ₁, …, ρₘ)` is a sequence of sets of Reeb chords whose classes add up to the part of the
boundary of `B` along `∂Σ`. The generator `x` satisfies `x I_A(x) = x` with `I_A(x) = I(o(x))`, the
idempotent of the arcs occupied by `x`, so the inputs that contribute are of the form
`aᵢ = I(sᵢ₋₁) a(ρᵢ) I(sᵢ)` for sets of arcs `o(x) = s₀, s₁, …, sₘ = o(y)`.

This file proves the grading law of these operations, whatever the counts are (Lipshitz, Ozsváth
and Thurston, §10.3–10.5). Fix grading refinement data `ψ` for `Z`, grade `A(Z)` by its refined
grading (`TauCeti.MatchedGradingRefinement.gradedPart`), and grade the generators in the
`ε`-class of a base generator `x₀` by their refined gradings
(`TauCeti.BorderedHeegaardRegionSystem.refinedGeneratorGrading`), in the right cosets
`P_ψ(x₀) \ G`. If `(B, ρ)` has embedded index `k` and the inputs `aᵢ` are nonzero of degrees `cᵢ`,
then `gr(y) = gr(x) λ^(m - k) c₁ ⋯ cₘ`
(`IsDomainBetween.refinedGeneratorGrading_eq_mk_mul_lambda_zpow_mul_prod` in the namespace
`TauCeti.BorderedHeegaardRegionSystem`).
For `k = 1` this is the degree `λ^(m - 1)` that a graded `A∞` module asks of `m_{m+1}`
(`TauCeti.UngradedAInfinityRightModule.IsGraded`), matching the degree `λ⁻¹` of the differential
`m₁`. The law is stated for the inputs separately, not for their product in `A(Z)`: an operation
`m_{m+1}(x, a₁, …, aₘ)` of an `A∞` module can be nonzero when `a₁ ⋯ aₘ = 0`.

The proof has three steps.

* **The degrees of the inputs.** The input `I(sᵢ₋₁) a(ρᵢ) I(sᵢ)` has refined grading
  `ψ(sᵢ₋₁) gr'(ρᵢ) ψ(sᵢ)⁻¹` (`TauCeti.StrandsAlgebra.chordElement_mem_gradedPart`,
  `TauCeti.MatchedGradingRefinement.matchedIdem_mul_mul_matchedIdem_mem_gradedPart`), and being
  nonzero it has no other degree, since the graded parts are independent
  (`TauCeti.StrandsAlgebra.iSupIndep_gradedPartBy`).
* **Telescoping.** The product of these degrees is `ψ(o(x)) gr'(ρ₁) ⋯ gr'(ρₘ) ψ(o(y))⁻¹`: the
  intermediate refinement data cancel (`List.prod_ofFn_mul_mul_inv`).
* **The refined grading of the domain.** For a compatible class,
  `g'(B) = λ^(m - ind(B, ρ)) gr'(ρ₁) ⋯ gr'(ρₘ)`
  (`TauCeti.BorderedHeegaardRegionSystem.domainGrading_eq_lambda_zpow_mul_prod`), so, `λ` being
  central, the refined grading of `B` is `λ^(m - ind(B, ρ))` times the product of the degrees of
  the inputs (`TauCeti.BorderedHeegaardRegionSystem.refinedDomainGrading_eq_lambda_zpow_mul`),
  while `gr(y) = gr(x) g(B)`
  (`TauCeti.BorderedHeegaardRegionSystem.IsDomainBetween.refinedGeneratorGrading_eq_mk_mul`).

The type `D` structure of the diagram obeys the parallel law over `A(-Z)`, proved in
`TauCeti.LowDimTopology.Bordered.Grading.TypeDCoefficient`.

## Main results

In the namespace `TauCeti.BorderedHeegaardRegionSystem`:

* `refinedDomainGrading_eq_lambda_zpow_mul`: the refined grading of a domain through a compatible
  chord sequence.
* `IsDomainBetween.refinedGeneratorGrading_eq_mk_mul_lambda_zpow_mul_prod_shift`: the grading law
  `gr(y) = gr(x) λ^(m - k) ∏ ψ(sᵢ₋₁) gr'(ρᵢ) ψ(sᵢ)⁻¹`, for any intermediate sets of arcs.
* `IsDomainBetween.refinedGeneratorGrading_eq_mk_mul_lambda_zpow_mul_prod`: the grading law
  `gr(y) = gr(x) λ^(m - k) c₁ ⋯ cₘ` for nonzero inputs of degrees `cᵢ`.

## References

* R. Lipshitz, P. Ozsváth and D. Thurston, *Bordered Heegaard Floer homology*, Mem. Amer. Math.
  Soc. **254** (2018), no. 1216, [arXiv:0810.0687](https://arxiv.org/abs/0810.0687), Definition 7.3
  (the operations of `CFA`), Lemma 10.4 and §10.3–10.5 (the grading of `CFA` and its refinement).
-/

public section

noncomputable section

namespace TauCeti

open StrandsAlgebra StrandGradingGroup

namespace BorderedHeegaardRegionSystem

universe u v w r

variable {g n : ℕ} {Arc : Type u} {AlphaCircle : Type v} {Point : Type w} {Region : Type r}
  (H : BorderedHeegaardRegionSystem g n Arc AlphaCircle Point Region) [DecidableEq Arc]
  [Fintype Point] [DecidableEq Region] [Fintype Region]

variable {s₀ : Finset Arc} (ψ : MatchedGradingRefinement H.matching s₀) (χ : Region → ℤ)

/-! ### The refined grading of a domain through a chord sequence -/

variable {H} in
/-- **The refined grading of a domain through a chord sequence** (Lipshitz, Ozsváth and Thurston,
Lemma 10.4, refined as in §10.5). If the border class of `B` is the sum of the classes of the
chord sets of `ρ = (ρ₁, …, ρₘ)` and `ind(B, ρ) = k`, then the refined grading of `B` is
`λ^(m - k) ψ(o(x)) gr'(ρ₁) ⋯ gr'(ρₘ) ψ(o(y))⁻¹`. -/
theorem refinedDomainGrading_eq_lambda_zpow_mul (x y : H.Generator) {B : Region → ℤ}
    {ρ : List (StrandDiagram (Fin n))}
    (hρ : H.borderClass B = (ρ.map StrandDiagram.boundary).sum) {k : ℤ}
    (hk : H.embeddedIndex χ x y B ρ = k) :
    H.refinedDomainGrading ψ χ x y B =
      lambda ^ ((ρ.length : ℤ) - k) *
        (ψ.shift (H.occupied x) * (ρ.map StrandDiagram.grading).prod *
          (ψ.shift (H.occupied y))⁻¹) := by
  -- The central factor `λ^(m - k)` moves past the refinement datum at `o(x)`.
  rw [refinedDomainGrading_def, domainGrading_eq_lambda_zpow_mul_prod χ x y hρ hk,
    ← mul_assoc (ψ.shift _),
    ← ((commute_lambda (ψ.shift (H.occupied x))).zpow_left ((ρ.length : ℤ) - k)).eq]
  simp only [mul_assoc]

/-! ### The grading law of the operations -/

variable {H ψ χ} {x₀ x y : H.Generator} {B : Region → ℤ} {m : ℕ}
  {ρ : Fin m → StrandDiagram (Fin n)} {k : ℤ} {s : Fin (m + 1) → Finset Arc}

/-- **The grading law of the type `A` operations, through the idempotents.** Let `B` be a domain
from `x` to `y` with basepoint multiplicity zero and `ρ = (ρ₁, …, ρₘ)` a sequence of chord sets
compatible with `B` with embedded index `k`, and let `o(x) = s₀, s₁, …, sₘ = o(y)` be sets of arcs.
The input `I(sᵢ₋₁) a(ρᵢ) I(sᵢ)` has refined grading `ψ(sᵢ₋₁) gr'(ρᵢ) ψ(sᵢ)⁻¹`
(`TauCeti.MatchedGradingRefinement.matchedIdem_mul_mul_matchedIdem_mem_gradedPart`), and if the
refined grading of `x` is the coset of `a`, that of `y` is the coset of `a λ^(m - k)` times the
product of these gradings: the intermediate refinement data cancel. -/
theorem IsDomainBetween.refinedGeneratorGrading_eq_mk_mul_lambda_zpow_mul_prod_shift
    (hB : H.IsDomainBetween x y B) (h₀ : B (H.borderRegion 0) = 0)
    (hρ : H.borderClass B = ((List.ofFn ρ).map StrandDiagram.boundary).sum)
    (hk : H.embeddedIndex χ x y B (List.ofFn ρ) = k) (hs₀ : s 0 = H.occupied x)
    (hsm : s (Fin.last m) = H.occupied y) {hx : H.epsilon x₀ x = 0}
    {a : StrandGradingGroup (Fin n)} (ha : H.refinedGeneratorGrading ψ χ x₀ x hx = Quotient.mk _ a)
    (hy : H.epsilon x₀ y = 0) :
    H.refinedGeneratorGrading ψ χ x₀ y hy =
      Quotient.mk _ (a * lambda ^ ((m : ℤ) - k) *
        (List.ofFn fun i ↦
          ψ.shift (s i.castSucc) * (ρ i).grading * (ψ.shift (s i.succ))⁻¹).prod) := by
  rw [hB.refinedGeneratorGrading_eq_mk_mul h₀ ha hy,
    refinedDomainGrading_eq_lambda_zpow_mul ψ χ x y hρ hk,
    List.prod_ofFn_mul_mul_inv (fun j ↦ ψ.shift (s j)) fun i ↦ (ρ i).grading, hs₀, hsm,
    List.length_ofFn, List.map_ofFn, Function.comp_def, ← mul_assoc a]

/-- **The grading law of the type `A` operations** (Lipshitz, Ozsváth and Thurston, §10.3–10.5).
Let `B` be a domain from `x` to `y` with basepoint multiplicity zero and `ρ = (ρ₁, …, ρₘ)` a
sequence of chord sets compatible with `B` with embedded index `k`, and let
`o(x) = s₀, s₁, …, sₘ = o(y)` be sets of arcs such that each input `aᵢ = I(sᵢ₋₁) a(ρᵢ) I(sᵢ)` is
nonzero and homogeneous of degree `cᵢ` for the refined grading of `ψ`. If the refined grading of
`x` is the coset of `a`, then that of `y` is the coset of `a λ^(m - k) c₁ ⋯ cₘ`. For `k = 1` this
is the degree `λ^(m - 1)` that a graded `A∞` module asks of `m_{m+1}`
(`TauCeti.UngradedAInfinityRightModule.IsGraded`): the generator `y` of `m_{m+1}(x, a₁, …, aₘ)`
in the type `A` module of the diagram has the degree of `x` multiplied by `λ^(m - 1) c₁ ⋯ cₘ`. -/
theorem IsDomainBetween.refinedGeneratorGrading_eq_mk_mul_lambda_zpow_mul_prod
    [Fintype Arc] {R : Type*} [CommSemiring R] (hB : H.IsDomainBetween x y B)
    (h₀ : B (H.borderRegion 0) = 0)
    (hρ : H.borderClass B = ((List.ofFn ρ).map StrandDiagram.boundary).sum)
    (hk : H.embeddedIndex χ x y B (List.ofFn ρ) = k) (hs₀ : s 0 = H.occupied x)
    (hsm : s (Fin.last m) = H.occupied y) {c : Fin m → StrandGradingGroup (Fin n)}
    (hne : ∀ i, matchedIdem R H.matching (s i.castSucc) * chordElement R H.matching (ρ i) *
      matchedIdem R H.matching (s i.succ) ≠ 0)
    (hc : ∀ i, matchedIdem R H.matching (s i.castSucc) * chordElement R H.matching (ρ i) *
      matchedIdem R H.matching (s i.succ) ∈ ψ.gradedPart R (c i))
    {hx : H.epsilon x₀ x = 0} {a : StrandGradingGroup (Fin n)}
    (ha : H.refinedGeneratorGrading ψ χ x₀ x hx = Quotient.mk _ a) (hy : H.epsilon x₀ y = 0) :
    H.refinedGeneratorGrading ψ χ x₀ y hy =
      Quotient.mk _ (a * lambda ^ ((m : ℤ) - k) * (List.ofFn c).prod) := by
  -- A nonzero homogeneous input has only one degree, `ψ(sᵢ₋₁) gr'(ρᵢ) ψ(sᵢ)⁻¹`.
  have hc' : c = fun i ↦ ψ.shift (s i.castSucc) * (ρ i).grading * (ψ.shift (s i.succ))⁻¹ := by
    funext i
    by_contra hne'
    refine hne i (Submodule.disjoint_def.1
      ((iSupIndep_gradedPartBy (R := R) ψ.grading).pairwiseDisjoint hne') _ ?_ ?_)
    · rw [← ψ.gradedPart_eq_gradedPartBy]
      exact hc i
    · rw [← ψ.gradedPart_eq_gradedPartBy]
      exact ψ.matchedIdem_mul_mul_matchedIdem_mem_gradedPart (chordElement_mem_gradedPart _) _ _
  rw [hc']
  exact hB.refinedGeneratorGrading_eq_mk_mul_lambda_zpow_mul_prod_shift h₀ hρ hk hs₀ hsm ha hy

end BorderedHeegaardRegionSystem

end TauCeti
