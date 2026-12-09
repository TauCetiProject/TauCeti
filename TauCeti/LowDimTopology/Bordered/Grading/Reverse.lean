/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Bordered.Grading.EmbeddedIndex
public import TauCeti.LowDimTopology.Bordered.Grading.Refined
public import TauCeti.LowDimTopology.Bordered.StrandsAlgebra.Opposite.RefinedGrading
import TauCeti.Algebra.Group.Subgroup.Pointwise

/-!
# The type `D` gradings of domains and generators of a bordered Heegaard diagram

A bordered Heegaard diagram `H` with boundary the pointed matched circle `Z` has a type `A` module
over `A(Z)` and a type `D` structure over `A(-Z)`. The gradings of the type `A` module come from
the grading `g'(B)` of domains (`TauCeti.BorderedHeegaardRegionSystem.domainGrading`) and its
refinement `g(B) = ψ(o(x)) g'(B) ψ(o(y))⁻¹`
(`TauCeti.BorderedHeegaardRegionSystem.refinedDomainGrading`). Lipshitz, Ozsváth and Thurston
grade the type `D` structure by the same domains read in the grading group of `-Z`, through the
anti-isomorphism `R` induced by the identity map `r : Z → -Z`, which keeps the Maslov component and
the boundary of a class as a `0`-chain (`TauCeti.StrandGradingGroup.revChain`). This file develops
that grading.

* **Domains.** The type `D` grading of a domain `B` from `x` to `y` is `R(g'(B))`
  (`TauCeti.BorderedHeegaardRegionSystem.typeDDomainGrading`). Since `R` reverses products, it is
  anti-multiplicative under juxtaposition. It is related to the embedded index by
  Lipshitz, Ozsváth and Thurston's Lemma 10.20: for a compatible chord sequence
  `ρ = (ρ₁, …, ρₖ)`, the gradings of the reversed chords `-ρᵢ` in `A(-Z)` multiply with `R(g'(B))`
  to `gr'(-ρ₁) ⋯ gr'(-ρₖ) R(g'(B)) = (∑ᵢ (2 ι(ρᵢ) + 1) - ind(B, ρ), 0)`, that is to
  `λ^(-ind(B, ρ))` when each `ρᵢ` is a single chord. This identity in the grading group is the
  index input for the grading law `gr(a) gr(y) = λ⁻¹ gr(x)` of the structure map `δ¹` of the type
  `D` structure (`TauCeti.LowDimTopology.Bordered.Grading.TypeDCoefficient`). The boundary of
  `gr'(-ρᵢ)` cancels that of `R(gr'(ρᵢ))`: this is why `R` keeps the boundary, unlike the
  rotation of diagrams `TauCeti.StrandGradingGroup.rev`.
* **Refined gradings.** With grading refinement data `ψ` for `Z`, the type `D` structure is graded
  by the reverse refinement data `ψ_{-Z}(s) = R(ψ(sᶜ))⁻¹` for `-Z`, with base set `s₀ᶜ`
  (`TauCeti.MatchedGradingRefinement.shift_compl_rev`, the data `ψ.rev.compl`), which sit at the
  complementary occupancies `I_D(x) = I(o(x)ᶜ)` of the generators. The refined type `D` grading of
  a domain is `R(g(B))`
  (`TauCeti.BorderedHeegaardRegionSystem.refinedTypeDDomainGrading`), and Lipshitz, Ozsváth and
  Thurston's equation (10.36) identifies it with
  `ψ_{-Z}(o(y)ᶜ) R(g'(B)) ψ_{-Z}(o(x)ᶜ)⁻¹`. It lies in the group
  `G(-Z) = G' ⊓ matchedSubgroup (M ∘ Fin.rev)` of the reversed matched circle.
* **Generators.** The refined type `D` gradings of the periodic domains at `x` form the subgroup
  `R(P(x))` of `G(-Z)`
  (`TauCeti.BorderedHeegaardRegionSystem.refinedTypeDPeriodicGradings`), and the refined type `D`
  grading of a generator `x` in the `ε`-class of a base generator `x₀` is the left coset
  `R(g(B)) R(P(x₀))` for any domain `B` from `x₀` to `x` with basepoint multiplicity zero
  (`TauCeti.BorderedHeegaardRegionSystem.refinedTypeDGeneratorGrading`). The cosets are taken in
  the ambient grading group; when `#o(x₀) = #s₀` their representatives `R(g(B))` lie in `G(-Z)`,
  so they give elements of the left `G(-Z)`-set `G(-Z)/R(P(x₀))`, as the gradings of type `D`
  structures do. A domain `B` from `x` to `y` acts on it by `gr(y) = R(g(B)) · gr(x)`.
* **Changing the refinement data.** For `ξ(s) = ψ'(s) ψ(s)⁻¹`, the refined type `D` gradings
  change by `R(g_ψ'(B)) = R(ξ(o(y)))⁻¹ R(g_ψ(B)) R(ξ(o(x)))` and the subgroups `R(P(x))` and the
  gradings of generators change accordingly.

## Main definitions

* `TauCeti.BorderedHeegaardRegionSystem.typeDDomainGrading`: the type `D` grading `R(g'(B))`.
* `TauCeti.BorderedHeegaardRegionSystem.refinedTypeDDomainGrading`: the refined type `D` grading
  `R(g(B))`.
* `TauCeti.BorderedHeegaardRegionSystem.refinedTypeDPeriodicGradings`: the subgroup `R(P(x))`.
* `TauCeti.BorderedHeegaardRegionSystem.refinedTypeDGeneratorGrading`: the refined type `D`
  grading `R(g(B)) R(P(x₀))` of a generator.

## Main results

In the namespace `TauCeti.BorderedHeegaardRegionSystem`:

* `IsDomainBetween.typeDDomainGrading_add`, `IsDomainBetween.refinedTypeDDomainGrading_add`: the
  type `D` gradings reverse juxtaposition, `R(g(D + E)) = R(g(E)) R(g(D))`.
* `prod_grading_rev_mul_typeDDomainGrading`,
  `prod_grading_rev_mul_typeDDomainGrading_eq_lambda_zpow`: Lemma 10.20 of Lipshitz, Ozsváth and
  Thurston, relating the type `D` grading of a domain to the reversed chords and the embedded index.
* `refinedTypeDDomainGrading_eq`: equation (10.36), the refined type `D` grading through the
  reverse refinement data at the complementary occupancies.
* `shift_mul_prod_grading_rev_mul_inv_mul_refinedTypeDDomainGrading_eq_lambda_zpow`: Lemma 10.20
  for the refined gradings.
* `IsDomainBetween.refinedTypeDDomainGrading_mem_gPrime_inf_matchedSubgroup`: the refined type `D`
  grading lies in `G(-Z)`.
* `refinedTypeDPeriodicGradings_le_gPrime_inf_matchedSubgroup`,
  `IsDomainBetween.refinedTypeDPeriodicGradings_eq`: `R(P(x))` is a subgroup of `G(-Z)`, conjugated
  by `R(g(D))` along a domain `D`.
* `IsDomainBetween.refinedTypeDGeneratorGrading_eq`,
  `IsDomainBetween.refinedTypeDGeneratorGrading_eq_smul`: the grading of a generator does not depend
  on the domain computing it, and `gr(y) = R(g(B)) · gr(x)`.
* `refinedTypeDDomainGrading_eq_inv_mul_refinedTypeDDomainGrading_mul`,
  `refinedTypeDPeriodicGradings_eq_smul_refinedTypeDPeriodicGradings`,
  `refinedTypeDGeneratorGrading_eq_mk_of_refinedTypeDGeneratorGrading_eq_mk`: changing the grading
  refinement data.

## References

* R. Lipshitz, P. Ozsváth and D. Thurston, *Bordered Heegaard Floer homology*, Mem. Amer. Math.
  Soc. **254** (2018), no. 1216, [arXiv:0810.0687](https://arxiv.org/abs/0810.0687), §10.4 (the
  anti-homomorphism `R` (10.19), Lemma 10.20 and the grading of `CFD`) and §10.5 (the reverse of
  grading refinement data, equation (10.36) and Definition 10.37 of the refined grading of `CFD`).
-/

public section

open Finset MulOpposite

open scoped Pointwise

namespace TauCeti

open StrandGradingGroup

namespace BorderedHeegaardRegionSystem

universe u v w r

variable {g n : ℕ} {Arc : Type u} {AlphaCircle : Type v} {Point : Type w} {Region : Type r}
  (H : BorderedHeegaardRegionSystem g n Arc AlphaCircle Point Region)
  [Fintype Point] [DecidableEq Region] [Fintype Region]

/-! ### The type `D` grading of domains -/

section TypeD

variable (χ : Region → ℤ)

/-- The **type `D` grading** `R(g'(D))` of a domain `D` from the generator `x` to the generator
`y`: the grading `g'(D)` of the domain read in the grading group of the reversed matched circle
through the reversal `R` keeping classes as chains, for the Euler characteristics `χ` of the
regions. -/
def typeDDomainGrading (x y : H.Generator) (D : Region → ℤ) : StrandGradingGroup (Fin n) :=
  (revChain n (H.domainGrading χ x y D)).unop

theorem typeDDomainGrading_def (x y : H.Generator) (D : Region → ℤ) :
    H.typeDDomainGrading χ x y D = (revChain n (H.domainGrading χ x y D)).unop :=
  (rfl)

@[simp]
theorem typeDDomainGrading_maslov (x y : H.Generator) (D : Region → ℤ) :
    (H.typeDDomainGrading χ x y D).maslov =
      -(H.eulerMeasure χ D + H.generatorPointMeasure x D + H.generatorPointMeasure y D) := by
  simp [typeDDomainGrading_def]

@[simp]
theorem typeDDomainGrading_boundary (x y : H.Generator) (D : Region → ℤ) (i : Fin n) :
    (H.typeDDomainGrading χ x y D).boundary i = H.borderClass D i.rev := by
  simp [typeDDomainGrading_def]

/-- The zero domain has type `D` grading `1`. -/
@[simp]
theorem typeDDomainGrading_zero (x : H.Generator) : H.typeDDomainGrading χ x x 0 = 1 := by
  simp [typeDDomainGrading_def]

/-- Reversing a domain inverts its type `D` grading. -/
theorem typeDDomainGrading_neg (x y : H.Generator) (D : Region → ℤ) :
    H.typeDDomainGrading χ y x (-D) = (H.typeDDomainGrading χ x y D)⁻¹ := by
  rw [typeDDomainGrading_def, typeDDomainGrading_def, domainGrading_neg, map_inv, unop_inv]

/-- **The type `D` grading through a chord sequence** (Lipshitz, Ozsváth and Thurston,
Lemma 10.20). If the border class of `B` is the sum of the classes of the chord sets
`ρ = (ρ₁, …, ρₖ)`, the gradings of the reversed chord sets `-ρᵢ` in the strands algebra of the
reversed matched circle (the diagrams rotated by half a turn and relabelled along `Fin.rev`)
multiply with the type `D` grading of `B` to an element of class zero:
`gr'(-ρ₁) ⋯ gr'(-ρₖ) R(g'(B)) = (∑ᵢ (2 ι(ρᵢ) + 1) - ind(B, ρ), 0)`, where `ι(ρᵢ)` is the Maslov
component of the grading of `ρᵢ`. -/
theorem prod_grading_rev_mul_typeDDomainGrading (x y : H.Generator) {B : Region → ℤ}
    {ρ : List (StrandDiagram (Fin n))}
    (hρ : H.borderClass B = (ρ.map StrandDiagram.boundary).sum) :
    (ρ.map fun φ ↦ (φ.reverse.map Fin.revOrderIso).grading).prod * H.typeDDomainGrading χ x y B =
      StrandGradingGroup.mk
        ((ρ.map fun φ ↦ 2 * φ.grading.maslov + 1).sum - H.embeddedIndex χ x y B ρ) 0 := by
  -- The reversed chords are graded by `rev`, and `R = negBoundary ∘ rev` sends the product of
  -- the `gr'(ρᵢ)` to the negated reversed product, so the product telescopes.
  have hgr (φ : StrandDiagram (Fin n)) :
      (φ.reverse.map Fin.revOrderIso).grading = (rev n φ.grading).unop := by
    rw [StrandDiagram.grading_map, StrandDiagram.grading_reverse, unop_rev_apply]
  -- The class of `R(gr'(ρᵢ))` sums to zero, so the term `(∑ ∂βᵢ)² / 2` of each `gᵢ N(gᵢ)` vanishes.
  have hsum (φ : StrandDiagram (Fin n)) : ∑ i : Fin n, (φ.boundary i.rev : ℚ) = 0 := by
    have h := (mem_gPrime.1 (unop_rev_mem_gPrime_iff.2 φ.grading_mem_gPrime)).2
    simp only [rev_boundary, StrandDiagram.grading_boundary, sum_neg_distrib, neg_eq_zero] at h
    exact_mod_cast h
  have hrev : (revChain n (ρ.map StrandDiagram.grading).prod).unop =
      negBoundary ((ρ.map fun φ ↦ (rev n φ.grading).unop).reverse.prod) := by
    rw [unop_revChain_apply, unop_map_list_prod, List.map_map]
    simp only [Function.comp_def]
  rw [typeDDomainGrading_def, domainGrading_eq_mk_mul_prod χ x y hρ, map_mul, unop_mul, hrev,
    ← mul_assoc, List.map_congr_left fun φ _ ↦ hgr φ, list_prod_mul_negBoundary_reverse_prod]
  ext
  · simp [hsum, List.sum_map_add, Function.comp_def]
    ring
  · simp

/-- **The type `D` grading through single chords** (Lipshitz, Ozsváth and Thurston,
Lemma 10.20). If moreover each `ρᵢ` has grading of Maslov component `-1/2`, as a single Reeb chord
does, and `ind(B, ρ) = k`, then `gr'(-ρ₁) ⋯ gr'(-ρₖ) R(g'(B)) = λ^(-k)`. For `k = 1` this is the
index input for the grading law `gr(a) gr(y) = λ⁻¹ gr(x)` of the structure map `δ¹` of the type `D`
structure
(`TauCeti.BorderedHeegaardRegionSystem.mem_homogeneousMatrices_of_forall_mem_typeDCoefficients`).
-/
theorem prod_grading_rev_mul_typeDDomainGrading_eq_lambda_zpow (x y : H.Generator)
    {B : Region → ℤ} {ρ : List (StrandDiagram (Fin n))}
    (hρ : H.borderClass B = (ρ.map StrandDiagram.boundary).sum)
    (hρ₁ : ∀ φ ∈ ρ, φ.grading.maslov = -1 / 2) {k : ℤ} (hk : H.embeddedIndex χ x y B ρ = k) :
    (ρ.map fun φ ↦ (φ.reverse.map Fin.revOrderIso).grading).prod * H.typeDDomainGrading χ x y B =
      lambda ^ (-k) := by
  have h : (ρ.map fun φ ↦ 2 * φ.grading.maslov + 1).sum = 0 :=
    List.sum_eq_zero fun a ha ↦ by
      obtain ⟨φ, hφ, rfl⟩ := List.mem_map.1 ha
      rw [hρ₁ φ hφ]
      norm_num
  rw [H.prod_grading_rev_mul_typeDDomainGrading χ x y hρ, h, hk, lambda_zpow, Int.cast_neg,
    zero_sub]

variable {H} {x y w : H.Generator} {D E : Region → ℤ}

/-- **The type `D` grading of domains reverses juxtaposition.** If `D` connects `x` to `y` and `E`
connects `y` to `w`, then `R(g'(D + E)) = R(g'(E)) R(g'(D))`, since `R` reverses products. -/
theorem IsDomainBetween.typeDDomainGrading_add (hD : H.IsDomainBetween x y D)
    (hE : H.IsDomainBetween y w E) :
    H.typeDDomainGrading χ x w (D + E) =
      H.typeDDomainGrading χ y w E * H.typeDDomainGrading χ x y D := by
  rw [typeDDomainGrading_def, hD.domainGrading_add χ hE, map_mul, unop_mul, typeDDomainGrading_def,
    typeDDomainGrading_def]

/-- The type `D` grading of a domain lies in `G'(n)`. -/
theorem IsDomainBetween.typeDDomainGrading_mem_gPrime (hD : H.IsDomainBetween x y D) :
    H.typeDDomainGrading χ x y D ∈ gPrime :=
  unop_revChain_mem_gPrime_iff.2 (hD.domainGrading_mem_gPrime χ)

/-- The boundary of the type `D` grading of a domain `D` from `x` to `y` adds up over each matched
pair of the reversed matched circle to `o(y) - o(x)`, which is `o(x)ᶜ - o(y)ᶜ`: the difference of
the type `D` idempotents at the two ends. -/
theorem IsDomainBetween.pushBoundary_boundary_typeDDomainGrading [DecidableEq Arc]
    (hD : H.IsDomainBetween x y D) :
    pushBoundary (H.matching ∘ Fin.rev) (H.typeDDomainGrading χ x y D).boundary =
      fun a ↦ (if a ∈ H.occupied y then 1 else 0) - if a ∈ H.occupied x then 1 else 0 := by
  rw [typeDDomainGrading_def, pushBoundary_boundary_revChain, domainGrading_boundary,
    hD.pushBoundary_borderClass]

end TypeD

/-! ### The refined type `D` grading of domains -/

section Refined

variable [DecidableEq Arc] {s₀ : Finset Arc} (ψ ψ' : MatchedGradingRefinement H.matching s₀)
  (χ : Region → ℤ)

/-- The **refined type `D` grading** `R(g(D))` of a domain `D` from the generator `x` to the
generator `y`, for grading refinement data `ψ` of the matching of the diagram: the refined
grading `g(D) = ψ(o(x)) g'(D) ψ(o(y))⁻¹` read in the grading group of the reversed matched circle.
It is `ψ_{-Z}(o(y)ᶜ) R(g'(D)) ψ_{-Z}(o(x)ᶜ)⁻¹` for the reverse refinement data
(`TauCeti.BorderedHeegaardRegionSystem.refinedTypeDDomainGrading_eq`). -/
def refinedTypeDDomainGrading (x y : H.Generator) (D : Region → ℤ) : StrandGradingGroup (Fin n) :=
  (revChain n (H.refinedDomainGrading ψ χ x y D)).unop

theorem refinedTypeDDomainGrading_def (x y : H.Generator) (D : Region → ℤ) :
    H.refinedTypeDDomainGrading ψ χ x y D = (revChain n (H.refinedDomainGrading ψ χ x y D)).unop :=
  (rfl)

/-- **The refined type `D` grading through the reverse refinement data** (Lipshitz, Ozsváth and
Thurston, (10.36)): `R(g(D)) = ψ_{-Z}(o(y)ᶜ) R(g'(D)) ψ_{-Z}(o(x)ᶜ)⁻¹`, where
`ψ_{-Z}(s) = R(ψ(sᶜ))⁻¹` are the refinement data `ψ.rev.compl` for the reversed matched circle and
`o(x)ᶜ` is the set of arcs of the type `D` idempotent of `x`. -/
theorem refinedTypeDDomainGrading_eq [Fintype Arc] (x y : H.Generator) (D : Region → ℤ) :
    H.refinedTypeDDomainGrading ψ χ x y D =
      ψ.rev.compl.shift (H.occupied y)ᶜ * H.typeDDomainGrading χ x y D *
        (ψ.rev.compl.shift (H.occupied x)ᶜ)⁻¹ := by
  simp only [refinedTypeDDomainGrading_def, refinedDomainGrading_def, typeDDomainGrading_def,
    MatchedGradingRefinement.shift_compl_rev, compl_compl, map_mul, map_inv, unop_mul, unop_inv,
    inv_inv, mul_assoc]

/-- **The refined type `D` grading through single chords** (Lipshitz, Ozsváth and Thurston,
Lemma 10.20, refined as in §10.5). Under the hypotheses of
`prod_grading_rev_mul_typeDDomainGrading_eq_lambda_zpow`, the refined grading
`ψ_{-Z}(o(x)ᶜ) gr'(-ρ₁) ⋯ gr'(-ρₖ) ψ_{-Z}(o(y)ᶜ)⁻¹` of the algebra elements
`I_D(x) a(-ρ₁) ⋯ a(-ρₖ) I_D(y)` multiplies with the refined type `D` grading `R(g(B))` to
`λ^(-k)`. -/
theorem shift_mul_prod_grading_rev_mul_inv_mul_refinedTypeDDomainGrading_eq_lambda_zpow
    [Fintype Arc] (x y : H.Generator) {B : Region → ℤ} {ρ : List (StrandDiagram (Fin n))}
    (hρ : H.borderClass B = (ρ.map StrandDiagram.boundary).sum)
    (hρ₁ : ∀ φ ∈ ρ, φ.grading.maslov = -1 / 2) {k : ℤ} (hk : H.embeddedIndex χ x y B ρ = k) :
    ψ.rev.compl.shift (H.occupied x)ᶜ *
          (ρ.map fun φ ↦ (φ.reverse.map Fin.revOrderIso).grading).prod *
        (ψ.rev.compl.shift (H.occupied y)ᶜ)⁻¹ * H.refinedTypeDDomainGrading ψ χ x y B =
      lambda ^ (-k) := by
  -- The refinement data at `o(y)ᶜ` cancel, and those at `o(x)ᶜ` conjugate the central `λ^(-k)`.
  rw [refinedTypeDDomainGrading_eq]
  simp only [mul_assoc, inv_mul_cancel_left]
  rw [← mul_assoc _ (H.typeDDomainGrading χ x y B),
    H.prod_grading_rev_mul_typeDDomainGrading_eq_lambda_zpow χ x y hρ hρ₁ hk,
    ((commute_lambda _).zpow_left (-k)).eq, mul_inv_cancel_left]

/-- The zero domain has refined type `D` grading `1`. -/
@[simp]
theorem refinedTypeDDomainGrading_zero (x : H.Generator) :
    H.refinedTypeDDomainGrading ψ χ x x 0 = 1 := by
  simp [refinedTypeDDomainGrading_def]

/-- Reversing a domain inverts its refined type `D` grading. -/
theorem refinedTypeDDomainGrading_neg (x y : H.Generator) (D : Region → ℤ) :
    H.refinedTypeDDomainGrading ψ χ y x (-D) = (H.refinedTypeDDomainGrading ψ χ x y D)⁻¹ := by
  rw [refinedTypeDDomainGrading_def, refinedTypeDDomainGrading_def, refinedDomainGrading_neg,
    map_inv, unop_inv]

/-- **Changing the grading refinement data.** With `ξ(s) = ψ'(s) ψ(s)⁻¹`, the refined type `D`
gradings of a domain `D` from `x` to `y` satisfy
`R(g_ψ'(D)) = R(ξ(o(y)))⁻¹ R(g_ψ(D)) R(ξ(o(x)))`. -/
theorem refinedTypeDDomainGrading_eq_inv_mul_refinedTypeDDomainGrading_mul (x y : H.Generator)
    (D : Region → ℤ) :
    H.refinedTypeDDomainGrading ψ' χ x y D =
      (revChain n (ψ'.shift (H.occupied y) * (ψ.shift (H.occupied y))⁻¹)).unop⁻¹ *
        H.refinedTypeDDomainGrading ψ χ x y D *
          (revChain n (ψ'.shift (H.occupied x) * (ψ.shift (H.occupied x))⁻¹)).unop := by
  rw [refinedTypeDDomainGrading_def, refinedTypeDDomainGrading_def,
    H.refinedDomainGrading_eq_mul_refinedDomainGrading_mul_inv ψ ψ' χ]
  simp only [map_mul, map_inv, unop_mul, unop_inv, mul_assoc]

variable {H ψ χ} {x y w : H.Generator} {D E : Region → ℤ}

/-- **The refined type `D` grading reverses juxtaposition.** If `D` connects `x` to `y` and `E`
connects `y` to `w`, then `R(g(D + E)) = R(g(E)) R(g(D))`. -/
theorem IsDomainBetween.refinedTypeDDomainGrading_add (hD : H.IsDomainBetween x y D)
    (hE : H.IsDomainBetween y w E) :
    H.refinedTypeDDomainGrading ψ χ x w (D + E) =
      H.refinedTypeDDomainGrading ψ χ y w E * H.refinedTypeDDomainGrading ψ χ x y D := by
  rw [refinedTypeDDomainGrading_def, hD.refinedDomainGrading_add hE, map_mul, unop_mul,
    refinedTypeDDomainGrading_def, refinedTypeDDomainGrading_def]

/-- **The refined type `D` grading of a domain lies in `G(-Z)`.** If the occupancies have the size
of the base set `s₀`, the refined type `D` grading of a domain lies in
`G' ⊓ matchedSubgroup (M ∘ Fin.rev)`, the group `G(-Z)` of the reversed matched circle. -/
theorem IsDomainBetween.refinedTypeDDomainGrading_mem_gPrime_inf_matchedSubgroup
    [Finite AlphaCircle] (hD : H.IsDomainBetween x y D) (hx : #(H.occupied x) = #s₀) :
    H.refinedTypeDDomainGrading ψ χ x y D ∈
      gPrime ⊓ matchedSubgroup (H.matching ∘ Fin.rev) := by
  rw [refinedTypeDDomainGrading_def, unop_revChain_mem_gPrime_inf_matchedSubgroup_iff]
  exact hD.refinedDomainGrading_mem_gPrime_inf_matchedSubgroup hx

/-! ### The refined type `D` gradings of periodic domains -/

variable (H ψ χ) in
/-- The subgroup `R(P_ψ(x))` of the refined type `D` gradings of the periodic domains at the
generator `x` (`mem_refinedTypeDPeriodicGradings_iff`): the image of the subgroup `P_ψ(x)` of
refined gradings under the anti-isomorphism `R`. -/
def refinedTypeDPeriodicGradings (x : H.Generator) : Subgroup (StrandGradingGroup (Fin n)) :=
  ((H.refinedPeriodicGradings ψ χ x).map (revChain n).toMonoidHom).unop

/-- An element lies in `R(P_ψ(x))` exactly when its preimage under `R` lies in `P_ψ(x)`. -/
theorem mem_refinedTypeDPeriodicGradings_iff_revChain_symm_mem
    {a : StrandGradingGroup (Fin n)} :
    a ∈ H.refinedTypeDPeriodicGradings ψ χ x ↔
      (revChain n).symm (op a) ∈ H.refinedPeriodicGradings ψ χ x := by
  rw [refinedTypeDPeriodicGradings, Subgroup.mem_unop, Subgroup.mem_map_equiv]

theorem mem_refinedTypeDPeriodicGradings_iff {a : StrandGradingGroup (Fin n)} :
    a ∈ H.refinedTypeDPeriodicGradings ψ χ x ↔
      ∃ P ∈ H.periodicDomains, H.refinedTypeDDomainGrading ψ χ x x P = a := by
  rw [mem_refinedTypeDPeriodicGradings_iff_revChain_symm_mem, mem_refinedPeriodicGradings_iff]
  refine exists_congr fun P ↦ and_congr_right fun _ ↦ ?_
  rw [refinedTypeDDomainGrading_def, MulEquiv.eq_symm_apply]
  exact ⟨fun h ↦ by rw [h, unop_op], fun h ↦ by rw [← h, op_unop]⟩

/-- **The refined type `D` periodic gradings lie in `G(-Z)`.** -/
theorem refinedTypeDPeriodicGradings_le_gPrime_inf_matchedSubgroup (x : H.Generator) :
    H.refinedTypeDPeriodicGradings ψ χ x ≤ gPrime ⊓ matchedSubgroup (H.matching ∘ Fin.rev) := by
  intro a ha
  rw [← unop_op a, ← MulEquiv.apply_symm_apply (revChain n) (op a),
    unop_revChain_mem_gPrime_inf_matchedSubgroup_iff]
  exact refinedPeriodicGradings_le_gPrime_inf_matchedSubgroup x
    (mem_refinedTypeDPeriodicGradings_iff_revChain_symm_mem.1 ha)

/-- **Changing the generator conjugates the refined type `D` periodic gradings.** For a domain `D`
from `x` to `y`, `R(P_ψ(y)) = R(g(D)) R(P_ψ(x)) R(g(D))⁻¹`. -/
theorem IsDomainBetween.refinedTypeDPeriodicGradings_eq (hD : H.IsDomainBetween x y D) :
    H.refinedTypeDPeriodicGradings ψ χ y =
      MulAut.conj (H.refinedTypeDDomainGrading ψ χ x y D) •
        H.refinedTypeDPeriodicGradings ψ χ x := by
  rw [refinedTypeDPeriodicGradings, hD.refinedPeriodicGradings_eq, unop_map_revChain_conj_smul,
    map_inv (revChain n), unop_inv, inv_inv, refinedTypeDDomainGrading_def,
    refinedTypeDPeriodicGradings]

variable (ψ) in
/-- **Changing the grading refinement data conjugates the refined type `D` periodic gradings**:
`R(P_ψ'(x)) = R(ξ(o(x)))⁻¹ R(P_ψ(x)) R(ξ(o(x)))` with `ξ(s) = ψ'(s) ψ(s)⁻¹`. -/
theorem refinedTypeDPeriodicGradings_eq_smul_refinedTypeDPeriodicGradings (x : H.Generator) :
    H.refinedTypeDPeriodicGradings ψ' χ x =
      MulAut.conj (revChain n (ψ'.shift (H.occupied x) * (ψ.shift (H.occupied x))⁻¹)).unop⁻¹ •
        H.refinedTypeDPeriodicGradings ψ χ x := by
  rw [refinedTypeDPeriodicGradings, refinedPeriodicGradings_eq_smul_refinedPeriodicGradings ψ,
    unop_map_revChain_conj_smul, refinedTypeDPeriodicGradings]

/-- **The refined type `D` relative grading is well defined.** Two domains from `x` to `y` with
the same basepoint multiplicity have refined type `D` gradings in the same left coset of
`R(P_ψ(x))`. -/
theorem IsDomainBetween.mk_refinedTypeDDomainGrading_eq {D' : Region → ℤ}
    (hD : H.IsDomainBetween x y D) (hD' : H.IsDomainBetween x y D')
    (h₀ : D' (H.borderRegion 0) = D (H.borderRegion 0)) :
    (H.refinedTypeDDomainGrading ψ χ x y D :
        StrandGradingGroup (Fin n) ⧸ H.refinedTypeDPeriodicGradings ψ χ x) =
      H.refinedTypeDDomainGrading ψ χ x y D' := by
  have h := QuotientGroup.rightRel_apply.1
    (hD.rightRel_refinedDomainGrading (ψ := ψ) (χ := χ) hD' h₀)
  refine QuotientGroup.eq.2 (mem_refinedTypeDPeriodicGradings_iff_revChain_symm_mem.2 ?_)
  simpa only [refinedTypeDDomainGrading_def, op_mul, op_inv, op_unop, map_mul, map_inv,
    MulEquiv.symm_apply_apply] using h

/-! ### The refined type `D` gradings of generators -/

variable (H ψ χ) in
/-- The **refined type `D` grading of a generator** `x` in the `ε`-class of the base generator
`x₀` (Lipshitz, Ozsváth and Thurston, Definition 10.37): the left coset `R(g(B)) R(P_ψ(x₀))` of the
refined type `D` grading of a domain `B` from `x₀` to `x` with basepoint multiplicity zero, taken
in the ambient grading group modulo `R(P_ψ(x₀))`. When `#o(x₀) = #s₀` the representatives `R(g(B))`
lie in `G(-Z)` (`IsDomainBetween.refinedTypeDDomainGrading_mem_gPrime_inf_matchedSubgroup`), so
this gives an element of the left `G(-Z)`-set `G(-Z)/R(P_ψ(x₀))`. By
`IsDomainBetween.refinedTypeDGeneratorGrading_eq` every such domain gives the same coset. -/
noncomputable def refinedTypeDGeneratorGrading (x₀ x : H.Generator) (h : H.epsilon x₀ x = 0) :
    StrandGradingGroup (Fin n) ⧸ H.refinedTypeDPeriodicGradings ψ χ x₀ :=
  H.refinedTypeDDomainGrading ψ χ x₀ x ((epsilon_eq_zero_iff_exists_basepoint_eq 0).mp h).choose

/-- **The refined type `D` grading of a generator is the class of the refined type `D` grading of
any domain** from the base generator to it with basepoint multiplicity zero. -/
theorem IsDomainBetween.refinedTypeDGeneratorGrading_eq (hD : H.IsDomainBetween x y D)
    (h₀ : D (H.borderRegion 0) = 0) (h : H.epsilon x y = 0) :
    H.refinedTypeDGeneratorGrading ψ χ x y h = H.refinedTypeDDomainGrading ψ χ x y D := by
  have hB := ((epsilon_eq_zero_iff_exists_basepoint_eq 0).mp h).choose_spec
  exact hB.1.mk_refinedTypeDDomainGrading_eq hD (h₀.trans hB.2.symm)

/-- The base generator has the refined type `D` grading of the trivial coset. -/
@[simp]
theorem refinedTypeDGeneratorGrading_self (x : H.Generator) (h : H.epsilon x x = 0) :
    H.refinedTypeDGeneratorGrading ψ χ x x h = ((1 : StrandGradingGroup (Fin n)) : _ ⧸ _) := by
  rw [(isDomainBetween_zero x).refinedTypeDGeneratorGrading_eq rfl,
    refinedTypeDDomainGrading_zero]

/-- **A domain acts on the refined type `D` grading by its refined type `D` grading** (Lipshitz,
Ozsváth and Thurston, (10.24)). If `B` connects `x` to `y` with basepoint multiplicity zero, then
`gr(y) = R(g(B)) · gr(x)` for the refined type `D` gradings relative to any base generator `x₀`
in their `ε`-class. -/
theorem IsDomainBetween.refinedTypeDGeneratorGrading_eq_smul {x₀ : H.Generator}
    (hB : H.IsDomainBetween x y D) (h₀ : D (H.borderRegion 0) = 0) (hx : H.epsilon x₀ x = 0)
    (hy : H.epsilon x₀ y = 0) :
    H.refinedTypeDGeneratorGrading ψ χ x₀ y hy =
      H.refinedTypeDDomainGrading ψ χ x y D • H.refinedTypeDGeneratorGrading ψ χ x₀ x hx := by
  obtain ⟨E, hE, hE₀⟩ := (epsilon_eq_zero_iff_exists_basepoint_eq 0).mp hx
  rw [hE.refinedTypeDGeneratorGrading_eq hE₀, MulAction.Quotient.smul_mk,
    (hE.add hB).refinedTypeDGeneratorGrading_eq (by simp [hE₀, h₀]),
    hE.refinedTypeDDomainGrading_add hB, smul_eq_mul]

variable (ψ) in
/-- **Changing the grading refinement data on the refined type `D` gradings of generators.** If the
generator `x` has refined type `D` grading `a R(P_ψ(x₀))` for the data `ψ`, it has refined type `D`
grading `R(ξ(o(x)))⁻¹ a R(ξ(o(x₀))) R(P_ψ'(x₀))` for the data `ψ'`, where
`ξ(s) = ψ'(s) ψ(s)⁻¹`. -/
theorem refinedTypeDGeneratorGrading_eq_mk_of_refinedTypeDGeneratorGrading_eq_mk
    {x₀ : H.Generator} {h : H.epsilon x₀ x = 0} {a : StrandGradingGroup (Fin n)}
    (ha : H.refinedTypeDGeneratorGrading ψ χ x₀ x h =
      (a : StrandGradingGroup (Fin n) ⧸ H.refinedTypeDPeriodicGradings ψ χ x₀)) :
    H.refinedTypeDGeneratorGrading ψ' χ x₀ x h =
      ((revChain n (ψ'.shift (H.occupied x) * (ψ.shift (H.occupied x))⁻¹)).unop⁻¹ * a *
          (revChain n (ψ'.shift (H.occupied x₀) * (ψ.shift (H.occupied x₀))⁻¹)).unop :
        StrandGradingGroup (Fin n) ⧸ H.refinedTypeDPeriodicGradings ψ' χ x₀) := by
  obtain ⟨D, hD, hD₀⟩ := (epsilon_eq_zero_iff_exists_basepoint_eq 0).mp h
  rw [hD.refinedTypeDGeneratorGrading_eq hD₀] at ha
  rw [hD.refinedTypeDGeneratorGrading_eq hD₀, QuotientGroup.eq,
    refinedTypeDPeriodicGradings_eq_smul_refinedTypeDPeriodicGradings ψ, mem_conj_smul,
    H.refinedTypeDDomainGrading_eq_inv_mul_refinedTypeDDomainGrading_mul ψ ψ' χ]
  simpa [mul_assoc] using QuotientGroup.eq.1 ha

end Refined

end BorderedHeegaardRegionSystem

end TauCeti
