/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Matrix.Grading
public import TauCeti.LowDimTopology.Bordered.Grading.Reverse
public import TauCeti.LowDimTopology.Bordered.StrandsAlgebra.BoundaryMonotone

/-!
# The grading law of the type `D` structure of a bordered Heegaard diagram

A bordered Heegaard diagram `H` with boundary the pointed matched circle `Z` has a type `D`
structure `CFD(H)` over the algebra `A(-Z)` of the reversed matched circle, on the generators of
`H`. Its structure map is `δ¹ x = ∑ y, coeff x y ⊗ y`, where `coeff x y` counts holomorphic curves
from `x` to `y` in the classes `(B, ρ)` of embedded index one: `B` is a domain from `x` to `y` with
multiplicity zero at the basepoint region, `ρ = (ρ₁, …, ρₖ)` is a sequence of Reeb chords whose
classes add up to the part of the boundary of `B` along `∂Σ`, and each such curve contributes
`I_D(x) a(-ρ₁) ⋯ a(-ρₖ) I_D(y)`. Here `a(-ρᵢ)` is the algebra element of the chord `ρᵢ` rotated by
half a turn (`TauCeti.StrandsAlgebra.chordElement`), and `I_D(x) = I(o(x)ᶜ)` is the idempotent of
the arcs not occupied by `x`. Whatever the counts are, `coeff x y` therefore lies in the span of
these elements, the **type `D` coefficients of index one**
(`TauCeti.BorderedHeegaardRegionSystem.typeDCoefficients`).

This file proves that such coefficients obey the grading law of a type `D` structure over `A(-Z)`
(Lipshitz, Ozsváth and Thurston, §10.4–10.5). Fix grading refinement data `ψ` for `Z`, grade
`A(-Z)` by the reverse refinement data `ψ_{-Z} = ψ.rev.compl`
(`TauCeti.MatchedGradingRefinement.gradedPart`), and grade the generators in the `ε`-class of a
base generator `x₀` by their refined type `D` gradings
(`TauCeti.BorderedHeegaardRegionSystem.refinedTypeDGeneratorGrading`), in the left
`G`-set `G / R(P(x₀))`. Then every matrix of type `D` coefficients of index `k` is homogeneous of
degree `λ^(-k)`
(`TauCeti.BorderedHeegaardRegionSystem.mem_homogeneousMatrices_of_forall_mem_typeDCoefficients`):
each nonzero term `a` of `coeff x y` satisfies `gr(a) gr(y) = λ^(-k) gr(x)`. For `k = 1` this is
the degree `λ⁻¹` that the theory of graded type `D` structures asks of the coefficient matrix
(`TauCeti.TypeDStructure.morphismDifferential_mem_homogeneousMatrices`,
`TauCeti.TypeDStructure.boxDifferential_mem_boxGradedPart`), matching the degree `λ⁻¹` of the
differential of `A(-Z)` (`TauCeti.MatchedGradingRefinement.differential_mem_gradedPart`).

The proof has two steps.

* **The degree of `I_D(x) a(-ρ₁) ⋯ a(-ρₖ) I_D(y)`.** The product `a(-ρ₁) ⋯ a(-ρₖ)` has the
  unrefined grading `gr'(-ρ₁) ⋯ gr'(-ρₖ)`
  (`TauCeti.StrandsAlgebra.chordElement_mem_gradedPart`,
  `TauCeti.StrandsAlgebra.list_prod_map_mem_gradedPart`), and cutting it down by
  the idempotents refines this to `ψ_{-Z}(o(x)ᶜ) gr'(-ρ₁) ⋯ gr'(-ρₖ) ψ_{-Z}(o(y)ᶜ)⁻¹`
  (`TauCeti.MatchedGradingRefinement.matchedIdem_mul_mul_matchedIdem_mem_gradedPart`,
  `TauCeti.BorderedHeegaardRegionSystem.typeDChordProduct_mem_gradedPart`).
* **Lemma 10.20.** This degree times the refined type `D` grading `R(g(B))` of the domain is
  `λ^(-ind(B, ρ))`, by the refined form of Lemma 10.20 in
  `TauCeti.LowDimTopology.Bordered.Grading.Reverse`, while `gr(y) = R(g(B)) gr(x)`
  (`TauCeti.BorderedHeegaardRegionSystem.IsDomainBetween.refinedTypeDGeneratorGrading_eq_smul`).

## Main definitions

* `TauCeti.BorderedHeegaardRegionSystem.typeDChordProduct`: the element
  `I_D(x) a(-ρ₁) ⋯ a(-ρₖ) I_D(y)` of `A(-Z)`.
* `TauCeti.BorderedHeegaardRegionSystem.typeDCoefficients`: the span of these elements over the
  compatible classes `(B, ρ)` of embedded index `k` with basepoint multiplicity zero.

## Main results

* `TauCeti.BorderedHeegaardRegionSystem.typeDChordProduct_mem_matchedSummand`: the summand of
  `I_D(x) a(-ρ₁) ⋯ a(-ρₖ) I_D(y)` by its number of strands.
* `TauCeti.BorderedHeegaardRegionSystem.typeDChordProduct_mem_gradedPart_prod_grading`,
  `TauCeti.BorderedHeegaardRegionSystem.typeDChordProduct_mem_gradedPart`: the unrefined and the
  refined grading of `I_D(x) a(-ρ₁) ⋯ a(-ρₖ) I_D(y)`.
* `TauCeti.BorderedHeegaardRegionSystem.mem_homogeneousMatrices_of_forall_mem_typeDCoefficients`:
  the grading law `gr(a) gr(y) = λ^(-k) gr(x)` of matrices of type `D` coefficients of index `k`.

## References

* R. Lipshitz, P. Ozsváth and D. Thurston, *Bordered Heegaard Floer homology*, Mem. Amer. Math.
  Soc. **254** (2018), no. 1216, [arXiv:0810.0687](https://arxiv.org/abs/0810.0687), Definition 6.3
  (the structure map of `CFD`), Lemma 10.20 and §10.4–10.5 (the grading of `CFD` and its
  refinement).
-/

public section

noncomputable section

namespace TauCeti

open StrandsAlgebra StrandGradingGroup

namespace BorderedHeegaardRegionSystem

universe u v w r

variable {g n : ℕ} {Arc : Type u} {AlphaCircle : Type v} {Point : Type w} {Region : Type r}
  (H : BorderedHeegaardRegionSystem g n Arc AlphaCircle Point Region) [DecidableEq Arc]
  [Fintype Arc] (R : Type*) [CommSemiring R]

/-! ### The algebra elements of chord sequences -/

/-- The element `I_D(x) a(-ρ₁) ⋯ a(-ρₖ) I_D(y)` of the algebra of the reversed matched circle for
the generators `x` and `y` and a sequence `ρ = (ρ₁, …, ρₖ)` of chords: the product of the algebra
elements of the chords rotated by half a turn, cut down by the idempotents of the arcs not occupied
by `x` and by `y`. A holomorphic curve from `x` to `y` leaving the Heegaard surface along `ρ`
contributes it to the coefficient of `y` in `δ¹ x` of the type `D` structure of the diagram. -/
def typeDChordProduct (x y : H.Generator) (ρ : List (StrandDiagram (Fin n))) :
    StrandsAlgebra R (Fin n) :=
  matchedIdem R (H.matching ∘ Fin.rev) (H.occupied x)ᶜ *
      (ρ.map fun φ ↦ chordElement R (H.matching ∘ Fin.rev) (φ.reverse.map Fin.revOrderIso)).prod *
    matchedIdem R (H.matching ∘ Fin.rev) (H.occupied y)ᶜ

theorem typeDChordProduct_def (x y : H.Generator) (ρ : List (StrandDiagram (Fin n))) :
    H.typeDChordProduct R x y ρ =
      matchedIdem R (H.matching ∘ Fin.rev) (H.occupied x)ᶜ *
          (ρ.map fun φ ↦
            chordElement R (H.matching ∘ Fin.rev) (φ.reverse.map Fin.revOrderIso)).prod *
        matchedIdem R (H.matching ∘ Fin.rev) (H.occupied y)ᶜ :=
  (rfl)

/-- In a diagram of genus `g` with `2k` `α`-arcs and `g - k` `α`-circles, the element
`I_D(x) a(-ρ₁) ⋯ a(-ρₖ) I_D(y)` lies in the summand with `k` strands of the algebra of the
reversed matched circle. -/
theorem typeDChordProduct_mem_matchedSummand [Fintype AlphaCircle] {k : ℕ}
    (hk : Fintype.card AlphaCircle + k = g) (hArc : Fintype.card Arc = 2 * k) (x y : H.Generator)
    (ρ : List (StrandDiagram (Fin n))) :
    H.typeDChordProduct R x y ρ ∈ matchedSummand R (H.matching ∘ Fin.rev) k := by
  set M := H.matching ∘ Fin.rev
  have hx := H.typeDIdem_mem_matchedSummand R M hk hArc x
  have hy := H.typeDIdem_mem_matchedSummand R M hk hArc y
  rw [BorderedHeegaardIntersectionSystem.typeDIdem_def, mem_matchedSummand] at hx hy
  -- Multiplying an element of the matched subalgebra by the chord elements keeps it there.
  have hprod : ∀ (l : List (StrandDiagram (Fin n))) (a : StrandsAlgebra R (Fin n)),
      a ∈ matchedSubalgebra R M → a * (l.map fun φ ↦
        chordElement R M (φ.reverse.map Fin.revOrderIso)).prod ∈ matchedSubalgebra R M := by
    intro l
    induction l with
    | nil => simp
    | cons φ l ih =>
      intro a ha
      rw [List.map_cons, List.prod_cons, ← mul_assoc]
      exact ih _ (mul_mem ha
        (matchedAlgebra_le_matchedSubalgebra (chordElement_mem_matchedAlgebra _)))
  rw [typeDChordProduct_def]
  exact mem_matchedSummand.2 ⟨mul_mem (hprod ρ _ hx.1) hy.1,
    mul_mem_strandSummand_left (mul_mem_strandSummand_left hx.2 _) _⟩

/-- The element `I_D(x) a(-ρ₁) ⋯ a(-ρₖ) I_D(y)` has the unrefined grading
`gr'(-ρ₁) ⋯ gr'(-ρₖ)` of the rotated chords: the idempotents have grading `1`. -/
theorem typeDChordProduct_mem_gradedPart_prod_grading (x y : H.Generator)
    (ρ : List (StrandDiagram (Fin n))) :
    H.typeDChordProduct R x y ρ ∈
      gradedPart R (ρ.map fun φ ↦ (φ.reverse.map Fin.revOrderIso).grading).prod := by
  rw [typeDChordProduct_def]
  simpa only [one_mul, mul_one] using mul_mem_gradedPart (mul_mem_gradedPart
    (matchedIdem_mem_gradedPart _) (list_prod_map_mem_gradedPart ρ fun φ _ ↦
      chordElement_mem_gradedPart _)) (matchedIdem_mem_gradedPart _)

variable {s₀ : Finset Arc} (ψ : MatchedGradingRefinement H.matching s₀)

/-- **The refined grading of `I_D(x) a(-ρ₁) ⋯ a(-ρₖ) I_D(y)`** is
`ψ_{-Z}(o(x)ᶜ) gr'(-ρ₁) ⋯ gr'(-ρₖ) ψ_{-Z}(o(y)ᶜ)⁻¹`, for the reverse `ψ_{-Z} = ψ.rev.compl` of
grading refinement data `ψ` for the matching of the diagram. -/
theorem typeDChordProduct_mem_gradedPart (x y : H.Generator) (ρ : List (StrandDiagram (Fin n))) :
    H.typeDChordProduct R x y ρ ∈
      ψ.rev.compl.gradedPart R
        (ψ.rev.compl.shift (H.occupied x)ᶜ *
            (ρ.map fun φ ↦ (φ.reverse.map Fin.revOrderIso).grading).prod *
          (ψ.rev.compl.shift (H.occupied y)ᶜ)⁻¹) := by
  exact ψ.rev.compl.matchedIdem_mul_mul_matchedIdem_mem_gradedPart
    (list_prod_map_mem_gradedPart ρ fun φ _ ↦ chordElement_mem_gradedPart _) _ _

/-! ### The type `D` coefficients and their grading law -/

variable [Fintype Point] [DecidableEq Region] [Fintype Region] (χ : Region → ℤ)

/-- The **type `D` coefficients of index `k`** from the generator `x` to the generator `y`, for the
Euler characteristics `χ` of the regions: the span of the elements `I_D(x) a(-ρ₁) ⋯ a(-ρₘ) I_D(y)`
(`TauCeti.BorderedHeegaardRegionSystem.typeDChordProduct`) over the domains `B` from `x` to `y`
with multiplicity zero at the basepoint region and the sequences `ρ` of single Reeb chords (chord
sets of Maslov grading `-1/2`) compatible with `B` with embedded index `ind(B, ρ) = k`. For
`k = 1` these are the possible coefficients of `y` in `δ¹ x` for the type `D` structure of the
diagram, whatever the counts of holomorphic curves in these classes. -/
def typeDCoefficients (k : ℤ) (x y : H.Generator) : Submodule R (StrandsAlgebra R (Fin n)) :=
  Submodule.span R {a | ∃ B ρ, H.IsDomainBetween x y B ∧ B (H.borderRegion 0) = 0 ∧
    H.borderClass B = (ρ.map StrandDiagram.boundary).sum ∧
    (∀ φ ∈ ρ, φ.grading.maslov = -1 / 2) ∧ H.embeddedIndex χ x y B ρ = k ∧
    H.typeDChordProduct R x y ρ = a}

variable {H R χ}

/-- The element `I_D(x) a(-ρ₁) ⋯ a(-ρₘ) I_D(y)` of a compatible class `(B, ρ)` of single chords
with basepoint multiplicity zero and embedded index `k` is a type `D` coefficient of index `k`. -/
theorem typeDChordProduct_mem_typeDCoefficients {k : ℤ} {x y : H.Generator} {B : Region → ℤ}
    {ρ : List (StrandDiagram (Fin n))} (hB : H.IsDomainBetween x y B)
    (h₀ : B (H.borderRegion 0) = 0) (hρ : H.borderClass B = (ρ.map StrandDiagram.boundary).sum)
    (hρ₁ : ∀ φ ∈ ρ, φ.grading.maslov = -1 / 2) (hk : H.embeddedIndex χ x y B ρ = k) :
    H.typeDChordProduct R x y ρ ∈ H.typeDCoefficients R χ k x y :=
  Submodule.subset_span ⟨B, ρ, hB, h₀, hρ, hρ₁, hk, rfl⟩

/-- The type `D` coefficients of index `k` lie in a submodule exactly when the elements
`I_D(x) a(-ρ₁) ⋯ a(-ρₘ) I_D(y)` of the compatible classes `(B, ρ)` of single chords with basepoint
multiplicity zero and embedded index `k` do. -/
theorem typeDCoefficients_le_iff {k : ℤ} {x y : H.Generator}
    {p : Submodule R (StrandsAlgebra R (Fin n))} :
    H.typeDCoefficients R χ k x y ≤ p ↔
      ∀ (B : Region → ℤ) (ρ : List (StrandDiagram (Fin n))), H.IsDomainBetween x y B →
        B (H.borderRegion 0) = 0 → H.borderClass B = (ρ.map StrandDiagram.boundary).sum →
        (∀ φ ∈ ρ, φ.grading.maslov = -1 / 2) → H.embeddedIndex χ x y B ρ = k →
        H.typeDChordProduct R x y ρ ∈ p := by
  rw [typeDCoefficients, Submodule.span_le]
  refine ⟨fun h B ρ hB h₀ hρ hρ₁ hk ↦ h ⟨B, ρ, hB, h₀, hρ, hρ₁, hk, rfl⟩, ?_⟩
  rintro h _ ⟨B, ρ, hB, h₀, hρ, hρ₁, hk, rfl⟩
  exact h B ρ hB h₀ hρ hρ₁ hk

/-- **The grading law of type `D` coefficients** (Lipshitz, Ozsváth and Thurston, §10.4–10.5).
Let the generators `X` of a type `D` structure over `A(-Z)` map to generators of the diagram in
the `ε`-class of a base generator `x₀`, graded by their refined type `D` gradings `gr` for grading
refinement data `ψ` (`TauCeti.BorderedHeegaardRegionSystem.refinedTypeDGeneratorGrading`), and
grade `A(-Z)` by the reverse refinement data `ψ.rev.compl`. If each entry `F x y` of a matrix is a
type `D` coefficient of index `k` from `x` to `y`, then `F` is homogeneous of degree `λ^(-k)`:
`F x y` is a sum of elements of degrees `a` with `a • gr y = λ^(-k) • gr x`. For `k = 1` this is
the degree `λ⁻¹` of the coefficient matrix of a graded type `D` structure. -/
theorem mem_homogeneousMatrices_of_forall_mem_typeDCoefficients {X : Type*}
    {gen : X → H.Generator} {x₀ : H.Generator} (hgen : ∀ x, H.epsilon x₀ (gen x) = 0) {k : ℤ}
    {F : Matrix X X (StrandsAlgebra R (Fin n))}
    (hF : ∀ x y, F x y ∈ H.typeDCoefficients R χ k (gen x) (gen y)) :
    F ∈ homogeneousMatrices (ψ.rev.compl.gradedPart R)
      (fun x ↦ H.refinedTypeDGeneratorGrading ψ χ x₀ (gen x) (hgen x))
      (fun x ↦ H.refinedTypeDGeneratorGrading ψ χ x₀ (gen x) (hgen x)) (lambda ^ (-k)) := by
  refine mem_homogeneousMatrices_iff.2 fun x y ↦ typeDCoefficients_le_iff.2
    (fun B ρ hB h₀ hρ hρ₁ hk ↦ ?_) (hF x y)
  refine Submodule.mem_iSup_of_mem ⟨_, ?_⟩ (typeDChordProduct_mem_gradedPart H R ψ _ _ ρ)
  rw [hB.refinedTypeDGeneratorGrading_eq_smul h₀ (hgen x) (hgen y), smul_smul,
    H.shift_mul_prod_grading_rev_mul_inv_mul_refinedTypeDDomainGrading_eq_lambda_zpow ψ χ _ _
      hρ hρ₁ hk]

end BorderedHeegaardRegionSystem

end TauCeti
