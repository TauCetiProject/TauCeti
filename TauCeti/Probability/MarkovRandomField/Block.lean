/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Marginal
public import TauCeti.Probability.MarkovRandomField.HammersleyClifford

/-!
# Block conditionals of a Markov random field

For a density `π : (∀ i, E i) → ℝ≥0` against a product of reference measures `ρ i` and a finite
set `A` of sites, the conditional density of the coordinates in `A` given the others is computed
pointwise from the density, as for a single site:

* `TauCeti.blockNormalizer ρ π A x = ∫⁻ w, π (w on A, x off A) ∂Measure.pi (ρ on A)`;
* `TauCeti.setConditional ρ π A x z = π (z on A, x off A) / blockNormalizer ρ π A x`,

both in `ℝ≥0∞`. Where the block normalizer is `0` or `∞` the block conditional is the junk value
of the division.

## Main results

* `TauCeti.setConditional_smul`: block conditionals do not change when the density is multiplied
  by a nonzero constant.
* `TauCeti.lintegral_setConditional`: where the block normalizer is nonzero and finite, the
  block conditional integrates to `1` over the block.
* `TauCeti.setConditional_singleton`: the block conditional of the block `{i}` is the full
  conditional at `i`.
* `TauCeti.setConditional_finset_prod_eq_of_eqOn_boundary`: for a finite product of clique
  factors, the block conditionals of `A` at `x` and at `x'` agree when `x` and `x'` agree at the
  sites outside `A` adjacent to `A` and no factor of a clique disjoint from `A` vanishes at `x`
  or `x'`. The set of sites may be infinite, and no normalizer needs to be nonzero or finite.
* `TauCeti.setConditional_eq_of_eqOn_boundary`: the same for an everywhere positive Markov
  random field with nonzero finite site normalizers on finitely many sites, by the
  Hammersley–Clifford theorem.

No σ-finiteness of the reference measures is assumed: the definitions and results use only that
a finite positive constant comes out of a lower integral.

## References

* J. Besag, Spatial interaction and the statistical analysis of lattice systems, *J. Roy.
  Statist. Soc. Ser. B* 36 (1974), 192–236: the corollary after the proof of the
  Hammersley–Clifford theorem, p. 198.
* C. Gaetan and X. Guyon, *Spatial Statistics and Modeling*, Springer, 2010: Definition 2.2,
  p. 65.

The definition of the block conditional and the splitting of the clique product follow
B. Braams, `lean-MSSS`, `MSSS/Lattice/MarkovField.lean` (<https://github.com/bjbraams/lean-MSSS>;
`setConditional`, `setConditional_eq_of_eqOn_boundary`), recast for densities against a product
of reference measures with values in `ℝ≥0∞`.
-/

public section

noncomputable section

open Finset MeasureTheory
open scoped ENNReal NNReal

namespace TauCeti

variable {S : Type*} [DecidableEq S] {E : S → Type*} [∀ i, MeasurableSpace (E i)]

/-- The normalizer `∫ π(w on A, x off A) d(⨂_{j ∈ A} ρ_j)(w)` of the conditional density of the
coordinates in `A` given the others; it does not depend on the coordinates of `x` in `A`. -/
def blockNormalizer (ρ : ∀ i, Measure (E i)) (π : (∀ i, E i) → ℝ≥0)
    (A : Finset S) (x : ∀ i, E i) : ℝ≥0∞ :=
  ∫⁻ w, (π fun j ↦ if h : j ∈ A then w ⟨j, h⟩ else x j : ℝ≥0∞) ∂Measure.pi fun j : A ↦ ρ j

/-- The conditional density `π_A(z_A ∣ x_{S ∖ A}) = π(z on A, x off A) / blockNormalizer ρ π A x`
of the block `A`, with respect to the product of the `ρ j`, `j ∈ A`. Where the block normalizer
is `0` or `∞` it is the junk value of the division in `ℝ≥0∞`. -/
def setConditional (ρ : ∀ i, Measure (E i)) (π : (∀ i, E i) → ℝ≥0)
    (A : Finset S) (x z : ∀ i, E i) : ℝ≥0∞ :=
  π (fun j ↦ if j ∈ A then z j else x j) / blockNormalizer ρ π A x

variable {ρ : ∀ i, Measure (E i)} {π π' : (∀ i, E i) → ℝ≥0}
  {A : Finset S} {x x' : ∀ i, E i}

/-- The block normalizer is the lower integral of the density over the coordinates in `A`. -/
theorem blockNormalizer_def (ρ : ∀ i, Measure (E i))
    (π : (∀ i, E i) → ℝ≥0) (A : Finset S) (x : ∀ i, E i) :
    blockNormalizer ρ π A x =
      ∫⁻ w, (π fun j ↦ if h : j ∈ A then w ⟨j, h⟩ else x j : ℝ≥0∞) ∂Measure.pi fun j : A ↦ ρ j :=
  (rfl)

/-- The block normalizer is the marginal integral over the coordinates in `A`. -/
theorem blockNormalizer_eq_lmarginal :
    blockNormalizer ρ π A x = (∫⋯∫⁻_A, (fun y ↦ (π y : ℝ≥0∞)) ∂ρ) x :=
  (rfl)

/-- The block conditional is the density divided by the block normalizer. -/
theorem setConditional_def (ρ : ∀ i, Measure (E i))
    (π : (∀ i, E i) → ℝ≥0) (A : Finset S) (x z : ∀ i, E i) :
    setConditional ρ π A x z =
      π (fun j ↦ if j ∈ A then z j else x j) / blockNormalizer ρ π A x :=
  (rfl)

/-- Densities agreeing on two fibres over the block `A` have equal block normalizers on those
fibres. -/
theorem blockNormalizer_congr
    (h : ∀ w : ∀ j : A, E j, π (fun j ↦ if h : j ∈ A then w ⟨j, h⟩ else x j) =
      π' fun j ↦ if h : j ∈ A then w ⟨j, h⟩ else x' j) :
    blockNormalizer ρ π A x = blockNormalizer ρ π' A x' := by
  simp only [blockNormalizer_def, h]

/-- Densities agreeing on two fibres over the block `A` have equal block conditionals on those
fibres, including at zero or infinite block normalizers. -/
theorem setConditional_congr
    (h : ∀ w : ∀ j : A, E j, π (fun j ↦ if h : j ∈ A then w ⟨j, h⟩ else x j) =
      π' fun j ↦ if h : j ∈ A then w ⟨j, h⟩ else x' j) :
    setConditional ρ π A x = setConditional ρ π' A x' := by
  funext z
  have hz := h fun j ↦ z j
  simp only [dite_eq_ite] at hz
  rw [setConditional_def, setConditional_def, blockNormalizer_congr h, hz]

/-- Updating coordinates inside the block does not change its normalizer. -/
@[simp]
theorem blockNormalizer_updateFinset (w : ∀ j : A, E j) :
    blockNormalizer ρ π A (Function.updateFinset x A w) = blockNormalizer ρ π A x := by
  refine blockNormalizer_congr fun v ↦ ?_
  simpa only [Function.updateFinset_def] using
    congrArg π (Function.updateFinset_updateFinset_of_subset subset_rfl x w v)

/-- Updating coordinates inside the block does not change its conditional density. -/
@[simp]
theorem setConditional_updateFinset (w : ∀ j : A, E j) :
    setConditional ρ π A (Function.updateFinset x A w) = setConditional ρ π A x := by
  refine setConditional_congr fun v ↦ ?_
  simpa only [Function.updateFinset_def] using
    congrArg π (Function.updateFinset_updateFinset_of_subset subset_rfl x w v)

/-- The block normalizer of a multiple of the density is the multiple of the block
normalizer. -/
@[simp]
theorem blockNormalizer_smul (c : ℝ≥0) :
    blockNormalizer ρ (c • π) A x = c * blockNormalizer ρ π A x := by
  simp only [blockNormalizer_def, Pi.smul_apply, smul_eq_mul, ENNReal.coe_mul]
  exact lintegral_const_mul' _ _ ENNReal.coe_ne_top

/-- Block conditionals do not change when the density is multiplied by a nonzero constant. -/
@[simp]
theorem setConditional_smul {c : ℝ≥0} (hc : c ≠ 0) :
    setConditional ρ (c • π) A x = setConditional ρ π A x := by
  funext z
  simp only [setConditional_def, blockNormalizer_smul, Pi.smul_apply, smul_eq_mul,
    ENNReal.coe_mul]
  exact ENNReal.mul_div_mul_left _ _ (ENNReal.coe_ne_zero.mpr hc) ENNReal.coe_ne_top

/-- The block normalizer of the block `{i}` is the site normalizer at `i`. -/
@[simp]
theorem blockNormalizer_singleton (ρ : ∀ i, Measure (E i))
    (π : (∀ i, E i) → ℝ≥0) (i : S) (x : ∀ i, E i) :
    blockNormalizer ρ π {i} x = siteNormalizer ρ π i x := by
  rw [blockNormalizer_eq_lmarginal, siteNormalizer_def]
  exact congrFun (lmarginal_singleton (μ := ρ) (fun y ↦ (π y : ℝ≥0∞)) i) x

/-- The block conditional of the block `{i}` is the full conditional at `i`. -/
@[simp]
theorem setConditional_singleton (ρ : ∀ i, Measure (E i))
    (π : (∀ i, E i) → ℝ≥0) (i : S) (x z : ∀ i, E i) :
    setConditional ρ π {i} x z = fullConditional ρ π i x (z i) := by
  rw [setConditional_def, fullConditional_def, blockNormalizer_singleton]
  -- Finset.piecewise unfolds to the nondependent if in the numerator.
  exact congrArg (fun y ↦ (π y : ℝ≥0∞) / siteNormalizer ρ π i x)
    (piecewise_singleton z x i)

/-- Where the block normalizer is nonzero and finite, the block conditional integrates to `1`
over the coordinates in the block. -/
theorem lintegral_setConditional (h0 : blockNormalizer ρ π A x ≠ 0)
    (htop : blockNormalizer ρ π A x ≠ ∞) :
    ∫⁻ w, setConditional ρ π A x (Function.updateFinset x A w)
      ∂Measure.pi (fun j : A ↦ ρ j) = 1 := by
  simp only [setConditional_def, div_eq_mul_inv]
  rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.mpr h0)]
  rw [← ENNReal.mul_inv_cancel h0 htop]
  congr 1
  rw [blockNormalizer_eq_lmarginal, lmarginal]
  refine lintegral_congr fun w ↦ ?_
  -- The piecewise integrand is an updateFinset with the restriction of the updated vector;
  -- updateFinset unfolds to the dependent if, which reduces to the nondependent if here.
  exact congrArg (fun v ↦ (π (Function.updateFinset x A v) : ℝ≥0∞))
    (Function.restrict_updateFinset x w)

/-- **Block form of the Markov property for a clique factorization.** Let `π` be a finite product
of functions `ψ_C` of the coordinates in cliques `C` of `G`. If `x` and `x'` agree at the sites
outside `A` adjacent to `A`, and no factor of a clique disjoint from `A` vanishes at `x` or at
`x'`, the block conditionals of `A` at `x` and at `x'` agree, also where the block normalizer is
zero or infinite. -/
theorem setConditional_finset_prod_eq_of_eqOn_boundary (ρ : ∀ i, Measure (E i))
    (G : SimpleGraph S) (Q : Finset (Finset S)) (ψ : Finset S → (∀ i, E i) → ℝ≥0)
    (hQ : ∀ C ∈ Q, G.IsClique (C : Set S)) (hψ : ∀ C ∈ Q, DependsOn (ψ C) (C : Set S))
    (A : Finset S) {x x' : ∀ i, E i} (hx : ∀ C ∈ Q, Disjoint C A → ψ C x ≠ 0)
    (hx' : ∀ C ∈ Q, Disjoint C A → ψ C x' ≠ 0)
    (h : ∀ j ∉ A, (∃ i ∈ A, G.Adj i j) → x j = x' j) :
    setConditional ρ (fun x ↦ ∏ C ∈ Q, ψ C x) A x =
      setConditional ρ (fun x ↦ ∏ C ∈ Q, ψ C x) A x' := by
  -- `c` collects the factors of the cliques disjoint from `A`, and `F` those of the cliques
  -- meeting `A`.
  let c (u : ∀ i, E i) := ∏ C ∈ Q.filter (Disjoint · A), ψ C u
  let F (u : ∀ i, E i) := ∏ C ∈ Q.filter (¬ Disjoint · A), ψ C u
  have hsplit (u : ∀ i, E i) (w : ∀ j : A, E j) :
      ∏ C ∈ Q, ψ C (fun j ↦ if h : j ∈ A then w ⟨j, h⟩ else u j) =
        (c u • F) (fun j ↦ if h : j ∈ A then w ⟨j, h⟩ else u j) := by
    rw [← prod_filter_mul_prod_filter_not Q (Disjoint · A), Pi.smul_apply, smul_eq_mul]
    refine congrArg (· * F _) (prod_congr rfl fun C hC ↦ ?_)
    refine hψ C (mem_of_mem_filter C hC) fun j hj ↦ ?_
    rw [dite_eq_right (disjoint_left.1 (mem_filter.1 hC).2 (mem_coe.1 hj))]
  have hcond (u : ∀ i, E i) (hu : ∀ C ∈ Q, Disjoint C A → ψ C u ≠ 0) :
      setConditional ρ (fun x ↦ ∏ C ∈ Q, ψ C x) A u = setConditional ρ F A u := by
    have hc : c u ≠ 0 := prod_ne_zero_iff.2 fun C hC ↦ hu C (mem_filter.1 hC).1 (mem_filter.1 hC).2
    rw [setConditional_congr (hsplit u), setConditional_smul hc]
  rw [hcond x hx, hcond x' hx']
  refine setConditional_congr fun w ↦ prod_congr rfl fun C hC ↦ ?_
  obtain ⟨hCQ, hCA⟩ := mem_filter.1 hC
  obtain ⟨i, hiC, hiA⟩ := not_disjoint_iff.1 hCA
  refine hψ C hCQ fun j hj ↦ ?_
  by_cases hjA : j ∈ A
  · rw [dite_eq_left hjA, dite_eq_left hjA]
  · rw [dite_eq_right hjA, dite_eq_right hjA]
    exact h j hjA ⟨i, hiA, hQ C hCQ (mem_coe.2 hiC) hj fun hij ↦ hjA (hij ▸ hiA)⟩

/-- **Block form of the Markov property.** For an everywhere positive Markov random field with
nonzero finite site normalizers on finitely many sites, the conditional density of a block `A`
given the rest depends only on the coordinates at the sites outside `A` adjacent to `A`: if `x`
and `x'` agree there, the block conditionals at `x` and at `x'` agree, also where the block
normalizer is infinite. -/
theorem setConditional_eq_of_eqOn_boundary [Finite S] (ρ : ∀ i, Measure (E i))
    (G : SimpleGraph S) {π : (∀ i, E i) → ℝ≥0} (hπ : ∀ x, π x ≠ 0)
    (hZ : ∀ i x, siteNormalizer ρ π i x ≠ 0 ∧ siteNormalizer ρ π i x ≠ ∞)
    (hG : IsMarkovRandomField ρ G π) (A : Finset S) {x x' : ∀ i, E i}
    (h : ∀ j ∉ A, (∃ i ∈ A, G.Adj i j) → x j = x' j) :
    setConditional ρ π A x = setConditional ρ π A x' := by
  classical
  have := Fintype.ofFinite S
  obtain ⟨ψ, hψ0, hψ, hprod⟩ := (isMarkovRandomField_iff_factorization ρ G hπ hZ).1 hG
  rw [funext hprod]
  exact setConditional_finset_prod_eq_of_eqOn_boundary ρ G _ ψ (fun _ hC ↦ (mem_filter.1 hC).2)
    (fun C _ ↦ hψ C) A (fun C _ _ ↦ hψ0 C x) (fun C _ _ ↦ hψ0 C x') h

end TauCeti
