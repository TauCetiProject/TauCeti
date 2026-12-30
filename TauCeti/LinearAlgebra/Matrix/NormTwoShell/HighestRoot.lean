/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.NormTwoShell.Basic
public import TauCeti.LinearAlgebra.RootSystem.FiniteType.Diagram

/-!
# The dominant root of a connected simply laced norm-two shell is the highest root

Let `B` be a positive definite integer matrix with diagonal `2` and nonpositive off-diagonal
entries whose diagram `TauCeti.diagramGraph B` is connected, such as the Cartan matrix of a
connected simply laced Dynkin diagram, and let `Φ = Matrix.normTwoShell B` be its set of roots in
simple-root coordinates. Call `θ ∈ Φ` *dominant* when `B *ᵥ θ ≥ 0`, that is, when `θ` pairs
nonnegatively with every simple root `αᵢ = Pi.single i 1`. This file proves that a dominant root
is the **highest root**: every root lies below it coordinatewise, so it is the greatest element of
`Φ`, and in particular there is at most one dominant root.

The argument stays inside the lattice `I → ℤ`.

* A dominant root is nonnegative: a nonpositive `θ` would have `⟪θ, θ⟫ = ∑ θᵢ (Bθ)ᵢ ≤ 0`.
* A dominant root has every coordinate positive: if `θᵢ > 0` and `j` is joined to `i` in the
  diagram with `θⱼ = 0`, then `(Bθ)ⱼ ≤ Bⱼᵢ θᵢ < 0`. Connectedness spreads positivity everywhere.
* Every positive root `a` lies below `θ`, by the height induction
  `Matrix.PosDef.normTwoShell_nonneg_induction`. Simple roots lie below `θ` by positivity. If
  `a ≤ θ` and `a + αᵢ ∈ Φ`, then `⟪a, αᵢ⟫ = -1`; were `aᵢ = θᵢ`, the nonnegative vector `θ - a`
  would vanish at `i` and so pair nonpositively with `αᵢ`, giving `(Bθ)ᵢ ≤ -1`. Negative roots
  lie below `0 ≤ θ`.

Connectedness is necessary: for the diagonal matrix `diag (2, 2)` of `A₁ × A₁` both simple roots
are dominant. This is the lemma that identifies the dominant norm-two vector given by the degrees of
the irreducible representations of a finite subgroup of `SU(2)` with the highest root of the
finite Dynkin diagram obtained by deleting the affine node of its McKay graph.

Dominant roots arise from null vectors. If `C *ᵥ δ = 0`, `δ i₀ = 1` and `C` is symmetric with
`C i₀ i₀ = 2`, then the restriction of `δ` to the other indices lies in the norm-two shell of the
principal submatrix there, and that submatrix sends it to minus the column of `C` at `i₀`; when
this column is nonpositive away from `i₀`, the restriction is a dominant root.

## Main results

* `Matrix.PosDef.pos_of_mem_normTwoShell_of_nonneg_mulVec`: a dominant root has positive
  coordinates.
* `Matrix.PosDef.isGreatest_normTwoShell_of_nonneg_mulVec`: **a dominant root is the highest
  root**, the greatest element of the norm-two shell. By `IsGreatest.unique` there is at most one
  dominant root.
* `Matrix.submatrix_mulVec_comp_of_mulVec_eq_zero` and
  `Matrix.IsSymm.comp_mem_normTwoShell_submatrix`: the restriction of a null vector normalized
  at the deleted index.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4--6*, Chapter VI, §1.8, Proposition 25.
* R. Steinberg, *Finite subgroups of `SU₂`, Dynkin diagrams and affine Coxeter elements*,
  Pacific J. Math. 118 (1985), 587–598, §1.
-/

public section

open Finset TauCeti

namespace Matrix

variable {I : Type*} [Fintype I] {B : Matrix I I ℤ} {θ a : I → ℤ}

namespace PosDef

/-- **A dominant root is nonnegative**: for a positive definite Gram matrix with even diagonal and
nonpositive off-diagonal entries, a vector of the norm-two shell pairing nonnegatively with every
coordinate vector has nonnegative coordinates. -/
theorem nonneg_of_mem_normTwoShell_of_nonneg_mulVec (hB : B.PosDef) (hev : ∀ i, Even (B i i))
    (hoff : ∀ i j, i ≠ j → B i j ≤ 0) (hθ : θ ∈ B.normTwoShell) (hdom : 0 ≤ B *ᵥ θ) : 0 ≤ θ := by
  refine (hB.nonneg_or_nonpos_of_mem_normTwoShell hev hoff hθ).resolve_right fun hneg ↦ ?_
  have hnorm : θ ⬝ᵥ B *ᵥ θ ≤ 0 :=
    sum_nonpos fun i _ ↦ mul_nonpos_of_nonpos_of_nonneg (hneg i) (hdom i)
  rw [mem_normTwoShell.mp hθ] at hnorm
  omega

/-- **A dominant root has positive coordinates**: for a positive definite Gram matrix with even
diagonal, nonpositive off-diagonal entries and preconnected diagram, every coordinate of a vector
of the norm-two shell pairing nonnegatively with every coordinate vector is positive. -/
theorem pos_of_mem_normTwoShell_of_nonneg_mulVec (hB : B.PosDef) (hev : ∀ i, Even (B i i))
    (hoff : ∀ i j, i ≠ j → B i j ≤ 0) (hconn : (diagramGraph B).Preconnected)
    (hθ : θ ∈ B.normTwoShell) (hdom : 0 ≤ B *ᵥ θ) (i : I) : 0 < θ i := by
  classical
  have hnn := hB.nonneg_of_mem_normTwoShell_of_nonneg_mulVec hev hoff hθ hdom
  obtain ⟨j, hj⟩ : ∃ j, 0 < θ j := by
    by_contra h
    push Not at h
    exact ne_zero_of_mem_normTwoShell hθ (funext fun j ↦ le_antisymm (h j) (hnn j))
  -- Positivity spreads along the edges of the diagram.
  have step : ∀ u v, (diagramGraph B).Adj u v → 0 < θ u → 0 < θ v := by
    intro u v huv hu
    obtain ⟨hne, -, hvu⟩ := diagramGraph_adj.mp huv
    by_contra hv
    have hv0 : θ v = 0 := le_antisymm (not_lt.mp hv) (hnn v)
    have h1 : B v u * θ u < 0 :=
      mul_neg_of_neg_of_pos (lt_of_le_of_ne (hoff v u hne.symm) hvu) hu
    have h2 : ∑ k ∈ univ.erase u, B v k * θ k ≤ 0 := sum_nonpos fun k _ ↦ by
      rcases eq_or_ne k v with rfl | hkv
      · simp [hv0]
      · exact mul_nonpos_of_nonpos_of_nonneg (hoff v k hkv.symm) (hnn k)
    have h3 : 0 ≤ (B *ᵥ θ) v := hdom v
    rw [mulVec, dotProduct, ← add_sum_erase _ _ (mem_univ u)] at h3
    linarith
  obtain ⟨p⟩ := hconn j i
  induction p with
  | nil => exact hj
  | cons h _ ih => exact ih (step _ _ h hj)

/-- **A dominant root is the highest root.** For a positive definite Gram matrix with diagonal
`2`, nonpositive off-diagonal entries and preconnected diagram, such as the Cartan matrix of a
connected simply laced Dynkin diagram, a vector `θ` of the norm-two shell pairing nonnegatively
with every coordinate vector is the greatest element of the shell: every root lies below `θ`
coordinatewise. -/
theorem isGreatest_normTwoShell_of_nonneg_mulVec (hB : B.PosDef) (hdiag : ∀ i, B i i = 2)
    (hoff : ∀ i j, i ≠ j → B i j ≤ 0) (hconn : (diagramGraph B).Preconnected)
    (hθ : θ ∈ B.normTwoShell) (hdom : 0 ≤ B *ᵥ θ) : IsGreatest B.normTwoShell θ := by
  classical
  have hev : ∀ i, Even (B i i) := fun i ↦ hdiag i ▸ even_two
  have hpos := hB.pos_of_mem_normTwoShell_of_nonneg_mulVec hev hoff hconn hθ hdom
  refine ⟨hθ, fun a ha ↦ ?_⟩
  rcases hB.nonneg_or_nonpos_of_mem_normTwoShell hev hoff ha with ha0 | ha0
  · refine hB.normTwoShell_nonneg_induction hdiag (motive := fun a ↦ a ≤ θ) (fun i j ↦ ?_)
      (fun c i hc _ hci hle j ↦ ?_) ha ha0
    · have hj : (Pi.single i 1 : I → ℤ) j ≤ θ j := by
        have := hpos j
        rw [Pi.single_apply]
        split_ifs <;> omega
      exact hj
    -- The step: `c ≤ θ` and `c + αᵢ ∈ Φ` force `cᵢ < θᵢ`.
    have hpair : (B *ᵥ c) i = -1 := by
      have h := (hB.isHermitian.isSymm.add_mem_normTwoShell_iff hc
        (single_mem_normTwoShell (hdiag i))).mp hci
      rwa [hB.isHermitian.isSymm.dotProduct_mulVec_comm, single_one_dotProduct] at h
    have hle' : ∀ k, c k ≤ θ k := hle
    have hlt : c i < θ i := by
      refine lt_of_le_of_ne (hle' i) fun hci' ↦ ?_
      have hdiff : (B *ᵥ (θ - c)) i ≤ 0 := sum_nonpos fun k _ ↦ by
        rcases eq_or_ne k i with rfl | hki
        · simp [hci']
        · exact mul_nonpos_of_nonpos_of_nonneg (hoff i k hki.symm)
            (sub_nonneg.mpr (hle' k))
      have h : 0 ≤ (B *ᵥ θ) i := hdom i
      rw [← sub_add_cancel θ c, mulVec_add, Pi.add_apply, hpair] at h
      omega
    have hj : (c + Pi.single i 1 : I → ℤ) j ≤ θ j := by
      have := hle' j
      rw [Pi.add_apply, Pi.single_apply]
      split_ifs with hji
      · subst hji
        omega
      · omega
    exact hj
  · exact fun j ↦ (ha0 j).trans (hpos j).le

end PosDef

/-! ### Restricting a null vector to the complement of one index -/

section Restriction

variable {R J : Type*} [CommRing R] [Fintype J] {C : Matrix I I R} {δ : I → R} {i₀ : I}
  {f : J → I}

/-- A sum over the indices other than `i₀`, reindexed along an injection onto them. -/
private theorem sum_comp_eq_sum_erase [DecidableEq I] (hf : Function.Injective f)
    (hrange : Set.range f = {i₀}ᶜ) (g : I → R) : ∑ j, g (f j) = ∑ i ∈ univ.erase i₀, g i := by
  rw [← sum_image hf.injOn]
  congr 1
  ext i
  simpa [eq_comm] using Set.ext_iff.mp hrange i

/-- **The restriction of a null vector normalized at the deleted index**: if `C *ᵥ δ = 0` and
`δ i₀ = 1`, then for an injection `f` onto the indices other than `i₀`, the principal submatrix of
`C` along `f` sends the restriction `δ ∘ f` to minus the column of `C` at `i₀`. -/
theorem submatrix_mulVec_comp_of_mulVec_eq_zero (hδ : C *ᵥ δ = 0) (hδ₀ : δ i₀ = 1)
    (hf : Function.Injective f) (hrange : Set.range f = {i₀}ᶜ) :
    C.submatrix f f *ᵥ (δ ∘ f) = fun j ↦ -C (f j) i₀ := by
  classical
  funext j
  have h := congrFun hδ (f j)
  rw [mulVec, dotProduct, ← add_sum_erase _ _ (mem_univ i₀), hδ₀, mul_one] at h
  rw [mulVec, dotProduct]
  simp only [submatrix_apply, Function.comp_apply]
  rw [sum_comp_eq_sum_erase hf hrange (fun i ↦ C (f j) i * δ i)]
  rw [Pi.zero_apply] at h
  linear_combination h

/-- **The restriction of a null vector normalized at the deleted index is a root**: if `C` is a
symmetric integer matrix with `C *ᵥ δ = 0`, `δ i₀ = 1` and `C i₀ i₀ = 2`, then for an injection `f`
onto the indices other than `i₀`, the restriction `δ ∘ f` lies in the norm-two shell of the
principal submatrix of `C` along `f`. -/
theorem IsSymm.comp_mem_normTwoShell_submatrix {C : Matrix I I ℤ} {δ : I → ℤ} (hC : C.IsSymm)
    (hδ : C *ᵥ δ = 0) (hδ₀ : δ i₀ = 1) (hC₀ : C i₀ i₀ = 2) (hf : Function.Injective f)
    (hrange : Set.range f = {i₀}ᶜ) : δ ∘ f ∈ (C.submatrix f f).normTwoShell := by
  classical
  rw [mem_normTwoShell, submatrix_mulVec_comp_of_mulVec_eq_zero hδ hδ₀ hf hrange, dotProduct]
  simp only [Function.comp_apply]
  rw [sum_comp_eq_sum_erase hf hrange (fun i ↦ δ i * -C i i₀)]
  -- Row `i₀` of `C *ᵥ δ = 0`, read through the symmetry of `C`.
  have h := congrFun hδ i₀
  rw [mulVec, dotProduct, ← add_sum_erase _ _ (mem_univ i₀), hδ₀, hC₀, Pi.zero_apply] at h
  have hsymm : ∑ i ∈ univ.erase i₀, δ i * -C i i₀ = -∑ i ∈ univ.erase i₀, C i₀ i * δ i := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun i _ ↦ by rw [hC.apply i i₀]; ring
  rw [hsymm]
  linarith

end Restriction

end Matrix
