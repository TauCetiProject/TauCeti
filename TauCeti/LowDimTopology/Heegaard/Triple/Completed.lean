/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.GradedModule.Monomial.PowerSeries
public import TauCeti.LowDimTopology.Heegaard.Triple.TriangleMap
import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
import TauCeti.RingTheory.PowerSeries.Basic

/-!
# The completed triangle maps of a Heegaard triple

The minus triangle map `F⁻ : CF⁻(α, β) × CF⁻(β, γ) → CF⁻(α, γ)` of a pointed Heegaard triple
(`TauCeti.HeegaardTripleRegionSystem.minusTriangleMap`) is a bilinear map of free `𝔽₂[U]`-modules
on generators. Comparisons of Heegaard Floer homology with other theories, such as Zemke's
equivalence with lattice homology, are stated over `𝔽₂⟦U⟧`, on the completed chains
`Generator → 𝔽₂⟦U⟧`, the products over the generators of copies of `𝔽₂⟦U⟧`; the completed minus
complex of a diagram is `TauCeti.HeegaardRegionSystem.completedMinusDifferential`. This file
extends the triangle map to these carriers.

The **completed triangle map** `T.completedMinusTriangleMap χ` is the `𝔽₂⟦U⟧`-bilinear map with
the same coefficients: the component at `w` of the image of `(c, d)` is
`∑ x, ∑ y, c x * d y * F⁻(x, y)_w`, with the polynomial coefficients
`TauCeti.HeegaardTripleRegionSystem.minusTriangleCoefficient` read as power series
(`completedMinusTriangleMap_apply`). Since the triple has finitely many generators these are finite
sums.

* It extends the minus triangle map: on polynomial chains read in the completion it is `F⁻`
  (`completedMinusTriangleMap_coe`), and it vanishes exactly when all coefficients of `F⁻` do
  (`completedMinusTriangleMap_eq_zero_iff`).
* Setting `U = 0` gives the hat triangle map: when the counts are finite, the constant
  coefficients of the image of `(c, d)` are the hat triangle map of the constant coefficients of
  `c` and `d` (`constantCoeff_completedMinusTriangleMap`).
* **Gradings.** Let `grAB`, `grBC`, `grAC` grade the generators of the three diagrams, so that
  `U ^ k x` has degree `gr(x) - 2 k`, and suppose every counted triangle domain has the same
  grading shift `s` (`TauCeti.HeegaardTripleRegionSystem.gradingShift`), as happens for the
  domains of one spin^c structure on a triple with Maslov gradings
  (`TauCeti.HeegaardTripleRegionSystem.IsTriangleDomain.gradingShift_eq_of_sub_mem`). Then each
  term `U ^ j w` of `F⁻(x, y)` has degree `gr(x) + gr(y) + s`
  (`sub_two_mul_eq_add_add_of_coeff_minusTriangleCoefficient_ne_zero`), the completed triangle
  map sends completed chains of degrees `a` and `b` to a completed chain of degree `a + b + s`
  (`completedMinusTriangleMap_mem_completedMonomialGradedPiece`), and, against a homogeneous
  polynomial chain `Θ` of degree `b` in the second slot, it commutes with taking homogeneous
  components, shifting the degree by `b + s`
  (`completedMonomialComponent_add_completedMinusTriangleMap`). This last property, with the
  extension property, is what `TauCeti.comp_eq_comp_of_completedMonomialComponent` and
  `TauCeti.completedMonomialHomologyEquivPi_homologyMap` ask of a completion of a chain map, such
  as the map `x ↦ F⁻(x, Θ)` for a cycle `Θ`, before passing to completed homology.

As for `F⁻`, these are counts of domains; that `F⁻` is a chain map is not formalized here.

## Main definitions

* `TauCeti.HeegaardTripleRegionSystem.completedMinusTriangleMap`: the triangle map on the completed
  chains over `𝔽₂⟦U⟧`.

## Main results

* `TauCeti.HeegaardTripleRegionSystem.completedMinusTriangleMap_coe`: it extends the minus
  triangle map.
* `TauCeti.HeegaardTripleRegionSystem.constantCoeff_completedMinusTriangleMap`: setting `U = 0`
  gives the hat triangle map.
* `TauCeti.HeegaardTripleRegionSystem.completedMinusTriangleMap_mem_completedMonomialGradedPiece`:
  it is homogeneous.
* `TauCeti.HeegaardTripleRegionSystem.`
  `sub_two_mul_eq_add_of_coeff_sum_mul_minusTriangleCoefficient_ne_zero`: against a homogeneous
  polynomial chain `Θ`, the coefficients of `c ↦ F⁻(c, Θ)` are homogeneous.
* `TauCeti.HeegaardTripleRegionSystem.completedMonomialComponent_add_completedMinusTriangleMap`:
  against a homogeneous polynomial chain, it commutes with homogeneous components.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. **159** (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §8 (the triangle maps).
* I. Zemke, *The equivalence of lattice and Heegaard Floer homology*,
  [arXiv:2111.14962](https://arxiv.org/abs/2111.14962), §2 (Heegaard Floer complexes and their
  maps over `𝔽⟦U⟧`, completed as direct products over the generators).
-/

public section

open PowerSeries
open scoped Polynomial

namespace TauCeti

namespace HeegaardTripleRegionSystem

variable {n : ℕ} {PointAB PointBC PointAC Region Basepoint : Type*}
  {T : HeegaardTripleRegionSystem n PointAB PointBC PointAC Region Basepoint}
  [Fintype PointAB] [Fintype PointBC] [Fintype PointAC] [Fintype Region] [Fintype Basepoint]

/-! ### The completed triangle map -/

open scoped Classical in
variable (T) in
/-- The **completed minus triangle map** of a Heegaard triple with region Euler characteristics
`χ`: the `𝔽₂⟦U⟧`-bilinear map `CF⁻(α, β) × CF⁻(β, γ) → CF⁻(α, γ)` on the completed chains
`Generator → 𝔽₂⟦U⟧` given by the matrix (`Matrix.toLinearMap₂'`) whose entry at `(x, y)` is the
completed chain with component `T.minusTriangleCoefficient χ x y w ∈ 𝔽₂[U]`, read as a power
series, at `w`. Its component at `w` on `(c, d)` is the sum, over the generators `x` and `y`, of
`c x * d y` times that coefficient (`completedMinusTriangleMap_apply`). -/
noncomputable def completedMinusTriangleMap (χ : Region → ℤ) :
    (T.alphaBeta.Generator → (ZMod 2)⟦X⟧) →ₗ[(ZMod 2)⟦X⟧]
      (T.betaGamma.Generator → (ZMod 2)⟦X⟧) →ₗ[(ZMod 2)⟦X⟧]
        T.alphaGamma.Generator → (ZMod 2)⟦X⟧ :=
  Matrix.toLinearMap₂' (ZMod 2)⟦X⟧
    (Matrix.of fun x y w => (T.minusTriangleCoefficient χ x y w : (ZMod 2)⟦X⟧))

variable {χ : Region → ℤ}

/-- **The components of the completed triangle map.** The component at `w` of the image of
`(c, d)` is the sum, over the generators `x` and `y`, of `c x * d y` times the coefficient of the
minus triangle map from `x ⊗ y` to `w`. -/
@[simp]
theorem completedMinusTriangleMap_apply (c : T.alphaBeta.Generator → (ZMod 2)⟦X⟧)
    (d : T.betaGamma.Generator → (ZMod 2)⟦X⟧) (w : T.alphaGamma.Generator) :
    T.completedMinusTriangleMap χ c d w =
      ∑ x, ∑ y, c x * d y * (T.minusTriangleCoefficient χ x y w : (ZMod 2)⟦X⟧) := by
  classical
  rw [completedMinusTriangleMap, Matrix.toLinearMap₂'_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_apply]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [Pi.smul_apply, Matrix.of_apply, smul_eq_mul, mul_assoc]

/-- **The completed triangle map extends the minus triangle map.** On a pair of chains of `CF⁻`,
read in the completion, the completed triangle map is the minus triangle map. -/
@[simp]
theorem completedMinusTriangleMap_coe (p : T.alphaBeta.Generator →₀ (ZMod 2)[X])
    (q : T.betaGamma.Generator →₀ (ZMod 2)[X]) :
    T.completedMinusTriangleMap χ (fun x => (p x : (ZMod 2)⟦X⟧)) (fun y => (q y : (ZMod 2)⟦X⟧)) =
      fun w => (T.minusTriangleMap χ p q w : (ZMod 2)⟦X⟧) := by
  funext w
  rw [completedMinusTriangleMap_apply, minusTriangleMap_apply,
    Finsupp.sum_fintype _ _ fun _ => by simp, Polynomial.coe_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finsupp.sum_fintype _ _ fun _ => by simp, Polynomial.coe_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Polynomial.coe_mul, Polynomial.coe_mul]

/-- **The completed triangle map vanishes exactly when all coefficients of the minus triangle map
vanish**, that is, exactly when the minus triangle map does
(`TauCeti.HeegaardTripleRegionSystem.minusTriangleMap_eq_zero_iff`). -/
theorem completedMinusTriangleMap_eq_zero_iff :
    T.completedMinusTriangleMap χ = 0 ↔ ∀ x y w, T.minusTriangleCoefficient χ x y w = 0 := by
  rw [completedMinusTriangleMap, LinearEquiv.map_eq_zero_iff]
  simp only [← Matrix.ext_iff, funext_iff, Matrix.of_apply, Matrix.zero_apply, Pi.zero_apply,
    Polynomial.coe_eq_zero_iff]

/-- **Setting `U = 0` gives the hat triangle map.** When the counts are finite, the constant
coefficient of the component at `w` of the image of `(c, d)` under the completed triangle map is
the coefficient of `w` in the image, under the hat triangle map, of the chains of constant
coefficients of `c` and `d`. -/
theorem constantCoeff_completedMinusTriangleMap
    (hfin : ∀ x y w, (T.minusTriangleDomains χ x y w).Finite)
    (c : T.alphaBeta.Generator → (ZMod 2)⟦X⟧) (d : T.betaGamma.Generator → (ZMod 2)⟦X⟧)
    (w : T.alphaGamma.Generator) :
    constantCoeff (T.completedMinusTriangleMap χ c d w) =
      T.hatTriangleMap χ (Finsupp.equivFunOnFinite.symm fun x => constantCoeff (c x))
        (Finsupp.equivFunOnFinite.symm fun y => constantCoeff (d y)) w := by
  rw [completedMinusTriangleMap_apply, hatTriangleMap_apply,
    Finsupp.sum_fintype _ _ fun _ => by simp, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finsupp.sum_fintype _ _ fun _ => by simp, map_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [map_mul, map_mul, Polynomial.constantCoeff_coe,
    coeff_zero_minusTriangleCoefficient (hfin _ _ _), Finsupp.coe_equivFunOnFinite_symm,
    Finsupp.coe_equivFunOnFinite_symm]

/-! ### Gradings -/

variable {grAB : T.alphaBeta.Generator → ℚ} {grBC : T.betaGamma.Generator → ℚ}
  {grAC : T.alphaGamma.Generator → ℚ} {s : ℚ}

/-- **The terms of the minus triangle map are homogeneous.** If every counted triangle domain has
grading shift `s`, a term `U ^ j w` of the coefficient of the minus triangle map from `x ⊗ y` to
`w` has degree `gr(w) - 2 j = gr(x) + gr(y) + s`. -/
theorem sub_two_mul_eq_add_add_of_coeff_minusTriangleCoefficient_ne_zero
    (hΔ : ∀ x y w, ∀ E ∈ T.minusTriangleDomains χ x y w,
      T.gradingShift χ grAB grBC grAC x y w E = s)
    {x : T.alphaBeta.Generator} {y : T.betaGamma.Generator} {w : T.alphaGamma.Generator} {j : ℕ}
    (h : (T.minusTriangleCoefficient χ x y w).coeff j ≠ 0) :
    grAC w - 2 * j = grAB x + grBC y + s := by
  obtain ⟨E, hE, hj⟩ := exists_mem_minusTriangleDomains_of_coeff_minusTriangleCoefficient_ne_zero h
  have hs := hΔ x y w E hE
  rw [gradingShift_of_maslovIndex_eq_zero (mem_minusTriangleDomains_iff.mp hE).2.2] at hs
  have hjq : ∑ z, (E (T.basepoint z) : ℚ) = j := by exact_mod_cast hj
  linarith

/-- **The completed triangle map is homogeneous.** If every counted triangle domain has grading
shift `s`, the completed triangle map sends a completed chain `c` of degree `a` and a completed
chain `d` of degree `b` to a completed chain of degree `a + b + s`, where `U ^ k x` has degree
`gr(x) - 2 k` on each of the three diagrams. -/
theorem completedMinusTriangleMap_mem_completedMonomialGradedPiece
    (hΔ : ∀ x y w, ∀ E ∈ T.minusTriangleDomains χ x y w,
      T.gradingShift χ grAB grBC grAC x y w E = s)
    {a b : ℚ} {c : T.alphaBeta.Generator → (ZMod 2)⟦X⟧}
    (hc : c ∈ completedMonomialGradedPiece (ZMod 2) (fun x k => grAB x - 2 * k) a)
    {d : T.betaGamma.Generator → (ZMod 2)⟦X⟧}
    (hd : d ∈ completedMonomialGradedPiece (ZMod 2) (fun y k => grBC y - 2 * k) b) :
    T.completedMinusTriangleMap χ c d ∈
      completedMonomialGradedPiece (ZMod 2) (fun w k => grAC w - 2 * k) (a + b + s) := by
  rw [mem_completedMonomialGradedPiece_iff] at hc hd ⊢
  intro w n hn
  -- A nonzero coefficient of `U ^ n w` comes from terms `U ^ i` of `c x`, `U ^ l` of `d y` and
  -- `U ^ j` of the coefficient from `x ⊗ y` to `w`, with `n = i + l + j`.
  rw [completedMinusTriangleMap_apply, map_sum] at hn
  obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  rw [map_sum] at hx
  obtain ⟨y, -, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
  rw [coeff_mul] at hy
  obtain ⟨⟨m, j⟩, hmj, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
  rw [coeff_mul, Finset.sum_mul] at hm
  obtain ⟨⟨i, l⟩, hil, hil'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  rw [Finset.mem_antidiagonal] at hmj hil
  rw [Polynomial.coeff_coe] at hil'
  have hci := hc x i (left_ne_zero_of_mul (left_ne_zero_of_mul hil'))
  have hdl := hd y l (right_ne_zero_of_mul (left_ne_zero_of_mul hil'))
  have hj := sub_two_mul_eq_add_add_of_coeff_minusTriangleCoefficient_ne_zero hΔ
    (right_ne_zero_of_mul hil')
  rw [← hmj, ← hil]
  push_cast at hci hdl ⊢
  linarith

/-- The coefficients of the map `c ↦ F⁻(c, Θ)` against a polynomial chain `Θ` of `CF⁻(β, γ)`, in
the form of the hypothesis of
`TauCeti.completedMonomialComponent_add_apply_eq_apply_completedMonomialComponent`. -/
private theorem completedMinusTriangleMap_coe_apply_eq_finsum
    (Θ : T.betaGamma.Generator →₀ (ZMod 2)[X]) (c : T.alphaBeta.Generator → (ZMod 2)⟦X⟧)
    (w : T.alphaGamma.Generator) :
    T.completedMinusTriangleMap χ c (fun y => (Θ y : (ZMod 2)⟦X⟧)) w =
      ∑ᶠ x, ((∑ y, Θ y * T.minusTriangleCoefficient χ x y w : (ZMod 2)[X]) : (ZMod 2)⟦X⟧) *
        c x := by
  rw [completedMinusTriangleMap_apply, finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Polynomial.coe_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Polynomial.coe_mul]
  ring

/-- **The coefficients of `c ↦ F⁻(c, Θ)` are homogeneous.** If every counted triangle domain has
grading shift `s` and `Θ` is a polynomial chain of `CF⁻(β, γ)` of degree `b`, a term `U ^ j` of the
coefficient `∑ y, Θ y * F⁻(x, y)_w` of `w` in `F⁻(x, Θ)` satisfies
`gr(w) - 2 j = gr(x) + (b + s)`. -/
theorem sub_two_mul_eq_add_of_coeff_sum_mul_minusTriangleCoefficient_ne_zero
    (hΔ : ∀ x y w, ∀ E ∈ T.minusTriangleDomains χ x y w,
      T.gradingShift χ grAB grBC grAC x y w E = s)
    {b : ℚ} {Θ : T.betaGamma.Generator →₀ (ZMod 2)[X]}
    (hΘ : Θ ∈ monomialGradedPiece (ZMod 2) (fun y k => grBC y - 2 * k) b)
    {x : T.alphaBeta.Generator} {w : T.alphaGamma.Generator} {j : ℕ}
    (hj : (∑ y, Θ y * T.minusTriangleCoefficient χ x y w).coeff j ≠ 0) :
    grAC w - 2 * j = grAB x + (b + s) := by
  rw [mem_monomialGradedPiece_iff] at hΘ
  -- A term `U ^ j` of the coefficient comes from a term `U ^ i` of `Θ y` and a term `U ^ l` of the
  -- coefficient of the minus triangle map from `x ⊗ y` to `w`, with `j = i + l`.
  rw [Polynomial.finsetSum_coeff] at hj
  obtain ⟨y, -, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj
  rw [Polynomial.coeff_mul] at hy
  obtain ⟨⟨i, l⟩, hil, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
  rw [Finset.mem_antidiagonal] at hil
  have hΘi := hΘ y i (left_ne_zero_of_mul h)
  have hl := sub_two_mul_eq_add_add_of_coeff_minusTriangleCoefficient_ne_zero hΔ
    (right_ne_zero_of_mul h)
  rw [← hil]
  push_cast at hΘi ⊢
  linarith

/-- **Against a homogeneous chain, the completed triangle map commutes with components.** If
every counted triangle domain has grading shift `s` and `Θ` is a polynomial chain of `CF⁻(β, γ)` of
degree `b`, the degree-`(q + (b + s))` component of the image of `(c, Θ)` is the image of the
degree-`q` component of `c`, where `U ^ k x` has degree `gr(x) - 2 k` on each of the three
diagrams. -/
theorem completedMonomialComponent_add_completedMinusTriangleMap
    (hΔ : ∀ x y w, ∀ E ∈ T.minusTriangleDomains χ x y w,
      T.gradingShift χ grAB grBC grAC x y w E = s)
    {b : ℚ} {Θ : T.betaGamma.Generator →₀ (ZMod 2)[X]}
    (hΘ : Θ ∈ monomialGradedPiece (ZMod 2) (fun y k => grBC y - 2 * k) b) (q : ℚ)
    (c : T.alphaBeta.Generator → (ZMod 2)⟦X⟧) :
    completedMonomialComponent (ZMod 2) (fun w k => grAC w - 2 * k) (q + (b + s))
        (T.completedMinusTriangleMap χ c fun y => (Θ y : (ZMod 2)⟦X⟧)) =
      T.completedMinusTriangleMap χ
        (completedMonomialComponent (ZMod 2) (fun x k => grAB x - 2 * k) q c)
        fun y => (Θ y : (ZMod 2)⟦X⟧) := by
  refine completedMonomialComponent_add_apply_eq_apply_completedMonomialComponent
    (fun c => T.completedMinusTriangleMap χ c fun y => (Θ y : (ZMod 2)⟦X⟧))
    (fun x w => ∑ y, Θ y * T.minusTriangleCoefficient χ x y w) (fun _ => Set.toFinite _)
    (completedMinusTriangleMap_coe_apply_eq_finsum Θ) (fun x w k j hj => ?_) q c
  have h := sub_two_mul_eq_add_of_coeff_sum_mul_minusTriangleCoefficient_ne_zero hΔ hΘ hj
  push_cast
  linarith

end HeegaardTripleRegionSystem

end TauCeti
