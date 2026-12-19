/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.Triple.Completed
import TauCeti.LinearAlgebra.Matrix.Polynomial.Homogeneous
import TauCeti.RingTheory.PowerSeries.Matrix.Basic

/-!
# Minus triangle maps are bijective exactly when their hat reductions are

Let `T` be a pointed Heegaard triple and `Θ` a chain of `CF⁻(β, γ)`. Continuation maps of Heegaard
Floer homology are triangle maps `x ↦ F(x ⊗ Θ)` against a cycle `Θ`, such as the top generator of
the push-off triple of a diagram, and the first step in showing that such a map is an isomorphism
is to show that it is bijective on chains. This file reduces that question for the minus flavours
to the hat flavour: setting `U = 0` turns the minus triangle map into the hat triangle map
(`TauCeti.HeegaardTripleRegionSystem.mapRange_constantCoeff_minusTriangleMap`), and the map
against `Θ` is bijective exactly when its reduction against the constant coefficients `Θ₀` of `Θ`
is. This is Nakayama's lemma for the free modules on the finitely many generators.

* **Completed chains.** Over `𝔽₂⟦U⟧` no further hypothesis is needed: the completed triangle map
  `c ↦ F⁻(c, Θ)` (`TauCeti.HeegaardTripleRegionSystem.completedMinusTriangleMap`) is bijective
  exactly when `c ↦ F̂(c, Θ₀)` is
  (`TauCeti.HeegaardTripleRegionSystem.bijective_completedMinusTriangleMap_iff`), since a square
  matrix over `𝔽₂⟦U⟧` is invertible when its constant coefficients are.
* **Polynomial chains.** Over `𝔽₂[U]` the grading is needed: multiplication by `1 + U` reduces to
  the identity but is not surjective. If every counted triangle domain has the same grading shift
  `s` and `Θ` is homogeneous, the map `c ↦ F⁻(c, Θ)` is homogeneous, with `U` lowering degrees by
  two, and then it is bijective exactly when `c ↦ F̂(c, Θ₀)` is
  (`TauCeti.HeegaardTripleRegionSystem.bijective_minusTriangleMap_iff`).

These are statements about the maps on chains; that the triangle maps are chain maps is not
formalized here.

## Main results

* `TauCeti.HeegaardTripleRegionSystem.bijective_completedMinusTriangleMap_iff`: the completed
  triangle map against `Θ` is bijective exactly when the hat triangle map against `Θ₀` is.
* `TauCeti.HeegaardTripleRegionSystem.bijective_minusTriangleMap_iff`: against a homogeneous `Θ`,
  the minus triangle map is bijective exactly when the hat triangle map against `Θ₀` is.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. **159** (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §9 (the triangle map at the top
  generator of a push-off is an isomorphism, for every flavour).
* P. Ozsváth, A. Stipsicz, Z. Szabó, *Grid Homology for Knots and Links*, AMS Mathematical Surveys
  and Monographs 208, 2015, Appendix A (graded modules over `𝔽[U]` and Nakayama's lemma for them).
-/

public section

open PowerSeries
open scoped Matrix Polynomial

namespace TauCeti

namespace HeegaardTripleRegionSystem

variable {n : ℕ} {PointAB PointBC PointAC Region Basepoint : Type*}
  {T : HeegaardTripleRegionSystem n PointAB PointBC PointAC Region Basepoint}
  [Fintype PointAB] [Fintype PointBC] [Fintype PointAC] [Fintype Region] [Fintype Basepoint]
  {χ : Region → ℤ}

/-- A map between finitely supported functions on finite types is bijective exactly when a matrix
computing it on coordinates acts bijectively. -/
private theorem bijective_iff_bijective_mulVec {σ τ S : Type*} [Fintype σ] [Finite τ] [Semiring S]
    {F : (σ →₀ S) → τ →₀ S} {M : Matrix τ σ S}
    (hF : ∀ v w, F (Finsupp.equivFunOnFinite.symm v) w = (M *ᵥ v) w) :
    Function.Bijective F ↔ Function.Bijective M.mulVec := by
  have h : F = Finsupp.equivFunOnFinite.symm ∘ M.mulVec ∘ Finsupp.equivFunOnFinite := by
    funext c
    ext w
    simpa using hF (Finsupp.equivFunOnFinite c) w
  rw [h, Equiv.comp_bijective, Equiv.bijective_comp]

/-- **The completed triangle map is bijective exactly when its hat reduction is.** When the counts
are finite, for every completed chain `Θ` of `CF⁻(β, γ)`, the completed triangle map
`c ↦ F⁻(c, Θ)` on the completed chains over `𝔽₂⟦U⟧` is bijective exactly when the hat triangle
map `c ↦ F̂(c, Θ₀)` is, where `Θ₀` is the chain of constant coefficients of `Θ`. -/
theorem bijective_completedMinusTriangleMap_iff
    (hfin : ∀ x y w, (T.minusTriangleDomains χ x y w).Finite)
    (Θ : T.betaGamma.Generator → (ZMod 2)⟦X⟧) :
    Function.Bijective (fun c => T.completedMinusTriangleMap χ c Θ) ↔
      Function.Bijective fun c => T.hatTriangleMap χ c
        (Finsupp.equivFunOnFinite.symm fun y => constantCoeff (Θ y)) := by
  classical
  -- The map `c ↦ F⁻(c, Θ)` is multiplication by the matrix `M` of the coefficients
  -- `∑ y, Θ y * F⁻(x, y)_w`, and the hat map is multiplication by its constant coefficients.
  set M : Matrix T.alphaGamma.Generator T.alphaBeta.Generator (ZMod 2)⟦X⟧ :=
    Matrix.of fun w x => ∑ y, Θ y * (T.minusTriangleCoefficient χ x y w : (ZMod 2)⟦X⟧) with hM
  have hF : (fun c => T.completedMinusTriangleMap χ c Θ) = M.mulVec := by
    funext c w
    rw [completedMinusTriangleMap_apply, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hM, Matrix.of_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    ring
  have hG : ∀ v w, T.hatTriangleMap χ (Finsupp.equivFunOnFinite.symm v)
      (Finsupp.equivFunOnFinite.symm fun y => constantCoeff (Θ y)) w =
        (M.map constantCoeff *ᵥ v) w := by
    intro v w
    have h := constantCoeff_completedMinusTriangleMap hfin (fun x => C (v x)) Θ w
    rw [congrFun (congrFun hF _) w, RingHom.map_mulVec] at h
    simpa [Function.comp_def] using h.symm
  rw [hF, PowerSeries.bijective_mulVec_iff_bijective_mulVec_map_constantCoeff,
    bijective_iff_bijective_mulVec hG]

variable {grAB : T.alphaBeta.Generator → ℚ} {grBC : T.betaGamma.Generator → ℚ}
  {grAC : T.alphaGamma.Generator → ℚ} {s : ℚ}

/-- **Against a homogeneous chain, the minus triangle map is bijective exactly when its hat
reduction is.** Suppose the counts are finite and every counted triangle domain has grading shift
`s`, for gradings of the three diagrams in which `U` lowers degrees by two, and let `Θ` be a
homogeneous polynomial chain of `CF⁻(β, γ)`. Then the minus triangle map `c ↦ F⁻(c, Θ)` on the
free `𝔽₂[U]`-modules on generators is bijective exactly when the hat triangle map `c ↦ F̂(c, Θ₀)`
is, where `Θ₀` is the chain of constant coefficients of `Θ`. -/
theorem bijective_minusTriangleMap_iff
    (hfin : ∀ x y w, (T.minusTriangleDomains χ x y w).Finite)
    (hΔ : ∀ x y w, ∀ E ∈ T.minusTriangleDomains χ x y w,
      T.gradingShift χ grAB grBC grAC x y w E = s)
    {b : ℚ} {Θ : T.betaGamma.Generator →₀ (ZMod 2)[X]}
    (hΘ : Θ ∈ monomialGradedPiece (ZMod 2) (fun y k => grBC y - 2 * k) b) :
    Function.Bijective (fun c => T.minusTriangleMap χ c Θ) ↔
      Function.Bijective fun c => T.hatTriangleMap χ c
        (Finsupp.mapRange Polynomial.constantCoeff (map_zero _) Θ) := by
  classical
  -- The map `c ↦ F⁻(c, Θ)` is multiplication by the matrix `M` of the coefficients
  -- `∑ y, Θ y * F⁻(x, y)_w`, and the hat map is multiplication by its constant coefficients.
  set M : Matrix T.alphaGamma.Generator T.alphaBeta.Generator (ZMod 2)[X] :=
    Matrix.of fun w x => ∑ y, Θ y * T.minusTriangleCoefficient χ x y w with hM
  have hF : ∀ v w, T.minusTriangleMap χ (Finsupp.equivFunOnFinite.symm v) Θ w = (M *ᵥ v) w := by
    intro v w
    rw [minusTriangleMap_apply, Finsupp.sum_fintype _ _ fun _ => by simp, Matrix.mulVec,
      dotProduct]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finsupp.sum_fintype _ _ fun _ => by simp, hM, Matrix.of_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finsupp.coe_equivFunOnFinite_symm]
    ring
  have hG : ∀ v w, T.hatTriangleMap χ (Finsupp.equivFunOnFinite.symm v)
      (Finsupp.mapRange Polynomial.constantCoeff (map_zero _) Θ) w =
        (M.map Polynomial.constantCoeff *ᵥ v) w := by
    intro v w
    have hv : Finsupp.mapRange Polynomial.constantCoeff (map_zero _)
        (Finsupp.equivFunOnFinite.symm fun x => Polynomial.C (v x)) =
          Finsupp.equivFunOnFinite.symm v := by
      ext x
      simp
    have h := DFunLike.congr_fun (mapRange_constantCoeff_minusTriangleMap hfin
      (Finsupp.equivFunOnFinite.symm fun x => Polynomial.C (v x)) Θ) w
    rw [hv, Finsupp.mapRange_apply, hF, RingHom.map_mulVec] at h
    simpa [Function.comp_def] using h.symm
  rw [bijective_iff_bijective_mulVec hF, bijective_iff_bijective_mulVec hG,
    Matrix.bijective_mulVec_iff_bijective_mulVec_map_constantCoeff_of_coeff_ne_zero
      (two_ne_zero : (2 : ℚ) ≠ 0) grAC fun x => grAB x + (b + s)]
  -- The coefficients of `M` are homogeneous, `U` lowering degrees by two.
  intro w x k hk
  have h := sub_two_mul_eq_add_of_coeff_sum_mul_minusTriangleCoefficient_ne_zero hΔ hΘ hk
  rw [nsmul_eq_mul]
  linarith

end HeegaardTripleRegionSystem

end TauCeti
