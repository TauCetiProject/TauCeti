/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.Triple.Grading
public import TauCeti.LowDimTopology.Heegaard.Triple.PushOff.SmallTriangle
public import TauCeti.LowDimTopology.Heegaard.Triple.PushOff.TriangleMap
import Mathlib.Tactic.Linarith

/-!
# The triangle map of the push-off triple at `Θ` is a graded isomorphism

Let `(Σ, α, β, γ, z)` be the push-off triple `TauCeti.HeegaardRegionSystem.pushOffTriple` of a
pointed Heegaard diagram `H = (Σ, α, β, z)`: every `γⱼ` is a small push-off of `βⱼ` with a finger
back across `βⱼ`, so the generators of `(α, γ)` are copies `x'` of the generators `x` of `H`, and
`Θ` is the top generator of `(β, γ)`. Ozsváth and Szabó prove the isotopy invariance of `HF̂` by
showing that the triangle map `x ↦ F̂(x ⊗ Θ)` is an isomorphism `CF̂(α, β) → CF̂(α, γ)`. This file
proves that statement for the combinatorial counts of domains of
`TauCeti.LowDimTopology.Heegaard.Triple.TriangleMap`, together with its compatibility with the
Maslov gradings.

* **Isomorphism.** When `H` is weakly admissible and the pieces of the thin regions between the
  `β`- and the `γ`-curves are disks (`χ = 1` on them), the map `c ↦ F̂(c ⊗ Θ)` is bijective
  (`TauCeti.HeegaardRegionSystem.bijective_hatTriangleMap_pushOffTriple_pushOffTheta_zero`). It is
  triangular for an area filtration
  (`TauCeti.HeegaardRegionSystem.bijective_hatTriangleMap_pushOffTriple_iff`), and its diagonal
  coefficients, those of `x'` in `F̂(x ⊗ Θ)`, are `1`, counting the small triangle of `x`
  (`TauCeti.HeegaardRegionSystem.hatTriangleCoefficient_pushOffTriple_pushOffTheta_zero`).
* **Triangle domains with two common corners.** Two triangle domains of the push-off triple with
  corners `x`, `y`, `w` and `x`, `y`, `w'` differ by a domain of `(α, γ)` from `w'` to `w` plus a
  sum of thin annuli between the `β`- and the `γ`-curves
  (`exists_isAlphaGammaDomainBetween_of_isTriangleDomain_pushOffTriple`):
  the `β`-boundary of their difference is a sum of whole `β`-curves, and the thin annulus along
  `βⱼ` has boundary `βⱼ - γⱼ`
  (`pushOffTriple_betaBoundary_sum_smul_pushOffStrip_sub_pushOffBigon`).
* **Gradings.** Comparing with the small triangle, of Maslov index zero, this shows that for
  Maslov gradings `gr` of `(β, γ)` and of `(α, γ)` every triangle domain `E` with corners `x`, `Θ`,
  `w` has `μ(E) - 2 n_z(E) = gr(x') - gr(w)`
  (`maslovIndex_sub_two_mul_eq_of_isTriangleDomain_pushOffTriple`). So
  every term `w` of `F̂(x ⊗ Θ)` has the grading of `x'`
  (`eq_of_hatTriangleCoefficient_pushOffTriple_pushOffTheta_zero_ne_zero`):
  the map `c ↦ F̂(c ⊗ Θ)` is homogeneous of degree zero for the grading `x ↦ gr(x')` of the
  generators of `(α, β)`.

As in `TauCeti.LowDimTopology.Heegaard.Triple.TriangleMap`, these are statements about counts of
domains, not of holomorphic triangles. The chain map property of the triangle map, which needs the
counts of the ends of one-dimensional moduli spaces of holomorphic triangles, is not treated here.

## Main results

In the namespace `TauCeti.HeegaardRegionSystem`:

* `bijective_hatTriangleMap_pushOffTriple_pushOffTheta_zero`: the hat triangle map of the push-off
  triple at `Θ` is an isomorphism.
* `exists_isAlphaGammaDomainBetween_of_isTriangleDomain_pushOffTriple`: two triangle domains with
  the same corners `x` and `y` differ by a domain of `(α, γ)` up to thin annuli.
* `maslovIndex_sub_two_mul_eq_of_isTriangleDomain_pushOffTriple`: the Maslov index and basepoint
  multiplicity of a triangle domain at `Θ` are fixed by the gradings of its corners.
* `eq_of_hatTriangleCoefficient_pushOffTriple_pushOffTheta_zero_ne_zero`: the hat triangle map at
  `Θ` sends `x` to terms of the grading of `x'`.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. **159** (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §9 (the triple in which `γ` is a small
  isotopic translate of `β`, and the proof that its triangle map at `Θ` is an isomorphism).
-/

public section

open Finsupp

namespace TauCeti

namespace HeegaardRegionSystem

universe u v w

variable {n : ℕ} {Point : Type u} {Region : Type v} {Basepoint : Type w}
  {H : HeegaardRegionSystem n Point Region Basepoint} {p : Fin n → Point}
  {hp : ∀ j, H.beta (p j) = j}

/-- The copy `x'` of a generator `x` of `(α, β)`, as a generator of `(α, γ)`, has the copies of the
points of `x`. -/
private theorem point_pushOffAlphaGammaGeneratorEquiv_symm_pushOffAlphaBetaGeneratorEquiv
    (x : (H.pushOffTriple p hp).alphaBeta.Generator) :
    (H.pushOffTriple p hp).alphaGamma.point
        (pushOffAlphaGammaGeneratorEquiv.symm (pushOffAlphaBetaGeneratorEquiv x)) =
      (H.pushOffTriple p hp).alphaBeta.point x :=
  funext fun i => (point_pushOffAlphaGammaGeneratorEquiv_symm _ i).trans
    (point_pushOffAlphaBetaGeneratorEquiv x i)

/-! ### The isomorphism -/

section Isomorphism

variable [Fintype Point] [Fintype Region]

/-- **The hat triangle map of the push-off triple at `Θ` is an isomorphism.** For a weakly
admissible `H` whose thin-region pieces are disks (`χ = 1` on them), the map `c ↦ F̂(c ⊗ Θ)` from
the chains of `(α, β)` to those of `(α, γ)` is bijective: it is triangular for an area filtration
of the generators, and its diagonal coefficients, those of `x'` in `F̂(x ⊗ Θ)`, are `1`. -/
theorem bijective_hatTriangleMap_pushOffTriple_pushOffTheta_zero (hH : H.WeaklyAdmissible)
    {χ : Region ⊕ (Point ⊕ Fin n × Fin 2) → ℤ} (hχ : ∀ q, χ (.inr (.inl q)) = 1) :
    Function.Bijective fun c =>
      (H.pushOffTriple p hp).hatTriangleMap χ c (single (H.pushOffTheta p hp 0) 1) :=
  (bijective_hatTriangleMap_pushOffTriple_iff hH χ _).2 fun x => by
    rw [hatTriangleCoefficient_pushOffTriple_pushOffTheta_zero hH hχ
      (point_pushOffAlphaGammaGeneratorEquiv_symm_pushOffAlphaBetaGeneratorEquiv x)]
    exact one_ne_zero

end Isomorphism

/-! ### Triangle domains with two common corners -/

section Domain

variable {x : (H.pushOffTriple p hp).alphaBeta.Generator}
  {y : (H.pushOffTriple p hp).betaGamma.Generator}
  {w w' : (H.pushOffTriple p hp).alphaGamma.Generator} {E E' : Region ⊕ (Point ⊕ Fin n × Fin 2) → ℤ}

/-- **Triangle domains with the same corners `x` and `y`.** If `E` and `E'` are triangle domains of
the push-off triple with corners `x`, `y`, `w` and `x`, `y`, `w'`, then `E - E'` is a domain `D` of
`(α, γ)` from `w'` to `w` plus a sum of thin annuli between the `β`- and the `γ`-curves, a periodic
domain of `(β, γ)`. -/
theorem exists_isAlphaGammaDomainBetween_of_isTriangleDomain_pushOffTriple
    (hE : (H.pushOffTriple p hp).IsTriangleDomain x y w E)
    (hE' : (H.pushOffTriple p hp).IsTriangleDomain x y w' E') :
    ∃ D, (H.pushOffTriple p hp).IsAlphaGammaDomainBetween w' w D ∧
      E - (E' + D) ∈ (H.pushOffTriple p hp).betaGammaPeriodicDomains := by
  -- The `β`-boundary of `E - E'` is a sum `∑ⱼ bⱼ βⱼ` of whole curves; adding `bⱼ` copies of the
  -- thin annulus along `βⱼ`, whose boundary is `βⱼ - γⱼ`, removes it.
  obtain ⟨hEα, hEβ, hEγ⟩ := HeegaardTripleRegionSystem.isTriangleDomain_iff.1 hE
  obtain ⟨hE'α, hE'β, hE'γ⟩ := HeegaardTripleRegionSystem.isTriangleDomain_iff.1 hE'
  obtain ⟨b, hb⟩ := (HeegaardTripleRegionSystem.betaArcBoundary_eq_zero_iff _ _).1
    (show (H.pushOffTriple p hp).betaArcBoundary
        ((H.pushOffTriple p hp).betaBoundary (E - E')) = 0 by
      rw [map_sub, map_sub, hEβ, hE'β, sub_self])
  have hA : ∑ j, b j • (H.pushOffStrip j - pushOffBigon Point Region j) ∈
      (H.pushOffTriple p hp).betaGammaPeriodicDomains :=
    sum_mem fun j _ => zsmul_mem (pushOffStrip_sub_pushOffBigon_mem_betaGammaPeriodicDomains j) _
  obtain ⟨-, hAα, -, hAγ⟩ := HeegaardTripleRegionSystem.mem_betaGammaPeriodicDomains_iff.1 hA
  refine ⟨E - E' + ∑ j, b j • (H.pushOffStrip j - pushOffBigon Point Region j),
    HeegaardTripleRegionSystem.isAlphaGammaDomainBetween_iff.2 ⟨?_, funext fun y => ?_, ?_⟩, ?_⟩
  · rw [map_add, hAα, add_zero, map_sub, map_sub, hEα, hE'α]
    ext (q | q) <;> simp
  · rw [map_add, Pi.add_apply, hb y,
      pushOffTriple_betaBoundary_sum_smul_pushOffStrip_sub_pushOffBigon]
    rcases y with q | q <;> simp
  · rw [map_add, map_add, hAγ, add_zero, map_sub, map_sub, hEγ, hE'γ]
    ext (q | q) <;> simp [neg_add_eq_sub]
  · convert neg_mem hA using 1
    abel

end Domain

/-! ### Gradings -/

section Grading

variable [Fintype Point] [Fintype Region] [Fintype Basepoint]
  {χ : Region ⊕ (Point ⊕ Fin n × Fin 2) → ℤ}
  {grBC : (H.pushOffTriple p hp).betaGamma.Generator → ℚ}
  {grAC : (H.pushOffTriple p hp).alphaGamma.Generator → ℚ}
  {x : (H.pushOffTriple p hp).alphaBeta.Generator} {w : (H.pushOffTriple p hp).alphaGamma.Generator}
  {E : Region ⊕ (Point ⊕ Fin n × Fin 2) → ℤ}

/-- **The Maslov index of a triangle domain at `Θ`.** For Maslov gradings `gr` of `(β, γ)` and of
`(α, γ)`, when the pieces of the thin regions are disks (`χ = 1` on them), every triangle domain `E`
of the push-off triple with corners `x`, `Θ`, `w` has `μ(E) - 2 n_z(E) = gr(x') - gr(w)`, where `x'`
is the copy of `x`. -/
theorem maslovIndex_sub_two_mul_eq_of_isTriangleDomain_pushOffTriple
    (hBC : (H.pushOffTriple p hp).IsBetaGammaMaslovGrading χ grBC)
    (hAC : (H.pushOffTriple p hp).IsAlphaGammaMaslovGrading χ grAC)
    (hχ : ∀ q, χ (.inr (.inl q)) = 1)
    (hE : (H.pushOffTriple p hp).IsTriangleDomain x (H.pushOffTheta p hp 0) w E) :
    (H.pushOffTriple p hp).maslovIndex χ x w E - 2 * ∑ z, (E (.inl (H.basepoint z)) : ℚ) =
      grAC (pushOffAlphaGammaGeneratorEquiv.symm (pushOffAlphaBetaGeneratorEquiv x)) - grAC w := by
  have hx' := point_pushOffAlphaGammaGeneratorEquiv_symm_pushOffAlphaBetaGeneratorEquiv x
  have hS := isTriangleDomain_pushOffSmallTriangle hx'
  obtain ⟨D, hD, hP⟩ := exists_isAlphaGammaDomainBetween_of_isTriangleDomain_pushOffTriple hE hS
  -- `E` is the small triangle `S` of `x`, juxtaposed with the domain `D` of `(α, γ)` at its corner
  -- `x'`, plus a periodic domain `P` of `(β, γ)`; neither changes the grading shift, computed here
  -- with the zero function on the generators of `(α, β)`.
  have hE' : E = H.pushOffSmallTriangle x + D + (0 + (E - (H.pushOffSmallTriangle x + D)) + 0) := by
    abel
  have hshift := congrArg ((H.pushOffTriple p hp).gradingShift χ 0 grBC grAC x
    (H.pushOffTheta p hp 0) w) hE'
  rw [HeegaardTripleRegionSystem.gradingShift_add_of_mem_triplyPeriodicDomains
      (HeegaardTripleRegionSystem.doublyPeriodicDomains_le_triplyPeriodicDomains
        (HeegaardTripleRegionSystem.betaGammaPeriodicDomains_le_doublyPeriodicDomains
          (by simpa using hP))),
    (hS.add_isAlphaGammaDomainBetween hD).periodicMaslovIndex_add_add_eq χ
      (zero_mem _) hP (zero_mem _), hBC.eulerMeasure_add_two_mul_eq_zero hP (H.pushOffTheta p hp 0),
    hS.gradingShift_add hAC hD, HeegaardTripleRegionSystem.gradingShift_def,
    HeegaardTripleRegionSystem.gradingShift_def, maslovIndex_pushOffSmallTriangle hχ hx'] at hshift
  simp only [map_zero, mul_zero, add_zero, pushOffTriple_basepoint,
    pushOffSmallTriangle_inl, Int.cast_zero, Finset.sum_const_zero, Pi.zero_apply] at hshift
  linarith

/-- **The hat triangle map at `Θ` preserves the grading of the copy.** For Maslov gradings `gr` of
`(β, γ)` and of `(α, γ)`, when the pieces of the thin regions are disks (`χ = 1` on them), every
term `w` of `F̂(x ⊗ Θ)` has the grading `gr(w) = gr(x')` of the copy `x'` of `x`. -/
theorem eq_of_hatTriangleCoefficient_pushOffTriple_pushOffTheta_zero_ne_zero
    (hBC : (H.pushOffTriple p hp).IsBetaGammaMaslovGrading χ grBC)
    (hAC : (H.pushOffTriple p hp).IsAlphaGammaMaslovGrading χ grAC)
    (hχ : ∀ q, χ (.inr (.inl q)) = 1)
    (h : (H.pushOffTriple p hp).hatTriangleCoefficient χ x (H.pushOffTheta p hp 0) w ≠ 0) :
    grAC w = grAC (pushOffAlphaGammaGeneratorEquiv.symm (pushOffAlphaBetaGeneratorEquiv x)) := by
  obtain ⟨E, hE⟩ :=
    HeegaardTripleRegionSystem.nonempty_hatTriangleDomains_of_hatTriangleCoefficient_ne_zero h
  obtain ⟨hE, hz, -, hμ⟩ := HeegaardTripleRegionSystem.mem_hatTriangleDomains_iff.1 hE
  have hz' (z : Basepoint) : E (.inl (H.basepoint z)) = 0 := by simpa using hz z
  have := maslovIndex_sub_two_mul_eq_of_isTriangleDomain_pushOffTriple hBC hAC hχ hE
  simp only [hμ, hz', Int.cast_zero, Finset.sum_const_zero, mul_zero, sub_zero] at this
  linarith

end Grading

end HeegaardRegionSystem

end TauCeti
