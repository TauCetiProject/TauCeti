/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.AreaFiltration
public import TauCeti.LowDimTopology.Heegaard.Triple.PushOff.Basic
public import TauCeti.LowDimTopology.Heegaard.Triple.TriangleMap
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Determinant
import TauCeti.LinearAlgebra.Basis.Triangular

/-!
# The triangle map of the push-off triple is filtered by area

Let `(Σ, α, β, γ, z)` be the push-off triple `TauCeti.HeegaardRegionSystem.pushOffTriple` of a
pointed Heegaard diagram `H = (Σ, α, β, z)`: every `γⱼ` is a small push-off of `βⱼ` with a finger
back across `βⱼ`, so the generators of `(α, γ)` are copies `w'` of the generators `w` of `H`.
Ozsváth and Szabó show that the triangle map `x ↦ F̂(x ⊗ Θ)` at the top generator `Θ` of `(β, γ)`
is an isomorphism `CF̂(α, β) → CF̂(α, γ)` by proving that it is `x ↦ x' + (lower order terms)` for
the filtration of the generators by the area of an area form vanishing on the periodic domains.
This file proves the filtration half of that statement, for the combinatorial counts of domains
of `TauCeti.LowDimTopology.Heegaard.Triple.TriangleMap`.

* **Restriction.** The restriction of a triangle domain with corners `x`, `y`, `w'` to the regions
  of `H` is a domain of `H` from `x` to `w`, for every generator `y` of `(β, γ)`
  (`TauCeti.HeegaardRegionSystem.isDomainBetween_comp_inl_of_isTriangleDomain_pushOffTriple`): its
  `α`-boundary is that of the triangle domain, read on both copies of every point, and its
  `β`-boundary collects the multiplicities of `βⱼ` and `γⱼ` in the boundary of the triangle domain.
  This is the counterpart of the restriction of triply periodic domains
  (`comp_inl_mem_periodicDomains_of_mem_triplyPeriodicDomains_pushOffTriple`).
* **The area filtration.** When `H` is weakly admissible its generators carry areas `𝒜`, those of
  a strictly positive area form vanishing on the periodic domains
  (`TauCeti.HeegaardRegionSystem.WeaklyAdmissible.exists_lt_of_isDomainBetween`). A domain counted
  by the hat triangle map from `x ⊗ y` to `w'` restricts to a nonnegative domain of `H` from `x` to
  `w` avoiding the basepoints. It is zero only when `w = x`, and otherwise has positive area. So
  every term of `F̂(x ⊗ y)` other than `x'` has strictly smaller area than `x`
  (`TauCeti.HeegaardRegionSystem.exists_forall_lt_of_hatTriangleCoefficient_pushOffTriple_ne_zero`).
* **Isomorphism.** Hence for every generator `y` of `(β, γ)` the map `c ↦ F̂(c ⊗ y)` is triangular
  with respect to the area filtration, and it is bijective exactly when every diagonal coefficient,
  that of `x'` in `F̂(x ⊗ y)`, is nonzero
  (`TauCeti.HeegaardRegionSystem.bijective_hatTriangleMap_pushOffTriple_iff`). For `y = Θ` the
  diagonal domains are the triangle domains from `x ⊗ Θ` to `x'`. Ozsváth and Szabó show that
  for weakly admissible `H` the small triangle is the only one counted
  (`TauCeti.LowDimTopology.Heegaard.Triple.PushOff.SmallTriangle`), so that the map at `Θ` is an
  isomorphism (`TauCeti.LowDimTopology.Heegaard.Triple.PushOff.Isomorphism`).

As in `TauCeti.LowDimTopology.Heegaard.Triple.TriangleMap`, these are statements about counts of
domains, not of holomorphic triangles.

## Main results

In the namespace `TauCeti.HeegaardRegionSystem`:

* `isDomainBetween_comp_inl_of_isTriangleDomain_pushOffTriple`: triangle domains of the push-off
  triple restrict to domains of `H`.
* `exists_forall_lt_of_hatTriangleCoefficient_pushOffTriple_ne_zero`: the hat triangle map of the
  push-off triple at any generator of `(β, γ)` lowers the area filtration off the diagonal.
* `bijective_hatTriangleMap_pushOffTriple_iff`: it is bijective exactly when its diagonal
  coefficients are nonzero.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. **159** (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §9 (the triple in which `γ` is a small
  isotopic translate of `β`, and the proof that its triangle map at `Θ` is an isomorphism, being
  `x ↦ x'` plus terms of smaller area).
-/

public section

open Finsupp

namespace TauCeti

namespace HeegaardRegionSystem

universe u v w

variable {n : ℕ} {Point : Type u} {Region : Type v} {Basepoint : Type w}
  {H : HeegaardRegionSystem n Point Region Basepoint} {p : Fin n → Point}
  {hp : ∀ j, H.beta (p j) = j}

/-! ### Restriction of triangle domains -/

section Restriction

/-- The first and the second point near `q` are `q` and its copy `q'`, in some order, so a pair of
functions of the points of `α ∩ β` and of `α ∩ γ` takes the sum of its values at `q` on them. -/
private theorem sumElim_pushOffAlphaFirst_add_sumElim_pushOffAlphaSecond (f g : Point → ℤ)
    (q : Point) :
    Sum.elim f g (H.pushOffAlphaFirst q) + Sum.elim f g (H.pushOffAlphaSecond q) = f q + g q := by
  by_cases hq : H.IsPositiveCrossing q
  · simp [pushOffAlphaFirst_of_isPositiveCrossing hq, pushOffAlphaSecond_of_isPositiveCrossing hq]
  · simp [pushOffAlphaFirst_of_not_isPositiveCrossing hq,
      pushOffAlphaSecond_of_not_isPositiveCrossing hq, add_comm]

variable {D : Region ⊕ (Point ⊕ Fin n × Fin 2) → ℤ}

/-- The `α`-arc leaving the second point near `q` separates two regions of `H`, so on it the
`α`-boundary of a domain of the push-off triple is that of its restriction to the regions of `H`
on the arc of `H` starting at `q`. -/
private theorem pushOffTriple_alphaBoundary_pushOffAlphaSecond (q : Point) :
    (H.pushOffTriple p hp).alphaBoundary D (H.pushOffAlphaSecond q) =
      H.alphaBoundary (D ∘ Sum.inl) q := by
  simp

/-- The `β`-arc starting at a point `q` of `α ∩ β` and the `γ`-arc starting at its copy `q'` bound
the piece of the thin region starting at `q`, so the sum of the `β`- and `γ`-boundaries of a domain
of the push-off triple on them is the `β`-boundary of its restriction to the regions of `H` on the
arc of `H` starting at `q`. -/
private theorem pushOffTriple_betaBoundary_inl_add_gammaBoundary_inr (q : Point) :
    (H.pushOffTriple p hp).betaBoundary D (.inl q) +
        (H.pushOffTriple p hp).gammaBoundary D (.inr q) =
      H.betaBoundary (D ∘ Sum.inl) q := by
  simp only [HeegaardTripleRegionSystem.betaBoundary_apply,
    HeegaardTripleRegionSystem.gammaBoundary_apply, pushOffTriple_betaLeft_inl,
    pushOffTriple_betaRight_inl, pushOffTriple_gammaLeft_inr, pushOffTriple_gammaRight_inr,
    betaBoundary_apply, Function.comp_apply]
  abel

/-- The same for the `β`-arc ending at `q` and the `γ`-arc ending at `q'`, which bound the piece of
the thin region ending at `q`: together they give the `β`-boundary of the restriction on the arc of
`H` ending at `q`. -/
private theorem pushOffTriple_betaBoundary_symm_inl_add_gammaBoundary_symm_inr (q : Point) :
    (H.pushOffTriple p hp).betaBoundary D ((H.pushOffBetaNext p hp).symm (.inl q)) +
        (H.pushOffTriple p hp).gammaBoundary D ((H.pushOffGammaNext p hp).symm (.inr q)) =
      H.betaBoundary (D ∘ Sum.inl) (H.betaNext.symm q) := by
  simp only [HeegaardTripleRegionSystem.betaBoundary_apply,
    HeegaardTripleRegionSystem.gammaBoundary_apply, pushOffTriple_betaLeft_betaNext_symm_inl,
    pushOffTriple_betaRight_betaNext_symm_inl, pushOffTriple_gammaLeft_gammaNext_symm_inr,
    pushOffTriple_gammaRight_gammaNext_symm_inr, betaBoundary_apply, Function.comp_apply]
  abel

/-- **Restriction of triangle domains to the regions of `H`.** A triangle domain of the push-off
triple with corners `x`, `y` and `w'`, for any generator `y` of `(β, γ)`, restricts to a domain of
`H` from `x` to `w`. Its `α`-boundary is that of the triangle domain, read on both copies of every
point, and its `β`-boundary along `βⱼ` collects the multiplicities of `βⱼ` and `γⱼ` in the boundary
of the triangle domain, so the corners `y` on `β ∩ γ` cancel. -/
theorem isDomainBetween_comp_inl_of_isTriangleDomain_pushOffTriple
    {x : (H.pushOffTriple p hp).alphaBeta.Generator}
    {y : (H.pushOffTriple p hp).betaGamma.Generator}
    {w : (H.pushOffTriple p hp).alphaGamma.Generator}
    (hD : (H.pushOffTriple p hp).IsTriangleDomain x y w D) :
    H.IsDomainBetween (pushOffAlphaBetaGeneratorEquiv x) (pushOffAlphaGammaGeneratorEquiv w)
      (D ∘ Sum.inl) := by
  obtain ⟨hα, hβ, hγ⟩ := HeegaardTripleRegionSystem.isTriangleDomain_iff.mp hD
  refine isDomainBetween_iff.mpr ⟨funext fun q => ?_, funext fun q => ?_⟩
  · -- The corners on the two copies of `q` are read on the `α`-arcs entering and leaving them.
    have h₁ := congrFun hα (H.pushOffAlphaFirst q)
    have h₂ := congrFun hα (H.pushOffAlphaSecond q)
    simp only [HeegaardTripleRegionSystem.alphaArcBoundary_apply, pushOffTriple_alphaNext,
      pushOffAlphaNext_symm_pushOffAlphaFirst, pushOffAlphaNext_symm_pushOffAlphaSecond,
      pushOffTriple_alphaBoundary_pushOffAlphaSecond] at h₁ h₂
    have h := sumElim_pushOffAlphaFirst_add_sumElim_pushOffAlphaSecond (H := H)
      (-(H.pushOffTriple p hp).alphaBeta.generatorChain x)
      ((H.pushOffTriple p hp).alphaGamma.generatorChain w) q
    simp only [alphaArcBoundary_apply, generatorChain_pushOffAlphaBetaGeneratorEquiv,
      generatorChain_pushOffAlphaGammaGeneratorEquiv, Pi.sub_apply]
    simp only [Pi.neg_apply] at h
    linarith
  · -- The corners on `βⱼ` and on `γⱼ` are read on the arcs ending at `q` and at `q'`.
    have h₁ := congrFun hβ (.inl q)
    have h₂ := congrFun hγ (.inr q)
    simp only [HeegaardTripleRegionSystem.betaArcBoundary_apply,
      HeegaardTripleRegionSystem.gammaArcBoundary_apply, pushOffTriple_betaNext,
      pushOffTriple_gammaNext, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply] at h₁ h₂
    have h₃ := pushOffTriple_betaBoundary_inl_add_gammaBoundary_inr (D := D) (hp := hp) q
    have h₄ := pushOffTriple_betaBoundary_symm_inl_add_gammaBoundary_symm_inr (D := D) (hp := hp) q
    simp only [betaArcBoundary_apply, generatorChain_pushOffAlphaBetaGeneratorEquiv,
      generatorChain_pushOffAlphaGammaGeneratorEquiv, Pi.sub_apply]
    linarith

end Restriction

/-! ### The area filtration -/

section Filtration

variable [Fintype Point] [Fintype Region]

/-- **The hat triangle map of the push-off triple is filtered by area.** When `H` is weakly
admissible, its generators carry areas `𝒜` such that, for every generator `y` of `(β, γ)`, each
term `w'` of the image `F̂(x ⊗ y)` other than `x'` has `𝒜 w < 𝒜 x`: a counted triangle domain
restricts to a nonnegative domain of `H` from `x` to `w` avoiding the basepoints
(`isDomainBetween_comp_inl_of_isTriangleDomain_pushOffTriple`), which is zero only when `w = x`
and otherwise lowers the area filtration (`WeaklyAdmissible.exists_lt_of_isDomainBetween`). -/
theorem exists_forall_lt_of_hatTriangleCoefficient_pushOffTriple_ne_zero
    (hH : H.WeaklyAdmissible) :
    ∃ 𝒜 : H.Generator → ℝ, ∀ {χ : Region ⊕ (Point ⊕ Fin n × Fin 2) → ℤ}
      {x : (H.pushOffTriple p hp).alphaBeta.Generator}
      {y : (H.pushOffTriple p hp).betaGamma.Generator}
      {w : (H.pushOffTriple p hp).alphaGamma.Generator},
      (H.pushOffTriple p hp).hatTriangleCoefficient χ x y w ≠ 0 →
        pushOffAlphaGammaGeneratorEquiv w ≠ pushOffAlphaBetaGeneratorEquiv x →
        𝒜 (pushOffAlphaGammaGeneratorEquiv w) < 𝒜 (pushOffAlphaBetaGeneratorEquiv x) := by
  obtain ⟨𝒜, h𝒜⟩ := hH.exists_lt_of_isDomainBetween
  refine ⟨𝒜, fun {χ x y w} hc hne => ?_⟩
  obtain ⟨D, hD⟩ :=
    HeegaardTripleRegionSystem.nonempty_hatTriangleDomains_of_hatTriangleCoefficient_ne_zero hc
  obtain ⟨hD, hz, hD₀, -⟩ := HeegaardTripleRegionSystem.mem_hatTriangleDomains_iff.mp hD
  have hE := isDomainBetween_comp_inl_of_isTriangleDomain_pushOffTriple hD
  refine h𝒜 hE (fun z => by simpa using hz z) (fun r => hD₀ (.inl r)) fun h0 => hne ?_
  rw [h0] at hE
  exact (isDomainBetween_zero_iff.mp hE).symm

/-- **The hat triangle map of the push-off triple is an isomorphism exactly when its diagonal
coefficients are nonzero.** For a weakly admissible `H` and every generator `y` of `(β, γ)`, the
map `c ↦ F̂(c ⊗ y)` from the chains of `(α, β)` to those of `(α, γ)` is bijective exactly when, for
every generator `x`, the coefficient of the copy `x'` of `x` in `F̂(x ⊗ y)` is nonzero. Its matrix
in the bases of generators is triangular with respect to the area filtration
(`exists_forall_lt_of_hatTriangleCoefficient_pushOffTriple_ne_zero`), so its determinant is the
product of these coefficients. -/
theorem bijective_hatTriangleMap_pushOffTriple_iff (hH : H.WeaklyAdmissible)
    (χ : Region ⊕ (Point ⊕ Fin n × Fin 2) → ℤ) (y : (H.pushOffTriple p hp).betaGamma.Generator) :
    Function.Bijective (fun c => (H.pushOffTriple p hp).hatTriangleMap χ c (single y 1)) ↔
      ∀ x, (H.pushOffTriple p hp).hatTriangleCoefficient χ x y
        (pushOffAlphaGammaGeneratorEquiv.symm (pushOffAlphaBetaGeneratorEquiv x)) ≠ 0 := by
  classical
  -- The basis of the chains of `(α, γ)` indexed by the generators of `(α, β)` through their
  -- copies, and the images `v x = F̂(x ⊗ y)` of the generators.
  set e := (pushOffAlphaBetaGeneratorEquiv (p := p) (hp := hp)).trans
    (pushOffAlphaGammaGeneratorEquiv (p := p) (hp := hp)).symm
  set b := (Finsupp.basisSingleOne (R := ZMod 2)).reindex e.symm
  set v := fun x => (H.pushOffTriple p hp).hatTriangleMap χ (single x 1) (single y 1)
  set c := fun x => (H.pushOffTriple p hp).hatTriangleCoefficient χ x y (e x)
  obtain ⟨𝒜, h𝒜⟩ := exists_forall_lt_of_hatTriangleCoefficient_pushOffTriple_ne_zero (p := p)
    (hp := hp) hH
  -- Off the diagonal, `v x` has only terms of smaller area.
  have hv (x) : v x - c x • b x ∈
      Submodule.span (ZMod 2) (b '' {x' | 𝒜 (pushOffAlphaBetaGeneratorEquiv x') <
        𝒜 (pushOffAlphaBetaGeneratorEquiv x)}) := by
    refine b.mem_span_image.mpr fun x' hx' => ?_
    have hx'' : (v x - c x • b x) (e x') ≠ 0 := by
      simpa [b, Module.Basis.repr_reindex_apply] using hx'
    by_cases hxx : x' = x
    · subst hxx
      simp [v, c, b, Module.Basis.reindex_apply] at hx''
    · have hc : (H.pushOffTriple p hp).hatTriangleCoefficient χ x y (e x') ≠ 0 := by
        simpa [v, b, Module.Basis.reindex_apply, e.injective.ne hxx] using hx''
      simpa [e] using h𝒜 hc (by simpa [e] using hxx)
  have hdet := b.det_eq_prod_of_sub_smul_mem_span_image_apply_lt
    (fun x => 𝒜 (pushOffAlphaBetaGeneratorEquiv x)) hv
  -- The map is the linear combination of the `v x`, so it is bijective exactly when they form a
  -- basis, that is when their determinant is a unit.
  have hmap : (fun c => (H.pushOffTriple p hp).hatTriangleMap χ c (single y 1)) =
      Finsupp.linearCombination (ZMod 2) v := by
    funext d
    induction d using Finsupp.induction_linear with
    | zero => simp
    | add d d' hd hd' => simp [hd, hd']
    | single x a =>
      rw [Finsupp.linearCombination_single, ← Finsupp.smul_single_one x a, map_smul,
        LinearMap.smul_apply]
  rw [hmap, Function.Bijective, ← LinearMap.range_eq_top, Finsupp.range_linearCombination,
    ← linearIndependent_iff_injective_finsuppLinearCombination, b.is_basis_iff_det, hdet,
    isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
  simp [c, e]

end Filtration

end HeegaardRegionSystem

end TauCeti
