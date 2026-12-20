/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.AlexanderGrading
public import TauCeti.LowDimTopology.Heegaard.Triple.Alexander
public import TauCeti.LowDimTopology.Heegaard.Triple.PushOff.SmallTriangle
public import TauCeti.LowDimTopology.Heegaard.Triple.PushOff.TriangleMap

/-!
# The Alexander filtration of the push-off triangle map

Let `H = (Σ, α, β)` be a Heegaard diagram carrying the basepoints of a knot or link, the `w`'s
picked out by `ι` and the `z`'s, and let `(Σ, α, β, γ)` be its push-off triple
`TauCeti.HeegaardRegionSystem.pushOffTriple`, in which every `γⱼ` is a small push-off of `βⱼ`.
Ozsváth and Szabó prove the invariance of knot Floer homology under isotopies away from the
basepoints with the triangle map `x ↦ F(x ⊗ Θ)` of such a triple, which respects the Alexander
filtrations. This file shows this for the combinatorial counts of domains.

* **Alexander functions.** If `A` is an Alexander function on the generators of `H`
  (`TauCeti.HeegaardRegionSystem.IsAlexanderFunction`), then `A` on the generators of `(α, β)`,
  `0` on those of `(β, γ)` and `A` on the copies `w'` of the generators `w` of `H` in `(α, γ)` are
  Alexander functions of the push-off triple
  (`TauCeti.HeegaardRegionSystem.IsAlexanderFunction.pushOffTriple`): a triangle domain with
  corners `x`, `y`, `w'` restricts to a domain of `H` from `x` to `w` with the same multiplicities
  at the basepoints
  (`TauCeti.HeegaardRegionSystem.isDomainBetween_comp_inl_of_isTriangleDomain_pushOffTriple`).
* **The filtered map.** So, by the general results of
  `TauCeti.LowDimTopology.Heegaard.Triple.Alexander`, the hat triangle map of the push-off triple
  pointed at the `w`'s maps the chains of `(α, β)` in Alexander filtration level `k` to chains of
  `(α, γ)` in level `k`, against any chain of `(β, γ)`
  (`IsAlexanderFunction.hatTriangleMap_pushOffTriple_withBasepoints_mem_supported_setOf_le`, in
  the namespace `TauCeti.HeegaardRegionSystem`), and the map it induces on the associated graded
  objects is the hat triangle map of the push-off triple pointed at all the basepoints
  (`IsAlexanderFunction.hatTriangleMap_pushOffTriple_withBasepoints_sub_mem_supported`).
* **The diagonal.** At the top generator `Θ`, the coefficient of the copy `x'` of `x` in the image
  of `x ⊗ Θ` under the map pointed at the `w`'s is `1`, counting the small triangle, when `H` is
  weakly admissible and the pieces of the thin regions are disks
  (`IsAlexanderFunction.hatTriangleCoefficient_pushOffTriple_withBasepoints_pushOffTheta_zero`):
  `x'` has the Alexander grading of `x`, so this coefficient is that of the map pointed at all the
  basepoints (`hatTriangleCoefficient_pushOffTriple_pushOffTheta_zero`).

As elsewhere for `TauCeti.HeegaardTripleRegionSystem`, these are counts of domains, not of
holomorphic triangles.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and knot invariants*, Adv. Math. **186** (2004),
  [arXiv:math/0209056](https://arxiv.org/abs/math/0209056), §3 (invariance of the knot filtration
  under isotopies and handleslides away from the basepoints).
* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. **159** (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §9 (the push-off triple and its
  triangle map at `Θ`).
-/

public section

open Finsupp

namespace TauCeti

namespace HeegaardRegionSystem

variable {n : ℕ} {Point Region Basepoint W : Type*}
  {H : HeegaardRegionSystem n Point Region Basepoint} {p : Fin n → Point}
  {hp : ∀ j, H.beta (p j) = j} {ι : W → Basepoint} {A : H.Generator → ℤ}

namespace IsAlexanderFunction

variable [Fintype Basepoint]

/-- **Alexander functions of the push-off triple.** An Alexander function `A` on the generators of
`H`, for the basepoints picked out by `ι`, gives the Alexander functions `A` on the generators of
`(α, β)`, `0` on those of `(β, γ)` and `A` on the copies in `(α, γ)` of the generators of `H`: a
triangle domain with corners `x`, `y`, `w'` restricts to a domain of `H` from `x` to `w` with the
same multiplicities at the basepoints. -/
theorem pushOffTriple (hA : H.IsAlexanderFunction ι A) :
    (H.pushOffTriple p hp).IsAlexanderFunction ι (A ∘ pushOffAlphaBetaGeneratorEquiv) 0
      (A ∘ pushOffAlphaGammaGeneratorEquiv) := by
  rw [HeegaardTripleRegionSystem.isAlexanderFunction_iff]
  intro x y w D hD hw
  simpa using (isAlexanderFunction_iff.mp hA) _ _ _
    (isDomainBetween_comp_inl_of_isTriangleDomain_pushOffTriple hD) fun i => by simpa using hw i

variable [Fintype Point] [Fintype Region] {χ : Region ⊕ (Point ⊕ Fin n × Fin 2) → ℤ}

/-- **The push-off triangle map is filtered by the Alexander grading.** The hat triangle map of the
push-off triple pointed at the `w`'s maps the chains of `(α, β)` supported in Alexander gradings at
most `k`, paired with any chain of `(β, γ)`, to chains of `(α, γ)` supported in Alexander gradings
at most `k`. -/
theorem hatTriangleMap_pushOffTriple_withBasepoints_mem_supported_setOf_le
    (hA : H.IsAlexanderFunction ι A) {k : ℤ}
    {c : (H.pushOffTriple p hp).alphaBeta.Generator →₀ ZMod 2}
    (hc : c ∈ supported (ZMod 2) (ZMod 2) {x | A (pushOffAlphaBetaGeneratorEquiv x) ≤ k})
    (d : (H.pushOffTriple p hp).betaGamma.Generator →₀ ZMod 2) :
    ((H.pushOffTriple p hp).withBasepoints ((H.pushOffTriple p hp).basepoint ∘ ι)).hatTriangleMap
        χ c d ∈ supported (ZMod 2) (ZMod 2) {w | A (pushOffAlphaGammaGeneratorEquiv w) ≤ k} := by
  simpa using hA.pushOffTriple.hatTriangleMap_withBasepoints_mem_supported_setOf_le (l := 0) hc
    (d := d) (by simp)

/-- **The associated graded of the push-off triangle map.** On chains of `(α, β)` supported in
Alexander gradings at most `k`, paired with any chain of `(β, γ)`, the hat triangle maps of the
push-off triple pointed at the `w`'s and at all the basepoints agree up to a chain supported in
Alexander gradings below `k`. -/
theorem hatTriangleMap_pushOffTriple_withBasepoints_sub_mem_supported
    (hA : H.IsAlexanderFunction ι A) {k : ℤ}
    {c : (H.pushOffTriple p hp).alphaBeta.Generator →₀ ZMod 2}
    (hc : c ∈ supported (ZMod 2) (ZMod 2) {x | A (pushOffAlphaBetaGeneratorEquiv x) ≤ k})
    (d : (H.pushOffTriple p hp).betaGamma.Generator →₀ ZMod 2) :
    ((H.pushOffTriple p hp).withBasepoints ((H.pushOffTriple p hp).basepoint ∘ ι)).hatTriangleMap
        χ c d - (H.pushOffTriple p hp).hatTriangleMap χ c d ∈
      supported (ZMod 2) (ZMod 2) {w | A (pushOffAlphaGammaGeneratorEquiv w) < k} := by
  simpa using
    hA.pushOffTriple.hatTriangleMap_withBasepoints_sub_hatTriangleMap_mem_supported (l := 0) hc
      (d := d) (by simp)

/-- **The diagonal coefficient of the filtered push-off map at `Θ`.** When `H` is weakly admissible
and the pieces of the thin regions are disks, the hat triangle map of the push-off triple pointed
at the `w`'s sends `x ⊗ Θ` to the copy `x'` of `x` with coefficient `1`: `x'` has the Alexander
grading of `x`, so this coefficient is that of the map pointed at all the basepoints, which counts
the small triangle. -/
theorem hatTriangleCoefficient_pushOffTriple_withBasepoints_pushOffTheta_zero
    (hA : H.IsAlexanderFunction ι A) (hH : H.WeaklyAdmissible) (hχ : ∀ q, χ (.inr (.inl q)) = 1)
    (x : (H.pushOffTriple p hp).alphaBeta.Generator) :
    ((H.pushOffTriple p hp).withBasepoints
        ((H.pushOffTriple p hp).basepoint ∘ ι)).hatTriangleCoefficient χ x (H.pushOffTheta p hp 0)
      (pushOffAlphaGammaGeneratorEquiv.symm (pushOffAlphaBetaGeneratorEquiv x)) = 1 := by
  rw [hA.pushOffTriple.hatTriangleCoefficient_withBasepoints_of_le (by simp)]
  exact hatTriangleCoefficient_pushOffTriple_pushOffTheta_zero hH hχ (funext fun i => by
    rw [point_pushOffAlphaGammaGeneratorEquiv_symm, point_pushOffAlphaBetaGeneratorEquiv])

end IsAlexanderFunction

end HeegaardRegionSystem

end TauCeti
