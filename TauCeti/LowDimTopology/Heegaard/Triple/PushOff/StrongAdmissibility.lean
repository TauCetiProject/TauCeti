/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.StrongAdmissibility
public import TauCeti.LowDimTopology.Heegaard.Triple.PushOff.Admissibility
public import TauCeti.LowDimTopology.Heegaard.Triple.SpincAdmissibility
import Mathlib.Algebra.BigOperators.Field

/-!
# Strong admissibility of the push-off triple

Let `(Σ, α, β, γ, z)` be the push-off triple `TauCeti.HeegaardRegionSystem.pushOffTriple` of a
pointed Heegaard diagram `H = (Σ, α, β, z)`, in which every `γⱼ` is a small push-off of `βⱼ` with a
finger back across `βⱼ`. Ozsváth and Szabó compare the minus and plus Floer complexes of `(α, β)`
and `(α, γ)` by the triangle map of this triple at the top generator `Θ` of `(β, γ)`. That map
counts triangles of every basepoint multiplicity, and its finiteness is strong admissibility of
the triple for the spin^c structures concerned. This file shows that the triple is strongly
admissible at a triangle domain with corners `x`, `y`, `w` exactly when `H` is strongly admissible
at `x`.

The regions of the triple are those of `H`, which keep their Euler characteristics `χ`, and the
pieces of the thin regions between the `βⱼ` and the `γⱼ`, which are disks. So the triple carries
the Euler characteristics `Sum.elim χ 1`.

* **Periodic domains of `H`.** A domain `D` of `H` read in the triple
  (`TauCeti.HeegaardRegionSystem.pushOffAlphaBetaRegion`) has the point measure of `D` at every
  point of `α ∩ β`. At the copy `q'` in `α ∩ γ` of a point `q` the four corners lie in the
  regions of `H` to the right of the `β`-arcs ending and starting at `q`, and at a point of
  `β ∩ γ` on `βⱼ` they lie in the two regions of `H` on either side of the `β`-arc starting at
  `pⱼ`. So the point measures there and the Euler characteristics of the thin pieces cancel, and
  the Euler measure of `D` read in the triple is that of `D`
  (`TauCeti.HeegaardRegionSystem.eulerMeasure_comp_pushOffAlphaBetaRegion`).
* **Thin annuli.** A sum `Q` of thin annuli has point measure half its coefficient at the points
  of `α ∩ β` and of `α ∩ γ` on the curve, and zero at the points of `β ∩ γ`, where the bigon of the
  finger cancels the strip. So its Euler measure vanishes
  (`TauCeti.HeegaardRegionSystem.eulerMeasure_sum_smul_pushOffStrip_sub_pushOffBigon`), and so
  does its point measure at every generator of `(β, γ)`: thin annuli do not change the Maslov
  index.
* **The Maslov index.** Every triply periodic domain `P` is a periodic domain of `H` read in the
  triple plus thin annuli, so by Sarkar's additivity the change of the Maslov index of a triangle
  domain `E` when `P` is added is the Maslov index of the periodic domain `P` restricts to on `H`
  (`TauCeti.HeegaardRegionSystem.periodicMaslovIndex_pushOffTriple`).
* **Strong admissibility.** A nonzero triply periodic domain whose restriction to `H` vanishes is
  a nonzero sum of thin annuli, of index zero, with multiplicity `cⱼ` on the piece after `θⱼ¹` and
  `-cⱼ` on the bigon. So the push-off triple is strongly admissible at `E` exactly when `H` is
  strongly admissible at `x` (`TauCeti.HeegaardRegionSystem.stronglyAdmissible_pushOffTriple_iff`).
  When the Euler characteristics `Sum.elim χ 1` satisfy the closed-surface identity `hχ` of
  `StronglyAdmissible.finite_setOf_nonneg_sub_mem_maslovIndex_eq` (in the namespace
  `TauCeti.HeegaardTripleRegionSystem`), that lemma then makes the nonnegative triangle domains
  of each Maslov index in the class of `E`, up to copies of the whole surface, finitely many;
  this file does not prove that identity for the push-off triple.

## Main results

In the namespace `TauCeti.HeegaardRegionSystem`:

* `eulerMeasure_comp_pushOffAlphaBetaRegion`: the Euler measure of a domain of `H` read in the
  triple.
* `eulerMeasure_sum_smul_pushOffStrip_sub_pushOffBigon`: sums of thin annuli have Euler measure
  zero.
* `periodicMaslovIndex_pushOffTriple`: the Maslov index of a triply periodic domain.
* `stronglyAdmissible_pushOffTriple_iff`: the push-off triple is strongly admissible at a triangle
  domain with corner `x` exactly when `H` is strongly admissible at `x`.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. **159** (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), Definition 4.10 (strong admissibility
  of a diagram), Definition 8.8 (strong admissibility of a triple) and §9 (the triple in which `γ`
  is a small isotopic translate of `β`).
* S. Sarkar, *Maslov index formulas for Whitney n-gons*, J. Symplectic Geom. **9** (2011),
  [arXiv:math/0609673](https://arxiv.org/abs/math/0609673), Theorem 3.3 (additivity of the
  Maslov index of triangle domains).
-/

public section

open Finset

namespace TauCeti

namespace HeegaardRegionSystem

universe u v w

variable {n : ℕ} {Point : Type u} {Region : Type v} {Basepoint : Type w}
  {H : HeegaardRegionSystem n Point Region Basepoint}
  {p : Fin n → Point} {hp : ∀ j, H.beta (p j) = j}

/-! ### Point measures -/

section PointMeasure

/-- At a point of `α ∩ β`, a domain of `H` read in the push-off triple has its point measure
in `H`. -/
theorem alphaBetaPointMeasure_comp_pushOffAlphaBetaRegion (D : Region → ℤ) (q : Point) :
    (H.pushOffTriple p hp).alphaBetaPointMeasure (D ∘ H.pushOffAlphaBetaRegion p) q =
      H.pointMeasure D q := by
  rw [HeegaardTripleRegionSystem.alphaBetaPointMeasure_apply_beta, pointMeasure_apply_beta]
  simp only [pushOffTriple_betaNext, pushOffTriple_betaLeft_betaNext_symm_inl,
    pushOffTriple_betaRight_betaNext_symm_inl, pushOffTriple_betaLeft_inl,
    pushOffTriple_betaRight_inl, Function.comp_apply, pushOffAlphaBetaRegion_inl,
    pushOffAlphaBetaRegion_inr_inl, pushOffAlphaBetaRegion_inr_pushOffBetaNext_symm_inl]
  push_cast
  ring

/-- At the copy `q'` of a point `q`, all four corners of a domain of `H` read in the push-off triple
lie in the regions of `H` to the right of the `β`-arcs ending and starting at `q`. -/
theorem alphaGammaPointMeasure_comp_pushOffAlphaBetaRegion (D : Region → ℤ) (q : Point) :
    (H.pushOffTriple p hp).alphaGammaPointMeasure (D ∘ H.pushOffAlphaBetaRegion p) q =
      ((D (H.betaRight (H.betaNext.symm q)) : ℚ) + D (H.betaRight q)) / 2 := by
  rw [HeegaardTripleRegionSystem.alphaGammaPointMeasure_apply_gamma]
  simp only [pushOffTriple_gammaNext, pushOffTriple_gammaLeft_gammaNext_symm_inr,
    pushOffTriple_gammaRight_gammaNext_symm_inr, pushOffTriple_gammaLeft_inr,
    pushOffTriple_gammaRight_inr, Function.comp_apply,
    pushOffAlphaBetaRegion_inr_pushOffBetaNext_symm_inl, pushOffAlphaBetaRegion_inl,
    pushOffAlphaBetaRegion_inr_inl]
  push_cast
  ring

/-- At a point `θⱼᵏ` of `β ∩ γ`, all four corners of a domain of `H` read in the push-off triple
lie in the regions of `H` on the two sides of the `β`-arc starting at `pⱼ`. -/
theorem betaGammaPointMeasure_comp_pushOffAlphaBetaRegion (D : Region → ℤ) (j : Fin n) (k : Fin 2) :
    (H.pushOffTriple p hp).betaGammaPointMeasure (D ∘ H.pushOffAlphaBetaRegion p) (j, k) =
      ((D (H.betaLeft (p j)) : ℚ) + D (H.betaRight (p j))) / 2 := by
  rw [HeegaardTripleRegionSystem.betaGammaPointMeasure_apply]
  rcases Fin.exists_fin_two.mp ⟨k, rfl⟩ with rfl | rfl
  · simp only [pushOffTriple_betaNext, pushOffBetaNext_symm_inr_zero, pushOffTriple_betaLeft_inl,
      pushOffTriple_betaRight_inl, pushOffTriple_betaLeft_inr_zero,
      pushOffTriple_betaRight_inr_zero, Function.comp_apply, pushOffAlphaBetaRegion_inl,
      pushOffAlphaBetaRegion_inr_inl, pushOffAlphaBetaRegion_inr_inr_zero]
    push_cast
    ring
  · simp only [pushOffTriple_betaNext, pushOffBetaNext_symm_inr_one,
      pushOffTriple_betaLeft_inr_zero, pushOffTriple_betaRight_inr_zero,
      pushOffTriple_betaLeft_inr_one, pushOffTriple_betaRight_inr_one, Function.comp_apply,
      pushOffAlphaBetaRegion_inl, pushOffAlphaBetaRegion_inr_inr_zero,
      pushOffAlphaBetaRegion_inr_inr_one]
    push_cast
    ring

variable (c : Fin n → ℤ)

/-- The piece ending at a point `q` of `α ∩ β` lies on the `β`-curve of `q`, so a sum of thin
annuli has there the coefficient of the annulus along that curve. -/
private theorem sum_smul_pushOffStrip_sub_pushOffBigon_inr_pushOffBetaNext_symm_inl (q : Point) :
    (∑ j, c j • (H.pushOffStrip j - pushOffBigon Point Region j))
        (.inr ((H.pushOffBetaNext p hp).symm (.inl q))) = c (H.beta q) := by
  rcases pushOffBetaNext_symm_inl_eq_or hp q with ⟨h, -⟩ | ⟨h, -⟩
  · rw [h, sum_smul_pushOffStrip_sub_pushOffBigon_inr_inl, beta_betaNext_symm]
  · rw [h, sum_smul_pushOffStrip_sub_pushOffBigon_inr_inr_one]

/-- At a point `q` of `α ∩ β`, a sum of thin annuli has point measure half the coefficient of the
annulus along the `β`-curve of `q`: the two pieces on the right of `β` meet there. -/
theorem alphaBetaPointMeasure_sum_smul_pushOffStrip_sub_pushOffBigon (q : Point) :
    (H.pushOffTriple p hp).alphaBetaPointMeasure
        (∑ j, c j • (H.pushOffStrip j - pushOffBigon Point Region j)) q = c (H.beta q) / 2 := by
  rw [HeegaardTripleRegionSystem.alphaBetaPointMeasure_apply_beta]
  simp only [pushOffTriple_betaNext, pushOffTriple_betaLeft_betaNext_symm_inl,
    pushOffTriple_betaRight_betaNext_symm_inl, pushOffTriple_betaLeft_inl,
    pushOffTriple_betaRight_inl, sum_smul_pushOffStrip_sub_pushOffBigon_inl,
    sum_smul_pushOffStrip_sub_pushOffBigon_inr_inl,
    sum_smul_pushOffStrip_sub_pushOffBigon_inr_pushOffBetaNext_symm_inl]
  push_cast
  ring

/-- At the copy `q'` of a point `q`, a sum of thin annuli has point measure half the coefficient of
the annulus along the `β`-curve of `q`: the two pieces on the left of `γ` meet there. -/
theorem alphaGammaPointMeasure_sum_smul_pushOffStrip_sub_pushOffBigon (q : Point) :
    (H.pushOffTriple p hp).alphaGammaPointMeasure
        (∑ j, c j • (H.pushOffStrip j - pushOffBigon Point Region j)) q = c (H.beta q) / 2 := by
  rw [HeegaardTripleRegionSystem.alphaGammaPointMeasure_apply_gamma]
  simp only [pushOffTriple_gammaNext, pushOffTriple_gammaLeft_gammaNext_symm_inr,
    pushOffTriple_gammaRight_gammaNext_symm_inr, pushOffTriple_gammaLeft_inr,
    pushOffTriple_gammaRight_inr, sum_smul_pushOffStrip_sub_pushOffBigon_inl,
    sum_smul_pushOffStrip_sub_pushOffBigon_inr_inl,
    sum_smul_pushOffStrip_sub_pushOffBigon_inr_pushOffBetaNext_symm_inl]
  push_cast
  ring

/-- At a point of `β ∩ γ`, a sum of thin annuli has point measure zero: the bigon of the finger,
with coefficient `-cⱼ`, is opposite to a piece with coefficient `cⱼ`. -/
theorem betaGammaPointMeasure_sum_smul_pushOffStrip_sub_pushOffBigon (x : Fin n × Fin 2) :
    (H.pushOffTriple p hp).betaGammaPointMeasure
        (∑ j, c j • (H.pushOffStrip j - pushOffBigon Point Region j)) x = 0 := by
  obtain ⟨j, k⟩ := x
  rw [HeegaardTripleRegionSystem.betaGammaPointMeasure_apply]
  rcases Fin.exists_fin_two.mp ⟨k, rfl⟩ with rfl | rfl
  · simp [hp]
  · simp

end PointMeasure

/-! ### Euler measures -/

section EulerMeasure

variable [Fintype Point] [Fintype Region]

/-- **The Euler measure of a domain of `H` read in the push-off triple** is its Euler measure in
`H`, when the regions of `H` keep their Euler characteristics `χ` and the thin pieces are disks. -/
theorem eulerMeasure_comp_pushOffAlphaBetaRegion [DecidableEq Region] (χ : Region → ℤ)
    (D : Region → ℤ) :
    (H.pushOffTriple p hp).eulerMeasure (Sum.elim χ 1) (D ∘ H.pushOffAlphaBetaRegion p) =
      H.eulerMeasure χ D := by
  have hβ : ∑ q, (D (H.betaRight (H.betaNext.symm q)) : ℚ) = ∑ q, (D (H.betaRight q) : ℚ) :=
    Equiv.sum_comp H.betaNext.symm fun q => (D (H.betaRight q) : ℚ)
  rw [HeegaardTripleRegionSystem.eulerMeasure_apply, eulerMeasure_eq_sub_sum_pointMeasure]
  simp only [alphaBetaPointMeasure_comp_pushOffAlphaBetaRegion,
    alphaGammaPointMeasure_comp_pushOffAlphaBetaRegion, Fintype.sum_prod_type,
    betaGammaPointMeasure_comp_pushOffAlphaBetaRegion, Fintype.sum_sum_type,
    Fin.sum_univ_two, Sum.elim_inl, Sum.elim_inr, Pi.one_apply, Int.cast_one, one_mul,
    Function.comp_apply, pushOffAlphaBetaRegion_inl, pushOffAlphaBetaRegion_inr_inl,
    pushOffAlphaBetaRegion_inr_inr_zero, pushOffAlphaBetaRegion_inr_inr_one, ← sum_div,
    sum_add_distrib, hβ]
  ring

/-- **Sums of thin annuli have Euler measure zero** in the push-off triple, with the regions of `H`
keeping their Euler characteristics and the thin pieces disks. -/
theorem eulerMeasure_sum_smul_pushOffStrip_sub_pushOffBigon (χ : Region → ℤ) (c : Fin n → ℤ) :
    (H.pushOffTriple p hp).eulerMeasure (Sum.elim χ 1)
      (∑ j, c j • (H.pushOffStrip j - pushOffBigon Point Region j)) = 0 := by
  rw [HeegaardTripleRegionSystem.eulerMeasure_apply]
  simp only [alphaBetaPointMeasure_sum_smul_pushOffStrip_sub_pushOffBigon,
    alphaGammaPointMeasure_sum_smul_pushOffStrip_sub_pushOffBigon,
    betaGammaPointMeasure_sum_smul_pushOffStrip_sub_pushOffBigon,
    Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_two, Sum.elim_inl, Sum.elim_inr,
    Pi.one_apply, Int.cast_one, one_mul, sum_smul_pushOffStrip_sub_pushOffBigon_inl,
    sum_smul_pushOffStrip_sub_pushOffBigon_inr_inl,
    sum_smul_pushOffStrip_sub_pushOffBigon_inr_inr_zero,
    sum_smul_pushOffStrip_sub_pushOffBigon_inr_inr_one, Int.cast_zero, mul_zero, sum_const_zero,
    Int.cast_neg, neg_add_cancel, ← sum_div]
  ring

end EulerMeasure

/-! ### The Maslov index and strong admissibility -/

section Admissible

variable [Fintype Point] [Fintype Region] [DecidableEq Region]
  {x : (H.pushOffTriple p hp).alphaBeta.Generator}
  {y : (H.pushOffTriple p hp).betaGamma.Generator}
  {w : (H.pushOffTriple p hp).alphaGamma.Generator}
  {E P : Region ⊕ (Point ⊕ Fin n × Fin 2) → ℤ}

/-- **The Maslov index of a triply periodic domain of the push-off triple.** Adding a triply
periodic domain `P` to a triangle domain `E` with corners `x`, `y`, `w` changes its Maslov index
by the Maslov index at `x` of the periodic domain of `H` that `P` restricts to, for the Euler
characteristics `χ` of the regions of `H` and `1` of the thin pieces. -/
theorem periodicMaslovIndex_pushOffTriple (χ : Region → ℤ)
    (hE : (H.pushOffTriple p hp).IsTriangleDomain x y w E)
    (hP : P ∈ (H.pushOffTriple p hp).triplyPeriodicDomains) :
    (H.pushOffTriple p hp).periodicMaslovIndex (Sum.elim χ 1) x w E P =
      H.maslovIndex χ (pushOffAlphaBetaGeneratorEquiv x) (pushOffAlphaBetaGeneratorEquiv x)
        (P ∘ Sum.inl) := by
  set c : Fin n → ℤ := fun j => (H.pushOffTriple p hp).gammaBoundary P (.inl (j, 1))
  have h₁ : (P ∘ Sum.inl) ∘ H.pushOffAlphaBetaRegion p ∈
      (H.pushOffTriple p hp).alphaBetaPeriodicDomains :=
    comp_pushOffAlphaBetaRegion_mem_alphaBetaPeriodicDomains_iff.mpr
      (comp_inl_mem_periodicDomains_of_mem_triplyPeriodicDomains_pushOffTriple hP)
  have h₂ : ∑ j, c j • (H.pushOffStrip j - pushOffBigon Point Region j) ∈
      (H.pushOffTriple p hp).betaGammaPeriodicDomains :=
    sum_mem fun j _ => zsmul_mem (pushOffStrip_sub_pushOffBigon_mem_betaGammaPeriodicDomains j) _
  have hy : (H.pushOffTriple p hp).betaGammaGeneratorPointMeasure y
      (∑ j, c j • (H.pushOffStrip j - pushOffBigon Point Region j)) = 0 := by
    simp only [HeegaardTripleRegionSystem.betaGammaGeneratorPointMeasure_apply,
      betaGammaPointMeasure_sum_smul_pushOffStrip_sub_pushOffBigon, sum_const_zero]
  have hx : (H.pushOffTriple p hp).alphaBetaGeneratorPointMeasure x
      ((P ∘ Sum.inl) ∘ H.pushOffAlphaBetaRegion p) =
        H.generatorPointMeasure (pushOffAlphaBetaGeneratorEquiv x) (P ∘ Sum.inl) := by
    rw [HeegaardTripleRegionSystem.alphaBetaGeneratorPointMeasure_apply,
      generatorPointMeasure_apply]
    exact sum_congr rfl fun i _ => by
      rw [point_pushOffAlphaBetaGeneratorEquiv, alphaBetaPointMeasure_comp_pushOffAlphaBetaRegion]
  calc (H.pushOffTriple p hp).periodicMaslovIndex (Sum.elim χ 1) x w E P
      = (H.pushOffTriple p hp).periodicMaslovIndex (Sum.elim χ 1) x w E
          ((P ∘ Sum.inl) ∘ H.pushOffAlphaBetaRegion p +
            ∑ j, c j • (H.pushOffStrip j - pushOffBigon Point Region j) + 0) := by
        rw [add_zero, ← eq_comp_add_sum_of_mem_triplyPeriodicDomains_pushOffTriple hP]
    _ = H.maslovIndex χ (pushOffAlphaBetaGeneratorEquiv x) (pushOffAlphaBetaGeneratorEquiv x)
          (P ∘ Sum.inl) := by
        rw [hE.periodicMaslovIndex_add_add_eq _ h₁ h₂ (zero_mem _), hy, hx,
          eulerMeasure_comp_pushOffAlphaBetaRegion,
          eulerMeasure_sum_smul_pushOffStrip_sub_pushOffBigon, map_zero, map_zero,
          maslovIndex_apply]
        ring

/-- **The push-off triple is strongly admissible exactly when `H` is.** For the Euler
characteristics `χ` of the regions of `H` and `1` of the thin pieces, the push-off triple is
strongly admissible at a triangle domain with corners `x`, `y`, `w` exactly when `H` is strongly
admissible at `x`. -/
theorem stronglyAdmissible_pushOffTriple_iff (χ : Region → ℤ)
    (hE : (H.pushOffTriple p hp).IsTriangleDomain x y w E) :
    (H.pushOffTriple p hp).StronglyAdmissible (Sum.elim χ 1) x w E ↔
      H.StronglyAdmissible χ (pushOffAlphaBetaGeneratorEquiv x) := by
  rw [HeegaardTripleRegionSystem.stronglyAdmissible_iff, stronglyAdmissible_iff,
    pushOffTriple_doublyPeriodicDomains_eq_triplyPeriodicDomains]
  constructor
  · intro h D hD hne hidx
    have hD' : D ∘ H.pushOffAlphaBetaRegion p ∈ (H.pushOffTriple p hp).triplyPeriodicDomains :=
      HeegaardTripleRegionSystem.alphaBetaPeriodicDomains_le_triplyPeriodicDomains
        (comp_pushOffAlphaBetaRegion_mem_alphaBetaPeriodicDomains_iff.mpr hD)
    have hμ := periodicMaslovIndex_pushOffTriple χ hE hD'
    rw [Function.comp_assoc, pushOffAlphaBetaRegion_comp_inl, Function.comp_id] at hμ
    obtain ⟨r, hr⟩ := h _ hD'
      (fun h0 => hne (by simpa [Function.comp_assoc] using congrArg (· ∘ Sum.inl) h0))
      (hμ ▸ hidx)
    exact ⟨H.pushOffAlphaBetaRegion p r, by simpa [hμ] using hr⟩
  · intro h P hP hne hidx
    rw [periodicMaslovIndex_pushOffTriple χ hE hP] at hidx ⊢
    by_cases hinl : P ∘ Sum.inl = 0
    · -- `P` is a nonzero sum of thin annuli, of Maslov index zero, so `-P` is not nonnegative.
      rw [hinl, map_zero, zero_div]
      by_contra hpos
      simp only [not_exists, not_lt, Int.cast_nonpos] at hpos
      refine hne (neg_eq_zero.mp (eq_zero_of_mem_triplyPeriodicDomains_pushOffTriple (neg_mem hP)
        ?_ (fun _ => neg_nonneg.mpr (hpos _)) fun _ => neg_nonneg.mpr (hpos _)))
      rw [Pi.neg_comp, hinl, neg_zero]
    · obtain ⟨r, hr⟩ := h _ (comp_inl_mem_periodicDomains_of_mem_triplyPeriodicDomains_pushOffTriple
        hP) hinl hidx
      exact ⟨.inl r, hr⟩

end Admissible

end HeegaardRegionSystem

end TauCeti
