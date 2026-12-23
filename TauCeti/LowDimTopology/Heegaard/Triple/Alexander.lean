/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.Triple.TriangleMap

/-!
# The Alexander filtration of the triangle maps

Let `(Σ, α, β, γ)` be a Heegaard triple diagram carrying the basepoints of a knot or link, the
`w`'s and the `z`'s. Ozsváth and Szabó prove the invariance of knot Floer homology under Heegaard
moves away from the basepoints with triangle maps, which they show respect the Alexander
filtrations of the three diagrams: for a Whitney triangle `ψ` with corners `x`, `y`, `w`,

`A(x) + A(y) - A(w) = n_z(ψ) - n_w(ψ)`.

So the triangle map of the triple pointed at the `w`'s, which counts the triangles with `n_w = 0`,
does not raise the sum of the Alexander gradings, and the map it induces on the associated graded
objects counts the triangles with `n_z = 0` too, which is the triangle map of the knot triple.
This file proves this for the combinatorial triangle maps of
`TauCeti.LowDimTopology.Heegaard.Triple.TriangleMap`, in the conventions of the Alexander filtration
of the hat differential in `TauCeti.LowDimTopology.Heegaard.AlexanderGrading`.

Here `T` carries all the basepoints, and `ι : W → Basepoint` picks out the `w`'s. The triple
`T.withBasepoints (T.basepoint ∘ ι)` keeps only the `w`'s; its hat triangle map counts the domains
with `n_w = 0`. Alexander functions `A₁`, `A₂`, `A₃` on the generators of the three diagrams
(`TauCeti.HeegaardTripleRegionSystem.IsAlexanderFunction`) satisfy
`A₁(x) + A₂(y) - A₃(w) = ∑_b n_b(D)` for every triangle domain `D` with corners `x`, `y`, `w`
avoiding the `w`'s, the sum running over all basepoints, so that it is the total multiplicity of
`D` at the `z`'s. Then:

In the namespace `TauCeti.HeegaardTripleRegionSystem`:

* **Filtration.** A nonzero coefficient of the hat triangle map of the triple pointed at the `w`'s
  from `x ⊗ y` to `w` forces `A₃(w) ≤ A₁(x) + A₂(y)`
  (`IsAlexanderFunction.le_of_hatTriangleCoefficient_withBasepoints_ne_zero`), so the map sends
  chains in filtration levels `k` and `l` to chains in level `k + l`
  (`IsAlexanderFunction.hatTriangleMap_withBasepoints_mem_supported_setOf_le`).
* **Grading.** The hat triangle map of `T` counts domains avoiding every basepoint, so it is
  homogeneous: `A₃(w) = A₁(x) + A₂(y)` at its nonzero coefficients
  (`IsAlexanderFunction.eq_of_hatTriangleCoefficient_ne_zero`), and it sends chains of gradings
  `k` and `l` to chains of grading `k + l`
  (`IsAlexanderFunction.hatTriangleMap_mem_supported_setOf_eq`).
* **Associated graded.** Unless the Alexander grading drops, the two maps have the same
  coefficients (`IsAlexanderFunction.hatTriangleCoefficient_withBasepoints_of_le`): a nonnegative
  domain with total multiplicity zero at the `z`'s vanishes at each of them. So on chains in levels
  `k` and `l` the two maps agree up to chains in levels below `k + l`
  (`IsAlexanderFunction.hatTriangleMap_withBasepoints_sub_hatTriangleMap_mem_supported`): the map
  induced on the associated graded objects is the hat triangle map of `T`.

For the push-off triple, which compares a diagram with an isotopic copy, Alexander functions of
the diagram give Alexander functions of the triple
(`TauCeti.LowDimTopology.Heegaard.Triple.PushOff.Alexander`).

As for the hat differential, these are counts of domains, not of holomorphic triangles.

## Main definitions

* `TauCeti.HeegaardTripleRegionSystem.IsAlexanderFunction`: Alexander functions on the generators
  of the three diagrams of a triple, for the basepoints picked out by `ι`.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and knot invariants*, Adv. Math. **186** (2004),
  [arXiv:math/0209056](https://arxiv.org/abs/math/0209056), §2 (the relative Alexander grading
  `A(x) - A(y) = n_z(φ) - n_w(φ)` and the filtered complex) and §3 (invariance under Heegaard moves
  away from the basepoints through filtered triangle maps).
* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. **159** (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §8 (the triangle maps).
-/

public section

open Finsupp

namespace TauCeti

namespace HeegaardTripleRegionSystem

variable {n : ℕ} {PointAB PointBC PointAC Region Basepoint W : Type*}
  {T : HeegaardTripleRegionSystem n PointAB PointBC PointAC Region Basepoint} {ι : W → Basepoint}
  {A₁ : T.alphaBeta.Generator → ℤ} {A₂ : T.betaGamma.Generator → ℤ}
  {A₃ : T.alphaGamma.Generator → ℤ}

variable (T) in
/-- `A₁`, `A₂` and `A₃` are Alexander functions on the generators of the diagrams `(α, β)`,
`(β, γ)` and `(α, γ)` of the triple `T`, for the basepoints picked out by `ι`, the `w`'s: every
triangle domain `D` with corners `x`, `y`, `w` avoiding the `w`'s has
`A₁(x) + A₂(y) - A₃(w) = ∑_b n_b(D)`, its total multiplicity at the other basepoints, the
`z`'s. -/
def IsAlexanderFunction [Fintype Basepoint] (ι : W → Basepoint) (A₁ : T.alphaBeta.Generator → ℤ)
    (A₂ : T.betaGamma.Generator → ℤ) (A₃ : T.alphaGamma.Generator → ℤ) : Prop :=
  ∀ x y w D, T.IsTriangleDomain x y w D → (∀ i, D (T.basepoint (ι i)) = 0) →
    A₁ x + A₂ y - A₃ w = ∑ b, D (T.basepoint b)

/-- Unfold the definition of Alexander functions of a triple. -/
theorem isAlexanderFunction_iff [Fintype Basepoint] :
    T.IsAlexanderFunction ι A₁ A₂ A₃ ↔ ∀ x y w D, T.IsTriangleDomain x y w D →
      (∀ i, D (T.basepoint (ι i)) = 0) → A₁ x + A₂ y - A₃ w = ∑ b, D (T.basepoint b) :=
  Iff.rfl

namespace IsAlexanderFunction

variable [Fintype PointAB] [Fintype PointBC] [Fintype PointAC] [Fintype Region] [Fintype Basepoint]
  {χ : Region → ℤ} {x : T.alphaBeta.Generator} {y : T.betaGamma.Generator}
  {w : T.alphaGamma.Generator} {D : Region → ℤ}

/-! ### Coefficients -/

/-- A domain counted by the hat triangle map of the triple pointed at the `w`'s lowers the sum of
the Alexander gradings by its total multiplicity at the `z`'s, which is nonnegative. -/
theorem le_of_mem_hatTriangleDomains_withBasepoints (hA : T.IsAlexanderFunction ι A₁ A₂ A₃)
    (hD : D ∈ (T.withBasepoints (T.basepoint ∘ ι)).hatTriangleDomains χ x y w) :
    A₃ w ≤ A₁ x + A₂ y := by
  obtain ⟨hD, hw, hD0, -⟩ := mem_hatTriangleDomains_iff.mp hD
  have h := hA x y w D (isTriangleDomain_withBasepoints.mp hD) hw
  have h0 : 0 ≤ ∑ b, D (T.basepoint b) := Finset.sum_nonneg fun b _ => hD0 (T.basepoint b)
  omega

/-- **The hat triangle map of the triple pointed at the `w`'s is filtered by the Alexander
gradings**: a nonzero coefficient from `x ⊗ y` to `w` forces `A₃(w) ≤ A₁(x) + A₂(y)`. -/
theorem le_of_hatTriangleCoefficient_withBasepoints_ne_zero
    (hA : T.IsAlexanderFunction ι A₁ A₂ A₃)
    (h : (T.withBasepoints (T.basepoint ∘ ι)).hatTriangleCoefficient χ x y w ≠ 0) :
    A₃ w ≤ A₁ x + A₂ y :=
  have ⟨_, hD⟩ := nonempty_hatTriangleDomains_of_hatTriangleCoefficient_ne_zero h
  hA.le_of_mem_hatTriangleDomains_withBasepoints hD

/-- A domain counted by the hat triangle map of `T` avoids every basepoint, so it preserves the sum
of the Alexander gradings. -/
theorem eq_of_mem_hatTriangleDomains (hA : T.IsAlexanderFunction ι A₁ A₂ A₃)
    (hD : D ∈ T.hatTriangleDomains χ x y w) : A₃ w = A₁ x + A₂ y := by
  obtain ⟨hD, hz, -⟩ := mem_hatTriangleDomains_iff.mp hD
  have h := hA x y w D hD fun _ => hz _
  simp only [hz, Finset.sum_const_zero] at h
  omega

/-- **The hat triangle map of `T` preserves the Alexander gradings**: a nonzero coefficient from
`x ⊗ y` to `w` forces `A₃(w) = A₁(x) + A₂(y)`. -/
theorem eq_of_hatTriangleCoefficient_ne_zero (hA : T.IsAlexanderFunction ι A₁ A₂ A₃)
    (h : T.hatTriangleCoefficient χ x y w ≠ 0) : A₃ w = A₁ x + A₂ y :=
  have ⟨_, hD⟩ := nonempty_hatTriangleDomains_of_hatTriangleCoefficient_ne_zero h
  hA.eq_of_mem_hatTriangleDomains hD

/-- When the Alexander gradings are preserved, the domains counted by the hat triangle map of the
triple pointed at the `w`'s are those counted by the hat triangle map of `T`: a nonnegative domain
with total multiplicity zero at the `z`'s vanishes at each of them. -/
theorem hatTriangleDomains_withBasepoints_of_eq (hA : T.IsAlexanderFunction ι A₁ A₂ A₃)
    (h : A₃ w = A₁ x + A₂ y) :
    (T.withBasepoints (T.basepoint ∘ ι)).hatTriangleDomains χ x y w =
      T.hatTriangleDomains χ x y w := by
  refine Set.Subset.antisymm (fun D hD => ?_)
    (hatTriangleDomains_subset_hatTriangleDomains_withBasepoints ι χ x y w)
  obtain ⟨hD, hw, hD0, hμ⟩ := mem_hatTriangleDomains_iff.mp hD
  rw [isTriangleDomain_withBasepoints] at hD
  rw [maslovIndex_withBasepoints] at hμ
  have hsum := hA x y w D hD hw
  rw [h, sub_self, eq_comm,
    Finset.sum_eq_zero_iff_of_nonneg fun b _ => hD0 (T.basepoint b)] at hsum
  exact mem_hatTriangleDomains_iff.mpr ⟨hD, fun b => hsum b (Finset.mem_univ b), hD0, hμ⟩

/-- Unless the Alexander grading drops from `x ⊗ y` to `w`, the hat triangle map of the triple
pointed at the `w`'s has the same coefficient as that of `T`. -/
theorem hatTriangleCoefficient_withBasepoints_of_le (hA : T.IsAlexanderFunction ι A₁ A₂ A₃)
    (h : A₁ x + A₂ y ≤ A₃ w) :
    (T.withBasepoints (T.basepoint ∘ ι)).hatTriangleCoefficient χ x y w =
      T.hatTriangleCoefficient χ x y w := by
  rcases h.lt_or_eq with h | h
  · rw [hatTriangleCoefficient_eq_zero_of_hatTriangleDomains_eq_empty
        (Set.eq_empty_of_forall_notMem fun _ hD =>
          h.not_ge (hA.le_of_mem_hatTriangleDomains_withBasepoints hD)),
      hatTriangleCoefficient_eq_zero_of_hatTriangleDomains_eq_empty
        (Set.eq_empty_of_forall_notMem fun _ hD => h.ne' (hA.eq_of_mem_hatTriangleDomains hD))]
  · rw [hatTriangleCoefficient_def, hatTriangleCoefficient_def,
      hA.hatTriangleDomains_withBasepoints_of_eq h.symm]

/-! ### Chains -/

/-- **The Alexander filtration.** The hat triangle map of the triple pointed at the `w`'s sends
chains supported in Alexander gradings at most `k` and at most `l` to a chain supported in
Alexander gradings at most `k + l`. -/
theorem hatTriangleMap_withBasepoints_mem_supported_setOf_le
    (hA : T.IsAlexanderFunction ι A₁ A₂ A₃) {k l : ℤ} {c : T.alphaBeta.Generator →₀ ZMod 2}
    (hc : c ∈ supported (ZMod 2) (ZMod 2) {x | A₁ x ≤ k}) {d : T.betaGamma.Generator →₀ ZMod 2}
    (hd : d ∈ supported (ZMod 2) (ZMod 2) {y | A₂ y ≤ l}) :
    (T.withBasepoints (T.basepoint ∘ ι)).hatTriangleMap χ c d ∈
      supported (ZMod 2) (ZMod 2) {w | A₃ w ≤ k + l} :=
  hatTriangleMap_mem_supported (fun _ hx _ hy _ h =>
    (hA.le_of_hatTriangleCoefficient_withBasepoints_ne_zero h).trans (add_le_add hx hy)) hc hd

/-- The hat triangle map of `T` sends chains supported in Alexander gradings `k` and `l` to a
chain supported in Alexander grading `k + l`. -/
theorem hatTriangleMap_mem_supported_setOf_eq (hA : T.IsAlexanderFunction ι A₁ A₂ A₃) {k l : ℤ}
    {c : T.alphaBeta.Generator →₀ ZMod 2} (hc : c ∈ supported (ZMod 2) (ZMod 2) {x | A₁ x = k})
    {d : T.betaGamma.Generator →₀ ZMod 2} (hd : d ∈ supported (ZMod 2) (ZMod 2) {y | A₂ y = l}) :
    T.hatTriangleMap χ c d ∈ supported (ZMod 2) (ZMod 2) {w | A₃ w = k + l} :=
  hatTriangleMap_mem_supported (fun _ hx _ hy _ h => by
    rw [Set.mem_ofPred_eq] at hx hy ⊢
    rw [hA.eq_of_hatTriangleCoefficient_ne_zero h, hx, hy]) hc hd

/-- **The associated graded of the Alexander filtration.** On chains supported in Alexander
gradings at most `k` and at most `l`, the hat triangle maps of the triple pointed at the `w`'s and
of `T` agree up to a chain supported in Alexander gradings below `k + l`. So the map induced on the
associated graded objects is the hat triangle map of `T`, which keeps the domains with `n_z = 0`
and discards those that lower the Alexander grading. -/
theorem hatTriangleMap_withBasepoints_sub_hatTriangleMap_mem_supported
    (hA : T.IsAlexanderFunction ι A₁ A₂ A₃) {k l : ℤ} {c : T.alphaBeta.Generator →₀ ZMod 2}
    (hc : c ∈ supported (ZMod 2) (ZMod 2) {x | A₁ x ≤ k}) {d : T.betaGamma.Generator →₀ ZMod 2}
    (hd : d ∈ supported (ZMod 2) (ZMod 2) {y | A₂ y ≤ l}) :
    (T.withBasepoints (T.basepoint ∘ ι)).hatTriangleMap χ c d - T.hatTriangleMap χ c d ∈
      supported (ZMod 2) (ZMod 2) {w | A₃ w < k + l} := by
  rw [mem_supported']
  intro w hw
  rw [Set.mem_ofPred_eq, not_lt] at hw
  rw [sub_apply, hatTriangleMap_apply, hatTriangleMap_apply, sub_eq_zero]
  refine Finsupp.sum_congr fun x hx => Finsupp.sum_congr fun y hy => ?_
  rw [hA.hatTriangleCoefficient_withBasepoints_of_le
    ((add_le_add ((mem_supported _ _).mp hc hx) ((mem_supported _ _).mp hd hy)).trans hw)]

end IsAlexanderFunction

end HeegaardTripleRegionSystem

end TauCeti
