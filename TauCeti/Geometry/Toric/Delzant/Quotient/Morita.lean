/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Groupoid.ActionCategory.Action
public import TauCeti.CategoryTheory.Groupoid.Bibundle.Morita
public import TauCeti.Geometry.Toric.Delzant.Isotropy
public import TauCeti.Geometry.Toric.Delzant.Quotient.Manifold

/-!
# The facet labels of a toric orbifold are Morita invariants

Let `i : N →+ V` be an integral lattice, `(u, c)` the facet presentation of a rational simple
polytope `Δ = {y ∈ V* | c j ≤ ⟨y, u j⟩ for every j}` (`TauCeti.Toric.IsRationalSimple`), and
`m j` positive integer labels on its facets. Lerman and Tolman's toric orbifold of the labeled
polytope `(Δ, m)` is Delzant's construction for the labeled presentation
`(m j • u j, m j * c j)`: the orbifold quotient of the level `Z_m ⊆ ℂ^ι`
(`TauCeti.Toric.delzantLevel`) by the kernel torus `N_m ⊆ (ℝ / 2πℤ)^ι`
(`TauCeti.Toric.kernelTorus`), which acts with finite but in general nontrivial stabilizers.
As an orbifold it is presented by groupoids: the action groupoid `N_m ⋉ Z_m`, and its pullbacks
along maps `σ : S → Z_m`, the induced categories
`CategoryTheory.InducedCategory (ActionCategory N_m Z_m) σ`, whose arrows `s ⟶ s'` are the
elements `g ∈ N_m` with `g • σ s = σ s'`. The slice presentations of
`TauCeti.Geometry.Toric.Delzant.Quotient.SlicePresentation` are of this form, and the pullback
along the identity of `Z_m` is isomorphic to the action groupoid itself. Two presentations of
the same orbifold are related by a Morita equivalence, a biprincipal bibundle
(`TauCeti.GroupoidAction.IsBibundle` and `TauCeti.GroupoidAction.IsPrincipal` on both sides), and
a Morita equivalence keeps every isotropy arrow
(`TauCeti.GroupoidAction.IsBibundle.isotropyMulEquiv`).

This file shows that the labels are invariants of the orbifold and its moment map.

* **Isotropy of a presentation.** The isotropy group of the pullback of `N_m ⋉ Z_m` along `σ` at
  `s` has as many elements as the stabilizer `N_m ⊓ Stab(σ s)` of `σ s` in `(ℝ / 2πℤ)^ι`
  (`TauCeti.Toric.natCard_isotropy_inducedCategory_kernelTorus`), the group computed in
  `TauCeti.Geometry.Toric.Delzant.Isotropy`.
* **The labels are Morita invariants.** Let `m` and `m'` be two labelings of `Δ`, and let `X` be
  a Morita equivalence between presentations of the two toric orbifolds along `σ` and `σ'`, the
  first meeting every orbit of `N_m`, which covers the identity of `Δ`: the anchors of every point
  of `X` have the same value under the reduced moment maps
  (`TauCeti.Toric.DelzantQuotient.reducedMomentMap`). Then `m = m'`
  (`TauCeti.Toric.IsRationalSimple.eq_of_isBibundle`). Over a point `y` of `Δ` lying on the
  facet `j` and on no other, the isotropy groups of the two orbifolds are cyclic of orders `m j`
  and `m' j`
  (`TauCeti.Toric.natCard_ker_facetTorusHom_nsmul_inf_stabilizer_of_activeSet_eq_singleton`), and
  the Morita equivalence identifies them.

So the labeled polytope of a toric orbifold is determined by the orbifold up to Morita
equivalence over its moment map: the finite stabilizers that distinguish, say, the spindles with
cone points of orders `(m 0, m 1)` over an interval are not erased by passing to another
presentation. The coarse space alone does not see them: for coprime positive labels on an
interval it is homeomorphic to `ℂP¹` whatever the labels
(`TauCeti.Toric.DelzantQuotient.labeledIntervalHomeomorph`). The theorem concerns the orbifold
structure, not its underlying topological space.

## Main results

* `TauCeti.Toric.natCard_isotropy_inducedCategory_kernelTorus`: the isotropy groups of a
  presentation of the Delzant orbifold are the stabilizers of the kernel torus.
* `TauCeti.Toric.IsRationalSimple.eq_of_isBibundle`: labels of Morita equivalent toric orbifolds
  over the same polytope agree.

## References

* E. Lerman and S. Tolman, *Hamiltonian torus actions on symplectic orbifolds and toric
  varieties*, Trans. Amer. Math. Soc. 349 (1997), 4201–4230, arXiv:dg-ga/9511008, Sections 1
  and 9 (labeled polytopes; the label of a facet is the order of the structure group over its
  relative interior).
* I. Moerdijk and J. Mrčun, *Introduction to Foliations and Lie Groupoids*, Cambridge Studies in
  Advanced Mathematics 91, Cambridge University Press, 2003, Section 5.4 (Morita equivalent
  groupoids have isomorphic isotropy groups).
-/

public section

noncomputable section

open Set Real CategoryTheory

namespace TauCeti.Toric

variable {ι N V : Type*} [Fintype ι] [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {i : N →+ V} {u : ι → N} {c : ι → ℝ}

/-! ### Isotropy groups of presentations of the Delzant orbifold -/

/-- The stabilizer of a point of the level in the kernel torus, read in the multiplicative copy of
`(ℝ / 2πℤ)^ι`, is the stabilizer of the point in the kernel of `facetTorusHom i u (2π)`. -/
private def stabilizerKernelTorusEquiv (z : delzantLevel i u c) :
    MulAction.stabilizer (kernelTorus i u) z ≃
      ((facetTorusHom i u (2 * π)).ker ⊓ AddAction.stabilizer (ι → AddCircle (2 * π)) z :
        AddSubgroup (ι → AddCircle (2 * π))) where
  toFun g := ⟨(g : kernelTorus i u).val.toAdd, AddSubgroup.mem_inf.2
    ⟨mem_kernelTorus.1 (g : kernelTorus i u).property, by
      rw [AddAction.mem_stabilizer_iff, ← kernelTorus_smul_eq_vadd]
      exact MulAction.mem_stabilizer_iff.1 g.property⟩⟩
  invFun θ := ⟨⟨Multiplicative.ofAdd θ.val, mem_kernelTorus.2 (AddSubgroup.mem_inf.1 θ.property).1⟩,
    by
      rw [MulAction.mem_stabilizer_iff, kernelTorus_smul_eq_vadd]
      exact AddAction.mem_stabilizer_iff.1 (AddSubgroup.mem_inf.1 θ.property).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- **The isotropy groups of a presentation of the Delzant orbifold.** The isotropy group of the
pullback of the action groupoid `N_Δ ⋉ Z` of the kernel torus on the level along a map
`σ : S → Z`, at `s ∈ S`, has as many elements as the stabilizer of `σ s` in the kernel torus,
read in `(ℝ / 2πℤ)^ι`. -/
theorem natCard_isotropy_inducedCategory_kernelTorus {S : Type*} (σ : S → delzantLevel i u c)
    (s : S) :
    Nat.card (Isotropy (InducedCategory (ActionCategory (kernelTorus i u) (delzantLevel i u c))
        fun s ↦ ActionCategory.objEquiv _ _ (σ s)) s) =
      Nat.card ((facetTorusHom i u (2 * π)).ker ⊓ AddAction.stabilizer (ι → AddCircle (2 * π))
        (σ s) : AddSubgroup (ι → AddCircle (2 * π))) :=
  Nat.card_congr <| ((Isotropy.inducedCategoryMulEquiv _ s).trans
    (ActionCategory.isotropyMulEquivStabilizer _ (σ s))).toEquiv.trans
      (stabilizerKernelTorusEquiv (σ s))

/-! ### The labels are Morita invariants -/

namespace IsRationalSimple

variable [FiniteDimensional ℝ V] (hΔ : IsRationalSimple i u c)
include hΔ

/-- **The labels of a toric orbifold are Morita invariants.** Let `m` and `m'` be positive labels
on the facets of a rational simple polytope `Δ` in an integral lattice. Let `C` and `D` be the
pullbacks of the action groupoids of the kernel tori of the two labeled presentations along maps
`σ` and `σ'` into their levels, the image of `σ` meeting every orbit. Suppose that `X` is a Morita
equivalence between `C` and `D` covering the identity of `Δ`: a bibundle, principal on both sides,
with surjective anchor `p` into `C`, such that for every point `x` of `X` the points `σ (p x)` and
`σ' (q x)` have the same value under the reduced moment maps. Then `m = m'`.

Over a point of `Δ` lying on the facet `j` alone, the isotropy groups of `C` and `D` have orders
`m j` and `m' j`, and the Morita equivalence identifies them. -/
theorem eq_of_isBibundle (hi : IsIntegralLattice i) {m m' : ι → ℕ} (hm : ∀ j, m j ≠ 0)
    (hm' : ∀ j, m' j ≠ 0) {S S' X : Type*}
    {σ : S → delzantLevel i (fun j ↦ m j • u j) (fun j ↦ m j * c j)}
    {σ' : S' → delzantLevel i (fun j ↦ m' j • u j) (fun j ↦ m' j * c j)}
    (hσ : ∀ z, ∃ g : kernelTorus i (fun j ↦ m j • u j), ∃ s, g • σ s = z)
    {p : X → InducedCategory (ActionCategory (kernelTorus i (fun j ↦ m j • u j))
      (delzantLevel i (fun j ↦ m j • u j) (fun j ↦ m j * c j)))
        fun s ↦ ActionCategory.objEquiv _ _ (σ s)}
    {q : X → InducedCategory (ActionCategory (kernelTorus i (fun j ↦ m' j • u j))
      (delzantLevel i (fun j ↦ m' j • u j) (fun j ↦ m' j * c j)))
        fun s ↦ ActionCategory.objEquiv _ _ (σ' s)}
    [GroupoidAction _ p] [GroupoidAction _ q] (hb : GroupoidAction.IsBibundle p q)
    (hC : GroupoidAction.IsPrincipal p q) (hD : GroupoidAction.IsPrincipal q p)
    (hp : Function.Surjective p)
    (hμ : ∀ x, DelzantQuotient.reducedMomentMap
        ((surjective_linearCombination_real_nsmul_iff hm).2 hΔ.surjective_linearCombination_real)
        (DelzantQuotient.mk (σ (p x))) =
      DelzantQuotient.reducedMomentMap
        ((surjective_linearCombination_real_nsmul_iff hm').2 hΔ.surjective_linearCombination_real)
        (DelzantQuotient.mk (σ' (q x)))) :
    m = m' := by
  set hβ := (surjective_linearCombination_real_nsmul_iff hm).2 hΔ.surjective_linearCombination_real
  set hβ' :=
    (surjective_linearCombination_real_nsmul_iff hm').2 hΔ.surjective_linearCombination_real
  funext j
  -- A point `y` of `Δ` on the facet `j` alone is the moment value of some `σ (p x)`.
  obtain ⟨y, hyΔ, hA⟩ := hΔ.irredundant j
  obtain ⟨z₀, hz₀⟩ : y ∈ range (DelzantQuotient.reducedMomentMap hβ) := by
    rwa [DelzantQuotient.range_reducedMomentMap, facetPolyhedron_nsmul hm]
  induction z₀ using DelzantQuotient.inductionOn with | h z =>
  obtain ⟨g, s, hgs⟩ := hσ z
  obtain ⟨x, rfl⟩ := hp s
  have hy : DelzantQuotient.reducedMomentMap hβ (DelzantQuotient.mk (σ (p x))) = y := by
    rw [← hz₀, ← hgs, kernelTorus_smul_eq_vadd,
      DelzantQuotient.mk_vadd_of_mem_ker (mem_kernelTorus.1 g.property)]
  -- Over `y` the isotropy groups of `C` and `D` have orders `m j` and `m' j`.
  have hcard := natCard_ker_facetTorusHom_nsmul_inf_stabilizer_of_activeSet_eq_singleton hi hm
    (fun k ↦ by simpa using (DelzantQuotient.reducedMomentMap_mk_eq_iff hβ).1 hy k) hA
    (hΔ.isPrimitive j)
  have hy' := (hμ x).symm.trans hy
  have hcard' := natCard_ker_facetTorusHom_nsmul_inf_stabilizer_of_activeSet_eq_singleton hi hm'
    (fun k ↦ by simpa using (DelzantQuotient.reducedMomentMap_mk_eq_iff hβ').1 hy' k) hA
    (hΔ.isPrimitive j)
  rw [← hcard, ← hcard', ← natCard_isotropy_inducedCategory_kernelTorus,
    ← natCard_isotropy_inducedCategory_kernelTorus]
  exact Nat.card_congr (hb.isotropyMulEquiv hC hD x).toEquiv

end IsRationalSimple

end TauCeti.Toric
