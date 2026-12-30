/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.ToricOrbifold.Basic
public import TauCeti.Geometry.Toric.Delzant.Labeled.Basic
public import TauCeti.Geometry.Toric.Delzant.Quotient.ResidualTorus

import TauCeti.Algebra.GroupAction.TypeTags
import TauCeti.Geometry.Toric.Delzant.Isotropy

/-!
# Labeled polytopes are moment data of toric orbifolds

Lerman and Tolman classify compact symplectic toric orbifolds by *labeled polytopes*, rational
simple polytopes with a positive integer on each facet: to a toric orbifold they attach the image
of its moment map, with the facet `F` labeled by the order of the orbifold isotropy group at the
points over the relative interior of `F`. This file proves that every labeled polytope arises in
this way.

Let `i : N →+ V` be an integral lattice, let `(u, c)` be a rational simple presentation of a
polytope `Δ ⊆ V*` (`TauCeti.Toric.IsRationalSimple`) and let `m j ≠ 0` be labels. The labeled
presentation `(m j • u j, m j * c j)` cuts out the same polytope, and Delzant's construction for it
gives a level `Z ⊆ ℂ^ι` on which the torus `(ℝ / 2πℤ)^ι` acts. The homomorphism

`π : (ℝ / 2πℤ)^ι → T = V / 2π i(N)`, `[t] ↦ [Σ_j t_j m_j i(u_j)]`

is onto, its kernel `K` acts locally freely on `Z`, and the toric orbifold of the labeled polytope
is `Z / K`. The restriction to `Z` of the standard symplectic form of `ℂ^ι`, the homomorphism `π`
and the reduced moment map `μ : Z → V*` form a toric orbifold presentation in the sense of
`TauCeti.SmoothTwoForm.IsToricOrbifoldPresentation`, so `Z / K` is an effective symplectic orbifold
of dimension `2 dim V` on which `T` acts effectively with moment map `μ`.

The proof works for every presentation with linearly independent active real normals at each point
of `Δ` and real normals spanning `V`, such that some point of `Δ` lies on no facet
(`TauCeti.Toric.isToricOrbifoldPresentation_delzantLevel`). The last condition gives a free orbit of
`T` in `Z / K`, so `T` acts effectively, and it makes the points of `Z` with no vanishing coordinate
dense. These have trivial stabilizers, so the orbifold `Z / K` is effective.

## Main results

* `TauCeti.Toric.isToricOrbifoldPresentation_delzantLevel`: the level of a simple presentation is a
  toric orbifold presentation. Its inputs are that the torus acts on the level in a Hamiltonian
  way (`TauCeti.Toric.hamiltonianTorusData_mpullback_coe_delzantLevel`), that the kernel torus has
  finite stabilizers (`TauCeti.Toric.finite_stabilizer_kernelTorus`), and that its free points are
  dense (`TauCeti.Toric.dense_setOf_stabilizer_kernelTorus_eq_bot`).
* `TauCeti.Toric.IsRationalSimple.isToricOrbifoldPresentation_delzantLevel`: **every labeled
  polytope is the moment data of a toric orbifold**.
* `TauCeti.Toric.IsRationalSimple.range_reducedMomentMap_nsmul`: the image of the moment map is `Δ`.
* `TauCeti.Toric.IsRationalSimple.natCard_stabilizer_ker_of_activeSet_eq_singleton`: over the
  points of `Δ` lying only on the facet `j`, the orbifold isotropy group has order `m j`.

## References

* E. Lerman and S. Tolman, *Hamiltonian torus actions on symplectic orbifolds and toric
  varieties*, Trans. Amer. Math. Soc. 349 (1997), 4201–4230, arXiv:dg-ga/9511008, Theorem 1.5.
* T. Delzant, *Hamiltoniens périodiques et images convexes de l'application moment*,
  Bull. Soc. Math. France 116 (1988), 315–339.
-/

public section

noncomputable section

open Module Set Real
open scoped Manifold ContDiff

namespace TauCeti.Toric

local instance instFactTwoPiPosToricOrbifold : Fact (0 < 2 * π) := ⟨two_pi_pos⟩

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {ι N V : Type*} [Fintype ι] [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] {i : N →+ V} {u : ι → N} {c : ι → ℝ}

/-! ### The level of a simple presentation -/

section Simple

variable (hΔ : ∀ y ∈ facetPolyhedron i u c,
    LinearIndepOn ℝ (fun j ↦ i (u j)) (activeSet (facetPairing i u) c y))
  (hβ : Function.Surjective (Fintype.linearCombination ℝ fun j ↦ i (u j)))

/-- **The level of a simple presentation presents a toric orbifold.** Let `(u, c)` be a facet
presentation in an integral lattice `i : N →+ V`, with linearly independent active real normals at
each point of the polyhedron `Δ`, real normals spanning `V`, and a point of `Δ` on no facet. Then
the restriction to the level `Z ⊆ ℂ^ι` of the standard symplectic form, the torus homomorphism
`(ℝ / 2πℤ)^ι → V / 2π i(N)` and the reduced moment map `Z → V*` form a toric orbifold presentation:
the quotient of `Z` by the kernel torus is an effective symplectic orbifold of dimension `2 dim V`
with an effective Hamiltonian action of the torus `V / 2π i(N)`. -/
theorem isToricOrbifoldPresentation_delzantLevel (hi : IsIntegralLattice i)
    (hne : ∃ y ∈ facetPolyhedron i u c, activeSet (facetPairing i u) c y = ∅) :
    letI := delzantLevelChartedSpace hΔ hβ
    haveI := isManifold_delzantLevel hΔ hβ ∞
    haveI := contMDiffVAdd_delzantLevel hΔ hβ
    haveI := hi.discreteTopology_range_smul (2 * π)
    SmoothTwoForm.IsToricOrbifoldPresentation (IT := 𝓘(ℝ, V))
      (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ))
      (SmoothForm.mpullback
        ((↑) : delzantLevel i u c → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)
        (contMDiff_coe_delzantLevel hΔ hβ) stdSymplecticForm.constSmooth)
      (AddMonoidHom.toMultiplicative (facetTorusHom i u (2 * π)))
      fun z ↦ (DelzantQuotient.reducedMomentMap hβ (DelzantQuotient.mk z)).toLinearMap := by
  let _ := delzantLevelChartedSpace hΔ hβ
  have := isManifold_delzantLevel hΔ hβ ∞
  have := contMDiffVAdd_delzantLevel hΔ hβ
  have := hi.discreteTopology_range_smul (2 * π)
  have hT := hamiltonianTorusData_mpullback_coe_delzantLevel hΔ hβ
  have hdπ := groupLieAlgebraMap_toMultiplicative_facetTorusHom (i := i) (u := u) (p := 2 * π)
  -- The homomorphism is `facetTorusHom` read through the type synonym `Multiplicative`, whose
  -- charted space (`Multiplicative.chartedSpace`) is that of the underlying type; so its
  -- smoothness is, by definition, that of `facetTorusHom`.
  refine
    { contMDiff_hom := contMDiff_facetTorusHom
      surjective_hom := fun q ↦ ?_
      surjective_groupLieAlgebraMap := by rw [hdπ]; exact hβ
      isClosed := (SymplecticForm.isClosed_constSmooth _).mpullback _ _
      mpullback_smul := hT.mpullback_smul
      isEquivariantMomentMap := by rw [hdπ]; exact hT.toIsEquivariantMomentMap
      ker_bilinFormAt_le := fun z v hv ↦ ?_
      -- The kernel is the kernel torus, by definition (`MonoidHom.coe_toMultiplicative_ker`).
      properSMul_ker := properSMul_kernelTorus hi
      finite_stabilizer_ker := finite_stabilizer_kernelTorus hΔ hβ hi
      dense_setOf_stabilizer_ker_eq_bot := dense_setOf_stabilizer_kernelTorus_eq_bot hne
      mem_ker_of_forall_exists_smul_eq := fun g hg ↦ ?_
      finrank_eq := by simp }
  · obtain ⟨θ, hθ⟩ := exists_facetTorusHom_eq (i := i) (u := u) (p := 2 * π)
      (by rw [← Fintype.range_linearCombination, LinearMap.range_eq_top.2 hβ]) q.toAdd
    refine ⟨Multiplicative.ofAdd fun j ↦ (θ j : AddCircle (2 * π)), ?_⟩
    rw [AddMonoidHom.coe_toMultiplicative, Function.comp_apply, Function.comp_apply, toAdd_ofAdd,
      hθ, ofAdd_toAdd]
  · -- A null vector is carried to the generator of some `t` with `β_ℝ t = 0`.
    rw [ker_bilinFormAt_mpullback_coe_delzantLevel] at hv
    obtain ⟨t, ht, hvt⟩ := mem_kernelTorusOrbitTangent.1 hv
    refine ⟨t, by rw [hdπ]; exact ht, injective_mfderiv_coe_delzantLevel hΔ hβ z ?_⟩
    exact (congrArg _ ((InfinitesimalAction.eval_apply _ _ _).trans (congrFun
      (InfinitesimalAction.fundamental_apply (M := delzantLevel i u c) t) z))).trans
        ((mfderiv_coe_fundamentalVectorField_delzantLevel hΔ hβ z t).trans hvt)
  · -- At a point over the interior of `Δ`, only the kernel torus preserves the class.
    obtain ⟨y, hy, hy₀⟩ := hne
    rw [← DelzantQuotient.range_reducedMomentMap hβ] at hy
    obtain ⟨q, rfl⟩ := hy
    induction q using DelzantQuotient.inductionOn with | h z =>
    obtain ⟨k, hk, hkz⟩ := hg z
    rw [MonoidHom.coe_toMultiplicative_ker] at hk ⊢
    refine mem_kernelTorus.2 ((QuotientAddGroup.eq_zero_iff _).1
      ((DelzantQuotient.vadd_eq_self_iff_of_activeSet_eq_empty hβ hy₀).1 (?_ :
        (g.toAdd : (ι → AddCircle (2 * π)) ⧸ (facetTorusHom i u (2 * π)).ker) +ᵥ _ = _)))
    rw [DelzantQuotient.coe_vadd_mk, toAdd_vadd, ← hkz, ← toAdd_vadd]
    exact DelzantQuotient.mk_vadd_of_mem_ker (mem_kernelTorus.1 hk) z

end Simple

/-! ### Labeled polytopes -/

namespace IsRationalSimple

variable (hΔ : IsRationalSimple i u c) (hi : IsIntegralLattice i) {m : ι → ℕ} (hm : ∀ j, m j ≠ 0)
include hΔ

/-- **Every labeled polytope is the moment data of a toric orbifold** (Lerman–Tolman). Let `(u, c)`
be a rational simple presentation of a polytope `Δ` in an integral lattice `i : N →+ V`, with labels
`m j ≠ 0`. The level `Z ⊆ ℂ^ι` of Delzant's construction for the labeled presentation
`(m j • u j, m j * c j)`, with the restriction of the standard symplectic form, the homomorphism
`π : (ℝ / 2πℤ)^ι → V / 2π i(N)`, `[t] ↦ [Σ_j t_j m_j i(u_j)]`, and the reduced moment map `Z → V*`,
is a toric orbifold presentation. So the quotient of `Z` by `ker π` is an effective
symplectic orbifold of dimension `2 dim V` with an effective Hamiltonian action of the torus
`V / 2π i(N)`. It is compact and connected (`TauCeti.Toric.compactSpace_delzantQuotient`,
`TauCeti.Toric.DelzantQuotient.connectedSpace`); its moment image is `Δ`
(`TauCeti.Toric.IsRationalSimple.range_reducedMomentMap_nsmul`), and its labels are the `m j`
(`TauCeti.Toric.IsRationalSimple.natCard_stabilizer_ker_of_activeSet_eq_singleton`). -/
theorem isToricOrbifoldPresentation_delzantLevel :
    letI := delzantLevelChartedSpace (fun _ ↦ hΔ.linearIndepOn_real_activeSet_nsmul hi hm)
      ((surjective_linearCombination_real_nsmul_iff hm).2 hΔ.surjective_linearCombination_real)
    haveI := isManifold_delzantLevel (fun _ ↦ hΔ.linearIndepOn_real_activeSet_nsmul hi hm)
      ((surjective_linearCombination_real_nsmul_iff hm).2 hΔ.surjective_linearCombination_real) ∞
    haveI := contMDiffVAdd_delzantLevel (fun _ ↦ hΔ.linearIndepOn_real_activeSet_nsmul hi hm)
      ((surjective_linearCombination_real_nsmul_iff hm).2 hΔ.surjective_linearCombination_real)
    haveI := hi.discreteTopology_range_smul (2 * π)
    SmoothTwoForm.IsToricOrbifoldPresentation (IT := 𝓘(ℝ, V))
      (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ))
      (SmoothForm.mpullback
        ((↑) : delzantLevel i (fun j ↦ m j • u j) (fun j ↦ m j * c j) →
          EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)
        (contMDiff_coe_delzantLevel (fun _ ↦ hΔ.linearIndepOn_real_activeSet_nsmul hi hm)
          ((surjective_linearCombination_real_nsmul_iff hm).2
            hΔ.surjective_linearCombination_real)) stdSymplecticForm.constSmooth)
      (AddMonoidHom.toMultiplicative (facetTorusHom i (fun j ↦ m j • u j) (2 * π)))
      fun z ↦ (DelzantQuotient.reducedMomentMap ((surjective_linearCombination_real_nsmul_iff hm).2
        hΔ.surjective_linearCombination_real) (DelzantQuotient.mk z)).toLinearMap := by
  refine Toric.isToricOrbifoldPresentation_delzantLevel _ _ hi ?_
  simp only [facetPolyhedron_nsmul hm, activeSet_nsmul hm]
  exact hΔ.exists_activeSet_eq_empty hi.injective

include hm in
/-- **The moment image recovers the polytope.** The image of the moment map of the toric orbifold
of a labeled polytope is the polytope `Δ`. -/
theorem range_reducedMomentMap_nsmul :
    range (DelzantQuotient.reducedMomentMap (i := i) (u := fun j ↦ m j • u j)
      (c := fun j ↦ m j * c j) ((surjective_linearCombination_real_nsmul_iff hm).2
        hΔ.surjective_linearCombination_real)) = facetPolyhedron i u c := by
  rw [DelzantQuotient.range_reducedMomentMap, facetPolyhedron_nsmul hm]

include hi in
/-- **The orbifold isotropy recovers the labels.** Let `z` be a point of the level of a labeled
polytope whose moment value lies on the facet `j` and on no other facet. The orbifold isotropy
group of the class of `z`, the stabilizer of `z` in the kernel of the torus homomorphism, has order
`m j`. Such points exist for every `j`
(`TauCeti.Toric.IsRationalSimple.exists_natCard_ker_facetTorusHom_nsmul_inf_stabilizer_eq`). -/
theorem natCard_stabilizer_ker_of_activeSet_eq_singleton
    (z : delzantLevel i (fun j ↦ m j • u j) (fun j ↦ m j * c j)) {j : ι}
    (hj : activeSet (facetPairing i u) c (DelzantQuotient.reducedMomentMap
      ((surjective_linearCombination_real_nsmul_iff hm).2 hΔ.surjective_linearCombination_real)
      (DelzantQuotient.mk z)) = {j}) :
    Nat.card (MulAction.stabilizer
      (AddMonoidHom.toMultiplicative (facetTorusHom i (fun j ↦ m j • u j) (2 * π))).ker z) =
        m j := by
  rw [MonoidHom.coe_toMultiplicative_ker]
  exact Eq.trans (Nat.card_congr
    (((facetTorusHom i (fun j ↦ m j • u j) (2 * π)).ker.stabilizerToSubgroupMulEquiv
      z).toEquiv.trans Multiplicative.toAdd))
    (natCard_ker_facetTorusHom_nsmul_inf_stabilizer_of_activeSet_eq_singleton hi hm
      (fun k ↦ (DelzantQuotient.reducedMomentMap_mk_apply _ z k).symm) hj (hΔ.isPrimitive j))

end IsRationalSimple

end TauCeti.Toric
