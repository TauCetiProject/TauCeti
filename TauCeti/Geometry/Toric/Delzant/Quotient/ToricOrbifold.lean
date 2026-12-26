/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.ToricOrbifold
public import TauCeti.Geometry.Toric.Delzant.Labeled.Basic
public import TauCeti.Geometry.Toric.Delzant.Quotient.ResidualTorus

import TauCeti.Geometry.Manifold.GroupAction.Slice.FiniteIsotropy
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

* `TauCeti.Toric.hamiltonianTorusData_mpullback_coe_delzantLevel`: the action of `(ℝ / 2πℤ)^ι` on
  the level of a simple presentation is Hamiltonian for the restriction of the standard form, with
  moment map `β_ℝ^* μ`, where `β_ℝ : ℝ^ι → V` is the derivative of `π`.
* `TauCeti.Toric.finite_stabilizer_kernelTorus`: the stabilizers of the kernel torus on the level
  of a simple presentation are finite.
* `TauCeti.Toric.dense_setOf_stabilizer_kernelTorus_eq_bot`: if some point of `Δ` lies on no facet,
  the points of the level with trivial stabilizer in the kernel torus are dense.
* `TauCeti.Toric.isToricOrbifoldPresentation_delzantLevel`: the level of a simple presentation is a
  toric orbifold presentation.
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

local instance : Fact (0 < 2 * π) := ⟨two_pi_pos⟩

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {ι N V : Type*} [Fintype ι] [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] {i : N →+ V} {u : ι → N} {c : ι → ℝ}

/-! ### The level of a simple presentation -/

omit [FiniteDimensional ℝ V] in
/-- **The kernel torus acts freely on a dense set of points of the level**, if some point of the
polyhedron `Δ` lies on no facet: at a point with no vanishing coordinate, the whole torus
`(ℝ / 2πℤ)^ι` has trivial stabilizer. -/
theorem dense_setOf_stabilizer_kernelTorus_eq_bot
    (hne : ∃ y ∈ facetPolyhedron i u c, activeSet (facetPairing i u) c y = ∅) :
    Dense {z : delzantLevel i u c | MulAction.stabilizer (kernelTorus i u) z = ⊥} := by
  refine (dense_setOf_forall_ne_zero_delzantLevel hne).mono fun z hz ↦
    (Subgroup.eq_bot_iff_forall _).2 fun k hk ↦ Subtype.ext ?_
  -- The kernel torus acts through `(ℝ / 2πℤ)^ι`, by rotations of the coordinates.
  have h : torusRotation (k : Multiplicative (ι → AddCircle (2 * π))).toAdd z.val = z :=
    congrArg Subtype.val (MulAction.mem_stabilizer_iff.1 hk)
  exact congrArg Multiplicative.ofAdd
    (funext fun j ↦ (torusRotation_apply_eq_self_iff _ _).1 h j (hz j))

section Simple

variable (hΔ : ∀ y ∈ facetPolyhedron i u c,
    LinearIndepOn ℝ (fun j ↦ i (u j)) (activeSet (facetPairing i u) c y))
  (hβ : Function.Surjective (Fintype.linearCombination ℝ fun j ↦ i (u j)))

/-- **The torus action on the level is Hamiltonian.** Let `Z ⊆ ℂ^ι` be the level of a simple
presentation whose real normals span `V`. The torus `(ℝ / 2πℤ)^ι` preserves the restriction to `Z`
of the standard symplectic form of `ℂ^ι`, and `ξ ↦ ⟨μ, β_ℝ ξ⟩` is an invariant moment map of its
action, where `μ : Z → V*` is the reduced moment map and `β_ℝ : ℝ^ι → V`,
`ξ ↦ Σ_j ξ_j i(u_j)`. -/
theorem hamiltonianTorusData_mpullback_coe_delzantLevel :
    letI := delzantLevelChartedSpace hΔ hβ
    haveI := isManifold_delzantLevel hΔ hβ ∞
    haveI := contMDiffVAdd_delzantLevel hΔ hβ
    SmoothTwoForm.HamiltonianTorusData
      (σ := SmoothForm.mpullback
        ((↑) : delzantLevel i u c → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)
        (contMDiff_coe_delzantLevel hΔ hβ) stdSymplecticForm.constSmooth)
      (I := ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (G := Multiplicative (ι → AddCircle (2 * π)))
      fun z ↦ (DelzantQuotient.reducedMomentMap hβ (DelzantQuotient.mk z)).toLinearMap ∘ₗ
        Fintype.linearCombination ℝ fun j ↦ i (u j) := by
  let _ := delzantLevelChartedSpace hΔ hβ
  have := isManifold_delzantLevel hΔ hβ ∞
  have := contMDiffVAdd_delzantLevel hΔ hβ
  -- On the level, `⟨μ, β_ℝ ξ⟩` is the restriction of the moment map of `ℂ^ι`.
  have hμ (ξ : ι → ℝ) : (fun z : delzantLevel i u c ↦ DelzantQuotient.reducedMomentMap hβ
      (DelzantQuotient.mk z) (Fintype.linearCombination ℝ (fun j ↦ i (u j)) ξ)) =
      (fun y ↦ delzantMomentMap c y ξ) ∘ (↑) :=
    funext fun z ↦ by
      rw [Function.comp_apply, DelzantQuotient.delzantMomentMap_eq_comp_reducedMomentMap hβ z,
        ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap']
  have hsm (ξ : ι → ℝ) : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) 𝓘(ℝ) ∞
      fun y ↦ delzantMomentMap c y ξ :=
    ((contDiff_delzantMomentMap c).clm_apply contDiff_const).contMDiff
  -- The moment map equation is that of `ℂ^ι`, evaluated on tangent vectors of the level.
  have hmom (ξ : ι → ℝ) (z : delzantLevel i u c)
      (v : TangentSpace 𝓘(ℝ, Fin (Fintype.card ι + finrank ℝ V) → ℝ) z) :
      SmoothBundleForm.eval₂ (SmoothForm.mpullback
        ((↑) : delzantLevel i u c → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)
        (contMDiff_coe_delzantLevel hΔ hβ) stdSymplecticForm.constSmooth) z
        (fundamentalVectorField 𝓘(ℝ, Fin (Fintype.card ι + finrank ℝ V) → ℝ)
          (I := ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ))
          (G := Multiplicative (ι → AddCircle (2 * π))) ξ z) v =
      mvfderiv 𝓘(ℝ, Fin (Fintype.card ι + finrank ℝ V) → ℝ)
        (fun z : delzantLevel i u c ↦ DelzantQuotient.reducedMomentMap hβ
          (DelzantQuotient.mk z) (Fintype.linearCombination ℝ (fun j ↦ i (u j)) ξ)) z v := by
    rw [hμ ξ, mvfderiv_comp_apply z ((hsm ξ).mdifferentiableAt (by simp))
      ((contMDiff_coe_delzantLevel hΔ hβ (m := ∞)).mdifferentiableAt (by simp)),
      ← SmoothTwoForm.isHamiltonianVectorField_iff.1
        (isHamiltonianVectorField_delzantMomentMap c ξ), SmoothForm.eval₂_mpullback,
      mfderiv_coe_fundamentalVectorField_delzantLevel hΔ hβ z ξ]
  refine SmoothTwoForm.hamiltonianTorusData_iff.2 ⟨fun g ↦ ?_, ⟨fun ξ ↦ ?_, fun ξ ↦
    SmoothTwoForm.isHamiltonianVectorField_iff.2 fun z v ↦ ?_⟩, fun g z ↦ ?_⟩
  · simp only [← toAdd_vadd]
    exact mpullback_vadd_mpullback_coe_delzantLevel hΔ hβ g.toAdd
  · exact (hμ ξ).symm ▸ (hsm ξ).comp (contMDiff_coe_delzantLevel hΔ hβ)
  · rw [InfinitesimalAction.fundamental_apply]
    exact hmom ξ z v
  · rw [← toAdd_vadd, ← DelzantQuotient.vadd_mk, DelzantQuotient.reducedMomentMap_vadd']

include hΔ hβ in
/-- The kernel torus acts on the level of a simple presentation with finite stabilizers: it is
compact and acts locally freely. -/
theorem finite_stabilizer_kernelTorus (hi : IsIntegralLattice i) (z : delzantLevel i u c) :
    Finite (MulAction.stabilizer (kernelTorus i u) z) := by
  let _ := delzantLevelChartedSpace hΔ hβ
  let _ := (kernelTorusData i u hi).chartedSpace
  have := (kernelTorusData i u hi).lieGroup
  have := isManifold_delzantLevel hΔ hβ ∞
  have := contMDiffSMul_kernelTorus hΔ hβ hi
  have := properSMul_kernelTorus (u := u) (c := c) hi
  exact (ProperSMul.finite_stabilizer_of_isotropy_eq_bot (I := 𝓘(ℝ, kernelTorusLieAlgebra i u))
    (I' := 𝓘(ℝ, Fin (Fintype.card ι + finrank ℝ V) → ℝ))
    (isotropy_fundamental_kernelTorus_eq_bot hΔ hβ hi z)).to_subtype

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
  refine
    { contMDiff_hom := contMDiff_toMultiplicative_facetTorusHom
      surjective_hom := fun q ↦ ?_
      surjective_groupLieAlgebraMap := by rw [hdπ]; exact hβ
      isClosed := (SymplecticForm.isClosed_constSmooth _).mpullback _ _
      mpullback_smul := hT.mpullback_smul
      isEquivariantMomentMap := by rw [hdπ]; exact hT.toIsEquivariantMomentMap
      ker_bilinFormAt_le := fun z v hv ↦ ?_
      -- The kernel is the kernel torus, by definition (`AddMonoidHom.coe_toMultiplicative_ker`).
      properSMul_ker := properSMul_kernelTorus hi
      finite_stabilizer_ker := finite_stabilizer_kernelTorus hΔ hβ hi
      dense_setOf_stabilizer_ker_eq_bot := dense_setOf_stabilizer_kernelTorus_eq_bot hne
      mem_ker_of_forall_exists_smul_eq := fun g hg ↦ ?_
      finrank_eq := by simp }
  · obtain ⟨θ, hθ⟩ := exists_facetTorusHom_eq (i := i) (u := u) (p := 2 * π)
      (by rw [← Fintype.range_linearCombination, LinearMap.range_eq_top.2 hβ]) q.toAdd
    exact ⟨Multiplicative.ofAdd fun j ↦ (θ j : AddCircle (2 * π)), congrArg Multiplicative.ofAdd hθ⟩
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
    refine (QuotientAddGroup.eq_zero_iff _).1
      ((DelzantQuotient.vadd_eq_self_iff_of_activeSet_eq_empty hβ hy₀).1 (?_ :
        (g.toAdd : (ι → AddCircle (2 * π)) ⧸ (facetTorusHom i u (2 * π)).ker) +ᵥ _ = _))
    rw [DelzantQuotient.coe_vadd_mk, toAdd_vadd, ← hkz, ← toAdd_vadd]
    exact DelzantQuotient.mk_vadd_of_mem_ker hk z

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
  refine Eq.trans (Nat.card_congr ?_)
    (natCard_ker_facetTorusHom_nsmul_inf_stabilizer_of_activeSet_eq_singleton hi hm
      (fun k ↦ (DelzantQuotient.reducedMomentMap_mk_apply _ z k).symm) hj (hΔ.isPrimitive j))
  exact
    { toFun k := ⟨(k.val.val : Multiplicative (ι → AddCircle (2 * π))).toAdd, k.val.property,
        k.property⟩
      invFun θ := ⟨⟨Multiplicative.ofAdd θ.val, θ.property.1⟩, θ.property.2⟩
      left_inv _ := rfl
      right_inv _ := rfl }

end IsRationalSimple

end TauCeti.Toric
