/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Dominance.StrongLT
public import TauCeti.LinearAlgebra.RootSystem.DualAction.BaseChange
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Orbit.DominantRepresentative
public import TauCeti.RepresentationTheory.Smooth.Averaging.BaseChange
import TauCeti.LinearAlgebra.RootSystem.Flip

/-!
# Galois averages and cone dominance of coweights

Let a compact group `Γ` act on a root pairing `P` over an ordered field through automorphisms
preserving a base `b`, for instance a Galois group acting on the root system of a quasi-split
group. If the action on the coweight space is smooth, every coweight `x` has an average `x^◇` over
its finite `Γ`-orbit (`Representation.smoothAverage`). This file compares averages in the order
defined by the cone of the simple coroots, that is, in the cone dominance of `P.flip`.

Averaging preserves cone dominance, strong cone dominance and dominance. It can also create strict
positivity. Let `P` be a finite crystallographic root system, let `Γ` permute its irreducible
components transitively and let `x` be a nonzero dominant coweight. Then every simple coroot occurs
in `x^◇` with a positive coefficient (`RootPairing.rootConeStrongLT_zero_smoothAverage`), although
`x` itself may be supported in one component. An example is `A₁ × A₁` with the two factors
exchanged, where the average of `(α^∨, 0)` is `(α^∨ / 2, α^∨ / 2)`.

Averaging does not commute with passing to the dominant representative in the Weyl orbit, but one
order gives at most the other. This comparison is stated for weights, over an ordered commutative
ring; for coweights it applies to `P.flip`.

## Main results

* `RootPairing.rootConeLE_smoothAverage` and `RootPairing.rootConeStrongLT_smoothAverage`: averaging
  is monotone for cone dominance and for strong cone dominance.
  `RootPairing.rootConeLE_smoothAverage_baseChange` is the version for the action on the scalar
  extension of a root pairing.
* `RootPairing.smoothAverage_mem_dominantChamber`: the average of a dominant coweight is dominant.
* `RootPairing.rootConeStrongLT_zero_smoothAverage`: the strict positivity above.
* `RootPairing.rootConeLE_dominantRepresentative_smoothAverage`: the dominant representative of the
  average of a weight is at most the average of its dominant representative.

## References

* U. Görtz, X. He and S. Nie, *P-alcoves and nonemptiness of affine Deligne–Lusztig varieties*,
  Ann. Sci. Éc. Norm. Supér. 48 (2015), 647–665, §3.6.
-/

public section

open TauCeti Representation TensorProduct

namespace RootPairing

/-- **Averages and dominant representatives**, for an action preserving the base: the dominant
representative of the `Γ`-average of a weight is at most the `Γ`-average of its dominant
representative. -/
theorem rootConeLE_dominantRepresentative_smoothAverage {ι R M N Γ : Type*} [CommRing R]
    [LinearOrder R] [IsStrictOrderedRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module R N] [Group Γ] [TopologicalSpace Γ] [SeparatelyContinuousMul Γ] [CompactSpace Γ]
    [Finite ι] {P : RootPairing ι R M N} [P.IsCrystallographic] [P.IsReduced] {b : P.Base}
    {μ : Γ →* P.Aut} [IsSmooth (P.weightRepresentation μ)] (hΓ : HasUnitProOrder R Γ)
    (hμ : ∀ γ, μ γ ∈ b.basedAut) (x : M) :
    P.rootConeLE b (P.dominantRepresentative b ((P.weightRepresentation μ).smoothAverage hΓ x))
      ((P.weightRepresentation μ).smoothAverage hΓ (P.dominantRepresentative b x)) := by
  set ρ := P.weightRepresentation μ
  set x' := P.dominantRepresentative b x
  obtain ⟨w, hw⟩ := P.dominantRepresentative_mem_orbit b (ρ.smoothAverage hΓ x)
  -- The pairs `(u, u')` with `w u ≤ u'` form a cone. It contains the translates of `(x, x')`, so it
  -- contains their average, which is the pair of the averages.
  have h := PointedCone.smoothAverage_mem (σ := ρ.prod ρ) hΓ (v := (x, x'))
    (C := (PointedCone.hull R (P.root '' (b.support : Set ι))).comap
      (LinearMap.snd R M M - DistribSMul.toLinearMap R M w ∘ₗ LinearMap.fst R M M)) fun γ ↦ by
    -- The translate of `x'` is the dominant representative of that of `x`.
    have hγ : ρ γ x' = P.dominantRepresentative b (w • ρ γ x) := by
      rw [dominantRepresentative_weylGroup_smul, weightRepresentation_apply,
        weightRepresentation_apply, dominantRepresentative_smul_of_mem_basedAut _ _ (hμ γ)]
    have hle := rootConeLE_dominantRepresentative b (w • ρ γ x)
    rw [← hγ, rootConeLE_iff_sub_mem_hull] at hle
    simpa using hle
  have h₁ := IntertwiningMap.map_smoothAverage _ hΓ (IntertwiningMap.fst R ρ ρ) (x, x')
  have h₂ := IntertwiningMap.map_smoothAverage _ hΓ (IntertwiningMap.snd R ρ ρ) (x, x')
  rw [IntertwiningMap.fst_apply, IntertwiningMap.fst_apply] at h₁
  rw [IntertwiningMap.snd_apply, IntertwiningMap.snd_apply] at h₂
  rw [← hw, rootConeLE_iff_sub_mem_hull, ← h₁, ← h₂]
  simpa using h

variable {ι R M N Γ : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [AddCommGroup M]
  [Module R M] [AddCommGroup N] [Module R N] [Group Γ] [TopologicalSpace Γ]
  [SeparatelyContinuousMul Γ] [CompactSpace Γ] {P : RootPairing ι R M N} {b : P.Base}
  {μ : Γ →* P.Aut} [IsSmooth (P.dualGaloisRepresentation μ)] (hΓ : HasUnitProOrder R Γ)
  (hμ : ∀ γ, μ γ ∈ b.basedAut)

include hμ

/-- **Averaging is monotone for cone dominance**: if `y - x` is a nonnegative combination of simple
coroots, so is the difference of the averages. -/
theorem rootConeLE_smoothAverage {x y : N} (h : P.flip.rootConeLE b.flip x y) :
    P.flip.rootConeLE b.flip ((P.dualGaloisRepresentation μ).smoothAverage hΓ x)
      ((P.dualGaloisRepresentation μ).smoothAverage hΓ y) := by
  rw [rootConeLE_iff_sub_mem_hull, ← map_sub]
  refine (PointedCone.convex _).smoothAverage_mem hΓ fun γ ↦ ?_
  rw [map_sub, SetLike.mem_coe, ← rootConeLE_iff_sub_mem_hull, dualGaloisRepresentation_apply,
    dualGaloisRepresentation_apply]
  exact (Base.rootConeLE_smul_smul_iff_of_mem_basedAut
    (dualGaloisAction_preserves_dualBase hμ γ)).mpr h

omit hμ [Module R M] [Module R N] [IsSmooth (P.dualGaloisRepresentation μ)] in
/-- **Averaging is monotone for cone dominance** on the scalar extension of a root pairing over `A`,
such as a root datum over `ℤ`, to an ordered field: if `y - x` is a nonnegative combination of
simple coroots, so is the difference of the averages. -/
theorem rootConeLE_smoothAverage_baseChange {A : Type*} [CommRing A] [Algebra A R]
    [FaithfulSMul A R] [Module.Flat A R] [Module A M] [Module A N] [Module.Free A M]
    [Module.Finite A M] {P : RootPairing ι A M N} {b : P.Base} {μ : Γ →* P.Aut}
    [IsSmooth (P.dualGaloisRepresentation μ)] (hμ : ∀ γ, μ γ ∈ b.basedAut) {x y : R ⊗[A] N}
    (h : (P.flip.baseChange R).rootConeLE (b.flip.baseChange R) x y) :
    (P.flip.baseChange R).rootConeLE (b.flip.baseChange R)
      (((P.dualGaloisRepresentation μ).baseChange R).smoothAverage hΓ x)
      (((P.dualGaloisRepresentation μ).baseChange R).smoothAverage hΓ y) := by
  rw [rootConeLE_iff_sub_mem_hull, ← map_sub]
  refine (PointedCone.convex _).smoothAverage_mem hΓ fun γ ↦ ?_
  rw [map_sub, SetLike.mem_coe, ← rootConeLE_iff_sub_mem_hull,
    ← baseChangeHom_dualGaloisAction_smul, ← baseChangeHom_dualGaloisAction_smul]
  exact (Base.rootConeLE_smul_smul_iff_of_mem_basedAut ((Base.baseChangeHom_mem_basedAut_iff R).mpr
    (dualGaloisAction_preserves_dualBase hμ γ))).mpr h

/-- The average of a dominant coweight is dominant. -/
theorem smoothAverage_mem_dominantChamber {x : N} (hx : x ∈ dominantChamber P.flip b.flip) :
    (P.dualGaloisRepresentation μ).smoothAverage hΓ x ∈ dominantChamber P.flip b.flip :=
  (convex_dominantChamber _ _).smoothAverage_mem hΓ fun γ ↦ by
    rw [dualGaloisRepresentation_apply]
    exact (Base.smul_mem_dominantChamber_iff_of_mem_basedAut
      (dualGaloisAction_preserves_dualBase hμ γ)).mpr hx

/-- **Averaging is monotone for strong cone dominance**: if every simple coroot occurs in `y - x`
with a positive coefficient, the same holds for the averages. -/
theorem rootConeStrongLT_smoothAverage {x y : N} (h : P.flip.rootConeStrongLT b.flip x y) :
    P.flip.rootConeStrongLT b.flip ((P.dualGaloisRepresentation μ).smoothAverage hΓ x)
      ((P.dualGaloisRepresentation μ).smoothAverage hΓ y) := by
  rw [← rootConeStrongLT_zero_sub_iff, ← map_sub]
  refine (P.flip.convex_setOf_rootConeStrongLT_right b.flip 0).smoothAverage_mem hΓ fun γ ↦ ?_
  rw [Set.mem_ofPred_eq, map_sub, rootConeStrongLT_zero_sub_iff, dualGaloisRepresentation_apply,
    dualGaloisRepresentation_apply]
  exact (Base.rootConeStrongLT_smul_smul_iff_of_mem_basedAut
    (dualGaloisAction_preserves_dualBase hμ γ)).mpr h

/-- **The average of a nonzero dominant coweight of a root system is `≫ 0`** when `Γ` permutes the
irreducible components transitively: every simple coroot occurs in it with a positive
coefficient. -/
theorem rootConeStrongLT_zero_smoothAverage [Finite ι] [P.IsCrystallographic] [P.IsRootSystem]
    (htrans : ∀ C D : P.Component, ∃ γ, (μ γ).componentEquiv C = D) {x : N}
    (hx : x ∈ dominantChamber P.flip b.flip) (h0 : x ≠ 0) :
    P.flip.rootConeStrongLT b.flip 0 ((P.dualGaloisRepresentation μ).smoothAverage hΓ x) := by
  set y := (P.dualGaloisRepresentation μ).smoothAverage hΓ x
  have hroot (γ : Γ) (i : ι) (z : N) :
      P.root' ((μ γ).indexEquiv i) (P.dualGaloisRepresentation μ γ z) = P.root' i z := by
    rw [dualGaloisRepresentation_apply, dualGaloisAction_apply, Equiv.autFlip_smul_coweight,
      Equiv.root'_coweightEquiv]
  -- The sum of the simple roots is invariant and positive at `x`, so some root is not zero at `y`.
  have hsum : ∑ i ∈ b.support, P.root' i y = ∑ i ∈ b.support, P.root' i x := by
    have h := (P.dualGaloisRepresentation μ).map_smoothAverage_of_forall_apply_eq hΓ
      (∑ i ∈ b.support, P.root' i) (v := x) fun γ ↦ by
        simp only [LinearMap.sum_apply]
        exact (Finset.sum_equiv (μ γ).indexEquiv (fun i ↦ (b.mem_support_indexEquiv_iff
          (Base.mem_basedAut_iff_forall_mem_support.mp (hμ γ)) i).symm)
          fun i _ ↦ (hroot γ i x).symm).symm
    simpa only [LinearMap.sum_apply] using h
  have hx' := (mem_dominantChamber_flip_iff P b x).mp hx
  obtain ⟨j, hj, hjx⟩ := b.flip.exists_coroot'_pos_of_mem_dominantChamber hx fun h ↦
    h0 (P.flip.eq_zero_iff_forall_coroot'_eq_zero.mpr (mem_corootKer.mp h))
  rw [Base.flip_support] at hj
  rw [flip_coroot'] at hjx
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (hsum.trans_ne (Finset.sum_pos' hx' ⟨j, hj, hjx⟩).ne')
  refine rootConeStrongLT_zero_of_forall_component
    (smoothAverage_mem_dominantChamber hΓ hμ hx) (by simp) fun C ↦ ?_
  induction C using SimpleGraph.ConnectedComponent.ind with | _ k => ?_
  obtain ⟨γ, hγ⟩ := htrans (P.componentOf i) (P.componentOf k)
  rw [Equiv.componentEquiv_componentOf] at hγ
  refine ⟨(μ γ).indexEquiv i, ?_, ?_⟩
  · -- The components of `P.flip` are those of `P`.
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq,
      P.nonorthogonalGraph_flip]
    exact SimpleGraph.ConnectedComponent.exact hγ
  · have h := hroot γ i y
    rw [apply_smoothAverage_apply] at h
    rw [flip_coroot']
    exact h.trans_ne hi

end RootPairing
