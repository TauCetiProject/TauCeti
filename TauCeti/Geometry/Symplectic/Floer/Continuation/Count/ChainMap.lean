/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Continuation.Count.Map
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Count.Differential
import TauCeti.Data.Finite.Sigma
import TauCeti.Data.Finite.Sum
import TauCeti.SetTheory.Cardinal.Finite
import TauCeti.SetTheory.Cardinal.NatCard

/-!
# The chain map equation for continuation maps and once-broken continuation cylinders

Let `(M, σ)` be a closed connected symplectic manifold, and let `(H, J)` be continuation data from
`(H₀, J₀)` to `(H₁, J₁)` (`TauCeti.SmoothTwoForm.IsContinuationData`), where the one-periodic orbits
of `H₀` and of `H₁` are nondegenerate. Let `Φ` be the continuation map modulo two from the completed
Floer chains of `H₁` to those of `H₀` (`TauCeti.SmoothTwoForm.floerContinuationMap`), and let `d₀`
and `d₁` be the Floer differentials (`TauCeti.SmoothTwoForm.floerDifferential`) of the two ends.
This file relates the equation `d₀ (Φ f) = Φ (d₁ f)` to a count.

A once-broken continuation cylinder (`TauCeti.SmoothTwoForm.OnceBrokenContinuationCylinder`) from
`p₀` to `p₁` consists of a continuation cylinder of index `0` and a Floer trajectory of index one,
up to translation, at one of the two ends, which have a capped orbit in common. They are the
expected ends of the one-dimensional spaces of continuation cylinders, those of index `1`. For
capped orbits `p₀` of `H₀` and `p₁` of `H₁`:

* There are none unless `μ(p₀) = μ(p₁) - 1`.
* There are finitely many if the rigid spaces are finite, although the breaking orbit runs over
  infinitely many capped orbits. The actions of `p₀` and `p₁` bound its action, and only finitely
  many capped orbits of action at least a given level occur. This holds also if the periods of the
  action are dense in `ℝ`.
* Their number modulo two is the coefficient of `p₀` in `d₀ (Φ p₁) + Φ (d₁ p₁)`.

So, if the rigid spaces are finite, `Φ` is a chain map if and only if the number of once-broken
continuation cylinders is even for all capped orbits
(`TauCeti.SmoothTwoForm.forall_floerDifferential_floerContinuationMap_eq_iff`).

That the numbers are even is not proved here. For regular data without bubbling it is expected from
the compactification of the one-dimensional spaces of continuation cylinders to compact
one-manifolds, whose boundary points are the once-broken continuation cylinders. In a symplectic
vector space, without caps, the corresponding statement is
`TauCeti.SymplecticForm.floerMatrix_mul_continuationMatrix_eq_iff`. The finiteness of the spaces of
continuation cylinders of index `0` is a hypothesis too. For the trajectories at the ends, in
monotone manifolds, see `TauCeti.SmoothTwoForm.finite_rigidFloerTrajectorySpace`.

## Main definitions

* `TauCeti.SmoothTwoForm.OnceBrokenContinuationCylinder`: the once-broken continuation cylinders
  with given capped orbits.

## Main results

In the namespace `TauCeti.SmoothTwoForm`:

* `hamiltonianGrading_eq_of_nonempty_onceBrokenContinuationCylinder`: the degree of a once-broken
  continuation cylinder.
* `finite_onceBrokenContinuationCylinder`: there are finitely many if the rigid spaces are finite.
* `natCast_card_onceBrokenContinuationCylinder`: their number modulo two in terms of the
  coefficients of the continuation map and the differentials.
* `forall_floerDifferential_floerContinuationMap_eq_iff`: if the rigid spaces are finite, the
  continuation map is a chain map if and only if the numbers of once-broken continuation cylinders
  are even.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Section 3.4, on continuation maps.
* H. Hofer and D. A. Salamon, *Floer homology and Novikov rings*, in *The Floer memorial
  volume*, Progr. Math. 133 (1995), 483–524, on the completed Floer complex.
-/

public section

noncomputable section

open Function Set AlgebraicTopology HomotopyGroup
open scoped Manifold

namespace TauCeti.SmoothTwoForm

open Floer NovikovModule

section Defs

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M]
  [CompactSpace M] [T2Space M] {σ : SmoothTwoForm I M}
  {a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {H₀ H₁ : ℝ → M → ℝ}
  (hσ : σ.IsSymplectic)
  (hc : ∀ y b, c (hurewiczIntHom M y 1 b) = hσ.isNondegenerate.firstChernHom y b)
  (hH₀ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry H₀))
  (hH₁ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry H₁))
  (J₀ J₁ : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x))
  (H : ℝ × ℝ → M → ℝ) (J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x))
  (p₁ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H₁ t))
  (p₀ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H₀ t))

/-- The **once-broken continuation cylinders** from the capped orbit `p₀` of `H₀` to the capped
orbit `p₁` of `H₁`. An element is of one of two kinds:

* a capped orbit `p` of `H₀`, a continuation cylinder of index `0` from `p` to `p₁` and a Floer
  trajectory of `(H₀, J₀)` of index one, up to translation, from `p₀` to `p`;
* a capped orbit `p` of `H₁`, a Floer trajectory of `(H₁, J₁)` of index one, up to translation, from
  `p` to `p₁` and a continuation cylinder of index `0` from `p₀` to `p`.

Along each piece the cap of its left end is obtained by following that of its right end. As for
`TauCeti.SmoothTwoForm.floerContinuationKernel`, the input `p₁` comes first. -/
abbrev OnceBrokenContinuationCylinder : Type _ :=
  (Σ p : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H₀ t),
      rigidContinuationCylinderSpace hσ hc hH₀ hH₁ H J p.2 p₁.2 0 ×
        rigidFloerTrajectorySpace hσ hc hH₀ J₀ p₀.2 p.2 0) ⊕
    Σ p : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H₁ t),
      rigidFloerTrajectorySpace hσ hc hH₁ J₁ p.2 p₁.2 0 ×
        rigidContinuationCylinderSpace hσ hc hH₀ hH₁ H J p₀.2 p.2 0

variable {hσ hc hH₀ hH₁ J₀ J₁ H J p₁ p₀}

/-- **The degree of a once-broken continuation cylinder.** If there is a once-broken continuation
cylinder from `p₀` to `p₁`, then `μ(p₀) = μ(p₁) - 1`. -/
theorem hamiltonianGrading_eq_of_nonempty_onceBrokenContinuationCylinder
    (h : Nonempty (OnceBrokenContinuationCylinder hσ hc hH₀ hH₁ J₀ J₁ H J p₁ p₀)) :
    CappedOrbit.hamiltonianGrading hσ hc hH₀ p₀ =
      CappedOrbit.hamiltonianGrading hσ hc hH₁ p₁ - 1 := by
  obtain ⟨⟨p, u, v⟩ | ⟨p, v, u⟩⟩ := h <;>
  · have hu := hamiltonianGrading_eq_of_nonempty_rigidContinuationCylinderSpace ⟨_, u.property⟩
    have hv := hamiltonianGrading_eq_of_nonempty_rigidFloerTrajectorySpace ⟨_, v.property⟩
    rw [map_zero, mul_zero, zero_add] at hu hv
    linarith

/-- **The number of once-broken continuation cylinders modulo two**, if it is finite, is the
coefficient of `p₀` in `d₀ (Φ p₁) + Φ (d₁ p₁)`: the sum of the two composites of the kernel of the
continuation map with the kernels of the Floer differentials at the two ends. By
`TauCeti.SmoothTwoForm.finite_onceBrokenContinuationCylinder` it is finite if the rigid spaces
are. -/
theorem natCast_card_onceBrokenContinuationCylinder
    [Finite (OnceBrokenContinuationCylinder hσ hc hH₀ hH₁ J₀ J₁ H J p₁ p₀)] :
    (Nat.card (OnceBrokenContinuationCylinder hσ hc hH₀ hH₁ J₀ J₁ H J p₁ p₀) : ZMod 2) =
      kernelComp (floerContinuationKernel hσ hc hH₀ hH₁ H J) (floerDifferentialKernel hσ hc hH₀ J₀)
          p₁ p₀ +
        kernelComp (floerDifferentialKernel hσ hc hH₁ J₁)
          (floerContinuationKernel hσ hc hH₀ hH₁ H J) p₁ p₀ := by
  have h : Finite (OnceBrokenContinuationCylinder hσ hc hH₀ hH₁ J₀ J₁ H J p₁ p₀) := inferInstance
  obtain ⟨_, _⟩ := finite_sum_iff.1 h
  simp only [Nat.card_sum, Nat.cast_add, Nat.cast_card_sigma_eq_finsum, Nat.card_prod, Nat.cast_mul,
    Nat.card_coe_set_eq, kernelComp_apply, floerContinuationKernel_def,
    continuationCylinderCount_def, floerDifferentialKernel_def, floerTrajectoryCount_def]

end Defs

section Closed

-- De Rham's theorem is available for model spaces in `Type`.
variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M]
  [CompactSpace M] [T2Space M] [PathConnectedSpace M] {σ : SmoothTwoForm I M}
  {hσ₁ : IsSmoothForm I 1 σ.val} {hdσ : mextDeriv σ.val = 0}
  {a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {H₀ H₁ : ℝ → M → ℝ} {J₀ J₁ : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {H : ℝ × ℝ → M → ℝ} {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  (hσ : σ.IsSymplectic)
  (ha : ∀ y b, a (hurewiczIntHom M y 1 b) = sphereIntegralHom y hσ₁ hdσ b)
  (hc : ∀ y b, c (hurewiczIntHom M y 1 b) = hσ.isNondegenerate.firstChernHom y b)
  (hD : IsContinuationData hσ.isNondegenerate H₀ H₁ J₀ J₁ H J)
  (hnd₀ : ∀ x ∈ periodicSolutions (fun t ↦ σ.hamiltonianVectorField (H₀ t)) 1,
    IsNondegenerateFixedPt I
      (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H₀ t)) 0 1) (x 0))
  (hnd₁ : ∀ x ∈ periodicSolutions (fun t ↦ σ.hamiltonianVectorField (H₁ t)) 1,
    IsNondegenerateFixedPt I
      (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H₁ t)) 0 1) (x 0))
  (hcont : ∀ (p₁ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H₁ t))
    (p₀ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H₀ t)),
    (rigidContinuationCylinderSpace hσ hc hD.contMDiff_left hD.contMDiff_right H J
      p₀.2 p₁.2 0).Finite)
  (htraj₀ : ∀ p p' : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H₀ t),
    (rigidFloerTrajectorySpace hσ hc hD.contMDiff_left J₀ p.2 p'.2 0).Finite)
  (htraj₁ : ∀ p p' : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H₁ t),
    (rigidFloerTrajectorySpace hσ hc hD.contMDiff_right J₁ p.2 p'.2 0).Finite)

include ha hnd₀ hnd₁ hcont htraj₀ htraj₁

/-- **Finitely many once-broken continuation cylinders.** Suppose that there are finitely many
continuation cylinders of index `0` between any two capped orbits, and finitely many Floer
trajectories of index one, up to translation, between any two capped orbits of either end. Then
there are finitely many once-broken continuation cylinders from `p₀` to `p₁`: only finitely many
capped orbits occur at the breaking. -/
theorem finite_onceBrokenContinuationCylinder
    (p₁ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H₁ t))
    (p₀ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H₀ t)) :
    Finite (OnceBrokenContinuationCylinder hσ hc hD.contMDiff_left hD.contMDiff_right J₀ J₁ H J
      p₁ p₀) := by
  have hcont' (p₁ p₀) := (hcont p₁ p₀).to_subtype
  have htraj₀' (p p') := (htraj₀ p p').to_subtype
  have htraj₁' (p p') := (htraj₁ p p').to_subtype
  obtain ⟨C, hC⟩ := hD.exists_forall_abs_setIntegral_hamiltonianCurvature_le
  refine finite_sum_iff.2 ⟨?_, ?_⟩
  · -- The capped orbit at the breaking has a continuation cylinder to `p₁`, and larger action than
    -- `p₀`.
    refine (finite_setOf_nonempty_rigidContinuationCylinderSpace_and_le_hamiltonianAction hσ ha hc
      hD hnd₀ hnd₁ p₁ (CappedOrbit.hamiltonianAction hσ ha hD.contMDiff_left p₀)
        ).finite_sigma_of_forall_mem fun p ⟨u, v⟩ ↦ ⟨⟨_, u.property⟩, ?_⟩
    simpa using (hamiltonianAction_lt_add_area_of_nonempty_rigidFloerTrajectorySpace ha
      hD.periodic_left hD.contDiffOn_almostComplex_left hD.periodic_almostComplex_left
      hD.tames_left ⟨_, v.property⟩).le
  · -- The capped orbit at the breaking has a trajectory to `p₁`, and its action is at least that of
    -- `p₀` up to the constant `C`.
    refine (finite_setOf_nonempty_rigidFloerTrajectorySpace_and_le_hamiltonianAction hσ ha hc
      hD.contMDiff_right hD.periodic_right hD.contDiffOn_almostComplex_right
      hD.periodic_almostComplex_right hD.tames_right hnd₁ p₁
      (CappedOrbit.hamiltonianAction hσ ha hD.contMDiff_left p₀ - C)
        ).finite_sigma_of_forall_mem fun p ⟨v, u⟩ ↦ ⟨⟨_, v.property⟩, ?_⟩
    exact sub_le_iff_le_add.2 (hamiltonianAction_le_of_nonempty_rigidContinuationCylinderSpace ha hD
      (fun u hu ↦ (abs_le.1 (hC u hu).2).1) ⟨_, u.property⟩)

variable [Finite (contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H₀ t)) 1)]
  [Finite (contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H₁ t)) 1)]

/-- **The chain map equation of the continuation map is a parity statement.** Suppose that there are
finitely many continuation cylinders of index `0` between any two capped orbits, and finitely many
Floer trajectories of index one, up to translation, between any two capped orbits of either end.
Then the mod-two continuation map `Φ` satisfies `d₀ (Φ f) = Φ (d₁ f)` for all completed chains `f`
of `H₁` if and only if the number of once-broken continuation cylinders from `p₀` to `p₁` is even
for any capped orbits `p₁` of `H₁` and `p₀` of `H₀` with `μ(p₀) = μ(p₁) - 1`. -/
theorem forall_floerDifferential_floerContinuationMap_eq_iff :
    (∀ f : NovikovModule (ZMod 2)
        (CappedOrbit.hamiltonianAction (c := c) hσ ha hD.contMDiff_right),
      floerDifferential hσ ha hc hD.contMDiff_left hD.periodic_left
          hD.contDiffOn_almostComplex_left hD.periodic_almostComplex_left hD.tames_left hnd₀
          (floerContinuationMap hσ ha hc hD hnd₀ hnd₁ f) =
        floerContinuationMap hσ ha hc hD hnd₀ hnd₁
          (floerDifferential hσ ha hc hD.contMDiff_right hD.periodic_right
            hD.contDiffOn_almostComplex_right hD.periodic_almostComplex_right hD.tames_right hnd₁
            f)) ↔
      ∀ (p₁ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H₁ t))
        (p₀ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H₀ t)),
        CappedOrbit.hamiltonianGrading hσ hc hD.contMDiff_left p₀ =
          CappedOrbit.hamiltonianGrading hσ hc hD.contMDiff_right p₁ - 1 →
        Even (Nat.card (OnceBrokenContinuationCylinder hσ hc hD.contMDiff_left hD.contMDiff_right
          J₀ J₁ H J p₁ p₀)) := by
  obtain ⟨C, hΦ⟩ := exists_hamiltonianAction_le_of_floerContinuationKernel_ne_zero (hc := hc) ha hD
  have hδ₀ := hamiltonianAction_le_add_zero_of_floerDifferentialKernel_ne_zero (hσ := hσ)
    (hc := hc) (hH := hD.contMDiff_left) ha hD.periodic_left hD.contDiffOn_almostComplex_left
    hD.periodic_almostComplex_left hD.tames_left
  have hδ₁ := hamiltonianAction_le_add_zero_of_floerDifferentialKernel_ne_zero (hσ := hσ)
    (hc := hc) (hH := hD.contMDiff_right) ha hD.periodic_right hD.contDiffOn_almostComplex_right
    hD.periodic_almostComplex_right hD.tames_right
  have hfin := finite_onceBrokenContinuationCylinder hσ ha hc hD hnd₀ hnd₁ hcont htraj₀ htraj₁
  have hΦfin := floerContinuationKernel_mem_novikovModule hσ ha hc hD hnd₀ hnd₁
  have key := kernelMap_comp_eq_kernelMap_comp_iff hΦ hΦfin hδ₀
    (floerDifferentialKernel_mem_novikovModule hσ ha hc hD.contMDiff_left hD.periodic_left
      hD.contDiffOn_almostComplex_left hD.periodic_almostComplex_left hD.tames_left hnd₀) hδ₁
    (floerDifferentialKernel_mem_novikovModule hσ ha hc hD.contMDiff_right hD.periodic_right
      hD.contDiffOn_almostComplex_right hD.periodic_almostComplex_right hD.tames_right hnd₁)
    hΦ hΦfin
  simp only [LinearMap.ext_iff, LinearMap.comp_apply, funext_iff] at key
  simp only [floerContinuationMap_eq_kernelMap hσ ha hc hD hnd₀ hnd₁ hΦ,
    floerDifferential_eq_kernelMap hσ ha hc _ _ _ _ _ _ hδ₀,
    floerDifferential_eq_kernelMap hσ ha hc _ _ _ _ _ _ hδ₁]
  refine key.trans (forall₂_congr fun p₁ p₀ ↦ ?_)
  rw [← CharTwo.add_eq_zero, ← natCast_card_onceBrokenContinuationCylinder,
    ZMod.natCast_eq_zero_iff_even,
    imp_even_natCard_iff hamiltonianGrading_eq_of_nonempty_onceBrokenContinuationCylinder]

end Closed

end TauCeti.SmoothTwoForm
