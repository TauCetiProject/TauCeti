/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Plane.ModuliSpace.Manifold.Count.Basic
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Count.Differential

/-!
# The mod-two unit chain in a closed symplectic manifold

Let `(M, σ)` be a closed symplectic manifold of dimension `2n`, let `H` be a smooth Hamiltonian of
period one with nondegenerate one-periodic orbits, and let `K` and `J` be smooth Floer data on the
negative PSS plane, whose end is at `s → -∞`, equal to `H(t) dt` and `J_e(t)` far out on the end,
with `J` tamed by `σ`. This file defines the unit chain

`e = ∑ #{u} (x, κ)`,

the sum over the capped contractible orbits `(x, κ)` of `H`, where `u` runs over the rigid Floer
planes with the orbit `x` which sweep out the cap class `κ`. The numbers are the counts of
`TauCeti.SmoothTwoForm.floerPlaneCount`, read modulo two.

* **The chain is defined.** It is a completed combination of capped orbits
  (`TauCeti.NovikovModule` for the potential `TauCeti.Floer.CappedOrbit.hamiltonianAction`): only
  finitely many capped orbits of action at least a given level have a nonzero coefficient, also if
  the periods of the action are dense in `ℝ`. No reference caps are chosen.
* **It is filtered and graded.** Its capped orbits have action at most `C`, if the integrated
  curvature of `K` is at least `-C`, and they have grading `μ = n`, that is, cochain degree
  `n - μ = 0`.
* **Its differential counts once-broken planes.** Such a broken plane with the capped output `p₀`
  is a rigid plane with a capped orbit `p₁`, together with a Floer trajectory of index one, up to
  translation, from the orbit of `p₀` to that of `p₁`, along which the cap of `p₀` is obtained from
  that of `p₁`. If the rigid planes and trajectories are finite in number, so are the once-broken
  planes with a given output, and their number modulo two is the coefficient of `p₀` in the Floer
  differential of `e` (`TauCeti.SmoothTwoForm.floerDifferential`). So `e` is a cycle if and only if
  these numbers are even for all `p₀` with `μ(p₀) = n - 1`.

The coefficients are numbers of planes when these are finite in number: see
`TauCeti.SmoothTwoForm.finite_rigidFloerPlaneSpace` for monotone manifolds. A coefficient for which
there are infinitely many planes is `0` by convention, and then the chain has no geometric meaning.
The construction itself does not need the finiteness. That the numbers of once-broken planes are
even for regular data, by gluing, is not proved here, nor that the class of `e` is a unit for the
pair-of-pants product `TauCeti.SmoothTwoForm.pairOfPantsProduct`. For symplectic vector spaces the
corresponding chain is `TauCeti.SymplecticForm.planeUnitChain`.

## Main definitions

In the namespace `TauCeti.SmoothTwoForm`:

* `planeUnitChain`: the unit chain.
* `BrokenPlaneSpace`: the once-broken planes with a given capped output orbit.

## Main results

In the namespace `TauCeti.SmoothTwoForm`:

* `planeUnitChain_apply_val`: the coefficients of the unit chain.
* `planeUnitChain_mem_potentialFiltration`: the bound on the action.
* `planeUnitChain_mem_gradeBy`: the unit chain has cochain degree `0`.
* `finite_brokenPlaneSpace`: finiteness of the once-broken planes.
* `floerDifferential_planeUnitChain_apply_val`: the differential of the unit chain counts
  once-broken planes.
* `floerDifferential_planeUnitChain_eq_zero_iff`: the unit chain is a cycle exactly when once-broken
  planes are even in number.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200.
* H. Hofer and D. A. Salamon, *Floer homology and Novikov rings*, in *The Floer memorial
  volume*, Progr. Math. 133 (1995), 483–524, on the completed Floer complex.
-/

public section

noncomputable section

open Complex Filter Function MeasureTheory Set Topology AlgebraicTopology HomotopyGroup
open TauCeti.Complex (realChart)
open scoped Manifold

namespace TauCeti.SmoothTwoForm

open Floer Floer.PSSPlane NovikovModule

section Broken

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M]
  [CompactSpace M] [T2Space M] {σ : SmoothTwoForm I M}
  {a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {H : ℝ → M → ℝ}

/-- The **once-broken Floer planes** with the capped output orbit `p₀`: a Floer trajectory of index
one, up to translation, from the orbit of `p₀` to that of a capped orbit `p₁`, along which the cap
of `p₀` is obtained from that of `p₁`, and a rigid Floer plane on the negative plane with the capped
orbit `p₁`. The structures of the trajectory are `J_e`, which for the broken planes that are limits
of Floer planes are those of `J` on the end. -/
abbrev BrokenPlaneSpace (hσ : σ.IsSymplectic)
    (hc : ∀ y b, c (hurewiczIntHom M y 1 b) = hσ.isNondegenerate.firstChernHom y b)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry H))
    (K : ℂ → M → ℂ →L[ℝ] ℝ) (J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x))
    (Jₑ : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x))
    (p₀ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H t)) : Type :=
  Σ p₁ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H t),
    rigidFloerTrajectorySpace hσ hc hHs Jₑ p₀.2 p₁.2 0 ×
      rigidFloerPlaneSpace hσ hc hHs .negative K J p₁.2

/-- If the capped orbits in the middle of the once-broken planes with output `p₀` lie in a finite
set `S`, and the rigid spaces are finite, then the once-broken planes are finite in number, and are
counted by a sum over `S`. -/
private theorem finite_and_card_brokenPlaneSpace {hσ : σ.IsSymplectic}
    {hc : ∀ y b, c (hurewiczIntHom M y 1 b) = hσ.isNondegenerate.firstChernHom y b}
    {hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry H)}
    {K : ℂ → M → ℂ →L[ℝ] ℝ} {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {Jₑ : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {p₀ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H t)}
    {S : Finset (CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H t))}
    (hS : ∀ p₁, (rigidFloerTrajectorySpace hσ hc hHs Jₑ p₀.2 p₁.2 0).Nonempty →
      (rigidFloerPlaneSpace hσ hc hHs .negative K J p₁.2).Nonempty → p₁ ∈ S)
    (htraj : ∀ p₁ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H t),
      (rigidFloerTrajectorySpace hσ hc hHs Jₑ p₀.2 p₁.2 0).Finite)
    (hplane : ∀ q : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H t),
      (rigidFloerPlaneSpace hσ hc hHs .negative K J q.2).Finite) :
    Finite (BrokenPlaneSpace hσ hc hHs K J Jₑ p₀) ∧
      Nat.card (BrokenPlaneSpace hσ hc hHs K J Jₑ p₀) =
        ∑ p₁ ∈ S, floerTrajectoryCount hσ hc hHs Jₑ p₀.2 p₁.2 0 *
          floerPlaneCount hσ hc hHs .negative K J p₁.2 := by
  have (p₁ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H t)) := (htraj p₁).to_subtype
  have (p₁ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H t)) := (hplane p₁).to_subtype
  let e := Equiv.sigmaSubtypeEquivOfSubset
    (fun p₁ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H t) ↦
      rigidFloerTrajectorySpace hσ hc hHs Jₑ p₀.2 p₁.2 0 ×
        rigidFloerPlaneSpace hσ hc hHs .negative K J p₁.2)
    (· ∈ S) fun p₁ b ↦ hS p₁ ⟨_, b.1.property⟩ ⟨_, b.2.property⟩
  refine ⟨.of_equiv _ e, ?_⟩
  rw [← Nat.card_congr e, Nat.card_sigma]
  refine (Finset.sum_congr rfl fun p₁ _ ↦ ?_).trans (Finset.sum_coe_sort S _)
  rw [Nat.card_prod, Nat.card_coe_set_eq, Nat.card_coe_set_eq, floerTrajectoryCount_def,
    floerPlaneCount_def]

end Broken

-- De Rham's theorem is available for model spaces in `Type`.
variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M]
  [CompactSpace M] [T2Space M] {σ : SmoothTwoForm I M}
  {hσ₁ : IsSmoothForm I 1 σ.val} {hdσ : mextDeriv σ.val = 0}
  {a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {K : ℂ → M → ℂ →L[ℝ] ℝ} {H : ℝ → M → ℝ} {T₀ : ℝ}
  {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {Jₑ : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  (hσ : σ.IsSymplectic)
  (ha : ∀ y b, a (hurewiczIntHom M y 1 b) = sphereIntegralHom y hσ₁ hdσ b)
  (hc : ∀ y b, c (hurewiczIntHom M y 1 b) = hσ.isNondegenerate.firstChernHom y b)
  (hK : ∀ v : ℂ, ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞)
    (uncurry fun z x ↦ K (equivRealProdCLM.symm z) x v))
  (hKH : ∀ w x, w ≠ 0 → T₀ ≤ negative.endSign * (negative.endCoord w).re →
    K w x = H (negative.endCoord w).im x • negative.endAngularForm w)
  (hH : Periodic H 1)
  (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry H))
  (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α J)
    (univ ×ˢ (extChartAt I α).target))
  (hJt : ∀ z x, (hσ.isNondegenerate.symplecticFormAt x).Tames (J z x))
  (hJe : ∀ ζ : ℝ × ℝ, T₀ ≤ negative.endSign * ζ.1 → ∀ y,
    J (realChart negative.cylindricalEndLift ζ) y = Jₑ ζ.2 y)
  (hnd : ∀ y ∈ periodicSolutions (fun t ↦ σ.hamiltonianVectorField (H t)) 1,
    IsNondegenerateFixedPt I
      (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H t)) 0 1) (y 0))

section Chain

include hK hKH hH hJ hJt hJe hnd in
/-- Only finitely many capped orbits of action at least `L` are those of a rigid Floer plane on the
negative plane. -/
theorem finite_setOf_nonempty_rigidFloerPlaneSpace_negative_and_le_hamiltonianAction (L : ℝ) :
    {q : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H t) |
      (rigidFloerPlaneSpace hσ hc hHs .negative K J q.2).Nonempty ∧
        L ≤ CappedOrbit.hamiltonianAction hσ ha hHs q}.Finite := by
  refine (finite_setOf_capClass_eq_and_endSign_mul_hamiltonianAction_le hK hKH hH hHs hJ hJe hnd hσ
    ha hJt (-L)).subset ?_
  rintro q ⟨⟨f, hfq⟩, hL⟩
  obtain ⟨hf, -, hq⟩ := mem_rigidFloerPlaneSpace.1 hfq
  exact ⟨⟨f, hf, hq⟩, by simpa using hL⟩

/-- **The mod-two unit chain** of a closed symplectic manifold: the completed combination of the
capped contractible orbits `(x, κ)` of `H` whose coefficient at `(x, κ)` is the number modulo two of
rigid Floer planes on the negative plane with the orbit `x` which sweep out the cap class `κ`
(`TauCeti.SmoothTwoForm.planeUnitChain_apply_val`), read as `0` if there are infinitely many
(`TauCeti.SmoothTwoForm.floerPlaneCount`). -/
def planeUnitChain :
    NovikovModule (ZMod 2) (CappedOrbit.hamiltonianAction (c := c) hσ ha hHs) :=
  ⟨fun q ↦ floerPlaneCount hσ hc hHs .negative K J q.2, mem_iff_finite_ge.2 fun L ↦
    (finite_setOf_nonempty_rigidFloerPlaneSpace_negative_and_le_hamiltonianAction hσ ha hc hK hKH hH
      hHs hJ hJt hJe hnd L).subset fun _ ⟨hq, hL⟩ ↦
        ⟨nonempty_rigidFloerPlaneSpace_of_floerPlaneCount_ne_zero fun h ↦ hq (by simp [h]), hL⟩⟩

/-- The coefficient of a capped orbit in the unit chain is the number modulo two of rigid Floer
planes on the negative plane with this capped orbit, or `0` if there are infinitely many. -/
@[simp]
theorem planeUnitChain_apply_val
    (q : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H t)) :
    (planeUnitChain hσ ha hc hK hKH hH hHs hJ hJt hJe hnd).val q =
      floerPlaneCount hσ hc hHs .negative K J q.2 :=
  (rfl)

variable {hσ ha hc hK hKH hH hHs hJ hJt hJe hnd} in
/-- A capped orbit in the support of the unit chain is that of a rigid Floer plane on the negative
plane. -/
theorem nonempty_rigidFloerPlaneSpace_of_planeUnitChain_apply_val_ne_zero
    {q : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H t)}
    (h : (planeUnitChain hσ ha hc hK hKH hH hHs hJ hJt hJe hnd).val q ≠ 0) :
    (rigidFloerPlaneSpace hσ hc hHs .negative K J q.2).Nonempty :=
  nonempty_rigidFloerPlaneSpace_of_floerPlaneCount_ne_zero fun h₀ ↦
    h (by rw [planeUnitChain_apply_val, h₀, Nat.cast_zero])

/-- **The action of the unit chain.** If the integrated curvature of `K` along every map from the
plane to `M` is at least `-C`, then the unit chain is supported on capped orbits of action at most
`C`. -/
theorem planeUnitChain_mem_potentialFiltration {C : ℝ}
    (hC : ∀ u : ℝ × ℝ → M, Continuous u →
      -C ≤ ∫ z, σ.hamiltonianCurvature (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) z (u z)) :
    planeUnitChain hσ ha hc hK hKH hH hHs hJ hJt hJe hnd ∈
      potentialFiltration (ZMod 2) (CappedOrbit.hamiltonianAction (c := c) hσ ha hHs) C := by
  refine mem_potentialFiltration.2 fun q hq ↦ by_contra fun h ↦ hq.not_ge ?_
  obtain ⟨f, hfq⟩ := nonempty_rigidFloerPlaneSpace_of_planeUnitChain_apply_val_ne_zero h
  obtain ⟨hf, -, hfq⟩ := mem_rigidFloerPlaneSpace.1 hfq
  have := hf.neg_le_endSign_mul_hamiltonianAction (c := c) hσ ha hK hKH hH hHs hJ hJt hJe
    (hC f f.continuous)
  rw [hfq] at this
  simpa using this

/-- **The unit chain has cochain degree `0`**, for the cochain degree `n - μ` of capped orbits,
where `2n` is the dimension of the manifold. -/
theorem planeUnitChain_mem_gradeBy :
    planeUnitChain hσ ha hc hK hKH hH hHs hJ hJt hJe hnd ∈
      gradeBy (ZMod 2) (CappedOrbit.hamiltonianAction (c := c) hσ ha hHs)
        (fun q ↦ (Module.finrank ℝ E / 2 : ℕ) - CappedOrbit.hamiltonianGrading hσ hc hHs q) 0 :=
  mem_gradeBy_iff.2 fun _ h ↦ sub_eq_zero.2
    (hamiltonianGrading_eq_of_nonempty_rigidFloerPlaneSpace_negative
      (nonempty_rigidFloerPlaneSpace_of_planeUnitChain_apply_val_ne_zero h)).symm

end Chain

section Differential

-- The properties of `J_e` follow from those of `J`, but the Floer differential takes them as
-- arguments.
variable
  (hJₑ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α Jₑ)
    (univ ×ˢ (extChartAt I α).target))
  (hJₑper : Periodic Jₑ 1) (hJₑt : ∀ t x, (hσ.isNondegenerate.symplecticFormAt x).Tames (Jₑ t x))
  (hplane : ∀ q : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H t),
    (rigidFloerPlaneSpace hσ hc hHs .negative K J q.2).Finite)

include ha hK hKH hH hJ hJt hJe hnd hJₑ hJₑper hJₑt

/-- For a given output `p₀`, only finitely many capped orbits `p₁` occur in the middle of a
once-broken Floer plane. -/
private theorem finite_setOf_nonempty_brokenPlaneSpace
    (p₀ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H t)) :
    {p₁ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H t) |
      (rigidFloerTrajectorySpace hσ hc hHs Jₑ p₀.2 p₁.2 0).Nonempty ∧
        (rigidFloerPlaneSpace hσ hc hHs .negative K J p₁.2).Nonempty}.Finite := by
  refine (finite_setOf_nonempty_rigidFloerPlaneSpace_negative_and_le_hamiltonianAction hσ ha hc hK
    hKH hH hHs hJ hJt hJe hnd (CappedOrbit.hamiltonianAction hσ ha hHs p₀)).subset
      fun p₁ ⟨hw, hu⟩ ↦ ⟨hu, ?_⟩
  -- The trajectory lowers the action from `p₁` to `p₀`.
  simpa using (hamiltonianAction_lt_add_area_of_nonempty_rigidFloerTrajectorySpace ha hH hJₑ hJₑper
    hJₑt hw).le

include hplane

/-- **Finiteness of the once-broken Floer planes.** If there are finitely many rigid Floer planes
with every capped orbit, and finitely many trajectories of index one, up to translation, from the
capped orbit `p₀` to every other one, then there are finitely many once-broken Floer planes with the
capped output `p₀`. -/
theorem finite_brokenPlaneSpace {p₀ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H t)}
    (htraj : ∀ p₁ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H t),
      (rigidFloerTrajectorySpace hσ hc hHs Jₑ p₀.2 p₁.2 0).Finite) :
    Finite (BrokenPlaneSpace hσ hc hHs K J Jₑ p₀) := by
  have hS := finite_setOf_nonempty_brokenPlaneSpace hσ ha hc hK hKH hH hHs hJ hJt hJe hnd hJₑ hJₑper
    hJₑt p₀
  exact (finite_and_card_brokenPlaneSpace (fun _ hw hu ↦ hS.mem_toFinset.2 ⟨hw, hu⟩) htraj hplane).1

variable [PathConnectedSpace M]
  [Finite (contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H t)) 1)]

/-- **The differential of the unit chain counts once-broken planes.** Suppose that there are
finitely many rigid Floer planes with every capped orbit, and finitely many trajectories of index
one, up to translation, from the capped orbit `p₀` to every other one. Then the coefficient of `p₀`
in the Floer differential of the unit chain is the number modulo two of once-broken Floer planes
with the capped output `p₀`. -/
theorem floerDifferential_planeUnitChain_apply_val
    {p₀ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H t)}
    (htraj : ∀ p₁ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H t),
      (rigidFloerTrajectorySpace hσ hc hHs Jₑ p₀.2 p₁.2 0).Finite) :
    (floerDifferential hσ ha hc hHs hH hJₑ hJₑper hJₑt hnd
      (planeUnitChain hσ ha hc hK hKH hH hHs hJ hJt hJe hnd)).val p₀ =
        Nat.card (BrokenPlaneSpace hσ hc hHs K J Jₑ p₀) := by
  have hS := finite_setOf_nonempty_brokenPlaneSpace hσ ha hc hK hKH hH hHs hJ hJt hJe hnd hJₑ hJₑper
    hJₑt p₀
  rw [floerDifferential_apply_val, (finite_and_card_brokenPlaneSpace
    (fun _ hw hu ↦ hS.mem_toFinset.2 ⟨hw, hu⟩) htraj hplane).2, Nat.cast_sum]
  refine (finsum_eq_sum_of_support_subset _ fun p₁ hp₁ ↦ ?_).trans
    (Finset.sum_congr rfl fun p₁ _ ↦ ?_)
  · rw [hS.coe_toFinset]
    exact ⟨nonempty_rigidFloerTrajectorySpace_of_floerDifferentialKernel_ne_zero
      (right_ne_zero_of_mul hp₁),
      nonempty_rigidFloerPlaneSpace_of_planeUnitChain_apply_val_ne_zero (left_ne_zero_of_mul hp₁)⟩
  · rw [planeUnitChain_apply_val, floerDifferentialKernel_def, Nat.cast_mul, mul_comm]

/-- **The unit chain is a cycle exactly when once-broken planes are even in number.** Suppose that
there are finitely many rigid Floer planes with every capped orbit, and finitely many trajectories
of index one, up to translation, between any two capped orbits. The Floer differential of the unit
chain vanishes if and only if, for every capped orbit `p₀` with `μ(p₀) = n - 1`, where `2n` is the
dimension of the manifold, the number of once-broken Floer planes with the capped output `p₀` is
even. -/
theorem floerDifferential_planeUnitChain_eq_zero_iff
    (htraj : ∀ p₀ p₁ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H t),
      (rigidFloerTrajectorySpace hσ hc hHs Jₑ p₀.2 p₁.2 0).Finite) :
    floerDifferential hσ ha hc hHs hH hJₑ hJₑper hJₑt hnd
        (planeUnitChain hσ ha hc hK hKH hH hHs hJ hJt hJe hnd) = 0 ↔
      ∀ p₀ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H t),
        CappedOrbit.hamiltonianGrading hσ hc hHs p₀ = (Module.finrank ℝ E / 2 : ℕ) - 1 →
          Even (Nat.card (BrokenPlaneSpace hσ hc hHs K J Jₑ p₀)) := by
  simp_rw [← ZMod.natCast_eq_zero_iff_even]
  have hcount (p₀) := floerDifferential_planeUnitChain_apply_val hσ ha hc hK hKH hH hHs hJ hJt hJe
    hnd hJₑ hJₑper hJₑt hplane (htraj p₀)
  refine ⟨fun h p₀ _ ↦ by rw [← hcount, h]; rfl, fun h ↦ Subtype.ext (funext fun p₀ ↦ ?_)⟩
  by_cases hp₀ : CappedOrbit.hamiltonianGrading hσ hc hHs p₀ = (Module.finrank ℝ E / 2 : ℕ) - 1
  · exact (hcount p₀).trans (h p₀ hp₀)
  · -- The unit chain has cochain degree `0`, so its differential has cochain degree `1`.
    refine val_eq_zero_of_mem_gradeBy (floerDifferential_mem_gradeBy hσ ha hc hHs hH hJₑ hJₑper hJₑt
      hnd (planeUnitChain_mem_gradeBy hσ ha hc hK hKH hH hHs hJ hJt hJe hnd)) fun h₁ ↦ hp₀ ?_
    linarith

end Differential

end TauCeti.SmoothTwoForm
