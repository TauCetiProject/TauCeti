/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Continuation.DataFamily
public import TauCeti.Geometry.Symplectic.Floer.Continuation.Index
import TauCeti.Geometry.Symplectic.Floer.Cap.Asymptotic.Cylinder.Finite
import TauCeti.Geometry.Symplectic.Floer.Continuation.FormIntegral
import TauCeti.Geometry.Symplectic.Hamiltonian.PeriodicOrbit

/-!
# The classes of the continuation cylinders of a compact family of data

Let `(M, σ)` be a closed symplectic manifold, and let `(H_p, J_p)`, for `p` in a compact set `C` of
parameters, be a family of continuation data from `(H₀, J₀)` to `(H₁, J₁)`
(`TauCeti.SmoothTwoForm.IsContinuationDataFamily`), where the one-periodic orbits of `H₀` and of
`H₁` are nondegenerate. Let `x₀` and `x₁` be contractible one-periodic orbits of `H₀` and of `H₁`,
with cap classes. This file shows that the continuation cylinders from `x₀` to `x₁`, for all the
data of the family together, represent only finitely many classes of area less than a given `L` in
the period group, also if the areas of the spherical classes are dense in `ℝ`.

By the energy identity and the bound for the curvature of a compact family, the area bounds the
energy. Cylinders of bounded energy have bounded integrals of every closed two-form, not only of `σ`
(`exists_forall_norm_rectangleIntegral_le_of_floer_of_ends_of_isCompact` in the namespace
`TauCeti.SmoothTwoForm.IsNondegenerate`), uniformly in the parameter, so their classes lie in a
bounded part of a finitely generated group. No monotonicity is assumed, nor anything of the
bubbling of spheres, nor regularity of the data.

## Main results

In the namespace `TauCeti.SmoothTwoForm`:

* `finite_setOf_exists_continuationCylinderClass_eq_and_setIntegral_floerEnergyDensity_le`: the
  cylinders of bounded energy represent finitely many classes.
* `finite_setOf_exists_continuationCylinderClass_eq_and_area_lt`: finitely many classes below every
  area level.

## References

* H. Hofer and D. A. Salamon, *Floer homology and Novikov rings*, in *The Floer memorial
  volume*, Progr. Math. 133 (1995), 483–524, on the finiteness condition for the coefficients of
  continuation maps and of the chain homotopies between them.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS, 2012,
  Section 12.1.
-/

public section

open Filter Function MeasureTheory Set Topology AlgebraicTopology HomotopyGroup
open scoped Manifold

namespace TauCeti.SmoothTwoForm

open Floer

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
  {H₀ H₁ : ℝ → M → ℝ} {J₀ J₁ : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {C : Set P} {H : P → ℝ × ℝ → M → ℝ}
  {J : P → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {x₀ : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H₀ t)) 1}
  {x₁ : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H₁ t)) 1}
  (hnd₀ : ∀ x ∈ periodicSolutions (fun t ↦ σ.hamiltonianVectorField (H₀ t)) 1,
    IsNondegenerateFixedPt I
      (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H₀ t)) 0 1) (x 0))
  (hnd₁ : ∀ x ∈ periodicSolutions (fun t ↦ σ.hamiltonianVectorField (H₁ t)) 1,
    IsNondegenerateFixedPt I
      (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H₁ t)) 0 1) (x 0))

include hnd₀ hnd₁

/-- **Bounded integrals of closed two-forms.** For a compact family of continuation data with
nondegenerate end orbits, the integrals of a closed two-form `φ` over the rectangles
`[-T, T] × [0, 1]` of the continuation cylinders of energy at most `E₀` for the members of the
family are bounded, uniformly in `T` and in the member. -/
private theorem exists_forall_norm_rectangleIntegral_le {hω : σ.IsNondegenerate}
    (hD : IsContinuationDataFamily hω H₀ H₁ J₀ J₁ C H J) (hC : IsCompact C) (E₀ : ℝ)
    (φ : closedForms I M 2) :
    ∃ B, ∀ p ∈ C, ∀ u : ℝ × ℝ → M,
      IsFiniteEnergyContinuationCylinder σ (H p) (J p) x₀.val x₁.val u →
      ∫ z in univ ×ˢ Ico 0 1, σ.floerEnergyDensity (fun _ _ ↦ 0) (H p) u z ≤ E₀ →
        ∀ T : ℝ, 0 ≤ T → ‖rectangleIntegral φ.val.val u (-T, 0) (T, 1)‖ ≤ B := by
  rcases C.eq_empty_or_nonempty with rfl | ⟨q, hq⟩
  · exact ⟨0, fun _ h ↦ h.elim⟩
  have hDq := hD.isContinuationData hq
  obtain ⟨r, hr, hr₀, hr₁⟩ := hD.exists_forall_eq
  have hsnd {J' : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {α : M}
      (h : ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α J')
        (univ ×ˢ (extChartAt I α).target)) :
      ContDiffOn ℝ 2 (almostComplexInChartAt I α fun z : ℝ × ℝ ↦ J' z.2)
        (univ ×ˢ (extChartAt I α).target) :=
    contDiffOn_almostComplexInChartAt_comp (h.of_le (by simp)) contDiff_snd
      fun _ hp ↦ ⟨mem_univ _, hp.2⟩
  obtain ⟨B, hB⟩ := hω.exists_forall_norm_rectangleIntegral_le_of_floer_of_ends_of_isCompact
    (φ.val.isSmoothForm.of_le (by simp)) ((mem_closedForms I _).mp φ.property) hC
    (fun α ↦ (hD.contDiffOn_hamiltonianVectorFieldInChartAt α).continuousOn)
    (fun α ↦ (hD.contDiffOn_almostComplex α).continuousOn) hD.tames
    (s₀ := -r) (s₁ := r) (by linarith) (fun p hp s t hs ↦ hr₀ p hp (s, t) hs)
    (fun p hp s t hs ↦ hr₁ p hp (s, t) hs) (hDq.contMDiff_left.of_le (by simp)) hDq.periodic_left
    (fun α ↦ hsnd (hDq.contDiffOn_almostComplex_left α)) hDq.periodic_almostComplex_left
    hDq.tames_left (hDq.contMDiff_right.of_le (by simp)) hDq.periodic_right
    (fun α ↦ hsnd (hDq.contDiffOn_almostComplex_right α)) hDq.periodic_almostComplex_right
    hDq.tames_right
    (fun x hx ↦ hω.eventually_forall_mem_periodicSolutions_hamiltonianVectorField_eq
      (hDq.contMDiff_left.of_le (by simp)) hx (hnd₀ x hx))
    (fun x hx ↦ hω.eventually_forall_mem_periodicSolutions_hamiltonianVectorField_eq
      (hDq.contMDiff_right.of_le (by simp)) hx (hnd₁ x hx)) E₀
  refine ⟨B, fun p hp u hu hE T hT ↦ hB p hp (a := -(T + 1)) (b := T + 1)
    ((hu.contMDiff (hD.isContinuationData hp)).contMDiffOn.of_le (by simp))
    (fun s _ t ↦ hu.apply_add_one s t) (fun z _ ↦ hu.isComplexLinearMap z) ?_
    (-T) ⟨by linarith, by linarith⟩ T ⟨by linarith, by linarith⟩ (by linarith)⟩
  refine (lintegral_mono_set (prod_mono_left (subset_univ _))).trans ?_
  rw [hu.setLIntegral_ofReal_floerEnergyDensity_eq hω (hD.tames p hp)]
  exact ENNReal.ofReal_le_ofReal hE

/-- **The continuation cylinders of bounded energy of a compact family represent finitely many
classes.** Let `σ` be a nondegenerate two-form on a closed manifold, not necessarily closed, and let
the one-periodic orbits of `H₀` and of `H₁` be nondegenerate. For a family of continuation data over
a compact set `C`, for contractible orbits `x₀`, `x₁` with cap classes `κ₀`, `κ₁` and every `E₀`,
only finitely many classes in the period group are the class of a continuation cylinder from `x₀` to
`x₁` of energy at most `E₀` for one of the data of the family. The homomorphisms `a` and `c` that
define the cap classes are arbitrary. -/
theorem finite_setOf_exists_continuationCylinderClass_eq_and_setIntegral_floerEnergyDensity_le
    {hω : σ.IsNondegenerate} (hD : IsContinuationDataFamily hω H₀ H₁ J₀ J₁ C H J)
    (hC : IsCompact C) (κ₀ : OrbitCapClass a c x₀) (κ₁ : OrbitCapClass a c x₁) (E₀ : ℝ) :
    {A : SphericalPeriodGroup a c | ∃ p ∈ C, ∃ (u : ℝ × ℝ → M)
      (hu : IsFiniteEnergyContinuationCylinder σ (H p) (J p) x₀.val x₁.val u),
        hu.cylinderClass κ₀ κ₁ = A ∧
          ∫ z in univ ×ˢ Ico 0 1, σ.floerEnergyDensity (fun _ _ ↦ 0) (H p) u z ≤ E₀}.Finite := by
  rcases C.eq_empty_or_nonempty with rfl | ⟨q, hq⟩
  · simp
  have hDq := hD.isContinuationData hq
  choose B hB using exists_forall_norm_rectangleIntegral_le (x₀ := x₀) (x₁ := x₁) hnd₀ hnd₁ hD hC E₀
  let ι := {r : P × (ℝ × ℝ → M) // r.1 ∈ C ∧
    ∃ _ : IsFiniteEnergyContinuationCylinder σ (H r.1) (J r.1) x₀.val x₁.val r.2,
      ∫ z in univ ×ˢ Ico 0 1, σ.floerEnergyDensity (fun _ _ ↦ 0) (H r.1) r.2 z ≤ E₀}
  have hp (i : ι) := hD.isContinuationData i.property.1
  have hu (i : ι) := i.property.2.choose
  -- The classes are determined by the lifted cap classes, of which there are finitely many.
  have hfin := SphericalCapClass.finite_range_transportAlong_of_forall_norm_rectangleIntegral_le
    (u := fun i : ι ↦ i.val.2) (fun i ↦ (hu i).contMDiff (hp i))
    (fun i z ↦ (hu i).apply_add_one z.1 z.2) (fun i ↦ (hu i).tendsto_cylinderLoops_atBot)
    (fun i ↦ (hu i).tendsto_cylinderLoops_atTop) (fun i ↦ ⟨_, (hu i).hasLoopLimit_atBot (hp i)⟩)
    (fun i ↦ ⟨_, (hu i).hasLoopLimit_atTop (hp i)⟩)
    (exists_isSmoothBasedCap_orbitLoop
      (hω.contMDiff_hamiltonianVectorField_uncurry le_rfl hDq.contMDiff_left) x₀)
    (exists_isSmoothBasedCap_orbitLoop
      (hω.contMDiff_hamiltonianVectorField_uncurry le_rfl hDq.contMDiff_right) x₁) B
    (fun φ i ↦ ((eventually_ge_atTop 0).mono
      (hB φ i.val.1 i.property.1 i.val.2 (hu i) i.property.2.choose_spec)).frequently)
    (OrbitCapClass.toSphericalCapClass κ₁)
  refine (hfin.image fun q ↦ κ₀ -ᵥ OrbitCapClass.toSphericalCapClass.symm q).subset ?_
  rintro _ ⟨p, hp', u, hu', rfl, hE'⟩
  refine ⟨_, ⟨⟨(p, u), hp', hu', hE'⟩, rfl⟩, ?_⟩
  dsimp only
  rw [IsFiniteEnergyContinuationCylinder.cylinderClass_def,
    ← OrbitCapClass.toSphericalCapClass_transportAlong, Equiv.symm_apply_apply]

/-- **Finitely many classes of continuation cylinders of a compact family below every area level.**
Let `a` be the integral of `σ` on spherical classes, and let the one-periodic orbits of `H₀` and of
`H₁` be nondegenerate. For a family of continuation data over a compact set `C`, for contractible
orbits `x₀`, `x₁` with cap classes `κ₀`, `κ₁` and every `L`, only finitely many classes of area less
than `L` in the period group are the class of a continuation cylinder from `x₀` to `x₁` for one of
the data of the family. The areas of the spherical classes may be dense in `ℝ`. -/
theorem finite_setOf_exists_continuationCylinderClass_eq_and_area_lt [FiniteDimensional ℝ P]
    (hσ : σ.IsSymplectic)
    (ha : ∀ y b, a (hurewiczIntHom M y 1 b) = sphereIntegralHom y hσ₁ hdσ b)
    (hD : IsContinuationDataFamily hσ.isNondegenerate H₀ H₁ J₀ J₁ C H J) (hC : IsCompact C)
    (κ₀ : OrbitCapClass a c x₀) (κ₁ : OrbitCapClass a c x₁) (L : ℝ) :
    {A : SphericalPeriodGroup a c | (∃ p ∈ C, ∃ (u : ℝ × ℝ → M)
      (hu : IsFiniteEnergyContinuationCylinder σ (H p) (J p) x₀.val x₁.val u),
        hu.cylinderClass κ₀ κ₁ = A) ∧ PeriodGroup.area _ _ A < L}.Finite := by
  rcases C.eq_empty_or_nonempty with rfl | ⟨q, hq⟩
  · simp
  have hDq := hD.isContinuationData hq
  obtain ⟨B, hB⟩ := hD.exists_forall_abs_setIntegral_hamiltonianCurvature_le hC
  -- By the energy identity a bound for the area is a bound for the energy.
  refine (finite_setOf_exists_continuationCylinderClass_eq_and_setIntegral_floerEnergyDensity_le
    hnd₀ hnd₁ hD hC κ₀ κ₁ (CappedOrbit.hamiltonianAction hσ ha hDq.contMDiff_right ⟨x₁, κ₁⟩ -
      CappedOrbit.hamiltonianAction hσ ha hDq.contMDiff_left ⟨x₀, κ₀⟩ + L + B)).subset ?_
  rintro _ ⟨⟨p, hp, u, hu, rfl⟩, hL⟩
  refine ⟨p, hp, u, hu, rfl, ?_⟩
  rw [hu.setIntegral_floerEnergyDensity_eq_action_sub_action_add_area_sub hσ ha
    (hD.isContinuationData hp) κ₀ κ₁]
  linarith [(abs_le.1 (hB p hp u hu.contMDiff_one.continuous)).1]

end TauCeti.SmoothTwoForm
