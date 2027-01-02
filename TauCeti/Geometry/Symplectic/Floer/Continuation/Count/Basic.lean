/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Continuation.Index
import TauCeti.Geometry.Symplectic.Floer.Cap.Asymptotic.Cylinder.Finite
import TauCeti.Geometry.Symplectic.Floer.Continuation.FormIntegral
import TauCeti.Geometry.Symplectic.Hamiltonian.PeriodicOrbit

/-!
# Counting rigid continuation cylinders in a closed symplectic manifold

Let `(M, σ)` be a closed symplectic manifold and let `(H, J)` be continuation data from `(H₀, J₀)`
to `(H₁, J₁)` (`TauCeti.SmoothTwoForm.IsContinuationData`). Let `x₀` and `x₁` be contractible
one-periodic orbits of `H₀` and of `H₁`, with cap classes `κ₀` and `κ₁`. For regular data the
continuation cylinders of index `0` from `x₀` to `x₁` are isolated. This file sorts them by their
class `A` in the period group relative to `κ₀` and `κ₁`
(`TauCeti.SmoothTwoForm.IsFiniteEnergyContinuationCylinder.cylinderClass`), and counts them class by
class. The counts are the coefficients of the continuation map of Floer homology.

* If the class `A` contains a cylinder of index `0`, then `μ(x₀, κ₀) = 2 c₁(A) + μ(x₁, κ₁)` for the
  gradings `μ`.
* Recapping the orbits by classes `B₀` and `B₁` shifts the class: the count in the class `A` becomes
  the count in the class `A + B₁ - B₀` for the original caps.
* If the one-periodic orbits of `H₀` and `H₁` are nondegenerate, only finitely many classes of area
  less than a given `L` have a nonzero count, also if the areas of the spherical classes are dense
  in `ℝ`. Indeed, by the energy identity the area bounds the energy, and cylinders of bounded energy
  have bounded integrals of every closed two-form, not only of `σ`
  (`exists_forall_norm_rectangleIntegral_le_of_floer_of_ends` in the namespace
  `TauCeti.SmoothTwoForm.IsNondegenerate`), so their classes lie in a bounded part of a finitely
  generated group. No monotonicity is assumed, nor anything of the bubbling of spheres.

The count is `Set.ncard`, which is `0` for an infinite set, so it is the number of cylinders only
when there are finitely many. This finiteness, for regular data, is not proved here.

## Main definitions

In the namespace `TauCeti.SmoothTwoForm`:

* `rigidContinuationCylinderSpace`: the continuation cylinders of index `0` and class `A`.
* `continuationCylinderCount`: their number.

## Main results

In the namespace `TauCeti.SmoothTwoForm`:

* `hamiltonianGrading_eq_of_nonempty_rigidContinuationCylinderSpace`: the grading of the left end.
* `rigidContinuationCylinderSpace_vadd_vadd` and `continuationCylinderCount_vadd_vadd`: the
  recapping laws.
* `finite_setOf_continuationCylinderClass_eq_and_setIntegral_floerEnergyDensity_le`: continuation
  cylinders of bounded energy represent finitely many classes.
* `finite_setOf_continuationCylinderCount_ne_zero_and_area_lt`: finitely many classes with a nonzero
  count below every area level.

## References

* H. Hofer and D. A. Salamon, *Floer homology and Novikov rings*, in *The Floer memorial
  volume*, Progr. Math. 133 (1995), 483–524, on the finiteness condition for the coefficients of
  continuation maps.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS, 2012,
  Section 12.1.
-/

public section

open Filter Function MeasureTheory Set Topology AlgebraicTopology HomotopyGroup
open scoped Manifold

namespace TauCeti.SmoothTwoForm

open Floer

section Basic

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
  (H : ℝ × ℝ → M → ℝ) (J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x))
  {x₀ : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H₀ t)) 1}
  {x₁ : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H₁ t)) 1}
  (κ₀ : OrbitCapClass a c x₀) (κ₁ : OrbitCapClass a c x₁) (A : SphericalPeriodGroup a c)

/-- The **space of rigid continuation cylinders of class `A`**: the continuation cylinders from `x₀`
to `x₁` which have index `0`, and class `A` relative to the cap classes `κ₀` and `κ₁` of the
orbits, as a subset of `C(ℝ × ℝ, M)`. -/
def rigidContinuationCylinderSpace : Set C(ℝ × ℝ, M) :=
  {u | ∃ hu : IsFiniteEnergyContinuationCylinder σ H J x₀.val x₁.val u,
    hu.index hσ hc hH₀ hH₁ κ₀ κ₁ = 0 ∧ hu.cylinderClass κ₀ κ₁ = A}

/-- The **number of rigid continuation cylinders of class `A`** from `x₀` to `x₁`, relative to the
cap classes `κ₀` and `κ₁` of the orbits. It is `0` if there are infinitely many. -/
noncomputable def continuationCylinderCount : ℕ :=
  (rigidContinuationCylinderSpace hσ hc hH₀ hH₁ H J κ₀ κ₁ A).ncard

/-- The defining equation of `TauCeti.SmoothTwoForm.continuationCylinderCount`. -/
theorem continuationCylinderCount_def : continuationCylinderCount hσ hc hH₀ hH₁ H J κ₀ κ₁ A =
    (rigidContinuationCylinderSpace hσ hc hH₀ hH₁ H J κ₀ κ₁ A).ncard :=
  (rfl)

variable {hσ hc hH₀ hH₁ H J κ₀ κ₁ A}

@[simp]
theorem mem_rigidContinuationCylinderSpace {u : C(ℝ × ℝ, M)} :
    u ∈ rigidContinuationCylinderSpace hσ hc hH₀ hH₁ H J κ₀ κ₁ A ↔
      ∃ hu : IsFiniteEnergyContinuationCylinder σ H J x₀.val x₁.val u,
        hu.index hσ hc hH₀ hH₁ κ₀ κ₁ = 0 ∧ hu.cylinderClass κ₀ κ₁ = A :=
  Iff.rfl

variable (hσ hc hH₀ hH₁ H J κ₀ κ₁) in
/-- The spaces of rigid continuation cylinders of different classes are disjoint. -/
theorem pairwise_disjoint_rigidContinuationCylinderSpace :
    Pairwise (Disjoint on rigidContinuationCylinderSpace hσ hc hH₀ hH₁ H J κ₀ κ₁) :=
  fun _ _ hA ↦ disjoint_left.2 fun _ ⟨_, _, h⟩ ⟨_, _, h'⟩ ↦ hA (h.symm.trans h')

variable (hσ hc hH₀ hH₁ H J κ₀ κ₁) in
/-- The spaces of rigid continuation cylinders of the different classes make up the set of all
continuation cylinders of index `0`. -/
theorem iUnion_rigidContinuationCylinderSpace :
    ⋃ A, rigidContinuationCylinderSpace hσ hc hH₀ hH₁ H J κ₀ κ₁ A =
      {u : C(ℝ × ℝ, M) | ∃ hu : IsFiniteEnergyContinuationCylinder σ H J x₀.val x₁.val u,
        hu.index hσ hc hH₀ hH₁ κ₀ κ₁ = 0} := by
  ext u
  simp only [mem_iUnion, mem_rigidContinuationCylinderSpace, mem_ofPred_eq]
  exact ⟨fun ⟨_, hu, h₀, _⟩ ↦ ⟨hu, h₀⟩, fun ⟨hu, h₀⟩ ↦ ⟨_, hu, h₀, rfl⟩⟩

/-- **The grading of the left end of a rigid continuation cylinder.** If the class `A` contains a
continuation cylinder of index `0`, then `μ(x₀, κ₀) = 2 c₁(A) + μ(x₁, κ₁)`. -/
theorem hamiltonianGrading_eq_of_nonempty_rigidContinuationCylinderSpace
    (h : (rigidContinuationCylinderSpace hσ hc hH₀ hH₁ H J κ₀ κ₁ A).Nonempty) :
    CappedOrbit.hamiltonianGrading hσ hc hH₀ ⟨x₀, κ₀⟩ =
      2 * PeriodGroup.chern _ _ A + CappedOrbit.hamiltonianGrading hσ hc hH₁ ⟨x₁, κ₁⟩ := by
  obtain ⟨u, hu, h₀, rfl⟩ := h
  rw [IsFiniteEnergyContinuationCylinder.index_def] at h₀
  linarith

/-- A class with a nonzero count contains a rigid continuation cylinder. -/
theorem nonempty_rigidContinuationCylinderSpace_of_continuationCylinderCount_ne_zero
    (h : continuationCylinderCount hσ hc hH₀ hH₁ H J κ₀ κ₁ A ≠ 0) :
    (rigidContinuationCylinderSpace hσ hc hH₀ hH₁ H J κ₀ κ₁ A).Nonempty :=
  nonempty_of_ncard_ne_zero h

section Recapping

variable [PathConnectedSpace M]

variable (hσ hc hH₀ hH₁ H J κ₀ κ₁ A)

/-- **The recapping law of the spaces of rigid continuation cylinders.** The cylinders of class `A`
relative to the cap classes `B₀ + κ₀` and `B₁ + κ₁` are those of class `A + B₁ - B₀` relative to
`κ₀` and `κ₁`. -/
@[simp]
theorem rigidContinuationCylinderSpace_vadd_vadd (B₀ B₁ : SphericalPeriodGroup a c) :
    rigidContinuationCylinderSpace hσ hc hH₀ hH₁ H J (B₀ +ᵥ κ₀) (B₁ +ᵥ κ₁) A =
      rigidContinuationCylinderSpace hσ hc hH₀ hH₁ H J κ₀ κ₁ (A + B₁ - B₀) := by
  ext u
  refine exists_congr fun hu ↦ ?_
  rw [hu.index_eq_index hσ hc hH₀ hH₁ _ κ₀ _ κ₁, hu.cylinderClass_vadd_vadd, sub_eq_iff_eq_add,
    eq_sub_iff_add_eq]

/-- **The recapping law of the counts.** The count in the class `A` relative to the cap classes
`B₀ + κ₀` and `B₁ + κ₁` is the count in the class `A + B₁ - B₀` relative to `κ₀` and `κ₁`. -/
@[simp]
theorem continuationCylinderCount_vadd_vadd (B₀ B₁ : SphericalPeriodGroup a c) :
    continuationCylinderCount hσ hc hH₀ hH₁ H J (B₀ +ᵥ κ₀) (B₁ +ᵥ κ₁) A =
      continuationCylinderCount hσ hc hH₀ hH₁ H J κ₀ κ₁ (A + B₁ - B₀) := by
  rw [continuationCylinderCount_def, continuationCylinderCount_def,
    rigidContinuationCylinderSpace_vadd_vadd]

end Recapping

end Basic

section Finite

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
  {H : ℝ × ℝ → M → ℝ} {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {x₀ : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H₀ t)) 1}
  {x₁ : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H₁ t)) 1}
  (hnd₀ : ∀ x ∈ periodicSolutions (fun t ↦ σ.hamiltonianVectorField (H₀ t)) 1,
    IsNondegenerateFixedPt I
      (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H₀ t)) 0 1) (x 0))
  (hnd₁ : ∀ x ∈ periodicSolutions (fun t ↦ σ.hamiltonianVectorField (H₁ t)) 1,
    IsNondegenerateFixedPt I
      (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H₁ t)) 0 1) (x 0))

include hnd₀ hnd₁

/-- **Bounded integrals of closed two-forms.** For continuation data with nondegenerate end orbits,
the integrals of a closed two-form `φ` over the rectangles `[-T, T] × [0, 1]` of the continuation
cylinders of energy at most `E₀` are bounded, uniformly in `T`. -/
private theorem exists_forall_norm_rectangleIntegral_le {hω : σ.IsNondegenerate}
    (hD : IsContinuationData hω H₀ H₁ J₀ J₁ H J) (E₀ : ℝ) (φ : closedForms I M 2) :
    ∃ C, ∀ u : ℝ × ℝ → M, IsFiniteEnergyContinuationCylinder σ H J x₀.val x₁.val u →
      ∫ z in univ ×ˢ Ico 0 1, σ.floerEnergyDensity (fun _ _ ↦ 0) H u z ≤ E₀ →
        ∀ T : ℝ, 0 ≤ T → ‖rectangleIntegral φ.val.val u (-T, 0) (T, 1)‖ ≤ C := by
  obtain ⟨r, hr, hr₀, hr₁⟩ := hD.exists_forall_eq
  have h₀ (t : ℝ) : H (-r, t) = H₀ t := (hr₀ (-r, t) le_rfl).1
  have h₁ (t : ℝ) : H (r, t) = H₁ t := (hr₁ (r, t) le_rfl).1
  obtain ⟨C, hC⟩ := hω.exists_forall_norm_rectangleIntegral_le_of_floer_of_ends
    (φ.val.isSmoothForm.of_le (by simp)) ((mem_closedForms I _).mp φ.property)
    (hD.contMDiff.of_le (by simp)) hD.apply_add_one
    (fun α ↦ (hD.contDiffOn_almostComplex α).of_le (by simp)) hD.almostComplex_add_one hD.tames
    (s₀ := -r) (s₁ := r) (by linarith) (fun s t hs ↦ (hr₀ (s, t) hs).1.trans (h₀ t).symm)
    (fun s t hs ↦ (hr₀ (s, t) hs).2.trans (hr₀ (-r, t) le_rfl).2.symm)
    (fun s t hs ↦ (hr₁ (s, t) hs).1.trans (h₁ t).symm)
    (fun s t hs ↦ (hr₁ (s, t) hs).2.trans (hr₁ (r, t) le_rfl).2.symm)
    (by
      simp only [h₀]
      exact fun x hx ↦ hω.eventually_forall_mem_periodicSolutions_hamiltonianVectorField_eq
        (hD.contMDiff_left.of_le (by simp)) hx (hnd₀ x hx))
    (by
      simp only [h₁]
      exact fun x hx ↦ hω.eventually_forall_mem_periodicSolutions_hamiltonianVectorField_eq
        (hD.contMDiff_right.of_le (by simp)) hx (hnd₁ x hx)) E₀
  refine ⟨C, fun u hu hE T hT ↦ hC (a := -(T + 1)) (b := T + 1)
    ((hu.contMDiff hD).contMDiffOn.of_le (by simp)) (fun s _ t ↦ hu.apply_add_one s t)
    (fun z _ ↦ hu.isComplexLinearMap z) ?_ (-T) ⟨by linarith, by linarith⟩ T
    ⟨by linarith, by linarith⟩ (by linarith)⟩
  refine (lintegral_mono_set (prod_mono_left (subset_univ _))).trans ?_
  rw [hu.setLIntegral_ofReal_floerEnergyDensity_eq hω hD.tames]
  exact ENNReal.ofReal_le_ofReal hE

/-- **Continuation cylinders of bounded energy represent finitely many classes.** Let `σ` be a
nondegenerate two-form on a closed manifold, not necessarily closed, and let the one-periodic orbits
of `H₀` and of `H₁` be nondegenerate. For contractible orbits `x₀`, `x₁` with cap classes `κ₀`, `κ₁`
and every `E₀`, only finitely many classes in the period group are the class of a continuation
cylinder from `x₀` to `x₁` of energy at most `E₀`. The homomorphisms `a` and `c` that define the cap
classes are arbitrary. -/
theorem finite_setOf_continuationCylinderClass_eq_and_setIntegral_floerEnergyDensity_le
    {hω : σ.IsNondegenerate} (hD : IsContinuationData hω H₀ H₁ J₀ J₁ H J)
    (κ₀ : OrbitCapClass a c x₀) (κ₁ : OrbitCapClass a c x₁) (E₀ : ℝ) :
    {A : SphericalPeriodGroup a c | ∃ (u : ℝ × ℝ → M)
      (hu : IsFiniteEnergyContinuationCylinder σ H J x₀.val x₁.val u), hu.cylinderClass κ₀ κ₁ = A ∧
        ∫ z in univ ×ˢ Ico 0 1, σ.floerEnergyDensity (fun _ _ ↦ 0) H u z ≤ E₀}.Finite := by
  choose C hC using exists_forall_norm_rectangleIntegral_le (x₀ := x₀) (x₁ := x₁) hnd₀ hnd₁ hD E₀
  let ι := {u : ℝ × ℝ → M // ∃ _ : IsFiniteEnergyContinuationCylinder σ H J x₀.val x₁.val u,
    ∫ z in univ ×ˢ Ico 0 1, σ.floerEnergyDensity (fun _ _ ↦ 0) H u z ≤ E₀}
  have hu (i : ι) := i.property.choose
  -- The classes are determined by the lifted cap classes, of which there are finitely many.
  have hfin := SphericalCapClass.finite_range_transportAlong_of_forall_norm_rectangleIntegral_le
    (u := fun i : ι ↦ i.val) (fun i ↦ (hu i).contMDiff hD)
    (fun i z ↦ (hu i).apply_add_one z.1 z.2) (fun i ↦ (hu i).tendsto_cylinderLoops_atBot)
    (fun i ↦ (hu i).tendsto_cylinderLoops_atTop) (fun i ↦ ⟨_, (hu i).hasLoopLimit_atBot hD⟩)
    (fun i ↦ ⟨_, (hu i).hasLoopLimit_atTop hD⟩)
    (exists_isSmoothBasedCap_orbitLoop
      (hω.contMDiff_hamiltonianVectorField_uncurry le_rfl hD.contMDiff_left) x₀)
    (exists_isSmoothBasedCap_orbitLoop
      (hω.contMDiff_hamiltonianVectorField_uncurry le_rfl hD.contMDiff_right) x₁) C
    (fun φ i ↦ ((eventually_ge_atTop 0).mono
      (hC φ i.val (hu i) i.property.choose_spec)).frequently)
    (OrbitCapClass.toSphericalCapClass κ₁)
  refine (hfin.image fun q ↦ κ₀ -ᵥ OrbitCapClass.toSphericalCapClass.symm q).subset ?_
  rintro _ ⟨u, hu', rfl, hE'⟩
  refine ⟨_, ⟨⟨u, hu', hE'⟩, rfl⟩, ?_⟩
  dsimp only
  rw [IsFiniteEnergyContinuationCylinder.cylinderClass_def,
    ← OrbitCapClass.toSphericalCapClass_transportAlong, Equiv.symm_apply_apply]

/-- **Finitely many classes of continuation cylinders below every area level.** Let `a` be the
integral of `σ` on spherical classes, and let the one-periodic orbits of `H₀` and of `H₁` be
nondegenerate. For contractible orbits `x₀`, `x₁` with cap classes `κ₀`, `κ₁` and every `L`, only
finitely many classes of area less than `L` in the period group are the class of a continuation
cylinder from `x₀` to `x₁`. The areas of the spherical classes may be dense in `ℝ`. -/
theorem finite_setOf_continuationCylinderClass_eq_and_area_lt (hσ : σ.IsSymplectic)
    (ha : ∀ y b, a (hurewiczIntHom M y 1 b) = sphereIntegralHom y hσ₁ hdσ b)
    (hD : IsContinuationData hσ.isNondegenerate H₀ H₁ J₀ J₁ H J)
    (κ₀ : OrbitCapClass a c x₀) (κ₁ : OrbitCapClass a c x₁) (L : ℝ) :
    {A : SphericalPeriodGroup a c | (∃ (u : ℝ × ℝ → M)
      (hu : IsFiniteEnergyContinuationCylinder σ H J x₀.val x₁.val u), hu.cylinderClass κ₀ κ₁ = A) ∧
        PeriodGroup.area _ _ A < L}.Finite := by
  obtain ⟨C, hC⟩ := hD.exists_forall_abs_setIntegral_hamiltonianCurvature_le
  -- By the energy identity a bound for the area is a bound for the energy.
  refine (finite_setOf_continuationCylinderClass_eq_and_setIntegral_floerEnergyDensity_le hnd₀ hnd₁
    hD κ₀ κ₁ (CappedOrbit.hamiltonianAction hσ ha hD.contMDiff_right ⟨x₁, κ₁⟩ -
      CappedOrbit.hamiltonianAction hσ ha hD.contMDiff_left ⟨x₀, κ₀⟩ + L + C)).subset ?_
  rintro _ ⟨⟨u, hu, rfl⟩, hL⟩
  refine ⟨u, hu, rfl, ?_⟩
  rw [hu.setIntegral_floerEnergyDensity_eq_action_sub_action_add_area_sub hσ ha hD κ₀ κ₁]
  linarith [(abs_le.1 (hC u hu.contMDiff_one.continuous).2).1]

/-- **Finitely many classes below every area level have a nonzero count.** Let `σ` be a symplectic
form on a closed manifold `M`, and `a` its integral on spherical classes. For continuation data
between Hamiltonians `H₀` and `H₁` with nondegenerate one-periodic orbits, for contractible orbits
`x₀`, `x₁` with cap classes `κ₀`, `κ₁` and for every `L`, only finitely many classes of area less
than `L` have a nonzero count of rigid continuation cylinders. -/
theorem finite_setOf_continuationCylinderCount_ne_zero_and_area_lt (hσ : σ.IsSymplectic)
    (ha : ∀ y b, a (hurewiczIntHom M y 1 b) = sphereIntegralHom y hσ₁ hdσ b)
    (hc : ∀ y b, c (hurewiczIntHom M y 1 b) = hσ.isNondegenerate.firstChernHom y b)
    (hD : IsContinuationData hσ.isNondegenerate H₀ H₁ J₀ J₁ H J)
    (κ₀ : OrbitCapClass a c x₀) (κ₁ : OrbitCapClass a c x₁) (L : ℝ) :
    {A | continuationCylinderCount hσ hc hD.contMDiff_left hD.contMDiff_right H J κ₀ κ₁ A ≠ 0 ∧
      PeriodGroup.area _ _ A < L}.Finite := by
  refine (finite_setOf_continuationCylinderClass_eq_and_area_lt hnd₀ hnd₁ hσ ha hD κ₀ κ₁ L).subset
    fun A ⟨hA, hL⟩ ↦ ⟨?_, hL⟩
  obtain ⟨u, hu, -, huA⟩ :=
    nonempty_rigidContinuationCylinderSpace_of_continuationCylinderCount_ne_zero hA
  exact ⟨u, hu, huA⟩

end Finite

end TauCeti.SmoothTwoForm
