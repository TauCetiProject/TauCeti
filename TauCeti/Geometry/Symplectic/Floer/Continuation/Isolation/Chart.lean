/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Continuation.Index
public import TauCeti.Geometry.Symplectic.Floer.CovariantLinearization.UniformChart.Cylinder
import TauCeti.Analysis.Fredholm.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Existence
import TauCeti.Geometry.Symplectic.Floer.Cylinder.UnitaryFrame.Chart
import TauCeti.Geometry.Symplectic.Floer.Cylinder.UnitaryFrame.Linearization

/-!
# Charts along a continuation cylinder with uniform coefficients

Let `(M, σ)` be a closed symplectic manifold, let `(H, J)` be continuation data from `(H₀, J₀)` to
`(H₁, J₁)` with `J` compatible with `σ`, and let `u` be a continuation cylinder between contractible
nondegenerate orbits. This file shows that `u` has a chart `Φ : (ℝ × ℝ) × F → M` with uniform
coefficients for the flat metric `ds² + dt²` and of period one in `t`
(`TauCeti.SmoothTwoForm.IsFloerChart`), in which the linearized Floer operator is Fredholm with
index the index of `u` (`TauCeti.SmoothTwoForm.IsFiniteEnergyContinuationCylinder.index`). In such a
chart the Floer equation near `u` is an equation for sections `ξ : ℝ × S¹ → F`. If `u` has index
`0`, then it is nondegenerate, that is, the operator is an isomorphism, as soon as the operator is
onto.

## Main results

In the namespace `TauCeti.SmoothTwoForm.IsFiniteEnergyContinuationCylinder`:

* `exists_isFloerChart`: every continuation cylinder between nondegenerate contractible orbits has
  such a chart, in which the linearized Floer operator `W^{1,q}(ℝ × S¹, F) → L^q(ℝ × S¹, F)` is
  Fredholm for `2 ≤ q < ∞`, and for `q = 2` has index the index of `u`.
* `exists_isFloerChart_hasBijectiveCylinderFloerLinearization_of_surjective`: if the index is `0`,
  then it is enough for nondegeneracy that the operator for `q = 2` is onto.

This is the cylinder counterpart of
`TauCeti.Geometry.Symplectic.Floer.Plane.ModuliSpace.Manifold.Chart`, whose statements are adapted
here.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. **7** (1999), 143–229, Lectures 2 and 3, on the linearized operator along Floer
  cylinders and on continuation maps.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Sections 3.1 and 3.5, on the operator in exponential charts.
-/

public section

noncomputable section

open AlgebraicTopology Bundle Complex CovariantDerivative Filter Function HomotopyGroup Module Set
  TauCeti.Floer TauCeti.Manifold
open TauCeti.StripSobolev (stripMeasure)
open scoped ENNReal Manifold Topology

namespace TauCeti.SmoothTwoForm.IsFiniteEnergyContinuationCylinder

attribute [local instance] InnerProductSpace.complexToReal

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M]
  [CompactSpace M] [T2Space M] {σ : SmoothTwoForm I M}
  {a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {H₀ H₁ : ℝ → M → ℝ} {J₀ J₁ : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {H : ℝ × ℝ → M → ℝ} {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {x₀ : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H₀ t)) 1}
  {x₁ : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H₁ t)) 1}
  {u : ℝ × ℝ → M}

/-! ### The velocities at the ends -/

section Velocity

variable {hω : σ.IsNondegenerate} {y₀ y₁ : ℝ → M}

/-- The velocity `∂ₛu` of a continuation cylinder converges to `0` as `s → ∞`. -/
theorem tendsto_curveVelocity_fst_atTop (hD : IsContinuationData hω H₀ H₁ J₀ J₁ H J)
    (hu : IsFiniteEnergyContinuationCylinder σ H J y₀ y₁ u) (t : ℝ) :
    Tendsto (fun z : ℝ × ℝ ↦ (⟨u z, curveVelocity I (fun s ↦ u (s, z.2)) z.1⟩ : TangentBundle I M))
      (atTop ×ˢ 𝓝 t) (𝓝 ⟨y₁ t, 0⟩) := by
  have h := hu.tendsto_tangentBundle_mfderiv_atTop hD t (1, 0)
  rw [zero_smul] at h
  exact h.congr fun z ↦ by
    rw [curveVelocity_eq_mfderiv_fst (f := fun s t ↦ u (s, t))
      (hu.contMDiff_one.mdifferentiable one_ne_zero _)]

/-- The velocity `∂ₛu` of a continuation cylinder converges to `0` as `s → -∞`. -/
theorem tendsto_curveVelocity_fst_atBot (hD : IsContinuationData hω H₀ H₁ J₀ J₁ H J)
    (hu : IsFiniteEnergyContinuationCylinder σ H J y₀ y₁ u) (t : ℝ) :
    Tendsto (fun z : ℝ × ℝ ↦ (⟨u z, curveVelocity I (fun s ↦ u (s, z.2)) z.1⟩ : TangentBundle I M))
      (atBot ×ˢ 𝓝 t) (𝓝 ⟨y₀ t, 0⟩) := by
  have h := hu.tendsto_tangentBundle_mfderiv_atBot hD t (1, 0)
  rw [zero_smul] at h
  exact h.congr fun z ↦ by
    rw [curveVelocity_eq_mfderiv_fst (f := fun s t ↦ u (s, t))
      (hu.contMDiff_one.mdifferentiable one_ne_zero _)]

end Velocity

/-! ### The chart -/

variable (hσ : σ.IsSymplectic)
  (hc : ∀ y b, c (hurewiczIntHom M y 1 b) = hσ.isNondegenerate.firstChernHom y b)
  (hF : finrank ℝ F = finrank ℝ E)
  (hD : IsContinuationData hσ.isNondegenerate H₀ H₁ J₀ J₁ H J)
  (hJσ : ∀ z x, (hσ.isNondegenerate.symplecticFormAt x).Compatible (J z x))
  (hu : IsFiniteEnergyContinuationCylinder σ H J x₀.val x₁.val u)

/-- The period one of a map of the cylinder, as invariance under a translation of the plane. -/
private theorem apply_add_of_forall {X : Type*} {f : ℝ × ℝ → X} (h : ∀ s t, f (s, t + 1) = f (s, t))
    (z : ℝ × ℝ) : f (z + (0, 1)) = f z := by
  obtain ⟨s, t⟩ := z
  simpa using h s t

include hF hD hJσ hu in
/-- A continuation cylinder has a smooth unitary frame in which its two ends converge to the
orbits. -/
private theorem exists_isUnitaryCylinderFrame :
    ∃ (χ : ∀ z, F ≃L[ℝ] TangentSpace I (u z)) (Θ₀ Θ₁ : ℝ → ∀ y : M, F →L[ℝ] TangentSpace I y)
      (Ψ₀ Ψ₁ : ℝ → F →L[ℝ] E),
      ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, F)) I.tangent (⊤ : ℕ∞)
        (fun q : (ℝ × ℝ) × F ↦ (⟨u q.1, χ q.1 q.2⟩ : TangentBundle I M)) ∧
      IsUnitaryCylinderFrame σ J u χ ∧
      IsUnitaryOrbitEnd σ J (fun _ _ ↦ 0) H u χ atBot H₀ J₀ x₀.val Θ₀ Ψ₀ ∧
      IsUnitaryOrbitEnd σ J (fun _ _ ↦ 0) H u χ atTop H₁ J₁ x₁.val Θ₁ Ψ₁ ∧
      (∀ t v, ContMDiffAt (𝓘(ℝ, ℝ).prod I) I.tangent (⊤ : ℕ∞)
        (fun p : ℝ × M ↦ (⟨p.2, Θ₀ p.1 p.2 v⟩ : TangentBundle I M)) (t, x₀.val t)) ∧
      ∀ t v, ContMDiffAt (𝓘(ℝ, ℝ).prod I) I.tangent (⊤ : ℕ∞)
        (fun p : ℝ × M ↦ (⟨p.2, Θ₁ p.1 p.2 v⟩ : TangentBundle I M)) (t, x₁.val t) :=
  hσ.exists_isUnitaryCylinderFrame_isUnitaryOrbitEnd (F := F) (n := ⊤) (Ks := fun _ _ ↦ 0)
    (x₀ := ⟨x₀.val, contractiblePeriodicSolutions_subset x₀.property⟩)
    (x₁ := ⟨x₁.val, contractiblePeriodicSolutions_subset x₁.property⟩) hF le_top hJσ
    (fun z ↦ contMDiffAt_mk_of_contDiffOn_almostComplexInChartAt (hD.contDiffOn_almostComplex _)
      (univ_mem (f := 𝓝 z)))
    (fun q ↦ contMDiffAt_mk_of_contDiffOn_almostComplexInChartAt
      (hD.contDiffOn_almostComplex_left q.2) (univ_mem (f := 𝓝 q.1)))
    (fun q ↦ contMDiffAt_mk_of_contDiffOn_almostComplexInChartAt
      (hD.contDiffOn_almostComplex_right q.2) (univ_mem (f := 𝓝 q.1)))
    (apply_add_of_forall hD.almostComplex_add_one) (apply_add_of_forall hD.apply_add_one)
    (hD.eventually_atBot.mono fun _ h t ↦ (h t).2) (hD.eventually_atTop.mono fun _ h t ↦ (h t).2)
    (.of_forall fun _ _ ↦ rfl) (.of_forall fun _ _ ↦ rfl)
    (hD.eventually_atBot.mono fun _ h t ↦ (h t).1) (hD.eventually_atTop.mono fun _ h t ↦ (h t).1)
    (hD.contMDiff_left.of_le (by simp)) (hD.contMDiff_right.of_le (by simp)) (hu.contMDiff hD)
    (apply_add_of_forall hu.apply_add_one)
    (.of_forall fun s t ↦ hu.isComplexLinearMap (s, t))
    (.of_forall fun s t ↦ hu.isComplexLinearMap (s, t))
    (fun t _ ↦ (hu.tendsto_curveVelocity_fst_atBot hD t).mono_left
      (Filter.prod_mono le_rfl nhdsWithin_le_nhds))
    fun t _ ↦ (hu.tendsto_curveVelocity_fst_atTop hD t).mono_left
      (Filter.prod_mono le_rfl nhdsWithin_le_nhds)

variable (hx₀ : IsNondegenerateFixedPt I
    (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H₀ t)) 0 1) (x₀.val 0))
  (hx₁ : IsNondegenerateFixedPt I
    (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H₁ t)) 0 1) (x₁.val 0))

include hF hD hJσ hx₀ hx₁

/-- **Every continuation cylinder has a periodic chart with uniform coefficients and Fredholm
linearization.** Let `(M, σ)` be a closed symplectic manifold and `F` a complex inner product space
of the real dimension of `M`. Let `(H, J)` be continuation data with `J` compatible with `σ`, and
let `u` be a continuation cylinder between contractible orbits `x₀` and `x₁`, which are
nondegenerate as fixed points of the time-one maps.

Then there is a chart `Φ` along `u`, of period one in `t` and with uniform coefficients for the flat
metric (`TauCeti.SmoothTwoForm.IsFloerChart`), such that, for every smooth torsion-free connection,
the linearized Floer operator `W^{1,q}(ℝ × S¹, F) → L^q(ℝ × S¹, F)` along `u`, read in the frame of
the chart, is Fredholm for `2 ≤ q < ∞`, and for `q = 2` has index the index of `u`
(`TauCeti.SmoothTwoForm.IsFiniteEnergyContinuationCylinder.index`). -/
theorem exists_isFloerChart (κ₀ : OrbitCapClass a c x₀) (κ₁ : OrbitCapClass a c x₁) :
    ∃ (Φ : ℝ × ℝ → F → M) (r : ℝ),
      IsFloerChart σ univ (fun _ ↦ 1) (perturbationOfComponents (fun _ _ ↦ 0) H) J u Φ r ∧
      (∀ z, Φ (z + (0, 1)) = Φ z) ∧
      ∀ (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
        [ContMDiffCovariantDerivative cov (⊤ : ℕ∞)], cov.IsTorsionFree →
        let D (q : ℝ≥0∞) [Fact (1 ≤ q)] := (jetOperator q stripMeasure
            (σ.floerFrameConformalJetCoeff cov (fun _ ↦ 1)
              (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) H (fun z ↦ Φ z 0)
              fun z ↦ fiberChartFrame I Φ z 0)).comp
          (CylinderSobolev.W1p F q).subtypeL
        (∀ (q : ℝ≥0∞) [Fact (1 ≤ q)], 2 ≤ q → q ≠ ∞ → (D q).IsFredholm) ∧
          (D 2).index = hu.index hσ hc hD.contMDiff_left hD.contMDiff_right κ₀ κ₁ := by
  have hω := hσ.isNondegenerate
  have hHp := apply_add_of_forall hD.apply_add_one
  have hJp := apply_add_of_forall hD.almostComplex_add_one
  have hJs (z : ℝ × ℝ) := contMDiffAt_mk_of_contDiffOn_almostComplexInChartAt
    (hD.contDiffOn_almostComplex (u z)) (univ_mem (f := 𝓝 z))
  have hHz (z : ℝ × ℝ) : ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 2 (uncurry H) (z, u z) :=
    (hD.contMDiff (z, u z)).of_le (by simp)
  obtain ⟨χ, Θ₀, Θ₁, Ψ₀, Ψ₁, hχs, hχ, h₀, h₁, hΘ₀, hΘ₁⟩ :=
    hu.exists_isUnitaryCylinderFrame (F := F) hσ hF hD hJσ
  obtain ⟨g⟩ := nonempty_contMDiffRiemannianMetric (IB := I) (n := (⊤ : ℕ∞)) (F := E)
    (E := fun x : M ↦ TangentSpace I x)
  let : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  have hK₁ := perturbationOfComponents_one (fun (_ : ℝ × ℝ) (_ : M) ↦ (0 : ℝ)) H
  have hK₂ := perturbationOfComponents_I (fun (_ : ℝ × ℝ) (_ : M) ↦ (0 : ℝ)) H
  obtain ⟨r, hΦ⟩ := hχ.exists_isFloerChart (K := perturbationOfComponents (fun _ _ ↦ 0) H) hχs hω
    (fun v ↦ by
      simp only [perturbationOfComponents_apply, ContinuousLinearEquiv.apply_symm_apply, mul_zero,
        zero_add]
      exact contMDiff_const.mul hD.contMDiff)
    (fun z ↦ by ext x v; simp only [perturbationOfComponents_apply,
      ContinuousLinearEquiv.apply_symm_apply, hHp]) hD.contDiffOn_almostComplex hJp
    (by rwa [hK₁, hK₂]) (by rwa [hK₁, hK₂]) (fun t v ↦ (hΘ₀ t v).of_le (by simp))
    (fun t v ↦ (hΘ₁ t v).of_le (by simp)) (hD.contMDiff_left.of_le (by simp))
    (hD.contMDiff_right.of_le (by simp)) (contractiblePeriodicSolutions_subset x₀.property)
    (contractiblePeriodicSolutions_subset x₁.property)
  refine ⟨_, r, hΦ, hχ.riemannianExpChart_add, fun cov _ htor ↦ ?_⟩
  simp only [σ.floerFrameConformalJetCoeff_congr cov (fun _ ↦ 1) _ _ _
    (Φ := fun z ↦ (χ z : F →L[ℝ] TangentSpace I (u z)))
    (totalSpaceMk_fiberChartFrame_riemannianExpChart_zero χ)]
  refine ⟨fun q _ hq hqt ↦ hχ.isFredholm_jetOperator_floerFrameConformalJetCoeff
      (x₀ := ⟨x₀.val, contractiblePeriodicSolutions_subset x₀.property⟩)
      (x₁ := ⟨x₁.val, contractiblePeriodicSolutions_subset x₁.property⟩) hω cov htor
      (fun z ↦ (hJs z).of_le (by simp)) (fun _ ↦ contMDiffAt_const) hHz hJp (fun _ ↦ rfl) hHp
      (hD.contMDiff_left.of_le (by simp)) (hD.contMDiff_right.of_le (by simp)) hx₀ hx₁ h₀ h₁ hq hqt,
    ?_⟩
  rw [index_def, cylinderClass_def]
  exact hχ.index_jetOperator_floerFrameConformalJetCoeff hσ hc cov htor
    (fun z ↦ (hJs z).of_le (by simp)) (fun _ ↦ contMDiffAt_const) hHz hJp (fun _ ↦ rfl) hHp
    hD.contMDiff_left hD.contMDiff_right hx₀ hx₁ h₀ h₁ κ₀ κ₁

/-- **Regular continuation cylinders of index `0` are nondegenerate.** Let `(M, σ)` be a closed
symplectic manifold and `F` a complex inner product space of the real dimension of `M`. Let `(H, J)`
be continuation data with `J` compatible with `σ`. Then every continuation cylinder `u` of index `0`
between nondegenerate contractible orbits has a periodic chart with uniform coefficients such that
`u` is nondegenerate (`TauCeti.SmoothTwoForm.HasBijectiveCylinderFloerLinearization`) as soon as the
linearized operator `W^{1,2}(ℝ × S¹, F) → L²(ℝ × S¹, F)` in this chart, for some smooth torsion-free
connection, is onto. -/
theorem exists_isFloerChart_hasBijectiveCylinderFloerLinearization_of_surjective
    {κ₀ : OrbitCapClass a c x₀} {κ₁ : OrbitCapClass a c x₁}
    (hind : hu.index hσ hc hD.contMDiff_left hD.contMDiff_right κ₀ κ₁ = 0) :
    ∃ (Φ : ℝ × ℝ → F → M) (r : ℝ),
      IsFloerChart σ univ (fun _ ↦ 1) (perturbationOfComponents (fun _ _ ↦ 0) H) J u Φ r ∧
      ∀ (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
        [ContMDiffCovariantDerivative cov (⊤ : ℕ∞)], cov.IsTorsionFree →
        Surjective ((jetOperator 2 stripMeasure (σ.floerFrameConformalJetCoeff cov (fun _ ↦ 1)
              (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) H
              (fun z ↦ Φ z 0) fun z ↦ fiberChartFrame I Φ z 0)).comp
            (CylinderSobolev.W1p F 2).subtypeL) →
        HasBijectiveCylinderFloerLinearization F σ (perturbationOfComponents (fun _ _ ↦ 0) H)
          J u := by
  obtain ⟨Φ, r, hΦ, hper, h⟩ := hu.exists_isFloerChart (F := F) hσ hc hF hD hJσ hx₀ hx₁ κ₀ κ₁
  refine ⟨Φ, r, hΦ, fun cov _ htor hs ↦ ?_⟩
  obtain ⟨hfr, hi⟩ := h cov htor
  refine hasBijectiveCylinderFloerLinearization_iff.2 ⟨Φ, r, hΦ, hper, cov, htor, 2, inferInstance,
    by norm_num, by norm_num, ?_⟩
  rw [perturbationOfComponents_one, perturbationOfComponents_I]
  exact ContinuousLinearMap.bijective_of_surjective_of_index_eq_zero _
    (hfr 2 le_rfl (by norm_num)).finite_ker hs (hi.trans hind)

end TauCeti.SmoothTwoForm.IsFiniteEnergyContinuationCylinder
