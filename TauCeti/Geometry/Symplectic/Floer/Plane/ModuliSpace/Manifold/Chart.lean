/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.CovariantLinearization.UniformChart.Isolation
public import TauCeti.Geometry.Symplectic.Floer.Plane.ModuliSpace.Manifold.Index
import TauCeti.Analysis.Fredholm.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Existence
import TauCeti.Geometry.Symplectic.Floer.Plane.UnitaryFrame.Chart

/-!
# Charts along a Floer plane with uniform coefficients

Let `(M, σ)` be a closed symplectic manifold and let `u` be a Floer plane
(`TauCeti.SmoothTwoForm.IsFloerPlane`) for smooth data `(K, J)` on a PSS plane, equal to `H(t) dt`
and `J_e(t)` far out on the end, with `J` compatible with `σ`, and with a contractible nondegenerate
asymptotic orbit. This file shows that `u` has a chart `Φ : ℂ × F → M` with uniform coefficients for
the cylindrical weight of the plane (`TauCeti.SmoothTwoForm.IsFloerChart`), in which the linearized
Floer operator is Fredholm. In such a chart the Floer equation near `u` is an equation for sections
`ξ : ℂ → F` in the Sobolev space `W^{1,q}` of the cylindrical metric. If `u` has index `0`, then it
is nondegenerate, that is, the operator is an isomorphism, as soon as the operator is onto.

## Main results

In the namespace `TauCeti.SmoothTwoForm.IsFloerPlane`:

* `exists_isFloerChart`: every Floer plane with a nondegenerate contractible orbit has such a chart,
  in which the linearized Floer operator `W^{1,q}(ℂ, F) → L^q(ℂ, F)` is Fredholm for `2 ≤ q < ∞`,
  with index the index of `u` (`TauCeti.SmoothTwoForm.IsFloerPlane.index`).
* `exists_isFloerChart_hasBijectiveFloerLinearization_of_surjective_of_index_eq_zero`: if the index
  is `0`, then it is enough for nondegeneracy that this operator is onto.

The chart is the exponential chart `Φ z y = exp_{u z} (χ z y)` of a Riemannian metric on `M` in a
unitary frame `χ` along `u` which, far out on the end, is a unitary frame near the orbit
(`TauCeti.Floer.PSSPlane.exists_unitary_frame_forall_norm_iteratedFDeriv_le`).

This is the plane counterpart of
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.ModuliSpace.Chart`, whose statements and proofs are
adapted here. The criterion for index `0` is adapted from
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.ModuliSpace.Isolation`.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Sections 3.1 and 3.5, on the operator in exponential charts.
* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  planes of the PSS maps and the dimension of their moduli spaces.
-/

public section

noncomputable section

open Bundle Complex CovariantDerivative Filter Function MeasureTheory Module Set
  AlgebraicTopology HomotopyGroup TauCeti.ConformalSobolev TauCeti.Manifold
open TauCeti.Complex (realChart contDiff_realChart)
open scoped ENNReal Manifold Topology

namespace TauCeti.SmoothTwoForm.IsFloerPlane

open Floer Floer.PSSPlane

attribute [local instance] InnerProductSpace.complexToReal

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M]
  [CompactSpace M] [T2Space M] {σ : SmoothTwoForm I M} {p : PSSPlane}
  {a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {K : ℂ → M → ℂ →L[ℝ] ℝ} {H : ℝ → M → ℝ} {T₀ : ℝ}
  {J : ℝ × ℝ → ∀ x : M, AlmostComplexStructure (TangentSpace I x)}
  {Jₑ : ℝ → ∀ x : M, AlmostComplexStructure (TangentSpace I x)} {u : ℝ × ℝ → M}
  {x : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H t)) 1}
  (hu : IsFloerPlane σ p K J x.val u) (hσ : σ.IsSymplectic)
  (hc : ∀ y b, c (hurewiczIntHom M y 1 b) = hσ.isNondegenerate.firstChernHom y b)
  (hF : finrank ℝ F = finrank ℝ E)
  (hK : ∀ v : ℂ, ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞)
    (uncurry fun z x ↦ K (equivRealProdCLM.symm z) x v))
  (hKH : ∀ w x, w ≠ 0 → T₀ ≤ p.endSign * (p.endCoord w).re →
    K w x = H (p.endCoord w).im x • p.endAngularForm w)
  (hH : Periodic H 1)
  (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry H))
  (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α J)
    (univ ×ˢ (extChartAt I α).target))
  (hJσ : ∀ z x, (hσ.isNondegenerate.symplecticFormAt x).Compatible (J z x))
  (hJe : ∀ ζ : ℝ × ℝ, T₀ ≤ p.endSign * ζ.1 → ∀ y,
    J (realChart p.cylindricalEndLift ζ) y = Jₑ ζ.2 y)
  (hx : IsNondegenerateFixedPt I
    (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H t)) 0 1) (x.val 0))

include hF hK hKH hH hJ hJσ hJe hx

/-- **Every Floer plane has a chart with uniform coefficients and Fredholm linearization.** Let
`(M, σ)` be a closed symplectic manifold and `F` a complex inner product space of the real dimension
of `M`. Let `K` and `J` be smooth Floer data on the PSS plane `p`, equal beyond the height `T₀` of
its end to `H(t) dt`, for a smooth one-periodic Hamiltonian `H`, and to `J_e(t)`, with `J`
compatible with `σ`. Let `u` be a Floer plane whose asymptotic orbit `x` is contractible, and
nondegenerate as a fixed point of the time-one map.

Then there is a chart `Φ` along `u` with uniform coefficients
(`TauCeti.SmoothTwoForm.IsFloerChart`) such that, for every smooth torsion-free connection and
`2 ≤ q < ∞`, the linearized Floer operator `W^{1,q}(ℂ, F) → L^q(ℂ, F)` along `u`, read in the frame
of the chart and in the cylindrical metric of the plane, is Fredholm of index the index of `u`
(`TauCeti.SmoothTwoForm.IsFloerPlane.index`). -/
theorem exists_isFloerChart :
    ∃ (Φ : ℝ × ℝ → F → M) (r : ℝ), IsFloerChart σ univ cylindricalWeight K J u Φ r ∧
      ∀ (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
        [ContMDiffCovariantDerivative cov (⊤ : ℕ∞)], cov.IsTorsionFree →
      ∀ {q : ℝ≥0∞} [Fact (1 ≤ q)], 2 ≤ q → q ≠ ∞ →
        let D := (jetOperator q (areaMeasure univ cylindricalWeight)
            (σ.floerFrameConformalJetCoeff cov cylindricalWeight
              (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
              (fun z y ↦ K (equivRealProdCLM.symm z) y 1)
              (fun z y ↦ K (equivRealProdCLM.symm z) y Complex.I) (fun z ↦ Φ z 0)
              fun z ↦ fiberChartFrame I Φ z 0)).comp
          (ConformalSobolev.W1p F univ cylindricalWeight q).subtypeL
        D.IsFredholm ∧ D.index = hu.index a hσ hc hHs := by
  have hω := hσ.isNondegenerate
  have hJt (z : ℝ × ℝ) (x : M) := (hJσ z x).tames
  have hus := hu.contMDiff hω hK hJ
  have hJs (q : (ℝ × ℝ) × M) :=
    contMDiffAt_mk_of_contDiffOn_almostComplexInChartAt (hJ q.2) (univ_mem (f := 𝓝 q.1))
  obtain ⟨g⟩ := nonempty_contMDiffRiemannianMetric (IB := I) (n := (⊤ : ℕ∞)) (F := E)
    (E := fun x : M ↦ TangentSpace I x)
  let : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  obtain ⟨T, hT, χ, Θ, Ψ, hχs, hχσ, hχJ, hΘ, hχe, ⟨a₀, ha₀, hχa⟩, r₀, hr₀, _, _, _, C, hC⟩ :=
    p.exists_unitary_frame_forall_norm_iteratedFDeriv_le (F := F) (m := 2) (n := ⊤) hσ hF le_top
      (ENat.natCast_lt_top 2) hH (hHs.of_le (by simp)) hKH hJσ hJe hJs
      (fun v ↦ (hK v).of_le (by simp)) hus fun t _ v ↦
        ⟨v.2 • σ.hamiltonianVectorField (H t) (x.val t), by
          have h := (hu.tendsto_tangentBundle_mfderiv hω hK hKH hH hHs hJ hJt hJe t v).mono_left
            (Filter.prod_mono le_rfl (nhdsWithin_le_nhds (s := Icc 0 1)))
          rwa [endLoopMap_eq_comp_heightChart] at h⟩
  obtain ⟨r, hΦ⟩ :=
    exists_isFloerChart_of_forall_norm_iteratedFDeriv_le isWeight_cylindricalWeight hω
      (fun z _ x v ↦ hK v (z, x)) hJ hχs.contMDiffOn (fun z _ ↦ hχJ z) ha₀ (fun z _ ↦ hχa z)
      ⟨r₀, hr₀, C, fun z _ ↦ ⟨(hC z).1, (hC z).2.2⟩⟩
  refine ⟨_, r, hΦ, fun cov _ htor q _ hq hqt ↦ ?_⟩
  -- `J_e` is `J` along a circle far out on the end.
  have hJₑs := contMDiff_mk_of_contDiffOn_almostComplexInChartAt_of_eq isOpen_univ hJ
    (φ := fun t ↦ realChart p.cylindricalEndLift (p.endSign * T₀, t))
    ((contDiff_realChart p.contDiff_cylindricalEndLift).comp
      (contDiff_const.prodMk contDiff_id)) (fun _ ↦ mem_univ _)
    fun t ↦ hJe (p.endSign * T₀, t) (by rw [← mul_assoc, endSign_mul_endSign, one_mul])
  obtain ⟨hD, hi⟩ := p.isFredholm_jetOperator_W1p_floerFrameConformalJetCoeff_and_index_eq (ω := a)
    hσ hc cov htor hH hHs (fun w y hw h ↦ hKH w y hw (hT.trans h))
    (fun ζ h ↦ hJe ζ (hT.trans h)) (hJₑs.of_le (by simp)) (fun z ↦ (hJs (z, u z)).of_le (by simp))
    (fun v z ↦ (hK v (z, u z)).of_le (by simp)) hu.isComplexLinearMap hx
    hu.contMDiff_one.continuous (fun t ↦ hu.tendsto t)
    (fun t _ ↦ (hu.tendsto_curveVelocity_fst hω hK hKH hH hHs hJ hJt hJe t).mono_left
      (Filter.prod_mono le_rfl nhdsWithin_le_nhds)) hχσ
    (fun v ↦ (hχs.comp (contMDiff_id.prodMk contMDiff_const)).of_le (by simp)) hχJ hΘ hχe
    (hu.capClass a c) hq hqt
  rw [σ.floerFrameConformalJetCoeff_congr cov cylindricalWeight _ _ _
    (Φ := fun z ↦ (χ z : F →L[ℝ] TangentSpace I (u z)))
    (totalSpaceMk_fiberChartFrame_riemannianExpChart_zero χ)]
  have hn : finrank ℂ F = finrank ℝ E / 2 := by
    rw [← hF, finrank_real_of_complex]
    lia
  rw [hn, ← hu.capClass_def a c] at hi
  exact ⟨hD, Int.cast_injective (α := ℝ)
    (hi.trans (hu.cast_index_eq_endSign_mul_grading_add_chern hσ hc hHs _).symm)⟩

/-- **Regular Floer planes of index `0` are nondegenerate.** Let `(M, σ)` be a closed symplectic
manifold and `F` a complex inner product space of the real dimension of `M`. Let `K` and `J` be
smooth Floer data on the PSS plane `p`, equal beyond the height `T₀` of its end to `H(t) dt` and
`J_e(t)`, with `J` compatible with `σ`. Then every Floer plane `u` of index `0` with a nondegenerate
contractible orbit has a chart with uniform coefficients such that `u` is nondegenerate as soon as
the linearized operator in this chart, for some smooth torsion-free connection and some
`2 ≤ q < ∞`, is onto. -/
theorem exists_isFloerChart_hasBijectiveFloerLinearization_of_surjective_of_index_eq_zero
    (hind : hu.index a hσ hc hHs = 0) :
    ∃ (Φ : ℝ × ℝ → F → M) (r : ℝ), IsFloerChart σ univ cylindricalWeight K J u Φ r ∧
      ∀ (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
        [ContMDiffCovariantDerivative cov (⊤ : ℕ∞)], cov.IsTorsionFree →
      ∀ {q : ℝ≥0∞} [Fact (1 ≤ q)], 2 ≤ q → q ≠ ∞ →
        Surjective ((jetOperator q (areaMeasure univ cylindricalWeight)
              (σ.floerFrameConformalJetCoeff cov cylindricalWeight
                (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
                (fun z y ↦ K (equivRealProdCLM.symm z) y 1)
                (fun z y ↦ K (equivRealProdCLM.symm z) y Complex.I) (fun z ↦ Φ z 0)
                fun z ↦ fiberChartFrame I Φ z 0)).comp
            (ConformalSobolev.W1p F univ cylindricalWeight q).subtypeL) →
        HasBijectiveFloerLinearization F σ univ cylindricalWeight K J u := by
  obtain ⟨Φ, r, hΦ, h⟩ := hu.exists_isFloerChart (F := F) hσ hc hF hK hKH hH hHs hJ hJσ hJe hx
  refine ⟨Φ, r, hΦ, fun cov _ htor q hq₁ hq hqt hs ↦ ?_⟩
  obtain ⟨hD, hDi⟩ := h cov htor hq hqt
  exact hasBijectiveFloerLinearization_iff.2 ⟨Φ, r, hΦ, cov, htor, q, hq₁,
    ENNReal.one_lt_two.trans_le hq, hqt,
    ContinuousLinearMap.bijective_of_surjective_of_index_eq_zero _ hD.finite_ker hs
      (hDi.trans hind)⟩

end TauCeti.SmoothTwoForm.IsFloerPlane
