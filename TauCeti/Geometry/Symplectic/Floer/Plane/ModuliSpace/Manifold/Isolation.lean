/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.CovariantLinearization.UniformChart.Isolation
public import TauCeti.Geometry.Symplectic.Floer.Plane.ModuliSpace.Manifold.Energy
public import TauCeti.Geometry.Symplectic.Floer.Plane.Sobolev
import Mathlib.Geometry.Manifold.Metrizable
import TauCeti.Geometry.Symplectic.Floer.Plane.Curvature.Cylindrical
import TauCeti.Geometry.Symplectic.Floer.Plane.ModuliSpace.Manifold.UniformConvergence
import TauCeti.Geometry.Symplectic.Floer.Plane.Sobolev.Height

/-!
# Nondegenerate Floer planes are isolated

Let `(M, σ)` be a closed symplectic manifold, and let `K` and `J` be smooth Floer data on a PSS
plane, equal to `H(t) dt` and `J_e(t)` far out on the end, with `J` tamed by `σ` and nondegenerate
one-periodic orbits of `H`. A Floer plane `u` is **nondegenerate** if its linearized Floer operator
is an isomorphism `W^{1,q}(ℂ, F) → L^q(ℂ, F)` for the cylindrical metric of the plane, in a chart
along `u` with uniform coefficients (`TauCeti.SmoothTwoForm.HasBijectiveFloerLinearization`). For
`J` compatible with `σ` and a plane of index `0`, it is enough that the operator is onto, as for
regular data (`exists_isFloerChart_hasBijectiveFloerLinearization_of_surjective_of_index_eq_zero`,
in the namespace `TauCeti.SmoothTwoForm.IsFloerPlane`).

This file shows that a nondegenerate Floer plane is isolated in the space `C(ℂ, M)`, with the
topology of locally uniform convergence, among the Floer planes with the same contractible orbit and
the same cap class. The Piunikhin–Salamon–Schwarz chains, among them the unit of the pair-of-pants
product, count the planes of index `0`, so for regular data the planes they count are isolated.

## The proof

If Floer planes `u k` with the orbit and the cap class of `u` converge to `u` locally uniformly,
then their energies converge to that of `u`: the energy is determined by the orbit, the cap class
and the integrated curvature of `K`, which has compact support. So no energy escapes, the
convergence is uniform on the whole plane
(`TauCeti.SmoothTwoForm.IsFloerPlane.eventually_forall_mem_of_tendsto_integral_floerEnergyDensity`),
and solutions uniformly near a nondegenerate one are equal to it
(`TauCeti.SmoothTwoForm.IsFloerChart.exists_isOpen_forall_eqOn`).

## Main results

In the namespace `TauCeti.SmoothTwoForm`:

* `HasBijectiveFloerLinearization.eventually_nhds_isFloerPlane_eq`: nondegenerate Floer planes are
  isolated.
* `isDiscrete_setOf_isFloerPlane_capClass_eq`: if all Floer planes with a given orbit and cap class
  are nondegenerate, then they form a discrete subset of `C(ℂ, M)`.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  planes of the PSS maps.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Section 3.1, on moduli spaces near regular curves, and
  Section 12.1.
-/

public section

noncomputable section

open Complex Filter Function MeasureTheory Set AlgebraicTopology HomotopyGroup
open TauCeti.Complex (realChart)
open scoped Manifold Topology

namespace TauCeti.SmoothTwoForm

open Floer Floer.PSSPlane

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
  {Jₑ : ℝ → ∀ x : M, AlmostComplexStructure (TangentSpace I x)}
  {x : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H t)) 1}
  (hσ : σ.IsNondegenerate) {hσ₁ : IsSmoothForm I 1 σ.val} {hdσ : mextDeriv σ.val = 0}
  (ha : ∀ y b, a (hurewiczIntHom M y 1 b) = sphereIntegralHom y hσ₁ hdσ b)
  (hK : ∀ v : ℂ, ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞)
    (uncurry fun z x ↦ K (equivRealProdCLM.symm z) x v))
  (hKH : ∀ w x, w ≠ 0 → T₀ ≤ p.endSign * (p.endCoord w).re →
    K w x = H (p.endCoord w).im x • p.endAngularForm w)
  (hH : Periodic H 1) (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry H))
  (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α J)
    (univ ×ˢ (extChartAt I α).target))
  (hJt : ∀ z x, (hσ.symplecticFormAt x).Tames (J z x))
  (hJe : ∀ ζ : ℝ × ℝ, T₀ ≤ p.endSign * ζ.1 → ∀ y,
    J (realChart p.cylindricalEndLift ζ) y = Jₑ ζ.2 y)

include hσ ha hK hKH hH hHs hJ hJt hJe

/-- Floer planes with the same orbit and the same cap class which converge pointwise have convergent
energies. -/
private theorem tendsto_integral_floerEnergyDensity_of_capClass_eq {v : ℕ → ℝ × ℝ → M}
    {u : ℝ × ℝ → M} (hv : ∀ k, IsFloerPlane σ p K J x.val (v k))
    (hu : IsFloerPlane σ p K J x.val u) (hvu : ∀ k, (hv k).capClass a c = hu.capClass a c)
    (hlim : ∀ z, Tendsto (fun k ↦ v k z) atTop (𝓝 (u z))) :
    Tendsto (fun k ↦ ∫ z, σ.floerEnergyDensity (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) (v k) z) atTop
      (𝓝 (∫ z, σ.floerEnergyDensity (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) u z)) := by
  have hE {w : ℝ × ℝ → M} (hw : IsFloerPlane σ p K J x.val w) :=
    hw.integral_floerEnergyDensity_eq_endSign_mul_action c hσ ha hK hKH hH hHs hJ hJt hJe
  simp only [fun k ↦ hE (hv k), hE hu, hvu]
  exact tendsto_const_nhds.sub <|
    hσ.tendsto_integral_hamiltonianCurvature_of_eq_smul_pssPlaneEndAngularForm
      ((hK 1).of_le (by simp)) ((hK Complex.I).of_le (by simp)) hKH hH (hHs.of_le (by simp))
      isCompact_univ (fun k ↦ (hv k).contMDiff_one.continuous) (fun _ _ ↦ mem_univ _)
      (ae_of_all _ hlim)

variable (hnd : ∀ y ∈ periodicSolutions (fun t ↦ σ.hamiltonianVectorField (H t)) 1,
  IsNondegenerateFixedPt I
    (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H t)) 0 1) (y 0))

include hnd

/-- **Nondegenerate Floer planes are isolated.** Let `σ` be a closed nondegenerate two-form on a
closed manifold `M`, whose integral over spheres is `a` of their Hurewicz classes. Let `K` and `J`
be smooth Floer data on the PSS plane `p`, equal beyond the height `T₀` of its end to `H(t) dt` and
`J_e(t)`, with `J` tamed by `σ` and nondegenerate one-periodic orbits of `H`. Let `f` be a
nondegenerate Floer plane with a contractible orbit `x`. Then no other Floer plane with the orbit
`x` and the cap class of `f` lies in a small neighbourhood of `f` in `C(ℂ, M)`, that is, near `f`
locally uniformly. -/
theorem HasBijectiveFloerLinearization.eventually_nhds_isFloerPlane_eq {f : C(ℝ × ℝ, M)}
    (hnu : HasBijectiveFloerLinearization F σ univ cylindricalWeight K J f)
    (hf : IsFloerPlane σ p K J x.val f) :
    ∀ᶠ g : C(ℝ × ℝ, M) in 𝓝 f, ∀ hg : IsFloerPlane σ p K J x.val g,
      hg.capClass a c = hf.capClass a c → g = f := by
  have : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  have h := hnu.eventually_nhds_eq_of_forall_seq isWeight_cylindricalWeight
    isHeight_cylindricalHeight (fun z _ ↦ hf.isComplexLinearMap z) hσ
    (fun z _ x v ↦ (hK v (z, x)).of_le (by simp)) (fun α ↦ (hJ α).of_le (by simp))
    (P := fun v ↦ ∃ hv : IsFloerPlane σ p K J x.val v, hv.capClass a c = hf.capClass a c)
    (fun v ⟨hv, _⟩ ↦ ⟨hv.contMDiff_one.contMDiffOn, fun z _ ↦ hv.isComplexLinearMap z⟩)
    (fun v hv hlim D hDo hdiag ↦ by
      have hlim' (z : ℝ × ℝ) := hlim z (mem_univ z)
      simpa only [mem_univ, true_imp_iff] using
        IsFloerPlane.eventually_forall_mem_of_tendsto_integral_floerEnergyDensity (fun k ↦ (hv k).1)
          hf hσ hK hKH hH hHs hJ hJt hJe hlim' (tendsto_integral_floerEnergyDensity_of_capClass_eq
            hσ ha hK hKH hH hHs hJ hJt hJe (fun k ↦ (hv k).1) hf (fun k ↦ (hv k).2) fun z ↦
              (hlim' z).comp (tendsto_id.prodMk tendsto_const_nhds)) hnd hDo hdiag)
    (f := f.restrict univ) fun _ ↦ rfl
  -- Maps on the plane are determined by their restrictions to `univ`.
  filter_upwards [(ContinuousMap.continuous_restrict univ).continuousAt.eventually h]
    with g hg hgF hgf
  exact ContinuousMap.ext fun z ↦
    congrArg (fun h : C((univ : Set (ℝ × ℝ)), M) ↦ h ⟨z, mem_univ z⟩) (hg g ⟨hgF, hgf⟩ fun _ ↦ rfl)

/-- **Regular Floer planes with a given orbit and cap class form a discrete set.** In the setting of
`TauCeti.SmoothTwoForm.HasBijectiveFloerLinearization.eventually_nhds_isFloerPlane_eq`, let `κ` be a
cap class of the contractible orbit `x`. If all Floer planes with the orbit `x` which sweep out `κ`
are nondegenerate, then they form a discrete subset of `C(ℂ, M)`. For `J` compatible with `σ` this
applies to the classes `κ` for which these planes have index `0`, if the data are regular. -/
theorem isDiscrete_setOf_isFloerPlane_capClass_eq (κ : OrbitCapClass a c x)
    (hreg : ∀ ⦃f : C(ℝ × ℝ, M)⦄ (hf : IsFloerPlane σ p K J x.val f), hf.capClass a c = κ →
      HasBijectiveFloerLinearization F σ univ cylindricalWeight K J f) :
    IsDiscrete {f : C(ℝ × ℝ, M) | ∃ hf : IsFloerPlane σ p K J x.val f, hf.capClass a c = κ} := by
  rw [isDiscrete_iff_forall_mem_exists_isOpen]
  rintro f ⟨hf, hfκ⟩
  obtain ⟨U, hU, hUo, hfU⟩ := eventually_nhds_iff.1 <| (hreg hf hfκ).eventually_nhds_isFloerPlane_eq
    (a := a) (c := c) hσ ha hK hKH hH hHs hJ hJt hJe hnd hf
  refine ⟨U, hUo, subset_antisymm ?_ (singleton_subset_iff.2 ⟨hfU, hf, hfκ⟩)⟩
  rintro g ⟨hgU, hg, hgκ⟩
  exact hU g hgU hg (hgκ.trans hfκ.symm)

end TauCeti.SmoothTwoForm
