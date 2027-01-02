/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.CovariantLinearization.UniformChart.Isolation
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.ModuliSpace.Chart
import Mathlib.Geometry.Manifold.Metrizable
import TauCeti.Analysis.Fredholm.Basic
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Curvature.Cylindrical
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.ModuliSpace.UniformConvergence
import TauCeti.Topology.ContinuousMap.CompactConvergence.Sequential

/-!
# Regular rigid Floer pairs of pants are isolated

Let `(M, σ)` be a closed symplectic manifold, and let `K` and `J` be smooth Floer data on the pair
of pants `S = ℂ ∖ {0, 1}`, equal to `H_q(t) dt` and `J_q(t)` far out on every end `q`, with `J`
tamed by `σ` and nondegenerate one-periodic orbits of the `H_q`. A Floer pair of pants `u` is
**nondegenerate** if its linearized Floer operator is an isomorphism `W^{1,p}_0(S, F) → Lᵖ(S, F)`
for the cylindrical metric of `S`, in a chart along `u` with uniform coefficients
(`TauCeti.SmoothTwoForm.HasBijectiveFloerLinearization`, a condition on the linearization only). If
`J` is compatible with `σ`, then for every Floer pair of pants of index `0` with nondegenerate
contractible orbits there is a chart in which, for a smooth torsion-free connection and
`2 ≤ p < ∞`, the operator is Fredholm of index `0`, so it is an isomorphism as soon as it is onto,
that is, as soon as `u` is regular.

This file shows that a nondegenerate Floer pair of pants is isolated in the space `C(S, M)`, with
the topology of locally uniform convergence, among the Floer pairs of pants with the same
contractible asymptotic orbits and the same class. So the solutions counted by the pair-of-pants
product are isolated for regular data.

## The proof

* **Uniformly near solutions are equal to `u`**, on every domain with a height function
  (`TauCeti.SmoothTwoForm.IsFloerChart.exists_isOpen_forall_eqOn`).
* **No energy escapes.** If solutions `u k` converge locally uniformly to `u` and their energies
  tend to that of `u`, then `u k` tends to `u` uniformly on `S`
  (`TauCeti.SmoothTwoForm.eventually_forall_mem_of_tendsto_setIntegral_floerEnergyDensity`).
* **The energies converge.** The energy is determined by the orbits, the class and the integrated
  curvature of `K`, which has compact support in `S`.

## Main results

In the namespace `TauCeti.SmoothTwoForm`:

* `HasBijectiveFloerLinearization.eventually_nhds_isFloerPairOfPants_eq`: nondegenerate Floer pairs
  of pants are isolated.

In the namespace `TauCeti.SmoothTwoForm.IsFloerPairOfPants`:

* `eventually_nhds_forall_mem`: Floer pairs of pants with the same orbits and the same class as `u`
  which are near `u` in `C(S, M)` are near `u` uniformly on `S`.
* `exists_isFloerChart_hasBijectiveFloerLinearization_of_surjective_of_index_eq_zero`:
  for `J` compatible with `σ`, a solution of index `0` with nondegenerate contractible orbits has a
  chart in which, for a smooth torsion-free connection and `2 ≤ p < ∞`, it is enough that the
  linearized operator is onto.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the moduli spaces of pairs of pants.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Section 3.1, on moduli spaces near regular curves, and
  Section 8.1, on perturbed pseudoholomorphic curves.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. **7** (1999), 143–229, on the convergence of solutions without loss of energy.
-/

public section

noncomputable section

open Bundle Complex CovariantDerivative Filter Function MeasureTheory Set
  AlgebraicTopology HomotopyGroup TauCeti.ConformalSobolev TauCeti.Floer
  TauCeti.ThricePuncturedSphere TauCeti.ThricePuncturedSphere.Puncture
open scoped ENNReal Manifold Topology

namespace TauCeti.SmoothTwoForm

attribute [local instance] InnerProductSpace.complexToReal

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M]
  [T2Space M] [CompactSpace M] {σ : SmoothTwoForm I M}
  {a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {K : ℂ → M → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → M → ℝ} {T₀ : ℝ}
  {J : ℝ × ℝ → ∀ x : M, AlmostComplexStructure (TangentSpace I x)}
  {Jq : Puncture → ℝ → ∀ x : M, AlmostComplexStructure (TangentSpace I x)} {u : ℝ × ℝ → M}
  {x : ∀ q, contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1}

namespace IsFloerPairOfPants

/-- **Regular Floer pairs of pants of index `0` are nondegenerate.** Let `(M, σ)` be a closed
symplectic manifold and `F` a complex inner product space of the real dimension of `M`. Let `K` and
`J` be smooth Floer data, equal beyond the height `T₀` on every end `q` to `H_q(t) dt` and `J_q(t)`,
with `J` compatible with `σ`. Then every Floer pair of pants `u` of index `0` with nondegenerate
contractible orbits has a chart with uniform coefficients such that `u` is nondegenerate as soon as
the linearized operator in this chart, for some smooth torsion-free connection and some
`2 ≤ p < ∞`, is onto. -/
theorem exists_isFloerChart_hasBijectiveFloerLinearization_of_surjective_of_index_eq_zero
    (hu : IsFloerPairOfPants σ K J (fun q t ↦ (x q).val (q.endSign * t)) u) (hσ : σ.IsSymplectic)
    (hc : ∀ y b, c (hurewiczIntHom M y 1 b) = hσ.isNondegenerate.firstChernHom y b)
    (hF : Module.finrank ℝ F = Module.finrank ℝ E)
    (hK : ∀ z ∈ thricePuncturedSphereReal, ∀ (x : M) (v : ℂ),
      ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞)
        (uncurry fun z x ↦ K (equivRealProdCLM.symm z) x v) (z, x))
    (hKH : ∀ q w y, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w y = H q (q.endCoord w).im y • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry (H q)))
    (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α J)
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
    (hJc : ∀ z ∈ thricePuncturedSphereReal, ∀ x,
      (hσ.isNondegenerate.symplecticFormAt x).Compatible (J z x))
    (hJe : ∀ q s t x, T₀ ≤ s → J (positiveEndChart q (s, t)) x = Jq q t x)
    (hx : ∀ q, IsNondegenerateFixedPt I
      (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H q t)) 0 1) ((x q).val 0))
    (κ : ∀ q, OrbitCapClass a c (x q)) (hind : hu.index hσ hc hHs κ = 0) :
    ∃ (Φ : ℝ × ℝ → F → M) (r : ℝ),
      IsFloerChart σ thricePuncturedSphereReal cylindricalWeight K J u Φ r ∧
      ∀ (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
        [ContMDiffCovariantDerivative cov (⊤ : ℕ∞)], cov.IsTorsionFree →
      ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)], 2 ≤ p → p ≠ ∞ →
        Surjective ((jetOperator p (areaMeasure thricePuncturedSphereReal cylindricalWeight)
              (σ.floerFrameConformalJetCoeff cov cylindricalWeight
                (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
                (fun z y ↦ K (equivRealProdCLM.symm z) y 1)
                (fun z y ↦ K (equivRealProdCLM.symm z) y Complex.I) (fun z ↦ Φ z 0)
                fun z ↦ fiberChartFrame I Φ z 0)).comp
            (ConformalSobolev.W1p F thricePuncturedSphereReal cylindricalWeight p).subtypeL) →
        HasBijectiveFloerLinearization F σ thricePuncturedSphereReal cylindricalWeight K J u := by
  obtain ⟨Φ, r, hΦ, h⟩ :=
    hu.exists_isFloerChart hσ hc hF hK hKH hH hHs hJ hJc hJe hx κ
  refine ⟨Φ, r, hΦ, fun cov _ htor p hp hp₂ hpt hs ↦ ?_⟩
  obtain ⟨hDf, hDi⟩ := h cov htor hp₂ hpt
  exact hasBijectiveFloerLinearization_iff.2 ⟨Φ, r, hΦ, cov, htor, p, hp,
    ENNReal.one_lt_two.trans_le hp₂, hpt,
    ContinuousLinearMap.bijective_of_surjective_of_index_eq_zero _ hDf.finite_ker hs
      (hDi.trans hind)⟩

end IsFloerPairOfPants

/-- Floer pairs of pants with the same orbits and the same class which converge pointwise have
convergent energies. -/
private theorem tendsto_setIntegral_floerEnergyDensity_of_productClass_eq
    (hσ : σ.IsNondegenerate) {hσ₁ : IsSmoothForm I 1 σ.val} {hdσ : mextDeriv σ.val = 0}
    (ha : ∀ y b, a (hurewiczIntHom M y 1 b) = sphereIntegralHom y hσ₁ hdσ b)
    (hK : ∀ z ∈ thricePuncturedSphereReal, ∀ (x : M) (v : ℂ),
      ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞)
        (uncurry fun z x ↦ K (equivRealProdCLM.symm z) x v) (z, x))
    (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry (H q)))
    (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α J)
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ thricePuncturedSphereReal, ∀ x, (hσ.symplecticFormAt x).Tames (J z x))
    (hJe : ∀ q s t x, T₀ ≤ s → J (positiveEndChart q (s, t)) x = Jq q t x)
    (κ : ∀ q, OrbitCapClass a c (x q)) {v : ℕ → ℝ × ℝ → M}
    (hv : ∀ k, IsFloerPairOfPants σ K J (fun q t ↦ (x q).val (q.endSign * t)) (v k))
    (hu : IsFloerPairOfPants σ K J (fun q t ↦ (x q).val (q.endSign * t)) u)
    (hvu : ∀ k, (hv k).productClass κ = hu.productClass κ)
    (hlim : ∀ z ∈ thricePuncturedSphereReal, Tendsto (fun k ↦ v k z) atTop (𝓝 (u z))) :
    Tendsto (fun k ↦ ∫ z in thricePuncturedSphereReal, σ.floerEnergyDensity
        (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) (v k) z) atTop
      (𝓝 (∫ z in thricePuncturedSphereReal, σ.floerEnergyDensity
        (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) u z)) := by
  have hE {w : ℝ × ℝ → M}
      (hw : IsFloerPairOfPants σ K J (fun q t ↦ (x q).val (q.endSign * t)) w) :=
    hw.setIntegral_floerEnergyDensity_eq_action_add_action_sub_action hσ ha hK hKH hH hHs hJ hJt
      hJe κ
  simp only [fun k ↦ hE (hv k), hE hu, hvu]
  -- The data are the values at `0` of a constant family over the real line.
  exact tendsto_const_nhds.sub <|
    hσ.tendsto_setIntegral_hamiltonianCurvature_of_eq_smul_endAngularForm (I' := 𝓘(ℝ))
      (K := fun _ : ℝ ↦ K) (H := fun _ ↦ H) (A := {0}) (p := fun _ ↦ 0) (p₀ := 0)
      (fun p z hz x w ↦ ((hK z hz x w).of_le (by simp)).comp ((p, z), x)
        (contMDiff_fst.snd.prodMk contMDiff_snd).contMDiffAt) (fun _ _ ↦ hKH) (fun _ _ ↦ hH)
      (fun _ _ q ↦ (hHs q).of_le (by simp)) (fun _ ↦ rfl) rfl tendsto_const_nhds
      (fun k ↦ (hv k).contMDiffOn_one.continuousOn)
      (ae_restrict_of_forall_mem isOpen_thricePuncturedSphereReal.measurableSet hlim)

/-- **Floer pairs of pants with the same class near `u` are uniformly near `u`.** Let `σ` be a
closed nondegenerate two-form on a closed manifold `M`, whose integral over spheres is `a` of their
Hurewicz classes. Let `K` and `J` be smooth Floer data on the pair of pants, equal beyond the height
`T₀` on every end `q` to `H_q(t) dt` and `J_q(t)`, with `J` tamed by `σ` and nondegenerate
one-periodic orbits of the `H_q`. Let `u` be a Floer pair of pants with contractible orbits `x_q`,
and `f` its restriction to `S`. For every neighbourhood `D` of the diagonal of `M`, all Floer pairs
of pants `v` with the orbits `x_q` and the class of `u` whose restriction is near `f` in `C(S, M)`,
that is, locally uniformly on `S`, satisfy `(u z, v z) ∈ D` for all `z ∈ S`. -/
theorem IsFloerPairOfPants.eventually_nhds_forall_mem
    (hu : IsFloerPairOfPants σ K J (fun q t ↦ (x q).val (q.endSign * t)) u)
    (hσ : σ.IsNondegenerate) {hσ₁ : IsSmoothForm I 1 σ.val} {hdσ : mextDeriv σ.val = 0}
    (ha : ∀ y b, a (hurewiczIntHom M y 1 b) = sphereIntegralHom y hσ₁ hdσ b)
    (hK : ∀ z ∈ thricePuncturedSphereReal, ∀ (x : M) (v : ℂ),
      ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞)
        (uncurry fun z x ↦ K (equivRealProdCLM.symm z) x v) (z, x))
    (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry (H q)))
    (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α J)
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ thricePuncturedSphereReal, ∀ x, (hσ.symplecticFormAt x).Tames (J z x))
    (hJe : ∀ q s t x, T₀ ≤ s → J (positiveEndChart q (s, t)) x = Jq q t x)
    (hnd : ∀ q, ∀ y ∈ periodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H q t)) 0 1) (y 0))
    (κ : ∀ q, OrbitCapClass a c (x q)) {D : Set (M × M)} (hDo : IsOpen D)
    (hdiag : ∀ y, (y, y) ∈ D) {f : C(thricePuncturedSphereReal, M)} (hf : ∀ z, f z = u z) :
    ∀ᶠ g in 𝓝 f, ∀ (v : ℝ × ℝ → M)
      (hv : IsFloerPairOfPants σ K J (fun q t ↦ (x q).val (q.endSign * t)) v),
      hv.productClass κ = hu.productClass κ → (∀ z : thricePuncturedSphereReal, g z = v z) →
        ∀ z ∈ thricePuncturedSphereReal, (u z, v z) ∈ D := by
  have : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  have h := isOpen_thricePuncturedSphereReal.eventually_nhds_of_forall_seq
    (P := fun v ↦ ∃ hv : IsFloerPairOfPants σ K J (fun q t ↦ (x q).val (q.endSign * t)) v,
      hv.productClass κ = hu.productClass κ)
    (Q := fun v ↦ ∀ z ∈ thricePuncturedSphereReal, (u z, v z) ∈ D) (fun v hv hlim ↦
      eventually_forall_mem_of_tendsto_setIntegral_floerEnergyDensity hσ hK hKH hH hHs hJ hJt hJe
        (fun k ↦ (hv k).1) hu hlim (tendsto_setIntegral_floerEnergyDensity_of_productClass_eq hσ ha
          hK hKH hH hHs hJ hJt hJe κ (fun k ↦ (hv k).1) hu (fun k ↦ (hv k).2) fun z hz ↦
            (hlim z hz).comp (tendsto_id.prodMk tendsto_const_nhds)) hnd hDo hdiag) hf
  exact h.mono fun g hg v hv hvu ↦ hg v ⟨hv, hvu⟩

/-- **Nondegenerate Floer pairs of pants are isolated.** Let `σ` be a closed nondegenerate two-form
on a closed manifold `M`, whose integral over spheres is `a` of their Hurewicz classes. Let `K` and
`J` be smooth Floer data on the pair of pants, equal beyond the height `T₀` on every end `q` to
`H_q(t) dt` and `J_q(t)`, with `J` tamed by `σ` and nondegenerate one-periodic orbits of the `H_q`.
Let `u` be a nondegenerate Floer pair of pants with contractible orbits `x_q`, and `f` its
restriction to `S`. Then no other Floer pair of pants with the orbits `x_q` and the class of `u`
lies in a small neighbourhood of `f` in `C(S, M)`, that is, near `f` locally uniformly on `S`. -/
theorem HasBijectiveFloerLinearization.eventually_nhds_isFloerPairOfPants_eq
    (hnu : HasBijectiveFloerLinearization F σ thricePuncturedSphereReal cylindricalWeight K J u)
    (hu : IsFloerPairOfPants σ K J (fun q t ↦ (x q).val (q.endSign * t)) u)
    (hσ : σ.IsNondegenerate) {hσ₁ : IsSmoothForm I 1 σ.val} {hdσ : mextDeriv σ.val = 0}
    (ha : ∀ y b, a (hurewiczIntHom M y 1 b) = sphereIntegralHom y hσ₁ hdσ b)
    (hK : ∀ z ∈ thricePuncturedSphereReal, ∀ (x : M) (v : ℂ),
      ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞)
        (uncurry fun z x ↦ K (equivRealProdCLM.symm z) x v) (z, x))
    (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry (H q)))
    (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α J)
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ thricePuncturedSphereReal, ∀ x, (hσ.symplecticFormAt x).Tames (J z x))
    (hJe : ∀ q s t x, T₀ ≤ s → J (positiveEndChart q (s, t)) x = Jq q t x)
    (hnd : ∀ q, ∀ y ∈ periodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H q t)) 0 1) (y 0))
    (κ : ∀ q, OrbitCapClass a c (x q)) {f : C(thricePuncturedSphereReal, M)}
    (hf : ∀ z, f z = u z) :
    ∀ᶠ g in 𝓝 f, ∀ (v : ℝ × ℝ → M)
      (hv : IsFloerPairOfPants σ K J (fun q t ↦ (x q).val (q.endSign * t)) v),
      hv.productClass κ = hu.productClass κ →
        (∀ z : thricePuncturedSphereReal, g z = v z) → g = f := by
  obtain ⟨Φ, r, hΦ, cov, htor, p, _, hp, hpt, hD⟩ := hasBijectiveFloerLinearization_iff.1 hnu
  obtain ⟨D, hDo, hdiag, hDu⟩ := hΦ.exists_isOpen_forall_eqOn isWeight_cylindricalWeight
    isHeight_cylindricalHeight hu.isComplexLinearMap hσ
    (fun z hz x v ↦ (hK z hz x v).of_le (by simp)) (fun α ↦ (hJ α).of_le (by simp)) htor hp hpt
    ⟨hD.1, by rw [hD.2.range_eq]; exact isClosed_univ⟩
  refine (hu.eventually_nhds_forall_mem hσ ha hK hKH hH hHs hJ hJt hJe hnd κ hDo hdiag hf).mono
    fun g hg v hv hvu hgv ↦ ContinuousMap.ext fun z ↦ ?_
  rw [hgv, hf, hDu hv.contMDiffOn_one hv.isComplexLinearMap (hg v hv hvu hgv) z.property]

end TauCeti.SmoothTwoForm
