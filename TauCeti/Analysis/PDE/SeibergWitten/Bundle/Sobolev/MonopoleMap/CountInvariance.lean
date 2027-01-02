/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.LocallyConstant.Basic
public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Configuration.Count
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Density.BesselPotential.Smooth.Basic
import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Configuration.Count.LocallyConstant
import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Sobolev.MonopoleMap.Isolated
import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Sobolev.MonopoleMap.Persistence
import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Sobolev.MonopoleMap.Properness
import TauCeti.Topology.Separation.Finsum

/-!
# Invariance of the signed count of Seiberg–Witten solutions

Let `X` be a closed connected almost Hermitian four-manifold and `s` a smooth `Spinᶜ` structure
inducing its orientation, whose positive half-spinors have complex dimension two. For a smooth
two-form `η`, the signed count `TauCeti.SpinCStructure.canonicalMonopoleCount` is the sum of the
canonical signs of the solutions modulo gauge of the Seiberg–Witten equations `F_A⁺ = q(ψ) + η⁺`,
`D_A ψ = 0` for the Levi-Civita connection. This file proves that the count does not change along
families of perturbations all of whose solutions are nondegenerate, that is, have a bijective
gauge-fixed linearization `ℒ`.

**Proof.** Let the self-dual parts of `η l` depend continuously on `l` in `H^t`, `t > 2`, and let
all solutions for `η l₀` be nondegenerate. Then they form finitely many gauge orbits. Consider the
space of gauge orbits with the `H^t` topology, which is Hausdorff
(`TauCeti.SpinCStructure.t2Space_gaugeOrbitSpace`). For `l` near `l₀`:

* near each orbit of solutions for `η l₀` there is exactly one orbit of solutions for `η l`
  (`TauCeti.SpinCStructure.exists_tendsto_isSolution_of_bijective`);
* it has the same canonical sign
  (`TauCeti.SpinCStructure.MonopoleConfiguration.eventually_canonicalSign_eq`);
* there are no other orbits of solutions for `η l`, since the solutions modulo gauge form a proper
  family (`TauCeti.SpinCStructure.eventually_forall_solutionOrbits_mem`).

So the two counts are sums of the same signs. Nothing is claimed for families which contain a
perturbation with a degenerate solution, or for a change of the metric.

## Main results

* `TauCeti.SpinCStructure.eventually_canonicalMonopoleCount_eq`: the count for `η l` is that for
  `η l₀` for `l` near `l₀`.
* `TauCeti.SpinCStructure.isLocallyConstant_canonicalMonopoleCount`: the count is locally constant
  on a family of perturbations all of whose solutions are nondegenerate.
* `TauCeti.SpinCStructure.canonicalMonopoleCount_eq_of_preconnectedSpace`: it is constant if the
  parameter space is connected.

## References

* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, Chapter 6.
* C. H. Taubes, *SW ⇒ Gr: From the Seiberg–Witten equations to pseudo-holomorphic curves*, J. Amer.
  Math. Soc. 9 (1996), 845–918, §1–2.
-/

public section

noncomputable section

open Bundle Module CliffordAlgebra CliffordAlgebra.spinCGroup TauCeti.CliffordAlgebra
  TauCeti.PrincipalBundle
open TauCeti.ManifoldTotalSpace (fiberwiseMap)
open CovariantDerivative (leviCivitaConnection isMetricCompatible_leviCivitaConnection)
open Filter
open scoped Manifold ContDiff Topology

namespace TauCeti.SpinCStructure

open TwoFormModel Orientation.HalfSpinModel MonopoleConfiguration

/-- The proof that the standard form on `ℝ⁴` is nonzero, on which `Spinᶜ(4)` depends. -/
local notation "hpos" => QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm 4 0)
local notation "SpinC" => spinCGroup (realCliffordForm 4 0) hpos

local notation "EuclideanOrthogonal" =>
  unitary (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))

local notation "IO" => Unitary.model (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))

local notation "IC" => ModelWithCorners.prod 𝓘(ℝ, realSpinLieModel 4) (𝓡 1)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fact (finrank ℝ V = 4)]
  {Q : QuadraticForm ℝ V} {o : Orientation ℝ V (Fin 4)}
  {hQ : ∀ v, Q v = -‖v‖ ^ 2} {b : OrthonormalBasis (Fin 4) ℝ V}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
  {hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)}
  {n : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (CoordinateSpace n) X]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ X] [T2Space X] [CompactSpace X]
  [PathConnectedSpace X]
  [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : X ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ (CoordinateSpace n))]
  {s : SpinCStructure (CoordinateSpace n)
    (fun x : X ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) 4}
  [ContMDiffFiberBundle ∞ SpinC s.P 𝓘(ℝ, CoordinateSpace n) IC]

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)
local notation "Λ⁺" => selfDual o hQ b

-- Metric compatibility of a connection is stated for a `C¹` metric, which the smooth one is.
attribute [local instance] IsContMDiffRiemannianBundle.tangentOneOfInfty

-- The Levi-Civita connection is defined for a continuous metric, which the smooth one is.
attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

/-- The topology on the dual of the negative half-spinor bundle. It is found here, but not when the
type of a partition is elaborated. -/
local instance instTopologicalSpaceTotalSpaceNegativeSpinorDualCountInvariance :
    TopologicalSpace (TotalSpace (o.HalfSpinModel hQ b ρ hρ (-1) →L[ℝ] ℝ)
      fun x ↦ s.halfSpinorBundle o hQ b ρ hρ (-1) x →L[ℝ] DensityBundle I₀ X x) :=
  inferInstance

variable {om : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) X (Fin (2 + 2))}
  {hs : ContMDiff (𝓘(ℝ, CoordinateSpace n).prod IC) (𝓘(ℝ, CoordinateSpace n).prod IO) ∞
    (fiberwiseMap (F := SpinC) (F' := EuclideanOrthogonal) s.frameFiber)}
  (hom : ∀ x, OrthonormalFrameLift.fiberOrientation s
    (Orientation.map (Fin 4) b.repr.toLinearEquiv o) x = om.orientationAt x)

/-- The proof that the Levi-Civita connection is compatible with the metric. -/
local notation "hLC" => isMetricCompatible_leviCivitaConnection (M := X) I₀

variable {j : SmoothAlmostComplexStructure 𝓘(ℝ, CoordinateSpace n) X}
  (hjo : j.IsCompatibleOrientation om)

section Orbits

variable {κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂]
  (P₁ : SquareChartPartition κ₁ 𝓘(ℝ, CoordinateSpace n)
    ((CoordinateSpace n [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] ℝ)
    fun x : X ↦ (TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin 1]→L[ℝ] Trivial X ℝ x) →L[ℝ]
      DensityBundle 𝓘(ℝ, CoordinateSpace n) X x)
  (P₂ : SquareChartPartition κ₂ 𝓘(ℝ, CoordinateSpace n) (o.HalfSpinModel hQ b ρ hρ 1 →L[ℝ] ℝ)
    fun x ↦ s.halfSpinorBundle o hQ b ρ hρ 1 x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) X x)
  {r : ℝ}

omit [PathConnectedSpace X] in
/-- The signed count as a sum over the gauge orbits of solutions, for a function `σ` on all gauge
orbits which gives the canonical sign. -/
private theorem canonicalMonopoleCount_eq_finsum_mem_solutionOrbits
    {σ : GaugeOrbitSpace P₁ P₂ r → ℤ}
    (hσ : ∀ c, σ (gaugeOrbit P₁ P₂ r c) = c.canonicalSign hs hom hjo) (η : SmoothForm I₀ X ℝ 2) :
    canonicalMonopoleCount o hQ b ρ hρ hs hom hjo η =
      ∑ᶠ β ∈ solutionOrbits P₁ P₂ r hs hLC η, σ β := by
  rw [canonicalMonopoleCount_def, ← finsum_set_coe_eq_finsum_mem]
  refine finsum_eq_of_bijective _ (monopoleModuliEquivSolutionOrbits P₁ P₂ r hLC η).bijective
    fun m ↦ ?_
  obtain ⟨c, rfl⟩ := Quotient.exists_rep m
  rw [coe_monopoleModuliEquivSolutionOrbits_mk, hσ, MonopoleModuli.canonicalSign_mk]

omit [PathConnectedSpace X] in
/-- The canonical sign as a function on gauge orbits. -/
private theorem exists_forall_eq_canonicalSign : ∃ σ : GaugeOrbitSpace P₁ P₂ r → ℤ,
    ∀ c, σ (gaugeOrbit P₁ P₂ r c) = c.canonicalSign hs hom hjo := by
  refine ⟨fun β ↦ (gaugeOrbit_surjective P₁ P₂ r β).choose.canonicalSign hs hom hjo, fun c ↦ ?_⟩
  obtain ⟨u, hu⟩ := (gaugeOrbit_eq_gaugeOrbit_iff P₁ P₂ r).1
    (gaugeOrbit_surjective P₁ P₂ r (gaugeOrbit P₁ P₂ r c)).choose_spec
  exact congrArg _ ((congrArg (canonicalSign hs hom hjo) hu).symm.trans
    (canonicalSign_smul hs hom hjo u c))

/-- **Nondegenerate orbits persist.** Near the gauge orbit of a nondegenerate solution `c₀` with
perturbation `η₀`, there is exactly one orbit of solutions for the perturbations `η l`, for `l` far
along `ℓ`, if the self-dual parts of `η l` converge to that of `η₀` in `H^(r - 1)`, `r > 2`. It
converges to the orbit of `c₀`, and eventually it has the canonical sign of `c₀`. -/
private theorem exists_tendsto_gaugeOrbit_of_bijective {κ₃ Λ : Type*} [Fintype κ₃] {ℓ : Filter Λ}
    (P₃ : SquareChartPartition κ₃ I₀ (Λ⁺ →L[ℝ] ℝ)
      fun x ↦ s.selfDualTwoFormBundle o hQ b x →L[ℝ] DensityBundle I₀ X x) (hr : 2 < r)
    {η : Λ → SmoothForm I₀ X ℝ 2} {η₀ : SmoothForm I₀ X ℝ 2}
    (hη : Tendsto (fun l ↦ P₃.ofContMDiffSection (r - 1)
      (s.selfDualPartSection o hQ b hs (SmoothBundleForm.toContMDiffSection (η l)))) ℓ
      (𝓝 (P₃.ofContMDiffSection (r - 1)
        (s.selfDualPartSection o hQ b hs (SmoothBundleForm.toContMDiffSection η₀)))))
    {σ : GaugeOrbitSpace P₁ P₂ r → ℤ}
    (hσ : ∀ c, σ (gaugeOrbit P₁ P₂ r c) = c.canonicalSign hs hom hjo)
    {c₀ : s.MonopoleConfiguration o hQ b ρ hρ I₀} (hc₀ : c₀.IsSolution hs hLC η₀)
    (hb : Function.Bijective
      (s.gaugeFixedLinearizationSection hs c₀.connection.isConnectionForm c₀.spinor)) :
    ∃ u : Λ → GaugeOrbitSpace P₁ P₂ r, Tendsto u ℓ (𝓝 (gaugeOrbit P₁ P₂ r c₀)) ∧
      (∃ N ∈ 𝓝 (gaugeOrbit P₁ P₂ r c₀), ∀ᶠ l in ℓ,
        {β | β ∈ solutionOrbits P₁ P₂ r hs hLC (η l) ∧ β ∈ N} = {u l}) ∧
      ∀ᶠ l in ℓ, σ (u l) = σ (gaugeOrbit P₁ P₂ r c₀) := by
  have hE : finrank ℝ (CoordinateSpace n) = 4 :=
    (Fact.out : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ (CoordinateSpace n)).symm.trans
      finrank_euclideanSpace_fin
  have hr' : finrank ℝ (CoordinateSpace n) < 2 * r := by rw [hE]; push_cast; linarith
  obtain ⟨c, hc, hsol, huniq⟩ := exists_tendsto_isSolution_of_bijective P₁ P₂ P₃ hr hη hc₀ hb
  obtain ⟨p, hp, q, hq, hpq⟩ := eventually_prod_iff.1 huniq
  have hquot := isOpenQuotientMap_gaugeOrbit (s := s) (o := o) (hQ := hQ) (b := b) (ρ := ρ)
    (hρ := hρ) P₁ P₂ r
  have hu : Tendsto (fun l ↦ gaugeOrbit P₁ P₂ r (c l)) ℓ (𝓝 (gaugeOrbit P₁ P₂ r c₀)) := by
    have h := (hquot.continuous.tendsto _).comp hc
    simpa only [Function.comp_def, Equiv.symm_apply_apply] using h
  have hN : (gaugeOrbit P₁ P₂ r ∘ (withSobolevTopologyEquiv P₁ P₂ r).symm) '' {c | p c} ∈
      𝓝 (gaugeOrbit P₁ P₂ r c₀) := by
    have h := hquot.isOpenMap.image_mem_nhds hp
    rwa [Function.comp_apply, Equiv.symm_apply_apply] at h
  refine ⟨_, hu, ⟨_, hN, ?_⟩, ?_⟩
  · filter_upwards [hsol, hq, hu.eventually_mem hN] with l hl hql hul
    refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.2
      ⟨(gaugeOrbit_mem_solutionOrbits P₁ P₂ r).2 hl, hul⟩)
    rintro _ ⟨hβ, c', hc', rfl⟩
    obtain ⟨u, hu⟩ := hpq hc' hql ((gaugeOrbit_mem_solutionOrbits P₁ P₂ r).1 hβ)
    exact (gaugeOrbit_smul P₁ P₂ r u _).symm.trans (congrArg _ hu)
  · filter_upwards [hc.eventually (eventually_canonicalSign_eq hs hom hjo P₁ P₂ hr' c₀ hb)]
      with l hl
    rw [hσ, hσ, ← hl, Equiv.symm_apply_apply]

end Orbits

/-- **The signed count is locally constant in the perturbation.** Let `η l` be smooth two-forms
whose self-dual parts depend continuously on the parameter `l` in `H^t`, `t > 2`. If every solution
with perturbation `η l₀` is nondegenerate, then the signed count for `η l` is that for `η l₀` for
all `l` near `l₀`. -/
theorem eventually_canonicalMonopoleCount_eq {κ₃ : Type*} [Fintype κ₃]
    (P₃ : SquareChartPartition κ₃ I₀ (Λ⁺ →L[ℝ] ℝ)
      fun x ↦ s.selfDualTwoFormBundle o hQ b x →L[ℝ] DensityBundle I₀ X x)
    (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2) {t : ℝ} (ht : 2 < t) {Λ : Type*}
    [TopologicalSpace Λ] {η : Λ → SmoothForm I₀ X ℝ 2}
    (hη : Continuous fun l ↦ P₃.ofContMDiffSection t
      (s.selfDualPartSection o hQ b hs (SmoothBundleForm.toContMDiffSection (η l)))) {l₀ : Λ}
    (hb : ∀ c : s.MonopoleConfiguration o hQ b ρ hρ I₀, c.IsSolution hs hLC (η l₀) →
      Function.Bijective
        (s.gaugeFixedLinearizationSection hs c.connection.isConnectionForm c.spinor)) :
    ∀ᶠ l in 𝓝 l₀, canonicalMonopoleCount o hQ b ρ hρ hs hom hjo (η l) =
      canonicalMonopoleCount o hQ b ρ hρ hs hom hjo (η l₀) := by
  obtain ⟨_, ⟨P₁⟩⟩ := exists_squareChartPartition (I := I₀)
    (F := (CoordinateSpace n [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] ℝ)
    (V := fun x : X ↦ (TangentSpace I₀ x [⋀^Fin 1]→L[ℝ] Trivial X ℝ x) →L[ℝ] DensityBundle I₀ X x)
  obtain ⟨_, ⟨P₂⟩⟩ := exists_squareChartPartition (I := I₀)
    (F := o.HalfSpinModel hQ b ρ hρ 1 →L[ℝ] ℝ)
    (V := fun x ↦ s.halfSpinorBundle o hQ b ρ hρ 1 x →L[ℝ] DensityBundle I₀ X x)
  have hE : finrank ℝ (CoordinateSpace n) = 4 :=
    (Fact.out : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ (CoordinateSpace n)).symm.trans
      finrank_euclideanSpace_fin
  have : T2Space (GaugeOrbitSpace (s := s) (o := o) (hQ := hQ) (b := b) (ρ := ρ) (hρ := hρ)
      P₁ P₂ t) := t2Space_gaugeOrbitSpace P₁ P₂ (by rw [hE]; push_cast; linarith)
  obtain ⟨σ, hσ⟩ := exists_forall_eq_canonicalSign hom hjo P₁ P₂ (r := t)
  simp only [canonicalMonopoleCount_eq_finsum_mem_solutionOrbits hom hjo P₁ P₂ hσ]
  have hfin : (solutionOrbits P₁ P₂ t hs hLC (η l₀)).Finite :=
    (isCompact_solutionOrbits hom P₁ P₂ h₂ t (η l₀)).finite
      (isDiscrete_solutionOrbits P₁ P₂ ht fun c hc ↦ (hb c hc).1)
  refine eventually_finsum_mem_eq_finsum_mem_of_glue (x := id) (j := fun _ ↦ id) hfin
    Function.injective_id.injOn (fun β hβ ↦ ?_) fun N hN ↦ ?_
  · obtain ⟨c₀, rfl⟩ := gaugeOrbit_surjective P₁ P₂ t β
    have hc₀ := (gaugeOrbit_mem_solutionOrbits P₁ P₂ t).1 hβ
    exact exists_tendsto_gaugeOrbit_of_bijective hom hjo P₁ P₂ P₃ ht
      (P₃.tendsto_ofContMDiffSection_of_le (sub_one_lt t).le (hη.tendsto l₀)) hσ hc₀ (hb c₀ hc₀)
  · have h := eventually_forall_solutionOrbits_mem hom P₁ P₂ P₃ h₂ ht (lt_add_one t) hη
      (U := Set.univ ×ˢ ⋃ β ∈ solutionOrbits P₁ P₂ t hs hLC (η l₀), interior (N β))
      (isOpen_univ.prod (isOpen_biUnion fun _ _ ↦ isOpen_interior)) (l₀ := l₀) fun β hβ ↦
        ⟨trivial, Set.mem_biUnion hβ (mem_interior_iff_mem_nhds.2 (hN β hβ))⟩
    filter_upwards [h] with l hl β hβ
    obtain ⟨β', hβ', h'⟩ := Set.mem_iUnion₂.1 (hl β hβ).2
    exact ⟨β', hβ', interior_subset h'⟩

section Family

variable {κ₃ : Type*} [Fintype κ₃]
  (P₃ : SquareChartPartition κ₃ 𝓘(ℝ, CoordinateSpace n) (selfDual o hQ b →L[ℝ] ℝ)
    fun x ↦ s.selfDualTwoFormBundle o hQ b x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) X x)
  (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2) {t : ℝ} (ht : 2 < t) {Λ : Type*}
  [TopologicalSpace Λ] {η : Λ → SmoothForm 𝓘(ℝ, CoordinateSpace n) X ℝ 2}
  (hη : Continuous fun l ↦ P₃.ofContMDiffSection t
    (s.selfDualPartSection o hQ b hs (SmoothBundleForm.toContMDiffSection (η l))))
  (hb : ∀ l, ∀ c : s.MonopoleConfiguration o hQ b ρ hρ 𝓘(ℝ, CoordinateSpace n),
    c.IsSolution hs (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, CoordinateSpace n)) (η l) →
      Function.Bijective
        (s.gaugeFixedLinearizationSection hs c.connection.isConnectionForm c.spinor))

include h₂ ht hη hb

/-- The signed count is a locally constant function on a family of perturbations all of whose
solutions are nondegenerate. -/
theorem isLocallyConstant_canonicalMonopoleCount :
    IsLocallyConstant fun l ↦ canonicalMonopoleCount o hQ b ρ hρ hs hom hjo (η l) :=
  (IsLocallyConstant.iff_eventually_eq _).2 fun l₀ ↦
    eventually_canonicalMonopoleCount_eq hom hjo P₃ h₂ ht hη (hb l₀)

/-- **Invariance of the signed count.** Two perturbations which are joined by a connected family of
perturbations all of whose solutions are nondegenerate have the same signed count. -/
theorem canonicalMonopoleCount_eq_of_preconnectedSpace [PreconnectedSpace Λ] (l l' : Λ) :
    canonicalMonopoleCount o hQ b ρ hρ hs hom hjo (η l) =
      canonicalMonopoleCount o hQ b ρ hρ hs hom hjo (η l') :=
  (isLocallyConstant_canonicalMonopoleCount hom hjo P₃ h₂ ht hη hb).apply_eq_of_preconnectedSpace
    l l'

end Family

end TauCeti.SpinCStructure
