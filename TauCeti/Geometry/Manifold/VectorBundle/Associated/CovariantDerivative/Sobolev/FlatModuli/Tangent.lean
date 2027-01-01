/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Sobolev.FlatModuli.Stabilizer
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CovariantDerivative.Exterior
import TauCeti.Geometry.Lie.Subgroup.Conjugate
import TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge.Stabilizer.Holonomy
import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.CoulombGauge
import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Metric
import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Sobolev.CoulombSlice
import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Sobolev.SliceQuotient
import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Sobolev.SobolevCoefficient
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Existence

/-!
# Tangent vectors of families of weakly flat connections

Let `P` be a principal `G`-bundle over a compact connected manifold `M`, with `G` compact and an
`Ad`-invariant inner product on the Lie algebra of `G`, and let `dim M < 2 s`. Let `X` be a manifold
and `Θ + a(x)`, `x ∈ X`, a family of weakly flat connections of class `H^s`, differentiable at `x₀`
as a map to `H^s(T*M ⊗ ad P)`, for which `A₀ = Θ + a(x₀)` is smooth. This file describes how the
derivative of the family at `x₀` depends on the classes of the connections `Θ + a(x)` in the moduli
space `TauCeti.AssociatedBundle.sobolevFlatModuli`.

* The tangent vectors `b` of the family at `x₀` satisfy the linearized equation `d_{A₀} b = 0`.
* If `Θ + a'(x)` is another such family through `A₀` with the same classes, and the stabilizer type
  of the classes is constant near `x₀`, then the tangent vectors of the two families differ by
  exact one-forms `d_{A₀} ρ` with `ρ ∈ H^(s + 1)(ad P)`.

So on the connections of a fixed stabilizer type, a family of classes has a well-defined derivative
in the first cohomology of `A₀`. The families are not assumed to be related by a family of gauge
transformations which is differentiable, or even continuous, in `x`.

For the second statement, let `ξ(a)` be the small section of `ad P` of class `H^(s + 1)` such that
`exp(ξ(a)) · (Θ + a)` is in Coulomb gauge relative to `A₀`. It is an analytic function of `a` near
`a(x₀)`. If `Θ + a` is weakly flat, then the result is a smooth flat connection `A₀ + ζ`. Its
stabilizer is contained in the stabilizer `Z` of `A₀`. If it has the type of `Z`, it is equal to
`Z`, because a compact subgroup of `G` is not conjugate to a proper subgroup of itself. So `Z` fixes
`ζ`, and since the points of the slice near `A₀` in the class of `A₀ + ζ` are the orbit of `ζ` under
`Z`, the form `ζ` is determined by the class. Hence
`exp(ξ(a(x))) · (Θ + a(x)) = exp(ξ(a'(x))) · (Θ + a'(x))` near `x₀`, and the derivative of
`a ↦ exp(ξ(a)) · (Θ + a)` at `a(x₀)` is `b ↦ b + d_{A₀} (Dξ b)`.

## Main results

* `TauCeti.AssociatedBundle.sobolevExteriorCovDerivCLM_apply_eq_zero_of_hasMFDerivAt`: tangent
  vectors of families of weakly flat connections are closed.
* `TauCeti.AssociatedBundle.exists_sobolevCovariantDerivativeCLM_eq_sub_of_hasMFDerivAt`: the
  tangent vectors of two families with the same classes, of constant stabilizer type, differ by
  exact one-forms.

## References

* J. Huebschmann, *The singularities of Yang–Mills connections for bundles on a surface. I. The
  local model*, Math. Z. 220 (1995), 595–609, arXiv:dg-ga/9411006v1, §2.
* J. Huebschmann, *The singularities of Yang–Mills connections for bundles on a surface. II. The
  stratification*, Math. Z. 221 (1996), 83–92, arXiv:dg-ga/9411007v1.
* S. K. Donaldson and P. B. Kronheimer, *The Geometry of Four-Manifolds*, Oxford University Press,
  1990, §4.2 (slices and isotropy groups of connections).
-/

public section

noncomputable section

open Bundle Filter Module Set TauCeti
open scoped Manifold ContDiff Topology
open TauCeti.Lie (AdjointModule)

namespace TauCeti.AssociatedBundle

open PrincipalBundle SmoothBundleForm

variable {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν]
  {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  {EG : Type*} [NormedAddCommGroup EG] [InnerProductSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  [IsIsometricSMul G (AdjointModule IG G)] [IG.Boundaryless]
  {P : M → Type*} [TopologicalSpace (TotalSpace G P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle G P] [∀ x, MulAction Gᵐᵒᵖ (P x)] [PrincipalBundle G P]
  [ContMDiffFiberBundle ∞ G P 𝓘(ℝ, CoordinateSpace n) IG]
  [ContMDiffVectorBundle ∞ (AdjointModule IG G) (AdjointBundle IG G P) 𝓘(ℝ, CoordinateSpace n)]

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)

/-! ### Gauge fixing is constant on classes of a fixed stabilizer type -/

section GaugeFixing

omit [IsIsometricSMul G (AdjointModule IG G)] [IG.Boundaryless] [CompactSpace M] [T2Space M]
  [ContMDiffVectorBundle ∞ (AdjointModule IG G) (AdjointBundle IG G P)
    𝓘(ℝ, CoordinateSpace n)] in
/-- If the stabilizer of `Θ` is contained in the stabilizer of `Θ'` and their values at a point are
conjugate in the compact group `G`, then they are equal. -/
private theorem gaugeStabilizer_eq_of_le_of_range_evalGaugeStabilizer_eq_map_conj
    [CompactSpace G] [PreconnectedSpace M]
    {Θ Θ' : SmoothForm (𝓘(ℝ, CoordinateSpace n).prod IG) (ManifoldTotalSpace G P) EG 1}
    (hΘ' : IsConnectionForm Θ') (h : gaugeStabilizer Θ ≤ gaugeStabilizer Θ')
    {y₀ : ManifoldTotalSpace G P} {g : G}
    (hg : (evalGaugeStabilizer Θ y₀).range =
      (evalGaugeStabilizer Θ' y₀).range.map (MulAut.conj g).toMonoidHom) :
    gaugeStabilizer Θ = gaugeStabilizer Θ' := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup IG ∞
  have : T2Space G := IG.t2Space_of_lieGroup ∞
  have hle : (evalGaugeStabilizer Θ y₀).range ≤ (evalGaugeStabilizer Θ' y₀).range := by
    rintro _ ⟨u, rfl⟩
    exact ⟨⟨u, h u.property⟩, by simp⟩
  have hK : IsCompact ((evalGaugeStabilizer Θ' y₀).range : Set G) := by
    rw [hΘ'.range_evalGaugeStabilizer]
    exact (Set.isClosed_centralizer _).isCompact
  have heq := Lie.eq_of_le_of_map_conj_eq_map_conj (I := IG) hK hle (g := 1) (g' := g)
    (by simpa [MulAut.one_def] using hg)
  refine le_antisymm h fun u hu ↦ ?_
  obtain ⟨v, hv⟩ := heq.ge ⟨⟨u, hu⟩, rfl⟩
  have huv : (v : gaugeGroup G P I₀ IG) = u :=
    hΘ'.eq_of_mem_gaugeStabilizer_of_apply_eq (h v.property) hu (x₀ := y₀) (by simpa using hv)
  exact huv ▸ v.property

variable
  {Θ : SmoothForm (𝓘(ℝ, CoordinateSpace n).prod IG) (ManifoldTotalSpace G P) EG 1}
  (hΘ : IsConnectionForm Θ)
  (B : SquareChartPartition κ 𝓘(ℝ, CoordinateSpace n)
    ((CoordinateSpace n →L[ℝ] AdjointModule IG G) →L[ℝ] ℝ)
    (fun x : M ↦ (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] AdjointBundle IG G P x) →L[ℝ]
      DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  {s : ℝ}

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty
  IsContMDiffRiemannianBundle.tangentOneOfInfty

/-- Small one-forms `η`, `η'` in Coulomb gauge relative to `Θ` are equal if `Θ + η` and `Θ + η'` are
gauge equivalent and the stabilizer of `Θ + η` has the type of the stabilizer of `Θ`: then the
stabilizer of `Θ` fixes `η`, and `η'` lies in its orbit. -/
private theorem exists_mem_nhds_forall_eq_of_mem_orbit [CompactSpace G] [PreconnectedSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
    (hs : finrank ℝ (CoordinateSpace n) < 2 * s) (y₀ : ManifoldTotalSpace G P) :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
    ∃ U ∈ 𝓝 (0 : B.sobolevSpace s), ∀ η η' : adTensorialForms G P I₀ IG 1,
      B.ofContMDiffSection s (adTensorialOneFormsEquivSection η) ∈ U →
      (covariantDerivative (F := AdjointModule IG G) Θ).smoothFormalAdjoint
        (CovariantDerivative.leviCivitaConnection I₀ M) (adTensorialOneFormsEquivSection η) = 0 →
      B.ofContMDiffSection s (adTensorialOneFormsEquivSection η') ∈ U →
      (covariantDerivative (F := AdjointModule IG G) Θ).smoothFormalAdjoint
        (CovariantDerivative.leviCivitaConnection I₀ M) (adTensorialOneFormsEquivSection η') = 0 →
      (∃ g : G, (evalGaugeStabilizer (Θ + η.val) y₀).range =
        (evalGaugeStabilizer Θ y₀).range.map (MulAut.conj g).toMonoidHom) →
      Θ + η'.val ∈ MulAction.orbit (gaugeGroup G P I₀ IG) (Θ + η.val) → η' = η := by
  have := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
  obtain ⟨U, hU, h, -⟩ :=
    exists_mem_nhds_forall_gaugeStabilizer_add_eq_and_mem_orbit_iff (P := P) hΘ B hs
  refine ⟨U, hU, fun η η' hη hη₀ hη' hη₀' ⟨g, hg⟩ horb ↦ ?_⟩
  obtain ⟨hstab, h'⟩ := h η hη hη₀
  have heq := gaugeStabilizer_eq_of_le_of_range_evalGaugeStabilizer_eq_map_conj hΘ
    (hstab.trans_le inf_le_left) hg
  obtain ⟨u, hu⟩ := ((h' η' hη' hη₀').1).1 horb
  have hu' : u.val ∈ gaugeStabilizer η.val :=
    (Subgroup.mem_inf.1 ((heq.symm.trans hstab).le u.property)).2
  rw [← stabilizer_eq_gaugeStabilizer, MulAction.mem_stabilizer_iff] at hu'
  exact Subtype.ext (hu.symm.trans hu')

variable {β : EG →L[ℝ] EG →L[ℝ] EG} (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
  (A : SquareChartPartition ι 𝓘(ℝ, CoordinateSpace n) (AdjointModule IG G →L[ℝ] ℝ)
    (fun x ↦ AdjointBundle IG G P x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  (C : SquareChartPartition ν 𝓘(ℝ, CoordinateSpace n)
    ((CoordinateSpace n [⋀^Fin 2]→L[ℝ] AdjointModule IG G) →L[ℝ] ℝ)
    (fun x : M ↦ (TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin 2]→L[ℝ] AdjointBundle IG G P x)
      →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  {t : ℝ} (hs : finrank ℝ (CoordinateSpace n) < 2 * s) (ht : t + 1 ≤ s)

omit [IG.Boundaryless] in
/-- The Coulomb slice at `a₀`: the infinitesimal gauge transformation `ξ(a)` which puts `Θ + a` in
Coulomb gauge relative to `Θ + a₀` is differentiable in `a` at `a₀`. -/
private theorem exists_differentiableAt_sobolevGaugeExp_sub_mem_ker
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)] (a₀ : B.sobolevSpace s) :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
    ∃ ξ : B.sobolevSpace s → A.sobolevSpace (s + 1), ξ a₀ = 0 ∧ DifferentiableAt ℝ ξ a₀ ∧
      ∀ᶠ a in 𝓝 a₀, (covariantDerivative (F := AdjointModule IG G)
        Θ).sobolevFormalAdjointAddCLM A B B (oneFormAction I₀ IG P (AdjointModule IG G))
          (sub_add_cancel s 1).le hs le_rfl (sub_one_lt s).le a₀
          ((covariantDerivative (F := AdjointModule IG G) Θ).sobolevGaugeExp A B
            (oneFormAction I₀ IG P (AdjointModule IG G)) hs (ξ a) a - a₀) = 0 := by
  have := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
  obtain ⟨N, hN⟩ := (isMetricCompatible_covariantDerivative (F := AdjointModule IG G)
    hΘ).exists_isTopCompl_ker_sobolevCovariantDerivativeAddCLM A B
      (oneFormAction I₀ IG P (AdjointModule IG G)) hs a₀
  obtain ⟨ξ, hξ₀, hξ, hslice, -⟩ := exists_contDiffAt_sobolevGaugeExp_sub_mem_ker A B hΘ hs a₀ hN
  exact ⟨fun a ↦ (ξ a).val, (congrArg Subtype.val hξ₀).trans N.coe_zero,
    N.subtypeL.differentiableAt.comp a₀ (hξ.differentiableAt (by simp)), hslice⟩

omit [IsIsometricSMul G (AdjointModule IG G)] [IG.Boundaryless] in
/-- If `ξ` is continuous at `a₀` and `ξ(a₀) = 0`, then `exp(ξ(a)) · (Θ + a)` tends to `Θ + a₀` as
`a` tends to `a₀`. -/
private theorem tendsto_sobolevGaugeExp_sub {a₀ : B.sobolevSpace s}
    {ξ : B.sobolevSpace s → A.sobolevSpace (s + 1)} (hξ : ContinuousAt ξ a₀) (hξ₀ : ξ a₀ = 0) :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
    Tendsto (fun a ↦ (covariantDerivative (F := AdjointModule IG G) Θ).sobolevGaugeExp A B
      (oneFormAction I₀ IG P (AdjointModule IG G)) hs (ξ a) a - a₀) (𝓝 a₀) (𝓝 0) := by
  have := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
  have h := ((CovariantDerivative.contDiff_sobolevGaugeExp (n := 0)
    (covariantDerivative (F := AdjointModule IG G) Θ) A B
    (oneFormAction I₀ IG P (AdjointModule IG G)) hs).continuous.tendsto (ξ a₀, a₀)).comp
      (hξ.tendsto.prodMk_nhds tendsto_id)
  rw [hξ₀, CovariantDerivative.sobolevGaugeExp_zero] at h
  exact tendsto_sub_nhds_zero_iff.2 h

/-- A weakly flat connection `Θ + b` in Coulomb gauge relative to the smooth connection `Θ + η₀` is
smooth. -/
private theorem exists_ofContMDiffSection_add_eq
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
    (η₀ : adTensorialForms G P I₀ IG 1) {b : B.sobolevSpace s}
    (hb : sobolevCurvature hβ hΘ B C hs ht b = 0)
    (hgauge :
      haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
      (covariantDerivative (F := AdjointModule IG G) Θ).sobolevFormalAdjointAddCLM A B B
        (oneFormAction I₀ IG P (AdjointModule IG G)) (sub_add_cancel s 1).le hs le_rfl
        (sub_one_lt s).le (B.ofContMDiffSection s (adTensorialOneFormsEquivSection η₀))
        (b - B.ofContMDiffSection s (adTensorialOneFormsEquivSection η₀)) = 0) :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G)
      (hΘ.add_isAdTensorialForm (mem_adTensorialForms.1 η₀.property)) ⊤
    ∃ ζ : adTensorialForms G P I₀ IG 1,
      B.ofContMDiffSection s (adTensorialOneFormsEquivSection ζ) =
        b - B.ofContMDiffSection s (adTensorialOneFormsEquivSection η₀) ∧
      (covariantDerivative (F := AdjointModule IG G)
        (Θ + (η₀ : SmoothForm _ _ EG 1))).smoothFormalAdjoint
          (CovariantDerivative.leviCivitaConnection I₀ M)
          (adTensorialOneFormsEquivSection ζ) = 0 ∧
      gaugeCurvature β (Θ + η₀.val + ζ.val) = 0 := by
  have hΘ' := hΘ.add_isAdTensorialForm (mem_adTensorialForms.1 η₀.property)
  have := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
  have := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ' ⊤
  rw [← sobolevCurvature_sub_ofContMDiffSection hβ hΘ B C hs ht η₀] at hb
  rw [sobolevFormalAdjointAddCLM_ofContMDiffSection_eq_covariantDerivative A B B hΘ hΘ' hs _
    fun x X ↦ by rw [adTensorialOneFormsEquivSection_apply_apply, add_sub_cancel_left,
      coe_adTensorialFormsEquivAdjointBundleForms]] at hgauge
  have hadj := congrArg (A.inclusion (show t ≤ s - 1 by linarith)) hgauge
  rw [CovariantDerivative.inclusion_sobolevFormalAdjointCLM, map_zero] at hadj
  exact exists_ofContMDiffSection_eq_and_smoothFormalAdjoint_eq_zero hβ hΘ' A B C hs ht (ζ := 0) (by
    rw [hb, LinearEquiv.map_zero, zero_toContMDiffSection, LinearMap.map_zero]) hadj

/-- A weakly flat connection `Θ + b` for which `b` is the class of a smooth one-form `η` is the
smooth flat connection `Θ + η`. -/
private theorem exists_weaklyFlatConnectionsOfSmooth_eq {η : adTensorialForms G P I₀ IG 1}
    {b : weaklyFlatConnections hβ hΘ A B C hs ht}
    (hb : b.val = B.ofContMDiffSection s (adTensorialOneFormsEquivSection η)) :
    ∃ α : flatConnectionForms G P I₀ IG hβ, α.val = Θ + η.val ∧
      weaklyFlatConnectionsOfSmooth hβ hΘ A B C hs ht α = b := by
  have hF : gaugeCurvature β (Θ + η.val) = 0 := by
    refine ((sobolevCurvature_ofContMDiffSection_eq_iff hβ hΘ B C hs ht η 0).1 ?_).trans
      (ZeroMemClass.coe_zero _)
    rw [← hb, LinearEquiv.map_zero, zero_toContMDiffSection, LinearMap.map_zero]
    exact (mem_weaklyFlatConnections_iff hβ hΘ A B C hs ht).1 b.property
  refine ⟨⟨_, (mem_flatConnectionForms_iff hβ).2
    ⟨hΘ.add_isAdTensorialForm (mem_adTensorialForms.1 η.property), hF⟩⟩, rfl, Subtype.ext ?_⟩
  rw [hb, coe_weaklyFlatConnectionsOfSmooth]
  exact congrArg (fun η ↦ B.ofContMDiffSection s (adTensorialOneFormsEquivSection η))
    (Subtype.ext (add_sub_cancel_left _ _))

/-- Equality of stabilizer types of smooth flat connections, in terms of the stabilizers in the
smooth gauge group. -/
private theorem exists_range_evalGaugeStabilizer_eq_map_conj {y₀ : ManifoldTotalSpace G P}
    {α α' : flatConnectionForms G P I₀ IG hβ}
    (h : sobolevFlatModuliStabilizerType hβ hΘ A B C hs ht y₀
        (Quotient.mk'' (weaklyFlatConnectionsOfSmooth hβ hΘ A B C hs ht α)) =
      sobolevFlatModuliStabilizerType hβ hΘ A B C hs ht y₀
        (Quotient.mk'' (weaklyFlatConnectionsOfSmooth hβ hΘ A B C hs ht α'))) :
    ∃ g : G, (evalGaugeStabilizer α.val y₀).range =
      (evalGaugeStabilizer α'.val y₀).range.map (MulAut.conj g).toMonoidHom := by
  rw [sobolevFlatModuliStabilizerType_mk hβ hΘ A B C hs ht y₀
      (weaklyFlatConnectionsOfSmooth hβ hΘ A B C hs ht α'),
    sobolevFlatModuliStabilizerType_mk_eq_mk_iff] at h
  simpa only [map_evalSobolevGauge_sobolevGaugeStabilizer_weaklyFlatConnectionsOfSmooth] using h

/-- A weakly flat connection `Θ + b` in Coulomb gauge relative to the smooth connection `Θ + η₀` is
a smooth flat connection `Θ + η₀ + ζ`. -/
private theorem exists_add_eq_and_weaklyFlatConnectionsOfSmooth_eq
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
    (η₀ : adTensorialForms G P I₀ IG 1) {b : weaklyFlatConnections hβ hΘ A B C hs ht}
    (hgauge :
      haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
      (covariantDerivative (F := AdjointModule IG G) Θ).sobolevFormalAdjointAddCLM A B B
        (oneFormAction I₀ IG P (AdjointModule IG G)) (sub_add_cancel s 1).le hs le_rfl
        (sub_one_lt s).le (B.ofContMDiffSection s (adTensorialOneFormsEquivSection η₀))
        (b.val - B.ofContMDiffSection s (adTensorialOneFormsEquivSection η₀)) = 0) :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G)
      (hΘ.add_isAdTensorialForm (mem_adTensorialForms.1 η₀.property)) ⊤
    ∃ (ζ : adTensorialForms G P I₀ IG 1) (α : flatConnectionForms G P I₀ IG hβ),
      B.ofContMDiffSection s (adTensorialOneFormsEquivSection ζ) =
        b.val - B.ofContMDiffSection s (adTensorialOneFormsEquivSection η₀) ∧
      (covariantDerivative (F := AdjointModule IG G)
        (Θ + (η₀ : SmoothForm _ _ EG 1))).smoothFormalAdjoint
          (CovariantDerivative.leviCivitaConnection I₀ M)
          (adTensorialOneFormsEquivSection ζ) = 0 ∧
      α.val = Θ + η₀.val + ζ.val ∧ weaklyFlatConnectionsOfSmooth hβ hΘ A B C hs ht α = b := by
  obtain ⟨ζ, hζ, hζ', -⟩ := exists_ofContMDiffSection_add_eq hΘ B hβ A C hs ht η₀
    ((mem_weaklyFlatConnections_iff hβ hΘ A B C hs ht).1 b.property) hgauge
  obtain ⟨α, hα, hα'⟩ := exists_weaklyFlatConnectionsOfSmooth_eq hΘ B hβ A C hs ht
    (η := η₀ + ζ) (b := b) (by rw [LinearEquiv.map_add, LinearMap.map_add, hζ, add_sub_cancel])
  exact ⟨ζ, α, hζ, hζ', by rw [hα, Submodule.coe_add, add_assoc], hα'⟩

/-- Let `Θ + η₀` be a smooth flat connection. Small one-forms `ζ` in Coulomb gauge relative to
`Θ + η₀` for which `Θ + η₀ + ζ` is flat and has the stabilizer type of `Θ + η₀` are determined by
the class of `Θ + η₀ + ζ` in the moduli space. -/
private theorem exists_mem_nhds_forall_eq_of_mk_eq [CompactSpace G] [PreconnectedSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
    (y₀ : ManifoldTotalSpace G P) {η₀ : adTensorialForms G P I₀ IG 1}
    {a₀ : weaklyFlatConnections hβ hΘ A B C hs ht}
    (h₀ : a₀.val = B.ofContMDiffSection s (adTensorialOneFormsEquivSection η₀)) :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G)
      (hΘ.add_isAdTensorialForm (mem_adTensorialForms.1 η₀.property)) ⊤
    ∃ U ∈ 𝓝 (0 : B.sobolevSpace s), ∀ (ζ ζ' : adTensorialForms G P I₀ IG 1)
      (α α' : flatConnectionForms G P I₀ IG hβ),
      B.ofContMDiffSection s (adTensorialOneFormsEquivSection ζ) ∈ U →
      (covariantDerivative (F := AdjointModule IG G)
        (Θ + (η₀ : SmoothForm _ _ EG 1))).smoothFormalAdjoint
        (CovariantDerivative.leviCivitaConnection I₀ M) (adTensorialOneFormsEquivSection ζ) = 0 →
      B.ofContMDiffSection s (adTensorialOneFormsEquivSection ζ') ∈ U →
      (covariantDerivative (F := AdjointModule IG G)
        (Θ + (η₀ : SmoothForm _ _ EG 1))).smoothFormalAdjoint
        (CovariantDerivative.leviCivitaConnection I₀ M) (adTensorialOneFormsEquivSection ζ') = 0 →
      α.val = Θ + η₀.val + ζ.val → α'.val = Θ + η₀.val + ζ'.val →
      sobolevFlatModuliStabilizerType hβ hΘ A B C hs ht y₀
          (Quotient.mk'' (weaklyFlatConnectionsOfSmooth hβ hΘ A B C hs ht α)) =
        sobolevFlatModuliStabilizerType hβ hΘ A B C hs ht y₀ (Quotient.mk'' a₀) →
      (Quotient.mk'' (weaklyFlatConnectionsOfSmooth hβ hΘ A B C hs ht α) :
        sobolevFlatModuli hβ hΘ A B C hs ht) =
          Quotient.mk'' (weaklyFlatConnectionsOfSmooth hβ hΘ A B C hs ht α') → ζ' = ζ := by
  obtain ⟨α₀, hα₀, rfl⟩ := exists_weaklyFlatConnectionsOfSmooth_eq hΘ B hβ A C hs ht h₀
  obtain ⟨U, hU, hinj⟩ := exists_mem_nhds_forall_eq_of_mem_orbit (P := P)
    (hΘ.add_isAdTensorialForm (mem_adTensorialForms.1 η₀.property)) B hs y₀
  refine ⟨U, hU, fun ζ ζ' α α' hζU hζ hζU' hζ' hα hα' htype hmk ↦ ?_⟩
  obtain ⟨g, hg⟩ := exists_range_evalGaugeStabilizer_eq_map_conj hΘ B hβ A C hs ht (α := α)
    (α' := α₀) (y₀ := y₀) htype
  obtain ⟨u, hu⟩ := (weaklyFlatConnectionsOfSmooth_mem_orbit_iff hβ hΘ A B C hs ht).1
    (MulAction.orbitRel_apply.1 (Quotient.exact' hmk.symm))
  exact hinj ζ ζ' hζU hζ hζU' hζ' ⟨g, by rw [← hα, ← hα₀, hg]⟩
    ⟨u, by rw [← hα, ← hα', ← hu]; exact (SubMulAction.val_smul ..).symm⟩

/-- **The Coulomb slice at a smooth flat connection meets every class of its stabilizer type at most
once**, near the connection. -/
private theorem exists_mem_nhds_forall_eq_of_mk_eq_mk [CompactSpace G] [PreconnectedSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
    (y₀ : ManifoldTotalSpace G P) {η₀ : adTensorialForms G P I₀ IG 1}
    {a₀ : weaklyFlatConnections hβ hΘ A B C hs ht}
    (h₀ : a₀.val = B.ofContMDiffSection s (adTensorialOneFormsEquivSection η₀)) :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
    ∃ U ∈ 𝓝 (0 : B.sobolevSpace s), ∀ b b' : weaklyFlatConnections hβ hΘ A B C hs ht,
      (covariantDerivative (F := AdjointModule IG G) Θ).sobolevFormalAdjointAddCLM A B B
        (oneFormAction I₀ IG P (AdjointModule IG G)) (sub_add_cancel s 1).le hs le_rfl
        (sub_one_lt s).le a₀.val (b.val - a₀.val) = 0 → b.val - a₀.val ∈ U →
      (covariantDerivative (F := AdjointModule IG G) Θ).sobolevFormalAdjointAddCLM A B B
        (oneFormAction I₀ IG P (AdjointModule IG G)) (sub_add_cancel s 1).le hs le_rfl
        (sub_one_lt s).le a₀.val (b'.val - a₀.val) = 0 → b'.val - a₀.val ∈ U →
      sobolevFlatModuliStabilizerType hβ hΘ A B C hs ht y₀ (Quotient.mk'' b) =
        sobolevFlatModuliStabilizerType hβ hΘ A B C hs ht y₀ (Quotient.mk'' a₀) →
      (Quotient.mk'' b : sobolevFlatModuli hβ hΘ A B C hs ht) = Quotient.mk'' b' → b = b' := by
  obtain ⟨U, hU, hinj⟩ := exists_mem_nhds_forall_eq_of_mk_eq hΘ B hβ A C hs ht y₀ h₀
  refine ⟨U, hU, fun b b' hb hbU hb' hbU' htype hmk ↦ ?_⟩
  rw [h₀] at hb hb' hbU hbU'
  obtain ⟨ζ, α, hζ, hζ₀, hα, rfl⟩ :=
    exists_add_eq_and_weaklyFlatConnectionsOfSmooth_eq hΘ B hβ A C hs ht η₀ hb
  obtain ⟨ζ', α', hζ', hζ₀', hα', rfl⟩ :=
    exists_add_eq_and_weaklyFlatConnectionsOfSmooth_eq hΘ B hβ A C hs ht η₀ hb'
  rw [← hζ] at hbU
  rw [← hζ'] at hbU'
  obtain rfl := hinj ζ ζ' α α' hbU hζ₀ hbU' hζ₀' hα hα' htype hmk
  exact congrArg _ (Subtype.ext (hα.trans hα'.symm))

/-- The gauge transformation `exp(ξ)` does not change the class of a weakly flat connection. -/
private theorem exists_coe_eq_sobolevGaugeExp_and_mk_eq (ξ : A.sobolevSpace (s + 1))
    (a : weaklyFlatConnections hβ hΘ A B C hs ht) :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
    ∃ b : weaklyFlatConnections hβ hΘ A B C hs ht,
      (covariantDerivative (F := AdjointModule IG G) Θ).sobolevGaugeExp A B
        (oneFormAction I₀ IG P (AdjointModule IG G)) hs ξ a.val = b.val ∧
      (Quotient.mk'' b : sobolevFlatModuli hβ hΘ A B C hs ht) = Quotient.mk'' a := by
  have := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
  let g : sobolevGaugeTransformationGroup hΘ A B hs :=
    ⟨_, sobolevGaugeExpHomeomorph_mem_sobolevGaugeTransformationGroup hΘ A B hs ξ⟩
  refine ⟨g • a, ?_, Quotient.sound' (MulAction.orbitRel_apply.2 (MulAction.mem_orbit a g))⟩
  rw [coe_smul_weaklyFlatConnections, CovariantDerivative.sobolevGaugeExpHomeomorph_apply]

/-- Let `e(ξ(a), a)` have the property `S` for `a` near `v a₀`, where `e(ξ, ·)` does not change the
class `c` of a point of `Y`. If points with the property `S` and the type of `a₀` are determined by
their class, then `e(ξ(a), a)` depends only on the class of `a`, for `a` near `v a₀` of the type of
`a₀`. -/
private theorem exists_mem_nhds_forall_eq_of_eventually {E F Y Q T : Type*} [TopologicalSpace E]
    {e : F → E → E} {ξ : E → F} {v : Y → E} {c : Y → Q} {τ : Q → T} {S : E → Prop} {a₀ : Y}
    (hS : ∀ᶠ a in 𝓝 (v a₀), S (e (ξ a) a)) (he : ∀ ξ a, ∃ b, e ξ (v a) = v b ∧ c b = c a)
    (hinj : ∀ b b', S (v b) → S (v b') → τ (c b) = τ (c a₀) → c b = c b' → b = b') :
    ∃ W ∈ 𝓝 (v a₀), ∀ a a', v a ∈ W → v a' ∈ W → τ (c a) = τ (c a₀) → c a = c a' →
      e (ξ (v a)) (v a) = e (ξ (v a')) (v a') := by
  refine ⟨_, hS, fun a a' ha ha' hτ hc ↦ ?_⟩
  obtain ⟨b, hb, hba⟩ := he (ξ (v a)) a
  obtain ⟨b', hb', hba'⟩ := he (ξ (v a')) a'
  rw [Set.mem_ofPred_eq, hb] at ha
  rw [Set.mem_ofPred_eq, hb'] at ha'
  rw [hb, hb', hinj b b' ha ha' (by rw [hba, hτ]) (by rw [hba, hba', hc])]

/-- `exists_differentiableAt_forall_sobolevGaugeExp_eq` for a base with a Riemannian metric. -/
private theorem exists_differentiableAt_forall_sobolevGaugeExp_eq_of_riemannianBundle
    [CompactSpace G] [PreconnectedSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
    (y₀ : ManifoldTotalSpace G P) {η₀ : adTensorialForms G P I₀ IG 1}
    {a₀ : weaklyFlatConnections hβ hΘ A B C hs ht}
    (h₀ : a₀.val = B.ofContMDiffSection s (adTensorialOneFormsEquivSection η₀)) :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
    letI e := (covariantDerivative (F := AdjointModule IG G) Θ).sobolevGaugeExp A B
      (oneFormAction I₀ IG P (AdjointModule IG G)) hs
    ∃ ξ : B.sobolevSpace s → A.sobolevSpace (s + 1),
      ξ a₀.val = 0 ∧ DifferentiableAt ℝ ξ a₀.val ∧ ∃ W ∈ 𝓝 a₀.val,
        ∀ a a' : weaklyFlatConnections hβ hΘ A B C hs ht, a.val ∈ W → a'.val ∈ W →
          sobolevFlatModuliStabilizerType hβ hΘ A B C hs ht y₀ (Quotient.mk'' a) =
            sobolevFlatModuliStabilizerType hβ hΘ A B C hs ht y₀ (Quotient.mk'' a₀) →
          (Quotient.mk'' a : sobolevFlatModuli hβ hΘ A B C hs ht) = Quotient.mk'' a' →
          e (ξ a.val) a.val = e (ξ a'.val) a'.val := by
  have := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
  obtain ⟨U, hU, h⟩ := exists_mem_nhds_forall_eq_of_mk_eq_mk hΘ B hβ A C hs ht y₀ h₀
  obtain ⟨ξ, hξ₀, hξ, hslice⟩ :=
    exists_differentiableAt_sobolevGaugeExp_sub_mem_ker hΘ B A hs a₀.val
  exact ⟨ξ, hξ₀, hξ, exists_mem_nhds_forall_eq_of_eventually
    (v := fun a : weaklyFlatConnections hβ hΘ A B C hs ht ↦ a.val)
    (c := fun a ↦ (Quotient.mk'' a : sobolevFlatModuli hβ hΘ A B C hs ht))
    (S := fun b ↦ (covariantDerivative (F := AdjointModule IG G) Θ).sobolevFormalAdjointAddCLM A B B
      (oneFormAction I₀ IG P (AdjointModule IG G)) (sub_add_cancel s 1).le hs le_rfl
      (sub_one_lt s).le a₀.val (b - a₀.val) = 0 ∧ b - a₀.val ∈ U)
    (hslice.and ((tendsto_sobolevGaugeExp_sub hΘ B A hs hξ.continuousAt hξ₀).eventually_mem hU))
    (exists_coe_eq_sobolevGaugeExp_and_mk_eq hΘ B hβ A C hs ht)
    fun b b' hb hb' ↦ h b b' hb.1 hb.2 hb'.1 hb'.2⟩

/-- **Gauge fixing is constant on the classes of a fixed stabilizer type.** Near a smooth flat
connection `Θ + η₀` there is an infinitesimal gauge transformation `ξ(a)`, differentiable at
`Θ + η₀` and zero there, such that `exp(ξ(a)) · (Θ + a)` depends only on the class of the weakly
flat connection `Θ + a` in the moduli space, as long as this class has the stabilizer type of
`Θ + η₀`. -/
private theorem exists_differentiableAt_forall_sobolevGaugeExp_eq [CompactSpace G]
    [PreconnectedSpace M] (y₀ : ManifoldTotalSpace G P) {η₀ : adTensorialForms G P I₀ IG 1}
    {a₀ : weaklyFlatConnections hβ hΘ A B C hs ht}
    (h₀ : a₀.val = B.ofContMDiffSection s (adTensorialOneFormsEquivSection η₀)) :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
    letI e := (covariantDerivative (F := AdjointModule IG G) Θ).sobolevGaugeExp A B
      (oneFormAction I₀ IG P (AdjointModule IG G)) hs
    ∃ ξ : B.sobolevSpace s → A.sobolevSpace (s + 1),
      ξ a₀.val = 0 ∧ DifferentiableAt ℝ ξ a₀.val ∧ ∃ W ∈ 𝓝 a₀.val,
        ∀ a a' : weaklyFlatConnections hβ hΘ A B C hs ht, a.val ∈ W → a'.val ∈ W →
          sobolevFlatModuliStabilizerType hβ hΘ A B C hs ht y₀ (Quotient.mk'' a) =
            sobolevFlatModuliStabilizerType hβ hΘ A B C hs ht y₀ (Quotient.mk'' a₀) →
          (Quotient.mk'' a : sobolevFlatModuli hβ hΘ A B C hs ht) = Quotient.mk'' a' →
          e (ξ a.val) a.val = e (ξ a'.val) a'.val := by
  refine of_forall_riemannianBundle (I := I₀) (M := M) fun {_ _} ↦ ?_
  exact exists_differentiableAt_forall_sobolevGaugeExp_eq_of_riemannianBundle
    hΘ B hβ A C hs ht y₀ h₀

end GaugeFixing

/-! ### Tangent vectors of families of weakly flat connections -/

section Tangent

/-- Let `e(ξ, a)` be maps of a normed space with `e(0, a) = a` to first order at `a₀`, and let
`ξ(a)` be differentiable at `a₀` with `ξ(a₀) = 0`. If two families `f`, `f'` through `a₀` satisfy
`e(ξ(f x), f x) = e(ξ(f' x), f' x)`, then their derivatives differ by values of the derivative
`D` of `e` in `ξ`. -/
private theorem exists_apply_eq_sub_of_eventuallyEq {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {EX : Type*} [NormedAddCommGroup EX]
    [NormedSpace ℝ EX] {HX : Type*} [TopologicalSpace HX] {IX : ModelWithCorners ℝ EX HX}
    {X : Type*} [TopologicalSpace X] [ChartedSpace HX X] {x₀ : X} {e : F → E → E} {D : F →L[ℝ] E}
    {a₀ : E} (he : HasFDerivAt (fun p : F × E ↦ e p.1 p.2) (D.coprod (.id ℝ E)) (0, a₀))
    {ξ : E → F} (hξ : DifferentiableAt ℝ ξ a₀) (hξ₀ : ξ a₀ = 0) {f f' : X → E}
    (hf₀ : f x₀ = a₀) (hf₀' : f' x₀ = a₀) {L L' : TangentSpace IX x₀ →L[ℝ] E}
    (hf : HasMFDerivAt IX 𝓘(ℝ, E) f x₀ L) (hf' : HasMFDerivAt IX 𝓘(ℝ, E) f' x₀ L')
    (h : ∀ᶠ x in 𝓝 x₀, e (ξ (f x)) (f x) = e (ξ (f' x)) (f' x)) (v : TangentSpace IX x₀) :
    ∃ ρ, D ρ = L v - L' v := by
  subst hf₀
  have hΦ : HasFDerivAt (fun b ↦ e (ξ b) b) (D ∘L fderiv ℝ ξ (f x₀) + .id ℝ E) (f x₀) := by
    rw [← hξ₀] at he
    exact (he.comp (f x₀) (f := fun b ↦ (ξ b, b))
      (hξ.hasFDerivAt.prodMk (hasFDerivAt_id _))).congr_fderiv
        (ContinuousLinearMap.ext fun _ ↦ ContinuousLinearMap.coprod_apply ..)
  have hΦ' : HasFDerivAt (fun b ↦ e (ξ b) b) (D ∘L fderiv ℝ ξ (f x₀) + .id ℝ E) (f' x₀) := by
    rwa [hf₀']
  have heq := hasMFDerivAt_unique (hΦ.hasMFDerivAt.comp x₀ hf)
    ((hΦ'.hasMFDerivAt.comp x₀ hf').congr_of_eventuallyEq_abuse h)
  have hv : D (fderiv ℝ ξ (f x₀) (L v)) + L v = D (fderiv ℝ ξ (f x₀) (L' v)) + L' v :=
    DFunLike.congr_fun heq v
  refine ⟨fderiv ℝ ξ (f x₀) (L' v) - fderiv ℝ ξ (f x₀) (L v), ?_⟩
  rw [map_sub, sub_eq_sub_iff_add_eq_add, ← hv, add_comm]

variable
  {Θ : SmoothForm (𝓘(ℝ, CoordinateSpace n).prod IG) (ManifoldTotalSpace G P) EG 1}
  (hΘ : IsConnectionForm Θ)
  {β : EG →L[ℝ] EG →L[ℝ] EG} (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
  (A : SquareChartPartition ι 𝓘(ℝ, CoordinateSpace n) (AdjointModule IG G →L[ℝ] ℝ)
    (fun x ↦ AdjointBundle IG G P x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  (B : SquareChartPartition κ 𝓘(ℝ, CoordinateSpace n)
    ((CoordinateSpace n →L[ℝ] AdjointModule IG G) →L[ℝ] ℝ)
    (fun x : M ↦ (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] AdjointBundle IG G P x) →L[ℝ]
      DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  (C : SquareChartPartition ν 𝓘(ℝ, CoordinateSpace n)
    ((CoordinateSpace n [⋀^Fin 2]→L[ℝ] AdjointModule IG G) →L[ℝ] ℝ)
    (fun x : M ↦ (TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin 2]→L[ℝ] AdjointBundle IG G P x)
      →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  {s t : ℝ} (hs : finrank ℝ (CoordinateSpace n) < 2 * s) (ht : t + 1 ≤ s)
  {EX : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX] {HX : Type*} [TopologicalSpace HX]
  {IX : ModelWithCorners ℝ EX HX} {X : Type*} [TopologicalSpace X] [ChartedSpace HX X] {x₀ : X}
  {a a' : X → weaklyFlatConnections hβ hΘ A B C hs ht}
  {L L' : TangentSpace IX x₀ →L[ℝ] B.sobolevSpace s}

/-- The tangent vectors at a smooth flat connection `A₀ = Θ + η₀` of a family of weakly flat
connections are closed: they satisfy the linearized equation `d_{A₀} b = 0`. -/
theorem sobolevExteriorCovDerivCLM_apply_eq_zero_of_hasMFDerivAt
    {η₀ : adTensorialForms G P I₀ IG 1}
    (hL : HasMFDerivAt IX 𝓘(ℝ, B.sobolevSpace s) (fun x ↦ (a x).val) x₀ L)
    (h₀ : (a x₀).val = B.ofContMDiffSection s (adTensorialOneFormsEquivSection η₀))
    (v : TangentSpace IX x₀) :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G)
      (hΘ.add_isAdTensorialForm (mem_adTensorialForms.1 η₀.property)) ⊤
    (covariantDerivative (F := AdjointModule IG G)
      (Θ + (η₀ : SmoothForm _ _ EG 1))).sobolevExteriorCovDerivCLM B C ht (L v) = 0 := by
  have hcurv := hasFDerivAt_sobolevCurvature_ofContMDiffSection hβ hΘ B C hs ht η₀
  rw [← h₀] at hcurv
  have h := hasMFDerivAt_unique (hcurv.hasMFDerivAt.comp x₀ hL)
    ((hasMFDerivAt_const (I := IX) (I' := 𝓘(ℝ, C.sobolevSpace t)) (0 : C.sobolevSpace t)
      x₀).congr_of_eventuallyEq_abuse (.of_forall fun x ↦
      (mem_weaklyFlatConnections_iff hβ hΘ A B C hs ht).1 (a x).property))
  exact DFunLike.congr_fun h v

omit [IG.Boundaryless] [IsIsometricSMul G (AdjointModule IG G)] in
/-- The covariant derivative of `Θ + η₀` is that of `Θ` with the Sobolev coefficient `η₀`. -/
private theorem sobolevCovariantDerivativeAddCLM_eq_sobolevCovariantDerivativeCLM
    (η₀ : adTensorialForms G P I₀ IG 1) :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G)
      (hΘ.add_isAdTensorialForm (mem_adTensorialForms.1 η₀.property)) ⊤
    (covariantDerivative (F := AdjointModule IG G) Θ).sobolevCovariantDerivativeAddCLM A B B
        (oneFormAction I₀ IG P (AdjointModule IG G)) (le_refl (s + 1)) hs (lt_add_one s).le le_rfl
        (B.ofContMDiffSection s (adTensorialOneFormsEquivSection η₀)) =
      (covariantDerivative (F := AdjointModule IG G)
        (Θ + (η₀ : SmoothForm _ _ EG 1))).sobolevCovariantDerivativeCLM A B (le_refl (s + 1)) := by
  have hΘ' := hΘ.add_isAdTensorialForm (mem_adTensorialForms.1 η₀.property)
  have := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
  have := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ' ⊤
  refine ContinuousLinearMap.ext (congrFun ((A.denseRange_ofContMDiffSection (s + 1)).equalizer
    (ContinuousLinearMap.continuous _) (ContinuousLinearMap.continuous _) (funext fun σ ↦ ?_)))
  rw [Function.comp_apply, Function.comp_apply,
    sobolevCovariantDerivativeAddCLM_ofContMDiffSection_eq_covariantDerivative A B B hΘ hΘ' _
      fun x X ↦ by rw [adTensorialOneFormsEquivSection_apply_apply, add_sub_cancel_left,
        coe_adTensorialFormsEquivAdjointBundleForms],
    CovariantDerivative.sobolevCovariantDerivativeCLM_ofContMDiffSection]

omit [IG.Boundaryless] [IsIsometricSMul G (AdjointModule IG G)] in
/-- The derivative of `(ξ, a) ↦ exp(ξ) · (Θ + a)` at `(0, η₀)` is `(ρ, b) ↦ d_{Θ + η₀} ρ + b`. -/
private theorem hasFDerivAt_sobolevGaugeExp_ofContMDiffSection (η₀ : adTensorialForms G P I₀ IG 1) :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G)
      (hΘ.add_isAdTensorialForm (mem_adTensorialForms.1 η₀.property)) ⊤
    HasFDerivAt (fun p : A.sobolevSpace (s + 1) × B.sobolevSpace s ↦
        (covariantDerivative (F := AdjointModule IG G) Θ).sobolevGaugeExp A B
          (oneFormAction I₀ IG P (AdjointModule IG G)) hs p.1 p.2)
      (((covariantDerivative (F := AdjointModule IG G)
        (Θ + (η₀ : SmoothForm _ _ EG 1))).sobolevCovariantDerivativeCLM A B
          (le_refl (s + 1))).coprod (.id ℝ (B.sobolevSpace s)))
      (0, B.ofContMDiffSection s (adTensorialOneFormsEquivSection η₀)) := by
  have := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
  rw [← sobolevCovariantDerivativeAddCLM_eq_sobolevCovariantDerivativeCLM hΘ A B hs]
  exact (covariantDerivative (F := AdjointModule IG G) Θ).hasFDerivAt_sobolevGaugeExp_zero
    A B (oneFormAction I₀ IG P (AdjointModule IG G)) hs _

/-- **Tangent vectors of two families of weakly flat connections with the same classes.** Let `a`
and `a'` be two families which pass through the smooth flat connection `A₀ = Θ + η₀` at `x₀` and
give the same family of points of the moduli space, of constant stabilizer type. Then their
derivatives at `x₀` differ by exact one-forms `d_{A₀} ρ`. -/
theorem exists_sobolevCovariantDerivativeCLM_eq_sub_of_hasMFDerivAt [CompactSpace G]
    [PreconnectedSpace M] (y₀ : ManifoldTotalSpace G P) {η₀ : adTensorialForms G P I₀ IG 1}
    (hL : HasMFDerivAt IX 𝓘(ℝ, B.sobolevSpace s) (fun x ↦ (a x).val) x₀ L)
    (hL' : HasMFDerivAt IX 𝓘(ℝ, B.sobolevSpace s) (fun x ↦ (a' x).val) x₀ L')
    (h₀ : (a x₀).val = B.ofContMDiffSection s (adTensorialOneFormsEquivSection η₀))
    (h₀' : (a' x₀).val = B.ofContMDiffSection s (adTensorialOneFormsEquivSection η₀))
    (hmk : ∀ᶠ x in 𝓝 x₀,
      (Quotient.mk'' (a x) : sobolevFlatModuli hβ hΘ A B C hs ht) = Quotient.mk'' (a' x))
    (htype : ∀ᶠ x in 𝓝 x₀,
      sobolevFlatModuliStabilizerType hβ hΘ A B C hs ht y₀ (Quotient.mk'' (a x)) =
        sobolevFlatModuliStabilizerType hβ hΘ A B C hs ht y₀ (Quotient.mk'' (a x₀)))
    (v : TangentSpace IX x₀) :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G)
      (hΘ.add_isAdTensorialForm (mem_adTensorialForms.1 η₀.property)) ⊤
    ∃ ρ : A.sobolevSpace (s + 1), (covariantDerivative (F := AdjointModule IG G)
      (Θ + (η₀ : SmoothForm _ _ EG 1))).sobolevCovariantDerivativeCLM A B (le_refl (s + 1)) ρ =
        L v - L' v := by
  have := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
  obtain ⟨ξ, hξ₀, hξ, W, hW, h⟩ :=
    exists_differentiableAt_forall_sobolevGaugeExp_eq hΘ B hβ A C hs ht y₀ h₀
  rw [h₀] at hξ₀ hξ hW
  refine exists_apply_eq_sub_of_eventuallyEq (f := fun x ↦ (a x).val) (f' := fun x ↦ (a' x).val)
    (hasFDerivAt_sobolevGaugeExp_ofContMDiffSection hΘ A B hs η₀) hξ hξ₀ h₀ h₀' hL hL' ?_ v
  filter_upwards [hL.continuousAt.eventually_mem (by rwa [h₀]),
    hL'.continuousAt.eventually_mem (by rwa [h₀']), hmk, htype] with x h₁ h₂ h₃ h₄
  exact h _ _ h₁ h₂ h₄ h₃

end Tangent

end TauCeti.AssociatedBundle
