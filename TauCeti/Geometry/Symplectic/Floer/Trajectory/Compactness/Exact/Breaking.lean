/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Path
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.Exact
public import TauCeti.Geometry.Symplectic.Hamiltonian.PeriodicOrbit
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.Metrizable.ContinuousMap
import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.Topology.UniformSpace.CompactConvergence
import Mathlib.Topology.UniformSpace.OfCompactT2
import TauCeti.Dynamics.Flow.BrokenOrbit
import TauCeti.Dynamics.Flow.Lyapunov
import TauCeti.Dynamics.Flow.Translation
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Path.Convergence
import TauCeti.Geometry.Manifold.MFDeriv.Curve.Convergence
import TauCeti.Geometry.Symplectic.Floer.CylinderAction.Exact
import TauCeti.Geometry.Symplectic.Floer.Manifold.Translation
import TauCeti.Geometry.Symplectic.Floer.Rotation
import TauCeti.Geometry.Symplectic.Floer.Stationary
import TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.CompactSet
import TauCeti.MeasureTheory.Integral.IntervalIntegral.JointConvergence
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Breaking of Floer cylinders in a compact subset of an exact symplectic manifold

Let `ω = dα` be a nondegenerate exact two-form on a manifold `M`, which need not be compact, and let
`Q ⊆ M` be compact, such as a sublevel set of the radial coordinate on the completion of a Liouville
domain. Let `H` be a smooth time-dependent Hamiltonian and `J_t` a smooth family of almost complex
structures tamed by `ω`. Consider Floer cylinders with values in `Q`: smooth maps
`u : ℝ × ℝ → M` of period one in `t`, solving `∂ₛu + J_t(u) (∂ₜu - X_{H_t}(u)) = 0`.

A sequence of them has a subsequence converging in `C¹` on compact subsets of the cylinder
(`TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.Exact`), but energy may escape along the
ends `s → ±∞`. This file proves that then the sequence **breaks**: if the one-periodic orbits of `H`
in `Q` are isolated, as nondegenerate orbits are, a sequence of Floer cylinders in `Q` from an orbit
`x₀` to an orbit `x₁ ≠ x₀` has a subsequence whose translates converge to a chain of Floer cylinders
running from `x₀ = y 0` to `y 1`, from `y 1` to `y 2`, …, and from `y ℓ` to `y (ℓ + 1) = x₁`
(`exists_subseq_forall_tendstoLocallyUniformly_comp_add_of_mextDeriv_eq`, in the namespace
`TauCeti.SmoothTwoForm.IsNondegenerate`).

The action `A_H(x) = -∫_x α - ∫₀¹ H(t, x(t)) dt` is defined for every loop, so the loops need not be
contractible, and no bound on the energies is assumed. For closed weakly exact manifolds and
contractible loops the corresponding theorem is
`exists_subseq_forall_tendstoLocallyUniformly_comp_add_mem_periodicSolutions_of_isWeaklyExact`, in
the same namespace.

## Proof

The space of Floer cylinders with values in `Q`, with the compact-open topology, is a compact
metrizable space. Indeed, it is sequentially compact by compactness without bubbling, the limits
being smooth by elliptic regularity. The translations `u ↦ u(· + c, ·)` form a flow on it. The
action of the loop `u(0, ·)` is a Lyapunov function of this flow:

* it is continuous, since a convergent sequence of Floer cylinders converges in `C¹`, by compactness
  again;
* it does not increase along the flow, by the energy identity, and it is constant along the orbit of
  `u` only if `u` has zero energy, that is, if `u` does not depend on `s`.

So the rest points are the stationary cylinders over the one-periodic orbits in `Q`, which are
finite in number since they are isolated, and the theorem is the convergence of connecting orbits of
a flow to a broken orbit
(`Flow.exists_subseq_forall_tendsto_mem_unstableSet_inter_stableSet`).

## References

* A. Floer, *Symplectic fixed points and holomorphic spheres*, Comm. Math. Phys. **120** (1989),
  575–611, on the compactness of spaces of connecting trajectories up to breaking.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on compactness up to breaking.
* P. Seidel, *A biased view of symplectic cohomology*, Current Developments in Mathematics 2006,
  Section 3 (Floer cylinders in the completion of a Liouville domain).
-/

public section

open Filter Function MeasureTheory Set Topology TopologicalSpace
open scoped Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

/-- On maps with values in a compact set `Q`, the compact-open topology can be tested after a
continuous map `e` that is injective on `Q`. -/
private theorem isInducing_comp_of_injOn {Y M F : Type*} [TopologicalSpace Y] [TopologicalSpace M]
    [TopologicalSpace F] [T2Space F] {Q : Set M} (hQ : IsCompact Q) {e : C(M, F)}
    (he_inj : InjOn e Q) {S : Set C(Y, M)} (hS : ∀ u ∈ S, ∀ y, u y ∈ Q) :
    IsInducing fun u : S ↦ e.comp u.val := by
  have := isCompact_iff_compactSpace.1 hQ
  let i : C(Q, M) := ⟨Subtype.val, continuous_subtypeVal⟩
  let c (u : S) : C(Y, Q) := ⟨fun y ↦ ⟨u.val y, hS u u.property y⟩, by fun_prop⟩
  -- Both the inclusion of `Q` and the restriction of `e` to `Q` are embeddings.
  have hc : IsInducing c := by
    have h := ContinuousMap.isInducing_postcomp (X := Y) i IsInducing.subtypeVal
    refine .of_comp (h.continuous_iff.2 continuous_subtypeVal) h.continuous ?_
    exact IsInducing.subtypeVal
  have he : IsInducing (e.comp i) :=
    ((e.comp i).continuous.isClosedEmbedding (injOn_iff_injective.1 he_inj)).isInducing
  exact (ContinuousMap.isInducing_postcomp (X := Y) (e.comp i) he).comp hc

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {ω : SmoothTwoForm I M} {α : SmoothForm I M ℝ 1}
  {H : ℝ → M → ℝ} {J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {Q : Set M}
  {e : M → F}

/-- The smooth Floer cylinders of period one in `t` with values in `Q`. -/
private structure IsCylinder (ω : SmoothTwoForm I M) (H : ℝ → M → ℝ)
    (J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)) (Q : Set M) (u : ℝ × ℝ → M) :
    Prop where
  contMDiff : ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) u
  apply_add_one : ∀ s t, u (s, t + 1) = u (s, t)
  mem : ∀ z, u z ∈ Q
  isComplexLinearMap : ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (u z))
    (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z).toLinearMap

/-- The space of smooth Floer cylinders of period one in `t` with values in `Q`, with the
compact-open topology. -/
private def cylinders (ω : SmoothTwoForm I M) (H : ℝ → M → ℝ)
    (J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)) (Q : Set M) :
    Set C(ℝ × ℝ, M) :=
  {u | IsCylinder ω H J Q u}

/-- The action `-∫_γ α - ∫₀¹ H(t, γ(t)) dt` of the loop `γ = u(0, ·)`. -/
private noncomputable def action (α : SmoothForm I M ℝ 1) (H : ℝ → M → ℝ) (u : C(ℝ × ℝ, M)) : ℝ :=
  -pathIntegral α.val (fun t ↦ u (0, t)) 0 1 - ∫ t in 0..1, H t (u (0, t))

/-- The translates of a Floer cylinder along `s` are Floer cylinders. -/
private theorem isInvariant_cylinders :
    IsInvariant (translationFlow ((1, 0) : ℝ × ℝ)) (cylinders ω H J Q) := by
  rintro c u ⟨hu, hper, huQ, hfl⟩
  have hcoe : ⇑(translationFlow ((1, 0) : ℝ × ℝ) c u) = fun z ↦ u (z + (c, 0)) := by
    ext z
    simp
  rw [cylinders, mem_ofPred_eq, hcoe]
  refine ⟨hu.comp (contDiff_id.add contDiff_const).contMDiff, fun s t ↦ by simpa using hper _ t,
    fun z ↦ huQ _, fun z ↦ ω.isComplexLinearMap_perturbedMFDeriv_comp_add_right rfl (by simp) ?_⟩
  have h := hfl (z + (c, 0))
  rwa [Prod.snd_add, add_zero] at h

omit [NormedSpace ℝ F] in
/-- The topology of the space of Floer cylinders is that of locally uniform convergence after
`e`. -/
private theorem isInducing_comp_cylinders (hQ : IsCompact Q) (he : Continuous e)
    (he_inj : InjOn e Q) :
    IsInducing fun u : cylinders ω H J Q ↦ (⟨e, he⟩ : C(M, F)).comp u.val :=
  isInducing_comp_of_injOn hQ (e := ⟨e, he⟩) he_inj fun _ hu ↦ hu.mem

/-- The translation flow along `s` on the space of Floer cylinders. -/
private noncomputable def cylinderFlow (ω : SmoothTwoForm I M) (H : ℝ → M → ℝ)
    (J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)) (Q : Set M) :
    Flow ℝ (cylinders ω H J Q) :=
  (translationFlow ((1, 0) : ℝ × ℝ)).restrict isInvariant_cylinders

private theorem cylinderFlow_apply (c : ℝ) (u : cylinders ω H J Q) (z : ℝ × ℝ) :
    (cylinderFlow ω H J Q c u).val z = u.val (z + (c, 0)) := by
  simp [cylinderFlow]

/-- The action of a translate is the action of the loop of the cylinder at the shifted height. -/
private theorem action_cylinderFlow (c : ℝ) (u : cylinders ω H J Q) :
    action α H (cylinderFlow ω H J Q c u).val =
      -pathIntegral α.val (fun t ↦ u.val (c, t)) 0 1 - ∫ t in 0..1, H t (u.val (c, t)) := by
  simp [action, cylinderFlow_apply]

/-- The rest points of the translation flow are the cylinders that do not depend on `s`. -/
private theorem forall_cylinderFlow_eq_iff {u : cylinders ω H J Q} :
    (∀ c, cylinderFlow ω H J Q c u = u) ↔ ∀ s t, u.val (s, t) = u.val (0, t) := by
  simp only [Subtype.ext_iff, ContinuousMap.ext_iff, cylinderFlow_apply, Prod.forall]
  exact ⟨fun h s t ↦ by simpa using h s 0 t, fun h c s t ↦ by simp [h (s + c) t, h s t]⟩

/-- The loops of a Floer cylinder converge along `l` when its translates do. -/
private theorem tendsto_of_tendsto_cylinderFlow {l : Filter ℝ} {u v : cylinders ω H J Q}
    (h : Tendsto (fun c ↦ cylinderFlow ω H J Q c u) l (𝓝 v)) (t : ℝ) :
    Tendsto u.val (l ×ˢ 𝓝 t) (𝓝 (v.val (0, t))) := by
  have h₁ : Tendsto (fun z : ℝ × ℝ ↦ ((cylinderFlow ω H J Q z.1 u).val, ((0 : ℝ), z.2)))
      (l ×ˢ 𝓝 t) (𝓝 (v.val, (0, t))) :=
    (((continuous_subtypeVal.tendsto v).comp h).comp tendsto_fst).prodMk_nhds
      (tendsto_const_nhds.prodMk_nhds tendsto_snd)
  exact ((continuous_eval.tendsto (v.val, ((0 : ℝ), t))).comp h₁).congr fun z ↦ by
    simp [cylinderFlow_apply]

variable [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M]

/-- **Compactness of the space of Floer cylinders, in `C¹`.** -/
private theorem exists_subseq_tendsto_cylinders (hω : ω.IsNondegenerate)
    (hα : mextDeriv α.val = ω.val) (hQ : IsCompact Q)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry H))
    (hJ : ∀ β, ContDiffOn ℝ (⊤ : ℕ∞) (Floer.almostComplexInChartAt I β J)
      (univ ×ˢ (extChartAt I β).target))
    (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x))
    (hJ₀ : ∀ t, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J t x v = J₀ x v)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : InjOn e Q) (u : ℕ → cylinders ω H J Q) :
    ∃ (φ : ℕ → ℕ) (v : cylinders ω H J Q), StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 v) ∧
      ∀ x ∈ Q, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I x ∘ (u (φ n)).val))
        (fderiv ℝ (extChartAt I x ∘ v.val)) atTop (v.val ⁻¹' (extChartAt I x).source) := by
  have hcyl (β : M) := hω
    |>.contDiffOn_almostComplexInChartAt_and_hamiltonianVectorFieldInChartAt_cylindrical (n := ⊤)
      hH hJ β
  obtain ⟨φ, v, hφ, hv, hvQ, hvper, hconv, -, hd, hvfl, -⟩ :=
    hω.exists_tendstoLocallyUniformly_comp_subseq_of_mextDeriv_eq hα hQ (Ks := fun _ _ ↦ 0)
      (Kt := fun w ↦ H w.2) (J := fun w ↦ J w.2) contMDiff_const
      ((Floer.contMDiff_uncurry_comp_snd hH).of_le (by simp))
      (fun β ↦ (hcyl β).1.of_le (by simp)) (fun z ↦ hJt z.2) (fun z ↦ hJ₀ z.2) he he_inj
      (fun n ↦ (u n).property.contMDiff) (fun n ↦ (u n).property.apply_add_one)
      (fun n ↦ (u n).property.mem) fun n ↦ (u n).property.isComplexLinearMap
  -- The limit is smooth by elliptic regularity.
  have hvs := hω.contMDiff_of_isComplexLinearMap_perturbedMFDeriv_cylindrical (n := ⊤) hH hJ hv hvfl
  refine ⟨φ, ⟨⟨v, hv.continuous⟩, hvs, hvper, hvQ, hvfl⟩, hφ, ?_, hd⟩
  rw [(isInducing_comp_cylinders hQ he.continuous he_inj).tendsto_nhds_iff]
  exact ContinuousMap.tendsto_of_tendstoLocallyUniformly hconv

/-- **The space of Floer cylinders with values in `Q` is compact.** -/
private theorem compactSpace_cylinders (hω : ω.IsNondegenerate)
    (hα : mextDeriv α.val = ω.val) (hQ : IsCompact Q)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry H))
    (hJ : ∀ β, ContDiffOn ℝ (⊤ : ℕ∞) (Floer.almostComplexInChartAt I β J)
      (univ ×ˢ (extChartAt I β).target))
    (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x))
    (hJ₀ : ∀ t, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J t x v = J₀ x v)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : InjOn e Q) : CompactSpace (cylinders ω H J Q) := by
  have := (isInducing_comp_cylinders (ω := ω) (H := H) (J := J) hQ he.continuous he_inj
    ).pseudoMetrizableSpace
  refine compactSpace_iff_seqCompactSpace.2 ⟨fun u _ ↦ ?_⟩
  obtain ⟨φ, v, hφ, h, -⟩ :=
    hω.exists_subseq_tendsto_cylinders hα hQ hH hJ hJt hJ₀ he he_inj u
  exact ⟨v, mem_univ v, φ, hφ, h⟩

/-- **Converging Floer cylinders converge in `C¹`.** -/
private theorem tendstoLocallyUniformlyOn_fderiv_of_tendsto (hω : ω.IsNondegenerate)
    (hα : mextDeriv α.val = ω.val) (hQ : IsCompact Q)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry H))
    (hJ : ∀ β, ContDiffOn ℝ (⊤ : ℕ∞) (Floer.almostComplexInChartAt I β J)
      (univ ×ˢ (extChartAt I β).target))
    (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x))
    (hJ₀ : ∀ t, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J t x v = J₀ x v)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : InjOn e Q) {u : ℕ → cylinders ω H J Q}
    {v : cylinders ω H J Q} (h : Tendsto u atTop (𝓝 v)) {x : M} (hx : x ∈ Q) :
    TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I x ∘ (u n).val))
      (fderiv ℝ (extChartAt I x ∘ v.val)) atTop (v.val ⁻¹' (extChartAt I x).source) := by
  refine tendstoLocallyUniformlyOn_of_forall_exists_subseq
    ((isOpen_extChartAt_source x).preimage v.val.continuous).isLocallyClosed fun ψ hψ ↦ ?_
  obtain ⟨φ, v', hφ, hv', hd⟩ :=
    hω.exists_subseq_tendsto_cylinders hα hQ hH hJ hJt hJ₀ he he_inj (u ∘ ψ)
  obtain rfl := tendsto_nhds_unique hv' ((h.comp hψ.tendsto_atTop).comp hφ.tendsto_atTop)
  exact ⟨φ, hφ, hd x hx⟩

/-- **The action is continuous on the space of Floer cylinders**, since convergence there is
convergence in `C¹` on compact sets. -/
private theorem continuous_action (hω : ω.IsNondegenerate)
    (hα : mextDeriv α.val = ω.val) (hQ : IsCompact Q)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry H))
    (hJ : ∀ β, ContDiffOn ℝ (⊤ : ℕ∞) (Floer.almostComplexInChartAt I β J)
      (univ ×ˢ (extChartAt I β).target))
    (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x))
    (hJ₀ : ∀ t, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J t x v = J₀ x v)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : InjOn e Q) :
    Continuous fun u : cylinders ω H J Q ↦ action α H u.val := by
  have := (isInducing_comp_cylinders (ω := ω) (H := H) (J := J) hQ he.continuous he_inj
    ).firstCountableTopology
  have := I.locallyCompactSpace
  have := ChartedSpace.locallyCompactSpace G M
  refine continuous_iff_seqContinuous.2 fun u v huv ↦ ?_
  -- The one-point compactification of `M` has a uniform structure, inducing the topology of `M`.
  let : UniformSpace (OnePoint M) := uniformSpaceOfCompactR1
  let c : C(M, OnePoint M) := ⟨(↑), OnePoint.continuous_coe⟩
  have huv' : Tendsto (fun n ↦ c.comp (u n).val) atTop (𝓝 (c.comp v.val)) :=
    (((ContinuousMap.continuous_postcomp c).comp continuous_subtypeVal).tendsto v).comp huv
  have hconv := tendstoLocallyUniformlyOn_univ.2 <|
    ContinuousMap.tendsto_iff_tendstoLocallyUniformly.1 huv'
  have hC1 (w : cylinders ω H J Q) : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 w.val :=
    w.property.contMDiff.of_le (by simp)
  have hvel (t : ℝ) := tendsto_tangentBundle_curveVelocity_of_tendstoLocallyUniformlyOn
    (I := I) (e := c) (u := fun n ↦ (u n).val) (g := v.val)
    OnePoint.isOpenEmbedding_coe.isInducing isOpen_univ
    (.of_forall fun n ↦ ((hC1 (u n)).mdifferentiable one_ne_zero).mdifferentiableOn)
    (hC1 v).contMDiffOn hconv (s₀ := 0) (t₀ := t) (mem_univ _)
    (by
      simpa only [univ_inter] using hω.tendstoLocallyUniformlyOn_fderiv_of_tendsto hα hQ hH hJ
        hJt hJ₀ he he_inj huv (v.property.mem (0, t)))
  have hloop (w : cylinders ω H J Q) : ContMDiff 𝓘(ℝ, ℝ) I 1 fun t ↦ w.val (0, t) :=
    (hC1 w).comp (contDiff_const.prodMk contDiff_id).contMDiff
  refine ((α.isSmoothForm.of_le (by simp)).tendsto_pathIntegral (.of_forall fun n ↦ hloop (u n))
    fun t _ ↦ (hvel t).mono_left (prod_mono_right _ nhdsWithin_le_nhds)).neg.sub ?_
  exact tendsto_intervalIntegral_comp_of_tendsto_prod (γ := fun n t ↦ (u n).val (0, t))
    hH.continuous (.of_forall fun n ↦ (hloop (u n)).continuous.continuousOn) fun t _ ↦
      ((FiberBundle.continuous_proj E (TangentSpace I)).tendsto _).comp
        ((hvel t).mono_left (prod_mono_right _ nhdsWithin_le_nhds))

omit [I.Boundaryless] [T2Space M] in
/-- **The action does not increase along a Floer cylinder.** -/
private theorem antitone_action_cylinderFlow (hω : ω.IsNondegenerate)
    (hα : mextDeriv α.val = ω.val)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry H))
    (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x)) (u : cylinders ω H J Q) :
    Antitone fun c ↦ action α H (cylinderFlow ω H J Q c u).val := by
  intro a b hab
  have h := hω.integral_floerEnergyDensity_eq_sub_of_mextDeriv_eq hα (hH.of_le (by simp))
    (u.property.contMDiff.of_le (by simp)) (fun z ↦ u.property.apply_add_one z.1 z.2) hab
  have h₀ := setIntegral_nonneg (μ := volume)
    ((measurableSet_Icc (a := a) (b := b)).prod (measurableSet_Icc (a := (0 : ℝ)) (b := 1)))
    fun z _ ↦ floerEnergyDensity_nonneg hω (hJt z.2 (u.val z)) (u.property.isComplexLinearMap z)
  simp only [action_cylinderFlow]
  linarith

omit [I.Boundaryless] [T2Space M] in
/-- **The energy of a Floer cylinder** is the difference of the limits of its action. -/
private theorem lintegral_floerEnergyDensity_cylinder (hω : ω.IsNondegenerate)
    (hα : mextDeriv α.val = ω.val)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry H))
    (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x)) (u : cylinders ω H J Q) {A₀ A₁ : ℝ}
    (h₀ : Tendsto (fun c ↦ action α H (cylinderFlow ω H J Q c u).val) atBot (𝓝 A₀))
    (h₁ : Tendsto (fun c ↦ action α H (cylinderFlow ω H J Q c u).val) atTop (𝓝 A₁)) :
    ∫⁻ z in (univ : Set ℝ) ×ˢ Icc 0 1,
        ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u.val z) =
      ENNReal.ofReal (A₀ - A₁) :=
  hω.lintegral_floerEnergyDensity_eq_of_tendsto_of_mextDeriv_eq hα (hH.of_le (by simp))
    (u.property.contMDiff.of_le (by simp)) (fun z ↦ u.property.apply_add_one z.1 z.2)
    (fun z ↦ J z.2 (u.val z))
    (fun z _ ↦ hJt z.2 (u.val z))
    (fun z _ ↦
      isComplexLinearMap_perturbedMFDeriv_zero_left_iff.1 (u.property.isComplexLinearMap z))
    (by simpa only [action_cylinderFlow] using h₀) (by simpa only [action_cylinderFlow] using h₁)

omit [I.Boundaryless] [T2Space M] in
/-- **A Floer cylinder of constant action is stationary**, since its energy vanishes. -/
private theorem cylinderFlow_eq_of_forall_action_eq (hω : ω.IsNondegenerate)
    (hα : mextDeriv α.val = ω.val)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry H))
    (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x)) (u : cylinders ω H J Q)
    (hu : ∀ c, action α H (cylinderFlow ω H J Q c u).val = action α H u.val) (c : ℝ) :
    cylinderFlow ω H J Q c u = u := by
  have hE := hω.lintegral_floerEnergyDensity_cylinder hα hH hJt u (A₀ := action α H u.val)
    (A₁ := action α H u.val) (by simp only [hu, tendsto_const_nhds])
    (by simp only [hu, tendsto_const_nhds])
  rw [sub_self, ENNReal.ofReal_zero] at hE
  have hst := (hω.lintegral_floerEnergyDensity_eq_zero_iff (J := fun z ↦ J z.2 (u.val z))
    (hH.of_le (by simp)) (u.property.contMDiff.of_le (by simp)) (fun z _ ↦ hJt z.2 (u.val z))
    (fun z _ ↦
      isComplexLinearMap_perturbedMFDeriv_zero_left_iff.1 (u.property.isComplexLinearMap z))).1 hE
  refine forall_cylinderFlow_eq_iff.2 (fun s t ↦ ?_) c
  -- By periodicity `t` may be taken in `[0, 1]`.
  obtain ⟨t', ht', htt'⟩ := (show Periodic (fun t ↦ (u.val (s, t), u.val (0, t))) 1 from fun t ↦
    Prod.ext (u.property.apply_add_one s t) (u.property.apply_add_one 0 t)).exists_mem_Ico₀
      one_pos t
  rw [Prod.mk.injEq] at htt'
  rw [htt'.1, htt'.2, hst s t' (Ico_subset_Icc_self ht')]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
/-- The loop of a rest point of the translation flow is a one-periodic orbit in `Q`. -/
private theorem mem_periodicSolutions_of_cylinderFlow_eq {u : cylinders ω H J Q}
    (hu : ∀ c, cylinderFlow ω H J Q c u = u) :
    (fun t ↦ u.val (0, t)) ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 :=
  mem_periodicSolutions_of_forall_apply_eq (u.property.contMDiff.mdifferentiable (by simp))
    u.property.apply_add_one u.property.isComplexLinearMap (forall_cylinderFlow_eq_iff.1 hu)

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- **The rest points are finite in number** when the one-periodic orbits in `Q` are isolated. -/
private theorem finite_setOf_cylinderFlow_eq [CompactSpace (cylinders ω H J Q)]
    (hiso : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1, (∀ t, x t ∈ Q) →
      ∀ᶠ p in 𝓝 (x 0), ∀ x' ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
        (∀ t, x' t ∈ Q) → x' 0 = p → x' = x) :
    {u : cylinders ω H J Q | ∀ c, cylinderFlow ω H J Q c u = u}.Finite := by
  have hclosed : IsClosed {u : cylinders ω H J Q | ∀ c, cylinderFlow ω H J Q c u = u} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun c ↦
      isClosed_eq ((cylinderFlow ω H J Q).continuous_toFun c) continuous_id
  -- Near a rest point `u`, every rest point has the same orbit, hence is `u`.
  have hloc (u : cylinders ω H J Q) (hu : ∀ c, cylinderFlow ω H J Q c u = u) :
      {v | (∀ c, cylinderFlow ω H J Q c v = v) → v = u} ∈ 𝓝 u := by
    have hev := (((continuous_eval_const ((0 : ℝ), (0 : ℝ))).comp
      continuous_subtypeVal).tendsto u).eventually
        (hiso _ (mem_periodicSolutions_of_cylinderFlow_eq hu) fun t ↦ u.property.mem _)
    filter_upwards [hev] with v hv hvfix
    have h := hv _ (mem_periodicSolutions_of_cylinderFlow_eq hvfix) (fun t ↦ v.property.mem _) rfl
    refine Subtype.ext (ContinuousMap.ext fun ⟨s, t⟩ ↦ ?_)
    rw [forall_cylinderFlow_eq_iff.1 hvfix, forall_cylinderFlow_eq_iff.1 hu]
    exact congrFun h t
  obtain ⟨T, hcov⟩ := hclosed.isCompact.elim_nhds_subcover' _ fun u hu ↦ hloc u hu
  refine (T.finite_toSet.image Subtype.val).subset fun v hv ↦ ?_
  obtain ⟨u, huT, hvu⟩ := mem_iUnion₂.1 (hcov hv)
  exact ⟨u, huT, (hvu hv).symm⟩

omit [I.Boundaryless] in
/-- **A Floer cylinder runs between two rest points**, if there are finitely many of them: the
stationary cylinders over the limits of its loops. -/
private theorem exists_mem_unstableSet_inter_stableSet [CompactSpace (cylinders ω H J Q)]
    (hω : ω.IsNondegenerate) (hα : mextDeriv α.val = ω.val)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry H))
    (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x))
    (hcont : Continuous fun u : cylinders ω H J Q ↦ action α H u.val)
    (hfin : {u : cylinders ω H J Q | ∀ c, cylinderFlow ω H J Q c u = u}.Finite)
    (u : cylinders ω H J Q) {x₀ x₁ : ℝ → M} (hx₀ : ∀ t, Tendsto u.val (atBot ×ˢ 𝓝 t) (𝓝 (x₀ t)))
    (hx₁ : ∀ t, Tendsto u.val (atTop ×ˢ 𝓝 t) (𝓝 (x₁ t))) :
    ∃ p q : cylinders ω H J Q, (∀ z, p.val z = x₀ z.2) ∧ (∀ z, q.val z = x₁ z.2) ∧
      u ∈ (cylinderFlow ω H J Q).unstableSet p ∩ (cylinderFlow ω H J Q).stableSet q := by
  have hC := (hfin.inter_of_left univ).countable.isTotallyDisconnected
  have hanti := hω.antitone_action_cylinderFlow hα hH hJt u
  have hrest := hω.cylinderFlow_eq_of_forall_action_eq (J := J) (Q := Q) hα hH hJt
  obtain ⟨p, ⟨hp, -⟩, hup⟩ := Flow.exists_tendsto_atBot_of_antitone
    (g := fun u : cylinders ω H J Q ↦ action α H u.val) isCompact_univ (by simp) hanti hC
    (fun _ _ _ _ ↦ hcont.continuousAt) fun z _ ↦ hrest z
  obtain ⟨q, ⟨hq, -⟩, huq⟩ := Flow.exists_tendsto_atTop_of_antitone
    (g := fun u : cylinders ω H J Q ↦ action α H u.val) isCompact_univ (by simp) hanti hC
    (fun _ _ _ _ ↦ hcont.continuousAt) fun z _ ↦ hrest z
  refine ⟨p, q, fun z ↦ ?_, fun z ↦ ?_, Flow.mem_unstableSet.2 hup, Flow.mem_stableSet.2 huq⟩
  · exact (forall_cylinderFlow_eq_iff.1 hp z.1 z.2).trans
      (tendsto_nhds_unique (tendsto_of_tendsto_cylinderFlow hup z.2) (hx₀ z.2))
  · exact (forall_cylinderFlow_eq_iff.1 hq z.1 z.2).trans
      (tendsto_nhds_unique (tendsto_of_tendsto_cylinderFlow huq z.2) (hx₁ z.2))

/-- **Floer cylinders in a compact subset of an exact manifold converge to broken trajectories.**
Let `ω = dα` be a nondegenerate exact two-form on `M` and let `Q ⊆ M` be compact. Let `H` be a
smooth time-dependent Hamiltonian whose one-periodic orbits in `Q` are isolated at `t = 0` among
the one-periodic orbits in `Q`, as they are when they are nondegenerate
(`forall_mem_periodicSolutions_hamiltonianVectorField_eventually_eq`). Let `J_t` be a smooth family
of almost complex structures tamed by `ω`. Let `e : M → F` be a `C¹` map into a normed space,
injective on `Q`.

Let `u_k : ℝ × ℝ → M` be smooth solutions of the Floer equation
`∂ₛu + J_t(u) (∂ₜu - X_{H_t}(u)) = 0`, of period one in `t`, with values in `Q`, whose loops
converge to `x₀` as `s → -∞` and to `x₁ ≠ x₀` as `s → ∞`. Then there are a subsequence `φ`, a number
`ℓ`, shifts `τ 0, …, τ ℓ`, maps `g 0, …, g ℓ` and one-periodic orbits
`x₀ = y 0, y 1, …, y (ℓ + 1) = x₁` of `H` in `Q`, such that:

* the translates `(s, t) ↦ u_{φ n} (s + τ j n, t)` converge to `g j`, locally uniformly after `e`,
  pointwise in `M` and in `C¹` in the charts at points of `Q`, and `τ (j + 1) n - τ j n → ∞`;
* each `g j` is a smooth Floer cylinder of period one in `t` with values in `Q`, whose loops
  converge to `y j` as `s → -∞` and to `y (j + 1)` as `s → ∞`;
* the action `A_H(x) = -∫_x α - ∫₀¹ H(t, x(t)) dt` satisfies `A_H(y (j + 1)) < A_H(y j)`, and the
  energy of `g j` is `A_H(y j) - A_H(y (j + 1))`. So no `g j` is stationary, and no energy is lost:
  the energies of the `g j` add up to `A_H(x₀) - A_H(x₁)`, the energy of each `u_k`. -/
theorem exists_subseq_forall_tendstoLocallyUniformly_comp_add_of_mextDeriv_eq
    (hω : ω.IsNondegenerate) (hα : mextDeriv α.val = ω.val) (hQ : IsCompact Q)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry H))
    (hiso : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1, (∀ t, x t ∈ Q) →
      ∀ᶠ p in 𝓝 (x 0), ∀ x' ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
        (∀ t, x' t ∈ Q) → x' 0 = p → x' = x)
    (hJ : ∀ β, ContDiffOn ℝ (⊤ : ℕ∞) (Floer.almostComplexInChartAt I β J)
      (univ ×ˢ (extChartAt I β).target))
    (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x))
    (hJ₀ : ∀ t, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J t x v = J₀ x v)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : InjOn e Q) {u : ℕ → ℝ × ℝ → M}
    (hu : ∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k))
    (hper : ∀ k s t, u k (s, t + 1) = u k (s, t)) (huQ : ∀ k z, u k z ∈ Q)
    (hfl : ∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (u k z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k) z).toLinearMap)
    {x₀ x₁ : ℝ → M} (hne : x₀ ≠ x₁)
    (hx₀ : ∀ k t, Tendsto (u k) (atBot ×ˢ 𝓝 t) (𝓝 (x₀ t)))
    (hx₁ : ∀ k t, Tendsto (u k) (atTop ×ˢ 𝓝 t) (𝓝 (x₁ t))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ ℓ : ℕ, ∃ τ : Fin (ℓ + 1) → ℕ → ℝ,
      ∃ g : Fin (ℓ + 1) → ℝ × ℝ → M, ∃ y : Fin (ℓ + 2) → ℝ → M,
      y 0 = x₀ ∧ y (Fin.last (ℓ + 1)) = x₁ ∧
      (∀ i, y i ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 ∧ ∀ t, y i t ∈ Q) ∧
      (∀ j, TendstoLocallyUniformly (fun n ↦ e ∘ fun z ↦ u (φ n) (z + (τ j n, 0))) (e ∘ g j)
          atTop ∧
        (∀ z, Tendsto (fun n ↦ u (φ n) (z + (τ j n, 0))) atTop (𝓝 (g j z))) ∧
        ∀ x ∈ Q, TendstoLocallyUniformlyOn
          (fun n ↦ fderiv ℝ (extChartAt I x ∘ fun z ↦ u (φ n) (z + (τ j n, 0))))
          (fderiv ℝ (extChartAt I x ∘ g j)) atTop (g j ⁻¹' (extChartAt I x).source)) ∧
      (∀ j : Fin ℓ, Tendsto (fun n ↦ τ j.succ n - τ j.castSucc n) atTop atTop) ∧
      (∀ j, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (g j) ∧ (∀ s t, g j (s, t + 1) = g j (s, t)) ∧
        (∀ z, g j z ∈ Q) ∧
        ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (g j z))
          (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) (g j) z).toLinearMap) ∧
      (∀ j t, Tendsto (g j) (atBot ×ˢ 𝓝 t) (𝓝 (y j.castSucc t)) ∧
        Tendsto (g j) (atTop ×ˢ 𝓝 t) (𝓝 (y j.succ t))) ∧
      ∀ j, -pathIntegral α.val (y j.succ) 0 1 - ∫ t in 0..1, H t (y j.succ t) <
          -pathIntegral α.val (y j.castSucc) 0 1 - ∫ t in 0..1, H t (y j.castSucc t) ∧
        ∫⁻ z in (univ : Set ℝ) ×ˢ Icc 0 1,
            ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (g j) z) =
          ENNReal.ofReal
            ((-pathIntegral α.val (y j.castSucc) 0 1 - ∫ t in 0..1, H t (y j.castSucc t)) -
              (-pathIntegral α.val (y j.succ) 0 1 - ∫ t in 0..1, H t (y j.succ t))) := by
  have := hω.compactSpace_cylinders hα hQ hH hJ hJt hJ₀ he he_inj
  have hind := isInducing_comp_cylinders (ω := ω) (H := H) (J := J) hQ he.continuous he_inj
  have := hind.firstCountableTopology
  have hcont := hω.continuous_action hα hQ hH hJ hJt hJ₀ he he_inj
  have hanti := hω.antitone_action_cylinderFlow (J := J) (Q := Q) hα hH hJt
  have hrest := hω.cylinderFlow_eq_of_forall_action_eq (J := J) (Q := Q) hα hH hJt
  have hfin := finite_setOf_cylinderFlow_eq (J := J) hiso
  let v (k : ℕ) : cylinders ω H J Q := ⟨⟨u k, (hu k).continuous⟩, hu k, hper k, huQ k, hfl k⟩
  -- The translates of each cylinder run between the stationary cylinders over `x₀` and `x₁`.
  choose p q hp hq hpq using fun k ↦ hω.exists_mem_unstableSet_inter_stableSet hα hH hJt hcont hfin
    (v k) (hx₀ k) (hx₁ k)
  have hp' (k : ℕ) : p k = p 0 :=
    Subtype.ext (ContinuousMap.ext fun z ↦ (hp k z).trans (hp 0 z).symm)
  have hq' (k : ℕ) : q k = q 0 :=
    Subtype.ext (ContinuousMap.ext fun z ↦ (hq k z).trans (hq 0 z).symm)
  obtain ⟨φ, hφ, ℓ, τ, g, y, hy0, hyl, hy, hconv, hdiv, hg, hlt⟩ :=
    Flow.exists_subseq_forall_tendsto_mem_unstableSet_inter_stableSet hcont hanti hrest hfin
      (x := v) (fun h ↦ hne (funext fun t ↦ by rw [← hp 0 (0, t), h, hq 0 (0, t)]))
      fun k ↦ hp' k ▸ hq' k ▸ hpq k
  have hcoe (c : ℝ) (k : ℕ) :
      ⇑(cylinderFlow ω H J Q c (v k)).val = fun z ↦ u k (z + (c, 0)) :=
    funext fun z ↦ cylinderFlow_apply c (v k) z
  refine ⟨φ, hφ, ℓ, τ, fun j ↦ (g j).val, fun i t ↦ (y i).val (0, t),
    funext fun t ↦ by simp only [hy0, hp], funext fun t ↦ by simp only [hyl, hq],
    fun i ↦ ⟨mem_periodicSolutions_of_cylinderFlow_eq (hy i), fun t ↦ (y i).property.mem _⟩,
    fun j ↦ ⟨?_, fun z ↦ ?_, fun x hx ↦ ?_⟩, hdiv, fun j ↦
      ⟨(g j).property.contMDiff, (g j).property.apply_add_one, (g j).property.mem,
        (g j).property.isComplexLinearMap⟩, fun j t ↦
      ⟨tendsto_of_tendsto_cylinderFlow (Flow.mem_unstableSet.1 (hg j).1) t,
        tendsto_of_tendsto_cylinderFlow (Flow.mem_stableSet.1 (hg j).2) t⟩,
    fun j ↦ ⟨(hlt j).1.trans (hlt j).2, ?_⟩⟩
  · have h := ContinuousMap.tendsto_iff_tendstoLocallyUniformly.1
      (hind.tendsto_nhds_iff.1 (hconv j))
    simpa only [comp_def, ContinuousMap.coe_comp, ContinuousMap.coe_mk, hcoe] using h
  · have h := (((continuous_eval_const z).comp continuous_subtypeVal).tendsto (g j)).comp (hconv j)
    simpa only [comp_def, hcoe] using h
  · simpa only [hcoe] using
      hω.tendstoLocallyUniformlyOn_fderiv_of_tendsto hα hQ hH hJ hJt hJ₀ he he_inj (hconv j) hx
  · exact hω.lintegral_floerEnergyDensity_cylinder hα hH hJt (g j)
      ((hcont.tendsto _).comp (Flow.mem_unstableSet.1 (hg j).1))
      ((hcont.tendsto _).comp (Flow.mem_stableSet.1 (hg j).2))

end TauCeti.SmoothTwoForm.IsNondegenerate
