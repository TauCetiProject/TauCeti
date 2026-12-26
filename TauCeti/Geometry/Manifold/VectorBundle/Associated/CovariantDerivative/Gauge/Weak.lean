/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Smooth
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.Gauge.Endomorphism
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Hom
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CovariantDerivative.BesselPotential
import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Faithful
import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Gauge
import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.OfSection.ChartComponent

/-!
# Weak gauge transformations between smooth connections

Let `P → M` be a smooth principal `G`-bundle, and let `G` act smoothly and linearly on a
finite-dimensional real space `F`. For connection forms `A` and `A'` on `P`, a gauge transformation
`u` with `Φ_u^* A' = A` satisfies the first-order equation

`∇^{A'} (ρ(u) σ) = ρ(u) (∇^A σ)`

for sections `σ` of `V = P ×_G F`: the endomorphism `ρ(u) [p, v] = [p, u(p) v]` is parallel for the
connection on `Hom(V, V)` built from `∇^A` on the source and `∇^{A'}` on the target. For a faithful
action the two conditions are equivalent
(`TauCeti.AssociatedBundle.hom_gaugeEndomorphism_eq_zero_iff`).

The second condition is linear in `ρ(u)` and makes sense for distributions. This defines *weak
gauge transformations* (`TauCeti.AssociatedBundle.IsWeakGaugeTransformation`): equivariant maps
`u : P → G`, with `ρ(u)` locally integrable, for which `ρ(u)` is parallel in the sense of
distributions. They include the gauge transformations of Sobolev class `H^s` solving the equation in
Sobolev spaces, for every order `s` at which `ρ(u)` is locally integrable: on an element of `H^s`
the two equations agree (`CovariantDerivative.sobolevCovariantDerivativeCLM_eq_zero_iff`).

**Regularity.** If `G` is compact and acts faithfully on `F`, a weak gauge transformation between
smooth connections is almost everywhere equal to a smooth gauge transformation `v`, and
`Φ_v^* A' = A` (`TauCeti.AssociatedBundle.IsWeakGaugeTransformation.exists_gaugeGroup`). For the
connection `∇` on `Hom(V, V)` the operator `∇* ∇` is elliptic, so `ρ(u)` is almost everywhere a
smooth section `σ` with `∇ σ = 0`
(`CovariantDerivative.exists_ofSection_eq_of_differentialOperatorCLM_eq_zero`). Almost every value
of `σ` lies in the image of `G`, which is closed since `G` is compact, so every value does and
`σ = ρ(v)`. As `G` is smoothly embedded in `End(F)`, `v` is smooth. Consequently the weak and the
smooth gauge equivalence relations agree on smooth connections
(`TauCeti.AssociatedBundle.exists_isWeakGaugeTransformation_iff`): passing to weak gauge
transformations identifies no further smooth connections. The base is not assumed compact, so the
result also applies over open subsets of a compact manifold.

Every compact Lie group has a faithful representation on some `F`; for a closed subgroup of `U(m)`
one can take `F = ℂᵐ`, and `ρ(u)` is then `u` itself as a matrix-valued map.

## Main definitions

* `TauCeti.AssociatedBundle.IsWeakGaugeTransformation`: weak gauge transformations between two
  smooth connections.

## Main results

* `TauCeti.AssociatedBundle.hom_gaugeEndomorphism_eq_zero_iff`: the gauge equation is the equation
  of a parallel endomorphism.
* `TauCeti.AssociatedBundle.isWeakGaugeTransformation_coe_iff`: a smooth `u` is a weak gauge
  transformation exactly when `Φ_u^* A' = A`.
* `TauCeti.AssociatedBundle.IsWeakGaugeTransformation.exists_gaugeGroup`: weak gauge transformations
  between smooth connections are smooth.
* `TauCeti.AssociatedBundle.exists_isWeakGaugeTransformation_iff`: weak and smooth gauge equivalence
  agree.

## References

* S. K. Donaldson and P. B. Kronheimer, *The Geometry of Four-Manifolds*, Oxford University Press,
  1990, §4.2 (Sobolev gauge groups and their action on connections).
* K. K. Uhlenbeck, *Connections with `L^p` bounds on curvature*, Comm. Math. Phys. 83 (1982), 31–42.
-/

public section

noncomputable section

open Bundle Filter Manifold MulOpposite TauCeti.PrincipalBundle
open scoped ContDiff Manifold Topology

namespace TauCeti.AssociatedBundle

section Parallel

variable {B G F : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [DistribMulAction G F] [SMulCommClass G ℝ F] [ContinuousSMul G F]
  [ContMDiffSMul IG 𝓘(ℝ, F) ∞ G F]
  [ContMDiffVectorBundle 1 F (AssociatedBundle G P F) IB]
  {A A' : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}

/-- **The gauge equation is the equation of a parallel endomorphism.** Let `G` act faithfully on
`F`, let `A` and `A'` be connection forms and `u` a gauge transformation. Then `Φ_u^* A' = A` if and
only if `ρ(u)` is parallel as a homomorphism from `P ×_G F` with the covariant derivative `∇^A` to
`P ×_G F` with `∇^{A'}`. -/
theorem hom_gaugeEndomorphism_eq_zero_iff [FaithfulSMul G F] (hA : IsConnectionForm A)
    (hA' : IsConnectionForm A') (u : gaugeGroup G P IB IG) :
    ((covariantDerivative (F := F) A).hom (covariantDerivative (F := F) A')
        (gaugeEndomorphism ℝ F (u : ManifoldTotalSpace G P → G)) = 0) ↔
      SmoothForm.mpullback (gaugeMap (u : ManifoldTotalSpace G P → G))
        (contMDiff_gaugeMap (contMDiff_of_mem_gaugeGroup u.property)) A' = A := by
  have hu (x : B) := (contMDiff_gaugeEndomorphism (F := F) u.property x).mdifferentiableAt
    (by simp)
  constructor
  · intro h
    -- `∇^{A'} ρ(u) τ = ρ(u) ∇^A τ = ∇^{u · A} ρ(u) τ` for every `τ`, so `A' = u · A`.
    have key : A' = SmoothForm.mpullback (gaugeMap ↑u⁻¹)
        (contMDiff_gaugeMap (contMDiff_of_mem_gaugeGroup u⁻¹.property)) A := by
      refine eq_of_covariantDerivative_eq (F := F) hA' (hA.mpullback_gaugeMap u⁻¹.property)
        fun σ x hσ ↦ ?_
      have hτ := hσ.associatedBundleGaugeAction u⁻¹
      have hστ : (fun y ↦ gaugeAction ℝ F y u (gaugeAction ℝ F y u⁻¹ (σ y))) = σ := by
        funext y
        rw [map_inv]
        exact (gaugeAction ℝ F y u).apply_symm_apply (σ y)
      ext v
      have h₁ := CovariantDerivative.covariantDerivative_clm_apply_of_hom_eq_zero
        (covariantDerivative (F := F) A) (covariantDerivative (F := F) A') (hu x) hτ
        (congrFun h x) v
      have h₂ := covariantDerivative_mpullback_gaugeMap_inv_gaugeAction hA u hτ v
      simp only [gaugeEndomorphism_coe, ContinuousLinearEquiv.coe_coe, hστ] at h₁ h₂
      rw [h₁, h₂]
    have hinv := mpullback_gaugeMap_inv_mpullback_gaugeMap u⁻¹ A
    simp only [inv_inv] at hinv
    rw [key, hinv]
  · rintro rfl
    funext x
    refine (CovariantDerivative.hom_eq_of_apply _ _ (hu x) 0 fun σ hσ v ↦ ?_).symm
    have h := covariantDerivative_mpullback_gaugeMap_inv_gaugeAction hA u hσ v
    rw [mpullback_gaugeMap_inv_mpullback_gaugeMap] at h
    simp only [gaugeEndomorphism_coe, ContinuousLinearEquiv.coe_coe]
    rw [h, sub_self]
    rfl

end Parallel

section Weak

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [SigmaCompactSpace M]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  {P : M → Type*} [TopologicalSpace (TotalSpace G P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle G P] [∀ x, MulAction Gᵐᵒᵖ (P x)] [PrincipalBundle G P]
  [ContMDiffFiberBundle ∞ G P 𝓘(ℝ, CoordinateSpace n) IG]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [DistribMulAction G F] [SMulCommClass G ℝ F] [ContinuousSMul G F]
  [ContMDiffSMul IG 𝓘(ℝ, F) ∞ G F]
  [ContMDiffVectorBundle ∞ F (AssociatedBundle G P F) 𝓘(ℝ, CoordinateSpace n)]
  {A A' : SmoothForm (𝓘(ℝ, CoordinateSpace n).prod IG) (ManifoldTotalSpace G P) EG 1}

variable (F) in
/-- **Weak gauge transformations.** Let `A` and `A'` be smooth connection forms on `P`, and let `G`
act linearly on `F`. A map `u : P → G` is a *weak gauge transformation* from `A` to `A'`, read
through `F`, if it is equivariant, `u(p · g) = g⁻¹ u(p) g`, its endomorphism `ρ(u)` of `P ×_G F`
(`TauCeti.AssociatedBundle.gaugeEndomorphism`) is locally integrable, and `ρ(u)` is parallel in the
sense of distributions as a homomorphism from `(P ×_G F, ∇^A)` to `(P ×_G F, ∇^{A'})`. No continuity
or differentiability of `u` is required. For a smooth gauge transformation and a faithful action
this is the equation `Φ_u^* A' = A`
(`TauCeti.AssociatedBundle.isWeakGaugeTransformation_coe_iff`). -/
structure IsWeakGaugeTransformation (hA : IsConnectionForm A) (hA' : IsConnectionForm A')
    (u : ManifoldTotalSpace G P → G) : Prop where
  /-- A weak gauge transformation is equivariant for the conjugation action. -/
  apply_op_smul (g : G) (x : ManifoldTotalSpace G P) : u (op g • x) = g⁻¹ * u x * g
  /-- The endomorphism of a weak gauge transformation is locally integrable. -/
  locallyIntegrableSection :
    LocallyIntegrableSection 𝓘(ℝ, CoordinateSpace n) (F →L[ℝ] F) (gaugeEndomorphism ℝ F u)
  /-- The endomorphism of a weak gauge transformation is parallel in the sense of distributions. -/
  differentialOperatorCLM_eq_zero :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := F) hA ⊤
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := F) hA' ⊤
    BundleDistribution.differentialOperatorCLM
      ((covariantDerivative (F := F) A).hom
        (covariantDerivative (F := F) A')).smoothCovariantDerivative_mem_differentialOperators_one
      (BundleDistribution.ofSection 𝓘(ℝ, CoordinateSpace n) (F →L[ℝ] F)
        (gaugeEndomorphism ℝ F u)) = 0

variable [FiniteDimensional ℝ EG] [FaithfulSMul G F]

/-- **Smooth weak gauge transformations.** For a faithful action, a smooth gauge transformation `u`
is a weak gauge transformation from `A` to `A'` exactly when `Φ_u^* A' = A`. -/
theorem isWeakGaugeTransformation_coe_iff (hA : IsConnectionForm A) (hA' : IsConnectionForm A')
    (u : gaugeGroup G P 𝓘(ℝ, CoordinateSpace n) IG) :
    IsWeakGaugeTransformation F hA hA' u ↔
      SmoothForm.mpullback (gaugeMap (u : ManifoldTotalSpace G P → G))
        (contMDiff_gaugeMap (contMDiff_of_mem_gaugeGroup u.property)) A' = A := by
  have := contMDiffCovariantDerivative_covariantDerivative (F := F) hA ⊤
  have := contMDiffCovariantDerivative_covariantDerivative (F := F) hA' ⊤
  have hu := contMDiff_gaugeEndomorphism (F := F) u.property
  rw [← hom_gaugeEndomorphism_eq_zero_iff (F := F) hA hA' u]
  let σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F →L[ℝ] F,
    fun x : M ↦ AssociatedBundle G P F x →L[ℝ] AssociatedBundle G P F x⟯ :=
    ⟨gaugeEndomorphism ℝ F (u : ManifoldTotalSpace G P → G), hu⟩
  have hσ := ((covariantDerivative (F := F) A).hom
    (covariantDerivative (F := F) A')).differentialOperatorCLM_ofSection_eq_zero_iff σ
  rw [← ContMDiffSection.coe_injective.eq_iff, CovariantDerivative.coe_smoothCovariantDerivative]
    at hσ
  exact ⟨fun h ↦ hσ.1 h.differentialOperatorCLM_eq_zero, fun h ↦
    ⟨apply_op_smul_of_mem_gaugeGroup u.property, hu.continuous.locallyIntegrableSection _,
      hσ.2 h⟩⟩

/-- **Weak gauge transformations between smooth connections are smooth.** Let `G` be a compact Lie
group acting faithfully on `F`, and `u` a weak gauge transformation between the smooth connections
`A` and `A'`. There is a smooth gauge transformation `v` with `u = v` on the fibres over almost
every point of the base, and `Φ_v^* A' = A`. The base need not be compact. -/
theorem IsWeakGaugeTransformation.exists_gaugeGroup [CompactSpace G] [IG.Boundaryless]
    {hA : IsConnectionForm A} {hA' : IsConnectionForm A'} {u : ManifoldTotalSpace G P → G}
    (hu : IsWeakGaugeTransformation F hA hA' u) :
    ∃ v : gaugeGroup G P 𝓘(ℝ, CoordinateSpace n) IG,
      (∀ᶠ b in Manifold.ae 𝓘(ℝ, CoordinateSpace n) M, ∀ p : P b,
        u (ManifoldTotalSpace.homeomorph G P ⟨b, p⟩) =
          (v : ManifoldTotalSpace G P → G) (ManifoldTotalSpace.homeomorph G P ⟨b, p⟩)) ∧
      SmoothForm.mpullback (gaugeMap (v : ManifoldTotalSpace G P → G))
        (contMDiff_gaugeMap (contMDiff_of_mem_gaugeGroup v.property)) A' = A := by
  have := contMDiffCovariantDerivative_covariantDerivative (F := F) hA ⊤
  have := contMDiffCovariantDerivative_covariantDerivative (F := F) hA' ⊤
  -- By elliptic regularity `ρ(u)` is almost everywhere a smooth parallel section `σ`.
  obtain ⟨σ, hσ, hσ0⟩ := ((covariantDerivative (F := F) A).hom
    (covariantDerivative (F := F) A')).exists_ofSection_eq_of_differentialOperatorCLM_eq_zero
      hu.differentialOperatorCLM_eq_zero
  have hae := (BundleDistribution.ofSection_eq_ofSection_iff_ae_eq hu.locallyIntegrableSection
    (σ.contMDiff.continuous.locallyIntegrableSection _)).1 hσ.symm
  -- The values of `σ` lie in the closed image of `G`, so `σ` comes from a gauge function `v`.
  obtain ⟨v, hv, hvσ⟩ := exists_gaugeEndomorphism_eq_of_dense hu.apply_op_smul
    σ.contMDiff.continuous (Manifold.dense_of_mem_ae hae)
  have hvmem : v ∈ gaugeGroup G P 𝓘(ℝ, CoordinateSpace n) IG :=
    (mem_gaugeGroup_iff_contMDiff_gaugeEndomorphism (F := F) hv).2 (by
      simpa only [hvσ] using σ.contMDiff)
  refine ⟨⟨v, hvmem⟩, hae.mono fun b hb p ↦ apply_eq_of_gaugeEndomorphism_eq (𝕜 := ℝ) (F := F)
    hu.apply_op_smul hv (hb.trans (hvσ b).symm) p, ?_⟩
  refine (hom_gaugeEndomorphism_eq_zero_iff (F := F) hA hA' ⟨v, hvmem⟩).1 ?_
  rw [show gaugeEndomorphism ℝ F v = σ from funext hvσ,
    ← CovariantDerivative.coe_smoothCovariantDerivative, hσ0]
  rfl

/-- **Weak and smooth gauge equivalence agree.** For a compact Lie group `G` acting faithfully on
`F`, two smooth connections on `P` are related by a weak gauge transformation if and only if they
are related by a smooth one. -/
theorem exists_isWeakGaugeTransformation_iff [CompactSpace G] [IG.Boundaryless]
    (hA : IsConnectionForm A) (hA' : IsConnectionForm A') :
    (∃ u, IsWeakGaugeTransformation F hA hA' u) ↔
      ∃ v : gaugeGroup G P 𝓘(ℝ, CoordinateSpace n) IG,
        SmoothForm.mpullback (gaugeMap (v : ManifoldTotalSpace G P → G))
          (contMDiff_gaugeMap (contMDiff_of_mem_gaugeGroup v.property)) A' = A :=
  ⟨fun ⟨_, hu⟩ ↦ let ⟨v, _, hv⟩ := hu.exists_gaugeGroup; ⟨v, hv⟩,
    fun ⟨v, hv⟩ ↦ ⟨v, (isWeakGaugeTransformation_coe_iff hA hA' v).2 hv⟩⟩

end Weak

end TauCeti.AssociatedBundle
