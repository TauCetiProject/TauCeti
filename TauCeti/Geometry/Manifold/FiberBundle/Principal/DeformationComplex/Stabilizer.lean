/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Basic
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.DeformationComplex
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge.Stabilizer

/-!
# The stabilizer of a connection acts on its first cohomology

Let `A` be a connection form on a principal bundle `P → B`, and let `Z_A` be its stabilizer in the
gauge group. Pulling back along the automorphisms `Φ_u` with `u ∈ Z_A` commutes with the covariant
derivatives of `A`, so `Z_A` acts linearly on the first cohomology `H¹_A(B; ad P)` of the
deformation complex of `A`, by `u · [b] = [Φ_{u⁻¹}^* b]`. When `H¹_A` is the tangent space at `A` of
a moduli space of connections, this is the isotropy representation, and its fixed vectors are the
directions tangent to the stratum of connections with stabilizer conjugate to `Z_A`.

## Main definitions

* `TauCeti.PrincipalBundle.adCohomologyOne.stabilizerRep`: the representation of `Z_A` on
  `H¹_A(B; ad P)`.

## Main results

* `TauCeti.PrincipalBundle.gaugePullback_adCovariantDeriv_of_mem_gaugeStabilizer`,
  `TauCeti.PrincipalBundle.gaugePullback_adCovariantExtDeriv_of_mem_gaugeStabilizer`: the pullback
  by an element of `Z_A` commutes with `d_A`.
* `TauCeti.PrincipalBundle.adCohomologyOne.mk_mem_invariants_stabilizerRep_iff`: a class `[b]` is
  fixed by `Z_A` exactly when `[Φ_u^* b] = [b]` for all `u ∈ Z_A`.

## References

* J. Huebschmann, *The singularities of Yang–Mills connections for bundles on a surface. I. The
  local model*, Math. Z. 220 (1995), 595–609, arXiv:dg-ga/9411006, §2.
-/

public section

noncomputable section

open Bundle Function Manifold
open scoped ContDiff Manifold

namespace TauCeti.PrincipalBundle

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {B G : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG] [PrincipalBundle G P]
  [FiniteDimensional ℝ EG] [IG.Boundaryless]
  {β : EG →L[ℝ] EG →L[ℝ] EG} (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
  {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1} (hA : IsConnectionForm A)

/-- The pullback by an element of the stabilizer of `A` commutes with `d_A` on sections of the
adjoint bundle: if `Φ_u^* A = A`, then `Φ_u^* (d_A ξ) = d_A (Φ_u^* ξ)`. -/
theorem gaugePullback_adCovariantDeriv_of_mem_gaugeStabilizer {u : gaugeGroup G P IB IG}
    (hu : u ∈ gaugeStabilizer A) (ξ : adTensorialForms G P IB IG 0) :
    gaugePullback u (adCovariantDeriv hβ hA ξ) = adCovariantDeriv hβ hA (gaugePullback u ξ) := by
  have h := congrArg Subtype.val (gaugePullback_adCovariantDeriv hβ hA u ξ)
  rw [coe_adCovariantDeriv, mem_gaugeStabilizer_iff.1 hu, ← coe_adCovariantDeriv hβ hA] at h
  exact Subtype.ext h

variable [IB.Boundaryless]

/-- The pullback by an element of the stabilizer of `A` commutes with `d_A` on tensorial one-forms:
if `Φ_u^* A = A`, then `Φ_u^* (d_A b) = d_A (Φ_u^* b)`. -/
theorem gaugePullback_adCovariantExtDeriv_of_mem_gaugeStabilizer {u : gaugeGroup G P IB IG}
    (hu : u ∈ gaugeStabilizer A) (b : adTensorialForms G P IB IG 1) :
    gaugePullback u (adCovariantExtDeriv hβ hA b) =
      adCovariantExtDeriv hβ hA (gaugePullback u b) := by
  have h := congrArg Subtype.val (gaugePullback_adCovariantExtDeriv hβ hA u b)
  rw [coe_adCovariantExtDeriv, mem_gaugeStabilizer_iff.1 hu, ← coe_adCovariantExtDeriv hβ hA] at h
  exact Subtype.ext h

/-- The stabilizer of `A` preserves the space of tensorial one-forms `b` with `d_A b = 0`. -/
theorem gaugePullback_mem_ker_adCovariantExtDeriv_of_mem_gaugeStabilizer {u : gaugeGroup G P IB IG}
    (hu : u ∈ gaugeStabilizer A) {b : adTensorialForms G P IB IG 1}
    (hb : b ∈ LinearMap.ker (adCovariantExtDeriv hβ hA)) :
    gaugePullback u b ∈ LinearMap.ker (adCovariantExtDeriv hβ hA) := by
  rw [LinearMap.mem_ker, ← gaugePullback_adCovariantExtDeriv_of_mem_gaugeStabilizer hβ hA hu,
    LinearMap.mem_ker.1 hb, map_zero]

namespace adCohomologyOne

/-- The endomorphism `[b] ↦ [Φ_u^* b]` of `H¹_A` for `u` in the stabilizer of `A`. -/
private def stabilizerPullback {u : gaugeGroup G P IB IG} (hu : u ∈ gaugeStabilizer A) :
    adCohomologyOne hβ hA →ₗ[ℝ] adCohomologyOne hβ hA :=
  Submodule.mapQ _ _ ((gaugePullback u).restrict fun _ hb ↦
    gaugePullback_mem_ker_adCovariantExtDeriv_of_mem_gaugeStabilizer hβ hA hu hb) fun b hb ↦ by
      obtain ⟨ξ, hξ⟩ := (mem_comap_range_adCovariantDeriv_iff hβ hA).1 hb
      refine (mem_comap_range_adCovariantDeriv_iff hβ hA).2 ⟨gaugePullback u ξ, ?_⟩
      rw [← gaugePullback_adCovariantDeriv_of_mem_gaugeStabilizer hβ hA hu, hξ,
        LinearMap.restrict_apply]

private theorem stabilizerPullback_mk {u : gaugeGroup G P IB IG} (hu : u ∈ gaugeStabilizer A)
    (b : LinearMap.ker (adCovariantExtDeriv hβ hA)) :
    stabilizerPullback hβ hA hu (mk hβ hA b) = mk hβ hA ⟨gaugePullback u b,
      gaugePullback_mem_ker_adCovariantExtDeriv_of_mem_gaugeStabilizer hβ hA hu b.property⟩ := by
  rw [mk_apply, mk_apply, stabilizerPullback, Submodule.mapQ_apply, LinearMap.restrict_apply]

/-- The **representation of the stabilizer of a connection form** `A` on the first cohomology
`H¹_A(B; ad P)` of its deformation complex: `u · [b] = [Φ_{u⁻¹}^* b]`, for the left action of the
gauge group on forms. -/
def stabilizerRep : Representation ℝ (gaugeStabilizer A) (adCohomologyOne hβ hA) where
  toFun u := stabilizerPullback hβ hA (inv_mem u.property)
  map_one' := LinearMap.ext fun c ↦ by
    obtain ⟨b, rfl⟩ := mk_surjective hβ hA c
    rw [stabilizerPullback_mk]
    exact congrArg (mk hβ hA) (Subtype.ext (by simp))
  map_mul' u v := LinearMap.ext fun c ↦ by
    obtain ⟨b, rfl⟩ := mk_surjective hβ hA c
    rw [mul_apply_eq_comp, stabilizerPullback_mk, stabilizerPullback_mk, stabilizerPullback_mk]
    exact congrArg (mk hβ hA) (Subtype.ext (by simp [gaugePullback_mul]))

@[simp]
theorem stabilizerRep_mk (u : gaugeStabilizer A) (b : LinearMap.ker (adCovariantExtDeriv hβ hA)) :
    stabilizerRep hβ hA u (mk hβ hA b) = mk hβ hA ⟨gaugePullback (u : gaugeGroup G P IB IG)⁻¹ b,
      gaugePullback_mem_ker_adCovariantExtDeriv_of_mem_gaugeStabilizer hβ hA (inv_mem u.property)
        b.property⟩ :=
  stabilizerPullback_mk hβ hA (inv_mem u.property) b

/-- A class `[b]` is fixed by the stabilizer of `A` if and only if `[Φ_u^* b] = [b]` for every
`u` in the stabilizer. -/
theorem mk_mem_invariants_stabilizerRep_iff (b : LinearMap.ker (adCovariantExtDeriv hβ hA)) :
    mk hβ hA b ∈ (stabilizerRep hβ hA).invariants ↔
      ∀ (u : gaugeGroup G P IB IG) (hu : u ∈ gaugeStabilizer A), mk hβ hA ⟨gaugePullback u b,
        gaugePullback_mem_ker_adCovariantExtDeriv_of_mem_gaugeStabilizer hβ hA hu b.property⟩ =
          mk hβ hA b := by
  rw [Representation.mem_invariants]
  refine ⟨fun h u hu ↦ ?_, fun h u ↦ ?_⟩
  · have := h ⟨u⁻¹, inv_mem hu⟩
    simpa using this
  · rw [stabilizerRep_mk]
    exact h _ (inv_mem u.property)

end adCohomologyOne

end TauCeti.PrincipalBundle
