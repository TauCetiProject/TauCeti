/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.CircleMapDecomposition
public import TauCeti.Geometry.Manifold.DeRham.Harmonic.Projection
public import TauCeti.Geometry.Manifold.Morse.CWModel
import TauCeti.Geometry.Manifold.DeRham.Harmonic.HodgeTheorem

/-!
# Coulomb gauge with bounded harmonic part

On a closed connected oriented Riemannian manifold `M` of dimension at least two, a smooth
circle-valued map `u` acts on a one-form `a` by the translation `a ↦ a - t (-i dlog u)`, where
`t > 0` is the weight of the action. A map `u = exp (i f)` sends `a` to `a - t df`, and `f` can be
chosen so that this form is coclosed. The components of `C^∞(M, U(1))` form the lattice `H¹(M; ℤ)`,
and translate the harmonic part of `a` by `2πt` times the integral lattice. So every one-form has a
coclosed translate whose harmonic part has coordinates in `[0, 2πt)` in the integral basis of
`H¹_dR(M)`: the harmonic parts of these representatives stay in a compact parallelotope, which is
the bound on them used in compactness theorems for gauge-theoretic equations.

## Main results

* `TauCeti.exists_codifferential_sub_smul_circleLogDeriv_eq_zero_and_repr_mem_Ico`: the global
  Coulomb gauge with harmonic part in the fundamental parallelotope.
* `TauCeti.exists_bound_forall_exists_codifferential_sub_smul_circleLogDeriv_eq_zero`: the same
  bound on the harmonic part, as bounds on the `L²` pairings with the harmonic forms.

## References

* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, Chapter 5.
* C. Okonek and A. Teleman, *Seiberg–Witten invariants for manifolds with b₊ = 1, and the
  universal wall crossing formula*, arXiv:alg-geom/9603003.
-/

public section

noncomputable section

open Bundle Module Set
open scoped ContDiff Manifold Real

namespace TauCeti

open deRhamCohomology compactlySupportedForms

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]
  {m l l' : ℕ} (o : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) M (Fin m))
  (hkl : 0 + 1 + 1 + l = m) (hkl' : 0 + 1 + l' = m)

/-- The de Rham class of the harmonic part of `-i dlog u` is the class of `-i dlog u`. -/
theorem harmonicForms.toDeRhamCohomology_harmonicProjection_circleLogDeriv
    (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓡 1, Circle⟯) :
    haveI := ChartedSpace.secondCountable_of_sigmaCompact (CoordinateSpace n) M
    harmonicForms.toDeRhamCohomology o hkl' (harmonicProjection o hkl hkl' u.circleLogDeriv) =
      u.circleLogDerivClass := by
  have := ChartedSpace.secondCountable_of_sigmaCompact (CoordinateSpace n) M
  obtain rfl : l' = l + 1 := by omega
  rw [ContMDiffMap.circleLogDerivClass_def]
  exact harmonicForms.toDeRhamCohomology_harmonicProjection o hkl hkl' ⟨u.circleLogDeriv, _⟩

/-- **The global Coulomb gauge with bounded harmonic part.** Let `t > 0`. On a closed connected
oriented Riemannian manifold of dimension at least two, every smooth one-form `a` has a translate
`a - t (-i dlog u)` by a smooth circle-valued map `u` that is coclosed and whose harmonic part has
coordinates in `[0, 2πt)` in the integral basis of `H¹_dR(M)`. The homotopy class of `u` moves the
harmonic part into the parallelotope, and a factor `exp (i f)` then makes the form coclosed. -/
theorem exists_codifferential_sub_smul_circleLogDeriv_eq_zero_and_repr_mem_Ico
    [PathConnectedSpace M] {t : ℝ} (ht : 0 < t) (a : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ 1) :
    haveI := ChartedSpace.secondCountable_of_sigmaCompact (CoordinateSpace n) M
    haveI : AddGroup.FG (((singularChains ℤ).obj (.of M)).homology 1) :=
      addGroup_fg_singularHomology_of_isManifold 𝓘(ℝ, CoordinateSpace n) 1
    ∃ u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓡 1, Circle⟯,
      SmoothForm.codifferential o hkl' (a - t • u.circleLogDeriv) = 0 ∧
      ∀ j, (integralBasis 𝓘(ℝ, CoordinateSpace n) M).repr
        (harmonicForms.toDeRhamCohomology o hkl'
          (harmonicProjection o hkl hkl' (a - t • u.circleLogDeriv))) j ∈ Ico 0 (2 * π * t) := by
  have := ChartedSpace.secondCountable_of_sigmaCompact (CoordinateSpace n) M
  have : AddGroup.FG (((singularChains ℤ).obj (.of M)).homology 1) :=
    addGroup_fg_singularHomology_of_isManifold 𝓘(ℝ, CoordinateSpace n) 1
  obtain ⟨x₀⟩ := (inferInstance : Nonempty M)
  -- The product `v` of the based generators brings the class of `t⁻¹ H a` into `[0, 2π)^b`.
  obtain ⟨N, hN⟩ := exists_integralBasis_repr_sub_circleLogDerivClass_mem_Ico
    (circlePeriodHom_basedCircleGenerator (I := 𝓘(ℝ, CoordinateSpace n)) x₀)
    (t⁻¹ • harmonicForms.toDeRhamCohomology o hkl' (harmonicProjection o hkl hkl' a))
  set v := ∏ i, basedCircleGenerator 𝓘(ℝ, CoordinateSpace n) x₀ i ^ N i
  -- Then `exp (i t⁻¹ f)` makes the form coclosed, and does not change the harmonic part.
  obtain ⟨f, -, hf⟩ := SmoothForm.exists_codifferential_sub_mextDerivₗ_eq_zero o hkl'
    (a - t • v.circleLogDeriv)
  set g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯ := ⟨_, SmoothForm.contMDiff_apply_zero (t⁻¹ • f)⟩
  have hg : SmoothForm.ofFunction g = t⁻¹ • f :=
    (SmoothForm.eq_ofFunction (t⁻¹ • f)).symm
  have hsub : a - t • (v * g.circleExp).circleLogDeriv =
      a - t • v.circleLogDeriv - mextDerivₗ 𝓘(ℝ, CoordinateSpace n) 0 f := by
    rw [ContMDiffMap.circleLogDeriv_mul, ContMDiffMap.circleLogDeriv_circleExp, hg, map_smul,
      smul_add, smul_inv_smul₀ ht.ne', sub_sub]
  refine ⟨v * g.circleExp, hsub ▸ hf, fun j ↦ ?_⟩
  have hclass : harmonicForms.toDeRhamCohomology o hkl' (harmonicProjection o hkl hkl'
      (a - t • (v * g.circleExp).circleLogDeriv)) =
      t • (t⁻¹ • harmonicForms.toDeRhamCohomology o hkl' (harmonicProjection o hkl hkl' a) -
        v.circleLogDerivClass) := by
    rw [hsub]
    simp only [map_sub, map_smul, harmonicProjection_mextDerivₗ, sub_zero, smul_sub,
      harmonicForms.toDeRhamCohomology_harmonicProjection_circleLogDeriv, smul_inv_smul₀ ht.ne']
  rw [hclass, map_smul, _root_.smul_apply, smul_eq_mul, mul_comm (2 * π)]
  exact ⟨mul_nonneg ht.le (hN j).1, mul_lt_mul_of_pos_left (hN j).2 ht⟩

-- The Riemannian volume and the `L²` metric need only a continuous metric.
attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

include hkl in
/-- **The global Coulomb gauge with bounded harmonic part, in terms of `L²` pairings.** Let `t > 0`.
On a closed connected oriented Riemannian manifold of dimension at least two there is a bound `C η`
for each harmonic one-form `η` such that every smooth one-form `a` has a coclosed translate
`a - t (-i dlog u)` by a smooth circle-valued map `u` with `|∫ ⟨a - t (-i dlog u), η⟩| ≤ C η` for
all harmonic `η`. The bounds do not depend on `a`. -/
theorem exists_bound_forall_exists_codifferential_sub_smul_circleLogDeriv_eq_zero
    [PathConnectedSpace M] {t : ℝ} (ht : 0 < t) :
    ∃ C : harmonicForms o hkl' → ℝ, ∀ a : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ 1,
      ∃ u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓡 1, Circle⟯,
        SmoothForm.codifferential o hkl' (a - t • u.circleLogDeriv) = 0 ∧
        ∀ η : harmonicForms o hkl',
          |∫ x, alternatingFormInner (TangentSpace 𝓘(ℝ, CoordinateSpace n) x) 1
            ((a - t • u.circleLogDeriv).val x) (η.val.val x)
            ∂riemannianVolume 𝓘(ℝ, CoordinateSpace n) M| ≤ C η := by
  have := ChartedSpace.secondCountable_of_sigmaCompact (CoordinateSpace n) M
  have : AddGroup.FG (((singularChains ℤ).obj (.of M)).homology 1) :=
    addGroup_fg_singularHomology_of_isManifold 𝓘(ℝ, CoordinateSpace n) 1
  let e := harmonicFormsEquivDeRhamCohomology o hkl'
  -- The pairing with `η` is a linear functional `ℓ η` of the class of the harmonic part.
  let ℓ (η : harmonicForms o hkl') : deRhamCohomology 𝓘(ℝ, CoordinateSpace n) M 1 →ₗ[ℝ] ℝ :=
    (innerₛₗ ℝ (toL2Form 𝓘(ℝ, CoordinateSpace n) M 1
      (ofCompactSpace 𝓘(ℝ, CoordinateSpace n) M 1 η.val))) ∘ₗ
        toL2Form 𝓘(ℝ, CoordinateSpace n) M 1 ∘ₗ
          (ofCompactSpace 𝓘(ℝ, CoordinateSpace n) M 1).toLinearMap ∘ₗ
            (harmonicForms o hkl').subtype ∘ₗ e.symm.toLinearMap
  have hℓ (a : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ 1) (η : harmonicForms o hkl') :
      ∫ x, alternatingFormInner (TangentSpace 𝓘(ℝ, CoordinateSpace n) x) 1 (a.val x)
        (η.val.val x) ∂riemannianVolume 𝓘(ℝ, CoordinateSpace n) M =
      ℓ η (harmonicForms.toDeRhamCohomology o hkl' (harmonicProjection o hkl hkl' a)) := by
    rw [(harmonicProjection_eq_harmonicProjection_iff o hkl hkl').1
      (harmonicProjection_coe o hkl hkl' (harmonicProjection o hkl hkl' a)).symm _ η.property,
      ← inner_toL2Form_ofCompactSpace, real_inner_comm]
    have he : e.symm (harmonicForms.toDeRhamCohomology o hkl' (harmonicProjection o hkl hkl' a)) =
        harmonicProjection o hkl hkl' a := by
      rw [← harmonicFormsEquivDeRhamCohomology_apply]
      exact e.symm_apply_apply _
    simp only [ℓ, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, he, innerₛₗ_apply_apply,
      Submodule.subtype_apply]
  refine ⟨fun η ↦ ∑ j, 2 * π * t * |ℓ η (integralBasis 𝓘(ℝ, CoordinateSpace n) M j)|,
    fun a ↦ ?_⟩
  obtain ⟨u, hu, hmem⟩ :=
    exists_codifferential_sub_smul_circleLogDeriv_eq_zero_and_repr_mem_Ico o hkl hkl' ht a
  refine ⟨u, hu, fun η ↦ ?_⟩
  rw [hℓ, ← (integralBasis 𝓘(ℝ, CoordinateSpace n) M).sum_repr
    (harmonicForms.toDeRhamCohomology o hkl' _), map_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [map_smul, smul_eq_mul, abs_mul, abs_of_nonneg (hmem j).1]
  gcongr
  exact (hmem j).2.le

end TauCeti
