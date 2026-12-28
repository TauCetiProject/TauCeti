/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci.Endomorphism.SecondDerivative
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar.RicciBounds
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.RoughLaplacian.Hom
import TauCeti.Topology.VectorBundle.DiscSphere

/-!
# Contact with a normalized Ricci lower bound

The Ricci to scalar curvature ratio attains its minimum on the unit tangent sphere
bundle of a compact manifold with positive Ricci curvature and nonzero tangent dimension.
On a boundaryless manifold, at contact with a normalized Ricci lower bound, the drifted
Laplacian of Ricci evaluated in the contact direction is at least the corresponding multiple
of the drifted scalar Laplacian.

## References

* R. S. Hamilton, *Three-manifolds with positive Ricci curvature*, J. Differential Geom. 17
  (1982), 255–306, §§9–10.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Bundle CovariantDerivative Filter
open scoped ContDiff InnerProductSpace Manifold Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (TangentSpace I : M → Type _)]

namespace CovariantDerivative

/-- On a compact manifold with positive Ricci curvature and nonzero tangent dimension, the Ricci
to scalar curvature ratio attains a positive lower bound on the unit tangent sphere bundle. -/
theorem exists_ricciTensor_pinching_contact [CompactSpace M]
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞]
    [IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)]
    (hRic : ∀ (y : M) (w : TangentSpace I y), w ≠ 0 → 0 < cov.ricciTensor y w w)
    {p : M} {u : TangentSpace I p} (hu : u ≠ 0) :
    ∃ a : ℝ, 0 < a ∧ ∃ (x : M) (v : TangentSpace I x), ‖v‖ = 1 ∧
      cov.ricciTensor x v v = a * cov.scalarCurvature x ∧
      ∀ (y : M) (w : TangentSpace I y),
        a * cov.scalarCurvature y * ‖w‖ ^ 2 ≤ cov.ricciTensor y w w := by
  have : Nontrivial (TangentSpace I p) := nontrivial_of_ne u 0 hu
  have hdim : 0 < Module.finrank ℝ E := by
    simpa only [TauCeti.finrank_tangentSpace] using
      (Module.finrank_pos (R := ℝ) (M := TangentSpace I p))
  have hR (y : M) := cov.scalarCurvature_pos_of_ricciTensor_pos y hdim (hRic y)
  let q (z : TangentBundle I M) := cov.ricciTensor z.proj z.snd z.snd / cov.scalarCurvature z.proj
  have hcont : Continuous q :=
    cov.continuous_ricciTensor_apply_self_tangentBundle.div
      (cov.continuous_scalarCurvature.comp
        (FiberBundle.continuous_proj E (TangentSpace I : M → Type _)))
      (fun q ↦ (hR q.proj).ne')
  have hsmul (x : M) (v : TangentSpace I x) (t : ℝ) :
      q (TotalSpace.mk' E x (t • v)) = t ^ 2 * q (TotalSpace.mk' E x v) := by
    dsimp only [q, TotalSpace.mk']
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    ring
  obtain ⟨x, v, hv, hmin⟩ := TauCeti.exists_unit_norm_mul_sq_le_bundle hcont hsmul hu
  let a := cov.ricciTensor x v v / cov.scalarCurvature x
  have hv' : v ≠ 0 := by
    intro h
    simp [h] at hv
  refine ⟨a, div_pos (hRic x v hv') (hR x), x, v, hv, (div_mul_cancel₀ _ (hR x).ne').symm, ?_⟩
  intro y w
  have hw : a * ‖w‖ ^ 2 ≤ cov.ricciTensor y w w / cov.scalarCurvature y := hmin y w
  simpa only [mul_right_comm a] using (le_div_iff₀ (hR y)).mp hw

end CovariantDerivative

namespace TauCeti.Manifold

variable [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]

local notation "∇" => leviCivitaConnection I M
local notation "g" => ContMDiffNondegenerateMetric.ofRiemannianBundle I M

variable [I.Boundaryless]

/-- On a boundaryless manifold, at a unit direction of contact with a normalized Ricci lower
bound, the drifted Laplacian of Ricci evaluated in that direction is bounded below by the same
multiple of the drifted scalar Laplacian. The drift direction is arbitrary. -/
theorem le_neg_inner_roughLaplacian_ricciEndomorphism_sub_derivRicciTensor_of_pinching_contact
    {x : M}
    {v : TangentSpace I x} (hv : ‖v‖ = 1) {a : ℝ}
    (heq : ∇.ricciTensor x v v = a * ∇.scalarCurvature x)
    (hle : ∀ᶠ y in 𝓝 x, ∀ u : TangentSpace I y,
      a * ∇.scalarCurvature y * ‖u‖ ^ 2 ≤ ∇.ricciTensor y u u)
    (w : TangentSpace I x) :
    a * (laplaceBeltrami I ∇.scalarCurvature x - mvfderiv I ∇.scalarCurvature x w) ≤
      -⟪(∇.hom ∇).roughLaplacian ∇ (∇.ricciEndomorphism g) x v, v⟫_ℝ -
        ∇.derivRicciTensor x v v w := by
  have hR : ContMDiff I 𝓘(ℝ) ∞ ∇.scalarCurvature := ∇.contMDiff_scalarCurvature
  have haR : ContMDiff I 𝓘(ℝ) ∞ (a • ∇.scalarCurvature) := (contMDiff_const (c := a)).mul hR
  have hcov := isMetricCompatible_leviCivitaConnection I (M := M)
  have h := laplaceBeltrami_sub_mvfderiv_le_neg_inner_roughLaplacian_sub_inner_hom_of_contact
    ∇.contMDiff_ricciEndomorphism_ofRiemannianBundle haR
    (hcov.inner_ricciEndomorphism_eq_inner (torsion_leviCivitaConnection_eq_zero I) x) hv
    (by simpa only [∇.inner_ricciEndomorphism_ofRiemannianBundle, Pi.smul_apply, smul_eq_mul]
      using heq)
    (by simpa only [∇.inner_ricciEndomorphism_ofRiemannianBundle, Pi.smul_apply, smul_eq_mul]
      using hle) w
  rw [laplaceBeltrami_smul I a (hR.of_le (by simp)), TauCeti.mvfderiv_const_smul_field,
    hcov.inner_hom_ricciEndomorphism_eq_derivRicciTensor] at h
  simpa only [mul_sub, Pi.smul_apply, smul_apply, smul_eq_mul] using h

end TauCeti.Manifold
