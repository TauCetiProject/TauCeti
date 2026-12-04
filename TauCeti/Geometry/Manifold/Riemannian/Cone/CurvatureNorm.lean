/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Cone.SphericalCurvature
public import TauCeti.Geometry.Manifold.Riemannian.Cone.TangentBasis
import TauCeti.Geometry.Manifold.Riemannian.Basic

/-!
# Squared norm of the second fundamental form of a cone

The squared norm of the second fundamental form of the regular cone is
the squared norm for its link in the unit sphere divided by the radius
squared. This is the scaling of the curvature potential in the polar
stability form.
-/

public noncomputable section

open Bundle CovariantDerivative Metric Module TauCeti
open scoped BigOperators Bundle ContDiff Manifold

namespace TauCeti.Manifold.Cone

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {n : ℕ} [Fact (finrank ℝ F = n + 1)] {k : ℕ∞ω}
  {f : M → sphere (0 : F) 1}

local notation "incl" => (((↑) : sphere (0 : F) 1 → F))

/-- The squared norm of the cone second fundamental form is the squared norm of the
spherical link form scaled by the inverse square radius. -/
theorem immersionSecondFundamentalFormNormSq_parametrization_sphere
    (g : ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x))
    (p : radiusDomain × M) (hf : ContMDiffAt I (𝓡 n) 2 f p.2) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    letI : RiemannianBundle (fun q : radiusDomain × M ↦ TangentSpace (𝓘(ℝ).prod I) q) :=
      ⟨g.cone.toRiemannianMetric⟩
    immersionSecondFundamentalFormNormSq (I := 𝓘(ℝ).prod I) (leviCivitaConnection 𝓘(ℝ, F) F)
      (parametrization (incl ∘ f)) p =
      ((p.1 : ℝ)⁻¹) ^ 2 * immersionSecondFundamentalFormNormSq (I := I)
        (leviCivitaConnection (𝓡 n) (sphere (0 : F) 1)) f p.2 := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let : RiemannianBundle (fun q : radiusDomain × M ↦ TangentSpace (𝓘(ℝ).prod I) q) :=
    ⟨g.cone.toRiemannianMetric⟩
  let b := stdOrthonormalBasis ℝ (TangentSpace I p.2)
  obtain ⟨c, h_radial, h_link⟩ := exists_orthonormalBasis_cone g p b
  have h_ambient : ContMDiffAt I 𝓘(ℝ, F) 2 (incl ∘ f) p.2 :=
    (contMDiff_coe_sphere (n := n) (m := 2)).contMDiffAt.comp p.2 hf
  rw [immersionSecondFundamentalFormNormSq_eq_sum c,
    immersionSecondFundamentalFormNormSq_eq_sum b]
  simp only [Fintype.sum_sum_type, h_radial, h_link,
    immersionSecondFundamentalFormAt_parametrization_radial h_ambient,
    immersionSecondFundamentalFormAt_parametrization_radial_left h_ambient,
    norm_zero, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero, zero_add]
  simp only [immersionSecondFundamentalFormAt_parametrization_sphere_inv_smul_link hf,
    norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (coe_radiusDomain_pos p.1)), mul_pow,
    norm_tangentSpace_vectorSpace, ContinuousLinearEquiv.apply_symm_apply,
    ← norm_tangentSpace_sphere, Finset.mul_sum]

end TauCeti.Manifold.Cone
