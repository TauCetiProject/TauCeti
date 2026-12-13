/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Compactness.Quantization
public import TauCeti.Geometry.Symplectic.Manifold.Energy.Sphere
import TauCeti.Geometry.Manifold.Instances.OnePoint.Tangent.Basic
import TauCeti.Geometry.Symplectic.Manifold.JHolomorphic.OnePoint

/-!
# The energy threshold for pseudoholomorphic spheres in a closed manifold

Let `M` be a compact boundaryless Hausdorff manifold with a closed two-form `ω` taming a smooth
almost complex structure `J`, as on a closed symplectic manifold. This file proves that the areas
of the nonconstant `J`-holomorphic spheres are bounded away from zero: there is `κ > 0` such that
every smooth pseudoholomorphic map `u : OnePoint ℂ → M` of the Riemann sphere which is not constant
has `κ ≤ ω(u_*[S²])`, the integral of `ω` over its class in `π₂(M, u ∞)`
(`TauCeti.SmoothTwoForm.Tames.exists_pos_forall_le_sphereIntegral`). One threshold works for a
compact family of structures `J p`
(`TauCeti.SmoothTwoForm.exists_pos_forall_le_sphereIntegral_parametric`), in particular for the
structures `J.freezeSmooth p` frozen from a smooth family at the points `p` of a compact set
(`TauCeti.ContMDiffAlmostComplexStructureFamily.exists_pos_forall_le_sphereIntegral`), such as the
structures at which the sphere bubbles of an inhomogeneous Floer equation with a domain-dependent
structure are attached.

The threshold is analytic, not a period of `ω`: the areas of the spherical classes may be dense in
`ℝ`, so there need not be a class of least positive area. The sphere is read on the plane through
the affine chart of the Riemann sphere, `w(s, t) = u(s + it)`. This plane solves the Cauchy–Riemann
equation `∂ₜw = J(w) ∂ₛw`, it is not constant because the plane is dense in the sphere, and its area
`∫ ω(∂ₛw, ∂ₜw)` is the area of the class of `u`
(`TauCeti.SmoothTwoForm.sphereIntegral_eq_integral_eval₂_of_forall_eq`). Energy quantization for
pseudoholomorphic planes with values in the compact set `M`
(`TauCeti.SmoothTwoForm.exists_pos_forall_ofReal_le_lintegral_eval₂_of_ne_parametric`) bounds it
from below.

The threshold is the lower bound `a` for the areas of the nonconstant spheres that
`TauCeti.Geometry.Symplectic.Manifold.PrestableMap.MinimalArea` takes as a hypothesis. With
`TauCeti.mul_ncard_le_sum_sphereIntegral` it bounds the number of nonconstant spheres in a finite
family, such as the components of a genus-zero stable map or a tree of bubbles, by the total area
divided by `κ`.

## Main results

* `TauCeti.SmoothTwoForm.exists_pos_forall_le_sphereIntegral_parametric`: for a compact family of
  tame structures, a nonconstant pseudoholomorphic sphere for any member of the family has area at
  least `κ`.
* `TauCeti.ContMDiffAlmostComplexStructureFamily.exists_pos_forall_le_sphereIntegral`: the same for
  the structures frozen from a smooth family at the points of a compact set.
* `TauCeti.SmoothTwoForm.Tames.exists_pos_forall_le_sphereIntegral`: a nonconstant
  pseudoholomorphic sphere has area at least `κ`.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Section 4.1 (the lower bound for the energy of nonconstant
  pseudoholomorphic spheres).
-/

public section

open Function MeasureTheory Set
open scoped Manifold TauCeti.ComplexManifold

namespace TauCeti.SmoothTwoForm

attribute [local instance] Complex.finrank_real_complex_fact

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M}

/-- **The energy threshold for pseudoholomorphic spheres, uniformly over a compact family of
almost complex structures.** Let `ω` be a closed two-form on a compact boundaryless Hausdorff
manifold `M`, and let `J p` be smooth almost complex structures on `M`, depending on a parameter
`p` in a normed space, with coordinate expressions `(p, y) ↦ (J p).inChart α y` jointly `C²` on
`U × (extChartAt I α).target` in every chart, for an open set `U` of parameters. Let `C ⊆ U` be
compact, with `J p` tamed by `ω` for every `p ∈ C`. There is `κ > 0` such that for every `p ∈ C`,
every smooth `J p`-holomorphic map `u` of the Riemann sphere which is not constant has
`κ ≤ ω(u_*[S²])`, the integral of `ω` over the class of `u` in `π₂(M, u ∞)`. -/
theorem exists_pos_forall_le_sphereIntegral_parametric [CompactSpace M] [T2Space M]
    (hω : ω.IsClosed) {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {J : P → SmoothAlmostComplexStructure I M} {U C : Set P} (hU : IsOpen U) (hCU : C ⊆ U)
    (hC : IsCompact C)
    (hJ : ∀ α : M, ContDiffOn ℝ 2 (fun q : P × E ↦ (J q.1).inChart α q.2)
      (U ×ˢ (extChartAt I α).target))
    (hJt : ∀ p ∈ C, ω.Tames (J p)) :
    ∃ κ > 0, ∀ ⦃p : P⦄, p ∈ C → ∀ (u : OnePoint ℂ → M) (hu : ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) u),
      IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)) (J p) u →
        (¬ ∀ z z', u z = u z') →
          κ ≤ sphereIntegral ω.val (u OnePoint.infty)
            (HomotopyGroup.map ⟨u, hu.continuous⟩ rfl ⟦riemannSphereSquare⟧) := by
  obtain ⟨κ, hκ, h⟩ :=
    exists_pos_forall_ofReal_le_lintegral_eval₂_of_ne_parametric hU hCU hC hJ hJt isCompact_univ
  refine ⟨κ, hκ, fun p hp u hu hhol hnc ↦ ?_⟩
  -- Read `u` on the plane, `w(s, t) = u(s + it)`: a smooth solution of `∂ₜw = J p (w) ∂ₛw`.
  have hws : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 3 fun y ↦ u (Complex.equivRealProdCLM.symm y) :=
    (hu.of_le (by norm_cast)).comp (OnePoint.contMDiff_coe_real.comp
      (Complex.equivRealProdCLM.symm : (ℝ × ℝ) →L[ℝ] ℂ).contMDiff)
  have hCR := hhol.mfderiv_coe_equivRealProdCLM_symm_stdComplexLineImag
  -- The plane is dense in the Riemann sphere, so `w` is not constant.
  have hne :
      ∃ y y', u (Complex.equivRealProdCLM.symm y) ≠ u (Complex.equivRealProdCLM.symm y') := by
    by_contra! h
    refine hnc fun z z' ↦ ?_
    have hconst (x : OnePoint ℂ) : u x = u (0 : ℂ) := OnePoint.denseRange_coe.induction_on x
      (isClosed_eq hu.continuous continuous_const) fun c ↦ by
        simpa only [ContinuousLinearEquiv.symm_apply_apply] using
          h (Complex.equivRealProdCLM c) (Complex.equivRealProdCLM 0)
    rw [hconst z, hconst z']
  have huw (z : ℂ) : u z = u (Complex.equivRealProdCLM.symm (Complex.equivRealProdCLM z)) := by
    rw [ContinuousLinearEquiv.symm_apply_apply]
  have hnonneg (y : ℝ × ℝ) := (hJt p hp).eval₂_mfderiv_nonneg (hCR y)
  -- The area of the class of `u` is the area of its plane, which quantization bounds below.
  rw [sphereIntegral_eq_integral_eval₂_of_forall_eq hω hu
    (w := fun y ↦ u (Complex.equivRealProdCLM.symm y)) huw]
  have hκu := h hp hws (fun _ ↦ mem_univ _) hCR hne
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_eval₂_mfderiv_of_forall_eq hu
    (w := fun y ↦ u (Complex.equivRealProdCLM.symm y)) huw)
    (ae_of_all _ hnonneg)] at hκu
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg hnonneg)).1 hκu

/-- **The energy threshold for pseudoholomorphic spheres.** Let `ω` be a closed two-form on a
compact boundaryless Hausdorff manifold `M` taming a smooth almost complex structure `J`, as on a
closed symplectic manifold. There is `κ > 0` such that every smooth `J`-holomorphic map `u` of the
Riemann sphere which is not constant has `κ ≤ ω(u_*[S²])`, the integral of `ω` over the class of
`u` in `π₂(M, u ∞)`. -/
theorem Tames.exists_pos_forall_le_sphereIntegral [CompactSpace M] [T2Space M]
    {J : SmoothAlmostComplexStructure I M} (hJ : ω.Tames J) (hω : ω.IsClosed) :
    ∃ κ > 0, ∀ (u : OnePoint ℂ → M) (hu : ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) u),
      IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)) J u →
        (¬ ∀ z z', u z = u z') →
          κ ≤ sphereIntegral ω.val (u OnePoint.infty)
            (HomotopyGroup.map ⟨u, hu.continuous⟩ rfl ⟦riemannSphereSquare⟧) := by
  obtain ⟨κ, hκ, h⟩ := exists_pos_forall_le_sphereIntegral_parametric hω
    (J := fun (_ : ℝ) ↦ J) isOpen_univ (subset_univ {0}) isCompact_singleton
    (fun α ↦ ((J.contDiffOn_inChart α).of_le (by simp)).comp contDiffOn_snd fun _ hq ↦ hq.2)
    (fun _ _ ↦ hJ)
  exact ⟨κ, hκ, h rfl⟩

end TauCeti.SmoothTwoForm

namespace TauCeti.ContMDiffAlmostComplexStructureFamily

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [T2Space M] {P : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- **The energy threshold for spheres of the structures frozen from a smooth family.** Let `J` be
a smooth family of almost complex structures on a compact boundaryless Hausdorff manifold `M`, over
a parameter space `P` that is a normed space, such as the domain of a Floer equation with a
domain-dependent structure. Let the frozen structures `J p` be tamed by a closed two-form `ω` for
`p` in a compact set `C`. There is `κ > 0` such that for every `p ∈ C`, every smooth
`J p`-holomorphic map `u` of the Riemann sphere which is not constant has `κ ≤ ω(u_*[S²])`. -/
theorem exists_pos_forall_le_sphereIntegral
    (J : ContMDiffAlmostComplexStructureFamily I M 𝓘(ℝ, P) P ⊤) {ω : SmoothTwoForm I M}
    (hω : ω.IsClosed) {C : Set P} (hC : IsCompact C)
    (hJt : ∀ p ∈ C, ω.Tames (J.freezeSmooth p)) :
    ∃ κ > 0, ∀ ⦃p : P⦄, p ∈ C → ∀ (u : OnePoint ℂ → M) (hu : ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) u),
      IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
          (J.freezeSmooth p) u →
        (¬ ∀ z z', u z = u z') →
          κ ≤ sphereIntegral ω.val (u OnePoint.infty)
            (HomotopyGroup.map ⟨u, hu.continuous⟩ rfl ⟦riemannSphereSquare⟧) :=
  SmoothTwoForm.exists_pos_forall_le_sphereIntegral_parametric hω isOpen_univ (subset_univ C) hC
    (fun α ↦ (J.contDiffOn_inChart_freezeSmooth α).of_le (by simp)) hJt

end TauCeti.ContMDiffAlmostComplexStructureFamily
