/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Orientation.TopForm.Existence
public import TauCeti.Geometry.Symplectic.Manifold.Nijenhuis
public import TauCeti.Geometry.Symplectic.Manifold.Orientation
public import TauCeti.Geometry.Symplectic.Manifold.Rescale
public import TauCeti.Geometry.Symplectic.Manifold.TwoForm
import TauCeti.Analysis.Complex.Determinant
import TauCeti.Geometry.Symplectic.Finrank
import TauCeti.Geometry.Symplectic.Plane
import TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis
import TauCeti.Topology.Algebra.Module.Alternating.TopDegree

/-!
# Symplectic and almost complex geometry on surfaces

On a two-dimensional manifold, both the symplectic condition on a two-form and the formal
integrability condition on an almost complex structure simplify:

* a smooth two-form is closed automatically, because a three-form on a two-dimensional space
  vanishes (`TauCeti.SmoothForm.isClosed_of_finrank_le`), and an alternating form on a
  two-dimensional space is nondegenerate exactly when it is nonzero
  (`LinearMap.BilinForm.IsAlt.nondegenerate_iff_ne_zero_of_finrank_eq_two`);
* the Nijenhuis tensor of every smooth almost complex structure `J` vanishes identically: it
  vanishes on `(v, v)` by skew-symmetry and on `(v, J v)` by anticommutation with `J`, and every
  nonzero vector `v` together with `J v` spans a two-dimensional tangent space.

So every surface carrying a nowhere-vanishing two-form is a symplectic manifold, and every smooth
almost complex structure on a manifold of dimension at most two has vanishing Nijenhuis tensor.

The symplectic orientation of such an area form is its orientation as a top form
(`TauCeti.Manifold.Orientation.ofTopForm`), in which a tangent basis `(e₀, e₁)` is positive
exactly when `σ(e₀, e₁) > 0`. Conversely, every orientation of a Hausdorff σ-compact surface is
the orientation of a nowhere-vanishing smooth top form
(`TauCeti.Manifold.Orientation.exists_ofTopForm_eq`), hence the symplectic orientation of an area
form. So such a surface is orientable exactly when it carries a symplectic form. Rescaling an area
form by a constant `c ≠ 0` keeps or reverses its symplectic orientation according to the sign of
`c`.

## Main results

* `TauCeti.SmoothTwoForm.isNondegenerate_iff_forall_ne_zero_of_finrank_eq_two`: on a surface, a
  smooth two-form is fiberwise nondegenerate exactly when it vanishes nowhere.
* `TauCeti.SmoothTwoForm.isSymplectic_iff_forall_ne_zero_of_finrank_eq_two`: on a surface, a
  smooth two-form is symplectic exactly when it vanishes nowhere.
* `TauCeti.SmoothTwoForm.IsNondegenerate.orientation_eq_ofTopForm`: on a surface, the symplectic
  orientation of an area form is its orientation as a top form.
* `TauCeti.SmoothTwoForm.IsNondegenerate.orientation_smul_of_neg`: on a surface, rescaling an area
  form by `c < 0` reverses its symplectic orientation (rescaling by `c > 0` keeps it, by the
  general `TauCeti.SmoothTwoForm.IsNondegenerate.orientation_smul_of_pos`).
* `TauCeti.SmoothTwoForm.Tames.exists_nonneg_eval₂_map_eq_mul`: on a surface, a linear map between
  tangent spaces intertwining a tamed structure pulls the taming form back to a nonnegative
  multiple of itself.
* `TauCeti.SmoothTwoForm.Tames.eval₂_map_nonneg_of_det_nonneg`: on a Riemann surface, a real-linear
  map of nonnegative determinant between tangent planes keeps a two-form taming the complex
  structure nonnegative on the images of positively oriented pairs.
* `TauCeti.exists_isSymplectic_orientation_eq_of_finrank_eq_two`: every orientation of a
  Hausdorff σ-compact surface is the symplectic orientation of an area form.
* `TauCeti.orientable_iff_exists_isSymplectic_of_finrank_eq_two`: a Hausdorff σ-compact surface
  is orientable exactly when it carries a symplectic form.
* `TauCeti.SmoothAlmostComplexStructure.nijenhuis_eq_zero_of_finrank_le_two` and
  `TauCeti.SmoothAlmostComplexStructure.nijenhuis_eq_zero_of_finrank_eq_two`: on a manifold of
  real dimension at most two (in particular on any surface), the Nijenhuis tensor vanishes.

## References

* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Section 1.3 (area forms on oriented surfaces).
* D. McDuff, D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford, 2017,
  Section 3.1.
* D. McDuff, D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS, 2012,
  Appendix C.6 (integrability in real dimension two).
-/

public section

open scoped Manifold ContDiff

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

namespace SmoothTwoForm

variable {σ : SmoothTwoForm I M}

/-- On a two-dimensional manifold, a smooth two-form is fiberwise nondegenerate exactly when it
vanishes nowhere. -/
theorem isNondegenerate_iff_forall_ne_zero_of_finrank_eq_two (hE : Module.finrank ℝ E = 2) :
    σ.IsNondegenerate ↔ ∀ x, σ.val x ≠ 0 := by
  have : Nontrivial E := Module.nontrivial_of_finrank_eq_succ hE
  refine ⟨fun h ↦ h.apply_ne_zero, fun h ↦ isNondegenerate_iff_separatingLeft.2 fun x v hv ↦ ?_⟩
  -- `TangentSpace I x` is the model space `E` by definition
  have hx : Module.finrank ℝ (TangentSpace I x) = 2 := hE
  have hnd : (σ.bilinFormAt x).Nondegenerate := by
    rw [(SmoothForm.isAlt_bilinFormAt σ x).nondegenerate_iff_ne_zero_of_finrank_eq_two hx, ne_eq,
      SmoothForm.bilinFormAt_eq_zero_iff]
    exact h x
  exact hnd.1 v fun w ↦ by rw [SmoothForm.bilinFormAt_apply, hv w]

/-- **Area forms on surfaces are symplectic.** On a two-dimensional manifold, a smooth two-form is
symplectic exactly when it vanishes nowhere: closedness is automatic in dimension two. -/
theorem isSymplectic_iff_forall_ne_zero_of_finrank_eq_two (hE : Module.finrank ℝ E = 2) :
    σ.IsSymplectic ↔ ∀ x, σ.val x ≠ 0 := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_eq_succ hE
  rw [← isNondegenerate_iff_forall_ne_zero_of_finrank_eq_two hE]
  exact ⟨IsSymplectic.isNondegenerate, fun h ↦ ⟨SmoothForm.isClosed_of_finrank_le hE.le σ, h⟩⟩

/-- **The symplectic orientation of an area form.** On a two-dimensional manifold, the symplectic
orientation of a nondegenerate two-form `σ` is its orientation as a nowhere-vanishing top form
(`TauCeti.Manifold.Orientation.ofTopForm`): a tangent basis `(e₀, e₁)` is positive exactly when
`σ(e₀, e₁) > 0`. -/
theorem IsNondegenerate.orientation_eq_ofTopForm [FiniteDimensional ℝ E] (hσ : σ.IsNondegenerate)
    (hE : Module.finrank ℝ E = 2) :
    hσ.orientation hE = Manifold.Orientation.ofTopForm hE σ.val (σ.isSmoothForm.of_le zero_le)
      ((isNondegenerate_iff_forall_ne_zero_of_finrank_eq_two hE).1 hσ) := by
  refine Manifold.Orientation.ext fun x ↦ ?_
  -- `TangentSpace I x` is the model space `E` by definition
  have hx : Module.finrank ℝ (TangentSpace I x) = 2 := hE
  -- Both tangent orientations at `x` are the orientation of a basis `b` positive for `σ_x`.
  let b := (Module.finBasisOfFinrankEq ℝ (TangentSpace I x) hx).adjustToOrientation
    ((hσ.orientation hE).orientationAt x)
  have hb : b.orientation = (hσ.orientation hE).orientationAt x :=
    Module.Basis.orientation_adjustToOrientation _ _
  have hpos : 0 < σ.val x b := by
    rw [orientationAt_orientation] at hb
    have h : 0 < hσ.symplecticFormAt x (b 0) (b 1) :=
      (SymplecticForm.basis_orientation_eq_orientation_iff hx b).mp hb
    rw [show (⇑b : Fin 2 → TangentSpace I x) = ![b 0, b 1] from (FinVec.etaExpand_eq _).symm]
    simpa only [symplecticFormAt_apply, SmoothBundleForm.eval₂_apply] using h
  rw [← hb, Manifold.Orientation.orientation_eq_orientationAt_ofTopForm_iff]
  exact hpos

/-- **Rescaling an area form by a negative constant.** On a two-dimensional manifold, the
symplectic orientation of `c σ`, `c < 0`, is the opposite of the symplectic orientation of
`σ`. -/
theorem IsNondegenerate.orientation_smul_of_neg [FiniteDimensional ℝ E] (hσ : σ.IsNondegenerate)
    (hE : Module.finrank ℝ E = 2) {c : ℝ} (hc : c < 0) :
    (hσ.smul c hc.ne).orientation hE = -hσ.orientation hE := by
  rw [orientation_eq_ofTopForm, orientation_eq_ofTopForm]
  exact Manifold.Orientation.ofTopForm_eq_neg_of_eq_smul _ _ _ _ _ (c := fun _ ↦ c) (fun _ ↦ hc)
    fun _ ↦ by rw [Submodule.coe_smul, Pi.smul_apply]

/-- **Maps intertwining a tamed structure on a surface.** A linear map
`T : T_x M → T_y M` intertwining an almost complex structure `J` tamed by `σ`, for instance
the derivative of a holomorphic map, pulls `σ` at `y` back to a nonnegative multiple of `σ`
at `x`. -/
theorem Tames.exists_nonneg_eval₂_map_eq_mul {J : SmoothAlmostComplexStructure I M}
    (h : σ.Tames J) (hE : Module.finrank ℝ E = 2) {x y : M}
    (T : TangentSpace I x →L[ℝ] TangentSpace I y) (hT : ∀ u, T (J x u) = J y (T u)) :
    ∃ c, 0 ≤ c ∧ ∀ v v', σ.eval₂ y (T v) (T v') = c * σ.eval₂ x v v' := by
  have hx := tames_iff.1 h x
  have hy := h.eval₂_nonneg y
  simp only [SmoothBundleForm.eval₂_apply] at hx hy ⊢
  have : Nontrivial (TangentSpace I x) := Module.nontrivial_of_finrank_eq_succ (M := E) hE
  obtain ⟨u, hu⟩ := exists_ne (0 : TangentSpace I x)
  have hpos : 0 < σ.val x ![u, J x u] := hx u hu
  refine ⟨σ.val y ![T u, J y (T u)] / σ.val x ![u, J x u], div_nonneg (hy _) hpos.le,
    fun v v' ↦ ?_⟩
  have hpull := (σ.val x).apply_eq_div_smul (by simpa using hE)
    ((σ.val y).compContinuousLinearMap T) hpos.ne' ![v, v']
  have hcomp (v₁ v₂ : TangentSpace I x) : ⇑T ∘ ![v₁, v₂] = ![T v₁, T v₂] := by
    ext i
    fin_cases i <;> simp
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, hcomp, hT,
    smul_eq_mul] at hpull
  rw [hpull, div_mul_eq_mul_div, mul_comm (σ.val x _), ← div_mul_eq_mul_div]

open scoped TauCeti.ComplexManifold in
/-- **Maps of nonnegative Jacobian and taming forms.** Let `σ` be a two-form taming the complex
structure of a Riemann surface. A real-linear map `T` between tangent planes `T_x N` and `T_y N`,
both the plane `ℂ`, of nonnegative determinant sends every pair `(v, v')` with
`σ_x(v, v') > 0` to a pair with `σ_y(T v, T v') ≥ 0`. -/
theorem Tames.eval₂_map_nonneg_of_det_nonneg {N : Type*} [TopologicalSpace N] [ChartedSpace ℂ N]
    [IsManifold 𝓘(ℂ) ∞ N] {σ : SmoothTwoForm 𝓘(ℝ, ℂ) N}
    (hσ : σ.Tames (SmoothAlmostComplexStructure.ofComplexManifold ℂ N)) {x y : N}
    {T : ℂ →L[ℝ] ℂ} (hT : 0 ≤ T.det)
    {v v' : TangentSpace 𝓘(ℝ, ℂ) x} (h : 0 < σ.eval₂ x v v') :
    0 ≤ σ.eval₂ y (T v) (T v') := by
  -- Taming, read on the tangent planes `ℂ`, where the complex structure is multiplication by `i`.
  have hJ' (z : N) (u : ℂ) (hu : u ≠ 0) : 0 < σ.val z ![u, Complex.I • u] := by
    have h := SmoothTwoForm.tames_iff.1 hσ z u hu
    simp only [SmoothAlmostComplexStructure.toEndomorphism_ofComplexManifold_apply] at h
    exact h.trans_eq (SmoothBundleForm.eval₂_apply σ z u _)
  have hJ (z : N) : 0 < σ.val z ![(1 : ℂ), Complex.I] := by
    simpa only [smul_eq_mul, mul_one] using hJ' z 1 one_ne_zero
  exact (ContinuousAlternatingMap.apply_map_nonneg_of_det_nonneg _ _ (hJ x) (hJ y).le hT
    (h.trans_eq (SmoothBundleForm.eval₂_apply σ x v v'))).trans_eq
      (SmoothBundleForm.eval₂_apply σ y _ _).symm

end SmoothTwoForm

/-- **Area forms on oriented surfaces.** Every orientation of a Hausdorff σ-compact
two-dimensional manifold is the symplectic orientation of a symplectic form, a nowhere-vanishing
smooth two-form positive on the positively oriented tangent bases. -/
theorem exists_isSymplectic_orientation_eq_of_finrank_eq_two [FiniteDimensional ℝ E] [T2Space M]
    [SigmaCompactSpace M] (hE : Module.finrank ℝ E = 2) (o : Manifold.Orientation I M (Fin 2)) :
    ∃ (σ : SmoothTwoForm I M) (hσ : σ.IsSymplectic), hσ.isNondegenerate.orientation hE = o := by
  obtain ⟨σ, h0, hσo⟩ := Manifold.Orientation.exists_ofTopForm_eq hE o
  have hσ : SmoothTwoForm.IsSymplectic σ :=
    (SmoothTwoForm.isSymplectic_iff_forall_ne_zero_of_finrank_eq_two hE).2 h0
  exact ⟨σ, hσ, (hσ.isNondegenerate.orientation_eq_ofTopForm hE).trans hσo⟩

/-- **Orientable surfaces are the symplectic surfaces.** A Hausdorff σ-compact two-dimensional
manifold is orientable exactly when it carries a symplectic form. -/
theorem orientable_iff_exists_isSymplectic_of_finrank_eq_two [FiniteDimensional ℝ E] [T2Space M]
    [SigmaCompactSpace M] (hE : Module.finrank ℝ E = 2) :
    Orientable I M ↔ ∃ σ : SmoothTwoForm I M, σ.IsSymplectic := by
  refine ⟨fun ⟨⟨o⟩⟩ ↦ ?_, fun ⟨σ, hσ⟩ ↦ ⟨⟨hσ.isNondegenerate.orientation rfl⟩⟩⟩
  obtain ⟨σ, hσ, -⟩ := exists_isSymplectic_orientation_eq_of_finrank_eq_two hE
    (o.reindex (finCongr hE))
  exact ⟨σ, hσ⟩

namespace SmoothAlmostComplexStructure

/-- On a finite-dimensional real manifold of dimension at most two, every smooth almost complex
structure has vanishing Nijenhuis tensor. -/
theorem nijenhuis_eq_zero_of_finrank_le_two [FiniteDimensional ℝ E]
    (J : SmoothAlmostComplexStructure I M) (hE : Module.finrank ℝ E ≤ 2) :
    J.nijenhuis = 0 := by
  ext x v w
  have hB : (J.nijenhuis x).toLinearMap₁₂ = 0 :=
    (J.almostComplexStructureAt x).bilin_eq_zero_of_finrank_le_two
      (hE : Module.finrank ℝ (TangentSpace I x) ≤ 2) (fun u ↦ J.nijenhuis_self u) (by simp)
  exact LinearMap.congr_fun₂ hB v w

/-- **Every almost complex structure on a surface has vanishing Nijenhuis tensor.** -/
theorem nijenhuis_eq_zero_of_finrank_eq_two [FiniteDimensional ℝ E]
    (J : SmoothAlmostComplexStructure I M) (hE : Module.finrank ℝ E = 2) :
    J.nijenhuis = 0 :=
  J.nijenhuis_eq_zero_of_finrank_le_two hE.le

end SmoothAlmostComplexStructure

end TauCeti
