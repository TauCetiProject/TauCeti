/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Basic
public import TauCeti.Analysis.PDE.HeatKernel.Semigroup
public import TauCeti.Analysis.PDE.Incompressible.LerayProjection.Basic
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
public import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreserving.AffineIsometry
public import TauCeti.MeasureTheory.Function.Lp.Dilation
import TauCeti.Analysis.PDE.Incompressible.Convolution
import TauCeti.Analysis.PDE.Incompressible.Symmetry
import TauCeti.Analysis.Sobolev.WeakDeriv.TranslationInvariant
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# The Leray projection commutes with symmetries, convolutions and derivatives

Let `μ` be an additive Haar measure on a finite-dimensional real inner product space `E`. The
Leray projection `ℙ` on `L²(μ; E)` (`TauCeti.lerayProjection`) is the orthogonal projection onto
the solenoidal fields `L²_σ`, so it commutes with every linear isometric equivalence of `L²` that
maps `L²_σ` onto itself (`TauCeti.lerayProjection_map_of_mem_solenoidalLp_iff`). Examples are the
translations, the rigid motions `u ↦ L ∘ u ∘ g⁻¹` of vector fields, where `L` is the linear part
of the affine isometry `g`, and the dilations.

Commutation with translations alone has two further consequences. Averaging over translates, `ℙ`
commutes with convolution by every scalar kernel, in particular with the heat semigroup:
`ℙ e^{tΔ} = e^{tΔ} ℙ`. And `ℙ` commutes with weak derivatives: if `u ∈ L²` has weak derivative
`u' ∈ L²` in the direction `v`, then `ℙu` has weak derivative `ℙu'`. So `ℙ` maps `H¹` fields to
`H¹` fields, and since it is a contraction of `L²`, it does not increase the Dirichlet energy
`∫ ‖∇u‖²`.

## Main declarations

* `TauCeti.lerayProjection_map_of_mem_solenoidalLp_iff`: `ℙ` commutes with the linear isometric
  equivalences of `L²` that preserve and reflect solenoidality.
* `TauCeti.lerayProjection_translateLp`, `TauCeti.lerayProjection_rigidMotionₗᵢ` and
  `TauCeti.lerayProjection_dilateLp`: commutation with translations, rigid motions and dilations.
* `TauCeti.lerayProjection_convolutionLp` and `TauCeti.lerayProjection_heatSemigroup`:
  commutation with convolutions and with the heat semigroup.
* `TauCeti.HasWeakLineDerivOn.lerayProjection`: commutation with weak derivatives.
* `TauCeti.HasWeakFDerivOn.exists_lerayProjection` and
  `TauCeti.HasWeakFDerivOn.integral_sq_hilbertSchmidtNorm_lerayProjection_le`: the projection of
  an `H¹` field is an `H¹` field, with no larger Dirichlet energy.

## References

* T. Tao, *254A, Notes 1: Local well-posedness of the Navier–Stokes equations*, 2018.
* W. S. Ozanski, B. C. Pooley, *Leray's fundamental work on the Navier–Stokes equations: a
  modern review of Sur le mouvement d'un liquide visqueux emplissant l'espace*,
  arXiv:1708.09787, §2.1.
-/

public section

namespace TauCeti

open MeasureTheory TopologicalSpace
open scoped ENNReal NNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E]

/-- **The Leray projection commutes with the symmetries of the solenoidal fields:** a linear
isometric equivalence `T` of `L²(μ; E)` such that `T v` is solenoidal exactly when `v` is
satisfies `ℙ (T u) = T (ℙ u)`. -/
theorem lerayProjection_map_of_mem_solenoidalLp_iff [OpensMeasurableSpace E] {μ : Measure E}
    [IsFiniteMeasureOnCompacts μ] (T : Lp E 2 μ ≃ₗᵢ[ℝ] Lp E 2 μ)
    (hT : ∀ v, T v ∈ solenoidalLp E 2 μ ↔ v ∈ solenoidalLp E 2 μ) (u : Lp E 2 μ) :
    lerayProjection μ (T u) = T (lerayProjection μ u) := by
  rw [lerayProjection_eq_iff ((hT _).2 (lerayProjection_apply_mem u)), ← map_sub,
    ← orthogonal_solenoidalLp_two, Submodule.mem_orthogonal]
  intro v hv
  -- Orthogonality to `v` is orthogonality of `u - ℙu` to the solenoidal field `T⁻¹ v`.
  have hv' : T.symm v ∈ (solenoidalLp E 2 μ).toSubmodule :=
    (ClosedSubmodule.mem_toSubmodule_iff _ _).2 ((hT _).1 (by simpa using hv))
  rw [← T.symm.inner_map_map, T.symm_apply_apply, lerayProjection_def]
  exact Submodule.sub_starProjection_mem_orthogonal u _ hv'

variable [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-! ### Symmetries -/

/-- **The Leray projection commutes with translations.** -/
theorem lerayProjection_translateLp (a : E) (u : Lp E 2 μ) :
    lerayProjection μ (μ.translateLp 2 a u) = μ.translateLp 2 a (lerayProjection μ u) :=
  lerayProjection_map_of_mem_solenoidalLp_iff _ (fun _ ↦ translateLp_mem_solenoidalLp_iff) u

/-- **The Leray projection commutes with rigid motions.** Let `g` be an affine isometry of `E`
with linear part `L`. The Leray projection of the moved field `x ↦ L (u (g⁻¹ x))` is the moved
field of `ℙu`. For linear `g` this is the equivariance of `ℙ` under orthogonal changes of
variables. -/
theorem lerayProjection_rigidMotionₗᵢ (g : E ≃ᵃⁱ[ℝ] E) (u : Lp E 2 μ) :
    lerayProjection μ (Lp.rigidMotionₗᵢ μ 2 g.linearIsometryEquiv g.symm u) =
      Lp.rigidMotionₗᵢ μ 2 g.linearIsometryEquiv g.symm (lerayProjection μ u) :=
  lerayProjection_map_of_mem_solenoidalLp_iff _ (fun _ ↦ rigidMotionₗᵢ_mem_solenoidalLp_iff) u

/-- **The Leray projection commutes with dilations.** -/
theorem lerayProjection_dilateLp {r : ℝ} (hr : 0 < r) (u : Lp E 2 μ) :
    lerayProjection μ (μ.dilateLp ℝ 2 r hr u) = μ.dilateLp ℝ 2 r hr (lerayProjection μ u) :=
  lerayProjection_map_of_mem_solenoidalLp_iff _ (fun _ ↦ dilateLp_mem_solenoidalLp_iff hr) u

/-! ### Convolutions, the heat semigroup and weak derivatives -/

/-- **The Leray projection commutes with convolution by a scalar kernel:** `ℙ(k ⋆ u) = k ⋆ ℙu`.
The kernel is unrestricted because `TauCeti.convolutionLp` is zero for a non-integrable kernel. -/
theorem lerayProjection_convolutionLp (k : E → ℝ) (u : Lp E 2 μ) :
    lerayProjection μ (convolutionLp ENNReal.ofNat_ne_top k μ u) =
      convolutionLp ENNReal.ofNat_ne_top k μ (lerayProjection μ u) :=
  (lerayProjection μ).map_convolutionLp lerayProjection_translateLp _ _ k u

/-- **The Leray projection commutes with the heat semigroup:** `ℙ e^{tΔ} = e^{tΔ} ℙ`. -/
theorem lerayProjection_heatSemigroup (t : ℝ≥0) (u : Lp E 2 (volume : Measure E)) :
    lerayProjection volume (heatSemigroup ENNReal.ofNat_ne_top t u) =
      heatSemigroup ENNReal.ofNat_ne_top t (lerayProjection volume u) := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  · rw [heatSemigroup_apply _ ht, lerayProjection_convolutionLp]

/-- **The Leray projection commutes with weak derivatives:** if `u ∈ L²` has weak derivative
`u' ∈ L²` in the direction `v` on the whole space, then `ℙu` has weak derivative `ℙu'`. -/
theorem HasWeakLineDerivOn.lerayProjection {u u' : Lp E 2 μ} {v : E}
    (h : HasWeakLineDerivOn μ ⊤ u u' v) :
    HasWeakLineDerivOn μ ⊤ (TauCeti.lerayProjection μ u) (TauCeti.lerayProjection μ u') v :=
  h.map_of_translateLp _ lerayProjection_translateLp ENNReal.ofNat_ne_top ENNReal.ofNat_ne_top

/-- **The Leray projection maps `H¹` to `H¹`:** if `u ∈ L²` has weak derivative `D ∈ L²` on the
whole space, then `ℙu` has a weak derivative `D' ∈ L²`, with `D' w = ℙ (D w)` for every direction
`w`. Its Hilbert–Schmidt norm is bounded in
`TauCeti.HasWeakFDerivOn.integral_sq_hilbertSchmidtNorm_lerayProjection_le`. -/
theorem HasWeakFDerivOn.exists_lerayProjection {u : Lp E 2 μ} {D : Lp (E →L[ℝ] E) 2 μ}
    (h : HasWeakFDerivOn μ ⊤ u D) :
    ∃ D' : Lp (E →L[ℝ] E) 2 μ, HasWeakFDerivOn μ ⊤ (TauCeti.lerayProjection μ u) D' ∧
      ∀ w, (ContinuousLinearMap.apply ℝ E w).compLpL 2 μ D' =
        TauCeti.lerayProjection μ ((ContinuousLinearMap.apply ℝ E w).compLpL 2 μ D) :=
  h.exists_map_of_translateLp _ lerayProjection_translateLp ENNReal.ofNat_ne_top
    ENNReal.ofNat_ne_top

/-- **The Leray projection does not increase the gradient energy:** if `u ∈ L²` has weak derivative
`D ∈ L²` on the whole space and `D'` is the weak derivative of `ℙu`, then
`∫ ‖D'‖² ≤ ∫ ‖D‖²` in the Hilbert–Schmidt norm. -/
theorem HasWeakFDerivOn.integral_sq_hilbertSchmidtNorm_lerayProjection_le {u : Lp E 2 μ}
    {D : Lp (E →L[ℝ] E) 2 μ} {D' : E → E →L[ℝ] E} (h : HasWeakFDerivOn μ ⊤ u D)
    (h' : HasWeakFDerivOn μ ⊤ (TauCeti.lerayProjection μ u) D') :
    ∫ x, (D' x).hilbertSchmidtNorm ^ 2 ∂μ ≤ ∫ x, (D x).hilbertSchmidtNorm ^ 2 ∂μ := by
  -- For `V ∈ L²` the energy is the sum of the squared norms of the directional derivatives.
  have key (V : Lp (E →L[ℝ] E) 2 μ) : ∫ x, (V x).hilbertSchmidtNorm ^ 2 ∂μ =
      ∑ i, ‖(ContinuousLinearMap.apply ℝ E (stdOrthonormalBasis ℝ E i)).compLpL 2 μ V‖ ^ 2 := by
    simp_rw [ContinuousLinearMap.sq_hilbertSchmidtNorm_eq_sum _ (stdOrthonormalBasis ℝ E),
      ← Lp.integral_norm_sq_eq_norm_sq]
    rw [← integral_finsetSum _ fun i _ ↦ (Lp.memLp _).integrable_norm_pow two_ne_zero]
    refine integral_congr_ae ?_
    filter_upwards [ae_all_iff.2 fun i ↦ (ContinuousLinearMap.apply ℝ E
      (stdOrthonormalBasis ℝ E i)).coeFn_compLpL V] with x hx
    simp only [hx, ContinuousLinearMap.apply_apply]
  obtain ⟨V, hV, hVw⟩ := h.exists_lerayProjection
  have hD' : (fun x ↦ (D' x).hilbertSchmidtNorm ^ 2) =ᵐ[μ]
      fun x ↦ (V x).hilbertSchmidtNorm ^ 2 := by
    have hae : D' =ᵐ[μ] V := by simpa using h'.ae_eq hV
    filter_upwards [hae] with x hx
    rw [hx]
  rw [integral_congr_ae hD', key V, key D]
  gcongr with i
  rw [hVw]
  exact norm_lerayProjection_apply_le _

end TauCeti
