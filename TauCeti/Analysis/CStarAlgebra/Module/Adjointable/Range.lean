/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Module.Adjointable.Order
public import TauCeti.Analysis.CStarAlgebra.Module.Orthogonal

import TauCeti.Analysis.CStarAlgebra.Module.Action

/-!
# Kernels and ranges of adjointable operators

For an adjointable operator `T : E → F` between Hilbert C⋆-modules, this file bundles the kernel
and the range of `T` as C⋆-submodules and relates them through orthogonal complements and the
modulus `|T| = √(T* T)`:

* `ker T = (range T*)ᗮ` and `ker T* = (range T)ᗮ`, so `closure (range T*) ≤ (ker T)ᗮ`;
* for complete `E`, the ranges of `T*`, of `T* T` and of `|T|` have the same closure.

These are the first steps of the closed-range theorem and of the polar decomposition of
adjointable operators. Unlike in Hilbert space, `closure (range T*)` can be strictly smaller than
`(ker T)ᗮ`: multiplication by `t` on `C([0, 1])`, as a module over itself, is self-adjoint and
injective, but its range is not dense.

## Main declarations

* `TauCeti.AdjointableMap.kerSubmodule`, `TauCeti.AdjointableMap.rangeSubmodule`: the kernel and
  the range of an adjointable operator as C⋆-submodules.
* `TauCeti.AdjointableMap.kerSubmodule_eq_orthogonal_rangeSubmodule_adjoint`,
  `kerSubmodule_adjoint_eq_orthogonal_rangeSubmodule`: kernels are orthogonal complements of the
  ranges of the adjoints.
* `TauCeti.AdjointableMap.topologicalClosure_rangeSubmodule_adjoint_le_orthogonal_kerSubmodule`:
  `closure (range T*) ≤ (ker T)ᗮ`.
* `TauCeti.AdjointableMap.adjoint_apply_mem_closure_range_adjoint_comp_self`: `T* y` is a limit of
  vectors `T* T x`, through the estimate `‖(1 - T* T (T* T + ε)⁻¹) T*‖ ≤ √ε / 2`.
* `TauCeti.AdjointableMap.topologicalClosure_rangeSubmodule_adjoint_comp_self`,
  `topologicalClosure_rangeSubmodule_abs`: `closure (range (T* T)) = closure (range T*)` and
  `closure (range |T|) = closure (range T*)`.

## References

* E. Christopher Lance, *Hilbert C⋆-Modules: A Toolkit for Operator Algebraists*, Chapter 3.
-/

public section

open Filter Topology

namespace TauCeti

namespace AdjointableMap

variable {A E F : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul A E] [CStarModule A E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul A F] [CStarModule A F]

/-! ### Kernels, ranges and orthogonal complements -/

/-- The kernel of an adjointable operator, as a C⋆-submodule. -/
def kerSubmodule (T : AdjointableMap A E F) : CStarSubmodule A E :=
  let _ := CStarModule.distribSMul A F
  CStarSubmodule.ker T.toContinuousLinearMap.toLinearMap T.map_smul_coeff

/-- The range of an adjointable operator, as a C⋆-submodule. -/
def rangeSubmodule (T : AdjointableMap A E F) : CStarSubmodule A F :=
  CStarSubmodule.range T.toContinuousLinearMap.toLinearMap T.map_smul_coeff

@[simp]
theorem toSubmodule_kerSubmodule (T : AdjointableMap A E F) :
    T.kerSubmodule.toSubmodule = LinearMap.ker T.toContinuousLinearMap.toLinearMap :=
  let _ := CStarModule.distribSMul A F
  CStarSubmodule.toSubmodule_ker _ _

@[simp]
theorem toSubmodule_rangeSubmodule (T : AdjointableMap A E F) :
    T.rangeSubmodule.toSubmodule = LinearMap.range T.toContinuousLinearMap.toLinearMap :=
  CStarSubmodule.toSubmodule_range _ _

@[simp]
theorem mem_kerSubmodule {T : AdjointableMap A E F} {x : E} : x ∈ T.kerSubmodule ↔ T x = 0 :=
  let _ := CStarModule.distribSMul A F
  CStarSubmodule.mem_ker

@[simp]
theorem mem_rangeSubmodule {T : AdjointableMap A E F} {y : F} :
    y ∈ T.rangeSubmodule ↔ y ∈ Set.range T :=
  CStarSubmodule.mem_range

@[simp]
theorem coe_rangeSubmodule (T : AdjointableMap A E F) :
    (T.rangeSubmodule : Set F) = Set.range T :=
  Set.ext fun _ ↦ mem_rangeSubmodule

/-- The kernel of `T` is the orthogonal complement of the range of `T*`. -/
theorem kerSubmodule_eq_orthogonal_rangeSubmodule_adjoint (T : AdjointableMap A E F) :
    T.kerSubmodule = T.adjoint.rangeSubmodule.orthogonal := by
  ext x
  simp only [mem_kerSubmodule, CStarSubmodule.mem_orthogonal, mem_rangeSubmodule,
    Set.forall_mem_range, adjoint_inner_left]
  refine ⟨fun hx y ↦ by rw [hx, CStarModule.inner_zero_right], fun h ↦ ?_⟩
  rw [← CStarModule.inner_self (A := A)]
  exact h (T x)

/-- The kernel of `T*` is the orthogonal complement of the range of `T`. -/
theorem kerSubmodule_adjoint_eq_orthogonal_rangeSubmodule (T : AdjointableMap A E F) :
    T.adjoint.kerSubmodule = T.rangeSubmodule.orthogonal := by
  rw [kerSubmodule_eq_orthogonal_rangeSubmodule_adjoint, adjoint_adjoint]

variable [StarOrderedRing A] in
/-- The closure of the range of `T*` lies in the orthogonal complement of the kernel of `T`. -/
theorem topologicalClosure_rangeSubmodule_adjoint_le_orthogonal_kerSubmodule
    (T : AdjointableMap A E F) :
    T.adjoint.rangeSubmodule.topologicalClosure ≤ T.kerSubmodule.orthogonal := by
  rw [kerSubmodule_eq_orthogonal_rangeSubmodule_adjoint]
  exact CStarSubmodule.topologicalClosure_le_orthogonal_orthogonal _

/-- The kernel of `T* T` is the kernel of `T`. -/
@[simp]
theorem kerSubmodule_adjoint_comp_self (T : AdjointableMap A E F) :
    (T.adjoint.comp T).kerSubmodule = T.kerSubmodule := by
  ext x
  simp only [mem_kerSubmodule, comp_apply]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, map_zero]⟩
  rw [← CStarModule.inner_self (A := A), ← adjoint_inner_right, h,
    CStarModule.inner_zero_right]

/-! ### Closures of the ranges of `T*`, `T* T` and `|T|` -/

section Closure

variable [StarOrderedRing A] [CompleteSpace E]

private theorem continuousOn_inv_add (a : AdjointableMap A E E) (ha : 0 ≤ a) {ε : ℝ}
    (hε : 0 < ε) : ContinuousOn (fun t : ℝ ↦ (t + ε)⁻¹) (spectrum ℝ a) :=
  (continuousOn_id.add continuousOn_const).inv₀ fun _ ht ↦
    (add_pos_of_nonneg_of_pos (spectrum_nonneg_of_nonneg ha ht) hε).ne'

/-- **Approximating `T*` by `T* T`.** For `ε > 0`, the operator
`T* T (T* T + ε)⁻¹ T*`, which factors through `T* T`, is within `√ε / 2` of `T*`; here
`(T* T + ε)⁻¹` is the continuous functional calculus of `t ↦ (t + ε)⁻¹` at `T* T`. -/
theorem norm_adjoint_sub_adjoint_comp_self_mul_cfc_inv_add_comp_adjoint_le
    (T : AdjointableMap A E F) {ε : ℝ} (hε : 0 < ε) :
    ‖T.adjoint - (T.adjoint.comp T * cfc (fun t : ℝ ↦ (t + ε)⁻¹) (T.adjoint.comp T)).comp
      T.adjoint‖ ≤ √ε / 2 := by
  set a := T.adjoint.comp T with ha_def
  have ha : 0 ≤ a := adjoint_comp_self_nonneg T
  have hcont := continuousOn_inv_add a ha hε
  -- `D = 1 - a (a + ε)⁻¹` is the functional calculus of `t ↦ ε (t + ε)⁻¹`.
  set D : AdjointableMap A E E := 1 - a * cfc (fun t : ℝ ↦ (t + ε)⁻¹) a with hD_def
  have hD : D = cfc (fun t : ℝ ↦ 1 - t * (t + ε)⁻¹) a := by
    rw [hD_def, cfc_sub (fun _ : ℝ ↦ (1 : ℝ)) (fun t : ℝ ↦ t * (t + ε)⁻¹) a continuousOn_const
      (continuousOn_id.mul hcont), cfc_const_one ℝ a,
      cfc_mul (fun t : ℝ ↦ t) (fun t : ℝ ↦ (t + ε)⁻¹) a continuousOn_id hcont, cfc_id' ℝ a]
  have hDsa : IsSelfAdjoint D := by rw [hD]; exact IsSelfAdjoint.cfc
  have hleft : T.adjoint - (a * cfc (fun t : ℝ ↦ (t + ε)⁻¹) a).comp T.adjoint =
      D.comp T.adjoint := by
    rw [hD_def, sub_comp, one_def, id_comp]
  rw [hleft, ← sq_le_sq₀ (norm_nonneg _) (by positivity), ← norm_self_comp_adjoint,
    div_pow, Real.sq_sqrt hε.le, adjoint_comp, adjoint_adjoint]
  -- `D T* T D` is the functional calculus of `t ↦ t (1 - t (t + ε)⁻¹)²`.
  have hDaD : (D.comp T.adjoint).comp (T.comp D.adjoint) =
      cfc (fun t : ℝ ↦ (1 - t * (t + ε)⁻¹) * t * (1 - t * (t + ε)⁻¹)) a := by
    have hDstar : D.adjoint = D := hDsa.star_eq
    rw [hDstar, comp_assoc, ← comp_assoc T.adjoint, ← ha_def]
    have hcont' : ContinuousOn (fun t : ℝ ↦ 1 - t * (t + ε)⁻¹) (spectrum ℝ a) :=
      continuousOn_const.sub (continuousOn_id.mul hcont)
    rw [cfc_mul (fun t : ℝ ↦ (1 - t * (t + ε)⁻¹) * t) (fun t : ℝ ↦ 1 - t * (t + ε)⁻¹) a
      (hcont'.mul continuousOn_id) hcont',
      cfc_mul (fun t : ℝ ↦ 1 - t * (t + ε)⁻¹) (fun t : ℝ ↦ t) a hcont' continuousOn_id,
      cfc_id' ℝ a, ← hD]
    simp only [mul_def, comp_assoc]
  rw [hDaD]
  refine norm_cfc_le (by positivity) fun t ht ↦ ?_
  have ht0 : 0 ≤ t := spectrum_nonneg_of_nonneg ha ht
  have : 0 < t + ε := by linarith
  rw [Real.norm_eq_abs, abs_le]
  have key : (1 - t * (t + ε)⁻¹) * t * (1 - t * (t + ε)⁻¹) = ε ^ 2 * t / (t + ε) ^ 2 := by
    field_simp
    ring
  rw [key]
  constructor
  · have : 0 ≤ ε ^ 2 * t / (t + ε) ^ 2 := by positivity
    have : 0 ≤ ε / 2 ^ 2 := by positivity
    linarith
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg (t - ε), mul_pos hε hε]

/-- Every vector `T* y` is a limit of vectors `T* T x`. -/
theorem adjoint_apply_mem_closure_range_adjoint_comp_self (T : AdjointableMap A E F) (y : F) :
    T.adjoint y ∈ closure (Set.range (T.adjoint.comp T)) := by
  set a := T.adjoint.comp T
  set R : ℝ → AdjointableMap A E E := fun ε ↦ cfc (fun t : ℝ ↦ (t + ε)⁻¹) a
  refine mem_closure_of_tendsto (f := fun ε ↦ a (R ε (T.adjoint y))) (b := 𝓝[>] (0 : ℝ))
    ?_ (Eventually.of_forall fun ε ↦ ⟨_, rfl⟩)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun ε : ℝ ↦ √ε / 2 * ‖y‖) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous fun ε : ℝ ↦ √ε / 2 * ‖y‖ := by fun_prop
    have := hc.tendsto 0
    rw [Real.sqrt_zero, zero_div, zero_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  rw [norm_sub_rev]
  calc ‖T.adjoint y - a (R ε (T.adjoint y))‖
      = ‖(T.adjoint - (a * R ε).comp T.adjoint) y‖ := by simp [mul_def]
    _ ≤ ‖T.adjoint - (a * R ε).comp T.adjoint‖ * ‖y‖ := le_opNorm _ _
    _ ≤ √ε / 2 * ‖y‖ := by
        gcongr
        exact norm_adjoint_sub_adjoint_comp_self_mul_cfc_inv_add_comp_adjoint_le T hε

/-- The ranges of `T* T` and of `T*` have the same closure. -/
theorem topologicalClosure_rangeSubmodule_adjoint_comp_self (T : AdjointableMap A E F) :
    (T.adjoint.comp T).rangeSubmodule.topologicalClosure =
      T.adjoint.rangeSubmodule.topologicalClosure := by
  refine le_antisymm (CStarSubmodule.topologicalClosure_mono ?_)
    (CStarSubmodule.topologicalClosure_minimal ?_ (CStarSubmodule.isClosed_topologicalClosure _))
  · intro y hy
    obtain ⟨x, rfl⟩ := mem_rangeSubmodule.1 hy
    exact mem_rangeSubmodule.2 ⟨T x, (comp_apply _ _ _).symm⟩
  · intro z hz
    obtain ⟨y, rfl⟩ := mem_rangeSubmodule.1 hz
    rw [← SetLike.mem_coe, CStarSubmodule.coe_topologicalClosure, coe_rangeSubmodule]
    exact adjoint_apply_mem_closure_range_adjoint_comp_self T y

/-- The ranges of the modulus `|T|` and of `T*` have the same closure. -/
theorem topologicalClosure_rangeSubmodule_abs (T : AdjointableMap A E F) :
    T.abs.rangeSubmodule.topologicalClosure = T.adjoint.rangeSubmodule.topologicalClosure := by
  have h := topologicalClosure_rangeSubmodule_adjoint_comp_self T.abs
  have hs : T.abs.adjoint = T.abs := (isSelfAdjoint_abs T).star_eq
  rw [hs, ← mul_def, abs_mul_abs] at h
  rw [← h, topologicalClosure_rangeSubmodule_adjoint_comp_self]

end Closure

end AdjointableMap

end TauCeti
