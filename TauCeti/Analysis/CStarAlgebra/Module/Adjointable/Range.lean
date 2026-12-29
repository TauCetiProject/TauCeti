/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Module.Action
public import TauCeti.Analysis.CStarAlgebra.Module.Adjointable.Order
public import TauCeti.Analysis.CStarAlgebra.Module.Orthogonal

/-!
# Kernels and ranges of adjointable operators

For an adjointable operator `T : E → F` between Hilbert C⋆-modules, this file bundles the kernel
and the range of `T` as C⋆-submodules and relates them through orthogonal complements and the
modulus `|T| = √(T* T)`:

* `ker T = (range T*)ᗮ` and `ker T* = (range T)ᗮ`, so `closure (range T*) ≤ (ker T)ᗮ`;
* for complete `E`, the ranges of `T*`, of `T* T` and of `|T|` have the same closure;
* for complete `E` and `F`, `T` is surjective if and only if `T T*` is invertible, if and only if
  `T` has an adjointable right inverse.

The surjectivity criterion rests on the open mapping theorem, which makes `T*` and then `T T*`
bounded below, and on the fact that a bounded-below normal operator is invertible.

These are the first steps of the closed-range theorem and of the polar decomposition of
adjointable operators. Unlike in Hilbert space, `closure (range T*)` can be strictly smaller than
`(ker T)ᗮ`: multiplication by `t` on `C([0, 1])`, as a module over itself, is self-adjoint and
injective, but its range is not dense.

## Main declarations

* `TauCeti.AdjointableMap.kerSubmodule`, `TauCeti.AdjointableMap.rangeSubmodule`: the kernel and
  the range of an adjointable operator as C⋆-submodules.
* `TauCeti.AdjointableMap.codRestrict`, `TauCeti.AdjointableMap.rangeRestrict`: restrict the
  codomain to a C⋆-submodule containing the image or to the range itself.
* `TauCeti.AdjointableMap.completeSpace_rangeSubmodule_of_isIdempotentElem`: the range of an
  adjointable idempotent on a complete module is complete.
* `TauCeti.AdjointableMap.instModuleRangeSubmodule`,
  `TauCeti.AdjointableMap.instModuleFiniteRangeSubmodule`: over a unital coefficient ring `A`, the
  range is an `A`-module, finitely generated if the domain is.
* `TauCeti.AdjointableMap.kerSubmodule_eq_orthogonal_rangeSubmodule_adjoint`,
  `kerSubmodule_adjoint_eq_orthogonal_rangeSubmodule`,
  `kerSubmodule_eq_orthogonal_topologicalClosure_rangeSubmodule_adjoint`: kernels are orthogonal
  complements of the ranges of the adjoints and of their closures.
* `TauCeti.AdjointableMap.topologicalClosure_rangeSubmodule_adjoint_le_orthogonal_kerSubmodule`:
  `closure (range T*) ≤ (ker T)ᗮ`.
* `TauCeti.AdjointableMap.adjoint_apply_mem_closure_range_adjoint_comp_self`: `T* y` is a limit of
  vectors `T* T x`, through the estimate `‖(1 - T* T (T* T + ε)⁻¹) T*‖ ≤ √ε / 2`.
* `TauCeti.AdjointableMap.topologicalClosure_rangeSubmodule_adjoint_comp_self`,
  `topologicalClosure_rangeSubmodule_abs`: `closure (range (T* T)) = closure (range T*)` and
  `closure (range |T|) = closure (range T*)`; in particular `|T|` has dense range exactly when `T*`
  does (`denseRange_abs_iff`).
* `TauCeti.AdjointableMap.denseRange_codRestrict_abs`: `|T|` has dense range in
  `closure (range T*)`.
* `TauCeti.AdjointableMap.isUnit_iff_exists_antilipschitzWith`: a normal adjointable operator is
  invertible if and only if it is bounded below.
* `TauCeti.AdjointableMap.exists_antilipschitzWith_adjoint_of_surjective`,
  `antilipschitzWith_adjoint_comp_self`: the adjoint of a surjective map is bounded below, and
  `T* T` is bounded below whenever `T` is.
* `TauCeti.AdjointableMap.isStrictlyPositive_self_comp_adjoint_iff_surjective`,
  `surjective_iff_exists_comp_eq_id`: `T` is surjective if and only if `T T*` is strictly
  positive, if and only if `T` has an adjointable right inverse.

## References

* E. Christopher Lance, *Hilbert C⋆-Modules: A Toolkit for Operator Algebraists*, Chapter 3.
-/

public section

open Filter Topology

namespace TauCeti

namespace AdjointableMap

section Algebraic

variable {A E F : Type*} [NonUnitalRing A] [StarRing A] [Module ℂ A] [StarModule ℂ A]
  [PartialOrder A] [Norm A]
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

/-- Restrict the codomain to any C⋆-submodule containing the image. Its inclusion need
not be adjointable. -/
noncomputable def codRestrict (T : AdjointableMap A E F) (P : CStarSubmodule A F)
    (h : ∀ x, T x ∈ P) : AdjointableMap A E P where
  toContinuousLinearMap := T.toContinuousLinearMap.codRestrict P.toSubmodule h
  adjoint' := T.adjoint.toContinuousLinearMap.comp P.subtypeL
  inner_map_eq' x y := by
    rw [CStarSubmodule.inner_coe, ContinuousLinearMap.comp_apply, CStarSubmodule.subtypeL_apply,
      toContinuousLinearMap_apply, adjoint_inner_right]
    -- Coercing the codomain restriction forgets the membership proof.
    rfl

/-- Forgetting adjointability commutes with codomain restriction. -/
@[simp]
theorem toContinuousLinearMap_codRestrict (T : AdjointableMap A E F) (P : CStarSubmodule A F)
    (h : ∀ x, T x ∈ P) :
    (T.codRestrict P h).toContinuousLinearMap =
      T.toContinuousLinearMap.codRestrict P.toSubmodule h := (rfl)

@[simp]
theorem coe_codRestrict_apply (T : AdjointableMap A E F) (P : CStarSubmodule A F)
    (h : ∀ x, T x ∈ P) (x : E) : (T.codRestrict P h x : F) = T x := (rfl)

@[simp]
theorem adjoint_codRestrict_apply (T : AdjointableMap A E F) (P : CStarSubmodule A F)
    (h : ∀ x, T x ∈ P) (y : P) : (T.codRestrict P h).adjoint y = T.adjoint y := by
  rw [codRestrict, adjoint_mk_apply, ContinuousLinearMap.comp_apply,
    CStarSubmodule.subtypeL_apply, toContinuousLinearMap_apply]

/-- Restrict the codomain to the range, which need not be closed. -/
noncomputable def rangeRestrict (T : AdjointableMap A E F) :
    AdjointableMap A E T.rangeSubmodule :=
  T.codRestrict T.rangeSubmodule fun x ↦ mem_rangeSubmodule.mpr (Set.mem_range_self x)

@[simp]
theorem coe_rangeRestrict_apply (T : AdjointableMap A E F) (x : E) :
    (T.rangeRestrict x : F) = T x := T.coe_codRestrict_apply _ _ x

@[simp]
theorem adjoint_rangeRestrict_apply (T : AdjointableMap A E F) (y : T.rangeSubmodule) :
    T.rangeRestrict.adjoint y = T.adjoint y :=
  T.adjoint_codRestrict_apply _ _ y

theorem surjective_rangeRestrict (T : AdjointableMap A E F) :
    Function.Surjective T.rangeRestrict := by
  rw [rangeRestrict, ← coe_toContinuousLinearMap, toContinuousLinearMap_codRestrict,
    ContinuousLinearMap.coe_codRestrict, Set.surjective_codRestrict, coe_toContinuousLinearMap,
    CStarSubmodule.coe_toSubmodule, coe_rangeSubmodule]

/-- The range of an adjointable idempotent on a complete Hilbert C⋆-module is complete. -/
theorem completeSpace_rangeSubmodule_of_isIdempotentElem [CompleteSpace E]
    {P : AdjointableMap A E E} (hP : IsIdempotentElem P) : CompleteSpace P.rangeSubmodule :=
  IsClosed.completeSpace_coe (hs := by
    simpa only [coe_rangeSubmodule] using isClosed_range_of_isIdempotentElem hP)

/-- Over a unital coefficient ring `A`, the range of an adjointable map is an `A`-module. This is
`CStarModule.module`, which is not a global instance; it is registered for ranges only, since an
instance on every C⋆-submodule slows down the search for the coefficient action when `A` is not
unital. -/
noncomputable instance instModuleRangeSubmodule {A E F : Type*} [Ring A] [StarRing A] [Module ℂ A]
    [StarModule ℂ A] [PartialOrder A] [Norm A]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul A E] [CStarModule A E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul A F] [CStarModule A F]
    (T : AdjointableMap A E F) : Module A T.rangeSubmodule :=
  CStarModule.module A T.rangeSubmodule

/-- Over a unital coefficient ring `A`, the range of an adjointable map out of a finitely generated
`A`-module is finitely generated. -/
instance instModuleFiniteRangeSubmodule {A E F : Type*} [Ring A] [StarRing A] [Module ℂ A]
    [StarModule ℂ A] [PartialOrder A] [Norm A]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [Module A E] [CStarModule A E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul A F] [CStarModule A F] [Module.Finite A E]
    (T : AdjointableMap A E F) : Module.Finite A T.rangeSubmodule :=
  .of_surjective T.rangeRestrict.toCoeffLinearMap (by simpa using T.surjective_rangeRestrict)

end Algebraic

variable {A E F : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul A E] [CStarModule A E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul A F] [CStarModule A F]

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
/-- The kernel of `T` is the orthogonal complement of the closure of the range of `T*`. -/
theorem kerSubmodule_eq_orthogonal_topologicalClosure_rangeSubmodule_adjoint
    (T : AdjointableMap A E F) :
    T.kerSubmodule = T.adjoint.rangeSubmodule.topologicalClosure.orthogonal := by
  rw [CStarSubmodule.orthogonal_topologicalClosure,
    kerSubmodule_eq_orthogonal_rangeSubmodule_adjoint]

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

/-- The modulus `|T|` of an adjointable map has dense range if and only if `T*` does. -/
theorem denseRange_abs_iff {T : AdjointableMap A E F} :
    DenseRange T.abs ↔ DenseRange T.adjoint := by
  have h := congrArg ((↑) : CStarSubmodule A E → Set E) (topologicalClosure_rangeSubmodule_abs T)
  simp only [CStarSubmodule.coe_topologicalClosure, coe_rangeSubmodule] at h
  rw [DenseRange, DenseRange, ← dense_closure, h, dense_closure]

/-- The modulus `|T|` takes values in the closure of the range of `T*`. -/
theorem abs_apply_mem_topologicalClosure_rangeSubmodule_adjoint (T : AdjointableMap A E F)
    (x : E) : T.abs x ∈ T.adjoint.rangeSubmodule.topologicalClosure := by
  rw [← topologicalClosure_rangeSubmodule_abs]
  exact CStarSubmodule.le_topologicalClosure _ (mem_rangeSubmodule.2 ⟨x, rfl⟩)

/-- The modulus `|T|`, with codomain restricted to the closure of the range of `T*`, has dense
range. -/
theorem denseRange_codRestrict_abs (T : AdjointableMap A E F) :
    DenseRange
      (T.abs.codRestrict _ (abs_apply_mem_topologicalClosure_rangeSubmodule_adjoint T)) := by
  have h := congrArg ((↑) : CStarSubmodule A E → Set E) (topologicalClosure_rangeSubmodule_abs T)
  rw [CStarSubmodule.coe_topologicalClosure, coe_rangeSubmodule] at h
  rw [DenseRange, Subtype.dense_iff, ← Set.range_comp]
  exact h.symm.subset

end Closure

/-! ### Invertibility and surjectivity -/

section Surjective

variable [StarOrderedRing A]

/-- A normal adjointable operator on a complete Hilbert C⋆-module is invertible if and only if it
is bounded below. Normality cannot be dropped: an isometry that is not surjective is bounded below
but not invertible. -/
theorem isUnit_iff_exists_antilipschitzWith [CompleteSpace E] (T : AdjointableMap A E E)
    [IsStarNormal T] : IsUnit T ↔ ∃ K, AntilipschitzWith K T := by
  refine ⟨fun hT ↦ ⟨‖(↑hT.unit⁻¹ : AdjointableMap A E E)‖₊, ?_⟩, fun ⟨K, hK⟩ ↦ ?_⟩
  · refine T.toContinuousLinearMap.antilipschitz_of_bound fun x ↦ ?_
    calc ‖x‖ = ‖(↑hT.unit⁻¹ : AdjointableMap A E E) (T x)‖ := by
          rw [← mul_apply_eq_comp, IsUnit.val_inv_mul, one_apply_eq_self]
      _ ≤ _ := le_opNorm _ _
  -- If `T` were not invertible, `0` would lie in its spectrum. For `f z = max 0 (1 - 2 ‖z‖ / δ)`
  -- this gives `1 = f 0 ≤ ‖f(T)‖`, while `‖T f(T)‖ ≤ δ / 2`; as `T` is bounded below by `δ`,
  -- the latter forces `‖f(T)‖ ≤ 1 / 2`.
  by_contra hT
  have h0 : (0 : ℂ) ∈ spectrum ℂ T := (spectrum.zero_mem_iff ℂ).mpr hT
  obtain ⟨δ, hδ, hbelow⟩ := antilipschitzWith_iff_exists_mul_le_norm.mp ⟨K, hK⟩
  set f : ℂ → ℂ := fun z ↦ ((max 0 (1 - 2 * ‖z‖ / δ) : ℝ) : ℂ) with hf_def
  have hf : Continuous f := by fun_prop
  have h1 : 1 ≤ ‖cfc f T‖ := by
    simpa [f] using norm_apply_le_norm_cfc f T h0 hf.continuousOn
  have h2 : ‖T * cfc f T‖ ≤ δ / 2 := by
    have hTf : T * cfc f T = cfc (fun z ↦ z * f z) T := by
      rw [cfc_mul (fun z ↦ z) f T continuousOn_id hf.continuousOn, cfc_id' ℂ T]
    rw [hTf]
    refine norm_cfc_le (by positivity) fun z _ ↦ ?_
    rw [norm_mul, hf_def, Complex.norm_real, Real.norm_eq_abs,
      _root_.abs_of_nonneg (le_max_left _ _)]
    rcases le_total ‖z‖ (δ / 2) with hz | hz
    · calc ‖z‖ * max 0 (1 - 2 * ‖z‖ / δ) ≤ ‖z‖ * 1 := by
            gcongr
            refine max_le zero_le_one ?_
            have : 0 ≤ 2 * ‖z‖ / δ := by positivity
            linarith
        _ ≤ δ / 2 := by rwa [mul_one]
    · have : 1 - 2 * ‖z‖ / δ ≤ 0 := by
        rw [sub_nonpos, le_div_iff₀ hδ]
        linarith
      rw [max_eq_left this, mul_zero]
      positivity
  have h3 : ‖cfc f T‖ ≤ 1 / 2 := by
    refine opNorm_le_bound _ (by norm_num) fun x ↦ ?_
    have := (hbelow (cfc f T x)).trans (((T * cfc f T).le_opNorm x).trans'
      (by rw [mul_apply_eq_comp])) |>.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg x))
    nlinarith [norm_nonneg (cfc f T x), norm_nonneg x]
  linarith

/-- If an adjointable map `T` is bounded below with constant `K`, then `T* T` is bounded below with
constant `K²`: `‖x‖² ≤ K² ‖⟪T x, T x⟫_A‖ = K² ‖⟪x, T* T x⟫_A‖ ≤ K² ‖x‖ ‖T* T x‖`. -/
theorem antilipschitzWith_adjoint_comp_self (T : AdjointableMap A E F) {K : NNReal}
    (hK : AntilipschitzWith K T) : AntilipschitzWith (K ^ 2) (T.adjoint.comp T) := by
  refine AddMonoidHomClass.antilipschitz_of_bound _ fun x ↦ ?_
  have : ‖x‖ * ‖x‖ ≤ ((K ^ 2 : NNReal) : ℝ) * ‖T.adjoint.comp T x‖ * ‖x‖ := by
    calc ‖x‖ * ‖x‖ ≤ (K * ‖T x‖) ^ 2 := by
          rw [← sq]
          exact pow_le_pow_left₀ (norm_nonneg x) (hK.le_mul_norm (map_zero T) x) 2
      _ = (K ^ 2 : NNReal) * ‖inner A x (T.adjoint.comp T x)‖ := by
          rw [mul_pow, CStarModule.norm_sq_eq A, comp_apply, adjoint_inner_right, NNReal.coe_pow]
      _ ≤ (K ^ 2 : NNReal) * (‖x‖ * ‖T.adjoint.comp T x‖) := by
          gcongr
          exact CStarModule.norm_inner_le E
      _ = (K ^ 2 : NNReal) * ‖T.adjoint.comp T x‖ * ‖x‖ := by ring
  nlinarith [mul_nonneg (K ^ 2 : NNReal).coe_nonneg (norm_nonneg (T.adjoint.comp T x))]

/-- The adjoint of a surjective adjointable map between complete Hilbert C⋆-modules is bounded
below. By the open mapping theorem every `z` is `S x` with `‖x‖ ≤ C ‖z‖`, so
`‖z‖² = ‖⟪x, S* z⟫_A‖ ≤ C ‖z‖ ‖S* z‖`. -/
theorem exists_antilipschitzWith_adjoint_of_surjective [CompleteSpace E] [CompleteSpace F]
    {S : AdjointableMap A E F} (hS : Function.Surjective S) :
    ∃ K, AntilipschitzWith K S.adjoint := by
  obtain ⟨C, hC, hpre⟩ := S.toContinuousLinearMap.exists_preimage_norm_le hS
  refine ⟨C.toNNReal, AddMonoidHomClass.antilipschitz_of_bound _ fun z ↦ ?_⟩
  obtain ⟨x, hx, hxz⟩ := hpre z
  rw [toContinuousLinearMap_apply] at hx
  rw [Real.coe_toNNReal _ hC.le]
  have : ‖z‖ * ‖z‖ ≤ C * ‖S.adjoint z‖ * ‖z‖ := by
    calc ‖z‖ * ‖z‖ = ‖inner A x (S.adjoint z)‖ := by
          rw [← sq, CStarModule.norm_sq_eq A, adjoint_inner_right, hx]
      _ ≤ ‖x‖ * ‖S.adjoint z‖ := CStarModule.norm_inner_le E
      _ ≤ C * ‖z‖ * ‖S.adjoint z‖ := by gcongr
      _ = C * ‖S.adjoint z‖ * ‖z‖ := by ring
  nlinarith [mul_nonneg hC.le (norm_nonneg (S.adjoint z))]

/-- An adjointable map `S : E → F` between complete Hilbert C⋆-modules is surjective if and only if
`S ∘ S*` is strictly positive, that is positive and invertible, in the C⋆-algebra `L_A(F)`. -/
theorem isStrictlyPositive_self_comp_adjoint_iff_surjective [CompleteSpace E] [CompleteSpace F]
    {S : AdjointableMap A E F} :
    IsStrictlyPositive (S.comp S.adjoint) ↔ Function.Surjective S := by
  refine ⟨fun h z ↦ ?_, fun hS ↦ ?_⟩
  · obtain ⟨R, hR⟩ := isStrictlyPositive_self_comp_adjoint_iff.mp h
    exact ⟨R z, by rw [← comp_apply, hR, id_apply]⟩
  obtain ⟨K, hK⟩ := exists_antilipschitzWith_adjoint_of_surjective hS
  have hbelow := S.adjoint.antilipschitzWith_adjoint_comp_self hK
  rw [adjoint_adjoint] at hbelow
  have hpos := self_comp_adjoint_nonneg S
  have : IsStarNormal (S.comp S.adjoint) := hpos.isSelfAdjoint.isStarNormal
  exact ((isUnit_iff_exists_antilipschitzWith _).mpr ⟨_, hbelow⟩).isStrictlyPositive hpos

/-- An adjointable map between complete Hilbert C⋆-modules is surjective if and only if it has an
adjointable right inverse. -/
theorem surjective_iff_exists_comp_eq_id [CompleteSpace E] [CompleteSpace F]
    {S : AdjointableMap A E F} :
    Function.Surjective S ↔ ∃ R : AdjointableMap A F E, S.comp R = .id A F := by
  rw [← isStrictlyPositive_self_comp_adjoint_iff_surjective,
    isStrictlyPositive_self_comp_adjoint_iff]

end Surjective

end AdjointableMap

end TauCeti
