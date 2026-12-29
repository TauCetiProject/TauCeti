/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.ComplexDeformation.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
import TauCeti.Geometry.Manifold.Riemannian.FormMetric
import TauCeti.Geometry.Manifold.Riemannian.OneForm.ZerothOrder

/-!
# The homotopy to the complex-linear operator in the Seiberg–Witten normalization

On an oriented Riemannian four-manifold with a compatible almost complex structure `J`, the
homotopy `δ_t` from the Atiyah–Hitchin–Singer operator `δ₀(a) = (-d*a, √2 d⁺a)` to Taubes's
complex-linear operator `δ_ω` (`TauCeti.SeibergWitten.deformationHomotopy`) uses the normalization
in which the symbol is an isometry. The linearized Seiberg–Witten equations contain
`T a = (-2 d*a, d⁺a)` (`TauCeti.SeibergWitten.abelianDeformationOperator`) instead. The two are
related by `S(f, η) = (2 f, (√2 / 2) η)`, `T = S δ₀`. This file transports the homotopy and the
target complex structure `J′` along `S`.

* `T_t = S δ_t` (`TauCeti.SeibergWitten.abelianDeformationHomotopy`) starts at `T` and ends at an
  operator that is complex linear from `J₁` to `J_S = S J′ S⁻¹`
  (`TauCeti.SeibergWitten.`
  `deformationTargetEval_abelianDeformationHomotopy_one_covectorComplexStructure`).
* On a fibre, `J_S(f, η) = (-2 ⟨ω, η⟩, (f / 4) ω + D_J η / 2)`
  (`TauCeti.SeibergWitten.rescaledDeformationComplexStructure_apply`).
* On a compact manifold `T_t - T` is bounded, uniformly in `t`: `|T_t a - T a| ≤ C |t| |a|` at every
  point (`TauCeti.SeibergWitten.exists_forall_norm_abelianDeformationHomotopy_sub_le`), because
  `δ_ω - δ₀` has order zero.

## References

* C. H. Taubes, *SW ⇒ Gr: From the Seiberg–Witten equations to pseudo-holomorphic curves*, J. Amer.
  Math. Soc. 9 (1996), 845–918, §1–2.
-/

public section

noncomputable section

open Bundle Module Set exteriorPower
open scoped Manifold ContDiff RealInnerProductSpace

namespace TauCeti.SeibergWitten

/-! ### The rescaled complex structure on a fibre -/

section Fibre

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable (V) in
/-- The rescaling `(f, η) ↦ (2 f, (√2 / 2) η)` of `ℝ × ⋀² V`, the value at a point of
`TauCeti.SeibergWitten.deformationTargetRescale`. -/
def deformationFiberRescale : (ℝ × ⋀[ℝ]^2 V) ≃ₗ[ℝ] (ℝ × ⋀[ℝ]^2 V) :=
  (LinearEquiv.smulOfNeZero ℝ ℝ (2 : ℝ) two_ne_zero).prodCongr
    (LinearEquiv.smulOfNeZero ℝ (⋀[ℝ]^2 V) (√2 / 2 : ℝ) (by positivity))

@[simp]
theorem deformationFiberRescale_apply (p : ℝ × ⋀[ℝ]^2 V) :
    deformationFiberRescale V p = (2 * p.1, (√2 / 2) • p.2) :=
  (rfl)

@[simp]
theorem deformationFiberRescale_symm_apply (p : ℝ × ⋀[ℝ]^2 V) :
    (deformationFiberRescale V).symm p = (p.1 / 2, √2 • p.2) := by
  rw [LinearEquiv.symm_apply_eq, deformationFiberRescale_apply, smul_smul]
  refine Prod.ext (by simp; ring) ?_
  rw [show √2 / 2 * √2 = 1 by linear_combination Real.mul_self_sqrt zero_le_two / 2, one_smul]

variable [Fact (finrank ℝ V = 4)]

attribute [local instance] finiteDimensional_of_finrank_eq_four

/-- **The target complex structure in the Seiberg–Witten normalization**: the conjugate
`J_S = S J′ S⁻¹` of `TauCeti.SeibergWitten.deformationComplexStructure` by the rescaling
`S(f, η) = (2 f, (√2 / 2) η)`. -/
def rescaledDeformationComplexStructure (J : AlmostComplexStructure V) :
    ℝ × ⋀[ℝ]^2 V →ₗ[ℝ] ℝ × ⋀[ℝ]^2 V :=
  (deformationFiberRescale V).conj (deformationComplexStructure J)

/-- `J_S S = S J′`. -/
theorem rescaledDeformationComplexStructure_deformationFiberRescale (J : AlmostComplexStructure V)
    (p : ℝ × ⋀[ℝ]^2 V) :
    rescaledDeformationComplexStructure J (deformationFiberRescale V p) =
      deformationFiberRescale V (deformationComplexStructure J p) := by
  rw [rescaledDeformationComplexStructure, LinearEquiv.conj_apply_apply,
    LinearEquiv.symm_apply_apply]

/-- `J_S(f, η) = (-2 ⟨ω, η⟩, (f / 4) ω + D_J η / 2)`, for the Kähler two-vector `ω` of `J` and the
derivation action `D_J` of `J` on two-vectors. -/
theorem rescaledDeformationComplexStructure_apply (J : AlmostComplexStructure V)
    (p : ℝ × ⋀[ℝ]^2 V) :
    rescaledDeformationComplexStructure J p =
      (-(2 * ⟪J.kahlerForm, p.2⟫),
        (p.1 / 4) • J.kahlerForm + (2⁻¹ : ℝ) • exteriorPower.lieMap 2 J.toLinearMap p.2) := by
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
  rw [rescaledDeformationComplexStructure, LinearEquiv.conj_apply_apply,
    deformationFiberRescale_symm_apply, deformationFiberRescale_apply]
  refine Prod.ext ?_ ?_
  · simp only [deformationComplexStructure_apply_fst, real_inner_smul_right]
    linear_combination -⟪J.kahlerForm, p.2⟫ * h2
  · simp only [deformationComplexStructure_apply_snd, map_smul]
    linear_combination (norm := module)
      h2 • ((p.1 / 8) • J.kahlerForm + (4⁻¹ : ℝ) • exteriorPower.lieMap 2 J.toLinearMap p.2)

/-- **`J_S` is a complex structure on `ℝ ⊕ Λ⁺`**: `J_S (J_S (f, η)) = -(f, η)` for self-dual `η`. -/
theorem rescaledDeformationComplexStructure_rescaledDeformationComplexStructure
    {o : Orientation ℝ V (Fin 4)} (hkl : 2 + 2 = finrank ℝ V) {e : OrthonormalBasis (Fin 4) ℝ V}
    (he : e.toBasis.orientation = o) {J : AlmostComplexStructure V} (h₀ : J (e 0) = e 1)
    (h₂ : J (e 2) = e 3) {p : ℝ × ⋀[ℝ]^2 V} (hp : o.hodgeStar hkl p.2 = p.2) :
    rescaledDeformationComplexStructure J (rescaledDeformationComplexStructure J p) = -p := by
  obtain ⟨q, rfl⟩ := (deformationFiberRescale V).surjective p
  have hq : o.hodgeStar hkl q.2 = q.2 := by
    have hs : (√2 / 2 : ℝ) ≠ 0 := by positivity
    rw [deformationFiberRescale_apply, map_smul] at hp
    exact smul_right_injective _ hs hp
  rw [rescaledDeformationComplexStructure_deformationFiberRescale,
    rescaledDeformationComplexStructure_deformationFiberRescale,
    deformationComplexStructure_deformationComplexStructure hkl he h₀ h₂ hq, map_neg]

end Fibre

/-! ### The rescaled homotopy -/

section Homotopy

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  (o : Manifold.Orientation I M (Fin (2 + 2)))

/-- The value of `S(f, η)` at a point is the rescaling of the value of `(f, η)`. -/
theorem deformationTargetEval_deformationTargetRescale
    (p : SmoothForm I M ℝ 0 × SmoothForm.selfDualForms (I := I) (M := M) o) (x : M) :
    deformationTargetEval o x (deformationTargetRescale o p) =
      deformationFiberRescale (TangentSpace I x) (deformationTargetEval o x p) := by
  let _ := o.fact_finrank_tangentSpace x
  refine Prod.ext ?_ ?_ <;> simp

/-- **The value of `T a = (-2 d*a, d⁺a)` at a point**: `(2 div a♯, (da + ⋆da) / 2)`. -/
theorem deformationTargetEval_abelianDeformationOperator (a : SmoothForm I M ℝ 1) (x : M) :
    deformationTargetEval o x (abelianDeformationOperator o a) =
      (letI := o.fact_finrank_tangentSpace x
       (2 * Manifold.divergence I (RoughForm.metricDual a.val) x,
        (2 : ℝ)⁻¹ • ((alternatingFormEquiv (TangentSpace I x) 2).symm ((mextDerivₗ I 1 a).val x) +
          (o.orientationAt x).hodgeStar (o.fact_finrank_tangentSpace x).out.symm
            ((alternatingFormEquiv (TangentSpace I x) 2).symm ((mextDerivₗ I 1 a).val x))))) := by
  let _ := o.fact_finrank_tangentSpace x
  rw [deformationTargetEval_apply]
  refine Prod.ext ?_ ?_
  · dsimp only
    rw [abelianDeformationOperator_apply_fst, Submodule.coe_smul, Pi.smul_apply,
      _root_.smul_apply, SmoothForm.codifferential_apply_eq_neg_divergence_metricDual]
    simp
  · dsimp only
    rw [coe_abelianDeformationOperator_apply_snd, SmoothForm.alternatingFormEquiv_symm_selfDualPart]

variable (J : SmoothAlmostComplexStructure I M) (hJo : J.IsCompatibleOrientation o)

/-- **The homotopy `T_t = S δ_t`** from the Seiberg–Witten operator `T a = (-2 d*a, d⁺a)` (`t = 0`)
to its complex-linear counterpart `S δ_ω` (`t = 1`). -/
def abelianDeformationHomotopy (t : ℝ) :
    SmoothForm I M ℝ 1 →ₗ[ℝ] SmoothForm I M ℝ 0 × SmoothForm.selfDualForms (I := I) (M := M) o :=
  (deformationTargetRescale o).toLinearMap ∘ₗ deformationHomotopy o J hJo t

theorem abelianDeformationHomotopy_apply (t : ℝ) (a : SmoothForm I M ℝ 1) :
    abelianDeformationHomotopy o J hJo t a =
      deformationTargetRescale o (deformationHomotopy o J hJo t a) :=
  (rfl)

/-- The homotopy starts at `T`. -/
@[simp]
theorem abelianDeformationHomotopy_zero :
    abelianDeformationHomotopy o J hJo 0 = abelianDeformationOperator o := by
  rw [abelianDeformationHomotopy, deformationHomotopy_zero,
    deformationTargetRescale_comp_asdDeformationOperator]

/-- The homotopy ends at `S δ_ω`. -/
@[simp]
theorem abelianDeformationHomotopy_one :
    abelianDeformationHomotopy o J hJo 1 =
      (deformationTargetRescale o).toLinearMap ∘ₗ complexDeformationOperator o J hJo := by
  rw [abelianDeformationHomotopy, deformationHomotopy_one]

/-- `T_t = T + t S (δ_ω - δ₀)`: the homotopy perturbs `T` by `t` times the order-zero operator
`S (δ_ω - δ₀)`. -/
theorem abelianDeformationHomotopy_eq_add_smul_sub (t : ℝ) :
    abelianDeformationHomotopy o J hJo t =
      abelianDeformationOperator o + t • (deformationTargetRescale o).toLinearMap ∘ₗ
        (complexDeformationOperator o J hJo - asdDeformationOperator o) := by
  rw [abelianDeformationHomotopy, deformationHomotopy_eq_add_smul_sub, LinearMap.comp_add,
    LinearMap.comp_smul, deformationTargetRescale_comp_asdDeformationOperator]

/-- **The endpoint of the homotopy is complex linear**: `T₁ (J₁ a) = J_S (T₁ a)` at every point. -/
theorem deformationTargetEval_abelianDeformationHomotopy_one_covectorComplexStructure
    (a : SmoothForm I M ℝ 1) (x : M) :
    deformationTargetEval o x
        (abelianDeformationHomotopy o J hJo 1 (J.covectorComplexStructure a)) =
      (letI := o.fact_finrank_tangentSpace x
       rescaledDeformationComplexStructure (J.almostComplexStructureAt x)
        (deformationTargetEval o x (abelianDeformationHomotopy o J hJo 1 a))) := by
  let _ := o.fact_finrank_tangentSpace x
  have h := (isComplexLinearMap_iff_apply _ _ _).1
    (isComplexLinearMap_complexDeformationOperator o J hJo) a
  rw [abelianDeformationHomotopy_one, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, h, deformationTargetEval_deformationTargetRescale,
    deformationTargetEval_deformationTargetRescale,
    rescaledDeformationComplexStructure_deformationFiberRescale]
  refine congrArg _ ?_
  rw [deformationTargetEval_apply, deformationTargetEval_apply]
  exact deformationTargetComplexStructure_apply_eq o J hJo _ x

/-- On a compact manifold the values of a pair of smooth forms are bounded. -/
private theorem exists_forall_norm_deformationTargetEval_le [CompactSpace M]
    (p : SmoothForm I M ℝ 0 × SmoothForm.selfDualForms (I := I) (M := M) o) :
    ∃ C, ∀ x, ‖deformationTargetEval o x p‖ ≤ C := by
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨C₁, hC₁⟩ := isCompact_univ.exists_bound_of_continuousOn
    p.1.contMDiff_apply_zero.continuous.continuousOn
  obtain ⟨C₂, hC₂⟩ := isCompact_univ.exists_bound_of_continuousOn
    ((p.2 : SmoothForm I M ℝ 2).isSmoothForm.of_le
      (by simp)).continuous_norm_alternatingFormEquiv_symm_sq.continuousOn
  refine ⟨max C₁ √C₂, fun x ↦ ?_⟩
  rw [deformationTargetEval_apply]
  exact max_le_max (hC₁ x (mem_univ x))
    (Real.le_sqrt_of_sq_le ((le_abs_self _).trans (hC₂ x (mem_univ x))))

/-- **`T_t - T` is bounded, uniformly in `t`.** On a compact manifold there is a constant `C` with
`|T_t a - T a| ≤ C |t| |a♯|` at every point, for every one-form `a` and every `t`. -/
theorem exists_forall_norm_abelianDeformationHomotopy_sub_le [T2Space M] [CompactSpace M] :
    ∃ C, ∀ (t : ℝ) (a : SmoothForm I M ℝ 1) (x : M),
      ‖deformationTargetEval o x
        (abelianDeformationHomotopy o J hJo t a - abelianDeformationOperator o a)‖ ≤
        C * |t| * ‖RoughForm.metricDual a.val x‖ := by
  -- The operator `S (δ_ω - δ₀)`, read at every point.
  let L : SmoothForm I M ℝ 1 →ₗ[ℝ] ∀ x : M, ℝ × ⋀[ℝ]^2 (TangentSpace I x) :=
    LinearMap.pi fun x ↦ deformationTargetEval o x ∘ₗ (deformationTargetRescale o).toLinearMap ∘ₗ
      (complexDeformationOperator o J hJo - asdDeformationOperator o)
  have hL (a : SmoothForm I M ℝ 1) (x : M) : L a x = deformationTargetEval o x
      (deformationTargetRescale o
        ((complexDeformationOperator o J hJo - asdDeformationOperator o) a)) := rfl
  obtain ⟨C, hC⟩ := SmoothForm.exists_forall_norm_apply_le_of_map_funSMulₗ L
    (fun f a x ↦ by
      rw [hL, hL, ← SmoothForm.wedge_ofFunction,
        complexDeformationOperator_sub_asdDeformationOperator_wedge,
        ← deformationTargetMulRight_rescale, deformationTargetEval_deformationTargetMulRight]
      congr 1
      simp)
    fun a ↦ exists_forall_norm_deformationTargetEval_le o _
  refine ⟨C, fun t a x ↦ ?_⟩
  have ht : deformationTargetEval o x
      (abelianDeformationHomotopy o J hJo t a - abelianDeformationOperator o a) = t • L a x := by
    rw [hL, abelianDeformationHomotopy_eq_add_smul_sub, LinearMap.add_apply, add_sub_cancel_left,
      LinearMap.smul_apply, map_smul, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  rw [ht, norm_smul, Real.norm_eq_abs, mul_comm C, mul_assoc]
  gcongr
  exact hC a x

end Homotopy

end TauCeti.SeibergWitten
