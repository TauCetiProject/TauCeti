/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.PrincipalSymbol
public import TauCeti.Geometry.Manifold.DifferentialOperator.Dolbeault
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.SmoothHodge.ExactSymbol
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Topology.Algebra.Module.Alternating.Wedge.Covector

/-!
# The Dolbeault complex as an elliptic complex

Let `J` be an almost complex structure on a manifold `M` modelled on `ℝⁿ`. The operator
`∂bar : Γ(ℂ ⊗ Λᵏ T*M) → Γ(ℂ ⊗ Λᵏ⁺¹ T*M)` on all complex-valued `k`-forms
(`TauCeti.SmoothAlmostComplexStructure.delBarSection`) is placed here in the calculus of classical
pseudodifferential operators between complex vector bundles. The declarations below are in the
namespace `TauCeti.SmoothAlmostComplexStructure`.

* `∂bar` is a classical pseudodifferential operator of order `1`
  (`delBarSection_mem_sectionClassicalPseudodifferentialOperators`).
* Its principal symbol at a covector `ξ ∈ T_x*M`, in the Fourier convention where `∂ⱼ` has symbol
  `i ξⱼ`, is `i ξ^{0,1} ∧ ·`, where `ξ^{0,1}(v) = (ξ(v) + i ξ(J v)) / 2` is the `(0,1)`-part of `ξ`
  (`complexificationEquiv_sectionClassicalPrincipalSymbol_delBarSection_apply`), so it kills `u`
  exactly when `ξ^{0,1} ∧ u = 0` (`sectionClassicalPrincipalSymbol_delBarSection_eq_zero_iff`).
* **The symbol sequence of `∂bar` is exact** at every nonzero real covector
  (`exact_sectionClassicalPrincipalSymbol_delBarSection`; in degree `0`,
  `injective_sectionClassicalPrincipalSymbol_delBarSection_zero`). Indeed `ξ^{0,1} ≠ 0`, since its
  real part is `ξ / 2`, and the wedge with a nonzero covector is exact. This uses no integrability
  of `J`.
* If the Nijenhuis tensor of `J` vanishes, then `∂bar ∘ ∂bar = 0`, so `∂bar` is an elliptic complex
  of classical pseudodifferential operators of order `1`. On a compact manifold its cohomology is
  finite dimensional (`finiteDimensional_ker_delBarSection_quotient_range`). In degree `0`, where
  integrability is not needed, the kernel of `∂bar` is finite dimensional
  (`finiteDimensional_ker_delBarSection_zero`).

## References

* R. O. Wells, *Differential Analysis on Complex Manifolds*, 3rd ed., Springer GTM 65 (2008),
  Chapter IV, §2 (the symbol of `∂bar`) and §5 (the Dolbeault complex as an elliptic complex).
* J.-P. Demailly, *Complex Analytic and Differential Geometry*, Chapter VI, §7.
-/

public noncomputable section

open Bundle ContMDiffSection
open scoped ContDiff Manifold TensorProduct TauCeti.Complexification

namespace TauCeti

namespace SmoothAlmostComplexStructure

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)

variable (J : SmoothAlmostComplexStructure 𝓘(ℝ, CoordinateSpace n) M) {k : ℕ}

variable (k) in
/-- **`∂bar` is a classical pseudodifferential operator of order `1`** between the complexified
form bundles `ℂ ⊗ Λᵏ T*M` and `ℂ ⊗ Λᵏ⁺¹ T*M`, for every almost complex structure. -/
theorem delBarSection_mem_sectionClassicalPseudodifferentialOperators :
    J.delBarSection k ∈ sectionClassicalPseudodifferentialOperators 1 := by
  simpa using mem_sectionClassicalPseudodifferentialOperators_of_mem_differentialOperators
    (J.delBarSection_mem_differentialOperators_one k)

/-- **The principal symbol of `∂bar`** at a covector `ξ ∈ T_x*M`, in the Fourier convention, is
`i ξ^{0,1} ∧ ·`, where `ξ^{0,1}` is the `(0,1)`-part of `ξ`. Here elements of `ℂ ⊗ Λᵏ T_x*M` are
read as complex-valued forms, and the degree `1 + k` of the wedge is identified with `k + 1`. -/
theorem complexificationEquiv_sectionClassicalPrincipalSymbol_delBarSection_apply (x : M)
    (ξ : TangentSpace I₀ x →L[ℝ] ℝ)
    (u : ℂ ⊗[ℝ] (TangentSpace I₀ x [⋀^Fin k]→L[ℝ] Trivial M ℝ x))
    (v : Fin (k + 1) → TangentSpace I₀ x) :
    ContinuousAlternatingMap.complexificationEquiv (M := TangentSpace I₀ x)
        (sectionClassicalPrincipalSymbol 1 (J.delBarSection k) x ξ u) v =
      Complex.I * ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℂ)
        (ContinuousLinearMap.mul ℝ ℂ).continuous₂
        ((J.toEndomorphism x).typeProjection 0 1
          (ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I₀ x) ℂ (0 : Fin 1)
            (Complex.ofRealCLM ∘L ξ)))
        (ContinuousAlternatingMap.complexificationEquiv (M := TangentSpace I₀ x) u)
        (v ∘ Fin.cast (Nat.add_comm 1 k)) := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · rw [((J.toEndomorphism x).typeProjection_zero_one_ofRealCLM_comp_eq_zero_iff).2 rfl]
    simp [sectionClassicalPrincipalSymbol_zero_covector]
  -- `ξ` is the differential at `x` of a real function `f`, and `u` the value of a section `s`.
  obtain ⟨f, rfl⟩ : ∃ f : C^∞⟮I₀, M; ℝ⟯, mvfderiv I₀ f x = ξ :=
    ⟨_, mvfderiv_covectorLift BoundarylessManifold.isInteriorPoint ξ⟩
  obtain ⟨s, rfl⟩ := ContMDiffSection.evalLinearMap_surjective (I := I₀)
    (F := Complexification (CoordinateSpace n [⋀^Fin k]→L[ℝ] ℝ))
    (V := fun y : M ↦ ℂ ⊗[ℝ] (TangentSpace I₀ y [⋀^Fin k]→L[ℝ] Trivial M ℝ y)) ∞ x u
  have h := sectionClassicalPrincipalSymbol_mvfderiv_of_mem_differentialOperators
    (J.delBarSection_mem_differentialOperators_one k) f hξ s
  simp only [Nat.cast_one, pow_one, Nat.factorial_one, div_one] at h
  rw [ContMDiffSection.evalLinearMap_apply, h, LinearEquiv.map_smul, _root_.smul_apply, smul_eq_mul,
    complexificationEquiv_smulCommutator_delBarSection_apply, delBar_ofFunction_ofReal_val_apply]

/-- The principal symbol `i ξ^{0,1} ∧ ·` of `∂bar` at a covector `ξ ∈ T_x*M` kills `u` exactly when
`ξ^{0,1} ∧ u = 0`, where `u ∈ ℂ ⊗ Λᵏ T_x*M` is read as a complex-valued form. -/
theorem sectionClassicalPrincipalSymbol_delBarSection_eq_zero_iff (x : M)
    (ξ : TangentSpace I₀ x →L[ℝ] ℝ)
    (u : ℂ ⊗[ℝ] (TangentSpace I₀ x [⋀^Fin k]→L[ℝ] Trivial M ℝ x)) :
    sectionClassicalPrincipalSymbol 1 (J.delBarSection k) x ξ u = 0 ↔
      ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℂ)
        (ContinuousLinearMap.mul ℝ ℂ).continuous₂
        ((J.toEndomorphism x).typeProjection 0 1
          (ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I₀ x) ℂ (0 : Fin 1)
            (Complex.ofRealCLM ∘L ξ)))
        (ContinuousAlternatingMap.complexificationEquiv (M := TangentSpace I₀ x) u) = 0 := by
  rw [← (ContinuousAlternatingMap.complexificationEquiv (M := TangentSpace I₀ x)).map_eq_zero_iff]
  constructor
  · intro h
    ext w
    have hw := J.complexificationEquiv_sectionClassicalPrincipalSymbol_delBarSection_apply x ξ u
      (w ∘ Fin.cast (Nat.add_comm k 1))
    rw [h, FunLike.coe_zero, Pi.zero_apply, zero_eq_mul] at hw
    exact hw.resolve_left Complex.I_ne_zero
  · intro h
    ext w
    rw [complexificationEquiv_sectionClassicalPrincipalSymbol_delBarSection_apply, h]
    simp

/-- **The symbol sequence of `∂bar` is exact.** At a nonzero covector `ξ ∈ T_x*M`, the principal
symbols `i ξ^{0,1} ∧ ·` of `∂bar` on
`Γ(ℂ ⊗ Λᵏ T*M) → Γ(ℂ ⊗ Λᵏ⁺¹ T*M) → Γ(ℂ ⊗ Λᵏ⁺² T*M)` form an exact sequence, for every almost
complex structure. -/
theorem exact_sectionClassicalPrincipalSymbol_delBarSection (x : M)
    {ξ : TangentSpace I₀ x →L[ℝ] ℝ} (hξ : ξ ≠ 0) :
    Function.Exact (sectionClassicalPrincipalSymbol 1 (J.delBarSection k) x ξ)
      (sectionClassicalPrincipalSymbol 1 (J.delBarSection (k + 1)) x ξ) := by
  set a := (J.toEndomorphism x).typeProjection 0 1
    (ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I₀ x) ℂ (0 : Fin 1)
      (Complex.ofRealCLM ∘L ξ)) with ha
  have ha₀ : a ≠ 0 :=
    mt ((J.toEndomorphism x).typeProjection_zero_one_ofRealCLM_comp_eq_zero_iff).1 hξ
  intro u
  rw [sectionClassicalPrincipalSymbol_delBarSection_eq_zero_iff, ← ha,
    ContinuousAlternatingMap.pairedWedge_eq_zero_iff_exists_of_ne_zero ha₀]
  constructor
  · rintro ⟨χ, hχ⟩
    refine ⟨-Complex.I • (ContinuousAlternatingMap.complexificationEquiv
      (M := TangentSpace I₀ x)).symm χ, ?_⟩
    apply (ContinuousAlternatingMap.complexificationEquiv (M := TangentSpace I₀ x)).injective
    ext w
    rw [map_smul, LinearEquiv.map_smul, _root_.smul_apply,
      complexificationEquiv_sectionClassicalPrincipalSymbol_delBarSection_apply,
      LinearEquiv.apply_symm_apply, hχ, smul_eq_mul, ← mul_assoc, neg_mul, Complex.I_mul_I]
    simp [ha]
  · rintro ⟨t, rfl⟩
    refine ⟨Complex.I • ContinuousAlternatingMap.complexificationEquiv
      (M := TangentSpace I₀ x) t, fun w ↦ ?_⟩
    rw [complexificationEquiv_sectionClassicalPrincipalSymbol_delBarSection_apply,
      ContinuousAlternatingMap.pairedWedge_smul_right_of_map_smul (d := Complex.I) _ _
        (fun b c ↦ mul_smul_comm Complex.I b c), _root_.smul_apply, smul_eq_mul]

/-- **The symbol of `∂bar` on functions is injective** at a nonzero covector `ξ ∈ T_x*M`. This is
the exactness of the symbol sequence of `∂bar` in degree `0`; for the other degrees see
`TauCeti.SmoothAlmostComplexStructure.exact_sectionClassicalPrincipalSymbol_delBarSection`. -/
theorem injective_sectionClassicalPrincipalSymbol_delBarSection_zero (x : M)
    {ξ : TangentSpace I₀ x →L[ℝ] ℝ} (hξ : ξ ≠ 0) :
    Function.Injective (sectionClassicalPrincipalSymbol 1 (J.delBarSection 0) x ξ) := by
  refine (injective_iff_map_eq_zero _).2 fun u hu ↦
    (ContinuousAlternatingMap.complexificationEquiv (M := TangentSpace I₀ x)).map_eq_zero_iff.1 ?_
  exact (ContinuousAlternatingMap.pairedWedge_zeroForm_eq_zero_iff_of_ne_zero
    (mt ((J.toEndomorphism x).typeProjection_zero_one_ofRealCLM_comp_eq_zero_iff).1 hξ)).1
    ((J.sectionClassicalPrincipalSymbol_delBarSection_eq_zero_iff x ξ u).1 hu)

section CompactSpace

variable [CompactSpace M]

variable (k) in
/-- **Finiteness of `∂bar`-cohomology.** On a compact manifold let `J` be an almost complex
structure with vanishing Nijenhuis tensor. Then the cohomology `ker ∂bar ⧸ range ∂bar` of the
sections of `ℂ ⊗ Λᵏ⁺¹ T*M` is finite dimensional, since `∂bar` is an elliptic complex. -/
theorem finiteDimensional_ker_delBarSection_quotient_range (hJ : J.nijenhuis = 0) :
    FiniteDimensional ℂ (LinearMap.ker (J.delBarSection (k + 1)) ⧸
      (LinearMap.range (J.delBarSection k)).comap
        (LinearMap.ker (J.delBarSection (k + 1))).subtype) :=
  finiteDimensional_ker_quotient_range_of_exact
    (J.delBarSection_mem_sectionClassicalPseudodifferentialOperators k)
    (J.delBarSection_mem_sectionClassicalPseudodifferentialOperators (k + 1))
    (J.delBarSection_comp_delBarSection hJ) one_pos
    fun x _ hξ ↦ J.exact_sectionClassicalPrincipalSymbol_delBarSection x hξ

/-- On a compact manifold with an almost complex structure, the functions killed by `∂bar` form a
finite-dimensional space. No integrability is needed. -/
theorem finiteDimensional_ker_delBarSection_zero :
    FiniteDimensional ℂ (LinearMap.ker (J.delBarSection 0)) :=
  finiteDimensional_ker_of_injective_sectionClassicalPrincipalSymbol
    (J.delBarSection_mem_sectionClassicalPseudodifferentialOperators 0) one_pos
    fun x _ hξ ↦ J.injective_sectionClassicalPrincipalSymbol_delBarSection_zero x hξ

end CompactSpace

end SmoothAlmostComplexStructure

end TauCeti
