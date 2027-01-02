/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialOperator.BundleTest.Forms
public import TauCeti.Geometry.Manifold.Riemannian.WittenLaplacian
import TauCeti.LinearAlgebra.End.Basic

/-!
# The Witten Laplacian as a differential operator of Laplace type

Let `M` be an oriented Riemannian manifold of dimension `m = k + l`, `f` a smooth function on `M`
and `t` a real parameter. The Witten Laplacian `Δ_t = d_t^* d_t + d_t d_t^*` of smooth `k`-forms
(`TauCeti.wittenLaplacian`) is Witten's deformation of the Hodge Laplacian `Δ`: by Witten's
formula `Δ_t α = Δ α + t K_f α + t² |df|² α` (`TauCeti.wittenLaplacian_apply_eq_wittenHessianEnd`)
it differs from `Δ` by a zeroth-order operator, the Hessian term `K_f` acting pointwise
(`TauCeti.wittenHessianEnd`) plus multiplication by `t² |df|²`. This file reads `Δ_t` as an
operator on the smooth sections of the bundle `Λᵏ T*M` (`TauCeti.wittenLaplacianSection`), as
`TauCeti.hodgeLaplacianSection` reads `Δ`, and deduces from that formula that it has the same
principal part as `Δ`.

* **A zeroth-order perturbation of `Δ`.** The difference `Δ_t - Δ` of the operators on sections is
  linear over smooth functions, that is, a differential operator of order `0`
  (`TauCeti.wittenLaplacianSection_sub_hodgeLaplacianSection_mem_differentialOperators_zero`).
  So `Δ_t` is a differential operator of order at most two
  (`TauCeti.wittenLaplacianSection_mem_differentialOperators_two`).
* **Laplace type.** Adding an operator of order at most one does not change a principal symbol,
  so `Δ_t`, like `Δ` (`TauCeti.isSectionLaplaceType_hodgeLaplacianSection`), is of Laplace type
  with constant `1`, with geometric principal symbol `ξ ↦ -‖ξ‖² Id`
  (`TauCeti.isSectionLaplaceType_wittenLaplacianSection`). In particular it is elliptic, in every
  degree and for every `t`, which is what elliptic regularity for the Witten Laplacian on `L²`
  forms rests on.
* **Test forms.** On a manifold modelled on `ℝⁿ`, the Witten Laplacian of sections, acting on
  compactly supported smooth sections as a local operator, is the Witten Laplacian of compactly
  supported smooth forms
  (`TauCeti.BundleTest.toCompactlySupportedForms_localOperatorCLM_wittenLaplacianSection`).

## Main definitions

* `TauCeti.wittenLaplacianSection`: the Witten Laplacian on the smooth sections of `Λᵏ T*M`.

## Main results

* `TauCeti.wittenLaplacianSection_sub_hodgeLaplacianSection_mem_differentialOperators_zero`:
  `Δ_t - Δ` has order `0`.
* `TauCeti.exists_wittenLaplacianSection_eq_add_smul_add_smul`: `Δ_t = Δ + t Q₁ + t² Q₂` for
  operators `Q₁` and `Q₂` of order `0` independent of `t`.
* `TauCeti.wittenLaplacianSection_pow_toContMDiffSection`: its iterates are those of the Witten
  Laplacian of forms.
* `TauCeti.wittenLaplacianSection_mem_differentialOperators_two`: `Δ_t` has order at most two.
* `TauCeti.isSectionLaplaceType_wittenLaplacianSection`: `Δ_t` is of Laplace type with
  constant `1`.
* `TauCeti.BundleTest.toCompactlySupportedForms_localOperatorCLM_wittenLaplacianSection`: the
  Witten Laplacian acting on test forms.

## References

* E. Witten, *Supersymmetry and Morse theory*, J. Differential Geom. **17** (1982), 661–692,
  Section 2 (the expansion of `d_t d_t^* + d_t^* d_t` in powers of `t`).
* N. Berline, E. Getzler, M. Vergne, *Heat Kernels and Dirac Operators*, Springer, 1992, §2.1
  (generalized Laplacians).
-/

public section

noncomputable section

open Bundle
open scoped ContDiff Manifold

namespace TauCeti

section Section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {m k l : ℕ} (o : Manifold.Orientation I M (Fin m)) (f : C^∞⟮I, M; ℝ⟯) (t : ℝ)
  (hkl : k + l = m)

/-- **The Witten Laplacian** `Δ_t = d_t^* d_t + d_t d_t^* : Γ(Λᵏ T*M) → Γ(Λᵏ T*M)` on the smooth
sections of the bundle of real differential `k`-forms of an oriented Riemannian manifold of
dimension `m = k + l`: the Witten Laplacian `TauCeti.wittenLaplacian` of the corresponding smooth
forms. -/
def wittenLaplacianSection :
    Cₛ^∞⟮I; E [⋀^Fin k]→L[ℝ] ℝ, fun x : M ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial M ℝ x⟯ →ₗ[ℝ]
      Cₛ^∞⟮I; E [⋀^Fin k]→L[ℝ] ℝ, fun x : M ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial M ℝ x⟯ where
  toFun s :=
    (wittenLaplacian o f t hkl (SmoothBundleForm.ofContMDiffSection s)).toContMDiffSection
  map_add' s s' := by
    ext x : 1
    simp
  map_smul' c s := by
    ext x : 1
    simp

/-- The value of `Δ_t s` at `x` is the value of the Witten Laplacian of the smooth form `s`. -/
@[simp]
theorem wittenLaplacianSection_apply
    (s : Cₛ^∞⟮I; E [⋀^Fin k]→L[ℝ] ℝ, fun x : M ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial M ℝ x⟯)
    (x : M) :
    wittenLaplacianSection o f t hkl s x =
      (wittenLaplacian o f t hkl (SmoothBundleForm.ofContMDiffSection s)).val x :=
  SmoothForm.toContMDiffSection_apply _ x

/-- The section `Δ_t s` is the Witten Laplacian of the smooth form `s`. -/
@[simp]
theorem ofContMDiffSection_wittenLaplacianSection
    (s : Cₛ^∞⟮I; E [⋀^Fin k]→L[ℝ] ℝ, fun x : M ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial M ℝ x⟯) :
    SmoothBundleForm.ofContMDiffSection (wittenLaplacianSection o f t hkl s) =
      wittenLaplacian o f t hkl (SmoothBundleForm.ofContMDiffSection s) :=
  Subtype.ext (funext fun x ↦ by
    rw [SmoothBundleForm.coe_ofContMDiffSection, wittenLaplacianSection_apply])

/-- At `t = 0` the Witten Laplacian of sections is the Hodge Laplacian of sections. -/
@[simp]
theorem wittenLaplacianSection_zero :
    wittenLaplacianSection o f 0 hkl = hodgeLaplacianSection o hkl := by
  ext s x : 2
  rw [wittenLaplacianSection_apply, hodgeLaplacianSection_apply, wittenLaplacian_zero]

/-- The iterates of the Witten Laplacian of sections are those of the Witten Laplacian of forms. -/
@[simp]
theorem wittenLaplacianSection_pow_toContMDiffSection (i : ℕ) (θ : SmoothForm I M ℝ k) :
    (wittenLaplacianSection o f t hkl ^ i) (SmoothBundleForm.toContMDiffSection θ) =
      SmoothBundleForm.toContMDiffSection ((wittenLaplacian o f t hkl ^ i) θ) := by
  have h := Module.End.pow_apply_of_comp_eq (g := wittenLaplacian o f t hkl)
    (g₂ := wittenLaplacianSection o f t hkl)
    (f := (SmoothBundleForm.toContMDiffSectionEquiv I ℝ (Trivial M ℝ) k).toLinearMap)
    (LinearMap.ext fun θ ↦ by ext x : 1; simp) i θ
  simpa using h

variable [T2Space M]

/-- **Witten's formula on sections**: `(Δ_t s)(x) = (Δ s)(x) + t K_f(x) (s(x)) + t² |df(x)|² s(x)`,
for the Hodge Laplacian `Δ` of sections and the Hessian term `K_f(x)` at `x`
(`TauCeti.wittenHessianEnd`). -/
theorem wittenLaplacianSection_apply_eq_wittenHessianEnd
    (s : Cₛ^∞⟮I; E [⋀^Fin k]→L[ℝ] ℝ, fun x : M ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial M ℝ x⟯)
    (x : M) :
    wittenLaplacianSection o f t hkl s x =
      hodgeLaplacianSection o hkl s x + t • wittenHessianEnd o f hkl x (s x) +
        (t ^ 2 * ‖Manifold.mgradient I f x‖ ^ 2) • s x := by
  rw [wittenLaplacianSection_apply, wittenLaplacian_apply_eq_wittenHessianEnd,
    hodgeLaplacianSection_apply, SmoothBundleForm.coe_ofContMDiffSection]

/-- **The Witten Laplacian is a zeroth-order perturbation of the Hodge Laplacian**: on the smooth
sections of the form bundle, `Δ_t - Δ` is linear over smooth functions, a differential operator of
order `0`. -/
theorem wittenLaplacianSection_sub_hodgeLaplacianSection_mem_differentialOperators_zero :
    wittenLaplacianSection o f t hkl - hodgeLaplacianSection o hkl ∈
      differentialOperators ℝ C^∞⟮I, M; ℝ⟯
        Cₛ^∞⟮I; E [⋀^Fin k]→L[ℝ] ℝ, fun x : M ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial M ℝ x⟯
        Cₛ^∞⟮I; E [⋀^Fin k]→L[ℝ] ℝ, fun x : M ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial M ℝ x⟯
        0 :=
  mem_differentialOperators_zero_iff.2 fun g s ↦ ContMDiffSection.ext fun x ↦ by
    simp only [LinearMap.sub_apply, ContMDiffSection.coe_sub, Pi.sub_apply,
      ContMDiffSection.smul_apply,
      wittenLaplacianSection_apply_eq_wittenHessianEnd, map_smul]
    module

omit t in
/-- The Witten Laplacian of sections is a quadratic pencil: its coefficients of `t` and `t²` are
differential operators of order `0`. -/
theorem exists_wittenLaplacianSection_eq_add_smul_add_smul :
    ∃ Q₁ Q₂, Q₁ ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯
          Cₛ^∞⟮I; E [⋀^Fin k]→L[ℝ] ℝ, fun x : M ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial M ℝ x⟯
          Cₛ^∞⟮I; E [⋀^Fin k]→L[ℝ] ℝ, fun x : M ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial M ℝ x⟯
          0 ∧
      Q₂ ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯
          Cₛ^∞⟮I; E [⋀^Fin k]→L[ℝ] ℝ, fun x : M ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial M ℝ x⟯
          Cₛ^∞⟮I; E [⋀^Fin k]→L[ℝ] ℝ, fun x : M ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial M ℝ x⟯
          0 ∧
      ∀ t, wittenLaplacianSection o f t hkl =
        hodgeLaplacianSection o hkl + t • Q₁ + t ^ 2 • Q₂ := by
  -- The coefficients are read off from the values at `t = 1` and `t = -1`.
  have h (t : ℝ) :=
    wittenLaplacianSection_sub_hodgeLaplacianSection_mem_differentialOperators_zero o f t hkl
  refine ⟨(1 / 2 : ℝ) • ((wittenLaplacianSection o f 1 hkl - hodgeLaplacianSection o hkl) -
      (wittenLaplacianSection o f (-1) hkl - hodgeLaplacianSection o hkl)),
    (1 / 2 : ℝ) • ((wittenLaplacianSection o f 1 hkl - hodgeLaplacianSection o hkl) +
      (wittenLaplacianSection o f (-1) hkl - hodgeLaplacianSection o hkl)),
    Submodule.smul_mem _ _ (sub_mem (h 1) (h (-1))),
    Submodule.smul_mem _ _ (add_mem (h 1) (h (-1))), fun t ↦ ?_⟩
  ext s x : 2
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    ContMDiffSection.coe_add, ContMDiffSection.coe_sub, ContMDiffSection.coe_smul, Pi.add_apply,
    Pi.sub_apply, Pi.smul_apply, wittenLaplacianSection_apply_eq_wittenHessianEnd]
  module

/-- The Witten Laplacian is a differential operator of order at most two on the smooth sections of
the form bundle. -/
theorem wittenLaplacianSection_mem_differentialOperators_two :
    wittenLaplacianSection o f t hkl ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯
      Cₛ^∞⟮I; E [⋀^Fin k]→L[ℝ] ℝ, fun x : M ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial M ℝ x⟯
      Cₛ^∞⟮I; E [⋀^Fin k]→L[ℝ] ℝ, fun x : M ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial M ℝ x⟯ 2 := by
  simpa using add_mem (hodgeLaplacianSection_mem_differentialOperators_two o hkl)
    (differentialOperators_mono (by norm_num : 0 ≤ 2)
      (wittenLaplacianSection_sub_hodgeLaplacianSection_mem_differentialOperators_zero o f t hkl))

/-- **The Witten Laplacian is of Laplace type** with constant `1`, like the Hodge Laplacian: its
geometric principal symbol is `-‖ξ‖² Id`. In particular it is elliptic, in every degree and for
every `t`. -/
theorem isSectionLaplaceType_wittenLaplacianSection :
    IsSectionLaplaceType
      ⟨wittenLaplacianSection o f t hkl,
        wittenLaplacianSection_mem_differentialOperators_two o f t hkl⟩ 1 := by
  have h₀ :=
    wittenLaplacianSection_sub_hodgeLaplacianSection_mem_differentialOperators_zero o f t hkl
  convert (isSectionLaplaceType_hodgeLaplacianSection o hkl).add_of_mem_differentialOperators_one
    (Q := ⟨_, differentialOperators_mono (by norm_num : 0 ≤ 2) h₀⟩)
    (differentialOperators_mono (by norm_num : 0 ≤ 1) h₀) using 1
  exact Subtype.ext (add_sub_cancel _ _).symm

end Section

/-! ### The Witten Laplacian on test forms -/

namespace BundleTest

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [T2Space M] [LindelofSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  {m k l : ℕ} (o : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) M (Fin m))
  (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (t : ℝ)

/-- The Witten Laplacian acting on a test form is the Witten Laplacian of the compactly supported
form. -/
theorem toCompactlySupportedForms_localOperatorCLM_wittenLaplacianSection (hkl : k + l = m)
    (β : BundleTest 𝓘(ℝ, CoordinateSpace n) (CoordinateSpace n [⋀^Fin k]→L[ℝ] ℝ)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin k]→L[ℝ] Trivial M ℝ x)) :
    toCompactlySupportedForms M k
        (localOperatorCLM (wittenLaplacianSection o f t hkl)
          (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq
            (wittenLaplacianSection_mem_differentialOperators_two o f t hkl)) β) =
      compactlySupportedForms.wittenLaplacian o f t hkl (toCompactlySupportedForms M k β) := by
  refine Subtype.ext (Subtype.ext (funext fun x ↦ ?_))
  rw [toCompactlySupportedForms_apply, localOperatorCLM_apply, wittenLaplacianSection_apply,
    compactlySupportedForms.coe_wittenLaplacian, coe_toCompactlySupportedForms]

end BundleTest

end TauCeti
