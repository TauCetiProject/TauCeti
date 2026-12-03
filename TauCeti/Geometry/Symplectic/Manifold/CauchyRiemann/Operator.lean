/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Basic
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.ComplexTangentBundle
public import TauCeti.Geometry.Symplectic.Manifold.CauchyRiemann.Linearization
public import TauCeti.Topology.VectorBundle.Complex.Pullback
import TauCeti.Geometry.Manifold.VectorBundle.ComplexStructure
import TauCeti.Geometry.Manifold.VectorBundle.Pullback

/-!
# The linearized operator of a pseudoholomorphic curve

Let `f : S → N` be a smooth curve from a Riemann surface `S` into a manifold `N` with a smooth
almost complex structure `J`. Pulled back along `f`, the structure `J` is a continuous complex
structure `x ↦ J (f x)` on the pullback `f *ᵖ TN` of the tangent bundle
(`TauCeti.Bundle.ContinuousComplexStructure.pullback`), so these fibres, with `J (f x)` as
multiplication by `i`, form a complex vector bundle `f^*(TN, J)` over `S`. This file packages the
normalized linearization `TauCeti.normalizedManifoldCauchyRiemannLinearization` of the
Cauchy–Riemann equation of `f` as an operator `D_f` on the sections of this complex bundle
(`TauCeti.linearizedCauchyRiemannOperator`), with values in the one-forms on `S` with values in
`f^*(TN, J)`, and proves that it is a **real Cauchy–Riemann operator** in the sense of
McDuff–Salamon, Definition C.1.5, when `f` is pseudoholomorphic
(`TauCeti.isRealCauchyRiemannOperator_linearizedCauchyRiemannOperator`):

* its values are `(0,1)`-forms, `D_f ξ (i v) = -J (D_f ξ v)`, by the complex antilinearity of the
  linearization at a pseudoholomorphic point
  (`TauCeti.isComplexAntilinear_normalizedManifoldCauchyRiemannLinearization`);
* it is additive on sections differentiable at a point;
* it satisfies the Leibniz rule `D_f (g • ξ) = g • D_f ξ + (∂bar g) ⊗ ξ` for real functions `g`,
  where `((∂bar g) ⊗ ξ) v = ½ (dg v • ξ + dg (i v) • J ξ)`. The Leibniz remainder of the
  linearization, `½ (J (dg (i v) • ξ) - J (dg v • J ξ))`
  (`TauCeti.normalizedManifoldCauchyRiemannLinearization_fun_smul`), is this term because
  `J² = -1`.

Differentiability of a section of `f^*(TN, J)` is read in the charts of the complex bundle, which
differ from those of `f *ᵖ TN` by the complex linear part of the identity. A section differentiable
at a point in the complex charts is differentiable there as a section of `f *ᵖ TN`
(`TauCeti.Bundle.ContinuousComplexStructure.mdifferentiableAt_section_fiberEquiv`), because the
pulled-back structure is a smooth section of the endomorphism bundle
(`Bundle.Pullback.contMDiffAt_hom_section_iff`).

The target `J` need not be integrable, and `S` need not be compact. This is the operator `D_u` of
McDuff–Salamon, Proposition 3.1.1, whose Fredholm theory on a closed Riemann surface is that of
real Cauchy–Riemann operators (`TauCeti.IsRealCauchyRiemannOperator.isFredholm_sobolevSuccL`); it
is the map-direction derivative of the Cauchy–Riemann section whose surjectivity is the regularity
of the curve in transversality arguments.

## Main definitions

* `TauCeti.linearizedCauchyRiemannOperator`: the linearized operator `D_f` on the sections of the
  complex bundle `f^*(TN, J)`.

## Main results

* `TauCeti.fiberEquiv_linearizedCauchyRiemannOperator_apply`: `D_f ξ` is the normalized
  linearization of `f` in the direction of `ξ`, read in the real bundle `f *ᵖ TN`.
* `TauCeti.isRealCauchyRiemannOperator_linearizedCauchyRiemannOperator`: for a pseudoholomorphic
  curve into a boundaryless target, `D_f` is a real Cauchy–Riemann operator on `f^*(TN, J)`.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Section 3.1 (Proposition 3.1.1, the linearized operator) and Appendix C.1 (Definition C.1.5,
  real linear Cauchy–Riemann operators).
-/

public noncomputable section

open Bundle ContinuousLinearMap Set
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace TauCeti

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
  {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  (f : C^∞⟮𝓘(ℝ, ℂ), S; I, N⟯) (J : SmoothAlmostComplexStructure I N)

local notation "V" => ((f : S → N) *ᵖ (TangentSpace I))

/-- The complex structure `x ↦ J (f x)` on the pullback of the tangent bundle of `N` along `f`. -/
local notation "Jf" => (Bundle.ContinuousComplexStructure.pullback
  (ContMDiffAlmostComplexStructure.toContinuousComplexStructure
    (SmoothAlmostComplexStructure.toContMDiff J ⊤)) f)

/-- The **linearized Cauchy–Riemann operator** `D_f` of a curve `f` for an almost complex structure
`J` on the target, on the sections of the complex bundle `f^*(TN, J)`: at `x` it sends `ξ` to the
normalized linearization `TauCeti.normalizedManifoldCauchyRiemannLinearization` of `f` in the
direction of `ξ`, read as a section of `f *ᵖ TN`
(`TauCeti.fiberEquiv_linearizedCauchyRiemannOperator_apply`). For a pseudoholomorphic curve it is
a real Cauchy–Riemann operator
(`TauCeti.isRealCauchyRiemannOperator_linearizedCauchyRiemannOperator`). -/
def linearizedCauchyRiemannOperator :
    (Π x : S, (Jf).Fiber x) → Π x : S, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] (Jf).Fiber x :=
  fun ξ x ↦ (((Jf).fiberEquiv x).symm : V x →L[ℝ] (Jf).Fiber x).comp
    (normalizedManifoldCauchyRiemannLinearization f J (fun y ↦ (Jf).fiberEquiv y (ξ y)) x)

omit [FiniteDimensional ℝ E] in
/-- `D_f ξ` is the normalized linearization of `f` in the direction of `ξ`, read in the real bundle
`f *ᵖ TN`. -/
@[simp]
theorem fiberEquiv_linearizedCauchyRiemannOperator_apply (ξ : Π x : S, (Jf).Fiber x) (x : S)
    (v : TangentSpace 𝓘(ℝ, ℂ) x) :
    (Jf).fiberEquiv x (linearizedCauchyRiemannOperator f J ξ x v) =
      normalizedManifoldCauchyRiemannLinearization f J (fun y ↦ (Jf).fiberEquiv y (ξ y)) x v := by
  -- `D_f ξ x v` is by definition `fiberEquiv⁻¹` applied to the linearization.
  exact ((Jf).fiberEquiv x).apply_symm_apply _

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (Module.finrank ℝ E = 2 * Module.finrank ℂ G)]

omit [FiniteDimensional ℝ E] in
/-- The pulled-back structure at `x` is the structure `J` at `f x`. -/
private theorem pullback_toContinuousComplexStructure_apply (x : S) :
    (Jf) x = J.toEndomorphism (f x) :=
  ContinuousLinearMap.ext fun w ↦ by
    rw [Bundle.ContinuousComplexStructure.pullback_apply]
    exact (ContMDiffAlmostComplexStructure.toContinuousComplexStructure_apply _ (f x) w).trans
      (SmoothAlmostComplexStructure.toContMDiff_apply J ⊤ (f x) w)

variable (G) in
/-- A section of `f^*(TN, J)` differentiable at `x` in the complex charts is differentiable at `x`
as a section of `f *ᵖ TN`. -/
private theorem mdifferentiableAt_section_fiberEquiv {ξ : Π x : S, (Jf).Fiber x} {x : S}
    (hξ : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, G)) (fun y ↦ TotalSpace.mk' G y (ξ y)) x) :
    MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E))
      (fun y ↦ TotalSpace.mk' E (E := V) y ((Jf).fiberEquiv y (ξ y))) x :=
  (Jf).mdifferentiableAt_section_fiberEquiv G (by
    -- `x ↦ J (f x)` is smooth as a map along `f` into the endomorphism bundle of `TN`.
    have h := (Bundle.Pullback.contMDiffAt_hom_section_iff f (f.contMDiff x)
      (fun x ↦ J.toEndomorphism (f x))).2 (J.toEndomorphism.contMDiff.comp f.contMDiff x)
    convert h.mdifferentiableAt (by simp) using 3 with y
    rw [pullback_toContinuousComplexStructure_apply]) hξ

variable [IsManifold 𝓘(ℂ) ∞ S] [I.Boundaryless]

variable (G) in
/-- **The linearized operator of a pseudoholomorphic curve is a real Cauchy–Riemann operator**
(McDuff–Salamon, Proposition 3.1.1). For a smooth pseudoholomorphic curve `f` from a Riemann
surface into a boundaryless manifold with a smooth almost complex structure `J`, the linearized
operator `D_f` on the sections of the complex bundle `f^*(TN, J)` takes values in `(0,1)`-forms,
is additive on sections differentiable at a point, and satisfies the Leibniz rule
`D_f (g • ξ) = g • D_f ξ + (∂bar g) ⊗ ξ` for real functions `g` differentiable at that point. -/
theorem isRealCauchyRiemannOperator_linearizedCauchyRiemannOperator
    (hf : IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ S) J f) :
    IsRealCauchyRiemannOperator G (SmoothAlmostComplexStructure.ofComplexManifold ℂ S)
      (linearizedCauchyRiemannOperator f J) := by
  refine ⟨fun ξ x ↦ ?_, fun {ξ ξ' x} hξ hξ' ↦ ?_, fun {ξ g x} hξ hg ↦ ?_⟩
  · -- `D_f ξ (i v) = -J (D_f ξ v)` is the antilinearity of the linearization at `x`.
    rw [SmoothAlmostComplexStructure.isZeroOneForm_iff]
    intro v
    apply ((Jf).fiberEquiv x).injective
    rw [map_neg, (Jf).fiberEquiv_I_smul, fiberEquiv_linearizedCauchyRiemannOperator_apply,
      fiberEquiv_linearizedCauchyRiemannOperator_apply]
    beta_reduce
    rw [SmoothAlmostComplexStructure.toEndomorphism_ofComplexManifold,
      pullback_toContinuousComplexStructure_apply]
    -- The antilinearity is stated for multiplication by `i` as `lsmul ℝ ℂ Complex.I`, which is
    -- `Complex.I • id` applied to `v` by definition.
    exact (isComplexAntilinear_normalizedManifoldCauchyRiemannLinearization f J
      (fun y ↦ (Jf).fiberEquiv y (ξ y)) (hf.isPseudoholomorphicAt x)).apply v
  · have hsum : (fun y ↦ (Jf).fiberEquiv y ((ξ + ξ') y)) =
        (fun y ↦ (Jf).fiberEquiv y (ξ y)) + fun y ↦ (Jf).fiberEquiv y (ξ' y) :=
      funext fun y ↦ map_add _ _ _
    refine ContinuousLinearMap.ext fun v ↦ ((Jf).fiberEquiv x).injective ?_
    rw [add_apply, map_add, fiberEquiv_linearizedCauchyRiemannOperator_apply,
      fiberEquiv_linearizedCauchyRiemannOperator_apply,
      fiberEquiv_linearizedCauchyRiemannOperator_apply, hsum,
      normalizedManifoldCauchyRiemannLinearization_add f J
        (mdifferentiableAt_section_fiberEquiv f J G hξ)
        (mdifferentiableAt_section_fiberEquiv f J G hξ')]
    -- The value of a sum of linear maps at `v` is the sum of their values, by definition; the
    -- lemma `add_apply` does not match here since `v` is read in `TangentSpace 𝓘(ℝ, ℂ) x`.
    rfl
  · -- Both sides are `g x • D_f ξ v + ½ (dg v • ξ x + dg (i v) • J ξ x)`, since `J² = -1`.
    have hsmul : (fun y ↦ (Jf).fiberEquiv y ((g • ξ) y)) =
        fun y ↦ g y • (Jf).fiberEquiv y (ξ y) :=
      funext fun y ↦ by rw [Pi.smul_apply', map_smul]
    refine ContinuousLinearMap.ext fun v ↦ ((Jf).fiberEquiv x).injective ?_
    have hL := normalizedManifoldCauchyRiemannLinearization_fun_smul f J hg
      (mdifferentiableAt_section_fiberEquiv f J G hξ) v
    rw [add_apply, smul_apply, map_add, map_smul, fiberEquiv_linearizedCauchyRiemannOperator_apply,
      fiberEquiv_linearizedCauchyRiemannOperator_apply,
      SmoothAlmostComplexStructure.dbarSMulRight_apply, map_smul, map_add, map_smul, map_smul,
      (Jf).fiberEquiv_I_smul, hsmul, ← sub_eq_iff_eq_add', hL]
    beta_reduce
    rw [SmoothAlmostComplexStructure.toEndomorphism_ofComplexManifold,
      pullback_toContinuousComplexStructure_apply]
    -- With `T = J (f x)` acting on the pullback fibre, the two sides are
    -- `½ (T (b • u) - T (a • T u))` and `½ (a • u + b • T u)`, which agree since `T² = -1`.
    have key (T : V x →L[ℝ] V x) (hT : ∀ u, T (T u) = -u) (a b : ℝ) (u : V x) :
        (2⁻¹ : ℝ) • (T (b • u) - T (a • T u)) = (2⁻¹ : ℝ) • (a • u + b • T u) := by
      rw [map_smul, map_smul, hT]
      module
    -- Here `i v` appears as `Complex.I * v` and as `(Complex.I • id) v`, equal by definition.
    exact key (J.toEndomorphism (f x)) (J.apply_apply (f x)) _ _ _

end TauCeti
