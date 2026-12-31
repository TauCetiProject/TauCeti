/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.ZeroOne.Sections
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.ComplexTangentBundle
public import TauCeti.Geometry.Symplectic.Manifold.CauchyRiemann.Linearization
public import TauCeti.Topology.VectorBundle.Complex.Pullback
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import TauCeti.Geometry.Manifold.VectorBundle.ComplexStructure
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Pullback

/-!
# The linearized operator of a pseudoholomorphic curve

Let `f : S → N` be a smooth curve from a Riemann surface `S` into a manifold `N` with a smooth
almost complex structure `J`. Pulled back along `f`, the structure `J` is a continuous complex
structure `x ↦ J (f x)` on the pullback `f *ᵖ TN` of the tangent bundle
(`TauCeti.SmoothAlmostComplexStructure.pullbackComplexStructure`, built from
`TauCeti.Bundle.ContinuousComplexStructure.pullback`), so these fibres, with `J (f x)` as
multiplication by `i`, form a complex vector bundle `f^*(TN, J)` over `S`. This file defines, for
every smooth curve `f`, an operator `D_f` on the sections of this complex bundle
(`TauCeti.linearizedCauchyRiemannOperator`), with values in the one-forms on `S` with values in
`f^*(TN, J)`, by the chart formula of the normalized linearization
`TauCeti.normalizedManifoldCauchyRiemannLinearization`. Where `f` is pseudoholomorphic this is the
intrinsic linearized Cauchy–Riemann operator of `f`; away from such points its value depends on
the charts chosen at `x` and `f x`. The file proves that `D_f` is a **real Cauchy–Riemann
operator** in the sense of McDuff–Salamon, Definition C.1.5, when `f` is pseudoholomorphic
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
at a point in the complex charts is differentiable there as a section of `f *ᵖ TN`, because the
pulled-back structure is a differentiable section of the endomorphism bundle
(`Bundle.Pullback.contMDiffAt_hom_section_iff`); this is
`SmoothAlmostComplexStructure.mdifferentiableAt_pullbackComplexStructure_section_fiberEquiv`.

The target `J` need not be integrable, and `S` need not be compact. For a pseudoholomorphic `f`
this is the operator `D_u` of McDuff–Salamon, Proposition 3.1.1, the map-direction derivative of
the Cauchy–Riemann section whose surjectivity is the regularity of the curve in transversality
arguments.

For a pseudoholomorphic `f`, the operator `D_f` is moreover **smooth**: it sends smooth sections
of `f^*(TN, J)` to smooth one-forms
(`TauCeti.contMDiffCovariantDerivativeOn_linearizedCauchyRiemannOperator`). Read in `f *ᵖ TN`,
this is the smoothness of the linearization along a pseudoholomorphic curve
(`TauCeti.contMDiff_normalizedManifoldCauchyRiemannLinearization`); the identity of the fibres
carries it to the complex bundle, because the pulled-back structure is a smooth section of the
endomorphism bundle of `f *ᵖ TN`
(`TauCeti.SmoothAlmostComplexStructure.contMDiffAt_pullbackComplexStructure`,
`TauCeti.Bundle.ContinuousComplexStructure.contMDiff_hom_fiberEquiv_symm`). For the
same reason `f^*(TN, J)` is a smooth vector bundle
(`TauCeti.SmoothAlmostComplexStructure.contMDiffVectorBundle_pullbackComplexStructure`). So on a
closed Riemann surface the Fredholm theory of smooth real Cauchy–Riemann operators applies to
`D_f`: its Sobolev realizations `W^{k+1,p} → W^{k,p}`, `1 < p < ∞`, are Fredholm
(`TauCeti.IsRealCauchyRiemannOperator.isFredholm_sobolevSuccL`), with an index independent of `k`
and `p` (`TauCeti.IsRealCauchyRiemannOperator.index_sobolevSuccL_eq`).

## Main definitions

* `TauCeti.SmoothAlmostComplexStructure.pullbackComplexStructure`: the complex structure
  `x ↦ J (f x)` on `f *ᵖ TN`, whose fibres form the complex bundle `f^*(TN, J)`.
* `TauCeti.linearizedCauchyRiemannOperator`: the operator `D_f` on the sections of the complex
  bundle `f^*(TN, J)`, given by the chart formula of the linearization.
* `TauCeti.linearizedCauchyRiemannSmoothL`: for a pseudoholomorphic curve, `D_f` as a real linear
  map from the smooth sections of `f^*(TN, J)` to the smooth `(0,1)`-forms with values in it.

## Main results

* `TauCeti.fiberEquiv_linearizedCauchyRiemannOperator_apply`: `D_f ξ` is the normalized
  linearization of `f` in the direction of `ξ`, read in the real bundle `f *ᵖ TN`.
* `TauCeti.isRealCauchyRiemannOperator_linearizedCauchyRiemannOperator`: for a pseudoholomorphic
  curve into a boundaryless target, `D_f` is a real Cauchy–Riemann operator on `f^*(TN, J)`.
* `TauCeti.contMDiffCovariantDerivativeOn_linearizedCauchyRiemannOperator`: for a
  pseudoholomorphic curve into a boundaryless target, `D_f` sends smooth sections to smooth
  one-forms.
* `TauCeti.SmoothAlmostComplexStructure.contMDiffVectorBundle_pullbackComplexStructure`: along a
  `C^n` map, `f^*(TN, J)` is a `C^n` vector bundle.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Section 3.1 (Proposition 3.1.1, the linearized operator) and Appendix C.1 (Definition C.1.5,
  real linear Cauchy–Riemann operators).
-/

public noncomputable section

open Bundle ContinuousLinearMap Set
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace TauCeti

variable {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]

namespace SmoothAlmostComplexStructure

variable {X K : Type*} [TopologicalSpace X] [FunLike K X N] [ContinuousMapClass K X N]

/-- The **pullback of an almost complex structure** `J` along a continuous map `f`: the continuous
complex structure `x ↦ J (f x)` on the pullback `f *ᵖ TN` of the tangent bundle. Its fibres, with
`J (f x)` as multiplication by `i`, form the complex vector bundle `f^*(TN, J)`. -/
def pullbackComplexStructure (J : SmoothAlmostComplexStructure I N) (f : K) :
    Bundle.ContinuousComplexStructure E ((f : X → N) *ᵖ (TangentSpace I)) :=
  (J.toContMDiff ⊤).toContinuousComplexStructure.pullback f

/-- The pulled-back structure is the pullback of the continuous complex structure underlying `J`. -/
theorem pullbackComplexStructure_def (J : SmoothAlmostComplexStructure I N) (f : K) :
    J.pullbackComplexStructure f = (J.toContMDiff ⊤).toContinuousComplexStructure.pullback f :=
  (rfl)

/-- The pulled-back structure at `x` is the structure `J` at `f x`. -/
@[simp]
theorem pullbackComplexStructure_apply (J : SmoothAlmostComplexStructure I N) (f : K) (x : X) :
    J.pullbackComplexStructure f x = J.toEndomorphism (f x) := by
  rw [pullbackComplexStructure, Bundle.ContinuousComplexStructure.pullback_apply,
    toContMDiff_toContinuousComplexStructure_apply]

/-- The pulled-back structure at `x` acts on a tangent vector `v ∈ T_(f x) N` by `v ↦ J v`. The
fibre at `x` of the pullback bundle is `TangentSpace I (f x)` by definition; this lemma records the
identification. -/
theorem pullbackComplexStructure_apply_apply (J : SmoothAlmostComplexStructure I N) (f : K) (x : X)
    (v : ((f : X → N) *ᵖ (TangentSpace I)) x) :
    J.pullbackComplexStructure f x v = J.toEndomorphism (f x) v :=
  congrArg (fun L : TangentSpace I (f x) →L[ℝ] TangentSpace I (f x) ↦ L v)
    (pullbackComplexStructure_apply J f x)

variable {EX HX : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX] [TopologicalSpace HX]
  {IX : ModelWithCorners ℝ EX HX} [ChartedSpace HX X] [FiniteDimensional ℝ E]
  (G : Type*) [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (Module.finrank ℝ E = 2 * Module.finrank ℂ G)]

omit [FiniteDimensional ℝ E] in
/-- The pulled-back structure `x ↦ J (f x)` is a `C^n` section of the endomorphism bundle of
`f *ᵖ TN` at every point where `f` is `C^n`. -/
theorem contMDiffAt_pullbackComplexStructure (J : SmoothAlmostComplexStructure I N) {f : K}
    {n : ℕ∞} {x : X} (hf : ContMDiffAt IX I n f x) :
    ContMDiffAt IX (IX.prod 𝓘(ℝ, E →L[ℝ] E)) n
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun y ↦ ((f : X → N) *ᵖ (TangentSpace I)) y →L[ℝ]
          ((f : X → N) *ᵖ (TangentSpace I)) y) y (J.pullbackComplexStructure f y)) x := by
  have h := (Bundle.Pullback.contMDiffAt_hom_section_iff f hf
    (fun x ↦ J.toEndomorphism (f x))).2
      ((J.toEndomorphism.contMDiff (f x)).of_le (mod_cast le_top) |>.comp x hf)
  simpa only [pullbackComplexStructure_apply] using h

omit [FiniteDimensional ℝ E] in
/-- Along a `C^n` map `f`, the pulled-back structure `x ↦ J (f x)` is a `C^n` section of the
endomorphism bundle of `f *ᵖ TN`. -/
theorem contMDiff_pullbackComplexStructure (J : SmoothAlmostComplexStructure I N) {n : ℕ∞}
    (f : C^n⟮IX, X; I, N⟯) :
    ContMDiff IX (IX.prod 𝓘(ℝ, E →L[ℝ] E)) n
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x ↦ ((f : X → N) *ᵖ (TangentSpace I)) x →L[ℝ]
          ((f : X → N) *ᵖ (TangentSpace I)) x) x (J.pullbackComplexStructure f x)) :=
  fun x ↦ J.contMDiffAt_pullbackComplexStructure (f.contMDiff x)

/-- Along a `C^n` map `f`, the pulled-back structure `x ↦ J (f x)` acts as a `C^n` map on the
total space of `f *ᵖ TN`. -/
theorem contMDiff_totalSpace_pullbackComplexStructure (J : SmoothAlmostComplexStructure I N)
    {n : ℕ∞} (f : C^n⟮IX, X; I, N⟯) :
    ContMDiff (IX.prod 𝓘(ℝ, E)) (IX.prod 𝓘(ℝ, E)) n
      (fun p : TotalSpace E ((f : X → N) *ᵖ (TangentSpace I)) ↦
        TotalSpace.mk' E p.proj (J.pullbackComplexStructure f p.proj p.snd)) :=
  (contMDiff_hom_bundle_iff _).1 fun x ↦ J.contMDiffAt_pullbackComplexStructure (f.contMDiff x)

/-- Along a `C^n` map `f`, the complex bundle `f^*(TN, J)`, viewed as a real vector bundle, is a
`C^n` vector bundle. -/
instance contMDiffVectorBundle_pullbackComplexStructure (J : SmoothAlmostComplexStructure I N)
    {n : ℕ∞} (f : C^n⟮IX, X; I, N⟯) :
    letI := VectorBundle.restrictScalars ℝ ℂ G (J.pullbackComplexStructure f).Fiber
    ContMDiffVectorBundle n G (J.pullbackComplexStructure f).Fiber IX :=
  (J.pullbackComplexStructure f).contMDiffVectorBundle_fiber G
    fun x ↦ J.contMDiffAt_pullbackComplexStructure (f.contMDiff x)

/-- A section of `f^*(TN, J)` differentiable at `x` in its complex charts is differentiable at `x`
as a section of `f *ᵖ TN`, when `f` is `C¹` at `x`: the pulled-back structure is then a
differentiable section of the endomorphism bundle of `f *ᵖ TN`
(`TauCeti.SmoothAlmostComplexStructure.contMDiffAt_pullbackComplexStructure`). -/
theorem mdifferentiableAt_pullbackComplexStructure_section_fiberEquiv
    (J : SmoothAlmostComplexStructure I N) {f : K} {x : X} (hf : ContMDiffAt IX I 1 f x)
    {ξ : Π x : X, (J.pullbackComplexStructure f).Fiber x}
    (hξ : MDifferentiableAt IX (IX.prod 𝓘(ℝ, G)) (fun y ↦ TotalSpace.mk' G y (ξ y)) x) :
    MDifferentiableAt IX (IX.prod 𝓘(ℝ, E))
      (fun y ↦ TotalSpace.mk' E (E := (f : X → N) *ᵖ (TangentSpace I)) y
        ((J.pullbackComplexStructure f).fiberEquiv y (ξ y))) x :=
  (J.pullbackComplexStructure f).mdifferentiableAt_section_fiberEquiv G
    ((J.contMDiffAt_pullbackComplexStructure (n := 1) hf).mdifferentiableAt one_ne_zero) hξ

end SmoothAlmostComplexStructure

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [FiniteDimensional ℝ E]
  (f : C^∞⟮𝓘(ℝ, ℂ), S; I, N⟯) (J : SmoothAlmostComplexStructure I N)

local notation "V" => ((f : S → N) *ᵖ (TangentSpace I))

/-- The complex structure `x ↦ J (f x)` on the pullback of the tangent bundle of `N` along `f`. -/
local notation "Jf" => (SmoothAlmostComplexStructure.pullbackComplexStructure J f)

/-- The **linearized Cauchy–Riemann operator** `D_f` of a curve `f` for an almost complex structure
`J` on the target, on the sections of the complex bundle `f^*(TN, J)`. It is defined for every
smooth `f` by the chart formula: at `x` it sends `ξ` to the normalized linearization
`TauCeti.normalizedManifoldCauchyRiemannLinearization` of `f` in the direction of `ξ`, read as a
section of `f *ᵖ TN` (`TauCeti.fiberEquiv_linearizedCauchyRiemannOperator_apply`). At points where
`f` is pseudoholomorphic this is the intrinsic linearized operator; elsewhere its value depends on
the charts chosen at `x` and `f x`. For a pseudoholomorphic curve it is a real Cauchy–Riemann
operator (`TauCeti.isRealCauchyRiemannOperator_linearizedCauchyRiemannOperator`). -/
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

omit [FiniteDimensional ℝ E] [IsManifold I ∞ N] in
/-- The value at a tangent vector `v` of a sum of maps `ℂ →L[ℝ] f *ᵖ TN`, such as linearizations:
the tangent space `TangentSpace 𝓘(ℝ, ℂ) x` is `ℂ` only by definition, so `add_apply` does not
match it. -/
private theorem add_apply_tangentSpace {x : S} (φ ψ : ℂ →L[ℝ] V x)
    (v : TangentSpace 𝓘(ℝ, ℂ) x) : (φ + ψ) v = φ v + ψ v :=
  add_apply φ ψ v

variable [IsManifold 𝓘(ℂ) ∞ S]

variable [I.Boundaryless]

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
  -- A section of `f^*(TN, J)` differentiable in its complex charts is differentiable in `f *ᵖ TN`.
  have hdiff {ξ : Π x : S, (Jf).Fiber x} {x : S}
      (hξ : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, G))
        (fun y ↦ TotalSpace.mk' G y (ξ y)) x) :=
    J.mdifferentiableAt_pullbackComplexStructure_section_fiberEquiv G
      ((f.contMDiff x).of_le (by simp)) hξ
  refine ⟨fun ξ x ↦ ?_, fun {ξ ξ' x} hξ hξ' ↦ ?_, fun {ξ g x} hξ hg ↦ ?_⟩
  · -- `D_f ξ (i v) = -J (D_f ξ v)` is the antilinearity of the linearization at `x`.
    rw [SmoothAlmostComplexStructure.isZeroOneForm_iff]
    intro v
    have h (w : ℂ) := (isComplexAntilinear_normalizedManifoldCauchyRiemannLinearization f J
      (fun y ↦ (Jf).fiberEquiv y (ξ y)) (hf.isPseudoholomorphicAt x)).apply w
    simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.lsmul_apply, smul_eq_mul] at h
    apply ((Jf).fiberEquiv x).injective
    rw [map_neg, (Jf).fiberEquiv_I_smul, fiberEquiv_linearizedCauchyRiemannOperator_apply,
      fiberEquiv_linearizedCauchyRiemannOperator_apply]
    simp only [SmoothAlmostComplexStructure.ofComplexManifold_apply_tangentSpace,
      SmoothAlmostComplexStructure.pullbackComplexStructure_apply]
    exact h v
  · have hsum : (fun y ↦ (Jf).fiberEquiv y ((ξ + ξ') y)) =
        (fun y ↦ (Jf).fiberEquiv y (ξ y)) + fun y ↦ (Jf).fiberEquiv y (ξ' y) :=
      funext fun y ↦ map_add _ _ _
    refine ContinuousLinearMap.ext fun v ↦ ((Jf).fiberEquiv x).injective ?_
    rw [add_apply, map_add, fiberEquiv_linearizedCauchyRiemannOperator_apply,
      fiberEquiv_linearizedCauchyRiemannOperator_apply,
      fiberEquiv_linearizedCauchyRiemannOperator_apply, hsum,
      normalizedManifoldCauchyRiemannLinearization_add f J (hdiff hξ) (hdiff hξ'),
      add_apply_tangentSpace]
  · -- Both sides are `g x • D_f ξ v + ½ (dg v • ξ x + dg (i v) • J ξ x)`, since `J² = -1`.
    have hsmul : (fun y ↦ (Jf).fiberEquiv y ((g • ξ) y)) =
        fun y ↦ g y • (Jf).fiberEquiv y (ξ y) :=
      funext fun y ↦ by rw [Pi.smul_apply', map_smul]
    refine ContinuousLinearMap.ext fun v ↦ ((Jf).fiberEquiv x).injective ?_
    have hL := normalizedManifoldCauchyRiemannLinearization_fun_smul f J hg (hdiff hξ) v
    rw [← SmoothAlmostComplexStructure.pullbackComplexStructure_apply J f x] at hL
    simp only [add_apply, smul_apply, map_add, map_smul,
      fiberEquiv_linearizedCauchyRiemannOperator_apply,
      Bundle.ContinuousComplexStructure.fiberEquiv_dbarSMulRight_apply, hsmul,
      SmoothAlmostComplexStructure.ofComplexManifold_apply_tangentSpace]
    rw [← sub_eq_iff_eq_add', hL]
    -- With `T = J (f x)` acting on the fibre of `f *ᵖ TN`, the two sides are
    -- `½ (T (b • u) - T (a • T u))` and `½ (a • u + b • T u)`, which agree since `T² = -1`.
    have key (T : V x →L[ℝ] V x) (hT : ∀ u, T (T u) = -u) (a b : ℝ) (u : V x) :
        (2⁻¹ : ℝ) • (T (b • u) - T (a • T u)) = (2⁻¹ : ℝ) • (a • u + b • T u) := by
      rw [map_smul, map_smul, hT]
      module
    exact key _ ((Jf).apply_apply x) _ _ _

/-- `f^*(TN, J)` as a real vector bundle, by restriction of scalars. -/
local instance : VectorBundle ℝ G (Jf).Fiber := VectorBundle.restrictScalars ℝ ℂ G (Jf).Fiber

variable (G) in
/-- **The linearized operator of a pseudoholomorphic curve is smooth.** For a smooth
pseudoholomorphic curve `f` from a Riemann surface into a boundaryless manifold with a smooth almost
complex structure `J`, the linearized operator `D_f` sends smooth sections of the complex bundle
`f^*(TN, J)` to smooth `f^*(TN, J)`-valued one-forms. Together with
`TauCeti.isRealCauchyRiemannOperator_linearizedCauchyRiemannOperator`, this is what the Fredholm
theory of smooth real Cauchy–Riemann operators on closed surfaces asks of `D_f`. -/
theorem contMDiffCovariantDerivativeOn_linearizedCauchyRiemannOperator
    (hf : IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ S) J f) :
    ContMDiffCovariantDerivativeOn G ∞ (linearizedCauchyRiemannOperator f J) univ where
  contMDiff {ξ} hξ := by
    have hJ (x : S) := J.contMDiffAt_pullbackComplexStructure (f.contMDiff x)
    -- Read in `f *ᵖ TN`, the section `ξ` is smooth, hence so is its linearization.
    have hL := contMDiff_normalizedManifoldCauchyRiemannLinearization f J hf
      ((Jf).contMDiff_section_fiberEquiv G hJ
        ((contMDiffOn_univ.1 hξ).of_le (mod_cast le_self_add)))
    -- The identity of the fibres `f *ᵖ TN → f^*(TN, J)` is a smooth bundle map, so composing
    -- with it reads the linearization in the complex bundle without losing smoothness.
    have hI := (Jf).contMDiff_hom_fiberEquiv_symm G hJ
    exact fun x _ ↦ ((hI x).clm_bundle_comp (V₁ := TangentSpace 𝓘(ℝ, ℂ)) (hL x)).contMDiffWithinAt

section SmoothL

variable {f J} (hf : IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ S) J f)

variable (G) in
/-- The linearized operator `D_f` of a pseudoholomorphic curve on smooth sections: the real linear
map `ξ ↦ D_f ξ` from the smooth sections of `f^*(TN, J)` to the smooth `(0,1)`-forms with values in
it. -/
def linearizedCauchyRiemannSmoothL :
    Cₛ^∞⟮𝓘(ℝ, ℂ); G, (Jf).Fiber⟯ →ₗ[ℝ] smoothZeroOneSections G (Jf).Fiber :=
  (isRealCauchyRiemannOperator_linearizedCauchyRiemannOperator f J G hf).smoothL
    (contMDiffCovariantDerivativeOn_linearizedCauchyRiemannOperator f J G hf)

variable (G) in
/-- `TauCeti.linearizedCauchyRiemannSmoothL` is the action of the real Cauchy–Riemann operator
`TauCeti.linearizedCauchyRiemannOperator` on smooth sections. -/
theorem linearizedCauchyRiemannSmoothL_def :
    linearizedCauchyRiemannSmoothL G hf =
      (isRealCauchyRiemannOperator_linearizedCauchyRiemannOperator f J G hf).smoothL
        (contMDiffCovariantDerivativeOn_linearizedCauchyRiemannOperator f J G hf) :=
  (rfl)

@[simp]
theorem linearizedCauchyRiemannSmoothL_apply (ξ : Cₛ^∞⟮𝓘(ℝ, ℂ); G, (Jf).Fiber⟯) (x : S) :
    (linearizedCauchyRiemannSmoothL G hf ξ).val x = linearizedCauchyRiemannOperator f J ξ x := by
  rw [linearizedCauchyRiemannSmoothL_def, IsRealCauchyRiemannOperator.smoothL_apply]

/-- A smooth section `ξ` lies in the kernel of `D_f` exactly when `D_f ξ` vanishes on every tangent
vector. -/
theorem mem_ker_linearizedCauchyRiemannSmoothL_iff {ξ : Cₛ^∞⟮𝓘(ℝ, ℂ); G, (Jf).Fiber⟯} :
    ξ ∈ LinearMap.ker (linearizedCauchyRiemannSmoothL G hf) ↔
      ∀ x v, linearizedCauchyRiemannOperator f J ξ x v = 0 := by
  rw [LinearMap.mem_ker, Subtype.ext_iff]
  refine ⟨fun h x v ↦ ?_, fun h ↦ ?_⟩
  · rw [← linearizedCauchyRiemannSmoothL_apply hf, h]
    simp
  · ext x v
    rw [linearizedCauchyRiemannSmoothL_apply, h x v]
    simp

end SmoothL

end TauCeti
