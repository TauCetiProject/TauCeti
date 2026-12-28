/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
public import TauCeti.Geometry.Manifold.VectorBundle.TotalSpace.FiberDeriv
public import TauCeti.Geometry.Symplectic.Manifold.JHolomorphic
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.LinearAlgebra.Complex.Module

/-!
# The almost complex structure read in the fibres of an exponential map

Let `(X, J)` be an almost complex manifold, `E → B` a real vector bundle and `e` a map from the
total space of `E` to `X`, such as the exponential map of a metric on `X` restricted to the tangent
spaces at the points of a submanifold `B`. At every `x ∈ E_b` where the derivative `D` of the
restriction of `e` to the fibre `E_b` (`TauCeti.fiberDeriv`) is invertible, `J` can be read in the
fibre as the endomorphism

`J'_b(x) = D⁻¹ ∘ J(e(b, x)) ∘ D`

of `E_b` (`TauCeti.fiberStructure`). It is the unique endomorphism that `D` intertwines with `J`
(`TauCeti.fiberStructure_apply_eq_iff`), and it squares to `-1`
(`TauCeti.fiberStructure_apply_apply`). A solution `u` of the Cauchy--Riemann equation
`∂ₛu + J'_b(u) ∂ₜu = 0` in the vector space `E_b` therefore gives the pseudoholomorphic curve
`z ↦ e(b, u z)` in `X` (`TauCeti.isPseudoholomorphicAt_comp_totalSpaceMk_comp`). In this way a
nonlinear problem for discs in `X` through the points of `B` becomes a family of problems in the
fibres of `E`.

The derivative `D` loses one order of differentiability: if `e` is of class `C^n` at a vector `v₀`
with invertible fibre derivative there, and `m + 1 ≤ n` with `m ≤ ∞`, then `J'` is of class `C^m`
at `v₀`, as a map from the total space of `E` to the endomorphism bundle of `E`
(`TauCeti.contMDiffAt_fiberStructure`).

## Main definitions

* `TauCeti.fiberStructure`: an almost complex structure read in the fibres of the bundle.

## Main results

* `TauCeti.fiberStructure_apply_eq_iff`, `TauCeti.fiberStructure_of_not_isInvertible`: the
  characterization of the fibrewise structure where the fibre derivative is invertible, and its junk
  value elsewhere.
* `TauCeti.isPseudoholomorphicAt_comp_totalSpaceMk_comp`: solutions of the Cauchy--Riemann
  equation in a fibre give pseudoholomorphic curves.
* `TauCeti.contMDiffAt_fiberStructure`: regularity of the fibrewise structure.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  AMS Colloquium Publications 52, 2012, Section 2.1 and Appendix E.
* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918.
-/

public noncomputable section

open Bundle Set Function Filter
open scoped Topology Manifold ContDiff

namespace TauCeti

variable {B F : Type*} {E : B → Type*} [∀ b, NormedAddCommGroup (E b)] [∀ b, NormedSpace ℝ (E b)]
  {EX : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX] {HX : Type*} [TopologicalSpace HX]
  {IX : ModelWithCorners ℝ EX HX} {X : Type*} [TopologicalSpace X] [ChartedSpace HX X]

variable [IsManifold IX ∞ X]

/-- The almost complex structure `J` of `X` read in the fibre `E_b` through a map `e` from the total
space of `E` to `X`: at `x ∈ E_b` it is `D⁻¹ ∘ J(e(b, x)) ∘ D`, for the derivative
`D = fiberDeriv IX e b x` of `e` along the fibre. Where `D` is not invertible this is the junk value
`0`. -/
def fiberStructure (J : SmoothAlmostComplexStructure IX X) (e : TotalSpace F E → X) (b : B)
    (x : E b) : E b →L[ℝ] E b :=
  (fiberDeriv IX e b x).inverse ∘L J.toEndomorphism (e ⟨b, x⟩) ∘L fiberDeriv IX e b x

/-- The defining formula of the structure read in the fibres. -/
theorem fiberStructure_def (J : SmoothAlmostComplexStructure IX X) (e : TotalSpace F E → X) (b : B)
    (x : E b) : fiberStructure J e b x =
      (fiberDeriv IX e b x).inverse ∘L J.toEndomorphism (e ⟨b, x⟩) ∘L fiberDeriv IX e b x :=
  (rfl)

section Algebra

variable {J : SmoothAlmostComplexStructure IX X} {e : TotalSpace F E → X} {b : B} {x : E b}

/-- Where the fibre derivative is not invertible, the structure read in the fibre is the junk value
`0`. -/
theorem fiberStructure_of_not_isInvertible (h : ¬(fiberDeriv IX e b x).IsInvertible) :
    fiberStructure J e b x = 0 := by
  rw [fiberStructure_def, ContinuousLinearMap.inverse_of_not_isInvertible h,
    ContinuousLinearMap.zero_comp]

/-- An invertible fibre derivative intertwines the structure read in the fibre with `J`. -/
theorem fiberDeriv_fiberStructure_apply (h : (fiberDeriv IX e b x).IsInvertible) (w : E b) :
    fiberDeriv IX e b x (fiberStructure J e b x w) = J (e ⟨b, x⟩) (fiberDeriv IX e b x w) :=
  h.self_apply_inverse _

/-- The structure read in the fibre is characterized by the property that an invertible fibre
derivative intertwines it with `J`. -/
theorem fiberStructure_apply_eq_iff (h : (fiberDeriv IX e b x).IsInvertible) {w w' : E b} :
    fiberStructure J e b x w = w' ↔
      fiberDeriv IX e b x w' = J (e ⟨b, x⟩) (fiberDeriv IX e b x w) := by
  rw [← fiberDeriv_fiberStructure_apply h, h.injective.eq_iff, eq_comm]

/-- The structure read in the fibre squares to `-1` where the fibre derivative is invertible. -/
theorem fiberStructure_apply_apply (h : (fiberDeriv IX e b x).IsInvertible) (w : E b) :
    fiberStructure J e b x (fiberStructure J e b x w) = -w := by
  rw [fiberStructure_apply_eq_iff h, fiberDeriv_fiberStructure_apply h, J.apply_apply, map_neg]

/-- **From the Cauchy--Riemann equation in a fibre to pseudoholomorphic curves.** If `u` maps to the
fibre `E_b` and satisfies `∂ₛu + J'(u) ∂ₜu = 0` at `z`, for the structure `J'` read in the fibre
through `e`, then `z ↦ e(b, u z)` is pseudoholomorphic at `z`, provided the derivative of `e` along
the fibre at `u z` is invertible. -/
theorem isPseudoholomorphicAt_comp_totalSpaceMk_comp {u : ℂ → E b} {u' : ℂ →L[ℝ] E b} {z : ℂ}
    (hu : HasFDerivAt u u' z)
    (hCR : u' 1 + fiberStructure J e b (u z) (u' Complex.I) = 0)
    (h : (fiberDeriv IX e b (u z)).IsInvertible) :
    IsPseudoholomorphicAt (SmoothAlmostComplexStructure.ofComplexManifold ℂ ℂ) J
      (fun z ↦ e ⟨b, u z⟩) z := by
  -- an invertible fibre derivative is not the junk value `0`, unless the fibre is zero
  have he : MDifferentiableAt 𝓘(ℝ, E b) IX (fun y : E b ↦ e ⟨b, y⟩) (u z) := by
    by_contra hne
    have hinj := h.injective
    rw [fiberDeriv_zero_of_not_mdifferentiableAt hne] at hinj
    have : Subsingleton (E b) := ⟨fun _ _ ↦ hinj rfl⟩
    exact hne (mdifferentiableAt_const.congr_of_eventuallyEq
      (.of_forall fun y ↦ congrArg (fun y ↦ e ⟨b, y⟩) (Subsingleton.elim y (u z))))
  refine isPseudoholomorphicAt_of_hasMFDerivAt (he.hasMFDerivAt_fiberDeriv.comp z hu.hasMFDerivAt)
    fun w ↦ ?_
  -- the Cauchy--Riemann equation says that `u'` intertwines `I` with the structure in the fibre
  have key := ((u' : ℂ →ₗ[ℝ] E b).forall_apply_I_mul_eq_iff
    (A := (fiberStructure J e b (u z) : E b →ₗ[ℝ] E b)) (fiberStructure_apply_apply h)).2 hCR w
  exact (congrArg (fun y ↦ fiberDeriv IX e b (u z) (u' y))
    (SmoothAlmostComplexStructure.ofComplexManifold_apply (E := ℂ) z w)).trans
    ((congrArg (fiberDeriv IX e b (u z)) key).trans (fiberDeriv_fiberStructure_apply h (u' w)))

end Algebra

section Regularity

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ EB H} [TopologicalSpace B] [ChartedSpace H B]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace (TotalSpace F E)]
  [FiberBundle F E] [VectorBundle ℝ F E]

/-- **Regularity of the structure read in the fibres.** If `e` is of class `C^n` at the vector `v₀`,
with invertible fibre derivative there, and `m + 1 ≤ n` and `m ≤ ∞`, then the almost complex
structure read in the fibres through `e` is of class `C^m` at `v₀`, as a map to the endomorphism
bundle of `E`. -/
theorem contMDiffAt_fiberStructure [CompleteSpace F] {m n : ℕ∞ω} [IsManifold I n B]
    [ContMDiffVectorBundle n F E I] {J : SmoothAlmostComplexStructure IX X}
    {e : TotalSpace F E → X} {v₀ : TotalSpace F E} (hmn : m + 1 ≤ n) (hm : m ≤ ∞)
    (he : ContMDiffAt (I.prod 𝓘(ℝ, F)) IX n e v₀)
    (hinv : (fiberDeriv IX e v₀.proj v₀.snd).IsInvertible) :
    ContMDiffAt (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F →L[ℝ] F)) m
      (fun v : TotalSpace F E ↦ (⟨v.proj, fiberStructure J e v.proj v.snd⟩ :
        TotalSpace (F →L[ℝ] F) fun b ↦ E b →L[ℝ] E b)) v₀ := by
  have hmn' : m ≤ n := le_self_add.trans hmn
  have : ContMDiffVectorBundle m F E I := .of_le hmn'
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_proj E, ?_⟩
  have hbX : e v₀ ∈ (trivializationAt EX (TangentSpace IX) (e v₀)).baseSet :=
    mem_baseSet_trivializationAt EX (TangentSpace IX) (e v₀)
  -- the fibre derivative, its inverse and the structure of `X`, read in trivializations
  have hP := contMDiffAt_inCoordinates_fiberDeriv (m := m) hmn he
  have hPi := ContMDiffWithinAt.inCoordinates_clm_inverse (b₁ := TotalSpace.proj) (b₂ := e)
    (ϕ := fun v ↦ fiberDeriv IX e v.proj v.snd) (contMDiffWithinAt_univ.2 hP) hinv
  have hQ := ((contMDiffAt_hom_bundle _).1 ((J.toEndomorphism.contMDiff (e v₀)).of_le hm)).2.comp
    v₀ (he.of_le hmn')
  refine ((contMDiffWithinAt_univ.1 hPi).clm_comp (hQ.clm_comp hP)).congr_of_eventuallyEq ?_
  filter_upwards [he.continuousAt.eventually_mem
    ((trivializationAt EX (TangentSpace IX) (e v₀)).open_baseSet.mem_nhds hbX)] with ⟨b, x⟩ hvX
  rw [fiberStructure_def, ContinuousLinearMap.inCoordinates_comp _ _ hvX,
    ContinuousLinearMap.inCoordinates_comp _ _ hvX]
  -- the sides differ only by the composite with `e` and the projections of `⟨b, x⟩`
  simp only [Function.comp_apply]

end Regularity

end TauCeti
