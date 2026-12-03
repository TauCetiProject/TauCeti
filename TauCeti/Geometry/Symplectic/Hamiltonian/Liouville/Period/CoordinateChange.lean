/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.ActionAngle.Translate
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.IntegralAffine
public import TauCeti.Geometry.Symplectic.Hamiltonian.Liouville.Period.GlobalActionAngle

/-!
# Changes of global action–angle coordinates

Let `σ` be a symplectic form on a boundaryless manifold `M`, let `π : M → B` be a regular
Lagrangian torus fibration (`TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration`)
and let `p > 0`. Global action–angle coordinates are an injective local diffeomorphism
`Φ : M → T*(ι → ℝ/pℤ)` pulling the canonical form `ω = ∑ j, dθ_j ∧ dI_j` back to `σ`, with actions
`I ∘ Φ = a ∘ π`. Over a preconnected base, two such charts differ by an integral affine change of
the actions and an angle gauge `g`, smooth modulo `p ℤ^ι` and closed in the new actions,
`(θ, I) ↦ (θ P⁻¹ + g, P I + b₀)` with `P ∈ GL(ι, ℤ)`
(`IsLagrangianTorusFibration.exists_eq_mulVec_add_and_apply_eq_actionAngleCover_of_actionAngle`).
This file proves the converse: every such change of a chart is again a chart, so these changes
describe all global action–angle coordinates of the fibration.

* **Angle gauges.** If `G : B → Tⁿ` is smooth and closed in the actions,
  `dG(v) ⬝ᵥ da(w) = dG(w) ⬝ᵥ da(v)`, then translating the angles of `Φ` by `G ∘ π`,
  `x ↦ T(G(π x), Φ x)` (`TauCeti.CotangentBundle.translateAngles`), is a local diffeomorphism
  (`IsLagrangianTorusFibration.isLocalDiffeomorph_translateAngles_of_actionAngle`) pulling `ω`
  back to `σ`
  (`IsLagrangianTorusFibration.mpullback_translateAngles_symplecticForm_of_actionAngle`),
  with the same actions, and it is injective when `Φ` is
  (`IsLagrangianTorusFibration.injective_translateAngles_of_actionAngle`). The closedness
  condition is necessary: the translated chart pulls `ω` back to `σ + ∑ j, d(G_j ∘ π) ∧ d(a_j ∘ π)`
  (`TauCeti.CotangentBundle.eval₂_mpullback_translateAngles_symplecticForm`). The class
  `G = [∇S ∘ a]` of the gradient of a smooth function `S` of the actions is closed, by the symmetry
  of the Hessian.
* **Integral affine changes.** The integral affine change
  `TauCeti.CotangentBundle.integralAffineDiffeomorph` is a symplectomorphism of `T*Tⁿ`, so composing
  with it gives a chart with actions changed by the corresponding integral affine map.

Together
(`IsLagrangianTorusFibration.exists_actionAngle_translateAngles_integralAffineDiffeomorph`): for
`P ∈ GL(ι, ℤ)`, `b₀ : ι → ℝ` and a gauge `g : B → ℝ^ι`, smooth modulo `p ℤ^ι` and closed in the
actions `a' = P a + b₀`, there are global action–angle coordinates `Φ'` with actions `a' ∘ π`
which, at every point with `Φ x = κ(θ, a(π x))`, are `Φ' x = κ(θ P⁻¹ + g(π x), a'(π x))`. With
the uniqueness theorem, the global action–angle coordinates of a fibration over a preconnected
base, once one exists, are exactly the charts obtained from one of them in this way.

## Main results

All in the namespace `TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration`.

* `isLocalDiffeomorph_translateAngles_of_actionAngle`,
  `mpullback_translateAngles_symplecticForm_of_actionAngle`,
  `injective_translateAngles_of_actionAngle`, `injOn_translateAngles_of_actionAngle`: translating
  the angles of action–angle coordinates by a closed gauge gives action–angle coordinates.
* `exists_actionAngle_translateAngles_integralAffineDiffeomorph`: every integral affine change
  together with a closed angle gauge turns global action–angle coordinates into global
  action–angle coordinates.

## References

* J. J. Duistermaat, *On global action-angle coordinates*, Comm. Pure Appl. Math. 33 (1980),
  687–706, Section 2 (the ambiguity of action-angle coordinates).
* V. I. Arnold, *Mathematical Methods of Classical Mechanics*, 2nd ed., Graduate Texts in
  Mathematics 60, Springer, 1989, Section 50 (action-angle variables).
-/

public section

noncomputable section

open Bundle (TotalSpace)
open Function Set
open scoped ContDiff Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration

open CotangentBundle Matrix

variable {E H M F H' B : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [BoundarylessManifold I M] [I.Boundaryless]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace H']
  {J : ModelWithCorners ℝ F H'} [TopologicalSpace B] [ChartedSpace H' B] [IsManifold J ∞ B]
  [T2Space B]
  {σ : SmoothTwoForm I M} {hσ : σ.IsNondegenerate} {π : M → B}
  {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ℝ) [Fact (0 < p)] {a : B → ι → ℝ}
  {Φ : M → CotangentBundle (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (ι → AddCircle p)}
  {G : B → ι → AddCircle p}

variable (h : hσ.IsLagrangianTorusFibration J π)
  (hΦ : IsLocalDiffeomorph I
    ((ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod 𝓘(ℝ, (ι → ℝ) →L[ℝ] ℝ)) ∞ Φ)
  (hΦσ : SmoothForm.mpullback Φ hΦ.contMDiff
    (CotangentBundle.symplecticForm (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (ι → AddCircle p)) =
      σ)
  (hΦa : ∀ y, torusActions p (Φ y) = a (π y))

/-! ### Translating the angles by a closed gauge -/

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] [FiniteDimensional ℝ F]
  [IsManifold J ∞ B] [T2Space B] in
include h hΦ hΦa in
/-- A gauge `G` closed in the actions `a` on the base gives, on `M`, a gauge `G ∘ π` closed in the
actions `I ∘ Φ = a ∘ π`. -/
private theorem mfderiv_comp_dotProduct_comm_of_actionAngle
    (hG : ContMDiff J (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) ∞ G)
    (hGs : ∀ b v w, mfderiv J (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) G b v ⬝ᵥ
        mfderiv J 𝓘(ℝ, ι → ℝ) a b w =
      mfderiv J (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) G b w ⬝ᵥ mfderiv J 𝓘(ℝ, ι → ℝ) a b v)
    (y : M) (v w : TangentSpace I y) :
    mfderiv I (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (G ∘ π) y v ⬝ᵥ
        mfderiv I 𝓘(ℝ, ι → ℝ) (torusActions p ∘ Φ) y w =
      mfderiv I (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (G ∘ π) y w ⬝ᵥ
          mfderiv I 𝓘(ℝ, ι → ℝ) (torusActions p ∘ Φ) y v := by
  have ha := (h.contMDiff_of_actionAngle p hΦ hΦa (π y)).mdifferentiableAt (n := ∞) (by simp)
  have hGy := (hG (π y)).mdifferentiableAt (n := ∞) (by simp)
  have hπ := h.mdifferentiableAt y
  rw [show torusActions p ∘ Φ = a ∘ π from funext hΦa, mfderiv_comp_apply y hGy hπ,
    mfderiv_comp_apply y hGy hπ, mfderiv_comp_apply y ha hπ, mfderiv_comp_apply y ha hπ]
  exact hGs (π y) _ _

omit [T2Space M] [FiniteDimensional ℝ F] [IsManifold J ∞ B] [T2Space B] in
include h hΦ hΦa in
/-- **Translating the angles by a closed gauge gives a local diffeomorphism.** If `G : B → Tⁿ` is
smooth and closed in the actions `a` of action–angle coordinates `Φ`, then `x ↦ T(G(π x), Φ x)` is
a local diffeomorphism. -/
theorem isLocalDiffeomorph_translateAngles_of_actionAngle
    (hG : ContMDiff J (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) ∞ G)
    (hGs : ∀ b v w, mfderiv J (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) G b v ⬝ᵥ
        mfderiv J 𝓘(ℝ, ι → ℝ) a b w =
      mfderiv J (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) G b w ⬝ᵥ mfderiv J 𝓘(ℝ, ι → ℝ) a b v) :
    IsLocalDiffeomorph I ((ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod 𝓘(ℝ, (ι → ℝ) →L[ℝ] ℝ)) ∞
      (fun x ↦ translateAngles p (G (π x)) (Φ x)) :=
  isLocalDiffeomorph_translateAngles p (hG.comp h.contMDiff) hΦ
    (h.mfderiv_comp_dotProduct_comm_of_actionAngle p hΦ hΦa hG hGs)

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] [FiniteDimensional ℝ F]
  [IsManifold J ∞ B] [T2Space B] in
include h hΦ hΦσ hΦa in
/-- **Translating the angles by a closed gauge keeps the symplectic form.** If `G : B → Tⁿ` is
smooth and closed in the actions `a` of action–angle coordinates `Φ`, then `x ↦ T(G(π x), Φ x)`
pulls the canonical form back to `σ`. -/
theorem mpullback_translateAngles_symplecticForm_of_actionAngle
    (hG : ContMDiff J (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) ∞ G)
    (hGs : ∀ b v w, mfderiv J (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) G b v ⬝ᵥ
        mfderiv J 𝓘(ℝ, ι → ℝ) a b w =
      mfderiv J (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) G b w ⬝ᵥ mfderiv J 𝓘(ℝ, ι → ℝ) a b v) :
    SmoothForm.mpullback (fun x ↦ translateAngles p (G (π x)) (Φ x))
        ((contMDiff_translateAngles p).comp ((hG.comp h.contMDiff).prodMk hΦ.contMDiff))
        (CotangentBundle.symplecticForm (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ))
          (ι → AddCircle p)) = σ :=
  ((mpullback_translateAngles_symplecticForm_eq_iff p (hG.comp h.contMDiff) hΦ.contMDiff).2
    (h.mfderiv_comp_dotProduct_comm_of_actionAngle p hΦ hΦa hG hGs)).trans hΦσ

include h hΦ hΦσ hΦa in
/-- **Translating the angles of global action–angle coordinates keeps them injective.** A point of
the image determines its actions, hence the base point, since the actions `a` are injective, hence
the translation `G(π x)`, which is undone. No smoothness of `G` is needed. -/
theorem injective_translateAngles_of_actionAngle (hΦi : Injective Φ) :
    Injective fun x ↦ translateAngles p (G (π x)) (Φ x) := by
  intro x x' hxx'
  have hπ : π x = π x' := h.injective_of_actionAngle p hΦ hΦσ hΦa hΦi <| by
    simpa only [torusActions_translateAngles, hΦa] using congrArg (torusActions p) hxx'
  simp only [hπ] at hxx'
  exact hΦi (translateAngles_injective p _ hxx')

omit [FiniteDimensional ℝ E] [TopologicalSpace M] [IsManifold I ∞ M] [T2Space M]
  [BoundarylessManifold I M] [I.Boundaryless] [FiniteDimensional ℝ F] [TopologicalSpace B]
  [IsManifold J ∞ B] [T2Space B] [DecidableEq ι] in
/-- Translating the angles of action–angle coordinates on `B × Tⁿ` keeps them injective on the
fibres: on the fibre over `b` the translation is by the single element `G(b)`. -/
theorem injOn_translateAngles_of_actionAngle (hΦi : ∀ b, InjOn Φ (π ⁻¹' {b})) (b : B) :
    InjOn (fun x ↦ translateAngles p (G (π x)) (Φ x)) (π ⁻¹' {b}) := by
  intro x hx x' hx' hxx'
  simp only [mem_preimage, mem_singleton_iff] at hx hx'
  simp only [hx, hx'] at hxx'
  exact hΦi b (by simpa using hx) (by simpa using hx') (translateAngles_injective p _ hxx')

/-! ### Integral affine changes and angle gauges together -/

/-- The integral matrix `(P⁻¹)ᵀ ∈ GL(ι, ℤ)` whose integral affine change of action–angle
coordinates multiplies the actions by `P`. -/
private abbrev inverseTranspose (P : GL ι ℤ) : GL ι ℤ :=
  (GeneralLinearGroup.transposeMulEquiv ι P⁻¹).unop

private theorem coe_inverseTranspose (P : GL ι ℤ) :
    (inverseTranspose P : Matrix ι ι ℤ) = ((P⁻¹ : GL ι ℤ) : Matrix ι ι ℤ)ᵀ :=
  GeneralLinearGroup.coe_unop_transposeMulEquiv ι P⁻¹

private theorem coe_inv_inverseTranspose (P : GL ι ℤ) :
    (((inverseTranspose P)⁻¹ : GL ι ℤ) : Matrix ι ι ℤ) = (P : Matrix ι ι ℤ)ᵀ := by
  have h : inverseTranspose P = (GeneralLinearGroup.transposeMulEquiv ι P).unop⁻¹ := by
    rw [inverseTranspose, map_inv, MulOpposite.unop_inv]
  rw [h, inv_inv, GeneralLinearGroup.coe_unop_transposeMulEquiv]

/-- With `A = (P⁻¹)ᵀ`, the integral affine change `Φ_(A, b₀)` of action–angle coordinates sends
`κ(θ, I)` to `κ(θ P⁻¹, P I + b₀)`. -/
private theorem integralAffineDiffeomorph_inverseTranspose_actionAngleCover (P : GL ι ℤ)
    (b₀ : ι → ℝ) (x : (ι → ℝ) × (ι → ℝ)) :
    integralAffineDiffeomorph p (inverseTranspose P) b₀ (actionAngleCover p x) =
      actionAngleCover p (x.1 ᵥ* ((P⁻¹ : GL ι ℤ) : Matrix ι ι ℤ).map (↑),
        (P : Matrix ι ι ℤ).map (↑) *ᵥ x.2 + b₀) := by
  rw [integralAffineDiffeomorph_actionAngleCover, coe_inverseTranspose, coe_inv_inverseTranspose]
  simp only [transpose_map, transpose_transpose, mulVec_transpose]

/-- The integral affine change `Φ_((P⁻¹)ᵀ, b₀)` multiplies the actions by `P` and shifts them
by `b₀`. -/
private theorem torusActions_integralAffineDiffeomorph_inverseTranspose (P : GL ι ℤ)
    (b₀ : ι → ℝ)
    (z : CotangentBundle (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (ι → AddCircle p)) :
    torusActions p (integralAffineDiffeomorph p (inverseTranspose P) b₀ z) =
      (P : Matrix ι ι ℤ).map (↑) *ᵥ torusActions p z + b₀ := by
  obtain ⟨x, rfl⟩ := surjective_actionAngleCover p z
  rw [integralAffineDiffeomorph_inverseTranspose_actionAngleCover, torusActions_actionAngleCover,
    torusActions_actionAngleCover]

include h hΦ hΦσ hΦa in
/-- **Every integral affine change with a closed angle gauge is a change of global action–angle
coordinates.** Let `Φ` be global action–angle coordinates with period `p` and actions `a ∘ π`, let
`P ∈ GL(ι, ℤ)` and `b₀ : ι → ℝ`, and let `g : B → ℝ^ι` be a gauge, smooth modulo `p ℤ^ι` and
closed in the actions `a' = P a + b₀`: `dg(v) ⬝ᵥ da'(w) = dg(w) ⬝ᵥ da'(v)`, as is the gradient
`g = ∇S ∘ a'` of a smooth function `S` of the actions. Then there are global action–angle
coordinates `Φ'` with period `p` and actions `a' ∘ π` such that, at every point with coordinates
`Φ x = κ(θ, a(π x))`,

`Φ' x = κ(θ P⁻¹ + g(π x), a'(π x))`,

that is, `(θ, I) ↦ (P⁻ᵀ θ + g, P I + b₀)` in action–angle coordinates. This is the converse of the
uniqueness theorem
`IsLagrangianTorusFibration.exists_eq_mulVec_add_and_apply_eq_actionAngleCover_of_actionAngle`. -/
theorem exists_actionAngle_translateAngles_integralAffineDiffeomorph (hΦi : Injective Φ)
    (P : GL ι ℤ) (b₀ : ι → ℝ) {g : B → ι → ℝ}
    (hg : ContMDiff J (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) ∞ fun b i ↦ (g b i : AddCircle p))
    (hgs : ∀ b v w,
      mfderiv J (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (fun b i ↦ (g b i : AddCircle p)) b v ⬝ᵥ
          mfderiv J 𝓘(ℝ, ι → ℝ) (fun b ↦ (P : Matrix ι ι ℤ).map (↑) *ᵥ a b + b₀) b w =
        mfderiv J (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (fun b i ↦ (g b i : AddCircle p)) b w ⬝ᵥ
          mfderiv J 𝓘(ℝ, ι → ℝ) (fun b ↦ (P : Matrix ι ι ℤ).map (↑) *ᵥ a b + b₀) b v) :
    ∃ (Φ' : M → CotangentBundle (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (ι → AddCircle p))
      (hΦ' : IsLocalDiffeomorph I
        ((ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod 𝓘(ℝ, (ι → ℝ) →L[ℝ] ℝ)) ∞ Φ'),
      Injective Φ' ∧
        SmoothForm.mpullback Φ' hΦ'.contMDiff (CotangentBundle.symplecticForm
          (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (ι → AddCircle p)) = σ ∧
        (∀ y, torusActions p (Φ' y) = (P : Matrix ι ι ℤ).map (↑) *ᵥ a (π y) + b₀) ∧
        ∀ x θ, Φ x = actionAngleCover p (θ, a (π x)) →
          Φ' x = actionAngleCover p (θ ᵥ* ((P⁻¹ : GL ι ℤ) : Matrix ι ι ℤ).map (↑) + g (π x),
            (P : Matrix ι ι ℤ).map (↑) *ᵥ a (π x) + b₀) := by
  -- First change the chart by the integral affine change `Φ_((P⁻¹)ᵀ, b₀)`.
  set Ψ := integralAffineDiffeomorph p (inverseTranspose P) b₀
  have hΨΦ : IsLocalDiffeomorph I
      ((ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod 𝓘(ℝ, (ι → ℝ) →L[ℝ] ℝ)) ∞ (Ψ ∘ Φ) :=
    fun y ↦ (hΦ y).comp (hg := Ψ.isLocalDiffeomorph (Φ y))
  have hΨΦσ : SmoothForm.mpullback (Ψ ∘ Φ) hΨΦ.contMDiff (CotangentBundle.symplecticForm
      (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (ι → AddCircle p)) = σ := by
    rw [← SmoothForm.mpullback_mpullback _ _ hΦ.contMDiff Ψ.contMDiff,
      mpullback_integralAffineDiffeomorph_symplecticForm, hΦσ]
  have hΨΦa (y : M) : torusActions p ((Ψ ∘ Φ) y) =
      (P : Matrix ι ι ℤ).map (↑) *ᵥ a (π y) + b₀ := by
    rw [Function.comp_apply, torusActions_integralAffineDiffeomorph_inverseTranspose, hΦa]
  -- Then translate its angles by the closed gauge `g ∘ π`.
  refine ⟨fun x ↦ translateAngles p (fun i ↦ (g (π x) i : AddCircle p)) ((Ψ ∘ Φ) x),
    h.isLocalDiffeomorph_translateAngles_of_actionAngle p (Φ := Ψ ∘ Φ) hΨΦ hΨΦa hg hgs,
    h.injective_translateAngles_of_actionAngle p (Φ := Ψ ∘ Φ)
      (G := fun b i ↦ (g b i : AddCircle p)) (a := fun b ↦ (P : Matrix ι ι ℤ).map (↑) *ᵥ a b + b₀)
      hΨΦ hΨΦσ hΨΦa (Ψ.injective.comp hΦi),
    h.mpullback_translateAngles_symplecticForm_of_actionAngle p (Φ := Ψ ∘ Φ) hΨΦ hΨΦσ hΨΦa hg
      hgs,
    fun y ↦ by rw [torusActions_translateAngles]; exact hΨΦa y, fun x θ hx ↦ ?_⟩
  simp only [Ψ, Function.comp_apply, hx,
    integralAffineDiffeomorph_inverseTranspose_actionAngleCover, translateAngles_actionAngleCover]

end TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration
