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
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InverseTranspose

/-!
# Changes of action–angle coordinates

Let `σ` be a symplectic form on a boundaryless manifold `M`, let `π : M → B` be a regular
Lagrangian torus fibration (`TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration`)
and let `p > 0`. Action–angle coordinates on `B × Tⁿ` are a local diffeomorphism
`Φ : M → T*(ι → ℝ/pℤ)` pulling the canonical form `ω = ∑ j, dθ_j ∧ dI_j` back to `σ`, with actions
`I ∘ Φ = a ∘ π`, injective on each fibre of `π`. Global action–angle coordinates are injective on
all of `M`. Over a preconnected base, two such charts differ by an integral affine change of
the actions and an angle gauge `g`, smooth modulo `p ℤ^ι` and closed in the new actions,
`(θ, I) ↦ (θ P⁻¹ + g, P I + b₀)` with `P ∈ GL(ι, ℤ)`
(`IsLagrangianTorusFibration.exists_eq_mulVec_add_and_apply_eq_actionAngleCover_of_actionAngle`).
This file proves the converse: every such change of a chart is again a chart, so these changes
preserve both fibrewise and global injectivity.

* **Angle gauges.** If `G : B → Tⁿ` is smooth and closed in the actions,
  `dG(v) ⬝ᵥ da(w) = dG(w) ⬝ᵥ da(v)`, then translating the angles of `Φ` by `G ∘ π`,
  `x ↦ T(G(π x), Φ x)` (`TauCeti.CotangentBundle.translateAngles`), is a local diffeomorphism
  (`Manifold.IsSubmersion.isLocalDiffeomorph_translateAngles_of_actionAngle`) pulling `ω`
  back to `σ`
  (`Manifold.IsSubmersion.mpullback_translateAngles_symplecticForm_of_actionAngle`),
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
(`IsLagrangianTorusFibration.exists_actionAngle_and_apply_eq_actionAngleCover_of_actionAngle`): for
`P ∈ GL(ι, ℤ)`, `b₀ : ι → ℝ` and a gauge `g : B → ℝ^ι`, smooth modulo `p ℤ^ι` and closed in the
actions `a' = P a + b₀`, there are action–angle coordinates `Φ'` with actions `a' ∘ π`
which, at every point with `Φ x = κ(θ, a(π x))`, are `Φ' x = κ(θ P⁻¹ + g(π x), a'(π x))`. With
the uniqueness theorem, the action–angle coordinates of a fibration over a preconnected
base, once one exists, are exactly the charts obtained from one of them in this way.

## Main results

* `Manifold.IsSubmersion.isLocalDiffeomorph_translateAngles_of_actionAngle` and
  `Manifold.IsSubmersion.mpullback_translateAngles_symplecticForm_of_actionAngle`: translating
  the angles by a closed gauge preserves local invertibility and the pullback of the canonical
  form. These results only require a submersion.
* `IsLagrangianTorusFibration.injective_translateAngles_of_actionAngle`: translating the angles
  of a global chart preserves injectivity.
* `IsLagrangianTorusFibration.exists_actionAngle_and_apply_eq_actionAngleCover_of_actionAngle`:
  an integral affine change with a closed gauge sends charts on `B × Tⁿ` to charts on `B × Tⁿ`
  and global charts to global charts.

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
open Matrix.GeneralLinearGroup (inverseTranspose)

variable {E H M F H' B : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [I.Boundaryless]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H']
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

section Translation

variable (hπ : Manifold.IsSubmersion I J ∞ π)
  (hΦm : ContMDiff I ((ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod
    𝓘(ℝ, (ι → ℝ) →L[ℝ] ℝ)) ∞ Φ)

omit [T2Space M] [IsManifold J ∞ B] [T2Space B]
include hπ hΦa

omit [IsManifold I ∞ M] in
include hΦm in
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
  have ha : MDifferentiableAt J 𝓘(ℝ, ι → ℝ) a (π y) := by
    rw [← (hπ.isSubmersionAt y).mdifferentiableAt_comp_iff (by simp),
      show a ∘ π = torusActions p ∘ Φ from (funext hΦa).symm]
    exact ((contMDiff_torusActions (ι := ι) p).comp hΦm).mdifferentiableAt (by simp)
  have hGy := (hG (π y)).mdifferentiableAt (n := ∞) (by simp)
  have hdπ := (hπ.contMDiff y).mdifferentiableAt (n := ∞) (by simp)
  rw [show torusActions p ∘ Φ = a ∘ π from funext hΦa, mfderiv_comp_apply y hGy hdπ,
    mfderiv_comp_apply y hGy hdπ, mfderiv_comp_apply y ha hdπ, mfderiv_comp_apply y ha hdπ]
  exact hGs (π y) _ _

include hΦ in
/-- **Translating the angles by a closed gauge gives a local diffeomorphism.** If `G : B → Tⁿ` is
smooth and closed in the actions `a` of action–angle coordinates `Φ`, then `x ↦ T(G(π x), Φ x)` is
a local diffeomorphism. -/
theorem _root_.Manifold.IsSubmersion.isLocalDiffeomorph_translateAngles_of_actionAngle
    (hG : ContMDiff J (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) ∞ G)
    (hGs : ∀ b v w, mfderiv J (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) G b v ⬝ᵥ
        mfderiv J 𝓘(ℝ, ι → ℝ) a b w =
      mfderiv J (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) G b w ⬝ᵥ mfderiv J 𝓘(ℝ, ι → ℝ) a b v) :
    IsLocalDiffeomorph I ((ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod 𝓘(ℝ, (ι → ℝ) →L[ℝ] ℝ)) ∞
      (fun x ↦ translateAngles p (G (π x)) (Φ x)) := by
  intro x
  have : FiniteDimensional ℝ E :=
    ((hΦ x).mfderivToContinuousLinearEquiv (by simp)).symm.toLinearEquiv.finiteDimensional
  exact isLocalDiffeomorph_translateAngles p (hG.comp hπ.contMDiff) hΦ
    (mfderiv_comp_dotProduct_comm_of_actionAngle p hΦa hπ hΦ.contMDiff hG hGs) x

include hΦm in
/-- **Translating the angles by a closed gauge preserves the pullback of the canonical form.**
If the actions of a smooth map `Φ` descend along `π`, then translating by a gauge closed in those
actions leaves `Φ^* ω` unchanged. -/
theorem _root_.Manifold.IsSubmersion.mpullback_translateAngles_symplecticForm_of_actionAngle
    (hG : ContMDiff J (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) ∞ G)
    (hGs : ∀ b v w, mfderiv J (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) G b v ⬝ᵥ
        mfderiv J 𝓘(ℝ, ι → ℝ) a b w =
      mfderiv J (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) G b w ⬝ᵥ mfderiv J 𝓘(ℝ, ι → ℝ) a b v) :
    SmoothForm.mpullback (fun x ↦ translateAngles p (G (π x)) (Φ x))
        ((contMDiff_translateAngles p).comp ((hG.comp hπ.contMDiff).prodMk hΦm))
        (CotangentBundle.symplecticForm (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ))
          (ι → AddCircle p)) =
      SmoothForm.mpullback Φ hΦm
        (CotangentBundle.symplecticForm (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ))
          (ι → AddCircle p)) :=
  (mpullback_translateAngles_symplecticForm_eq_iff p (hG.comp hπ.contMDiff) hΦm).2
    (mfderiv_comp_dotProduct_comm_of_actionAngle p hΦa hπ hΦm hG hGs)

end Translation

include h hΦσ hΦa in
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

/-! ### Integral affine changes and angle gauges together -/

/-- With `A = (P⁻¹)ᵀ`, the integral affine change `Φ_(A, b₀)` of action–angle coordinates sends
`κ(θ, I)` to `κ(θ P⁻¹, P I + b₀)`. -/
private theorem integralAffineDiffeomorph_inverseTranspose_actionAngleCover (P : GL ι ℤ)
    (b₀ : ι → ℝ) (x : (ι → ℝ) × (ι → ℝ)) :
    integralAffineDiffeomorph p (inverseTranspose P) b₀ (actionAngleCover p x) =
      actionAngleCover p (x.1 ᵥ* ((P⁻¹ : GL ι ℤ) : Matrix ι ι ℤ).map (↑),
        (P : Matrix ι ι ℤ).map (↑) *ᵥ x.2 + b₀) := by
  rw [integralAffineDiffeomorph_actionAngleCover, ← map_inv,
    GeneralLinearGroup.coe_inverseTranspose, GeneralLinearGroup.coe_inverseTranspose, inv_inv]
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

include h hΦσ hΦa in
/-- **Every integral affine change with a closed angle gauge is a change of action–angle
coordinates.** Let `Φ` be coordinates on `B × Tⁿ` with period `p` and actions `a ∘ π`, let
`P ∈ GL(ι, ℤ)` and `b₀ : ι → ℝ`, and let `g : B → ℝ^ι` be a gauge, smooth modulo `p ℤ^ι` and
closed in the actions `a' = P a + b₀`: `dg(v) ⬝ᵥ da'(w) = dg(w) ⬝ᵥ da'(v)`, as is the gradient
`g = ∇S ∘ a'` of a smooth function `S` of the actions. Then there are action–angle coordinates
`Φ'` on `B × Tⁿ` with period `p` and actions `a' ∘ π`. They are globally injective whenever `Φ` is.
At every point with coordinates
`Φ x = κ(θ, a(π x))`,

`Φ' x = κ(θ P⁻¹ + g(π x), a'(π x))`,

that is, `(θ, I) ↦ (P⁻ᵀ θ + g, P I + b₀)` in action–angle coordinates. This is the converse of the
uniqueness theorem
`IsLagrangianTorusFibration.exists_eq_mulVec_add_and_apply_eq_actionAngleCover_of_actionAngle`. -/
theorem exists_actionAngle_and_apply_eq_actionAngleCover_of_actionAngle
    (hΦi : ∀ b, InjOn Φ (π ⁻¹' {b}))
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
      (∀ b, InjOn Φ' (π ⁻¹' {b})) ∧ (Injective Φ → Injective Φ') ∧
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
    h.isSubmersion.isLocalDiffeomorph_translateAngles_of_actionAngle p hΨΦ hΨΦa hg hgs,
    fun b x hx y hy hxy ↦ ?_,
    fun hi ↦ h.injective_translateAngles_of_actionAngle p (Φ := Ψ ∘ Φ)
      (G := fun b i ↦ (g b i : AddCircle p)) (a := fun b ↦ (P : Matrix ι ι ℤ).map (↑) *ᵥ a b + b₀)
      hΨΦ hΨΦσ hΨΦa (Ψ.injective.comp hi),
    (h.isSubmersion.mpullback_translateAngles_symplecticForm_of_actionAngle p hΨΦa
      hΨΦ.contMDiff hg hgs).trans hΨΦσ,
    fun y ↦ by rw [torusActions_translateAngles]; exact hΨΦa y, fun x θ hx ↦ ?_⟩
  · -- On a single fibre both angles undergo the same translation.
    simp only [show π x = b from hx, show π y = b from hy] at hxy
    exact Ψ.injective.comp_injOn (hΦi b) hx hy (translateAngles_injective p _ hxy)
  · simp only [Ψ, Function.comp_apply, hx,
      integralAffineDiffeomorph_inverseTranspose_actionAngleCover, translateAngles_actionAngleCover]

end TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration
