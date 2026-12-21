/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import TauCeti.Geometry.Manifold.DifferentialForm.Closed.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Basic
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import TauCeti.Analysis.Calculus.DifferentialForm.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
import TauCeti.Geometry.Manifold.DifferentialForm.Regularity
import TauCeti.Geometry.Manifold.Diffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv

/-!
# Forms and partial diffeomorphisms

Let `Φ` be a smooth partial diffeomorphism from a manifold `M` to a normed space `V`. A form `φ` on
`M` is read in the coordinates `Φ` as its pullback `(Φ⁻¹)^* φ` along the inverse, a flat form on the
open set `Φ.target`. This file records the facts needed to work with this flat form:

* evaluated at `Φ y` on the images under `dΦ_y` of tangent vectors at `y`, it is `φ` on them
  (`PartialDiffeomorph.mpullbackWithin_symm_apply_mvfderiv`);
* it is continuous on `Φ.target` when `φ` is continuous
  (`PartialDiffeomorph.continuousOn_mpullback_symm`), and smooth there when `φ` is smooth
  (`PartialDiffeomorph.contDiffOn_mpullbackWithin_symm`);
* it is closed on `Φ.target` when `φ` is closed
  (`PartialDiffeomorph.extDeriv_mpullbackWithin_symm_eq_zero`).

For a smooth partial diffeomorphism `Φ` between two manifolds, pullback along `Φ` commutes with the
exterior derivative on the source of `Φ`: if `Φ` pulls a smooth form `α` back to a smooth form `β`
on its source, it pulls `dα` back to `dβ` there (`PartialDiffeomorph.mpullback_mextDerivₗ_apply`).
Conjugating a diffeomorphism `D` which pulls a form `θ'` back to `f θ` by partial diffeomorphisms
`φ` and `φ'` which pull forms `α` and `α'` back to `θ` and `θ'` gives the partial diffeomorphism
`φ' ∘ D ∘ φ⁻¹`, which pulls `α'` back to `(f ∘ φ⁻¹) α`
(`PartialDiffeomorph.mpullback_symm_trans_trans_apply`). More simply, if `Ψ` pulls `α'` back to
`c • β` at `φ x`, then `φ.trans Ψ` pulls `α'` back to `c` times `φ^* β` at `x`
(`PartialDiffeomorph.mpullback_trans_apply_eq_smul`). In particular, following `φ` by a
diffeomorphism `Ψ` which pulls a smooth two-form `α'` back to `α` gives a partial diffeomorphism
which reads `α'` as `φ` reads `α` (`PartialDiffeomorph.eval₂_mfderiv_trans_of_mpullback_eq`).
-/

public section

open Set TauCeti
open scoped ContDiff Manifold

namespace PartialDiffeomorph

variable {E H M V F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}

/-- Read through a partial diffeomorphism `Φ` into a normed space, the pullback of a form `φ` along
`Φ⁻¹` is `φ`: evaluated at `Φ y` on the images under `dΦ_y` of tangent vectors at `y`, it is `φ` on
them. -/
theorem mpullbackWithin_symm_apply_mvfderiv {n : WithTop ℕ∞}
    (Φ : PartialDiffeomorph I 𝓘(ℝ, V) M V n) (hn : n ≠ 0) (φ : RoughForm I M F k) {y : M}
    (hy : y ∈ Φ.source) (v : Fin k → TangentSpace I y) :
    mpullbackWithin 𝓘(ℝ, V) I Φ.symm Φ.target φ (Φ y) (fun i ↦ mvfderiv I Φ y (v i)) =
      φ y v := by
  -- The base point `Φ⁻¹ (Φ y)` of the pulled back form is `y`.
  have key : ∀ z, z = y → ∀ w : Fin k → E, φ z w = φ y w := by
    rintro z rfl w
    rfl
  refine (mpullbackWithin_apply (I := 𝓘(ℝ, V)) _ _ _ (Φ y) _).trans ?_
  rw [mfderivWithin_of_isOpen Φ.open_target (Φ.map_source hy)]
  refine (key _ (Φ.left_inv hy) _).trans (congrArg (φ y) (funext fun i ↦ ?_))
  rw [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, NormedSpace.fromTangentSpace_apply]
  exact Φ.mfderiv_symm_apply_mfderiv_apply hn hy (v i)

section Conjugation

variable {X M' X' H' E' HX EX HX' EX' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M'] [ChartedSpace H' M']
  [NormedAddCommGroup EX] [NormedSpace ℝ EX] [TopologicalSpace HX] {K : ModelWithCorners ℝ EX HX}
  [TopologicalSpace X] [ChartedSpace HX X] [NormedAddCommGroup EX'] [NormedSpace ℝ EX']
  [TopologicalSpace HX'] {K' : ModelWithCorners ℝ EX' HX'} [TopologicalSpace X']
  [ChartedSpace HX' X']

/-- **Conjugating a conformal diffeomorphism.** Let `D : X → X'` be a diffeomorphism which pulls a
form `θ'` back to `f θ`, and let `φ : X → M` and `φ' : X' → M'` be partial diffeomorphisms with
`φ^* α = θ` and `φ'^* α' = θ'` on their sources. Then the partial diffeomorphism
`φ' ∘ D ∘ φ⁻¹` pulls `α'` back to `(f ∘ φ⁻¹) α` on its source. -/
theorem mpullback_symm_trans_trans_apply (φ : PartialDiffeomorph K I X M ∞)
    (φ' : PartialDiffeomorph K' I' X' M' ∞) (D : X ≃ₘ⟮K, K'⟯ X') {α : RoughForm I M F k}
    {α' : RoughForm I' M' F k} {θ : RoughForm K X F k} {θ' : RoughForm K' X' F k} {f : X → ℝ}
    (hφ : ∀ y ∈ φ.source, mpullback K I φ α y = θ y)
    (hφ' : ∀ y ∈ φ'.source, mpullback K' I' φ' α' y = θ' y)
    (hD : ∀ y, mpullback K K' D θ' y = f y • θ y) {x : M}
    (hx : x ∈ (φ.symm.trans (D.toPartialDiffeomorph.trans φ')).source) :
    mpullback I I' (φ.symm.trans (D.toPartialDiffeomorph.trans φ')) α' x =
      f (φ.symm x) • α x := by
  rw [trans_source, trans_source] at hx
  obtain ⟨hxt, -, hDy⟩ := hx
  rw [mem_preimage, Diffeomorph.coe_toPartialDiffeomorph] at hDy
  have hy : φ.symm x ∈ φ.source := φ.map_target hxt
  -- The map `φ' ∘ D` pulls `α'` back to `f θ = f φ^* α` at `φ⁻¹ x`.
  have hG : mpullback K I' (φ' ∘ D) α' (φ.symm x) =
      f (φ.symm x) • mpullback K I φ α (φ.symm x) := by
    rw [mpullback_comp_at (D.mdifferentiable (by simp) _) (φ'.mdifferentiableAt (by simp) hDy),
      hφ _ hy, ← hD]
    ext w
    rw [mpullback_apply, hφ' _ hDy, mpullback_apply]
  -- Near `x`, `φ ∘ φ⁻¹` is the identity, so `φ⁻¹` pulls `φ^* α` back to `α` at `x`.
  have hα : mpullback I K φ.symm (mpullback K I φ α) x = α x := by
    rw [← mpullback_comp_at (φ.symm.mdifferentiableAt (by simp) hxt)
        (φ.mdifferentiableAt (by simp) hy),
      Filter.EventuallyEq.mpullback_eq (f := ⇑φ ∘ ⇑φ.symm) (g := _root_.id)
        (Filter.eventually_of_mem (φ.open_target.mem_nhds hxt) fun _ hz ↦ by
          rw [Function.comp_apply, id_eq]
          exact φ.right_inv hz),
      mpullback_id]
  rw [coe_trans, coe_trans, Diffeomorph.coe_toPartialDiffeomorph,
    mpullback_comp_at (φ.symm.mdifferentiableAt (by simp) hxt)
      ((φ'.mdifferentiableAt (by simp) hDy).comp _ (D.mdifferentiable (by simp) _))]
  ext v
  rw [mpullback_apply, hG, _root_.smul_apply, ← hα,
    _root_.smul_apply]
  simp only [mpullback_apply]

/-- **Pulling back along a composite with a conformal factor.** If a partial diffeomorphism `Ψ`
pulls `α'` back to `c • β` at `φ x`, then `φ.trans Ψ` pulls `α'` back at `x` to `c` times the
pullback of `β` along `φ`, for every point `x` of its source. The partial diffeomorphisms need only
be `Cⁿ` for some `n ≠ 0`. -/
theorem mpullback_trans_apply_eq_smul {n : WithTop ℕ∞} (φ : PartialDiffeomorph K I X M n)
    (Ψ : PartialDiffeomorph I I' M M' n) (hn : n ≠ 0) {x : X} (hx : x ∈ (φ.trans Ψ).source)
    {α' : RoughForm I' M' F k} {β : RoughForm I M F k} {c : ℝ}
    (h : mpullback I I' Ψ α' (φ x) = c • β (φ x)) :
    mpullback K I' (φ.trans Ψ) α' x = c • mpullback K I φ β x := by
  rw [trans_source] at hx
  rw [coe_trans, mpullback_comp_at (φ.mdifferentiableAt hn hx.1) (Ψ.mdifferentiableAt hn hx.2)]
  ext v
  simp [mpullback_apply, h]

/-- **Following a partial diffeomorphism by a form-preserving diffeomorphism.** If a
diffeomorphism `Ψ` pulls a smooth two-form `α'` back to `α`, then on the source of a partial
diffeomorphism `Φ`, the composite `Φ.trans Ψ` reads `α'` on pushed-forward tangent vectors as `Φ`
reads `α`. -/
theorem eval₂_mfderiv_trans_of_mpullback_eq [IsManifold I 1 M] [IsManifold I' 1 M']
    (Φ : PartialDiffeomorph K I X M ∞) (Ψ : M ≃ₘ⟮I, I'⟯ M')
    {α : SmoothForm I M F 2} {α' : SmoothForm I' M' F 2}
    (hΨ : SmoothForm.mpullback Ψ Ψ.contMDiff α' = α) {x : X} (hx : x ∈ Φ.source)
    (v w : TangentSpace K x) :
    SmoothBundleForm.eval₂ α' (Φ.trans Ψ.toPartialDiffeomorph x)
        (mfderiv K I' (Φ.trans Ψ.toPartialDiffeomorph) x v)
        (mfderiv K I' (Φ.trans Ψ.toPartialDiffeomorph) x w) =
      SmoothBundleForm.eval₂ α (Φ x) (mfderiv K I Φ x v) (mfderiv K I Φ x w) := by
  rw [coe_trans, Diffeomorph.coe_toPartialDiffeomorph,
    mfderiv_comp x (Ψ.mdifferentiable (by simp) (Φ x)) (Φ.mdifferentiableAt (by simp) hx),
    Function.comp_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ← SmoothForm.eval₂_mpullback _ Ψ.contMDiff, hΨ]

end Conjugation

variable [IsManifold I 1 M]

/-- Read through a smooth partial diffeomorphism `Φ` into a normed space, a smooth form is smooth:
its pullback along `Φ⁻¹` is smooth on `Φ.target`. -/
theorem contDiffOn_mpullbackWithin_symm (Φ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞)
    (φ : SmoothForm I M F k) :
    ContDiffOn ℝ (E := V) (F := V [⋀^Fin k]→L[ℝ] F) ∞
      (mpullbackWithin 𝓘(ℝ, V) I Φ.symm Φ.target φ.val) Φ.target := fun p hp ↦
  RoughForm.contDiffWithinAt_of_contMDiffWithinAt_modelSpace
    (ContMDiffOn.mpullbackWithin_form (φ.contMDiff.contMDiffOn (s := univ))
      Φ.contMDiffOn_invFun (by simp) (mapsTo_univ _ _) Φ.open_target.uniqueMDiffOn p hp)

/-- Read through a smooth partial diffeomorphism `Φ` into a normed space, a continuous form is
continuous: its pullback along `Φ⁻¹` is continuous on `Φ.target`. -/
theorem continuousOn_mpullback_symm (Φ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞)
    {φ : RoughForm I M F k} (hφ : IsSmoothForm I 0 φ) :
    ContinuousOn (X := V) (Y := V [⋀^Fin k]→L[ℝ] F) (mpullback 𝓘(ℝ, V) I Φ.symm φ)
      Φ.target := fun p hp ↦
  (RoughForm.contDiffWithinAt_of_contMDiffWithinAt_modelSpace (n := 0)
    ((hφ.contMDiff (Φ.symm p)).mpullback_form
      (Φ.symm.contMDiffOn.contMDiffAt (Φ.open_target.mem_nhds hp)) (by simp)).contMDiffWithinAt
    ).continuousWithinAt

/-- Read through a smooth partial diffeomorphism `Φ` into a normed space, a closed form is closed:
the exterior derivative of its pullback along `Φ⁻¹` vanishes on `Φ.target`. -/
theorem extDeriv_mpullbackWithin_symm_eq_zero [IsManifold I 2 M]
    (Φ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞)
    {φ : SmoothForm I M F k} (hφ : φ.IsClosed) {p : V} (hp : p ∈ Φ.target) :
    extDeriv (mpullbackWithin 𝓘(ℝ, V) I Φ.symm Φ.target φ.val) p = 0 := by
  refine (extDerivWithin_of_isOpen Φ.open_target hp).symm.trans
    ((extDerivWithin_mpullbackWithin ((Φ.contMDiffOn_invFun p hp).of_le (by simp))
      Φ.open_target.uniqueDiffOn (subset_closure (by rwa [Φ.open_target.interior_eq])) hp
      ((φ.contMDiff _).mdifferentiableAt (by simp))).trans ?_)
  rw [(SmoothForm.isClosed_def φ).1 hφ, map_zero, Pi.zero_apply]
  -- The two zeros are alternating maps on `TangentSpace 𝓘(ℝ, V) p` and on `V`, which Mathlib
  -- identifies definitionally.
  rfl

section Manifold

variable {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ M] [IsManifold I ∞ N]

/-- **Exterior derivatives of forms related by `Φ` are related by `Φ`.** If `Φ` pulls a smooth form
`α` on `M` back to the smooth form `β` on its source, then it pulls `dα` back to `dβ` there: the
source is open, and pullback commutes with the exterior derivative. -/
theorem mpullback_mextDerivₗ_apply (Φ : PartialDiffeomorph I I N M ∞) {α : SmoothForm I M F k}
    {β : SmoothForm I N F k} (hαβ : ∀ y ∈ Φ.source, mpullback I I Φ α.val y = β.val y)
    {y : N} (hy : y ∈ Φ.source) :
    mpullback I I Φ (mextDerivₗ I k α).val y = (mextDerivₗ I k β).val y := by
  rw [mextDerivₗ_apply, mextDerivₗ_apply,
    mpullback_mextDeriv_at ((Φ.contMDiffOn.contMDiffAt (Φ.open_source.mem_nhds hy)).of_le
      (by simp)) ((α.contMDiff (Φ y)).of_le (by simp))]
  exact mextDeriv_congr_of_eventuallyEq
    (Filter.eventually_of_mem (Φ.open_source.mem_nhds hy) hαβ)

end Manifold

end PartialDiffeomorph
