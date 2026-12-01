/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Smooth
public import TauCeti.Geometry.Manifold.VectorBundle.Tensoriality
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# Operators on smooth forms that are linear over smooth functions act pointwise

Let `T` be an `ℝ`-linear operator from the smooth `k`-forms to the smooth `l`-forms on a
finite-dimensional Hausdorff manifold `M`, with coefficients in finite-dimensional spaces. If `T`
is linear over smooth functions, `T (g α) = g T α` (`TauCeti.SmoothForm.funSMulₗ`), then it is
a *zeroth-order* operator in the strongest sense: the value of `T α` at a point `x` depends only
on the value of `α` at `x` (`TauCeti.SmoothForm.apply_eq_of_map_funSMulₗ`), and `T` is given at
`x` by a linear map between the fibres of the bundles of forms at `x`
(`TauCeti.SmoothForm.fiberMap`, `TauCeti.SmoothForm.apply_eq_fiberMap`). This is the tensoriality
criterion of differential geometry for forms: it is
`TauCeti.Manifold.eq_of_contMDiff_tensorial`, applied to the bundle of alternating maps on the
tangent spaces.

The fibre map is built from an extension of fibre values to global smooth forms: a form at `x`
is the value at `x` of a smooth form, linearly in the value
(`TauCeti.SmoothForm.exists_linearMap_apply_eq`), namely the global smooth extension
`FiberBundle.contMDiffExtendₗ` in the bundle of alternating maps on the tangent spaces. For an
operator that is linear over smooth functions the fibre map does not depend on that choice, and it
is determined by its defining property (`TauCeti.SmoothForm.fiberMap_eq_of_forall`).

This applies, for instance, to the Hessian term of the Witten Laplacian on a Riemannian manifold,
the coefficient of `t` in `Δ_t = Δ + t K_f + t² |df|²`, which is linear over smooth functions
although it is built from the first-order operators `d`, `d^*`, `df ∧ ·` and `ι_(grad f)`.

## Main definitions

* `TauCeti.SmoothForm.fiberMap`: the linear map between the fibres at `x` by which an operator
  linear over smooth functions acts at `x`.

## Main results

* `TauCeti.SmoothForm.exists_linearMap_apply_eq`: every form at a point is, linearly, the value
  there of a global smooth form.
* `TauCeti.SmoothForm.apply_eq_of_map_funSMulₗ`: an operator linear over smooth functions takes
  equal values at `x` on forms with equal values at `x`.
* `TauCeti.SmoothForm.apply_eq_fiberMap`: such an operator is given at `x` by its fibre map.
* `TauCeti.SmoothForm.fiberMap_eq_of_forall`: the fibre map is the only linear map with this
  property.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, second edition, Springer, 2013, Lemma 12.24
  (the tensor characterization lemma).
-/

public section

noncomputable section

open Bundle Set
open scoped Manifold ContDiff Topology

namespace TauCeti.SmoothForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I ∞ M]
  {F F' : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F'] [NormedSpace ℝ F']
  {k l : ℕ}

/-- **Fibre values extend to smooth forms.** Every alternating map on the tangent space at `x`
is the value at `x` of a global smooth form, linearly in the value. -/
theorem exists_linearMap_apply_eq (x : M) :
    ∃ e : (TangentSpace I x [⋀^Fin k]→L[ℝ] F) →ₗ[ℝ] SmoothForm I M F k,
      ∀ v, (e v).val x = v := by
  -- The global smooth extension `FiberBundle.contMDiffExtendₗ` in the bundle of forms.
  refine ⟨LinearMap.codRestrict (smoothBundleForms I F (Bundle.Trivial M F) k)
    (FiberBundle.contMDiffExtendₗ I (E [⋀^Fin k]→L[ℝ] F)
      (fun y : M ↦ TangentSpace I y [⋀^Fin k]→L[ℝ] Bundle.Trivial M F y) x) fun v ↦ ?_,
    fun v ↦ ?_⟩
  · rw [FiberBundle.contMDiffExtendₗ_apply]
    exact ((isSmoothForm_def ∞ _).mpr <|
      FiberBundle.contMDiff_contMDiffExtend (n := ∞) I (E [⋀^Fin k]→L[ℝ] F)
        (V := fun y : M ↦ TangentSpace I y [⋀^Fin k]→L[ℝ] Bundle.Trivial M F y)
        v).mem_smoothBundleForms
  · rw [LinearMap.codRestrict_apply, FiberBundle.contMDiffExtendₗ_apply,
      FiberBundle.contMDiffExtend_apply_self]

/-- The linear map between the fibres at `x` by which an operator `T` on smooth forms acts at
`x`, when `T` is linear over smooth functions (`TauCeti.SmoothForm.apply_eq_fiberMap`). It applies
`T` to an extension of a fibre value to a global smooth form and evaluates the result at `x`;
when `T` is linear over smooth functions, this does not depend on the extension
(`TauCeti.SmoothForm.fiberMap_eq_of_forall`). -/
def fiberMap (x : M) (T : SmoothForm I M F k →ₗ[ℝ] SmoothForm I M F' l) :
    (TangentSpace I x [⋀^Fin k]→L[ℝ] F) →ₗ[ℝ] (TangentSpace I x [⋀^Fin l]→L[ℝ] F') :=
  (LinearMap.proj (R := ℝ) (φ := fun y : M ↦ TangentSpace I y [⋀^Fin l]→L[ℝ] F') x ∘ₗ
    (smoothBundleForms I F' (Bundle.Trivial M F') l).subtype) ∘ₗ T ∘ₗ
      (exists_linearMap_apply_eq (I := I) (F := F) (k := k) x).choose

/-- **The fibre map is determined by its defining property**: a linear map `A` between the fibres
at `x` with `(T α) x = A (α x)` for every smooth form `α` is the fibre map of `T` at `x`. -/
theorem fiberMap_eq_of_forall {T : SmoothForm I M F k →ₗ[ℝ] SmoothForm I M F' l} {x : M}
    {A : (TangentSpace I x [⋀^Fin k]→L[ℝ] F) →ₗ[ℝ] (TangentSpace I x [⋀^Fin l]→L[ℝ] F')}
    (hA : ∀ α : SmoothForm I M F k, (T α).val x = A (α.val x)) : fiberMap x T = A := by
  ext v : 1
  have h := hA ((exists_linearMap_apply_eq (I := I) (F := F) (k := k) x).choose v)
  rw [(exists_linearMap_apply_eq (I := I) (F := F) (k := k) x).choose_spec v] at h
  simpa [fiberMap] using h

variable [FiniteDimensional ℝ F]

/-- **Operators linear over smooth functions act pointwise.** If an `ℝ`-linear operator `T` on
smooth forms satisfies `T (g α) = g T α` for every smooth function `g`, then the value of `T α` at
a point `x` only depends on the value of `α` at `x`. -/
theorem apply_eq_of_map_funSMulₗ {T : SmoothForm I M F k →ₗ[ℝ] SmoothForm I M F' l}
    (hT : ∀ (g : C^∞⟮I, M; ℝ⟯) (α : SmoothForm I M F k), T (funSMulₗ g α) = funSMulₗ g (T α))
    {α β : SmoothForm I M F k} {x : M} (h : α.val x = β.val x) :
    (T α).val x = (T β).val x := by
  classical
  -- Extend `α ↦ (T α) x` to all sections, by zero off the smooth ones.
  let Φ : RoughForm I M F k → (TangentSpace I x [⋀^Fin l]→L[ℝ] F') := fun s ↦
    if hs : IsSmoothForm I ∞ s then (T ⟨s, hs.mem_smoothBundleForms⟩).val x else 0
  have hΦ (φ : SmoothForm I M F k) : Φ φ.val = (T φ).val x := by
    simp only [Φ, φ.isSmoothForm, ↓reduceDIte, Subtype.coe_eta]
  rw [← hΦ α, ← hΦ β]
  refine TauCeti.Manifold.eq_of_contMDiff_tensorial (n := ∞) Φ x (fun {s s'} hs hs' ↦ ?_)
    (fun {g s} hg hs ↦ ?_) α.contMDiff β.contMDiff h
  · have hs₁ : IsSmoothForm I ∞ s := (isSmoothForm_def ∞ s).mpr hs
    have hs₂ : IsSmoothForm I ∞ s' := (isSmoothForm_def ∞ s').mpr hs'
    have hss : IsSmoothForm I ∞ (s + s') := hs₁.add hs₂
    simp only [Φ, hs₁, hs₂, hss, ↓reduceDIte]
    rw [← AddMemClass.mk_add_mk, map_add, Submodule.coe_add, Pi.add_apply]
  · have hs₁ : IsSmoothForm I ∞ s := (isSmoothForm_def ∞ s).mpr hs
    have hgs : IsSmoothForm I ∞ (g • s) := hs₁.fun_smul hg
    simp only [Φ, hs₁, hgs, ↓reduceDIte]
    let g' : C^∞⟮I, M; ℝ⟯ := ⟨g, hg⟩
    have hgs' : (⟨g • s, hgs.mem_smoothBundleForms⟩ : SmoothForm I M F k) =
        funSMulₗ g' ⟨s, hs₁.mem_smoothBundleForms⟩ :=
      Subtype.ext <| by rw [coe_funSMulₗ]; ext1 y; simp [g']
    rw [hgs', hT, coe_funSMulₗ]
    simp [g']

/-- **An operator linear over smooth functions is given pointwise by its fibre map**:
`(T α) x = T_x (α x)`. -/
theorem apply_eq_fiberMap {T : SmoothForm I M F k →ₗ[ℝ] SmoothForm I M F' l}
    (hT : ∀ (g : C^∞⟮I, M; ℝ⟯) (α : SmoothForm I M F k), T (funSMulₗ g α) = funSMulₗ g (T α))
    (α : SmoothForm I M F k) (x : M) :
    (T α).val x = fiberMap x T (α.val x) :=
  apply_eq_of_map_funSMulₗ hT
    ((exists_linearMap_apply_eq (I := I) (F := F) (k := k) x).choose_spec (α.val x)).symm

end TauCeti.SmoothForm
