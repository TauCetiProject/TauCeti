/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Smooth
public import TauCeti.Geometry.Manifold.VectorBundle.Section.VanishingIdeal
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# Operators on smooth forms that are linear over smooth functions act pointwise

Let `T` be an `ℝ`-linear operator from the smooth `k`-forms to the smooth `l`-forms on a
finite-dimensional Hausdorff manifold `M`, with coefficients in finite-dimensional spaces. If `T`
is linear over smooth functions, `T (g α) = g T α` (`TauCeti.SmoothForm.funSMulₗ`), then it is
a *zeroth-order* operator in the strongest sense: it is given at each point `x` by a linear map
between the fibres of the bundles of forms at `x` (`TauCeti.SmoothForm.fiberMap`,
`TauCeti.SmoothForm.apply_eq_fiberMap`), so the value of `T α` at `x` depends only on the value of
`α` at `x`. This is the tensoriality criterion of differential geometry for forms.

It is obtained from the general fibre map `TauCeti.smoothSectionFiberMap` of a `C^∞(M)`-linear map
of smooth sections of finite-rank bundles: through the identification
`TauCeti.SmoothBundleForm.toContMDiffSectionEquiv` of smooth forms with smooth sections of the
bundle of alternating maps on the tangent spaces, `T` becomes a `C^∞(M)`-linear map of sections
(`TauCeti.SmoothForm.toContMDiffSectionLinearMap`), whose fibre maps are those of `T`.

This applies, for instance, to the Hessian term of the Witten Laplacian on a Riemannian manifold,
the coefficient of `t` in `Δ_t = Δ + t K_f + t² |df|²`, which is linear over smooth functions
although it is built from the first-order operators `d`, `d^*`, `df ∧ ·` and `ι_(grad f)`.

## Main definitions

* `TauCeti.SmoothForm.toContMDiffSectionLinearMap`: an operator on smooth forms that is linear over
  smooth functions, as a `C^∞(M)`-linear map of smooth sections of the bundles of forms.
* `TauCeti.SmoothForm.fiberMap`: the linear map between the fibres at `x` by which such an
  operator acts at `x`.

## Main results

* `TauCeti.SmoothForm.exists_val_eq`: every alternating map on a tangent space is the value of a
  smooth form.
* `TauCeti.SmoothForm.apply_eq_fiberMap`: an operator linear over smooth functions is given at `x`
  by its fibre map, `(T α)(x) = T_x (α(x))`.
* `TauCeti.SmoothForm.fiberMap_eq_of_forall`, `TauCeti.SmoothForm.fiberMap_eq_smul_id_of_forall`:
  the fibre map is the only linear map with this property; in particular it is multiplication by
  `c` when `(T α)(x) = c α(x)` for every smooth form `α`.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, second edition, Springer, 2013, Lemma 12.24
  (the tensor characterization lemma).
-/

public section

noncomputable section

open Bundle
open scoped Manifold ContDiff

namespace TauCeti.SmoothForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {F F' : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F'] [NormedSpace ℝ F']
  {k l : ℕ}

/-- **An operator on smooth forms that is linear over smooth functions, on sections.** If an
`ℝ`-linear operator `T` on smooth forms satisfies `T (g α) = g T α` for every smooth function `g`,
then transporting it along `TauCeti.SmoothBundleForm.toContMDiffSectionEquiv` gives a
`C^∞(M)`-linear map between the smooth sections of the bundles of forms. -/
def toContMDiffSectionLinearMap (T : SmoothForm I M F k →ₗ[ℝ] SmoothForm I M F' l)
    (hT : ∀ (g : C^∞⟮I, M; ℝ⟯) (α : SmoothForm I M F k), T (funSMulₗ g α) = funSMulₗ g (T α)) :
    Cₛ^∞⟮I; E [⋀^Fin k]→L[ℝ] F, fun x : M ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial M F x⟯
      →ₗ[C^∞⟮I, M; ℝ⟯]
      Cₛ^∞⟮I; E [⋀^Fin l]→L[ℝ] F', fun x : M ↦ TangentSpace I x [⋀^Fin l]→L[ℝ] Trivial M F' x⟯ where
  toFun s := SmoothBundleForm.toContMDiffSection (T (SmoothBundleForm.ofContMDiffSection s))
  map_add' s t := by
    rw [SmoothBundleForm.ofContMDiffSection_add, map_add, SmoothBundleForm.add_toContMDiffSection]
  map_smul' g s := by
    rw [SmoothBundleForm.ofContMDiffSection_smul_eq_funSMulₗ, hT]
    ext1 x
    rw [ContMDiffSection.smul_apply, SmoothBundleForm.toContMDiffSection_apply,
      SmoothBundleForm.toContMDiffSection_apply, coe_funSMulₗ, RingHom.id_apply]

/-- The section map of `T` sends a section `s` to the section of `T` applied to the form of `s`. -/
@[simp]
theorem toContMDiffSectionLinearMap_apply (T : SmoothForm I M F k →ₗ[ℝ] SmoothForm I M F' l)
    (hT : ∀ (g : C^∞⟮I, M; ℝ⟯) (α : SmoothForm I M F k), T (funSMulₗ g α) = funSMulₗ g (T α))
    (s : Cₛ^∞⟮I; E [⋀^Fin k]→L[ℝ] F, fun x : M ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial M F x⟯)
    (x : M) :
    toContMDiffSectionLinearMap T hT s x = (T (SmoothBundleForm.ofContMDiffSection s)).val x :=
  SmoothBundleForm.toContMDiffSection_apply _ x

variable [FiniteDimensional ℝ E] [T2Space M] [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ F] in
/-- **Every value at a point is the value of a smooth form**: each alternating map on the tangent
space at `x` is the value at `x` of some smooth form. -/
theorem exists_val_eq (x : M) (a : TangentSpace I x [⋀^Fin k]→L[ℝ] F) :
    ∃ α : SmoothForm I M F k, α.val x = a := by
  obtain ⟨s, rfl⟩ := ContMDiffSection.evalLinearMap_surjective (I := I)
    (F := E [⋀^Fin k]→L[ℝ] F) (V := fun x : M ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] F) ∞ x a
  exact ⟨ofContMDiffSection s, by
    rw [← toContMDiffSection_apply, toContMDiffSection_ofContMDiffSection,
      ContMDiffSection.evalLinearMap_apply]⟩

/-- The linear map between the fibres at `x` by which an operator `T` on smooth forms that is
linear over smooth functions acts at `x` (`TauCeti.SmoothForm.apply_eq_fiberMap`): the fibre map
`TauCeti.smoothSectionFiberMap` of `T` viewed as a map of sections
(`TauCeti.SmoothForm.toContMDiffSectionLinearMap`). -/
def fiberMap (x : M) (T : SmoothForm I M F k →ₗ[ℝ] SmoothForm I M F' l)
    (hT : ∀ (g : C^∞⟮I, M; ℝ⟯) (α : SmoothForm I M F k), T (funSMulₗ g α) = funSMulₗ g (T α)) :
    (TangentSpace I x [⋀^Fin k]→L[ℝ] F) →ₗ[ℝ] (TangentSpace I x [⋀^Fin l]→L[ℝ] F') :=
  smoothSectionFiberMap x (toContMDiffSectionLinearMap T hT)

/-- **An operator linear over smooth functions is given pointwise by its fibre map**:
`(T α) x = T_x (α x)`. In particular `(T α) x` only depends on `α x`. -/
theorem apply_eq_fiberMap {T : SmoothForm I M F k →ₗ[ℝ] SmoothForm I M F' l}
    (hT : ∀ (g : C^∞⟮I, M; ℝ⟯) (α : SmoothForm I M F k), T (funSMulₗ g α) = funSMulₗ g (T α))
    (α : SmoothForm I M F k) (x : M) :
    (T α).val x = fiberMap x T hT (α.val x) := by
  rw [fiberMap, ← SmoothBundleForm.toContMDiffSection_apply α x, smoothSectionFiberMap_apply,
    toContMDiffSectionLinearMap_apply, SmoothBundleForm.ofContMDiffSection_toContMDiffSection]

/-- **The fibre map is determined by its defining property**: a linear map `A` between the fibres
at `x` with `(T α) x = A (α x)` for every smooth form `α` is the fibre map of `T` at `x`. -/
theorem fiberMap_eq_of_forall {T : SmoothForm I M F k →ₗ[ℝ] SmoothForm I M F' l}
    (hT : ∀ (g : C^∞⟮I, M; ℝ⟯) (α : SmoothForm I M F k), T (funSMulₗ g α) = funSMulₗ g (T α))
    {x : M} {A : (TangentSpace I x [⋀^Fin k]→L[ℝ] F) →ₗ[ℝ] (TangentSpace I x [⋀^Fin l]→L[ℝ] F')}
    (hA : ∀ α : SmoothForm I M F k, (T α).val x = A (α.val x)) : fiberMap x T hT = A :=
  (smoothSectionFiberMap_eq_iff x (toContMDiffSectionLinearMap T hT) A).2 fun s ↦ by
    rw [toContMDiffSectionLinearMap_apply, hA, SmoothBundleForm.coe_ofContMDiffSection]

/-- **A fibre map that is a scalar**: if `(T α) x = c • α x` for every smooth form `α`, then the
fibre map of `T` at `x` is multiplication by `c`. -/
theorem fiberMap_eq_smul_id_of_forall {T : SmoothForm I M F k →ₗ[ℝ] SmoothForm I M F k}
    (hT : ∀ (g : C^∞⟮I, M; ℝ⟯) (α : SmoothForm I M F k), T (funSMulₗ g α) = funSMulₗ g (T α))
    {x : M} {c : ℝ} (hc : ∀ α : SmoothForm I M F k, (T α).val x = c • α.val x) :
    fiberMap x T hT = c • LinearMap.id :=
  fiberMap_eq_of_forall hT fun α ↦ by
    rw [hc, LinearMap.smul_apply, LinearMap.id_apply]

end TauCeti.SmoothForm
