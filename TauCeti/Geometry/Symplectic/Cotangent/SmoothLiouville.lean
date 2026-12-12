/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Cotangent.Liouville
public import TauCeti.Geometry.Symplectic.Manifold.Flat

/-!
# The Liouville form of `V × V*` as a smooth form

On the linear cotangent space `V × V*`, with `V* = StrongDual ℝ V`, the Liouville form
`λ_(q, α)(δq, δα) = α(δq)` (`TauCeti.cotangentLiouvilleForm`) is a smooth one-form on the model
manifold `V × V*` (`TauCeti.cotangentLiouvilleSmoothForm`). It is a primitive of the canonical
smooth two-form `ω((q, α), (q', β)) = β(q) - α(q')` (`TauCeti.strongDualCotangentSmoothForm`):
`dλ = -ω` (`TauCeti.mextDeriv_cotangentLiouvilleSmoothForm`). This is the hypothesis `σ = -dθ` of
the exact prequantum line `d + iθ/ℏ` (`TauCeti.exactPrequantumConnection`), so that line is a
prequantization of the canonical form. The Liouville form vanishes on the vertical vectors
`0 × V*` (`TauCeti.cotangentLiouvilleSmoothForm_apply_of_mem_strongDualCotangentFiber`).

## Main declarations

* `TauCeti.strongDualCotangentSmoothForm`: the canonical smooth two-form.
* `TauCeti.isSymplectic_strongDualCotangentSmoothForm`: closedness and weak nondegeneracy.
* `TauCeti.cotangentLiouvilleSmoothForm`: the Liouville form as a smooth one-form.
* `TauCeti.mextDeriv_cotangentLiouvilleSmoothForm`: `dλ = -ω`.

## References

* M. Schottenloher, *Lecture Notes on Geometric Quantization*, version 15.6, Example 7.3.
-/

public noncomputable section

open NormedSpace
open scoped Manifold

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-! ### The canonical form as a constant smooth two-form -/

variable (V) in
/-- The canonical symplectic form `((q, α), (q', β)) ↦ β(q) - α(q')` on `V × V*`, as a constant
smooth two-form on the model manifold `V × V*`. In finite dimension it is
`strongDualCotangentSymplecticForm.constSmooth`
(`TauCeti.strongDualCotangentSmoothForm_eq_constSmooth`). -/
def strongDualCotangentSmoothForm :
    SmoothTwoForm 𝓘(ℝ, V × StrongDual ℝ V) (V × StrongDual ℝ V) :=
  SmoothTwoForm.const (strongDualCotangentSymplecticFormL V)

/-- The canonical smooth two-form evaluates as the canonical form on `V × V*`, after the
identification of each tangent space of the model manifold with `V × V*`. -/
theorem eval₂_strongDualCotangentSmoothForm (x : V × StrongDual ℝ V)
    (v w : TangentSpace 𝓘(ℝ, V × StrongDual ℝ V) x) :
    SmoothBundleForm.eval₂ (strongDualCotangentSmoothForm V) x v w =
      strongDualCotangentSymplecticForm (fromTangentSpace x v) (fromTangentSpace x w) :=
  (SmoothTwoForm.const_apply _ (fun _ ↦ by simp) x v w).trans
    (strongDualCotangentSymplecticFormL_apply _ _)

/-- The simp normal form of `TauCeti.eval₂_strongDualCotangentSmoothForm`, with `eval₂`
unfolded. -/
@[simp]
theorem strongDualCotangentSmoothForm_apply (x : V × StrongDual ℝ V)
    (v w : TangentSpace 𝓘(ℝ, V × StrongDual ℝ V) x) :
    (strongDualCotangentSmoothForm V).val x ![v, w] =
      strongDualCotangentSymplecticForm (fromTangentSpace x v) (fromTangentSpace x w) :=
  (SmoothBundleForm.eval₂_apply _ x v w).symm.trans (eval₂_strongDualCotangentSmoothForm x v w)

/-- The flat map of the canonical smooth two-form, after the identification of each tangent space
of the model manifold with `V × V*`. -/
theorem flat_strongDualCotangentSmoothForm_apply (x : V × StrongDual ℝ V)
    (v w : TangentSpace 𝓘(ℝ, V × StrongDual ℝ V) x) :
    (strongDualCotangentSmoothForm V).flat x v w =
      (fromTangentSpace x w).2 (fromTangentSpace x v).1 -
        (fromTangentSpace x v).2 (fromTangentSpace x w).1 := by
  rw [SmoothTwoForm.flat_apply, eval₂_strongDualCotangentSmoothForm,
    strongDualCotangentSymplecticForm_apply]

/-- In finite dimension, the canonical smooth two-form is the constant smooth two-form
`SymplecticForm.constSmooth` of the canonical symplectic form. -/
theorem strongDualCotangentSmoothForm_eq_constSmooth [FiniteDimensional ℝ V] :
    strongDualCotangentSmoothForm V = strongDualCotangentSymplecticForm.constSmooth :=
  SmoothBundleForm.ext_eval₂ fun x v w ↦ by
    rw [eval₂_strongDualCotangentSmoothForm, SymplecticForm.fromTangentSpace_constSmooth_apply]

/-- **The canonical form is weakly nondegenerate** on `V × V*` for every normed space `V`, by the
Hahn–Banach theorem. -/
theorem isNondegenerate_strongDualCotangentSmoothForm :
    (strongDualCotangentSmoothForm V).IsNondegenerate :=
  SmoothTwoForm.isNondegenerate_iff_separatingLeft.2 fun x v hv ↦
    (fromTangentSpace x).injective <| by
      rw [map_zero]
      refine strongDualCotangentSymplecticForm.separatingLeft _ fun w ↦ ?_
      simpa using hv ((fromTangentSpace x).symm w)

/-- **The canonical form on `V × V*` is symplectic**: closed and weakly nondegenerate, for every
normed space `V`. -/
theorem isSymplectic_strongDualCotangentSmoothForm :
    (strongDualCotangentSmoothForm V).IsSymplectic :=
  ⟨SmoothTwoForm.isClosed_const _, isNondegenerate_strongDualCotangentSmoothForm⟩

/-! ### The smooth Liouville form -/

variable (V) in
/-- The Liouville form `λ_(q, α)(δq, δα) = α(δq)` (`TauCeti.cotangentLiouvilleForm`) as a smooth
one-form on the model manifold `V × V*`. -/
def cotangentLiouvilleSmoothForm :
    SmoothForm 𝓘(ℝ, V × StrongDual ℝ V) (V × StrongDual ℝ V) ℝ 1 :=
  ⟨cotangentLiouvilleForm, IsSmoothForm.mem_smoothBundleForms <|
    isSmoothForm_modelSpace_iff.2 contDiff_cotangentLiouvilleForm⟩

/-- The underlying rough form of the smooth Liouville form is `TauCeti.cotangentLiouvilleForm`. -/
theorem cotangentLiouvilleSmoothForm_val :
    (cotangentLiouvilleSmoothForm V).val =
      (cotangentLiouvilleForm : RoughForm 𝓘(ℝ, V × StrongDual ℝ V) (V × StrongDual ℝ V) ℝ 1) :=
  (rfl)

/-- The smooth Liouville form evaluates a tangent vector `(δq, δα)` at `(q, α)` to `α(δq)`. -/
@[simp]
theorem cotangentLiouvilleSmoothForm_apply (x : V × StrongDual ℝ V)
    (v : Fin 1 → TangentSpace 𝓘(ℝ, V × StrongDual ℝ V) x) :
    (cotangentLiouvilleSmoothForm V).val x v = x.2 (fromTangentSpace x (v 0)).1 := by
  rw [cotangentLiouvilleSmoothForm_val, fromTangentSpace_apply]
  -- The tangent vectors of the model manifold are elements of `V × V*` by definition.
  exact cotangentLiouvilleForm_apply x v

/-- **The Liouville form is a primitive of the canonical form**: `dλ = -ω`. -/
@[simp]
theorem mextDeriv_cotangentLiouvilleSmoothForm (x : V × StrongDual ℝ V) :
    mextDeriv (cotangentLiouvilleSmoothForm V).val x =
      -(strongDualCotangentSmoothForm V).val x := by
  ext v
  have hv : ![v 0, v 1] = v := by ext i; fin_cases i <;> rfl
  rw [mextDeriv_eq_extDeriv, cotangentLiouvilleSmoothForm_val, neg_apply, ← hv,
    strongDualCotangentSmoothForm_apply, fromTangentSpace_apply, fromTangentSpace_apply]
  -- The goal is stated on the tangent space of the model manifold, which Mathlib identifies with
  -- `V × V*` by definition, so the linear identity closes it as a term.
  exact neg_eq_iff_eq_neg.1 (neg_extDeriv_cotangentLiouvilleForm_apply x ![v 0, v 1])

/-- The Liouville form vanishes on vertical vectors. -/
theorem cotangentLiouvilleSmoothForm_apply_of_mem_strongDualCotangentFiber
    {x : V × StrongDual ℝ V} {v : TangentSpace 𝓘(ℝ, V × StrongDual ℝ V) x}
    (hv : v ∈ strongDualCotangentFiber) :
    (cotangentLiouvilleSmoothForm V).val x ![v] = 0 := by
  rw [cotangentLiouvilleSmoothForm_apply]
  -- The position component of `v` is zero.
  simp [fromTangentSpace_apply, (mem_strongDualCotangentFiber_iff v).1 hv]

end TauCeti
