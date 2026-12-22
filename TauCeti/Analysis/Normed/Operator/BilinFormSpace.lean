/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.Analysis.Normed.Operator.Bilinear

/-!
# The Banach space of continuous bilinear forms

`TauCeti.BilinFormSpace₂ F F'` is the space of continuous bilinear forms on `F × F'`, for real
normed spaces `F` and `F'`, with the operator norm. It is a type synonym for
`F →L[ℝ] F' →L[ℝ] ℝ`. The synonym is needed to speak of continuous linear forms *on* this space:
instance search does not find a norm on `(F →L[ℝ] F' →L[ℝ] ℝ) →L[ℝ] ℝ`, and it does on
`BilinFormSpace₂ F F' →L[ℝ] ℝ`.

A pair of vectors `u : F`, `v : F'` defines the continuous linear form `β ↦ β u v` on this space, of
norm `‖u‖ * ‖v‖`. It plays the role of the elementary tensor `u ⊗ v`, and every continuous bilinear
form can be integrated against a path with values in the dual of `BilinFormSpace₂ F F'`. This is
why the dual is the space of values of the tensor quadratic variation of a process with values in a
Hilbert space: the Hilbert–Schmidt tensor square is paired only with the Hilbert–Schmidt forms,
which exclude the inner product of an infinite-dimensional space.

## Main definitions

* `TauCeti.BilinFormSpace₂ F F'`, and `TauCeti.BilinFormSpace F` for `F' = F`: the normed space of
  continuous bilinear forms. `TauCeti.BilinFormSpace₂.of` is the identity, as a linear isometry
  equivalence from `F →L[ℝ] F' →L[ℝ] ℝ`.
* `TauCeti.BilinFormSpace₂.evalL`: the evaluation `β ↦ β u v`, as a continuous bilinear map in
  `(u, v)` with values in the dual of `BilinFormSpace₂ F F'`.
* `TauCeti.crossBilinFormL F F'`: the continuous linear map sending a form `β` on `F × F'` to the
  form `(z, z') ↦ β z.fst z'.snd` on the product `WithLp 2 (F × F')`.

## Main results

* `TauCeti.BilinFormSpace₂.norm_evalL_apply_apply`: `β ↦ β u v` has norm `‖u‖ * ‖v‖`.
* `TauCeti.norm_crossBilinFormL_apply`: `crossBilinFormL F F'` preserves the norm.
* `TauCeti.evalL_comp_crossBilinFormL`: composing the evaluation at `(z, z')` with
  `crossBilinFormL F F'` gives the evaluation at `(z.fst, z'.snd)`.

## References

* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, de Gruyter, 1982, §26.

## Provenance

Adapted from brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne:
files `BrownianMotion/Ito/TraceQuadVariation.lean`
(`BilinFormSpace₂`, `BilinFormSpace`, `BilinFormSpace.evalL`) and
`BrownianMotion/SemimartingaleIntegral/CrossBracket.lean` (`crossBilinFormL`), both by Rémy Degenne.
The bilinearity of `evalL` in the vectors and the exact norms are not in these files.
-/

public section

noncomputable section

namespace TauCeti

section Defs

variable (F F' : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F']
  [NormedSpace ℝ F']

/-- The normed space of continuous bilinear forms on `F × F'`, a type synonym for
`F →L[ℝ] F' →L[ℝ] ℝ`. Instance search finds the norm of its continuous dual, which it does not find
for `(F →L[ℝ] F' →L[ℝ] ℝ) →L[ℝ] ℝ`. -/
@[expose] def BilinFormSpace₂ : Type _ := F →L[ℝ] F' →L[ℝ] ℝ

/-- The normed space of continuous bilinear forms on `F`. -/
abbrev BilinFormSpace : Type _ := BilinFormSpace₂ F F

namespace BilinFormSpace₂

instance : NormedAddCommGroup (BilinFormSpace₂ F F') :=
  inferInstanceAs (NormedAddCommGroup (F →L[ℝ] F' →L[ℝ] ℝ))

instance : NormedSpace ℝ (BilinFormSpace₂ F F') :=
  inferInstanceAs (NormedSpace ℝ (F →L[ℝ] F' →L[ℝ] ℝ))

instance : CompleteSpace (BilinFormSpace₂ F F') :=
  inferInstanceAs (CompleteSpace (F →L[ℝ] F' →L[ℝ] ℝ))

/-- A continuous bilinear form on `F × F'`, as an element of `BilinFormSpace₂ F F'`. -/
def of : (F →L[ℝ] F' →L[ℝ] ℝ) ≃ₗᵢ[ℝ] BilinFormSpace₂ F F' :=
  LinearIsometryEquiv.refl ℝ _

/-- An instance shortcut: the norm on the space of values of the bilinear map
`TauCeti.BilinFormSpace₂.evalL`, too deeply nested for instance search to find its norm. -/
instance : NormedAddCommGroup (F' →L[ℝ] BilinFormSpace₂ F F' →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup

/-- An instance shortcut: the scalar action on the space of values of the bilinear map
`TauCeti.BilinFormSpace₂.evalL`. -/
instance : NormedSpace ℝ (F' →L[ℝ] BilinFormSpace₂ F F' →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

end BilinFormSpace₂

end Defs

variable {F F' : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F']
  [NormedSpace ℝ F']

namespace BilinFormSpace₂

/-- A bilinear form is bounded by its norm in `BilinFormSpace₂ F F'`. -/
theorem norm_of_symm_apply_apply_le (β : BilinFormSpace₂ F F') (u : F) (v : F') :
    ‖(of F F').symm β u v‖ ≤ ‖β‖ * ‖u‖ * ‖v‖ :=
  (((of F F').symm β).le_opNorm₂ u v).trans_eq (by rw [(of F F').symm.norm_map β])

/-- The evaluation `β ↦ β u v` of continuous bilinear forms at a pair of vectors, as a continuous
bilinear map in `(u, v)`. -/
def evalL : F →L[ℝ] F' →L[ℝ] BilinFormSpace₂ F F' →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ
      (fun u v ↦ ((ContinuousLinearMap.apply ℝ ℝ v).comp
        (ContinuousLinearMap.apply ℝ (F' →L[ℝ] ℝ) u)).comp
          (of F F').symm.toLinearIsometry.toContinuousLinearMap)
      (fun _ _ _ ↦ by ext; simp) (fun _ _ _ ↦ by ext; simp)
      (fun _ _ _ ↦ by ext; simp) (fun _ _ _ ↦ by ext; simp))
    1 fun u v ↦ ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun β ↦ by
      simpa [mul_comm, mul_left_comm, mul_assoc] using norm_of_symm_apply_apply_le β u v

@[simp]
theorem evalL_apply (u : F) (v : F') (β : BilinFormSpace₂ F F') :
    evalL u v β = (of F F').symm β u v := (rfl)

/-- The evaluation of continuous bilinear forms at `(u, v)` has norm `‖u‖ * ‖v‖`. -/
@[simp]
theorem norm_evalL_apply_apply (u : F) (v : F') : ‖evalL u v‖ = ‖u‖ * ‖v‖ := by
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun β ↦ ?_) ?_
  · simpa [mul_comm, mul_left_comm, mul_assoc] using norm_of_symm_apply_apply_le β u v
  -- Test the evaluation on the form `(x, y) ↦ g x * h y`, with `g` and `h` norming `u` and `v`.
  obtain ⟨g, hg, hgu⟩ := exists_dual_vector'' ℝ u
  obtain ⟨h, hh, hhv⟩ := exists_dual_vector'' ℝ v
  have hβ : ‖of F F' (g.smulRight h)‖ ≤ 1 := by
    rw [LinearIsometryEquiv.norm_map, ContinuousLinearMap.norm_smulRight_apply]
    exact (mul_le_mul hg hh (norm_nonneg h) zero_le_one).trans (one_mul 1).le
  calc ‖u‖ * ‖v‖ = ‖evalL u v (of F F' (g.smulRight h))‖ := by
        simp [hgu, hhv]
    _ ≤ ‖evalL u v‖ := (evalL u v).unit_le_opNorm _ hβ

/-- The bilinear map sending `(u, v)` to the evaluation at `(u, v)` has norm at most `1`. -/
theorem norm_evalL_le_one : ‖(evalL : F →L[ℝ] F' →L[ℝ] BilinFormSpace₂ F F' →L[ℝ] ℝ)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound₂ _ zero_le_one fun u v ↦ by
    rw [norm_evalL_apply_apply, one_mul]

end BilinFormSpace₂

open BilinFormSpace₂

variable (F F') in
/-- The continuous linear map sending a continuous bilinear form `β` on `F × F'` to the bilinear
form `(z, z') ↦ β z.fst z'.snd` on the product `WithLp 2 (F × F')`. -/
def crossBilinFormL : BilinFormSpace₂ F F' →L[ℝ] BilinFormSpace (WithLp 2 (F × F')) :=
  (of (WithLp 2 (F × F')) (WithLp 2 (F × F'))).toLinearIsometry.toContinuousLinearMap.comp
    ((ContinuousLinearMap.bilinearCompL (WithLp.fstL 2 ℝ F F') (WithLp.sndL 2 ℝ F F')).comp
      (of F F').symm.toLinearIsometry.toContinuousLinearMap)

@[simp]
theorem of_symm_crossBilinFormL_apply (β : BilinFormSpace₂ F F') (z z' : WithLp 2 (F × F')) :
    (of _ _).symm (crossBilinFormL F F' β) z z' = (of F F').symm β z.fst z'.snd := by
  simp [crossBilinFormL]

/-- `crossBilinFormL` preserves the norm of bilinear forms. -/
@[simp]
theorem norm_crossBilinFormL_apply (β : BilinFormSpace₂ F F') :
    ‖crossBilinFormL F F' β‖ = ‖β‖ := by
  rw [← (of F F').symm.norm_map β, ← (of _ _).symm.norm_map (crossBilinFormL F F' β)]
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity) fun z z' ↦ ?_
    rw [of_symm_crossBilinFormL_apply]
    refine (ContinuousLinearMap.le_opNorm₂ _ _ _).trans ?_
    gcongr
    exacts [WithLp.norm_fst_le _ z, WithLp.norm_snd_le _ z']
  · refine ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity) fun x y ↦ ?_
    simpa using ((of _ _).symm (crossBilinFormL F F' β)).le_opNorm₂
      (WithLp.toLp 2 (x, 0)) (WithLp.toLp 2 (0, y))

variable (F F') in
/-- The map `crossBilinFormL F F'` has norm at most `1`. -/
theorem norm_crossBilinFormL_le_one : ‖crossBilinFormL F F'‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun β ↦ by simp

/-- Composing with `crossBilinFormL` turns the evaluation at a pair `(z, z')` of vectors of the
product into the evaluation at `(z.fst, z'.snd)`. -/
@[simp]
theorem evalL_comp_crossBilinFormL (z z' : WithLp 2 (F × F')) :
    (evalL z z').comp (crossBilinFormL F F') = evalL z.fst z'.snd := by
  ext β
  simp

end TauCeti
