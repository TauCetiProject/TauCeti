/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import TauCeti.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.Analysis.Normed.Operator.Bilinear

/-!
# The Banach space of continuous bilinear forms

`TauCeti.BilinFormSpace₂ F F'` is the space of continuous bilinear forms on `F × F'`, for real
seminormed spaces `F` and `F'`, with the operator norm. It is a Banach space, defined as a type
synonym for `F →L[ℝ] F' →L[ℝ] ℝ`. The synonym is needed to speak of continuous linear
forms *on* this space: instance search does not find a norm on
`(F →L[ℝ] F' →L[ℝ] ℝ) →L[ℝ] ℝ`, and it does on `BilinFormSpace₂ F F' →L[ℝ] ℝ`.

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
* `ContinuousLinearMap.bilinFormCompL f g`: the pullback `β ↦ β (f ·) (g ·)` of bilinear forms along
  continuous linear maps.
* `TauCeti.crossBilinFormL F F'`: the continuous linear map sending a form `β` on `F × F'` to the
  form `(z, z') ↦ β z.fst z'.snd` on the product `WithLp 2 (F × F')`.

## Main results

* `TauCeti.BilinFormSpace₂.norm_evalL_apply_apply`: `β ↦ β u v` has norm `‖u‖ * ‖v‖`.
* `TauCeti.BilinFormSpace₂.ext_evalL`: a bilinear form is determined by its evaluations.
* `ContinuousLinearMap.evalL_comp_bilinFormCompL`: composing the evaluation at `(u, v)` with the
  pullback along `f` and `g` gives the evaluation at `(f u, g v)`.
* `ContinuousLinearMap.norm_bilinFormCompL_le`: the pullback along `f` and `g` has norm at most
  `‖f‖ * ‖g‖`.
* `TauCeti.norm_crossBilinFormL_apply`: `crossBilinFormL F F'` preserves the norm.
* `WithLp.evalL_comp_crossBilinFormL`: composing the evaluation at `(z, z')` with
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

variable (F F' : Type*) [SeminormedAddCommGroup F] [NormedSpace ℝ F] [SeminormedAddCommGroup F']
  [NormedSpace ℝ F']

/-- The normed space of continuous bilinear forms on `F × F'`, a type synonym for
`F →L[ℝ] F' →L[ℝ] ℝ`. Instance search finds the norm of its continuous dual, which it does not find
for `(F →L[ℝ] F' →L[ℝ] ℝ) →L[ℝ] ℝ`. -/
def BilinFormSpace₂ : Type _ := F →L[ℝ] F' →L[ℝ] ℝ

/-- The normed space of continuous bilinear forms on `F`. -/
abbrev BilinFormSpace : Type _ := BilinFormSpace₂ F F

namespace BilinFormSpace₂

instance : NormedAddCommGroup (BilinFormSpace₂ F F') :=
  letI : NormedAddCommGroup (F' →L[ℝ] ℝ) := ContinuousLinearMap.normedAddCommGroup
  letI : NormedAddCommGroup (F →L[ℝ] F' →L[ℝ] ℝ) := ContinuousLinearMap.normedAddCommGroup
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
  ContinuousLinearMap.normedAddCommGroup

/-- An instance shortcut: the scalar action on the space of values of the bilinear map
`TauCeti.BilinFormSpace₂.evalL`. -/
instance : NormedSpace ℝ (F' →L[ℝ] BilinFormSpace₂ F F' →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

end BilinFormSpace₂

end Defs

variable {F F' : Type*} [SeminormedAddCommGroup F] [NormedSpace ℝ F] [SeminormedAddCommGroup F']
  [NormedSpace ℝ F']

namespace BilinFormSpace₂

/-- The evaluation `β ↦ β u v` of continuous bilinear forms at a pair of vectors, as a continuous
bilinear map in `(u, v)`. -/
def evalL : F →L[ℝ] F' →L[ℝ] BilinFormSpace₂ F F' →L[ℝ] ℝ :=
  (ContinuousLinearMap.flipₗᵢ ℝ (BilinFormSpace₂ F F') F' ℝ).toLinearIsometry.toContinuousLinearMap
    ∘L (of F F').symm.toLinearIsometry.toContinuousLinearMap.flip

@[simp]
theorem evalL_apply (u : F) (v : F') (β : BilinFormSpace₂ F F') :
    evalL u v β = (of F F').symm β u v := (rfl)

/-- A continuous bilinear form is determined by its evaluations at pairs of vectors. -/
@[ext]
theorem ext_evalL {β γ : BilinFormSpace₂ F F'} (h : ∀ u v, evalL u v β = evalL u v γ) : β = γ :=
  (of F F').symm.injective <| by ext u v; simpa only [evalL_apply] using h u v

/-- The evaluation of continuous bilinear forms at `(u, v)` has norm `‖u‖ * ‖v‖`. -/
@[simp]
theorem norm_evalL_apply_apply (u : F) (v : F') : ‖evalL u v‖ = ‖u‖ * ‖v‖ := by
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun β ↦ ?_) ?_
  · rw [evalL_apply, ← (of F F').symm.norm_map β, mul_comm, ← mul_assoc]
    exact ((of F F').symm β).le_opNorm₂ u v
  · -- The product of two linear forms norming for `u` and `v` has norm at most one, and its
    -- evaluation at `(u, v)` is `‖u‖ * ‖v‖`.
    obtain ⟨f, hf, hfu⟩ := exists_dual_vector'' ℝ u
    obtain ⟨g, hg, hgv⟩ := exists_dual_vector'' ℝ v
    set B : F →L[ℝ] F' →L[ℝ] ℝ := f.smulRight g
    have hB : ‖of F F' B‖ ≤ 1 := by
      rw [LinearIsometryEquiv.norm_map, ContinuousLinearMap.norm_smulRight_apply]
      exact (mul_le_of_le_one_left (norm_nonneg g) hf).trans hg
    calc ‖u‖ * ‖v‖ = ‖evalL u v (of F F' B)‖ := by simp [B, hfu, hgv]
      _ ≤ ‖evalL u v‖ * ‖of F F' B‖ := (evalL u v).le_opNorm _
      _ ≤ ‖evalL u v‖ := mul_le_of_le_one_right (norm_nonneg _) hB

/-- The bilinear map sending `(u, v)` to the evaluation at `(u, v)` has norm at most `1`. -/
theorem norm_evalL_le_one : ‖(evalL : F →L[ℝ] F' →L[ℝ] BilinFormSpace₂ F F' →L[ℝ] ℝ)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound₂ _ zero_le_one fun u v ↦ by
    rw [norm_evalL_apply_apply, one_mul]

end BilinFormSpace₂

open BilinFormSpace₂

section Pullback

variable {E E' : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] [SeminormedAddCommGroup E']
  [NormedSpace ℝ E']

/-- The pullback `β ↦ β (f ·) (g ·)` of continuous bilinear forms along continuous linear maps, as
a continuous linear map. -/
def _root_.ContinuousLinearMap.bilinFormCompL (f : E →L[ℝ] F) (g : E' →L[ℝ] F') :
    BilinFormSpace₂ F F' →L[ℝ] BilinFormSpace₂ E E' :=
  (of E E').toLinearIsometry.toContinuousLinearMap.comp
    ((ContinuousLinearMap.bilinearCompL f g).comp
      (of F F').symm.toLinearIsometry.toContinuousLinearMap)

@[simp]
theorem _root_.ContinuousLinearMap.of_symm_bilinFormCompL_apply (f : E →L[ℝ] F) (g : E' →L[ℝ] F')
    (β : BilinFormSpace₂ F F') (u : E) (v : E') :
    (of E E').symm (f.bilinFormCompL g β) u v = (of F F').symm β (f u) (g v) := by
  simp [ContinuousLinearMap.bilinFormCompL]

@[simp]
theorem _root_.ContinuousLinearMap.bilinFormCompL_of (f : E →L[ℝ] F) (g : E' →L[ℝ] F')
    (B : F →L[ℝ] F' →L[ℝ] ℝ) :
    f.bilinFormCompL g (of F F' B) = of E E' (B.bilinearComp f g) := by
  ext u v
  simp

/-- Composing with a pullback turns the evaluation at a pair of vectors into the evaluation at their
images. -/
@[simp]
theorem _root_.ContinuousLinearMap.evalL_comp_bilinFormCompL (f : E →L[ℝ] F) (g : E' →L[ℝ] F')
    (u : E) (v : E') : (evalL u v).comp (f.bilinFormCompL g) = evalL (f u) (g v) := by
  ext β
  simp

/-- The pullback along `f` and `g` has norm at most `‖f‖ * ‖g‖`. -/
theorem _root_.ContinuousLinearMap.norm_bilinFormCompL_le (f : E →L[ℝ] F) (g : E' →L[ℝ] F') :
    ‖f.bilinFormCompL g‖ ≤ ‖f‖ * ‖g‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun β ↦ ?_
  obtain ⟨B, rfl⟩ := (of F F').surjective β
  rw [ContinuousLinearMap.bilinFormCompL_of, LinearIsometryEquiv.norm_map,
    LinearIsometryEquiv.norm_map, mul_comm, ← mul_assoc]
  exact ContinuousLinearMap.norm_bilinearComp_le B f g

end Pullback

variable (F F') in
/-- The continuous linear map sending a continuous bilinear form `β` on `F × F'` to the bilinear
form `(z, z') ↦ β z.fst z'.snd` on the product `WithLp 2 (F × F')`. -/
def crossBilinFormL : BilinFormSpace₂ F F' →L[ℝ] BilinFormSpace (WithLp 2 (F × F')) :=
  (WithLp.fstL 2 ℝ F F').bilinFormCompL (WithLp.sndL 2 ℝ F F')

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
    exact ((of F F').symm β).le_of_opNorm₂_le_of_le le_rfl (WithLp.norm_fst_le _ z)
      (WithLp.norm_snd_le _ z')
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
theorem _root_.WithLp.evalL_comp_crossBilinFormL (z z' : WithLp 2 (F × F')) :
    (evalL z z').comp (crossBilinFormL F F') = evalL z.fst z'.snd := by
  ext β
  simp

end TauCeti
