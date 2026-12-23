/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import TauCeti.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.Analysis.Normed.Lp.ProdLp
import TauCeti.Analysis.Normed.Operator.Bilinear

/-!
# The Banach space of continuous bilinear forms and its evaluations

For real normed spaces `F` and `F'`, `TauCeti.BilinFormSpace₂ F F'` is the Banach space of
continuous bilinear forms on `F × F'`, with the operator norm, and `TauCeti.BilinFormSpace F` is
the case `F' = F`. A pair `(u, v)` defines a continuous linear form on this space, the evaluation
`β ↦ β u v`, written `TauCeti.BilinFormSpace₂.evalL F F' u v`. It plays the role of the elementary
tensor `u ⊗ v`: it is bilinear in `(u, v)`, its norm is exactly `‖u‖ * ‖v‖`
(`TauCeti.BilinFormSpace₂.norm_evalL_apply_apply`), and a bilinear form is determined by its
evaluations (`TauCeti.BilinFormSpace₂.ext_evalL`).

Tensor-valued quantities, such as a sum of squares `∑ d, z d ⊗ z d` of vectors of a Hilbert space,
are thus represented by elements of the dual `BilinFormSpace F →L[ℝ] ℝ`, in which no tensor product
has to be completed and which is paired with bilinear forms by construction.

## Main definitions

* `TauCeti.BilinFormSpace₂ F F'`, `TauCeti.BilinFormSpace F`: the spaces of bilinear forms.
* `TauCeti.BilinFormSpace₂.of F F'`: the identity, as a linear isometry equivalence from
  `F →L[ℝ] F' →L[ℝ] ℝ`.
* `TauCeti.BilinFormSpace₂.evalL F F'`: the evaluations, as a continuous bilinear map to the dual.
* `ContinuousLinearMap.bilinFormComapL f g`: the pullback `β ↦ β (f ·) (g ·)` of bilinear forms
  along continuous linear maps, of norm at most `‖f‖ * ‖g‖`.
* `TauCeti.crossBilinFormL F F'`: the map sending a bilinear form `β` on `F × F'` to the bilinear
  form `(z, z') ↦ β z.fst z'.snd` on the ℓ² product `WithLp 2 (F × F')`.

## Implementation notes

`BilinFormSpace₂ F F'` is a type synonym for `F →L[ℝ] F' →L[ℝ] ℝ`. With the default value of the
option `maxSynthPendingDepth`, instance search finds neither the topology nor the norm of
`(F →L[ℝ] F' →L[ℝ] ℝ) →L[ℝ] ℝ`, whereas it finds those of `BilinFormSpace₂ F F' →L[ℝ] ℝ`.

## References

* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, de Gruyter, 1982, Section 26.

## Provenance

Adapted from brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: files
`BrownianMotion/Ito/TraceQuadVariation.lean` (declarations `BilinFormSpace₂`, its instances,
`BilinFormSpace₂.of`, `BilinFormSpace`, `BilinFormSpace.evalL`, `BilinFormSpace.evalL_of`,
`BilinFormSpace.norm_evalL_apply_le`) and `BrownianMotion/SemimartingaleIntegral/CrossBracket.lean`
(declaration `crossBilinFormL`), both by Rémy Degenne.
-/

public section

noncomputable section

namespace TauCeti

variable (F F' : Type*) [SeminormedAddCommGroup F] [NormedSpace ℝ F] [SeminormedAddCommGroup F']
  [NormedSpace ℝ F']

/-- The Banach space of continuous bilinear forms on `F × F'`. It is a type synonym for
`F →L[ℝ] F' →L[ℝ] ℝ`, introduced so that instance search finds the norm and topology of its
continuous dual `BilinFormSpace₂ F F' →L[ℝ] ℝ`, which it does not find for the underlying type. -/
def BilinFormSpace₂ : Type _ := F →L[ℝ] F' →L[ℝ] ℝ

instance : NormedAddCommGroup (BilinFormSpace₂ F F') :=
  letI : NormedAddCommGroup (F' →L[ℝ] ℝ) := ContinuousLinearMap.normedAddCommGroup
  letI : NormedAddCommGroup (F →L[ℝ] F' →L[ℝ] ℝ) := ContinuousLinearMap.normedAddCommGroup
  inferInstanceAs (NormedAddCommGroup (F →L[ℝ] F' →L[ℝ] ℝ))

instance : NormedSpace ℝ (BilinFormSpace₂ F F') :=
  inferInstanceAs (NormedSpace ℝ (F →L[ℝ] F' →L[ℝ] ℝ))

instance : CompleteSpace (BilinFormSpace₂ F F') :=
  inferInstanceAs (CompleteSpace (F →L[ℝ] F' →L[ℝ] ℝ))

/-- The Banach space of continuous bilinear forms on `F`, the case `F' = F` of
`BilinFormSpace₂ F F'`. -/
abbrev BilinFormSpace : Type _ := BilinFormSpace₂ F F

namespace BilinFormSpace₂

/-- A continuous bilinear form on `F × F'` as an element of `BilinFormSpace₂ F F'`. -/
def of : (F →L[ℝ] F' →L[ℝ] ℝ) ≃ₗᵢ[ℝ] BilinFormSpace₂ F F' :=
  LinearIsometryEquiv.refl ℝ _

/-- The evaluation `β ↦ β u v` of continuous bilinear forms at a pair of vectors, as a continuous
bilinear map in `(u, v)` with values in the dual of the space of bilinear forms. -/
def evalL : F →L[ℝ] F' →L[ℝ] BilinFormSpace₂ F F' →L[ℝ] ℝ :=
  (ContinuousLinearMap.flipₗᵢ ℝ (BilinFormSpace₂ F F') F' ℝ).toLinearIsometry
    |>.toContinuousLinearMap.comp (of F F').symm.toLinearIsometry.toContinuousLinearMap.flip

variable {F F'}

/-- The evaluation of `β` at `(u, v)` is the value of the underlying continuous bilinear map. -/
theorem evalL_apply (u : F) (v : F') (β : BilinFormSpace₂ F F') :
    evalL F F' u v β = (of F F').symm β u v :=
  (rfl)

@[simp]
theorem evalL_of (u : F) (v : F') (B : F →L[ℝ] F' →L[ℝ] ℝ) :
    evalL F F' u v (of F F' B) = B u v := by
  simp [evalL_apply]

/-- A continuous bilinear form is determined by its evaluations at pairs of vectors. -/
@[ext]
theorem ext_evalL {β γ : BilinFormSpace₂ F F'} (h : ∀ u v, evalL F F' u v β = evalL F F' u v γ) :
    β = γ :=
  (of F F').symm.injective <| by ext u v; simpa only [evalL_apply] using h u v

/-- The evaluation at `(u, v)` has norm `‖u‖ * ‖v‖`. -/
@[simp]
theorem norm_evalL_apply_apply (u : F) (v : F') : ‖evalL F F' u v‖ = ‖u‖ * ‖v‖ := by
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
    calc ‖u‖ * ‖v‖ = ‖evalL F F' u v (of F F' B)‖ := by simp [B, hfu, hgv]
      _ ≤ ‖evalL F F' u v‖ * ‖of F F' B‖ := (evalL F F' u v).le_opNorm _
      _ ≤ ‖evalL F F' u v‖ := mul_le_of_le_one_right (norm_nonneg _) hB

end BilinFormSpace₂

end TauCeti

namespace ContinuousLinearMap

open TauCeti TauCeti.BilinFormSpace₂

variable {F F' E E' : Type*} [SeminormedAddCommGroup F] [NormedSpace ℝ F]
  [SeminormedAddCommGroup F'] [NormedSpace ℝ F'] [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  [SeminormedAddCommGroup E'] [NormedSpace ℝ E']

/-- The pullback `β ↦ β (f ·) (g ·)` of continuous bilinear forms along continuous linear maps, as
a continuous linear map. -/
def bilinFormComapL (f : E →L[ℝ] F) (g : E' →L[ℝ] F') :
    BilinFormSpace₂ F F' →L[ℝ] BilinFormSpace₂ E E' :=
  ((of E E').toLinearIsometry.toContinuousLinearMap.comp
    (bilinearCompL f g)).comp
      (of F F').symm.toLinearIsometry.toContinuousLinearMap

@[simp]
theorem bilinFormComapL_of (f : E →L[ℝ] F) (g : E' →L[ℝ] F') (B : F →L[ℝ] F' →L[ℝ] ℝ) :
    bilinFormComapL f g (of F F' B) = of E E' (B.bilinearComp f g) := by
  simp [bilinFormComapL, bilinearCompL_apply]

/-- Evaluating a pullback amounts to evaluating at the images of the vectors. -/
@[simp]
theorem evalL_bilinFormComapL (f : E →L[ℝ] F) (g : E' →L[ℝ] F') (u : E) (v : E')
    (β : BilinFormSpace₂ F F') :
    evalL E E' u v (bilinFormComapL f g β) = evalL F F' (f u) (g v) β := by
  obtain ⟨B, rfl⟩ := (of F F').surjective β
  simp

/-- The pullback along `f` and `g` has norm at most `‖f‖ * ‖g‖`. -/
theorem norm_bilinFormComapL_le (f : E →L[ℝ] F) (g : E' →L[ℝ] F') :
    ‖bilinFormComapL f g‖ ≤ ‖f‖ * ‖g‖ := by
  refine opNorm_le_bound _ (by positivity) fun β ↦ ?_
  obtain ⟨B, rfl⟩ := (of F F').surjective β
  rw [bilinFormComapL_of, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map, mul_comm,
    ← mul_assoc]
  exact norm_bilinearComp_le B f g

end ContinuousLinearMap

namespace TauCeti

variable (F F' : Type*) [SeminormedAddCommGroup F] [NormedSpace ℝ F] [SeminormedAddCommGroup F']
  [NormedSpace ℝ F']

open BilinFormSpace₂

/-- The continuous linear map sending a continuous bilinear form `β` on `F × F'` to the bilinear
form `(z, z') ↦ β z.fst z'.snd` on the ℓ² product `WithLp 2 (F × F')`. -/
def crossBilinFormL : BilinFormSpace₂ F F' →L[ℝ] BilinFormSpace (WithLp 2 (F × F')) :=
  (WithLp.fstL 2 ℝ F F').bilinFormComapL (WithLp.sndL 2 ℝ F F')

variable {F F'}

/-- The evaluation of `crossBilinFormL F F' β` at `(z, z')` is `β z.fst z'.snd`. -/
@[simp]
theorem _root_.WithLp.evalL_crossBilinFormL (z z' : WithLp 2 (F × F')) (β : BilinFormSpace₂ F F') :
    evalL _ _ z z' (crossBilinFormL F F' β) = evalL F F' z.fst z'.snd β := by
  simp [crossBilinFormL]

/-- The map `crossBilinFormL F F'` has norm at most one. -/
theorem norm_crossBilinFormL_le : ‖crossBilinFormL F F'‖ ≤ 1 :=
  (ContinuousLinearMap.norm_bilinFormComapL_le _ _).trans <|
    (mul_le_of_le_one_left (norm_nonneg _) (WithLp.norm_fstL_le_one ..)).trans
      (WithLp.norm_sndL_le_one ..)

end TauCeti
