/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Algebra.Monoid
public import Mathlib.RepresentationTheory.Coinduced
public import TauCeti.RepresentationTheory.Subrepresentation

/-!
# Coinduction on functions of class `C^n`

The functions in a coinduced representation satisfy a covariance law on the left.
The functions of class `C^n` form a subrepresentation under right translation.
For normalized induction on a real group take the inclusion of the parabolic
and twist the inducing representation by the positive square root of the modulus.
Here `n : ℕ∞ω` is the order in `ContMDiff`, including smooth and analytic functions.
Postcomposition with an intertwining map of class `C^n` gives an intertwining map
between the resulting subrepresentations.
-/

public noncomputable section

open Manifold
open scoped ContDiff Manifold

namespace Representation

variable {𝕜 E H : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H) (n : ℕ∞ω)
  {P G : Type*} [Monoid P] [Monoid G] [TopologicalSpace G] [ChartedSpace H G]
  [ContMDiffMul I n G] (φ : P →* G)
  {R V W U : Type*} [Semiring R] [NormedAddCommGroup V] [NormedSpace 𝕜 V] [Module R V]
  [SMulCommClass 𝕜 R V] [ContinuousConstSMul R V] (σ : Representation R P V)

/-- The subrepresentation of `coind φ σ` consisting of covariant functions of class `C^n`. -/
def contMDiffCoind : Subrepresentation (coind φ σ) where
  toSubmodule := {
    carrier := {f | ContMDiff I 𝓘(𝕜, V) n f.val}
    zero_mem' := contMDiff_const
    add_mem' := fun {_ _} hf hg ↦ ContMDiff.add hf hg
    smul_mem' := fun c _ hf ↦ (contDiff_const_smul c).contMDiff.comp hf }
  apply_mem_toSubmodule g f hf := by
    have ht : (coind φ σ g f).val = fun x ↦ f.val (x * g) :=
      funext fun x ↦ coe_coind_apply φ σ g x f
    have h : ContMDiff I 𝓘(𝕜, V) n f.val := hf
    -- Membership in the submodule being defined is the condition on the underlying function.
    change ContMDiff I 𝓘(𝕜, V) n (coind φ σ g f).val
    rw [ht]
    exact h.comp (contMDiff_mul_right (a := g) (I := I) (n := n))

variable {I n φ σ}

@[simp]
theorem mem_contMDiffCoind (f : coindV φ σ) :
    f ∈ contMDiffCoind I n φ σ ↔ ContMDiff I 𝓘(𝕜, V) n f.val :=
  Iff.rfl

variable [NormedAddCommGroup W] [NormedSpace 𝕜 W] [Module R W] [SMulCommClass 𝕜 R W]
  [ContinuousConstSMul R W] {τ : Representation R P W}
  (f : σ.IntertwiningMap τ) (hf : ContMDiff 𝓘(𝕜, V) 𝓘(𝕜, W) n f)

variable (I φ) in
/-- Postcompose covariant functions with an intertwining map of class `C^n`. -/
def contMDiffCoindMap (hf : ContMDiff 𝓘(𝕜, V) 𝓘(𝕜, W) n f) :
    (contMDiffCoind I n φ σ).toRepresentation.IntertwiningMap
      (contMDiffCoind I n φ τ).toRepresentation :=
  ((coindMap φ f).comp (contMDiffCoind I n φ σ).subtype).codRestrict _
    fun x ↦ by
      simp only [IntertwiningMap.comp_apply, Subrepresentation.coe_subtype]
      apply (mem_contMDiffCoind _).mpr
      rw [coe_coindMap_apply]
      exact hf.comp ((mem_contMDiffCoind x.val).mp x.property)

@[simp]
theorem coe_contMDiffCoindMap_apply_apply (x : (contMDiffCoind I n φ σ).toSubmodule) (g : G) :
    (contMDiffCoindMap I φ f hf x).val g = f (x.val g) := by
  simp [contMDiffCoindMap]

variable (I n φ σ) in
@[simp]
theorem contMDiffCoindMap_id :
    contMDiffCoindMap (n := n) I φ (IntertwiningMap.id σ) contMDiff_id =
      IntertwiningMap.id (contMDiffCoind I n φ σ).toRepresentation :=
  IntertwiningMap.ext <| LinearMap.ext fun x ↦ Subtype.ext <| Subtype.ext <|
    funext fun y ↦ by simp [contMDiffCoindMap]

variable [NormedAddCommGroup U] [NormedSpace 𝕜 U] [Module R U] [SMulCommClass 𝕜 R U]
  [ContinuousConstSMul R U] {υ : Representation R P U}

/-- Postcomposition on the induced representations respects composition of intertwiners. -/
theorem contMDiffCoindMap_comp (g : τ.IntertwiningMap υ)
    (hg : ContMDiff 𝓘(𝕜, W) 𝓘(𝕜, U) n g) :
    contMDiffCoindMap I φ (g.comp f) (hg.comp hf) =
      (contMDiffCoindMap I φ g hg).comp (contMDiffCoindMap I φ f hf) :=
  IntertwiningMap.ext <| LinearMap.ext fun x ↦ Subtype.ext <| Subtype.ext <|
    funext fun y ↦ by simp [contMDiffCoindMap]

end Representation
