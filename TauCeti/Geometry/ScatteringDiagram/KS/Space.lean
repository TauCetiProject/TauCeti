/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.PositiveDegrees.Basic
public import TauCeti.Geometry.Toric.Algebraic.Lattice.Dual

/-!
# Real dual models for scattering diagrams

A `KSSpace` identifies the ambient real vector space with the real characters of the
degree group, compatibly with the integral dual lattice. Evaluating at a degree gives
a linear functional on this space. The cutoff functional determines a point where
every positive degree evaluates positively.

Adapted from `Mei/Geometry/ScatteringDiagram/KS/Space.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), commit
`b8e87a259d4a511370e5f8365cc9bc604614d979` (Apache 2.0).
Original notice: Copyright (c) 2026 Mei contributors. All rights reserved.
Authors: Codex.
-/

public section

namespace TauCeti

open Toric
open scoped TensorProduct

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : (N →+ ℤ) →+ V}

/-- A real dual model for Kontsevich–Soibelman diagrams, with evaluation extending the
pairing between the degree group and its integral dual. -/
@[ext]
structure KSSpace (_ : IsIntegralLattice i) where
  /-- Points of the ambient vector space as real additive characters. -/
  evaluation : V ≃ₗ[ℝ] (N →+ ℝ)
  /-- On lattice points, evaluation is the integral dual pairing. -/
  evaluation_lattice (m : N →+ ℤ) (n : N) : evaluation (i m) n = (m n : ℝ)

namespace KSSpace

attribute [simp] evaluation_lattice

variable {h : IsIntegralLattice i} (s : KSSpace h)

/-- The linear functional on the ambient space given by evaluation at a degree. -/
def normal (n : N) : V →ₗ[ℝ] ℝ where
  toFun θ := s.evaluation θ n
  map_add' θ η := by simp
  map_smul' r θ := by simp

/-- The degree normal is evaluated by the character represented by the point. -/
@[simp]
theorem normal_apply (n : N) (θ : V) : s.normal n θ = s.evaluation θ n := (rfl)

/-- Degree normals are real extensions of integral evaluations on the dual lattice. -/
theorem normal_eq_realCharacter (n : N) :
    s.normal n = h.realCharacter (AddMonoidHom.eval n) :=
  h.eq_realCharacter fun m => s.evaluation_lattice m n

/-- The cutoff functional viewed as a point of the real dual space. -/
def degreePoint (d : PositiveDegrees N) : V :=
  s.evaluation.symm ((Int.castAddHom ℝ).comp d.degree)

/-- Evaluating the degree point recovers the cutoff functional. -/
@[simp]
theorem evaluation_degreePoint (d : PositiveDegrees N) (n : N) :
    s.evaluation (s.degreePoint d) n = (d.degree n : ℝ) := by
  simp [degreePoint]

/-- Every nonzero allowed degree evaluates positively at the degree point. -/
theorem evaluation_degreePoint_pos (d : PositiveDegrees N) {n : N}
    (hn : n ∈ d.monoid) (hn0 : n ≠ 0) : 0 < s.evaluation (s.degreePoint d) n := by
  simpa only [evaluation_degreePoint, Int.cast_pos] using d.degree_pos hn hn0

/-- Every nonzero allowed degree defines a nonzero normal. -/
theorem normal_ne_zero (d : PositiveDegrees N) {n : N}
    (hn : n ∈ d.monoid) (hn0 : n ≠ 0) : s.normal n ≠ 0 := by
  intro he
  have hz := LinearMap.congr_fun he (s.degreePoint d)
  exact (s.evaluation_degreePoint_pos d hn hn0).ne' (by simpa using hz)

/-- An integral lattice in the ambient space indexed by the dual of a finite free degree
lattice determines the real dual model. -/
noncomputable def ofLattice [Module.Free ℤ N] [Module.Finite ℤ N]
    (h : IsIntegralLattice i) : KSSpace h := by
  letI := h.finiteDimensional
  have hN : IsIntegralLattice (TensorProduct.mk ℤ ℝ N 1).toAddMonoidHom :=
    isIntegralLattice_iff.mpr ⟨inferInstance, inferInstance, LinearEquiv.refl ℝ (ℝ ⊗[ℤ] N),
      fun _ => rfl⟩
  let e : N ≃+ ((N →+ ℤ) →+ ℤ) := AddEquiv.ofBijective AddMonoidHom.eval (by
    refine ⟨?_, hN.exists_eval_eq⟩
    intro x y he
    apply (Module.evalEquiv ℤ N).injective
    ext f
    exact DFunLike.congr_fun he f.toAddMonoidHom)
  let ev : V →ₗ[ℝ] (N →+ ℝ) :=
    { toFun := fun θ =>
        { toFun := fun n => h.realCharacter (AddMonoidHom.eval n) θ
          map_zero' := by simp
          map_add' := by intros; simp }
      map_add' := by intros; ext; simp
      map_smul' := by intros; ext; simp }
  refine ⟨LinearEquiv.ofBijective ev ⟨?_, ?_⟩, fun m n => h.realCharacter_apply _ _⟩
  · intro x y he
    apply (Module.evalEquiv ℝ V).injective
    apply h.dual.isBaseChange.algHom_ext
    intro m
    obtain ⟨n, rfl⟩ := e.surjective m
    exact DFunLike.congr_fun he n
  · intro f
    obtain ⟨θ, hθ⟩ := h.exists_realCharacter_apply_eq (f.comp e.symm.toAddMonoidHom)
    refine ⟨θ, AddMonoidHom.ext fun n => ?_⟩
    exact (hθ (e n)).trans (congrArg f (e.symm_apply_apply n))

end KSSpace
end TauCeti
