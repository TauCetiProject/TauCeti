/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.BaseChange.Hom
public import TauCeti.Algebra.Lie.RestrictScalars
public import TauCeti.Algebra.Lie.SpecialLinear.TraceForm
public import TauCeti.Algebra.Matrix.BaseChange

/-!
# Extension of scalars of the special linear Lie algebra

For a commutative `R`-algebra `B`, the extension of scalars `B ⊗[R] sl n R` of the Lie algebra of
trace-zero matrices over `R` is the Lie algebra `sl n B`, by `b ⊗ x ↦ b x`
(`LieAlgebra.SpecialLinear.baseChangeEquiv`). This needs no hypothesis on `R` or on the matrix size:
a matrix unit `Eᵢᵢ` splits the trace, so `sl n R` is a direct summand of the matrices.
-/

public section

noncomputable section

open Matrix
open scoped TensorProduct

namespace LieAlgebra.SpecialLinear

attribute [local instance 100] LieRing.ofAssociativeRing

variable (R B n : Type*) [CommRing R] [CommRing B] [Algebra R B] [Fintype n] [DecidableEq n]

/-- The entrywise map from trace-zero matrices over `R` to trace-zero matrices over `B`. -/
private def mapHom : sl n R →ₗ⁅R⁆ sl n B where
  toFun x := ⟨(x : Matrix n n R).map (algebraMap R B), by
    rw [mem_sl_iff, ← AddMonoidHom.map_trace, mem_sl_iff.1 x.property, map_zero]⟩
  map_add' x y := Subtype.ext (by simp [Matrix.map_add])
  map_smul' r x := Subtype.ext
    (map_smul ((Algebra.ofId R B).mapMatrix : Matrix n n R →ₐ[R] Matrix n n B) r x.val)
  map_lie' {x y} := Subtype.ext (by simp [Ring.lie_def, Matrix.map_sub, Matrix.map_mul])

variable {R B n} in
/-- The matrix of the image of a tensor under the `B`-linear extension of the entrywise map. -/
private theorem coe_liftBaseChange_mapHom (u : B ⊗[R] sl n R) :
    ((mapHom R B n).liftBaseChange B u : Matrix n n B) =
      TauCeti.Algebra.matrixBaseChangeAlgEquiv R B n
        (((sl n R).incl : sl n R →ₗ[R] Matrix n n R).baseChange B u) := by
  induction u with
  | add u v hu hv => simp only [map_add, AddMemClass.coe_add, hu, hv]
  | tmul b x => simp [mapHom]

private theorem bijective_liftBaseChange_mapHom :
    Function.Bijective ((mapHom R B n).liftBaseChange B) := by
  rcases isEmpty_or_nonempty n with hn | ⟨⟨i⟩⟩
  · have := (inferInstance : Subsingleton (sl n R))
    exact ⟨Function.injective_of_subsingleton _, fun x ↦ ⟨0, Subsingleton.elim _ _⟩⟩
  -- `r x = x - tr x • Eᵢᵢ` is a retraction of the matrices onto the trace-zero matrices.
  let j : sl n R →ₗ[R] Matrix n n R := (sl n R).incl
  let r : Matrix n n R →ₗ[R] sl n R :=
    (LinearMap.id - (singleLinearMap R i i).comp (traceLinearMap n R R)).codRestrict
      (sl n R).toSubmodule fun x ↦ by simp [mem_sl_iff]
  have hr (x : Matrix n n R) : (r x : Matrix n n R) = x - Matrix.single i i x.trace := rfl
  have hrj : r ∘ₗ j = LinearMap.id := LinearMap.ext fun x ↦ Subtype.ext <| by
    simp [j, hr, mem_sl_iff.1 x.property]
  have h (A : B ⊗[R] Matrix n n R) :
      ((mapHom R B n).liftBaseChange B (r.baseChange B A) : Matrix n n B) =
        TauCeti.Algebra.matrixBaseChangeAlgEquiv R B n A -
          Matrix.single i i (TauCeti.Algebra.matrixBaseChangeAlgEquiv R B n A).trace := by
    induction A with
    | add A A' hA hA' =>
      simp only [map_add, AddMemClass.coe_add, hA, hA', trace_add, single_add]
      abel
    | tmul b x => simp [mapHom, hr, smul_sub, ← AddMonoidHom.map_trace, Matrix.map_sub]
  refine ⟨(injective_iff_map_eq_zero _).2 fun u hu ↦ ?_, fun X ↦
    ⟨r.baseChange B ((TauCeti.Algebra.matrixBaseChangeAlgEquiv R B n).symm X), Subtype.ext ?_⟩⟩
  · have hu' : j.baseChange B u = 0 := by
      have hE := coe_liftBaseChange_mapHom u
      rw [hu] at hE
      exact (map_eq_zero_iff _ (TauCeti.Algebra.matrixBaseChangeAlgEquiv R B n).injective).1 hE.symm
    rw [← LinearMap.id_apply (R := B) u, ← LinearMap.baseChange_id, ← hrj,
      LinearMap.baseChange_comp, LinearMap.comp_apply, hu', map_zero]
  · rw [h, AlgEquiv.apply_symm_apply, mem_sl_iff.1 X.property, Matrix.single_zero, sub_zero]

/-- **Extension of scalars of trace-zero matrices**: `B ⊗[R] sl n R ≃ sl n B`, by
`b ⊗ x ↦ b x`. -/
def baseChangeEquiv : B ⊗[R] sl n R ≃ₗ⁅B⁆ sl n B :=
  LieEquiv.ofBijective _ (bijective_liftBaseChange_mapHom R B n)

variable {R B n}

/-- The matrix of `b ⊗ x` is `b x`. -/
@[simp]
theorem coe_baseChangeEquiv_tmul (b : B) (x : sl n R) :
    (baseChangeEquiv R B n (b ⊗ₜ x) : Matrix n n B) =
      b • (x : Matrix n n R).map (algebraMap R B) := by
  refine (coe_liftBaseChange_mapHom (b ⊗ₜ x)).trans ?_
  simp

/-- The `B`-bilinear extension of the trace form of `sl n R` is the trace of the product of matrices
over `B`. -/
theorem baseChange_traceForm_apply (u v : B ⊗[R] sl n R) :
    (traceForm R n).baseChange B u v =
      ((baseChangeEquiv R B n u : Matrix n n B) * baseChangeEquiv R B n v).trace := by
  induction u with
  | add u₁ u₂ h₁ h₂ => simp [h₁, h₂, add_mul]
  | tmul b x =>
    induction v with
    | add v₁ v₂ h₁ h₂ => simp [h₁, h₂, mul_add]
    | tmul c y =>
      rw [LinearMap.BilinForm.baseChange_tmul, traceForm_apply, coe_baseChangeEquiv_tmul,
        coe_baseChangeEquiv_tmul, Matrix.smul_mul, Matrix.mul_smul, ← Matrix.map_mul, trace_smul,
        trace_smul, ← AddMonoidHom.map_trace, smul_smul, Algebra.smul_def, smul_eq_mul]
      ring

/-- The trace-zero matrix over `B` with entries in `R` corresponds to `1 ⊗ x`. -/
theorem baseChangeEquiv_symm_eq_one_tmul {X : sl n B} {x : sl n R}
    (h : (X : Matrix n n B) = (x : Matrix n n R).map (algebraMap R B)) :
    (baseChangeEquiv R B n).symm X = 1 ⊗ₜ x := by
  rw [LieEquiv.symm_apply_eq]
  exact Subtype.ext (by rw [h, coe_baseChangeEquiv_tmul, one_smul])

end LieAlgebra.SpecialLinear
