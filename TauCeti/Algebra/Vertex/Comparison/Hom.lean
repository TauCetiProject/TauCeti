/-
Copyright (c) 2026 Fedor K. Popov and Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fedor K. Popov, Jin-Cheng Guu
-/
module

public import TauCeti.Algebra.Vertex.Comparison.Fields
public import TauCeti.Algebra.Vertex.Ideal.Conformal

/-!
# Coefficient and native morphisms of vertex algebras

Vacuum-preserving linear maps intertwining every exponent coefficient correspond to the
existing native formal vertex algebra morphisms, on the same underlying linear maps.
The dictionary sends mode n to exponent −n−1 at every integer. Translation preservation
comes from the native morphism theorem. The graded conformal restriction retains the
specified conformal vectors and all actual grading pieces on both sides.

The source convention is adapted from Fedor K. Popov's IsVOAHom in the maintained
Lean_VOA SimpleImage source, commit 72b113f91d3cf4a9e9ea24ea5ab9a711db2a36a1.
We deeply thank Fedor K. Popov and Leonardo Rastelli for their foundational work.
The original textbook Vertex Operator Algebras in Lean, v1.1, credits Fedor Popov and
Leonardo Rastelli, with Claude (Anthropic). Apache-2.0 source notices are preserved.
Tau Ceti integration by Jin-Cheng Guu, aided by Muse Spark and Codex.

## References

* F. Popov and L. Rastelli, with Claude (Anthropic), Vertex Operator Algebras in Lean,
  v1.1, §5.5, Definition 5.22 and Theorem 5.23, printed pages 224–225.
-/

public section

noncomputable section

open scoped VertexOperator

namespace TauCeti.VertexCoefficientComparison

section Formal

variable {R V W U : Type*} [CommRing R]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
  [AddCommGroup U] [Module R U]
  {A : FormalVertexAxioms R V} {B : FormalVertexAxioms R W}
  {C : FormalVertexAxioms R U}

/-- The source morphism laws on the same linear map, at every exponent coefficient. -/
def PreservesCoefficients (A : FormalVertexAxioms R V) (B : FormalVertexAxioms R W)
    (f : V →ₗ[R] W) : Prop :=
  f A.vacuum = B.vacuum ∧ ∀ (a b : V) (j : ℤ),
    f ((HVertexOperator.coeff (A.field a) j) b) =
      (HVertexOperator.coeff (B.field (f a)) j) (f b)

/-- Coefficient-preserving maps are a subtype of the original linear maps. -/
abbrev CoefficientHom (A : FormalVertexAxioms R V) (B : FormalVertexAxioms R W) :=
  {f : V →ₗ[R] W // PreservesCoefficients A B f}

/-- Convert every exponent law to the native mode law using j = −n−1. -/
def CoefficientHom.toNative (f : CoefficientHom A B) : A.Hom B where
  toLinearMap := f.val
  map_vacuum' := f.property.1
  map_ncoeff_field_apply' a b n := by
    simpa only [VertexOperator.ncoeff_apply, LinearMap.toFun_eq_coe] using f.property.2 a b (-n - 1)

/-- Recover all exponent laws from the native mode law using n = −j−1. -/
def _root_.TauCeti.FormalVertexAxioms.Hom.toCoefficientHom (f : A.Hom B) :
    CoefficientHom A B :=
  ⟨f.toLinearMap, f.map_vacuum, fun a b j ↦ by
    rw [VertexOperator.coeff_eq_ncoeff, VertexOperator.coeff_eq_ncoeff]
    exact f.map_ncoeff_field_apply a b (-j - 1)⟩

/-- Both inverse maps retain the identical underlying linear map. -/
def coefficientHomEquivNative : CoefficientHom A B ≃ A.Hom B where
  toFun := CoefficientHom.toNative
  invFun := FormalVertexAxioms.Hom.toCoefficientHom
  left_inv _ := Subtype.ext rfl
  right_inv _ := FormalVertexAxioms.Hom.toLinearMap_injective rfl

/-- The forward comparison leaves the source linear map unchanged. -/
@[simp]
theorem coefficientHomEquivNative_toLinearMap (f : CoefficientHom A B) :
    (coefficientHomEquivNative f).toLinearMap = f.val := by
  simp only [coefficientHomEquivNative, Equiv.coe_fn_mk, CoefficientHom.toNative]

/-- The reverse comparison leaves the native linear map unchanged. -/
@[simp]
theorem coefficientHomEquivNative_symm_val (f : A.Hom B) :
    (coefficientHomEquivNative.symm f).val = f.toLinearMap := by
  simp only [coefficientHomEquivNative, Equiv.coe_fn_mk, Equiv.symm_mk,
    FormalVertexAxioms.Hom.toCoefficientHom]

/-- The coefficient identity map. -/
def CoefficientHom.id (A : FormalVertexAxioms R V) : CoefficientHom A A :=
  ⟨LinearMap.id, rfl, fun _ _ _ ↦ rfl⟩

/-- Composition on the source side is the actual composition of linear maps. -/
def CoefficientHom.comp (g : CoefficientHom B C) (f : CoefficientHom A B) :
    CoefficientHom A C :=
  ⟨g.val.comp f.val, by
    constructor
    · change g.val (f.val A.vacuum) = C.vacuum
      rw [f.property.1, g.property.1]
    · intro a b j
      simp only [LinearMap.comp_apply]
      rw [f.property.2, g.property.2]⟩

/-- The comparison preserves identity as an equality of native morphisms. -/
@[simp]
theorem coefficientHomEquivNative_id (A : FormalVertexAxioms R V) :
    coefficientHomEquivNative (CoefficientHom.id A) = FormalVertexAxioms.Hom.id A :=
  FormalVertexAxioms.Hom.toLinearMap_injective (by
    simp only [coefficientHomEquivNative_toLinearMap, CoefficientHom.id,
      FormalVertexAxioms.Hom.toLinearMap_id])

/-- The comparison preserves composition as an equality of native morphisms. -/
@[simp]
theorem coefficientHomEquivNative_comp (g : CoefficientHom B C) (f : CoefficientHom A B) :
    coefficientHomEquivNative (g.comp f) =
      (coefficientHomEquivNative g).comp (coefficientHomEquivNative f) :=
  FormalVertexAxioms.Hom.toLinearMap_injective (by
    simp only [coefficientHomEquivNative_toLinearMap, CoefficientHom.comp,
      FormalVertexAxioms.Hom.toLinearMap_comp])

/-- The coefficient laws already force preservation of intrinsic translation. -/
theorem CoefficientHom.map_translation (f : CoefficientHom A B) (a : V) :
    f.val (A.translation a) = B.translation (f.val a) :=
  f.toNative.map_translation a

/-- The entire factorization identity transports to coefficient morphisms. -/
theorem coefficientHom_quotientLift_comp (f : A.Hom B) (p : Submodule R V)
    (hp : A.IsIdeal p) (hf : p ≤ LinearMap.ker f.toLinearMap) :
    (coefficientHomEquivNative.symm (f.quotientLift p hp hf)).comp
      (coefficientHomEquivNative.symm (A.quotientProjection p hp)) =
        coefficientHomEquivNative.symm f := by
  apply coefficientHomEquivNative.injective
  rw [coefficientHomEquivNative_comp]
  simp only [Equiv.apply_symm_apply, FormalVertexAxioms.Hom.quotientLift_comp_quotientProjection]

end Formal

section Conformal

variable {K V W : Type*} [Field K] [CharZero K]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  {A : VertexOperatorAlgebraAxioms K V} {B : VertexOperatorAlgebraAxioms K W}

/-- Preserve the actual conformal vectors and every actual integer grading piece. -/
def PreservesConformalGrading (A : VertexOperatorAlgebraAxioms K V)
    (B : VertexOperatorAlgebraAxioms K W) (f : V →ₗ[K] W) : Prop :=
  f A.conformalVector = B.conformalVector ∧
    ∀ (d : ℤ) (v : V), v ∈ A.grading d → f v ∈ B.grading d

/-- Restrict the full coefficient comparison on both sides to the same additional laws. -/
def conformalCoefficientHomEquivNative :
    {f : CoefficientHom A.toFormalVertexAxioms B.toFormalVertexAxioms //
      PreservesConformalGrading A B f.val} ≃
    {f : A.Hom B.toFormalVertexAxioms // PreservesConformalGrading A B f.toLinearMap} where
  toFun f := ⟨coefficientHomEquivNative f.val, f.property⟩
  invFun f := ⟨coefficientHomEquivNative.symm f.val, f.property⟩
  left_inv f := Subtype.ext (coefficientHomEquivNative.symm_apply_apply f.val)
  right_inv f := Subtype.ext (coefficientHomEquivNative.apply_symm_apply f.val)

/-- Forgetting the conformal and grading laws commutes with the formal comparison. -/
@[simp]
theorem conformalCoefficientHomEquivNative_val
    (f : {f : CoefficientHom A.toFormalVertexAxioms B.toFormalVertexAxioms //
      PreservesConformalGrading A B f.val}) :
    (conformalCoefficientHomEquivNative f).val = coefficientHomEquivNative f.val := by
  simp only [conformalCoefficientHomEquivNative, Equiv.coe_fn_mk]

/-- Intertwining all Virasoro modes is exactly preservation of the conformal vector. -/
theorem CoefficientHom.map_L_iff
    (f : CoefficientHom A.toFormalVertexAxioms B.toFormalVertexAxioms) :
    (∀ (n : ℤ) (v : V), f.val (A.L n v) = B.L n (f.val v)) ↔
      f.val A.conformalVector = B.conformalVector := by
  constructor
  · intro h
    have hv := h (-2) A.vacuum
    simpa only [VertexOperatorAlgebraAxioms.L_def, show (-2 + 1 : ℤ) = -1 by decide,
      FormalVertexAxioms.ncoeff_neg_one_field_apply_vacuum, f.property.1] using hv
  · intro hω n v
    rw [VertexOperatorAlgebraAxioms.L_def, VertexOperatorAlgebraAxioms.L_def]
    have h := f.toNative.map_ncoeff_field_apply A.conformalVector v (n + 1)
    simpa only [CoefficientHom.toNative, FormalVertexAxioms.Hom.coe_mk, hω] using h

/-- In canonical graded conformal algebras the conformal law already preserves every grading. -/
theorem CoefficientHom.preservesConformalGrading_iff
    (f : CoefficientHom A.toFormalVertexAxioms B.toFormalVertexAxioms) :
    PreservesConformalGrading A B f.val ↔ f.val A.conformalVector = B.conformalVector := by
  refine ⟨fun h ↦ h.1, fun hω ↦ ⟨hω, ?_⟩⟩
  intro d v hv
  rw [B.grading_eq_eigenspace_L_zero, Module.End.mem_eigenspace_iff]
  rw [← f.map_L_iff.2 hω 0 v, A.L_zero_apply hv, map_smul]

/-- The landed conformal quotient projection belongs to the restricted comparison. -/
def conformalQuotientProjection (A : VertexOperatorAlgebraAxioms K V)
    (p : Submodule K V) (hp : A.IsIdeal p) :
    {f : CoefficientHom A.toFormalVertexAxioms (A.quotient p hp).toFormalVertexAxioms //
      PreservesConformalGrading A (A.quotient p hp) f.val} :=
  ⟨coefficientHomEquivNative.symm (A.quotientProjection p hp), by
    constructor
    · rw [coefficientHomEquivNative_symm_val,
        VertexOperatorAlgebraAxioms.toLinearMap_quotientProjection, Submodule.mkQ_apply,
        VertexOperatorAlgebraAxioms.quotient_conformalVector]
    · intro d v hv
      rw [coefficientHomEquivNative_symm_val]
      exact A.quotientProjection_apply_mem_grading p hp hv⟩

/-- The restricted quotient consumer keeps the canonical linear projection. -/
@[simp]
theorem conformalQuotientProjection_val (A : VertexOperatorAlgebraAxioms K V)
    (p : Submodule K V) (hp : A.IsIdeal p) :
    (conformalQuotientProjection A p hp).val.val = p.mkQ := by
  simp only [conformalQuotientProjection, coefficientHomEquivNative_symm_val,
    VertexOperatorAlgebraAxioms.toLinearMap_quotientProjection]

end Conformal

end TauCeti.VertexCoefficientComparison
