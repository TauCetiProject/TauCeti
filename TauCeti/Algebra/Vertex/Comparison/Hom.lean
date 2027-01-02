/-
Copyright (c) 2026 Fedor K. Popov and Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fedor K. Popov, Jin-Cheng Guu
-/
module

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
Tau Ceti integration by Jin-Cheng Guu, aided by Muse Spark, Codex and Claude.

## References

* F. Popov and L. Rastelli, with Claude (Anthropic), Vertex Operator Algebras in Lean,
  v1.1, §5.5, Definition 5.22 and Theorem 5.23, printed pages 224–225.
-/

public section

noncomputable section

open scoped VertexOperator

namespace TauCeti.VertexCoefficientComparison

section Formal

variable {R V W U X : Type*} [CommRing R]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
  [AddCommGroup U] [Module R U] [AddCommGroup X] [Module R X]
  {A : FormalVertexAxioms R V} {B : FormalVertexAxioms R W}
  {C : FormalVertexAxioms R U} {D : FormalVertexAxioms R X}

/-- The source morphism laws on the same linear map, at every exponent coefficient. -/
def PreservesCoefficients (A : FormalVertexAxioms R V) (B : FormalVertexAxioms R W)
    (f : V →ₗ[R] W) : Prop :=
  f A.vacuum = B.vacuum ∧ ∀ (a b : V) (j : ℤ),
    f ((HVertexOperator.coeff (A.field a) j) b) =
      (HVertexOperator.coeff (B.field (f a)) j) (f b)

/-- A linear map preserves coefficients exactly when it preserves the vacuum and intertwines every
exponent coefficient. -/
theorem preservesCoefficients_iff {f : V →ₗ[R] W} :
    PreservesCoefficients A B f ↔
      f A.vacuum = B.vacuum ∧ ∀ (a b : V) (j : ℤ),
        f ((HVertexOperator.coeff (A.field a) j) b) =
          (HVertexOperator.coeff (B.field (f a)) j) (f b) :=
  Iff.rfl

/-- Coefficient-preserving maps are a subtype of the original linear maps. -/
abbrev CoefficientHom (A : FormalVertexAxioms R V) (B : FormalVertexAxioms R W) :=
  {f : V →ₗ[R] W // PreservesCoefficients A B f}

namespace CoefficientHom

/-- A coefficient morphism preserves the vacuum. -/
@[simp]
theorem map_vacuum (f : CoefficientHom A B) : f.val A.vacuum = B.vacuum :=
  f.property.1

/-- A coefficient morphism intertwines every exponent coefficient. -/
theorem map_coeff_field_apply (f : CoefficientHom A B) (a b : V) (j : ℤ) :
    f.val ((HVertexOperator.coeff (A.field a) j) b) =
      (HVertexOperator.coeff (B.field (f.val a)) j) (f.val b) :=
  f.property.2 a b j

/-- A coefficient morphism intertwines every mode, reading mode `n` at exponent `-n - 1`. This is
the simp normal form of `map_coeff_field_apply`. -/
@[simp]
theorem map_ncoeff_field_apply (f : CoefficientHom A B) (a b : V) (n : ℤ) :
    f.val (((A.field a)[[n]]) b) = ((B.field (f.val a))[[n]]) (f.val b) := by
  simpa only [VertexOperator.ncoeff_apply] using f.map_coeff_field_apply a b (-n - 1)

/-- Convert every exponent law to the native mode law using `j = -n - 1`. -/
def toNative (f : CoefficientHom A B) : A.Hom B where
  toLinearMap := f.val
  map_vacuum' := f.map_vacuum
  map_ncoeff_field_apply' := f.map_ncoeff_field_apply

/-- The native morphism of a coefficient morphism has the same linear map. -/
@[simp]
theorem toLinearMap_toNative (f : CoefficientHom A B) : f.toNative.toLinearMap = f.val :=
  (rfl)

end CoefficientHom

/-- Recover all exponent laws from the native mode law using `n = -j - 1`. -/
def _root_.TauCeti.FormalVertexAxioms.Hom.toCoefficientHom (f : A.Hom B) :
    CoefficientHom A B :=
  ⟨f.toLinearMap, f.map_vacuum, fun a b j ↦ by
    rw [VertexOperator.coeff_eq_ncoeff, VertexOperator.coeff_eq_ncoeff]
    exact f.map_ncoeff_field_apply a b (-j - 1)⟩

/-- The coefficient morphism of a native morphism has the same linear map. -/
@[simp]
theorem _root_.TauCeti.FormalVertexAxioms.Hom.val_toCoefficientHom (f : A.Hom B) :
    f.toCoefficientHom.val = f.toLinearMap :=
  (rfl)

/-- Both inverse maps retain the identical underlying linear map. -/
def coefficientHomEquivNative : CoefficientHom A B ≃ A.Hom B where
  toFun := CoefficientHom.toNative
  invFun := FormalVertexAxioms.Hom.toCoefficientHom
  left_inv _ := Subtype.ext rfl
  right_inv _ := FormalVertexAxioms.Hom.toLinearMap_injective rfl

/-- Converting a native morphism to a coefficient morphism and back returns it. -/
@[simp]
theorem _root_.TauCeti.FormalVertexAxioms.Hom.toNative_toCoefficientHom (f : A.Hom B) :
    f.toCoefficientHom.toNative = f :=
  coefficientHomEquivNative.apply_symm_apply f

/-- Converting a coefficient morphism to a native morphism and back returns it. -/
@[simp]
theorem CoefficientHom.toCoefficientHom_toNative (f : CoefficientHom A B) :
    f.toNative.toCoefficientHom = f :=
  coefficientHomEquivNative.symm_apply_apply f

/-- The forward comparison is the conversion `CoefficientHom.toNative`. -/
@[simp]
theorem coefficientHomEquivNative_apply (f : CoefficientHom A B) :
    coefficientHomEquivNative f = f.toNative :=
  (rfl)

/-- The reverse comparison is the conversion `FormalVertexAxioms.Hom.toCoefficientHom`. -/
@[simp]
theorem coefficientHomEquivNative_symm_apply (f : A.Hom B) :
    coefficientHomEquivNative.symm f = f.toCoefficientHom :=
  (rfl)

/-- The forward comparison leaves the source linear map unchanged. -/
theorem coefficientHomEquivNative_toLinearMap (f : CoefficientHom A B) :
    (coefficientHomEquivNative f).toLinearMap = f.val :=
  (rfl)

/-- The reverse comparison leaves the native linear map unchanged. -/
theorem coefficientHomEquivNative_symm_val (f : A.Hom B) :
    (coefficientHomEquivNative.symm f).val = f.toLinearMap :=
  (rfl)

namespace CoefficientHom

/-- The coefficient identity map. -/
protected def id (A : FormalVertexAxioms R V) : CoefficientHom A A :=
  ⟨LinearMap.id, rfl, fun _ _ _ ↦ rfl⟩

/-- The coefficient identity map is the identity linear map. -/
@[simp]
theorem val_id (A : FormalVertexAxioms R V) : (CoefficientHom.id A).val = LinearMap.id :=
  (rfl)

/-- Composition on the source side is the actual composition of linear maps; its coefficient laws
come from the composite of the native morphisms. -/
def comp (g : CoefficientHom B C) (f : CoefficientHom A B) : CoefficientHom A C :=
  ⟨g.val.comp f.val, by
    simpa only [FormalVertexAxioms.Hom.val_toCoefficientHom,
      FormalVertexAxioms.Hom.toLinearMap_comp, toLinearMap_toNative] using
      (g.toNative.comp f.toNative).toCoefficientHom.property⟩

/-- The composite of coefficient morphisms is the composite of their linear maps. -/
@[simp]
theorem val_comp (g : CoefficientHom B C) (f : CoefficientHom A B) :
    (g.comp f).val = g.val.comp f.val :=
  (rfl)

@[simp]
theorem comp_id (f : CoefficientHom A B) : f.comp (CoefficientHom.id A) = f :=
  (rfl)

@[simp]
theorem id_comp (f : CoefficientHom A B) : (CoefficientHom.id B).comp f = f :=
  (rfl)

theorem comp_assoc (h : CoefficientHom C D) (g : CoefficientHom B C) (f : CoefficientHom A B) :
    (h.comp g).comp f = h.comp (g.comp f) :=
  (rfl)

/-- The comparison preserves identity as an equality of native morphisms. -/
@[simp]
theorem toNative_id (A : FormalVertexAxioms R V) :
    (CoefficientHom.id A).toNative = FormalVertexAxioms.Hom.id A :=
  FormalVertexAxioms.Hom.toLinearMap_injective (by
    rw [toLinearMap_toNative, val_id, FormalVertexAxioms.Hom.toLinearMap_id])

/-- The comparison preserves composition as an equality of native morphisms. -/
@[simp]
theorem toNative_comp (g : CoefficientHom B C) (f : CoefficientHom A B) :
    (g.comp f).toNative = g.toNative.comp f.toNative :=
  FormalVertexAxioms.Hom.toLinearMap_injective (by
    rw [toLinearMap_toNative, val_comp, FormalVertexAxioms.Hom.toLinearMap_comp,
      toLinearMap_toNative, toLinearMap_toNative])

/-- The coefficient laws already force preservation of intrinsic translation. -/
@[simp]
theorem map_translation (f : CoefficientHom A B) (a : V) :
    f.val (A.translation a) = B.translation (f.val a) :=
  f.toNative.map_translation a

end CoefficientHom

/-- The entire factorization identity transports to coefficient morphisms. -/
@[simp]
theorem coefficientHom_quotientLift_comp (f : A.Hom B) (p : Submodule R V)
    (hp : A.IsIdeal p) (hf : p ≤ LinearMap.ker f.toLinearMap) :
    (f.quotientLift p hp hf).toCoefficientHom.comp (A.quotientProjection p hp).toCoefficientHom =
      f.toCoefficientHom := by
  apply coefficientHomEquivNative.injective
  rw [coefficientHomEquivNative_apply, coefficientHomEquivNative_apply,
    CoefficientHom.toNative_comp, FormalVertexAxioms.Hom.toNative_toCoefficientHom,
    FormalVertexAxioms.Hom.toNative_toCoefficientHom,
    FormalVertexAxioms.Hom.toNative_toCoefficientHom,
    FormalVertexAxioms.Hom.quotientLift_comp_quotientProjection]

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

/-- A linear map preserves the conformal grading exactly when it preserves the conformal vector
and maps every integer weight space of the specified grading into the corresponding one. -/
theorem preservesConformalGrading_iff {f : V →ₗ[K] W} :
    PreservesConformalGrading A B f ↔
      f A.conformalVector = B.conformalVector ∧
        ∀ (d : ℤ) (v : V), v ∈ A.grading d → f v ∈ B.grading d :=
  Iff.rfl

/-- Restrict the full coefficient comparison on both sides to the same additional laws. -/
def conformalCoefficientHomEquivNative :
    {f : CoefficientHom A.toFormalVertexAxioms B.toFormalVertexAxioms //
      PreservesConformalGrading A B f.val} ≃
    {f : A.Hom B.toFormalVertexAxioms // PreservesConformalGrading A B f.toLinearMap} :=
  coefficientHomEquivNative.subtypeEquiv fun _ ↦ Iff.rfl

/-- Forgetting the conformal and grading laws commutes with the formal comparison. -/
@[simp]
theorem conformalCoefficientHomEquivNative_val
    (f : {f : CoefficientHom A.toFormalVertexAxioms B.toFormalVertexAxioms //
      PreservesConformalGrading A B f.val}) :
    (conformalCoefficientHomEquivNative f).val = coefficientHomEquivNative f.val :=
  (rfl)

/-- Forgetting the conformal and grading laws commutes with the inverse formal comparison. -/
@[simp]
theorem conformalCoefficientHomEquivNative_symm_val
    (f : {f : A.Hom B.toFormalVertexAxioms // PreservesConformalGrading A B f.toLinearMap}) :
    (conformalCoefficientHomEquivNative.symm f).val = coefficientHomEquivNative.symm f.val :=
  (rfl)

/-- Intertwining all Virasoro modes is exactly preservation of the conformal vector. -/
theorem CoefficientHom.map_L_iff
    (f : CoefficientHom A.toFormalVertexAxioms B.toFormalVertexAxioms) :
    (∀ (n : ℤ) (v : V), f.val (A.L n v) = B.L n (f.val v)) ↔
      f.val A.conformalVector = B.conformalVector := by
  constructor
  · intro h
    have hv := h (-2) A.vacuum
    simpa only [VertexOperatorAlgebraAxioms.L_def, show (-2 + 1 : ℤ) = -1 by decide,
      FormalVertexAxioms.ncoeff_neg_one_field_apply_vacuum, f.map_vacuum] using hv
  · intro hω n v
    rw [VertexOperatorAlgebraAxioms.L_def, VertexOperatorAlgebraAxioms.L_def,
      f.map_ncoeff_field_apply, hω]

/-- In canonical graded conformal algebras the conformal law already preserves every integer
weight space of the specified grading. -/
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
  ⟨(A.quotientProjection p hp).toCoefficientHom,
    (CoefficientHom.preservesConformalGrading_iff _).2 (by
      rw [FormalVertexAxioms.Hom.val_toCoefficientHom,
        VertexOperatorAlgebraAxioms.toLinearMap_quotientProjection, Submodule.mkQ_apply,
        VertexOperatorAlgebraAxioms.quotient_conformalVector])⟩

/-- The restricted quotient consumer keeps the canonical linear projection. -/
@[simp]
theorem conformalQuotientProjection_val (A : VertexOperatorAlgebraAxioms K V)
    (p : Submodule K V) (hp : A.IsIdeal p) :
    (conformalQuotientProjection A p hp).val.val = p.mkQ := by
  simp only [conformalQuotientProjection, FormalVertexAxioms.Hom.val_toCoefficientHom,
    VertexOperatorAlgebraAxioms.toLinearMap_quotientProjection]

end Conformal

end TauCeti.VertexCoefficientComparison
