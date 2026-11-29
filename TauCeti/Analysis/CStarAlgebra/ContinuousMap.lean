/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousMap
public import TauCeti.Analysis.CStarAlgebra.Hom
public import TauCeti.Analysis.CStarAlgebra.Ideal
public import TauCeti.Analysis.CStarAlgebra.Quotient
public import TauCeti.Topology.ContinuousMap.Star
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Star

/-!
# Evaluation-kernel ideals of continuous-function C⋆-algebras

For a non-unital complex C⋆-algebra `A` and an open embedding `e : X → Y` into an `R₁` space `Y`
whose image omits a single point `y₀`, extension by zero identifies `C₀(X, A)` with the closed
two-sided kernel ideal of point evaluation at `y₀` in `C₀(Y, A)`. Moreover, on any compact space
`X`, point evaluation at `x : X` is surjective, so `C(X, A) ⧸ ker (ev_x)` is `⋆`-isomorphic to
`A`.

## Main declarations

* `ContinuousMap.quotientKerEvalEquiv`: `⋆`-isomorphism
  `C(X, A) ⧸ TwoSidedIdeal.ker (evalNonUnitalStarAlgHom ℂ A x) ≃⋆ₐ[ℂ] A` for compact `X`.
* `ContinuousMap.evalKerSubalgebraEquivKerEval`: `⋆`-algebra isomorphism
  `evalKerSubalgebra ℂ A x ≃⋆ₐ[ℂ] TwoSidedIdeal.ker (evalNonUnitalStarAlgHom ℂ A x)`.
* `ZeroAtInftyContinuousMap.equivKerEvalOfRangeComplSingleton`: `⋆`-algebra equivalence
  `C₀(X, A) ≃⋆ₐ[ℂ] TwoSidedIdeal.ker (evalNonUnitalStarAlgHom ℂ A y₀)`.
-/

public section

open Set Topology
open scoped CStarAlgebra ZeroAtInfty

namespace ContinuousMap

/-- For a compact space `X` and `x : X`, the `⋆`-isomorphism
`C(X, A) ⧸ TwoSidedIdeal.ker (evalNonUnitalStarAlgHom ℂ A x) ≃⋆ₐ[ℂ] A` induced by the
surjective evaluation at `x`. -/
noncomputable def quotientKerEvalEquiv (X A : Type*) [TopologicalSpace X] [CompactSpace X]
    [NonUnitalCStarAlgebra A] (x : X) :
    C(X, A) ⧸ TwoSidedIdeal.ker (evalNonUnitalStarAlgHom ℂ A x) ≃⋆ₐ[ℂ] A :=
  NonUnitalStarAlgHom.quotientKerEquivOfSurjective
    (φ := evalNonUnitalStarAlgHom ℂ A x)
    fun a => ⟨const X a, by simp⟩

@[simp] theorem quotientKerEvalEquiv_mk {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (A : Type*) [NonUnitalCStarAlgebra A] (x : X) (f : C(X, A)) :
    quotientKerEvalEquiv X A x
        (TwoSidedIdeal.Quotient.mk (TwoSidedIdeal.ker (evalNonUnitalStarAlgHom ℂ A x)) f) =
      f x :=
  (NonUnitalStarAlgHom.quotientKerEquivOfSurjective_mk
    (φ := evalNonUnitalStarAlgHom ℂ A x) _ f).trans
    (evalNonUnitalStarAlgHom_apply ℂ A x f)

/-- The inverse of `quotientKerEvalEquiv X A x` sends `a : A` to the quotient class of the
constant map `ContinuousMap.const X a`. -/
@[simp] theorem quotientKerEvalEquiv_symm_apply {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (A : Type*) [NonUnitalCStarAlgebra A] (x : X) (a : A) :
    (quotientKerEvalEquiv X A x).symm a =
      TwoSidedIdeal.Quotient.mk (TwoSidedIdeal.ker (evalNonUnitalStarAlgHom ℂ A x))
        (const X a) := by
  rw [StarAlgEquiv.symm_apply_eq, quotientKerEvalEquiv_mk, const_apply]

/-- For a compact space `X` and `x : X`, `ContinuousMap.evalKerSubalgebra ℂ A x` is
`⋆`-isomorphic to the closed two-sided kernel ideal
`TwoSidedIdeal.ker (evalNonUnitalStarAlgHom ℂ A x)`. -/
def evalKerSubalgebraEquivKerEval (X A : Type*) [TopologicalSpace X] [CompactSpace X]
    [NonUnitalCStarAlgebra A] (x : X) :
    evalKerSubalgebra ℂ A x ≃⋆ₐ[ℂ] TwoSidedIdeal.ker (evalNonUnitalStarAlgHom ℂ A x) where
  toFun F := ⟨F.val, (TwoSidedIdeal.mem_ker _).mpr <| by
    simpa using mem_evalKerSubalgebra.mp F.property⟩
  invFun F := ⟨F.val, mem_evalKerSubalgebra.mpr <| by
    simpa using (TwoSidedIdeal.mem_ker _).mp F.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_star' _ := rfl

@[simp] theorem coe_evalKerSubalgebraEquivKerEval_apply {X A : Type*} [TopologicalSpace X]
    [CompactSpace X] [NonUnitalCStarAlgebra A] (x : X) (F : evalKerSubalgebra ℂ A x) :
    ((evalKerSubalgebraEquivKerEval X A x F :
      TwoSidedIdeal.ker (evalNonUnitalStarAlgHom ℂ A x)) : C(X, A)) = F.val := (rfl)

@[simp] theorem coe_evalKerSubalgebraEquivKerEval_symm_apply {X A : Type*} [TopologicalSpace X]
    [CompactSpace X] [NonUnitalCStarAlgebra A] (x : X)
    (F : TwoSidedIdeal.ker (evalNonUnitalStarAlgHom ℂ A x)) :
    (((evalKerSubalgebraEquivKerEval X A x).symm F : evalKerSubalgebra ℂ A x) : C(X, A)) =
      F.val := (rfl)

end ContinuousMap

namespace ZeroAtInftyContinuousMap

section KerEval

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [R1Space Y]
  {e : X → Y} {y₀ : Y}

/-- When an open embedding `e : X → Y` into an `R₁` space misses only a single point `y₀`,
extension by zero identifies `C₀(X, A)` with `TwoSidedIdeal.ker (evalNonUnitalStarAlgHom ℂ A y₀)`.
-/
noncomputable def equivKerEvalOfRangeComplSingleton (A : Type*) [NonUnitalCStarAlgebra A]
    (he : IsOpenEmbedding e) (hcompl : ∀ y, y ∉ range e ↔ y = y₀) :
    C₀(X, A) ≃⋆ₐ[ℂ] TwoSidedIdeal.ker (evalNonUnitalStarAlgHom ℂ A y₀) where
  toFun f := ⟨extendByZero he f, by
    rw [TwoSidedIdeal.mem_ker, evalNonUnitalStarAlgHom_apply]
    exact extendByZero_apply_of_notMem he f ((hcompl y₀).mpr rfl)⟩
  invFun g := restrictOfEqZero he.isEmbedding (g : C₀(Y, A)) fun y hy => by
    rw [(hcompl y).mp hy]
    have hg := (TwoSidedIdeal.mem_ker (evalNonUnitalStarAlgHom ℂ A y₀)).mp g.property
    rwa [evalNonUnitalStarAlgHom_apply] at hg
  left_inv f := restrictOfEqZero_extendByZero he f
  right_inv g := Subtype.ext (extendByZero_restrictOfEqZero he (g : C₀(Y, A)) _)
  map_mul' f₁ f₂ := Subtype.ext (extendByZero_mul he f₁ f₂)
  map_add' f₁ f₂ := Subtype.ext (extendByZero_add he f₁ f₂)
  map_smul' c f := Subtype.ext (extendByZero_smul he c f)
  map_star' f := Subtype.ext (extendByZero_star he f)

@[simp] theorem coe_equivKerEvalOfRangeComplSingleton_apply {A : Type*} [NonUnitalCStarAlgebra A]
    (he : IsOpenEmbedding e) (hcompl : ∀ y, y ∉ range e ↔ y = y₀) (f : C₀(X, A)) :
    ((equivKerEvalOfRangeComplSingleton A he hcompl f :
      TwoSidedIdeal.ker (evalNonUnitalStarAlgHom ℂ A y₀)) : C₀(Y, A)) = extendByZero he f := (rfl)

@[simp] theorem equivKerEvalOfRangeComplSingleton_symm_apply {A : Type*} [NonUnitalCStarAlgebra A]
    (he : IsOpenEmbedding e) (hcompl : ∀ y, y ∉ range e ↔ y = y₀)
    (g : TwoSidedIdeal.ker (evalNonUnitalStarAlgHom ℂ A y₀)) (x : X) :
    (equivKerEvalOfRangeComplSingleton A he hcompl).symm g x = (g : C₀(Y, A)) (e x) :=
  restrictOfEqZero_apply he.isEmbedding (g : C₀(Y, A)) _ x

end KerEval

end ZeroAtInftyContinuousMap
